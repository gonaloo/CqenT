// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// «Constructor»: build deduction trees or arguments term by term, dragging (or choosing) the
// pieces from a side panel that offers everything the selected logic has. The draft is only a
// drawing: every step is handed to the kernel, and the badge «Prueba verificada por el núcleo»
// appears only for a tree whose replay returned a `Proof` without hypotheses (rule 3).

import { useEffect, useMemo, useRef, useState } from 'react';
import type { DragEvent, KeyboardEvent } from 'react';
import type { Registry } from '../../core/definitions/registry';
import { toJSON } from '../../core/export/json';
import { LatexError, toLatex } from '../../core/export/latex';
import { planFree, planOnNode, schemaCaret } from '../builder/axioms';
import type { DropRejection } from '../builder/axioms';
import { analyze, readSequent, verdictOf } from '../builder/check';
import type { Verdict } from '../builder/check';
import {
  addPremise,
  addRoot,
  addRootWith,
  atomsIn,
  draftFromJSON,
  draftToJSON,
  emptyWorkspace,
  findNode,
  initHistory,
  joinRoots,
  pushHistory,
  redoHistory,
  removeNode,
  setRule,
  setTokens,
  setTokensAndRule,
  undoHistory,
} from '../builder/draft';
import type { Workspace } from '../builder/draft';
import { isAtomName, paletteFor } from '../builder/palette';
import { AXIOM_MIME, fillAtCaret, insertTokens, readDraggedAxiom, tokensToText } from '../builder/tokens';
import type { Token } from '../builder/tokens';
import { DraftTree, DropReason, Failure } from '../components/DraftTree';
import { NamesPanel } from '../components/NamesPanel';
import { Palette } from '../components/Palette';
import { HypothesesBadge, SemanticStatus, VerifiedBadge } from '../components/Status';
import { TokenSlot } from '../components/TokenSlot';
import { useI18n } from '../i18n';
import { semanticView } from '../lib/describe';
import type { SemanticView } from '../lib/describe';
import { NO_NAMES, namedRegistry, signatureFor } from '../lib/names';
import type { NamesEnv } from '../lib/names';

type Props = {
  readonly reg: Registry;
  readonly logicId: string;
  /** The names declared (V5), shared with the other pages. */
  readonly names?: NamesEnv;
  readonly onNames?: (env: NamesEnv) => void;
  readonly onOpenTable: (text: string) => void;
  readonly onOpenProver: (text: string) => void;
};

type Mode = 'tree' | 'argument';
type Slot = { readonly kind: 'arg' } | { readonly kind: 'node'; readonly id: number };
type Exported = {
  readonly title: string;
  readonly text: string;
  readonly filename: string;
  readonly hypotheses: number;
};

const ARG: Slot = { kind: 'arg' };

export function BuilderPage({
  reg: base,
  logicId,
  names = NO_NAMES,
  onNames,
  onOpenTable,
  onOpenProver,
}: Props) {
  const { t } = useI18n();
  // the logic with the names declared: the palette, the reading of the sequents and the check read them
  const reg = useMemo(() => {
    try {
      signatureFor(base, base.logic(logicId).calculus.signature, names);
      return namedRegistry(base, names).reg;
    } catch {
      return base;
    }
  }, [base, logicId, names]);
  const l = reg.logic(logicId);
  const calc = l.calculus;

  const [hist, setHist] = useState(() => initHistory(emptyWorkspace()));
  const ws = hist.present;
  const [mode, setMode] = useState<Mode>('tree');
  const [activeNode, setActiveNode] = useState(1);
  const [caret, setCaret] = useState(0);
  const [selected, setSelected] = useState<ReadonlySet<number>>(new Set());
  const [extraAtoms, setExtraAtoms] = useState<readonly string[]>([]);
  const [joinRule, setJoinRule] = useState('');
  const [exported, setExported] = useState<Exported | null>(null);
  const [importText, setImportText] = useState('');
  const [importError, setImportError] = useState<string | null>(null);
  /** Why the last axiom block was not applied (announced to screen readers too). */
  const [notice, setNotice] = useState<DropRejection | null>(null);

  // the step whose typing field takes the focus after the next render (keyboard users do not lose
  // their place when a step is added or removed)
  const root = useRef<HTMLElement>(null);
  const [focusNode, setFocusNode] = useState<number | null>(null);
  useEffect(() => {
    if (focusNode === null) return;
    root.current
      ?.querySelector<HTMLInputElement>(`[data-node-id="${focusNode}"] > .dt-conclusion .slot-input`)
      ?.focus();
    setFocusNode(null);
  }, [focusNode]);

  const palette = useMemo(
    () => paletteFor(l, [...atomsIn(ws), ...extraAtoms]),
    [l, ws, extraAtoms],
  );
  const analysis = useMemo(() => analyze(reg, l, ws.draft.roots), [reg, l, ws.draft]);
  const argRead = useMemo(() => readSequent(reg, l, ws.arg), [reg, l, ws.arg]);
  const argSemantic = useMemo((): SemanticView | { readonly error: string } | null => {
    if (argRead.kind !== 'ok') return null;
    try {
      return semanticView(l, argRead.sequent);
    } catch (e) {
      return { error: e instanceof Error ? e.message : String(e) };
    }
  }, [l, argRead]);

  /** The sequent that receives what is inserted (null: no sequent is active in the tree). */
  const slot: Slot | null =
    mode === 'argument'
      ? ARG
      : findNode(ws.draft, activeNode) !== undefined
        ? { kind: 'node', id: activeNode }
        : null;

  const tokensOf = (s: Slot, w: Workspace = ws): readonly Token[] =>
    s.kind === 'arg' ? w.arg : (findNode(w.draft, s.id)?.tokens ?? []);

  const update = (f: (w: Workspace) => Workspace): void => {
    setNotice(null);
    setHist((h) => pushHistory(h, f(h.present)));
  };

  const write = (s: Slot, tokens: readonly Token[]): void =>
    update((w) =>
      s.kind === 'arg' ? { ...w, arg: tokens } : { ...w, draft: setTokens(w.draft, s.id, tokens) },
    );

  const activate = (id: number): void => {
    if (id !== activeNode) {
      setActiveNode(id);
      setCaret(findNode(ws.draft, id)?.tokens.length ?? 0);
    }
  };

  const insertToken = (...pieces: Token[]): void => {
    setNotice(null);
    if (slot === null) {
      // nothing is selected: the piece starts a new tree
      const { draft, newId } = addRoot(ws.draft);
      setHist((h) => pushHistory(h, { ...h.present, draft: setTokens(draft, newId, pieces) }));
      setActiveNode(newId);
      setCaret(pieces.length);
      return;
    }
    // with a hole selected (the caret is just after it) the piece fills it, if it suits it
    const current = tokensOf(slot);
    const r = fillAtCaret(current, caret, pieces) ?? insertTokens(current, caret, pieces);
    write(slot, r.tokens);
    setCaret(r.caret);
  };

  /**
   * Put an axiom block on a step (`nodeId`) or on a free space (null). On a step that is empty
   * or on a free space the schema is written, with its holes, and the rule is set, in one step
   * of the history. On a step already written the rule is set only if the kernel's check of the
   * step accepts it; if not, the draft stays as it was and the reason is announced. In the
   * argument mode only the tokens are inserted. The block is looked up by its id: the payload of
   * a drag is not trusted.
   */
  const placeBlock = (ruleId: string, nodeId: number | null): void => {
    const block = palette.axioms.find((b) => b.ruleId === ruleId);
    if (block === undefined) return;
    setNotice(null);
    if (mode === 'argument') {
      if (block.tokens === null) {
        setNotice({ code: 'noSchema' });
        return;
      }
      const r = insertTokens(ws.arg, caret, block.tokens);
      write(ARG, r.tokens);
      setCaret(r.caret - block.tokens.length + schemaCaret(block.tokens));
      return;
    }
    const node = nodeId === null ? undefined : findNode(ws.draft, nodeId);
    const plan = node === undefined ? planFree(block) : planOnNode(reg, l, block, node);
    if (plan.kind === 'reject') {
      setNotice(plan.why);
      return;
    }
    if (plan.kind === 'close') {
      if (node !== undefined) update((w) => ({ ...w, draft: setRule(w.draft, node.id, ruleId) }));
      return;
    }
    // write the schema: on the step, or on an empty tree, or on a new one
    const blank =
      node ??
      ws.draft.roots.find((r) => r.tokens.length === 0 && r.rule === null && r.children.length === 0);
    if (blank !== undefined) {
      update((w) => ({ ...w, draft: setTokensAndRule(w.draft, blank.id, plan.tokens, ruleId) }));
      setActiveNode(blank.id);
    } else {
      const { draft, newId } = addRootWith(ws.draft, plan.tokens, ruleId);
      update((w) => ({ ...w, draft }));
      setActiveNode(newId);
    }
    setCaret(plan.caret);
  };

  /** A block dropped on a free space of the page (not on a step). */
  const dropOnFree = (e: DragEvent<HTMLElement>): void => {
    const id = readDraggedAxiom(e.dataTransfer);
    if (id === null) return;
    if ((e.target as HTMLElement).closest('.dt-node') !== null) return;
    e.preventDefault();
    placeBlock(id, null);
  };

  const applyRule = (ruleId: string): void => {
    if (mode !== 'tree' || slot === null || slot.kind !== 'node') return;
    update((w) => ({ ...w, draft: setRule(w.draft, slot.id, ruleId) }));
  };

  const addNewRoot = (): void => {
    const { draft, newId } = addRoot(ws.draft);
    update((w) => ({ ...w, draft }));
    setActiveNode(newId);
    setCaret(0);
    setFocusNode(newId);
  };

  const addPremiseTo = (id: number): void => {
    const { draft, newId } = addPremise(ws.draft, id);
    update((w) => ({ ...w, draft }));
    setActiveNode(newId);
    setCaret(0);
    setFocusNode(newId);
  };

  const remove = (id: number): void => {
    // the focus goes to what remains: the step below, or else the first tree left
    const after = removeNode(ws.draft, id);
    const below = (nodes: typeof after.roots): number | null => {
      for (const n of nodes) {
        const found = n.children.some((c) => c.id === id) ? n.id : below(n.children);
        if (found !== null) return found;
      }
      return null;
    };
    const next = below(ws.draft.roots) ?? after.roots[0]?.id ?? null;
    if (next !== null) {
      setActiveNode(next);
      setCaret(findNode(after, next)?.tokens.length ?? 0);
      setFocusNode(next);
    }
    update((w) => ({ ...w, draft: removeNode(w.draft, id) }));
    setSelected((s) => new Set([...s].filter((x) => x !== id)));
  };

  const toggleSelect = (id: number): void =>
    setSelected((s) => {
      const next = new Set(s);
      if (next.has(id)) next.delete(id);
      else next.add(id);
      return next;
    });

  const join = (): void => {
    const r = joinRoots(ws.draft, [...selected], joinRule === '' ? null : joinRule);
    if (r === null) return;
    update((w) => ({ ...w, draft: r.draft }));
    setSelected(new Set());
    setActiveNode(r.newId);
    setCaret(0);
    setFocusNode(r.newId);
  };

  const undo = (): void => setHist((h) => undoHistory(h));
  const redo = (): void => setHist((h) => redoHistory(h));

  const onKeyDown = (e: KeyboardEvent<HTMLElement>): void => {
    if (!(e.ctrlKey || e.metaKey)) return;
    const target = e.target as HTMLElement;
    if (target.tagName === 'TEXTAREA' || target.classList.contains('atom-field')) return;
    // text still being typed keeps the native undo of the field
    if (target instanceof HTMLInputElement && target.type === 'text' && target.value !== '') return;
    const k = e.key.toLowerCase();
    if (k === 'z' && !e.shiftKey) {
      e.preventDefault();
      undo();
    } else if (k === 'y' || (k === 'z' && e.shiftKey)) {
      e.preventDefault();
      redo();
    }
  };

  const switchMode = (m: Mode): void => {
    setMode(m);
    setCaret(tokensOf(m === 'argument' ? ARG : { kind: 'node', id: activeNode }).length);
  };

  // ---------------------------------------------------------------- export and import

  const exportLatex = (v: Verdict, style: 'bussproofs' | 'ebproof'): void => {
    if (v.kind === 'none') return;
    const hypotheses = v.kind === 'hypotheses' ? v.n : 0;
    const title = t(style === 'bussproofs' ? 'export.bussproofs' : 'export.ebproof');
    try {
      const { preamble, body } = toLatex(v.proof, { style, macros: l.latexMacros });
      setExported({ title, text: `${preamble}\n\n${body}\n`, filename: 'cqent-proof.tex', hypotheses });
    } catch (e) {
      setExported({
        title: t('export.error'),
        text: e instanceof LatexError ? e.message : String(e),
        filename: 'cqent-error.txt',
        hypotheses: 0,
      });
    }
  };

  const exportJson = (v: Verdict): void => {
    if (v.kind === 'none') return;
    setExported({
      title: t('export.json'),
      text: `${JSON.stringify(toJSON(v.proof), null, 2)}\n`,
      filename: 'cqent-proof.json',
      hypotheses: v.kind === 'hypotheses' ? v.n : 0,
    });
  };

  const saveDraft = (): void =>
    setExported({
      title: t('builder.saveDraft'),
      text: `${JSON.stringify(draftToJSON(ws, logicId), null, 2)}\n`,
      filename: 'cqent-draft.json',
      hypotheses: 0,
    });

  const importDraft = (): void => {
    setImportError(null);
    try {
      const data: unknown = JSON.parse(importText);
      const { workspace, logic } = draftFromJSON(data);
      if (logic !== logicId) {
        setImportError(t('builder.import.otherLogic', { logic }));
        return;
      }
      // nothing in the file is a verdict: the whole draft is checked again as it is shown
      setHist((h) => pushHistory(h, workspace));
      setActiveNode(workspace.draft.roots[0]?.id ?? 0);
      setCaret(0);
      setSelected(new Set());
      setExported(null);
    } catch (e) {
      setImportError(e instanceof Error ? e.message : String(e));
    }
  };

  // ---------------------------------------------------------------- view

  const argText = tokensToText(ws.arg);

  return (
    <section ref={root} className="builder" data-logic={logicId} onKeyDown={onKeyDown}>
      <aside className="builder-side">
        {onNames !== undefined && (
          <NamesPanel
            reg={base}
            signature={base.logic(logicId).calculus.signature}
            env={names}
            onChange={onNames}
          />
        )}
        <Palette
          palette={palette}
          onToken={insertToken}
          onRule={applyRule}
          onAxiom={(ruleId) => placeBlock(ruleId, slot !== null && slot.kind === 'node' ? slot.id : null)}
          signature={calc.signature}
          onAddAtom={(name) => {
            if (!isAtomName(name, calc.signature)) return 'invalid';
            setExtraAtoms((a) => (a.includes(name) ? a : [...a, name]));
            return null;
          }}
          rulesEnabled={mode === 'tree'}
        />
      </aside>

      <div
        className="builder-main"
        onDragOver={(e) => {
          if (Array.from(e.dataTransfer.types ?? []).includes(AXIOM_MIME)) e.preventDefault();
        }}
        onDrop={dropOnFree}
      >
        <p className="muted">{t('builder.intro')}</p>
        <div className="builder-announce" role="status" aria-live="polite">
          {notice !== null && (
            <div className="notice notice-error" data-drop-rejected={notice.code}>
              <strong>{t('builder.drop.rejected')}</strong> <DropReason why={notice} />
            </div>
          )}
        </div>
        <div className="toolbar">
          <span role="group" aria-label={t('builder.mode')}>
            <button
              type="button"
              className="mode-button"
              aria-pressed={mode === 'tree'}
              onClick={() => switchMode('tree')}
            >
              {t('builder.mode.tree')}
            </button>{' '}
            <button
              type="button"
              className="mode-button"
              aria-pressed={mode === 'argument'}
              onClick={() => switchMode('argument')}
            >
              {t('builder.mode.argument')}
            </button>
          </span>
          <button type="button" onClick={undo} disabled={hist.past.length === 0}>
            {t('prover.undo')}
          </button>
          <button type="button" onClick={redo} disabled={hist.future.length === 0}>
            {t('builder.redo')}
          </button>
        </div>

        {mode === 'tree' && (
          <>
            <div className="toolbar">
              <button type="button" onClick={addNewRoot}>
                {t('builder.addRoot')}
              </button>
              <label>
                {t('builder.joinRule')}{' '}
                <select
                  value={joinRule}
                  aria-label={t('builder.joinRule')}
                  onChange={(e) => setJoinRule(e.target.value)}
                >
                  <option value="">{t('builder.noRule')}</option>
                  {[...calc.rules.values()].map((r) => (
                    <option key={r.id} value={r.id}>
                      {r.label.unicode}
                    </option>
                  ))}
                </select>
              </label>
              <button type="button" onClick={join} disabled={selected.size === 0}>
                {t('builder.join')}
              </button>
            </div>
            {ws.draft.roots.length === 0 && <p className="muted">{t('builder.noTrees')}</p>}
            {ws.draft.roots.map((root) => {
              const verdict = verdictOf(root, analysis);
              return (
                <div key={root.id} className="tree-scroll builder-tree" data-root-id={root.id}>
                  <DraftTree
                    root={root}
                    analysis={analysis}
                    calc={calc}
                    active={slot !== null && slot.kind === 'node' ? slot.id : null}
                    caret={caret}
                    selected={selected}
                    onActivate={activate}
                    onCaret={setCaret}
                    onTokens={(id, tokens, c) => {
                      write({ kind: 'node', id }, tokens);
                      setCaret(c);
                    }}
                    onRule={(id, rule) => update((w) => ({ ...w, draft: setRule(w.draft, id, rule) }))}
                    onAxiom={(id, ruleId) => placeBlock(ruleId, id)}
                    onAddPremise={addPremiseTo}
                    onRemove={remove}
                    onToggleSelect={toggleSelect}
                  />
                  <div className="builder-verdict">
                    {verdict.kind === 'verified' && <VerifiedBadge proof={verdict.proof} />}
                    {verdict.kind === 'hypotheses' && (
                      <>
                        <HypothesesBadge proof={verdict.proof} />
                        <p className="muted">{t('builder.hypothesesNote')}</p>
                      </>
                    )}
                    {verdict.kind === 'none' && (
                      <p className="muted">
                        {root.rule === null ? t('builder.verdict.noRule') : t('builder.verdict.pending')}
                      </p>
                    )}
                    <div className="builder-export">
                      <button
                        type="button"
                        disabled={verdict.kind === 'none'}
                        onClick={() => exportLatex(verdict, 'bussproofs')}
                      >
                        {t('export.bussproofs')}
                      </button>{' '}
                      <button
                        type="button"
                        disabled={verdict.kind === 'none'}
                        onClick={() => exportLatex(verdict, 'ebproof')}
                      >
                        {t('export.ebproof')}
                      </button>{' '}
                      <button
                        type="button"
                        disabled={verdict.kind === 'none'}
                        onClick={() => exportJson(verdict)}
                      >
                        {t('export.json')}
                      </button>
                    </div>
                  </div>
                </div>
              );
            })}
          </>
        )}

        {mode === 'argument' && (
          <div className="arg-mode">
            <p className="muted">{t('builder.argIntro')}</p>
            <TokenSlot
              tokens={ws.arg}
              sig={calc.signature}
              {...(calc.format.arrow !== undefined ? { arrow: calc.format.arrow } : {})}
              label={t('builder.argSlot')}
              placeholder={t('builder.argPlaceholder')}
              active
              caret={caret}
              onActivate={() => undefined}
              onCaret={setCaret}
              onChange={(tokens, c) => {
                write(ARG, tokens);
                setCaret(c);
              }}
            />
            {argRead.kind === 'holes' && (
              <div className="notice notice-info" role="note">
                {t('builder.incomplete.holes')}
              </div>
            )}
            {argRead.kind === 'error' && (
              <div className="notice notice-error" role="alert">
                <Failure failure={argRead.failure} />
              </div>
            )}
            {argSemantic !== null && 'error' in argSemantic && (
              <div className="notice notice-error" role="alert">
                {argSemantic.error}
              </div>
            )}
            {argSemantic !== null && 'kind' in argSemantic && (
              <>
                <SemanticStatus view={argSemantic} />
                {argSemantic.kind === 'none' && (
                  <div className="notice notice-info" role="note">
                    {t('builder.noSemantic')}
                  </div>
                )}
              </>
            )}
            <div className="toolbar">
              <button
                type="button"
                disabled={argRead.kind !== 'ok'}
                onClick={() => onOpenTable(argText)}
              >
                {t('builder.openTable')}
              </button>
              <button
                type="button"
                disabled={argRead.kind !== 'ok'}
                onClick={() => onOpenProver(argText)}
              >
                {t('builder.openProver')}
              </button>
            </div>
          </div>
        )}

        <div className="builder-io">
          <button type="button" onClick={saveDraft}>
            {t('builder.saveDraft')}
          </button>
          <details className="import-panel">
            <summary>{t('builder.import.title')}</summary>
            <textarea
              rows={6}
              value={importText}
              aria-label={t('builder.import.title')}
              placeholder={t('builder.import.placeholder')}
              onChange={(e) => setImportText(e.target.value)}
            />
            <div>
              <input
                type="file"
                accept="application/json,.json"
                aria-label={t('import.file')}
                onChange={(e) => {
                  const f = e.target.files?.[0];
                  if (f !== undefined) void f.text().then(setImportText);
                }}
              />{' '}
              <button type="button" onClick={importDraft} disabled={importText.trim() === ''}>
                {t('import.apply')}
              </button>
            </div>
            {importError !== null && (
              <div className="notice notice-error" role="alert">
                {importError}
              </div>
            )}
          </details>
          {exported !== null && (
            <div className="exported">
              <h4>{exported.title}</h4>
              {exported.hypotheses > 0 && (
                <div className="notice notice-info" role="note">
                  {t('builder.exportHypotheses', { n: exported.hypotheses })}
                </div>
              )}
              <textarea readOnly value={exported.text} rows={10} aria-label={exported.title} />
              <div>
                <button
                  type="button"
                  onClick={() => void navigator.clipboard?.writeText(exported.text)}
                >
                  {t('export.copy')}
                </button>{' '}
                <a
                  href={`data:text/plain;charset=utf-8,${encodeURIComponent(exported.text)}`}
                  download={exported.filename}
                >
                  {t('export.download')}
                </a>
              </div>
            </div>
          )}
        </div>
      </div>
    </section>
  );
}
