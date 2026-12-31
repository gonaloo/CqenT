// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The interactive prover: the user types a goal, clicks a formula, chooses among the rules that
// apply, and the derivation grows. The tree is never trusted: every step is checked by the
// kernel as it is added, and the badge «Prueba verificada por el núcleo» is shown only when the
// whole closed tree has been replayed by `infer` and returned a `Proof`.

import { useMemo, useState } from 'react';
import type { Registry } from '../../core/definitions/registry';
import { fromJSON, toJSON } from '../../core/export/json';
import { LatexError, toLatex } from '../../core/export/latex';
import { KernelError, assume, infer } from '../../core/kernel';
import type { Proof } from '../../core/kernel';
import { emptySubst } from '../../core/rules/types';
import { equalSequent } from '../../core/sequents/equal';
import { printSequent } from '../../core/sequents/print';
import type { Formula, Term } from '../../core/syntax/formula';
import { parseFormula } from '../../core/syntax/parse';
import { NamesPanel } from '../components/NamesPanel';
import { CutElim } from '../components/CutElim';
import { ProofTree } from '../components/ProofTree';
import { termNames } from '../builder/check';
import { hasCut } from '../lib/cutelim';
import type { Pick } from '../components/SequentView';
import {
  ErrorText,
  HypothesesBadge,
  SearchStatus,
  SemanticStatus,
  VerifiedBadge,
} from '../components/Status';
import { useI18n } from '../i18n';
import { semanticView } from '../lib/describe';
import { NO_NAMES, namedRegistry, signatureFor } from '../lib/names';
import type { NamesEnv } from '../lib/names';
import { completeOption, optionsFor } from '../prover/options';
import type { RuleOption } from '../prover/options';
import { goalExample } from '../lib/goal-examples';
import { GoalFormatError, GoalSortError, parseGoal } from '../prover/goal';
import {
  applyAt,
  fromProof,
  graftAt,
  nodeAt,
  openGoals,
  reopenAt,
  root,
  stepCount,
  toProof,
} from '../prover/state';
import type { Path, PNode } from '../prover/state';
import { parseTermText } from '../prover/terms';
import { CancelledError } from '../worker/client';
import type { ComputeClient } from '../worker/client';
import type { ErrorView, Extras, SearchView } from '../worker/protocol';

type Props = {
  readonly reg: Registry;
  readonly logicId: string;
  readonly extras: Extras;
  readonly client: ComputeClient;
  readonly initialGoal?: string;
  /** The names declared (V5), shared with the other pages. */
  readonly names?: NamesEnv;
  /** Without it the page has no panel «Nombres» (the logics of the switches page). */
  readonly onNames?: (env: NamesEnv) => void;
};

type Exported = { readonly title: string; readonly text: string; readonly filename: string };

const PICKABLE = new Set(['two', 'anti', 'one', 'three']);

export function ProverPanel({
  reg: base,
  logicId,
  extras,
  client,
  initialGoal = '',
  names = NO_NAMES,
  onNames,
}: Props) {
  const { t } = useI18n();
  // the logic with the names declared in its signature: the parser, the rules, the search and the
  // replay of its proofs all read the same table; an environment that does not apply is explained
  // by the panel and the logic is used as it is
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
  const macros = l.latexMacros;

  const [text, setText] = useState(initialGoal);
  const [goalError, setGoalError] = useState<string | null>(null);
  const [translated, setTranslated] = useState<string | null>(null);
  const [tree, setTree] = useState<PNode | null>(null);
  const [history, setHistory] = useState<readonly PNode[]>([]);
  const [selected, setSelected] = useState<Path | null>(null);
  const [target, setTarget] = useState<(Pick & { readonly path: Path }) | null>(null);
  const [showAll, setShowAll] = useState(false);
  const [needFor, setNeedFor] = useState<RuleOption | null>(null);
  const [needText, setNeedText] = useState<Readonly<Record<string, string>>>({});
  const [stepError, setStepError] = useState<string | null>(null);
  const [searchView, setSearchView] = useState<SearchView | null>(null);
  const [busy, setBusy] = useState(false);
  const [exported, setExported] = useState<Exported | null>(null);
  const [importText, setImportText] = useState('');
  const [importError, setImportError] = useState<ErrorView | null>(null);
  const [hypText, setHypText] = useState('');
  const [hyp, setHyp] = useState<{
    readonly view: SearchView;
    readonly proof: Proof | null;
  } | null>(null);

  const verification = useMemo((): { proof: Proof | null; error: string | null } => {
    if (tree === null) return { proof: null, error: null };
    try {
      return { proof: toProof(calc, tree), error: null };
    } catch (e) {
      return { proof: null, error: e instanceof KernelError ? e.reason : String(e) };
    }
  }, [calc, tree]);

  const rootSequent = tree?.sequent;
  const semantic = useMemo(
    () => (rootSequent === undefined ? null : semanticView(l, rootSequent)),
    [l, rootSequent],
  );

  const selNode = tree !== null && selected !== null ? nodeAt(tree, selected) : undefined;
  const selOpen = selNode !== undefined && selNode.step === undefined;
  const pickable = selNode !== undefined && PICKABLE.has(selNode.sequent.fmt);
  const showOptions = selOpen && (target !== null || showAll || !pickable);
  const options = useMemo(
    () =>
      showOptions && selNode !== undefined
        ? optionsFor(calc, selNode.sequent, target === null ? null : target)
        : null,
    [calc, showOptions, selNode, target],
  );

  const select = (t2: PNode, nextHistory?: readonly PNode[]): void => {
    if (nextHistory !== undefined) setHistory(nextHistory);
    setTree(t2);
    const first = openGoals(t2)[0] ?? null;
    setSelected(first);
    setTarget(null);
    setShowAll(false);
    setNeedFor(null);
    setStepError(null);
  };

  const start = (): void => {
    setGoalError(null);
    setSearchView(null);
    setExported(null);
    try {
      const { goal, translated: tr } = parseGoal(reg, l, text);
      setTranslated(tr ? printSequent(goal, calc.signature, 'unicode', calc.format.arrow) : null);
      select(root(goal), []);
    } catch (e) {
      setTree(null);
      setGoalError(
        e instanceof GoalFormatError
          ? t('goal.formatMismatch', { expected: e.expected, got: e.got })
          : e instanceof GoalSortError
            ? t(e.side === 'ant' ? 'goal.sortAnt' : 'goal.sortCons', { op: e.glyph })
            : e instanceof Error
            ? e.message
            : String(e),
      );
    }
  };

  /** What a rule asks the user for: a formula, a term, or a new variable (`fresh`). */
  const needKind = (ruleId: string, name: string): 'formula' | 'term' | 'variable' => {
    const rule = calc.rules.get(ruleId);
    if (rule === undefined || !termNames(rule).has(name)) return 'formula';
    return rule.conditions.some((c) => c.kind === 'fresh' && c.tvar === name) ? 'variable' : 'term';
  };

  const apply = (opt: RuleOption, bindings: ReadonlyMap<string, Formula | Term>): void => {
    if (tree === null || selected === null || selNode === undefined) return;
    try {
      const { subst, premises } = completeOption(calc, selNode.sequent, opt, bindings);
      // the kernel checks this single step before it is added to the tree
      infer(
        calc,
        opt.ruleId,
        subst,
        premises.map((p) => assume(calc, p)),
      );
      select(applyAt(tree, selected, opt.ruleId, subst, premises), [...history, tree]);
      setSearchView(null);
    } catch (e) {
      setStepError(e instanceof Error ? e.message : String(e));
    }
  };

  const choose = (opt: RuleOption): void => {
    if (opt.manual) return;
    if (opt.needs.length > 0) {
      setNeedFor(opt);
      setNeedText({});
      return;
    }
    apply(opt, new Map());
  };

  const submitNeeds = (): void => {
    if (needFor === null) return;
    try {
      const b = new Map<string, Formula | Term>();
      for (const n of needFor.needs) {
        const typed = needText[n] ?? '';
        b.set(
          n,
          needKind(needFor.ruleId, n) === 'formula'
            ? parseFormula(typed, calc.signature)
            : parseTermText(typed, calc.signature),
        );
      }
      apply(needFor, b);
    } catch (e) {
      setStepError(e instanceof Error ? e.message : String(e));
    }
  };

  const undo = (): void => {
    const prev = history[history.length - 1];
    if (prev === undefined) return;
    select(prev, history.slice(0, -1));
    setSearchView(null);
  };

  const reopen = (): void => {
    if (tree === null || selected === null) return;
    select(reopenAt(tree, selected), [...history, tree]);
  };

  const runSearch = async (): Promise<void> => {
    if (tree === null) return;
    const path = selected ?? openGoals(tree)[0];
    const node = path === undefined ? undefined : nodeAt(tree, path);
    if (path === undefined || node === undefined) return;
    setBusy(true);
    setSearchView(null);
    try {
      const resp = await client.run({
        kind: 'search',
        extras,
        names,
        logicId,
        goal: node.sequent,
      });
      if (resp.kind === 'error') setSearchView({ status: 'error', error: resp.error });
      else if (resp.kind === 'search') {
        const view = resp.result;
        if (view.status === 'proved') {
          try {
            // replayed step by step through the kernel's `infer`
            const p = fromJSON(view.proof, reg);
            if (!equalSequent(p.conclusion, node.sequent)) throw new Error('conclusion mismatch');
            select(graftAt(tree, path, fromProof(p)), [...history, tree]);
          } catch (e) {
            setSearchView({
              status: 'error',
              error: { kind: 'other', message: e instanceof Error ? e.message : String(e) },
            });
            return;
          }
        }
        setSearchView(view);
      }
    } catch (e) {
      if (!(e instanceof CancelledError)) {
        setSearchView({
          status: 'error',
          error: { kind: 'other', message: e instanceof Error ? e.message : String(e) },
        });
      }
    } finally {
      setBusy(false);
    }
  };

  // other names are another language: the proof in progress is not carried over
  const changeNames = (env: NamesEnv): void => {
    setTree(null);
    setHistory([]);
    setSelected(null);
    setSearchView(null);
    setHyp(null);
    setTranslated(null);
    onNames?.(env);
  };

  /** Derivability from hypotheses: a derivation found (checked by the kernel) or «not found», never «refuted». */
  const runHyp = async (): Promise<void> => {
    if (tree === null) return;
    const path = selected ?? openGoals(tree)[0];
    const node = path === undefined ? undefined : nodeAt(tree, path);
    if (node === undefined) return;
    setBusy(true);
    setHyp(null);
    try {
      const resp = await client.run({
        kind: 'hyp',
        extras,
        names,
        logicId,
        hypotheses: hypText.split('\n'),
        goal: node.sequent,
      });
      if (resp.kind === 'error') setHyp({ view: { status: 'error', error: resp.error }, proof: null });
      else if (resp.kind === 'search') {
        const view = resp.result;
        try {
          // replayed step by step through the kernel's `infer`
          setHyp({ view, proof: view.status === 'proved' ? fromJSON(view.proof, reg) : null });
        } catch (e) {
          setHyp({
            view: {
              status: 'error',
              error: { kind: 'other', message: e instanceof Error ? e.message : String(e) },
            },
            proof: null,
          });
        }
      }
    } catch (e) {
      if (!(e instanceof CancelledError)) {
        setHyp({
          view: {
            status: 'error',
            error: { kind: 'other', message: e instanceof Error ? e.message : String(e) },
          },
          proof: null,
        });
      }
    } finally {
      setBusy(false);
    }
  };

  const cancel = (): void => {
    client.cancel();
    setBusy(false);
  };

  const exportLatex = (style: 'bussproofs' | 'ebproof'): void => {
    const proof = verification.proof;
    if (proof === null) return;
    try {
      const { preamble, body } = toLatex(proof, { style, macros });
      setExported({
        title: t(style === 'bussproofs' ? 'export.bussproofs' : 'export.ebproof'),
        text: `${preamble}\n\n${body}\n`,
        filename: 'cqent-proof.tex',
      });
    } catch (e) {
      setExported({
        title: t('export.error'),
        text: e instanceof LatexError ? e.message : String(e),
        filename: 'cqent-error.txt',
      });
    }
  };

  const exportJson = (): void => {
    const proof = verification.proof;
    if (proof === null) return;
    setExported({
      title: t('export.json'),
      text: `${JSON.stringify(toJSON(proof), null, 2)}\n`,
      filename: 'cqent-proof.json',
    });
  };

  const importJson = (): void => {
    setImportError(null);
    try {
      const data: unknown = JSON.parse(importText);
      const p = fromJSON(data, reg);
      if (p.calculus.id !== logicId) {
        setImportError({
          kind: 'other',
          message: t('import.otherLogic', { logic: p.calculus.id }),
        });
        return;
      }
      setText(printSequent(p.conclusion, calc.signature, 'unicode', calc.format.arrow));
      select(fromProof(p), []);
      setSearchView(null);
    } catch (e) {
      setImportError({ kind: 'other', message: e instanceof Error ? e.message : String(e) });
    }
  };

  // nonmonotonic (KLM) logics reason from a knowledge base: it enters as hypotheses
  const knowledgeBase = l.preferential !== undefined || l.klmMonotone !== undefined;
  const goalHelp = t('goal.hint');
  const example = goalExample(l);
  const open = tree === null ? [] : openGoals(tree);

  return (
    <section className="prover" data-logic={logicId}>
      {onNames !== undefined && (
        <NamesPanel reg={base} signature={base.logic(logicId).calculus.signature} env={names} onChange={changeNames} />
      )}
      {knowledgeBase && (
        <div className="notice notice-info" role="note" data-knowledge-base>
          {t('hyp.baseNote')}
        </div>
      )}
      <form
        className="goal-form"
        onSubmit={(e) => {
          e.preventDefault();
          start();
        }}
      >
        <label>
          {t('goal.label')}{' '}
          <input
            type="text"
            className="goal-input"
            value={text}
            placeholder={goalHelp}
            aria-label={t('goal.label')}
            onChange={(e) => setText(e.target.value)}
          />
        </label>{' '}
        <button type="submit">{t('goal.start')}</button>
      </form>
      {goalError !== null && (
        <div className="notice notice-error" role="alert">
          {goalError}
        </div>
      )}
      {tree === null && (
        <p className="muted" data-empty-state="goal">
          {t('goal.empty')}
          {example !== null && (
            <>
              {' '}
              {t('goal.example')} <code>{example}</code>
            </>
          )}
        </p>
      )}
      {translated !== null && (
        <div className="notice notice-info">{t('goal.translated', { goal: translated })}</div>
      )}

      {semantic !== null && <SemanticStatus view={semantic} />}

      {tree !== null && (
        <>
          <div className="toolbar">
            <button type="button" onClick={undo} disabled={history.length === 0}>
              {t('prover.undo')}
            </button>
            <button
              type="button"
              onClick={reopen}
              disabled={selected === null || !selOpen ? true : false}
              hidden
            >
              {t('prover.reopen')}
            </button>
            <button
              type="button"
              onClick={() => void runSearch()}
              disabled={busy || open.length === 0}
            >
              {t('prover.search')}
            </button>
            {busy && (
              <>
                <span role="status" className="spinner">
                  {t('prover.searching')}
                </span>
                <button type="button" onClick={cancel}>
                  {t('prover.cancel')}
                </button>
              </>
            )}
            <span className="count">
              {t('prover.openGoals', { n: open.length })} ·{' '}
              {t('prover.steps', { n: stepCount(tree) })}
            </span>
          </div>

          <div className="tree-scroll">
            <ProofTree
              tree={tree}
              calc={calc}
              macros={macros}
              selected={selected}
              picked={target === null ? null : { slot: target.slot, index: target.index }}
              onSelect={(path) => {
                setSelected(path);
                setTarget(null);
                setShowAll(true);
                setNeedFor(null);
              }}
              onPick={(path, p) => {
                setSelected(path);
                setTarget({ ...p, path });
                setShowAll(false);
                setNeedFor(null);
              }}
            />
          </div>

          {verification.proof !== null && <VerifiedBadge proof={verification.proof} />}
          {verification.error !== null && (
            <div className="notice notice-error" role="alert">
              {t('error.kernel', { reason: verification.error })}
            </div>
          )}

          {selOpen && selNode !== undefined && (
            <div className="rules-panel">
              <h3>
                {target !== null
                  ? t('rules.forFormula')
                  : showAll || !pickable
                    ? t('rules.all')
                    : t('rules.pick')}
              </h3>
              {pickable && target === null && !showAll && (
                <button type="button" onClick={() => setShowAll(true)}>
                  {t('rules.showAll')}
                </button>
              )}
              {options?.unsupported !== null && options?.unsupported !== undefined && (
                <div className="notice notice-info" role="note">
                  {t('error.noInteractive')} <small>{options.unsupported}</small>
                </div>
              )}
              {options !== null && options.unsupported === null && options.options.length === 0 && (
                <p className="muted">{t('rules.none')}</p>
              )}
              {options !== null && (
                <ul className="rule-options">
                  {options.options.map((o) => (
                    <li key={o.key}>
                      <button
                        type="button"
                        className="rule-option"
                        data-rule={o.ruleId}
                        disabled={o.manual}
                        title={o.manual ? t('error.noInteractive') : o.ruleId}
                        onClick={() => choose(o)}
                      >
                        <strong>{o.label}</strong>
                        {o.needs.length > 0 ? (
                          <span className="premises">
                            {' '}
                            {t('rules.needs', { vars: o.needs.join(', ') })}
                          </span>
                        ) : (
                          <span className="premises">
                            {o.premises.length === 0
                              ? ` ${t('rules.closes')}`
                              : ` ⟸ ${o.premises.join('   ;   ')}`}
                          </span>
                        )}
                      </button>
                    </li>
                  ))}
                </ul>
              )}
              {options?.truncated === true && <p className="muted">{t('rules.truncated')}</p>}
              {needFor !== null && (
                <form
                  className="needs-form"
                  onSubmit={(e) => {
                    e.preventDefault();
                    submitNeeds();
                  }}
                >
                  <p>{t('rules.needsPrompt', { rule: needFor.label })}</p>
                  {needFor.needs.map((n) => {
                    const kind = needKind(needFor.ruleId, n);
                    const name =
                      kind === 'formula'
                        ? n
                        : t(kind === 'term' ? 'rules.needsTerm' : 'rules.needsVar', { name: n });
                    return (
                      <label key={n}>
                        {name}{' '}
                        <input
                          type="text"
                          value={needText[n] ?? ''}
                          aria-label={name}
                          onChange={(e) => setNeedText({ ...needText, [n]: e.target.value })}
                        />
                      </label>
                    );
                  })}{' '}
                  <button type="submit">{t('rules.apply')}</button>
                </form>
              )}
              {stepError !== null && (
                <div className="notice notice-error" role="alert">
                  {stepError}
                </div>
              )}
            </div>
          )}

          {searchView !== null && <SearchStatus view={searchView} />}

          {verification.proof !== null && hasCut(verification.proof) && (
            <CutElim calc={calc} proof={verification.proof} macros={macros} />
          )}
          <details className="hyp-panel" {...(knowledgeBase ? { open: true } : {})}>
            <summary>{t(knowledgeBase ? 'hyp.baseTitle' : 'hyp.title')}</summary>
            <p className="muted">
              <small>{t('hyp.hint')}</small>
            </p>
            <label>
              {t('hyp.label')}
              <textarea
                rows={3}
                value={hypText}
                aria-label={t('hyp.label')}
                onChange={(e) => setHypText(e.target.value)}
              />
            </label>
            <div>
              <button type="button" onClick={() => void runHyp()} disabled={busy || open.length === 0}>
                {t('hyp.run')}
              </button>
            </div>
            {hyp !== null && hyp.view.status === 'error' && <ErrorText error={hyp.view.error} />}
            {hyp !== null && hyp.proof !== null && (
              <div className="notice notice-ok" role="status" data-hyp="proved">
                {t('hyp.proved')}
                <HypothesesBadge proof={hyp.proof} />
                <div className="tree-scroll">
                  <ProofTree tree={fromProof(hyp.proof)} calc={calc} macros={macros} />
                </div>
              </div>
            )}
            {hyp !== null && hyp.view.status === 'unknown' && (
              <div className="notice notice-unknown" role="status" data-hyp="not-found">
                <strong>{t('hyp.notFound')}</strong>
              </div>
            )}
          </details>

          {verification.proof !== null && (
            <div className="export-panel">
              <h3>{t('export.title')}</h3>
              <button type="button" onClick={() => exportLatex('bussproofs')}>
                {t('export.bussproofs')}
              </button>{' '}
              <button type="button" onClick={() => exportLatex('ebproof')}>
                {t('export.ebproof')}
              </button>{' '}
              <button type="button" onClick={exportJson}>
                {t('export.json')}
              </button>
              {exported !== null && (
                <div className="exported">
                  <h4>{exported.title}</h4>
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
          )}
        </>
      )}

      <details className="import-panel">
        <summary>{t('import.title')}</summary>
        <textarea
          rows={6}
          value={importText}
          aria-label={t('import.title')}
          placeholder={t('import.placeholder')}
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
          <button type="button" onClick={importJson} disabled={importText.trim() === ''}>
            {t('import.apply')}
          </button>
        </div>
        {importError !== null && <ErrorText error={importError} />}
      </details>
    </section>
  );
}

// `emptySubst` is re-exported for tests that build steps by hand.
export { emptySubst };
