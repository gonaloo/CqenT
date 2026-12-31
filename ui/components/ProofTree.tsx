// SPDX-License-Identifier: GPL-3.0-or-later
// Copyright (C) 2026 Gonzalo Pablo Figueroa De la Fuente and contributors

// The derivation tree: premises above, a line, the conclusion below, the rule label at the right.
// Open goals are selectable; the selected one shows its rules (see pages/Prover.tsx).

import type { Calculus } from '../../core/rules/types';
import type { Path, PNode } from '../prover/state';
import { SequentView } from './SequentView';
import type { Pick } from './SequentView';
import { Tex } from '../lib/tex';

type Props = {
  readonly tree: PNode;
  readonly calc: Calculus;
  readonly macros?: Readonly<Record<string, string>>;
  readonly selected?: Path | null;
  readonly picked?: { readonly slot: string; readonly index: number } | null;
  readonly onSelect?: (path: Path) => void;
  readonly onPick?: (path: Path, p: Pick) => void;
};

function same(a: Path | null | undefined, b: Path): boolean {
  return a !== null && a !== undefined && a.length === b.length && a.every((x, i) => x === b[i]);
}

function Node(props: Props & { readonly path: Path; readonly node: PNode }) {
  const { node, path, calc, macros, selected, picked, onSelect, onPick } = props;
  const open = node.step === undefined;
  const isSel = open && same(selected, path);
  const label =
    node.step === undefined
      ? null
      : (calc.rules.get(node.step.rule)?.label.latex ?? node.step.rule);
  return (
    <div className="pt-node">
      {node.step !== undefined && node.step.children.length > 0 && (
        <div className="pt-premises">
          {node.step.children.map((c, i) => (
            <Node key={i} {...props} node={c} path={[...path, i]} />
          ))}
        </div>
      )}
      <div className="pt-conclusion">
        <div
          className={open ? (isSel ? 'pt-goal open selected' : 'pt-goal open') : 'pt-goal closed'}
          data-open={open}
          onClick={open && onSelect !== undefined ? () => onSelect(path) : undefined}
        >
          <SequentView
            sequent={node.sequent}
            sig={calc.signature}
            {...(calc.format.arrow !== undefined ? { arrow: calc.format.arrow } : {})}
            {...(macros !== undefined ? { macros } : {})}
            {...(open && onPick !== undefined
              ? { onPick: (p: Pick) => onPick(path, p), picked: isSel ? (picked ?? null) : null }
              : {})}
          />
        </div>
        {label !== null && (
          <span className="pt-label">
            <Tex tex={label} {...(macros !== undefined ? { macros } : {})} />
          </span>
        )}
      </div>
    </div>
  );
}

export function ProofTree(props: Props) {
  return (
    <div className="proof-tree" role="tree">
      <Node {...props} node={props.tree} path={[]} />
    </div>
  );
}
