"""Audit NAE terminal size and counting proofs and replay the decision chain."""

import json
from itertools import product
from pathlib import Path

from np.families.boolean import TripleFormula
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEOREMS = tuple('NPFormal.NaeDecisionMinimum.' + name for name in (
    'two_triples_minimum', 'decision_attains', 'nonuniform_fibers',
)) + ('NPFormal.NaeExactMinimum.four_triples_minimum', 'NPFormal.CoreIncidences.minimum',
      'NPFormal.CoreIncidences.support_nonempty') + tuple('NPFormal.NaeWidthMinimum.' + name for name in (
    'decision_lower_bound', 'helper_support_at_minimum', 'finite_helpers_at_minimum',
    'leaf_at_minimum', 'chain_attains', 'or_chain_attains', 'leaf_count_adds',
    'no_uniform_at_decision_minimum', 'uniform_lower_bound',
))
MODULES = ('NaeDecisionMinimum', 'NaeExactMinimum', 'NaeWidthMinimum')
REPLAY = """
import NaeTerminalAudit

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [false,true].flatMap (fun b => (words n).map (fun tail => b :: tail))

def chainFibers (n : Nat) : List Nat :=
  (words n).map (fun input =>
    match input with
    | a :: b :: rest =>
      ((words (n-2)).filter (NPFormal.NaeWidthMinimum.chain a b (rest ++ [false]))).length
    | _ => 0)

def renderCounts (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"
"""


def chain_fibers(width):
    head = (1, 2)
    reference = width + 1
    rows = []
    for level in range(width - 2):
        helper = reference + level + 1
        rows.append((*head, helper))
        head = (-helper, level + 3)
    rows.append((*head, reference))
    formula = TripleFormula(2 * width - 1, tuple(rows), 'nae-3sat')
    return [
        sum(formula.accepts((*source, False, *private))
            for private in product((False, True), repeat=width - 2))
        for source in product((False, True), repeat=width)
    ]


def main():
    memory = limit_memory(1450)
    with checked_build(
        ROOT, modules=MODULES, local_roots=(HERE,),
        inputs=('research/nae_reverse/verify_terminal.py',), receipts=(),
        namespace='NaeTerminalAudit',
        generated=''.join(f'import {module}\n' for module in MODULES), declarations=THEOREMS,
    ) as (replay, metadata):
        widths = range(2, 9)
        calls = [f'  IO.println (renderCounts (chainFibers {k}))' for k in widths]
        cards = replay(REPLAY, calls, len(calls))
        assert cards == [chain_fibers(k) for k in widths]
        assert all(profile[0] == 0 and all(profile[1:]) for profile in cards)
        assert all(len(set(profile[1:])) > 1 for profile in cards[1:])
        report = dict(successful=True, memory=memory, peak_job_commit_bytes=peak_memory(),
                      chain_widths=list(widths), chain_checked_fibers=sum(map(len, cards)), **metadata)
    (ROOT / 'results/nae-terminal-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(f'Audited {len(THEOREMS)} isolated NAE terminal theorems.', flush=True)


if __name__ == '__main__':
    main()
