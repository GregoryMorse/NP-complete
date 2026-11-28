"""Audit the width-three upper and lower bounds for the deletion reachability encoders."""

import json
from pathlib import Path

from np.circuits import CircuitCNF
from np.encodings.logic import Logic
from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph

from .check_tight_cover import target_census
from .lean_replay import ROOT, verify
from .verify_directed_reach_cnf import MODES, setup as directed_setup
from .verify_forest_reach_cnf import setup as forest_setup
from .verify_parity_reach_cnf import setup as parity_setup
from .verify_tight_cnf import code


FIXTURE = r'''
import DeletionWidthOptimum
import Lean.Data.Json
open NPFormal NPFormal.DeletionReachBudget

def budget (n k : Nat) (mode : Mode) (narrow : Bool) : List Nat :=
  let f := GuardedPrograms.output (prepare n k mode narrow).state.script
  [f.n,f.clauses.length,(f.clauses.map List.length).sum,TightCoverCNF.width f]

def triangleReport (kind : DeletionWidthOptimum.Kind) : List (List Nat) :=
  let s := DeletionWidthOptimum.trial kind
  let f := GuardedPrograms.output s.script
  [[f.n,f.clauses.length,(f.clauses.map List.length).sum,TightCoverCNF.width f],
    (List.range 8).filter (fun u => DeletionWidthOptimum.check kind (fun i => u.testBit i.val))]
'''


def cases():
    for n, bound in ((0, 0), (1, 0), (1, 1), (4, 2), (5, 3), (7, 6), (7, 7), (7, 8)):
        for mode in MODES:
            yield n, bound, mode
    yield 17, 14, 'binary'


def python_budget(n, bound, mode, narrow):
    circuit = CircuitCNF(n, constant=True, width_three=narrow)
    if bound < n:
        MODES[mode](Logic(circuit), tuple(range(1, n+1)), bound)
    fields = circuit.finish().parameters
    return [fields[q] for q in ('n', 'm', 'L', 'k')]


def check_triangles(lean, probe):
    cases = (
        ('forest', KINDS[0], forest_setup),
        ('vertex', KINDS[1], directed_setup),
        ('arc', KINDS[2], directed_setup),
        ('parity', KINDS[3], parity_setup),
    )
    calls = ''.join(f'  IO.println (Lean.toJson (triangleReport .{label})).compress\n' for label, _, _ in cases)
    probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' + calls, encoding='utf-8')
    reports = map(json.loads, lean('--run', probe.name).splitlines())
    checks = []
    for (_, kind, setup), (shape, masks) in zip(cases, reports, strict=True):
        p = GraphDeletion(Graph(3, ((0, 1), (1, 2), (2, 0)), kind.startswith('directed-')), 1, kind)
        _, circuit = setup(p, 'direct', True)
        expected = circuit.finish().parameters
        assert shape == [expected[q] for q in ('n', 'm', 'L', 'k')] and shape[-1] == 3
        raw = target_census(p, independent=True)
        assert masks == sorted(map(code, raw)) == [1, 2, 4]
        checks.append(dict(kind=kind, parameters=shape, accepted_masks=masks, majority_mask=0))
    return checks


def replay(lean, work):
    checks = []
    probe = work / 'WidthFixture.lean'
    fixtures = tuple((n, bound, mode, narrow) for n, bound, mode in cases() for narrow in (False, True))
    for start in range(0, len(fixtures), 12):
        batch = fixtures[start:start+12]
        calls = ''.join(f'  IO.println (Lean.toJson (budget {n} {k} .{mode} {str(narrow).lower()})).compress\n'
                        for n, k, mode, narrow in batch)
        probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' + calls, encoding='utf-8')
        reports = map(json.loads, lean('--run', probe.name).splitlines())
        for (n, bound, mode, narrow), shape in zip(batch, reports, strict=True):
            assert shape == python_budget(n, bound, mode, narrow), (n, bound, mode, narrow)
            assert not narrow or shape[-1] <= 3
            checks.append(dict(slots=n, bound=bound, mode=mode, narrow=narrow, parameters=shape))
    assert {x['mode'] for x in checks if x['parameters'][-1] > 3} == {'direct', 'binary'}
    return dict(profiles=len(checks), checks=checks, minimum_width_cases=check_triangles(lean, probe))


def main():
    here = Path(__file__).resolve().parent
    dependencies = ('TightCoverBudget', 'DeletionFan', 'DeletionCliqueBudget', 'TightCoverCNF',
                    'DeletionDirectBudget', 'DeletionLogic', 'DeletionUnaryBudget', 'DeletionBudgetAttach',
                    'DeletionBinaryAdder', 'DeletionBinaryTree', 'DeletionClauseLogic', 'DeletionBinaryBudget',
                    'DeletionBidirectedView', 'DeletionWarshall', 'DeletionWarshallCircuit', 'DeletionDirectedInit',
                    'DeletionInlinePrefix', 'DeletionReachBudget', 'DeletionDirectedReach', 'DeletionGateGrowth',
                    'DeletionDirectedShape', 'DeletionSymmetricClosure', 'DeletionParityWalk', 'DeletionParityGraph',
                    'DeletionParityReach', 'DeletionParityShape', 'DeletionForestMerge', 'DeletionForestValidity',
                    'DeletionForestCircuit', 'DeletionForestReach', 'DeletionForestShape')
    selected = ('DeletionScriptWidth', 'DeletionBudgetWidth', 'DeletionReachWidth', 'DeletionWidthOptimum')
    inputs = [Path(__file__).resolve()]
    inputs.extend(here / path for path in ('check_tight_cover.py', 'verify_tight_cnf.py',
                  'verify_directed_reach_cnf.py', 'verify_forest_reach_cnf.py', 'verify_parity_reach_cnf.py'))
    inputs.extend(ROOT / path for path in (
        'circuits.py', 'encodings/logic.py', 'encodings/cardinality.py', 'encodings/binary_domains.py',
        'encodings/deletion_cnf.py', 'transforms/deletions.py', 'graphs.py', 'families/deletions.py',
    ))
    verify(dependencies, selected, inputs, replay, 'graph-deletion-reach-width-lean.json')


if __name__ == '__main__':
    main()
