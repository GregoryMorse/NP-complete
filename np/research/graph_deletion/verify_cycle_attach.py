"""Compare the Lean cycle-budget composition with the registered SAT reductions."""

import json
from pathlib import Path

from np.encodings.cardinality import choose
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion, KINDS
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .lean_replay import ROOT, verify
from .verify_cycle_search import LEAN_KINDS
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionCycleAttach
import Lean.Data.Json
open NPFormal NPFormal.DeletionCycleGraph NPFormal.DeletionCycleSearch
open NPFormal.DeletionCycleAttach
open NPFormal.DeletionReachBudget (Mode)

def signed {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def pack {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def report {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (mode : Mode) (narrow : Bool) : Lean.Json :=
  match ready : DeletionCycleCNF.cycleRows kind es with
  | none => Lean.Json.null
  | some groups =>
    let f := build groups k mode narrow
    let e := witnesses kind es k mode narrow ready
    let records := (List.range (2^(slots n es.length kind))).filterMap fun u =>
      let w := fun i : Fin (slots n es.length kind) => u.testBit i.val
      if good : (decide (TightCoverBudget.selectedCount w≤k) && groups.all (fun row => row.any w))=true then
        let pair := Bool.and_eq_true_iff.mp good
        let hits : DeletionBudgetAttach.hits groups w := fun row present => List.all_eq_true.mp pair.2 row present
        let graph := (DeletionCycleCNF.preserves_hits kind es ready w).mp ((hits_equiv groups w).mp hits)
        let y := e.encode ⟨w,of_decide_eq_true pair.1,graph⟩
        some [u,pack y.val,pack (e.decode y).val]
      else none
    Lean.Json.mkObj [("vars",Lean.toJson f.n),("clauses",Lean.toJson (f.clauses.map (List.map signed))),
      ("models",Lean.toJson records)]
'''


def cases():
    for n in (3, 5, 6):
        for kind in KINDS:
            if kind == 'odd-cycle-transversal' and n % 2 == 0:
                continue
            directed = kind.startswith('directed-')
            graph = Graph(n, tuple((i, (i+1) % n) for i in range(n)), directed)
            for bound in dict.fromkeys((1, n-2, n, n+1)):
                p = GraphDeletion(graph, bound, kind)
                if p.accepts((False,)*p.slots) or cover_view(p) is not None:
                    continue
                for mode in ('direct', 'unary', 'binary') if bound < n else ('direct',):
                    for narrow in (False, True):
                        assert bound >= n or choose(p.slots, bound, narrow, mode) == mode
                        yield p, mode, narrow


def command(p, mode, narrow):
    es = ','.join(f'({a},{b})' for a, b in p.graph.edges)
    return (f'report (n:={p.graph.nvertices}) .{LEAN_KINDS[p.kind]} '
            f'[{es}] {p.threshold} .{mode} {str(narrow).lower()}')


def compare(p, mode, narrow, observed):
    actual = deletion_to_cnf(p, width_three=narrow, cardinality_encoding=mode, graph_encoding='cycles')
    cnf = actual.target
    source = target_census(p, independent=True)
    expected = {code(w): (code(actual.encode(w)), code(actual.decode(actual.encode(w)))) for w in source}
    assert observed is not None
    assert observed['vars'] == cnf.nvars
    assert observed['clauses'] == list(map(list, cnf.clauses)), (p.kind, p.graph.nvertices, p.threshold, mode, narrow)
    assert {u: (v, back) for u, v, back in observed['models']} == expected
    assert len(observed['models']) == len(expected) and all(u == back for u, (_, back) in expected.items())
    assert actual.counting == 'bijective'
    complete = cnf.nvars <= 12
    if complete:
        assert sat_words(cnf.nvars, cnf.clauses) == {v for v, _ in expected.values()}
    return dict(kind=p.kind, vertices=p.graph.nvertices, bound=p.threshold, mode=mode, narrow=narrow,
                models=len(expected), complete_target=complete,
                parameters=[cnf.parameters[key] for key in ('n', 'm', 'L', 'k')])


def replay(lean, work):
    fixtures = tuple(cases())
    probe = work / 'CycleAttachFixture.lean'
    checks = []
    for start in range(0, len(fixtures), 14):
        batch = fixtures[start:start+14]
        calls = ''.join(f'  IO.println ({command(*case)}).compress\n' for case in batch)
        probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' + calls, encoding='utf-8')
        reports = map(json.loads, lean('--run', probe.name).splitlines())
        checks.extend(compare(*case, observed) for case, observed in zip(batch, reports, strict=True))
    return dict(profiles=len(checks), round_trips=sum(x['models'] for x in checks),
                complete_target_censuses=sum(x['complete_target'] for x in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    dependencies = ('TightCoverBudget', 'DeletionCliqueBudget', 'TightCoverCNF', 'DeletionDirectBudget',
                    'DeletionLogic', 'DeletionUnaryBudget', 'DeletionBudgetAttach', 'DeletionBinaryAdder',
                    'DeletionBinaryTree', 'DeletionClauseLogic', 'DeletionBinaryBudget', 'DeletionGateGrowth',
                    'DeletionInlinePrefix', 'DeletionReachBudget', 'DeletionScriptWidth', 'DeletionBudgetWidth',
                    'DeletionBlockerOptimum', 'DeletionObstructionOptimum', 'DeletionBoundedSearch',
                    'DeletionCycleSearch', 'DeletionCycleGraph', 'DeletionCyclePrune', 'DeletionCycleCNF')
    inputs = [Path(__file__).resolve(), here / 'verify_cycle_search.py', here / 'verify_tight_cnf.py',
              here / 'check_tight_cover.py']
    inputs.extend(ROOT / name for name in (
        'encodings/deletion_cnf.py', 'encodings/logic.py', 'encodings/cardinality.py',
        'families/deletions.py', 'families/deletion_views.py', 'encodings/binary_domains.py',
        'graphs.py', 'circuits.py', 'transforms/deletions.py',
    ))
    verify(dependencies, ('DeletionCycleAttach',), inputs, replay, 'graph-deletion-cycle-attach-lean.json')


if __name__ == '__main__':
    main()
