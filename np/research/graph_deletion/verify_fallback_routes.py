"""Replay the eight graph-deletion recipes through each typed numeric suffix."""

import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

from np.encodings.cardinality import ENCODINGS
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion
from np.families.numeric import Knapsack, Partition, SubsetSum
from np.graphs import Graph
from np.reductions import count_factor
from np.registry import registry
from np.routing import build_path, route_registry

from .lean_replay import ROOT, verify
from .verify_fallback_cnf import FIXTURE, code, edge_tape, graph_cases, source_words
from .verify_cycle_search import LEAN_KINDS


ROUTE_FIXTURE = 'import DeletionFallbackRoutes\n' + FIXTURE + r'''
open DeletionFallbackRoutes
open NumericILP (sumProblem knapsackProblem)

def budgetRequestName : BudgetRequest → String
  | .auto => "auto"
  | .direct => "direct"
  | .unary => "unary"
  | .binary => "binary"

def graphRequestName : GraphRequest → String
  | .auto => "auto"
  | .cycles => "cycles"
  | .reachability => "reachability"

def label (r : Recipe) : List String := [graphRequestName r.2,budgetRequestName r.1]

def numbers {n : Nat} (x : Fin n → Nat) : Lean.Json :=
  Lean.toJson ((List.finRange n).map x)

def sumMetrics : List (sumProblem.Instance → Nat) :=
  [fun p => p.n, fun p => p.itemBits, fun p => p.targetBits, SumFields.payload]

def sackMetrics : List (knapsackProblem.Instance → Nat) :=
  [fun p => p.n, fun p => p.weightBits, fun p => p.profitBits, fun p => p.capacityBits, fun p => p.goalBits,
    fun p => p.n * (p.weightBits+p.profitBits) + p.capacityBits + p.goalBits]

def partMetrics : List (PartitionSum.problem.Instance → Nat) :=
  [fun p => p.n, fun p => p.itemBits, PartitionForward.payload]

def witnessRows {W : Type} {P : Problem} (view : (p : P.Instance) → Solutions P p → Nat)
    (raw : List (Nat × W)) (bits : W → Nat) (c : Candidate W P) : List (List Nat) :=
  raw.map fun (i,w) =>
    let image := c.witnesses.encode w
    [i,view c.output image,bits (c.witnesses.decode image)]

abbrev Images := List (List String × List (Nat × Nat))

def readWord {n : Nat} (valid : (Fin n → Bool) → Bool) (u : Nat) :
    Option {w : Fin n → Bool // valid w = true} :=
  if u < 2^n then
    let w := fun i : Fin n => u.testBit i.val
    if h : valid w = true then some ⟨w,h⟩ else none
  else none

def imageRows {W : Type} {P : Problem} (read : (p : P.Instance) → Nat → Option (Solutions P p))
    (bits : W → Nat) (c : Candidate W P) (pairs : List (Nat × Nat)) : List (List Nat) :=
  pairs.filterMap fun (i,u) =>
    (read c.output u).map fun w => [i,u,bits (c.witnesses.decode w)]

def routeReport {W : Type} {P : Problem} (destination : String) (metrics : List (P.Instance → Nat))
    (data : P.Instance → List Lean.Json) (view : (p : P.Instance) → Solutions P p → Nat)
    (read : (p : P.Instance) → Nat → Option (Solutions P p))
    (raw : List (Nat × W)) (bits : W → Nat) (plans : List (Recipe × Candidate W P))
    (supplied : Images) : IO Unit := do
  for (r,c) in plans do
    let target := c.output
    let words := match supplied.find? (fun (row : List String × List (Nat × Nat)) => row.1 == label r) with
      | none => witnessRows view raw bits c
      | some (_,pairs) => imageRows read bits c pairs
    IO.println (Lean.Json.mkObj [("destination",Lean.toJson destination),("recipe",Lean.toJson (label r)),
      ("size",Lean.toJson (metrics.map (fun (metric : P.Instance → Nat) => metric target))),
      ("instance",Lean.toJson (data target)),("words",Lean.toJson words)]).compress
  IO.println (Lean.Json.mkObj [("destination",Lean.toJson destination),
    ("frontier",Lean.toJson ((best metrics plans).map (fun r => label r.1)))]).compress

def allRoutes {n : Nat} (kind : Kind) (es : Edges n) (k : Nat) (codes : List Nat)
    (sumImages sackImages partImages : Images)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup)
    (ordered : kind=.forest → es.all (fun e => decide (e.1<e.2))=true) : IO Unit := do
  let shape : Clean kind es := ⟨DeletionCycleIncidence.loop_test es clean,simple,fun h =>
    ⟨simple,fun e mem => of_decide_eq_true (List.all_eq_true.mp (ordered h) e mem)⟩⟩
  let s := slots n es.length kind
  let check := reachState kind es s .direct false
  let raw : List (Nat × DeletionCycleAttach.Source kind es k) := codes.filterMap fun (u : Nat) =>
    let w := fun i : Fin s => u.testBit i.val
    if fits : TightCoverBudget.selectedCount w≤k then
      if live : MemoizedPrograms.valid check.script w=true then
        let valid := Eq.mp (congrArg (·=true) (MemoizedPrograms.valid_correct check.script w)) live
        let good := ((reach_valid kind es shape s .direct false w).mp valid).2
        some (u,⟨w,fits,good⟩)
      else none
    else none
  let rawCode := fun w : DeletionCycleAttach.Source kind es k => pack w.val
  let good := MemoizedPrograms.valid check.script (fun _ => false)
  let sums := menuWithVerdict kind es shape k true good (no_cut_iff kind es shape) subsetSum
  let sacks := sums.map fun (r,c) => (r,extend c NumericILP.sumToKnapsackReduction)
  let parts := sums.map fun (r,c) => (r,extend c MemoizedPartition.reduction)
  routeReport "subset-sum" sumMetrics (fun p => [numbers p.items,Lean.toJson p.target])
    (fun _ w => pack w.val) (fun p => readWord (NumericILP.sumTruth p)) raw rawCode sums sumImages
  routeReport "knapsack" sackMetrics
    (fun p => [numbers p.weights,numbers p.profits,Lean.toJson p.capacity,Lean.toJson p.goal])
    (fun _ w => pack w.val) (fun p => readWord (NumericILP.knapsackTruth p)) raw rawCode sacks sackImages
  routeReport "partition" partMetrics (fun p => [numbers p.items])
    (fun _ w => pack w.val) (fun p => readWord (PartitionCore.truth p.items)) raw rawCode parts partImages

def partitionCase (items : List Nat) (goal : Nat) (codes : List Nat) : Lean.Json :=
  let p := SumFields.pack (fun i : Fin items.length => items.get i) goal
  let r := MemoizedPartition.reduction
  let c : Candidate (Solutions sumProblem p) PartitionSum.problem := ⟨r.map p,r.witnesses p⟩
  let raw : List (Nat × Solutions sumProblem p) := codes.filterMap fun (u : Nat) =>
    let b := fun i : Fin p.n => u.testBit i.val
    if h : NumericILP.sumTruth p b=true then some (u,⟨b,h⟩) else none
  Lean.Json.mkObj [("items", numbers c.output.items),
    ("size", Lean.toJson (partMetrics.map (fun (f : PartitionSum.Instance → Nat) => f c.output))),
    ("words", Lean.toJson (witnessRows (fun _ w => pack w.val) raw (fun w => pack w.val) c))]
'''


OBJECTIVES = {
    'subset-sum': ('n', 'b_a', 'b_T', 'integer_payload_bits'),
    'knapsack': ('n', 'b_w', 'b_p', 'b_W', 'b_P', 'integer_payload_bits'),
    'partition': ('n', 'b_a', 'integer_payload_bits'),
}

PARTITION_CASES = (
    ((), 0), ((), 1), ((0, 0, 0), 0), ((0, 0, 0, 0), 0), ((0, 2, 0, 3), 2),
    ((2, 3), 4), ((2, 2), 2), ((2, 3, 7, 9), 5), ((2, 3, 7, 9), 16),
    ((0, 1, 2**128, 1), 2**128),
)


def fixtures():
    digons = Graph(4, ((0,1), (1,0), (1,2), (2,3), (3,2)), True)
    impossible = GraphDeletion(digons, 1, 'directed-feedback-vertex-set')
    assert cover_view(impossible) is None and not source_words(impossible)
    yield 'disjoint_cycles_over_budget', impossible
    triangle = Graph(3, ((0,1), (0,2), (1,2)), False)
    seen = set()
    for name, source, _, _, _ in graph_cases():
        if name == 'complete_search' and source.kind == 'odd-cycle-transversal':
            source = GraphDeletion(triangle, 1, source.kind)
        if name in ('bounded_search_exhausted', 'width_changes_graph') or source in seen:
            continue
        assert cover_view(source) is None or name == 'budget_only'
        seen.add(source)
        yield name, source


@lru_cache(maxsize=1)
def implementations():
    return registry()['implementations']


def stage(start, finish, function, **options):
    choices = [item['id'] for item in implementations()
               if item['source'] == start and item['target'] == finish
               and item['function'] == function and item.get('status') == 'tested'
               and all(item.get('options', {}).get(key) == value for key, value in options.items())]
    assert len(choices) == 1, (start, finish, function, options, choices)
    return choices[0]


def endpoint_instance(destination, target):
    if destination == 'subset-sum':
        return [list(target.items), target.target]
    if destination == 'knapsack':
        return [list(target.weights), list(target.profits), target.capacity, target.goal]
    return [list(target.items)]


@lru_cache(maxsize=96)
def model_count(target):
    """Independent complete census by joining two subset-sum frequency tables."""
    if isinstance(target, SubsetSum):
        values, goal = target.items, target.target
    elif isinstance(target, Knapsack):
        assert target.weights == target.profits and target.capacity == target.goal
        values, goal = target.weights, target.capacity
    else:
        assert isinstance(target, Partition)
        total = sum(target.items)
        if total % 2:
            return 0
        values, goal = target.items[1:], total//2

    def frequencies(items):
        counts = Counter({0: 1})
        for item in items:
            counts.update({s+item: multiplicity for s, multiplicity in counts.items()})
        return counts

    middle = len(values)//2
    left = frequencies(values[:middle])
    right = frequencies(values[middle:])
    return sum(c * right[goal-s] for s, c in left.items())


def expected(source, destination):
    sums = stage('3sat', 'subset-sum', 'sat_to_subset_sum')
    suffix = [sums]
    if destination != 'subset-sum':
        suffix.append(stage('subset-sum', destination, f'sum_to_{destination}'))
    records, paths, complete = [], [], 0
    for graph, budget in product(('cycles', 'reachability'), ENCODINGS):
        prefix = stage(source.kind, '3sat', 'deletion_to_cnf',
                       graph_encoding=graph, cardinality_encoding=budget)
        path = (prefix, *suffix)
        reduction = build_path(source.kind, path, source)
        assert reduction.counting == 'bijective' and count_factor(reduction) == 1
        target = reduction.target
        words = []
        for w in sorted(source_words(source), key=code):
            image = reduction.encode(w)
            assert target.accepts(image) and reduction.decode(image) == w
            words.append([code(w), code(image), code(reduction.decode(image))])
        assert len({image for _, image, _ in words}) == len(words)
        if target.parameters['n'] <= 26:
            assert model_count(target) == len(words)
            complete += 1
        records.append(dict(recipe=[graph, budget], instance=endpoint_instance(destination, target),
                            size=[target.parameters[k] for k in OBJECTIVES[destination]], words=words))
        paths.append(path)
    frontier = [r['recipe'] for r in records if not any(
        q['size'] != r['size'] and all(a <= b for a, b in zip(q['size'], r['size']))
        for q in records)]
    return dict(recipes=records, frontier=frontier), paths, complete


def images(report):
    # Large assignment tapes are checked as Lean solutions and decoded. The
    # kernel-proved encode/decode inverse identifies the corresponding image.
    return [(row['recipe'], [(u, v) for u, v, _ in row['words']])
             for row in report['recipes'] if row['size'][0] > 64 or len(row['words']) > 32]


def observe(lean, work, source, index, submitted):
    codes = [] if all(len(group) == 8 for group in submitted) else list(range(1 << source.slots))
    call = (f'allRoutes (n:={source.graph.nvertices}) .{LEAN_KINDS[source.kind]} '
            f'{edge_tape(source.graph.edges)} {source.threshold} {codes} sums sacks parts '
            '(by decide) (by decide) (by decide)')
    path = work / f'NumericRouteFixture{index}.lean'
    payload = path.with_suffix('.json')
    payload.write_text(json.dumps(submitted), encoding='utf-8')
    # Read packed models as data instead of elaborating thousands of numeric literals.
    main = f'''
def main : IO Unit := do
  let text ← IO.FS.readFile "{payload.name}"
  match Lean.Json.parse text >>= Lean.fromJson? (α := List Images) with
  | .ok [sums,sacks,parts] => {call}
  | .ok _ => throw (IO.userError "expected model data for three numeric destinations")
  | .error msg => throw (IO.userError msg)
'''
    path.write_text(ROUTE_FIXTURE + main, encoding='utf-8')
    result = {destination: dict(recipes=[], frontier=None) for destination in OBJECTIVES}
    for line in lean('--run', path.name, timeout=480 if not codes else 240).splitlines():
        row = json.loads(line)
        report = result[row.pop('destination')]
        if 'frontier' in row:
            assert report['frontier'] is None
            report['frontier'] = row['frontier']
        else:
            report['recipes'].append(row)
    return result


def replay_partitions(lean, work):
    calls = [f'partitionCase {list(items)} {goal} {list(range(1 << len(items)))}'
             for items, goal in PARTITION_CASES]
    path = work / 'PartitionNormalizationFixture.lean'
    path.write_text(ROUTE_FIXTURE + '\ndef main : IO Unit := do\n' +
                    ''.join(f'  IO.println ({call}).compress\n' for call in calls), encoding='utf-8')
    results = map(json.loads, lean('--run', path.name, timeout=120).splitlines())
    identifier = stage('subset-sum', 'partition', 'sum_to_partition')
    checks = []
    for (items, goal), result in zip(PARTITION_CASES, results, strict=True):
        source = SubsetSum(items, goal, max(1, max(items, default=0).bit_length()), max(1, goal.bit_length()))
        route = build_path('subset-sum', (identifier,), source)
        words = []
        for w in product((False, True), repeat=len(items)):
            if source.accepts(w):
                image = route.encode(w)
                assert route.target.accepts(image) and route.decode(image) == w
                words.append([code(w), code(image), code(route.decode(image))])
        assert model_count(route.target) == len({row[1] for row in words}) == len(words)
        expected = dict(items=list(route.target.items), size=[route.target.parameters[k]
                        for k in OBJECTIVES['partition']], words=sorted(words))
        assert result == expected, (items, goal, result, expected)
        checks.append(dict(source_items=list(items), source_target=goal,
                           final_size=result['size'], exact_round_trips=len(words)))
    return checks


def replay(lean, work, *, cross_language=True):
    partition_checks = replay_partitions(lean, work) if cross_language else []
    checked, paths, inventories, projections = [], set(), 0, 0
    for index, (name, source) in enumerate(fixtures(), 1):
        print(f'Numeric routes through {source.kind}, {name}', flush=True)
        expected_routes = {destination: expected(source, destination) for destination in OBJECTIVES}
        submitted = [images(route[0]) for route in expected_routes.values()]
        result = observe(lean, work, source, index, submitted) if cross_language else None
        if result is not None:
            projections += sum(len(words) for group in submitted for _, words in group)
        for destination in OBJECTIVES:
            independent, used, complete = expected_routes[destination]
            if result is not None:
                actual = result[destination]
                assert actual['frontier'] == independent['frontier'], (name, source, destination, actual['frontier'])
                actual_by_recipe = {tuple(r['recipe']): r for r in actual['recipes']}
                assert len(actual_by_recipe) == len(actual['recipes']) == 8
                for record in independent['recipes']:
                    assert actual_by_recipe[tuple(record['recipe'])] == record, (name, source, destination, record['recipe'])
            inventories += complete
            paths.update(used)
            checked.append(dict(name=name, kind=source.kind, budget=source.threshold, destination=destination,
                                raw_count=len(source_words(source)), frontier=independent['frontier']))
    registered = sorted(r['id'] for r in route_registry()['routes'] if tuple(r['steps']) in paths)
    round_trips = sum(p['raw_count']*8 for p in checked)
    return dict(cross_language_numeric_replay=cross_language,
                profiles=len(checked)//len(OBJECTIVES), candidate_compositions=len(paths),
                route_requests=len(checked)*8, python_exact_round_trips=round_trips,
                lean_exact_round_trips=round_trips-projections if cross_language else 0,
                lean_model_projections=projections,
                complete_small_target_counts=inventories, registered_routes=registered, checks=checked,
                partition_normalization_checks=partition_checks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proofs-and-python', action='store_true',
                        help='check the Lean proofs and independently replay Python routes')
    opts = parser.parse_args()
    here = Path(__file__).resolve().parent
    inputs = [Path(__file__).resolve(), *(here/name for name in (
        'verify_fallback_cnf.py', 'verify_cycle_search.py', 'verify_tight_cnf.py',
        'check_tight_cover.py', 'cover_probe.py',
    ))]
    inputs.extend(ROOT/name for name in (
        'graphs.py', 'model.py', 'circuits.py', 'registry.py', 'routing.py', 'reductions.py', 'formulas.py',
        'reductions.json', 'routes.json', 'reduction_formulas.json', 'classic.py', 'classic_sizes.py',
        'encodings/deletion_cnf.py', 'encodings/cardinality.py', 'encodings/logic.py',
        'encodings/functional.py', 'encodings/binary_domains.py', 'encodings/partition_forward.py',
        'families/deletions.py', 'families/deletion_views.py', 'families/independent_sets.py',
        'families/numeric.py', 'transforms/deletions.py', 'transforms/numeric.py', 'tests/test_deletion_native.py',
    ))
    cross_language = not opts.proofs_and_python
    receipt = ('graph-deletion-numeric-routes-lean.json' if cross_language
               else 'graph-deletion-numeric-route-proofs.json')
    verify((), ('FiniteRouteFrontier', 'MemoizedPartition', 'DeletionFallbackRoutes'), inputs,
           lambda lean, work: replay(lean, work, cross_language=cross_language), receipt)


if __name__ == '__main__':
    main()
