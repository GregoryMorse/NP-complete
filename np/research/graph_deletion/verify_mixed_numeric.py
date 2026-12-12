"""Replay the signed deletion menu with both positional numeric suffixes."""

import json
from contextlib import nullcontext
from itertools import product
from pathlib import Path
from unittest.mock import patch

from np.families.deletions import GraphDeletion
from np.graphs import Graph
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build
from np.research.mixed_radix import numeric_routes as numeric
from np.research.mixed_radix.verify_lean import raw_count
from np.transforms.deletions import deletion_to_cnf

from .verify_cycle_search import LEAN_KINDS
from .verify_fallback_cnf import code, source_words
from .verify_fallback_routes import endpoint_instance, model_count
from .verify_signed_routes import FIXTURE


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/graph-deletion-mixed-portfolio-lean.json'
WITNESS_BITS = 24
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'DominatingRouteMenu.same_frontier_costs', 'NumericPrefixPortfolio.withSuffix',
    'NumericPrefixPortfolio.oriented_count', 'NumericPrefixPortfolio.oriented_recovers',
    'NumericPrefixPortfolio.factor_same', 'NumericPrefixPortfolio.mixed_frontier_costs',
    'MemoizedPositionalSuffix.route_map', 'MemoizedNumericPortfolio.sack_eq',
    'MemoizedNumericPortfolio.part_eq',
    'DeletionMixedPortfolio.flatten', 'DeletionMixedPortfolio.prepare', 'DeletionMixedPortfolio.menu_size',
    'DeletionMixedPortfolio.menu_member', 'DeletionMixedPortfolio.exact_pareto',
    'DeletionMixedPortfolio.mixed_pareto_vectors', 'DeletionMixedPortfolio.raw_divisor_domain',
))
INPUTS = (
    'research/graph_deletion/verify_mixed_numeric.py', 'research/graph_deletion/verify_signed_routes.py',
    'research/graph_deletion/verify_signed_dispatch.py', 'research/graph_deletion/verify_fallback_cnf.py',
    'research/graph_deletion/verify_fallback_routes.py', 'research/graph_deletion/verify_cycle_search.py',
    'research/mixed_radix/numeric_routes.py', 'research/mixed_radix/verify_lean.py',
    'transforms/deletions.py', 'encodings/deletion_cnf.py', 'families/deletions.py',
)


PROBES = r'''
namespace AuditedDeletionMixedPortfolio
open Lean

abbrev PortfolioPlan := NumericPrefixPortfolio.Plan Request
abbrev PortfolioCandidate := NumericPrefixPortfolio.Candidate
abbrev PortfolioSuffix := NumericPrefixPortfolio.Suffix

def planLabel (r : PortfolioPlan) : Json :=
  let suffix := match r.2 with | .uniform => "uniform" | .mixed => "mixed"
  Json.arr #[routeLabel r.1,toJson suffix]

def isMixed (r : PortfolioPlan) : Bool :=
  match r.2 with | .uniform => false | .mixed => true

def finished {W : Type} {P : Problem} (head : Request → NumericPrefixPortfolio.CheckedPrefix W)
    (tail : PortfolioSuffix P) : List (PortfolioPlan × PortfolioCandidate W P) :=
  DeletionSignedRoutes.requests.flatMap fun r =>
    let c := head r
    SatMixedRoutes.recipes.map fun recipe => ((r,recipe),NumericPrefixPortfolio.withSuffix c (tail.route recipe))

def selectMenu {W : Type} {P : Problem} (tail : PortfolioSuffix P) (menu : List (PortfolioPlan × PortfolioCandidate W P))
    (mixedOnly : Bool) : List Json :=
  let eligible := if mixedOnly then menu.filter (isMixed ∘ Prod.fst) else menu
  (FiniteRouteFrontier.after tail.metrics (·.2.instanceData) eligible).map (planLabel ∘ Prod.fst)

def numericData {W : Type} {P : Problem} (tail : PortfolioSuffix P) (limit : Nat)
    (items : P.Instance → Nat)
    (fields : P.Instance → List Json) (mask : (q : P.Instance) → Solutions P q → Nat)
    (raw : List (Nat × W)) (bits : W → Nat) (menu : List (PortfolioPlan × PortfolioCandidate W P)) : Json :=
  let rows := menu.map fun (r,c) =>
    let samples := if items c.instanceData ≤ limit then raw else []
    let words : List (List Nat) := samples.map fun (i,w) =>
      let out := c.codecs.encode w
      [i,mask c.instanceData out,bits (c.codecs.decode out)]
    let size := tail.metrics.map (fun metric : P.Instance → Nat => metric c.instanceData)
    Json.mkObj [("recipe",planLabel r),("size",toJson size),
      ("instance",toJson (fields c.instanceData)),("words",toJson words)]
  Json.mkObj [("recipes",toJson rows),("frontier",toJson (selectMenu tail menu false)),
    ("mixed",toJson (selectMenu tail menu true))]

def rawData {W : Type} (limit : Nat) (raw : List (Nat × W)) (bits : W → Nat)
    (menu : List (PortfolioPlan × PortfolioCandidate W PartitionSum.problem)) : Json :=
  let rows := menu.map fun (r,c) =>
    let divisor := PartitionOrientation.factor c.instanceData.n
    let codec := NumericPrefixPortfolio.oriented c
    let samples := if c.instanceData.n ≤ limit then raw else []
    let words := samples.flatMap fun (i,w) => (List.finRange divisor).map fun tag =>
      let out := codec.encode (w,tag)
      let back := codec.decode out
      [i,tag.val,pack out.val,bits back.1,back.2.val]
    Json.mkObj [("recipe",planLabel r),("factor",toJson divisor),("words",toJson words)]
  let fronts := ([none,some 1,some 2] : List (Option Nat)).map fun d =>
    let admitted := menu.filter (fun x => NumericPrefixPortfolio.allowed d (PartitionOrientation.factor x.2.instanceData.n))
    [selectMenu MemoizedNumericPortfolio.partition admitted false,
     selectMenu MemoizedNumericPortfolio.partition admitted true]
  Json.mkObj [("recipes",toJson rows),("fronts",toJson fronts)]

def profile {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Int)
    (view : DeletionSignedRoutes.View kind es k) (dest limit : Nat) : IO Unit := do
  let head := DeletionMixedPortfolio.prepare kind es shape k view
  let q := slots n es.length kind
  let check := reachState kind es q .direct false
  let raw : List (Nat × SignedSource kind es k) := (List.range (2^q)).filterMap fun u =>
    let w := fun i : Fin q => u.testBit i.val
    if fits : (TightCoverBudget.selectedCount w : Int) ≤ k then
      if live : MemoizedPrograms.valid check.script w=true then
        let valid := Eq.mp (congrArg (·=true) (MemoizedPrograms.valid_correct check.script w)) live
        let good := ((reach_valid kind es shape q .direct false w).mp valid).2
        some (u,⟨w,good,fits⟩)
      else none
    else none
  let bits := fun w : SignedSource kind es k => pack w.val
  let data := match dest with
    | 0 =>
      let tail := MemoizedNumericPortfolio.subsetSum
      [("target",numericData tail limit (·.n) (fun p => [numbers p.items,toJson p.target])
        (fun _ w => pack w.val) raw bits (finished head tail))]
    | 1 =>
      let tail := MemoizedNumericPortfolio.knapsack
      [("target",numericData tail limit (·.n) (fun p => [numbers p.weights,numbers p.profits,toJson p.capacity,toJson p.goal])
        (fun _ w => pack w.val) raw bits (finished head tail))]
    | _ =>
      let tail := MemoizedNumericPortfolio.partition
      let menu := finished head tail
      [("target",numericData tail limit (·.n) (fun p => [numbers p.items]) (fun _ w => pack w.val) raw bits menu),
        ("raw",rawData limit raw bits menu)]
  IO.println (Json.mkObj data).compress

def plain {n : Nat} (kind : Kind) (es : Edges n) (k : Int) (dest limit : Nat)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup)
    (ordered : kind=.forest → es.all (fun e => decide (e.1<e.2))=true) : IO Unit :=
  profile kind es (cleanGraph kind es clean simple ordered) k (fun _ => none) dest limit

def checkedReciprocal (es : Edges 2) (k : Int) (dest limit : Nat)
    (clean : es.all (fun e => decide (e.1≠e.2))=true) (simple : es.Nodup) : IO Unit :=
  let shape := cleanGraph .directedVertex es clean simple (fun h => by cases h)
  let check := fun _ : Unit =>
    reciprocal es shape k.toNat (checkedPartition (DeletionBidirectedView.base es) (fun _ => (0 : Fin 1)))
  profile .directedVertex es shape k check dest limit

end AuditedDeletionMixedPortfolio
'''


def prepare(source, checked_cover):
    domain = ('auto', 'binary', 'unary', 'direct'), ('auto', 'cycles', 'reachability'), (False, True), (False, True)
    out = {}
    for budget, graph, narrow, cover in product(*domain):
        guard = nullcontext() if checked_cover and cover else patch('np.encodings.deletion_cnf.cover_view', return_value=None)
        with guard:
            out[budget, graph, narrow, cover] = deletion_to_cnf(
                source, width_three=narrow, cardinality_encoding=budget, graph_encoding=graph)
    return out


def expected_menu(prefixes, endpoint, words, stats):
    records = []
    raw = endpoint == 'oriented-partition'
    for key, prefix in prefixes.items():
        for recipe in numeric.RECIPES:
            result = numeric.through_prefix(prefix, endpoint, recipe)
            target = result.target
            factor = count_factor(result)
            expected_factor = 2 if raw and target.canonical.items else 1
            assert factor == expected_factor
            pairs, seen = [], set()
            for w in words:
                for tag in range(factor):
                    image = encode_with_tag(result, w, tag)
                    assert decode_with_tag(result, image) == (w, tag)
                    pairs.append([code(w), tag, code(image), code(w), tag] if raw else [code(w), code(image), code(w)])
                    seen.add(image)
            assert len(seen) == factor * len(words)
            if target.parameters['n'] <= 24:
                count = raw_count(target.canonical) if raw else model_count(target)
                assert recover_count(result, count) == len(words)
                stats['independent_counts'] += 1
            label = [list(key), recipe]
            samples = pairs if target.parameters['n'] <= WITNESS_BITS else []
            row = dict(recipe=label, words=samples)
            if raw:
                row['factor'] = factor
                if factor == 2 and words:
                    assert len(seen) > len(words)
                    stats['strict_positive'] += 1
            else:
                row['instance'] = endpoint_instance(endpoint, target)
                row['size'] = list(numeric.vector(endpoint, target))
            stats['raw_pairs' if raw else 'exact_pairs'] += len(pairs)
            stats['lean_raw_pairs' if raw else 'lean_exact_pairs'] += len(samples)
            records.append(row)
    return records


def expected_frontier(records, *, mixed=False):
    menu = [r for r in records if not mixed or r['recipe'][1] == 'mixed']
    kept = [r for r in menu if not any(t['size'] != r['size'] and all(
        x <= y for x, y in zip(t['size'], r['size'], strict=True)) for t in menu)]
    return [r['recipe'] for r in kept], {tuple(r['size']) for r in kept}


def compare_fronts(records, whole, mixed):
    full, all_sizes = expected_frontier(records)
    compact, compact_sizes = expected_frontier(records, mixed=True)
    assert whole == full and mixed == compact and all_sizes == compact_sizes


def cases():
    digon = Graph(2, ((0, 1), (1, 0)), True)
    edge = Graph(2, ((0, 1),), False)
    for name in LEAN_KINDS:
        graph = digon if name.startswith('directed-') else edge
        checked = name == 'directed-feedback-vertex-set'
        yield GraphDeletion(graph, 1, name), checked
        yield GraphDeletion(graph, -1, name), checked
    yield GraphDeletion(Graph(0, (), True), 0, 'directed-feedback-vertex-set'), False


def lean_call(source, checked, dest):
    g = source.graph
    edges = '[' + ','.join(f'({a},{b})' for a, b in g.edges) + ']'
    if checked:
        return (f'  AuditedDeletionMixedPortfolio.checkedReciprocal {edges} ({source.threshold}) '
                f'{dest} {WITNESS_BITS} (by decide) (by decide)')
    return (f'  AuditedDeletionMixedPortfolio.plain (n:={g.nvertices}) .{LEAN_KINDS[source.kind]} {edges} '
            f'({source.threshold}) {dest} {WITNESS_BITS} (by decide) (by decide) (by decide)')


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedDeletionMixedPortfolio'
    program = 'import DeletionMixedPortfolio\nimport MemoizedNumericPortfolio\n' + FIXTURE + PROBES
    stats = dict.fromkeys(('tapes', 'exact_pairs', 'raw_pairs', 'lean_exact_pairs', 'lean_raw_pairs',
                          'independent_counts', 'strict_positive',
                          'positive_sources', 'negative_sources', 'raw_fronts'), 0)
    profiles = list(cases())
    with checked_build(ROOT, modules=('DeletionMixedPortfolio', 'DeletionSignedForestInput', 'MemoizedNumericPortfolio'),
                       inputs=INPUTS, receipts=('results/graph-deletion-signed-routes-lean.json',
                                               'results/sat-mixed-radix-lean.json'),
                       local_roots=(HERE, ROOT/'research/mixed_radix'), namespace=namespace,
                       generated=program, declarations=DECLARATIONS) as (replay, metadata):
        for source, checked in profiles:
            prefixes = prepare(source, checked)
            words = sorted(source_words(source), key=code)
            stats['positive_sources' if words else 'negative_sources'] += 1
            calls = [lean_call(source, checked, d) for d in range(3)]
            prelude = f'import {namespace}\nopen NPFormal DeletionCycleSearch'
            for endpoint, row in zip(numeric.OBJECTIVES, replay(prelude, calls, 1), strict=True):
                want = expected_menu(prefixes, endpoint, words, stats)
                assert row['target']['recipes'] == want, (source, endpoint)
                compare_fronts(want, row['target']['frontier'], row['target']['mixed'])
                stats['tapes'] += len(want)
                if endpoint == 'partition':
                    raw = expected_menu(prefixes, 'oriented-partition', words, stats)
                    assert row['raw']['recipes'] == raw, source
                    for divisor, pair in zip((None, 1, 2), row['raw']['fronts'], strict=True):
                        eligible = [r for r, tagged in zip(want, raw, strict=True)
                                    if divisor is None or tagged['factor'] == divisor]
                        compare_fronts(eligible, *pair)
                        stats['raw_fronts'] += 1
        assert all(stats.values())
    report = dict(successful=True, scope='Signed graph-deletion portfolio of 48 prefix requests and two '
                  'positional suffixes at each numeric endpoint. Four deletion kinds have complete typed '
                  'frontier and witness proofs. Replay checks finite tapes and the original witness codecs.',
                  source_profiles=len(profiles), lean_witness_item_limit=WITNESS_BITS,
                  replay=stats, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
