"""Replay graph-only table discovery, emitted CNF, and source/target inverses."""

from itertools import combinations, product
import json
from pathlib import Path

from np.families.cover_tables import recognize
from np.families.deletion_views import CoverView, cover_view
from np.families.deletions import KINDS
from np.families.independent_sets import clique_partition, indices
from np.model import CNF
from np.transforms.deletions import deletion_to_cnf, threecnf_to_deletion

from .check_tight_cover import target_census
from .lean_replay import RAW_VIEW_MODULES, ROOT, verify
from .verify_tight_cnf import code, sat_words


FIXTURE = r'''
import DeletionTableOptimum
import Lean.Data.Json
open NPFormal NPFormal.TightCoverBudget NPFormal.DeletionCliqueBudget
open NPFormal.DeletionTableLayout NPFormal.DeletionTableParser

def signed {n : Nat} (l : Literal n) : Int :=
  let id : Int := l.index.val+1
  if l.positive then id else -id

def pack {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def census {src dst : CNF} (e : WitnessEquiv (Solutions satProblem src) (Solutions satProblem dst)) :
    List (List Nat) :=
  (List.range (2^dst.n)).filterMap fun id =>
    let w := fun i : Fin dst.n => id.testBit i.val
    if ok : dst.clauses.all (fun clause => clause.any (fun l => l.eval w))=true then
      let model : Solutions satProblem dst := ⟨w,(PalomarBridge.satisfied_iff_all dst w).mpr ok⟩
      let original := e.decode model
      some [id,pack original.val,pack (e.encode original).val]
    else none

def checkCliques {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) : Bool :=
  allFin fun a => allFin fun b => decide (a≠b → owner a=owner b → adjacent edges a b)

def tagCensus {p : Nat} {src : CNF} (free : WitnessEquiv (Fin p → Bool) (Solutions satProblem src)) :
    List (List Int) :=
  let codec := DeletionTableOptimum.doubleTag free
  (List.range (2^(p+1))).map fun (id : Nat) =>
    let model := (DeletionTableOptimum.freeWords (p+1)).encode (fun i => id.testBit i.val)
    let found := codec.encode model
    [Int.ofNat id,pack found.1.val,found.2.val,pack (codec.decode found).val]

def report {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    Option (List (List (List Int))) := do
  let r ← recognize edges owner
  if checked : checkCliques edges owner=true then
    let cl : cliques edges owner := fun a b => of_decide_eq_true ((all_fin _).mp ((all_fin _).mp checked a) b)
    let valid := check_sound _ _ _ r.2.property
    let reduce := DeletionTableCodec.compact r.2.val cl valid
    let f := output r
    let pairs := (List.finRange r.1).map fun i =>
      let pair := r.2.val.pair i
      [(pair.group.val : Int),pair.zero.val,pair.one.val]
    let tables := r.2.val.tables.map fun t =>
      [[(t.group.val : Int)],t.scope.map (fun i => Int.ofNat i.val)] ++
        t.rows.map (fun r => (Int.ofNat r.1.val)::(r.2.map (fun b => if b then 1 else 0)))
    let tagged := if full : (patternTables r.2.val).all (fun t => (DeletionTableCNF.missing t).isEmpty)=true then
      let evidence : DeletionTableOptimum.Complete r.2.val := fun t h =>
        List.isEmpty_iff.mp (List.all_eq_true.mp full t h)
      tagCensus (DeletionTableOptimum.freeModels cl valid evidence (WitnessEquiv.refl _))
      else []
    some ([[(f.n : Int),(TightCoverCNF.width f : Int)] :: f.clauses.map (List.map signed),
      pairs,(census reduce).map (List.map Int.ofNat),tagged] ++ tables)
  else none

def nonempty {n q : Nat} (edges : Edges n) (owners : List (Fin (q+1))) :
    Option (List (List (List Int))) :=
  report edges (fun i => owners[i.val]?.getD 0)
'''


def production_cases():
    bidirected = 'directed-feedback-vertex-set'
    fas = 'directed-feedback-arc-set'
    examples = (
        ('unit', CNF(1, ((1,),)), KINDS),
        ('binary', CNF(2, ((1, -2),)), KINDS),
        ('unconstrained', CNF(2, ()), KINDS),
        ('contradictory_tables', CNF(1, ((1,), (-1,))), (bidirected, fas)),
        ('ternary', CNF(3, ((1, -2, 3),)), (bidirected,)),
        ('several_tables', CNF(2, ((1,), (-1, 2))), (bidirected,)),
    )
    for name, formula, kinds in examples:
        for kind in kinds:
            source = threecnf_to_deletion(formula, target_id=kind).target
            view = cover_view(source)
            assert view is not None
            groups = clique_partition(view.conflicts, (1 << len(view.original)) - 1)
            assert source.threshold == len(view.original)-len(groups)
            yield f'{name}/{kind}', view, groups, source, True


def generic_cases():
    def view(n, edges):
        return CoverView(n, tuple(range(n)), tuple(edges))

    yield 'empty', view(0, ()), (), None, True
    yield 'singleton_zero_scope', view(3, ((0, 1),)), (4, 3), None, True
    pair_edges = ((0, 1), (2, 3))
    row_edges = tuple(combinations(range(4, 8), 2))
    incidences = tuple((2*i + (not bit), 4+j) for j, bits in enumerate(product((False, True), repeat=2))
                       for i, bit in enumerate(bits))
    yield 'full_binary_table', view(8, pair_edges + row_edges + incidences), (240, 12, 3), None, True
    yield 'duplicate_rows', view(5, ((0, 1), (2, 3), (2, 4), (3, 4), (0, 2), (0, 3), (1, 4))), (3, 28), None, False
    yield 'cross_pairs', view(4, pair_edges + ((0, 2),)), (3, 12), None, False
    yield 'cross_tables', view(4, ((0, 1), (0, 2), (1, 3), (2, 3))), (3, 4, 8), None, False
    yield 'two_neighbors_in_pair', view(3, ((0, 1), (0, 2), (1, 2))), (3, 4), None, False
    four_pairs = tuple((2*i, 2*i+1) for i in range(4))
    yield 'four_inputs', view(9, four_pairs + tuple((2*i, 8) for i in range(4))), (3, 12, 48, 192, 256), None, False
    yield 'different_scopes', view(7, pair_edges + ((4, 5), (4, 6), (5, 6), (0, 4), (0, 5), (2, 6))), (3, 12, 112), None, False


def lean_case(view, groups):
    owner = [None] * len(view.original)
    for i, group in enumerate(groups):
        for v in indices(group):
            owner[v] = i
    if not owner:
        return 'report [] (Fin.elim0 : Fin 0 → Fin 0)'
    assert None not in owner
    edges = ', '.join(f'({a},{b})' for a, b in view.edges)
    return f'nonempty (n:={len(owner)}) (q:={len(groups)-1}) [{edges}] {owner}'


def compare_images(name, source, view, groups, table, observed):
    headers, pairs, witnesses, tagged, *tables = observed
    pair_ids = [i for i, group in enumerate(groups) if group.bit_count() == 2]
    table_ids = [i for i, group in enumerate(groups) if group.bit_count() != 2]
    assert pairs == [[i, *pair] for i, pair in zip(pair_ids, table.pairs, strict=True)], name
    assert tables == [
        [[i], list(scope), *[[v, *pattern] for pattern, v in lookup.items()]]
        for i, (scope, lookup) in zip(table_ids, table.tables, strict=True)
    ], name
    m = sum((1 << len(scope))-len(rows) for scope, rows in table.tables)
    literals = sum(len(scope)*((1 << len(scope))-len(rows)) for scope, rows in table.tables)
    width = max((len(scope) for scope, rows in table.tables if len(rows) < 1 << len(scope)), default=0)
    parameters = [len(pairs), m, literals, width]
    assert headers == [[parameters[0], width], *map(list, table.clauses)], name
    expected = sat_words(len(pairs), table.clauses)
    assert len(witnesses) == len(expected) and {u for u, _, _ in witnesses} == expected, name
    decoded = set()
    for u, core, u_back in witnesses:
        assignment = tuple(bool(u & (1 << i)) for i in range(len(pairs)))
        mask = table.decode(assignment)
        assert code(tuple(mask[v] for v in view.original)) == core and u_back == u, name
        assert table.encode(mask) == assignment
        decoded.add(mask)
    assert len(decoded) == len(witnesses)
    if not table.clauses:
        cores = {core for _, core, _ in witnesses}
        assert len(tagged) == 2*len(cores) > len(cores), name
        assert {(core, tag) for _, core, tag, _ in tagged} == set(product(cores, range(2))), name
        assert {word for word, _, _, _ in tagged} == sat_words(len(pairs)+1, ()), name
        assert all(word == back for word, _, _, back in tagged), name
    else:
        assert not tagged, name
    if source is not None:
        raw = target_census(source, independent=True)
        assert decoded == raw, name
        for three in (False, True):
            reduction = deletion_to_cnf(source, width_three=three)
            assert reduction.counting == 'bijective' and reduction.target.is_3cnf
            assert [reduction.target.parameters[k] for k in ('n', 'm', 'L', 'k')] == parameters
            assert reduction.target.clauses == table.clauses
            for mask in raw:
                a = reduction.encode(mask)
                assert a == table.encode(mask) and reduction.decode(a) == mask, name
    return dict(fixture=name, recognized=True, count=len(decoded), raw_census=source is not None,
                parameters=parameters, strict_factor=2 if tagged else None, tagged_round_trips=len(tagged))


def replay(lean, work):
    cases = (*production_cases(), *generic_cases())
    probe = work / 'TableFixtures.lean'
    probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                     ''.join(f'  IO.println (Lean.toJson ({lean_case(view, groups)})).compress\n'
                             for _, view, groups, _, _ in cases),
                     encoding='utf-8')
    stats = []
    rows = map(json.loads, lean('--run', probe.name).splitlines())
    for (name, view, groups, source, accept), row in zip(cases, rows, strict=True):
        table = recognize(view, groups)
        assert (row is not None) == (table is not None) == accept, name
        stats.append(dict(fixture=name, recognized=False) if table is None else
                     compare_images(name, source, view, groups, table, row))
    accepted = [row for row in stats if row['recognized']]
    return dict(profiles=len(stats), recognized=len(accepted), rejected=len(stats)-len(accepted),
                complete_raw_censuses=sum(row['raw_census'] for row in accepted),
                round_trips=sum(row['count'] for row in accepted),
                tagged_round_trips=sum(row['tagged_round_trips'] for row in accepted), checks=stats)


def main():
    here = Path(__file__).resolve().parent
    selected = ('DeletionTableCNF', 'DeletionTableSections', 'DeletionTableLayout', 'DeletionTableCodec',
                'DeletionTableParser', 'DeletionTableOptimum')
    inputs = [Path(__file__).resolve(), here / 'check_tight_cover.py', here / 'verify_tight_cnf.py']
    inputs.extend(ROOT / name for name in (
        'circuits.py', 'model.py', 'graphs.py', 'encodings/deletion_layout.py', 'encodings/deletion_cnf.py',
        'encodings/local_tuples.py', 'families/deletion_views.py', 'families/deletions.py',
        'families/independent_sets.py', 'families/cover_tables.py', 'transforms/deletions.py', 'reductions.py',
    ))
    verify((*RAW_VIEW_MODULES, 'TightCoverCNF', 'DeletionTightCNF'), selected, inputs, replay,
           'graph-deletion-table-cnf-lean.json')


if __name__ == '__main__':
    main()
