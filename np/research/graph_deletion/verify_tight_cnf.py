"""Compare the plain tight-cover Lean emitter and Python reverse compiler."""

from itertools import combinations
import json
from pathlib import Path

from np.encodings.deletion_layout import emit_cover_layout
from np.families.cover_tables import recognize
from np.families.deletion_views import cover_view
from np.families.deletions import GraphDeletion
from np.families.independent_sets import clique_partition, indices
from np.graphs import Graph
from np.transforms.deletions import deletion_to_cnf

from .check_tight_cover import target_census
from .lean_replay import RAW_VIEW_MODULES, ROOT, verify
from .verify_graph_views import raw_ports


FIXTURE = r'''
import DeletionTightCNF
import Lean.Data.Json
open NPFormal NPFormal.TightCoverBudget NPFormal.TightCoverCNF

def signed {n : Nat} (l : Literal n) : Int :=
  let id : Int := l.index.val+1
  if l.positive then id else -id

def words (f : CNF) : List Nat :=
  (List.range (2^f.n)).filter fun code =>
    f.clauses.all fun clause => clause.any fun l => l.eval (fun i => code.testBit i.val)

def packed {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def describe {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    List (List (List Int)) :=
  let flat := output edges owner
  let narrow := (TypedCNF.exactPrefix.map flat).val
  let showCNF := fun (f : CNF) => [[(f.n : Int), (width f : Int)]] ++ f.clauses.map (List.map signed)
  let encode := fun (code : Nat) => packed (FlatCompiler.encoding flat (fun i => code.testBit i.val))
  [showCNF flat, showCNF narrow, [(words flat).map Int.ofNat, (words narrow).map Int.ofNat,
    (words flat).map (Int.ofNat ∘ encode)]]

def nonempty {n q : Nat} (edges : Edges n) (owners : List (Fin (q+1))) :
    List (List (List Int)) :=
  describe edges (fun i => owners[i.val]?.getD 0)
'''


def fixtures():
    triangle = tuple(combinations(range(3), 2))
    k4 = tuple(combinations(range(4), 2))
    k5 = tuple(combinations(range(5), 2))
    c5 = ((0, 1), (0, 4), (1, 2), (2, 3), (3, 4))
    two_cliques = k4 + tuple(combinations(range(4, 9), 2))
    bidirected = 'directed-feedback-vertex-set'
    fas = 'directed-feedback-arc-set'

    def layout(n, edges, budget, kind):
        return emit_cover_layout(Graph(n, edges, False), budget, kind, set(edges)).target

    yield 'empty', GraphDeletion(Graph(0, (), True), 0, bidirected)
    yield 'triangle_fvs', layout(3, triangle, 2, 'feedback-vertex-set')
    thick_triangle = Graph(12, triangle + tuple((v, 3+3*i+j) for i, e in enumerate(triangle)
                                                for v in e for j in range(3)), False)
    yield 'expensive_at_tight_budget', GraphDeletion(thick_triangle, 2, 'feedback-vertex-set')
    square = Graph(4, ((0, 1), (0, 3), (1, 2), (2, 3)), False)
    protected = emit_cover_layout(square, 2, 'feedback-vertex-set', ())
    yield 'protected_thin_fan', protected.target
    yield 'wide_oct', layout(4, k4, 3, 'odd-cycle-transversal')
    yield 'triangle_fas', layout(3, triangle, 2, fas)
    overrides = {(u, v): (u < v, 1 if u < v else 2)
                 for a, b in triangle for u, v in ((a, b), (b, a))}
    yield 'asymmetric_ports', GraphDeletion(raw_ports(3, triangle, overrides), 2, fas)
    yield 'wide_bidirected', layout(5, k5, 4, bidirected)
    yield 'two_wide_blocks', layout(9, two_cliques, 7, bidirected)
    yield 'singleton_block', layout(4, triangle, 2, bidirected)
    yield 'unsatisfiable_tight', layout(5, c5, 2, bidirected)


def prepare(name, instance):
    if not instance.slots:
        assert instance.threshold == 0
        return 'describe [] (Fin.elim0 : Fin 0 → Fin 0)', 0, ()
    view = cover_view(instance)
    assert view is not None, name
    n = len(view.original)
    groups = clique_partition(view.conflicts, (1 << n) - 1)
    assert n - len(groups) == instance.threshold and not instance.accepts((False,) * instance.slots), name
    assert recognize(view, groups) is None, name
    owners = [None] * n
    for group_id, group in enumerate(groups):
        for vertex in indices(group):
            owners[vertex] = group_id
    edge_tape = ', '.join(f'({a},{b})' for a, b in view.edges)
    return f'nonempty (n:={n}) (q:={len(groups)-1}) [{edge_tape}] {owners}', len(view.edges), groups


def sat_words(n, clauses):
    return {code for code in range(1 << n)
            if all(any(bool(code & (1 << (abs(lit)-1))) == (lit > 0) for lit in row) for row in clauses)}


def code(word):
    return sum(1 << i for i, b in enumerate(word) if b)


def compare(name, instance, m, groups, observed):
    raw = target_census(instance, independent=True)
    flat, narrow, (flat_words, narrow_words, extensions) = observed
    source_n = sum(g.bit_count() for g in groups)
    splits = sum(max(0, g.bit_count()-3) for g in groups)
    assert len(flat_words) == len(extensions) == len(narrow_words) == len(raw), name
    lean_extensions = dict(zip(flat_words, extensions, strict=True))
    sizes = {}
    encodings = {}
    for width_three, tape, words in ((False, flat, flat_words), (True, narrow, narrow_words)):
        reduction = deletion_to_cnf(instance, width_three=width_three)
        target = reduction.target
        assert tape == [[target.nvars, target.parameters['k']], *map(list, target.clauses)], name
        auxiliary = splits if width_three else 0
        expected = (source_n + auxiliary, m + len(groups) + 3*auxiliary, 2*m + source_n + 6*auxiliary)
        actual = tuple(target.parameters[k] for k in ('n', 'm', 'L'))
        assert actual == expected, name
        assert reduction.counting == 'bijective'
        assert not width_three or target.is_3cnf
        independent = sat_words(target.nvars, target.clauses)
        assert len(independent) == len(words) == len(raw) and independent == set(words), name
        encoded = {w: code(reduction.encode(w)) for w in raw}
        assert independent == set(encoded.values()), name
        for w in raw:
            assert reduction.decode(reduction.encode(w)) == w, name
        for mask in words:
            assignment = tuple(bool(mask & (1 << i)) for i in range(target.nvars))
            decoded = reduction.decode(assignment)
            assert decoded in raw and reduction.encode(decoded) == assignment, name
        sizes['3sat' if width_three else 'sat'] = list(actual) + [target.parameters['k']]
        encodings[width_three] = encoded
    assert all(lean_extensions[i] == encodings[True][w] for w, i in encodings[False].items()), name
    return dict(fixture=name, kind=instance.kind, raw_slots=instance.slots, budget=instance.threshold,
                block_widths=[g.bit_count() for g in groups], splits=splits, count=len(raw), sizes=sizes)


def replay(lean, work):
    cases = [(name, instance, *prepare(name, instance)) for name, instance in fixtures()]
    probe = work / 'TightCoverFixture.lean'
    probe.write_text(FIXTURE + '\ndef main : IO Unit := do\n' +
                     ''.join(f'  IO.println (Lean.toJson ({call})).compress\n' for _, _, call, _, _ in cases),
                     encoding='utf-8')
    observed = [json.loads(row) for row in lean('--run', probe.name).splitlines()]
    checks = [compare(name, instance, m, groups, row)
              for (name, instance, _, m, groups), row in zip(cases, observed, strict=True)]
    return dict(profiles=len(checks), round_trips=2*sum(row['count'] for row in checks), checks=checks)


def main():
    here = Path(__file__).resolve().parent
    inputs = [Path(__file__).resolve(), here / 'check_tight_cover.py', here / 'verify_graph_views.py']
    inputs.extend(ROOT / name for name in (
        'circuits.py', 'model.py', 'graphs.py', 'encodings/deletion_layout.py', 'encodings/deletion_cnf.py',
        'families/deletion_views.py', 'families/deletions.py', 'families/independent_sets.py',
        'families/cover_tables.py', 'transforms/deletions.py', 'reductions.py',
    ))
    verify(RAW_VIEW_MODULES, ('TightCoverCNF', 'DeletionTightCNF'), inputs, replay,
           'graph-deletion-tight-cnf-lean.json')


if __name__ == '__main__':
    main()
