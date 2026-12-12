"""Audit of the fixed-prefix all-required MaxSAT clause frontier."""

from itertools import product
import json
from pathlib import Path

from np.formal.check_sat_subset_sum import bits, cases
from np.lab import oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from .clause_frontier import build, consumers, minimal_rows, through_prefix


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RECEIPT = 'results/maxsat-clause-frontier-lean.json'
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'ClauseFrontier.reduce_spec', 'ClauseFrontier.clean', 'ClauseFrontier.agree',
    'ClauseFrontier.reduction', 'ClauseFrontier.allocation', 'ClauseFrontier.local_minimum',
    'ClauseFrontier.attained', 'ClauseFrontier.raw_dominance', 'ClauseFrontier.forced_literal',
    'ClauseFrontier.semantic_minimum', 'ClauseFrontier.unate_critical',
    'ClauseMaxSat.forgetWidth', 'ClauseMaxSat.exactRoute', 'ClauseMaxSat.tagged',
    'ClauseMaxSat.tag_lengths', 'ClauseMaxSat.endpoints', 'ClauseMaxSat.local_optimum',
    'ClauseMaxSat.semantic_optimum', 'ClauseMaxSat.fixed_prefix',
    'MaxSatBridge.sat', 'MaxSatBridge.weightedSat', 'MaxSatBridge.weighted_parameters',
    'MaxSatBridge.unweighted_parameters', 'CNFIndependentTag.lift', 'CNFIndependentTag.size_add',
))
INPUTS = (
    'research/maxsat/verify_clause_frontier.py', 'research/maxsat/clause_frontier.py',
    'research/maxsat/routes.py', 'research/lean_route_build.py', 'formal/check_sat_subset_sum.py',
    'model.py', 'families/maxsat.py', 'families/models.py', 'encodings/normalization.py',
    'transforms/maxsat.py', 'classic.py', 'lab.py', 'testing/fixtures.py', 'reductions.py',
    'routing.py', 'registry.py', 'reductions.json', 'routes.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
PROBE = """import ClauseMaxSat
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
namespace AuditedClauseFrontier
open NPFormal NPFormal.ClauseMaxSat NPFormal.MaxSatBridge Lean

def word {n : Nat} (w : Fin n → Bool) : List Bool := List.ofFn w

def probe (p : CNF) : IO Unit := do
  let h := ParsimoniousReduction.refl satProblem
  let a := exactRoute h sat
  let b := exactRoute h weightedSat
  let c := tagged h sat
  let d := tagged h weightedSat
  let f := (a.map p).tape
  let g := (d.map p).tape
  let mut pairs : Array Json := #[]
  if p.n ≤ 5 then
    for i in [:2^p.n] do
      let w := fun j : Fin p.n => Nat.testBit i j.val
      if yes : p.clauses.all (hit w)=true then
        let v : Solutions satProblem p := ⟨w,(all_hits p w).mpr (List.all_eq_true.mp yes)⟩
        let x := (a.witnesses p).encode v
        let y := (b.witnesses p).encode v
        for t in List.finRange 2 do
          let u := (c.witnesses p).decode (v,t)
          let z := (d.witnesses p).decode (v,t)
          let r := (c.witnesses p).encode u
          let s := (d.witnesses p).encode z
          pairs := pairs.push (Json.arr #[toJson (word w),toJson t.val,
            toJson (word x.val),toJson (word y.val),toJson (word u.val),toJson (word z.val),
            toJson (word ((a.witnesses p).decode x).val),toJson (word ((b.witnesses p).decode y).val),
            toJson (word r.1.val),toJson r.2.val,toJson (word s.1.val),toJson s.2.val])
  IO.println (Json.arr #[toJson f.n,toJson g.n,
    toJson (f.clauses.map (List.map LocalTupleClauses.signedCode)),
    toJson (g.clauses.map (List.map LocalTupleClauses.signedCode)),
    toJson (a.map p).minimum,toJson (thresholdBits (a.map p)),
    toJson (weightedPayload (b.map p)),toJson (thresholdBits (c.map p)),
    toJson (weightedPayload (d.map p)),Json.arr pairs]).compress

end AuditedClauseFrontier
"""


def subsets(rows):
    for mask in range(1 << len(rows)):
        yield tuple(r for i, r in enumerate(rows) if mask & (1 << i))


def cost(rows):
    return len(rows), sum(map(len, rows)), max(map(len, rows), default=0)


def two_variable_minima():
    # All simple, nontautological rows, including the empty clause.
    rows = tuple(tuple(i * sign for i, sign in enumerate(signs, 1) if sign)
                 for signs in product((-1, 0, 1), repeat=2))
    words = tuple(product((False, True), repeat=2))
    minima = {}
    profiles = []
    for tape in subsets(rows):
        p = CNF(2, tape)
        truth = tuple(p.accepts(w) for w in words)
        minima[truth] = tuple(map(min, minima.get(truth, cost(tape)), cost(tape)))
        profiles.append((p, truth))
    critical = unate = gaps = 0
    for p, truth in profiles:
        reduced = minimal_rows(p)
        assert set(reduced) == {r for r in p.clauses if not any(set(q) < set(r) for q in p.clauses)}
        assert tuple(CNF(2, reduced).accepts(w) for w in words) == truth
        signs = set(x for r in reduced for x in r)
        uniform = all(-x not in signs for x in signs)
        witnesses = all(any(
            not CNF(2, (r,)).accepts(w)
            and all(s == r or CNF(2, (s,)).accepts(w) for s in reduced)
            and all(p.accepts(tuple(bit ^ (i == abs(x)) for i, bit in enumerate(w, 1))) for x in r)
            for w in words) for r in reduced)
        assert not uniform or witnesses
        assert not witnesses or cost(reduced) == minima[truth]
        unate += uniform
        critical += witnesses
        gaps += cost(reduced) != minima[truth]
    assert len(profiles) == 512 and len(minima) == 16 and critical >= unate > 0 and gaps > 0
    return dict(two_variable_tapes=len(profiles), functions=len(minima), critical=critical,
                unate=unate, outside_semantic_minimum=gaps)


def inventory(result, originals):
    assert result.target.size == result.predicted_size
    images = {}
    for w in originals:
        for tag in range(count_factor(result)):
            out = encode_with_tag(result, w, tag)
            assert out not in images and decode_with_tag(result, out) == (w, tag)
            assert result.decode(out) == w
            images[out] = (w, tag)
    n = result.target.cnf.nvars
    assert n <= 12
    targets = {w for w in product((False, True), repeat=n) if result.target.accepts(w)}
    assert targets == images.keys() and recover_count(result, len(targets)) == len(originals)
    return len(images)


def check_prefixes(roster):
    profiles = pairs = 0
    for ok in (False, True):
        sources = boundary_examples(ok)
        for row in roster:
            source = sources[row['source']]
            original = tuple(oracle_models(source))
            assert len(original) == int(ok)
            prefix = build_path(row['source'], row['prefix'], source)
            for mode in ('exact', 'strict_division'):
                result = through_prefix(prefix, weighted=row['target'] != 'maxsat', contract=mode)
                assert (result.source_id, result.target_id) == (row['source'], row['target'])
                pairs += inventory(result, original)
                profiles += 1
    return dict(prefix_inventories=profiles, prefix_pairs=pairs)


def fixtures():
    yield from cases()
    triples = tuple(product((1, -1), (2, -2), (3, -3)))
    yield from ((3, rows) for rows in subsets(triples))
    yield 5, ((-3, 5, -4, 1, 2), (-4, -3, 2, 1), (1, -3, 2, -4), (5, -5))
    yield 4, ((1, 2), (2, 3, 1), (-2, -4), (2, 1), (3, 1, -2, 4))
    yield 128, (tuple(range(128, 0, -1)), tuple(range(1, 128)))


def check(p, record, stats):
    a, b, c, d = (build(p, weighted=weighted, contract=mode)
                  for mode in ('exact', 'strict_division') for weighted in (False, True))
    f, g = a.target.cnf, d.target.cnf
    assert b.target.cnf == f and c.target.cnf == g
    assert f.nvars == p.nvars and g.nvars == p.nvars + 1 and f.clauses == g.clauses
    assert all(x <= y for x, y in zip(cost(f.clauses), cost(p.clauses), strict=True))
    stats['profiles'] += 1
    stats['strictly_fewer_rows'] += len(f.clauses) < len(p.clauses)
    pairs = []
    if p.nvars <= 5:
        original = [bits(i, p.nvars) for i in range(1 << p.nvars) if p.accepts(bits(i, p.nvars))]
        for result in (a, b, c, d):
            stats['python_pairs'] += inventory(result, original)
            stats['inventories'] += 1
        for w in original:
            for tag in (0, 1):
                u, v = encode_with_tag(c, w, tag), encode_with_tag(d, w, tag)
                r, j = decode_with_tag(c, u)
                s, k = decode_with_tag(d, v)
                pairs.append([list(w), tag, list(a.encode(w)), list(b.encode(w)), list(u), list(v),
                              list(a.decode(a.encode(w))), list(b.decode(b.encode(w))), list(r), j, list(s), k])
        stats['lean_tag_pairs'] += len(pairs)
    expected = [f.nvars, g.nvars, list(map(list, f.clauses)), list(map(list, g.clauses)),
                a.target.threshold, a.target.parameters['b_q'], b.target.parameters['integer_payload_bits'],
                c.target.parameters['b_q'], d.target.parameters['integer_payload_bits'], pairs]
    assert json.dumps(record) == json.dumps(expected), (p, record, expected)


def replay_checks(replay):
    from np.research.mixed_radix.verify_lean import lean_instance
    stats = dict(profiles=0, strictly_fewer_rows=0, inventories=0, python_pairs=0, lean_tag_pairs=0)
    inputs = list(fixtures())
    for i in range(0, len(inputs), 48):
        batch = inputs[i:i+48]
        values = ','.join(lean_instance(n, rows) for n, rows in batch)
        prelude = ('import AuditedClauseFrontier\nopen NPFormal\n'
                   f'def tapes : Array CNF := #[{values}]')
        calls = [f"  AuditedClauseFrontier.probe (tapes[{j}]'(by decide))" for j in range(len(batch))]
        for (n, rows), record in zip(batch, replay(prelude, calls, len(calls)), strict=True):
            check(CNF(n, rows), record, stats)
    assert all(stats.values())
    return stats


def main():
    memory = limit_memory(1450)
    with checked_build(ROOT, modules=('ClauseMaxSat',), inputs=(*INPUTS, 'research/mixed_radix/verify_lean.py'),
                       receipts=(), local_roots=(HERE, ROOT/'research/mixed_radix', ROOT/'research/long_walks'),
                       namespace='AuditedClauseFrontier', generated=PROBE,
                       declarations=DECLARATIONS) as (replay, metadata):
        roster = list(consumers(registry(), route_registry()))
        stats = two_variable_minima() | check_prefixes(roster) | replay_checks(replay)
    report = dict(successful=True, scope='Fix a bijective CNF prefix. Require every clause. Compare '
                  'mutual single-row subsumption, or arbitrary equivalent CNF on the same variables '
                  'under the critical-point hypothesis. Strict mode adds an independent bit. '
                  'Executable agreement is tested on finite fixtures.',
                  replay=stats, registered_consumers=roster, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
