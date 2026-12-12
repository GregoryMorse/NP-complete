"""Audit both exact-one SAT compilers, closed parameters and registered routes."""

import json
from itertools import product
from pathlib import Path

from np.formal.check_csp_routes import normalize
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.lean_checked_replay import checked_build
from np.research.nae_reverse.verify import code, samples, words, world_size
from np.research.triples.verify import packet
from np.routing import build_route, route_registry
from np.transforms.boolean import exact_one_positive, sat_to_exact_one

from .compact import compact_negative_variables, compact_parameters, compact_sat_to_exact_one
from .routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'ExactOneTape.gate_iff', 'ExactOneTape.tape_iff', 'ExactOneEmission.pack_semantics',
    'ExactOneEmission.live_iff', 'ExactOneWitnesses.build_decode', 'ExactOneWitnesses.build_accepts',
    'ExactOneWitnesses.recover_word', 'ExactOneWitnesses.exact', 'ExactOneWitnesses.exactThree',
    'ExactOneSizes.output_parameters',
))
BOUNDS = ('NPFormal.ExactOneSizes.compact_saves',)


def expected(identifier, source, steps, entry=None, compact_kind=None):
    if compact_kind is not None:
        built = compact_sat_to_exact_one(source, source_id=compact_kind)
        assert compact_parameters(source) == built.target.parameters
    elif entry is not None:
        built = build_reduction(identifier, source)
        assert evaluate_formula(formula_spec(entry), entry, source) == predict_parameters(entry, source)
    else:
        built = build_route(identifier, source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    forward = []
    for word in words(source):
        image = built.encode(word)
        assert built.decode(image) == word
        current = code(source, word)
        forward.append([current, code(target, image), current])
    assert len({line[1] for line in forward}) == len(forward)
    capacity = world_size(target)
    complete = capacity <= 256
    reverse = []
    if complete:
        for image in words(target):
            recovered = built.decode(image)
            assert built.encode(recovered) == image
            emitted = code(target, image)
            reverse.append([emitted, code(source, recovered), emitted])
        assert sorted(reverse) == sorted([image, original, image] for original, image, _ in forward)
    return dict(route=identifier, source=packet(source), target=packet(target), factors=[1] * len(steps),
                source_worlds=world_size(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=sorted(forward), reverse=sorted(reverse))


def exhaustive():
    cases = []
    for n in range(3):
        alphabet = tuple(i for i in range(-n, n + 1) if i)
        rows = [r for width in range(5) for r in product(alphabet, repeat=width)]
        cases.extend(CNF(n, (r,)) for r in rows)
        short = [r for r in rows if len(r) <= 2]
        cases.extend(CNF(n, (a, b)) for a, b in product(short, repeat=2))
        cases.append(CNF(n, ()))
    faces = tuple(product((1, -1), (2, -2), (3, -3)))
    cases.extend(CNF(3, tuple(c for i, c in enumerate(faces) if mask & (1 << i))) for mask in range(256))

    stats = dict(profiles=len(cases), forward_pairs=0, completed_profiles=0,
                 zero_counts=0, shrinking=0, variable_savings=0, triple_savings=0)
    for f in cases:
        original = set(words(f))
        old, compact = sat_to_exact_one(f), compact_sat_to_exact_one(f)
        assert compact_negative_variables(f) == len({-lit for c in compact.target.clauses for lit in c if lit < 0})
        for built in (old, compact):
            images = {built.encode(w) for w in original}
            assert {built.decode(w) for w in images} == original
            assert len(images) == len(original)
            stats['forward_pairs'] += len(images)
            if world_size(built.target) <= 512:
                assert images == set(words(built.target))
                stats['completed_profiles'] += 1
        live = bool(f.clauses) and all(f.clauses)
        terminals = sum(len(c) >= 2 for c in f.clauses) if live else 0
        var_gap, row_gap = 2 * live + 3 * terminals, live + 3 * terminals
        assert old.target.nvars == compact.target.nvars + var_gap
        assert len(old.target.clauses) == len(compact.target.clauses) + row_gap
        stats['shrinking'] += live
        stats['variable_savings'] += var_gap
        stats['triple_savings'] += row_gap
        stats['zero_counts'] += not original

    units = CNF(3, ((1,), (2,), (3,)))
    old_pos = exact_one_positive(sat_to_exact_one(units).target)
    short_pos = exact_one_positive(compact_sat_to_exact_one(units).target)
    assert old_pos.target.nvars == 5 and len(old_pos.target.clauses) == 4
    assert short_pos.target.nvars == 8 and len(short_pos.target.clauses) == 7
    assert len(tuple(words(old_pos.target))) == len(tuple(words(short_pos.target))) == 1

    binary = CNF(2, ((1, 2),))
    old_pos = exact_one_positive(sat_to_exact_one(binary).target)
    short_pos = exact_one_positive(compact_sat_to_exact_one(binary).target)
    assert old_pos.target.nvars == 11 and len(old_pos.target.clauses) == 7
    assert short_pos.target.nvars == 7 and len(short_pos.target.clauses) == 4
    assert len(tuple(words(old_pos.target))) == len(tuple(words(short_pos.target))) == 3
    return stats | {'positive_unit_counterexample': [[5, 4], [8, 7]],
                    'positive_binary_savings': [[11, 7], [7, 4]]}


def main():
    memory = limit_memory(1450)
    data, catalogue = registry(), route_registry()
    module, (imports, setup, calls), declarations, ids = generate(data, catalogue)
    routes = selected(catalogue)
    names = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
                                 for suffix in ('', '_factor', '_witnesses'))]
    local = ('nae_reverse', 'triples', 'color_tables', 'maxsat', 'steiner', 'cuts', 'quadratic',
             'pseudo_boolean', 'set_cover_ilp', 'dominating_set', 'graph_deletion')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(ROOT / 'research' / p for p in local)),
        inputs=('research/exact_one_reverse/verify.py', 'research/exact_one_reverse/routes.py',
                'research/exact_one_reverse/compact.py', 'transforms/boolean.py', 'encodings/boolean_sizes.py',
                'families/boolean.py', 'families/boolean_gadgets.py'),
        receipts=('results/nae-reverse-routes-lean.json',),
        namespace=NAMESPACE, generated=module, declarations=names,
    ) as (replay, metadata):
        observed = []
        for start in range(0, len(calls), 6):
            group = [*setup, *calls[start:start+6]]
            observed.extend(replay(imports, group, len(group)))
        entries = {entry['id']: entry for entry in data['implementations']}
        refs = [expected(r['id'], p, r['steps']) for r in routes for p in samples(r['source'])]
        direct = [expected(k, p, [k], entries[k]) for k,(source,*_) in STEPS.items() for p in samples(source, True)]
        compact = [expected(k.replace('B02','compact',1),p,[k],compact_kind=source)
                   for k,(source,*_) in STEPS.items() for p in samples(source, True)]
        refs.extend([*direct,*compact])
        for row, model in zip(observed, refs, strict=True):
            try:
                strict_equal(normalize(row), model)
            except AssertionError as mismatch:
                different = [key for key in model if row.get(key) != model[key]]
                raise AssertionError(f"Replay mismatch on {model['route']} with {model['source']}: "
                                     f"{different}") from mismatch
        stats = dict(profiles=len(refs), direct_profiles=len(direct), compact_profiles=len(compact),
                     completed_targets=sum(r['complete'] for r in refs),
                     forward_pairs=sum(len(r['forward']) for r in refs), exhaustive=exhaustive())
    report = dict(successful=True, routes=ids, route_steps={r['id']: r['steps'] for r in routes},
                  replay=stats, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/exact-one-reverse-routes-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(stats, flush=True)


if __name__ == '__main__':
    main()
