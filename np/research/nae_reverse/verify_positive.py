"""Audit both positive NAE compilers and their registered compositions."""

import json
from itertools import product
from pathlib import Path

from np.families.boolean import TripleFormula
from np.formal.check_csp_routes import normalize
from np.formal.check_numeric_ilp import strict_equal
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, recover_count
from np.registry import build_reduction, registry
from np.research.exact_one_reverse.verify import expected
from np.research.lean_checked_replay import checked_build
from np.research.triples.verify import packet, samples as triple_samples
from np.routing import build_route, route_registry
from np.transforms.boolean import nae_positive_shape

from .positive_routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, generate, selected, selected_counted
from .routes import RAW
from .verify import code, samples, words, world_size


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'PositiveNaeRows.clean_accepts', 'PositiveNaeRows.shape_semantics', 'PositiveNaeDense.output_positive',
    'PositiveNaeDense.lift_decode', 'PositiveNaeWitnesses.tape_semantics', 'PositiveNaeWitnesses.live_equiv',
    'PositiveNaeWitnesses.exact', 'PositiveNaeWitnesses.target_size',
))
BOUNDS = tuple('NPFormal.PositiveNaeAnchor.' + name for name in (
    'phase_semantics', 'phase_word', 'opposite_pins_need_five', 'phase_minimum', 'clique_unsat',
))


def counted_profile(row, source):
    built = build_route(row['id'], source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built) == 2
    forward = []
    images = {}
    for word in words(source):
        first = built.encode(word)
        assert not first[0]
        for tag, image in enumerate((first, tuple(not bit for bit in first))):
            assert target.accepts(image) and built.decode(image) == word
            assert image not in images and tag == int(image[0])
            images[image] = (word, tag)
            forward.append([code(source, word), tag, code(target, image),
                            code(source, built.decode(image)), int(image[0])])
    capacity = world_size(target)
    complete = capacity <= 256
    reverse = []
    if complete:
        found = set(words(target))
        assert set(images) == found and recover_count(built, len(found)) == len(forward) // 2
        reverse = [[code(target, image), code(source, images[image][0]), images[image][1],
                    code(target, image)] for image in found]
    return dict(route=row['id'], source=packet(source), target=packet(target),
                factors=[2 if s in RAW else 1 for s in row['steps']],
                source_worlds=world_size(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=sorted(forward), reverse=sorted(reverse))


def small_sources(kind):
    for n in range(4):
        labels = tuple(i for i in range(-n, n + 1) if i)
        rows = list(product(labels, repeat=3))
        yield TripleFormula(n, (), kind)
        for row in rows:
            yield TripleFormula(n, (row,), kind)
        if n <= 2:
            for left, right in product(rows, repeat=2):
                yield TripleFormula(n, (left, right), kind)


def exhaustive():
    stats = dict(profiles=0, zero_counts=0, forward_pairs=0, contradiction=0, copy=0, frame=0)
    for identifier, (kind, *_rest) in STEPS.items():
        for source in small_sources(kind):
            built = build_reduction(identifier, source)
            clean, bad, neg, binary = nae_positive_shape(source)
            expected_size = ((5, 10) if bad else (source.nvars, len(clean)) if not (neg or binary) else
                             (source.nvars + len(neg) + 4, 9 + 2 * len(neg) + binary + len(clean)))
            assert (built.target.nvars, len(built.target.clauses)) == expected_size
            source_models, target_models = set(words(source)), set(words(built.target))
            assert {built.encode(w) for w in source_models} == target_models
            assert {built.decode(w) for w in target_models} == source_models
            assert all(built.decode(built.encode(w)) == w for w in source_models)
            assert all(built.encode(built.decode(w)) == w for w in target_models)
            stats['profiles'] += 1
            stats['zero_counts'] += not source_models
            stats['forward_pairs'] += len(source_models)
            stats['contradiction' if bad else 'frame' if neg or binary else 'copy'] += 1
    simple = CNF(2, ((1, 2),))
    plain = build_route('C10-sat-normalized-positive-nae-3sat', simple)
    divided = build_route('C25-factor-sat-positive-nae-3sat', simple)
    a, b = len(set(words(plain.target))), len(set(words(divided.target)))
    assert plain.target.clauses == divided.target.clauses and (a, b) == (3, 6)
    assert recover_count(divided, b) == a
    return stats | {'strict_example': [a, b]}


def main():
    memory = limit_memory(1450)
    data, catalogue = registry(), route_registry()
    module, (imports, setup, ordinary, counted), declarations, ids = generate(data, catalogue)
    exact_routes, counted_routes = selected(catalogue), selected_counted(catalogue)
    names = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
                                 for suffix in ('', '_factor', '_witnesses'))]
    local = ('triples', 'color_tables', 'maxsat', 'steiner', 'cuts', 'quadratic', 'pseudo_boolean',
             'set_cover_ilp', 'dominating_set', 'graph_deletion', 'exact_one_reverse')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(ROOT / 'research' / p for p in local)),
        inputs=('research/nae_reverse/verify_positive.py', 'research/nae_reverse/positive_routes.py'),
        receipts=('results/nae-reverse-routes-lean.json', 'results/exact-one-positive-index-lean.json'),
        namespace=NAMESPACE, generated=module, declarations=names,
    ) as (replay, metadata):
        def replay_groups(calls):
            for start in range(0, len(calls), 6):
                group = [*setup, *calls[start:start+6]]
                yield from replay(imports, group, len(group))

        entries = {entry['id']: entry for entry in data['implementations']}
        direct = [expected(k, source, [k], entries[k]) for k,(kind,*_) in STEPS.items()
                  for source in triple_samples(kind, True)]
        exact_models = [expected(r['id'], source, r['steps']) for r in exact_routes for source in samples(r['source'])]
        counted_models = [counted_profile(r, source) for r in counted_routes for source in samples(r['source'])]
        stats = {}
        for key, calls, reference in (('exact', ordinary, [*exact_models,*direct]),
                                      ('factor_two', counted, counted_models)):
            for observed, model in zip(replay_groups(calls), reference, strict=True):
                normalized = normalize(observed)
                try:
                    strict_equal(normalized, model)
                except AssertionError as mismatch:
                    keys = [k for k in model if normalized.get(k) != model[k]]
                    raise AssertionError(f"{model['route']} with {model['source']}: {keys}") from mismatch
            stats[key] = dict(profiles=len(reference), completed_targets=sum(r['complete'] for r in reference),
                              forward_pairs=sum(len(r['forward']) for r in reference))
        stats['direct_profiles'] = len(direct)
        stats['exhaustive'] = exhaustive()
    report = dict(successful=True, routes=ids, route_steps={r['id']: r['steps'] for r in exact_routes},
                  counted_routes=[r['id'] for r in counted_routes],
                  counted_steps={r['id']: r['steps'] for r in counted_routes},
                  replay=stats, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/nae-positive-routes-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8',
    )
    print(stats, flush=True)


if __name__ == '__main__':
    main()
