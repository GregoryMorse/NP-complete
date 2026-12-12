"""Replay the SAT-to-NAE exact and uniform implementations and their routes."""

import json
from itertools import product
from math import prod
from pathlib import Path

from np.families.color_lists import ListColoring3, Precoloring3, color_lists
from np.formal.check_csp_routes import accepted, normalize, render, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import build_reduction, registry
from np.research.color_tables.verify import ORDINARY, source_words
from np.research.lean_checked_replay import checked_build
from np.research.maxsat.verify import samples as base_samples
from np.research.triples.verify import packet, samples as triple_samples
from np.research.triples.routes import KINDS
from np.routing import build_route, route_registry
from np.transforms.boolean import sat_to_nae

from .compact import compact_sat_to_nae, tag_raw_nae
from .routes import EXACT, IMPORTS, NAMESPACE, PROBE_IMPORTS, RAW, generate, selected, selected_counted


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = tuple('NPFormal.' + name for name in (
    'NaeTape.relative_preserves', 'NaeTape.tape_iff', 'NaeEmission.pack_semantics',
    'NaeWitnesses.build_tag', 'NaeWitnesses.build_decode', 'NaeWitnesses.recover_word',
    'NaeWitnesses.normalized', 'NaeWitnesses.normalizedThree',
    'NaeWitnesses.counted', 'NaeWitnesses.countedThree', 'NaeSizes.parameters',
    'NaeSizes.raw_factor',
))
BOUNDS = ('NPFormal.NaeSizes.terminal_saves',)
COLOR_SOURCES = (ListColoring3, Precoloring3)


def samples(domain, direct=False):
    if domain in KINDS:
        return triple_samples(domain)
    if domain in ORDINARY:
        return ORDINARY[domain]
    return base_samples(domain, direct)


def words(instance):
    if isinstance(instance, COLOR_SOURCES):
        return source_words(instance)
    return accepted(instance)


def world_size(instance):
    if isinstance(instance, COLOR_SOURCES):
        return prod(map(len, color_lists(instance)))
    return world_count(instance)


def code(instance, word):
    if isinstance(instance, COLOR_SOURCES):
        return list(word)
    return render(instance, word)


def expected(identifier, source, steps, normalized, entry=None, compact_kind=None):
    if compact_kind is not None:
        built = compact_sat_to_nae(source, source_id=compact_kind, normalized=normalized)
    elif entry is not None:
        built = build_reduction(identifier, source)
        params = evaluate_formula(formula_spec(entry), entry, source)
        assert params == predict_parameters(entry, source) == built.target.parameters
    else:
        built = build_route(identifier, source)
    if not normalized:
        built = tag_raw_nae(built)
    target = built.target
    factor = 1 if normalized else 2
    assert target.size == built.predicted_size and count_factor(built) == factor
    factors = [1] * (len(steps) - 1) + [factor]
    forward = []
    for word in words(source):
        for tag in range(factor):
            image = encode_with_tag(built, word, tag)
            back, recovered = decode_with_tag(built, image)
            assert (back, recovered) == (word, tag)
            source_code, dest_code = code(source, word), code(target, image)
            forward.append([source_code, dest_code, source_code] if normalized else
                           [source_code, tag, dest_code, source_code, recovered])
    assert len({line[1 if normalized else 2] for line in forward}) == len(forward)
    capacity = world_size(target)
    complete = capacity <= 256
    reverse = []
    if complete:
        for image in words(target):
            back, tag = decode_with_tag(built, image)
            assert encode_with_tag(built, back, tag) == image
            src_code, dest_code = code(source, back), code(target, image)
            reverse.append([dest_code, src_code, dest_code] if normalized else
                           [dest_code, src_code, tag, dest_code])
        if normalized:
            target_map = [[target_code, source_code, target_code] for source_code,target_code,_ in forward]
        else:
            target_map = [[target_code, source_code, tag, target_code]
                          for source_code,tag,target_code,_,_ in forward]
        assert sorted(target_map) == sorted(reverse)
        assert recover_count(built, len(reverse)) == len(forward) // factor
    return dict(route=identifier, source=packet(source), target=packet(target), factors=factors,
                source_worlds=world_size(source), target_worlds=capacity if complete else 0,
                complete=complete, forward=sorted(forward), reverse=sorted(reverse))


def exhaustive():
    cases = []
    for n in range(3):
        alphabet = tuple(i for i in range(-n,n+1) if i)
        rows = [r for width in range(5) for r in product(alphabet, repeat=width)]
        cases.extend(CNF(n,(r,)) for r in rows)
        short = [r for r in rows if len(r) <= 2]
        cases.extend(CNF(n,(r,s)) for r,s in product(short, repeat=2))
        cases.append(CNF(n,()))
    full = tuple(product((1,-1),(2,-2),(3,-3)))
    cases.extend(CNF(3,tuple(c for i,c in enumerate(full) if mask & (1 << i))) for mask in range(256))
    stats = dict(profiles=len(cases), forward_pairs=0, completed_profiles=0,
                 zero_counts=0, shrinking=0, variable_savings=0, triple_savings=0)
    for f in cases:
        originals = set(accepted(f))
        old = sat_to_nae(f)
        for compact, builder in ((False,sat_to_nae),(True,compact_sat_to_nae)):
            exact = builder(f)
            raw = tag_raw_nae(builder(f, normalized=False))
            edges = set()
            for w in originals:
                plain = exact.encode(w)
                assert exact.target.accepts(plain)
                assert plain == encode_with_tag(raw,w,0)
                for tag in (0,1):
                    image = encode_with_tag(raw,w,tag)
                    assert decode_with_tag(raw,image) == (w,tag)
                    edges.add(image)
                assert exact.decode(plain) == w
            assert len(edges) == 2*len(originals)
            assert raw.target.clauses == exact.target.clauses
            if world_count(raw.target) <= 512:
                assert set(accepted(raw.target)) == edges
                assert set(accepted(exact.target)) == {w for w in edges if not w[0]}
                stats['completed_profiles'] += 1
            if compact:
                save = 0 if any(not c for c in f.clauses) else sum(len(c)>=2 for c in f.clauses)
                assert old.target.nvars - exact.target.nvars == save
                assert len(old.target.clauses) - len(exact.target.clauses) == 3*save
                stats['shrinking'] += save>0
                stats['variable_savings'] += save
                stats['triple_savings'] += 3*save
            stats['forward_pairs'] += len(edges)
        stats['zero_counts'] += not originals
    assert stats['shrinking']>0 and stats['zero_counts']>0
    return stats


def main():
    memory = limit_memory(1450)
    data, catalogue = registry(), route_registry()
    module, (imports, setup, ordinary, counted), declarations, ids = generate(data, catalogue)
    exact_routes, raw_routes = selected(catalogue), selected_counted(catalogue)
    names = [*BRIDGES, *BOUNDS, *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
                                 for suffix in ('', '_factor', '_witnesses'))]
    local = ('triples', 'color_tables', 'maxsat', 'steiner', 'cuts', 'quadratic', 'pseudo_boolean',
             'set_cover_ilp', 'dominating_set', 'graph_deletion')
    with checked_build(
        ROOT, modules=(*IMPORTS, *PROBE_IMPORTS), local_roots=(HERE, *(ROOT / 'research' / p for p in local)),
        inputs=('research/nae_reverse/verify.py', 'research/nae_reverse/routes.py',
                'research/nae_reverse/compact.py', 'transforms/boolean.py',
                'families/boolean.py', 'families/boolean_gadgets.py','encodings/boolean_sizes.py'),
        receipts=('results/triple-routes-lean.json',),
        namespace=NAMESPACE, generated=module, declarations=names,
    ) as (replay, metadata):
        def replay_groups(calls):
            output = []
            for start in range(0,len(calls),8):
                group = [*setup,*calls[start:start+8]]
                output.extend(replay(imports,group,len(group)))
            return output

        observed_exact = replay_groups(ordinary)
        observed_raw = replay_groups(counted)
        entries = {entry['id']: entry for entry in data['implementations']}
        stats = {}
        for exact, route_rows, probes, steps in ((True,exact_routes,observed_exact,EXACT),
                                                (False,raw_routes,observed_raw,RAW)):
            refs = [expected(r['id'],p,r['steps'],exact) for r in route_rows for p in samples(r['source'])]
            reference = [expected(k,p,[k],exact,entries[k]) for k,(source,*_) in steps.items()
                         for p in samples(source,True)]
            compact = [expected(k.replace('B03','compact',1),p,[k],exact,compact_kind=source)
                       for k,(source,*_) in steps.items() for p in samples(source,True)]
            refs.extend([*reference,*compact])
            for row, model in zip(probes, refs, strict=True):
                try:
                    strict_equal(normalize(row), model)
                except AssertionError as mismatch:
                    different = [key for key in model if row.get(key) != model[key]]
                    raise AssertionError(f"Replay mismatch on {model['route']} with {model['source']}: "
                                         f"{different}") from mismatch
            stats['exact' if exact else 'factor_two'] = dict(profiles=len(refs),
                direct_profiles=len(reference), compact_profiles=len(compact),
                completed_targets=sum(r['complete'] for r in refs),
                forward_pairs=sum(len(r['forward']) for r in refs))
        stats['exhaustive'] = exhaustive()
    report = dict(successful=True, routes=ids, route_steps={r['id']: r['steps'] for r in exact_routes},
                  counted_routes=[r['id'] for r in raw_routes],
                  counted_steps={r['id']: r['steps'] for r in raw_routes},
                  replay=stats, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / 'results/nae-reverse-routes-lean.json').write_text(
        json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
