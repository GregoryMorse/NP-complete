"""Independent native-cycle refinement of H02 and its two-port obstructions."""
import json
from functools import lru_cache
from itertools import product

from check_hamiltonian import _order, _positions
from np.graphs import Graph, brute_cycles, cycles
from np.hamiltonian import directed_to_undirected
from np.verify import audit_witnesses


def _code(order):
    return sum(v*len(order)**i for i, v in enumerate(order))


@lru_cache(maxsize=None)
def _samples(n):
    if n < 2:
        return (0,)
    if n == 2:
        return tuple(range(6**6))
    codes = {0}
    for p in product(range(n), repeat=n):
        order = tuple(3*v+r for v in p for r in range(3))
        codes.add(_code(order))
        if len(set(p)) != n:
            continue
        for a in range(3*n):
            for b in range(a+1, 3*n):
                q = list(order)
                q[a], q[b] = q[b], q[a]
                codes.add(_code(q))
        for k in range(3*n):
            codes.add(_code(order[k:]+order[:k]))
        for mask in range(2**n):
            codes.add(_code(tuple(3*v+(2-r if mask & (1 << i) else r)
                                 for i, v in enumerate(p) for r in range(3))))
    return tuple(sorted(codes))


def check_fixtures(output):
    profiles, guards = set(), set()
    source_values = target_values = source_models = target_models = codec_products = 0
    full_targets = sampled_targets = positive = negative = edges_checked = guard_values = 0
    for line in output.splitlines():
        row = json.loads(line)
        if row['kind'] == 'split':
            n, mask = row['n'], row['mask']
            if (n, mask) in profiles:
                raise AssertionError('duplicate H02 profile')
            profiles.add((n, mask))
            graph = Graph(n, tuple(e for i, e in enumerate(_positions(n, True)) if mask & (1 << i)))
            r = directed_to_undirected(graph)
            if (row['target_n'], tuple(map(tuple, row['target_edges']))) != (r.target.nvertices, r.target.edges):
                raise AssertionError('H02 target graph differs from Lean')
            if (r.target.nvertices, len(r.target.edges)) != ((0, 0) if n < 2 else (3*n, 2*n+len(graph.edges))):
                raise AssertionError('H02 destination parameter formula mismatch')
            edges_checked += len(r.target.edges)
            originals = set(brute_cycles(graph))
            targets = set(cycles(r.target))
            if r.target.nvertices <= 6 and targets != set(brute_cycles(r.target)):
                raise AssertionError('tiny native target oracle differs from full permutation enumeration')
            audit_witnesses(r, originals, targets)
            positive += bool(originals)
            negative += not originals
            if [v['u'] for v in row['source']] != list(range(n**n)):
                raise AssertionError('H02 source inventory incomplete')
            images = set()
            for value in row['source']:
                p = _order(n, value['u'])
                if tuple(value['order']) != p or value['accepted'] != (p in originals):
                    raise AssertionError('H02 ordinary source semantics mismatch')
                if p in originals:
                    image = tuple(v for u in p for v in (3*u, 3*u+1, 3*u+2))
                    if (tuple(value['image']), tuple(value['back'])) != (image, p):
                        raise AssertionError('H02 source/image inverse mismatch')
                    if r.encode(p) != image or r.decode(image) != p:
                        raise AssertionError('H02 runtime source inverse differs from Lean')
                    images.add(image)
                    source_models += 1
                    codec_products += 1
                source_values += 1
            if images != targets:
                raise AssertionError('H02 complete native target count differs from source expansion')
            ids = [v['u'] for v in row['target']]
            if len(ids) != len(set(ids)) or set(ids) != set(_samples(n)):
                raise AssertionError('H02 target inventory incomplete')
            full_targets += n <= 2
            sampled_targets += n > 2
            accepted_ids = set()
            for value in row['target']:
                p = _order(r.target.nvertices, value['u'])
                accepted = r.target.accepts(p)
                if tuple(value['order']) != p or value['accepted'] != accepted:
                    raise AssertionError('H02 ordinary target semantics mismatch')
                if accepted:
                    accepted_ids.add(p)
                    source = tuple(p[i]//3 for i in range(0, len(p), 3))
                    if (tuple(value['source']), tuple(value['back'])) != (source, p):
                        raise AssertionError('H02 target/source inverse mismatch')
                    if r.decode(p) != source or r.encode(source) != p:
                        raise AssertionError('H02 runtime target inverse differs from Lean')
                    target_models += 1
                target_values += 1
            if accepted_ids != targets:
                raise AssertionError('H02 sampled target inventory omits a native model')
        elif row['kind'] == 'two-port':
            linked, n = row['linked'], row['n']
            if type(linked) is not bool or linked in guards:
                raise AssertionError('duplicate/invalid two-port template case')
            guards.add(linked)
            arcs = ((0, 1), (0, 2), (1, 0), (2, 0)) if linked else ((0, 1), (1, 0))
            if n != (3 if linked else 2) or tuple(map(tuple, row['source_arcs'])) != arcs:
                raise AssertionError('two-port obstruction source changed')
            graph = Graph(n, arcs)
            target = Graph(2*n, (tuple((2*u, 2*u+1) for u in range(n)) if linked else ())
                           + tuple((2*u+1, 2*v) for u, v in arcs), False)
            source_count, target_count = len(list(brute_cycles(graph))), len(list(brute_cycles(target)))
            if (tuple(map(tuple, row['target_edges'])), row['source_count'], row['target_count']) != (
                    target.edges, source_count, target_count):
                raise AssertionError('two-port counterexample graph/count mismatch')
            if (source_count, target_count) != ((0, 1) if linked else (1, 0)):
                raise AssertionError('two-port map must fail decision equivalence')
            guard_values += n**n+(2*n)**(2*n)
        else:
            raise AssertionError('unknown H02 fixture kind')
    expected = {(n, mask) for n in range(4) for mask in range(2**len(_positions(n, True)))}
    positions = _positions(4, True)
    cycle = sum(1 << i for i, (u, v) in enumerate(positions) if v == (u+1) % 4)
    expected |= {(4, mask) for mask in (0, 2**len(positions)-1, cycle)}
    if profiles != expected or guards != {False, True} or not positive or not negative:
        raise AssertionError('H02 graph/obstruction coverage incomplete')
    return dict(profiles=len(profiles), source_valuations=source_values, target_valuations=target_values,
        source_models=source_models, target_models=target_models, codec_products=codec_products,
        full_target_profiles=full_targets, sampled_target_profiles=sampled_targets,
        positive_profiles=positive, negative_profiles=negative, target_edges_checked=edges_checked,
        obstruction_profiles=len(guards), obstruction_counted_functions=guard_values)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions
    cycle = lambda r: r['kind'] == 'split' and (r['n'], r['mask']) == (2, 3)
    guard = lambda r: r['kind'] == 'two-port' and r['linked']

    def wrong_encoder(row):
        next(v for v in row['source'] if v['accepted'])['image'][1] = 2

    def wrong_decoder(row):
        next(v for v in row['target'] if v['accepted'])['source'][1] = 0

    return reject_corruptions(output, check_fixtures, [
        ('wrong-split-order', cycle, lambda r: r.update(target_n=5)),
        ('missing-forced-edge', cycle, lambda r: r['target_edges'].pop(0)),
        ('wrong-expansion-map', cycle, wrong_encoder), ('wrong-contraction-map', cycle, wrong_decoder),
        ('missing-source-order', cycle, lambda r: r['source'].pop()),
        ('missing-target-order', cycle, lambda r: r['target'].pop()),
        ('two-port-false-positive-erased', guard, lambda r: r.update(target_count=0))])
