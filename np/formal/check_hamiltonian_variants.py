"""Independent exact per-cycle rotation/reversal fibers for matrix variants."""
import json
from collections import Counter
from itertools import product

from check_hamiltonian import _bits, _code, _order, _positions, _samples, _prefix_bits
from np.graphs import Graph, brute_cycles, canonical_cycle
from np.hamiltonian import cycle_to_cnf
from np.reductions import count_factor, encode_with_tag, decode_with_tag
from np.counting_contracts import registry_factor
from np.registry import registry
from np.solvers import models


def _target_order(cycle, tag, directed, root):
    phase, k = (0, tag) if directed else ((tag, 0) if root else divmod(tag, len(cycle)))
    oriented = cycle[:1]+cycle[:0:-1] if phase else cycle
    return oriented[-k:]+oriented[:-k] if k else oriented


def replay_fixtures(run):
    """Keep every mask, root, and code check in a bounded Lean process."""
    output = []
    for n in range(5):
        for directed in (0, 1):
            positions = n * (n - 1) // (1 if directed else 2)
            masks = 3 if n == 4 else 1 << positions
            for start in range(0, masks, 8):
                batch = min(8, masks - start)
                output.append(run('env', 'lean', '-j', '1', '--run', 'HamiltonianVariantFixtures.lean',
                                  str(n), str(directed), str(start), str(batch), timeout=300))
    return ''.join(output)


def check_fixtures(output):
    entries = registry()['implementations']
    seen = set()
    source_values = target_values = product_values = reconstructed = 0
    strict_profiles = exact_profiles = full_targets = sampled_targets = 0
    for line in output.splitlines():
        row = json.loads(line)
        n, directed, root, mask = (row[k] for k in ('n', 'directed', 'root', 'mask'))
        key = n, directed, root, mask
        if row['kind'] != 'variant' or key in seen:
            raise AssertionError('unknown/duplicate Hamiltonian variant profile')
        seen.add(key)
        g = Graph(n, tuple(e for i, e in enumerate(_positions(n, directed)) if mask & (1 << i)), directed)
        small = n < (2 if directed else 3)
        factor = 1 if small else (1 if root else n) if directed else (2 if root else 2*n)
        if (row['factor'], row['three_factor']) != (factor, factor) or factor < 1:
            raise AssertionError('Hamiltonian uniform-factor program mismatch')
        reductions = (cycle_to_cnf(g, root=root, canonical_orientation=False),
                      cycle_to_cnf(g, root=root, canonical_orientation=False, width_three=True))
        exact = cycle_to_cnf(g)
        sources = set(brute_cycles(g, max_vertices=4))
        if factor > 1 and sources:
            strict_profiles += 1
            if sum(map(len, reductions[0].target.clauses)) >= sum(map(len, exact.target.clauses)):
                raise AssertionError('division variant is not smaller than its same-source exact comparator')
        elif factor == 1 and sources:
            exact_profiles += 1
        for prefix, r in zip(('', 'three_'), reductions):
            if (row[prefix+'nvars'], tuple(map(tuple, row[prefix+'rows']))) != (r.target.nvars, r.target.clauses):
                raise AssertionError('Hamiltonian variant clauses disagree with Python')
            if count_factor(r) != factor:
                raise AssertionError('runtime Hamiltonian count contract differs from Lean')
            entry = next(e for e in entries if e['function'] == 'cycle_to_cnf'
                and e['source'] == r.source_id and e['target'] == r.target_id
                and e.get('options', {}).get('root', True) == root
                and (directed or not e.get('options', {}).get('canonical_orientation', True)))
            if entry['counting'] != r.counting or registry_factor(entry, g) != factor:
                raise AssertionError('registered Hamiltonian count program differs from Lean')
        if [v['u'] for v in row['source']] != list(range(n**n)):
            raise AssertionError('Hamiltonian variant source inventory incomplete')
        images = [set(), set()]
        for v in row['source']:
            cycle = _order(n, v['u'])
            if tuple(v['order']) != cycle or v['accepted'] != (cycle in sources):
                raise AssertionError('Hamiltonian variant canonical source mismatch')
            if cycle in sources:
                if [x['tag'] for x in v['images']] != list(range(factor)):
                    raise AssertionError('source/rotation/orientation tag inventory incomplete')
                for x in v['images']:
                    tag = x['tag']
                    order = _target_order(cycle, tag, directed, root)
                    raw = tuple(vertex == order[p] for vertex in range(n) for p in range(n))
                    expected = (_code(raw), _code(_prefix_bits(reductions[0].target, raw)))
                    if (x['image'], x['image3']) != expected or (tuple(x['back']), x['back_tag'], tuple(x['back3']), x['back_tag3']) != (
                            cycle, tag, cycle, tag):
                        raise AssertionError('source/tag Hamiltonian inverse mismatch')
                    for j, r in enumerate(reductions):
                        assignment = _bits(expected[j], r.target.nvars)
                        if not r.target.accepts(assignment):
                            raise AssertionError('source/tag encoder produced an invalid ordinary target')
                        if (encode_with_tag(r, cycle, tag) != assignment
                                or decode_with_tag(r, assignment) != (cycle, tag)):
                            raise AssertionError('runtime Hamiltonian product codec differs from Lean')
                        images[j].add(expected[j])
                    product_values += 2
            source_values += 1
        for j, (field, r, inline) in enumerate(zip(('target', 'three'), reductions, (False, True))):
            values = row[field]
            ids = [v['u'] for v in values]
            if len(ids) != len(set(ids)) or set(ids) != set(_samples(n, reductions[0].target, inline)):
                raise AssertionError('Hamiltonian variant target inventory incomplete')
            full_targets += n <= 3
            sampled_targets += n > 3
            target_models = {_code(w) for w in models(r.target)}
            if images[j] != target_models or len(target_models) != factor*len(sources):
                raise AssertionError('complete #SAT/model product differs from the canonical cycle count')
            fibers, tag_pairs, accepted_ids = Counter(), set(), set()
            for v in values:
                u = v['u']
                a = _bits(u, r.target.nvars)
                accepted = r.target.accepts(a)
                if v['accepted'] != accepted:
                    raise AssertionError('Hamiltonian variant Boolean evaluation mismatch')
                if accepted:
                    accepted_ids.add(u)
                    order = tuple(next(vertex for vertex in range(n) if a[vertex*n+p]) for p in range(n))
                    k = order.index(0)
                    rooted = order[k:]+order[:k]
                    phase = int(not directed and rooted[1] > rooted[-1])
                    cycle = canonical_cycle(order, directed=directed)
                    tag = (0 if root else k) if directed else phase if root else phase*n+k
                    if (tuple(v['source']), v['tag'], v['back']) != (cycle, tag, u) or r.decode(a) != cycle:
                        raise AssertionError('ordinary target/source/tag inverse mismatch')
                    if decode_with_tag(r, a) != (cycle, tag) or encode_with_tag(r, cycle, tag) != a:
                        raise AssertionError('runtime Hamiltonian target inverse differs from Lean')
                    fibers[cycle] += 1
                    tag_pairs.add((cycle, tag))
                    reconstructed += 1
                target_values += 1
            if accepted_ids != target_models or dict(fibers) != {p: factor for p in sources} or tag_pairs != set(product(sources, range(factor))):
                raise AssertionError('Hamiltonian per-source uniform fibers are incomplete')
    expected = {(n, d, r, m) for n in range(4) for d in (False, True)
                for r in (False, True) for m in range(2**len(_positions(n, d)))}
    for d in (False, True):
        positions = _positions(4, d)
        cycle = sum(1 << i for i, (u, v) in enumerate(positions) if v == (u+1) % 4 or (not d and u == (v+1) % 4))
        expected |= {(4, d, r, m) for r in (False, True) for m in (0, 2**len(positions)-1, cycle)}
    if seen != expected or strict_profiles == 0 or exact_profiles == 0:
        raise AssertionError('Hamiltonian variant boundary/comparator coverage incomplete')
    return dict(profiles=len(seen), source_valuations=source_values, target_valuations=target_values,
                product_witnesses=product_values, reconstructed_models=reconstructed,
                strict_positive_profiles=strict_profiles, exact_positive_profiles=exact_profiles,
                full_target_profiles=full_targets, sampled_target_profiles=sampled_targets)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions
    two = lambda r: (r['n'], r['directed'], r['root'], r['mask']) == (2, True, False, 3)
    empty = lambda r: (r['n'], r['directed'], r['root'], r['mask']) == (0, False, False, 0)

    def wrong_tag(r):
        next(v for v in r['target'] if v['accepted'])['tag'] ^= 1

    def wrong_image(r):
        next(v for v in r['source'] if v['accepted'])['images'][1]['image3'] ^= 1

    def missing_tag(r):
        next(v for v in r['source'] if v['accepted'])['images'].pop()

    return reject_corruptions(output, check_fixtures, [
        ('wrong-unrooted-factor', two, lambda r: r.update(factor=3)),
        ('wrong-target-orbit-tag', two, wrong_tag), ('wrong-compiled-source-tag-image', two, wrong_image),
        ('missing-source-tag', two, missing_tag), ('missing-target-valuation', two, lambda r: r['target'].pop()),
        ('zero-small-graph-factor', empty, lambda r: r.update(factor=0))])
