"""Independent free-involution, cyclic/dihedral and bidirected witness checks."""
import json
from collections import Counter, defaultdict
from itertools import permutations, product

from check_hamiltonian import _order, _positions
from np.graphs import Graph, brute_cycles, canonical_cycle
from np.hamiltonian import undirected_to_directed
from np.reductions import count_factor, encode_with_tag, decode_with_tag
from np.counting_contracts import registry_factor
from np.registry import registry


def check_fixtures(output):
    native_entry = next(e for e in registry()['implementations'] if e['id'] == 'H04D')
    generic, orbits, native, guards = set(), set(), set(), set()
    rotation_images, reversal_images, dihedral_images = defaultdict(set), defaultdict(set), defaultdict(set)
    worlds = products_checked = valid_profiles = rotation_values = reversal_values = dihedral_values = 0
    source_values = target_values = source_models = target_models = native_products = native_positive = 0
    aggregate_counterexample = False
    for line in output.splitlines():
        row = json.loads(line)
        if row['kind'] == 'involution':
            n, fcode, mask = row['n'], row['fcode'], row['mask']
            key = n, fcode, mask
            if key in generic:
                raise AssertionError('duplicate involution profile')
            generic.add(key)
            f = _order(n, fcode)
            canonical = lambda i: bool(mask & (1 << i))
            inv = all(f[f[i]] == i for i in range(n))
            toggle = all(canonical(f[i]) != canonical(i) for i in range(n))
            if (row['involutive'], row['toggle']) != (inv, toggle):
                raise AssertionError('free-involution hypothesis check mismatch')
            if [v['i'] for v in row['worlds']] != list(range(n)):
                raise AssertionError('involution world inventory incomplete')
            images = set()
            for v in row['worlds']:
                i = v['i']
                if (v['flip'], v['twice'], v['canonical'], v['flip_canonical']) != (
                        f[i], f[f[i]], canonical(i), canonical(f[i])):
                    raise AssertionError('involution predicate/world evaluation mismatch')
                if inv and toggle:
                    normal, tag = (i, False) if canonical(i) else (f[i], True)
                    if (v['normal'], v['tag'], v['back']) != (normal, tag, i):
                        raise AssertionError('involution canonical/tag inverse mismatch')
                    images.add((normal, tag))
                elif any(k in v for k in ('normal', 'tag', 'back')):
                    raise AssertionError('codec applied without the free-involution premises')
                worlds += 1
            expected = set(product((i for i in range(n) if canonical(i)), (False, True))) if inv and toggle else set()
            products_seen = set()
            for v in row['products']:
                normal, tag = v['normal'], v['tag']
                if (normal, tag) not in expected or (normal, tag) in products_seen:
                    raise AssertionError('invalid/duplicate canonical-tag product witness')
                products_seen.add((normal, tag))
                if (v['world'], v['back_normal'], v['back_tag']) != (f[normal] if tag else normal, normal, tag):
                    raise AssertionError('canonical-tag product inverse mismatch')
                products_checked += 1
            if products_seen != expected or (inv and toggle and images != expected):
                raise AssertionError('canonical/tag product is not exhaustive')
            valid_profiles += inv and toggle
            if key == (2, 2, 1):
                if not inv or toggle or n != 2*sum(canonical(i) for i in range(n)):
                    raise AssertionError('equal aggregate counts cannot replace the free-involution premise')
                aggregate_counterexample = True
        elif row['kind'] == 'orbit':
            n, u, p = row['n'], row['u'], tuple(row['order'])
            if (n, p) in orbits or p != _order(n, u) or sorted(p) != list(range(n)):
                raise AssertionError('invalid/duplicate cyclic permutation')
            orbits.add((n, p))
            k = p.index(0)
            normal = p[k:]+p[:k]
            reverse = p[:1]+p[:0:-1]
            if (tuple(row['rotation_normal']), row['rotation_tag'], tuple(row['rotation_back']), tuple(row['reverse'])) != (
                    normal, k, p, reverse):
                raise AssertionError('rotation/opposite coordinate codec mismatch')
            rotation_images[n].add((normal, k))
            rotation_values += 1
            if n >= 3:
                phase = normal[1] > normal[-1]
                canonical = canonical_cycle(p, directed=False)
                if (tuple(row['dihedral_normal']), row['dihedral_tag'], tuple(row['dihedral_back'])) != (
                        canonical, int(phase)*n+k, p):
                    raise AssertionError('dihedral tag must encode one reversal and one rotation')
                dihedral_images[n].add((canonical, int(phase)*n+k))
                dihedral_values += 1
                if p[0] == 0:
                    if (tuple(row['reversal_normal']), row['reversal_tag'], tuple(row['reversal_back'])) != (
                            canonical, phase, p):
                        raise AssertionError('rooted reversal codec mismatch')
                    reversal_images[n].add((canonical, phase))
                    reversal_values += 1
        elif row['kind'] == 'bidirected':
            n, mask = row['n'], row['mask']
            if (n, mask) in native:
                raise AssertionError('duplicate bidirected graph')
            native.add((n, mask))
            g = Graph(n, tuple(e for i, e in enumerate(_positions(n, False)) if mask & (1 << i)), False)
            r = undirected_to_directed(g)
            if (count_factor(r) != 2 or registry_factor(native_entry, g) != 2
                    or native_entry['counting'] != r.counting):
                raise AssertionError('runtime bidirected count contract differs from Lean')
            source_arcs = tuple((u, v) for u, neighbors in enumerate(g.adjacency) for v in neighbors)
            if tuple(map(tuple, row['edges'])) != g.edges or tuple(map(tuple, row['source_arcs'])) != source_arcs:
                raise AssertionError('symmetric edge/arc enumeration mismatch')
            if len(source_arcs) != 2*len(g.edges):
                raise AssertionError('symmetric nonloop arc count is not twice edge count')
            if (row['target_n'], tuple(map(tuple, row['target_arcs']))) != (r.target.nvertices, r.target.edges):
                raise AssertionError('bidirected target disagrees with Python or its small-graph shortcut')
            sources = set(brute_cycles(g, max_vertices=4))
            targets = set(brute_cycles(r.target, max_vertices=4))
            if len(targets) != 2*len(sources):
                raise AssertionError('bidirected #Hamiltonian factor is not exactly two')
            native_positive += bool(sources)
            if [v['u'] for v in row['source']] != list(range(n**n)):
                raise AssertionError('bidirected source function inventory incomplete')
            images = set()
            for v in row['source']:
                p = _order(n, v['u'])
                if tuple(v['order']) != p or v['accepted'] != (p in sources):
                    raise AssertionError('bidirected canonical source semantics mismatch')
                if p in sources:
                    if [x['tag'] for x in v['images']] != [0, 1]:
                        raise AssertionError('bidirected source/tag inventory incomplete')
                    for x in v['images']:
                        tag = x['tag']
                        image = p[:1]+p[:0:-1] if tag else p
                        if (tuple(x['image']), tuple(x['back']), x['back_tag']) != (image, p, tag) or image not in targets:
                            raise AssertionError('bidirected orientation product inverse mismatch')
                        if encode_with_tag(r, p, tag) != image or decode_with_tag(r, image) != (p, tag):
                            raise AssertionError('runtime bidirected product codec differs from Lean')
                        images.add(image)
                        native_products += 1
                    source_models += 1
                source_values += 1
            if images != targets:
                raise AssertionError('bidirected product encoder does not cover all target cycles')
            N = r.target.nvertices
            if [v['u'] for v in row['target']] != list(range(N**N)):
                raise AssertionError('bidirected target function inventory incomplete')
            fibers = Counter()
            for v in row['target']:
                p = _order(N, v['u'])
                if tuple(v['order']) != p or v['accepted'] != (p in targets):
                    raise AssertionError('bidirected ordinary target semantics mismatch')
                if p in targets:
                    canonical = canonical_cycle(p, directed=False)
                    tag = int(p[1] > p[-1])
                    if (tuple(v['source']), v['tag'], tuple(v['back'])) != (canonical, tag, p):
                        raise AssertionError('bidirected target/source orientation inverse mismatch')
                    if decode_with_tag(r, p) != (canonical, tag) or encode_with_tag(r, canonical, tag) != p:
                        raise AssertionError('runtime bidirected target inverse differs from Lean')
                    fibers[canonical] += 1
                    target_models += 1
                target_values += 1
            if dict(fibers) != {p: 2 for p in sources}:
                raise AssertionError('bidirected per-source fibers are not uniformly two')
        elif row['kind'] == 'guard':
            name = row['name']
            if name in guards:
                raise AssertionError('duplicate symmetry guard')
            guards.add(name)
            if name == 'two-cycle-fixed-reversal':
                if (row['order'], row['reverse'], row['oriented']) != ([0, 1], [0, 1], False):
                    raise AssertionError('two-cycle must retain its fixed-reversal counterexample')
            elif name == 'asymmetric-reversal':
                if (row['forward'], row['reverse']) != (True, False):
                    raise AssertionError('adjacency symmetry premise counterexample lost')
            else:
                raise AssertionError('unknown symmetry guard')
        else:
            raise AssertionError('unknown symmetry fixture kind')
    expected_generic = {(n, f, mask) for n in range(5) for f in range(n**n) for mask in range(2**n)}
    expected_orbits = {(n, p) for n in range(2, 7) for p in permutations(range(n))}
    expected_native = {(n, m) for n in range(5) for m in range(2**len(_positions(n, False)))}
    if (generic, orbits, native, guards) != (expected_generic, expected_orbits, expected_native,
                                          {'two-cycle-fixed-reversal', 'asymmetric-reversal'}):
        raise AssertionError('symmetry/cyclic/bidirected fixture coverage incomplete')
    for n in range(2, 7):
        rooted = {(0,)+p for p in permutations(range(1, n))}
        if rotation_images[n] != set(product(rooted, range(n))):
            raise AssertionError('rotation reconstruction misses a rooted/tag pair')
        if n >= 3:
            canonical = {p for p in rooted if p[1] < p[-1]}
            if reversal_images[n] != set(product(canonical, (False, True))) or dihedral_images[n] != set(product(canonical, range(2*n))):
                raise AssertionError('reversal/dihedral reconstruction misses a canonical/tag pair')
    return dict(involution_profiles=len(generic), involution_worlds=worlds, valid_involution_profiles=valid_profiles,
                generic_products=products_checked, rotation_valuations=rotation_values,
                reversal_valuations=reversal_values, dihedral_valuations=dihedral_values,
                bidirected_profiles=len(native), bidirected_source_valuations=source_values,
                bidirected_target_valuations=target_values, bidirected_source_models=source_models,
                bidirected_target_models=target_models, bidirected_products=native_products,
                bidirected_positive_profiles=native_positive, guard_valuations=len(guards),
                aggregate_count_counterexample=aggregate_counterexample)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions
    generic = lambda r: r['kind'] == 'involution' and (r['n'], r['fcode'], r['mask']) == (2, 2, 1)
    rotation = lambda r: r['kind'] == 'orbit' and r['n'] == 3 and r['order'] == [0, 1, 2]
    dihedral = lambda r: r['kind'] == 'orbit' and r['n'] == 3 and r['order'] == [0, 2, 1]
    small = lambda r: r['kind'] == 'bidirected' and (r['n'], r['mask']) == (2, 1)
    triangle = lambda r: r['kind'] == 'bidirected' and (r['n'], r['mask']) == (3, 7)
    empty = lambda r: r['kind'] == 'involution' and (r['n'], r['fcode'], r['mask']) == (0, 0, 0)

    def bad_tag(r):
        next(v for v in r['target'] if v['accepted'])['tag'] ^= 1

    return reject_corruptions(output, check_fixtures, [
        ('fixed-point-count-ratio', generic, lambda r: r.update(toggle=True)),
        ('wrong-rotation-tag', rotation, lambda r: r.update(rotation_tag=1)),
        ('wrong-dihedral-phase', dihedral, lambda r: r.update(dihedral_tag=0)),
        ('undirected-two-cycle-leak', small, lambda r: r.update(target_n=2)),
        ('wrong-bidirected-tag', triangle, bad_tag), ('omitted-empty-involution', empty, None)])
