"""Independent full-world checks of graph-subset maps and signed widths."""
import json
from collections import Counter
from itertools import product

from check_hamiltonian import _positions
from np.classic import VertexSubset, brute_witnesses, signed_bits, subset_models
from np.graphs import Graph
from np.registry import build_reduction
from np.verify import audit_witnesses


KINDS = ('independent-set', 'vertex-cover', 'clique')
EXTRA_GRAPHS = {(5, 0), (5, 1023), (5, 665), (5, 657), (6, 31), (6, 28707)}


def thresholds(n):
    return set(range(-2, n+3)) | {-2**127-1, -2**127, 2**127-1, 2**127, 2**128}


def signed_values():
    return set(range(-257, 258)) | {sign*2**i+d for i in range(1, 129)
        for sign in (-1, 1) for d in (-1, 0, 1)}


def field_values():
    return {v for n in range(4) for v in product(range(-2, 3), repeat=n)} | {
        (-2**128, 2**127-1), (-2**128-1, 0), (-1, 0, -1, 0)}


def subtraction_values():
    return set(product(range(-8, 9), repeat=2)) | set(product((-2**128, -1, 0, 1, 2**127), repeat=2))


def valid_width(z, bits):
    return bits > 0 and -2**(bits-1) <= z < 2**(bits-1)


def check_fixtures(output):
    # An omitted profile needs no solver replay. The full key inventories are
    # still checked below; this early count check also rejects unknown kinds.
    lines = output.splitlines()
    graphs = {(n, m) for n in range(5) for m in range(2**len(_positions(n, False)))} | EXTRA_GRAPHS
    expected_counts = dict(subset=sum(6*len(thresholds(n)) for n, _ in graphs),
        signed=len(signed_values()), field=len(field_values()), subtraction=len(subtraction_values()),
        signature=sum(3*2**(2*len(_positions(n, False))) for n in range(4)), signature_guard=1)
    if Counter(json.loads(line)['kind'] for line in lines) != expected_counts:
        raise AssertionError('missing or unknown fixture profiles')
    subsets, signed, fields, subtractions = set(), set(), set(), set()
    source_values = target_values = source_models = target_models = images = inverses = 0
    positive = negative = signed_ranges = field_ranges = below_zero = above_n = 0
    signatures = set()
    signature_values = count_only = 0
    restrictive_guard = False
    for line in lines:
        row = json.loads(line)
        kind = row['kind']
        if kind == 'subset':
            n, mask, bound, source, target = (row[k] for k in ('n', 'mask', 'bound', 'source_kind', 'target_kind'))
            key = n, mask, bound, source, target
            if key in subsets or source == target or source not in KINDS or target not in KINDS:
                raise AssertionError('duplicate or unsupported subset profile')
            subsets.add(key)
            graph = Graph(n, tuple(e for i, e in enumerate(_positions(n, False)) if mask & (1 << i)), False)
            p = VertexSubset(graph, bound, source)
            r = build_reduction('V01-'+source+'-'+target, p)
            q = r.target
            dims = q.parameters
            actual_dims = (q.graph.edges, dims['n_v'], dims['m_e'], dims['k'], dims['b_k'],
                dims['vertex_id_bits'], dims['witness_bits'], dims['threshold_semantics'] == 'at_most')
            lean_dims = (tuple(map(tuple, row['target_edges'])), row['vertices'], row['edges'], row['threshold'],
                row['threshold_bits'], row['vertex_id_bits'], row['witness_bits'], row['at_most'])
            if lean_dims != actual_dims:
                raise AssertionError('subset output graph or parameter vector mismatch')
            originals, targets = set(brute_witnesses(p)), set(brute_witnesses(q))
            if set(subset_models(p)) != originals or set(subset_models(q)) != targets:
                raise AssertionError('native subset kernel differs from full Boolean oracle')
            audit_witnesses(r, originals, targets)
            if [v['u'] for v in row['values']] != list(range(2**n)):
                raise AssertionError('incomplete raw subset valuation inventory')
            found_source, found_target = set(), set()
            flip = (source == 'vertex-cover') != (target == 'vertex-cover')
            for value in row['values']:
                w = tuple(bool(value['u'] & (1 << i)) for i in range(n))
                if tuple(value['bits']) != w or (value['source'], value['target']) != (w in originals, w in targets):
                    raise AssertionError('ordinary subset acceptance differs')
                converted = tuple(not b for b in w) if flip else w
                if tuple(value['converted']) != converted:
                    raise AssertionError('raw witness converter differs')
                if w in originals:
                    if (tuple(value['image']), tuple(value['source_back'])) != (r.encode(w), w):
                        raise AssertionError('subset source inverse differs')
                    found_source.add(w)
                    images += 1
                    source_models += 1
                elif any(k in value for k in ('image', 'source_back')):
                    raise AssertionError('invalid source cannot claim a counted image')
                if w in targets:
                    if (tuple(value['decoded']), tuple(value['target_back'])) != (r.decode(w), w):
                        raise AssertionError('subset target inverse differs')
                    found_target.add(w)
                    inverses += 1
                    target_models += 1
                elif any(k in value for k in ('decoded', 'target_back')):
                    raise AssertionError('invalid target cannot claim a counted inverse')
                source_values += 1
                target_values += 1
            if (found_source, found_target) != (originals, targets):
                raise AssertionError('accepted subset witness inventory incomplete')
            positive += bool(originals)
            negative += not originals
            below_zero += bound < 0
            above_n += bound > n
        elif kind == 'signed':
            z, bits = row['value'], row['bits']
            if z in signed or bits != signed_bits((z,)) or row['magnitude'] != (z if z >= 0 else -z-1):
                raise AssertionError('signed width or negative magnitude differs')
            signed.add(z)
            expected_sizes = set(range(7)) | {bits-1, bits, bits+1, 128, 129, 130}
            sizes = [v['bits'] for v in row['ranges']]
            if len(sizes) != len(set(sizes)) or set(sizes) != expected_sizes:
                raise AssertionError('signed-width boundary inventory incomplete')
            for value in row['ranges']:
                if value['valid'] != valid_width(z, value['bits']):
                    raise AssertionError('signed range or positive-width guard differs')
                signed_ranges += 1
        elif kind == 'field':
            zs, bits = tuple(row['values']), row['bits']
            if zs in fields or bits != signed_bits(zs):
                raise AssertionError('common signed-field minimum differs')
            fields.add(zs)
            sizes = [v['bits'] for v in row['ranges']]
            if len(sizes) != len(set(sizes)) or set(sizes) != set(range(5)) | {bits-1, bits, bits+1, 128, 129, 130}:
                raise AssertionError('common-field boundary inventory incomplete')
            for value in row['ranges']:
                b = value['bits']
                if value['valid'] != (b > 0 and all(valid_width(z, b) for z in zs)):
                    raise AssertionError('common signed-field range differs')
                field_ranges += 1
        elif kind == 'subtraction':
            x, y = row['x'], row['y']
            if (x, y) in subtractions or (row['difference'], row['bits'], row['upper'], row['fits']) != (
                    x-y, signed_bits((x-y,)), max(signed_bits((x,)), signed_bits((y,)))+1, True):
                raise AssertionError('signed subtraction growth differs')
            subtractions.add((x, y))
        elif kind in ('signature', 'signature_guard'):
            n, a, b, domain, bound = (row[k] for k in ('n', 'first_mask', 'last_mask', 'domain', 'bound'))
            key = n, a, b, domain
            if kind == 'signature':
                if key in signatures or bound != (n if domain == 'vertex-cover' else 0):
                    raise AssertionError('duplicate signature or non-loose threshold')
                signatures.add(key)
            elif restrictive_guard or (n, a, b, domain, bound) != (3, 0, 1, 'clique', 3):
                raise AssertionError('restrictive-threshold control differs')
            positions = _positions(n, False)
            g = Graph(n, tuple(e for i, e in enumerate(positions) if a & (1 << i)), False)
            h = Graph(n, tuple(e for i, e in enumerate(positions) if b & (1 << i)), False)
            first = set(brute_witnesses(VertexSubset(g, bound, domain)))
            last = set(brute_witnesses(VertexSubset(h, bound, domain)))
            if (row['first_count'], row['last_count'], row['equal_edges'], row['equal_witnesses']) != (
                    len(first), len(last), g.edges == h.edges, first == last):
                raise AssertionError('count equality cannot replace labelled witness equality')
            if [v['u'] for v in row['values']] != list(range(2**n)):
                raise AssertionError('signature world inventory incomplete')
            for value in row['values']:
                w = tuple(bool(value['u'] & (1 << i)) for i in range(n))
                if (value['first'], value['last']) != (w in first, w in last):
                    raise AssertionError('signature acceptance differs')
                signature_values += 2
            if kind == 'signature':
                if (first == last) != (g.edges == h.edges):
                    raise AssertionError('loose-threshold signatures must identify the graph')
                count_only += len(first) == len(last) and first != last
            else:
                if first != last or g.edges == h.edges:
                    raise AssertionError('restrictive threshold must fail to identify the graph')
                restrictive_guard = True
        else:
            raise AssertionError('unknown subset fixture kind')
    graphs = {(n, m) for n in range(5) for m in range(2**len(_positions(n, False)))} | EXTRA_GRAPHS
    expected_subsets = {(n, m, k, s, t) for n, m in graphs for k in thresholds(n)
        for s in KINDS for t in KINDS if s != t}
    if (subsets, signed, fields, subtractions) != (expected_subsets, signed_values(), field_values(), subtraction_values()):
        raise AssertionError('subset/signed fixture inventory incomplete')
    expected_signatures = {(n, a, b, domain) for n in range(4)
        for a in range(2**len(_positions(n, False))) for b in range(2**len(_positions(n, False))) for domain in KINDS}
    if signatures != expected_signatures or not restrictive_guard or count_only == 0:
        raise AssertionError('graph-signature fixtures or counterexamples incomplete')
    return dict(graph_profiles=len(graphs), profiles=len(subsets), source_valuations=source_values,
        target_valuations=target_values, source_models=source_models, target_models=target_models,
        source_images=images, target_inverses=inverses, positive_profiles=positive, negative_profiles=negative,
        below_zero_profiles=below_zero, above_order_profiles=above_n, signed_profiles=len(signed),
        signed_range_checks=signed_ranges, field_profiles=len(fields), field_range_checks=field_ranges,
        subtraction_profiles=len(subtractions), signature_profiles=len(signatures),
        signature_valuations=signature_values, count_only_counterexamples=count_only,
        restrictive_threshold_counterexample=restrictive_guard)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions
    graph = lambda r: r['kind'] == 'subset' and (r['n'], r['mask'], r['bound'], r['source_kind'],
        r['target_kind']) == (3, 7, 2, 'vertex-cover', 'clique')
    empty = lambda r: r['kind'] == 'subset' and (r['n'], r['mask'], r['bound'], r['source_kind'],
        r['target_kind']) == (0, 0, 0, 'vertex-cover', 'clique')
    negative = lambda r: r['kind'] == 'subset' and (r['n'], r['mask'], r['bound'], r['source_kind'],
        r['target_kind']) == (0, 0, 1, 'independent-set', 'vertex-cover')
    wide = lambda r: r['kind'] == 'signed' and r['value'] == 2**128
    signed_negative = lambda r: r['kind'] == 'signed' and r['value'] == -2**128
    zero = lambda r: r['kind'] == 'signed' and r['value'] == 0
    field = lambda r: r['kind'] == 'field' and r['values'] == []
    subtract = lambda r: r['kind'] == 'subtraction' and (r['x'], r['y']) == (-2**128, 2**127)
    signature = lambda r: r['kind'] == 'signature' and (r['n'], r['first_mask'], r['last_mask'],
        r['domain']) == (3, 1, 2, 'independent-set')
    empty_signature = lambda r: r['kind'] == 'signature' and (r['n'], r['first_mask'], r['last_mask'],
        r['domain']) == (0, 0, 0, 'clique')
    guard = lambda r: r['kind'] == 'signature_guard'

    def bad_encode(r):
        v = next(v for v in r['values'] if v['source'])
        v['image'][0] = not v['image'][0]

    def bad_decode(r):
        v = next(v for v in r['values'] if v['target'])
        v['decoded'][0] = not v['decoded'][0]

    # Global profile order is immaterial: every profile has its own complete
    # world inventory. Move the one changed row first so its error is checked
    # immediately. This still invokes the entire ordinary checker; no solver
    # result is cached and no validation is skipped. Deletions fail its count
    # preflight. This avoids replaying thousands of unchanged solver audits.
    baseline = set(output.splitlines())

    def check_mutant(changed):
        lines = changed.splitlines()
        new = [line for line in lines if line not in baseline]
        old = [line for line in lines if line in baseline]
        return check_fixtures('\n'.join(new+old))

    return reject_corruptions(output, check_mutant, [
        ('uncomplemented-target-edge', graph, lambda r: r['target_edges'].append([0, 1])),
        ('clipped-negative-threshold', negative, lambda r: r.update(threshold=0)),
        ('wrong-subset-encoder', graph, bad_encode), ('wrong-subset-decoder', graph, bad_decode),
        ('omitted-subset-valuation', graph, lambda r: r['values'].pop()),
        ('omitted-empty-subset-profile', empty, None),
        ('wrong-signed-boundary-width', wide, lambda r: r.update(bits=129)),
        ('absolute-negative-magnitude', signed_negative, lambda r: r.update(magnitude=2**128)),
        ('zero-bit-field-admitted', zero, lambda r: next(v for v in r['ranges'] if v['bits'] == 0).update(valid=True)),
        ('zero-bit-empty-list', field, lambda r: r.update(bits=0)),
        ('subtraction-one-bit-short', subtract, lambda r: r.update(bits=129)),
        ('aggregate-count-as-labelled-signature', signature, lambda r: r.update(equal_witnesses=True)),
        ('omitted-empty-graph-signature', empty_signature, None),
        ('restrictive-threshold-relabeled-loose', guard, lambda r: r.update(bound=0))])
