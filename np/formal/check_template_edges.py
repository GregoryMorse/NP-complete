"""Complete small template/source tables and all unordered edge/code products."""
import json
from itertools import combinations

from check_hamiltonian import _positions
from np.graphs import Graph


def check_fixtures(output):
    profiles = set()
    pair_values = diagonal_values = code_values = reconstructed = empty = 0
    for line in output.splitlines():
        row = json.loads(line)
        k, template, n, source = (row[key] for key in ('k', 'template', 'n', 'source'))
        key = k, template, n, source
        if key in profiles or k not in (2, 3, 4) or n not in range(4):
            raise AssertionError('unknown/duplicate template edge profile')
        profiles.add(key)
        table_edges = tuple(e for i, e in enumerate(_positions(k, False)) if template & (1 << i))
        source_arcs = tuple(e for i, e in enumerate(_positions(n, True)) if source & (1 << i))
        if tuple(map(tuple, row['template_edges'])) != table_edges:
            raise AssertionError('internal simple template table mismatch')
        graph = Graph(n*k, tuple((u*k+a, u*k+b) for u in range(n) for a, b in table_edges)
                      + tuple((u*k+k-1, v*k) for u, v in source_arcs), False)
        if (row['target_n'], row['target_m']) != (n*k, n*len(table_edges)+len(source_arcs)):
            raise AssertionError('generic template parameter formula mismatch')
        expected_pairs = list(combinations(range(n*k), 2))
        if [tuple(value['pair']) for value in row['pairs']] != expected_pairs:
            raise AssertionError('template candidate pair inventory incomplete')
        if row['diagonal'] != [False]*(n*k):
            raise AssertionError('template target must be loop-free')
        diagonal_values += n*k
        target_edges = set(graph.edges)
        expected_codes = {(0, u, a, b) for u in range(n) for a, b in table_edges}
        expected_codes |= {(1, u, v) for u, v in source_arcs}
        pairs_seen = set()
        for value in row['pairs']:
            a, b = value['pair']
            accepted = (a, b) in target_edges
            if value['accepted'] != accepted:
                raise AssertionError('target edge predicate differs from independent construction')
            if accepted:
                u, r = divmod(a, k)
                v, s = divmod(b, k)
                code = ((0, u, r, s) if u == v else
                        (1, u, v) if r == k-1 else (1, v, u))
                if (tuple(value['code']), tuple(value['back'])) != (code, (a, b)):
                    raise AssertionError('target edge reconstruction/type tag mismatch')
                pairs_seen.add((a, b))
                reconstructed += 1
            pair_values += 1
        if pairs_seen != target_edges:
            raise AssertionError('target unordered edge inventory incomplete')
        codes_seen, images_seen = set(), set()
        for value in row['codes']:
            code = tuple(value['code'])
            if code not in expected_codes or code in codes_seen:
                raise AssertionError('invalid/duplicate internal or external edge code')
            codes_seen.add(code)
            if code[0] == 0:
                _, u, a, b = code
                image = u*k+a, u*k+b
            else:
                _, u, v = code
                image = tuple(sorted((u*k+k-1, v*k)))
            if (tuple(value['image']), tuple(value['back'])) != (image, code):
                raise AssertionError('internal/external code inverse mismatch')
            images_seen.add(image)
            code_values += 1
        if codes_seen != expected_codes or images_seen != target_edges:
            raise AssertionError('edge code product is not complete or bijective')
        empty += not target_edges
    expected = {(k, t, n, s) for k in (2, 3, 4) for t in range(2**len(_positions(k, False)))
                for n in range(4) for s in range(2**len(_positions(n, True)))}
    if profiles != expected:
        raise AssertionError('template/source table coverage incomplete')
    return dict(profiles=len(profiles), template_tables=74, pair_valuations=pair_values,
        diagonal_valuations=diagonal_values, code_products=code_values,
        edge_reconstructions=reconstructed, empty_edge_profiles=empty)


def check_guard_rejections(output):
    from fixture_guards import reject_corruptions
    selected = lambda row: (row['k'], row['template'], row['n'], row['source']) == (2, 1, 2, 3)
    empty = lambda row: (row['k'], row['template'], row['n'], row['source']) == (2, 0, 0, 0)

    def wrong_direction(row):
        code = next(v for v in row['codes'] if v['code'][0] == 1)['code']
        code[1], code[2] = code[2], code[1]

    def wrong_tag(row):
        next(v for v in row['pairs'] if v['accepted'])['code'][0] = 1

    return reject_corruptions(output, check_fixtures, [
        ('wrong-template-edge-count', selected, lambda r: r.update(target_m=r['target_m']+1)),
        ('wrong-internal-external-tag', selected, wrong_tag),
        ('reversed-source-arc-code', selected, wrong_direction),
        ('missing-edge-code', selected, lambda r: r['codes'].pop()),
        ('missing-target-pair', selected, lambda r: r['pairs'].pop()),
        ('target-self-loop', selected, lambda r: r['diagonal'].__setitem__(0, True)),
        ('omitted-empty-template-profile', empty, None)])
