"""Independent Hamiltonian position-CNF clauses, counts and full witness maps."""
import json
from itertools import permutations

from np.graphs import Graph, brute_cycles
from np.hamiltonian import cycle_to_cnf
from np.model import CNF
from np.solvers import models


def _bits(u, n):
    return tuple(bool(u & (1 << i)) for i in range(n))


def _code(bits):
    return sum(int(b) << i for i, b in enumerate(bits))


def _order(n, u):
    return tuple(u//n**i % n for i in range(n))


def _positions(n, directed):
    return tuple((u, v) for u in range(n) for v in range(n) if u != v and (directed or u < v))


def _matrix_rows(n):
    rows = []
    var = lambda v, p: v*n+p+1
    for u in range(n):
        rows.extend((tuple(var(u, p) for p in range(n)), tuple(var(v, u) for v in range(n))))
        for a in range(n):
            for b in range(a+1, n):
                rows.extend(((-var(u, a), -var(u, b)), (-var(a, u), -var(b, u))))
    return tuple(rows)


def _prefix_bits(source, values):
    """Canonical helper extension is defined even for a false source vector."""
    helpers = []
    for clause in source.clauses:
        if len(clause) > 3:
            front = values[abs(clause[0])-1] == (clause[0] > 0)
            for lit in clause[1:-2]:
                front = front or values[abs(lit)-1] == (lit > 0)
                helpers.append(front)
    return values+tuple(helpers)


def _samples(n, source, inline):
    width = source.nvars+sum(max(len(c)-3, 0) for c in source.clauses) if inline else source.nvars
    if n <= 3:
        return list(range(2**width))
    samples = [0, 2**width-1]+[2**i for i in range(width)]
    for u in range(n**n):
        order = _order(n, u)
        values = tuple(v == order[p] for v in range(n) for p in range(n))
        image = _code(_prefix_bits(source, values) if inline else values)
        samples.extend([image]+[image ^ (1 << i) for i in range(width)])
    return list(dict.fromkeys(samples))


def check_fixtures(output):
    matrices, graphs = set(), set()
    matrix_values = graph_values = source_values = codec_witnesses = 0
    matrix_models = full_targets = sampled_targets = graph_models = positive = negative = 0
    small_shortcuts = directed_two_cycle = undirected_two_cycle_rejected = triangle_orientation = 0
    for line in output.splitlines():
        row = json.loads(line)
        if row['kind'] == 'matrix':
            n, u = row['n'], row['u']
            if (n, u) in matrices:
                raise AssertionError('duplicate permutation-matrix assignment')
            matrices.add((n, u))
            clauses = _matrix_rows(n)
            if tuple(map(tuple, row['rows'])) != clauses:
                raise AssertionError('interleaved exactly-one clause order mismatch')
            values = _bits(u, n*n)
            accepted = (all(sum(values[v*n+p] for v in range(n)) == 1 for p in range(n)) and
                        all(sum(values[v*n+p] for p in range(n)) == 1 for v in range(n)))
            if row['accepted'] != accepted or CNF(n*n, clauses).accepts(values) != accepted:
                raise AssertionError('exactly-one matrix semantics mismatch')
            if accepted:
                order = tuple(next(v for v in range(n) if values[v*n+p]) for p in range(n))
                if tuple(row['order']) != order or tuple(row['back']) != values or sorted(order) != list(range(n)):
                    raise AssertionError('permutation-matrix witness inverse mismatch')
                matrix_models += 1
            matrix_values += 1
        elif row['kind'] == 'graph':
            n, directed, mask = row['n'], row['directed'], row['mask']
            key = n, directed, mask
            if key in graphs:
                raise AssertionError('duplicate Hamiltonian graph profile')
            graphs.add(key)
            possible = _positions(n, directed)
            g = Graph(n, tuple(edge for i, edge in enumerate(possible) if mask & (1 << i)), directed)
            arcs = tuple((u, v) for u, neighbors in enumerate(g.adjacency) for v in neighbors)
            nonarcs = n*(n-1)-len(arcs)
            if tuple(map(tuple, row['arcs'])) != arcs or row['nonarcs'] != nonarcs:
                raise AssertionError('Hamiltonian arc/nonarc parameter partition mismatch')
            encodings = (cycle_to_cnf(g), cycle_to_cnf(g, width_three=True))
            for prefix, reduction in zip(('', 'three_'), encodings):
                if (row[prefix+'nvars'], tuple(map(tuple, row[prefix+'rows']))) != (
                        reduction.target.nvars, reduction.target.clauses):
                    raise AssertionError('Lean Hamiltonian clauses disagree with the actual Python emitter')
            if n < (2 if directed else 3):
                if row['nvars'] != 0 or tuple(map(tuple, row['rows'])) != ((),):
                    raise AssertionError('small graph requires the zero-variable false target')
                small_shortcuts += 1
            else:
                pairs, orientation = n*(n-1)//2, 0 if directed else (n-1)*(n-2)//2
                clauses = n*(2+2*pairs)+nonarcs*n+1+orientation
                occurrences = n*(2*n+4*pairs)+2*n*nonarcs+1+2*orientation
                excess = 2*n*max(n-3, 0)
                for reduction, extra in zip(encodings, (0, excess)):
                    target = reduction.target
                    if (target.nvars, len(target.clauses), sum(map(len, target.clauses))) != (
                            n*n+extra, clauses+3*extra, occurrences+6*extra):
                        raise AssertionError('Hamiltonian exact closed-form destination vector mismatch')
            cycles = set(brute_cycles(g, max_vertices=4))
            if [v['u'] for v in row['source']] != list(range(n**n)):
                raise AssertionError('Hamiltonian source function inventory incomplete')
            source_seen = set()
            for value in row['source']:
                order = _order(n, value['u'])
                if tuple(value['order']) != order or value['accepted'] != (order in cycles):
                    raise AssertionError('canonical Hamiltonian source semantics mismatch')
                source_values += 1
                if order in cycles:
                    source_seen.add(order)
                    expected = [_code(r.encode(order)) for r in encodings]
                    if (value['image'], value['image3']) != tuple(expected) or (
                            tuple(value['back']), tuple(value['back3'])) != (order, order):
                        raise AssertionError('canonical source/position/prefix encoder inverse mismatch')
                    codec_witnesses += 2
            if source_seen != cycles:
                raise AssertionError('not every canonical source cycle was checked')
            positive += bool(cycles)
            negative += not cycles
            for field, reduction, inline in zip(('target', 'three'), encodings, (False, True)):
                actual = row[field]
                expected_ids = _samples(n, encodings[0].target, inline)
                ids = [v['u'] for v in actual]
                if len(ids) != len(set(ids)) or set(ids) != set(expected_ids):
                    raise AssertionError('Hamiltonian target assignment inventory incomplete')
                if n <= 3:
                    full_targets += 1
                else:
                    sampled_targets += 1
                target_models = {_code(w) for w in models(reduction.target)}
                source_images = {_code(reduction.encode(p)) for p in cycles}
                if target_models != source_images or len(target_models) != len(cycles):
                    raise AssertionError('independent #SAT/#Hamiltonian exact-count mismatch')
                accepted_ids = set()
                for value in actual:
                    u = value['u']
                    values = _bits(u, reduction.target.nvars)
                    accepted = reduction.target.accepts(values)
                    if value['accepted'] != accepted:
                        raise AssertionError('Hamiltonian target Boolean evaluation mismatch')
                    if accepted:
                        accepted_ids.add(u)
                        order = reduction.decode(values)
                        if tuple(value['order']) != order or value['back'] != u or order not in cycles:
                            raise AssertionError('ordinary target/canonical-cycle inverse mismatch')
                        codec_witnesses += 1
                    graph_values += 1
                if accepted_ids != target_models:
                    raise AssertionError('complete target model inventory not reconstructed')
                graph_models += len(target_models)
            if n == 2 and mask == 2**len(possible)-1:
                if directed:
                    directed_two_cycle += len(cycles) == 1
                else:
                    undirected_two_cycle_rejected += not cycles
            if (n, directed, mask) == (3, False, 7):
                triangle_orientation += len(cycles) == 1
        else:
            raise AssertionError('unknown Hamiltonian fixture kind')
    expected_matrices = {(n, u) for n in range(4) for u in range(2**(n*n))}
    expected_graphs = {(n, directed, mask) for n in range(4) for directed in (False, True)
                       for mask in range(2**len(_positions(n, directed)))}
    for directed in (False, True):
        possible = _positions(4, directed)
        cycle_mask = sum(1 << i for i, (u, v) in enumerate(possible)
                         if v == (u+1) % 4 or (not directed and u == (v+1) % 4))
        expected_graphs |= {(4, directed, m) for m in (0, 2**len(possible)-1, cycle_mask)}
    if matrices != expected_matrices or graphs != expected_graphs or (
            directed_two_cycle, undirected_two_cycle_rejected, triangle_orientation) != (1, 1, 1):
        raise AssertionError('Hamiltonian/matrix boundary profiles incomplete')
    return dict(matrix_profiles=len(matrices), matrix_valuations=matrix_values, matrix_models=matrix_models,
                graph_profiles=len(graphs), source_valuations=source_values, target_valuations=graph_values,
                codec_witnesses=codec_witnesses, graph_target_models=graph_models,
                full_target_profiles=full_targets, sampled_target_profiles=sampled_targets,
                positive_graph_profiles=positive, negative_graph_profiles=negative,
                small_graph_shortcuts=small_shortcuts, directed_two_cycle=True,
                undirected_two_cycle_rejected=True, triangle_orientation=True)


def check_guard_rejections(output):
    lines = output.splitlines()
    parsed = [json.loads(line) for line in lines]
    matrix = next(i for i, r in enumerate(parsed) if r['kind'] == 'matrix' and (r['n'], r['u']) == (2, 0))
    cycle = next(i for i, r in enumerate(parsed) if r['kind'] == 'graph' and
                 (r['n'], r['directed'], r['mask']) == (2, True, 3))
    triangle = next(i for i, r in enumerate(parsed) if r['kind'] == 'graph' and
                    (r['n'], r['directed'], r['mask']) == (3, False, 7))
    empty = next(i for i, r in enumerate(parsed) if r['kind'] == 'graph' and
                (r['n'], r['directed'], r['mask']) == (0, False, 0))

    def zero_matrix(r):
        r['accepted'] = True

    def nonarc_count(r):
        r['nonarcs'] += 1

    def missing_orientation(r):
        r['rows'].pop()

    def bad_encoder(r):
        next(v for v in r['source'] if v['accepted'])['image'] ^= 1

    def bad_decoder(r):
        next(v for v in r['target'] if v['accepted'])['order'].reverse()

    mutants = [('accepted-zero-matrix', matrix, zero_matrix), ('wrong-nonarc-count', cycle, nonarc_count),
               ('omitted-orientation-clause', triangle, missing_orientation),
               ('wrong-cycle-encoder', cycle, bad_encoder), ('wrong-rooted-cycle-decoder', cycle, bad_decoder)]
    rejected = []
    for name, index, mutate in mutants:
        row = json.loads(lines[index])
        mutate(row)
        changed = lines.copy()
        changed[index] = json.dumps(row)
        try:
            check_fixtures('\n'.join(changed))
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('Hamiltonian checker accepted corruption: '+name)
    try:
        check_fixtures('\n'.join(lines[:empty]+lines[empty+1:]))
    except AssertionError:
        rejected.append('omitted-empty-graph')
    else:
        raise AssertionError('Hamiltonian checker accepted an omitted empty graph')
    return rejected
