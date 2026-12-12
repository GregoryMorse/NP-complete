"""Ordinary-witness width optima. Experimental tags never change production routing."""

from collections import deque
from hashlib import sha256

from np.reductions import Reduction, decode_with_tag, encode_with_tag
from np.registry import build_reduction

RECEIPT = 'results/witness-width-lean.json'
MODULE = 'AuditedWidth'
KINDS = {'independent-set': 'independent', 'vertex-cover': 'cover', 'clique': 'clique'}
ILP, PB, PACK = 'binary-ilp', 'pseudo-boolean-sat', 'set-packing'
SPACES = {
    **{k: f'subsets .{v}' for k, v in KINDS.items()},
    PACK: 'packing', 'set-cover': 'covering', 'hitting-set': 'hitting',
    'directed-feedback-vertex-set': 'deletion', ILP: 'ilp', PB: 'pb',
    'sat': 'cnf', '3sat': 'three', 'circuit-sat': 'circuit',
    'maxsat': 'soft', 'weighted-partial-maxsat': 'weighted',
    'subset-sum': 'sum', 'knapsack': 'bag',
}
TAGS = {ILP: '+ilp', 'sat': '+cnf', 'subset-sum': '+sum'}


def primitives():
    """Each entry pins both the Lean term and the registered constructor."""
    for src, k in KINDS.items():
        for dst, l in KINDS.items():
            if k != l:
                yield (f'V01-{src}-{dst}', src, dst, 'subset_duality',
                       dict(target_id=dst), f'dual .{k} .{l}')
        for code, encoding, mode in [('V03', 'payload', 'payload'), ('V03U', 'unit-rhs', 'unit')]:
            yield (f'{code}-{src}', src, ILP, 'subset_to_ilp',
                   dict(encoding=encoding, mask_strategy='checked-greedy'), f'graphILP .{k} .{mode}')
    for src, dst, key in [('set-cover', 'hitting-set', 'Cover'), ('hitting-set', 'set-cover', 'Hitting')]:
        yield f'SC01-{src}', src, dst, 'set_duality', {}, 'transpose' + key
        yield f'SC02-{src}', src, ILP, 'set_to_ilp', dict(compact=True), key.lower() + 'ILP'
        yield f'SC03-{src}', 'vertex-cover', src, 'vertex_cover_to_set', dict(target_id=src), 'graph' + key
    yield 'SM01', PACK, 'independent-set', 'packing_to_independent', {}, 'packingIndependent'
    yield 'SM02', 'independent-set', PACK, 'independent_to_packing', {}, 'independentPacking'
    yield 'SM09-set-packing', PACK, ILP, 'set_relation_to_ilp', dict(source_id=PACK), 'packingILP'
    yield 'GD01', 'vertex-cover', 'directed-feedback-vertex-set', 'cover_to_directed_deletion', {}, 'graphDeletion'
    yield 'R03', '3sat', 'sat', 'threecnf_to_cnf', {}, 'includeThree'
    for src in ('sat', '3sat'):
        key = SPACES[src]
        options = dict(source_id=src)
        yield f'L01-{src}', src, ILP, 'cnf_to_ilp', options, key + 'ILP'
        yield f'C01-{src}', src, PB, 'sat_to_pb', options, key + 'PB'
        yield f'B08-{src}', src, 'circuit-sat', 'sat_to_circuit', options, key + 'Circuit'
        for weighted, dst in [(False, 'maxsat'), (True, 'weighted-partial-maxsat')]:
            yield (f'K25-maxsat-{src}' + ('-weighted' if weighted else ''), src, dst, 'sat_to_maxsat',
                   dict(options, weighted=weighted), key + ('Weighted' if weighted else 'Max'))
    yield 'C02', PB, ILP, 'pb_to_ilp', {}, 'pbILP'
    yield 'C03', ILP, PB, 'ilp_to_pb', {}, 'ilpPB'
    for src in ('subset-sum', 'knapsack'):
        yield f'K25-ilp-{src}', src, ILP, 'numeric_to_ilp', dict(source_id=src), SPACES[src] + 'ILP'
    yield 'K25-sum-knapsack', 'subset-sum', 'knapsack', 'sum_to_knapsack', {}, 'sumBag'


def roster(data):
    """Shortest paths within the proved nonexpanding family, with zero or one extra bit."""
    entries = {e['id']: e for e in data['implementations']}
    edges = {}
    paths = set()
    for name, src, dst, fn, options, _ in primitives():
        row = entries.get(name, {})
        if (row.get('source'), row.get('target'), row.get('function'), row.get('options', {}),
                row.get('counting')) != (src, dst, fn, options, 'bijective'):
            raise ValueError(f'width proof binding has changed for {name}')
        edges.setdefault(src, []).append((name, dst))
        paths.add((src, dst, 0, (name,)))  # retain alternate direct compilers
    for src in sorted(edges):
        queue = deque([(src, 0, ())])
        seen = set()
        while queue:
            node, d, steps = queue.popleft()
            if (node, d) in seen:
                continue
            seen.add((node, d))
            if node != src:
                paths.add((src, node, d, steps))
            for name, dst in edges.get(node, ()):
                queue.append((dst, d, (*steps, name)))
            if not d and node in TAGS:
                queue.append((node, 1, (*steps, TAGS[node])))
    return [dict(source=src, target=dst, steps=list(steps), extra_bits=d,
                 declaration=f'NPFormal.{MODULE}.route_{i}_optimal')
            for i, (src, dst, d, steps) in enumerate(sorted(paths))]


def generate(rows):
    terms = {name: term for name, *_, term in primitives()}
    terms.update({tag: tag[1:] + 'Tag' for tag in TAGS.values()})
    code = ['import WidthProbes', 'set_option autoImplicit false', 'set_option warningAsError true',
            f'namespace NPFormal.{MODULE}', 'open WitnessWidth']
    for i, row in enumerate(rows):
        src, dst, d = row['source'], row['target'], row['extra_bits']
        head, *rest = row['steps']
        expr = terms[head]
        for step in rest:
            expr = f'Plan.thenDo ({expr}) ({terms[step]})'
        full = f'graph_full .{KINDS[src]}' if src in KINDS else SPACES[src] + '_full'
        code.append(f'def route_{i} : Plan ({SPACES[src]}) ({SPACES[dst]}) {d} := {expr}')
        code.append(f'theorem route_{i}_optimal : route_{i}.Optimal := route_{i}.optimal ({full})')
    return '\n'.join([*code, f'end NPFormal.{MODULE}', ''])


def digest(rows):
    return sha256(generate(rows).encode()).hexdigest()


def add_bit(kind, p):
    from np.classic import _ilp
    from np.families.numeric import SubsetSum
    from np.model import CNF
    if kind == ILP:
        out = _ilp(p.nvars + 1, [(*row, 0) for row in p.matrix], p.rhs)
    elif kind == 'sat':
        out = CNF(p.nvars + 1, p.clauses, p.width_bound)
    elif kind == 'subset-sum':
        out = SubsetSum((*p.items, 0), p.target, p.item_bits, p.target_bits)
    else:
        raise ValueError('unsupported tag carrier')
    return Reduction(TAGS[kind], kind, kind, p, out, 'constant_factor', out.size,
                     lambda w: w[:-1], lambda w: (*w, False), dict(count_factor=2),
                     lambda w, t: (*w, bool(t)), lambda w: (w[:-1], int(w[-1])))


def build(row, p):
    """Use production primitives with an optional free coordinate at the named stage."""
    node, current, stages, tags = row['source'], p, [], 0
    for name in row['steps']:
        if name == TAGS.get(node):
            stage = add_bit(node, current)
            tags += 1
        else:
            stage = build_reduction(name, current)
            if stage.source_id != node or stage.counting != 'bijective':
                raise ValueError('invalid zero-growth step')
        stages.append(stage)
        node, current = stage.target_id, stage.target
    if node != row['target'] or tags != row['extra_bits'] or tags not in (0, 1) or not stages:
        raise ValueError('width plan endpoints or contract changed')

    def forward(w, t):
        for stage in stages:
            w = encode_with_tag(stage, w, t if stage.counting == 'constant_factor' else 0)
        return w

    def backward(y):
        t = 0
        for stage in reversed(stages):
            y, digit = decode_with_tag(stage, y)
            t += digit
        return y, t

    return Reduction(row['declaration'], row['source'], node, p, current,
                     'constant_factor' if tags else 'bijective', current.size,
                     lambda y: backward(y)[0], lambda w: forward(w, 0),
                     dict(count_factor=1 << tags, steps=row['steps']), forward, backward)
