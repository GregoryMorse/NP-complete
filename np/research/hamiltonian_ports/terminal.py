"""Smaller guarded Hamiltonian ports with a one-triple binary OR terminal.

This is an opt-in alternative for the SAT suffix of registered exact routes.
It retains every declared bit and preserves the ordinary rooted cycle conventions.
"""

from np.graphs import GraphSize
from np.hamiltonian import (_encode_ports, _logical_cycle, _port_graph,
                            cnf_to_directed_cycle, cnf_to_undirected_cycle)
from np.model import CNF
from np.reductions import Reduction, identity
from np.research.exact_one_reverse.compact import compact_sat_to_exact_one
from np.research.maxsat.clause_frontier import minimal_rows
from np.routing import build_path, certified_primitive

from .registered_sat_ports import STEPS
from .registered_sat_suffixes import DHC, UHC, DHP, ST, UHP, LC, LP, TSP, SUFFIXES


ONE = '1-in-3sat'
TAILS = {
    DHC: (), UHC: (), DHP: ('K25-dhc-dhp',), ST: ('K25-dhc-st',),
    UHP: ('K25-dhc-uhp',), LP: ('K25-dhc-uhp', 'LW01-longest-path'),
    LC: ('LW01-longest-cycle',), TSP: ('H05Z',),
}


def cycle_size(p, *, undirected=False, plan='terminal'):
    """Actual vertices and arcs or edges. Input is the final, possibly tagged CNF."""
    if plan not in ('optional', 'terminal', 'pinned'):
        raise ValueError('unknown port plan')
    n, m = p.nvars, len(p.clauses)
    if any(not r for r in p.clauses):
        return GraphSize(0, 0)
    if not n:
        return GraphSize(3, 3) if undirected else GraphSize(2, 2)
    if plan == 'optional':
        literals = sum(map(len, p.clauses))
        v, a = 3*n + 3*literals + m + 1, 6*n + 8*literals + 1
    else:
        pins = int(plan == 'pinned' and m > 0)
        terminal = sum(len(r) >= 2 for r in p.clauses) if plan == 'terminal' else 0
        gates = sum(len(r) - 1 for r in p.clauses) - terminal
        variables, triples = n + 4*gates + terminal + 2*pins, m + 3*gates + pins
        v, a = 3*variables + 10*triples + 1, 6*variables + 21*triples + 1
    return GraphSize(3*v, 2*v+a) if undirected else GraphSize(v, a)


def terminal_cycle(p, *, undirected=False):
    """Emit the compact terminal ports in natural variable order, including free bits."""
    if not p.nvars or any(not row for row in p.clauses):
        return (cnf_to_undirected_cycle if undirected else cnf_to_directed_cycle)(p)
    triples = compact_sat_to_exact_one(p)
    formula = triples.target
    order = list(range(1, formula.nvars + 1))
    graph, layout = _port_graph(order, formula.clauses, mandatory=True, undirected=undirected)
    predicted = cycle_size(p, undirected=undirected)
    assert graph.size == predicted

    def encode(word):
        return _encode_ports(graph, layout, (None, *triples.encode(word)))

    def decode(tour):
        if not graph.accepts(tour):
            raise ValueError('invalid terminal tour')
        positions = {v: i for i, v in enumerate(_logical_cycle(tour, layout))}
        internal = tuple(positions[row[0]] < positions[row[-1]] for row in layout['rows'].values())
        return triples.decode(internal)

    return Reduction('terminal-cycle', 'sat', UHC if undirected else DHC, p, graph, 'bijective',
                     predicted, decode, encode)


def tail(endpoint, metric):
    if metric and endpoint != TSP:
        raise ValueError('metric mode requires TSP')
    return ('H05',) if metric else TAILS[endpoint]


def through_prefix(prefix, endpoint, *, contract='exact', metric=False):
    """Keep the supplied exact SAT/3SAT prefix and replace the terminal stages."""
    if (prefix.counting != 'bijective' or prefix.encode is None
            or prefix.target_id not in ('sat', '3sat') or not isinstance(prefix.target, CNF)):
        raise ValueError('expected a bijective SAT or 3SAT prefix')
    if prefix.target_id == '3sat' and not prefix.target.is_3cnf:
        raise ValueError('invalid prefix width')
    if endpoint != ONE and endpoint not in TAILS:
        raise ValueError('unsupported endpoint')
    if contract not in ('decision', 'exact', 'strict_division'):
        raise ValueError('unknown counting contract')
    if metric and endpoint != TSP:
        raise ValueError('metric mode requires TSP')
    strict = contract == 'strict_division'
    p = prefix.target
    f = CNF(p.nvars + int(strict), minimal_rows(p), p.width_bound)
    if endpoint == ONE:
        ports = compact_sat_to_exact_one(f)
        steps = ()
    else:
        undirected = endpoint in (UHC, LC, TSP)
        if contract == 'decision':
            optional = cnf_to_undirected_cycle if undirected else cnf_to_directed_cycle
            ports = optional(f, parsimonious=False)
        else:
            ports = terminal_cycle(f, undirected=undirected)
        steps = tail(endpoint, metric)
    last = build_path(ports.target_id, steps, ports.target)

    def decode_tagged(w):
        bits = ports.decode(last.decode(w))
        if strict:
            return prefix.decode(bits[:-1]), int(bits[-1])
        return prefix.decode(bits), 0

    def encode_tagged(w, tag):
        bits = prefix.encode(w)
        return last.encode(ports.encode((*bits, bool(tag)) if strict else bits))

    return Reduction(
        f'{prefix.id}>terminal-{endpoint}-{contract}' + ('-metric' if metric else ''),
        prefix.source_id, endpoint, prefix.source, last.target,
        'constant_factor' if strict else ports.counting, last.predicted_size,
        lambda w: decode_tagged(w)[0],
        (lambda w: encode_tagged(w, 0)) if ports.encode is not None else None,
        {'count_factor': 2 if strict else 1} if ports.encode is not None else {},
        encode_tagged if strict else None, decode_tagged if strict else None,
    )


def build(p, endpoint, *, contract='exact', metric=False):
    return through_prefix(identity(p), endpoint, contract=contract, metric=metric)


def consumers(data, catalogue):
    """Select only exact routes with a recognized final compiler and full suffix."""
    selected = set(data['frontier']['implemented_problem_ids'])
    entries = {item['id']: item for item in data['implementations']}
    starts = {**STEPS, **{
        f'B02-{kind}': (kind, ONE, 'sat_to_exact_one', {'source_id': kind}, None)
        for kind in ('sat', '3sat')}}
    valid = set()
    for key, (src, dst, fn, options, _) in (starts | SUFFIXES).items():
        entry = entries.get(key)
        if (entry and certified_primitive(entry) and {src, dst} <= selected
                and (entry['source'], entry['target'], entry['function'], entry.get('options', {}))
                == (src, dst, fn, options)):
            valid.add(key)
            if key in starts:
                yield dict(id=key, source=src, target=dst, prefix=[], suffix=[key])
    for route in catalogue['routes']:
        src, dst = route['source'], route['target']
        if (route['counting'] != 'bijective' or src not in selected or dst not in selected
                or (dst not in TAILS and dst != ONE)):
            continue
        steps = route['steps']
        suffix = () if dst == ONE else tail(dst, steps[-1] == 'H05')
        cut = len(steps) - len(suffix) - 1
        if cut < 0 or steps[cut] not in starts or tuple(steps[cut+1:]) != suffix or not set(steps[cut:]) <= valid:
            continue
        relation = src
        for key in steps:
            entry = entries.get(key)
            if not entry or not certified_primitive(entry) or entry['source'] != relation:
                break
            relation = entry['target']
        else:
            if relation == dst:
                yield dict(id=route['id'], source=src, target=dst, prefix=steps[:cut], suffix=steps[cut:])
