"""Keep three two-value table ports and minimize the hidden label layout."""

from functools import cache
from itertools import product
from math import prod

from np.families.common import DomainSize
from np.families.csp import FiniteCSP, csp_parameters
from np.reductions import Reduction
from np.transforms.constraints import csp_to_binary
from .box_frontier import frontier


BOOL_DOMAINS = ((0, 1),) * 3
BOOLEAN_WORLDS = tuple(product(*BOOL_DOMAINS))


@cache
def boolean_layout(mask):
    allowed = tuple(w for i, w in enumerate(BOOLEAN_WORLDS) if mask & (1 << i))
    census = frontier(BOOL_DOMAINS, allowed, factor=1)
    if len(census) != 1:
        raise AssertionError("three-port profile requires an explicit frontier choice")
    return next(iter(census.values()))


def boxes(scope, rows, domains):
    local = tuple(domains[i] for i in scope)
    if len(scope) == 3 and all(len(d) == 2 for d in local):
        mask = sum(1 << BOOLEAN_WORLDS.index(tuple(d.index(a) for d, a in zip(local, row)))
                   for row in rows)
        return tuple(tuple(tuple(domain[i] for i in support) for domain, support in zip(local, box))
                     for box in boolean_layout(mask))
    return tuple(tuple((v,) for v in row) for row in rows)


def reduce(source):
    """Compose private exact layouts, using the row-index code elsewhere."""
    domains = list(source.domains)
    tables = []
    blocks = []
    for scope, rows in source.tables:
        if len(scope) <= 2:
            tables.append((scope, rows))
            continue
        layout = boxes(scope, rows, source.domains)
        hidden = len(domains)
        domains.append(tuple(range(len(layout))))
        blocks.append((scope, layout))
        for j, port in enumerate(scope):
            entries = tuple((value, label) for label, box in enumerate(layout) for value in box[j])
            tables.append(((port, hidden), entries))
    target = FiniteCSP(tuple(domains), tuple(tables), 'binary-csp')

    def encode(word):
        if not source.accepts(word):
            raise ValueError("expected a CSP source witness")
        indexes = []
        for scope, layout in blocks:
            tag = next(i for i, box in enumerate(layout)
                       if all(word[v] in support for v, support in zip(scope, box)))
            indexes.append(tag)
        return word + tuple(indexes)

    def decode(word):
        if not target.accepts(word):
            raise ValueError("expected a binary CSP witness")
        return word[:len(source.domains)]

    prediction = DomainSize(tuple(sorted(csp_parameters(domains, tables, 'binary-csp').items())))
    return Reduction('optimal-ternary-prototype', source.kind, 'binary-csp', source, target,
                     'bijective', prediction, decode, encode)


def audit():
    from np.research.finite_tables.check_hidden_tables import hidden_inputs
    cases = compressed = worlds = inverses = 0
    for p in hidden_inputs():
        r = reduce(p)
        reference = csp_to_binary(p).target
        kept = r.target
        assert kept.size == r.predicted_size
        for field in ('domain_sizes','value_bits'):
            assert len(kept.parameters[field]) == len(reference.parameters[field])
            assert all(a <= b for a, b in zip(kept.parameters[field], reference.parameters[field]))
        for field in ('n','D','d_max','c','r_max','T','I','table_entries',
                      'variable_id_bits','domain_payload_bits','table_payload_bits','witness_bits'):
            assert kept.parameters[field] <= reference.parameters[field]
        expected = {r.encode(w) for w in product(*p.domains) if p.accepts(w)}
        found = {w for w in product(*kept.domains) if kept.accepts(w)}
        assert found == expected and all(r.encode(r.decode(w)) == w for w in expected)
        assert {r.decode(w) for w in found} == {w for w in product(*p.domains) if p.accepts(w)}
        compressed += kept.parameters['D'] < reference.parameters['D']
        cases += 1
        worlds += prod(map(len, kept.domains))
        inverses += len(expected)
    return dict(cases=cases,strictly_smaller=compressed,complete_target_worlds=worlds,inverses=inverses)


if __name__ == '__main__':
    from np.optimality.memory import limit_memory
    limit_memory(180)
    print(audit())
