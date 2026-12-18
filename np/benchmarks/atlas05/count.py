"""An independent counting certificate for full-rank tables on disjoint blocks.

Center each local predicate on a checked witness and test every table entry.
Only a rank certificate that fixes every block value justifies the product.
"""
from collections import Counter, defaultdict
from itertools import product
from math import prod


def count(n, clauses, witness):
    """Use one-based variable numbers and a sequence of n truth values."""
    if len(witness)!=n or any(v not in (0,1) for v in witness):
        raise ValueError("invalid witness")
    tables = defaultdict(set)
    for row in clauses:
        if not 1 <= len(row) <= 8 or len(set(map(abs,row))) != len(row):
            raise ValueError("expected nonempty simple clauses of width at most eight")
        row = sorted(row, key=abs)
        support = tuple(map(abs,row))
        if not 1 <= support[0] <= support[-1] <= n:
            raise ValueError("variable range")
        tables[support].add(tuple(x<0 for x in row))

    # Group by exact equality of incidence, independent of clause order.
    occurrences = defaultdict(set)
    for scope in tables:
        for v in scope:
            occurrences[v].add(scope)
    blocks = defaultdict(list)
    for v in sorted(occurrences):
        blocks[frozenset(occurrences[v])].append(v)
    by_table = defaultdict(list)
    for j,(scopes,block) in enumerate(blocks.items()):
        for scope in scopes:
            by_table[scope].append((j,tuple(scope.index(v) for v in block)))

    signatures, pivots = {}, {}
    for scope, forbidden in tables.items():
        anchor = tuple(witness[x-1] for x in scope)
        if anchor in forbidden:
            raise ValueError("falsified input clause")
        equation = 0
        for j,positions in by_table[scope]:
            values = set()
            for bits in product((False,True),repeat=len(positions)):
                point = list(anchor)
                for pos,bit in zip(positions,bits,strict=True):
                    point[pos] = bit
                if tuple(point) in forbidden:
                    values.add(bits)
            if not values or signatures.setdefault(j,values)!=values:
                raise ValueError("no common nonconstant block function")
            equation |= 1<<j
        for point in product((False,True),repeat=len(scope)):
            parity = 0
            for j,positions in by_table[scope]:
                parity ^= tuple(point[i] for i in positions) in signatures[j]
            if parity != (point in forbidden):
                raise ValueError("table has mixed terms between blocks")
        while equation:
            pivot = equation.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = equation
                break
            equation ^= pivots[pivot]
    if len(pivots)!=len(blocks):
        raise ValueError("rank does not fix every coordinate")
    unused = n-len(occurrences)
    sizes = [2**len(block)-len(signatures[j]) for j,block in enumerate(blocks.values())]
    return dict(variables=n, unused=unused, tables=len(tables), rank=len(pivots),
                arities=dict(Counter(map(len,blocks.values()))),
                multiplicities=dict(Counter(sizes)), models=prod(sizes)<<unused)
