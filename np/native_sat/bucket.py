"""Uncapped reference for Boolean bucket elimination.

Prefer atlas-front --width for bounded runs. Even one wide separator can
exhaust memory here. The optional proof destination is an open text stream.
"""
from itertools import product

from .separators import NoSeparator, bags, nested


def solve(n, rows, order=None, *, incidence=False, proof=None):
    """Return one signed DIMACS assignment or None with optional LRAT on UNSAT."""
    rows = [tuple(c) for c in rows]
    if order is None:
        try:
            order = nested(n, rows, incidence)
        except NoSeparator:
            # The planar theorem makes no promise on general CNFs.
            order = range(1,n+1)
    order = list(order)
    separators = list(bags(n, rows, order))
    rank = {x:i for i,x in enumerate(order)}
    factors = {v:[] for v in order}
    choices, steps = {}, []

    def learn(clause, *hints):
        steps.append((clause,hints))
        return len(rows)+len(steps)

    def refute():
        if proof is not None:
            for i,(clause,hints) in enumerate(steps,len(rows)+1):
                print(i,*clause,0,*hints,0,file=proof)

    for i,c in enumerate(rows,1):
        if not c:
            learn((),i)
            return refute()

    # Each factor maps *forbidden* valuations of its scope to reasons.
    # An input clause forbids exactly one, unless tautological.
    for i,c in enumerate(rows,1):
        simple = set(c)
        if any(-x in simple for x in c):
            continue
        scope = tuple(sorted(map(abs,simple)))
        pivot = min(scope,key=rank.get)
        if len(simple)!=len(c):
            i = learn(sorted(simple),i)
        factors[pivot].append((scope,{tuple(-x in simple for x in scope):i}))

    for v,later in zip(order,separators):
        allowed, blocked = {}, {}
        choices[v] = allowed
        for key in product((False,True),repeat=len(later)):
            assignment = dict(zip(later,key))
            reasons = []
            for bit in (False,True):
                assignment[v] = bit
                for scope,bad in factors[v]:
                    reason = bad.get(tuple(assignment[x] for x in scope))
                    if reason is not None:
                        reasons.append(reason)
                        break
                else:
                    allowed[key] = bit
                    break
            else:
                clause = tuple(-x if assignment[x] else x for x in later)
                blocked[key] = learn(clause,*reasons)
        if blocked:
            if not later:
                return refute()
            factors[min(later,key=rank.get)].append((later,blocked))

    model = {}
    for i in reversed(range(n)):
        v = order[i]
        model[v] = choices[v][tuple(model[x] for x in separators[i])]
    if not all(any(model[abs(x)]==(x>0) for x in c) for c in rows):
        raise ValueError("invalid bucket reconstruction")
    return tuple(i if model[i] else -i for i in range(1,n+1))
