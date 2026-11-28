from itertools import product
from math import factorial, prod

from np.families.csp import FiniteCSP
from np.model import CNF
from np.optimality.memory import limit_memory
from np.research.boolean_tables.verify import sources
from np.transforms.constraints import csp_to_binary, sat_to_csp
from .star_tables import reduce_cnf, row_tables


def exhaust_minimum_label_stars(k, factor):
    """Enumerate the free slots after assigning every label to its singleton."""
    anchors = tuple(i for i in range(k) for _ in range(factor))
    free_slots = [(label, j) for label, i in enumerate(anchors) for j in range(k) if i != j]
    best_decision = best_uniform = len(free_slots)+1
    exact = 0
    for mask in range(1 << len(free_slots)):
        supports = [1 << i for i in anchors]
        for bit, (label, j) in enumerate(free_slots):
            if mask & (1 << bit):
                supports[label] |= 1 << j
        counts = [sum(bool(w & (1 << i)) and w & ~free == 0
                      for i, free in zip(anchors, supports)) for w in range(1, 1 << k)]
        if all(counts):
            best_decision = min(best_decision, mask.bit_count())
        if all(c == factor for c in counts):
            best_uniform = min(best_uniform, mask.bit_count())
            exact += 1
    pair_slots = k*(k-1)//2
    assert best_uniform == factor*pair_slots
    if factor == 1:
        assert best_decision == pair_slots and exact == factorial(k)
    return dict(ports=k, factor=factor, representations=1 << len(free_slots),
                free_entry_minimum=best_uniform, uniform_achievers=exact)


def audit():
    cases = list(sources())
    for n in range(3, 8):
        cases.extend((CNF(n, (tuple(range(1, n+1)),)),
                      CNF(n, (tuple(-i if i%2 else i for i in range(1,n+1)), (1,)*5))))
    cases.extend((CNF(4, ((1,-1,2,3,4), (1,1,2,-3), (-4,))),
                  CNF(3, ((1,2,3), (1,2,3), (-2,),)),
                  CNF(2, ((1,1,1,1), (-1,-1,-1,-1)))))
    profiles = worlds = inverses = 0
    for formula in cases:
        r = reduce_cnf(formula)
        old = csp_to_binary(sat_to_csp(formula).target).target
        models = {r.encode(word) for word in product((False, True), repeat=formula.nvars)
                  if formula.accepts(word)}
        assert all(r.encode(r.decode(word)) == word for word in models)
        target = {w for w in product(*r.target.domains) if r.target.accepts(w)}
        assert models == target and r.target.size == r.predicted_size
        assert r.target.parameters['n'] <= old.parameters['n']
        worlds += prod(map(len, r.target.domains))
        inverses += len(models)
        profiles += 1
    fibers = 0
    for n in range(3, 9):
        clause = tuple(range(1,n+1))
        for q in (1,2,3):
            p = FiniteCSP(((0,1),)*n+(tuple(range(n*q)),), row_tables(clause,n,q),"binary-csp")
            assert p.parameters['T'] == q*(n*n+n*(n-1)//2)
            for w in product((0,1),repeat=n):
                tags = [t for t in p.domains[-1] if p.accepts(w+(t,))]
                expected = [] if not any(w) else list(range(w.index(1)*q,(w.index(1)+1)*q))
                assert tags == expected
                fibers += 1
    small_stars = [exhaust_minimum_label_stars(k, q) for k,q in ((2,1),(3,1),(4,1),(3,2))]
    return dict(formulas=profiles, target_worlds=worlds, inverses=inverses,
                cloned_fibers=fibers, minimum_label_enumerations=small_stars)


if __name__ == '__main__':
    limit_memory(100)
    print(audit())
