"""Optional independent SAT search for the ternary bounds. Requires python-sat."""

from itertools import permutations, product

from np.optimality.memory import limit_memory, peak_memory
from np.research.color_path.terminal import BAD, ROWS, inventory


def check(n, bad, mode, budget=None):
    from pysat.card import CardEnc
    from pysat.formula import IDPool
    from pysat.solvers import Solver

    ids = IDPool()
    helpers = range(6, n+6)
    edges = {(i, j): ids.id() for j in helpers for i in range(j)}
    with Solver(name='cadical195') as solver:
        if budget is not None:
            solver.append_formula(CardEnc.atmost(list(edges.values()), budget, vpool=ids).clauses)
        if mode == 'cores':
            for v in helpers:
                incident = [e for k, e in edges.items() if v in k]
                solver.append_formula(CardEnc.atleast(incident, 3, vpool=ids).clauses)

        for row in ROWS:
            accepted = []
            for tail in product(range(3), repeat=n):
                w = (0, 1, 2) + row + tail
                conflicts = [e for (i, j), e in edges.items() if w[i] == w[j]]
                if row == bad:
                    solver.add_clause(conflicts)
                    continue
                # One Boolean variable per possible extension, equivalent
                # to absence of every edge violated by this extension.
                y = ids.id()
                for e in conflicts:
                    solver.add_clause([-y, -e])
                solver.add_clause([y, *conflicts])
                accepted.append(y)
            if row == bad:
                continue
            solver.add_clause(accepted)
            if mode == 'exact':
                solver.append_formula(CardEnc.atmost(accepted, 1, vpool=ids).clauses)
            if mode == 'strict':
                for y in accepted:
                    solver.add_clause([z for z in accepted if z != y])

        if mode != 'cores':
            if solver.solve() is not False:
                raise AssertionError((n, bad, mode, budget, solver.get_model()))
            return

        representatives = labeled = 0
        while True:
            status = solver.solve()
            if status is False:
                break
            if status is not True:
                raise RuntimeError('Incomplete graph enumeration')
            model = set(solver.get_model())
            graph = tuple(k for k in edges if edges[k] in model)
            counts = inventory(n, graph)
            if (len(graph) != budget or counts[ROWS.index(bad)] or counts.count(0) != 1
                    or len(set(counts)) < 3):
                raise AssertionError((bad, graph, counts))
            representatives += 1
            # At the budget, forbidding every selected edge simultaneously
            # blocks exactly this graph. Block all helper renamings too.
            orbit = set()
            for order in permutations(helpers):
                ren = tuple(range(6)) + order
                orbit.add(tuple(sorted(-edges[tuple(sorted((ren[i], ren[j])))] for i, j in graph)))
            for clause in orbit:
                solver.add_clause(clause)
            labeled += len(orbit)
        return representatives, labeled


def main():
    limit_memory(256)
    for n, mode, bound in ((3, 'decision', None), (4, 'decision', 8),
                           (4, 'strict', None), (4, 'exact', 10)):
        for bad in BAD:
            check(n, bad, mode, bound)
            print(n, bad, mode, bound, 'UNSAT')
    for bad, expected in zip(BAD, ((27, 3240), (15, 1800))):
        result = check(5, bad, 'cores', 10)
        if result != expected:
            raise AssertionError((bad, result))
        print(bad, result)
    print('Peak bytes', peak_memory())


if __name__ == '__main__':
    main()
