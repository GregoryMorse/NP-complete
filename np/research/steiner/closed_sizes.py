"""Closed size formulas for the registered Steiner SAT verifier."""

from np.families.steiner import SteinerTree


def _terminals_reachable(p: SteinerTree) -> bool:
    if len(p.terminals)<=1:
        return True
    root = p.terminals[0]
    neighbors = p.graph.adjacency
    seen = {root}
    frontier = [root]
    while frontier:
        for u in neighbors[frontier.pop()]:
            if u not in seen:
                seen.add(u)
                frontier.append(u)
    return all(u in seen for u in p.terminals)


def closed_sizes(p: SteinerTree, *, width_three: bool) -> tuple[int,int,int,int]:
    """Return variables, clauses, literal occurrences, and actual width."""
    if not _terminals_reachable(p):
        return 0,1,0,0
    edges = len(p.weights)
    if not edges:
        return 0,0,0,0
    vertices = p.graph.nvertices
    degree = tuple(map(len,p.graph.adjacency))
    terminals = set(p.terminals)
    active_arities = [d for v,d in enumerate(degree) if d and v not in terminals]
    rounds = vertices-1

    census_width = (edges+vertices+1).bit_length()
    census_cells = (edges+vertices+1)*census_width
    census_prefix = 2*(census_width-1)
    largest_cost = sum(p.weights)
    budget_cells = budget_prefix = budget_checks = 0
    if p.budget<largest_cost:
        budget_width = largest_cost.bit_length()
        budget_cells = sum(bool(a) for a in p.weights)*budget_width
        budget_prefix = budget_width-1
        budget_checks = budget_width-p.budget.bit_count()

    split = 0
    if width_three:
        split = (sum(max(d-2,0) for d in active_arities) +
                 rounds*sum(max(d-1,0) for d in degree))
    adder_cells = census_cells+budget_cells
    equality_gates = census_prefix+budget_prefix
    comparator_rows = census_width+budget_checks
    n = edges+1+len(active_arities)+2*vertices+rounds*(2*edges+vertices)+3*adder_cells+equality_gates+split
    m = (1+sum(d+1 for d in active_arities)+7*vertices+rounds*(8*edges+2*vertices) +
         10*adder_cells+3*equality_gates+comparator_rows+3*split)
    occurrences = (1+sum(3*d+1 for d in active_arities)+16*vertices+rounds*(20*edges+4*vertices) +
                   30*adder_cells+7*equality_gates+2*comparator_rows+6*split)
    return n,m,occurrences,3 if width_three else 2+max(degree)
