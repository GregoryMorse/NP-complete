"""Named, limited final-stage comparisons for exact routes of the atlas."""

from collections import Counter
import csv
from pathlib import Path


FAMILIES = {
    'clauses': (
        ('sat', '3sat'), 'Minimum clause core', 'basis_minimum',
        'Fix the emitted variables and literal sets after removing tautologies. Each old clause must contain a retained clause. The minimal sets give the fewest clauses and occurrences under this single-clause justification.'),
    'gates': (
        ('circuit-sat',), 'Minimum clause gates', 'basis_minimum',
        'Fix the input bits, shared inverters, one OR per nonsingleton clause and final conjunction. Under single-clause subsumption, the inclusion basis minimizes gates and wire occurrences.'),
    'penalties': (
        ('qubo-threshold',), 'Minimum penalty variables', 'basis_minimum',
        'Fix the verifier and the private OR penalty chain with a binary terminal. Under single-clause subsumption, each mandatory clause of width d costs max(0,d−2) helper bits. The basis minimizes variables, with no claim on coefficient widths.'),
    'palette': (
        ('vertex-clique-partition',), 'Minimum palette order', 'basis_minimum',
        'Fix the palette complement, one shared vertex per negative variable and four vertices per binary update. Single-clause subsumption forces every minimal clause. This minimizes vertices. Empty and contradictory cases use fixed shortcuts.'),
    'bounds': (
        ('binary-ilp','pseudo-boolean-sat'), 'Minimum row basis', 'basis_minimum',
        'Retain the columns. Each original row must be implied by one retained row with identical left side and relation. Keep the tightest bound and each distinct equality. This minimizes rows and nonzeros in this class.'),
    'square': (
        ('max-cut',), 'Minimum private wires', 'private_square_minimum',
        'Fix the signed cut polynomial. Use one unit edge per contact, at most one direct positive edge per pair, and private simple parity paths with a two-edge loss for a wrong clone. The square minimizes vertices and edges. Unit-only and constant branches are fixed.'),
    'covers': (
        ('directed-hamiltonian-cycle','undirected-hamiltonian-cycle','directed-hamiltonian-path',
         'undirected-hamiltonian-path','st-directed-hamiltonian-path','longest-path','longest-cycle'),
        'Minimum cover support', 'support_minimum',
        'Fix the vertices. Preserve all permutation covers of the directed adjacency, allowing subtours and both orientations. One dummy closes a spanning path. The union of supported arcs or edges is the unique smallest subgraph in this class.'),
    'costs': (
        ('tsp',), 'Minimum field widths', 'payload_minimum',
        'Fix cities and the dense unsigned matrix format. Zero for an edge and one for a missing edge with budget zero attain the one-bit floor for every entry and the budget.'),
    'sets': (
        ('set-cover','hitting-set','exact-cover','set-packing'), 'Minimum obligations', 'basis_minimum',
        'Fix indexed choices. A covering requirement can use one contained requirement, a packing conflict group can use one containing group, and an exact group needs identical support. Minimize obligations and incidences.'),
    'triples': (
        ('1-in-3sat','nae-3sat'), 'Minimum triple basis', 'basis_minimum',
        'Fix variables and required literal multisets up to position permutation, also allowing simultaneous sign reversal for NAE. Minimize the number of triples.'),
    'colors': (
        ('graph-coloring','list-3-coloring','precoloring-extension-3'), 'Minimum conflict edges', 'support_minimum',
        'Fix each color domain and the compatibility table for every pair before global propagation. Exactly the adjacent pairs with a common allowed color require an edge.'),
    'capacity': (
        ('x3c','3-dimensional-matching'), 'Minimum coordinate capacity', 'triple_capacity',
        'Keep the k selected indexed triples of a perfect matching as k disjoint triples. Require ambient capacity for such a selection on each input. Three disjoint coordinates per chosen triple force total universe size at least 3k.'),
    'amounts': (
        ('partition','subset-sum','knapsack'), 'Minimum integer scale', 'payload_minimum',
        'For each fixed vector including its target, compare its primitive nonnegative integer direction and all positive integer multiples. The primitive attains minimum unsigned field widths. Knapsack scales the two tests independently.'),
    'conflicts': (
        ('clique','independent-set','vertex-cover'), 'Minimum pair support', 'support_minimum',
        'Keep indexed triples and preserve every two-choice compatibility test before the cardinality bound. For vertex cover test excluded vertices. The forbidden pairs force the conflict edges, or the allowed pairs force the clique edges.'),
}

BY_TARGET = {t: k for k, (targets, *_) in FAMILIES.items() for t in targets}
UNCHANGED = {'capacity','conflicts','costs'}


def plans(entries):
    """Rebuild the reviewed comparisons independently of new proof attachments.

    Only the pair list is an input. Derive the programs from the executable
    registry so an index replay can still detect changes to the chosen steps.
    """
    with Path(__file__).with_name('comparisons.csv').open(encoding='utf-8', newline='') as stream:
        pairs = [(r['source'], r['target']) for r in csv.DictReader(stream)]
    pending = set(pairs)
    if len(pending) != len(pairs) or any(s == t for s, t in pairs):
        raise ValueError('Expected distinct off-diagonal comparisons')
    for e in entries:
        s, t = e['source'], e['target']
        if (s,t) not in pending or e['counting'] != 'bijective' or e['status'] != 'tested':
            continue
        key = e['id']
        steps = list(e.get('steps', [key]))
        if (t=='tsp' and steps[-1]!='H05Z') or key.endswith('palette'):
            continue
        pending.remove((s,t))
        family = BY_TARGET[t]
        if family not in UNCHANGED and not key.startswith('AT-assert-'):
            if steps[0] == 'B07-3sat' and len(steps)>1:
                steps[0] = 'AT-assert-3sat'
            if s == 'steiner-tree' and len(steps)>1 and steps[0] == 'K25-verifier-steiner-tree-3sat':
                steps[0] = 'AT-min-'+steps[0]
            steps[-1] = 'AT-min-'+steps[-1]
            key = 'AT-min-'+key
        yield dict(id=key, source=s, target=t, steps=steps, counting='bijective', status='tested', family=family)
    if pending:
        raise ValueError(f'No eligible exact routes for {sorted(pending)}')


def summary(index):
    return dict(pairs=len(index), families=dict(Counter(r['family'] for r in index.values())),
                global_optimality=False, evidence='Scoped mathematical bounds with executable Python checks',
                plans=list(index.values()))
