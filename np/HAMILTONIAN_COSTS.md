# Hamiltonian cycles and unsigned TSP costs

The ordinary undirected-Hamiltonian-to-TSP construction now uses zero/one
costs, with the positive metric construction retained as a separate scenario.
Both preserve the actual canonical tour, so their counting contract is a
bijection with factor one. No division is necessary. The same maps therefore
satisfy decision and positive-uniform contracts; a strictly increasing factor
has not been asserted or manufactured.

## Constructions and complete parameters

For an undirected simple source with n vertices and m edges, put
P=n(n-1)/2. Complete symmetric matrices have zero diagonal. Rooted tours start
at vertex zero, and reversal is counted once by requiring the second vertex
to be smaller than the last. There are no tours for n<3 on either side.

| Parameter | Ordinary H05Z | Positive metric H05 |
|---|---|---|
| Source-edge cost | 0 | 1 |
| Source-nonedge cost | 1 | 2 |
| Destination vertices N | n | n |
| Destination undirected pairs M | P | P |
| Weight width b_w | 1 | 2 |
| Budget B | 0 | n |
| Budget width b_B | 1 | max(1,bit_length(n)) |
| Integer payload M*b_w+b_B | P+1 | 2P+max(1,bit_length(n)) |
| Declared-format tour_sum_bound | n | 3n |
| Tighter construction-specific tour bound | n | 2n |
| Count factor | 1 | 1 |

The payload counts the declared unsigned weight fields for the unordered
offdiagonal pairs and the budget field. It excludes vertex identifiers,
headers, Python object overhead and any duplicate storage in the executable
matrix representation. It is not a claim about an unspecified file format.
The executable parameter vector uses n*(2^b_w-1) as its uniform arithmetic
bound. For H05 that is 3n; its actual 1/2 cost alphabet additionally gives the
tighter 2n bound. The generic TSP-to-CNF encoder retains the uniform bound.

If a tour uses r source nonedges, its cost is respectively r or n+r.
The budget test holds exactly when r=0. The encoder and decoder retain the
tour, and every accepted destination tour is a source cycle. Hence both
inverse laws hold, rather than merely an aggregate count equality.

`hamiltonian_to_tsp(graph)` selects H05Z;
`hamiltonian_to_tsp(graph, zero_one=False)` selects H05. Ordinary composed
routes prefer H05Z. Three explicitly marked metric reference routes retain
H05 for SAT, 3-SAT and directed Hamiltonian cycle sources.

For the four-cycle, both outputs have exactly one canonical tour, while the
integer payload falls from 15 bits to 7. Zero/one costs are not always metric:
on that same positive instance w(0,2)=1 but w(0,1)+w(1,2)=0. Positive 1/2
costs satisfy positivity off the diagonal and the triangle inequality. Thus
H05 remains useful when metric output is a requirement.

## Precisely scoped optimality

`HamiltonianCosts.unsigned_format_optimum` quantifies over complete unsigned
TSP targets with positive declared field widths and an explicit injection
from all source vertices into target vertices. This gives N>=n, M>=P,
b_w>=1 and b_B>=1, so the payload is at least P+1. H05Z simultaneously
attains these bounds. These format bounds hold without presupposing target
correctness, so in particular apply to correct decision, exact and uniform
constructions within this class.

`positive_format_optimum` is a separate bound for the retained-vertex
positive two-cost format: a nominal bad cost at least two must fit b_w,
and B>=N. These assumptions imply b_w>=2 and
b_B>=max(1,bit_length(n)); H05 attains the resulting payload bound. The
nominal bad-cost capacity is part of the hypothesis even on an input with
no nonedges. This is not an optimum over every metric TSP encoding.

Both statements exclude encodings that discard or identify source vertices,
choose a different output format, use implicit or zero-width fields, or
exploit instance-specific decisions to emit a constant yes/no instance.
They do not prove global optimality of arbitrary polynomial reductions,
TSP-to-SAT arithmetic encoders, or any complete k=50 route. Strict-factor
attainment and its possible size tradeoffs remain separate obligations.

## Reusable cost and support proofs

`WeightedCosts` proves, for every finite list and nonnegative baseline a
which is a lower bound on every cost,

```
sum(w) = length(w)*a + sum(w-a).
```

If B>=length(w)*a, the original budget test is equivalent to the residual
test with budget B-length(w)*a. If B is smaller, there is no solution.
Natural subtraction is saturating: omitting either the lower-bound premise
or the budget-room guard makes the proposed equivalence false. Both failed
premises have retained counterexamples.

`WeightedTours.tightReduction` proves an exact, same-tour reduction when
every offdiagonal cost is at least a and B=n*a: keep precisely the
offdiagonal edges of cost a. A tour is feasible exactly when it is a
Hamiltonian cycle of this support graph. Smaller budgets are infeasible.
For a slack budget the support equivalence can fail: triangle costs (0,1,1)
and B=2 have a TSP tour and no all-minimum Hamiltonian cycle.

This verifies the semantic contract behind the existing native TSP support
branch. It is a concrete reuse of Hamiltonian solving in the weighted
domain. The mutable solver implementation, scheduling, explanation size and
performance improvement are separate verification and benchmark tasks.

`BinaryWidths` defines positive unsigned widths, proves that the value fits,
and proves minimality among positive widths. It shares the existing binary
digit/depth proof instead of enumerating a fixed machine-word range.

## Proof and independent boundary evidence

The production modules are [SymmetricGraphs](formal/NPFormal/SymmetricGraphs.lean),
[WeightedCosts](formal/NPFormal/WeightedCosts.lean),
[BinaryWidths](formal/NPFormal/BinaryWidths.lean),
[WeightedTours](formal/NPFormal/WeightedTours.lean), and
[HamiltonianCosts](formal/NPFormal/HamiltonianCosts.lean).
`SymmetricGraphs` is also shared with native bidirection.

[TSPFixtures](formal/TSPFixtures.lean) and the independent
[Python checker](formal/check_tsp_costs.py) cover:

- All undirected graphs through four vertices plus empty, complete and cycle
  graphs on five vertices: 25,985 source and 51,970 target raw functions,
  both alphabets, complete independent accepted-tour inventories and both
  witness-map directions.
- 618 unsigned-width cases, including powers of two and their neighbors
  through 2^128+1, requiring up to 129 bits.
- 4,686 cost-list/baseline profiles, including the empty list, with 234,300
  original/residual budget evaluations and explicit failed-premise controls.
- 1,024 three-vertex weight/budget profiles: 27,648 source functions and
  1,728 tight-support target functions, with every accepted inverse checked.
- Nine deliberately corrupted width, budget, map, premise and inventory
  fixtures, each of which must be rejected.

These add 341,631 pointwise comparisons. Separately,
[test_tsp_costs.py](tests/test_tsp_costs.py) checks both constructors on all
1,100 undirected graphs through five vertices, all 729 four-vertex ternary
weight matrices across nine budgets, numeric boundaries, formula/registry
agreement, metric route retention and strict payload improvements.
The [Lean report](formal/verification.json) and
[full Python report](results/verification.json) identify the current verified
source hashes and actual run results; test counts do not replace the
arbitrary-size kernel proofs.

## Research status

Subtracting a constant from every tour edge, the classical 1/2 construction,
and minimum-support reasoning are established elementary techniques.
No mathematical novelty is claimed. RR006 records the reusable formal
closure, the smaller ordinary production encoding and explicit scenario
retention. Comparison with prior formal libraries remains pending.
