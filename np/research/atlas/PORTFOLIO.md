# Exact route portfolios

For each of [390 ordered pairs](comparisons.csv), the [selector](portfolio.py)
chooses a complete transformation for the actual input. The [audit](../../results/atlas-routes-lean.json)
records 2,351 distinct programs counted across those pairs. The smallest
portfolio has two programs, the largest has 38.

## What is optimal

Fix the source instance and the ordered pair. For each eligible route let
bᵢ be the number of UTF-8 bytes in the portable [instance JSON](../../testing/fixtures.py)
of its i-th output, including the model tag and declared widths. The encoder
uses no extra whitespace and no ASCII escaping of non-ASCII characters.
Exclude the common source and all witness and browser metadata.

The two prices are final bytes B and total emitted bytes T = ∑ bᵢ, including
the final output. Neither price measures runtime or peak memory. Programs
with equal prices are retained. The Pareto set contains exactly the programs
for which no competitor is at most as expensive on both prices and cheaper
on at least one. Every discarded program has a retained competitor no worse
in either coordinate. Thus for any cost nondecreasing in B and T, at least
one minimizer remains. The default chooses the smallest B and then T.
The Python interface also accepts nonnegative integer weights.

This comparison allows choosing a different program for each input. A rival
selector restricted to the same menu cannot beat the minimum on any input.
The choice uses the input alone. Both witness maps use the same path. This
is a finite portfolio result. It leaves open unrestricted gadget design,
native parameter minima, other serializations, alternative counting contracts
and symbolic tradeoff regions over arbitrary inputs.

## Which programs compete

* Keep every tested, certified, direct bijective registry edge except self-loops.
  For each distinct pair find the shortest distance d. Include every path
  with at most max(2,d) edges. The largest d here is four. The implementation
  aborts on a truncated search. A repeated vertex would allow shortening the
  walk, which is impossible at distance d. When d is one, a two-step walk
  between distinct endpoints cannot repeat a vertex without a self-loop.
  Thus the Lean walk enumeration and the Python simple paths agree.
* Add every approved exact composed fallback for these endpoints and the
  corresponding [atlas program](comparisons.csv). Deduplicate by step word.
  An atlas step may use a compact final gadget or simplify an earlier stage.
  These programs are scoped research alternatives. Registry admission is
  unchanged.
* For perfect 3DM sources also try each program after peeling triples forced
  by a coordinate of degree one. Every perfect matching must contain that
  triple. Removing its coordinates and all conflicting triples gives a
  bijection by deleting and reinserting forced and forbidden bits. Isolated
  coordinates remain present. For labeled 3-coloring to variable-palette
  coloring, an edgeless input with n ≥ 2 also admits a single vertex with
  3ⁿ colors and the base-three rank as its color. Other inputs use the
  ordinary inclusion. The extra palette bits are included in the price.

For each fixed pair a constant number of bounded compositions is compared.
This preserves polynomial time under polynomial-time candidate and pricing
assumptions. Some compiled outputs can still be very large. The 1.65 GB
process limit applies to the verification command. The callable selector is
for research inputs and does not install a memory limit in its caller.

## A tradeoff that changes the winner

```python
from np.families.set_matching import ThreeMatching
from np.research.atlas.portfolio import best

p = ThreeMatching((1, 1, 1), ((0, 0, 0),), 0)
small = best(p.kind, 'set-cover', p)
light = best(p.kind, 'set-cover', p, output_weight=0, total_weight=1)
assert small.cost == (97, 477)
assert light.cost == (114, 437)
assert small.reduction.decode(small.reduction.encode((True,))) == (True,)
```

The smaller final set system goes through Set Packing, Independent Set
and Vertex Cover. The lower total goes through binary ILP, SAT or 3SAT,
and Dominating Set. Both preserve the empty selection and the one-triple
selection. On this profile the two cost vectors tie when 17 times the
output weight equals 40 times the total weight.

## Verification boundary

[Portfolio.lean](Portfolio.lean) proves the bounded enumeration law, the
nondominance criterion, coverage of rejected points and preservation of
unique witness fibers under input-dependent selection. It assumes correct
individual witness maps and prices. The [identity theorem](IdentityCost.lean)
separately proves simultaneous minima for position-retaining maps.
[RawCounts.lean](RawCounts.lean) checks the involutions used in the
[raw count classification](../../PARSIMONY_LIMITS.md).

The verifier reconstructs all portfolios and compares Python paths to Lean
walks and Python Pareto indices to Lean indices. Three profiles per pair
include negative, positive and worked examples. The worked set uses a
small positive TSP control also used on the positive boundary. Of 7,053
prices, 7,031 were checked against generated instances. The 22 outputs
above four million bytes were priced symbolically and all were dominated.
Every retained output was generated. There were 6,334 independent target
enumerations and 7,169 source witness round trips. At least one strictly
dominated program occurred on 206 pairs. The other 184 had no strict
domination in these probes. Sixteen profiles had distinct incomparable
prices on their frontier.

For terminal TSP matrices each weight is one digit, so for n > 0 the
array adds 2n² + 2n − 1 bytes over an empty array. For an undirected graph
with m > 0 edges, add 4m − 1 plus the sum of endpoint digit lengths over
all incidences. Use vertex degrees for private cut paths and subtract the
palette graph's incidences from a complete graph for clique partition.
These shortcuts avoid constructing large losing outputs.

From the repository root with the pinned Lean library built, run

```shell
python -X utf8 -B -m np.research.atlas.verify
python -X utf8 -B -c "from np.optimality.atlas import write_manifest; write_manifest()"
python -X utf8 -B -m np.atlas.build
python -X utf8 -B -m unittest np.tests.test_route_portfolio np.tests.test_formal_artifacts np.tests.test_reduction_atlas
```

The [receipt](../../results/atlas-routes-lean.json) includes paths, per-profile
price tables, zero-based retained indices, raw count probes, declaration
dependencies and source hashes. The generator withholds the focused
components when the receipt or program lists no longer match.
