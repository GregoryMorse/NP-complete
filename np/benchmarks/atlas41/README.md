# Atlas 3.5 and 3.5.1 on folded clique covers

**Atlas 3.5 refuted both remaining line graphs and all 32 exact-count
UNSAT instances.** The same routing rule lifted 2/32 to 22/32 on a
second encoding of those graphs. After inspecting the ten misses, a
separate discovery change reached 32/32 on that encoding. The 64 SAT
neighbors stayed undecided. These are structural frontend results on
retired graphs with no CDCL backend. The [fresh competition study](../atlas42/README.md)
had zero net gains.

## RR192. One rank induction for multiple slots per selection

A vertex can belong to several overlapping cliques. Give each vertex
exactly d incidences, numbered independently at that vertex. Every
selected vertex then consumes d distinct slots. If k vertices must be
selected and h < d k, only h+1 demands are needed for a contradiction.

For a concrete example take the edges of K11 as the 55 inputs.
The edges incident to a common endpoint form a clique. Choosing an edge
uses its two endpoints. Six disjoint edges would need 12 endpoints
among 11. The compiler discovers the cliques directly in the conflict
graph. Neither the original graph nor its name is an input.

[Search](../../native_sat/rank_cover.hpp) tries a conventional partition
first. A bounded greedy pass over maximal cliques maximizes the number
of vertices with residual demand, using total remaining multiplicity
to break ties. It can reuse a clique, dropping saturated members.
There is no intersection restriction. On dense candidates or n = 2k-1,
with k at most 38, it tries degree two before the ordinary forest.
Otherwise it tries the forest first. Degrees three and four are
fallbacks. Search is incomplete.

[Projection](../../native_sat/rank_projection.hpp) checks every incidence,
each pair of vertices in its clique, the multiplicity at each vertex
and the disjointness of the remaining components. The remaining
[conditional trees](../../native_sat/rank_slots.hpp) can share one mux
circuit. Copy their slots d times, once per side. For example L(K11)
plus a five-cycle uses 11 static slots and two copies of a conditional
two-slot assignment. Eight selections need 16 slots and only 15 exist.
Taking the five cycle edges as five more static slots would leave a tie.

For zero-based demand q the rank is floor(q/d) and the side is q mod d.
A writer for slot g needs both its routed literal and a live event of the
specified rank. A reader for the wrong side excludes that occupant
outright. For identical sides and different ranks use the local event
mutex. For different vertices use the original edge or conditional
slot exclusion. This gives one pairwise exclusion per slot and demand pair.

[Exact counts](../../native_sat/prefix_ranks.cpp) advance the shared
flag to min(d t, h+1) on reaching count t. The intermediate sides of a
conditional increment need one extra implication each before the final
side closes the step. The general cost is [RR190](../atlas39/README.md)
with h+1 demands, the expanded role and live writer counts, plus these
intermediate implications. There is still just one Hall contraction.
For n = 2k-1 the zero state on diagonal k has been removed. Its negative
unit is required in place of its missing pair exclusion. A balanced
state on the short C5 diagonal gets its polarity from the state clause.

### Exact-count line graphs

| Underlying graph | Inputs | Target k | Old additions | New additions | Hall tail only | Solve ms | Check ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| K7 | 21 | 4 | 5,219 | 2,062 | 1,155 | 3.30 | 4.50 |
| K9 | 36 | 5 | 59,842 | 4,399 | 2,505 | 3.91 | 6.35 |
| K11 | 55 | 6 | miss | 8,056 | 4,631 | 5.63 | 10.13 |
| K13 | 78 | 7 | miss | 13,329 | 7,709 | 7.24 | 15.41 |

Times are single matched trials including launch, with verification
separate. H(h) = (11 h^3 - 6 h^2 - 2 h)/3. For K11 the prefix and
projection use 3,425 additions, and for K13 they use 5,620.
Both widths, two higher folds on powers of cycles, signed shuffles,
standalone odd cycles, a conditional mix and satisfiable neighbors
are covered by the [native tests](../../tests/test_native_fold.py).

## RR193. Sequential counters as a second source of ranks

Take the same graph with a target k. Use a triangular forward Sinz
counter on the complements with upper bound n-k. Any feasible
independent set of size at least k has a subset of size exactly k, so
the two encodings agree on existence. Their witness counts can differ.

[Omission recovery](../../native_sat/threshold.cpp) retains the original
fast partition rule. When it fails, the same projector consumes drops on
the repaired counter diagonals. A drop forces the input false. Two drops
at the same position on distinct diagonals clash by carry and nesting.
Each slot demand follows from the entire diagonal using the conditional
routing clauses. Logical ranks no longer depend on having exact one-hot
counter states. The proof still uses only the supplied CNF and standard
extension and propagation steps.

| Retired UNSAT neighbors | 3.4 | Frozen 3.5 | Follow-up 3.5.1 |
|---|---:|---:|---:|
| Exact count | 30/32 | 32/32 | not rerun |
| Forward counter | 2/32 | 22/32 | 32/32 |

The 20 new counter decisions in 3.5 used conditional slots 15 times,
folded slots four times and a static projection once. The ten remaining
misses each had an input of degree below three. Two also had an isolate.
Two targets exceeded the old 30-slot proposal limit.

A second proposal in 3.5.1 uses signed ternary incidence. A pair of
degree-two endpoints or a leaf adjacent to a high-degree vertex can now
seed the graph. Repeated increments propose internal isolated inputs.
After validating the chain, scan for all signed exclusions between its
inputs. The new proposal allows n-L-1 up to 74, retaining the 160-input,
50,000-clause and 30,000-variable screens and the shared projection limits.
An isolated endpoint without sufficient increments can still be missed.

The [separate replay](sparse41.json) used exactly the same 64 Sinz input
digests. Twenty proofs used conditional slots, four folded slots and
eight the omission path. The median for the 32 verified refutations
was 11.75 ms. No extension was granted. This replay measures the repair
on known misses. The 3.5.1 binary was not in the held-out comparison.

## Why ZC-512 stays open

Both timed arms reached the 100 ms limit on `a917b02a`. Without that
limit 3.5 returned a miss in 151 ms. We reloaded the original CNF,
checked the exact-count clauses, enumerated all 1,004 maximal cliques
and rechecked the [integer weights](../atlas36/audit.json).
Their sum W is 6,874,997. Every clique weighs at most B = 100,002.
Each vertex weighs at most 100,000.

Any static d-fold cover has h B >= d W. Since W > 67 B, no static
multiplicity can refute target 67. The same summation rules out a
fractional clique cover of cost below 67. This bound includes mixed
static weights.

| d | Minimum slots from weights | Maximum to refute | Minimum all-negative path depth |
|---:|---:|---:|---:|
| 1 | 69 | 66 | 3 |
| 2 | 138 | 133 | 3 |
| 3 | 207 | 200 | 3 |
| 4 | 275 | 267 | 2 |

Along a path with j negative vertex decisions, total weight drops by
at most 100,000 j. The last column gives the first j at which that
argument stops ruling out a leaf with this d. The solver caps projected
slots at 75, proof additions at two million and estimated hint work
at 16 million. Its conditional search requires components of at most
96 vertices. ZC is connected. The dual does not exclude deeper
branching, stronger inequalities or a different refutation.

## Evidence and scope

[FoldedSlots.lean](../../formal/NPFormal/FoldedSlots.lean) proves the
general rank-side obstruction, the injectivity and range of copied
slots, and the arbitrary-multiplicity dual bound. It checks H(11) and
H(13) by kernel reduction. The [counter](../../formal/NPFormal/HallTransport.lean)
and [exact-state](../../formal/NPFormal/PrefixRanks.lean) lemmas supply
the two notions of rank. Lean does not verify the C++ detector or emitter.

The [runner](run.py) pins the two Linux frontends and checker from
studies 39 and 41. It reproduces [study 40](../atlas40/graphs40.json)
from its generator, checks the optimum controls, writes the second
encoding with signed permutations and verifies SAT witnesses before
renaming. An initial retired diagnostic lost the statistics line when
a buffered read consumed the short trace's output. No scores survived
that attempt. Commit `9eb2e82` reads the whole diagnostic response and
the study was run again from the start. The timed controller did not
change. The [archive](results41.json) has 258 timed trials, including
the public pair, and five direct diagnostics.

Run `python -B -m np.benchmarks.atlas41.run` from a clean Linux study
directory with the pinned 3.4 binary as `prior-front` and 3.5 as
`atlas-front`. After building 3.5.1 at `2ab0407`, run
`python -B -m np.benchmarks.atlas41.sparse` with that result file.
Across both studies, lrat-check accepted every reported proof, and
[strict replay](../atlas33/strict.py) checked all 72 distinct traces
with 3,730,471 additions. The [evidence tests](test_evidence.py) check
input hashes, paired scores, bound arithmetic and trace totals.
