# Graph-subset dualities: counts, sizes and scoped optimality

All six direct maps between vertex cover, independent set and clique now
share one Lean ordinary-witness proof. Their source and destination witnesses
are full labelled Boolean subsets. Every signed integer threshold is retained,
including negative values, values larger than the order, and the empty graph.

Let the source have n vertices, m unordered nonloop edges and threshold k.
Put P=n(n-1)/2. The following are direct constructions: composing proof
lemmas does not materialize an intermediate reduction instance.

| Source | Destination | Output graph | Output threshold | Subset converter |
|---|---|---|---|---|
| Vertex cover | Independent set | G | n-k | Boolean complement |
| Vertex cover | Clique | complement G | n-k | Boolean complement |
| Independent set | Vertex cover | G | n-k | Boolean complement |
| Independent set | Clique | complement G | k | Identity |
| Clique | Vertex cover | complement G | n-k | Boolean complement |
| Clique | Independent set | complement G | k | Identity |

`SubsetDuality.reduction` proves both ordinary-witness inverse laws for all
six maps and the three identities. `count_eq` proves equality of complete
finite counts. Every accepted target subset is decoded, not only subsets
emitted by the encoder. These maps have factor one and also preserve decision.

The core facts are |S|+|V\S|=n, vertex cover iff its complement is independent,
and clique iff independent in the complementary graph. Threshold subtraction
is over integers: clipping n-k to zero is wrong. For example, independent set
on zero vertices with k=1 has no witness; its cover target has threshold -1
and no witness, whereas clipping that threshold to zero introduces one.

## Direct maps to SAT and 3SAT

The six V02 variants share ordinary witness inverses and closed size
formulas for every signed threshold. Write \(b=k\) for vertex cover and
\(b=n-k\) otherwise. Let \(c\) count edges for cover and independent set,
and nonedges for clique. In the arithmetic branch let \(d\) be the bit
length of \(n\) and \(z=d-\operatorname{popcount}(b)\).

| Source case | Variables \(N\) | Clauses \(M\) | Occurrences \(L\) | Maximum width |
|---|---:|---:|---:|---:|
| \(b<0\) | 0 | 1 | 0 | 0 |
| \(b=0,\ c=0\) | 0 | 0 | 0 | 0 |
| \(b=0,\ c>0\) | 0 | 1 | 0 | 0 |
| \(0<b<n\) | \(n+1+3dn+d-1\) | \(1+c+10dn+3(d-1)+z\) | \(1+2c+30dn+7(d-1)+2z\) | 3 |
| \(b>0,\ b\ge n\) | \(n\) | \(c\) | \(2c\) | 2 if \(c>0\), else 0 |

At zero cap every counted bit is false. The source word is all false
for cover and all true for independent set and clique. Its validity is
exactly \(c=0\). The compiler decides that condition from the edge
count and emits a zero-variable true or false formula. The true case
attains zero in every coordinate, and the false case attains all
four minima since any false CNF has at least one clause. These minima
apply to decision and exact counting. On the positive case, a strict
divisor requires at least two target assignments and at least one
variable. Such a variant offers no size gain.

The other active thresholds reuse the fixed-width adder and comparator.
Each arithmetic output bit is forced by the original subset. The
optimized compiler dominates the former one in all four coordinates
and uses strictly fewer variables on every nonempty zero-cap input.
Broader optimality for active cardinality bounds remains open.

Direct replay covers every graph through four vertices at every
threshold from \(-1\) through \(n+1\), with extra 128-bit thresholds.
It confirms both Python output modes and both inverse maps. The
zero-cap branch is smaller on 12 positive and 213 negative profiles.
The same typed backend closes 15 registered routes into Subset Sum,
Knapsack, Partition, finite CSP and binary CSP.
[Exact maps and bounds](formal/NPFormal/GraphSubset/ResolvedSubsetCardinality.lean) ·
[Route proofs](formal/NPFormal/GraphSubset/RegisteredSubsetRoutes.lean).

## Complete parameter vectors

Every destination has:

- n_v=n and m_e=m or P-m, according to the graph column above;
- k_target=k or n-k, with the exact signed width b_k=signed_width(k_target);
- vertex_id_bits=max(1,bit_length(n-1)), using one bit at n=0;
- witness_bits=n, the destination kind, and `at_most` semantics for cover
  or `at_least` semantics for independent set and clique.

`SubsetBounds.output_parameters` proves this entire vector, and
`GraphComplements.edge_count` proves P-m by counting all unordered pairs.
Complementation clears diagonal entries. The broader symmetric-table Lean
type permits input diagonal bits, so its unconditional involution theorem is
offdiagonal; whole-adjacency involution has an explicit irreflexivity premise.
The executable simple-graph frontend rejects loops.

For a signed integer z, let a=z when z>=0 and a=-z-1 otherwise. Its minimal
positive two's-complement width is 1+bit_length(a). Thus -128 fits eight bits,
while +128 needs nine. `SignedWidths` proves fitting, minimality, uniqueness,
the matching Python magnitude formula, and minimum common widths for arbitrary
finite integer lists. An empty list still has declared width one. Positive
width is a separate required premise of the range predicate.

Subtraction satisfies

```
signed_width(x-y) <= max(signed_width(x), signed_width(y)) + 1.
```

This gives an explicit bit-growth bound for n-k; fixed machine-word arithmetic
and unary threshold expansion are unnecessary.

## Two different optimality classes

`SubsetBounds.format_optimum` proves vertex, threshold-width and identifier-width
coordinate minima under an injective retained-source-vertex map, the same
transformed threshold, positive signed fields and unsigned identifiers covering
0 through N-1. The direct exact maps attain these coordinates. This format
bound applies to decision, exact and uniform competitors meeting those
hypotheses. It supplies no unrestricted edge lower bound.

`SubsetSignatures.fixed_codec_optimum` additionally proves a simultaneous
optimum in this explicit transformation class:

1. Source and target use the same n labelled vertices and no auxiliary
   Boolean witness coordinates.
2. The subset converter and k-or-n-k bound map are exactly those in the table.
3. For each source graph, the emitted adjacency table is independent of k.
4. Pointwise source/target witness equivalence holds for every signed k and
   every Boolean subset. This is stronger than decision equivalence or equality
   of aggregate counts.
5. Threshold and identifier fields use the declared signed/unsigned formats.

A two-vertex selected subset tests adjacency for independent set or clique.
Its Boolean complement does the same for vertex cover. At a loose threshold
(zero for independent set/clique, n for cover), cardinality does not suppress
these probes. `signature_unique` therefore identifies every offdiagonal edge
from the accepted labelled subsets. `target_semantics` connects any competitor
in the class to the already-proved source reduction. The emitted graph and
edge count are forced; the direct map attains them and the minimum field widths.

`candidateWitnesses` proves actual candidate witness inverses. The generic
`witness_factor_one` and its candidate adapter prove that a uniform count
factor must equal one on a positive instance in this class. Zero counts do not
justify that conclusion. Thus there is no positive strictly count-increasing
division alternative inside the class. Other codecs, auxiliary vertices,
threshold-dependent simplification and merely decision-preserving maps remain
separate possibilities, with no optimum claimed here.

Two retained controls explain these hypotheses. One-edge graphs on different
labelled vertex pairs have equal counts at every threshold but different
accepted subsets. Also, an empty three-vertex graph and a one-edge graph have
the same empty clique witness set at threshold three. Correctness at that one
restrictive threshold cannot identify the graph or replace the all-threshold
class assumption.

The size statements use n, m and declared bit widths. The conventional
polynomial-time interpretation assumes an explicitly represented vertex
universe, with input length at least n. These are not machine-runtime proofs
for a succinct format encoding an arbitrarily large isolated universe only by
its binary order. The project's machine-level runtime adapters remain open.

## Independent evidence

[SubsetFixtures](formal/SubsetFixtures.lean) and the independent
[checker](formal/check_subsets.py) include:

- 6,822 direct-map profiles: every undirected graph through order four, six
  larger graph profiles, all six directions, small boundary thresholds and
  signed thresholds around 2^127 and 2^128.
- 115,584 source and 115,584 target Boolean valuations, with all 28,496 accepted
  models and both reconstruction directions checked independently. There are
  3,752 positive and 3,070 negative profiles.
- 1,235 signed-width profiles and 15,789 range checks, 159 common fields and
  1,273 range checks, plus 305 subtraction profiles. Widths reach 130 bits.
- 210 complete small graph-signature comparisons and one restrictive-threshold
  control: 3,202 further predicate evaluations and 36 equal-count/different-
  labelled-witness controls.
- Fourteen deliberately corrupted graph, threshold, witness, width and
  inventory fixtures, each of which the ordinary checker must reject.

This adds 234,370 pointwise source/target comparisons to the main Lean/Python
audit. Scalar width/range profiles are recorded separately.
[Python regressions](tests/test_subset_duality.py) also audit 52,230 direct
maps on all 1,100 graphs through five vertices and every threshold from -1 to
n+1. Large free-count cases reach 2^257 without witness enumeration, including
wide signed bounds and vertex-ID width transitions.

The mutation harness prioritizes the changed profile and rejects missing
profile counts before solver replay. It still calls the same ordinary checker;
it caches no solver results and skips no validation. Full key/world inventories
remain mandatory. Current proof hashes and results are in
[verification.json](formal/verification.json), with scoped consumers in the
[optimality atlas](optimality_atlas.json).

## Reusable modules and remaining work

[SignedWidths](formal/NPFormal/SignedWidths.lean),
[GraphComplements](formal/NPFormal/GraphComplements.lean),
[VertexSubsets](formal/NPFormal/VertexSubsets.lean),
[SubsetDuality](formal/NPFormal/SubsetDuality.lean),
[SubsetBounds](formal/NPFormal/SubsetBounds.lean), and
[SubsetSignatures](formal/NPFormal/SubsetSignatures.lean) provide the shared
interfaces. Generic complement cardinality and positive-instance factor
uniqueness are in `FiniteRegions` and `Counting`.

## Worst-case order and ties

All six exact cross-conversions attain the smallest possible worst-case
vertex count n over arbitrary count-preserving maps. The hard source is
edgeless at threshold zero for Independent Set, edgeless at threshold n
for Vertex Cover, and complete at threshold zero for Clique. All 2^n words
work. Matching this count on n vertices forces the same target graph as the
direct conversion. Its signed threshold width is minimal among these ties.
This result also covers n = 0. [Lean proof](research/witness_width/WidthRigidity.lean).

[The shared argument](research/witness_width/README.md) applies to both
checked graph-to-ILP encodings for the column objective. The full size
tradeoffs, arbitrary decision reductions and Python refinement remain open.

These are classical dualities and elementary signature/field arguments.
No mathematical novelty is claimed. RR006 records reusable formal closure;
comparison with prior formal libraries remains pending.
