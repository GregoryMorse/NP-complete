# Vertex clique partitions: exact unordered blocks

Rank 49 uses [CliquePartition](families/partitions.py): a simple undirected labeled graph and a signed block bound k. Witnesses are partitions of all vertices into at most k nonempty clique blocks. A restricted-growth vertex-label vector uniquely names each unordered partition: the first label is zero and each later label is at most one plus the previous maximum. Negative k admits no partition, including on the empty graph. For n=0 and k>=0 the empty partition is one witness. Bounds above n add no choices.

Record n_v,m_e,k,b_k, vertex/block ID widths, endpoint/integer payloads and witness width. Block label capacity is min(n,max(0,k)); the witness has n max(1,bit_length(capacity-1)) bits. The source definition is distinct from edge clique cover and from raw labeled coloring. [The primary GT15 review](research/source_reviews.json) remains an optimization-to-decision classification review, rather than an automatic source-record alias promotion.

## Exact direct bridges

Complementation turns clique blocks into independent color classes while preserving the same restricted-growth vector. CP02 accepts only explicitly normalized coloring; CP03 returns normalized variable-palette coloring. Their graph dimensions are N=n, M=binomial(n,2)-m, with K=min(n,source palette/bound). A negative partition bound emits a fixed false coloring (one vertex, zero colors). This does not apply a color-factorial division.

CP01 emits the shared physical palette/unique-OR construction directly and complements its graph. It does not call the public SAT-to-coloring reduction or a solver. First remove tautologies, repeated literals and duplicate clauses, retaining every declared variable. An explicit empty clause emits the empty partition instance with bound -1. Zero variables and no remaining clauses emit the empty true instance.

For other palette instances let a be the number of distinct negated variables, g=sum(max(clause_width-1,0)), u the number of distinct signed units and h the number of clauses of width at least two, all after normalization. Then

    N = 3+n+a+4g
    E_palette = 3+n+2a+10g+u+h
    M = binomial(N,2)-E_palette
    K = 3.

The first three palette vertices are mutually adjacent before complementation. In the partition graph they must occupy three distinct blocks. Restricted-growth order fixes their labels to 0,1,2. Every other block contains one of these anchors. The Boolean wires and fully determined OR helpers therefore give exactly one partition for each satisfying assignment, with the existing explicit inverse. Normalization preserves assignments on the full declared universe. Duplicate/tautological raw forms do not need separate larger gadget implementations.

The alternative `free_encoding=matching` changes only a formula with no remaining clauses: N=2n,M=n,K=2n, with n disjoint edges. Each edge either merges its endpoints or splits them. These independent choices encode the n Boolean bits; the decoder tests equality within each pair. The canonical block labels advance as pairs are processed. Counts are exactly 2^n. This sparse form and the palette form have crossing graph-size/bound costs; both are recorded. Their preferred positive fixtures exercise all eight assignments of three free variables.

### Lean witness maps and free-variable size bounds

The CP01 proof normalizes signed clauses while keeping every declared bit. It checks the palette anchor order, the matching label advance and both witness inverses. CP02 and CP03 reuse one complement proof for restricted-growth words, including bounds above the graph order, negative partition bounds and the empty graph. The shared proof composes through registered routes with a typed CNF prefix. The complement edge count uses the actual distinct palette edge tape. [SAT proof](research/clique_partitions/SatCliquePartitions.lean) · [Bound proofs](research/clique_partitions/CliquePartitionCosts.lean) · [Replay](results/clique-partitions-lean.json).

For any clique-partition target with M edges, record one bit per edge for whether its endpoints share a block. Nonadjacent endpoints must belong to different blocks, so those bits determine the entire partition. This gives a capacity of at most 2^M witnesses. With n free Boolean bits, exact counting requires at least n edges. Every strictly larger uniform count requires at least n+1. Matchings of n and n+1 edges attain the respective minima, the latter with a factor-two witness codec. In the degree-at-most-one class they also minimize vertices, using 2n and 2(n+1). The empty true target attains zero vertices and edges for decision. These size claims concern the free-variable case. The factor-two construction is a proof witness with a larger edge count than the exact matching.

## Direct SAT encodings

The one-hot encoder gives vertex i the d_i=min(i+1,K) labels allowed by restricted growth, where K=min(n,max(0,k)). Each row has exactly one true label. Selecting label a>0 requires some earlier vertex labeled a-1. Every nonedge forbids the same label at its two endpoints. These conditions are precisely the clique partition predicate.

Lean verifies the raw and compact one-hot layouts at both registered clause widths. The proof shares the variable-width exactly-one row compiler and the functional clause prefixes used by other families. It establishes both witness inverses and the live variable, clause, occurrence and width equations. The audit compares all 57 emitted clause tapes and 417 Python witness pairs, with 258 pairs replayed in Lean under the source enumeration cap. [One-hot compiler](research/clique_partitions/PartitionOneHotCNF.lean) · [Replay](results/clique-partition-one-hot-lean.json).

Let I=sum d_i, D=sum binomial(d_i,2), P=sum over i and 1<=a<d_i of (i-a+2), and F=sum over nonedges i<j of d_i. For the nonconstant raw direct form:

    n_SAT = I
    m_SAT = I+D+F
    L_SAT = I+2D+P+2F.

Compact exactly-one rows use fully defined prefix ORs, with a three-input terminal. The <=3-CNF emitter also splits long clauses by uniquely defined OR prefixes. No auxiliary assignment is existentially forgotten.

The binary form uses [functional value precedence](encodings/value_precedence.py). Vertex i has bit_length(d_i-1) input bits, with vertex zero fixed without an input. Shared maximum states enforce c_i<=1+max(c_0,...,c_{i-1}), and direct binary bounds restrict each label domain. Nonedges require unequal binary words. Full comparison, increment, XOR and multiplexing definitions determine every internal value. The prefix construction is O(n log K), apart from nonedge tests. It avoids the older verifier's comparison with every previous incremented word. A 64-vertex complete-graph scenario checks its lower literal cost against the compact one-hot <=3-CNF form, plus concrete large inverse/evaluation cases.

On the complete graph, every label a in the triangular domain at vertex i occurs in a valid partition. Assign vertex j the label min(j,a). A standalone decoder for row i must therefore distinguish d_i possibilities, which needs at least bit_length(d_i-1) bits. Lean checks the lower bound and the attaining bit codec, including zero bits for a singleton row. This is a minimum for the raw label fields with separate decoders. [Row proof](research/clique_partitions/PartitionDomains.lean).

On a complete graph with effective bound two, the binary compiler emits just the n-1 labels after vertex zero. Every such bit word is already a canonical partition, so the exact target has `(n-1,0,0,0)` in variables, clauses, literal occurrences and actual width. The exact variable minimum follows from Boolean assignment capacity. Strict uniform recovery requires at least n variables and attains that bound with a single free tag and divisor two. The zero-variable true formula attains the decision size minima. The factor-two comparison has one additional variable, so the registry keeps the exact construction. At n=16, the general width-three circuit emits (178,528,1284) in variables, clauses and occurrences. The shortcut emits (15,0,0). [Minimum and witness proofs](research/clique_partitions/PartitionBinaryMinima.lean).

The binary Lean model preserves the interleaving and order of gates and assertions. On its general branch, let R be the sum of input row widths, A and O the fresh AND and OR gates, X the fresh XOR gates, and G and S the number and total length of normalized guards after width splitting. Prefix gates contribute to O. The outputs are `N=R+1+A+O+X`, `M=1+3(A+O)+4X+G`, and `L=1+7(A+O)+12X+S`. The false rail contributes the initial variable and unit clause. The proof checks parameter sums and the width-three bound. [Binary compiler](research/clique_partitions/PartitionBinaryCNF.lean) · [Replay](results/clique-partition-binary-cnf-lean.json).

On the complete two-block family, Lean verifies that the binary cube strictly reduces clauses and weakly reduces every other size coordinate of either one-hot emission. The comparison covers both width modes. [Layout proof](research/clique_partitions/PartitionOneHotCompare.lean) · [Verification](results/clique-partition-layout-comparison-lean.json).

Both encoders use constant true/false forms when the source has at most one known witness. The [shared recipe algebra](encodings/recipe_sizes.py) accounts for variable OR fan-in, constant folding, sharing, comparisons and splits before emitting clauses. Complete formulas include actual/promise width and ID/witness bits. `clique_partition_cnf_frontier` deduplicates identical targets and removes actual componentwise dominance in (n,m,L,k). Its scope is the implemented layouts.

Value precedence is established prior art. Both references are in the paper ledger as P89–P90. Our binary circuit is independently implemented. [Walsh, ECAI 2006, section 4](https://arxiv.org/pdf/0903.1136) · [Law–Lee, CP 2004](https://www.cse.cuhk.edu.hk/~jlee/publ/04/valPrecCP04.pdf).

For K64 at block bound 64, both actual <=3-CNF emissions match the independent recipe:

| Encoding | Variables | Clauses | Literal occurrences |
|---|---:|---:|---:|
| Compact one-hot | 43,682 | 128,964 | 301,544 |
| Binary value precedence | 4,884 | 14,760 | 36,737 |

These are exact instance sizes. Large inverse/evaluation samples are tested.

## Completed numeric routes

The uniform-radix portfolio compares eight routes to each of Subset Sum, Knapsack
and Partition. It uses all five registered CP04 SAT and 3-SAT prefixes. Each of the
three unrestricted SAT prefixes can also take the exact R02P width-three detour.
The comparison uses final item counts, declared integer widths and payload bits.
Lean proves that the frontier retains all componentwise ties and that each omitted
route is dominated by a retained route on that instance. The Python selector
checks the exact parameter formula at each step. [Lean frontier](research/clique_partitions/PartitionNumericFrontier.lean) · [Selector](research/clique_partitions/numeric_frontier.py) · [Replay](results/clique-partition-numeric-frontier-lean.json).

For the five-vertex graph with one edge and block bound two, the direct SAT
route yields 102 Subset Sum items with 134-bit fields. The compact 3-SAT route
uses 98 items with 135-bit fields. Both vectors survive the registered menu.
[Tradeoff regression](tests/test_formal_artifacts.py).

For a prefix emitting `v` variables, `m` clauses and maximum width `k`,
let `q=bit_length(max(0,k-1))` and `B=max(3,k+2^q)`.
Subset Sum has `2v+mq` indexed items. The two items for variable `i` each
have a one in position `m+i` and clause occurrence counts in positions
`0,…,m-1`. Each clause contributes `q` slack items with values
`2^j * B^h` for clause index `h` and bit index `j`. The target has a one in
each variable position and `2^q` in each clause position. The item and target
fields use the maximum bit length of their respective stored values, with
minimum width one. Knapsack duplicates the corresponding items and target in
the weight, profit, capacity and goal fields. Partition applies the registered
anchor policy to the Subset Sum tape. Its size depends on the item sum and target
and includes the small free-bit shortcut. Both witness directions compose along
the whole route. With raw Partition orientation the same tape has divisor two
when nonempty and divisor one when empty. [Partition vectors](formal/NPFormal/Numeric/PartitionVectors.lean) · [Raw orientation](formal/NPFormal/Numeric/PartitionOrientation.lean).

The audit compares 288 final tapes and vectors at orders through four, with
189 complete normalized target inventories and 59 complete raw orientation
inventories. Lean and Python replay both witness directions on the profiles
through order three. Python also enumerates the source witness sets at order
four. Independent target counts are limited to 26 item bits and full mask-set
comparisons to 12. The dedicated cube audit checks 156 exact and tagged pairs.
[Replay and limits](results/clique-partition-numeric-frontier-lean.json).

### Comparing the uniform and mixed suffixes together

The expanded menu pairs each of the eight prefixes with both positional
suffixes. Lean checks the Pareto frontier of all sixteen routes at each
endpoint and proves that keeping only the eight mixed alternatives preserves
every nondominated size vector. The full selector also retains tied route
labels. Raw Partition can filter by divisor before selection. Both suffixes
on each prefix have divisor one for an empty tape and two otherwise, so the
same reduction of the menu works within either divisor class.
[Lean proof](research/clique_partitions/PartitionMixedPortfolio.lean) · [Selector](research/clique_partitions/mixed_numeric_portfolio.py) · [Mixed-radix size formulas](research/mixed_radix/README.md).

On the five-vertex graph with edges `01, 02, 03, 04, 12, 13` and block bound
three, there are six canonical source partitions. The following vectors give
item count, integer field width and payload bits.

| Prefix | Uniform Partition | Mixed Partition |
|---|---:|---:|
| Direct SAT | `(124,163,20212)` | `(66,91,6006)` |
| Native compact 3-SAT | `(123,169,20787)` | `(89,123,10947)` |

The two uniform vectors are incomparable. The direct and compact unrestricted
SAT prefixes tie at the single mixed frontier vector `(66,91,6006)`. On this
source the normalized targets have six witnesses and the corresponding raw
targets have twelve, with orientation providing the two tags per original.
The exceptional complete two-block Subset Sum and Knapsack inputs still use
the direct cube, which Lean proves strictly improves the item count of all
sixteen positional choices. The closed comparison applies to this declared
menu and the separately stated cube bounds.

The replay compares 624 emitted tapes over 13 source profiles. It runs both
Lean witness maps through graph order three and checks both Python maps on
every source witness in the fixtures. Independent counts are limited to
26 normalized item bits and 24 raw item bits. Larger cases compare the full
tapes and size frontiers, including the five-vertex example above.
[Replay and limits](results/clique-partition-mixed-portfolio-lean.json).

### Sharp two-block Subset Sum and Knapsack targets

For a complete `n`-vertex graph with effective block bound two, the first
canonical label is fixed to zero and the remaining `n-1` labels are independent
bits. A direct Subset Sum target uses `n-1` zero items and target zero. The
identical zero weights and profits give the Knapsack target with capacity and
goal zero. Every field has one bit. Subset Sum needs `n` integer payload
bits and Knapsack needs `2n`. Since `r` indexed items can realize at most
`2^r` witnesses, no exact target of either relation can improve any of these
coordinates on this source class. This direct encoder also has fewer items than
all eight exact positional routes, each of which uses at least `2(n-1)` items.

The decision target uses zero items with the same one-bit field widths. For a
strict uniform divisor the target must represent at least `2^n`
witnesses. Appending one free bit attains `n` items, all one-bit fields, and
divisor two. The strict target uses one extra item, so the exact target is the
size-preferred count-recovery choice. The direct references apply only to this
complete-graph source class. [Minimum and witness proofs](research/clique_partitions/PartitionNumericCube.lean) · [Executable references](research/clique_partitions/numeric_cube.py).

### Four-vertex Partition payload minima

The complete four-vertex graph at bound two has eight source witnesses. Its
three-bit direct Subset Sum target triggers the registered seven-item Partition
layout. The same three-bit source codec transports the known positive-weight
payload bounds and attainment proofs to clique partition.

| Target witness convention | Target count | Divisor | Minimum dense payload | Attaining weights |
|---|---:|---:|---:|---|
| Decision | 1 | — | 0 | Empty |
| Normalized exact | 8 | 1 | 14 | `1,1,2,2,2,3,3` |
| Raw exact | 8 | 1 | 10 | `1,1,1,1,2` |
| Normalized strict | 16 | 2 | 16 | `1,1,2,2,3,3,3,3` |
| Raw strict | 16 | 2 | 14 | `1,1,2,2,2,3,3` |

These are minima of item count times declared item width. All nonempty
attaining references use two-bit weights. The exact target has smaller payload
within each count convention. The raw strict layout uses the same tape as the
normalized exact layout. The bounds for other orders and the full item
count/width frontier have separate obligations. [Transport proof](research/clique_partitions/PartitionFourPayload.lean) · [Lower bounds](research/partition_tags/PAYLOAD_PROOF.md) · [Replay](results/clique-partition-four-payload-lean.json).

## Native counting and actual solver transfer

Native enumeration adds vertices in canonical order, placing each into a compatible existing block or a single newly introduced block. Blocks store vertex bitsets. It counts every partition, rather than only minimum partitions.

The cardinality polynomial's coefficient j counts partitions into exactly j clique blocks. A unique least-remaining-vertex block gives disjoint subset branches. Original-graph components cannot share a clique block, so their polynomials multiply. Complete components use Stirling numbers. Fifty disjoint edges yield (z+z^2)^50, whose total count is 2^50 without enumeration.

A second native kernel uses simplicial elimination in the conflict/complement graph. A vertex whose remaining neighbors form a clique has d distinct neighbor colors. Its chromatic factor is q-d. In the falling-factorial basis (q)_j, where coefficient j counts unordered proper color partitions, this updates

    new[j] = old[j-1] + (j-d)*old[j].

Truncation above k is safe because multiplication sends degree j only to j or j+1. Thus all bounded partitions are retained. Nonchordal inputs use the general native fallback. This kernel is also called by the existing normalized coloring counter: it is an implemented cross-domain counting transfer. The free 100-variable palette instance counts 2^100 without model enumeration. Raw labeled coloring retains its own counter and witness semantics.

For example K3 has five unordered partitions at bound three, while its complement has 27 labeled three-colorings. Fibers are 3,6,6,6,6. A single 3! division is invalid. Separately, K3 has eight raw edge-clique-cover families under the convention in [the P88 review](research/clique_cover_review.md); these are not five vertex partitions.

## Evidence and admission scope

[Tests](tests/test_partitions.py) cover all 8,705 graph/bound inputs through five vertices; all 1,100 full cardinality polynomials; 3,078 tiny outgoing recipe/width cases; and 1,119 SAT sources, including every subset of the eight full-width three-variable clauses and raw clauses through width four. Binary arithmetic truth tables through four bits, full auxiliary counts, relabeling, 128-bit bounds, independent target oracles, constructor independence, large structural counts and dense size tradeoffs are included. [Reusable cases](fixtures/graph_structure.json) retain named positive/negative and canonical/BVA roles. [Hashed family evidence](results/family_partitions.json) and the selected-family grid are separate from the complete regression suite.

Rank 49 may be admitted before rank 48. The selected-family square and contiguous ranked prefix must be reported independently. Lean checks the binary and one-hot CP04 variants, and the audits compare their emitted clause tapes to Python. Competitive solver benchmarks remain open.
