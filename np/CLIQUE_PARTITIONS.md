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

## Direct SAT encodings

The one-hot encoder gives vertex i the d_i=min(i+1,K) labels allowed by restricted growth, where K=min(n,max(0,k)). Each row has exactly one true label. Selecting label a>0 requires some earlier vertex labeled a-1. Every nonedge forbids the same label at its two endpoints. These conditions are precisely the clique partition predicate.

Let I=sum d_i, D=sum binomial(d_i,2), P=sum over i and 1<=a<d_i of (i-a+2), and F=sum over nonedges i<j of d_i. For the nonconstant raw direct form:

    n_SAT = I
    m_SAT = I+D+F
    L_SAT = I+2D+P+2F.

Compact exactly-one rows use fully defined prefix ORs, with a three-input terminal. The <=3-CNF emitter also splits long clauses by uniquely defined OR prefixes. No auxiliary assignment is existentially forgotten.

The binary form uses [functional value precedence](encodings/value_precedence.py). Vertex i has bit_length(d_i-1) input bits, with vertex zero fixed without an input. Shared maximum states enforce c_i<=1+max(c_0,...,c_{i-1}), and direct binary bounds restrict each label domain. Nonedges require unequal binary words. Full comparison, increment, XOR and multiplexing definitions determine every internal value. The prefix construction is O(n log K), apart from nonedge tests. It avoids the older verifier's comparison with every previous incremented word. A 64-vertex complete-graph scenario checks its lower literal cost against the compact one-hot <=3-CNF form, plus concrete large inverse/evaluation cases.

Both encoders use constant true/false forms when the source has at most one known witness. The [shared recipe algebra](encodings/recipe_sizes.py) accounts for variable OR fan-in, constant folding, sharing, comparisons and splits before emitting clauses. Complete formulas include actual/promise width and ID/witness bits. `clique_partition_cnf_frontier` deduplicates identical targets and removes actual componentwise dominance in (n,m,L,k). This is a finite implemented frontier, not a global literature-optimality certificate.

Value precedence is established prior art: [Walsh, ECAI 2006, section 4](https://arxiv.org/pdf/0903.1136), and [Law-Lee, CP 2004](https://www.cse.cuhk.edu.hk/~jlee/publ/04/valPrecCP04.pdf), are P89-P90 in the paper ledger. Our binary circuit is independently implemented; its unit-propagation strength is a separate question.

For K64 at block bound 64, both actual <=3-CNF emissions match the independent recipe:

| Encoding | Variables | Clauses | Literal occurrences |
|---|---:|---:|---:|
| Compact one-hot | 43,682 | 128,964 | 301,544 |
| Binary value precedence | 4,884 | 14,760 | 36,737 |

These are exact instance sizes. Large inverse/evaluation samples are tested; the enormous target model sets are not exhaustively enumerated in this scenario.

## Native counting and actual solver transfer

Native enumeration adds vertices in canonical order, placing each into a compatible existing block or a single newly introduced block. Blocks store vertex bitsets. It counts every partition, rather than only minimum partitions.

The cardinality polynomial's coefficient j counts partitions into exactly j clique blocks. A unique least-remaining-vertex block gives disjoint subset branches. Original-graph components cannot share a clique block, so their polynomials multiply. Complete components use Stirling numbers. Fifty disjoint edges yield (z+z^2)^50, whose total count is 2^50 without enumeration.

A second native kernel uses simplicial elimination in the conflict/complement graph. A vertex whose remaining neighbors form a clique has d distinct neighbor colors. Its chromatic factor is q-d. In the falling-factorial basis (q)_j, where coefficient j counts unordered proper color partitions, this updates

    new[j] = old[j-1] + (j-d)*old[j].

Truncation above k is safe because multiplication sends degree j only to j or j+1. Thus all bounded partitions are retained. Nonchordal inputs use the general native fallback. This kernel is also called by the existing normalized coloring counter: it is an implemented cross-domain counting transfer. The free 100-variable palette instance counts 2^100 without model enumeration. Raw labeled coloring retains its own counter and witness semantics.

For example K3 has five unordered partitions at bound three, while its complement has 27 labeled three-colorings. Fibers are 3,6,6,6,6. A single 3! division is invalid. Separately, K3 has eight raw edge-clique-cover families under the convention in [the P88 review](research/clique_cover_review.md); these are not five vertex partitions.

## Evidence and admission scope

[Tests](tests/test_partitions.py) cover all 8,705 graph/bound inputs through five vertices; all 1,100 full cardinality polynomials; 3,078 tiny outgoing recipe/width cases; and 1,119 SAT sources, including every subset of the eight full-width three-variable clauses and raw clauses through width four. Binary arithmetic truth tables through four bits, full auxiliary counts, relabeling, 128-bit bounds, independent target oracles, constructor independence, large structural counts and dense size tradeoffs are included. [Reusable cases](fixtures/graph_structure.json) retain named positive/negative and canonical/BVA roles. [Hashed family evidence](results/family_partitions.json) and the selected-family grid are separate from the complete regression suite.

Rank 49 may be admitted before rank 48. The selected-family square and contiguous ranked prefix must be reported independently. These Python constructions have unrestricted arguments and finite executable evidence; new Lean proofs and competitive solver benchmarking remain pending.
