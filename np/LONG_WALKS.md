# Longest simple paths and cycles: count every qualifying witness

Ranks 51-52 use [LongestWalk](families/walks.py), a simple undirected labeled graph and a signed lower bound k measured in vertices. Path witnesses are nonempty vertex tuples with no repeated vertex, adjacent consecutive vertices, and first<last unless singleton. Cycle witnesses have at least three vertices, include the closing edge, start at their minimum vertex and have second<last. Thus reversal, and cycle rotation, are quotiented explicitly. Empty graphs have no witness even when k<=0. Negative k permits every structurally valid nonempty path/cycle.

Parameters record n_v,m_e,k,b_k, minimum structural length, vertex ID width, endpoint and integer payloads, and the variable-length tuple convention. A witness has at most n vertex IDs plus an encoded length. Directed, repeated-vertex, empty-path and weighted variants are separate relations. The primary compendium longest-path review measures edges; its decision threshold and ordered-path counts require a separate alias audit.

## Exact incoming inclusions

LW01 preserves a nonempty undirected Hamiltonian-path graph and sets k=n. A qualifying simple path then uses every vertex, preserving the canonical tuple. The existing empty Hamiltonian-path relation has one empty witness; it maps to the singleton graph at k=1, with explicit inverse () <-> (0,). The new longest-path relation itself does not acquire an empty witness.

For cycles the graph is unchanged and k=n. The common minimum-three-vertex convention already makes both sides empty on orders below three. No gadget, multiplicity factor or division is needed. These are direct maps N=n,M=m,K=n, with the stated singleton exception for empty Hamiltonian paths.

## Exact direct SAT compiler

Let l=max(k,1) for paths or max(k,3) for cycles. If l>n, or every component is smaller than l, emit false. Forests have no cycle witnesses. A singleton path emits true. On an edgeless graph the only qualifying paths are singletons: encode their vertex ID in ceil(log2(n)) input bits, with direct upper-bound clauses. The raw CNF variable count in this scenario attains the information lower bound 2^N>=n. Width-three splitting can add determined helpers.

Other cases use n position rows. The first l rows choose a real vertex; each remaining row can choose a real vertex or sentinel n. Exactly-one constraints, a monotone sentinel suffix, distinct real vertices and consecutive adjacency give a unique length and tuple. Sentinel repetitions are padding, not extra choices. An endpoint-order condition selects one path reversal. For cycles, minimum-root constraints and second<last select one rotation/orientation, and a conditional closing-edge constraint checks the actual last real position.

Every source witness has exactly one padded tuple and one full set of functional counter/split values. Every target assignment decodes to its unique valid source tuple. The compiler shares exactly-one and clause-splitting kernels with other families; it calls no source solver or public reduction chain.

For a nonconstant raw direct form with n>=2 define

    C = binomial(n,2)
    I = n^2+n-l
    D = l*C+(n-l)*binomial(n+1,2)
    Q = max(n-l-1,0)
    R = n*C
    H = n(n-1)-2m
    t = n-max(1,l-1) for paths; n-l+1 for cycles.

Then the path form has

    n_SAT = I
    m_SAT = n+D+Q+R+(n-1)H+t*C
    L_SAT = I+2D+2Q+2R+2(n-1)H+(3t-1)C.

The cycle form additionally has (n-1)C+tH clauses and 2(n-1)C+(3t-1)H occurrences. These account separately for root-minimum and terminal-closing constraints. Compact rows and <=3-CNF splitting use [exact gate recipes](encodings/recipe_sizes.py). The full [formula ledger](reduction_formulas.json) records constant/sparse scenarios, clause widths, all object counts and integer/ID widths. Actual Pareto filtering deduplicates equal encodings; the API does not claim a global minimum-size compiler.

## Native solving and counting

At the spanning bound, native enumeration reuses the existing tested Hamiltonian path/cycle kernels on the supplied graph, independently of source metadata. At smaller bounds, iterative simple-walk search retains all qualifying prefixes. Cycle searches choose the least vertex as root and enforce orientation at closure.

Counting splits graph components and handles complete graphs, trees and degree-two cycle components directly. For a complete component of order s, paths of length j>=2 number binomial(s,j)*j!/2; singleton paths number s. Cycles of length j>=3 number binomial(s,j)*(j-1)!/2. A tree has one path per unordered vertex pair, with BFS distance giving its vertex length; singleton pairs are included. A cycle component has s paths of each length 1..s and one cycle. Disconnected components contribute a sum.

General small components use endpoint/visited-set dynamic programming. Different path orders reaching the same state add their multiplicities. Paths count only the orientation with smaller first endpoint. Cycles fix their minimum root and divide the accumulated two orientations by two; reversal acts freely for lengths at least three. This is internal exact counting, not a reduction with a lost factor. Large/spanning hard components retain the complete search fallback to bound DP memory. These deterministic algorithms have no current competition-performance certificate.

## Boundary library and evidence

[Portable cases](fixtures/graph_structure.json) include singleton/empty graphs, signed and impossible bounds, lines, triangles, even/odd cycles, complete graphs, multiple qualifying lengths and malformed schemas. Every new primitive has a named positive fixture. All new maps in this wave are ordinary bijections; existing nonbijective variants retain their separate strict-increase and same-source exact checks.

[Tests](tests/test_walks.py) compare native model sets/counts with independent permutations on 17,410 graph/bound/kind inputs through five vertices, audit 2,200 spanning inclusions and 4,104 tiny outgoing recipe/width cases, and check raw closed counts across every density at orders two through seven. Full target truth oracles supplement native enumeration. Index encoding is audited at all orders 1..129 in both widths. Tests also cover canonical relabeling, holes in padding, repeated real vertices, source-independent Hamiltonian reuse, 128-bit bounds and 100-vertex structured counts without enumeration.

[Hashed family report](results/family_walks.json), selected-family grid and full-suite report provide separate finite evidence. The correctness arguments above are not yet Lean-formalized. Ranks 48 and 50 remain independent admission obligations; adding 51-52 does not increase the contiguous prefix past either gap.
