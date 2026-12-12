# Hamiltonian constructions and witness arguments

This document records the first three-domain foundation and H02/H04D/H05. The completed four-domain square is now documented in [K4.md](K4.md): sixteen direct bijective cells, including H06 to undirected HC and H07's orientation selector. [All registered variants have complete parameter maps](REDUCTION_FORMULAS.md). Literature minimization and broader technique transfer remain research work.

Code: [hamiltonian.py](hamiltonian.py), [graphs.py](graphs.py), [tests](tests/test_hamiltonian.py). [Parameters](PARAMETERS.md) distinguish square K, clause width k, and numeric bit widths. The 24 earlier R-records remain a separate atlas; H-records identify these implemented graph constructions.

## Cycle conventions

Graphs are simple, loop-free and labeled 0..v-1; isolated vertices are retained. Directed cycles have v>=2, begin at 0 and retain direction. Undirected cycles have v>=3, begin at 0 and have second vertex < last, identifying reversal. These conventions matter: a directed 2-cycle is allowed; an undirected single edge is not a cycle. Empty/singleton graphs have zero HC witnesses. SAT's empty conjunction instead has 2^n assignments, including one when n=0.

## H03: direct CNF-SAT or <=3-SAT to DHC

This is a locally derived gate/port construction. It emits a graph directly, with private Boolean port relations describing its gadgets; it never invokes another public reduction or builds a SAT/3-SAT intermediate instance. It is deliberately explicit and larger than many decision gadgets. No claim of novelty or best-known optimality is made.

Write R(a,b,c) for exactly one true signed occurrence, including repeated occurrences. An OR gate z=a OR b has three port relations and four new bits:

```
R(a, not z, u), R(b, not z, v), R(u,v,w).
```

The first two give u=z-a and v=z-b. If a=b=0, z=1 would force u=v=1, violating the third relation, so z=0. If either input is 1 the corresponding relation forces z=1. Therefore z=a OR b, u=z AND not a, v=z AND not b, and w=not(u OR v), uniquely. This is an algebraic unique-extension argument; the four-input-row test is additional evidence.

For nonempty clauses introduce constants F,T with R(F,F,T), which uniquely forces F=0,T=1. Fold each clause of width w using w-1 such OR gates, then assert its output p with R(p,F,F). Unit clauses use no OR gates. Original variables retain their rows even when unused. Every satisfying full assignment thus has exactly one internal assignment, and conversely every internal assignment restricts to a satisfying source assignment.

For each variable with d occurrences, emit a bidirected row of 3d+2 vertices. Occurrence j uses adjacent ports at positions 3j+1 and 3j+2; neighboring positions are guards. For a positive occurrence remove the forward port arc and replace it by a two-arc detour through that relation's shared vertex; for a negative occurrence do the same in reverse. All occurrences of a relation share its one vertex. Add a separator vertex between consecutive rows, connecting both preceding endpoints to it and it to both following endpoints. Root and terminal close the ordered row chain.

The traversal argument has three steps:

1. Every separator has its predecessor in the preceding row and successor in the following row. Each row receives one entry and one exit. They must use different endpoints: otherwise the other endpoint has only its one row neighbor available for both predecessor and successor, creating a forbidden proper 2-cycle. Thus each endpoint also uses its adjacent row edge.
2. Every internal guard has only its two row neighbors. Its predecessor and successor must be distinct, again excluding a proper 2-cycle; both incident row edges are used. Each port consequently uses one guard edge. Its other used edge is either the paired port arc or a relation detour. If one port uses a detour, its partner also needs the same relation vertex, since it has no other external port. Hence entry and return must match this occurrence; a shared vertex cannot send a traversal to an unrelated occurrence. The guards propagate a uniform direction along the row.
3. The removed port arc forces a detour exactly for true occurrences. A relation vertex is visited exactly once, so precisely one of its occurrences is true. Conversely each satisfying exact-one assignment supplies exactly one legal row/detour traversal. Separators fix row order. Direction choices are exactly the internal Boolean assignment, including original unused variables.

These arguments give encoder/decoder inverses for every instance. The decoder also validates the cycle, re-encodes the decoded source assignment, and rejects any unexpected traversal. Independent native target enumeration is essential: enumerating only cycles produced by the encoder would miss extra witnesses.

For m>0 and no empty clause, let L be literal occurrences and G=L-m the number of emitted OR gates. Internal variables t=n+2+4G, relations c=1+m+3G, and port occurrences O=3c give:

```
v' = 3t+3O+c+1 = 3n+42L-32m+17
a' = 6t+7O+1   = 6n+87L-66m+34.
```

For no clauses and n>=1: v'=3n+1, a'=6n+1. For n=m=0 use a fixed directed 2-cycle, representing the one empty assignment. Any empty clause maps to the zero-vertex graph, representing zero witnesses. Construction emits O(n+L) objects, with vertex IDs requiring O(log(n+L+1)) bits; tuple/set sorting and arbitrary-precision bit costs are separate from these exact output counts.

## H03D: smaller decision alternative and known multiplicities

The optional-detour variant uses original clause occurrences directly and retains the bypass arc. A satisfying assignment A has exactly

```
product over clauses C of number of true literal occurrences in C under A
```

cycles. Counts include repetitions, not just distinct true variables. The guard/separator argument above prevents unmatched returns here too. Size: v'=3n+3L+m+1, a'=6n+8L+1 for nonempty variable universe and no empty clause. Constant cases follow H03. One clause (x1 OR x2 OR x3) has seven assignments and twelve target cycles, versus seven under H03. This is decision-preserving and expressly nonparsimonious.

The separator regression is preserved: suppressing all separators in H03 for (x1 OR x2) gives a 68-vertex graph with five cycles, while the correct 75-vertex graph has three. The failed version cannot enter the registry as a bijection.

### Guarded port Lean proof and scope

The directed tour lemmas prove that an internal guard uses both neighbors and that entry and exit use different row endpoints. Every signed slot then has its prescribed backward, forward-detour or forward-bypass traversal. In particular a detour must return to the same slot, even when the clause vertex is shared. These lemmas derive one direction per variable, including unused rows. They prove that every mandatory tour gives an exactly-one assignment and that its full row assignment determines the rooted tour. For optional slots the extracted assignment satisfies every clause.

The local arc minimum fixes five labels and both oriented path signatures, plus the bypass for optional slots. Their common support needs four guard arcs, one reverse port arc and two detour arcs. The optional signature needs one additional arc. The positive and negative slots attain the seven- and eight-arc bounds by mirroring. This class concerns local path support. Whole-graph costs and alternate path signatures remain open.

The numbered emitter discharges the guarded-row and ordering certificates for arbitrary signed tapes. It assigns slots by original occurrence positions, including repeated literals, and checks that every numbered arc has its prescribed role. The tour constructor splices selected detours into the row ordering and has both ordinary inverse laws in the mandatory layout. Lean composes it with the SAT-to-exact-one compiler, preserves the first two pin rows, and uses split-path contraction for the canonical undirected cycles. Directed and undirected empty and false instances use their own verified branches.

The focused replay compares the exact gate tape, row order and complete labeled graph with Python on 156 registered profiles. It includes empty and unused rows, repeated literals, every signed ternary-clause pattern, the conjunction of all eight signed ternary clauses, and 42 profiles where the optional layout yields more cycles than source assignments. The Python oracle enumerates every cycle in these profiles. Lean executes both exact witness maps on the recorded profiles up to 100 target vertices. Its sparse emitter has no duplicate arcs and gives the exact live directed vertex and arc formulas above. The undirected size uses the existing split-path edge theorem. Lean now proves the [per-assignment product](#counting-optional-detours) for arbitrary inputs. A single uniform integer divisor cannot recover the optional counts on all inputs. For `x1 OR x2`, three source witnesses yield four target cycles with fibers 1, 1 and 2. [Lean proofs](research/hamiltonian_ports/) · [Direct replay](results/sat-hamiltonian-lean.json) · [Size audit](results/hamiltonian-port-size-lean.json) · [Composed routes](results/sat-hamiltonian-routes-lean.json).

### Short exact-one terminals and optional detours

The [alternative compiler](research/hamiltonian_ports/terminal.py)
keeps the existing guarded row geometry and removes the last full OR
gate in each nonunit clause. It first deletes tautologies, duplicate
literals, duplicate clauses and subsumed clauses. It preserves all
declared variables. For a signed literal `a`, the triple
`R(a,¬a,¬a)` requires `a`. For two residual inputs `a,b`, the triple
`R(¬a,¬b,w)` requires their disjunction and uniquely determines
`w=a AND b`. A clause of width `d≥2` needs only `d-2` full OR gates.
Neither shared pin is needed. The mandatory graph traverses these
triples in natural variable order. Decision mode instead uses the
optional detours of H03D on the minimized CNF. Signed 1-in-3SAT uses
the mandatory triples in both decision and exact modes.

For a live CNF with no empty clause, let `m,L` count the remaining
clauses and occurrences, `u` count clauses of width at least two,
and `G=L-m-u`. Use `n` declared variables in exact or decision mode
and add one to `n` in strict mode. The strict bit is free, even if
the CNF has no clauses. It is the only bit discarded by the tag decoder.

| Output | First coordinate | Second coordinate |
|---|---:|---:|
| Signed exact-one tape | `t=n+4G+u` variables | `c=m+3G` triples |
| Mandatory directed cycle | `N=3t+10c+1` vertices | `A=6t+21c+1` arcs |
| Optional directed cycle | `N=3n+3L+m+1` vertices | `A=6n+8L+1` arcs |
| Undirected cycle | `3N` vertices | `2N+A` edges |

Use the cycle suffix table below with the new `N,A`. An empty
clause gives the impossible triple `R(x,x,x)` or the zero-vertex
cycle graph. The true zero-bit input uses the directed 2-cycle or
the undirected triangle. The strict tag takes this case to the
one-bit live branch. The raw registered reductions remain available
for reproducibility.

```python
from np.model import CNF
from np.research.hamiltonian_ports.terminal import DHC, build, through_prefix
from np.reductions import encode_with_tag, recover_count

p = CNF(3, ((1, 2, 3),))
exact = build(p, DHC)
strict = build(p, DHC, contract="strict_division")
tour = encode_with_tag(strict, (True, False, False), 1)
assert strict.target.accepts(tour) and recover_count(strict, 14) == 7
```

For an existing bijective SAT or 3SAT prefix use
`through_prefix(prefix, endpoint, contract="exact")`. TSP defaults
to zero-one costs. Pass `metric=True` for positive metric costs.
The [size comparison](RESEARCH_RESULTS.md#rr097-short-terminals-for-guarded-hamiltonian-routes)
fixes that prefix and the guarded geometry. Endpoint guard contraction,
shared gates and arbitrary new layout families lie outside the proof.
[Lean maps](research/hamiltonian_ports/TerminalPort.lean) · [Graph sizes](research/hamiltonian_ports/TerminalSizes.lean) · [Bound](research/hamiltonian_ports/TerminalBounds.lean) · [Endpoint proof](research/hamiltonian_ports/TerminalRoutes.lean) · [Replay](results/terminal-hamiltonian-lean.json).

### Counting optional detours

The optional graph has exactly one tour for every choice of a true
**occurrence** in every clause of a given satisfying assignment. Distinct
copies of the same literal give distinct choices. For a Boolean word
`w`, let `h_j(w)` count true positions in clause `j`. Then

```text
tours over w = product_j h_j(w)
total tours  = sum over models w of product_j h_j(w)
```

A false clause makes the product zero. The empty product is one,
including when free variables remain. The decoder reads the row
directions, then the predecessor of each clause vertex. That predecessor
identifies the exact slot used. Together these choices fix every
successor and hence the rooted tour. The proof transports this result
through the numbered graph and undirected split. It also checks the
separate constant graphs at zero variables and on empty clauses.

[Row proof](research/hamiltonian_ports/OptionalTour.lean) · [Tour inverse](research/hamiltonian_ports/OptionalCodec.lean) · [Original occurrences](research/hamiltonian_ports/OptionalTape.lean) · [Total and conditional counts](research/hamiltonian_ports/OptionalCount.lean).

A common product `q>0` on all models gives an explicit tag in
`0..q-1`. Its first digit indexes the first clause's true positions and
is least significant. When `q=1` the map is bijective. A divisible
total alone is insufficient. The single row `(x,x,x,¬x)` has two
models and four tours, with respective multiplicities one and three.

For a signed row of length `k≥1` with every pairwise exclusion, each
model makes exactly one position true. The long row has one choice.
Each pair of false positions gives two choices in its negative clause.
Every other pair gives one. The divisor is `2^binom(k-1,2)`. Multiply
the divisors for blocks that partition the clause occurrences.
Variables may occur in multiple blocks. If a pairwise clause is shared
as a single copy, this argument cannot charge it twice.

```python
from np.model import CNF
from np.reductions import count_factor, decode_with_tag, encode_with_tag, identity, recover_count
from np.research.hamiltonian_ports.optional_fibers import OptionalPorts, through_prefix
from np.research.hamiltonian_ports.terminal import DHC

p = CNF(3, ((1, 2), (1, 3), (2, 3), (-1, -2, -3)))
raw = OptionalPorts(p)
r = raw.counted()
assert count_factor(r) == 2 and recover_count(r, 6) == 3
word = (True, True, False)
assert decode_with_tag(r, encode_with_tag(r, word, 1)) == (word, 1)
reduced = through_prefix(identity(p), DHC)
assert count_factor(reduced) == 2
```

`OptionalPorts` keeps raw order and multiplicity. Its `encode` and
`decode` methods also work with variable fiber sizes. The opt-in
`counted()` recognizes the pairwise pattern or checks a complete
truth table on at most ten active variables. It raises `ValueError`
if neither check supplies a common factor. The registered H03D and
H06D contracts remain decision-only. `through_prefix` first removes
redundant clauses and literals, then checks the actual reduced tape.
Do not reuse a divisor after this rewrite. If uniformity fails, the
[short terminals](#short-exact-one-terminals-and-optional-detours)
still support exact and fixed-factor routes.

[Block divisor](research/hamiltonian_ports/OptionalBlocks.lean) · [Suffix proofs and size comparison](research/hamiltonian_ports/OptionalRoutes.lean) · [Python implementation](research/hamiltonian_ports/optional_fibers.py) · [Verification receipt](results/optional-hamiltonian-lean.json).

### Exact cycle suffixes

The clausal prefix and numbered cycle compiler share proofs across the path, longest walk and weighted tour routes. Each registered step has its own typed map and a multiplicity of one. The undirected compiler carries symmetry as part of the TSP source, even on the empty graph. Directed and undirected words retain their existing reversal conventions. [Typed adapters](research/hamiltonian_ports/SatCycleSuffixes.lean) · [Size proofs](research/hamiltonian_ports/SatCycleSuffixSizes.lean) · [Replay](results/sat-hamiltonian-suffixes-lean.json).

Let `N,A` be the H03 vertex and arc counts at the clausal boundary, including the zero-vertex false output and the two-vertex true output. Let `M,E` be the H06 vertex and edge counts. The live H06 formula is `(M,E)=(3N,2N+A)`. An empty true formula gives `(M,E)=(3,3)` and any empty clause gives `(0,0)`.

| Suffix | Output for a directed cycle with `N≥2`, or for any H06 cycle where used | Output for a directed cycle with `N<2` |
|---|---|---|
| H02 | `(3N,2N+A)` vertices and edges | `(0,0)` |
| Directed Hamiltonian Path | `(N+1,A)` vertices and arcs | `(2,0)` |
| Specified-end Directed Hamiltonian Path | Same graph, endpoints `(0,N)` | Two isolated vertices, endpoints `(0,1)` |
| Undirected Hamiltonian Path | `(3N+1,2N+A)` vertices and edges | `(2,0)` |
| Longest Path | Same undirected path graph, threshold `3N+1` | Two isolated vertices, threshold `2` |
| Longest Cycle | H06 graph with threshold `M` | — |
| 0/1 TSP | `M` vertices, `P=M(M-1)/2` weights, one bit per weight, budget zero with one bit, payload `P+1` | — |
| Positive metric TSP | `M` vertices, `P` two-bit weights, budget `M` with `b=max(1,bit_length(M))` bits, payload `2P+b` | — |

Direct H06 weakly improves both size coordinates compared with H03 followed by H02 on the same clausal input. On the true empty formula the outputs have vertex and edge counts `(3,3)` and `(6,6)`, respectively. On the other inputs the graphs agree with the same labels. With the R02P width compiler before H03, the live cost increases by `477S` vertices and `648S` edges, where `S` is the sum of `max(width−3,0)` over the clauses. Lean verifies the comparison for all CNF inputs. The positive metric TSP cost class has separate format bounds. [Layout comparison](research/hamiltonian_ports/SatCycleSuffixes.lean) · [Width compiler comparison](COMPOSITION.md#exact-cost-example-avoid-an-unnecessary-3-sat-detour) · [TSP format bounds](formal/NPFormal/HamiltonianCosts.lean).

## H01 and H01-3: direct HC to CNF / <=3-CNF

Use x[u,p] to indicate vertex u at cyclic position p. Pairwise exactly-one constraints on every vertex and every position give permutation matrices. For each missing ordered arc u->v, u!=v, prohibit consecutive positions containing u,v. Fix x[0,0]. An undirected source additionally prohibits second vertex > last. Thus every canonical source cycle gives exactly one matrix and vice versa.

Let a be the adjacency arc count (a=2e for an undirected source), q=v(v-1)-a, P=v(v-1)/2, r=1 for the root unit, and h=(v-1)(v-2)/2 for the undirected orientation clauses (h=0 directed). H01 emits:

```
n' = v^2
m' = 2v+2vP+vq+r+h
L' = 2v^2+4vP+2vq+r+2h.
```

H01-3 defines prefix OR gates **while emitting** each long at-least-one clause, with full equivalences; no SAT intermediate is built. S=2v*max(v-3,0) additional variables add 3S clauses and 6S literals to these formulas. Gate values are uniquely determined by the matrix. Small zero-cycle graph conventions map to a fixed empty clause instead of using these formulas.

Without the root constraint a directed cycle has v satisfying matrices. With root but without undirected orientation constraints an undirected cycle has two. These tested decision alternatives have explicit factors and are not admitted as ordinary bijections.

## H02: DHC to undirected HC

Replace each vertex u by the undirected path in(u)-middle(u)-out(u), and each arc u->v by edge out(u)-in(v). Size v'=3v,e'=2v+a, for v>=2. The middle vertex has degree two, forcing the entire path in every Hamiltonian cycle. Once one path is traversed in-to-out, each external edge forces the next path in-to-out too. Reading paths gives a directed source cycle. The opposite traversal represents the same undirected cycle, so there is **no factor of two** under the declared quotient conventions. Expansion/contraction are inverse. For v<2 both counts are zero and the target is empty.

H04D implements the opposite direction by bidirecting edges: for v>=3 it emits v vertices and 2e arcs and has exactly two directed cycles per undirected cycle. For v<3 it emits the empty graph, avoiding the false directed 2-cycle from a single undirected edge. Both existence and the factor are tested on all 1,100 undirected graphs through v=5. The new [H07 selector](K4.md#h07-uhc-directly-to-dhc-without-a-factor-of-two) supplies a genuinely bijective alternative; H04D retains its separate factor-two contract.

## H05Z/H05: undirected HC to bit-bounded TSP

The ordinary H05Z map uses source-edge cost zero, nonedge cost one and budget zero, with N=v, M=v(v-1)/2 and b_w=b_B=1. A tour's cost is its number of nonedges, so the identity witness map is a bijection. H05 retains positive metric 1/2 costs and budget v as an explicit scenario. Its widths are b_w=2 and b_B=max(1,bit_length(v)). Both have zero witnesses below order three. The four-cycle has one canonical tour in both outputs and integer payloads seven versus fifteen bits; only the positive form guarantees metricity.

Both typed maps, counts and complete parameter vectors are Lean proved. The ordinary form attains the complete unsigned-format payload minimum under explicit injective source-vertex retention; the positive two-cost format has its own stated assumptions. The existing tight-budget TSP support transfer also has an exact typed witness equivalence. [Full statements, boundaries and limits](HAMILTONIAN_COSTS.md). No unrestricted TSP reduction optimum follows.

## Hamiltonian path verifier encodings

The three registered Hamiltonian path frontends use the same position-major
permutation matrix. The entries encode vertex `v` at position `i` in variable
`1+i*n+v`. Absent arcs forbid adjacent placements, and undirected paths
require the first endpoint to have a lower label than the last. Specified
endpoints add two unit clauses. Lean verifies both witness inverses, with a
unique empty assignment for zero- or one-vertex inputs in their source
domains. An edgeless input of order at least two, or equal specified
endpoints at that order, yields one empty clause. [Matrix proof](research/native_hamiltonian_paths/PathVerifierRows.lean) ·
[SAT and 3-SAT codec](research/native_hamiltonian_paths/PathVerifierCNF.lean).

For live inputs let `n` be the order, `a` the number of oriented adjacency
entries, `q=n*(n-1)/2`, and `u=2` for specified endpoints or `u=0` otherwise.
Thus `a` is the arc count for directed inputs and twice the edge count for
undirected inputs. Let `o=q+n` for undirected paths and `o=0` otherwise.
The binary row count is `B=2*n*q+(n-1)*(n*n-a)+o`. Set `S=0` for SAT and
`S=2*n*max(n-3,0)` for 3-SAT. The destination vector is

```text
variables   = n*n+S
clauses     = 2*n+B+u+3*S
occurrences = 2*n*n+2*B+u+6*S
```

The actual maximum clause width is `n` for SAT and `min(n,3)` for 3-SAT.
Each live position has an at-least-one clause, which supplies the maximum
directly or through its first prefix gate. The true and false constants both
have width zero. The variable ID width is `max(1,bit_length(variables))`
and the full witness width is the variable count.

The compact exact reference removes `n*(n-1)` transition clauses that
repeat a vertex and another `n` equal-endpoint exclusions for undirected
paths. It preserves the variable coordinates and the ordinary witness maps.
The strict reference on undirected inputs of order at least two removes
the remaining `q` orientation clauses and decodes each target assignment
as a canonical path with a reversal tag. The original count is the target
count divided by two. For a live input, each removed clause saves two
occurrences. On the complete undirected graph of order four, the two
exact 3-SAT layouts have 102 and 86 clauses and both have 12 solutions.
The factor-two layout has 80 clauses and 24 solutions. All three have
24 variables. The two references await registry admission. [Size comparison](research/native_hamiltonian_paths/PathVerifierSizes.lean) ·
[Reversal proof](research/native_hamiltonian_paths/PathVerifierDivision.lean) ·
[Verification](results/hamiltonian-path-verifier-lean.json).

An independent Boolean truth-table pass covered 520 layouts on inputs of
order at most three and evaluated all 188,176 target valuations. It checked
the exact layouts against the source permutation inventory and checked both
tags for every strict positive input.

## Solvers, evidence and remaining work

Directed native HC solving maintains predecessor/successor domains, forces singleton degree choices and forbids closing a proper selected path. Undirected native solving now branches on edges, forces degree-two paths without speculative orientations and chooses one canonical traversal only at completion. Branches are exhaustive/disjoint. Both solvers consult adjacency only, never source assignments or reduction metadata. A separate path DFS and permutation oracle supply additional checks. These are deterministic readable baselines, not state-of-the-art performance claims.

[verification.json](results/verification.json) records the actual suite, hashes, and timings. Forward tests use the independent SAT truth-table oracle and native graph enumeration; reverse tests use graph permutations and full CNF truth tables for v<=3, then DPLL model enumeration for v=4 including prefix auxiliaries. H02 covers all 4,166 directed graphs through v=4; native solvers cover all 1,100 undirected graphs through v=5, as does H05. These bounds do not claim factorial enumeration of the large gadget graphs. The proved Lean adapters and their remaining gaps are listed below.

Rubin's [1974 paper](https://doi.org/10.1145/321850.321854) is now accessible via the verified local five-page copy. Its universal-vertex path/cycle gadget, search rules and component drawings have a [page-specific audit and implemented adaptations](RUBIN_AUDIT.md). H03/H06/H07 are separate constructions, not attributed to Rubin. MIT's [2014 lecture 15, section 4.6](https://ocw.mit.edu/courses/6-890-algorithmic-lower-bounds-fun-with-hardness-proofs-fall-2014/2de565943509c2608623b1630a6df289_MIT6_890F14_Lec15.pdf) remains another lead for unique-extension XOR/OR/implication gadgets, with their exact counts and primary attribution pending. See [PAPERS.md](PAPERS.md), [TECHNIQUE_TRANSFER.md](TECHNIQUE_TRANSFER.md), and [K4.md](K4.md).


## Canonical H01 formal verification

The canonical directed/undirected H01 and H01-3 typed witness bijections, finite count equality and full destination parameter laws are now Lean checked, including root, orientation, wraparound and the exact small-graph false targets. [Proof, modules and independent boundary evidence](research/hamiltonian_matrix_proof.md). The follow-ups below close optional matrix multiplicities and H02 graph splitting. Port gadgets, Python implementation refinement and unrestricted graph-size optimality remain separate obligations.


The [Hamiltonian symmetry follow-up](research/hamiltonian_symmetry_proof.md) now proves structural rotation/reversal/dihedral tags, typed count recovery and exact SAT/3-CNF sizes for noncanonical matrices, plus H04D's native factor-two map and doubled edge counts. Its n-vertex coordinate is optimal only under explicit injective source-vertex retention; edge/unrestricted optimality is not asserted. The seven uniform-count variants are now admitted with whitelisted source factors and explicit runtime reconstruction tags. H02 forced-path contraction and both ordinary witness inverses are now proved. The exact three-vertex path attains the simultaneous vertex/edge minimum (3n,2n+m) in the uniform simple port-template class. Generic unordered-edge accounting and the complete H02 parameter vector are proved. Port-gadget refinement and unrestricted optimality remain open. [Proof and scope](research/hamiltonian_split_proof.md).
