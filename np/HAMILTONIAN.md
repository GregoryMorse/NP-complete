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

## Solvers, evidence and remaining work

Directed native HC solving maintains predecessor/successor domains, forces singleton degree choices and forbids closing a proper selected path. Undirected native solving now branches on edges, forces degree-two paths without speculative orientations and chooses one canonical traversal only at completion. Branches are exhaustive/disjoint. Both solvers consult adjacency only, never source assignments or reduction metadata. A separate path DFS and permutation oracle supply additional checks. These are deterministic readable baselines, not state-of-the-art performance claims.

[verification.json](results/verification.json) records the actual suite, hashes, and timings. Forward tests use the independent SAT truth-table oracle and native graph enumeration; reverse tests use graph permutations and full CNF truth tables for v<=3, then DPLL model enumeration for v=4 including prefix auxiliaries. H02 covers all 4,166 directed graphs through v=4; native solvers cover all 1,100 undirected graphs through v=5, as does H05. These bounds do not claim factorial enumeration of the large gadget graphs. The proved Lean adapters and their remaining gaps are listed below.

Rubin's [1974 paper](https://doi.org/10.1145/321850.321854) is now accessible via the verified local five-page copy. Its universal-vertex path/cycle gadget, search rules and component drawings have a [page-specific audit and implemented adaptations](RUBIN_AUDIT.md). H03/H06/H07 are separate constructions, not attributed to Rubin. MIT's [2014 lecture 15, section 4.6](https://ocw.mit.edu/courses/6-890-algorithmic-lower-bounds-fun-with-hardness-proofs-fall-2014/2de565943509c2608623b1630a6df289_MIT6_890F14_Lec15.pdf) remains another lead for unique-extension XOR/OR/implication gadgets, with their exact counts and primary attribution pending. See [PAPERS.md](PAPERS.md), [TECHNIQUE_TRANSFER.md](TECHNIQUE_TRANSFER.md), and [K4.md](K4.md).


## Canonical H01 formal verification

The canonical directed/undirected H01 and H01-3 typed witness bijections, finite count equality and full destination parameter laws are now Lean checked, including root, orientation, wraparound and the exact small-graph false targets. [Proof, modules and independent boundary evidence](research/hamiltonian_matrix_proof.md). The follow-ups below close optional matrix multiplicities and H02 graph splitting. Port gadgets, Python implementation refinement and unrestricted graph-size optimality remain separate obligations.


The [Hamiltonian symmetry follow-up](research/hamiltonian_symmetry_proof.md) now proves structural rotation/reversal/dihedral tags, typed count recovery and exact SAT/3-CNF sizes for noncanonical matrices, plus H04D's native factor-two map and doubled edge counts. Its n-vertex coordinate is optimal only under explicit injective source-vertex retention; edge/unrestricted optimality is not asserted. The seven uniform-count variants are now admitted with whitelisted source factors and explicit runtime reconstruction tags. H02 forced-path contraction and both ordinary witness inverses are now proved. The exact three-vertex path attains the simultaneous vertex/edge minimum (3n,2n+m) in the uniform simple port-template class. Generic unordered-edge accounting and the complete H02 parameter vector are proved. Port-gadget refinement and unrestricted optimality remain open. [Proof and scope](research/hamiltonian_split_proof.md).
