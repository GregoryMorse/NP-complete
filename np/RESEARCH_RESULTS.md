# Research results and novelty candidates

Maintained since 2026-10-29. This is the project's novelty ledger, including locally derived results, related published work and disqualifying evidence. **No entry is currently confirmed as a previously unpublished result.** A checked theorem establishes truth within its statement; novelty needs a separate literature comparison. Absence of a search hit is not evidence of priority. Candidate IDs are permanent and survive reclassification.

The active scope remains the selected 50-family square. Its 2,500 raw count-recovery cells and 2,500 named normalized-exact cells are implemented through primitives/routes; unrestricted optimality and Lean coverage of that square remain incomplete. An optimum for one local interface is not an optimum for arbitrary witness encodings. The [hub plan](HUBS.md) governs later expansion.

## Candidate index

| ID | Result or hypothesis | Present status | Evidence and outstanding gate |
|---|---|---|---|
| RR001 | Eliminate signed exact-one terminal anchors, while retaining sign-aware downstream alternatives | Locally derived construction; novelty unestablished | Full compiler implemented and Lean checked in RR059. Primary-literature comparison remains open. |
| RR002 | Certified Boolean gadget minima under decision, exact and uniform-factor interfaces | Proved scoped mathematics and executable proof artifacts; novelty unestablished | Four all-helper constraint bounds, finite helper exclusions and matching gadgets; nearest gadget/constraint-implementation literature must be compared |
| RR003 | Isolated OR4 recoding with simultaneous exact (5,3,6) and strict-division (6,3,6) size minima | Full arbitrary-target size theorem and matching typed witness maps Lean checked; novelty unestablished | Raw clauses, all positive factors and unused bits included; guarded compiler refinement and prescribed-count prior-art comparison remain open |
| RR004 | Guarded isolated-component recoding inside the exact CNF compiler | Implemented experimental transformation; novelty unestablished | Full witness reconstruction, exact formulas and complete finite counts; complete formal layout/registry admission and prior-art comparison pending |
| RR005 | Signed-gadget syntax changes downstream positive-target frontiers | Reproducible cost-model finding; likely established principle | Concrete counterexample and checked signed variants; no general new lower-bound claim |
| RR006 | Reusable, independently replayed, three-contract optimality and reduction proof library | Candidate engineering contribution | Python certificates, Lean checkers, witnesses, composition and count/size contracts; full-grid optimality coverage and comparison with existing frameworks pending |
| RR007 | Cross-domain solver deductions with checked explanations | Implemented correctness mechanisms and research hypotheses; no novelty/performance claim | Existing transfer ledger and finite tests; each proposed new technique needs prior-art mapping and held-out ablation |
| RR008 | Direct orientation-selected undirected-to-directed Hamiltonian cycle bijection | Implemented locally derived construction; novelty unestablished | H07 exact size/witness/count tests. Lean verifies the compact branches through degree three and the fixed-neighborhood minima. The guarded branch and prior-art review remain open. |
| RR009 | Isolated OR5 recoding and three-contract size minima | Full arbitrary-target size theorem and matching typed witness maps Lean checked; novelty unestablished | Exact (6,4,9), strict division (7,4,9); symbolic closure in RR015; guarded compiler refinement and prior-art comparison remain open |
| RR010 | General OR-k count/size lower bounds and an even-arity mixed-radix family | Lean-checked general lower bounds and arithmetic witness induction; concrete recursive layouts tested; novelty unestablished | N>=k+1, strict N>=k+2, used support/L>=k+1 and 3M>=k+1; arbitrary-k optimal attainment remains open |
| RR011 | Isolated OR6 simultaneous exact and strict-division minima | Full arbitrary-target size theorem and matching constructions Lean checked; novelty unestablished | Exact (7,3,7), strict (8,3,7); canonical count-factor proof and explicit codec; prior-art comparison pending |
| RR012 | Bounded semantic gadget reversal with dependent completion tags | Tested reusable prototype and generic Lean count/reconstruction core; candidate engineering contribution | Includes redundant/nonoptimal gadgets; existing definability/gate-extraction prior art; recognizer frontend, scheduling and performance remain open |
| RR013 | All-arity isolated OR recurrence with near-linear signed 2-CNF forests | General recurrence/depth and successor CNF/model theorems Lean checked; complete implementation tested; novelty unestablished | N=k+floor(log2(k))+popcount(k)-2, M=N-R, L=2M; full recursive frontend refinement and bounded-width prior-art comparison remain open |
| RR014 | Terminal dominance can reverse after a counted successor step | Concrete counted size counterexample and state-aware frontier implementation | OR10 (12,8,19,R=4) dominates (12,9,19,R=3), but their OR11 successors have L=29 versus 27; principle established, specific atlas application recorded |
| RR015 | Symbolic prime-component obstruction and complete isolated OR5 formal optimum | Kernel-checked generic obstruction, four-support split and matching size bounds; novelty unestablished | Full exact/strict OR5 minima; component-counting prior art recorded; independent mathematical and prior-art review pending |
| RR016 | Counted full-adder template Pareto points and reusable weighted witness-cover proofs | Scoped bounds and ordinary witness maps Lean checked; novelty unestablished | Minimum-variable points (6,10,30) decision/exact and (7,10,30) strict; ten-clause construction has prior art. Other helper/width/context frontiers and complete mixed-row refinement remain open |
| RR017 | Six-clause joint half-adder minimum | Construction is established prior art; scoped minimum and signed-input composition now Lean proved | Four retained ports, width three: minimum-variable (4,6,16) exact/decision, (5,6,16) strict reference; ordinary counts 4/4/8. Native emitter and independent fixtures admitted; whole-word/frontier obligations remain |

## RR001: signed terminal forcing without global anchors

In signed exact-one semantics, `R(a,-a,-a)` forces a true, so independent OR chains need no shared false/true pair. For nonempty clauses, $G=\sum_c\max(|c|-1,0)$ gives $N=n+4G$, $M=m+3G$ and $L=3m+9G$. False and empty branches have separate formulas. This improves the anchored signed construction by two variables, one constraint and three occurrences. Sign elimination can favor the anchored layout. RR059 verifies the later compiler, which also removes the last gate per nonunit clause. [Derivation and downstream counterexample](research/anchor_free_exact_one.md).

Potential contribution: a specifically counted construction/frontier comparison. Standard exact-one identities, constant elimination and signed substitutions are not claimed new. Next review: counting-CSP implementations, parsimonious SAT-to-exact-one encodings and earlier constant-free constructions.

## RR002: multi-contract local gadget minima

[Boolean proofs](optimality/BOOLEAN_PROOFS.md), [OR4 retained-port proof](optimality/OR4_PROOF.md), [Lean obligations](formal/OBLIGATIONS.md). Signed exact-one OR/XOR use (6,3,9); anchored NAE OR uses (4,3,9); anchored NAE XOR uses (6,8,24). The named interface conditions and helper/reference conventions are part of each theorem. Raw NAE phase decoding gives one shared factor two under the whole-instance normalization equivalence. Exact gadgets and strict division must remain distinct when their fibers differ; adding an unused bit is a dominated strict-count witness, not a competitive new construction.

Trevisan, Sorkin, Sudan and Williamson's canonical witness-column method is established prior art (P91), and its erratum (P92) rules out an unrestricted finite-helper assumption. Our counting constraints, exact replay and Lean statements are independently implemented. Whether any particular matching gadget/minimum theorem is new is unresolved; search signed constraint implementations, exact-one/NAE gate libraries and pp-definability classifications before making that claim. AND symmetry transport does not by itself create a new gadget theorem.

## RR003: isolated OR4 count-spectrum optima

[Full statement/proof](research/or4_reencoding.md), [codec](research/or4_reencoding.py), [replay certificate](research/or4_optimality.json), [Lean](formal/NPFormal/IsolatedOR4.lean).

The fifteen-model target `(x1 OR x2) AND (x2 OR x3) AND (x4 OR x5)` gives a valid-witness bijection from one isolated OR4 clause by recoding its boundary. Among all width-at-most-three CNFs with 15 models its coordinate minima are simultaneously (N,M,L)=(5,3,6). Among outputs with 15q models for any integer q>1 the minima are (6,3,6), attained at q=2 by an unused bit. The decision-only isolated component can be dropped, giving (0,0,0). These claims concern a fixed independently satisfiable component; they are not a general SAT-to-2SAT reduction or a shared-port substitution.

The written lower bounds use capacity, clause rejection cubes, two-clause support signatures and unit substitution. Independent replay covers 27,495 short formulas and 31,943 low-occurrence formulas; it does not rely on synthesized gadget search success. The actual finite witness/vector bijection, counts and two-clause arithmetic cases are Lean checked. Normalization, support compression and the unbounded minimum theorem still need formal adapters.

Closest prior work: P95 studies prescribed model-count CNFs/DNFs; P98 constructs representative counting formulas. The basic use of prescribed counts is known. The width-constrained simultaneous minimum and explicit comparison with retained-port optimality are candidates for further review, not established new results. Search beyond the paper's title/abstract, including its references, small #2SAT spectra, Boolean formula minimization and enumeration-encoding work.

## RR004: exact guarded component compiler

[Code and formulas](research/component_recoding.py), [complete finite model tests](tests/test_component_recoding.py). For b isolated distinct-variable OR4 rows and residual prefix excess s:

```
N=n+b+s; M=m+2b+3s; L'=L+2b+6s.
```

Versus the existing full-definition prefix compiler this saves b clauses and 4b occurrences at equal N. Signed reconstruction, unused declared bits and prefix auxiliaries are explicit. Every selected variable occurs nowhere else; shared variables, repetitions and tautological rows fall back to the existing compiler. This is an experimental `Reduction`, outside the live registry. Lean proves its fixed component codec and generic product transport, not the entire Python allocation/layout.

Potential contribution: this exact construction and its proved admission guard. Independence and component caching themselves are established (P96); generic component encoding/rank-unrank and knowledge compilation must be checked before asserting priority. No solver-speed gain has been measured.

The general entry point now supports arbitrary isolated widths through the RR010 codec portfolio; the OR4-only entry point retains its previous contract. See RR009 for the mixed formulas and formal scope.

## RR005: sign-aware downstream cost

[Worked counterexample](research/anchor_free_exact_one.md). A signed target can have fewer variables/constraints yet become larger after conversion to positive-only exact-one. Signed XOR and NAE phase choices also change the number of distinct negatively used variables while preserving the signed model set. Therefore the intermediate (N,M,L) vector is insufficient for that downstream objective. This motivates recording sign statistics in exact scenario frontiers; it is not a claim that syntax-sensitive encoding cost is a new general concept.

## RR006: proof-carrying three-contract atlas

[Optimality framework](OPTIMALITY.md), [proof library](formal/README.md), [closure ledger](K50_CLOSURE.md). Reusable objects include witness equivalences, uniform fibers with positive factors, counted private-block products, one shared phase, semantic catalogues, integer covers, exhaustive obstruction trees and explicit additive layout assumptions. Correctness, count recovery, serialized size and computational optimality are separate obligations.

P93 already synthesizes reductions with checkable artifacts. P97 already provides formally verified certification of projected knowledge compilation; P91 already optimizes gadget classes. Our candidate contribution is the particular integration of three counting contracts, exact size/frontier data and reusable checked lower bounds across the selected relation families. Scope, meaningful coverage and a comparison against those systems must be established before any paper-level originality claim. Ordinary bijection composition, finite products, mixed radix, Tseitin definitions and NP-completeness are known foundations.

## RR007: solver-technique transfers

[Mechanism ledger](TRANSFER_LEDGER.md), [donor priorities](TRANSFER_PRIORITIES.md), [structural SAT experiments](STRUCTURAL_SAT.md). Record a proposed new transfer only with: its source rule and primary citation; extraction/recognition assumptions; mapped target deduction and sound explanation; reconstruction/count impact; checking cost; and held-out benchmarks with ablation. A supplied pattern map is not general pattern recognition. Soundness is not evidence of improved solving speed. Existing matching/circuit/linear deductions must be compared with global constraints, lazy clause generation, pseudo-Boolean reasoning and SAT preprocessing before describing them as new techniques. No competition-level performance result is established.

The graph-isomorphism pass uses common-neighbor color signatures to recognize binary permutation groups in residual classes and uses XOR elimination to close those branches with exact counts. Separating signature rows also close cases with growing uncolored classes, with a checked uniqueness lemma and exact count comparisons. The study compares uncolored and colored instances against individualization and refinement. The CFI construction and polynomial bounded-color algorithms have established prior art. [Method, proof and benchmark](GRAPH_MAPS.md#graph-isomorphism-with-affine-finishes) The connected switch fixture proves an exponential bound for the current smallest-class search and for its extensions with fixed-support swap certificates. Checked involutions remove the short-arm instance's independent choices. [Lower-bound proof and benchmarks](GRAPH_MAPS.md#an-exponential-family-for-the-affine-search) Reversible matching components give an exact polynomial terminal for uniform intercomponent blocks. A twin expansion with matched layers reduces general GI to size-two matching components and gives a bounded-anchor obstruction. [Matching terminal and reduction](GRAPH_MAPS.md#polynomial-counting-through-reversible-matching-components) Conditional tree messages extend exact counting to forest couplings. A linear-size incidence construction shows that bipartite, 2-degenerate couplings with size-two matching components already capture general GI. [Forest theorem and sparse reduction](GRAPH_MAPS.md#polynomial-counting-on-forests-of-coupled-matching-components) The direct polynomial-bound audit records an exact small-anchor terminal and exponential point and single-field representation barriers. [Algebraic proof audit](research/gi_polynomial_bound.md) A chief-series recursion gives polynomial implicit transport for bounded occupied affine rank or nullity and an exact sparse affine quotient shortcut. A clean row family forces a superpolynomial transversal in the solvable-quotient enumeration and expresses binary code permutation equivalence with an explicit lift count. [Occupied-block proofs](research/gi_occupied_blocks.md)

The affine dimension recursion gives a candidate improvement to Theorem A.20 of Hajiaghayi and JafariRaviz. It returns the full implicit multicoset transporter in deterministic polynomial time for a solvable quotient with an explicit permutation cover and listed occurrences. It combines Luks and Miyazaki's module decomposition with exact projection transport and Miller's explicit hyperedge joins. The working proof removes the occupied rank and nullity bounds and is available for independent review. Exact row shortcuts cover bounded component rank or nullity in the affine family and small joint stabilizers in the nonsolvable row terminal. Small coordinate carriers also give a polynomial shortcut for balanced Johnson products. The general row terminal and joint inherited-phase budget remain open. [Solvable terminal proof](research/gi_solvable_transport.md) ? [Affine and product scopes](research/gi_support_components.md)

## RR008: direct UHC-to-DHC orientation selector

[H07 construction, formulas and tests](K4.md#h07-uhc-directly-to-dhc-without-a-factor-of-two). H07 selects one orientation of each source tour. For minimum degree at least four, its guarded-port branch trades a larger target for exact parsimony. Literature review of counting-Hamiltonian reductions and orientation gadgets is pending. Rubin's supplied paper has a separate audit.

The [Lean low-degree proof](research/hamiltonian_edge_support/H07_LOW_DEGREE.md) covers the minimum-degree anchor, both ordinary inverse laws and the exact vertex and arc formulas. Degree three saves 69 vertices and 143 arcs against the former selector. One-tour probes give the `2m-2` decision and exact minima for the fixed-neighborhood comparison wherever the respective masks exist. The probes exclude exact masks at degree four and above. Strict recovery requires full bidirection and divisor two.

The former prefix selector admitted an 18-arc deletion from its forced-false
row. Contracting that prefix then saved 16 vertices and 34 arcs over the
former implementation. Both constructions remain in the comparison audit.
[Argument and replay](research/hamiltonian_guarded_ports/README.md)

The terminal can enforce selection directly. Each selected pair needs the
terminal as predecessor of its private entry port, and the terminal can
have only one successor. This removes every prefix row and base clause.
The promoted layout emits `n+11p` vertices and `2(m-d)+24p` arcs for
`p=d(d-1)/2`, saving `13p-3` vertices and `27p-6` arcs over the former
production map. Lean checks the graph emitted by the selected minimum-degree
anchor and both inverse laws in the public cycle convention. Within the fixed
emitter, the same anchor minimizes vertices and arcs together.
Complete graphs support every
selector arc for the degree-uniform deletion-mask comparison. Publication
priority and optimality across other selector templates remain open.
[Proof scope and production replay](research/hamiltonian_guarded_ports/README.md#registered-dispatch-and-public-witnesses)

The registered directed-cycle to undirected-path construction uses one leaf
and emits `3n+1` vertices and `2n+m` edges. Cutting the root's internal
triple edge already makes its middle vertex an endpoint. Lean proves the
canonical witness bijection and the necessity of a leaf in the fixed
split-root seam template with uniform attachment. It also checks both H07
compositions ending in undirected Hamiltonian path and longest path. The
construction saves one vertex and one edge compared with the earlier
two-leaf implementation. A second lower bound forces the spanning
threshold in graph-preserving, order-only longest-path reductions for
graphs with at least two vertices. Literature priority remains open.
[Argument and scope](research/hamiltonian_cycle_paths/README.md#one-leaf-undirected-path)

## RR009: isolated OR5 recoding and size minima

Follow-up experiment, 2026-10-29. A single isolated five-literal OR clause has 31 models. This six-variable target has 31 models:

```
(-x1 OR -x2) AND (-x1 OR -x3) AND (-x1 OR -x4)
AND (x2 OR -x5 OR -x6)
```

With x1=false the ternary clause has seven choices on x2,x5,x6 and x3,x4 are free, giving 28 models. With x1=true, x2=x3=x4=false and the last two bits have three choices. Mapping source codes 1,...,31 to the sorted target model codes gives an explicit finite bijection. Full source/target enumeration and all 62 inverse laws were executed independently through `CNF.accepts`. The exact prefix baseline has (7,7,17); this target has (6,4,9), saving one variable, three clauses and eight occurrences on this isolated component. The shared-variable guard is still necessary. The guarded OR4/OR5 component compiler now implements this construction with complete finite tests. It remains experimental and outside the primitive/route registry.

**Written simultaneous minimum theorem.** Among width-at-most-three CNFs with exactly 31 models, (N,M,L)=(6,4,9) is attainable and minimal in every coordinate. For any integer q>1 and exactly 31q models, the minimum is (7,4,9), attained at q=2 by one unused bit. Dropping the fixed satisfiable component gives the decision-only minimum (0,0,0). The strict form is dominated by the exact form and is only a proof comparator. Full optimality is now supported by the Lean semantic bridges and symbolic obstruction in RR015, alongside the independent exhaustive arithmetic cores. Arbitrary-CNF variable, clause and occurrence minima, matching typed CNFs, both witness maps and unused-bit lifting are closed. Whole compiler refinement remains open.

**Variables.** Five variables cannot represent 31 models: a nontrivial width-three clause rejects at least four assignments, while no nontrivial clauses gives 32. Fewer variables fail capacity. Strict division requires at least 62 models; on six variables, a nontrivial clause rejects at least eight, leaving at most 56, while no nontrivial clauses gives 64. Capacity leaves 62 as the only candidate 31q at six variables, so strict N>=7.

**Clauses, all positive q.** Normalize literals and discard tautologies. For three clauses of widths a,b,c<=3, let ab,ac,bc be their pairwise support intersections and t their triple support intersection. All seven Venn-region sizes are nonnegative; their union has u=a+b+c-ab-ac-bc+t<=9 variables. Let p,q,r indicate compatibility of the three pairs of falsifying assignments; disjoint pairs are necessarily compatible. Inclusion-exclusion gives

```
2^u - 2^(u-a) - 2^(u-b) - 2^(u-c)
+ p*2^(u-a-b+ab) + q*2^(u-a-c+ac) + r*2^(u-b-c+bc)
- (p AND q AND r).
```

The triple intersection, when compatible, fixes every variable in the union and has size one. Enumerating all 1,672 support/compatibility signatures gives no positive multiple of 31. The allowed compatibility flags deliberately overapproximate possible sign patterns, so no real formula is missed. [OR5ClauseBound.lean](formal/NPFormal/OR5ClauseBound.lean) now kernel-checks this exclusion and its lifting through any number of unused bits; [CountCubes.lean](formal/NPFormal/CountCubes.lean) proves generic inclusion-exclusion. The full CNF-to-signature adapter remains a written proof. One/two clauses can be padded by duplication; empty conjunctions have a power-of-two count and empty clauses count zero. Unused variables multiply by a power of two, coprime to 31. Hence every positive 31q count requires M>=4, for arbitrary declared variable counts and q.

**Occurrences, all positive q.** Suppose L<=8 and the count is a positive multiple of 31. Repeatedly fix any unit, remove satisfied rows and false literals, and remove the fixed variable. This preserves the full count and reduces the occurrence budget. The residual cannot have an empty clause or be an empty conjunction. When no units remain, M>=4 and every row has width at least two, so L<=8 forces exactly four binary rows and L=8. Their used support has at most eight variables. Embed it in eight declared variables; removing/adding unused bits preserves positive divisibility by 31. Exhausting all 6,913,340 four-row multisets of normalized binary clauses on eight variables, including repeated rows, gives no positive multiple of 31. Therefore L>=9. Normalization and the terminating unit/support argument supply the unbounded bridge; the finite enumerations alone are not an arbitrary-reduction proof.

**Analytical binary-clause replacement.** The four-binary exclusion also has a short proof independent of the enumeration. Build the variable graph of a normalized binary CNF, one edge per clause. A connected component with e clauses has at most e+1 vertices; repeated edges only weaken this bound. If e<=4, it has at most five variables. Any nontrivial binary clause excludes one quarter of its component assignments, so that component has at most `3*2^(v-2)<=24` models. Isolated unused variables contribute factors two. Different components share no variables, hence their model counts multiply. Since 31 is prime, a positive product divisible by 31 needs one positive component factor divisible by 31; every nontrivial factor is at most 24, a contradiction. This covers signs, disconnected components, repeated clauses and arbitrary unused variables. The normalization/unit stage excludes tautological/repeated-variable rows before this binary case. Thus the occurrence proof can use component counting and the density lemma, with the 6,913,340-case replay retained as an independent check. The graph-component cardinality and prime-factor adapters are not yet Lean proved here.

More generally, a binary CNF with at most m>=1 clauses has each nontrivial component count at most `3*2^(m-1)`. A positive count divisible by an odd prime p greater than that bound is impossible. This is an application of standard component factorization and elementary graph/prime bounds; no claim is made that the general principle is new. The application supplies a compact proof certificate target for RR009 and reusable counting bounds for later families.

**Reproduction and evidence.** The bounded searches ran under the 2,000,000,000-byte process-tree cap. Three-clause arithmetic took less than a second; the binary core took about 2.47 seconds and peaked at 35,618,816 job-commit bytes. The first exploratory six-variable three-clause search checked 1,863,158 non-pruned triples and found no 31-model formula. The later signature proof covers a larger scope. The four-clause construction was found after 47,989 intersections, then independently recounted. These experiment timings are not solver benchmarks.

The following standalone replay uses existing tested literal truth-table utilities and checks the construction, both codecs, the strict fibers and both lower-bound cores. The original discovery replay ran separately from the then-287-method regression suite. A six-method OR5 module now integrates the cores and compiler into the main regression suite; the mathematical support/unit/component bridge remains written and needs independent review.

```python
from itertools import combinations_with_replacement, product
from collections import Counter
from np.optimality.memory import limit_memory
from np.model import CNF
from np.research.or4_optimality import clauses, masks
from np.research.or4_reencoding import bits
limit_memory()
f = CNF(6, ((-1,-2), (-1,-3), (-1,-4), (2,-5,-6)))
codes = [v for v in range(64) if f.accepts(bits(v,6))]
assert len(codes) == 31
for u in range(1,32):
    assert codes.index(codes[u-1])+1 == u
for v in codes:
    assert codes[codes.index(v)] == v
strict = CNF(7, f.clauses)
fibers = Counter(codes.index(v & 63)+1 for v in range(128)
                 if strict.accepts(bits(v,7)))
assert set(fibers) == set(range(1,32)) and set(fibers.values()) == {2}
signatures = 0
for a,b,c,ab,ac,bc,t in product(range(4), repeat=7):
    if min(ab-t, ac-t, bc-t, t, a-ab-ac+t, b-ab-bc+t, c-ac-bc+t) < 0:
        continue
    u = a+b+c-ab-ac-bc+t
    for p,q,r in product((False,True), repeat=3):
        if (ab == 0 and not p) or (ac == 0 and not q) or (bc == 0 and not r):
            continue
        count = 2**u - 2**(u-a) - 2**(u-b) - 2**(u-c)
        count += int(p)*2**(u-a-b+ab) + int(q)*2**(u-a-c+ac) + int(r)*2**(u-b-c+bc)
        count -= int(p and q and r)
        assert count <= 0 or count % 31 != 0
        signatures += 1
assert signatures == 1672
rows = tuple(row for row in clauses(8,2) if len(row) == 2)
truth = masks(8,rows)
checked = 0
for i,j,k,l in combinations_with_replacement(range(len(rows)),4):
    count = (truth[i] & truth[j] & truth[k] & truth[l]).bit_count()
    assert count == 0 or count % 31 != 0
    checked += 1
assert checked == 6913340
```

**Checked progress.** [CNFDensity.lean](formal/NPFormal/CNFDensity.lean) proves the subcube density gap for arbitrary variable and clause counts, signs, repetitions, tautologies and empty clauses. It establishes unrestricted exact/strict variable minima for OR4 and OR5. [IsolatedOR5.lean](formal/NPFormal/IsolatedOR5.lean) supplies the actual six/seven-variable typed CNFs, exact parameters/counts, finite code/vector bijection, and matching variable-optimum theorems. The subsequent OR5Optimality/RR015 semantic and prime-component proofs also close the full clause/occurrence theorem. [cnf_spectra.py](optimality/cnf_spectra.py) packages the independently replayed cores; [or5_optimality.json](research/or5_optimality.json) pins their complete spectra. [Compiler tests](tests/test_or5_optimality.py) check all 3,840 signed/permuted OR5 clauses, both witness inverses, invalid witnesses, mixed/disjoint components, free variables, contradictions and shared-variable fallbacks. Signature semantics are checked against all three-clause multisets on four variables, 2,500 seeded cases through nine variables, and the maximum disjoint support.

For the mixed isolated-component compiler, let b4,b5 count selected OR4/OR5 clauses and s the residual prefix excess. Its exact size vector is `N=n+b4+b5+s, M=m+2b4+3b5+3s, L'=L+2b4+4b5+6s`; source-derived width, ID-bit and witness-bit parameters are also checked against emitted instances. This saves b5 variables, b4+3b5 clauses and 4b4+8b5 occurrences relative to the original exact prefix compiler. The isolation guard is essential; this does not prove a global optimum for shared-variable formulas.

Closest prior art remains P95/P98 and small prescribed-count Boolean formulas. No search hit establishes priority. The possible contribution is this specific counted construction, simultaneous width-constrained minimum and its integration with guarded component compilation; literature review and formal admission remain pending. Larger blocks can have additional compression, so component optima do not establish the globally optimal whole-CNF compiler.

## RR010: general OR-k bounds and mixed-radix induction

[OR-family derivation](OR_FAMILY.md), [implementation](research/or_family.py), [case portfolio](research/or_family_cases.json), [tests](tests/test_or_family.py). For each k>=4, every width-at-most-three CNF with (2^k-1)q full bit-vector models, q a positive integer, has N>=k+1, at least k+1 used variables, L>=k+1, and 3M>=k+1. If q>1 then N>=k+2. [ORFamilyBounds](formal/NPFormal/ORFamilyBounds.lean) proves N bounds for unrestricted target sizes; [SupportCompression](formal/NPFormal/SupportCompression.lean) proves arbitrary used/free-variable factorization and the occurrence/clause corollaries. This allows arbitrary signs, repeated variables/rows, tautologies, empty rows and unused bits. These are not decision-only bounds: a known satisfiable isolated component can be dropped for decision semantics.

[ORFamily](formal/NPFormal/ORFamily.lean) proves the all-k source count and executable rank/unrank, `(2^(2a)-1)=(2^a-1)(2^a+1)`, and an even-arity witness induction. The concrete Python family combines OR-a with either a star plus-count formula of cost (a+1,a,2a), or for a>=3 a two-edge formula of cost (a+1,a-1,3a-5). The vectors cross, so both are retained when nondominated in the stated width/size scenario. With the repeated-doubling scheme k=2^t, its variable cost is 2^t+t-1, proved from the recurrence. This is not an optimality assertion for that scheme or all arities: for OR8 the current ten-variable construction exceeds the nine-variable lower bound.

The general isolated compiler now selects every supported isolated distinct-variable width w_i>=4, with local vectors (N_i,M_i,L_i) and residual prefix excess s. Exact whole-instance formulas are `N=n+sum(N_i-w_i)+s`, `M=m+sum(M_i-1)+3s`, `L'=L+sum(L_i-w_i)+6s`. Every selected variable occurs exactly once in the complete source. The earlier b4/b5 formulas in RR004/RR009 are subcases. All declared free variables and signed source values are reconstructed. The Python layout is tested rather than Lean refined; no new primitive/route is admitted.

All small codec model spaces and both inverses are exhausted through the stated arity bounds, plus large rank boundaries through arity 1024. The Lean/Python fixture covers all source codes through k=8, selected 16/64/128-bit boundaries, even steps a=0,...,4, and all assignment/support pairs through five variables. Closest prior art includes prescribed-count CNFs P95 and weighted/unweighted counting P98. Elementary ranking, product factorization, density and the algebraic identity are established tools; no claim is made that these principles are new. Next gate: compare the specific bounded-width construction/bounds with P95 and related counting literature, close recursive CNF refinement, and resolve unattained arities before claiming a universal optimal family.

## RR011: isolated OR6 simultaneous size minima

The target `(x1 OR x2 OR x3) AND (x4 OR x5) AND (x6 OR x7)` has 7*3*3=63 models. The explicit mixed-radix codec maps source rank u-1 to three nonzero groups of widths (3,2,2); its inverse reconstructs the source. Exact (N,M,L)=(7,3,7) is attainable. Adding one unused bit gives 126 models and strict-division (8,3,7), factor two. This strict construction is dominated by the exact form and is a proof comparator, not a useful additional portfolio entry. The decision-only size minimum for this satisfiable isolated block is (0,0,0).

[IsolatedOR6.size_optimum](formal/NPFormal/IsolatedOR6.lean) proves that **every** width-three CNF with 63q models for q>0 has N>=7, M>=3 and L>=7; `strict_size_optimum` strengthens N to eight for every integer q>1. The general RR010 support theorem gives L>=7 and 3M>=7, so no bounded gadget-search assumption is needed. Matching target counts, vector semantics, parameters and both witness inverses are Lean checked. The complete signed two-clause six-variable spectrum, 27,495 zero/one/two-row multisets, provides an independent check. Python tests also cover all 64 sign assignments and all 720 port permutations separately, both complete counted domains, strict tags and whole-formula compiler boundaries.

This exhibits a nonmonotone isolated optimum: OR5 needs four clauses/nine occurrences, while OR6 needs three/seven. Shared-variable interfaces cannot use arbitrary port recoding. Novelty of this particular optimal construction and application remains unestablished; the count product is elementary, and P95/P98 must be compared. Next gate: independent mathematical/prior-art review and full guarded compiler refinement, rather than inflating this local result to whole-grid optimality.

## RR012: counted semantic gadget reversal

[Prototype and contracts](GADGET_UNFOLDING.md), [code](preprocessing/or_unfold.py), [tests](tests/test_gadget_unfold.py). Given proposed private variables, the recognizer includes every occurrence of each private variable, builds the complete bounded local relation and retains all satisfying private completions per boundary assignment. A one-completion relation permits exact elimination; constant positive fibers give a uniform quotient with explicit recovery; varying fibers require weights/dependent tags. A total integer count ratio alone is insufficient: a test has aggregate ratio two but local fibers one and three. Compression recovers the original raw count by multiplying a quotient count only when uniformity is proved. It must not be assigned the opposite forward-reduction division convention.

[CountedProjection](formal/NPFormal/CountedProjection.lean) proves generic reconstruction as `originalModels ≃ Sigma publicModel, Fin(weight(publicModel))`, its uniform/exact specializations, decision preservation under positive fibers and finite weighted count equality. This is a general theorem. The concrete Python clause recognizer/variable allocator is tested rather than formally refined. Tests exhaust all 256 three-bit Boolean relations, count/inverse laws, nonoptimal redundant definitions, XOR, free variables, contradictions, assumptions/protected-variable relabeling, budget limits and the unsound-elimination counterexample from P100 Section 8.1. The local search is complete only within its configured private/boundary/row/candidate bounds. An OR5 prefix can unfold partly into 4-SAT or fully into 5-SAT; a three-literal width cap prevents widening.

This is both an instance transformation and a potential solver-preprocessing technique. Definability-based model-counting preprocessing is established in P99 (B+E); semantic definition mining/gate elimination is established in P100 (Kissat/Kittens). Those ideas, OR-gate reversal and count preservation are not claimed new. The candidate contribution is their integration with audited completion tags, a reusable relation interface and the family atlas. No default solver change or speed gain is claimed. Next gate: formal recognizer refinement, supported explanation/model reconstruction, and held-out scheduling ablations before competition claims.

## RR013: an all-arity OR recurrence

[Full derivation, quantified interfaces and evidence](OR_RECURRENCE.md). Given an m-model CNF and R signed pins selecting a model t, the retained formula plus `(-s OR p)` for every pin and `(-s OR -b)` has exactly 2m+1 models. Its two ordinary model branches have an explicit bijection with `(oldModels x Bool) + Unit`; this is not a total-count-ratio inference. The new singleton branch has a one-pin isolation certificate. Width stays at most max(old width,2), and the exact increments are N+2, M+R+1, L+2R+2. [ModelSuccessor](formal/NPFormal/ModelSuccessor.lean) proves the generic equivalence/count law and actual typed CNF semantics, parameters, width preservation and full CNF-model equivalence.

Starting with OR1's zero-variable true formula, combine disjoint star products with this successor. From state (N,M,R) at arity a, the even state is `(N+a+1,M+a,R+1)` and the odd state is `(N+a+3,M+a+R+2,1)`. For the canonical signed 2-CNF forest, N=k+floor(log2(k))+popcount(k)-2, M=N-R and L=2M. [ORRecurrence](formal/NPFormal/ORRecurrence.lean) proves the cost equations, binary-digit coverage, depth power interval and all-arity bounds. Small better bases and two-edge plus blocks remain additional practical alternatives. Full recursive CNF and Python certificate-checker refinement remain open; no whole-grid or all-arity optimality claim is made.

[Four-method regression module](tests/test_or_recurrence.py) checks every tiny model and inverse, factor-two tags, forged certificates, an independently tested tree-CSP counter, and exact counts plus boundary rank maps through k=8192. That case uses (8204,8191,16382), versus the exact prefix's (16381,24568,57326). These are encoding sizes, not measured SAT-solving speedups. Prescribed counts, Shannon branching and product decompositions are established tools; closest checked leads remain P95 and P98. The particular width/forest recurrence and size analysis are novelty candidates pending primary-literature comparison and independent mathematical review.

## RR014: constructive dominance needs the isolation interface

For the OR5 target (6,4,9), the plus-count star at exponent five gives OR10 state `(N,M,L,width,R)=(12,9,19,3,3)`; the two-edge form gives `(12,8,19,3,4)`. The latter terminal instance dominates in N/M/L/width. Applying the same proved successor produces `(14,13,27)` from the former and `(14,13,29)` from the latter. Both have exactly 2047 models and explicit witness maps. Thus ordinary terminal dominance is insufficient for this family of future constructions.

The internal state frontier now includes R and deduplicates equal vectors; the public terminal frontier still discards the ordinary dominated form. Complete small model counts confirm both 1023-model parents, and regression tests preserve the two-occurrence reversal. This is an application of standard state-sufficiency/contextual dominance, not a claim to have invented it. The specific counterexample and its role in a reusable counted-reduction atlas are recorded as a candidate engineering/research result. New constructors with other future costs must introduce their own required state parameters rather than inherit this five-coordinate completeness claim.

## Bounded literature review log

2026-10-29 review: primary searches for prescribed fifteen-model CNFs, optimal parsimonious SAT/3SAT gadgets, exact-one/NAE XOR gadget minima, component caching and automatic reduction certificates. Read P95 Section 1/Definition 1/Theorem 3 and relevant reference metadata, P98 Section 4/Lemmas 1-2 from the primary proceedings, P96 introduction/algorithm discussion, P97 publisher abstract and P93 author repository description. Those are partial reviews, not comprehensive exclusions of earlier constructions. Some initial DOI/author-copy fetches failed; the accessible proceedings copies are linked below. No external code was copied in this pass.

- P95: Chandran, Gajjala, Meel, [CNFs and DNFs with Exactly k Solutions](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2025.9), SAT 2025. Closest model-count minimization lead for RR003/RR004.
- P96: Sang, Bacchus, Beame, Kautz, Pitassi, [Combining Component Caching and Clause Learning for Effective Model Counting](https://www.satisfiability.org/SAT04/programme/21.pdf), SAT 2004 workshop paper. Component decomposition/counting is established.
- P97: Bryant, Tan, Heule, [Certifying Projected Knowledge Compilation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2025.8), SAT 2025. Certified compilation/counting framework prior art; projected counts and raw multiplicities are distinct contracts.
- P98: Chakraborty, Fried, Meel, Vardi, [From Weighted to Unweighted Model Counting](https://ijcai.org/proceedings/2015/103), IJCAI 2015. Prescribed-count representative formulas and normalization are established.

2026-10-29 recurrence follow-up: re-read P98 Section 4 chain definitions and Lemmas 1-2, and P95 problem/width scope. Bounded primary searches for prescribed-count 2-CNFs, rooted-tree order ideals and forest/Mersenne constructions did not establish priority or exclude prior work. Rooted-tree/poset literature remains a lead; no unreviewed search snippet is adopted as a theorem or a novelty claim.

## RR003/RR004 formal closure follow-up (2026-11-04)

The previously written isolated OR4 simultaneous minima are now kernel checked in [OR4Optimality](formal/NPFormal/OR4Optimality.lean): exact (N,M,L)=(5,3,6), strict uniform division (6,3,6), and the separately proved decision-only empty target (0,0,0). The clause and occurrence lower bounds quantify over every width-at-most-three target CNF with 15q models, for arbitrary positive integer q and arbitrary declared unused bits. Actual typed targets and both witness inverses are included. This is completion of an existing candidate result, not a newly established priority claim.

The proof uses a reusable [actual signed-clause subcube bridge](formal/NPFormal/CNFCubes.lean) and [unit-elimination witness/tag reconstruction](formal/NPFormal/UnitElimination.lean). A unit eliminated while retaining its declared variable doubles the model count; the tag must be retained or divided out. The generic occurrence bound is L>=k+2 when a width-three CNF with (2^k-1)q models contains a unit, for k>=4 and q positive. The full arbitrary-domain two-clause exclusion is transported from a small arithmetic superset through proved support compression, rather than trusting a normalizer or raw model-count table.

New independent Lean/Python comparisons cover 360 raw clauses, 820 ordered normalized clause-pair counts, 2,088 unit profiles (including 239 positive strict increases and 1,849 zero-count cases), every witness/tag and 96 exact/strict target valuations. At that intermediate checkpoint the shared-port OR4 bounds, full OR5 occurrence/signature proofs, whole guarded compiler refinement and grid-wide optimality remained open; RR015 below closes the isolated OR5 proof. Closest prior art remains P95/P98 and standard unit propagation/count reconstruction; no new literature search or novelty conclusion is claimed for this proof-engineering follow-up.

## RR009 semantic proof follow-up: intermediate checkpoint (2026-11-04)

The unrestricted isolated OR5 four-clause minimum is now kernel checked in [OR5Optimality](formal/NPFormal/OR5Optimality.lean), for every width-three CNF with 31q models and q positive. The actual signed-clause support/Venn adapter, pairwise consistency/triple intersection flags, tautology removal, compression coverage and both ordinary typed exact/strict witness maps are closed. Repetitions and arbitrary unused declared variables are included. The construction still has exact (6,4,9) and strict-division (7,4,9) vectors; variable and clause coordinates are formally optimal. The final occurrence coordinate remains open in Lean: L>=8 is proved generally and L>=9 with a unit, while the independently tested unit-free four-binary exclusion is the remaining gate.

Reusable additions are [FiniteRegions](formal/NPFormal/FiniteRegions.lean), [ClauseCompatibility](formal/NPFormal/ClauseCompatibility.lean), [ClauseSignatures](formal/NPFormal/ClauseSignatures.lean), a generic clause-to-occurrence bound stable under all positive count factors, and [CNFFreeBit](formal/NPFormal/CNFFreeBit.lean). OR4 and OR5 now share the ordinary free-bit witness/tag/count implementation. Independent comparisons include 61,613 actual clause triples, all 522 tiny free-bit formulas and ordinary OR5 witness maps. This completes part of an existing written proof and supplies shared proof infrastructure; novelty and priority remain unestablished, with P95/P98 still the closest reviewed prior art. No whole-grid or whole-compiler optimality is inferred.

## RR015: symbolic prime-component obstruction and complete OR5 formal optimum

Research date: 2026-11-04. [Statement and complete argument](research/or5_symbolic_proof.md), [component product](formal/NPFormal/CNFDisjoint.lean), [prime interface](formal/NPFormal/CNFComponentBounds.lean), [four-support cut](formal/NPFormal/FourSetCuts.lean), [four-binary exclusion](formal/NPFormal/FourBinaryClauses.lean), [closed optimum](formal/NPFormal/OR5Optimality.lean).

The complete isolated OR5 exact (6,4,9) and strict uniform-division (7,4,9), attained at q=2, size minima are now kernel checked over arbitrary width-at-most-three raw target CNFs with 31q models and all positive integer q. The decision-only empty target is separately proved correct. This completes RR009's previously written occurrence proof and its actual typed witness maps.

A reusable obstruction proves that a positive count divisible by a certified prime cannot split into two independent components each below a previously proved clause minimum. Declared free bits remain in the exact model product. Four binary supports with at least six used variables have at most two repeated memberships beyond their union, so a sixteen-state Boolean identity and small integer budget produce one of seven disjoint cuts. Applying the obstruction excludes the four-binary case without a fixed variable bound. A generic tight-row/unit-elimination theorem then gives nine occurrences. The earlier 6,913,340-formula Python replay is retained as independent evidence.

New comparisons include 24,710 disjoint-layout profiles and all 197,232 assignment/product witness maps, 1,863 guards, 48,683 support profiles and 96 residue cases. The test library retains the composite counterexample 15=5*3 and a five-variable connected four-edge path to prevent dropping essential hypotheses. Initial monolithic arithmetic proofs exceeded the 2 GB cap; the final proof separates tiny membership identities, summation lifting and explicit arithmetic cases. No failed search or resource limit is used as an optimality certificate.

Novelty is unestablished. Component counting is standard, including P96 ([Sang et al., SAT 2004](https://www.cs.toronto.edu/~fbacchus/Papers/SangetalSAT2004.pdf)); P95/P98 study prescribed-count encodings and remain the closest reviewed size-construction context. A bounded primary-source search and targeted P95 text checks did not establish priority. The candidate contribution is the specific width-constrained optimum and reusable kernel-checked prime/support obstruction, subject to independent mathematical and prior-art review. No whole-grid optimality or SAT-competition performance claim follows. Next gate: reviewed concrete compiler/layout refinement and reuse in further families.

## RR002/RR006 retained-port formal closure follow-up (2026-11-04)

The retained-port OR4 decision vector (5,2,6) is now fully kernel checked over every finite declared helper count, with the matching splitter and its complete nonuniform fibers. Complete exact (5,4,10) and strict-division (6,4,10), attained at q=2, simultaneous minima are now kernel checked for every helper count and every positive integer factor, with both ordinary-target witness maps and inverse laws. [Statement, derivation and tests](research/retained_or4_cores.md).

New reusable modules prove minimal-core extraction for arbitrary constraint/world types, autarky extension and exclusion, a complete-world checker and actual inclusion-minimal deletion algorithm. The retained-CNF adapter proves positive essential-port coverage, no negative boundary literal in a zero-core, both signs of each active helper and n+2H<=L<=kM. It proves at most two active helpers in every three-clause OR4 zero-core and connects the actual finite minimizer to that theorem. The clause proof now avoids finite core classification: monotone equal-cardinality fibers force a common witness unless a negative boundary port exists; proper two-row cores have full capacity at every single-zero-port input, so the sole outside clause would force a prohibited full-capacity uniform fiber. Private-unit fiber bijections and factor-two counts, exact unit parameter partitions, a two-world minimal-core bound and weighted sublist slack now close the ten-occurrence proof. Concrete independent raw-template OR4 layouts are now closed in PrivateLayout/OR4Compiler; isolated/recursive and graph/arithmetic layouts remain open. [Compiler proof and scope](research/or4_compiler_layout.md).

Independent comparisons include 1,380 arbitrary-relation profiles, 6,114 CNFs and 1,365 nested-fiber profiles, totaling 711,020 valuation comparisons. OccurrenceFixtures adds 3,095 exact parameter profiles, all 4,200 private-unit fibers (418 positive and 3,782 zero), 1,082 product witnesses, 112 ordinary codec valuations and guard cases, for another 26,170 comparisons. They retain all 396 named minimal two-helper core placements, all 577 normalized outside clauses on up to three fresh helpers, equal counts without inclusion, the width-equality counterexample, repeated constraints, zero/duplicate/incorrectly incomplete world inventories, unused private bits and a pure-autarky count-loss example. The same OR4 source has 15 exact, 24 decision and 30 uniform-two target models. Explicit counterexamples guard the joint two-world quantifier, unit presence, the one-port case and the q>0 premise. The retained unit parameter map is N unchanged, M-A, L-B, with the exact maximum trimmed width; reconstruction carries one bit in every boundary fiber. The finite minimizer enumerates worlds and is a proof utility, with no polynomial running-time claim.

Minimal cores, pure literals and autarkies are established techniques, including the recorded P39 Handbook resource. No mathematical novelty is claimed for those ideas or the classical splitter. The contribution recorded under RR006 is the scoped formal proof and reusable implementation path; comparison with existing formal libraries remains pending. This does not upgrade any whole-grid optimality claim.

## Maintenance and promotion rule

For every new result, add a stable ID, exact quantified statement/variants, witness/count convention, full parameter vector, proof and test artifact links, closest primary sources, current novelty classification and a falsifiable next gate. Keep failed conjectures/counterexamples with their IDs. Promote to a paper claim only after an independent mathematical review and a documented comparison showing the precise difference from prior work; benchmarking claims additionally need reproducible held-out results. This ledger is included in verification hashes so the claim/evidence snapshot remains reviewable.


## RR002/RR006 independent compiler closure follow-up (2026-11-04)

[Complete statement and scope](research/or4_compiler_layout.md), [PrivateLayout](formal/NPFormal/PrivateLayout.lean), [FlatPadding](formal/NPFormal/FlatPadding.lean), [OR4Compiler](formal/NPFormal/OR4Compiler.lean). The concrete forward-ID OR4 compiler now has kernel-checked simultaneous exact bounds (n+m,4m,10m) against every independent raw four-port uniform-template competitor. Strict division has (n+m+1,4m,10m), attained by one global free bit; a factor 2^r*product(q_i)>1 forces at least m+1 helper/free coordinates. Decision lower bounds, matching (n+m,2m,6m) emission and arbitrary signed-wiring correctness are also checked.

The reusable allocator proves source-ID preservation, private-coordinate separation, both ordinary-model inverse maps, empty/heterogeneous block cases and exact emitted M/L sums. The concrete padding adapter proves both witness inverses and count doubling for the existing natural-ID representation. Independent fixtures check 441 layouts, eight concrete compiler profiles and all 9,118 assignments, including explicit nonparsimony and shared-tag size savings. This is formal closure of the existing template theorem and an engineering contribution candidate under RR006. No novelty is claimed for the classical splitter, free-bit padding, allocation or additive argument. The exact construction dominates strict padding on size, so no dominated production primitive is added. Cross-clause sharing/simplification, isolated/recursive layouts, machine runtime and full-grid optimality remain separate.


## RR006 canonical Hamiltonian formal closure (2026-11-04)

[Statement and evidence](research/hamiltonian_matrix_proof.md). The four canonical H01 variants now have Lean-checked ordinary SAT/3-CNF target witness bijections, count laws and closed size formulas, including wraparound adjacency, root, undirected orientation and minimum-size false branches. Reusable additions are the pairwise exactly-one/permutation-matrix codec, structural finite-variable CNF bridge, weighted clause accounting and finite pair/interval/nonarc counts. The Python interleaved row order is retained. Independent fixtures check 531 matrices, 88 graphs, all 3,508 source functions and 121,748 target assignment samples/full inventories; complete DPLL target-model sets match the permutation-cycle oracle on every graph and both encodings.

The position matrix, pairwise exactly-one encoding, root/orientation convention and prefix gates are established techniques. No mathematical novelty, graph-size optimum or solver improvement is claimed. This records formal closure and reusable engineering under RR006, with comparison to existing formal libraries pending. Optional unrooted/noncanonical variants, reversal/rotation factors, forced-path graph splitting and port-gadget refinement remain open.


## RR006 Hamiltonian symmetry/count closure follow-up (2026-11-04)

[Proof, quantified class and exhaustive evidence](research/hamiltonian_symmetry_proof.md). Generic free-involution normalization and structural cyclic coordinates now prove actual rotation/reversal/dihedral products. Both canonical/tag inverses close the n, 2 and 2n uniform laws for noncanonical position matrices, with exact SAT/3-CNF parameter maps and division recovery. Native H04D has a factor-two cycle bijection, n'=n/m'=2m, the correct small-graph shortcut and a vertex-coordinate lower bound only in the injective retained-source-vertex class. A complete finite edge/arc adapter proves doubled symmetric counts. Canonical and variant matrix proofs share the new constrained-matrix and matrix-to-SAT helpers.

Independent evidence includes 4,331 generic profiles/17,066 worlds, 872 cyclic permutations through six vertices, 76 native graph profiles, 176 matrix profiles and 300 fully reconstructed source/tag products. Twenty-four positive strict matrix cases beat their same-source canonical comparator in clause/occurrence count. Fixed-point/aggregate-count and asymmetric-adjacency counterexamples guard essential premises. These are established symmetry/bidirection/injection facts and formal closure, with no mathematical novelty or graph-size breakthrough claimed. The engineering contribution remains under RR006, subject to comparison with existing libraries. The seven registry/runtime factor contracts are now admitted, with whitelisted source-dependent programs, explicit integer tags, both runtime inverses and mixed-radix composition. The fixture checkers compare these maps directly with Lean. The H02 follow-up below closes splitting/counts and a scoped vertex optimum. General edge accounting and port-gadget proofs remain open; no whole-grid optimum follows.


The H04D support proof identifies the unique minimum off-diagonal arc set within same-label arc deletions that retain strict integer count recovery. If the source has witnesses, divisor two is forced. For pair-local maps, the complete-graph test forces the full bidirected arc vector on every input. The replay checks 15,750 finite prunings and finds 156 positive graphs whose support is smaller than the full bidirected graph. [Proof and scope](research/hamiltonian_symmetry_proof.md#minimum-arc-support-for-strict-same-label-recovery)

Lean characterizes pair-local decision rules by the empty set, one edge, a directed two-edge path, or a directed triangle of singly directed pairs. The directed triangle attains the decision arc frontier and gives an exact witness bijection at orders three through five. From order six onward an avoiding ring excludes every exact pair-local rule. The census checks all 14,348,907 oriented masks at order six. [Proofs and census](research/hamiltonian_edge_support/PAIR_LOCAL_CONTRACTS.md)

## RR006 direct cycle splitting and template vertex bound (2026-11-04)

[Proof, quantified template and validation](research/hamiltonian_split_proof.md). Six reusable Lean modules now prove generic cyclic neighbor forcing, actual H02 expansion/contraction, both ordinary witness inverses, exact counting and the 3n vertex parameter. Both possible simple two-vertex port templates fail even decision equivalence: a missing internal edge loses a directed two-cycle; a present edge turns a bidirected three-vertex star into an undirected six-cycle. Complete table classification and the matching exact three-vertex path prove vertex-coordinate optimality for identical simple templates with the stated out-to-in external wiring. This lower bound covers decision, pure parsimony and every positive uniform count factor.

The result concerns this explicit template class. The edge-accounting follow-up below closes general 2n+m accounting and the matching edge-coordinate minimum in this class. Mixed/shared/anchored layouts, unrestricted transformations, machine runtime and full-grid closure remain open. The path construction, degree forcing and small obstructions are elementary; no mathematical novelty is claimed. The entry records formal closure and reusable engineering under RR006, pending comparison with existing formal libraries. Independent fixtures cover 73 graphs, 213,519 pointwise source/target functions, complete native model sets, separate exhaustive obstruction counts and seven corruption rejections.


## RR006 uniform-template simultaneous size closure (2026-11-04)

[Proof and exact class](research/hamiltonian_split_proof.md). The generic unordered-edge library now proves an explicit bijection between target edges and the disjoint sum of source-vertex/internal-template-edge pairs and directed nonloop source arcs. Endpoint normalization preserves the direction of opposite source arcs. The resulting M=n*e_template+m count applies to every simple template of order at least two, including templates that fail Hamiltonian correctness and zero/one-vertex source universes.

For a correct uniform port template, the positive directed two-cycle forces two distinct internal neighbors at a nonport vertex. Thus e_template>=2. Combined with the proved k>=3 bound and matching exact path, `TemplateCostBounds.simultaneous_optimum` closes (N,M)=(3n,2n+m) simultaneously for this class. The lower bounds require decision correctness only, so they also cover pure and positive-uniform count contracts. The positive-uniform minimum permits factor one; strict-factor attainment remains separate. No smaller division variant exists within the class.

All 74 simple templates on two through four vertices are checked against every source digraph through order three: 5,180 profiles, all 355,878 pair/diagonal values, all 55,709 edge-code products and reconstructions, and seven corruption rejections. This closes the full H02 parameter vector and supplies reusable normalization, cardinality and template-edge interfaces. These elementary counting/degree facts carry no mathematical novelty claim; RR006 records formal engineering, with prior-library comparison pending. Whole-grid or unrestricted optimality is not upgraded.


## RR006 unsigned TSP costs and support formal closure (2026-11-04)

[Exact statements and evidence](HAMILTONIAN_COSTS.md). H05Z now uses zero/one edge costs, B=0 and one-bit weight/budget fields; the same-tour bijection preserves exact counts. Its integer payload is P+1 rather than H05's 2P+max(1,bit_length(n)), where P=n(n-1)/2. Positive metric H05 remains an explicit scenario because the smaller form can fail the triangle inequality even on a positive four-cycle. That example has count one in both domains and payloads seven versus fifteen bits.

Reusable Lean modules prove minimal positive unsigned widths, cost shifts with essential lower-bound/budget-room guards, both graph-to-TSP ordinary witness inverses, all destination parameters and metricity of the positive form. The ordinary form attains the complete unsigned-format payload minimum under explicit injective source-vertex retention. The separate positive-alphabet minimum assumes nominal cost capacity at least two and budget at least target order; it is not an optimum over all metric encodings. A tight-budget weighted tour is exactly a Hamiltonian cycle of its minimum-cost support graph, providing a proved count-preserving contract for an existing solver transfer.

Independent Lean/Python fixtures add 341,631 pointwise comparisons, 618 width profiles through 129 bits, complete tiny tour inventories, four failed-premise/scenario controls and nine corruption rejections. Python additionally covers both encodings on all 1,100 graphs through five vertices and all 729 four-vertex ternary weight matrices across nine budgets. There is no mathematical novelty claim for affine cost shifts, the classical cost gadget or support reasoning. RR006 records formal closure and production engineering; prior-library comparison, solver implementation refinement, performance and whole-grid optimality remain open.


## RR006 graph-subset duality and fixed-codec closure (2026-11-04)

[Statements, quantified classes and evidence](SUBSET_DUALITY.md). One shared Lean adapter now proves all six direct clique/independent-set/vertex-cover ordinary-witness bijections, exact counts and full destination parameters for arbitrary graph orders and signed thresholds. Reusable foundations cover unordered complement edges, selected/complemented cardinality, positive signed-field minima including empty lists, and one-bit subtraction growth.

A separate fixed-codec theorem quantifies over threshold-independent target graphs on the same n labelled vertices, the prescribed Boolean converter/bound rule and pointwise correctness for every signed k. Two-vertex probes at a loose threshold force every offdiagonal adjacency bit. The direct graphs therefore attain the forced edge counts and minimum declared fields in that class. Candidate witness bijections and a generic positive-instance count lemma force uniform factor one. Merely decision-preserving maps, aggregate count equality, threshold-dependent graphs, different codecs and extra vertices remain outside the theorem; no unrestricted grid claim is promoted.

Independent fixtures add 234,370 predicate comparisons, 6,822 reduction profiles, all 28,496 accepted model reconstructions in both directions, 1,235 signed widths, 159 common fields, 305 subtraction profiles and 210 graph-signature comparisons. Controls retain 36 equal-count/different-labelled-witness cases and a restrictive-threshold failure; all 14 corruption tests must fail validation. Four Python regressions additionally cover 52,230 maps through five vertices and large counts through 2^257 without enumeration.

The dualities, pair probes and signed-width arguments are established elementary facts. No mathematical novelty is claimed. This is reusable formal closure under RR006, with prior-library comparison pending. The direct subset ILP follow-up below closes that adapter; arithmetic CNF, native implementation refinement and whole k=50 closure remain open.


## RR006 direct subset ILP formal closure and boundary compaction (2026-11-04)

[Statements and exact vectors](SUBSET_ILP.md). Shared Lean modules now evaluate actual signed integer matrices and prove the three cover/independent-set/clique to Boolean-ILP witness bijections, counts and every destination coordinate. The production constructor resolves proved empty/unique boundaries before allocating rows, and removes vacuous cardinality constraints. Lean proves simultaneous size dominance over the unregistered literal-row reference, and matching global target-format minima for the classified zero/one-witness regimes. Field minima fix the emitted integer data; general row or alternate-codec optimality is not established.

Independent fixtures add 210,570 pointwise comparisons, complete model inventories and both inverse laws for 6,822 compact/reference profiles, 289 ordinary ILP profiles and fifteen corruption rejections. There are 2,700 strict size savings, including 1,327 positive profiles. Five Python regressions additionally exercise all small graphs, signed boundaries, huge fields/counts and lazy resolved constructors.

The inequalities, boundary simplifications and target-format arguments are elementary established techniques. No mathematical novelty is claimed. RR006 records reusable formal closure and production engineering, with comparison to prior formal libraries pending. Solver performance, other row/codecs, arithmetic CNF and full k=50 closure remain open.


## RR006 Boolean ILP polarity, field frontiers and production closure (2026-11-04)

[Statements, exact formulas and quantified classes](SUBSET_POLARITY.md). Boolean variable complementation now has generic ordinary-witness inverses and dimension/nonzero preservation in Lean. Shared field formulas account for selected cardinality and inside/outside conflicts. All six registered subset adapters have complete piecewise destination vectors and count proofs. The default uses a minimum-payload cardinality-only polarity; the second mode retains a smaller RHS field and has both coefficient/RHS fields at most two bits on every source. The default dense payload never exceeds the compact identity or literal references.

With a retained cardinal row and a conflict edge, the coefficient field is forced to two bits for every mask. One-bit RHS feasibility is equivalent to an exact-size independent-set/cover witness in the conflict graph. Any one-bit mask is optimal in the fixed-row class; when no such witness exists, a balanced prefix attains the matching two-bit minimum. This does not provide a polynomial algorithm to find the best mask. In the conflict-free interior, every mask is dominated by one of the two proved Pareto candidates, with matching minimality/incomparability, collapse at gap one and a strict dense-payload preference for the all-negative form. Other matrices, rank codecs, row deletion and sparse formats remain separate.

Independent fixtures add 572,614 pointwise comparisons, 6,822 actual construction profiles, 1,043 generic signed-ILP/mask profiles and all 22,809 masks on 1,539 small graph profiles. There are 1,246 strict default payload savings over the old compact base, including 1,091 positive cases; 18 construction profiles have incomparable field scenarios. All 23 corruptions must fail. All 147 positive cases where the prefix misses a better mask remain controls. Seven Python tests additionally cover complete small truth tables, field frontiers through eight variables and large arithmetic/count boundaries; 12 portable counted cases retain tradeoffs and lower-bound/collapse examples in all three domains.

The substitution and underlying graph/cardinality arguments are elementary; no mathematical novelty is claimed. This records reusable formal and production engineering under RR006. Comparison with prior formal libraries, better polynomial mask heuristics or checked bounded searches, native solver performance, other encoding classes and complete k=50 closure remain open.


## RR006 checked-mask and dense ILP count-format follow-up (2026-11-05)

The registered subset-to-ILP maps now improve their prefix through two checked polynomial proposals. Arbitrary-proposal ordinary witness/count/vector and dominance proofs, exact matching graph certificate checks and constructive conditional mask optima are closed. A 13-vertex positive greedy failure is retained with 28 ordinary solutions in each domain and a certificate improving dense payload from 616 to 594 bits. The complete cardinality-only field frontier remains separate. [Proofs and tests](CHECKED_MASKS.md).

Arbitrary-matrix isolated OR-k dense Boolean ILP N/M/field/payload minima are exact (k,1,1,1,k+1) and strict division (k+1,1,1,1,k+2) at k>=2, with matching ordinary witness codecs. The actual cardinality frontend has an all-n count bridge and attained exact coordinates at n>=2; decision elimination has a separate constant-format minimum. A general NNZ minimum is not proved. [Full scope](ILP_COUNT_BOUNDS.md).

These are elementary greedy validation, primal/dual graph-certificate and counting-capacity arguments. No mathematical novelty is claimed. RR006 records reusable formal engineering, pending comparison with prior libraries. Native solver gains, general mask optimization, other formats and full k=50 closure remain open.

## RR006 clausal ILP frontend and reusable normalization (2026-11-05)

[Statements, exact vectors and proof scopes](ILP_CNF.md). Recognized integer inequalities now emit a clause directly before the arithmetic backend is allocated. The direct prefix-to-SAT alternative retains the smaller maximum-width scenario; arithmetic remains an unregistered comparison reference because the new prefix form size-dominates it. On the same seven-model OR3 source, the previous `(N,M,L)=(35,107,280)` becomes `(3,1,3)`. This is a concrete improvement over the project's previous baseline, with no literature-first or solver-performance claim.

Reusable Lean modules prove signed-row normalization and polarity invariance; the complete positive-threshold clause criterion; minimum occurrences against any equivalent ordinary signed/repeated clause on the same coordinates; actual raw and exact prefix-CNF witness bijections/counts for all-clausal or individually impossible ILPs; and exact parameters for those branches. Abstract row-cost dominance reuses the additive layout interface. General mixed arithmetic refinement, unit-coordinate alternatives and whole-formula optimality remain open.

Independent fixtures exhaust 26,811 rows/402,345 Boolean worlds, both normalization sums, recognized-row cost coordinates and 822 conjunction profiles. Every supported raw/prefix source and target world and both ordinary inverse laws are checked; genuine arithmetic profiles remain unsupported in the Lean frontend. Six Python methods additionally cover mixed rows, complete eight-clause subsets, repeated/tautological CNF roundtrips, huge signed coefficients, search independence and reference-size tradeoffs. Fifteen reusable boundary cases have full independent counts. [P101-P103](PAPERS.md) document relevant PB irrelevance, mixed translation and proof-transfer work. The argument is elementary; originality relative to earlier formal libraries is unestablished.


## RR016: counted full-adder template Pareto points

**Status:** kernel-checked scoped optimum and reusable formal engineering; mathematical novelty unestablished. [Exact class, formulas and validation](ARITHMETIC_CIRCUITS.md), [Lean theorem](formal/NPFormal/FullAdderBounds.lean), [four replayable exclusions](results/optimality/circuits/full_adder/), [build evidence](formal/verification.json).

For ordinary CNFs of width at most three retaining five distinct boundary ports A,B,C,S,T with projection decoder and relation A+B+C=S+2T, decision and pure parsimony attain (N,M,L)=(6,10,30). No zero-helper decision template exists; with one helper every decision template needs at least ten clauses and thirty occurrences. For strict uniform multiplicity q>1, no one-helper template exists. Two helpers attain (7,10,30) with q=2, and every positive fiber of size at least two needs at least ten clauses/thirty occurrences at that helper count. Thus these are minimum-variable Pareto points, not a complete frontier over larger helper counts. Raw repeated, reordered and tautological clauses are represented; no restriction to a handpicked gadget library is used within these width/port bounds.

The matching actual ten-clause cell has a unique parity helper, ordinary-model bijections for arbitrary signed/aliased inputs, exact counts and a `BitVec.adcb` identity. Strict division adds one global independent Boolean tag, with both reconstruction inverses and count doubling. The exact construction is smaller, so the strict reference is retained for proof/testing rather than registered as a useful production alternative. The production arithmetic backend now uses this cell in place of five separate gates: per cell, fresh coordinates/clauses/occurrences decrease from (5,17,45) to (3,10,30). All independent parameter predictors and route formulas have been updated.

Reusable `WitnessCover` and `BoundedCatalogue` interfaces check complete witness branches, weighted cover leaves, raw-clause representation and the resulting M/L bounds. Four independently replayed certificates and 117 generated Lean catalogue/exclusion modules support the concrete minima. Cross-language evidence exhausts 576 signed/aliased exact/strict profiles, both inverse maps and all target worlds, plus complete raw clause catalogues on five through seven coordinates; 21 corrupted fixtures must fail. Python tests retain explicit strict count increases and same-source exact comparisons.

[P106-P107](PAPERS.md#arithmetic-cells-and-certified-pb-translations) document earlier ten-clause adder and certified PB translation work. No new construction, solver speedup or literature-first optimum is claimed without a construction-level prior-art comparison. Searches at larger helper counts are incomplete and cannot prove exclusions. Width-four encodings, other decoders, context-specific alias/constant optimizations, mixed-row arithmetic and unrestricted reductions remain open. Framed programs, actual word wiring and comparisons are now closed below; specialized first/last cells are required before any word-optimality claim.


## RR017: six-clause joint half-adder minimum

**Status:** kernel-checked minimum-variable Pareto points in the stated four-port width-three class, matching ordinary witness/count/size maps, a native emitter and independent finite implementation checks. Construction has established prior art; novelty of the scoped formal minimum remains unestablished. [Reproducible search](research/arithmetic_frontend/half_adder_search.py), [saved result and source hash](research/arithmetic_frontend/half_adder_candidate.json).

With distinct retained ports (A,B,S,T) and A+B=S+2T, this raw width-three CNF has N/M/L=(4,6,16):

```text
(B,-T) (-S,-T) (-A,B,S) (A,-B,S) (A,B,-S) (-A,-B,T)
```

All 16 assignments satisfy the formula exactly when the relation holds. The complete normalized clause universe has 65 rows, of which 19 preserve all four positive worlds. Two coordinate orders in a 4,096-mask clause-subset dynamic program attain the simultaneous six-clause/sixteen-occurrence minima. Ordinary normalization can delete repetitions and tautologies without increasing costs; the canonical raw-clause/lower-bound bridge is now closed by HalfAdderBounds, as detailed below. A separate JavaScript truth-table/subset-DP check found the same minima with a different attaining formula.

There are four ordinary exact models. Adding one free Boolean tag gives eight and division factor two, with reference vector (5,6,16); the smaller exact form dominates it and no separate nonparsimonious production algorithm is introduced. P108 explicitly gives a six-clause/sixteen-occurrence half adder, disqualifying construction novelty. P106 reports seven-clause half adders without establishing a minimum or printing its cell.

[HalfAdderBounds](formal/NPFormal/HalfAdderBounds.lean) proves simultaneous M/L minima at the minimum variable count, arbitrary raw-row completeness and both ordinary witness maps/counts. Four saved weighted-cover certificates are independently replayed and transported into kernel-checked exclusions. The strict lower bound permits nonuniform fibers of at least two; its matching construction is uniform factor two. Larger-helper M/L tradeoffs, other widths/codecs and contextual aliases are outside this minimum.

The shared [FunctionalBlocks](formal/NPFormal/FunctionalBlocks.lean) interface proves arbitrary old-clause framing, heterogeneous programs and concatenation, input preservation, final assertions, both ordinary inverse maps, counts, widths and additive costs. The signed/aliased [native half emitter](encodings/half_adder.py) is compared independently with Lean over 2,424 exact/strict profiles from 65 programs, including zero dimensions/blocks, unused inputs, all eight ternary clauses and 955 positive count-doubling pairs. All 23 deliberate corruptions are rejected. A negative control deletes the two binary rows: its fibers still double but its retained sum/carry outputs are wrong. Thus numerical count recovery alone cannot certify the intended retained-output relation.

This closes the staged component's production admission and supplies reusable proof engineering under RR006. No new mathematical construction or performance gain is claimed. The word emitter still uses the raw full-adder loop; verified first/last-cell specialization, complete mixed-row refinement and unrestricted transformation optimality remain open. Actual word/comparator refinement is closed in the follow-up below.


## RR006 actual word/comparator backend and memoized interpreter (2026-11-05)

The canonical library now proves the actual joint-word output wiring, modular sum/overflow, unsigned constant comparison and sum-then-comparison for all widths and signed/aliased preexisting inputs. Ordinary witness inverses, exact counts, one global factor-two tag, retained unused coordinates and complete closed size vectors are shared through functional programs and guarded assertions. The integer sum/comparison theorem explicitly requires no overflow; small positive counterexamples enforce that premise. A cached Vector interpreter is proved equal to the extensional evaluator and encoded witnesses, including zero dimensions and zero-helper blocks.

The independent implementation bridge compares Python's ordered raw signed clauses, ports, dimensions and integer semantics against Lean. Its 7,312 profiles separate 7,020 complete small-world, 280 sampled large-word and 12 cost-only wide-ID profiles; 24 deliberate corruptions are rejected. There are 1,409,740 additional predicate/world comparisons and 1,517 positive same-source factor-two pairs. [Exact formulas, sources and limits](ARITHMETIC_CIRCUITS.md#actual-words-comparison-and-cached-evaluation-2026-11-05).

Ripple addition, prefix comparison, free tags and memoized interpretation are established techniques. No new mathematical construction, unrestricted optimum or solver-performance result is claimed. This records reusable formal and implementation engineering under RR006, pending comparison with prior libraries. Endpoint/context optimization, whole-word/comparator lower bounds, repeated weighted sums and complete mixed-ILP wiring remain open.

### RR006 follow-up: universal mixed-row construction and relative size proof

[ILP/CNF scope and exact formulas](ILP_CNF.md#complete-mixed-frontend-and-reference-comparison-2026-11-05). The shared library now proves repeated weighted accumulation, signed integer row semantics, actual guarded-prefix composition, mixed/default/reference compilation, both ordinary inverse maps, exact or one-global-factor-two counts, and full N/M/L/raw-width formulas. `ILPSizeBounds` closes the full-constructor N/M/L/ID comparison against the arithmetic reference, including false/vacuous shortcuts and shared overhead. Raw long-clause width remains separate. Four reusable atlas components consume this layer across the registered ILP-to-CNF variants.

The 565-case / 4,520-profile cross-language audit checks actual ordered clauses, 535,587 additional source/target worlds, all 35,316 model/inverse pairs, paired positive/zero exact-versus-strict counts, wide integer fields and 28 corruption guards. Complete truth tables, complete model enumeration with sampled invalid worlds, and cost-only huge headers are labeled separately. No external code was copied. This is reusable formal/implementation engineering and a comparison against the project's baseline; **no literature-first mathematical result, unrestricted optimum or solver speedup is claimed**. Endpoint/constant-context reductions and whole-word lower bounds remain research obligations.

### RR016 follow-up: all-helper projected width minimum (2026-11-14)

[Proof, attaining vectors and exact scope](PROJECTED_WIDTH.md). The canonical majority-closure obstruction now proves maximum clause width at least three for the retained half/full-adder and AND/OR/XOR relations with any number of helpers. Actual exact/factor-two native and catalogue constructions attain three. Complete-world prefix and wanted codecs close the bridge to the existing adder catalogue contracts for all helper counts and positive requirements. Ordinary individual-fiber enumeration, unique completion, padding and coordinate-reindex bijections form a reusable library; the original research namespace imports the canonical source.

The implementation audit checks 14 complete cell profiles, 6,200 complete tiny-formula transport profiles, 18,552 actual boundary fibers, both ordinary inverse maps, all 522 tiny normalized CNFs and 3,985 codec cases including explicitly sampled wide codes. Forty-five corruptions are rejected. The positive exact/strict pairs double, while zero pairs remain zero. This is a scoped width-coordinate optimum and reusable proof engineering, not an unrestricted gadget/transform optimum or a solver-performance result. The underlying majority-closure argument is established; no new mathematical construction or literature-first formalization is claimed. Novelty relative to existing formal libraries remains unestablished. Larger-helper M/L tradeoffs, width-four scenarios and contextual/alternate-codec optima remain open.
### RR006 follow-up: seeded first term and reusable word comparison (2026-11-14)

[Construction and exact scope](SEEDED_ARITHMETIC.md). The new canonical `SeededWords`/`SeededRows` constructors prove that each nonempty normalized row saves exactly 3W variables, 10W clauses and 30W occurrences against the project's old zero-initialized accumulator. They prove unconditional modular arithmetic, capacity-guarded integer arithmetic, actual ordinary witness inverses, exact/factor-two counts and parameter formulas. `WeightedRows.compareWord` factors out comparison proofs so other word encoders can reuse them. Independent Python checks cover ordered raw clauses, both actual Lean inverse maps, complete small/native model sets, overflow, constants, aliases, zero widths and wide words.

This is an improvement to the project's reference construction and reusable formal/implementation engineering. First-term initialization is an established programming simplification; no literature-first mathematical result, unrestricted optimality, novelty relative to existing Lean libraries or solver speedup is claimed. The full registered ILP compiler still uses the old layout; promoting the new helper with complete low-width and aggregate accounting is the next obligation. The strict padded map is a dominated testing reference, not a frontier variant.

An additional [finite parity-slice census](research/arithmetic_frontend/parity_sum.json), reproduced by `python -m np.research.arithmetic_frontend.parity_sum`, examines all 4,170 width-at-most-two CNF relations on four coordinates and all 256 subsets of the eight-world parity relation. Exactly 67 parity subrelations are representable; their maximum size is four. The six maximum relations each need four binary clauses, and form three complementary pairs. This supports an eight-ternary-clause minimum for a retained four-port parity relation with one private helper, attained by the two-XOR construction. The arbitrary raw-clause/slice and counted lower-bound bridge is now kernel-checked; see RR018 below. The finite census remains an independent calculation. No new mathematical novelty or unrestricted word-optimality claim follows.



## RR018: retained parity minimum-helper bounds and reusable slicing

**Status:** kernel-checked scoped project theorem; construction and mathematical/formalization novelty unestablished. [Full statements, proof chain and tests](PARITY_SUM.md).

For four distinct retained even-parity ports and ordinary raw width-at-most-three CNFs with projection decoder, decision and exact counting attain (N,M,L)=(5,8,24). Every one-helper decision representation is automatically parsimonious. Strict positive-uniform division needs at least two helpers; at that minimum it forces factor two and attains (6,8,24). The M/L bounds are proved at these minimum helper counts. Arbitrary-helper positive uniform encodings satisfy 2*q <= 2^h; maximum clause width at least three follows for all projected decision encodings.

The proof reuses a generic raw CNF restriction/fiber interface and a generic isolated-model n-clause bound, rather than enumerating candidate gadgets. A kernel-checked 256-relation parity census is transported to arbitrary signed/repeated CNFs. Actual two-XOR native rows equal the optimal canonical rows after reindexing, and ordinary exact/strict encoders, decoders, both inverse laws and counts are proved. The padded map is dominated and retained only as a reference. A decision-equivalent control with unequal 1/2 fibers has no uniform divisor.

Independent fixtures require 6,296 profiles, complete small source/target worlds, 3,980 boundary fibers, both ordinary inverse directions and rejection of 165 corruptions; five Python methods exercise native constructors and boundary cases. P109/P110 record parity/XOR prior art. No literature-first construction, unrestricted M/L minimum, solver speedup or full-grid optimality is claimed. Wider clauses, larger-helper tradeoffs, alternate codecs, endpoint word/ILP promotion and technique transfer remain open.


## RR019: parameterized endpoint words and weighted rows

**Status:** kernel-checked reusable arithmetic proofs and independently checked native implementations; an exact improvement over this project's reference, with construction and formalization novelty unestablished. [Scope, formulas and evidence](WORD_ARITHMETIC.md).

All-width modular word addition uses a half adder first, full adders in the middle and a sum-only cell last; width one is one XOR and width zero emits nothing. Fresh N/M/L costs are (1,4,12) at width one and (3W-2,10W-6,30W-20) at W>=2. Against the retained full-cell loop, the latter saves exactly two coordinates, six clauses and twenty occurrences per addition. No shared false bit is required by the word constructor. These are constructor savings, not word-optimality lower bounds.

A reusable backend contract proves seeded weighted accumulation, comparison, ordinary exact/tagged witness inverses, counts and N/M/L formulas once for any admitted adder. The full backend equals the old seeded constructor literally; the modular backend is coordinatewise no larger. Integer meaning requires an explicit no-overflow capacity premise. Arbitrary source clauses are preserved, including false and free-coordinate cases.

Independent evidence requires 5,584 profiles from 2,792 cases, complete native model sets, all source worlds, full small target spaces, all ordinary inverse pairs and rejection of 300 corruptions. Larger target invalid worlds are sampled and identified separately. Thirty-four checked examples are retained. Five Python methods additionally check constructors, count increases, atomic validation, wide words and the cost-only source index 2^128 (129 ID bits).

P106/P108 record established arithmetic-cell and simplification work. No new circuit, literature-first optimum, solver-speed gain or full-grid closure is claimed. Production mixed-ILP promotion, universal low-width branch adapters, width-four alternatives, contextual sharing and unrestricted optima remain open.


## RR020: two-bit modular-addition variable minimum

**Status:** kernel-checked project theorem in the retained-port width-three class; literature-first mathematical or formalization novelty unestablished. [Proof, scope and replay](research/word_addition/README.md).

For six distinct retained ports [a0,b0,a1,b1,s0,s1] representing S=(A+B) mod 4, every decision-correct width-at-most-three raw CNF with coordinate projection needs at least two private variables, with no bound on clause count. Pure parsimony and every positive uniform factor inherit the same lower bound. The actual modular endpoint constructor attains it exactly at (N,M,L)=(8,14,40). M/L optimality and the strict-factor private-variable minimum remain open. A larger factor-two padding reference recovers counts by division and is not a registered frontier variant.

The proof reuses the complete seven-variable raw clause reflection from the full-adder library. An untrusted 119-node certificate has 60 explicit negative-world leaves; Lean checks both helper choices at each internal node, exact eligible pools and every terminal obstruction. Generic projected-model/catalogue and unused-bit bridges are reusable. Independent checks cover all 256 exact and 512 padded target worlds, all 64 boundary fibers, 48 source and 48 target inverse pairs from actual typed Lean maps, and rejection of 16 corruptions. This does not prove larger-word, alternate-decoder or full-grid optimality. No new arithmetic gadget is claimed.

## RR021: reusable complete modular ILP backend and constructor savings

**Status:** kernel-checked shared compiler/count/size proofs, production promotion and independently checked native output; construction and formalization novelty unestablished. [Full formulas and evidence](MODULAR_ILP.md).

A weighted-row backend contract now shares heterogeneous mixed-row and constant-free hybrid composition, normalization consumers, ordinary exact/tagged witness inverses, full size formulas and dominance across admitted arithmetic implementations. The reference APIs delegate to this library. The registered ILP-to-SAT/3SAT default uses seeded modular endpoints. For every default general row, W>=2 and q>=2 are proved from failed one-clause recognition. This closes the low-width adapter needed for the complete production migration.

Let A=sum W(q-1), T=sum(q-1), G=sum(W-1), Z=sum(W-popcount(B)), delta mark any arithmetic, C count direct clauses, H count their occurrences and S count prefix helpers. Absent the global impossible shortcut, exact sizes are N=n+delta+(3A-2T)+G+S, M=delta+(10A-6T)+3G+Z+C+3S, L=delta+(30A-20T)+7G+2Z+H+6S. A>=2T and subtraction-free balances are proved. Default N/M/L and ID width are no larger than the old direct-clause or all-arithmetic reference; maximum width equals the previous direct-clause policy. For x+y+z<=1, (13,33,90) replaces the arithmetic reference's (23,65,190). Specialized encodings can be smaller, so this is not an unrestricted optimum.

The 565-case library checks 4,520 exact/tagged profiles, 41,728 source and 516,869 target worlds, every native model, 35,316 inverse pairs in each direction, and 30 corruptions. It retains empty/free/false systems, all eight ternary clauses and each seven-clause omission, mixed ordering, wide integers and cost-only large headers. Positive exact/tagged comparisons strictly increase counts; zero cases remain zero. Seeding and endpoint specialization are established techniques; no literature-first encoding or competitive solver performance is claimed.


## RR022: complete projected XOR signed-field frontier and equality adapters

**Status:** canonical Lean source, universal scoped Pareto theorems and
independent typed/native implementation checks; admission follows the current
canonical verification receipt. Mathematical and formalization novelty are
**unestablished**. No literature-first gadget or unrestricted optimum is claimed.

[Complete scope and proof chain](PROJECTED_ILP.md). For two distinct retained
Boolean XOR ports, arbitrary private Boolean coordinates and signed integer
rows with positive declared fields, the complete six-coordinate frontier
(N,rows,NNZ,bA,bR,dense payload) is (2,2,4,2,2,12) or (3,2,5,2,1,14) for
decision/exact and positive uniform contracts allowing factor one. Strict
selectable uniform division has (3,2,4,2,2,16) or (4,2,5,2,1,18), attained
at factor two. No helper/row/coefficient search cap appears in completeness
or Pareto proofs. Prescribed q>2, sparse formats and other codecs remain open.

[General equality and exact formulas](UNIT_RHS.md) extend the forced-bit
construction to arbitrary signed S=T and declared subset sum: S-T*t<=0 and
-S+(T-1)*t<=-1 force t=true uniquely. A generic arbitrary-ILP free-bit library
shares both ordinary inverse laws, known factor-two division and exact fields.
The equality pair library checks 2,542 profiles, 60,060 target worlds and 5,424
inverse pairs in each direction; 786 positive strict pairs double and 485 zero
pairs remain zero. Twenty-two malformed records fail. The XOR attainment
family separately checks 4,088 target worlds, 1,022 inverse pairs each and 13
corruptions. Strict padding is dominated by exact and retained as a test
reference. No new primitive or solver-speed claim follows. P111/P112 record
standard XOR/ILP prior art; priority of this precise formalization is unestablished.

## RR023: smaller binary zero-item tags, with a scoped minimum

**Status:** separately kernel-checked algebra, with complete staged ordinary
zero-expansion/forward-portfolio codecs, fields and polynomial payload now
closed by RR025. Production promotion and unrestricted optima remain open.
Mathematical and formalization novelty are **unestablished**.
[Proof, formulas, example and replays](research/partition_tags/README.md).

The existing positive first-false partition reduction preserves indexed zero
items using pairs of (S+1)*3^j. Pairs of (S+1)*2^j suffice in the candidate,
with the same n+z+2 items and ordinary witness layout. H=(S+1)*(2^z-1) gives
anchors S-T+H+1 and T+H+1 when T<=S; the impossible branch is unchanged.
Every emitted weight and common field width is no larger than the reference.
For four zero items, the ten-item output's common field drops from six to five
bits while retaining all sixteen normalized witnesses.

Thirteen checked declarations prove all-arity binary attainment, the exact
geometric sum, arbitrary-length signed noncancellation, Boolean-pair meaning
and pointwise minimum among integer sequences where each tag exceeds S plus
all earlier tags. This is a meaningful template-class minimum, not optimality
over all partition encodings, item counts or instance-specific arithmetic.

The 2,401-case candidate experiment checks 716,702 complete small target worlds,
complete native model sets for seven larger profiles and 17,619 inverse pairs
in each direction. There are 290 strict field improvements. Same-weight raw
oriented controls double counts on 1,896 positive small cases and remain zero
on 498 negative cases, with exact division. Forty-five actual Lean tag
sequences match independent arithmetic. P113/P114 record classical partition
and superincreasing background. This is an improvement over this project's
reference; no literature-first construction or whole-transform optimum is claimed.


## RR024: proved packed partition map and shared numeric normalization

**Status:** canonical Lean source, ordinary codec/count/parameter proofs and
complete small native implementation checks. Current admission follows the
canonical verifier. Mathematical and formalization novelty are **unestablished**;
this records a proved improvement over the project's retained reference.
[Exact scope and formulas](SUM_NORMALIZATION.md).

Six reusable modules (115 declarations) cover complement phase normalization,
the direct positive first-false partition-to-Subset Sum tail map, minimum
unsigned fields, certified false resolution and the packed production adapter.
For any Subset Sum instance, target>total emits the minimum-format false
instance (N,bA,bT,payload)=(0,1,1,1); otherwise indexed zero-weight choices are
retained. Both ordinary inverses, exact counts, idempotence, complete destination
vectors, polynomial payload and coordinatewise reference dominance are proved.
Field minima are for actual emitted values, not unrestricted reduction minima.

The 706-source-profile library executes 1,104 valid typed maps plus 26 invalid
inputs, all 21,285 source and 6,712 target worlds, 1,250 ordinary inverse pairs
in each direction and 1,604 phase inverse pairs each. All 23 corrupted records
fail. There are 137 strict payload improvements, including 46 satisfiable
profiles. Source (8,4,4) with padded item width128 now emits tail (4,4),target8
with fields3/4 and payload10 instead of260. A positive even singleton resolves
to target-one false instead of retaining a large impossible target.

Raw partition orientation has a genuine factor-two phase for nonempty inputs
and factor one when empty. The registered normalized source is exact; recovery
of raw source counts from this reverse direction multiplies by the factor.
No extra dominated strict default, new primitive, literature-first encoding,
global grid optimum or solver-performance result is claimed. Forward proofs
are now part of the canonical source in RR025; production promotion remains open.

## RR025: shared forward partition proofs and counted composition

**Status:** 32 shared modules, 392 reviewed functional declarations and four
inductive type/constructor declarations are promoted into the canonical build
and explicit axiom audit. Current admission and source hashes follow the
[canonical verification receipt](formal/verification.json); historical research
receipts are retained provenance and add no extra canonical coverage. Production is now refined by the later RR027 policy. Mathematical/formalization novelty is **unestablished**.
[Canonical formulas, contracts and scope](PARTITION_FORWARD.md),
[zero-item research guide](research/partition_tags/ZERO_ITEMS.md),
[anchor scopes](research/partition_tags/ANCHOR_PLAN.md),
[balanced markers](research/partition_tags/BALANCED_MARKERS.md).

For indexed nonnegative Subset Sum, let S=sum(a), z=count(0),
R=max(T,max(0,S-T)), C=R+1 and H=C*(2^z-1). Paired positive tags C*2^j
give N=n+z, target T+H, total S+2H, maximum coefficient
max(M,0 if z=0 else C*2^(z-1)), and minimum actual unsigned fields.
Both ordinary inverse maps, exact counts, complete destination vectors and
polynomial encoded-size bounds are proved. Testing the all-false/all-true
source worlds proves R is the least symmetric residual bound; the tags and
actual fields/payload are minimal in the stated superincreasing/admissible-base
class. This does not exclude different blocks or arbitrary codecs.

The proved total portfolio resolves target>total to the minimum positive false
format and empty true source to the empty target. It uses known single anchors
when unbalanced and compares actual reference/parity-marker payload when
balanced. A shared candidate carries its witness bijection through cost
selection. The full forward payload is bounded by
(2n+2)*(4n+b_a+b_T+2). Raw orientation has an explicit one/two-phase witness
contract, with exact count recovery, including empty and zero-model inputs.
Machine runtime and unrestricted transformation optimality remain separate.

CountedSpan supplies reusable two-sided finite-tag bijections, decision
transport and composition at the actual intermediate instances. Its count law
is C_source*left_tags=C_target*right_tags; recovery multiplies by right_tags
and divides by the proved positive left_tags. Factors are backed by individual
witness maps, never inferred from aggregate ratios. This can express both
expansion and contraction without relabelling either as pure parsimony.

The zero-item library checks 838 source profiles (823 accepted,14 malformed
and one valid-format input beyond the replay cap), 3,258
typed maps, all 46,130 source and 443,200 target worlds, 8,496 ordinary inverse
pairs per direction and 12,742 raw recovery pairs each. All 27 corruptions
fail. There are 625 strict legacy-payload savings in the total portfolio and
81 positive savings even in the retained two-anchor tag comparison. The
positive-anchor replay separately checks 2,207 maps/82,452 target worlds; the
balanced replay checks 1,192 codecs/227,336 target worlds, plus 585 deliberately
ungated controls with 36 decision failures. Those controls are not reductions.

A proved finite coefficient-table refinement and direct mask enumeration keep
the same exhaustive checks practical. Instance records materialize the tables;
an unapplied function wrapper did not provide runtime caching. Replays are
serial, with measured peaks below 1.32 GB and hard caps at most 1.6 GB. Initial
timeout logs remain historical and grant no admission. No solver-competition
performance or whole-grid optimum follows.

## RR026: exact three-free-bit arithmetic blocks and isolated frontier

**Status:** the complete isolated positive-target encoded-field frontier,
both attaining ordinary codecs, counts and fields are kernel checked and now
part of the canonical proof source. Actual typed/native checks exhaust the
attaining targets. Current admission follows the main receipt. Priority is
**unestablished**; the argument uses an elementary small Sperner bound and
all-arity binomial counting.
[Canonical scope](PARTITION_FORWARD.md),
[constructions, proof and proposed generalization](research/partition_tags/FREE_THREE.md).

Three indexed free bits have a bijection with positive weights (1,1,1,1,2),
target3: select weight2 and one unit, or omit weight2 and select three units.
The output vector is (N,b_a,b_T,payload)=(5,2,2,12), improving the paired
reference (6,3,3,21). Eight unit weights with target1 give the incomparable
pure form (8,1,1,9). Complete small checks retain both useful scenarios.

For this isolated source, arbitrary positive integer weights and arbitrary
witness codecs, these two points are the complete pure/positive-uniform
frontier when factor one is allowed. Six increasing chains cover the
four-item Boolean cube, so a target sum has at most six models; N<5 cannot
represent 8*q. For 5<=N<=7, one-bit positive items have binomial counts not
divisible by eight, and target<=1 has fewer than eight models. This forces
both fields to at least two. For N>=8, the one-hot point attains minimum
positive fields. Every strict-factor target is therefore dominated by a pure
point under this cost vector. The decision-only minimum is empty true, with
payload1. This does not classify a compulsory strict-only frontier or general
NP-instance transformations.

The proved partition composition has N=7, item field3, payload21 and eight
normalized/sixteen raw witnesses, versus paired-reference N=8, field4,
payload32. Typed replay checks all 160 target worlds, both ordinary inverse
directions, the raw phase and ten corruption guards. A proposed triple/single
block compiler would use z=3b+r, N_positive=n+2b+r and shift
H=(R+1)*(4^b*2^r-1); its general layout, varying-defect separation, implementation
and Pareto scope are not yet admitted.


## RR027: direct positive Partition block and composition context

**Status:** explicit ordinary witness codecs, counts, fields, universal policy
and complete vector proofs are in canonical source and the standard verifier.
Current admission follows the main receipt. Priority and mathematical novelty
are **unestablished**. This records a new direct construction in the project,
not a literature-first or unrestricted optimality claim.
[Scope and implementation](PARTITION_FORWARD.md),
[bounded search](research/partition_tags/partition_gadgets.json).

Three free bits map directly to positive Partition weights
(1,1,2,2,2,3,3). The vector (N,b_a,payload)=(7,2,14) improves the composed
(7,3,21) point and the paired binary (8,4,32) point. Normalized count is eight;
raw count is sixteen and division by two recovers the source count. With the
first unit excluded, either the second unit plus all three twos is selected,
or the second unit plus both threes, or exactly one three and two of the three
twos. These give 1+1+2*3=8 models. Source codes 0..7 map to normalized masks
[30,44,52,56,76,84,88,98]. Every source inverse and all 128 target-code inverse
conditions are kernel checked; ordinary functions are connected through BitCodes.

This also illustrates an intermediate-frontier limitation. Dropping the first
fixed unit gives a six-item positive Subset Sum target (1,2,2,2,3,3), target7,
with vector (6,2,3,15). The previously proved five-item Subset Sum point
(5,2,2,12) dominates it in those coordinates. However, the six-item target is
unbalanced and needs just one positive anchor of weight1; the five-item target
is balanced and its retained parity composition scales coefficients. A local
frontier that forgets balance/anchor context can therefore discard a useful
fused downstream construction. This is a concrete context counterexample,
not a new general composition theorem.

The bounded deterministic search covers positive sorted vectors with 1..7
items and weights1..7: 3,431 profiles, 297,726 independently enumerated worlds,
with DP counts checked against raw/normalized full-world counts. There are 17
attaining sorted vectors for eight normalized models; the 14-bit point wins
within this finite search. Sorting preserves raw counts by coordinate relabeling;
nonempty normalization halves them. Larger weights, dimensions and unrestricted
Pareto/item/payload lower bounds have not been established by this experiment.

The registered general plan retains the proved single-anchor, binary-tag and
balanced policies and uses this direct special case. The frozen ternary reference
remains unregistered. Policy witness/count, raw division, complete closed source
vectors and polynomial payload are proved for all inputs; the direct case is
strictly smaller than its paired binary base. Native replay checks the actual
registered encoder/decoder on all 823 accepted source fixtures, including padded
and wide fields. The new point does not imply a whole k=50 optimum, performance
claim or complete solver-technique transfer.

## RR028: isolated Partition payload minima by count convention

**Status:** universal format bounds and attained witness maps are in the
canonical Lean source. Admission follows its current verification receipt.
Priority is **unestablished**. [Proof and Lean source](research/partition_tags/PAYLOAD_PROOF.md),
[certificate](research/partition_tags/payload_certificate.json).

For the fixed three-free-bit source, arbitrary positive indexed integer target
weights, arbitrary witness codecs, positive common unsigned field b and dense
payload N*b, the normalized pure minimum is14. The same minimum holds when all
positive uniform factors including one are allowed. The raw pure minimum is10,
attained by (1,1,1,1,2) with eight raw witnesses. Compulsory raw strict division
has minimum14, attained by the direct seven-item block with sixteen witnesses
and divisor2. These are isolated format optima, not whole-instance reductions.
Compulsory normalized strict division has minimum16, attained by
(1,1,2,2,3,3,3,3) with sixteen normalized models and a fixed source/tag
codebook; decision-only empty true has payload0 and no counting
contract. A complete N/b Pareto frontier is not claimed.

The small antichain bound forces N>=6 for eight normalized models. Below
payload14, this leaves only six weights in {1,2,3}, or 6..13 unit weights.
All 729 ordered six-item vectors, 2,187 ordered seven-item vectors and sixteen
unit profiles are independently counted by full worlds and generating
functions: 392,127 worlds. Their spectra
exclude the necessary count multiples. The same argument excludes smaller raw
strict targets, while a separate N>=5 bound and five unit profiles exclude raw
pure payload below10. Below normalized strict payload16, the seven-item
two-bit maximum15 and two additional unit profiles close the remaining cases.
Both ordinary attaining maps, the raw phase and normalized strict codebook are
checked, and eight corruptions reject. The numerical cutoff is derived from
the hypothesized smaller payload. The Lean proof groups 28 six-item and 36
seven-item profiles by permutation and checks the ordinary counting recurrence.
The registered 14-bit branch attains the lower bound even when the source
declares padded fields.

## RR029: per-clause radix and slack with downstream Partition savings

**Status:** Lean-checked witness maps, complete fixed-order size comparison
and independent replay. The mixed-radix encoder is available through the
research selector. Publication priority is unestablished.
[Derivation and replay](research/mixed_radix/README.md).

The candidate sets $q_j$ from the raw length of each clause, then assigns
radix $\max(2^{q_j}+1,k_j+2^{q_j})$ to its digit and radix three to variable
digits. The selected radix fits both the target and all possible selections in
this layout and is coordinatewise minimal under that requirement. Keeping
the same choices and unique slack yields ordinary exact witness maps.

The savings persist through the positive high-anchor Partition map when
the CNF has at least one variable and one clause. The anchor is
$\sum_j(2^{q_j}+1-k_j)P_j$, where $P_j$ is the clause place. Both the
deficits and the places are bounded by their uniform-base counterparts.
The candidate uses fewer Subset Sum items in 170 of 492 profiles and
reduces its dense payload in 487. All 486 tested instances meeting the
high-anchor conditions save Partition payload. For 483 complete Partition
profiles, replay checks 63,432 target worlds. Raw orientation strictly
doubles the count in all 424 satisfiable profiles and preserves zero
in the other 59. [Hashed evidence](research/mixed_radix/verification.json).

The Lean extension checks the carry-free minimum on the actual emitted
digit sums and proves dominance at all three numeric endpoints. Empty
clauses and empty variable domains retain the appropriate true and false
branches. A single suffix theorem transports the comparison through a fixed
exact CNF prefix. The atlas identifies 141 registered compositions and two
direct cells using this class. [Lean replay](results/sat-mixed-radix-lean.json) ·
[Suffix theorem](research/mixed_radix/SatMixedPrefix.lean).

## RR030: item and width Pareto frontiers for three-free-bit Partition

**Status:** written arbitrary-weight bounds with independent finite replay
and witnessed attainments. Lean integration is pending. Priority is
**unestablished**. [Proof and codecs](research/partition_tags/FIELD_FRONTIER.md).

The raw and normalized exact coordinate minima are respectively $(5,2,10)$
and $(7,2,14)$ for $(N,b,Nb)$. Raw strict division has the two incomparable
vectors $(7,2,14)$ and $(14,1,14)$, with factors two and 429. Normalized
strict division has $(8,2,16)$ and $(30,1,30)$ with factors two and
9,694,845. The one-bit points use Pascal rank/unrank on balanced subsets,
which preserves both the source witness and the division tag.

An arbitrary positive six-item instance has at most 14 raw models or
exactly 20. For seven items a pairwise-intersecting triple bound caps the
raw count at 30. Those exclusions give the minimum dimensions while finite
unit-weight counts give the width-one thresholds. The replay checks
5,148 sorted weight profiles, all 16,384 worlds at the raw width-one
attainment, and samples 2,080 inverse pairs at the normalized width-one
attainment. [Evidence](research/partition_tags/frontier_check.json).

## RR031: digit order and field-width minima in the mixed-radix layout

**Status:** written ordering and bit-width proofs with independent
permutation replay. Lean and production integration are pending.
Priority is **unestablished**.
[Proof and scope](research/mixed_radix/README.md#optimal-digit-order-and-common-field-widths).

Adjacent exchange sorts radix digits by decreasing \(d/(b-1)\)
to minimize a scalar target. In the clause-first SAT layout, the
maximum item and target always lie in a common interval
\([V,2V)\), where \(V\) is the last variable place, and the maximum
item is at most the target. The common item and target bit widths
therefore have a simultaneous minimum across permutations.
The Partition anchor is below \(V\) when every clause is nonempty,
so the same item-width minimum carries over to both count conventions.
A strict control shows that minimizing the scalar target alone can
miss a one-bit item saving. With an unused variable, assigning it the
last digit gives a constructive simultaneous minimum.

## RR032: square-root helpers for retained OR in width-three CNF

**Status:** standalone Lean proofs of the arbitrary-arity width-three
lower bounds and the isolated grid's three pointwise counting contracts.
The checker compares the signed rows and witness choices against Python.
Whole-CNF integration and literature priority are open.
[Proof, exact formulas and replay](research/retained_or/README.md).

For \(k\) retained indexed ports, a minimal zero-core must cover
every singleton input. Each contributing helper residual has length
one or two, and logically duplicate residuals are redundant. Counting
their available slots gives \(k\le2H^2+2H\) for \(H\) helpers.
A row/column selector with functional prefix bits attains
\(\Theta(\sqrt{k})\) helpers and \(O(k)\) clauses for decision and
exact counting. A separate factor-two reference attains the same
growth. The exact selector chooses the first true port, while the
decision selector has one completion for each true port.

The same core yields the exact decision clause and occurrence
minima \(k-2\) and \(3k-6\) for \(k\ge4\). At those minima the
forward chain's \(k-3\) helpers are forced. The selector has fewer
helpers in some scenarios by increasing clauses and occurrences.
The exact 64-port target uses \((28,228,588)\) in helpers, clauses
and occurrences, versus \((61,184,430)\) for the exact prefix chain.
Replay exhausts 419,328 complete target worlds through arity eight
and checks 39 wider profiles. Independent private blocks extend the
construction to signed CNFs, with 265 host profiles and 139,400
complete transformed worlds. The factor-two reference is dominated
by its exact counterpart in size.

The closest checked precedents are Chen's two-product grid for
at-most-one and Pottonen's first-true rule for a parsimonious chain.
The scope under review is the retained OR helper bound and the
linear-clause exact grid using axis prefixes. [Source records P120–P122](PAPERS.md).

## RR033: retained OR at any fixed target width

**Status:** written extension of RR032 with a reusable isolated constructor.
Replay checks 598,016 target worlds at wider width bounds. The all-width
Lean proof remains open. [Proof and formulas](research/retained_or/README.md#fixed-target-width-w).

For fixed target width \(w\ge3\), residual signatures give an
\(\Omega(k^{1/(w-1)})\) helper bound. Selecting the first active cell
on \(w-1\) axes attains the matching growth with linear clause count
for exact counting. The existential grid gives the decision case.
Adding one free bit to the exact grid supplies the strict reference.
The width-\(w\) chain separately attains the exact decision clause
minimum \(\lceil(k-2)/(w-2)\rceil\) and occurrence minimum
\(k+2(\lceil(k-2)/(w-2)\rceil-1)\) for \(k>w\).

## RR034: endpoint-sensitive exact root attachment

**Status:** Lean proofs of the full selector's ordinary witness map,
exact sizes and detected-endpoint minima in the retained one-root class.
Exhaustive small-graph replay uses standard endpoint conditions.
Literature priority remains open. [Proof and exact formulas](research/hamiltonian_path_attachment.md#detected-endpoints).

An input-dependent root mask preserves all Hamiltonian paths
while exploiting forced starts and ends for directed graphs and
the two-leaf condition for undirected graphs. Both endpoint
conditions transfer directly from path search to reduction size.
The map weakly improves every size coordinate of the universal
root and attains the minimum root degree on positive cases with
both endpoints forced. Replay covers 5,266 graphs. The output
is strictly smaller on 1,664 positive directed sources and 135
positive undirected sources.

**Fixed-graph exact frontier.** Lean proves that an exact one-root mask must
include each vertex that occurs in its corresponding endpoint position in
some source witness. The separate supports minimize the directed arc count.
Their union minimizes the undirected edge count. A complete source witness
enumeration attains both bounds. The fixture check found 33 positive sources
where this exact minimum is smaller than the registered degree-based mask.
Computing the minimum for all eligible instances would decide Hamiltonian
Path by comparing it with the unchanged source edge or arc count.
[Proof and validation scope](research/native_hamiltonian_paths/README.md#size-comparisons).

## RR035. First-true OR stars minimize labels and tuples

**Status.** Canonical Lean proof for binary tables on \(k\) distinct
Boolean ports and one hidden variable. Literature priority remains
open. [Proof, implementation and replay](research/finite_tables/README.md#one-hidden-variable-or-tables).

Distinct one-true inputs cannot share a hidden label, since the product
of its coordinate supports would accept the all-false input. This gives
the label minima \(k\) for decision or exact parsimony and \(kq\) for
positive uniform factor \(q\). Each unordered pair of ports forces
another \(q\) allowed tuples beyond the singleton baseline of
\(qk^2\), regardless of hidden-domain size. A label that accepts no
singleton can cover at most one two-true input. A label with an anchor
pays for each pair through a distinct true entry at the other port.
The first-true layout attains both bounds with a witness bijection and
an independent mixed-radix division tag. The exact prototype composes
private clause stars while preserving free variables, signs and
tautology semantics.
[Strengthened theorem](research/finite_tables/BOX_FRONTIERS.md).

## RR036. Four-port product-cover census

The complete finite search compares decision covers, exact partitions
and every potentially improving strict uniform factor over one binary
star on four named Boolean ports. Of 65,536 relations, 1,796 have a
strictly smaller decision layout. None has a strict uniform factor that
reduces the number of labels or the number of allowed tuples below the
exact minima within this class. The ternary exact constructor also
shrinks the registered hidden-domain sizes on 221 of 264 replay
profiles. Product covers and disjoint sum-of-products are established.
Literature priority for the specific census remains open.
[Search, certificate bounds and replay](research/finite_tables/BOX_FRONTIERS.md).

## RR037. Minimum shared anchor path for ordered graph-map attachments

The exact CSP-to-graph-map reductions assign each typed block a distinct
start and finish pair on one rigid directed path. Separating variable
starts from table starts gives a closed-form minimum path order
`3 + τ(n + T(τ(c)))`, where `T` is the triangular number and `τ`
its ceiling inverse. The result minimizes both vertex and edge counts
within this attachment class. Lean checks the concrete layout minimum,
the emitted adjacency, both ordinary witness maps and the closed arc
and vertex counts. The source-hashed replay checks 1,977 adapter
instances and complete model sets across 587 source profiles. Six
registered exact adapters and their composed routes use the layout.
Literature priority remains open.
[Construction, bounds and prior work](research/graph_mapping_attachments.md).

## RR038. Local signed-clause frontier for one-hot graph pairs

With two fixed one-hot blocks, every clause forbids a rectangle of label
pairs. The rectangle cover recurrence gives the exact local frontier
for clause count, literal count and maximum width. For a single directed
edge mapping into a directed four-cycle, four binary implications attain
the local optimum and cut the complete formula from 26 to 18 clauses
and 56 to 40 literals. Both formulas have the same four ordinary
witnesses. Lean proves the local clause, occurrence and width minima
for all permutations on four labels. The general rectangle-cover
recurrence has a finite replay and a written completeness argument.
Publication priority remains open. [Scope and replay](research/graph_map_rectangles/README.md).

## RR039. Minimum local clause graphs for Independent Set

A first-true clause vertex pins its own literal true and all earlier
literals false. Keeping the source variable pairs gives a direct
parsimonious reduction using three vertices and nine edges per ternary
clause, compared with seven vertices and 42 edges in the registered
complete-tuple layout. Decision only needs six clause edges. For a
width-\(d\) clause with uniform local fiber size \(c\), the singleton
and two-true words force at least \(cd\) clause vertices and
\(c(d+\binom d2)\) edges to variable vertices. Including the clause
clique gives the exact scoped edge minimum. Cloned first-true rows
attain both minima for every positive \(c\), but use more space than
the exact construction when \(c>1\).

The focused Lean audit proves the decision and uniform minima, including
exact parsimony at factor one, for retained variable pairs and separate
clause cliques. The smaller compiler has bounded Python replay. The same
audit verifies the registered full-tuple S01 layout. Canonical admission
and publication priority remain open.
[Construction, bounds, exact field sizes and replay](research/local_clause_graphs/README.md).

## RR040. Minimum edge-incidence packing on triangle-free graphs

Lean proves that exact pair conflicts on fixed witness rows require one
element and two incidences per graph edge when each element can occur in
at most two rows. Triangle-free graphs impose that frequency condition
through pair conflicts alone. The registered edge-incidence construction
attains both minima. A triangle permits one shared element and three
incidences, saving two elements and three incidences compared with the
registered construction. The proof checks this project's scoped counts
and has no claim of publication priority.
[Scope and witness replay](SET_MATCHING.md#lean-proofs-and-a-scoped-incidence-minimum).

## RR041. Smaller exact reductions into and out of Exact Cover

With fixed variable and satisfying-tuple blocks, one Exact Cover element
per occurrence enforces Boolean agreement and preserves the ordinary
witness bijection. A ternary clause uses four elements and 19 incidences
including its block marker, down from seven elements and 34 incidences.
The private-column lower bound forces at least one column and
\(1+\min(f_0,f_1)\) incidences per occurrence, where \(f_b\) counts tuple
rows with occurrence bit \(b\). The smaller construction attains both.

The Exact Cover to binary ILP prototype needs one inequality for a
singleton incidence column and two for a column of frequency at least
two. A missing element gives the canonical false ILP. In the class of
separate per-element inequality groups with fixed row variables, the
live construction attains the row, nonzero and signed-width minima
simultaneously. Lean proves both registered witness maps, the single-column
agreement construction and the local minimum for frequency at least two.
The smaller ILP prototype has a Lean witness bijection, full live size
equations and coordinatewise dominance over the registered layout. The
complete bounded replay found a strict saving on 3,503 of 5,058 matrices.
Publication priority remains open.
[Constructions, exact size formulas, lower bounds and replay](research/exact_cover_columns/README.md).

## RR042. Small exactly-one optima and a rectangular Exact Cover encoder

For frequencies three through six, the retained-input width-three census
proves the minimum helper budgets `0,1,2,3`. At each of those budgets
every projected encoding is exact. The registered encoder simultaneously
attains the local clause and occurrence minima there. Factor two requires
one additional helper. At frequency four it attains the same eight clauses
and 18 occurrences at its two-helper minimum.

For wider columns a rectangular selector preserves the ordinary witness
bijection. At frequency 64 it cuts helpers from 61 to 26, clauses from
248 to 240 and occurrences from 558 to 556. The frontier covers the
sequential block and the rectangle shapes with terminal-three axis
encoders. A rectangle improves all three counts at every frequency of 75
or more. Below 75 the rectangle shape census finds simultaneous strict
improvement at 64, 69, 70, 71 and 72. The helper growth matches the existing
asymptotic zero/singleton bound. Lean verifies the local rectangle witness
bijection, its size formulas and the all-frequency threshold. The
bounded census and focused cross-language replay are available. The
whole-cover rectangle allocator and publication priority remain open.
[Proof scope, formulas, sources and replay](research/exact_cover_columns/README.md#exact-cover-to-cnf).

The registered sparse preflight for X03 and all six X02 modes checks the number of
distinct listed elements before allocating any universe-sized data.
Missing elements give constant false targets even with a 512-bit universe
bound. The live branch has a universe bounded by the incidence count. This
closes the input-size issue under binary universe
encoding. Lean proves the live universe bound, the generic exact preflight
and the constant false CNF size minimum. [Sparse input check](research/exact_cover_columns/README.md#sparse-input-with-a-binary-universe-bound), [focused promotion audit](results/exact-cover-sparse-focused.json).

## RR043. A useful strict division and complete size frontiers at count 21

Laminar Exact Cover incidence supports reduce to independent minimal
choices, forced rows and free bits. Their ordinary witnesses have a
polynomial rank codec. This supplies an input family for optimal finite
rank encodings.

At source count 21, the binary ILP exact dense-payload minimum is 12 bits.
The one-row exact minimum is 16 bits. A one-row target uses only seven
bits with 63 solutions, and the codec divides by three. Its payload is
optimal over strict positive integer divisors. The same case has two
exact CNF size points and one useful division point. The complete exact
CNF and ILP frontiers use capacity, free-coordinate divisibility,
clause rejection subcubes and a finite signed-row count spectrum. The
Python replay checks all constructions and both witness directions.
Lean proves all three dense ILP payload minima and the complete count-21
ILP coordinate frontier. It proves pairwise incomparability of the five
exact points and dominance for every strict target by the factor-three
point or an exact point with smaller payload. The comparison checks the
six target matrices and 105 ordinary target words, including all 63
tagged words. [ILP audit](results/exact-cover-laminar-frontier-lean.json).

Lean also proves the full CNF frontier for exact and division-recovery counts at 21. The binary occurrence bound reduces the unit-free case to a six-position census, with an injection from the original satisfying assignments. The comparison checks the three raw signed targets, all 160 Boolean words and all 105 ordinary witness ranks and tags. Publication priority remains open. [CNF audit](results/exact-cover-laminar-cnf-frontier-lean.json).
[Bounds, formulas, constructors and replay](LAMINAR_RANK.md).

The source-side Lean proof now computes its own laminar analysis and ranks ordinary sparse Exact Cover witnesses. The verified preflight restores the original sparse universe convention. The minimum-support scan, slot factorization and mixed-radix laws give the count product and both inverses. The executable comparison covers 5,061 source profiles, including the large omitted-universe and free-bit cases. [Source audit](results/exact-cover-laminar-source-lean.json).

The single-interval CNF proof extends the checked count codec to arbitrary counts. Lean verifies the emitted clause lengths, the exact variable minimum and the strict variable minimum attained by factor two. The laminar source composition carries ordinary witnesses through both inverse maps and composes supplied tags. The variable argument is the usual Boolean capacity bound. A reusable Lean comparison shows that incomparable negative supports force distinct competitor clauses containing every required negative literal. Applied to the interval clauses, it gives simultaneous clause, occurrence and width minima under pointwise agreement on the rank bits. The product compiler inherits those minima for a fixed digit layout because supports from different nonempty fields are incomparable. [Interval proof and audit](LAMINAR_RANK.md#lean-verification-of-the-single-interval-cnf-compiler) · [Product proof and audit](LAMINAR_RANK.md#lean-verification-of-the-product-cnf-compiler)

The laminar CNF selector composes the existing Pareto proof with the interval, digit and count-21 constructors. A bounded rolling-residue proof certifies the first admitted exponent and the strict multiplicity. Each selected target carries its ordinary source witness codec. [Selector proof and audit](LAMINAR_RANK.md#lean-verification-of-cnf-portfolio-selection)

The signed binary ILP interval proof covers arbitrary positive counts and the zero case. Its exact-core lower bound uses the count of the active columns and the odd divisor. The complete dense vector is minimal when the emitted coefficient field uses one bit. [Signed interval proof and audit](LAMINAR_RANK.md#lean-verification-of-signed-binary-ilp-intervals)

The verified product compiler extends the same construction to ordered radices, with a least-significant-first codec and an exact dense size vector. The typed selector retains the implemented exact Pareto frontier and certifies integer recovery for a useful strict candidate. For count 21, the replay checks the previously proved five-vector exact frontier and the 7-bit target with 63 models and divisor 3. [ILP product and selector](LAMINAR_RANK.md#lean-verification-of-binary-ilp-products-and-portfolio-selection)

## RR044. Constant-size exact bundles for tight graph deletion

The former registered 3-CNF deletion maps used `K+1` copies per base edge for
feedback vertex set, odd-cycle transversal and directed feedback arc set.
Repairing an uncovered edge costs at most one vertex in the base cover.
Charging two distinct deletions per uncovered edge therefore forces a
tight target witness to use only its core slots. Two copies suffice for
positive `K`. Directed arc deletion uses a direct arc and a length-two
path per direction, giving `2N+2M` vertices and `N+6M` arcs. One copy is
enough for decision, with explicit counts three versus five or seven
excluding uniform division in the one-copy implementations. The bounded
replay verifies exact witness inventories and graph-size improvements.
Literature priority and integration with the registered 3-CNF routes remain open.
[Proof scope, formulas and tests](GRAPH_DELETION.md#smaller-bundles-under-a-tight-cover-bound).

The native solver and reverse CNF compiler now recognize the checked
two-copy layouts, including the short directed connectors. A further exact
prototype uses one copy on every edge except isolated unused-variable
pairs. The equality case of the clique budget forces this restriction.
With `A` unused variables, the exact directed FAS output has `2N+2A`
vertices and `N+2M+4A` arcs. [Local-tuple proof](GRAPH_DELETION.md#one-copy-sat-layout).

The graph-only native and reverse CNF recognizers now check the thinner
layout. The directed FAS prototype also supports a smaller uniform
division map with `2N` vertices and `N+2M` arcs. Every unused variable
contributes a two-way tag by replacing its designated deletion with
the corresponding connector cut. The divisor is exactly `2^A`.
[Count recovery and replay](GRAPH_DELETION.md#division-for-directed-feedback-arc-set).

Lean checks the shared repair, disjoint-payment lower bound, slack-free
core conclusion, clique-budget equality case and four-way cut codec in
28 declarations. The production recognizer refinement remains a separate
obligation. [Budget audit](results/graph-deletion-tight-budget-lean.json).

The undirected refinement now checks the emitted adjacency and size
formulas, forest and bipartite semantics, exact witness laws and two
template counterexamples in 54 Lean declarations. The Python comparison
checks nine labeled layouts and all 193 core-word extensions.
[Fan audit](results/graph-deletion-fan-lean.json).

The directed refinement formalizes path charges and topological ranks,
with emitted sizes `2N+2D` and `N+2M+4D` for the direct-plus-detour
port class. Lean proves one-copy decision and the tight two-copy witness
inverses. A separate theorem classifies all four ordinary one-cut masks
of an isolated one-copy pair and proves its factor-two codec. The audit
checks 78 declarations and compares 193 core extensions and four tag
words against Python.
[Port and tag audit](results/graph-deletion-ports-lean.json).

Lean now checks the thinner mixed-copy construction for a certified
clique partition and derives its exact size formulas. The proof charges
the sum of the individual widths of uncovered edges. Any two such edges
sharing an endpoint would allow a repair below the clique bound.
This excludes cross-block edges and protected internal edges at equality.
The same checker and witness argument work for forests, bipartite graphs,
and directed acyclic graphs. The replay matches 18 complete target
inventories, with the one-copy isolated control yielding three, three,
and four witnesses against two exact witnesses each.
[Clique audit](results/graph-deletion-cliques-lean.json).

The end-to-end Lean proof derives the clique certificate directly from
normalized SAT clauses. It identifies a protecting block for each
one-copy internal edge and proves a bijection between isolated base edges
and unused declared variables. Thus the mixed-copy formulas use exactly
`A` doubled edges. The same SAT witness codec composes with the three
graph adapters and includes the empty-clause case. The replay checks
33 labeled targets and 66 round trips, with 27 complete target witness
sets. The mixed constructions now back the registered GD02 reductions.
The same audit proves exact witness composition for 51 registered routes
whose other stages already have typed proofs. The graph-only parser
proof and the remaining typed route chains remain open.
[SAT source audit](results/graph-deletion-sat-source-lean.json).

The new size theorem bounds both vertex and edge coordinates against the
former uniform reference on every live source. The registered reductions
strictly shrink 1,552 of the 3,124 incoming test profiles. Lean separately
proves the correctness and coordinatewise minima of the decision
alternatives within the fixed-base positive-bundle classes. Publication
priority and broader transformation-class minima remain open.
[Production verification](results/graph-deletion-production-audit.log) · [Replay](results/graph-deletion-tight-cover.log).

The one-copy directed construction now has a whole-graph Lean witness
bijection. At the tight bound, connector cuts occur only on uncovered
marked pairs. The reversible cut exchange preserves the budget and
factors the full target mask into a SAT assignment and one bit per unused
normalized variable. The resulting exact divisor is `2^A` and the
empty-clause branch has divisor one. Lean proves the `2A` vertex and
`4A` arc savings. The replay compares eight complete target inventories
and 104 tagged round trips with the research codec. The size optimum is
scoped to the fixed-base positive-connector class. [Witness and count proof](research/graph_deletion/DeletionSatDivision.lean) · [Audit](results/graph-deletion-division-lean.json).

The shared witness product also permits arbitrary positive symmetric
connector widths on the same base graph. Each thin unused-variable
pair still contributes exactly one tag, and every detour is retained in
every feasible target word. This proves an exact-count size lower bound
for satisfiable inputs. Any candidate with a thin unused-variable pair
has at least twice as many witnesses as the source. The registered
construction attains both coordinate minima by doubling just those
pairs. The mixed comparison checks eight complete candidate inventories,
eight exact reference inventories and 46 tagged round trips. [Shared proof](research/graph_deletion/DeletionPortLayout.lean) · [SAT specialization](research/graph_deletion/DeletionSatPortOptimum.lean).

There is a corresponding exact size minimum for both undirected fan
constructions. On a satisfiable input, a thin unused-variable triangle
admits a satellite cut outside the ordinary cover image. Lean verifies
the budget-preserving cut exchange, the fiber obstruction and the
simultaneous vertex and edge lower bounds over all positive widths on
the fixed base. It also proves that every thin unused-variable triangle
has exactly one cut among its three slots in every feasible mask. The
mixed census checks 16 complete targets and 16 exact references, with
40 extra-witness checks. [Exact minimum](research/graph_deletion/DeletionSatFanOptimum.lean) · [Complete local cut classification](research/graph_deletion/DeletionFanInventory.lean).

The whole-instance three-state factorization now has a Lean witness
bijection. With `B` thin pairs, the target mask and `B` binary digits
carry the same information as a SAT assignment and `B` ternary digits.
Local replacement preserves the cut inventory and leaves the rest of
the mask intact. Both count recovery by `T × 2^B / 3^B` and the
nonexistence of an integer fiber divisor on positive thin instances are
proved. The replay checks all 156 tagged pairs over 16 complete mixed
inventories. [Proof](research/graph_deletion/DeletionSatFanCounts.lean) · [Replay](results/graph-deletion-fan-counts-lean.json).

## RR045. Least widths admitted by the protected-cover guard

For a fixed nonempty labeled base and its first-fit partition, Lean proves a componentwise least bundle width vector. Above the clique floor every width is at least the budget plus one. At a positive tie, precisely the internal edges without a protecting block need a second copy. At smaller budgets and at zero, one copy suffices. An arbitrary vector passes the guard exactly when it dominates this vector, and the least vector passes. These are simultaneous emitted vertex and edge minima among fan layouts in this guard class. [Proof and scope](GRAPH_DELETION.md#protected-cover-guard-and-least-fan-widths)

The four-vertex path at budget two gives `(2,1,2)` copies and a `(9,13)` vertex and edge vector. The uniform two-copy comparison gives `(10,15)`. Both graph layouts have the same three tight core covers as their complete deletion inventories in forest and odd-cycle deletion. The audit checks 24,917 graph-and-budget cases and eight attained least vectors. [Lean and Python audit](results/graph-deletion-bitmap-cover-guard-lean.json)

## RR046. Simultaneous size minima for guarded directed ports

The least protected-cover widths require at least `t_i` connectors in each direction of edge `i`. A direct arc and `t_i−1` private detours attain both coordinate minima in that direction. Summing the directional bounds gives order `2n+2D` and arc count `n+2m+4D`, where `D = Σ_i(t_i−1)`. Lean proves the minima for a fixed labeled base, first-fit partition and budget, including asymmetric ports and detour-only choices. Certified relabelings preserve the bounds. [Formal proof](research/graph_deletion/DeletionGuardedPortMinimum.lean)

Every admitted layout at the clique floor has an exact bijection with minimum-size core covers. The general-budget codec retains optional cuts. On the path at budget two, the attained layout saves two vertices and four arcs relative to uniform width two, and each layout has three raw witnesses. Publication priority and minima over other gadget classes remain open. [Replay](results/graph-deletion-guarded-port-minimum-lean.json)

The attainment proof now supplies the raw arc tape itself. The rank maps assign distinct labels to each vertex and arc, and the endpoint certificate is derived from the emitted tape. On a simple base with each edge in increasing order, Lean proves that the directed graph has no parallel arcs or loops. The emitted minimizer inherits the exact tight-budget witness codec. [Constructor and proof](research/graph_deletion/DeletionPortEmission.lean) · [Cross-language replay](results/graph-deletion-port-emission-lean.json)

## RR047. Two-exception row transport and inherited product-refinement costs

For rows that are constant outside at most two positions, the exact transitive row terminal reduces to polynomially many string-isomorphism calls on at most the row width. Transitivity makes the ordered-pair type carrier have at most $b-1$ positions. The abelian label action splits into two point transporter computations on at most $b$ positions, and the even-row constraint is a final index-two check when types are distinct. The quotient can be nonsolvable. The result covers the two-point binary linear-code row family without its solvable-subgroup transversal. [Row proof](research/gi_row_phase.md#the-row-terminal-with-at-most-two-exceptions-per-row)

For product refinement, the small-order cutoff forces a polynomial outer index at each surviving split. The cumulative product-only phase bound has exponent $O(1+\log^*\log n)$, and an abstract refinement hierarchy matches this charge up to constants. Bounded arity gives a polynomial bound. Reachability of the hierarchy from graph input, arbitrary row support and the combined phase budget remain open. Publication priority for the new arguments has not been established. [Phase proof](research/gi_row_phase.md#account-for-inherited-product-refinements) · [Finite replay](research/check_gi_row_phase.py)

## RR048. Row type stabilizers and affine quotient transport

A single occupied type whose residual stabilizer has a polynomial-index solvable radical gives a polynomial terminal for arbitrary row strings after the degree-$b$ table calls. Matching that type restricts the common residual action before the solvable transport, sum label and orientation tests. A hyperplane family shows that the condition can fail even with a trivial completed type stabilizer. [Row proof](research/gi_row_affine.md#start-the-row-terminal-with-one-occupied-type)

On $B=2^d$ affine positions, complete Fourier classes can provide a spanning set of $O(\log B)$ frequencies. Coloring all subsets of that set with signed Fourier vectors and dependency flags reduces exact transport to simply exponential hypergraph isomorphism on $O(\log B)$ vertices. The same proof handles polynomial-index affine subgroups. The replay checks 6,048 row quotient decisions and 322 complete affine map sets. [Affine proof and replay](research/gi_row_affine.md)

One polynomial phase weight covers mixtures of product splits with coordinate group order at most exponential in the arity, polynomial-order primitive quotients, and the affine branch with independent blocks. The product case includes solvable coordinate groups of unbounded arity. Unrestricted primitive quotient steps, inherited certificate and cap costs, and the general row terminal remain open. Publication priority of these combinations is unverified. [Mixed phase bound](research/gi_row_phase.md#a-polynomial-bound-for-mixed-quotient-phases-with-small-coordinate-groups)

## RR049. Minimum uniform arc mask for fixed-endpoint Hamiltonian paths

The fresh-return reduction from fixed-endpoint directed Hamiltonian path to directed Hamiltonian cycle now discards the direct start-to-finish arc on inputs of order greater than two. The same canonical witness bijection works for both masks. The tighter mask saves exactly one arc whenever that arc is present and the endpoints are distinct. A spanning-chain probe forces every remaining usable arc in any uniform mask with the same labels and fresh-vertex attachments. This proves an attained arc minimum for decision and exact counting in that class. It also bounds any positive-factor count recovery in the same class. Publication priority remains open. [Proof and scope](research/fixed_path_cycle/README.md) · [Lean and Python replay](results/fixed-hamiltonian-path-cycle-lean.json)

## RR050. Signed size frontier for independent binary product linearization

The two Fortet inequalities attain two rows and six nonzeros with three signed coefficient bits. The three-row form attains three rows and seven nonzeros with two coefficient bits. Both use two RHS bits. Lean derives the complete frontier from three rejected words. Rejecting $(1,1,0)$ requires a row with a negative output coefficient and both input coefficients positive. Rejecting $(0,1,1)$ and $(1,0,1)$ takes either two more rows, each with at least two nonzeros, or one shared row with all three coefficients present and an output coefficient of at least two.

The lower bounds compose with a fixed objective row and common signed fields. One of the two attained encodings dominates every system of independent exact product blocks, including mixed or redundant row layouts. Both encodings have a factor-one witness map and closed formulas. The formulations have prior art. The scoped, machine-checked joint lower bound and the dense payload crossover are the contributions recorded here. Publication priority for those results remains open. [Prior art](https://link.springer.com/article/10.1007/s10288-020-00460-z) · [Scope and formulas](CONSTRAINT_FAMILY.md#qubo-to-binary-ilp) · [Lean and Python audit](results/quadratic-routes-lean.json)

## RR051. Independent signed edge-flag minima for Max-Cut

For a fixed triple of Boolean side and edge-flag labels, the four exact exclusions and the two one-sided decision exclusions each force separate rows with three nonzeros. Exact parsimony gives four rows and twelve nonzeros per block. A sound decision block has two rows and six nonzeros at its minimum. Both bounds also require a two-bit signed coefficient field and a three-bit RHS field. With the anchor and threshold rows fixed, the bounds compose over all edge blocks and are attained by the two constructions.

The two-row decision model is established. The scoped Lean minima and exact-size and count comparison are recorded here with publication priority open. For a graph with one edge and threshold zero, the exact encoding counts two and the decision encoding counts three, ruling out integer count recovery for that reference on this instance. [Prior art](https://www.gams.com/latest/gamslib_ml/libhtml/gamslib_maxcut.html) · [Scope and formulas](K25.md#sat-to-unweighted-maxcut-and-maxcut-to-ilp) · [Lean and Python audit](results/cut-routes-lean.json)

If all qualifying cuts have the same size, the one-sided layout has a uniform binomial fiber count. For an odd clique of order $2r+1$ and threshold $r(r+1)-1$, the only qualifying cuts have size $r(r+1)$. Lean proves the graph guard for normalized, distinct edges, the score gap, and a uniform witness bijection based on the ordered crossing edges. With arbitrary isolated vertices, each flag word omits either no crossing edge or exactly one. The two-row layout has divisor $r(r+1)+1$ and saves $2e$ rows and $6e$ nonzeros. It attains the size minima for strict count recovery in the independent one-sided edge-block class. The Python research adapter and Lean agree on 463 guard profiles and 3,792 tagged witness pairs. [Fiber formula](K25.md#sat-to-unweighted-maxcut-and-maxcut-to-ilp) · [Lean tagged proof](research/cuts/CutDivision.lean) · [Cross-language audit](results/cut-odd-clique-lean.json)

The uniform prefix now composes with the 22 exact suffixes used by the registered Max-Cut-to-ILP routes. Lean proves that each composition retains the same divisor. In the 44 finite profiles the conditional routes use fewer destination witness bits in 38 and the same number in six. These comparisons measure the tested targets and leave general destination-size dominance open. [Conditional routes and replay](results/cut-guarded-routes-lean.json)

## RR052. Fixed-tape MaxSAT metadata minima and multiplicity cutoff

Lean verifies the registered SAT and 3SAT adapters to MaxSAT and weighted partial MaxSAT. In the fixed-tape class, the all-hard weighted construction attains the $2m+1$-bit metadata minimum. For unweighted MaxSAT, a word missing exactly one raw clause forces the registered cutoff's width. More generally, the minimum raw row multiplicity $\delta$ gives an exact cutoff $m-\delta+1$ on a nonempty tape and attains the width minimum when that violation count occurs. This cutoff is computed from the clause tape and preserves the assignment codec. The replay finds a signed-field saving in 77 of 1,042 small profiles. Publication priority for the scoped results is open. [Scope and formulas](K25.md#sat-and-3sat-to-maxsat) · [Lean and Python audit](results/maxsat-routes-lean.json)

## RR053. Minimum uniform incidence penalty for indexed Exact Cover to Steiner Tree

The fixed root/row/element graph, row-size root costs and budget rule $u(c+1)$ admit a raw witness bijection for uniform incidence cost $c=u$. Any tree reaching an element buys a positive-cost root edge. That unit lower bound rules out every extra incidence at cost $u$. For each smaller penalty the singleton-plus-universe instance admits an additional tree with only the singleton root edge and all incidence edges. Combined with the canonical injection, this gives a strict count gap for every smaller uniform penalty on some input. The compact adapter minimizes both unsigned fields in this class and lowers the numeric payload on 166 of 177 exhaustive small profiles. Publication priority for the penalty bound remains open. [Scope and formulas](K25.md#exact-cover-to-weighted-steiner-tree) · [Lean and Python audit](results/steiner-routes-lean.json)

For one element, the zero-penalty graph attains both one-bit field minima with budget one. The uniform divisor is $2^{\max(0,d-1)}$, where $d$ counts singleton rows with their original indices. The optional incidences admit a direct binary tag codec. Lean proves both inverse maps and the positive divisor. Replay checks 1,593 tagged witnesses across 63 profiles, including 42 with strict count growth and six zero-count profiles. The variant saves one bit relative to the compact universal exact format. [Tagged Lean and Python audit](results/steiner-division-lean.json)

## RR054. Minimum positive tables for an independent coloring edge

Fix the two endpoint palettes. Among all conjunctive positive-table encodings preserving the local disequality predicate on the original labels, an overlapping color forces a rejecting table. With two varying palettes both unary projections are full, so that table must be binary. With one fixed label it needs only the varying column. Equal singleton palettes attain the bound with a single empty nullary table. Disjoint palettes need no table. Lean proves a common lower bound for table count, scope entries, tuples, tuple entries and explicit payload. The same compact construction attains every bound, preserves raw labeled counts and saves table payload on 3,439 of 4,782 exhaustive small profiles. Publication priority for the scoped theorem is open. [Proof scope and formulas](COLOR_TABLES.md) · [Lean and Python audit](results/color-table-routes-lean.json)

## RR055. Simultaneous fixed-label CNF bounds for exact-one and NAE

On three independent retained labels without auxiliary variables, exact-one requires four clauses and nine literal occurrences, while NAE requires two clauses and six. Both require width three. Critical excluded assignments charge distinct clauses, and their accepted one-bit neighbors force individual literal occurrences. These constructions are standard. The repository records the scoped simultaneous Lean bounds and verification of 136 compositions, including both signed-triple contradiction guards. The majority-closure argument also proves the width minimum for arbitrary existential auxiliaries with the same projected relation and for every positive uniform count factor. A compact research adapter handles aliased literal ports and reduces occurrences on 718 of 958 small profiles. Publication priority for the audited bounds remains open. [Proof scope and formulas](TRIPLE_CNF.md) · [Route audit](results/triple-routes-lean.json) · [Width audit](results/triple-width-lean.json)

## RR056. Short terminal NAE compiler and isolated ternary minima

A width-at-least-two SAT clause can use its last literal directly in the terminal NAE triple. Lean verifies the resulting savings of one fresh variable and three triples per such clause on the live branch, together with the normalized bijection and the raw phase tag. The four-triple ternary construction has published precedent in Lemma 3 of Liśkiewicz, Ogihara and Toda (P130). For an isolated ternary clause with retained labels and an explicit reference, this block attains four triples and twelve occurrences for exact anchored counting and raw factor-two counting. The exact lower bound follows from eliminating forced helpers, a volume bound and the remaining three-row case. The finite support replay also excludes every positive uniform multiplicity below four triples, with arbitrary finite helpers. Lean checks the exact lower bound with one helper and the two-triple decision lower bound with arbitrary finite helpers. The standard decision gadget has nonuniform witness fibers. Publication priority for the exact and uniform-fiber lower bounds remains open. [Proof and formulas](SAT_NAE.md) · [Witness audit](results/nae-reverse-routes-lean.json) · [Uniform-factor replay](results/nae-terminal-uniform.json)

## RR057. All-width decision optimum and counting gap for isolated OR in NAE

For $k\ge 2$ distinct retained inputs and a pinned reference, the NAE split chain attains the decision minima of $k-1$ triples and $3(k-1)$ occurrences. At that triple count, exactly $k-2$ private helpers occur and each appears twice. A minimal unsatisfiable core under the all-false input costs at least two helper incidences per row beyond the first. For $k\ge 3$ the tight incidence budget forces a row containing one helper and two original inputs that each occur only there. The two forced-helper fibers add when the inputs disagree in literal value. Lean verifies the arbitrary-width bounds, the chain and the exclusion of every positive uniform divisor at the decision minimum. This gives a lower bound of $k$ triples for counting in the isolated class. RR056 strengthens it to four triples at $k=3$. Publication priority for the lower bounds remains open. [All-width proof](SAT_NAE.md#decision-optimum-for-isolated-or-of-any-width) · [Lean audit](results/nae-terminal-lean.json).

## RR058. Counting gap for isolated OR in signed exact-one

With retained distinct inputs and arbitrary finite private helpers, any signed exact-one encoding of isolated $\operatorname{OR}_k$ with $k\ge 4$ needs at least $k+1$ triples and $k+3$ helpers even for decision. The helper bound uses the dimension of the parity relaxation and the affine sets rejected by individual rows. At $k=3$ every decision layout attaining three triples has the same signed path structure up to symmetries and has nonuniform fibers. Four helpers leave room only for that same decision layout with duplicate rows. Adding one constraint and one helper selects a unique completion in each positive fiber. Decision attains the simultaneous minima of three triples and four helpers. Exact counting attains four triples and five helpers, and every positive uniform divisor has those same lower bounds. The structural and affine proofs are written out, and both constructions were counted on every boundary input. Lean verification and publication priority for the bounds remain open. [Proof and boundary counts](research/anchor_free_exact_one.md#retained-input-or-lower-bounds-for-signed-exact-one).

## RR059. Compact exact-one SAT compiler and counted binary terminal

Signed exact-one admits a single-triple exact assertion of a binary OR, with one forced helper. Using it at the root of each nonunit clause and an anchor-free assertion for units removes the registered header and the last materialized OR gate. Lean checks both full compilers, both witness inverses and exact destination sizes. The signed layout attains the independent binary gate minima with distinct formal ports. The old layout can still produce smaller positive images because the downstream conversion pays for distinct negative labels. The route audit covers 28 registered compositions into signed exact-one. Publication priority for the compiler construction remains open. [Formulas, scope and positive examples](research/anchor_free_exact_one.md#compact-sat-and-3sat-compiler).

## RR060. Independent positive complement-wire bank minimum

For $r>0$ designated complements, the positive exact-one bank with
fixed reference values needs two reference wires and $r+1$ guard
triples. Lean proves simultaneous attainment and the lower bounds
for every guard tape that accepts the canonical lift of every input
and whose models all respect the complements. A single bank uses
$r$ complement bindings and a repeated false reference in one row
that also forces the true reference. The registered allocator has
typed witness and size proofs. The scoped minimum is a novelty
candidate pending comparison with prior work. [Class, formulas and audit](research/anchor_free_exact_one.md#positive-complement-wire-minimum).

## RR061. Minimum independent unique-phase anchor for positive NAE

The nine-row phase anchor simultaneously minimizes declared labels
and rows among simple positive triple tapes with exactly two
complementary models that force an opposite pair. Every vertex
needs a different row in which it is the minority color. For fewer
than nine vertices the remaining cases reduce to a monotone binary
pair condition or exact covers of small swap grids. Lean verifies
the five-label bound, the one-row-per-label bound, and the witness
description and fixed-library minimum of the attained header.
The remaining all-label row bound has a written proof and independent
finite replay. Publication priority for the bound remains open.
[Proof and validation](research/nae_reverse/POSITIVE_ANCHOR.md).

## RR062. Same-label arc minimum for reciprocal cover masks

The reciprocal orientation of a loopless undirected conflict graph
is a standard gadget. Its arc lower bound applies to every loopless
directed graph on the same labels that realizes the cover predicate
for each deletion mask. Retaining exactly the two endpoints of an
edge forces a two-cycle, so each such edge requires both arcs.
The registered 3SAT-to-DFVS route attains the bound of \(2m\) on
its conflict graph and has exact witness inverses. Publication
priority for the scoped lower bound remains open.
[Lean proof](research/graph_deletion/DeletionReciprocalCompiler.lean) · [Bonsma and Lokshtanov, Feedback Vertex Set in Mixed Graphs](https://sites.cs.ucsb.edu/~daniello/papers/paramMixedFvs.pdf#page=1).

## RR063. Minimum isolated binary choice in perfect 3DM

Two distinct perfect matchings on three parts of size \(q\), with
distinct allowed triples, must differ by at least two triples in each
direction. Replacing just one triple would leave one uncovered element
per part, which forces the same triple. Lean gives the resulting bounds
\(q\geq2\) and \(t\geq q+2\) on any instance with two different raw
perfect matchings. The isolated unused-variable gadget in SM10 attains
\((q,t)=(2,4)\) and has exactly two matchings. The bound applies to each
independent free-bit component. Publication priority remains open.
[Lean proof](research/set_matching/MatchingBinaryMinimum.lean).

## RR064. Pairing unused variables in the SM10 layout

The eight triples on three two-element parts have exactly four raw
perfect matchings. The triple using the first element of the first part
determines the matching by coordinatewise complementation. Two free
Boolean variables therefore share one block with two labels per part
and eight triples. Every balanced block with exactly four matchings
needs at least two elements per part. At that size the four matchings
are row-disjoint and require all eight triples. Lean checks the codec
and both scoped bounds. Under the declared coordinate-width convention,
the 24-bit coordinate payload is also minimal across balanced blocks
with exactly four matchings. Three or more elements per part require
at least two bits per coordinate and at least five triples.

Pairing \(z\) unused variables replaces \(4m+2z\) with
\(4m+2\lceil z/2\rceil\) labels per part and retains \(9m+4z\) triples
and the exact source count. The prototype replays the substitution in
30 signed and positive compiler cases. Publication priority for the
use of this block in the SM10 layout remains open.
[Lean gadget proof](research/set_matching/MatchingPairedFree.lean) · [Prototype](research/set_matching/paired_free.py) · [Validation receipt](results/matching-paired-free-lean.json).

## RR065. Helper polarity in the negative ternary QUBO

For the isolated clause \(\neg x\lor\neg y\lor\neg z\), write \(h=x\land y\).
The polynomial \(xy-2xh-2yh+3h+zh\) has one zero-energy extension for
each satisfying assignment. The signed helper change keeps the same
four coordinates and four quadratic pairs. It reduces the constant field
from three bits to one and leaves one nonzero linear coefficient. The
integer payload is 26 bits, compared with 28 for the ordinary C04 helper.
Lean proves that both payload minima are attained within the respective
fixed helper polarities, allowing all positive integer weights on the
binary OR penalty and all positive integer terminal scales. The claim
covers one isolated ternary clause. Publication priority for the
payload comparison remains open.
[Lean proof](research/quadratic/NegativeTernaryQubo.lean) ·
[Independent replay](results/negative-ternary-qubo-lean.json).

## RR066. Two hard paths suffice in the signed Max-Cut expansion

The registered signed-to-unweighted cut layout copies a vertex for each
replicated edge unit and links it to the old vertex with private hard
paths. Lean proves that two paths per clone enforce a unique optimum
extension for each assignment of the old vertices. A wrong clone loses
two hard cut edges and can gain at most one soft cut edge. One path
admits ties for both positive and negative units, making two the minimum
uniform path count for this layout. The exact SAT count is preserved.
The two-path layout strictly decreases both vertices and edges whenever
the original layout uses more than two paths and contains a clone.
One path gives the correct local decision score and has one, three or
four maximal extensions depending on the old colors and sign. Its
local counts therefore cannot be recovered by a single uniform divisor.
Publication priority for this scoped improvement remains open.
[Local path proof](research/cuts/HardPathCuts.lean) ·
[Size formulas](research/cuts/WeightedCutSizes.lean) ·
[One-path count proof](research/cuts/OnePathCutCounts.lean) ·
[Replay receipt](results/sat-cut-lean.json).

## RR067. Fixed-word edge minima for the palette OR gadget

For the registered three-color OR gadget, fix the colors on each of
its four canonical extension words. Every comparison edge preserving
those words is either supplied by the fixed palette and input domains
or occurs in the registered construction. Lean checks a wrong-output
witness for removing each of the nine relation edges. The tenth edge
pins the output to the Boolean domain. With the nine relation edges
alone, the input pair \((1,0)\) can take output color two. These bounds
give local decision and exact-count minima in the fixed-word class.
Publication priority for the scoped lower bounds remains open.
[Nine-edge proof](research/color_tables/PaletteOR.lean) ·
[Ten-edge proof](research/color_tables/PaletteFullCell.lean) ·
[Verification](results/sat-palette-layout-lean.json).

The three-helper bound covers all choices of comparison edges and
helper colors in the same fixed-palette Boolean interface. For each of
729 choices of extensions on three correct Boolean boundaries, the
maximal set of edges preserving those extensions still admits an
incorrect output with two helper slots. Lean and an independent search
check the exclusion. The registered three-helper cell attains the bound.
[Helper proof](research/color_tables/PaletteHelperBound.lean) ·
[Census](results/sat-palette-helper-bound-lean.json).

## RR068. Final guard contraction in SAT-to-Hamiltonian rows

The last interior guard of every row with an occurrence can be merged into
its right endpoint. Let `a` denote the preceding port, `g` the guard and
`r` the endpoint. The original tour has one of the oriented segments
`a → g → r → after` or `before → r → g → a`. Removing `g` gives the
corresponding segment in the compact graph. Its endpoint rule forces
exactly one of those two orientations, so it determines where to restore
`g`. Each merge concerns a different row. Deletion and insertion are inverse
on rooted tours for mandatory and optional detours.

For `p` occupied rows this saves `p` vertices and `2p` arcs. Splitting
the compact directed labels into undirected in–middle–out paths saves
`3p` vertices and `4p` edges. Zero-occurrence rows retain both endpoint
directions. The bijection preserves the exact count of the mandatory
layout and the original per-assignment multiplicities of the optional
layout. This improves the repo's registered layout. Literature priority
and whole-graph optimality remain open.

Lean checks the local segment rules and size differences. The prototype
matched complete tour inventories and both inverse maps in 620 profiles,
with a strict size improvement in 588. A direct numbered emitter and a
whole-graph Lean refinement remain open.
[Prototype](research/hamiltonian_ports/compact.py) ·
[Segment proofs](research/hamiltonian_ports/PortEndContraction.lean) ·
[Replay](results/hamiltonian-final-guard-contraction-lean.json).

## RR069. Attained edge minima for free cubes in clique partition

Edge agreement bits determine each unordered clique partition. A graph
with `M` edges therefore admits at most `2^M` bounded partitions. On an
`n`-bit free input this gives an exact edge minimum of `n`, and a minimum
of `n+1` under strict uniform division when the divisor is selectable.
Lean verifies both matching constructions, including a factor-two codec
for the latter. For targets of maximum degree one the same constructions
also minimize vertices. The decision construction has no vertices or
edges. The result concerns free inputs and these size coordinates.
Publication priority remains open.
[Proof](research/clique_partitions/CliquePartitionCosts.lean) ·
[Verification](results/clique-partitions-lean.json).

For the reverse binary encoder on a complete graph, each triangular row
has exactly `min(i+1,K)` possible labels across valid partitions. A
standalone decoder for that row therefore needs its full binary field.
Lean checks the attained width, including zero bits for a singleton.
This lower bound covers the separate raw fields. Circuit and CNF sizes
have additional obligations.
[Row proof](research/clique_partitions/PartitionDomains.lean).

## RR070. Clause-free encoding for complete two-block partitions

On a complete graph with effective block bound two, every bit word on
the vertices after vertex zero specifies one canonical partition. That
removes the binary comparison circuit and its fixed rail. On the
16-vertex complete graph, the production width-three encoding drops from
178 variables and 528 clauses to 15 variables and zero clauses. Lean
proves that (n-1) variables are necessary for the exact count and (n)
for any strict uniform divisor. The factor-two construction attains the
strict bound, and zero variables suffice for decision. The minima hold
over all ordinary CNF targets for this input regime. Publication priority
for the shortcut and scoped bounds remains open.
[Proof and witness codec](research/clique_partitions/PartitionBinaryMinima.lean) ·
[Verification](results/clique-partition-binary-cnf-lean.json).

The binary shortcut also strictly dominates both registered one-hot layouts
on this complete two-block family. Every exact target needs at least `n-1`
variables, and each one-hot emission contains the unit row fixing the first
vertex. The binary cube has zero clauses, occurrences and width at both SAT
widths. [Direct comparison proof](research/clique_partitions/PartitionOneHotCompare.lean) ·
[Verification](results/clique-partition-layout-comparison-lean.json).

## RR071. Minimum CNF variable counts for edgeless raw coloring

An edgeless graph on `n` vertices with a positive palette of size `k` has
`k^n` labeled witnesses. The rank `sum(c_i*k^i)` maps each raw color vector
to a distinct integer below `k^n`. Filtering the binary rank to that range
attains the exact variable minimum `ceil(log2(k^n))` over ordinary CNF
targets. Replacing rank `r` by `r*q+t`, with `0 <= t < q`, encodes a known
factor `q`. Every strict uniform divisor requires at least one additional
variable, and `q=2` attains that bound. The proof includes count-one inputs.

When `k^n` is a power of two, the exact and factor-two layouts are both
clause-free. They simultaneously minimize variables, clauses, occurrences
and actual width in that regime. Other rank filters can use clauses wider
than three. The reference is executable and its registry admission and
publication priority remain open.
[Typed witness maps and bounds](research/color_tables/RawColorRank.lean) ·
[Reference implementation](research/color_tables/edgeless_rank.py) ·
[Independent replay](results/raw-coloring-cnf-lean.json).

## RR072. Removing redundant Hamiltonian path clauses with exact or factor-two recovery

The registered one-hot path compiler includes clauses that forbid the same
vertex at consecutive positions. Its permutation matrix already prohibits
these placements. Removing them saves `n*(n-1)` binary rows with the same
ordinary witnesses. For undirected paths, the same reasoning saves `n`
more equal-endpoint orientation rows. Both savings carry through exact
prefix narrowing, including the original variable order.

On undirected inputs of order at least two, reversal gives a free
two-element fiber over each canonical path. Dropping every remaining
orientation row saves another `n*(n-1)/2` clauses with exact count recovery
by division. The codec reconstructs both the canonical path and its
orientation tag. The novelty record concerns the measured layout comparison
and checked construction. Publication priority and optimality across other
encodings remain open. [Exact comparison](research/native_hamiltonian_paths/PathVerifierSizes.lean) ·
[Factor-two codec](research/native_hamiltonian_paths/PathVerifierDivision.lean) ·
[Replay](results/hamiltonian-path-verifier-lean.json).

## RR073. Width-constrained frontier for the LW02 one-hot rows

Fix a row arity `d` and compare the two registered layouts under a fixed
width cap. When both fit, raw attains the minimum number of variables,
clauses and occurrences at arities four through six. The two clause and
occurrence counts tie at six. Starting at seven, compact reduces both
counts and raw uses fewer variables, so both remain Pareto points.
Allowing width as a separate objective preserves the compact option at
smaller arities where it can reduce width.

The proof uses the raw pair count recurrence and the ordinary signed-row
costs of the compact compiler. The comparison is scoped to the two
registered row layouts. The live walk encodings share the same witness
and parameter proof at both widths. Publication priority for this scoped
frontier remains open. [Row comparison](research/long_walks/WalkOneHotCost.lean) ·
[Walk audit](results/long-walk-cnf-live-lean.json).

## RR074. Exact round minimum for the degree-two TSP frontier

The registered TSP encoder takes `v-1` synchronous rounds to check root
reachability. On a connected degree-two mask, Lean proves that a vertex at
position `i` of the decoded cycle is reached in exactly `min(i,v-i)` rounds.
The same frontier and final test therefore need exactly `floor(v/2)` rounds.
Disconnected degree-two masks fail at every depth.

The result certifies a smaller layout in the class obtained by changing the
round count alone. The target dimension savings for both CNF widths are
recorded alongside the registered formulas. Replay checks 43 depth
profiles, including one round below and at the bound. The graph distance
fact is classical. This entry records its formal application to T01.
[T01 layout comparison](TSP_SAT.md#sharp-round-bound-for-the-synchronous-layout) ·
[Lean proof](research/tsp/CycleFrontier.lean) · [Replay](results/tsp-cycle-frontier-lean.json).

The compact reference combines this depth bound with the minimum unsigned
accumulator width for the original weight domain. Lean verifies exact
count preservation at both CNF widths. The replay measures the resulting
size savings from both changes together on 22 profiles. [Combined compiler](research/tsp/CompactTourCNF.lean) ·
[Dimension and witness replay](results/tsp-compact-cnf-lean.json).

## RR075. Retained exactly-two CNF minima and a sharp Steiner depth bound

Lean proves simultaneous clause, occurrence and width minima for an
isolated exact-two row with fixed incident-edge inputs. The direct raw row
attains all three minima. Its fixed-port class has one full assignment for
each accepted boundary assignment. The proof covers arbitrary signs,
repeated literals and tautologies in competing rows. [Bound and audit](results/tsp-exact-two-minima-lean.json)

For the registered Steiner sparse frontier, the least active vertex can be
an endpoint of a valid path. Its opposite endpoint requires `n-1` rounds.
This attains the uniform round bound of the fixed layout. The application
to the registered circuits uses classical graph counting and distance
facts. [Steiner depth proof and replay](results/steiner-path-frontier-lean.json)

## RR076. Sharp numeric targets for complete two-block clique partitions

For complete `n`-vertex graphs with effective block bound two, the canonical
partition labels after the first vertex yield `n-1` independent bits.
Encoding those bits as indexed zero items attains the complete Subset Sum and
Knapsack size vectors simultaneously. Exact targets use `n-1` items, strict
uniform recovery uses `n` items with divisor two, and decision uses zero
items. All fields are one bit. Lean derives the lower bounds from Boolean
assignment capacity and verifies both directions of the rank and tagged maps.
The exact construction strictly improves the item count of every compared
positional route. The argument uses classical cube capacity applied to these
two numeric destinations. Publication priority is unassessed.
[Statement and proof](CLIQUE_PARTITIONS.md#sharp-two-block-subset-sum-and-knapsack-targets) · [Replay](results/clique-partition-numeric-frontier-lean.json).

For the complete four-vertex source, the same rank codec transports the
eight-witness dense Partition payload minima. A direct three-zero-item
Subset Sum instance triggers the registered 14-bit normalized Partition
construction. The positional CP04 route takes 32 bits on this source.
Lean checks the normalized exact and strict minima of 14 and 16 bits and the
raw exact and strict minima of 10 and 14 bits. Both strict targets have sixteen
witnesses and divisor two. [Proof and scope](CLIQUE_PARTITIONS.md#four-vertex-partition-payload-minima) · [Replay](results/clique-partition-four-payload-lean.json).

## RR077. Mixed-radix suffix changes the clique-partition frontier

For the satisfiable five-vertex example with six canonical partitions, the
direct SAT and native compact 3-SAT prefixes have uniform Partition vectors
`(124,163,20212)` and `(123,169,20787)` in items, width and payload bits.
Neither improves both item count and width. The direct mixed-radix route
attains `(66,91,6006)` and strictly improves the native compact mixed route
`(89,123,10947)`. The full sixteen-route comparison preserves the tie with
the compact unrestricted SAT prefix. Lean proves the reusable menu-reduction
rule and its compatibility with raw Partition divisor filtering. The
frontier change is a candidate research observation with publication
priority unassessed. [Example and scope](CLIQUE_PARTITIONS.md#comparing-the-uniform-and-mixed-suffixes-together) · [Replay](results/clique-partition-mixed-portfolio-lean.json).

## RR078. The short 3SAT chain is exact on pair-guarded position rows

The short chain omits two implications per auxiliary. When a wide source
clause has at most one true occurrence on every model, its position forces
each auxiliary, so the omitted implications follow. Lean proves the guarded
bijection, including a syntactic checker for explicit pair exclusions. The
unguarded four-literal OR still has the count pair `15,24`.

On live LW02 inputs, Lean proves that the native compact layout saves
`binom(max(d-3,0),2)` clauses and twice as many literal occurrences per
arity-`d` position row compared with the guarded chain, at equal variable
count and width. A five-vertex path at threshold five has one canonical
witness. The full, guarded, and native routes emit respectively
`(35,193,401,3)`, `(35,173,361,3)`, and `(35,168,351,3)`.
The shared guard and concrete size comparison are recorded as candidate
results with publication priority unassessed.
[Proof and size formulas](LONG_WALKS.md#width-three-route-minima-for-the-live-layout) · [Replay](results/long-walk-narrow-frontier-lean.json).

## RR079. Minimal capacity weights for a fixed binary rank cutoff

An unsigned rank initial segment can be enforced by one capacity constraint.
Read the cutoff from low bit to high bit. A zero bit adds `C+1` to the
weights and keeps capacity `C`. A one bit adds the current slack `S-C`
and changes the capacity to the previous total weight `S`. Lean proves
componentwise minimality of the weights, capacity and slack over all
nonnegative integer representations of the same cutoff on those rank bits.
An independent zero item preserves each weight width and recovers the
source count with divisor two.

On complete spanning walks, the factorial rank gives exact SAT and
Knapsack targets attaining the raw CNF variable and Knapsack item lower
bounds. At order five, the path's 60 witnesses give a six-item Knapsack
instance with capacity three and 15 payload bits. The fixed-decoder minimum
and the complete-walk application are recorded as candidate results with
publication priority unassessed.
[Proof and scope](LONG_WALKS.md#direct-ranks-on-complete-spanning-inputs) · [Replay](results/complete-walk-rank-lean.json).

## RR080. Divisor 13 minimizes the fixed-rank Knapsack payload at count 2520

A spanning path on the complete graph of order seven and a spanning
cycle on the complete graph of order eight each have 2,520 canonical
witnesses. The exact ordinal tape uses 12 items and 79 payload bits.
Pairing each rank with a tag in `0..12` gives 32,760 accepted subsets
on 15 items and a 35-bit payload. The three lowest items have weight
zero, the other twelve have weight one, and capacity is eleven. Decode
with quotient and remainder by 13, and recover the original count by
the same division.

Lean proves 35 bits is the minimum over **every** divisor greater than
one for the fixed minimum-width binary rank decoder using capacity alone.
It checks the finite factors 2 through 26 in the kernel. At 27 and above,
17 or more items require at least 36 payload bits regardless of field
compression. The exact and strict vectors offer different item and
payload tradeoffs. The proof gives a candidate result with publication
priority unassessed.
[Proof](research/long_walks/RankKnapsackFactor.lean) · [Replay](results/complete-walk-knapsack-factor-lean.json).

## RR081. Using both Knapsack inequalities gives sharp 27- and 29-bit targets

For the same 2,520-witness source class, use six weight-only items with
capacity three, four profit-only items with goal one, and two free items.
All item coefficients are Boolean. The three groups have `42`, `15`,
and `4` choices, yielding `42*15*4=2520` accepted subsets on 12 items.
An extra free item gives exactly 5,040 subsets on 13 items. The two
targets use 27 and 29 integer payload bits, respectively. Split the
canonical walk rank into mixed-radix digits of sizes 42, 15, and 4.
Index the 42 subsets of the six weight items with at most three selected,
index the 15 nonempty masks of the profit items, and use two free bits
for the last digit. Each index can be recovered directly. The strict
target carries the independent free-item tag and uses divisor two.

The following lower bound covers arbitrary Knapsack target layouts and
integer divisors under the repository's positive field-width convention.
An exact target needs at least 12 items and a strict target at least 13.
A payload below 27 for exact or 29 for strict therefore forces 12 or 13
items, respectively, and one bit for each of the four fields. In such
a target, let `h` be the number of weight-one items. Capacity zero
with `h>=1` admits at most half the masks. Capacity one with `h>=3`
also admits at most half, since `h+1<=2^(h-1)`. Both desired counts
exceed half the corresponding cube.

With the capacity constraint vacuous, the profit constraint removes
either zero masks or a power of two. At 12 items, reaching 2,520
requires removing 1,576 masks. At 13 items, only 5,040 and 7,560 are
eligible strict counts, requiring losses of 3,152 and 632 respectively.
None is a power of two. The remaining case has capacity one and two
weight-one items. Capacity admits three quarters of the masks. A
positive profit goal removes the capacity-feasible masks with every
profit-one item fixed false. At most two weight-one items remain
unfixed, so the loss is a power of two times 1, 2, or 3. Reaching 2,520
requires a loss of 552. At 13 items, the capacity count is already below
7,560, while reaching 5,040 requires a loss of 1,104. Both losses have
odd part 69. This rules out the respective 26- and 28-bit payloads.

Lean proves the two lower bounds using an exhaustive kernel check of
the four item-type counts. For any one-bit capacity and profit
fields, the model count follows from the count of all capacity
feasible words and the count with each profit-bearing item fixed false.
The same exclusion gives the minimum item count when all fields are
one bit wide. It is attained at 13 items for exact counting and 14 for
strict factor two, using four weight-only items with capacity one,
six profit-only items with goal one, and three or four free items.

The two layouts have typed Lean maps in both directions. Independent
Python checks enumerate eight complete target inventories and confirm
all 4,060 one-bit target profiles up to permutations of items. The
scope is indexed in the k=50 atlas for the two complete walk classes.
Publication priority is unassessed.
[Complete formal bounds](research/long_walks/WalkKnapsackPayload.lean) · [Replay](results/complete-walk-knapsack-payload-lean.json).

## RR082. Simultaneous width-three CNF minima at count 60

The order-five complete spanning path has 60 canonical witnesses.
Split each rank into digits of sizes six and ten. In seven variables,
the clauses `(-3,-2)`, `(-7,-6)`, and `(-7,-5)` impose those two
independent digit ranges. Enumerating each small block in a fixed order
gives both witness inverses. A free eighth variable provides two tags.
The exact and strict vectors in variables, clauses, literal occurrences
and width are `(7,3,6,2)` and `(8,3,6,2)`, respectively.

The following lower bounds cover all width-at-most-three CNF targets
with 60 models or any strict integer multiple. Six variables leave
64 assignments. A nontautological width-three clause excludes at
least eight, which rules out 60. With seven variables the only
possible strict count is 120, and a nontautological clause excludes
at least sixteen. The full cubes have 64 and 128 models respectively.
Thus the exact and strict variable bounds are seven and eight.

At most two clauses use at most six variables after removing
tautologies and repeated literals. Extend that support to six bits.
Adding or removing free bits preserves divisibility of a positive
count by 15. For two normalized clauses of arities `a,b<=3` the
six-bit count is `64-2^(6-a)-2^(6-b)+I`. The intersection `I` of
their falsifier cubes is zero if their shared bits disagree, and
`2^(6-u)` if their union has `u` labels and the shared bits agree.
This yields the spectrum
`{0,16,24,28,32,36,40,42,44,48,49,50,52,56}`.
Single clauses and the empty formula also have zero models or
counts outside the positive multiples of 15. Every counted target
in this class therefore needs at least three clauses. Repeatedly
propagating unit clauses preserves the model count and only removes
literal occurrences. The resulting formula still needs at least
three clauses, each of size at least two, giving the six-occurrence
bound. A satisfiable CNF of width at most one has a power-of-two
count, giving the width bound of two.

Lean reuses the OR4 two-clause exclusion and unit-elimination proofs.
The variable bound generalizes to `15*2^b`, with width-three minima
of `(b+5,3,6,2)` for exact and `(b+6,3,6,2)` for strict recovery.
The independent digit compiler attains both. The wider one-clause
tapes give the other raw SAT points `(b+4,1,4,4)` and
`(b+5,1,4,4)`, and the two points in each case exhaust the raw
size frontier. Typed source witness maps cover five graph and
tour families at count 60. The TSP source uses a budget of at least
six times its largest edge cost.

An independent Boolean-table census checks all 233 normalized rows
and 27,261 unordered row pairs with repetitions. The replay checks
24 complete source target inventories across both widths, both counts
and the six source fixtures. The generalized frontier and its source
adapters have publication priority unassessed.
[Complete formal bounds](research/long_walks/RankedFifteenFrontier.lean) · [Replay](results/ranked-fifteen-frontier-lean.json).

## RR083. One-bit signed ILP minima for count (15) times a power of two

At count `15*2^b`, a row with four coefficients equal to minus one
and RHS minus one retains all active four-bit words except zero. It
has `b` free prefix variables and dense payload `b+5`. Strict factor
two adds one free variable and gives payload `b+6`. Lean proves
simultaneous minima in variables, rows, nonzeros, both signed field
widths and dense payload. The strict theorem quantifies over every
integer divisor greater than one. Its nonzero bound uses the fact
that a factor of 15 survives projection of all unused columns.

Tight conflict-clique components and feasible laminar supports
supply the ordinary ranks directly. The resulting SAT, 3SAT and
ILP proofs cover 23 additional scoped cells. The same rank supplies
an explicit tag in the larger counted target. Publication priority
for this combined bound and the guarded adapters is unassessed.
[Proof and scope](research/ranked_choices/README.md) · [Replay](results/ranked-choice-fifteen-lean.json).

## RR084. A single profit constraint attains the Knapsack information bound

For count `15*2^b`, use `b+4` items, all weights zero, capacity
zero, and goal one. The first four items have profit one and the
other items have profit zero. The active mask can be any nonempty
four-bit word, so the count is exactly `15*2^b`. The rank codec
adds one to the digit in `0..14` to obtain the active mask. Its
remaining `b` bits fill the free suffix. Strict factor two prepends
one free item carrying the tag and has exactly `30*2^b` models.

The minimum exact item count is `b+4` by Boolean assignment
capacity. Every strict integer divisor requires at least `b+5`
items. All four positive field widths have lower bound one.
The layouts attain both item bounds and all field minima
simultaneously, giving minimum payloads `2b+10` and `2b+12`.
Lean constructs both witness equivalences and proves all six size
minima against any target with the specified count. The comparison
for strict recovery includes every integer divisor greater than one.
The rank-based Python adapters share the existing choice, walk and tour
guards. Publication priority is unassessed.
[Proof](research/ranked_choices/RankedFifteenKnapsack.lean) · [Replay](results/ranked-choice-fifteen-numeric-lean.json).

## RR085. The two Subset Sum frontier points for counts `15*2^b`

In the order (items, item bits, target bits, integer payload), the
exact frontier is `(b+6,1,2,b+8)` and `(b+15,1,1,b+16)`. These
vectors use respectively six unit items with target two and fifteen
unit items with target one. Each adds `b` zero-weight items and
has 15 active masks. A free tag bit adds one item and one payload
bit to each vector and doubles the model count. For either layout
the decision construction on the guarded source uses zero items
and target zero.

Removing zero weights divides the model count by a power of two,
so a positive multiple of 15 retains its odd factor. At least
three positive items therefore remain. Proper containment on any
three positive coordinates strictly increases the sum. The eight
masks partition into chains `(0,1,3,7)`, `(2,6)`, and `(4,5)`.
For each assignment to the other coordinates, the solution set meets
each chain at most once. Restoring the zero weights preserves the
density bound `3*2^(n-3)`, which forces at least `b+6` items for
exact counting and `b+7` for every integer divisor greater than one.

With one target bit, target zero gives a power-of-two count. For
target one each solution on the positive coordinates selects one
unit item. If there are `z` zero weights, the remaining count is
a positive multiple of 15. When `z<=b`, it is at least
`15*2^(b-z)` for the exact contract and `30*2^(b-z)` for strict
recovery. Together these bounds force at least `b+15` or
`b+16` items respectively. Positive item widths give the payload
bounds. Lean checks the chain partition, both attainable points,
the exact and tagged ranks, and domination of every admissible
target vector by one of the two incomparable points. Publication
priority is unassessed.
[Density proof](research/ranked_choices/SubsetDensity.lean) · [Frontier proof](research/ranked_choices/RankedFifteenSum.lean) · [Replay](results/ranked-choice-fifteen-numeric-lean.json).

## RR086. A factor-three raw 3-coloring target minimizes edges under strict recovery

For count `q=15*2^b` with `b>=1`, a five-cycle with `b-1` leaves
attached to one vertex has `q` labeled 3-colorings. Its size vector
in vertices and edges is `(b+4,b+4)`. Adding an isolated vertex
gives factor three and vector `(b+5,b+4)`. Its color is the tag.
Adding a leaf gives factor two and vector `(b+5,b+5)` because a
leaf has two choices once its parent color is fixed. For `b=0`,
exact counting is impossible under labeled colors. The five-cycle
alone attains the strict optimum `(5,5)` with factor two.

To see the lower bounds, write the labeled count as `3^c r` for
`c` nonempty connected components. Rotating the palette makes
each root color equally frequent, so `r` counts solutions with
every component root fixed to color zero. Record each nonroot
vertex's choice between the two remaining colors relative to its
parent in a spanning forest. This is an injection into `n-c`
bits, giving `r<=2^(n-c)`. Since `q` divides the full count,
`5*2^b` divides `r`, forcing `n-c>=b+3`. A forest has
`r=2^(n-c)`, so a matching target needs an extra edge and
`m>=b+4`.

The case `n=b+4` forces `c=1`, with labeled count at most
`3*2^(b+3)<2q`. This forces `n>=b+5` for strict recovery.
If `b>=1`, the joint optimum has `n=b+5` and `m=b+4`.
The edge bound then gives `n-c=b+3`, forcing `c=2` and
`r=5*2^b`. Thus factor three is the only divisor at the joint
optimum. At `b=0` some component must contain an edge. With
its root color fixed, swapping the other two colors pairs
all solutions, so `r` must be even. Then `10` divides
`r`, giving `n-c>=4` and `m>=5` for strict recovery.
Any exact target would have an even labeled count because it
has an edge, contradicting `q=15`.

The normalized convention gives a second pair of bounds. A graph
with an edge has six labeled colorings per normalized coloring.
An edgeless graph on `n>=1` vertices instead has
`(3^(n-1)+1)/2` normalized colorings, because the single
monochromatic orbit has size three and every other orbit has size
six. This count is never a multiple of 15, and the empty graph has
one coloring. Thus a normalized target with count a multiple of
`q` has an edge and its labeled count is a multiple of `6q`.
Now `10*2^b` divides `r`, giving `n-c>=b+4` and `m>=b+5`.
For `n<=b+5` the forest bound gives at most `48*2^b<6q`
labeled colorings. For `n<=b+6` there are at most two components,
giving at most `144*2^b<12q` labeled colorings. Hence the
normalized exact vector is at least `(b+6,b+5)` and the strict
vector is at least `(b+7,b+5)`. A five-cycle with `b` leaves
and one isolate attains the exact point. A second isolate
attains the strict point with factor three.

An independent census of all 33,868 simple graphs of order at
most six agrees with the raw bounds. Enumeration also checks
both conventions on 12 cycle, leaf and isolate profiles. Lean
verifies the raw minima, the impossibility at count 15, and
uniqueness of factor three at the joint strict minimum for
`b>0`. The two typed constructors share the existing source
ranks and the verified leaf and isolate witness maps. The normalized
proof uses the least vertex of a second color to recover a palette
permutation. Lean verifies the six-element orbit on every graph
with an edge and the exceptional monochromatic orbit on edgeless
graphs. This closes the normalized minima for every exponent and
every strict integer divisor. Publication priority is unassessed.
[Proof and scope](research/ranked_choices/README.md#labeled-and-normalized-3-coloring) · [Labeled replay](results/ranked-choice-fifteen-coloring-lean.json) · [Normalized replay](results/ranked-choice-fifteen-normalized-lean.json).

## RR087. Minimum-order graph-subset targets with active thresholds

For count `q=15*2^b`, a three-vertex path and a disjoint edge have
five and three independent subsets respectively. Adding `b`
isolates gives the exact count on `b+5` vertices. The same edge
set gives Vertex Cover by negating the subset, and complementing
the graph gives Clique. In the inactive threshold class these
attain both the vertex and conflict-count minima. The proof
reuses the three-clause width-two lower bound because each
conflict is one two-literal row. A further isolate attains the
strict minima at divisor two.

An arbitrary threshold can improve the order. The Boolean cube
bound forces at least `b+4` vertices for exact counting and
`b+5` for strict recovery. One conflict at either boundary
rejects a quarter of the entire cube. Any target attaining a
boundary order must therefore have no conflicts, and its count
must be a binomial tail. The strict boundary can realize only
divisor two. Checking the relevant tail at the boundary, with
the three-conflict layout as fallback, gives the minimum order
for every exponent. At `b=0`, four conflict-free vertices
and threshold one give the 15 nonempty subsets. At `b=3`,
seven vertices and threshold two give `128-1-7=120`.

The proof separates the remaining edge comparison into small
spectra. Write `T(n,k)` for the number of subsets of at least
`k` vertices. With one conflict the exact count is
`T(n,k)-T(n-2,k-2)`. With two conflicts it is
`T(n,k)-2T(n-2,k-2)+T(n-s,k-s)`, where `s` is three if the
edges meet and four if they are disjoint. Threshold subtraction
truncates at zero. Lean proves these formulas by counting
threshold words with pinned bits and applying inclusion-exclusion.
Every target that improves on the three-conflict layout in
either order or conflict count must have at most two conflicts.
This proof does not give a complete Pareto frontier in actual
edge count for Clique. Publication priority is unassessed.
[Proof and scope](research/ranked_choices/README.md#independent-set-vertex-cover-and-clique) · [Replay](results/ranked-choice-fifteen-subsets-lean.json).

## RR088. Strict edge-free graph-subset frontiers at 15 and 30

The strict Pareto frontier in vertices and edges for Independent
Set and Vertex Cover at source count 15 consists of `(6,3)`
at divisor two and `(7,0)` at divisor eight. At source count
30 the frontier consists of `(7,0)`, attained at divisor four.
These comparisons include all signed target thresholds and
every strict integer divisor. They use the actual edge count.

The six-vertex point uses the three-conflict layout. The
edge-free points use the 120 subsets of size at least two on
seven vertices, or the complementary subsets of size at most
five. The count 120 factors as `15*8` or `30*4`. Rank the
target threshold subsets and separate the ordinal into the
source rank and a tag by quotient and remainder. This directly
recovers both the witness and the original count.

For count 15, every strict target has at least six vertices.
At six vertices the sparse-spectrum formulas exclude all
strict multiples of 15 with zero, one or two edges. The
remaining targets have at least seven vertices or already
require three edges. For count 30, the stricter order lower
bound gives seven vertices, so the edgeless witness layout
minimizes both coordinates. Publication priority is unassessed.
[Proof](research/ranked_choices/SmallSubsetFrontier.lean) · [Python encoder](research/ranked_choices/fifteen_subset_small.py) · [Replay](results/ranked-choice-fifteen-subset-small-lean.json).

## RR089. Five-layout vertex–edge frontier for Independent Set and Vertex Cover

For a guarded source with `q=15*2^b` witnesses, the complete
vertex–edge frontier through any specified vertex budget comes
from five layouts. One is the inactive three-edge construction,
at exponent `b` for exact counting or `b+1` for strict recovery.
The other four have zero edges, one edge, a two-edge path, or two
disjoint edges, with isolated vertices appended. Inclusion–exclusion
gives each shape's exact count at every threshold. All four
counts can be ranked directly by selecting a constant-size core
mask and ranking the remaining threshold bits.

The comparison covers arbitrary simple target graphs and signed
thresholds, together with every strict integer divisor. A
competitor with at least three edges has at least as many vertices
as the inactive layout. A competitor with fewer edges has the
same count as one of the four sparse layouts at its order and
normalized threshold. Lean proves both directions of the
frontier statement and the witness equivalences. The complete
unbounded frontier fits within `q-1` vertices for exact counting
and `2*q-1` for strict recovery. At that order the edgeless graph
with threshold one below its order supplies the required count
and dominates every graph of larger order. The cutoff can be
exponential, while the implementation scans in time polynomial
in the chosen vertex budget.

| Source count | Contract | Vertex–edge pair | Independent Set threshold | Divisor |
| ---: | --- | --- | ---: | ---: |
| 60 | Exact | (7, 3) | 0 | 1 |
| 60 | Exact | (17, 2) | 14 | 1 |
| 60 | Exact | (59, 0) | 58 | 1 |
| 120 | Strict | (9, 3) | 0 | 2 |
| 120 | Strict | (15, 1) | 7 | 131 |
| 120 | Strict | (23, 0) | 4 | 69888 |

Vertex Cover uses the complementary threshold `n-k` and the
same physical edges. The edge coordinate for Clique has a
different comparison, with the original result applying to
missing edges. Publication priority is unassessed.
[Proof](research/ranked_choices/SubsetEdgeFrontier.lean) · [Layouts and formulas](research/ranked_choices/SparseSubsetLayouts.lean) · [Python portfolio](research/ranked_choices/fifteen_subset_frontier.py) · [Replay](results/ranked-choice-fifteen-subset-frontier-lean.json).

## RR090. Edge-endpoint cores and isolate padding for Clique

Every Clique target with `m` physical edges has a core of at most
`2*m` vertices. Removing the other vertices is a bijection on cliques
of size at least two. The count at threshold `k` is the core count
at threshold `max(k,2)`, plus one singleton per declared vertex when
`k<=1` and one empty clique when `k<=0`. Lean proves that the core
keeps every physical edge, and supplies inverse maps for both core
compaction and padding.

At thresholds zero and one, put `c=C(H,2)+1-k` for the compact
graph `H`. An exact reduction needs order `q-c`. A strict reduction
uses the least admissible divisor
`d=max(2,ceil((|V(H)|+c)/q))` and order `d*q-c`. At higher thresholds
all isolates can be removed. Together with the minimum-order and
zero-edge references, these facts prove a finite comparison envelope
over every graph, signed threshold and strict divisor. Enumerating
cores can take exponential time. The Python search takes explicit
vertex and edge budgets and returns one representative per
nondominated size point.

The full exact frontier for `q=15` is
`(4,6), (7,5), (9,4), (10,3), (12,2), (13,1), (14,0)` in
vertices and physical edges. The first point is the complete
four-vertex graph at threshold one. The other points use threshold
zero. Their cores are a diamond, a triangle and a separate edge,
a triangle, two disjoint edges, one edge, and the empty graph.
Adding isolates supplies the stated orders and count 15.

An independent bound for this example is obtained by deleting a
vertex of minimum positive degree after removing isolates. At
one or two edges this degree is one. At three through five edges
it is at most two, since minimum degree three would require at
least four vertices and six edges. Deleting a degree-`d` vertex
removes at most `2^d-1` cliques of size at least two. Induction
therefore bounds those clique counts by `0,1,2,4,5,7` for zero
through five edges. At those edge counts, reaching 15 witnesses
requires threshold at most one and at least `14-C(H,2)` vertices.
At six or more edges the four-vertex reference dominates. The
exact example uses the full mathematical cutoff. Publication
priority is unassessed.
[Comparison proof](research/ranked_choices/CliqueCoreFrontier.lean) · [Counted witness maps](research/ranked_choices/CliqueIndexed.lean) · [Compiler](research/ranked_choices/fifteen_clique_frontier.py) · [Replay](results/ranked-choice-fifteen-clique-frontier-lean.json).

## RR091. Complete strict Clique frontier at count 15

The strict frontier has thirteen points, one at each edge count
from zero through twelve. Each displayed graph has exactly 30
witnesses at threshold zero and an explicit factor-two codec.

| Edges | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum frontier order | 29 | 28 | 27 | 25 | 24 | 22 | 18 | 17 | 15 | 11 | 10 | 8 | 6 |

Let `U(0)=0` and take `U(m)` to be the maximum of
`U(m-d)+2^d-1` over positive `d` with `d(d+1)<=2*m`. Remove
isolates and choose a vertex of minimum degree `d`. Its graph
has at least `d+1` vertices, and the degree sum is `2*m`, so
this choice satisfies the recurrence. The cliques of size at
least two lost by deleting the vertex each contain a nonempty
subset of its `d` neighbors. This proves `U(m)` is an upper
bound by induction. Through nine edges its values are
`0,1,2,4,5,7,11,12,14,18`. An initial complete graph, plus one
vertex adjacent to as many of its vertices as the edge budget
allows, attains these values. The count formula then forces
at least `29-U(m)` vertices and attains that order by padding.
Higher thresholds give fewer than 30 witnesses at these edge counts.

At ten edges, a graph without a five-clique has at most 19
cliques of size at least two. After removing isolates the minimum
degree is at most three. Minimum degree four would force five
vertices and the complete graph. The three deletion bounds are
`U(9)+1=19`, `U(8)+3=17`, and `U(7)+7=19`. At eleven edges
the same argument applies, with upper bounds `19+1=20`,
`U(9)+3=21`, and `U(8)+7=21`. Adding a disjoint edge to the
nine-edge core attains 19. Adding a vertex adjacent to two of
the original four-clique vertices instead attains 21. Their
orders after isolate padding are ten and eight.

With a five-clique the ten- and eleven-edge cores have 26 and
27 cliques of size at least two, respectively. Higher thresholds
give fewer than 30 witnesses. At low thresholds and orders from
six through nine for ten edges, or six through seven for eleven
edges, the admitted count lies strictly between 30 and 45.
These cases allow no strict divisor. Lean's minimum-order bound
requires at least six vertices. Its six-vertex, twelve-edge
reference attains the bound, so it dominates all higher edge
counts. The decreasing orders across the table make all the
listed points nondominated.

The same thirteen size points form the exact frontier at count 30.
Every exact count-30 target qualifies in the strict count-15
comparison, and all thirteen attaining targets have exactly 30
witnesses.

Lean checks the degree-recurrence lower bounds, the counted maps
and emitted parameters for all thirteen points. The larger counted
census uses explicit vertex and edge budgets when the closed bound
leaves a comparison open. Publication priority is unassessed.
[Strict compiler](research/ranked_choices/fifteen_clique_frontier.py) · [Core and minimum-order comparison](research/ranked_choices/CliqueCoreFrontier.lean) · [Replay](results/ranked-choice-fifteen-clique-frontier-lean.json).

## RR092. Seventeen physical edges at the minimum Clique order for count 60

A six-clique and one extra vertex with two neighbors have seven
vertices and seventeen edges. Threshold two gives 57 cliques
inside the six-clique and three containing the extra vertex.
The 60 witnesses serve exact count 60 or strict count 30 with
divisor two. The existing minimum-order theorem gives seven
vertices for both contracts.

At order seven and at most fourteen edges, the degree recurrence
from RR091 bounds the number of nonsingleton cliques by 41.
Adding the seven singletons and empty clique still gives at most
49. At fifteen or sixteen edges, a graph with a six-clique has
57 or 58 nonsingleton cliques. Low thresholds then give 64 through
66 witnesses. Higher thresholds give at most 58. These counts
allow neither exact count 60 nor a strict multiple of 30.

Without a six-clique, a graph with fifteen or sixteen edges has
minimum positive degree at most four after isolated vertices are
removed. Degree five would force six vertices and a complete
graph since there are at most 32 degree incidences. At fifteen
edges, the recurrence bounds nonsingleton cliques by the maximum
of `U(14)+1`, `U(13)+3`, `U(12)+7` and `U(11)+15`, which is
42. At sixteen edges, the analogues are `42+1`, `U(14)+3`,
`U(13)+7` and `U(12)+15`, whose maximum is 44. Even at threshold
zero these cases give at most 52 witnesses. Thus neither contract
can attain its minimum order with fewer than seventeen edges.

An independent vectorized census of all 2,097,152 labeled graphs
at order seven confirmed both edge minima. Lean verifies the
degree-recurrence comparisons, minimum order, construction and
counts for both contracts. Publication priority is unassessed.
[Minimum-order theorem](research/ranked_choices/RankedSubsetOrder.lean) · [Edge bounds](research/ranked_choices/CliqueSmallOptima.lean) · [Physical-edge compiler](research/ranked_choices/fifteen_clique_frontier.py).

## RR093. Lean-verified Clique capacity and direct padding

For `m=a*(a-1)/2+r` with `0<=r<a`, Lean proves that an
`m`-edge graph has at most `2^a+2^r-a-2` cliques of size at
least two. The proof isolates a vertex of minimum positive degree
`d`, counts `d` removed edges, and injects the lost nonsingleton
cliques into the nonempty subsets of its neighbors. The inductive
bound follows in the two cases `d<=r` and `d>r`. The extremal
formula and degree argument correspond to Wood's known fixed-edge
clique bound. [Wood, Theorem 3.1](https://arxiv.org/abs/math/0602191)

The colex core attains the bound `C`. Any target with at least
`R` witnesses needs at least `R-C-1` vertices because only the
singletons and empty clique can contribute beyond `C`. If this
order fits the core, padding gives exactly `R` witnesses at
threshold zero and minimizes order over all graphs with that edge
count. If the bound exceeds the vertex budget, the compiler can
discard the edge count. This applies with `R=q` for exact
counting and `R=2*q` for strict recovery, including comparison
against larger divisors.

The compiler uses these rules before any bounded census. The
Lean specializations also close the exact and strict count-15
frontiers and the exact count-30 frontier. The exact count-60
and strict count-30 cases use the 17-edge construction at the
minimum order of seven. Other comparisons where the capacity
attaining core would be too large use the remaining census.
[Capacity proof](research/ranked_choices/CliqueCapacity.lean) · [Attainment](research/ranked_choices/CliqueColex.lean) · [Small frontiers](research/ranked_choices/CliqueVerifiedLayouts.lean) · [Replay](results/ranked-choice-fifteen-clique-frontier-lean.json).

## RR094. Complete physical-edge frontier at Clique target count 60

The exact count-60 frontier and strict count-30 frontier have the
same eighteen size points. All attaining targets have exactly
60 witnesses. Strict recovery divides by two. This extends the
minimum-order point in RR092.

| Edges | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Vertices | 59 | 58 | 57 | 55 | 54 | 52 | 48 | 47 | 45 | 41 | 33 | 32 | 30 | 26 | 18 | 17 | 15 | 7 |

Through fourteen edges, the colex capacity from RR093 gives the
order lower bound and attains it by padding at threshold zero.
With fifteen edges and no six-clique, the nonsingleton count is
at most 42. With sixteen edges and no six-clique, it is at most
44. Those bounds force orders 17 and 15, respectively. A
fourteen-edge colex graph has 41 nonsingleton cliques. Adding a
disjoint edge gives count 42. Adding a vertex adjacent to two
of the five complete-graph vertices gives count 44 instead.
Padding to the two stated orders gives 60 total witnesses
at threshold zero.

If a fifteen- or sixteen-edge graph contains a six-clique, it
has 57 or 58 nonsingleton cliques, so a threshold of at least two
leaves fewer than 60. A threshold of zero or one at a potentially
improving order gives between 64 and 75 witnesses. The lower
endpoint uses the seven-vertex floor. The upper endpoint uses
order at most sixteen and at most 58 nonsingletons. No exact
count or valid strict multiple occurs in this interval. At
seventeen edges the seven-vertex construction uses threshold two
and dominates all higher edge counts. The displayed orders
decrease strictly as the edge count grows.

Lean checks all eighteen targets, their counts, coverage of every
eligible target, and Pareto optimality over vertices and physical edges.
The compiler emits the eligible points directly under both size budgets.
The replay checks 2,440 budget combinations, all named layout sizes,
and both directions of the counted witness maps. Publication priority
for this frontier is unassessed.
[Complete frontier proof](research/ranked_choices/CliqueSixtyFrontier.lean) · [Capacity](research/ranked_choices/CliqueCapacity.lean) · [Replay](results/ranked-choice-fifteen-clique-frontier-lean.json).

## RR095. Sparse Clique frontiers and the complete count-120 case

Let `q=15*2^b` be the positive source count. Write `R=15*2^e`
for the minimum target count, with `e=b` for exact and `e=b+1`
for strict uniform recovery. Compare numbers of vertices and physical
edges over simple graphs, signed size thresholds and all admissible
strict divisors. For every `m < choose(e+4,2)`, write
`m=choose(a,2)+r` with `0<=r<a`. The least feasible order at
that edge budget is

```
n(m) = R - (2^a + 2^r - a - 2) - 1.
```

The parenthesis is the known clique capacity from RR093. In this
range the resulting order strictly exceeds `e+4`, so the colex
core fits and padding attains the bound at threshold zero. Capacity
increases strictly at every step, including a change of `a`. Hence
each sparse point is Pareto optimal. If the binomial tail on the
complete graph of order `e+4` equals `R` for some threshold, that
graph attains the vertex floor and completes the frontier.

At `e=3` the threshold is two, since `128-1-7=120`. In order of
edge counts 0 through 21 the vertex counts are

```
119 118 117 115 114 112 108 107 105 101 93 92 90 86 78 62 61 59 55 47 31 7
```

Lean proves the general comparison. The count-120 replay checks
5,280 source/tag pairs and 5,808 budget combinations. With `e=4096`
and a cap of 4,101 vertices, binary search excludes 8,402,950 sparse
edge counts in 23 capacity evaluations. This measures the cutoff
search alone. Emitting every instance can take exponential space
in `e`. Publication priority for the frontier is unassessed.
[Proof](research/ranked_choices/CliqueCompleteFrontier.lean) · [Compiler](research/ranked_choices/fifteen_clique_frontier.py) · [Replay](results/ranked-choice-fifteen-clique-frontier-lean.json).

## RR096. Fixed-prefix MaxSAT size bounds from critical assignments

Fix a bijective encoding to CNF and keep every original assignment
coordinate. Normalize the resulting clauses and keep their inclusion
minima. Require all remaining clauses, using score threshold `m` for
ordinary MaxSAT or all hard rows, zero weights and budget zero for
weighted partial MaxSAT. Strict recovery adds one independent free
variable, with divisor two. The decision view reuses the exact map.

The retained clauses simultaneously minimize row count, total literal
occurrences and maximum width among conjunctions related by single-row
subsumption in both directions after normalization. A competitor must
cover each retained clause with a subset and must itself be covered.
Incomparability forces distinct rows containing every required literal.
This also minimizes the signed width of `m` and the weighted metadata
payload `2*m+1` in the specified formats. Strict competitors add only
independent free coordinates and must add at least one.

A sufficient condition extends the comparison to all equivalent CNFs
on the same variables. For each retained clause, find an assignment
rejecting only that clause for which flipping **any one** of its
variables satisfies the entire formula. A competing clause rejecting
this assignment must contain each of those literals to permit every
repair. It therefore cannot reject a second clause's private assignment.
For unate retained formulas, start with every occurring literal true
and flip the variables of the chosen clause. Incomparability leaves
every other clause with a true literal outside that set.

Of the 512 sets of simple nontautological clauses on two bits, 311
pass the condition after reduction, including all 309 unate outputs
counted by input. Each attains the minima computed independently by
truth table. The other 201 miss at least one minimum. For example,
`(x OR y) AND (x OR NOT y)` reduces by resolution to `x` but neither
row subsumes the other.

The critical condition is sufficient but **not necessary**. On three
bits take the implications `x → y → z → x`. Only `000` and `111`
satisfy them. No equivalent clause can exclude either word, so each
useful clause needs at least two distinct variables and rejects at
most two of the six remaining words. Three rows, six occurrences
and width two are therefore simultaneous minima. A private word
violating `x → y` has `x=1,y=0`. Repair by changing `x` requires
`z=0`, while repair by changing `y` requires `z=1`.

The separate [truth-table census](research/maxsat/verify_truth_minima.py)
groups all `2^27` simple three-variable clause sets by their 15,936
inclusion-minimal families. Each family represents all choices of
its strict supersets. The checker runs the compiler on both extremes
of each group and computes the three minima independently over all
256 truth functions. Weighted by group size, 67,758,867 inputs pass
the condition, 2,048 attain all minima without it, and 66,456,813
miss at least one minimum. Reproduce this finite check with
`python -Bm np.research.maxsat.verify_truth_minima`.

No claim covers arbitrary score thresholds, soft costs,
auxiliary encodings or a change of prefix. Subsumption is standard.
Publication priority for the combined comparison is unassessed.
[Clause proof](research/maxsat/ClauseFrontier.lean) · [Endpoint proof](research/maxsat/ClauseMaxSat.lean) · [Compiler](research/maxsat/clause_frontier.py) · [Replay](results/maxsat-clause-frontier-lean.json).

## RR097. Short terminals for guarded Hamiltonian routes

The anchor-free signed exact-one terminal can feed the numbered
Hamiltonian ports directly. For a fixed live CNF let `u` count its
nonunit clauses and `p` equal one if any clause is present and
zero otherwise. The short terminal saves `2p+3u` internal bits and
`p+3u` triples relative to the pinned construction. Each internal
bit costs three vertices and six arcs. Each triple costs ten
vertices and 21 arcs. The directed savings therefore equal
`16p+39u` vertices and `33p+81u` arcs. Splitting into undirected
triples saves `48p+117u` vertices and `65p+159u` edges. These
differences compare the same CNF on both sides. Preprocessing can
save more. Both routes use the same special cases for rejection
and for the true empty input.

The row allocation lemma of RR096 now proves a lower bound for
**every nonnegative nondecreasing function of row width**, summed
over the tape. In particular it applies separately to the indicator
of width at least two and to `max(width-2,0)`. This matters because
subtracting two independently minimized size coordinates would not
give a lower bound on the number of OR gates. The retained CNF
minimizes both terms simultaneously. The exact compiler chooses
short terminals. Strict recovery adds one independent bit and has
divisor two. For decision, optional slots weakly dominate both
mandatory layouts in the two graph coordinates.

| Construction for a single three-literal clause on three variables | Vertices | Arcs | Rooted cycles |
|---|---:|---:|---:|
| Registered pinned exact | 120 | 247 | 7 |
| Short terminal exact | 65 | 133 | 7 |
| Short terminal strict | 68 | 139 | 14 |
| Optional decision | 20 | 43 | 12 |

Lean proves the bounds after a fixed exact CNF prefix, under mutual
single-clause subsumption after normalization or, given critical
words, all equivalent conjunctions on those bits. The layouts use
the specified numbered rows, the pinned or short terminal family,
optional detours for decision, and independent free tags for strict
recovery. The result transports to the registered path and spanning
walk suffixes, and to TSP order and dense integer payload separately
in each weight mode. For the example above, the zero-one TSP
payload drops from 64,621 to 18,916 bits. Changes of prefix, shared
gates, other row geometries and arbitrary encodings remain open.
Publication priority for the combined comparison is unassessed.

The focused replay audits 48 Lean declarations. It checks 62
directed graphs against the sparse Lean tapes and 102 Lean witness
round trips. The Python checks include 2,478 registered construction
profiles, 180 direct examples and all 256 subsets of the eight
signed ternary clauses in all three modes. They enumerate 2,847
complete target inventories. Another 579 exceed the inventory
caps and receive size checks and, where available, witness replay.
The verifier records 268 decision profiles with excess witnesses
and 435 positive strict profiles with exactly doubled counts.
[Construction and formulas](HAMILTONIAN.md#short-exact-one-terminals-and-optional-detours) · [Proof](research/hamiltonian_ports/TerminalRoutes.lean) · [Replay](results/terminal-hamiltonian-lean.json).

The [separate native census](research/hamiltonian_ports/verify_terminal_fibers.py)
removes the inventory cap for the ternary cube. It enumerates all
1,536 combinations of 256 clause sets, two cycle domains and three
contracts, up to 453 directed or 1,359 undirected vertices. In each
domain the totals are 1,024 exact, 2,048 strict and 6,912 optional
cycles. For a fixed assignment each of the eight rows can be absent
or visited at any true occurrence. Summing over clause subsets gives
`1*2^3*3^3*4=864` optional cycles per assignment. The checker verifies
the product separately for every satisfying assignment of each input.
On 192 of the 256 inputs, the optional fibers have unequal sizes.
This is finite evidence for the per-assignment product formula.
Reproduce with `python -Bm np.research.hamiltonian_ports.verify_terminal_fibers`.

## RR098. Counting optional Hamiltonian detours without a free bit

**Status.** Lean proves the occurrence product, the inverse maps, a
closed divisor for pairwise exactly-one inputs, and a size comparison
within the guarded layouts. Priority in the literature is unassessed.

The optional H03D and H06D graphs have one cycle per tuple of true
occurrences, one position in each input clause, for a fixed assignment.
The predecessor of each clause vertex identifies its position uniquely.
A common product of the clause counts therefore gives a recoverable
factor on the existing decision graph. With a variable product the
same maps give a weighted sum. They do not justify uniform division.

For an exactly-one block encoded by a signed row of length `k≥1` and
the pairwise exclusions, the product is `2^binom(k-1,2)`. Only pairs
of false positions have two true literals in their exclusion. For
any partition of the clause occurrences into these blocks the exponents
add, even with overlapping variables. In particular binary blocks give
exact maps and each ternary block contributes one bit of multiplicity.
The formula applies to the actual tape. Deduplicating a repeated
exclusion can change the product.

Relative to the short mandatory terminal of RR097 on the same live
tape with no empty clause, the optional graph saves `6m+39G` vertices
and `13m+79G−2u` arcs. Here `m` counts clauses, `u` counts nonunit
clauses and `G=sum(max(width−2,0))`. The bound fixes the exact CNF
prefix, guarded row geometry, admissible row comparison and graph
suffix. When the optional tape meets the counting contract, it attains
the existing decision size bound even against competitors adding
independent bits. Other prefixes and encodings remain open.

For `(x∨y)(x∨z)(y∨z)(¬x∨¬y∨¬z)`, the three weight-two assignments
give six tours. The optional graph has 41 vertices and 91 arcs. The
short mandatory graph has 104 vertices and 214 arcs at factor one,
or 107 vertices and 220 arcs with an independent bit at factor two.

The replay covers 100 assignment weights and 32 complete Lean/Python
tagged round trips. It limits executable Lean maps to 24 vertices,
extended to 42 for one variable. The native solver checks 32 additional
cycle inventories and all 512 signed ternary cube inventories. The cube
gives 13,824 tours with 384 nonuniform instances. The audit also checks
8,190 words at block widths 1 through 12 and 72 tagged round trips
through the graph suffixes, including both TSP modes. Python pattern
recognition and its bounded fallback have finite validation. The Lean
block theorem assumes the clause partition, up to row permutation.
The new component adds no cells to the route coverage tally.

[Counting proof](research/hamiltonian_ports/OptionalCount.lean) · [Block proof](research/hamiltonian_ports/OptionalBlocks.lean) · [Route bounds](research/hamiltonian_ports/OptionalRoutes.lean) · [Usage](HAMILTONIAN.md#counting-optional-detours) · [Replay](results/optional-hamiltonian-lean.json).

Reproduce with `python -Bm np.research.hamiltonian_ports.verify_optional_fibers`.

## RR099. Tight ordinary witness width for exact and strict count transfers

**Status.** Lean proves the shared capacity bound, attainment across
56 ordered pairs and the tie conditions for graph duality. The counting
argument is elementary. The reusable typed coverage and graph refinements
are recorded for comparison with prior work. Priority is unassessed.

Write n for source witness bits. Whenever some input of each width n
accepts all words, exact recovery needs at least n target bits in the
worst case. Requiring a strict integer divisor on every positive input
raises the minimum to at least n+1, even for an input-dependent divisor.
The source attaining the bound works against every competitor. The
argument also applies pointwise above half of the source capacity.

There are 59 exact plans on 56 pairs and 30 strict plans on a subset of
30 pairs. The former use at most n bits, the latter at most n+1 with
factor two. Strict plans here are comparison constructions. They leave
the production routes unchanged. For graph subset duality, tying the
order on the canonical full inputs forces the edge count and cannot
improve the signed threshold width. For Independent Set, a nonpositive
threshold and a common vertex on all edges suffice for pointwise
optimality in bits.

The audit checks 108 Lean declarations. It compares 3,689 tagged round
trips across Lean and Python. Python exhaustively checks both witness
sets for 1,086 plan instances and another 3,072 applications to the 256
signed ternary clause subsets. The graph check covers 1,539 labelled
graph, threshold and relation combinations through four vertices.
Python correspondence remains finite. The lower bound concerns the
ordinary witness dimension and leaves the encoded size and decision
contract open.

[Proof and reproduction](research/witness_width/README.md) · [Plan list and evidence](results/witness-width-lean.json).

## RR100. Repair certificates for paired coverage and three domination contracts

**Status.** Lean checks the scoped minima and witness constructions.
The paired assignment construction and triangle are standard ideas. The
repair criterion, its unate specialization and their reuse across these
suffixes are candidates for comparison with prior work. Priority is open.

On the two signed choices per variable, let every surviving clause and
every opposite-sign pair define an obligation. Keep only the minimal
supports. A unit thereby absorbs its pair. The resulting Set Cover matrix
and its Hitting Set transpose have the least number of obligations, total
incidences and maximum obligation size among matrices on the same choices
with the same coverage predicate before the budget.

The stronger result allows arbitrary rewiring that agrees only on selections
within budget. For every retained obligation exhibit a selection missing
just that obligation and a repair for each member adding only that member.
The competitor must contain distinct obligations paying at least the same
costs. Every unate tape admits these witnesses. On two variables the
65,536-matrix census found 311 of 512 tapes with certificates. These
coincide exactly with the budgeted optima in this census. The coincidence
is a finite observation. The mixed-sign formula (x ∨ y) ∧ (x ∨ ¬y) shows
why dropping the certificate hypothesis can fail.

For private domination blocks, decision admits three vertices and three
edges per bit, exact counting requires four and five, and a detached
single-pick tag adds just two vertices and one edge for strict division.
The clause costs are one vertex per retained row and one edge per literal.
On x ∨ y the three modes give 5, 3 and 6 solutions respectively.

The fixed-prefix alternatives reach 132 previously uncovered pairs.
One ternary clause takes 6 sets, 4 elements and 9 incidences via paired
coverage, versus 13, 7 and 22 through the compact graph detour. The
Python checks include 750 Lean output comparisons and 6,028 full witness
inventories. Alternative prefixes, general graph encodings and full
Python refinement remain open.

[Constructions and proof scopes](research/paired_cover/README.md) · [Verification](results/paired-cover-lean.json).

## RR101. Isolated SAT models force twice as many coverage tests as variables

**Status.** Lean proves the lower bound and matching implication-cycle
construction. It also checks a counterexample to necessity of the repair
criterion from RR100. Literature priority is unassessed.

Fix two choice slots per variable and budget n. Suppose some satisfying
assignment has no satisfying one-bit neighbor, and each variable takes
both values across the solution set. Every equivalent coverage system
on these slots needs at least 2n tests and 4n incidences. Removing each
selected slot must break two separate tests. Otherwise one alternative
slot could repair the selection, producing either a forbidden neighbor
or a selection missing a variable. No test can be charged to two removed
slots. For each n ≥ 2 a cycle of binary implications attains both bounds.
This result concerns ordinary exact choices and does not apply directly
to a formula padded with a free tag bit.

For (¬x ∨ ¬z) ∧ (¬x ∨ ¬y) ∧ (x ∨ y), a private failure cannot be
repaired in one of the required directions. Six pairwise incompatible
rejections prove the three optima anyway. The independent census finds
56 such gaps in repair coverage among 284 optimal three-variable
antichains. This resolves the apparent coincidence at two variables.

[Proof and census details](research/paired_cover/README.md#beyond-single-slot-repairs) · [Isolated assignment](research/paired_cover/IsolatedAssignment.lean) · [Implication cycle](research/paired_cover/CycleMinimum.lean) · [Packing counterexample](research/paired_cover/PackingExample.lean).

## RR102. Separation and a quantitative penalty for mixed coverage tests

**Status.** Lean checks the decomposition, its converse and the penalty.
The scope is labelled paired choices with a single summed budget.
Priority in the literature remains unassessed.

Let two independent nonempty predicates each exhaust their local
selection budget on every success. Any equivalent coverage matrix on
their combined slots can be split into equivalent local matrices.
Choose one solution per side. In each projection discard every test
already hit by the other solution, then remove all slots of the other
side. No test can survive in both projections, since the two solutions
together pass every test. Recombination gives the same successful words
at the original summed budget.

For a mixed test with a slots on one side and b on the other, the
projections save at least min(a,b) incidences. These savings add over
all tests. Hence every incidence optimum separates the components,
even when the comparison permits completely different wiring. The
two components' test counts and incidence counts add, while their
largest widths combine by maximum. Any empty factor instead makes one
empty test sufficient and optimal.

An independent Boolean tag is one application. On live inputs the
minimum test count rises by one and the minimum incidence count by two.
This proves the sharp factor-two version of RR101 for implication cycles,
with 2n + 1 tests and 4n + 2 incidences. Other symmetry codes remain open.

[Separation proof](research/paired_cover/IndependentBlocks.lean) · [Factor-two proof](research/paired_cover/FreePair.lean) · [Scope and examples](research/paired_cover/README.md#independent-components).

## RR103. A complete library of local coverage minima through three variables

**Status.** Lean checks every table and the composition theorem.
The claim concerns budgeted paired choices. Literature priority is open.

All 278 Boolean functions of zero through three variables admit one
matrix simultaneously minimizing the number of tests, total incidences
and largest test size on the prescribed slots. The search used clause
antichains and pair guards. The lower bounds allow arbitrary matrices.
The proof uses 250 repair certificates and 28 isolated assignments.
The last group includes the functions with three solutions for which
RR101 had used a separate packing certificate.

Combining these tables with RR102 gives such minima for any number of
independent blocks. The Lean compiler also accepts unate factors and
cycles of implications of arbitrary size. Python and Lean agreed on
all 278 local tables and 305 products in both orientations, including
exact counts and division by two. This strengthens the existing 83
coverage pairs. The Python detector itself has finite validation.

[Generated proofs](research/paired_cover/local_tables.py) · [Certificate checker](research/paired_cover/LocalCertificates.lean) · [Composition](research/paired_cover/ComponentCompiler.lean) · [Receipt](results/paired-cover-lean.json).

## RR104. Packing unused variables in four graph deletion reductions

**Status.** Lean checks the two size minima for a fixed tight kernel
and detached one-deletion components. Literature priority is open.

Each unused bit in 3SAT doubles the required witness inventory. A block
with r successful singleton cuts costs at least r vertices and r edges.
For FVS with r = 2 and for OCT with even r, a second obstruction forces
two more vertices and three more edges. A path with two separate
two-edge closures attains the latter bound. Factoring the product of
the radices yields matching minima for every bit count, even when
competitors choose the number of blocks and any strict integer divisor.

One free FVS bit is a useful exception to the usual size tradeoff.
The smallest exact graph addition is a diamond with four vertices and
five edges. The smallest strict addition is a square with four vertices
and four edges. Its four deletions encode the bit and a binary tag.
Two free bits use the same square exactly. The Python counting frontier
retains a strict alternative only for a saving in graph size.

The proof covers budgeted products and labelled singleton choices.
Its hypotheses include the kernel floor and simple cycle incidences.
The reduction to a flat Python graph has finite replay evidence.
The 192 affected ordered pairs share this result. They include
188 fixed prefixes and four direct 3SAT conversions.

[Constructions and formulas](research/deletion_choices/README.md) · [Lower bound](research/deletion_choices/Incidence.lean) · [Attainment](research/deletion_choices/Physical.lean) · [Count law](research/deletion_choices/CutWords.lean).

## RR105. Seven triples per exact-one clause in perfect three-dimensional matching

**Status.** Lean proves the compiler and simultaneous size minima for
independent clause tables with fixed occurrence cycles, three private
coordinates per clause and separate binary blocks for unused variables.
Literature priority remains open.

Retain the two variable-cycle coordinates of each occurrence. Give a
clause three private first coordinates 0, 1 and 2. A true literal takes
0. For the three positions in order, a false literal may take {1},
{1,2} or {2}. A matching covers 0 precisely once. Whichever position
takes 0, the other two have a unique assignment of 1 and 2. Thus the
seven triples suffice for exact counting, including signed occurrences.
With m clauses and A unused bits, each part now has 3m+2A elements
and the instance has 7m+4A triples. The registered construction has
4m+2A elements per part and 9m+4A triples.

Allow an arbitrary subset of the three coordinates for each position
and truth value. Exhausting the 2^18 tables gives 18 minimum exact
tables at cost seven. The decision minimum is also seven. Strict
uniform multiplicity first occurs at cost nine. Allow both 1 and 2
for every false literal in one clause and each matching has a binary
choice. This costs two extra triples in total for any nonempty formula.

The strict lower bound holds across the entire formula even when a
competitor chooses where to put the extra multiplicity. Suppose each
table admits some one-true pattern with a unique extension. Combining
those patterns gives a unique extension of the whole product. Thus a
strict multiplier on every independent input needs at least one table
with multiple extensions on all three accepted patterns, or a separate
component. The first costs at least two extra triples. The second costs
at least four and is necessary when m = 0. This proof excludes compilers
that exploit correlations between clauses or jointly encode unused bits.

The optional compiler fits 148 audited routes with fixed surrounding
bijections. Lean proves the witness maps for decision, exact counts and
division by two. The Python comparison covers 13,149 direct layouts
and 888 complete target inventories on the routes. Correspondence with
Python for arbitrary inputs remains open.

[Construction and independent enumeration](research/matching_choices/README.md) · [Count laws](research/matching_choices/CompactContracts.lean) · [Product minimum](research/matching_choices/CompactMinimum.lean) · [Replay](results/matching-choices-lean.json).

## RR106. When one extra triple suffices to double the matching count

**Status.** Lean proves a sharp condition for products of matching
tables on an arbitrary nonempty set of allowed one-true patterns.
Literature priority is open.

Keep the local exact-one relation at each clause and the same
unused-bit blocks. Ask for the multiplier only on patterns realized
jointly. For m > 0 clauses, the minimum clause cost
is 7m+1 if some clause always has the same true position. It is
7m+2 otherwise. The lower bound allows every solution to have any
multiplicity above one. The constructions attain a constant two.

An eight-triple table can double only one pattern because two distinct
patterns share just one port, while each needs two ports with choices.
Thus a budget of one extra triple forces a constant position across all
solutions. In the converse direction, removing one unused triple
from the nine-triple table at that position gives the desired factor.
The proof assumes the set of possible patterns. Efficient discovery
of a forced position and universal verification of the Python row
deletion remain open.

[Example and test scope](research/matching_choices/README.md#when-clauses-constrain-each-other) · [Lean proof](research/matching_choices/CompactCorrelations.lean) · [Verification](results/matching-correlations-lean.json).

## RR107. Positive exact-one guard minima with input-dependent auxiliaries

**Status.** Lean proves the lower bounds, the polarity choice and the
attaining compiler. The improvement over RR060 is that each input may
choose different auxiliary values. Literature priority remains open.

Allow either polarity on every retained input and keep the original
triples after substitution. Each remaining negative label needs its
own complement, enforced by independent positive exact-one guards.
With r mixed-sign variables, flipping every negative-only label
simultaneously minimizes the number of complement wires and guards.
For r > 0, the optimum uses r complement wires, r+1 guard triples and
two more variables. Requiring at least two guard extensions per input
costs one additional variable. A free bit achieves exactly two. With
no mixed variables the entire guard bank disappears.

Both endpoints of a complement must occur. A guard accepting the
all-zero and all-one input words has at most two data positions.
Setting every input and complement to zero and every auxiliary to one
satisfies every guard with two data positions. For a nonempty bank at
least one guard must reject this assignment, giving the extra row.
With at most two auxiliary labels such a rejecting guard admits at
most one extension on at least one of the constant words.

The optional compiler shrinks 1,440 of 4,455 test formulas. The
result applies to the final step of 49 fixed paths. Exploiting
constraints of the source formula to dispense with independent guards
is outside this comparison.

[Formulas and example](research/positive_bank/README.md) · [Guard capacity](research/positive_bank/BankCapacity.lean) · [Auxiliary minimum](research/positive_bank/BankReferences.lean) · [Attainment](research/positive_bank/BankMinimum.lean) · [Verification](results/positive-bank-lean.json).

## RR108. A joint SAT gadget size optimum equivalent to a second SAT instance

**Status.** Lean proves the split-label criterion, the size floor and
the indexed helper bijection in the stated template library. The
individual blocks already appear in the signed exact-one study.
Literature priority for the joint characterization remains open.

For SAT clauses of exactly three signed occurrences, allow the four-row
OR block with any one input occurrence negated. Alternatively also
allow the four-row block with two occurrences negated. Each uses five
private positive helpers. Apply the RR107 conversion. Its variable
and triple overheads are both strictly increasing in the number of
original labels that now appear with both signs.

A layout can confine those mixed labels to a set D precisely when
one can assign the other labels so that every clause can be completed
locally to a valid mask. Occurrences of D may choose independently
in this mask problem. With D empty the floor criterion is exactly
1-in-3SAT for the three masks and NAE-3SAT for the six masks, on the
same signed tape. This gives a direct decision reduction in each
direction. A floor certificate yields the masks in one scan. Finding
a certificate is a separate problem from emitting a chosen layout.

The compiler preserves all ordinary SAT solutions, including ones
unrelated to the layout certificate. The independent census checked
the minimum number of mixed labels on 47,905 small formulas under
each library. The numbered Python layout has finite correspondence
evidence. The result is specific to these templates and adds no
coverage to the ordered-pair total.

[Example, sizes and census](research/positive_bank/TERMINALS.md) · [Layout theorem](research/positive_bank/TerminalChoice.lean) · [Witnesses and budget](research/positive_bank/TerminalPlan.lean) · [Audit](results/terminal-orientation-lean.json).

## RR109. A directed path replaces type anchors in three CSP reductions

**Status.** Lean verifies the witness bijection and the four count minima for
fixed layers identified by strict increase. The argument is elementary.
Priority for this formulation has not been established.

Take one layer per variable or active table. Keep each incidence, add
the missing consecutive links and include all locally compatible pairs.
Every map of the path must traverse the layers in order. It is automatically
injective and induced. Consequently the same graph pair preserves counts for
homomorphism, subgraph isomorphism and induced subgraph isomorphism.
Omitting any consecutive link allows two consecutive ranks to coincide.
That proves necessity when strict increase alone must determine the layers.

For two Boolean variables constrained to agree, the path gives two maps
with size vector (3,3,6,8). The undirected clique at that size gives
twelve maps and requires division by six. The registered exact anchors
use (8,12,11,20). The path can also cost more arcs than the anchors
because consecutive nonincidences use complete products.

With uniform copies per layer, every strict layout is weakly dominated
by doubling a single layer. On unconstrained domains of sizes (2,1,5)
the resulting frontier consists of (3,2,9,14) and (3,2,10,9). Both
recover ten assignments from twenty maps. The 147 ranked applications
hold their incoming bijections fixed. Other orders and representations
remain open.

[Formulas and examples](research/layered_maps/README.md) · [Path criterion](research/layered_maps/LayerWalk.lean) · [Size comparison](research/layered_maps/LayerMinimum.lean) · [Checked cases](results/layered-maps-lean.json).

## RR110. A five-edge running OR for parsimonious SAT to 3-coloring

**Status.** Lean verifies the local vertex and edge minima, witness
maps and the aggregate bounds for independent reusable updates.
Priority for this construction and argument remains open.

Give literals colors 0 and 1 and the running OR colors 1 and 2.
Use a triangle on the literal, helper and output, connect the previous
state to the helper and pin zero to the output. Every input pair has
a unique extension. A weighted set of six forbidden colorings forces
at least five edges for any number of helpers. The argument groups
helpers by their colors in just two legal extensions.

Start at color 1, fold the tail of each clause and compare to the
complement of its first literal. This takes four private vertices for
a ternary clause. Choose the orientation of each variable once across
all clauses. Only variables requested in both polarities after the
first-literal change need a second vertex. For a single positive
ternary clause this reduces the precolored graph from 14 vertices and
24 edges to 10 vertices and 14 edges. Both give exactly seven colorings.
The labeled triangle version gives 42 and recovers seven by division.

The fixed-order minimum concerns vertices and edge requests before
deduplication. It permits arbitrary private helper counts. The different
color alphabets matter when comparing to the same-alphabet circuit
construction in [Doerner's exposition](https://jackdoerner.net/exposition/2026/05/CSAT2G3C/).
The construction and proof apply to 193 ranked routes with the incoming
bijection fixed.

[Formulas and scope](research/color_path/README.md) · [Edge bound](research/color_path/ShiftBounds.lean) · [Layout minimum](research/color_path/ShiftMinimum.lean) · [Replay](results/color-path-lean.json).

## RR111. Three literal ports separate decision and uniform coloring costs

**Status.** Lean proves the [decision minima](research/color_path/TerminalInventory.lean)
and [both counting minima](research/color_path/PackFiveMinimum.lean)
for arbitrary private graphs on three independent Boolean ports and
three pins. Each variable supplies one port in either orientation.
The kernel checks the constructions, their counts, the finite cutoff
and both remaining graph exclusions. Priority remains open.
[Scope and independent searches](research/color_path/TERMINAL.md) ·
[Audit record](results/color-terminal-lean.json).

A decision gadget needs at least four private vertices and nine edges.
One such graph has between one and five extensions on the seven accepted
words. Requiring the same positive number of extensions on every accepted
word raises the edge minimum to eleven. The four-vertex exact gadget in
RR110 attains that bound. Every four-vertex decision gadget has some
accepted word with only one extension. Thus strict uniform division
needs at least five vertices. One free color achieves five vertices and
eleven edges with divisor three. The nine-edge decision example cannot
recover counts by a fixed divisor.

The five-vertex exclusion gives a stronger separation. With private
degrees at least three and at most ten edges, every decision gadget
in this class has one positive row with at most two extensions and
another with at least three. The [packed table proof](research/color_path/PackBits.lean)
uses one bit per choice of supplied neighbors. It also checks the
four-vertex case with 614,656 choices at a time.

## RR112. When a unit clause beats a free bit on vertex count

**Candidate result.** The [choice graph compiler](research/subset_choices/README.md)
connects RR039's local OR bounds to a complete Independent Set instance.
Retain two vertices per variable and a private clique of partial
assignments per normalized clause. Require the local counts on every
Boolean word. Decision and exact both need one choice vertex per
literal. A width-d clause contributes d(d+1)/2 edges for decision and
d² for exact, including the pins to the variable pairs.

A strict count tag can come from independent local multiplicities or
a disjoint component chosen at its maximum independent set size. With
no unit clause and no empty clause, adding a single edge on two fresh
vertices minimizes both costs. If there is a unit clause, doubling
its sole choice adds just one vertex at a cost of two edges. These
are the two nondominated increments. Either construction doubles the
ordinary count. The [cloning equivalence](research/subset_choices/ChoiceUnit.lean)
also works on an arbitrary one-choice block with arbitrary conflicts
to the variable pairs.

The [audit](results/subset-choices-lean.json) includes a proof of
distinct edge counts, the competing partial-assignment graphs and
both strict witness maps. Vertex Cover and edge-incidence Set Packing
inherit the corresponding minima. Clique inherits the vertex minimum.
This is a scoped result with priority unassessed.

## RR113. Singleton and pair weights minimize compatibility edges for Clique

**Lean checked.** This separate argument uses the RR112 interface
after graph complementation. [The proof](research/subset_choices/CliqueGlobal.lean)
counts compatibility edges in the actual graph. The atlas strengthens
the same 44 Clique routes. Priority is unassessed.

Take a normalized clause of width d ≥ 1 on n ≥ d variables. Any allowed
partial assignment rejects the all-false word and thus fixes at least
one literal true. Let u count its unspecified coordinates. Let S and D
count the accepted local words of Hamming weight one and two. Its
vertex has precisely B + u neighbors in the retained variable blocks,
where B = 2n − d. The key inequality is

    B + u ≥ B S + D.

With exactly one true pin, S = 1 and D = u. With at least two true pins,
S = 0 and D ≤ 1, so B ≥ 1 suffices. This argument is independent of
the width. A separate enumeration checked all 9,330 partial assignments
rejecting zero at widths one through eight with n = d. Larger n only
increases the slack by 2(n − d)(1 − S).

Summing gives at least dB + d(d − 1)/2 edges to variable blocks for
decision. Uniform multiplicity c multiplies that bound by c. There
are at least d choices for decision and cd for uniform multiplicity,
by the singleton words. First true, with each choice copied c times
if needed, meets both bounds simultaneously. Each pair of different
clause blocks is completely joined and the variable blocks contribute
a fixed number of edges. Consequently first true simultaneously
minimizes vertices and edges for decision and exact counting in this
Clique class, even against competitors with more choices. For one
ternary clause on three variables the attained vector is (9,24).
Using any true literal would give (9,27).

For strict division, write V for the exact graph order. A free pair
adds (2, 2V) in vertices and Clique edges. Doubling a width-d clause
adds (d, d(V − d) − d(d + 1)/2). The first term in the edge difference
counts all possible links from the new choices outside their block,
and the subtracted term counts forbidden pins. For fixed local
multiplicities the preceding bounds are tight. Decreasing any local
multiplicity while retaining at least one doubled block cannot increase
either cost. Compare the free pair and all single-block doublings, then
remove dominated points. This comparison fixes a free pair for the
external tag option. For a single ternary clause at n = 3, doubling
that clause adds (3,12) while the free pair adds (2,18).

## RR114. A shortest clause determines the entire strict Clique frontier

**Candidate result, Lean checked.** In the RR113 class, the only
costs that can survive are the free pair and a single doubling of
a shortest clause. This reduces candidate selection to a pass over
the normalized widths. Priority is unassessed.

Fix the exact graph order V. For width d, the extra Clique edge
cost of a doubled block is F(d) = dV − (3d² + d)/2. Any clause of
width d requires at least d variable pairs and d choices, so 3d ≤ V.
The difference F(d) − F(d − 1) = V − 3d + 1 is strictly positive
on that range. [Lean proves monotonicity](research/subset_choices/CliqueFrontier.lean)
for all feasible widths. The bounds in RR113 handle larger local
multiplicities and noncanonical partial-assignment families.

| Shortest width | Nondominated count-doubling layouts |
|---|---|
| 1 or 2 | Duplicate one shortest clause block. |
| 3 | Use the free pair. Keep the doubled block as a lower-edge alternative exactly when V < 15. |
| 4 | Use the free pair. Keep the doubled block exactly when V < 13. |
| 5 or more, or no clauses | Use the free pair. |

At a tie, the free pair has fewer vertices. The empty-clause branch
uses the fixed impossible graph. A detached tag with t ≥ 2 vertices
must join every old vertex and therefore pays at least tV edges.
The free pair reaches the lower bound with t = 2. This also covers
larger detached tags with their own internal edges. The proof assumes
a complete join to the tag, or uniform multiplicities per clause.
Tags correlated across overlapping clauses remain outside this class.

[Proved selector](research/subset_choices/CliqueSelect.lean) ·
[Compiler and exact divisor](research/subset_choices/CliqueCompiler.lean) ·
[Tests](tests/test_clique_choices.py).

## RR115. Two optimal ways to double signed clause table counts

**Candidate result.** Lean proves the strict cost frontier for private
clause tables with fixed Boolean ports. Arity is capped at two or
three. Short clauses allow arbitrary conjunctions on those ports.
Each wider clause has a private hidden label and a binary table per
port. The proof minimizes variables, total domain values, table count,
scope incidences, tuples and tuple entries. Priority remains open.

The key lower bound allows rivals with nonuniform local fibers.
Suppose the product must have two or more extensions for every
independent combination of satisfying local words. If every star had
a word with exactly one extension, those words together would violate
the requirement. Thus at least one star must pay the full doubling
cost. This argument also covers clauses whose inputs overlap because
the condition explicitly requires independent local correctness.

A free bit costs one variable and two domain values. Doubling a
shortest wide clause of width d instead costs d domain values and
H(d) extra tuples, where H(d) = d² + d(d−1)/2. Each tuple contains
two entries. The other coordinates are unchanged. Both constructions
give exactly twice the ordinary count. With no wide clause only the
free bit remains. Correlated tags and different helper architectures
are outside this result.

For one ternary clause the binary compiler reduces the registered
composition from five to four variables and from 15 to 12 tuples
with the same seven solutions. The finite target illustrates the
limit of the comparison. A helper-free table takes 21 tuple entries
and the registered circuit takes 18 using an extra variable.

[Scope and formulas](research/finite_tables/compiled/README.md) ·
[Product lower bound](research/finite_tables/compiled/TableMinimum.lean) ·
[Strict selector](research/finite_tables/compiled/TableFrontier.lean) ·
[Typed count laws](research/finite_tables/compiled/TableCompiler.lean).

## RR116. Simultaneous size minima for equivalent binary forest tables

**Candidate result.** On a satisfiable binary forest, keep the same
variables and allow any conjunction of positive tables on subsets of
the original scopes. Require equality of complete assignment sets.
Lean proves that pruning unsupported rows and values and deleting
vacuous tables minimizes variables, total domain values, table count,
scope incidences, tuples and tuple entries simultaneously. A detached
component with at least two solutions costs at least one variable and
two values. A free bit attains this bound and doubles the count.

Every surviving value and pair extends to a solution. This alone
forces every competing representation to keep those values and
accept the surviving rows. For each missing pair on surviving values,
place the pair at the root and grow consistent rows on the other
edges. Every other edge sees a row that occurs in a genuine solution.
Only a test on the root edge can reject this assignment. Unary tests
cannot distinguish the missing pair, so a full binary table is necessary
and it must pay for every surviving pair.

The [acyclic consistency theorem](https://s3.us.cloud-object-storage.appdomain.cloud/res-files/500-jacm83a.pdf#page=8)
and [tuple extension criterion](https://arxiv.org/abs/1103.1604v6) are
established background. The candidate contribution is the six size
bounds under the specified comparison, including the independent tag.
Publication priority is open. The stronger argument requires a solution
and the forest ordering. The tests include cyclic counterexamples.

[Scope, example and formulas](research/finite_tables/support/README.md) ·
[Forest extension](research/finite_tables/support/SupportForest.lean) ·
[Size lower bounds](research/finite_tables/support/SupportEquivalent.lean) ·
[Replay](results/table-support-lean.json).

## RR117. Three-port Exact Cover minima and a strict multiplier lower bound

**Candidate result.** Lean proves the following simultaneous minima
for a ternary OR at an indexed Exact Cover interface. Keep paired input
rows. Each input has a designated element with one input contact and
at least two helper contacts. Additional elements have at least three
contacts. Rows and elements are private to the clause apart from the
input rows. The strict lower bound allows any constant factor above one.

| Contract on one clause | Helper rows | Elements | Incidences |
| --- | ---: | ---: | ---: |
| Decision | 4 | 3 | 9 |
| Exact | 5 | 4 | 12 |
| Strict uniform division | 6 | 4 | 12 |

With at most five helpers, uniform multiplicity forces two covers
of one input to differ on a single row. Linearity makes that row
independently switchable in every cover. Deleting it would give a
four-helper exact representation. The proof excludes such a
representation by extending three corners of a square of input
and helper words to its fourth corner. Across independent clauses,
one free row suffices for the entire formula.

[Pottonen, §4.1](https://pottonen.kapsi.fi/di.pdf#page=36) already gives
a parsimonious occurrence-subset construction. The three-element
decision pattern also appears in [Bura, Proposition 4.1](https://arxiv.org/pdf/1808.02821v6#page=9)
and RR058. The candidate contribution concerns the size and uniform
multiplicity bounds for positive incidence matrices, including tests
of arbitrary higher degree. The signed exact-one comparison in RR058
permits other helper polarities and has separate obligations. Publication
priority remains open.

[Compiler and formulas](research/exact_cover_columns/tiles/README.md) ·
[Four-row obstruction](research/exact_cover_columns/tiles/TileFour.lean) ·
[Strict lower bound](research/exact_cover_columns/tiles/TileStrict.lean) ·
[Assembly and minima](research/exact_cover_columns/tiles/TileMinimum.lean) ·
[Membership and attainment](research/exact_cover_columns/tiles/TileRealize.lean).

## RR118. Sharp rank-dependent incidence weights for Steiner trees

Keep the indexed Exact Cover graph of RR053 with root weights equal
to row sizes. Let the incidence cost and budget depend on both universe
size $u$ and maximum row size $d$. On inputs covering the universe
the minimum exact penalty is $d$, with minimum budget $u(d+1)$.
Decision has the same minima for $1<d<u$. At the other ranks it admits
zero penalty and budget $u$. Missing elements allow immediate rejection.

A disjoint partition fixes the multiplicity on the entire parameter
profile. Adding one extra incidence then produces a tree outside the
cover image for every smaller penalty. This excludes even arbitrary
witness permutations with a fixed divisor and independent tags.
Strict division in this class needs an additional binary choice on
profiles admitting covers. A single optional empty row attains it.
RR053's one-element codec uses a more detailed, instance-dependent
divisor and remains useful.

The known overlapping-pairs obstruction (P136) and the $d+1$ correction
(P137) are prior work. The candidate contribution is the threshold,
its decision exceptions and the profile-wide counting lower bound.
Publication priority remains open. The proof leaves the prior route
fixed for all 49 incoming pairs. [Formulas and proof](research/steiner/rank/README.md)
· [Lean audit and exhaustive mask tests](results/steiner-rank-lean.json).

## RR119. Three-row NAE identities for arbitrary private states

Every three-row signed NAE gadget projecting ternary OR with a retained
reference satisfies $N_i+N_j=N_k$ for some three positive boundary
words. Here $N_x$ counts the extensions of word $x$. The identity
holds on each private state and survives summation. Uniform positive
counts would force $2q=q$. The argument even allows a private literal
to read an arbitrary Boolean function of the shared hidden state when
uniformity is required on all fourteen nonconstant boundary words.

The proof reduces to sixteen response families. Of their 816 unordered
triples, 746 miss a required input and 70 have an additive identity.
Lean checks the masks, classification, equations and passage to any
finite helper count. A complement argument covers pinned counts and
raw multiplicities for ordinary signed literals.

P130 gives the four-row construction. RR056 includes a finite-support
exclusion. The candidate contribution is the pointwise identity and
the stronger model of private signals. P138 provides background on
gadget signatures. Publication priority remains open. The
[formula theorem](research/nae_reverse/fibers/README.md) fixes the
prefix of clauses wider than three and applies to 48 incoming paths.
[Kernel and Python audit](results/nae-fibers-lean.json).

## RR120. Two extra NAE triples for uniform counting at every width

For $k≥3$ distinct retained inputs and one reference, the decision
minimum is $k-1$ signed NAE triples. Any positive uniform count
requires **at least $k+1$ triples**. This improves the $k$ lower bound
in RR057 without fixing a chain, helper budget or decomposition of
the isolated clause. Both the pinned and raw interpretations are
covered. Raw multiplicities must be even.

Maximize the number of two-port rows whose signed inputs differ.
Use one parity or coordinate check per row. Fewer rows than boundary
bits give a nonzero direction by pigeonhole. On the resulting subcube
a central word accepts every private state accepted at any other
word. Equality of positive counts would make every central witness
pass even after setting two moved ports to falsify one row. Two spare
ports let this word stay mixed. This explains the threshold $k≥3$.

The lower bound is tight if the private alphabet may consist of
exactly the mixed boundary words. Ordinary Boolean helpers cannot
assume this restriction for free. Width three is sharp by P130 and
RR119. At width four the range here is five through seven triples.
The candidate contribution is the all-width lower bound and its
direction argument. Publication priority remains open.

[Proof, sharpness and limits](research/nae_reverse/width/README.md)
· [Lean audit and cross-language replay](results/nae-width-lean.json).

## RR121. Reusing the NAE phase and pricing shared complement constraints

The signed-to-positive compiler can use the existing opposite phase
vertex for the first label and invert every variable used only
negatively. A common color change keeps the first coordinate pinned
when necessary. With $r$ mixed labels other than the first, $c$
retained rows and $u$ binary rows missing the first, the active
layout has $n+r+4$ labels and $9+2r+c+u$ simple triples.

For an independent complement bank the $2r$ rows are sharp, even
with shared helpers and rows touching different pairs. One valid
word suffices. Flipping either endpoint of each pair must falsify a
different triple. P139 gives the critical-edge observation. The
candidate contribution is its application to shared complement
constraints and the resulting count-preserving layout. Publication
priority is open. The whole formula comparison fixes the orientation,
five-label header and separate indexed tests.

The [compiler and proof](research/nae_reverse/aliases/README.md)
save 613 labels and 985 triples in aggregate over 479 test inputs
relative to the earlier compact phase-pair version. The
[audit](results/nae-aliases-lean.json) compares both witness maps
in Lean and Python. Only the direct signed-to-positive path preserves
raw counts one for one among these 49 new pairs.

## RR122. Private four-cycles for exact signed unit contacts in Max Cut

The [atlas implementation](research/atlas/terminal.py) replaces a priority
depending on the whole soft score with a local two-edge loss. For a fixed
signed polynomial, let U count unit contacts and D count distinct positive
pairs. Use one direct edge per positive pair. Each of the U − D other units
uses a clone and two private internal vertices, with four enforcement edges
and one soft edge. A wrong clone loses at least two edges and can gain only
one. The correct polarity has a unique maximizing extension.

[Lean](research/atlas/Scopes.lean) checks the local truth table, equality
condition for a sum, parity-path cost inequality and contact accounting.
The [scope argument](research/atlas/README.md) requires private paths,
simple graphs and strict local dominance. The two-literal example goes
from 182 vertices and 299 edges to 28 and 43, with three canonical cuts
under both exact constructions. The atlas indexes 49 fixed-prefix clients.
**December 15 extension.** [The private-guard bound](research/atlas/square/README.md)
now permits every simple graph on the two terminals and private helpers,
including non-path layouts. Even allowing multiple optimal helper words,
the endpoint degree argument and the wrong-terminal test force four
guard edges and two helpers. The [Lean compiler](research/atlas/square/SquareCut.lean)
constructs the graph and proves both inverse maps and count equality.
[Feasibility and both size minima](research/atlas/square/SquareMinimum.lean)
include the unit and contradiction branches. The 49 clients share this
final stage. Python refinement for all inputs, shared enforcement networks
and prior-art comparison remain open. Novelty is unestablished.

## RR123. Variable-palette coloring as a raw counting target

The [raw count analysis](PARSIMONY_LIMITS.md#all-193-raw-gaps-in-the-selected-fifty)
classifies the remaining 193 cells. A single isolated vertex realizes any
count with a suitable palette. The relevant constraint is the ease of
reading odd counts, since a graph with an edge has even count. Padding a
SAT count m to 1 + 2m therefore makes 46 exact routes at least as hard
as polynomial-time SAT counting. For the two NAE sources, detecting a
count of exactly two suffices to decide SAT after a known phase factor.
These are conditional implications. The [Lean lemmas](research/atlas/RawCounts.lean)
cover the involutions and arithmetic. The argument uses elementary symmetry
and padding. A literature comparison and any novelty claim remain open.

## RR124. Recovering a SAT count from adaptively chosen palette queries

The [adaptive readout](PARSIMONY_LIMITS.md#recovering-the-full-sat-count-through-the-nae-factor)
strengthens RR123 for both raw NAE sources. Even a factor-two SAT prefix
would suffice for polynomial-time SAT counting given an exact map to
ordinary labeled Graph Coloring. The offset M − r makes the next odd
divisor coprime to the current modulus M. The palette size alone reveals
the next digit. At most n + 1 queries suffice for n SAT variables.

[Lean](research/atlas/RawCounts.lean) proves palette divisibility and
the arithmetic invariant. The [conditional algorithm](research/atlas/raw.py)
and [tests](tests/test_route_portfolio.py) cover the padding and reconstruction.
The full complexity argument is on paper. This is a conditional obstruction
and a candidate for prior-art review. Novelty is unestablished.

## RR125. Finding soft parity observations at an affine circuit boundary

The [native proposal](native_sat/affine.cpp) and [Python prototype](preprocessing/affine.py)
use the sign of a single crossing binary clause to propose a soft equation.
Restricting to low-incidence leaves of the candidate XOR network helps
distinguish observations from running sums. A sampled independent subsystem
gives a tentative word. Only a complete model of the original CNF can win.
The candidate for prior-art review is this recognition and ranking rule.
Parity learning, GF(2) elimination and information-set sampling have existing
literature, including the [original benchmark problem](https://www.cis.upenn.edu/~mkearns/papers/CrawfordKearnsSchapire.pdf).

At two seconds the rule produced ten checked PAR32 models where the two
CaDiCaL 3.1.0 controls timed out. On eighteen held-out seeds of a second
encoding, Atlas returned sixteen checked models and the reference CLI six.
There was no solve-count gain on the [twelve modern pilot cases](results/atlas-sat-main2025.json).
See [measurements and limitations](native_sat/README.md), [generated cases](testing/solver_cases.py)
and [audit plan](native_sat/AUDIT.md). Independent replication, a genuinely
unseen generator, individual ablations and prior-art review remain open.

## RR126. Subset RUP certificates from recovered signed Hall deficits

The [domain pass](native_sat/domains.cpp) extracts disjoint clauses and
partitions signed literals into columns justified by explicit binary mutexes.
A failed augmentation supplies a deficient subproblem. Reuse earlier
subset blockers to emit RUP over the original variables. A complete
(n + 1)-by-n rectangle uses n × 2^(n−1) + 1 additions, including the empty
clause. The [derivation](native_sat/README.md#a-checkable-hall-certificate)
also allows missing choices. DRAT-trim checked the five SATLIB PHOLE traces
and their signed relabelings. The [small independent tests](tests/test_native_sat.py)
check each step and a one-edge deletion restoring a model.

This is a candidate implementation idea for arbitrary recovered deficits.
The method remains exponential and deliberately bounded. No shortest-proof
or novelty claim is established. Compare [published pigeonhole work](https://arxiv.org/abs/2207.11284).
The separate [Tseitin experiment](results/atlas-sat-parity-graph.json)
uses the classical parity criterion and a custom checker.

## RR127. Short cycles and local LRAT hints for closed parity components

The [native graph pass](native_sat/parity.cpp) searches for a closed
odd-charge component of equations of arity at most three. It alternates
low-degree merges with rotations on a cycle found by stopping breadth-first
search at its first non-tree edge. A fresh XOR gate on two off-cycle edges
shortens the cycle. Four gate clauses and eight local RUP additions suffice
per rotation. The [argument](native_sat/PROOFS.md#scope-of-the-bound)
gives O(V log(V+1)) proof additions on V selected equations. Search time,
proof bytes and checking time are distinct quantities.

This is an implementation and bound to compare against prior work.
[Factoring Learned Clauses, section 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/html/LIPIcs.SAT.2026.28/LIPIcs.SAT.2026.28.html)
already describes cycle elimination via split, merge and collapse.
[Parity reordering](https://www.cs.cmu.edu/~mheule/publications/SAT2020-XOR.pdf)
also predates this work. The local scheduling and proof emission strategy
remain candidates for prior-art review. No novelty or optimality is established.

On the [known 2025 pilot timeout](results/atlas-sat-v02-main2025.json)
with 100,000 equations, the native run used 697,507 rotations and
8,770,080 proof additions. Generation including process startup and I/O
took 3.980 s. The separate pinned LRAT checker verified the 630,386,223-byte
proof in 40.084 s. The five-second limit applied to generation. This input
motivated development. Independent evaluation on new families remains open.

### Follow-up on RR125 and RR126

The [affine pass](native_sat/affine.cpp) now distinguishes pure crossing
literals from mixed ripple-counter signals and ranks tentative assignments
per component. It can submit phases without changing the clause set.
The [Hall extension pass](native_sat/hall.cpp) adapts
[Grosof, Zhang and Heule](https://arxiv.org/abs/2207.11284) to signed
rectangles with missing cells, using the original binary exclusions and
small groups for LRAT replay. At ten columns the grouped proof has 2,092
additions versus 5,121 for the original subset proof. This supersedes
the old size cap where the new method applies. See [derivation and scope](native_sat/PROOFS.md)
and [checked controls](results/atlas-sat-v02-controls.json).

## RR128. Pairing repeated parity incidences for the RR127 proof emitter

The optional [native parity-core path](native_sat/parity.cpp) extracts a
contradictory dependency by sparse elimination and verifies its original
incidences. A variable of degree d in the dependency occurs an even number
of times. Keep its first pair, then introduce one equality alias per
additional pair. This leaves every edge at degree two in the selected
equations, so RR127 can certify an odd component.

With C aliases the preparation takes exactly two RAT additions per alias
and one RUP addition per forbidden mask of each touched equation. Several
replacements in a clause share the same RUP step. For arity at most three
the total is at most 10C. [Proof and limits](native_sat/PROOFS.md#pairing-a-linear-contradiction).
On a 50-row signed cycle with a shared hub the two checkers accepted
24 aliases, 240 preparatory additions and 760 total additions in the
tested order. [Regression tests](tests/test_native_sat.py) also compare
small systems with exhaustive assignments. The contribution to investigate
is the proof construction and accounting. Gaussian elimination and
extension variables are established methods. Priority and optimality
remain unexamined.

## RR129. A model partition of the signed double-edge assignment encoding

The [graph census](results/atlas-graph-incidence.json) covered both
`graph-isomorphism` inputs in the retired blind25 panel. Neither contains
explicit parity gates of arity one through three. In both, flipping a
consistent set of variable signs makes every long clause positive and
every binary clause negative. Such binary clauses cannot supply opposite
sign masks on one support. There are no unit or ternary clauses.

The shuffled CFI input `0ed8c06438673f179985a79b9d6a9fe4` contains 128
long clauses of width 128 and 15,027,200 binary exclusions. Treat each
long clause as a vertex. Each of the 8,192 variables occurs in exactly
two distinct long clauses. Joining them yields a connected bipartite graph
with 64 vertices per side, 4,096 distinct pairs and multiplicity two at
every pair. Among same-row pairs of literals, all 8,192 missing exclusions
counted with row multiplicity are parallel edges. Every pair of different
neighbors has all its cross exclusions.

**Count identity.** For a signed instance satisfying these guards on a
doubled complete bipartite graph of order k per side, let Fπ be the 2-CNF
on the 2k variables of a perfect matching π. For each matched cell keep
the disjunction of its two literals. Retain the binary exclusions between
selected variables and put all other oriented literals false. Then

```text
#SAT(F) = sum over permutations π of #2SAT(Fπ).
```

In any original model, each long clause must have at least one active
neighbor and the cross exclusions allow only one. A true literal covers
both its endpoints, so the active neighbor choices form a unique perfect
matching. Restriction gives a model of its Fπ. Conversely the selected
cell disjunctions cover every long clause, and setting every unselected
oriented literal false satisfies all omitted exclusions. These two maps
are mutual inverses. Both literals of a selected pair may be true if
the exclusions permit it. Choosing a representative would lose models.

For bπ distinct retained exclusions, Fπ has 2k variables, k + bπ clauses
and 2(k + bπ) literal occurrences. A self-exclusion is stored as a repeated
literal. The [guarded implementation](preprocessing/double_matching.py)
recognized the CFI file and rejected the other input. The first matching
in recovered row order gave [128 variables and 3,360 clauses](results/atlas-double-matching.json).
[Tests](tests/test_double_matching.py) exhaust all 256 optional cross-edge
exclusion masks on a signed doubled K₂,₂ and compare all 256 original
assignments per mask with the disjoint union of both fibers. Without
optional exclusions the count is 18. Extra tests cover self-exclusion,
missing guards and model round trips.

This is a candidate transfer from assignment and matching to SAT.
The identity does not eliminate the k! possible matchings. A single
2-SAT decision or refutation leaves the other fibers unresolved. Neither
a proof of the whole CFI instance nor a novelty claim follows. A possible
next test is to extract incompatible partial matchings from failed 2-SAT
implication paths and check their explanations against original clauses.

With the locked CNFs locally available, rerun `python -B -m np.tools.atlas_parity_census`
and `python -B -m np.tools.check_double_matching`. Both server passes used
one low-priority core and a 1 GiB memory cap.

## RR130. A width-four RUP refutation of the shuffled CFI instance from RR129

The [standalone study](research/neon/CFI_SUPPORT.md) closes the original
15,027,328-clause instance `0ed8c06438673f179985a79b9d6a9fe4` with
**86,981 RUP additions of width at most four**. The pinned LRAT checker
accepted the [compressed certificate](research/neon/cfi_original.lrat.xz)
after decompression against the original CNF. Both generators produce
identical bytes. This is an upper bound on added width and proof length
for one known instance. Priority, optimality and general performance
remain open.

All disjoint cell pairs have either all four exclusions or none. Within
a cell both literals are free to be true. The raw unary and pair support
tests make no progress. Conditioning on a cell and checking a necessary
perfect matching instead removes 3,840 of 4,096 cells over three rounds.
From that residual either another pair pass followed by unary pruning or
an independently checked sum of twelve implied parity equations suffices.

A more direct proof conditions on a root cell first. For each choice,
search for an uncovered row whose children can all be refuted at bounded
depth. The two literals of each cell share the search tree. Expand each
separately in the trace, citing 128 individual reasons and one original
long clause per step. No intermediate Hall or parity certificates, fresh
variables, or trusted preprocessing are needed for replay.

The [C++ prototype](research/neon/cfi_rup.cpp) ran in a median 1.978 s
with a further 3.975 s for verification in three [same-input repetitions](research/neon/cfi_bench.json).
It is a standalone refuter outside Atlas. The benchmark was already known
during development. The original blind scores remain unchanged.

## RR131. Signed conditional support with selective LRAT premise recovery

The [generalized prototype](research/neon/SUPPORT.md) reproduces RR130's
exact proof without assuming a doubled bipartite graph. It shares search
only across literals with matching signed exclusions and row incidence,
expands their proof obligations separately, and retrieves just the 659,536
binary IDs cited from 15,027,200 exclusions. Peak generator RSS fell from
135.4 MiB to 24 MiB. The new run took 2.509 seconds plus 4.006 seconds
for independent replay. The specialized generator was faster.

On the [52 retired inputs](research/neon/support_census.json), 30 other
instances yielded independently checked partial proofs. The second GI
instance supplied 6,648 units and 14,511 binary additions without closing
the root. The [paired follow-up](research/neon/support_pairs.json) tests
whether passing proved clauses to CaDiCaL helps. The method stays opt-in.
This is a candidate engineering result. The underlying filtering and
resolution ideas have substantial prior art, and a general speedup remains
unestablished.

## RR132. Conditional support exposes a ten-equation parity refutation in crafted GI

The [case study](research/neon/CRAFTED_GI.md) closes the remaining GI
input from RR131, `6ff70a3aaf261b35b0b072f454a756be`. The
[compressed LRAT proof](research/neon/crafted_original.lrat.xz) has
105,997 RUP additions of width at most 14 with no new variables.
Independent replay against all 11,133,828 original clauses succeeded.
The [revised routing measurements](research/neon/support_routing.json)
give median generation and checking times of 2.722 and 2.378 seconds.

Unary support leaves 35,400 choices. Eight failed assumptions plus
propagation leave 10,480. Independently, alternating perfect-matching
filtering and unary propagation produces the identical signed set. The
proof uses the failed assumptions. Thirty binary coordinates expose ten
distinct six-bit parity equations. Every coordinate occurs twice and the
right-hand sides sum to one modulo two. The last nine merges use 72,735
ordinary RUP additions.

This is a candidate engineering result on a known input. Novelty,
optimality, and general performance remain open. The routing rule was
revised after two false activations on this panel. The separate
[units-only CDCL comparison](research/neon/support_unit_pairs.json)
recovered a previously lost seed but added no solves over baseline.

## RR133. Compiling projected parity tables into a cubic LRAT refutation

The [native compiler](native_sat/PROOFS.md#projected-parity-tables) turns the
RR132 projection into ternary gates, then hands a dependency to RR127 or
RR128. For a table on d ≥ 3 coordinates, splitting needs d−3 new variables,
d−2 ternary equations and exactly 4(d−3) + 2^d − 8 additions. The
[Lean proof](formal/NPFormal/ProjectedParity.lean) covers the signed truth
values, the unique extension, enumeration of forbidden points and the
addition recurrence. The separate LRAT check covers an emitted proof.

On the [crafted GI case](benchmarks/atlas04/README.md#what-changed-in-04)
the prefix is byte-identical through addition 33,262. Splitting costs
680 additions. Contraction costs 612. The [extended proof](benchmarks/atlas04/crafted_extension.lrat.xz)
uses 34,554 additions at width at most six, compared with RR132's
105,997 at width at most fourteen. This reduction in length uses 68 fresh
variables. Both versions remain available. Synthetic six-regular cores
through 64 equations also pass independent replay.

This is a candidate engineering result on a known input. The implementation
retains a bounded projection search and a width-eight cap. Table materialization
is exponential in arity. We have no proof of optimality, priority or a
general bound for graph isomorphism. The [frozen five-engine evaluation](benchmarks/atlas04/RESULTS.md)
separates the two known GI improvements from performance on other families.

## RR134. Recovering a full-rank system and counting its original preimages

On retired GBD `b5431f41e3264c64508c30da215c69c6`, the [table
scanner](native_sat/tables.cpp) recovers 250 Boolean coordinates from
352 variables. None of the 250 local tables is an ordinary XOR equation
on its raw literals. The compressed system has rank 250. The [independent
count check](benchmarks/atlas05/count.py) finds 190 singleton preimages
and 60 preimages of size three. The original CNF therefore has exactly
**3^60 satisfying assignments**. [Lean](formal/NPFormal/BlockMultiplicity.lean)
proves the product rule conditional on injectivity and correct centering.
The [benchmark authors](https://www.cs.helsinki.fi/u/mjarvisa/papers/hjkn.sat05benchmarks.pdf)
describe the AND substitution. The engineering result is automatic recovery
from shuffled signed tables, with a checked original witness and count.
It does not establish a uniform multiplicity for general nonlinear substitution.

## RR135. Demand-driven LRAT lifting of XOR-substituted predecessor rows

The [order compiler](native_sat/order.cpp) refutes retired GBD
`22c8d6aa86d51e15ef5ab37479eda22b`. It locates 1,560 XOR coordinates
and 40 predecessor rows, reconstructs needed clauses by splitting on
their preimages and eliminates rows by RUP. The [LRAT trace](benchmarks/atlas05/certificates/ordering-principle-xor.lrat.xz)
has 16,732 additions against 477,680 original clauses. The grouped
frontend and the ordinary unordered path generate byte-identical proofs.

## RR136. A sparse Hall proof for two-incidence choice encodings

On retired GBD `45742d067cc851edc1201d8a02586eac`, an alternating
search finds 199 rows with 198 possible columns. Eliminating occupied
pivots creates new cells only on crossed neighborhoods. The resulting
[LRAT proof](benchmarks/atlas05/certificates/mutilated-chessboard.lrat.xz)
uses 69,054 additions. This extends the implementation's former 64-column
ceiling for eligible sparse rectangles. [Proof details and prior work](native_sat/PROOFS.md#table-and-incidence-proofs)
describe the new path.

RR134–136 are reproducible observations on selected development inputs.
We make no priority, optimality or competition ranking claim. The
[matched controls](benchmarks/atlas05/README.md#separating-the-pause-from-inference)
also explain why two earlier CDCL wins should be separated from structural
inference. The pause-only variant reproduced the conflict and decision
counts of the delayed-scan solver on all five swings.

## RR137. Signed row swaps composed with Hall refutations

On two retired Main 2025 inputs, a perfect matching of binary exclusions
between two rows proposes an involution even when individual choices
use opposite signs. The compiler checks every affected clause before
deriving one ordering comparison in fresh coordinates. For support s
and t affected clauses the [specific construction](native_sat/rewrite/README.md)
uses s+1 fresh variables and 4s+2t+5 LRAT additions. These are exact
implementation counts. Minimality is open.

The [joined certificates](benchmarks/atlas06/certificates/index.json)
for FPGA routing and pigeonhole use 469 and 1,419 prefix additions
respectively, followed by Hall refutations. Both replay against the
original CNFs. [Lean](formal/NPFormal/CertifiedRewrite.lean) checks
the semantic implication assuming symmetry, the gate definitions and
the separate BVA projection and double-extension condition.

The result is a reproducible integration experiment. Symmetry breaking
in DRAT and structural BVA have [prior work](native_sat/rewrite/README.md).
These cases already had direct proofs. Neither external rewrite increased
the verified solve count in the [paired comparison](benchmarks/atlas06/README.md).
There is no claim of algorithmic priority or a solver speedup.

## RR138. A checked 50-block sort for relativized pigeonhole

On retired GBD `cb950b9accfb53eb98f77b0f995ac0ae`, expanding a signed
choice clause along its binary neighbors exposed 50 disjoint blocks of
ten variables. We checked all 1,225 transpositions. The
[min-extraction compiler](native_sat/rewrite/CHAIN.md) transports earlier
lower bounds using conditional and conjunctive suffix witnesses. The
seed-0 LRAT prefix has 1,654,295 additions and the CDCL suffix adds 354.
All three CaDiCaL seeds verified, with median solve and assembly time
1.186 seconds and separate replay time 1.307 seconds. Each stock,
relabel-only and single-comparison control timed out at ten seconds on
that input. The Kissat chain exceeded the DRAT checker budget.

An [additional control](benchmarks/atlas07/README.md#why-the-first-bit-matters)
kept only the 49 first-bit comparisons after the full prefix. Those alone
sufficed on all three seeds. Matching all 5,705 input clauses explains
why ordering the activation flags makes a split at the fifth flag enough
to expose a five-into-four pigeonhole contradiction in either branch.
This is a candidate for a shorter certificate. The minimum is unknown.

The [Lean module](formal/NPFormal/LexSelection.lean) checks selector and
order semantics, transitive witnesses, min-extraction and uniqueness of
the sorted representative conditional on permutation symmetry. Sorting
networks for symmetry proofs have [prior work](https://www.cs.cmu.edu/~mheule/publications/sbp.pdf).
The result here concerns this implementation and experiment on selected
inputs. It establishes neither priority nor performance on unseen families.

## RR139. Partial signed block sorting on held-out clique formulas

The [adaptive compiler](native_sat/rewrite/CHAIN.md#adaptive-partial-selection)
compares w signed coordinates while transporting all r coordinates of
each verified block. After p passes, p−1 adjacent comparisons and k−p
star bounds suffice. [Lean](formal/NPFormal/PartialSelection.lean)
checks this order invariant, lifts equal-key permutations to whole
payloads, and proves satisfiability preservation assuming symmetry and
the exchange count pk − p(p+1)/2. This does not imply parsimony.

On the retired RR138 case the 50-block plan used w = 1 and p = 6.
The [replayable certificate](benchmarks/atlas08/README.md#development-experiment)
uses 262,411 prefix additions, down from 1,654,295. Shorter plans also
verified. No minimum or algorithmic priority is claimed.

On held-out GBD `15456f0d13b26f0b4b21525ef7d0d711` the automatic policy
chose two full-width passes on ten 45-bit blocks. Atlas proved UNSAT in
0.403 s plus 0.239 s for LRAT replay. Stock CaDiCaL timed out at 60 s.
Kissat and AE also solved the case. In a separate [paired control](benchmarks/atlas08/control.json)
all three ordered runs verified and all three runs with identical
remapping and only the order clauses removed timed out in ten seconds.
This gives evidence for an effect of partial ordering on a second family.
The existing detector proposed the group.

Across [44 Main 2026 cases](benchmarks/atlas08/RESULTS.md), Atlas verified
8, CaDiCaL 5, Kissat 9 and AE 10. Only Atlas solved the selected Lights
Out and Sudoku PHP cases. These came from earlier parity and Hall
paths. Only one adaptive rewrite fired. The panel is now retired.

## RR140. Reversing OR substitution into a checkable parity refutation

On the retired `or_randxor` input, the [OR projection](native_sat/or_parity.cpp)
recovers 572 signed pairs and 600 ternary equations. It checks every
source branch and uses three definition clauses per pair plus 22 or 16
additions per even or odd forbidden table. The 13,158-addition prefix
feeds a 190-equation contradiction to the projected parity compiler.
The [full LRAT proof record](benchmarks/atlas09/replay0.json) used 18,916
additions and 856,585 bytes. It regenerated byte for byte. The measured
solver time was 25.7 ms and verification took another 20.2 ms. The
corrected CaDiCaL factor run took 18.441 s including output conversion.

The [Lean module](formal/NPFormal/OrProjection.lean) checks the local
OR semantics, arbitrary negative-branch collapse and tree counts.
The closed form concerns this compiler. No priority or minimality claim
is made for definitional extension, substitution or elimination.

## RR141. Recovering two finite-field model spaces on retired inputs

The [independent count](benchmarks/atlas09/structure.py) on
`binary-tree-parity` checks all 165 shortened tables by subsumption.
Rank 1,019 leaves four bits. Exactly one of the 16 candidates satisfies
all 4,088 clauses. On `linear-equations`, 400 one-hot triples and 360
four-coordinate affine constraints over GF(3) give exactly 3^40 models.
All forbidden tuples, choice rows and exclusions are accounted for.
The [native model search](native_sat/field.cpp) returns checked SAT
witnesses and makes no counting or UNSAT inference from partial patterns.

These two instances account for both additional solves in the
[0.9 regression](benchmarks/atlas09/README.md) with AE-Kissat-MAB,
14/44 versus 12/44 for the same fallback with 0.8. The OR lift also
reduced proof cost on a case AE already solved. These are implementation
and benchmark findings. The panel was used in development.

## RR142. Conditional covers for nested switch chains

On the retired Main 2026 equivalence-chain principle, one common outer
choice must survive while every middle bin retains some inner witness.
A local switch can depend on that witness, an incoming middle switch must
work for the entire source bin, and an outer switch must move all bins
together. Branching only at the last kind of transition and merging
equal images gives a small extended-resolution refutation. Only coverage
and the incoming and shared implications enter the argument.

The [independent reconstruction](benchmarks/atlas10/cover.py) matches
the full multiset of 111,923 clauses on 18,718 variables. The [trace
audit](benchmarks/atlas10/cover.json) finds zero binary input hints despite
58,653 binary exclusions. For the complete k-way, d-round shape the
[compiler](native_sat/flow.cpp) emits 3k^2 + 8k + 6 +
(d-1)(3k^3 + 8k^2 + 2k + 3) additions and 1 + k + (d-1)(k^2 + k)
fresh variables. The [Lean proof](formal/NPFormal/ChoiceCover.lean)
checks the invariant, the guard conditions and the arithmetic recurrences.
The [derivation](native_sat/PROOFS.md#exact-cascade-counts) spells out
the shape assumptions. These are counts of the unsliced trace.

At k=d=7, 8,837 additions and 344 fresh variables suffice. The timed
development run took 47 ms, with 43 ms for LRAT replay. Keeping every
definition and slicing away unused RUP steps separately gave 7,864
additions and reduced maximum added width from 50 to 9. Both streams
passed independent replay against the original. This is a candidate
technique transfer from finite-domain reasoning to certified SAT. Its
priority in the literature and proof-size optimality remain open.

## RR143. Relabeling shuffled prime-field rows by matched completions

Two slices of a one-hot affine table induce a translation in the hidden
digit coordinate when paired by equal completion. Walking the resulting
cycle recovers labels up to an affine change. The [implementation](native_sat/field.cpp)
validates every table and uses original-CNF models or separately derived
RUP refutations. The [tests](tests/test_native_domains.py) exercise
signed permutations, consistent and inconsistent cycles at p in
{2,3,5,7,11}, and arbitrary digit permutations at arity four. The
[Lean lemma](formal/NPFormal/ChoiceCover.lean) checks the labeling law
assuming a modular translation. The UNSAT emitter can grow exponentially
in induced width. This records a working recognition and certification
combination without a claim of first discovery.

## RR144. Six-way held-out evaluation and previous-release control

The [frozen 480-trial comparison](benchmarks/atlas10/RESULTS.md)
covers 80 new Main 2026 inputs across 63 labels. With the same AE
fallback, Atlas verified 27 versus 20, with seven wins and no losses.
Five wins were structural. The other two used unmodified AE near
the cutoff. With plain CaDiCaL Atlas verified 24 versus 17, with
six structural wins and one fallback win. Factoring on untouched
CaDiCaL inputs dropped the combined result to 21.

All six structural successes replayed on 0.9 in a [separate positive
control](benchmarks/atlas10/README.md#what-can-be-attributed-to-10).
The three LRAT proofs matched byte for byte. The run supports the
existing cross-domain mechanisms on new instances. It does not show
a new held-out solve from RR142, IR or mixed search, nor estimate
the 0.9 score on the other 74 instances.

## RR145. Prefix summaries for dense Hall certificates

A [streaming compiler](native_sat/dense_hall.cpp) maintains two implications
per prefix of each surviving column during rectangle contraction. These
suffice for the two RAT resolvents of a new exclusion with four and
three positive hints respectively. For k+1 rows and k slots the compiler
uses exactly (11k^3-6k^2-2k)/3 additions and (2k^3-2k)/3 fresh variables.
The [derivation](native_sat/PROOFS.md#prefix-certificate) includes initial
prefix construction and the final contradiction. [Lean](formal/NPFormal/HallPrefix.lean)
checks the implications, deficit and arithmetic. The exact counts apply
to this implementation. Minimality and literature priority are open.

On the [retired development cases](benchmarks/atlas11/README.md#retired-cases),
a greedy clique search with exact column alignment led to independently
checked proofs for graph coloring, exam scheduling and two channel-routing
formulas. The 70-slot case took about 225 ms to emit a 67,149,776-byte trace.

## RR146. Two certified lifts into Hall matching

The [projection](native_sat/lifted_hall.cpp) composes vertex selection
and vertex colour through products and disjunctions. The signed edge
implications supply the projected column exclusions. On the retired
25-vertex clique-colouring formula this yields a seven-by-six Hall
rectangle and a checked refutation in about 111 ms of solve time.

A second lift allocates slots to explicitly bounded resources. A
failed augmentation isolates a deficit and a bounded proof by cases
rules out overflow. Small tests cover mixed capacities up to three.
The channel benchmarks needed only ordinary binary exclusions. No
empirical competition win is attributed to the capacity lift here.
These are candidate implementation results, without a priority claim.

## RR147. Four held-out gains from clique-Hall with the backend fixed

The [360-trial study](benchmarks/atlas11/RESULTS.md) compared the
frozen 1.0 and 1.1 controllers with plain CaDiCaL on 60 unseen Main
2026 instances across 27 previously seen labels. Both verified the
same ten SAT answers. UNSAT rose from five to nine with no losses.
The four new cases were three colouring inputs and one channel-routing
input. All four also timed out in each of the three stock engines.

The [regenerated certificates](benchmarks/atlas11/confirmed.json)
match both 1.1 configurations by SHA-256. For 12, 15, 24 and 30 slots
the measured LRAT additions were 6,040, 11,915, 49,520 and 97,180,
respectively, matching RR145. All four passed independent replay.
The projected and capacitated lifts in RR146 and the new local symmetry
search had no incremental solves here. This is a one-seed comparison
at a 60-second solver limit.

## RR148. Forward residue flags for modular exact-one certificates

The [modular sweep](native_sat/modular.cpp) processes signed columns
of a recovered exact-one incidence system. A column that meets h rows
with extreme indices d apart rotates d internal cuts. A multiple of q
incidences leaves the final cut unchanged. Only forward reachability
of the residue flags is needed. A guard for the false value of each
touched new row bit can reuse an OR implication. This implementation
uses 4h + 8qd + 4q - qh additions per column, plus q(3n+1)+2n+1 per
n-row certificate. The [proof notes](native_sat/PROOFS.md#atlas-12-modular-counting)
explain hint growth. [Lean](formal/NPFormal/ModularSweep.lean) checks
the modular obstruction and transport lemmas. The size formula is
specific to this construction. Optimality and priority are open.

For the [development inputs](benchmarks/atlas12/retired12.json) with
25 and 33 points paired and 19 points grouped into triples, the proofs
used 45,403, 102,347 and 247,308 additions. The [held-out 41-point
case](benchmarks/atlas12/confirmed.json) used 193,851. All matched the
formula and passed independent LRAT replay.

## RR149. Grouped choices and streaming Hall projection

The [grouped-choice route](native_sat/lifted_hall.cpp) proves one
exclusion between two group disjunctions from all cross-pair exclusions.
It requires no uniqueness inside a group. On two exam-scheduling cases
the compiler obtained 21-by-20 deficits, with 42,401 additions apiece.
The same dense tail now accepts streamed exclusions between projected
colour products. The 25-vertex, seven-colour clique case required
133,460 prefix additions and 1,155 tail additions. These are engineering
results with no literature-priority claim.

## RR150. Matched seven-arm pilot on 20 new instances

The [140-trial pilot](benchmarks/atlas12/RESULTS.md) yielded two wins
and no losses for 1.2 against 1.1 with the same CaDiCaL backend. RR148
and RR149 each contributed one new refutation. All three 1.2 arms
generated the same proof digest for each of those two inputs. The AE
arm verified 14, versus 13 for both Kissat and CaDiCaL. A single
school-timetabling instance accounts for that gap. The pilot used
one seed, ten SAT and ten UNSAT cases from familiar families. A later
explicit parity-core check of a shared miss is separate from all scores.

## RR151. Certified circular packing by guarded Hall contractions

Two previously timed-out [cyclic anti-bandwidth formulas](benchmarks/atlas13/README.md)
had 12 mutually conflicting compressed rows. In one case 11 columns
gave an immediate 4,631-addition LRAT proof. In the other, 12 columns
left a square. Splitting into 35 bins and trying each possible anchor
gave 35 guarded 11-by-10 Hall proofs. Each anchor shares the bin and
window exclusions. The exact [size formula](native_sat/PROOFS.md#circular-packing)
predicted 286,348 additions. Both archived proof digests reproduced
and passed independent checking. This is an unscored development
result. Priority and optimality are open.

## RR152. Rank and occurrence certificates for bounded cover division

A forward sequential counter with u ranks and m demands of maximum
input occurrence d yields a contradiction when m > du. Distinguish
repeated occurrences by adding a tag to each rank. An input may help
satisfy multiple demands, but each rank and tag pair serves at most
one demand. [Implementation](native_sat/threshold.cpp) and
[Lean invariants](formal/NPFormal/WindowHall.lean) support the restricted
cut. The ten-demand, three-use, three-selection fixture used 4,721
additions. The [exact dual check](benchmarks/atlas13/check_cover.py)
also shows why a single cover LP bound is insufficient for the
retired 63-choice benchmark. No public solve gain is claimed.

## RR153. Span selection for sparse modular certificates

For the RR148 compiler only the sum of hyperedge spans varies with
row order. Reversing any order preserves that sum exactly. Comparing
the original BFS with degree-ordered BFS and DFS from each root
on sparse components reduced the [121-row tree fixture](tests/test_native_windows.py)
from 85,131 to 24,651 additions. The 253-row case went from a
formula-predicted 356,171 to a checked 55,643. This is a synthetic
measurement of an ordering heuristic. No minimum layout claim is made.

## RR154. Certified selection with overlapping pair actions

Fix one label. Order the remaining labels by their signed edges to
the already fixed prefix, extending comparison keys after each pass.
Carry the entire vertex transposition as payload. Earlier comparisons
transport at their original width. The [exact compiler costs](native_sat/rewrite/PAIRS.md)
include shared-edge sign flips in tournaments, directed pairs and
partial passes. [Lean](formal/NPFormal/StabilizerPrefix.lean) proves
existence of a satisfying ordered representative and equivalence of
the retained bounds to the full selected stars. The padded K₆ control
used 1,309 prefix additions and passed joined LRAT checking. Priority,
optimality and competition gains are open.

## RR155. Testing whether a pair action can change a model

Every variable moved by RR154 moves under some three-cycle generated
by the first complete pass. This permits individualizing all classes
of size at most two when bounding the payload of such an action.
On [eight retired inputs](benchmarks/atlas13/PAIRS.md) six had discrete
signed colours after exact clause deduplication. On each of the two
others only 36 candidates remained, all determined by fixed literals.
The [residual check](benchmarks/atlas13/test_pairs.py) and the Lean
`determined` and `tied` lemmas explain why this action cannot discard
models here. This is a scoped negative result for the original CNFs.

## RR156. Root matching and necessary demands on interval-matching CNFs

All 20 retired [interval-matching cases](benchmarks/atlas20/README.md)
have a maximum matching one short after recovering signed slots from
complete exclusion components. The witness sizes range from 36 rows
against 35 slots to 66 against 65. In 17 cases the non-unit rows alone
admit a full matching. Independently, 17 witnesses contain two rows
with disjoint domains. On all 20 the ignored binaries have a pure
literal cover. [Removing one witness demand](benchmarks/atlas20/models.json)
at a time gave 1,032 models, each checked against every original clause
and violating only the removed one. This establishes necessity of each
listed demand with the rest of the CNF fixed.

The automatic frontend now allows units and nonuniform rows in this
route. It reuses RR136's sparse pivot proof. Independent LRAT checking
verified [20 proofs](benchmarks/atlas20/interval.json) with 752,669
additions in total. The [Lean proof](formal/NPFormal/ComponentHall.lean)
covers slot-based contradiction and sparse pivot semantics. Hall matching
and contraction are established techniques. The candidate contribution
is the signed component extraction paired with sparse certification and
the reproducible diagnosis of this family. Priority remains unassessed.
All 140 historical trials timed out. These targeted results leave that
frozen evaluation unchanged.

## RR157. Discharging live structural refutations through IPASIR-UP

The experimental [live proof bridge](native_sat/live/main.cpp) maps a
solver's external-clause event to the conclusion of an LRAT transaction.
The transaction uses live clause IDs, appends the negated decision
prefix to every local addition and allocates disjoint extension ranges.
[Lean](formal/NPFormal/LiveGuard.lean) checks the semantic guard rule.
The candidate contribution is the particular composition with the Atlas
Hall and graph-parity compilers. Priority has not been assessed.

All 21 [constructed proofs](benchmarks/atlas20/fixtures.json) checked
against their original input. On a deliberately hidden exclusion the
observer needed 967 conflicts. The active driver used the first learned
binary to complete a 716-addition clique Hall proof. In the short
[48-run diagnostic](benchmarks/atlas20/LIVE.md) on eight retired misses,
no additional solve or structural hit was recorded. All 90 recorded
probes in the longer-budget arm completed. The separate binary-file
experiment reproduced every complete text proof by digest. File advice
lowered charged file memory on the large case without recovering a
verified DRAT solve. Both experiments remain outside default routing.

## RR158. Signed Hall proofs for the remaining interval submissions

[The three unused submissions](benchmarks/atlas20/CHOICE.md) in the
23-entry GBD family snapshot all had status unknown. The RR156 frontend
certified UNSAT on intervals728, intervals599 and intervals435 in median
24.18, 38.63 and 83.54 ms. Their deficient sets contain 44, 51 and 73
demands respectively, each with one fewer slot. Complete models after
168 individual demand deletions establish necessity in the original
CNFs. Nine frozen 1.3 frontend plus backend comparisons timed out at
300 s. These results extend the empirical coverage of RR156 to new
instances of a known family. No claim is made about prior solutions
outside the snapshot or performance on unrelated families.

In a separate [guarded replay](benchmarks/atlas20/replay.json), RR157
emitted 21 conditional clique-Hall clauses at depths one through eight
on a retired coloring instance. The checker accepted the prefix followed
by an independent root proof and rejected the damaged control. All 21
discharges used original live premises. The active run ended UNKNOWN.
These observations establish proof feasibility and leave incremental
search benefit open.

## RR159. Binary choices as certified Hall rows

The [binary Hall compiler](benchmarks/atlas20/BINARY_HALL.md) recovers
aligned slots from direct forbidden point pairs or signed one-way
difference witnesses. Pruned prefix covers and one RUP step per
same-slot pair feed the existing RR145 contraction. If C and D count
retained first-level and deeper nodes and I counts internal nodes
including roots across k+1 rows, the emitted addition count is exactly
`2C + 3D + I + (25k^3 - 9k^2 - 4k)/6`. The [Lean development](formal/NPFormal/BinaryHall.lean)
proves the conditional rules and count identity. No claim of historical
priority or optimal proof size is made.

All seven 300 s arms previously timed out on the 23-to-22 binary
pigeonhole case fa5c6d67. Three replays produced the same 47,881
additions and 8,280 fresh variables in median 12.07 ms with 41.25 ms
independent checking. Constructed 64-slot direct and difference
encodings both took 1,114,615 additions at width six. The equivalent
eight-bit difference test stays under the cap with prefix bans and
declines with individual point bans.

The [102-trial pilot](benchmarks/atlas20/panel/RESULTS.md) found no
incremental solves among 17 cases across nine additional family labels.
At fixed CaDiCaL, 1.3, RR156 and 2.0 solved the same seven. RR156
reduced an existing perfect-matching certificate from 964,765 to
284,117 bytes. Binary Hall did not fire. With the 2.0 frontend,
Kissat solved eight cases with two gains and one loss versus CaDiCaL.
This comparison changes the backend and proof format.

## RR160. Signed implication paths as Hall premises

The [retired matching case](benchmarks/atlas21/README.md) 912b89dd
timed out across all six Atlas 2.0 pilot arms. The incidence graph is
bipartite with 19 demands and 18 slots. Only 303 of 775 slot exclusions
are explicit. The new pass supplies the remaining 472 with shortest
binary paths using 1,803 hint IDs, then spends 7,926 additions on
RR136 contraction. Neither demand-side uniqueness nor a counter
template is required. Five runs produced identical 395,727-byte LRAT
proofs in median 7.84 ms plus 9.64 ms checking. Frozen 2.0 and 2.1
with discovery disabled both returned UNKNOWN on this frontend test.

The [63 frontend invocations](benchmarks/atlas21/replay.json) cover
the retired 17-instance panel. This was the only added solve. A
separate adaptive symmetry census completed zero rewrites. The new
normalization also feeds RR148 on constructed triple-incidence rows.
Transfer to unseen families remains unmeasured.

## RR161. Conditional odd-component sweeps feeding certified Hall

A [checked Tutte barrier](benchmarks/atlas21/README.md#rr161-odd-component-boundary-clauses)
composes RR148 and RR145. Each odd component yields a boundary
disjunction by a conditional modulus-two sweep. Grouped exits to
each cut vertex give a Hall rectangle. The [Lean development](formal/NPFormal/MatchingDiscovery.lean)
proves the conditional rules and exact addition counts. A nonsingleton
component with n vertices, m internal edges and total endpoint span D
costs `8n + 3 + 12m + 16D` additions. For k positive cut vertices
and boundary counts b_i indexed from zero, the tail costs
`(25k^3 - 9k^2 - 4k)/6 + (k+1)^2 + sum_i (i+1)b_i` more.

The untrusted cut finder agreed with exact matching on 33,868 exhaustive
and 20,000 sampled graphs. Constructed triangle examples replay at
269 and 452 additions. This path has only constructed certificate
evidence. The public case in RR160 did not need a non-bipartite cut.
The candidate contribution is the certificate composition and
accounting. Historical priority and optimality are open.

## RR162. Implication recovery for Hall and finite-field rows

[Three consumers](benchmarks/atlas22/README.md#rr162--three-uses-of-a-signed-implication-path)
reuse RR160. Cross-row paths supply a delayed RUP prefix for component
and clique Hall, including singleton demands. Within-row paths recognize
one-hot field digits. The field UNSAT proof uses the original row
disjunctions and forbidden tuples directly. On SAT a bounded binary
completion assigns auxiliaries before the original model check.

On [36 constructed inputs](benchmarks/atlas22/projection.json) with
sequential, mixed and three-edge encodings, the standalone frontend
produced 21 replayed LRAT refutations and 15 checked models. The frozen
2.1 and discovery-off controls returned UNKNOWN on all 36. Both public
matching proofs were preserved byte for byte. The candidate contribution
is the reuse of the same projection across proof and model consumers.
There is no new held-out result or claim of historical priority.

## RR163. An empty phase boundary in two retired planning encodings

[Signed permutations recovered from two Cube CNFs](benchmarks/atlas22/README.md#rr163--why-both-cube-plans-fail)
give 17 face selections and 102 conditional turn rows each. Both inputs
pass the orientation and permutation tests. All 190 independent piece
pairs reach their respective goals. Yet even after relaxing the prefix
to arbitrary turns, the admissible forward and backward sets are disjoint.
For 446faa67 at most 11 initial turns require at least 9 restricted turns
afterwards, against 6 available. For 047c92e7 at most 10 initial turns
require at least 12 restricted turns, against 7 available. [Longer walks](benchmarks/atlas22/study.json)
reach all 144 goal bits in 20 and 22 turns respectively.

[Lean](formal/NPFormal/PlanningProjection.lean) covers the one-hot,
projection, distance and disjointness rules. This is a computational
diagnosis of the phase budgets. It does not establish unrestricted
distances. The finite searches and decoder are outside the Lean proof.
Both formulas remain UNKNOWN in the frontend without an LRAT certificate.

## RR164. Two certified meets for the Cube planning encodings

[The proof compiler](benchmarks/atlas23/README.md) closes both RR163
inputs in standard LRAT. On 047c92e7 the forward census visits 202,377
nodes and reaches 118 distinct cut states. On 446faa67 it visits
2,302,777 and reaches 2,120. More than 70% of projection prunes occur
with at least five turns remaining on each input.

The proof avoids a distance-table assumption. It separates early and
late move words at layer five with local conjunctions pulled back from
the 48 cut literals. Exact move selectors retain the 60 and 677 shared
signatures respectively. A second separator over raw bits at layer 13
discharges surviving combinations. The [Lean module](formal/NPFormal/PlanningSeparator.lean)
proves the local logical rules. The independent checker verifies
concrete clauses against the original inputs. Both cases are retired
targets and the compiler remains opt-in.

## RR165. Cached symbol transport and selected suffix bits

[The paired replay](benchmarks/atlas23/README.md#rr165--sharing-propagation-hints)
uses ordinary guarded implications for blocks of up to three turns.
Singleton goal preimages retain a sufficient subset of distinguishing
bits. Together the changes reduce the 047c92e7 proof from 1.24 GB
to 447 MB and the 446faa67 proof from 8.25 GB to 2.35 GB. The latter
saves 71.5% of the bytes with less than 0.1% fewer additions. All four
traces verified and the checker rejected all four corrupted controls.
The potential contribution is the combination of signed local tests,
selective exact-word retention and short proof hints. No priority,
global size optimum or general planning speedup is established.

## RR166. Recovering active-set preimages from layered SAT

[Atlas 2.4](benchmarks/atlas24/README.md) recovered 1,521 binary
letter choices acting on 40 states. Pulling a singleton back via the
larger preimage, with image size as a tie-breaker, gave a complete
model of b358bf71 in 25.6 ms. An independent pass checked all 123,981
clauses. The earlier 0.8 panel timed out on this input on all four
arms. The candidate contribution is the recovery and model transfer
from one-way CNF implications. The greedy strategy is incomplete.

## RR167. Bounded raw-wire joins and replayed cut clauses

[Signed wire transfers](native_sat/planning.cpp) recover positive
action disjunctions or four conjunctions of two selectors. The
[retired replay](benchmarks/atlas24/replay.json) solved 53d23b2b with
a 14+4+14 split in 1.949 s. The search kept 279,396 and 153,123 states.
A verifier checked all 92,000 input clauses. On six small UNSAT controls
the same search proposed partial middle-layer assignments, then discharged
the action cases on each side in pure RUP. Both independent checkers
verified the originals. [Strict replay](benchmarks/atlas24/rup.py)
rejected both wrong and missing final hints on every control. The pinned
lrat-check rejected the wrong hints but accepted the missing ones.
[Lean](formal/NPFormal/TransitionSearch.lean) covers the underlying
preimage, concatenation, sign, separation and case rules. The proof
compiler has bounded synthetic evidence. No general planning complexity
bound or novelty priority is claimed.

The other new frontend solve, e823071e, came from widening the RR145
scan under an explicit work limit. Both archived RR164/165 Cube proofs
[replayed from binary](benchmarks/atlas24/binary-proofs.json) with
byte-identical decoded hashes, saving 51.6% and 54.6% of the stored bytes.

## RR168. First occurrences and reserved slots for ordered coverage

[Atlas 2.5](benchmarks/atlas25/README.md) extracted six groups from
binary implication paths on 24 rows of 30 placements. The step after
each group's last selected start is reserved, with a sentinel at the end.
A single guarded RR145 proof rules out a second idle slot. This yields
a reusable bound for aligned rows even when placements can repeat.

The [retired e4058a36 replay](benchmarks/atlas25/results.json) closed
in 60.4 ms with 49 nodes and 146,730 additions. Both lrat-check and
[strict independent replay](benchmarks/atlas25/strict.py) verified it.
Removing the final blocking clause restored exactly the normalized
33-letter word. A shortened 29-start version closed at the root.
All 96 setup scheduling controls matched exhaustive enumeration.
[Lean](formal/NPFormal/OrderedPacking.lean) covers the selected-start
and reserved-slot argument under explicit premises. The proposed
contribution is this proof compilation and its transfer between ordered
CNFs. No historical priority, novelty of the minimum word, or general
ATSP complexity improvement is claimed.

## RR169. Held-out transfer of the Atlas 2.5 frontend

The [frozen nine-arm comparison](benchmarks/atlas26/README.md)
tested 32 previously unused Main 2020?24 CNFs from familiar families.
With CaDiCaL, 2.5 verified 17/32, 2.0 verified 12 and stock verified 10.
Three additional matching proofs used 278?472 implication-derived
exclusions. Widened clique Hall closed a Petri-net instance. Ordered
packing reproduced the 49-node, 146,730-addition count on a binary
encoding of the same four-letter problem as RR168. All seven frontend
proofs passed [independent strict replay](benchmarks/atlas26/strict-all.json).

This is evidence of transfer across instances and encodings. All five
new proofs were in the targeted half of the sample. No new SAT solves
were observed. The [paired tables](benchmarks/atlas26/RESULTS.md)
retain one loss to 2.0 with AE and show higher upper-tail screening
cost on matched misses. A [relaxation witness](benchmarks/atlas26/dining.json)
separately rules out a contradiction from just the recovered choices,
binary constraints, complete ternary XORs and long demand of retired
dining-philosophers 744199df. It violates 700 omitted gate clauses.

## RR170. Additive transport costs recovered from guarded permutations

The [2.6 planning search](native_sat/transport_cost.hpp) aligns parallel
wire orbits, recovers distinct token labels and partitions each action's
unit cost by charging one departure position. Summing single-token
distances on the product with the guard automaton gives a step lower
bound. The [Lean argument](formal/NPFormal/TransportCost.lean) covers
distinct occupancy and summation along bounded paths. A separate
[CNF reader](benchmarks/atlas27/bound.py) checks guard coverage, all
copies, possible goal times and local inequalities for three retired
inputs without using the search's zero-cost contraction.

The [replay](benchmarks/atlas27/README.md) found a checked 36-step
model on 3dbec93f in 35.075 ms and a 32-step model on the older control
in 31.128 ms. Both attain the bound. On ceed053b the initial sum of 35
excludes all 17 permitted goal times through 33. That conclusion depends
on separately checked premises. Atlas returns UNKNOWN pending an LRAT
proof. The candidate contribution is automatic recovery of a useful
cost partition from CNF, with no priority claim for additive heuristics.

## RR171. Optional placement recovery for partial pattern coverage

[Window completion](native_sat/packing.cpp) groups placements by the
coordinates they fix via binary implications. It greedily picks distinct
sign patterns in compatible windows, allows gaps and checks the resulting
model on the original CNF. This reaches a case outside RR168's explicit
demand representation. On retired 97f2d368 there are no clauses wider
than three. The model encodes 123451234152341253412, covering 15 distinct
five-symbol permutations in 17 windows. Median time was 9.495 ms.
The [archived assignment](benchmarks/atlas27/results.json) passed
independent clause replay. Disabling packing restored a miss. This is
a candidate SAT heuristic from one development case, with no claim of
optimality or priority for the word. [The same study](benchmarks/atlas27/README.md)
records five unsolved verification controls and ten unsuccessful local
search trials on two complete exact-one covers.

## RR172. Compiling additive transport costs into a Hall refutation

The [2.7 compiler](native_sat/transport_proof.hpp) selects n+1 payment
ranks from the RR170 lower bound for a horizon of n steps. At each layer,
a local RUP derivation relates the active control and token position to
a minimum number of charges already incurred. Each goal alternative
forces the required thresholds. Their first attainments form distinct
demands on the n time slots, discharged by RR145.

On [retired ceed053b](benchmarks/atlas28/README.md) the proposed lower
bound is 35. Proving 34 charges sufficient to contradict 33 steps uses
468,483 prefix additions and 129,569 Hall additions. All three default
controller runs gave the same 598,052-addition LRAT proof. Median solve
and check times were 0.580 and 1.031 seconds. Strict independent replay
also verified the complete trace. Both checkers rejected an invalid
final hint. [Lean](formal/NPFormal/TransportHall.lean) connects the
per-token invariant and rank events to the Hall rectangle under explicit
premises. The LRAT conclusion covers this CNF. The exact distance
of longer-horizon variants remains open here. The candidate contribution is compiling
the recovered charges into a single Hall certificate. Historical
priority and held-out transfer remain untested.

The [paired circuit study](benchmarks/atlas28/verification.json)
separately verified 273,388 AND and 704 mux substitutions on linked-list
safety. Import RSS fell by 18.1% versus raw, but the projected case
still exceeded 4 GB in CaDiCaL. The hardware case gained only 18 wire
identities and timed out. These offline checks certify the substitution
and clause projection. Neither earned a new solve.

## RR173. Held-out transport bounds and a finite reachability check

In the [frozen 2.7 evaluation](benchmarks/atlas29/README.md), 2.7 with
CaDiCaL matched 2.5 on the same seven of 32 broadly sampled cases.
The focused comparison improved from 5 to 10 of 15, with six wins
and one loss. All six scored sliding puzzles closed structurally.
A separate replay of 2.6 reproduced five of the six gains. RR172
accounts for the sixth, a 688,157-addition proof on 6b1d903a using
a 37-step bound against the latest permitted goal at step 35.
All three stock solvers timed out there.

Three archived unknown cases were outside both scores. Two isolated
changes each recovered a checked answer. Raising the proof horizon
guard from 40 to 48 gave a 1,083,932-addition refutation of 65a5bf72.
Both lrat-check and strict replay accepted it and rejected a corrupt
final hint. Raising the visit limit separately recovered a total SAT
model on c5905895 after 2,547,506 visits. Neither experiment changed
the frozen solver.

For 25cfa39c the 45-step additive bound leaves four steps of slack.
The [semantic check](benchmarks/atlas29/closure.py) retains 3,841
projected states and verifies closure up to the distance cutoff
against the recovered transitions. It excludes every goal time
through 49. This is a semantic UNSAT argument without LRAT or Lean.
The candidate contribution is the combination of certified transport
extraction, additive distances and a checked finite state cover.
No historical priority or competition credit for this follow-up
is claimed.

## RR174. Forcing a square assignment before a second Hall refutation

In the [retired four-case study](benchmarks/atlas30/README.md), two
symmetry rewrites of 189e5991 reached their 15-second limits. Instead,
for each intermediate column derive its activation by a guarded Hall
proof on the other k-1 columns. Remove the guards from the final
demands and pair exclusions. One final Hall refutation suffices.
No within-row uniqueness premise is needed.

For the RR145 schedule H(d) = (11d^3 - 6d^2 - 2d)/3 the cost is
(k+1)H(k-1) + k^2 + k + (k-1)binom(k,2) additions. The [Lean
lemmas](formal/NPFormal/BucketElimination.lean) prove the two logical
steps and check the arithmetic at k=20. Both checkers accepted the
516,745 additions on the 800-variable CNF. Median generation took
70.21 ms. The candidate contribution is the signed extraction and
reusable certificate composition, with no priority or optimality claim.

Three further [checked runs](benchmarks/atlas30/verified.json) recovered
seven-bit parity tables, a nine-row three-bit conflict clique inside
a routing instance and a projected GI contradiction beyond the old
edge budget. These are engineering extensions on inspected instances.

## RR175. Boolean elimination with sparse LRAT replay and reverse witnesses

[Atlas width mode](benchmarks/atlas30/README.md) records a witness bit
or two reasons for each separator valuation. Keep only the ancestors
of the final conflict for replay. For simple nonempty input clauses,
the number of new clauses is bounded by the sum of 2^d over filled
neighborhood sizes d. Each addition has two RUP hints and width at
most the induced width. Duplicate pivots can require normalization.
The unrestricted recurrence, planar separator bound and treewidth
methods draw on established algorithms. The implementation and checks
are the research record here.

The [reference](native_sat/bucket.py) has no fixed width cap. The
[native solver](native_sat/width.cpp) declines orders outside its
resource limits. Across 886 small runs both orders agreed with
exhaustive truth tables. On the 111-variable planar cubic control,
minimum degree needed 26,895 cells and 14,471 RUP additions while
both recursive orders hit limits. Lean proves forward preservation
and model restoration for any sequence of exact projection stages.
No end-to-end verification of the native code or unrestricted
subexponential SAT result is claimed.

## RR176. Exact small-boundary projection before and after preprocessing

The [25-case census](benchmarks/atlas31/README.md) measured connected
elimination subtrees with 5 to 200 interior variables, boundary at most
10 and induced width at most 14. Simple degree-three BVE left 76,526
disjoint candidates. One round of stock CaDiCaL 3.1.0 instead left
411, including 375 with smaller exact covers in both clauses and
literal occurrences. Those covers remove only 2,468 of 2,830,697
active residual variables. No selected pocket was locally UNSAT.

After failed-literal and paired-assumption UP on the full residuals,
one unit and 126 binaries survived on cellular automata and Hamiltonian
cycle. RR175 applied to each falsifying restriction, followed by
clause lifting and ancestor slicing, produced pure RUP prefixes.
A separate raw-input proof forced 14 baseball lineup variables using
114 original premises and 7,545 additions. The [prefix bundle](benchmarks/atlas31/certificates)
can be replayed offline. Counterexample queries passed lrat-check on
the complete relevant CNFs. These certify consequences only. A
simplified-formula proof requires additional work to compose with the
original preprocessing trace.

[Lean](formal/NPFormal/PocketProjection.lean) proves simultaneous
replacement with shared boundaries assuming exact covers, with SAT
witness semantics. The candidate contribution is the measured
comparison and replayable extraction. No novelty claim is made for
variable elimination or the general projection principle. The
census did not inject clauses into CDCL.

A separate [66-trial timing control](benchmarks/atlas31/windows.json)
gave the same frontend longer completion windows for sampled binary
choice bundles or dense support. All three routing and all three GI
repetitions then verified instead of timing out at 100 ms. The
other 23 retired inputs used neither extension.

## RR177. Certified pocket clauses in a matched CDCL experiment

The [96-run comparison](benchmarks/atlas32/README.md) tested all
141 conclusions of RR176 on three retired SAT inputs under four
seeds at 60 and 300 seconds. It separated raw CaDiCaL, a restart on
a fixed residual, prefix replay with no solver input change, and
distinct units-only or combined treatments. Every cited premise was
matched to its actual input clause. All 28 returned assignments
verified on the original CNFs, including reconstructed models.
One verified result exceeded the external cutoff by 0.04 seconds.

No treatment added a solve over both unchanged controls. The 14 raw
baseball units scored 1/4 at 300 seconds versus 3/4 unchanged, or 2/4
using the internal solver clock. Cellular automata scored 4/4 across
arms. The unit raised aggregate conflicts by 4.76% relative to the
unchanged residual and the full treatment raised them by 12.00%.
Hamiltonian cycle had only timeouts. This is negative evidence on
these selected inputs for importing the short consequences as input
clauses. It does not evaluate exact pocket replacement, clause
learning during search or performance on an unseen panel.

## RR178. Atlas 3.0 held-out comparison and conditional deadlines

The [frozen comparison](benchmarks/atlas33/README.md) ran 486
scored trials and 54 frontend controls on 54 held-out CNFs.
Atlas 3.0 and 2.7 solved identical inputs per backend. On the
32 broad inputs, CaDiCaL, Kissat and AE-Kissat-MAB verified
9, 10 and 10 solves alone and 11, 12 and 11 respectively with
either frontend. On 22 targeted inputs the corresponding scores
were 2, 4 and 2 alone and 9, 10 and 9 with either frontend.
One extra Kissat result was sensitive to the 60-second cutoff.
Both releases reproduced the same structural SAT model and nine
byte-identical LRAT proofs. A separate checker verified all
153,424 additions across those nine proofs.

The dense support extension produced no frontend answer on 12
grants across four graph isomorphism inputs. All returned UNKNOWN
within six seconds and diagnostic replay showed internal search
exhaustion. The binary window had zero grants. The control with
both new windows disabled reproduced every structural solve.
No focused Tseitin input exceeded width five and all five
relativized pigeonhole inputs exceeded the two-stage width cap.
This study found no incremental solve gain and leaves the new
passes untested on several of their intended encodings.

## RR179. Binary addresses through two exclusive relations

[Atlas 3.1](benchmarks/atlas34/README.md) replaces the square RR174
argument by transporting a demand ID from a chosen site to an active
colour. Both relations are exclusive at the receiving end. Neither
needs a unique outgoing choice. Colour addresses equal to a particular
ID give a single dense Hall witness. With p demands, n sites, c = p-1
colours and b = ceil(log2 p), the implementation uses

    npb + 2ncb + pc(b+1) + c binom(p,2) + npc + np + p + H(c)

additions and nb + cb + pc + F(c) fresh variables, using RR145's
H and F. The O(np^2 + p^3) bound counts additions. The transport
still references quadratically many site pairs in its RAT hints.
[Lean](formal/NPFormal/HallTransport.lean) checks the transport,
address separation and contradiction and evaluates six concrete
sizes. The old 20 by 20 control fell from 516,745 to 44,125
additions. All five missed study 33 instances now have verified
proofs, including eight demands on 170 sites with seven colours.

## RR180. Diagonal omission ranks from a forward counter

[The same study](benchmarks/atlas34/README.md) found a vertex cover
obstruction on the Tseitin-labelled 0fa86232. Conjoining each row's
lower threshold flags enforces nesting while retaining forward
increments and carries. Each diagonal from threshold zero to overflow
must drop, forcing an omitted input. Distinct diagonals cannot drop
at the same position. Grouping by cliques of binary cover clauses
turns the drops into Hall demands. There are 26 demands and 25 slots
on the 129-input, at-most-103 case. The LRAT proof uses 151,007
additions. The abstract argument and normalization are checked in
[HallTransport](formal/NPFormal/HallTransport.lean).

## RR181. Mixed-width choice rows and sparse slot recovery

[Binary choices](benchmarks/atlas34/README.md) on previously unused
variables complete the 236 longer demands of chessboard 87ec32f7
to 242. Excluding these six rows from implication discovery gives
459 additional exclusions. Retaining triangle-supported edges and
checking every surviving component for completeness recovers 240
slots. A fill-sensitive sparse pivot schedule gives 90,926 additions
including closure. Median solve and check times were 67.80 and 77.68 ms.

The paired development regression verified 13/18 for the 3.1 frontend
and 5/18 for frozen 3.0 across three repeats each. Independent strict
replay accepted all 439,643 additions across the seven new study 33
proofs. On four GI misses, the two-incidence deadline screen and the
32-probe progress test reduced wasted grants from 12 to 6 and total
frontend time from 23.41 to 9.45 s. None of those four closed.
These are retired inputs. Generalization and end-to-end effects on
CDCL remain unmeasured.

## RR182. Omission recovery without padding units

The [3.1 counter reader](native_sat/threshold.cpp) proposes the
capacity from the largest ternary increment fanout of a signed
input. Testing for the absence of an increment predecessor keeps
the initial step discoverable when many inputs have just one
outgoing binary arc. The original signed path and clique proof
still require all the actual implications and exclusions. On
[three controls](benchmarks/atlas35/profile.json), the full
0fa86232, its relaxation without 102 units and the complemented
relaxation each produced a checked proof with 151,007 additions.
The original proof digest is unchanged. This is a recognizer
extension to RR180, with no change to the abstract theorem.

## RR183. Held-out evidence for address transport and mixed choices

[Study 35](benchmarks/atlas35/README.md) measured 549 scored trials
and 61 frontend controls. In the 29-input targeted sample, Atlas
3.1 gained the same four solves over frozen 3.0 with each backend.
RR179 closed two rectangular relativized pigeonholes and RR181
closed two mixed chessboards. A third mixed board was a new
frontend decision already solved by all backends. Paired counts
rose from 13 to 17 with CaDiCaL and from 12 to 16 with either
Kissat or AE-Kissat-MAB. Each stock engine solved five. Independent
strict replay checked 359,221 additions across the 15 distinct
structural proofs from both releases. A separate 600 ms frontend
control closed one further rectangular case three times in
110-114 ms. No targeted input passed the initial omission screens,
so RR182 has no held-out validation on this draw.

On the 32-input broad sample, neither frontend decided an instance.
The primary comparison tied at 9 with CaDiCaL. The small differences
from stock and between releases on the broad draw disappeared in
separate longer-budget controls. No completion extension fired in
either sample. Gains are confined to the targeted comparison.

## RR184. Bounded completion for committed structural proofs

[Study 36](benchmarks/atlas36/README.md) keeps the 100 ms discovery
deadline. The standalone frontend can now request up to one second
total after committing to a checked obstruction and before replay.
Address transport admits 64 demands subject to separate proof and
input limits. A 64 by 64 boundary control took 1,399,259 additions.
Deleting one required guarded mutex prevented commitment.

In 261 frontend trials on the retired study 35 focus panel, the new
default verified 16/29 on all three repeats. Frozen 3.1 and 3.2 with
the new extension disabled both got 15/29. Only the 60 by 60 case
23c4e178 used the window, finishing three times in 240-242 ms.
The 8 by 250 case fit the ordinary cutoff in every arm. A separate
75 ms sensitivity test on it gave 0/3 without the extension and
3/3 with it. All 16 distinct proofs passed independent strict replay.
These are frontend regressions on known instances. No new held-out
or backend score is claimed.

## RR185. Rank witnesses for one-hot prefix counts

A selected input writes its exact post-count to its clique. Earlier
writers of the same rank in that clique justify conditional reads by
edge exclusions. Pivoting on a later rank then uses the earlier read
and one state-row mutex per possible writer. If rank r were absent,
inductively block all states at least r with one shared guard. This
gives h+1 rank disjunctions against h cliques. The [Lean proof](formal/NPFormal/PrefixRanks.lean) reduces rank attainment and
exclusivity to RR145. The [offline compiler](benchmarks/atlas36/prefix.cpp)
checks original clause IDs and emits LRAT for a supplied layout and
partition. The reader and certificate code are outside the Lean theorem.

On retired inputs 4a8285a5, 6c52aca5 and dd5fc8da, partitions of
67, 67 and 62 cliques obstruct counts of 68, 71 and 70. All three
[certificates](benchmarks/atlas36/certificates.json) passed lrat-check
and strict replay on the original CNFs, totaling 4,959,230 additions.
Emission took 0.48-0.53 s after discovery. This candidate proof
construction is unassessed for priority. It is not in the timed frontend.

## RR186. Limits of clique partitions on the retired counting panel

[Exact reconstruction](benchmarks/atlas36/audit.py) matched every
counter clause in five independent-set inputs. On a917b02a and
cccee4b0 the [integer dual witnesses](benchmarks/atlas36/audit.json)
require at least 69 and 107 cliques respectively, against targets of
67 and 96. This rules out a deficient partition of the input graph.
For 5a0120a4 and f293dc11, reduced Boolean diagrams prove that the
counter subformulas project exactly to caps of 27/63 and 35/66.
The remaining demands are 308 positive quadruples and 315 positive
triples. Neither uses a direct primary exclusion graph or the
forward counter expected by RR180. Neither cover was solved here.

## RR187. Share one saturated flag per rank in exact-count Hall proofs

[SharedRanks](formal/NPFormal/SharedRanks.lean) proves that a live state
of count t implies a flag at min(t,h+1), where h cliques cover the
selection graph. Descending once through the flags yields all h+1
demands. [The emitter](native_sat/prefix_ranks.cpp) combines RR185
rank tags with this shared induction and one RR145 tail. There are
2k(n-k+1) propagation additions for n inputs and terminal count k.
The [full schedule](benchmarks/atlas37/README.md#rr187-one-flag-per-rank)
matches the three kernel-evaluated examples. The three original traces
use 4,038,787 additions against the offline 4,959,230, with one change
in partition size. This is a candidate construction with priority
unassessed. Neither the parser nor the serializer is formalized.

## RR188. Signed prefix recovery and the limit of graph partition transfer

[Study 37](benchmarks/atlas37/README.md) recovered the control order
and signed state layout from ternary incidence and verified a bounded
native clique partition against input clauses. The timed frontend
advanced from 16 to 19 verified refutations on 29 retired inputs
in each of three repeats. Every shuffled copy of the three wins
signaled in under 57 ms. Without proof completion all nine timed
wins on the originals expired. All 28 distinct traces across the
regression and layout checks passed strict replay.

[Study 38](benchmarks/atlas38/README.md) then tested the four remaining
independent-set formulas under a frozen protocol. Both versions
scored 0/4. The thresholds were new and all graphs were reused.
[Integer witnesses](benchmarks/atlas38/bounds.json) require 58 and
64 cliques on the two UNSAT graphs, against allowable maxima of 54
and 63. [CliqueDual](formal/NPFormal/CliqueDual.lean) proves the
partition inequality given the clique caps. The source and clique
checks run in Python. This excludes the single-partition strategy
for these inputs, with no claim about other refutations.

## RR189. Component bounds and one-pivot obstructions on independent-set CNFs

[Study 39](benchmarks/atlas39/README.md) independently checked exact
independence numbers 63 for TC-256 and 50 for ET-256. With binary
clique branching, separate component certificates used 91 and 1,168
leaves. A whole-graph TC tree used 14,742 leaves. Whole-graph ET and
ZC-512 searches hit 100,000 visits. These counts are heuristic results.

The [integer pivot audit](benchmarks/atlas39/lower.py) excludes every
one-vertex split followed by two static clique partitions for targets
64, 55 and 67 respectively. On TC two exceptional positive branches
use extra weights of total 43 and maximum clique weight 3 on the
central residual. The resulting depth lower bounds are 2, 5 and 3
within the stated binary branching class. No unrestricted lower
bound or minimum tree size is claimed.

## RR190. Join conditional slot assignments before one rank proof

A [native LRAT compiler](native_sat/rank_slots.hpp) aligns child
slots and conditionally selects their occupant literals. Each join
proves an unconditional demand per selected vertex and an exclusion
for every pair of occupants of a slot. Disjoint component capacities
add. The whole forest then needs only one RR187 rank induction and one
RR145 Hall tail. [Lean](formal/NPFormal/BranchSlots.lean) proves
the semantic composition, conditional exclusion and static schedule
specialization. The candidate construction is unassessed for priority.

[Paired public trials](benchmarks/atlas39/regression.json) added two
decisions over frozen 3.3 in every repeat. TC-256 at 64 used 91 leaves
and 1,244,540 additions. ET-256 at 55 stopped at capacity 54 with
155 leaves and 974,742 additions. The median frontend times were
223 and 217 ms respectively. Both proofs and four shuffled versions
passed lrat-check and strict replay. ZC-512 at 67 remains open here.

## RR191. Transfer across 32 distinct synthetic graphs

The [preregistered comparison](benchmarks/atlas40/README.md) used 32
pairwise nonisomorphic graphs in eight families, with two signed
counter encodings per graph at its maximum independent-set size
and one higher. The 3.4 frontend verified 30/32 UNSAT cases versus
8/32 on 3.3. All 22 gains used conditional slots. Neither frontend
solved a SAT control. All 30 proof digests passed independent replay.
The two UNSAT misses were the line graphs of K11 and K13. This
measures graph transfer within a single encoding before CDCL.

## RR192. Folded clique slots in a single rank proof

A selected input can occupy d distinct clique slots. A demand is a
rank and a side. Only the first h+1 demands are needed when h < d k.
Conditional components reuse one set of routing wires in d copies of
their slots. [Lean](formal/NPFormal/FoldedSlots.lean) checks the general
obstruction, copying and the dual bound. The [3.5 regression](benchmarks/atlas41/README.md)
closed the two remaining retired line graphs of K11 and K13 in
5.63 and 7.24 ms with 8,056 and 13,329 additions. This took the
exact-count result from 30/32 to 32/32 UNSAT neighbors.

ZC-512 remained open. The original weights sum to 6,874,997 and
each clique weighs at most 100,002. A static d-fold cover would
need at least ceil(d*6874997/100002) slots. This already exceeds
67d for all positive d before rounding. Branching is a separate
proof class.

## RR193. Conditional and folded omissions

[Sequential counter drops](native_sat/threshold.cpp) supply both
rank witnesses and local rank exclusions to the same projection.
On [the same 32 graphs](benchmarks/atlas41/results41.json) with
signed triangular forward counters, verified UNSAT decisions rose
from 2 to 22. A [post-score repair](benchmarks/atlas41/sparse41.json)
for low-degree vertices, internal isolates and a proposal cap reached
32/32 in 3.5.1. All 64 SAT neighbors across the two encodings stayed
undecided. Across the comparisons, lrat-check accepted every reported
proof and strict replay checked 72 distinct traces with 3,730,471
additions. This is cross-encoding evidence on retired graphs.

## RR194. Paired 3.5 competition transfer

The [frozen study](benchmarks/atlas42/README.md) sampled two previously
unused main-track inputs from each of 16 labels. Both 3.4 and 3.5
verified the same 11/32 instances, with identical proof hashes and
no new rank hits. A separate diagnostic on the one unsuccessful
proof grant per arm verified a 9,740,740-addition Tseitin proof in
both versions after increasing the completion window. The scored
runs and default deadline are unchanged. No CDCL fallback or 3.5.1
changes were part of the comparison.

## RR195. Committed proof completion

The [controller](native_sat/route.py) now allows 5 s total frontend
time for a committed proof, clipped by the outer deadline. The 100 ms
discovery budget is unchanged. The [Tseitin replay](benchmarks/atlas43/late.json)
of 5f686105 verified the earlier 9,740,740-addition trace by hash
in 2.23 s solve and 9.69 s check. RR194 keeps its frozen score.

## RR196. Multi-year workload and backend overlap

On a [120-input retrospective sample](benchmarks/atlas43/README.md)
across 74 labels from Main 2020 through 2026, all three configurations
of Atlas 3.5.1 with the new controller verified 40/120 under 60 s and
4 GB. Each contributed three unique solves. The union reached 49,
including two clique-coloring proofs on inputs labeled unknown.
Strict replay checked 744,141 additions across the 13 distinct
structural proofs. The frontend also found one SAT model.
Thirty inputs matched prior locks. No stock-only arm was measured.

The [family table](benchmarks/atlas43/RESULTS.md) records 71 shared
misses across 51 labels. Eighteen are in a post-score grouping of
verification and equivalence labels. Fifteen of 18 cases with differing
solve coverage were SAT. The fixed size rule projected 41/120. Of 22
memory kills repeated at 12 GB, 18 timed out and four exhausted memory
again. Neither diagnostic alters the primary scores.

## RR197. Nonempty boundaries for signed choice cycles

A [longer screen](benchmarks/atlas43/screen.py) on the 32 inputs that
hit the discovery deadline exposed a crash on 11f7856b. A guarded
transition graph can reach the complement of every starting literal,
leaving the first candidate boundary empty. [Atlas 3.5.2](native_sat/flow.cpp)
selects the smaller nonempty boundary. Four-variable SAT and UNSAT
controls exercise the fix. On a [separate replay](benchmarks/atlas43/corrected.py)
of all 120 inputs with 2 s discovery, the frontend kept the same
14 verified decisions and all 13 proof hashes. It found no extra solves.

## RR198. Testing wire matches on retired verification inputs

The [circuit census](benchmarks/atlas44/README.md) recovered 287 and
283 full-adder pairs on two multiplier miters. On the two sorting
circuits, 79/132 signed links passed both directions of original-clause
unit replay. Across all 15 inputs, 165/1,035 sampled links had LRAT
proofs on six-level cones. The [original-clause follow-up](benchmarks/atlas44/original.json)
checked 779 links on ten inputs. Both directions passed for 163,
including 49 with a counterexample in the relaxed cone. These are
independently checked implications, with no measured CDCL speedup.

## RR199. Restore eliminated cells in a Hall rectangle

[RestoredHall.lean](formal/NPFormal/RestoredHall.lean) proves local
resolution elimination, the rectangle contradiction and the cost
H(k) + e(k+1) for e disjoint missing cells. The [native recognizer](native_sat/restored.cpp)
restores a fresh demand literal with one vacuous RAT clause and k
single-resolvent RAT exclusions per missing cell. Three [replays](benchmarks/atlas44/hall.json)
on retired php12e12 verified the same 6,196 additions by LRAT and
strict replay, 4.55 ms median solve and 11.10 ms median check.

## RR200. Search controls across the seven-year SAT slice

In [315 CaDiCaL trials](benchmarks/atlas44/RESULTS.md) on 15 SAT
backend disagreements, target 2 solved 27/45 vs default 23/45.
After selecting this setting, 140 trials on the other 35 SAT inputs
gave 21/70 vs 17/70. Restricting both samples to seeds 0 and 1
gave 39/100 vs 33/100, eleven paired wins and five losses. These
are retrospective backend-only comparisons. No default was changed
and no UNSAT performance was measured by the option trials.

## RR201. What certified wire substitution adds over existing sweeping

[Study 45](benchmarks/atlas45/README.md) measured seven retired
verification inputs on stock CaDiCaL, stock Kissat, one RUP pass and
iterated projection with bounded case splits. All 28 trials timed out
at 60 seconds. Independent replay checked 1,113,862 RUP additions.
The signed closure of two passes in a separate instrumented Kissat run
already contained 72/79 sorting links and all 72,679 structural
duplicates on b7f30726. On f626408e the full variant added 4,634
merges over RUP alone. No later pass added a merge on these cases.

## RR202. Target phases on the retired UNSAT inputs

In [228 backend-only trials](benchmarks/atlas45/RESULTS.md), CaDiCaL
verified 19/114 with the default and 18/114 with target 2. Two paired
gains and three losses cost target 2 a net 187.19 seconds PAR-2.
All 37 answers verified. Combined descriptively with the two common
SAT seeds from RR200 the totals are 52/214 vs 57/214. Selection on
the SAT sample prevents treating this as a fresh comparison.

## RR203. Count bits for adjacent signed adder cells

[ColumnCounts.lean](formal/NPFormal/ColumnCounts.lean) proves how two
equal-weight carries recompose with the low bit, including inversion
of all pins on a full adder. [The bounded compiler](benchmarks/atlas45/columns.py)
certified 6,273 bit equalities across two retired multiplier miters,
including 1,084 linked groups with up to five inputs. All 407,770
prefix additions passed replay. Both separate disagreement challenges
passed lrat-check. Neither original miter closed with either encoding
in 60 seconds. No shared reference joined two distinct original outputs.

## RR204. Carry counts across different compressor trees

[Study 46](benchmarks/atlas46/README.md) connects unlike adder trees
by proving equality of their threshold registers after local swaps
and compression. Even ports transfer carry counts. Odd ports recover
the compared bit. On 0811f761 the 52 apparent inputs include 26 pairs
of aliases. The [13-bit trace](benchmarks/atlas46/product13.json)
refutes the original bit-15 disagreement in 527,147 additions, 6.42 s
generation and 0.48 s external checking. The 2,523 swaps for 232 cells
must be counted separately from the cell cost.

## RR205. Radix-4 correction across column boundaries

[ColumnTransport.lean](formal/NPFormal/ColumnTransport.lean) proves
the local threshold and signed-digit identities. Eight recoded rows,
an unsigned correction and five carry checkpoints connect the two
bit-27 cones on c7449e5b. The [16-bit trace](benchmarks/atlas46/product16.json)
refutes the unmodified CNF in 4,383,890 additions. Generation took
232.90 s, beyond the previous 60 s solver cutoff. External checking
took 4.26 s. Both traces also passed strict RAT and RUP replay.
The recipes are layout-specific and offline. Automatic discovery
on unfamiliar architectures and complete word comparisons remain open.
