# Research results and novelty candidates

Maintained since 2026-10-29. This is the project's novelty ledger, including locally derived results, related published work and disqualifying evidence. **No entry is currently confirmed as a previously unpublished result.** A checked theorem establishes truth within its statement; novelty needs a separate literature comparison. Absence of a search hit is not evidence of priority. Candidate IDs are permanent and survive reclassification.

The active scope remains the selected 50-family square. Its 2,500 raw count-recovery cells and 2,500 named normalized-exact cells are implemented through primitives/routes; unrestricted optimality and Lean coverage of that square remain incomplete. An optimum for one local interface is not an optimum for arbitrary witness encodings. The [hub plan](HUBS.md) governs later expansion.

## Candidate index

| ID | Result or hypothesis | Present status | Evidence and outstanding gate |
|---|---|---|---|
| RR001 | Eliminate signed exact-one terminal anchors, while retaining sign-aware downstream alternatives | Locally derived construction; novelty unestablished | Written full count/size argument and comparison fixture; whole compiler implementation/formal adapter and primary-literature equivalence search pending |
| RR002 | Certified Boolean gadget minima under decision, exact and uniform-factor interfaces | Proved scoped mathematics and executable proof artifacts; novelty unestablished | Four all-helper constraint bounds, finite helper exclusions and matching gadgets; nearest gadget/constraint-implementation literature must be compared |
| RR003 | Isolated OR4 recoding with simultaneous exact (5,3,6) and strict-division (6,3,6) size minima | Full arbitrary-target size theorem and matching typed witness maps Lean checked; novelty unestablished | Raw clauses, all positive factors and unused bits included; guarded compiler refinement and prescribed-count prior-art comparison remain open |
| RR004 | Guarded isolated-component recoding inside the exact CNF compiler | Implemented experimental transformation; novelty unestablished | Full witness reconstruction, exact formulas and complete finite counts; complete formal layout/registry admission and prior-art comparison pending |
| RR005 | Signed-gadget syntax changes downstream positive-target frontiers | Reproducible cost-model finding; likely established principle | Concrete counterexample and checked signed variants; no general new lower-bound claim |
| RR006 | Reusable, independently replayed, three-contract optimality and reduction proof library | Candidate engineering contribution | Python certificates, Lean checkers, witnesses, composition and count/size contracts; full-grid optimality coverage and comparison with existing frameworks pending |
| RR007 | Cross-domain solver deductions with checked explanations | Implemented correctness mechanisms and research hypotheses; no novelty/performance claim | Existing transfer ledger and finite tests; each proposed new technique needs prior-art mapping and held-out ablation |
| RR008 | Direct orientation-selected undirected-to-directed Hamiltonian cycle bijection | Implemented locally derived construction; novelty unestablished | H07 exact size/witness/count tests; graph optimality proof and directed/undirected counting-reduction literature audit pending |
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

[Derivation and downstream counterexample](research/anchor_free_exact_one.md). In signed exact-one semantics, `R(a,-a,-a)` forces a true, so independent OR chains need no shared false/true pair. For nonempty clauses, G=sum(max(width-1,0)) gives N=n+4G, M=m+3G, L=3m+9G; false/empty branches require the separately stated handling. This improves the existing anchored signed construction by two variables, one constraint and three occurrences. It can worsen the positive-only target after sign elimination. The registered constructor remains unchanged; do not cite this as a formally verified whole compiler or a universal Pareto improvement.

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

## RR008: direct UHC-to-DHC orientation selector

[H07 construction, formulas and tests](K4.md#h07-uhc-directly-to-dhc-without-a-factor-of-two). This avoids the two orientations produced by ordinary edge bidirection and supplies an exact alternative beside H04D's smaller factor-two construction. Locally derived does not mean unpublished. Rubin's supplied paper is separately audited and is not the source of H07. Next gate: inspect classical counting-Hamiltonian reductions and canonical-orientation gadgets; derive lower bounds for a clearly specified graph interface before calling it optimal. No general graph-size optimum is claimed.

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

**Status:** Python prototype with a written layout comparison and independent
small-world replay. Lean and production integration are pending. Priority is
**unestablished**. [Derivation and replay](research/mixed_radix/README.md).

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
tagged words. The CNF frontier's Lean proof and publication priority
remain open. [Frontier audit](results/exact-cover-laminar-frontier-lean.json).
[Bounds, formulas, constructors and replay](LAMINAR_RANK.md).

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
