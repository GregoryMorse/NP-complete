# Shared arithmetic backends in the complete ILP compiler

Snapshot: 2026-11-14. The registered clause-recognizing ILP-to-SAT/3SAT builders
now use the seeded modular accumulator. The explicit arithmetic reference keeps
the unseeded full-cell loop. No new primitive or dominated division variant is
registered. The new constructors preserve ordinary counts exactly.

For example, x+y+z<=1 emits (N,M,L)=(13,33,90), compared with (23,65,190) for the
arithmetic reference. Both have four ordinary models. This is a checked saving
against that constructor. The special-purpose pairwise encoding is smaller;
there is no claim of unrestricted ILP encoding optimality or measured speedup.

## Reusable proof structure

[RowBackends](formal/NPFormal/RowBackends.lean) packages row semantics, exact
N/M/L costs, a width-three bound and an explicit condition for attaining that
width. It admits the unseeded reference and seeded modular implementation.
Coordinate names, term aliases and the surrounding conjunction do not occur in
its cost functions.

[MixedCore](formal/NPFormal/MixedCore.lean),
[MixedBackend](formal/NPFormal/MixedBackend.lean),
[HybridCore](formal/NPFormal/HybridCore.lean) and
[HybridBackend](formal/NPFormal/HybridBackend.lean) share guarded composition,
source-coordinate lifting, constant allocation, direct clauses, raw/prefix
modes, ordinary witness inverses, counts and costs. Backend cost dominance
lifts to actual constructor N/M/L dominance. A system containing only clauses
allocates no false constant. The previous MixedBlocks and HybridCompiler APIs
delegate their composition proofs to these interfaces.

[ILPCore](formal/NPFormal/ILPCore.lean) retains signed normalization and the
complete one-clause classifier. [ILPBackend](formal/NPFormal/ILPBackend.lean)
proves the complete frontend once for every admitted backend, including
vacuous rows and the global impossible-row shortcut. The old ILPFrontend is a
reference specialization. [ModularILP](formal/NPFormal/ModularILP.lean) proves
the production default, ordinary exact/tagged witness maps, count preservation,
N/M/L and binary-ID-width dominance, and equality of maximum width with the
previous direct-clause policy. Raw long clauses remain a separate width
tradeoff against the all-arithmetic reference.

## Closed destination formulas

For each default general row j, let q_j be its nonzero coefficient count,
C_j its absolute coefficient sum, W_j=bit_length(C_j), and
B_j=rhs_j+sum(-a_ji for a_ji<0). Then 0<=B_j<C_j. ArithmeticDomain proves
W_j>=2 and q_j>=2 for every such row; one-term and one-bit active cases are
handled by the direct-clause classifier.

Define A=sum W_j(q_j-1), T=sum(q_j-1), G=sum(W_j-1),
Z=sum(W_j-popcount(B_j)). Let delta be one iff any arithmetic row remains;
C the number of direct clauses; H their total literal count; and
S=sum(max(clause_length-3,0)) in prefix mode, or zero in raw mode.
For n source variables, absent an impossible row:

| Field | Exact value |
|---|---|
| N / ordinary witness length | n+delta+(3A-2T)+G+S |
| M | delta+(10A-6T)+3G+Z+C+3S |
| L | delta+(30A-20T)+7G+2Z+H+6S |
| Maximum width | max(3 if arithmetic remains else 0, direct/prefix widths) |
| ID width | max(1,bit_length(N)) |

[ModularILPCosts](formal/NPFormal/ModularILPCosts.lean) proves the totals,
subtraction-free balance equations and A>=2T, then the displayed formulas.
The reference uses A=sum W_j*q_j and T=0. The false shortcut is (0,1,0,0);
an empty active system preserves all n free variables and has 2^n models.
One optional global free tag adds one to N and doubles every fiber, including
zero fibers. Its divisor is two. This larger construction is only a proof/test
reference. The raw witness encoder and decoder have both inverse laws.

## Evidence and limits

The 565-case ILP library gives 4,520 exact/tagged profiles: 2,916 complete tiny
target spaces, 1,580 complete native model sets with sampled invalid worlds,
and 24 explicitly cost-only profiles. It checks 41,728 source worlds, 516,869
target worlds, 35,316 source inverse pairs and the same number of target inverse
pairs. Thirty corruptions must fail. The independent oracle uses integer dot
products and source-derived size algebra; Lean emits the actual typed maps and
raw ordered clauses. The 1,856 positive exact/tagged comparisons strictly
increase counts; all 392 zero comparisons stay zero.

Boundaries include mixed/reordered/contradictory rows, unused variables, empty
systems, every ternary clause and each seven-clause omission, signed/zero
coefficients, long prefixes, and coefficient widths through 129. Large declared
headers are checked as costs only. Five ILP Python methods include a complete
constructor dominance sweep and exact savings for arithmetic-only systems.

Canonical evidence is [formal/verification.json](formal/verification.json).
The current scoped proofs establish correctness and dominance of these
constructors. Other row simplifications, larger-helper or width-four frontiers,
optimal complete transforms, Python-interpreter/machine-runtime verification,
competitive solver benchmarks and remaining k=50 obligations are open.
Arithmetic endpoint specialization and seeding are established techniques;
literature-first construction or formalization novelty is unestablished.
