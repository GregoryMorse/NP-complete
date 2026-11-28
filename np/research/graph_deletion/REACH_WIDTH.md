# Clause-width optimality for deletion reachability

Lean proves that the fixed width-three compiler emits only clauses of width at most three, for every input size and each direct, unary, binary, or inactive budget. Direct subset clauses and binary comparison clauses pass through the inline prefix compiler. The unary counter and binary adder preserve the width cap as their gates are allocated or reused. The width bound then composes with each of the four graph stages. [Script proof](DeletionScriptWidth.lean) · [Budget proof](DeletionBudgetWidth.lean) · [Graph composition](DeletionReachWidth.lean)

The maximum width of three is necessary in the worst case among CNFs whose satisfying assignments project exactly to valid raw deletion masks. This class permits arbitrary auxiliary bits. In each problem, a triangle or directed three-cycle at budget one admits each singleton deletion, while their coordinatewise majority is the all-retained mask and is invalid. Every width-two CNF is closed under coordinatewise majority, and projection preserves that property. The lower bound applies to any positive extension multiplicities, including exact fibers and uniform fibers with a known divisor. Lean proves that the reachability encoders attain width three on the four obstruction instances. [Width lower bound and attainment](DeletionWidthOptimum.lean)

Auxiliary count, clause count, and literal count require separate lower bounds.

Run `python -m np.research.graph_deletion.verify_reach_width` to audit these proofs and compare compiler parameters against Python. The replay covers budgets at zero, below the slot count, equal to it, and above it. It checks narrowing for both direct subset clauses and binary comparisons, and enumerates every raw mask on the four obstruction instances.

The audit checked 56 Lean declarations and 50 budget profiles. Each of the four obstruction profiles matched Python and accepted exactly the three singleton masks. Peak job memory was 974 MB. [Audit](../../results/graph-deletion-reach-width-lean.json)
