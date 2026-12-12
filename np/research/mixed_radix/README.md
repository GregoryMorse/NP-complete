# Candidate exact mixed-radix SAT encoding

The encoder uses the same variable choices and clause equalities as the
registered positional map. It chooses the slack width and radix separately
for each raw clause length. Lean verifies the ordered tape, both witness
maps, count recovery and size comparison. The executable selector compares
the two positional suffixes after a fixed exact CNF prefix. The research
selector and the registered default have separate entry points. Literature
priority is unestablished. [Lean compiler](SatMixedSum.lean) · [Selector](numeric_routes.py) ·
[Audit](../../results/sat-mixed-radix-lean.json).

For clause $j$ of length $k_j$, let $q_j$ be the least number of bits
with $k_j\le 2^{q_j}$ and let $C_j=2^{q_j}$. Set the clause radix to
$B_j=\max(C_j+1,k_j+C_j)$ and its place value to the product of earlier
radices. The variable digits have radix three. Each clause contributes
$q_j$ slack items and each variable contributes its two choice items.
Thus $N=2n+\sum_j q_j$. The remaining width and payload fields are
computed from the actual emitted integers.

For every selection, the largest clause digit is $k_j+C_j-1$, obtained
by choosing all variable items and all slack items. The target digit is
$C_j$. Both fit exactly when the radix is above their maximum. The
variable digit can reach two and its target is one. These observations
prove the coordinatewise radix minimum in the format that requires no
carry for any selection and fixed binary slack rows. A final unused radix
does not affect the output payload. The slack length is minimal when the
format requires all deficits for one through $k_j$ satisfied occurrences.
Actual reachable deficits, other witness layouts, and arbitrary target
encodings are outside these hypotheses.

Comparing with the uniform constructor, each mixed radix is at most the
uniform base, and each retained slack bit exists in the old row. Every
matched choice or slack coefficient and the target are bounded by their
uniform counterparts. The item count and common field widths therefore
do not increase. Per-digit division and remainder recover the same
one-choice equations and uniquely force each slack word.

The saving survives the current positive Partition map when $n>0$ and
$m>0$. Let $P_j$ be the clause places and $V_i$ the variable places.
Then $S-T=\sum_i V_i+\sum_j(k_j-1)P_j>0$, because the first variable
place exceeds the sum of all clause places. Also
$2T-S=\sum_j(C_j+1-k_j)P_j>0$. The forward Partition map therefore
uses its positive high anchor, of weight $2T-S$. Both the differences
$C_j+1-k_j$ and the places are bounded by the corresponding old
values, so its weight also does not increase. The normalized map is exact.
Raw witnesses have two opposing orientations on every nonempty target, so
division by two recovers the original source count. The empty target has
divisor one. When the CNF has no clauses, the two Subset Sum item multisets
and target integers coincide. When it has no variables and at least one
clause, both routes produce the constant false Partition target. These
branches complete the Partition size comparison for arbitrary declared
CNF tapes. Knapsack preserves the Subset Sum comparison by copying each
weight and target field. [Partition inequalities](SatMixedPartition.lean) ·
[Boundary cases](SatMixedPartitionBoundaries.lean) · [Suffix transport](SatMixedPrefix.lean).

## Optimal digit order and common field widths

This comparison fixes the per-clause minimum slack widths and radices.
It allows clause permutations followed by the radix-three variable digits.
Assume at least one variable and one clause, with no empty clause.

For adjacent low-to-high digits \((d,b)\) and \((e,c)\), their
contribution is \(d+be\). In the reverse order the contribution is
\(e+cd\). Later places agree because \(bc=cb\). The first order costs
no more exactly when \(d/(b-1)\ge e/(c-1)\). Repeated adjacent exchanges
prove that sorting clause digits by decreasing \(C_j/(B_j-1)\) minimizes
the target integer and its bit width. Each clause ratio is strictly
above the variable ratio \(1/2\), so the same order also minimizes
the target if variable digits are allowed to interleave. For nonempty
clauses the anchor ratio is \(2C_j/(B_j-1)-1\). The same sorting
minimizes the anchor among clause permutations.

Let \(P\) be the product of the clause radices and \(V=P3^{n-1}\)
the last variable place. The maximum item \(W\) and target \(T\) of
every clause permutation satisfy \(V\le W\le T<2V\).
The last variable's items give the lower bound. Every item fits
coordinatewise under the target digits. The clause part of the target
is below \(P\), and the variable part is \(P(3^n-1)/2\), giving the
upper bound. The same interval holds under any ordering of the
variable labels after the clause block. At most one power-of-two
boundary lies strictly inside \([V,2V)\). If an order attains the
smaller target width across that boundary, its item width is also
small. If the target width is constant, use an item-width minimizer.
Thus these two bit-width coordinates have a simultaneous minimum in
the clause-first layout. The high anchor is below \(P\) because each
anchor digit fits its radix. The Partition item width therefore equals
the Subset Sum item width for every candidate order.

The scalar target minimizer can still miss the minimum item width.
For one variable with positive repeated literals, clause order
\((10,6)\) gives \(T=588,W=530\) and order \((6,10)\) gives
\(T=596,W=510\). Their target widths are both ten, but the latter
uses nine item bits. The converse control uses \((3,5,12)\)
and \((3,12,5)\): both use twelve item bits, with target widths
twelve and thirteen. When an unused variable is available, putting
it last attains \(W=V\). Together with target sorting this gives a
polynomial-time simultaneous minimizer in the clause-first layout
for that source family. Finding an item-width-minimizing order for
general sources remains open.

Replay with `python np/research/mixed_radix/compare.py`. The prototype
checks all small source and target worlds up to the stated limits,
both inverse directions and same-source raw versus exact Partition counts.
Larger cases check emitted coefficients and bit boundaries. The ordering
check exhausts clause permutations for the eligible small profiles and
checks both strict width controls. See the
[verification receipt](verification.json) for exact coverage and hashes.

The Lean replay runs with `python -Bum np.research.mixed_radix.verify_lean`.
It compares the ordered integer tapes and both ordinary and tagged witness
maps. Source enumeration covers up to six variables, and complete target
witness sets cover up to nine item bits. Larger outputs have independent
counts up to 24 item bits and tape checks above that bound. The audit includes
empty formulas and clauses, the eight-clause 3-SAT contradiction, repeated
and opposite literals, unused variables, and widths around binary boundaries.
The kernel-checked witness maps quantify over all valid tapes. Python
correspondence is checked on these replay cases. [Lean audit](../../results/sat-mixed-radix-lean.json).
