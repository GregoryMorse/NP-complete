# Helper growth for retained OR in width-three CNF

Consider an isolated OR on \(k\) indexed Boolean ports, all retained
as distinct target coordinates. The target must project onto exactly
the satisfying boundary assignments. An exact encoding has one
completion per satisfying boundary. A strict uniform encoding has
the same positive number \(q>1\) of completions at each satisfying
boundary. Let \(H\) count private helper variables.

For each of the three contracts, the optimal growth of \(H\) is
\(\Theta(\sqrt{k})\) for \(k\ge4\). The upper bounds below use
\(O(k)\) clauses. The clause and occurrence minima for the decision
contract are separately \(k-2\) and \(3k-6\). The standard forward
chain attains those two coordinates. It needs \(k-3\) helpers there.
The grid layout can use fewer helpers in exchange for additional
clauses and occurrences. These are results for fully retained
projection. The width-three lower bounds passed a standalone Lean
audit. Literature priority and canonical integration are pending.

## Lower bounds

Set every port false and take an inclusion-minimal unsatisfiable
subformula of the residual helper clauses. A clause containing a
negative port was already satisfied and does not enter the core.
For each port \(i\), some originating core clause must have a
positive occurrence of \(i\). Otherwise the core would persist
when only \(i\) is set true, violating projection completeness.

An unsatisfiable core for \(k\ge4\) cannot contain an empty residual
clause. Such a clause would be a core of its own, and the originating
width-three clause could cover at most three ports. Normalize the
residuals by removing duplicate literals. A minimal core cannot use
tautological residuals or two logically identical residuals. A unit
residual can cover at most two ports. A residual with two distinct
helper literals can cover at most one. Three distinct helper
literals leave no room for a port. There are at most \(2H\) unit
residuals and \(4\binom H2\) binary residuals. Thus
\[
 k\le4H+4\binom H2=2H^2+2H.
\]
Every exact or uniform fiber condition implies the same projection
requirement.

A minimally unsatisfiable CNF with \(m\) clauses has at least
\(2(m-1)\) literal occurrences. If it has an empty clause, then
\(m=1\). If it has neither a unit nor an empty clause, all clauses
have at least two literals. Otherwise take a unit \(u\). No other
clause contains \(u\), since it would be redundant in the presence
of the unit. Some other clause contains \(\neg u\), since otherwise
the unit could be added to any model of the other clauses by setting
its variable alone. Setting \(u\) true deletes the unit and at least
one occurrence of \(\neg u\). The remaining \(m-1\) clauses are
minimally unsatisfiable. For each removed residual clause, a witness
for removing the corresponding original clause still satisfies
the unit and therefore restricts to the required witness. Induction
gives the claimed lower bound.

If there are \(m\) residual core clauses, the originating clauses
therefore contain at least \(k+2(m-1)\) literals. Width three implies
\(k\le m+2\). Thus \(M\ge k-2\) and \(L\ge3k-6\) for the entire
target. At equality in both, the core has exactly \(k-2\) clauses
and \(2(k-3)\) residual occurrences. Each unit elimination in the
argument must remove exactly two literals, and a nontrivial
equality case must have a unit. The eliminations use \(k-3\) distinct
helpers. This proves the helper minimum at the decision chain's
clause and occurrence minima.

## A grid of functional selectors

Place one boundary bit in each of the first \(k\) cells of an
\(r\) by \(s\) row-major grid, with \(r=\lceil\sqrt{k}\rceil\)
and \(s=\lceil k/r\rceil\). Select exactly one row and one column.
For an axis of length \(a\), use \(a\) choice bits and \(a-2\)
prefix bits. The prefixes encode the disjunction of the choices
up to the indicated position. Three clauses define each prefix,
one binary clause prohibits a further choice once a prefix is
set, and a final binary clause requires a choice. This uses
\((2a-2,4a-6,9a-14)\) helpers, clauses and occurrences. Each
axis choice has exactly one extension.

For an occupied cell \(i,j\) with boundary bit \(x\), the row
\((\neg y_i,\neg z_j,x)\) says that the selected cell must be
true. An unoccupied cell is blocked by \((\neg y_i,\neg z_j)\).
The decision variant has one completion per true port, so its
OR count is \(k2^{k-1}\). For \(k\ge3\) this is larger than
\(2^k-1\) and is not an integer multiple of it.

The exact variant chooses the first true cell. If \(x\) is in a
row before the last row, add the implication \(x\to p_i\), where
\(p_i\) is the row prefix. It forces the selected row to be no
later than any true cell's row. Within the selected row use
\((\neg y_i,\neg x,q_j)\) for cells before the last column. This
forces the selected column to be the first true column in that
row. The chosen cell must itself be true. The first true port
therefore gives the unique extension. The strict reference
declares one free tag with two values. It has exactly twice the
source count and is dominated by the exact layout in size.

Writing \(E_r=\min(k,(r-1)s)\) and \(E_c=k-\lfloor k/s\rfloor\),
the exact output coordinate formulas are

| Variant | Helpers | Clauses | Literal occurrences |
|---|---:|---:|---:|
| Decision | \(2r+2s-4\) | \(rs+4(r+s)-12\) | \(2rs+k+9(r+s)-28\) |
| Exact | same | decision \(+E_r+E_c\) | decision \(+2E_r+3E_c\) |
| Strict reference | exact \(+1\) | same as exact | same as exact |

At \(k=64\), the exact grid uses 28 helpers, 228 clauses and
588 occurrences. The exact prefix chain uses 61 helpers, 184
clauses and 430 occurrences. Neither vector dominates the other.
The results do not classify every Pareto point or prove optimum
constants in the \(\Theta(\sqrt{k})\) bound.

## Whole CNFs

The direct prototype substitutes each signed source literal occurrence
for its corresponding grid port and allocates disjoint helper IDs per
wide clause. The source assignment already fixes the truth values of
every occurrence, including repeated or opposing literals. A satisfying
source assignment receives exactly one completion per wide clause in
the exact variant. In the decision variant the number of completions
is the product of true literal occurrence counts over the wide clauses.
The strict reference adds a single global free bit. Short clauses are
copied, including empty clauses. Exact output coordinates sum the
individual wide-clause parameters, with the source declaration,
unchanged short rows and optional global tag included.

## Related constructions

Chen's Section 2 uses the same row-major dimensions in a two-product
at-most-one encoding. This OR construction uses two functionally encoded
exactly-one axes and checks the selected cell. Pottonen's Theorem 32
selects the first true literal on a chain to preserve SAT counts. The
rule here uses the axis prefixes to enforce first-true selection in
linear clause count. Priority for the retained OR bounds and the
counted grid remains open. [Chen, 2010](https://www.it.uu.se/research/group/astra/ModRef10/papers/Jingchao%20Chen.%20A%20New%20SAT%20Encoding%20of%20the%20At-Most-One%20Constraint%20-%20ModRef%202010.pdf) ·
[Pottonen, 2005](https://pottonen.kapsi.fi/di.pdf)

## Fixed target width \(w\)

The argument extends to any fixed \(w\ge3\) and source arity \(k>w\).
An essential helper residual of length \(j<w\) can carry at most
\(w-j\) ports. Canonical residuals use distinct variables and are
nonempty, non-tautological and pairwise different. There are at most
\(2^j\binom Hj\) such residuals of length \(j\). Therefore
\[
 k\le \sum_{j=1}^{w-1}(w-j)2^j\binom Hj.
\]
This forces \(H=\Omega(k^{1/(w-1)})\) for fixed \(w\).

Use \(d=w-1\) exactly-one axes with the same functional prefix
construction. Give every occupied cell one true-port guard
with \(d\) negative choices and one positive port. Give every
unoccupied cell a guard with just the negative choices. For
the exact variant, an active cell constrains the selected
coordinate on axis \(j\) whenever the earlier selected axes
match its coordinates. This is one clause with \(j-1\) negative
choice guards, the negative port and one positive prefix
literal. The clauses have width at most \(w\). Together they
force the first active cell in lexicographic order. The strict
reference adds one free tag.

For axis lengths \(a_j\ge2\), write \(A=\prod_j a_j\),
\(U_j=\prod_{\ell>j}a_\ell\), and
\[
 E_j=\left\lfloor\frac{k}{a_j U_j}\right\rfloor(a_j-1)U_j
   +\min\bigl(k\bmod(a_j U_j),(a_j-1)U_j\bigr).
\]
Here \(E_j\) counts cells with a port whose coordinate on axis \(j\)
comes before that axis's final coordinate. The exact destination's
helpers, clauses and occurrences are respectively
\[
 \sum_j(2a_j-2),\qquad
 A+\sum_j(4a_j-6)+\sum_j E_j,\qquad
 dA+k+\sum_j(9a_j-14)+\sum_j(j+1)E_j.
\]
Delete the \(E_j\) terms for decision. Add one helper for the
strict reference. Taking each \(a_j=\lceil k^{1/d}\rceil\)
gives \(O(k^{1/(w-1)})\) helpers and \(O(k)\) clauses for fixed
\(w\), so the helper growth is optimal for all three contracts.

The minimal-core occurrence argument also gives exact decision
minima \(M_*=\lceil(k-2)/(w-2)\rceil\) and
\(L_*=k+2(M_*-1)\). A width-\(w\) chain attains them by carrying
one private summary between successive clauses. The two end
clauses each have room for \(w-1\) source ports, and every inner
clause has room for \(w-2\). At the simultaneous minima the
unit-removal argument forces \(M_*-1\) helpers. The isolated
prototype supports any width bound at least three. It caps the axis
count for tiny inputs and balances adjacent integer lengths so the
number of cells stays below \(2k\). The whole-CNF prototype uses
the width-three layout.

Run `python -m np.research.retained_or.verify` from the workspace. The
checks exhaust the complete decision, exact and strict targets through
arity eight, compare the two counted versions on identical positive
and false boundaries, and check exact output coordinates through
arity 4,096. Replay also exhausts 598,016 target worlds against width
bounds four through six and checks larger exact size vectors. The
additional host replay checks signed, repeated and interacting rows
and both zero-variable conventions over 265 CNFs.
[Evidence](verification.json).

The standalone Lean audit checks the arbitrary width-three CNF lower
bounds, the helper count at the joint decision clause and occurrence
minimum, and the general-width minimal-core capacity lemma. It also
proves \(k\le w(2H+1)^{w-1}\) for any pointwise retained-port reduction
to width \(w\), by counting ordered helper residuals in a minimal
zero-core. The proof checks the emitted width-three axis, cell and prefix comparison rows for
arbitrary dimensions. For each retained boundary assignment, the
decision completions are in bijection with its true ports. The exact
layout selects the least true port and has a unique completion. The
strict layout adds one unconstrained bit and has exactly two. An all-false
boundary has no completions. The proof tracks exact clause and occurrence
counts via the numbers of emitted row and column checks.

The whole-CNF proof concatenates private helper intervals in input row
order. It keeps short clauses verbatim and substitutes signed literals
into each wider grid. Repeated literals, shared source variables, unused
declarations and both zero-variable conventions follow from the same
assignment bijections. Decision uses a canonical accepted extension.
The exact compiler has both witness inverses. The strict compiler adds
one global free bit for a divisor of two, including on an empty formula.

Run `python -m np.research.retained_or.verify_lean` with the current
canonical Lean build. The standalone audit checks 201 declarations. It
compares 30,502 signed rows and 96 witness profiles in 32 isolated
layouts through arity 4,096. The whole-CNF replay compares 9,755 signed
rows and 991 witness profiles in 267 signed formulas. The all-width
emitter proof and the finite-arity Pareto description are open.
[Lower bound](formal/RetainedOR.lean) · [Grid witness proof](formal/GridWitnesses.lean) · [Whole-CNF proof](formal/GridCompiler.lean) · [Lean evidence](lean_verification.json).
