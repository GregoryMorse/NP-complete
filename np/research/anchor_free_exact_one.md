# Signed terminal forcing and downstream sign costs

The signed compiler has a compact alternative that retains the same
source witnesses. The anchor-based construction remains useful when the
next reduction requires positive triples.

## Compact SAT and 3SAT compiler

The compact constructor retains the source labels and replaces each nonunit
clause with a sequence of fully defined binary OR gates followed by a single
binary assertion. The OR gate writes its output and three private slack
variables into one four-bit block. If the remaining clause is $a\lor b$,
$R(\neg a,\neg b,h)$ asserts it and determines $h=a\land b$. The unit
assertion is $R(a,\neg a,\neg a)$. All three constructions allow either sign,
and repetitions or opposite source literals still have unique extensions.
Decoding projects onto the declared source labels.

Let $m$ count the source clauses, $G_j=\sum_c\max(0,|c|-j)$, and
$t=\#\{c:|c|\ge2\}$. A live nonempty instance has the following exact
signed sizes. Occurrences equal three times the triple count.

| Construction | Variables | Triples |
|---|---:|---:|
| Registered anchored | $n+2+4G_1$ | $1+m+3G_1$ |
| Compact | $n+4G_2+t$ | $m+3G_2$ |

Both use $n$ variables and zero triples for an empty conjunction, including
unused declared labels. A source empty clause maps to a fixed contradictory
one-variable triple. Since $G_1=G_2+t$, the signed savings on the live
nonempty branch are $2+3t$ variables and $1+3t$ triples. Lean checks the
layout sizes and both witness inverses for both policies. The registered
SAT and 3SAT adapters supply the final step of 28 audited compositions.
The compact policy is callable as `compact_sat_to_exact_one` in
`research/exact_one_reverse/compact.py`.
[Compiler and route audit](../results/exact-one-reverse-routes-lean.json).

### Size optimum for independent binary gate layouts

Consider encodings that retain the source coordinates, use an independent
full-domain signed exact-one OR gate for each materialized internal node
of a binary OR tree, and assert the two root inputs with a separate
terminal. Each gate has a fresh output, its own helper variables and its
own triples. Unit clauses use separate assertions. The tree keeps all
source literal occurrences as leaves. A full-domain cell must admit the
complete independent truth table even when an instance connects repeated
or opposite literals to it.

The existing Lean gate bounds require three triples and three private
helpers besides the gate's three ports. The output port is also fresh.
Every clause of width at least two uses exactly $|c|-2$ materialized
nodes in this class. The binary assertion needs a triple and at least
one helper. With two retained labels alone every triple repeats a label.
Repeating a literal with the same sign excludes a positive input to OR2.
Repeating it with opposite signs leaves a unary condition, which also
excludes a positive input. A unit needs at least one triple and can use
zero helpers. These independent local bounds sum to the compact sizes
in the table. The optimum concerns the stated cell decomposition.
An isolated relation may instead use a different gadget topology, and
formula-wide sharing is a separate size problem.
[All-helper OR gate row bound](../formal/NPFormal/GlobalExamples.lean) ·
[Functional OR gate helper bound](../formal/NPFormal/RepresentationBounds.lean) ·
[Binary terminal minimum in Lean](../results/exact-one-terminals-lean.json).

### Downstream positive triples

For the compact layout, let $S$ contain every unit label, the positive
labels of every binary row, the negatively signed labels in all but
the last position of each wider row, and a wider row's last label
when its source sign is positive. Its negative label count is
$r=G_2+|S|$ on the live branch. The existing positive converter adds
$r+2$ variables and $r+1$ triples when $r>0$.

For three positive unit clauses, the anchored positive image has
$(n,m)=(5,4)$ and the compact positive image has $(8,7)$. Both count
one witness. For a single positive binary clause they give $(11,7)$
and $(7,4)$, respectively, and both count three. These examples show
why both layouts can be useful when the destination must be positive.

## Earlier anchor-free unit-only variant

The current SAT-to-signed-exact-one constructor uses a false/true anchor pair, R(F,F,T), then forces each final literal a with R(a,F,F). In the signed relation the alternative terminal R(a,-a,-a) is true exactly when a is true. It therefore needs no anchor variables. Each binary OR already has its unique three-helper extension without constants.

For a CNF with n declared variables, m nonempty clauses and G=sum(max(width-1,0)), emit the existing exact-one OR chains, then R(last,-last,-last) for each clause. Helpers follow the existing functional encoder. Projecting back to the n source variables is a bijection: every OR output/helper is fixed, and terminal triples impose exactly the original clauses. Repetitions, signed literals and unused declared inputs remain explicit. The empty conjunction retains n variables and no constraints; an empty clause maps to the existing one-variable false triple.

For the non-false branch, exact output counts are

```
N = n+4G; M = m+3G; L = 3m+9G.
```

The registered nonempty construction has N=n+2+4G and M=1+m+3G, so this saves two variables, one constraint and three occurrences in the signed target. This is a mathematical construction/correctness argument; it is not yet another registered implementation.

## Downstream costs for the unit-only variant

Let S_minus be source variables used negatively, and S_unit_plus the variables in positive unit clauses. The old distinct-negative-variable count is G+|S_minus|. The candidate count is G+|S_minus union S_unit_plus|. If L_minus is the number of source negative literal occurrences and t counts nonunit clauses plus positive unit occurrences, the candidate has L_minus+2G+2t negative occurrences, compared with L_minus+2G in the old construction.

The existing signed-to-positive conversion is identity when r=0. Otherwise it adds r complement variables plus a false/true pair and r+1 constraints. Consequently smaller signed N,M,L need not mean a smaller positive image.

For source clauses (x1),(x2),(x3), both constructions count one witness. The registered target has (N,M)=(5,4), is already positive, and stays (5,4). Signed terminal forcing gives (3,3), but its positive conversion gives (8,7). These four native targets are exhaustively counted in test_optimality_families.py. The retained construction must be chosen under the actual downstream objective, with negative-variable statistics included.

## Signed XOR phases

The exact-one XOR gadget

```
R(-a,u,v), R(-b,u,w), R(-z,v,w)
```

has three negatively used ports. Complementing a and b preserves z=a XOR b and gives

```
R(a,u,v), R(b,u,w), R(-z,v,w).
```

Both have six variables, three constraints, nine occurrences, and four total witnesses. The second has only one negatively used variable. Under the current positive conversion its image has nine variables and five constraints, compared with eleven and seven. The portfolio now uses this spelling. This is a checked symmetry transport, not a new synthesis/minimum claim for positive-only gadgets.

Similarly, complementing every literal of one NAE triple preserves that triple exactly. The OR row NAE(a,b,-z) can be written NAE(-a,-b,z). With the two implication rows already containing -a and -b, this reduces the standalone gadget's negatively used variables from three to two, while increasing negative occurrences from three to four for positive ports. Such syntax choices can change a later positive encoding even when the signed witness set is identical. Sign-aware objectives and their Pareto tradeoffs must be named separately from the N,M,L optimum.

## Retained-input OR lower bounds for signed exact-one

Let $R$ be the signed exact-one triple relation. The class retains the
$k\ge 3$ distinct input labels and permits any finite number of private
Boolean labels, either sign and repeated literals. The contract projects
to exactly the nonzero input words. An exact or fixed-divisor contract
additionally requires a positive uniform number of lifts.

A row containing two different retained inputs can set both of their
signed literals true in some nonzero input word. That row rejects that
word regardless of its helpers. Two same-sign occurrences of one input
likewise exclude a positive input. If an input appears in both signs in
one row, that row imposes a condition only on its third literal. Each
retained input must affect a row to distinguish its one-hot word from
zero. The gadget therefore needs at least $k$ rows.

Suppose there are exactly $k$ rows. Each row has one retained literal
occurring once and two private literals. Each retained input appears in
its own row only. Let $u$ be the input making all retained literals true.
If $u=0$, a private label with opposite signs in two occurrences is
necessary to rule out zero. Turning on an input whose row contains
neither occurrence leaves that contradiction intact. There is such a
row because $k\ge 3$. Thus $u$ is nonzero and admits a witness. Every
private literal must be false in that witness, so all occurrences of
each private label have the same sign.

Whenever flipping just the input of row $i$ in $u$ gives a nonzero
word, one private literal of that row must turn true in an extension.
Its label cannot appear in another row, which still forces both of
its private literals false. The label also cannot occupy both slots
in row $i$, since then both would turn true together.

If at least two retained literals are positive, flipping one of them
in $u$ still leaves a nonzero word. Its row therefore has a private
literal with no other occurrence, and at the zero input the row can
always be satisfied by choosing that literal opposite to its other
private literal. The remaining rows admit a witness when only that
input is switched on, so they also admit the same witness at zero.
This would give a witness at zero for the entire gadget. Consequently
only one retained literal is positive.

Write that positive row as $R(x,a,b)$, treating $a$ and $b$ as signed
private literals. At zero its literals $a,b$ must have different
values. Each remaining row at zero forces both of its private
literals false. To make the whole gadget fail at zero, both of
$a,b$ must be among those forced literals. Their labels are distinct
because changing any negative input alone must make the positive row
satisfiable. Turning on just one negative input must release one of
$a,b$ from every force on it. Therefore each negative row is the
unique other row containing one of these two labels. This leaves room
for at most two negative rows. For $k\ge 4$, even decision requires at
least $k+1$ triples.

For $k=3$, this argument characterizes every three-row decision
encoding, up to renaming and private sign changes. Each negative row
has a private helper of its own by the single-flip argument at $u$,
and the rows share different helpers with the positive row. The
layout is $R(x,a,b)$, $R(\neg y,a,c)$, $R(\neg z,b,d)$. Its fiber over
$(1,0,0)$ has one assignment to used helpers. Its fiber over $(0,1,1)$
has two. Unused labels multiply both counts equally. Thus three rows
cannot support any positive uniform divisor.

Bura presents this same decision gadget after relabeling the inputs
and helpers. The preprint describes the transformation as
parsimonious. The two unequal positive fibers below give a
counterexample for the displayed construction.
[Bura, Proposition 4.1 and §1](https://arxiv.org/pdf/1808.02821v6#page=9).

Adding $R(a,d,e)$ with fresh $e$ gives an exact four-triple encoding.
The added row rules out precisely the lift of $(0,1,1)$ in which
$a=d=1$ and determines $e$ on every other lift. The following boundary
counts use the column order $x,y,z$ and include every assignment to
the declared private labels.

| Input | Three-row decision | Four-row exact |
|---|---:|---:|
| 000 | 0 | 0 |
| 001 | 1 | 1 |
| 010 | 1 | 1 |
| 011 | 2 | 1 |
| 100 | 1 | 1 |
| 101 | 1 | 1 |
| 110 | 1 | 1 |
| 111 | 1 | 1 |

### Helper minima from the parity relaxation

Every exact-one row gives an odd-parity equation over its three signed
literal values. Let $A$ be the affine space of solutions to those
equations, with projection onto the retained inputs. It projects onto
all $2^k$ inputs since it contains the $2^k-1$ nonzero inputs, more than
any proper affine subspace of $\mathbb F_2^k$. Each retained input
occurs alone and once in a substantive row, so its parity equation
determines it from the helper bits. If there are $h$ helpers, this
gives $\dim A\le h$.

Within $A$ a row rejects exactly the assignments where all its
literals are true. This set is empty or affine of codimension at most
two in $A$, since odd parity determines the third value when two are
true. The same holds in every affine subspace of $A$ containing all
valid witnesses. Such a subspace still projects onto all inputs. If
its dimension were $k$, the projection would be bijective. Exactly
one point, over the zero input, must be rejected. But any nonempty row
rejection set in this dimension has at least $2^{k-2}$ points. For
$k\ge 3$ this is impossible, so at least $k+1$ private helpers are
necessary.

For $k\ge4$, dimension $k+1$ is also impossible. The projection then
has a one-dimensional kernel. A nonempty rejection set whose
direction contains the kernel rejects both lifts on its whole
projection, an affine set of dimension at least $k-2$. This would
reject a nonzero input. Thus each nonempty rejection set projects
injectively and its image has dimension at least $k-1$. The two
zero lifts must be rejected by distinct rows. Their projected
rejection sets both contain zero and intersect in dimension at least
$k-2$. Over the intersection their lifted points differ by an
affine function into the one-dimensional kernel. They differ at
zero, so they also differ at some nonzero point when the
intersection has dimension at least two. This rejects both lifts of
that nonzero input. Consequently every affine section containing all
valid witnesses has dimension at least $k+2$ when $k\ge4$.

For OR3 with four helpers or for $k\ge4$ with $k+2$ helpers, the
parity relaxation has full helper dimension. Projection to its
helpers is a bijection.
A row without a substantive retained literal would impose a
nontrivial parity equation on helpers. This includes rows with a
complementary pair of input literals, whose parity then fixes
their third literal. With a substantive retained literal the two
private labels must be distinct, since otherwise the parity
equation makes that input constant. Any two substantive rows for
the same input must use the same pair of helper labels to give the
same affine value of that input. Their signs either agree or
differ in two positions, by parity. If they differ, satisfying
both exact-one equations forces the unchanged literal false.
An unchanged retained literal cannot be fixed over all nonzero
inputs. An unchanged helper literal would put all valid witnesses
in an affine section of $A$ of one lower dimension, which the
dimension arguments already exclude. Therefore such a realization
can have only $k$ distinct substantive triples up to reordering.
For OR3 their decision fibers are nonuniform. For $k\ge4$ even
decision needs more than $k$ triples. Thus at least $k+3$ helpers
are necessary for $k\ge4$.

For isolated OR3, the decision construction attains the minima of
three triples and four helpers. The exact construction attains
four triples and five helpers. Any positive uniform divisor needs
at least those same dimensions. Each triple uses three literal
occurrences. The exact minimum row count at higher arities remains
open here.

## Retained-input OR lower bounds for signed exact-one

Let $R$ be the signed exact-one triple relation. The class retains the
$k\ge 3$ distinct input labels and permits any finite number of private
Boolean labels, either sign and repeated literals. The contract projects
to exactly the nonzero input words. An exact or fixed-divisor contract
additionally requires a positive uniform number of lifts.

A row containing two different retained inputs can set both of their
signed literals true in some nonzero input word. That row rejects that
word regardless of its helpers. Two same-sign occurrences of one input
likewise exclude a positive input. If an input appears in both signs in
one row, that row imposes a condition only on its third literal. Each
retained input must affect a row to distinguish its one-hot word from
zero. The gadget therefore needs at least $k$ rows.

Suppose there are exactly $k$ rows. Each row has one retained literal
occurring once and two private literals. Each retained input appears in
its own row only. Let $u$ be the input making all retained literals true.
If $u=0$, a private label with opposite signs in two occurrences is
necessary to rule out zero. Turning on an input whose row contains
neither occurrence leaves that contradiction intact. There is such a
row because $k\ge 3$. Thus $u$ is nonzero and admits a witness. Every
private literal must be false in that witness, so all occurrences of
each private label have the same sign.

Whenever flipping just the input of row $i$ in $u$ gives a nonzero
word, one private literal of that row must turn true in an extension.
Its label cannot appear in another row, which still forces both of
its private literals false. The label also cannot occupy both slots
in row $i$, since then both would turn true together.

If at least two retained literals are positive, flipping one of them
in $u$ still leaves a nonzero word. Its row therefore has a private
literal with no other occurrence, and at the zero input the row can
always be satisfied by choosing that literal opposite to its other
private literal. The remaining rows admit a witness when only that
input is switched on, so they also admit the same witness at zero.
This would give a witness at zero for the entire gadget. Consequently
only one retained literal is positive.

Write that positive row as $R(x,a,b)$, treating $a$ and $b$ as signed
private literals. At zero its literals $a,b$ must have different
values. Each remaining row at zero forces both of its private
literals false. To make the whole gadget fail at zero, both of
$a,b$ must be among those forced literals. Their labels are distinct
because changing any negative input alone must make the positive row
satisfiable. Turning on just one negative input must release one of
$a,b$ from every force on it. Therefore each negative row is the
unique other row containing one of these two labels. This leaves room
for at most two negative rows. For $k\ge 4$, even decision requires at
least $k+1$ triples.

For $k=3$, this argument characterizes every three-row decision
encoding, up to renaming and private sign changes. Each negative row
has a private helper of its own by the single-flip argument at $u$,
and the rows share different helpers with the positive row. The
layout is $R(x,a,b)$, $R(\neg y,a,c)$, $R(\neg z,b,d)$. Its fiber over
$(1,0,0)$ has one assignment to used helpers. Its fiber over $(0,1,1)$
has two. Unused labels multiply both counts equally. Thus three rows
cannot support any positive uniform divisor.

Adding $R(a,d,e)$ with fresh $e$ gives an exact four-triple encoding.
The added row rules out precisely the lift of $(0,1,1)$ in which
$a=d=1$ and determines $e$ on every other lift. The following boundary
counts use the column order $x,y,z$ and include every assignment to
the declared private labels.

| Input | Three-row decision | Four-row exact |
|---|---:|---:|
| 000 | 0 | 0 |
| 001 | 1 | 1 |
| 010 | 1 | 1 |
| 011 | 2 | 1 |
| 100 | 1 | 1 |
| 101 | 1 | 1 |
| 110 | 1 | 1 |
| 111 | 1 | 1 |

These are row minima for isolated OR3. The four-row construction uses
five helpers. The helper optimum among four-row layouts and the exact
row optimum for higher arities require separate bounds.

## Positive complement-wire minimum

The registered B04 map declares one complement for each of the $r$
distinct negative source labels. With input dimensions $(n,m)$, its
destination dimensions are $(n,m,3m)$ for $r=0$ and
$(n+r+2,m+r+1,3(m+r+1))$ for $r>0$, in declared variables, triples and
literal occurrences. The first branch copies every source variable and
row. The second keeps the source label order, emits the false and true
reference row and $r$ complement bindings, and substitutes the complement
labels in the original rows. The witness lift appends the $r$ complemented
bits and $(0,1)$, and the inverse reads the first $n$ bits. The dense Lean
allocator proves acceptance, both inverse laws and the size formula.
The implementation audit compares the emitted tape and witness words with
Python, and counts every target word in 4,452 small profiles.
[Dense allocator and replay](../results/exact-one-positive-index-lean.json).

The same allocator composes with the signed compiler and its typed
prefixes. The route audit checks both inverse laws and factor one for
30 registered compositions. It compares 108 Python and Lean profiles,
including 78 complete target censuses.
[Composition audit](../results/exact-one-positive-routes-lean.json).

For $r>0$ the guard bank alone needs at least $r+1$ positive triples
and two reference wires in the following class. The tape uses only retained
inputs, $r$ designated complement wires and reference wires. Every
input must satisfy the tape with its intended complements and the same
fixed reference values. Every model of the tape must respect all $r$
complement relations. Extra reference assignments need only respect
the complement relations, so the bound also applies to decision and
uniform recovery in this class.

Compare the lifts of the all-zero and all-one input words. A row must
contain one retained bit, one complement and a false reference, or
it must contain one true and two false references. Each complement
must occur in the tape, since flipping a missing complement would
preserve all rows. Setting all retained bits and complements to false
and all references to true would satisfy every binding row while
violating the intended complement relation. Thus at least one row of
the reference-only kind is necessary. It uses both reference values.
The registered bank has one row per complement and one reference-only
row, attaining the two minima with a unique completion. Its lower
bounds apply to the bank with the original rows outside it.
[Lean lower bound and attained guard](../results/exact-one-positive-minimum-lean.json).
