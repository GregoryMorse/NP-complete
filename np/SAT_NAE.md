# SAT to normalized and raw NAE

The SAT and 3SAT adapters share one reference bit. Fixing that bit to
false gives the normalized NAE relation. Keeping both phases gives
raw NAE. A raw witness decodes by XORing each old label with the
reference bit. For each satisfying source assignment the gate values
are forced once the phase is chosen. Complementing the complete
target word exchanges the two lifts. The raw divisor is exactly two
for every input, including an empty conjunction or a contradiction.

## Exact destination sizes

Let $n$ and $m$ count the declared labels and indexed clauses of the
source CNF. If any clause is empty, both adapters emit one label and
one repeated-literal triple. Otherwise put
$G_j=\sum_{c}\max(0,|c|-j)$.

| Construction | Destination labels | Destination triples |
|---|---:|---:|
| Registered, with a final OR output per nonunit clause | $n+1+G_1$ | $m+3G_1$ |
| Compact, with the last literal in the terminal | $n+1+G_2$ | $m+3G_2$ |

The target has three literal occurrences per triple, and its maximum
width is three when it emits a triple and zero otherwise. The
normalized and raw variants have the same tapes and declared
dimensions. An empty conjunction has no triples and $n+1$ declared
labels. The reference gives the one free phase in the raw relation.

Each internal binary OR allocates one label and three NAE triples.
For a width-at-least-two SAT clause the final OR output can be dropped.
The terminal triple uses the last prefix value, the last input
literal, and the reference. Its truth is their binary disjunction
relative to the reference. The compact adapter saves exactly one
variable and three triples per such clause on the live branch.
Lean verifies the emitted layout, both witness inverses and the
closed formulas. The registered paths continue to use their original
constructions. [Witness and size audit](results/nae-reverse-routes-lean.json).

The ternary block appears in Lemma 3 of Liśkiewicz, Ogihara and Toda
(2003). Their first four clauses use the same OR helper and false
reference. For their CNF target, they add the literal-wise complement
of each clause to balance the number of one-true and two-true clauses.
In native NAE each complement pair is one constraint. The compact
compiler specializes to their block on three-literal source clauses
and uses the prefix construction for other widths.
[Published construction, pp. 135–136](https://www.sciencedirect.com/science/article/pii/S030439750300080X/pdf#page=7).

## Signed to positive NAE

The two B06 reductions preserve the full witness count, both with
and without the phase pin. Drop each triple containing a literal and
its opposite. Let $c$ count the retained rows, $b$ count those with
two distinct labels, and $r$ count distinct negative labels in the
retained rows. The three emitted layouts have these dimensions.

| Branch | Destination labels | Destination triples |
|---|---:|---:|
| At least one retained one-label row | $5$ | $10$ |
| No retained one-label row and $r=b=0$ | $n$ | $c$ |
| No retained one-label row and $r+b>0$ | $n+r+4$ | $9+2r+b+c$ |

The false branch is the complete simple triple system on five labels.
The copy branch retains the declared variables even when all clauses
are removed. The phase branch retains the first variable as the
shared phase and adds four phase labels. It allocates one separate
complement per negative label, and two triples enforce an opposite
pair using the two reference colors. The same template handles a
row on two distinct labels. Positive ternary rows retain their slot
order after substitution. Each emitted triple contributes three
literal occurrences. In both live branches the old word is recovered
by reading the original prefix, and every new value is determined
by it. Fixing the first bit therefore commutes with the map.

The registered composition into the raw target preserves the single
global divisor of two from B03. The normalized composition remains
exact. On $x\lor y$ the same target tape has three normalized and
six raw assignments. The audit checks 30 routes in each view,
236 cross-language profiles and both witness inverses on 8,904
exhaustive small direct profiles. The 30 normalized routes are
outside the selected k=50 endpoint set. Twenty-eight of the raw
routes are inside it. [Lean and Python audit](results/nae-positive-routes-lean.json).

With an independent positive header whose only two models are global
complements, five labels and nine triples are simultaneously necessary
and sufficient to force an opposite pair. The arbitrary finite-label
triple bound has a symbolic proof and an exhaustive replay of the
small cases. Lean checks the five-label bound, the fixed header's
nine-row bound, its two witness words and the lower bound of one
row per label for arbitrary unique-phase layouts.
[Minimum proof](research/nae_reverse/POSITIVE_ANCHOR.md) ·
[Checked components and finite replay](results/nae-positive-anchor-lean.json).

### Smaller positive instances by reusing the phase

The opt-in [wire compiler](research/nae_reverse/aliases/README.md)
orients variables used only negatively and uses an existing header
vertex for the complement of the first label. Write $h$ for the
number of mixed labels other than the first and $u$ for the binary
rows omitting it. In the phase branch the new dimensions are
$n+h+4$ labels and $9+2h+c+u$ triples. Without mixed labels or
binaries, the output has $n$ labels and $c$ triples. The impossible
branch stays fixed. The signed input and positive output have equal
counts under either common pin convention. Registered B06 is unchanged.

## Optimal isolated ternary terminal

Fix three distinct retained input labels and a false reference.
The complete signed triple catalogue allows repeats, signs and any
reuse of the retained or private labels. The independent certificates
show that no reference-only encoding realizes the disjunction, even
for decision projection. The compact exact encoding attains four
triples and twelve occurrences with one private helper. The proof
below gives the same lower bound for any finite private-helper
budget. Freeing the reference doubles each anchored fiber, giving
the same triple and occurrence minimum for raw factor-two counting.
Raw factor four is infeasible with one private helper.

Decision projection attains two triples and six occurrences. Lean
proves this minimum even when arbitrary finite private helpers are
allowed. In any one-triple candidate, each retained input must occur
because changing it alone from the all-false assignment changes
satisfiability. Those three inputs fill the entire triple. Complementing
them would then preserve NAE and admit the all-false assignment.
The two-triple construction has witness fibers of sizes one and two on satisfiable
assignments. A single divisor cannot recover the source count from
that construction. These bounds concern the isolated terminal with
its input labels retained. Whole-formula optimization across clauses
remains open.
[Exact terminal certificate](results/optimality/nae_terminal/anchored-exact.json) ·
[Lean decision, uniform lower bound and one-helper exact proofs](results/nae-terminal-lean.json) ·
[Raw factor-two certificate](results/optimality/nae_terminal/raw-uniform-two.json).

### Exact lower bound for any number of private helpers

Consider a signed triple with the reference fixed to false. Falsity
means that the three literal values are equal. The two equality tests
are affine equations over the free bits. If they are inconsistent,
the triple is a tautology and can be dropped. If both are identities,
the triple rejects every assignment and cannot occur in an encoding
with any satisfying assignment. The consistent rank-one case has
one nontrivial equality between literals, so satisfaction requires
the complementary equality. Its support comprises at most two free
bits. The rank-two case rejects exactly a quarter of all assignments
to the free bits.

A nontrivial equality involving only retained inputs rules out half
of the input assignments and so cannot preserve all seven positive
inputs. Consequently a rank-one triple in an exact encoding involves
a private helper. Solve its equation for that helper, substitute the
resulting signed literal or reference throughout the other triples,
and delete the rank-one triple. Every target witness is recovered
uniquely by extending with the eliminated helper. This preserves
every projected count and the triple format, including signed
repetitions. Repeat until each remaining triple rejects a quarter.

With no helper, a triple rejecting the all-false input either misses
a retained bit or uses all three without the reference. In the first
case a positive input still falsifies it. In the second case the
all-true input also falsifies it because all three literal values
flip together. Thus at least one helper is needed. With three or
fewer quarter-rejecting triples and at least two helpers, at least
a quarter of the worlds survive. This gives at least eight witnesses
and exactness requires seven. With one helper, two or fewer
quarter-rejecting triples likewise leave at least eight worlds. Any
remaining counterexample therefore has one helper and exactly three
quarter-rejecting triples.

Each of these triples must mention the helper because a
quarter-rejecting triple independent of it rejects two complete
input assignments. Each then has two distinct boundary labels, as
otherwise the equality tests would have rank at most one. For each
input it either leaves the helper free or forces one value. At the
all-false input, a pair of rows must force opposite values. Across
this pair, all three retained labels must occur. The pair must also
use the reference, since otherwise complementing all four free bits
would make the all-true input impossible as well. Hence the pair uses
each of the four boundary labels exactly once. Write $q$ for the
retained label paired with the reference and $x,y$ for the other two.
The first triple is active at $q=0$, where it forces a constant $h$.
The second is active when $x=y$ and forces $1-h$ at $x=y=0$ and $h$
at $x=y=1$. These activation rules follow from both triples being
active at all-false and the complement symmetry of the second.

The third triple must force a value at both $(q,x,y)=(1,1,0)$ and
$(1,0,1)$, where the first pair leaves both values free. Only the
boundary pair of $q$ with the reference or the pair $x,y$ can have
their signed literals agree at both inputs. In the first case the
third triple forces a constant whenever $q=1$. This conflicts with
one of the second triple's opposite values at $(1,0,0)$ and
$(1,1,1)$. In the second case the third triple forces opposite values
on the crossed inputs $x\ne y$. This conflicts with the first
triple's constant at one of the crossed inputs with $q=0$. Both
cases rule out a required source witness.

### Any positive uniform divisor

The exhaustive replay also excludes every positive uniform
multiplicity below four triples, including factors other than one
and two. Each of the three retained labels must occur because a
positive assignment differing from all-false only in that label
must be distinguishable. The reference must occur because, without
it, complementing all used bits would give both all-false and
all-true the same decision. At most five private names can therefore
occur among the nine literal occurrences of a three-triple encoding.
Removing unused private names and then padding to five rescales
every fiber by the same power of two and preserves uniformity.

The verifier deduplicates all signed triples by their truth masks
and keeps only masks leaving at least one lift of each positive
input. It inspects all one-, two-, and three-element subsets of the
380 remaining masks. Among the 14,190 subsets that project to OR3,
every one has at least two unequal positive fibers. The compact
block attains the resulting four-triple minimum with exact anchored
fibers and raw factor-two fibers. Free phase permits only even raw
fiber sizes.
[Exhaustive uniform-factor replay](results/nae-terminal-uniform.json).

### A helper-independent identity proof

The [new signed NAE proof](research/nae_reverse/fibers/README.md)
checks the four-triple lower bound in Lean without padding private
labels. It derives a linear identity on three positive fiber counts
for every three-row candidate projecting OR. The proof also covers
the raw divisor and passes the minimum to private formula blocks.
The [audit](results/nae-fibers-lean.json) compares the decision,
pinned exact and raw factor-two tapes. The two-row decision compiler
is now available through `np.research.nae_reverse.fibers.routes.build`.

## Uniform counting needs two more triples than decision

For $k≥3$ distinct retained arguments and one reference, any positive
uniform fiber size requires at least $k+1$ signed NAE triples and
$3(k+1)$ occurrences. This strengthens the earlier gap below. It
holds without constraining the clause layout. The [proof](research/nae_reverse/width/README.md)
uses a collision among parity and coordinate checks at a maximizing
boundary assignment. The pinned and raw bounds are both verified in
[Lean](results/nae-width-lean.json). At $k=3$ the compact compiler
meets the lower bound. For $k>3$ its $3k-5$ triples give an upper
bound, and the minimum between these bounds remains open.

## Decision optimum for isolated OR of any width

For $k\ge 2$ distinct retained inputs and a pinned reference, the minimum
number of signed NAE triples for decision is $k-1$. The minimum number of
literal occurrences is $3(k-1)$. At the minimum triple count, at least
$k-2$ private helpers are necessary, and the usual split chain attains
these three dimensions.

Lean verifies the incidence argument, the exact helper support at equality,
the split chain and the exclusion of every positive uniform multiplicity
at the decision minimum for $k\ge 3$. The checked leaf proof counts the
reference and private positions together. At the minimum there are only
$2(k-1)-1$ such positions, and each row has a private position because
the all-false core is minimal and has at least two rows. Therefore a
row with just one private position and no reference exists. Python and
Lean agree on every boundary fiber of the split chain at widths two
through eight. [Lean audit and replay](results/nae-terminal-lean.json).

Choose an inclusion-minimal subformula that is unsatisfiable after
setting the $k$ inputs and the reference to false. It still admits each
of the $2^k-1$ positive inputs. Every input must occur in this subformula,
since otherwise changing only that input would leave it unsatisfiable.
The reference must occur too, since otherwise complementing all used
bits would give all-false and all-true the same decision.

For any inclusion-minimal unsatisfiable Boolean constraint system with
$t$ rows, the sum of the numbers of distinct unresolved variables in
the rows is at least $2(t-1)$. The one-row case is immediate. If there
are at least two rows, a constant row would either be redundant or
suffice by itself for unsatisfiability, so every row has at least one
unresolved variable. If every row has at least two, the sum is at least
$2t$. Otherwise a unary row fixes its variable. That variable must
occur in another row, since otherwise it could always be assigned
after solving the rest. Substitute the fixed value throughout and
delete the unary row. The remaining system is still minimally
unsatisfiable because a model obtained by dropping any other row
also satisfies the unary row and so survives the substitution. Each
induction step reduces the sum of the unresolved support sizes by
at least two. In the equality case, the steps eliminate exactly
$t-1$ distinct variables. This follows by induction from the unary
case because every remaining unresolved variable differs from the
one just fixed.

Apply this bound to the private variables of the NAE subformula. Its
rows must have at least $k+1+2(t-1)$ positions. They have at most $3t$,
so $t\ge k-1$. The same lower bound on positions gives $3(k-1)$
occurrences even if shorter rows are allowed. When $t=k-1$, equality in
the unresolved-variable bound requires $k-2$ private helpers. For the
upper bound, split a long NAE row with first literals $a,b$ and suffix
$T$ into $\operatorname{NAE}(a,b,z)$ and
$\operatorname{NAE}(\neg z,T)$, with $z$ fresh. If $a=b$, the first
row forces $\neg z=a$. If $a\ne b$, the source row is true and $z$
can always be chosen to satisfy the suffix row. Starting with the $k$
inputs and false reference, repeating this split yields the stated
chain. The construction provides decision projection.

### A counting gap at every width $k\ge 3$

Every decision gadget attaining $k-1$ rows has nonuniform positive
fibers. At equality the minimal unsatisfiable core consists of the
entire gadget, every boundary label occurs once, and each used helper
occurs in exactly two distinct rows. For the last property, use the
equality case of the unary-elimination proof with syntactic variable
supports. Each eliminated helper removes exactly two incidences,
and the removed unary row contains no other unresolved helper. Each
step therefore leaves the incidence counts of the other helpers
unchanged. The final row has no unresolved helper.

The graph on rows, with an edge for each shared helper, is connected.
Otherwise the fixed all-false boundary would leave independent row
components, and one unsatisfiable component would contradict
minimality. There are $k-1$ vertices and $k-2$ edges, so this graph is
a tree. It has a leaf row with two retained inputs since a tree with
at least two vertices has at least two leaves and the reference
appears only once.

Fix the other inputs with at least one true. All four settings of the
two leaf inputs are now positive. When their signed literals agree,
the leaf forces one value of its lone helper. The two agreement patterns
force opposite values. When the literals disagree, the row leaves
both helper values available. The rest of the gadget is independent
of these two leaf inputs. Thus each disagreement pattern has a fiber
whose size is the sum of the two positive agreement fibers. Uniform
positive multiplicity is impossible. In this retained-label class
every exact or fixed-divisor encoding of $\operatorname{OR}_k$ with
$k\ge 3$ needs at least $k$ triples and $3k$ literal occurrences when
all rows are triples. The isolated ternary result above strengthens
this to four triples at $k=3$.
