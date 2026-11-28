# Finite-table reductions

This proof batch covers the registered C06 SAT-to-finite-CSP schedule, the
registered C07 hidden-variable layout, and a direct OR construction in
an explicitly scoped binary-table class. The [canonical audit](../../formal/verification.json)
replays the sources and their Python counterparts. A [separate prototype audit](verification.json)
exhausts small star layouts. The [k=50 ledger](../../K50_CLOSURE.md) records grid coverage.

## Registered layouts

For C06 the declared variables and every fresh output have domain `{0,1}`.
Each clause contributes `max(0, width−2)` functional OR outputs followed
by one assertion. Their sum \(h\) gives \(n'=n+h\), \(D'=2(n+h)\)
and \(c'=m+h\). Each table has scope at most three. The scope keeps the
first occurrence of each variable and the table retains exactly the
accepting local tuples. The proof reuses the exact CNF prefix compiler
by extending its assignment with a false sentinel outside the emitted
coordinates. This keeps all declared free choices and handles empty clauses,
empty formulas, repeated literals and tautologies. The replay checks the
explicit Python tables in their original order and both witness maps.
This preserves the tuple indices used as hidden labels in C07.

For C07 every table of arity greater than two adds one private hidden
variable whose domain is the row indices. Write \(s_i\) for normalized
scope length and \(r_i\) for normalized row count, including zero.
The exact output is given by the following formulas.

| Destination field | Value |
|---|---|
| Variables | \(n+\sum_{s_i>2}1\) |
| Domain entries | \(D+\sum_{s_i>2}r_i\) |
| Constraints | \(\sum_{s_i\leq2}1+\sum_{s_i>2}s_i\) |
| Allowed tuples | \(\sum_{s_i\leq2}r_i+\sum_{s_i>2}s_i r_i\) |
| Scope incidences | \(\sum_{s_i\leq2}s_i+2\sum_{s_i>2}s_i\) |
| Tuple entries | \(\sum_{s_i\leq2}s_i r_i+2\sum_{s_i>2}s_i r_i\) |

A hidden value occurs in exactly one allowed tuple at each incident
table and reconstructs the same original row across all columns.
The unique row index, determined by the retained word, supplies the
inverse. Empty wide tables create empty domains. The Lean emitter places
each wide block at its source table's position and sorts the emitted rows.
The replay compares the original table, row and domain order with Python
and checks both witness maps. It includes every ternary Boolean
relation, nonconsecutive labels, 128-bit labels, empty tables and domains,
and independently normalized repeated coordinates and duplicate tuples.

The typed proofs establish semantics and shape for normalized explicit
tables. The test harness applies the Python source normalizer before
serializing the equivalent Lean inputs. A machine-runtime bound and a
whole-reduction Pareto proof remain open.

The typed endpoints are consumed by 20 generated registered route
proofs. Routes into the table problems start at SAT, 3SAT, directed
and undirected Hamiltonian Cycle, Boolean ILP, Subset Sum, Knapsack and
Partition. Routes out of both table problems reach Subset Sum, Knapsack
and Partition through the typed 3SAT backend.
The route probes validate both witness maps, exact factors and emitted
table data. Larger target domains are checked on every encoded source
witness in the fixture. Target products of at most 256 valuations are
enumerated in full. [Typed endpoints](../../formal/NPFormal/CSP/TableTyping.lean)
· [Generated routes](../../formal/NPFormal/CSP/RegisteredCSPRoutes.lean).

## One-hidden-variable OR tables

Let \(x_0,\ldots,x_{k-1}\) be distinct Boolean coordinates, with literal
polarity absorbed into the meaning of true. Consider a binary-table
representation with one hidden variable and one table per retained port.
For each hidden label, its allowed assignments form a product of Boolean
subsets, one subset per port. Count tuple entries across those \(k\) tables.
The all-false source assignment has no extension. Under the decision
contract each nonzero assignment has at least one extension. Under a
uniform-count contract each nonzero assignment has \(q>0\) extensions.

## Minimum labels and tuple entries

Two distinct singleton inputs cannot share a hidden label. Coordinate by
coordinate, their union of allowed values includes false at every port,
which would give an extension to the all-false assignment. Thus at least
\(k\) labels are needed for decision and \(kq\) labels for uniform counts.
Exact counting is the case \(q=1\).

At the lower bound, every label has a unique singleton anchor. Its
table at the anchor must exclude false, and the other \(k-1\) tables
include false. This accounts for \(k^2q\) baseline entries. For each
unordered pair of distinct ports \(\{i,j\}\), the input true exactly at
\(i,j\) must have \(q\) extensions. Every such label is anchored at \(i\)
or \(j\). Its table at the other port must include a true entry, an extra
entry beyond the baseline. These charges are distinct across labels
and across unordered pairs, because each charged label and port
determine the pair. There are at least \(q\binom{k}{2}\) extra entries.
For the decision contract at its own label minimum, take \(q=1\) and
choose any accepting extension for each pair. This yields the same bound.

The first-true construction attains both bounds. For every port \(i\),
its label forces \(x_i=1\), forces every earlier port false, and permits
both values at every later port. For uniform factor \(q\), duplicate
each label \(q\) times. The label set is then indexed by the first true
port and an independent tag in \(\{0,\ldots,q-1\}\). There are exactly
\(q(k^2+\binom{k}{2})\) entries. The decision and exact optima coincide
in this format. Given the input, the hidden label and the tag can be
encoded directly, and projection recovers the input.

For \(q>1\), count the emitted models and divide by \(q\). The copies
serve as a strict-factor reference in the proof and replay. They use
more labels and tuples than the exact star, so the Python reduction
prototype uses one copy.

For \(k\ge3\), even if extra constraints between retained variables
are permitted, they cannot rule out a retained tuple. Any tuple on
at most two ports extends to an OR model by setting an unmentioned
port true. At least one hidden variable is therefore necessary when
all retained ports stay as coordinates and all constraints are binary.
Every port must occur in the star, since a missing port would make
its singleton and the all-false input indistinguishable.

## Exact minimizers at both bounds

For \(q=1\) and \(k\) labels, there is one label per anchor. Each
two-true assignment has exactly one extension. Hence for every
unordered pair there is exactly one direction of permission
\(i\to j\), where the label anchored at \(i\) permits true at \(j\).
Three ports forming a directed cycle have no accepting label when
precisely those three ports are true. Every directed triangle is
therefore transitive. If \(i\to j\) and \(j\to l\), then \(i\to l\)
because its reverse would close a directed triangle. This defines a
total order, and the exact layouts at the label minimum are precisely
the first-true layouts in the possible port orders, up to relabeling.

## Formula-level size and comparison

Within each clause, remove repeated literals and omit tautologies.
Leave the source variable declarations intact. Let \(a_i\) be the
width of each remaining clause, including width zero. A width of
at most two is emitted directly as one table with \(2^{a_i}-1\) rows.
A wider row adds a hidden domain of size \(a_i\), emits \(a_i\) binary
tables and adds \(a_i^2+\binom{a_i}{2}\) allowed tuples. Every row's
new variable is private, so exact local extensions compose without
introducing new global multiplicity. Uniform row factors multiply
if used in a variant. Empty formulas, false rows, unused coordinates,
and duplicate clauses retain their ordinary declared-variable counts.

An unrestricted binary CSP can use many hidden variables, different
encoded ports, or different domain/table tradeoffs. The star
lower bounds do not settle those cases or encoded byte size.
The general hidden-variable construction in [Bacchus and van Beek,
AAAI 1998](https://cdn.aaai.org/AAAI/1998/AAAI98-044.pdf) uses one
label per satisfying row. The first-true star uses one label per
anchor in the OR relation. This comparison does not establish
priority for the first-true construction.

The same lower-bound interface covers relations in which no accepted
row has an accepted single-coordinate flip. A label accepting two
distinct rows would also accept a row formed by changing one of their
differing coordinates. For such relations the hidden layout needs at
least one label per allowed row, or \(q\) labels per row for uniform
factor \(q\). [Lean statement](../../formal/NPFormal/CSP/SeparatedStar.lean).

## Replay

With the canonical Lean build current, run this command from the workspace
root.

```powershell
python -m np.research.finite_tables.verify
```

The canonical verifier uses the pinned Lean toolchain and checks
Lean's model lists and codecs against Python. The prototype audit
above additionally enumerates all 8,260 minimum-label layouts over the
small port-count and factor profiles listed in its receipt.

The [product-cover census](BOX_FRONTIERS.md) compares complete decision,
exact and uniform-count layouts for small Boolean tables. Its ternary
prototype reduces hidden-domain size on 221 of 264 cases.

The [reverse compiler proof batch](CSP_TO_CNF.md) covers the four
registered C09 variants, the exact C07 emission order and the typing
needed to compose those steps in the canonical audit.
