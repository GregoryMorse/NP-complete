# Local proof generation for Atlas SAT

[Folded slots](rank_projection.hpp) give each rank up to four distinct
slot demands. A side is assigned per vertex-clique incidence. The
compiler checks the original exclusions and can copy conditional
slot assignments across sides without duplicating their muxes.
[Exact counts](prefix_ranks.cpp) and [sequential counter drops](threshold.cpp)
use the same projection. [Study 41](../benchmarks/atlas41/README.md)
reports the proofs, controls, bounds and [Lean scope](../formal/NPFormal/FoldedSlots.lean).

[Conditional slots](rank_slots.hpp) extend the static partition rule.
At a vertex split, the positive branch reserves a slot for the pivot.
Fresh conditional wires combine the child occupants, with RUP steps
for the unconditional demands and pair exclusions. The resulting
slots feed a single shared rank proof. [Study 39](../benchmarks/atlas39/README.md)
gives the exact counts, independently checked clause traces and scope
of the [Lean proof](../formal/NPFormal/BranchSlots.lean).

[Exact-count Hall](prefix_ranks.cpp) reconstructs signed prefix
layers and checks every edge of a proposed clique partition against
original clauses. A shared flag for each rank transfers the final
state to one dense Hall contradiction. The frontend signals proof
completion eligibility only after checking the required premises,
partition and projected trace size. See the [addition counts and
replay evidence](../benchmarks/atlas37/README.md) and the
[limits of the partition criterion](../benchmarks/atlas38/README.md).

[Ordered packing](packing.cpp) selects first occurrences with fresh
prefixes, then reserves one slot after each group's last selected start.
A guarded Hall proof excludes excess idle slots before case splitting.
[Evidence and limits](../benchmarks/atlas25/README.md) include a second
checker for all ordered RUP hints and opposite-pivot clauses. The
[Lean lemmas](../formal/NPFormal/OrderedPacking.lean) connect the
sentinel and idle-slot count to Hall.

[Transition search](planning.cpp) checks models on the original input.
For small disjoint meets it proposes partial assignments on cut wires.
Every suffix is excluded under each assignment by unit propagation.
Action case splits prove the cut clauses. The prefix cases then close
against these clauses. The [replay notes](../benchmarks/atlas24/README.md)
document work limits, the extra strict RUP checker and both mutation
controls. [Lean](../formal/NPFormal/TransitionSearch.lean) proves local
preimage, transport, word composition and case elimination rules.

[Planning separators](../benchmarks/atlas23/README.md) close two
retired Cube formulas with RAT definitions and RUP case splits.
The [standalone driver](../benchmarks/atlas23/certify.py) requires
independent replay against the original DIMACS before publishing
a trace. The [Lean module](../formal/NPFormal/PlanningSeparator.lean)
covers local selector and transport rules.

[Projected choices](../benchmarks/atlas22/README.md) use RR160 paths
between rows for Hall witnesses and within rows for one-hot field
recognition. The Hall prefix replays before commitment. The field
eliminator cites the original clauses without a path prefix. The
[Lean module](../formal/NPFormal/PlanningProjection.lean) proves
one-hot uniqueness and the separate bounded planning lemmas.

[Matching discovery](../benchmarks/atlas21/README.md) supplies a delayed
RUP prefix to sparse Hall and modular counting. [Odd-component sweeps](modular.cpp)
also feed dense Hall through the same certified choices as binary Hall.
The [Lean module](../formal/NPFormal/MatchingDiscovery.lean) covers the
logical interfaces and symbolic cost identities.

[Binary Hall](../benchmarks/atlas20/BINARY_HALL.md#certificate) supplies
row covers and pair exclusions to [the dense Hall
compiler](dense_hall.cpp). Its [Lean module](../formal/NPFormal/BinaryHall.lean)
proves the logical interface and the addition count. The emitted
certificates are checked separately against the input CNF.

The [adaptive compiler](rewrite/CHAIN.md#adaptive-partial-selection)
keeps a chain of selected minima and a final star over the unsorted
tail. The [0.8 replay](../benchmarks/atlas08/replay.py) rebuilds its
prefix, checks the combined digest and runs `lrat-check` against the
original formula. A capped partial proof is never used as a premise.

Both native proof paths use **original DIMACS clause IDs**. Structural recognition
is a search for a sufficient set of premises. A missed pattern leaves ordinary
CDCL available. On a structural hit the solver can emit text DRAT or text LRAT.
See [how to run and check a proof](README.md) and the [LRAT specification](https://www.cs.cmu.edu/~mheule/publications/lrat.pdf).

The separate [certified rewrite tool](rewrite/README.md) derives an
equisatisfiable backend input and maps its proof back to original IDs.
Two [joined LRAT certificates](../benchmarks/atlas06/README.md#signed-involutions-followed-by-hall)
exercise a signed comparison followed by the Hall proof generator.
The [signed block sorter](rewrite/CHAIN.md) gives explicit LRAT hints for
transporting prior comparisons, including a transitive witness for each
suffix. [Rebuild the three joined proofs](../benchmarks/atlas07/README.md#reproduction)
from the original DIMACS and the archived suffixes.

## Delayed activation in 0.3

The CDCL prefix and the independent structural proofs each start with
the original input IDs. After a conflict-limited UNKNOWN, ordinary search
resumes on the same solver with its trace intact. If a recognizer instead
finds a complete refutation, it first closes the CDCL tracer and truncates
the same open file. It then builds a standalone proof using original
clauses. The code never appends a second proof using overlapping IDs.
An original empty clause also gets an explicit one-step refutation after
the entire file passes syntax and count checks.

The optional residual matching pass issues phase hints only. Traversing the
current clauses does not give a derivation of those clauses in the original
proof namespace. Similarly an UNSAT answer under assumptions would need a
checked discharge of the assumptions before any resulting nogood could
be used in a standalone proof.

## Odd parity components

[parity.cpp](parity.cpp) groups clauses of width one through three by sorted
variable support. Each sign mask records the ID of an input clause falsified
by that one local valuation. A complete class of forbidden masks implies
the opposite parity. Extra clauses, duplicate copies and original clause order
do not affect this implication. A row containing repeated variable IDs is
skipped in this extractor. The SAT sampler normalizes its own copy separately.

Create a vertex per recovered equation. If a variable occurs in exactly two
equations, it is an edge. Mark a component open if any incident variable
has a different count. We can still refute a disjoint closed component.
A closed component with an odd number of right-hand sides equal to one sums
to **0 = 1** because each variable cancels twice. Extra non-parity clauses
are irrelevant to this contradiction.

### Pairing a linear contradiction

The optional `--parity-core` fallback starts from complete, explicit XOR
encodings of width one through three in the **original** formula. It runs
only after ordinary component recognition misses. For up to 100,000 input
clauses it can bypass the density screen. It stops at 50,000 recovered
equations or four million input entries to symmetric-difference operations.
Budget exhaustion returns control to CDCL. The input and streaming limits
still apply.

Eliminate the largest remaining variable of a sorted row by XOR with an
earlier pivot. Store each pivot use as an edge back to its row. If a
zero row with right-hand side one appears, propagate selection bits
backwards through this acyclic list, toggling each predecessor. The selected
input equations XOR to `0 = 1`. Recheck every incidence and the total charge
before accepting. The earlier pivot rows are linearly independent. The
selected subset represents the unique expansion of the final left-hand
side in that basis. This gives an inclusion-minimal dependency. Different
orderings may give shorter cores.

In this core, variable x occurs an even number d of times. Leave its first
two appearances alone. For each additional pair introduce a distinct z and
emit the two clauses `(-z OR x)` and `(z OR -x)`. The first is vacuous RAT
on -z. The second has just one opposite pivot clause and its resolvent is
a tautology. Now replace the pair of appearances by z. For each altered
equation rewrite every forbidden-mask clause once, even if several variables
changed. Under the negation of the rewritten clause, one defining clause
per replaced literal forces the old variable's value. The original clause
then conflicts. The LRAT hints are exactly those equality IDs followed by
the original input ID. No elimination intermediate needs a proof clause.

Let C be the sum of `d/2 - 1` over variables present in the core. For each
touched equation i let aᵢ be its arity. The exact preparation cost is

```text
fresh variables = C
proof additions = 2C + sum over touched i of 2^(aᵢ - 1) ≤ 10C
```

There are at most 2C touched equations. Every variable in the rewritten
equations now has degree two. Their total charge remains odd, so at least
one connected component has odd charge. The existing contraction proof can
start there with its next fresh variable beyond all copies. For V selected
equations of width at most three, C is at most 3V/2. The added prefix is
linear and the existing O(V log(V+1)) bound on proof additions still applies.
This bound excludes recognition, elimination, proof bytes and checking.

The signed 50-row cycle with a shared hub in
[the regression tests](../tests/test_native_sat.py) uses 24 copies, 240
prefix additions and 760 total additions in the tested ordering. Both
proof formats replay. The tests also cover odd degrees, satisfiable charges,
multiple aliases in a row, irrelevant clauses, and random small systems
checked by exhaustive truth tables.

### From that sum to an LRAT proof

The problem is to avoid ever writing the XOR of all the variables crossing
a large cut. We use short cycles and keep the active equations at width three
or less. The [split, merge and collapse technique](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/html/LIPIcs.SAT.2026.28/LIPIcs.SAT.2026.28.html)
and [parity reordering](https://www.cs.cmu.edu/~mheule/publications/SAT2020-XOR.pdf)
are related published approaches.

1. For a vertex of degree one or two, merge it with a neighbor. Cancel all
   shared edges and XOR the charges. The surviving equation has degree at
   most three. The same operation collapses two cubic vertices sharing at
   least two edges. Each forbidden point of the resulting equation is proved
   from the two input equations by local unit propagation, splitting on a
   remaining edge as necessary.
2. Otherwise all active vertices are cubic. From any vertex, run breadth-first
   search to the first non-tree edge. The two parent paths to their common
   ancestor and the extra edge form a cycle. Distinct parallel edges give a
   two-cycle. For longer cycles, take adjacent vertices with one common edge
   x, adjacent cycle edges a and c, and off-cycle edges b and d. Write
   their equations as

   ```text
   a XOR b XOR x = A
   c XOR d XOR x = B
   ```

   Introduce a fresh z and replace the pair by

   ```text
   z XOR b XOR d = 0
   z XOR a XOR c = A XOR B
   ```

   The four definition clauses have z as the first variable. The first
   two have no opposing pivot occurrence. The next two have only
   tautological resolvents with the first two. Thus their LRAT hints
   consist only of the negative IDs of those opposing clauses.
3. For each of the four forbidden assignments to (z,a,c), branch on b.
   The definition fixes d, the first old equation fixes x, and the second
   old equation conflicts. First emit the desired clause with b appended,
   then the desired clause using that temporary clause as a reason for b.
   This takes **four definition additions plus eight RUP additions per
   rotation**. Delete the temporary and replaced clauses. A fresh variable
   has exactly two active incident equations. Each rotation removes one
   vertex from the selected cycle while keeping the number of active
   vertices constant.
4. Collapse the resulting parallel edges. A collapse or merge strictly
   decreases the active vertex count. Components can split, but the XOR of
   all active charges stays odd. A zero-variable equation with charge zero
   can be discarded. Charge one yields the empty clause and finishes the
   proof.

The general local RUP routine only splits on unassigned variables in its
two premises. If the stronger clause C OR v is available, falsifying C
forces v, so the second branch proves C itself. The number of involved
variables is bounded by a constant and all hint IDs point to live clauses.

### Scope of the bound

Let V be the initial number of equations in the selected closed component.
A collision-free cubic breadth-first tree through depth h has
1 + 3(2^h − 1) vertices. Thus a collision occurs at depth O(log(V+1))
or earlier. The resulting cycle length is O(log(V+1)). Shortening that cycle
takes at most its length minus two rotations before a merge, possibly fewer
if extra parallel edges appear. There are at most V merges. The number of
proof additions is therefore **O(V log(V+1))** with constant clause width
and bounded hints per addition. This counts additions. Finding each cycle
can visit a linear number of vertices, and decimal IDs take multiple bytes.
This argument gives neither a near-linear time bound for the implementation
nor a minimum proof length. It assumes the closed subcubic component has
already been recognized. The current native prefilter requires at least
four ternary clauses and, above 5,000 clauses, at least half the clauses
ternary. It skips inputs over a million variables or 1.5 million clauses.

## Signed Hall deficits

The [matching pass](domains.cpp) finds disjoint mandatory rows. Columns
are cliques of input binary exclusions. It tries a second row order when
wider clauses crowd out narrower ones on modest candidate sets, and keeps
a small failed augmentation instead of stopping at an oversized one.
A failed augmentation witnesses k+1 rows whose choices all lie in k columns.
Each cell contains at most one signed literal. The solver needs no
within-row exclusivity. The present limits include 64 columns, 512 rows,
12,000 variables and 90,000 clauses. Finding these sets remains heuristic.

For small DRAT proofs (k ≤ 7) the original [subset RUP certificate](README.md#a-checkable-hall-certificate)
is still available. Larger DRAT and all LRAT Hall proofs use [hall.cpp](hall.cpp),
adapting [Grosof, Zhang and Heule](https://arxiv.org/abs/2207.11284) to the
signed rectangle recovered from the input. One fresh false variable, justified
by a vacuous RAT unit, pads all absent cells if necessary.

### One shrinking step

Number rows 0 through k and columns 0 through k−1. For each surviving cell
(i,j) with i < k and j < k−1, set a = x(i,j), b = x(i,k−1) and c = x(k,j).
Introduce v = y(i,j) with the intended meaning a OR (b AND c).
Emit v OR ¬a and v OR ¬b OR ¬c first. Emit ¬v OR a OR b and ¬v OR a OR c
unless i is the last surviving row. These reverse implications are needed
only for earlier members of a column.

- **New column exclusions.** When adding ¬v OR ¬u for an earlier cell
  or a summary of earlier cells, pivot on ¬v. Its only two opposing clauses
  are the forward implications. Assuming a excludes all earlier a's and
  excludes c by the old column. Assuming b and c excludes all earlier b's
  and a's. Either case forces all the earlier v's false. Both resolvents
  follow by unit propagation. Summarize three previous choices by a fresh
  variable equivalent to their disjunction whenever at least two more
  choices remain. Pairwise exclusions within each group plus the summary
  maintain propagation from any selected member to every other exclusion.
- **New rows.** Falsifying the entire new row rules out all its surviving
  old cells. The old row forces b, excluding x(k,k−1). The forward
  implications now rule out every c as well, contradicting old row k.
- **Termination.** Repeat until two rows each require the same single
  column. Its exclusion proves the empty clause.

There are O(k²) cells at each order and a bounded number of clauses per
cell, giving **O(k³)** additions over all orders. LRAT reason lists can grow
with k. For a full rectangle, set g₀ = 0. At order t and row i, add gᵢ
exclusions. Increment the group size, replacing size three by one at a cost
of four clauses if i + 2 < t. If rₜ replacements occur, the exact number
of additions is

```text
1 + sum over t = 2..k of
    [ t + (t−1) × (4t − 2 + sum over i = 0..t−1 of gᵢ + 4rₜ) ].
```

This includes the final empty clause. Add one for padding a sparse rectangle.
For k = 10 the total is 2,092. These are counts for this implementation.
The formulas and the traces provide no global optimality or novelty claim.

## Projected parity tables

The engine tries the signed support relaxation on regular files with at
most 150,000 declared variables and at least 64 clauses per variable.
At least 75% of the first 2,048 clauses examined within 65,536 tokens must
be binary. Deep search requires complete extraction within the retained
row and edge caps, with at least 64 distinct binary exclusions per retained
row. The sample is smaller than the original 4,096-clause research screen.
These are cost heuristics. The proof obligations are unchanged by selection.

The [shared support engine](support_engine.hpp) and [projection](support_lift.hpp)
use original clause IDs. For disjoint choice rows every inferred table
lists a proof ID for each forbidden signed valuation. Negating a coordinate
permutes the valuation indices and toggles the table charge. Permuting
variables also permutes indices. Each literal is normalized before the
table enters [the parity compiler](parity.cpp).

For arity d from four through eight, introduce z = a XOR b for the
first two variables. The four defining clauses are RAT with a fresh pivot,
as in a rotation. To prove a shortened forbidden clause C on z and the
remaining variables, add C or a, then C. Under the falsification of C,
the first step assumes a false. The definition forces b and an original
forbidden point closes the branch. For the second step the first addition
forces a true. The same two-reason pattern now closes the other branch.

Each split adds four definitions and twice as many RUP steps as there
are forbidden valuations in the shortened table. After d−3 splits the
original table is represented by d−2 ternary equations. For d ≥ 3 the
split cost is exactly **4(d−3) + 2^d − 8** additions. The signed permutation
and the final three-variable table itself cost zero. Singletons and pairs
are already directly usable.

The compiler first searches the resulting equations for a closed odd
component. Otherwise RR128 can recover a dependency by bounded sparse
elimination and pair its repeated incidences with equality aliases.
RR127 then contracts the selected component. A dry run must locate a
contradiction before any partial prefix is exported. A failed search hands
the unmodified DIMACS to the remaining passes. For a successful plan,
the suffix starts immediately after the final prefix ID. Fresh variables
start above the full original DIMACS range.

For bounded arity the extension overhead is linear in the table count.
On a closed degree-two incidence core with G cubic gates, short-cycle
contraction uses O(G log G) additions. The table expansion is exponential
in arity, and the search for the projection and general linear dependencies
remains bounded. The implementation accepts at most 50,000 projected
tables, retains the eight-coordinate projection limit, and applies the
existing elimination work cap. This removes the subset-DP limit for the
native tail. It gives no general polynomial bound for GI or SAT.

[ProjectedParity.lean](../formal/NPFormal/ProjectedParity.lean) proves
the signed-coordinate equation, four-clause gate semantics, unique
extension and the count above using an explicit enumeration of forbidden
points. The C++ index arithmetic and LRAT emission remain outside the
formalization. The [RR133 archive](../benchmarks/atlas04/README.md#what-changed-in-04)
includes the independently checked trace and replay instructions.

## Table and incidence proofs

### Direct tables and disjoint coordinates

The [small-table scanner](tables.cpp) indexes normalized clauses on at
most six variables by the assignment each clause forbids. It retains
original clause IDs, rejects repeated variables within a premise and
counts duplicate points once. A parity equation needs every point
of the forbidden parity. Extra points do not invalidate a subformula
refutation. The projected-parity compiler above accepts the resulting
tables, including short neighbors. A failed dry run emits nothing.

For model generation, equality of table incidence proposes disjoint
blocks. Write f for the forbidden predicate of a table, and define
g_B(u) = f(u,0 outside B) XOR f(0). For every local assignment check
f(x) = f(0) XOR the XOR of all incident g_B(x_B). Require the same
nonconstant g_B on every occurrence of B. The allowed combinations
then solve a linear system on block outputs. A zero output has the
all-zero local representative. A one output has a representative from
the measured truth table. Reconstruct the original model and check
the complete CNF, including clauses skipped during indexing. Failure
at any step is a miss. See [the witness count](../benchmarks/atlas05/README.md#counting-the-original-witnesses)
for the stronger full-rank case.

### XOR-substituted predecessors

The [order compiler](order.cpp) pairs variables with identical incidence.
For every compressed clause on k pairs, k in {2,3}, it demands all 2^k
preimages of a single forbidden XOR pattern. Binary exclusions fix the
sign convention. Define each signed XOR using four RAT clauses. To cite
a compressed premise, falsify it and split on the first input in each
pair. The gate fixes its partner. A complete branch cites an original
clause. The first child's clause forces the opposite branch, giving
2^k RUP additions for that premise. Premises are lifted only on use.

A row R_i lists possible predecessors. Suppose v in R_i points from
the row r being removed. For every y in R_r there must be a binary
exclusion of v and y or a clause saying v and y imply t. Replace
R_i by R_i without v, extended by these t. Under the falsification
of the replacement, the old row forces v. The cited rules force all
y false. R_r conflicts. This yields a single RUP addition. A candidate
ordering is only a way to find these hints. The dry run must reach
an empty row. The proof uses no premise about a named order or a file ID.

The standalone frontend first checks for consecutive preimage groups in
flat storage. It validates the variable sets, uniqueness of masks and
complete preimage relation. Otherwise the general collector groups by
variable set, regardless of row ordering. The current strategy requires
binary exclusions, ternary rules and ternary starting rows, with at most
4,096 pairs and 80 starting rows. For background on ordering formulas,
see [Elffers et al.](https://jakobnordstrom.se/docs/publications/PracticalCDCLinsights_IJCAI.pdf).

### Sparse Hall rectangles

The [incidence pass](frontend.cpp) treats signed choices as edges between
two rows. Both ends are original clauses with explicit pairwise exclusions.
Reject non-bipartite components, repeated neighbors and ambiguous edges.
Use one side as required rows and the other as capacity-one columns.
An unsuccessful matching search supplies a deficit of k+1 rows on k
columns. The selected premises alone suffice. Binary choice rows can be
essential for corners of a board.

The [sparse certificate](hall.cpp) picks an occupied pivot at row r and
column c minimizing (degree(r)−1)(degree(c)−1). Delete r and c. For
each remaining row i incident to c and each column j incident to r,
write a=x_ij, b=x_ic and y=x_rj. Define v as a OR (b AND y), omitting
a when absent. Other cells keep their existing literals. Fresh positive
clauses give a → v and (b AND y) → v. The reverse clauses are RAT.
For a mutex of v and another new cell u in column j, resolve against
those two positive clauses. If a holds, the old column excludes both
the old cell of u and y. If b and y hold, column c excludes the other
route through c and column j excludes the old cell of u. Either way
the backward definition forces u false. Unchanged cells use the old
column mutex directly.

Negating a new row forces all its old off-pivot choices false, so the
old row forces b. The pivot column excludes the pivot and the forward
clauses exclude every other cell of row r. This is a RUP conflict.
An empty replacement row finishes the proof. Only affected cells and
mutexes get new IDs. Preflight restricts this path to 255 columns and
a fill and pair-work budget. The dense grouped certificate above remains
available separately. Extended-resolution chessboard proofs have prior
art, including [Bryant and Heule's BDD construction](https://arxiv.org/abs/2105.00885).

## Finite-field models and OR projection

The [0.9 regression study](../benchmarks/atlas09/README.md) adds two
model proposers and a direct LRAT/DRAT proof path to `atlas-front`.
The original structural passes run first. The integrated `atlas-sat`
CDCL binary retains its previous schedule.

### Two bounded model finders

[Field elimination](field.cpp) stores sparse rows and normalizes a
nonzero pivot by multiplying by itself in GF(2) or GF(3). The highest
numbered variable is the pivot. Back substitution in increasing order
uses only previously determined coordinates. Neither model proposer
reports UNSAT. Exhausting the work budget returns control to the solver.

* For ternary clauses, group by unsigned support. When three or four
  forbidden points all have the same parity, tentatively complete
  that parity and row-reduce. With at most twelve free bits enumerate
  candidates within a work limit. A missing fourth point can remove
  a valid assignment from the search. Check every proposed witness
  against **all** input clauses, including the binary residual.
* For disjoint signed triples, propose a one-hot assignment. Map the
  three literal positions to 0, 1, 2. Each negative four-tuple forbids
  one of 81 assignments to four cells. For supports with 54 distinct
  forbidden points try the eight nonzero coefficient patterns modulo
  scaling. A candidate linear form with one common value on every
  remaining point defines an affine plane. It has exactly 27 points
  because the fourth coefficient is nonzero. Assign free trits zero
  and check the decoded model in the original CNF.

### Reversing OR substitution with certificates

[The projector](or_parity.cpp) proposes signed pairs (a,b) using exact
occurrence lists of their literals. Every active variable must have
an unambiguous owner. Each reduced support must contain three distinct
pairs and one complete forbidden parity. These tests alone cannot
authorize an inference. The projector must find all branches below
every reduced clause by exact signed lookup.

Introduce the fresh variable z for a ∨ b. Add (z ∨ ¬a) and (z ∨ ¬b)
by vacuous RAT, followed by (¬z ∨ a ∨ b) with both previous IDs as
negative RAT hints. Both resolvents are tautologies. To replace a
positive pair by z, assuming ¬z propagates ¬a and ¬b and the old
clause conflicts. To replace a negative pair, derive D ∨ ¬a and
D ∨ ¬b from their subtrees. Together with the definition these imply
D ∨ ¬z by RUP. Both children retain every deeper macro literal.
Missing leaves abort a dry run before any proof bytes are written.

For q negative literals in a projected clause the binary tree has
2^q−1 internal additions. Each of its 2^q leaves needs one additional
step if a positive coordinate is present. With three negative literals
the leaf already has an input ID. Summing over the four clauses of a
ternary equation costs 22 additions when the forbidden points have even
parity and 16 for odd parity. For B introduced pairs, E even tables and
O odd tables, the exact prefix length is **3B + 22E + 16O**. Pass the
derived clause IDs and updated variable and clause bounds to
[projected parity cancellation](parity.cpp). The [Lean development](../formal/NPFormal/OrProjection.lean)
checks the definition, recursive collapse and counts. The signed-pair
detector, ID matching and proof emission remain outside the formal proof.

### Factor output compatibility

The separate [factor adapter](rewrite/factor.py) projects CaDiCaL
`--modelalllits` answers to original DIMACS variable IDs for
`--mode factor --backend cadical`. Original variables must still be
assigned once and the model must satisfy the input. For LRAT, negative
IDs begin RAT groups. Order groups by increasing absolute ID, preserving
the initial RUP hints and each group's internal propagation sequence.
Replay against the original CNF is mandatory. The conversion time is
charged to solving. The [measured comparison](../benchmarks/atlas09/RESULTS.md)
retains the two unscored failures from before this adapter was installed.

## Atlas 1.0 finite domains

[Choices](choices.hpp) indexes signed input clauses of width 2 through
11 with explicit pairwise exclusions. The same choice literal may have
multiple owners. The [cover pass](flow.cpp) uses all incidences. The
[field pass](field.cpp) requires a partition into rows of one common
prime width. The frontend tries these after the earlier structural paths.
Any partial trace is private to the attempt. The writer requires an
empty last clause and replays positive RUP hints before publishing.
Independent checking against the original input remains mandatory.

### Transporting a cover

One alternative, named by a literal q, carries a set of bins. A bin X
records the certified clause `¬q ∨ ⋁X`. An additional clause asserts that
some alternative is active. The initial cover has a fresh true selector
(vacuous RAT) and one singleton bin per starting unit. A transition
`¬g ∨ ¬x ∨ y` sends x to y under guard g. Choice rows supply disjunctions
of guards. Their order and the numbering of states do not determine the
argument. For every quoted transition the proof must find a clause ID.

* **Local switches.** A state x may have its own guard row. Under x and
  falsity of every possible target, its transitions force each guard false,
  contradicting that row. Resolve one such result per state against the
  old bin. Different states can use different rows.
* **Incoming switches.** For a guard shared by all members of a source
  bin, derive one guarded destination bin with the old bin and one arc
  per source state. If every guard in some choice row covers the same
  destination, that destination is covered regardless of which guard
  holds. The contributing source bins can differ. The pass also constructs
  a weaker union of images when it cannot keep as many separate bins.
* **Shared switches.** When every bin uses the same row, branch on the
  entire cover. For each g define a fresh z equivalent to q AND g using
  two negative-pivot clauses and one reverse RAT clause with two
  tautological resolvents. Transport every bin under z. Then derive
  `¬q ∨ ⋁z`. Choosing a different outer branch for each bin would lose
  the common witness.
* **Merge.** Alternatives with identical sets of bins share a fresh
  disjunction y of their selectors. Introduce `¬y ∨ ⋁z` by vacuous RAT
  and `y ∨ ¬zᵢ` with that single RAT target. Falsity of a common bin
  forces all z false, hence y false. The links and previous activity
  clause imply activity of the new alternatives. A fully blocked bin in
  every alternative yields the empty clause.

The proof can exploit a relaxation. For the [retired chain](../benchmarks/atlas10/cover.json)
none of the 58,653 binary exclusion clauses appears as a hint. Recognition
still requires those exclusions. Branching and merging are bounded by
128 layers, 64 active covers, 128 members per union, a work counter and
a buffered proof limit of 120,000 additions and two million charged
items. An exhausted bound returns no proof.

### Exact cascade counts

The [independent generator](../benchmarks/atlas10/cover.py) constructs
d rounds on triples with k possible values per coordinate. Each round
changes the last, middle and first coordinate in order. A symmetric
switch matrix uses k(k+1)/2 alternatives and k choice rows. There are
d(1+k+k²) matrices. The CNF has

* (3d+1)k³ + d(1+k+k²)k(k+1)/2 variables
* k+k² boundary units, 3dk⁴ guarded implications, and
  d(1+k+k²)k(1+k(k−1)/2) choice and exclusion clauses.

For a **complete** run of this shape let L=k(k+1), M=L+k, F=k(k+3)+1.
The local and middle moves each handle k bins per alternative. The
first costs L, the second M including the incoming projections.
A fork costs F including its link. The first round starts from one
alternative. Each later round handles k alternatives and merges k
groups of k children, at k(1+2k) additions for the merge. Each round
adds three activity clauses. Opening and closing cost k+1 each.

| Quantity | Exact count for d ≥ 1 |
|---|---|
| Additions | 3k² + 8k + 6 + (d−1)(3k³ + 8k² + 2k + 3) |
| Fresh variables | 1 + k + (d−1)(k² + k) |

For k=d=7 this gives 8,837 additions and 344 fresh variables. The
[Lean module](../formal/NPFormal/ChoiceCover.lean) proves the semantic
moves, their iteration, the recurrence identities and the instance
arithmetic. The formulas describe this emitter before optional offline
trimming. They count lines, not bytes or hints. Native recognition,
the correspondence to the emitted sequence, and optimality remain
outside those Lean statements.

### Permuted field tables

For p in {2,3,5,7,11}, recognize forbidden tuples on three or four
disjoint p-choice cells. A full affine equation with nonzero
coefficients allows exactly p^(arity−1) tuples. Larger fields need more
care with shuffled inputs. To label coordinate j, pick two other
coordinates h and l. Hold all remaining coordinates fixed. Compare two
slices at distinct choices of h, pairing the choices of j that have the
same completion at l. In hidden affine coordinates this moves j by
−a_h Δh / a_j, a nonzero translation. In a prime field the translation
visits all p values. Label successive choices 0 through p−1 and require
a complete cycle. The Lean relabeling lemma proves the affine walk
conditional on the translation law. The native implementation checks
the entire table even after finding a cycle.

Normalize the last coefficient to one, infer the constant and remaining
coefficients from the origin and basis vectors, then test every allowed
point. The cardinality test makes this an equality of relations. Sparse
elimination and back substitution produce a proposed model, checked
against **all** original clauses. Extra restrictions can make this
particular completion fail.

On an inconsistent system the proof path uses a separate bounded
variable elimination over forbidden tuples. For each assignment to the
neighbours of a pivot, gather one blocker per pivot value, then cite
the pivot choice row. This is a RUP derivation of the projected
forbidden point. Continue until the empty point or a budget stop.
The pivot heuristic minimizes the size of the joined scope. Work can
grow exponentially in that scope. There is no assumption that a failed
field solve alone certifies UNSAT. The [tests](../tests/test_native_domains.py)
include both outcomes at every field size, projection replay in LRAT
and DRAT, malformed tables and small exact model counts.

### Mixed Boolean puzzle search

[Mixed search](mixed.cpp) recognizes complete ternary parity tables.
Units, binary clauses and remaining triples constrain them. Existing
pivots are immutable. Each branch adds rows and assignments, then
rolls both stacks back to their saved sizes on failure. Expanding
pivots in the free coordinates reveals forced constants. Residual
complementary binaries add linear equations. When propagation stalls,
the solver branches on a frequent residual variable, weighting a binary
three times as much as a triple.

This model finder is limited to 4,096 variables, 25,000 input clauses,
511 nodes, depth 32 and a work counter. A candidate is tested on the
original CNF. Exhaustion, inconsistent equations and failed branches
all leave the decision to the remaining solver. There is no UNSAT
exit from this path.

## Atlas 1.1 certified Hall reductions

### From a row clique to a dense rectangle

The [dense recognizer](dense_hall.cpp) groups disjoint signed choice rows
of equal width k, including rows with no within-row exclusions. It considers
a row pair when every choice on either side has a binary conflict on the
other. This is only a candidate edge. For a growing clique it aligns each
row to a fixed anchor, requires a bijection and checks **every** aligned
cross-row pair against an input binary. A locally complete but globally
inconsistent permutation is insufficient. Only k+1 aligned rows are
needed. The greedy search is incomplete and can also miss alignments
when one choice has several conflicts in the same row.

The index stores at most 25 million choice-row entries, with up to 1,600
rows in a width class and 3 ≤ k ≤ 80. The dense path has a separate work
counter. It runs before general matching above 90,000 clauses and after
the previous passes on smaller inputs. A large input with signs of dense
choices may use a 600 ms frontend budget. The existing high-density
four-second allowance still takes precedence.

### Prefix certificate

For a column with entries x₀ through xₖ, introduce prefixes Pᵢ for the
disjunction through xᵢ. P₀ is just x₀. A binary OR costs three definition
clauses. The input pairwise exclusions and the reverse definitions imply
each exclusion of xᵢ by Pᵢ₋₁. The first is already an input clause.
A backward pass derives that the last entry excludes every earlier prefix.

Contract the last row and column as in the earlier Hall construction.
For a surviving column let aᵢ be its old entries, c its last entry and
bᵢ the entries of the removed column. The new cell is

    yᵢ = aᵢ OR (bᵢ AND c).

Let A, B and Q be the prefixes of a, b and y. Maintain two summaries

    Qᵢ implies Aᵢ OR Bᵢ
    Qᵢ implies Aᵢ OR c.

To add the exclusion of yᵢ by Qᵢ₋₁, pivot on negative yᵢ immediately
after its two forward definitions. There are exactly two RAT targets.

1. Assuming aᵢ gives both ¬Aᵢ₋₁ and ¬c. The second summary contradicts
   Qᵢ₋₁. The LRAT hints use the old prefix mutex, the forward implication
   to Aᵢ, its exclusion of c and the preceding summary.
2. Assuming bᵢ and c gives ¬Bᵢ₋₁ and ¬Aᵢ₋₁. The first summary contradicts
   Qᵢ₋₁ using three hints.

After the mutex, add the two reverse definitions and advance the two
summaries. The final entry needs only its forward definitions and mutex.
To derive the new row disjunction, falsifying all its y entries falsifies
every a entry and forces b. The forward definitions now falsify every c.
The old last entry is also false by the removed column's prefix mutex,
contradicting the old last row. At width one, two units conflict.

Initialization costs 4k(k−1) additions over the original k columns.
A contraction at width j uses j−1 last-column exclusions, j row lines
and j−1 surviving columns at 11j−14 additions per column. Including the
final empty clause, the exact totals for this dense compiler are

| Quantity | Count |
|---|---|
| Additions | (11k³ − 6k² − 2k)/3 |
| Fresh variables | (2k³ − 2k)/3 |

The implementation streams hints and stores the current columns.
The [Lean module](../formal/NPFormal/HallPrefix.lean) checks the prefix
implications, exclusion, row preservation, pigeonhole contradiction and
both recurrence identities. The result is a size formula for this compiler.
There is no minimality claim or formal verification of the C++ emitter.

### Projecting a chosen clique onto its colours

The [projection](lifted_hall.cpp) recovers slot choices Xᵢᵥ, vertex
colours Cᵥₕ and signed edge literals. Equal selected vertices conflict
directly. Different vertices selected by two slots force an edge.
Equal colours on those vertices force its negation. Incidence and
palette alignment follow these clauses, independent of DIMACS names.

Introduce Zᵢᵥₕ for Xᵢᵥ AND Cᵥₕ and Yᵢₕ for the disjunction of those
products over v. Colour rows imply the Y row under each possible
selection, so the selector row proves the Y row unconditionally.
Fix h and two slots. Each pair of products is incompatible by one
of the two conflicts above. Resolve away both vertex choices to obtain
the Y-column exclusion. The recovered rectangle enters the existing
Hall compiler with all prefix IDs still live.

For k colours, k+1 slots and n vertices, the unsliced prefix adds
(k+1)(k(4n+1)+n+1) lines for the products, aggregates and row coverage
plus k times binomial(k+1,2) times (n²+n+1) lines for exclusions.
The proof of the projected contradiction in Lean assumes only coverage,
distinct selected vertices and the two edge implications.

### Explicit capacitated Hall sets

For disjoint demands, detect resources by shared forbidden tuples of
size b+1, with b from 1 through 3. Use an augmenting path search on b
copies of each resource. A failed augmentation identifies a deficient
subset. The certifier expands just that subset into a rectangle with
one column per available slot.

For each choice x, process slots in order. A fresh variable z is true
exactly when x is true, the slot has no earlier occupant and x has no
earlier slot. The forward clause is vacuous RAT on fresh z. Each reverse
clause resolves tautologically with it. These definitions supply the
slot exclusions. To prove that a selected x gets a slot, assume it gets
none. Each slot must have an earlier occupant. Enumerate these with
bounded RUP steps. A repeated occupant violates a definition. Distinct
occupants together with x require the original forbidden tuple. A
missing tuple stops that proof attempt. A full slot set contradicts
the capacity by the Lean theorem `full`.

This path supports explicit forbidden tuples with a common capacity
within each resource, a unique demand occurrence per choice, and at most
one choice of that resource per demand. The projected deficit is capped
at 24 slots. The prefix shares the bounded trace buffer with finite-domain
proofs. All positive hints are replayed and the resulting rectangle
is checked before emitting any prefix. Sequential and totalizer counters
remain outside this recognizer.

## Atlas 1.2 modular counting

The [sweep](modular.cpp) consumes a connected set of input clauses.
Every pair of choices in each row has a binary exclusion. Each signed
literal x is a separate column, with incidence count h(x). Soundness
does not require the columns to be independent. If q divides every
h(x), the sum of all row totals is zero modulo q. Exactly one choice
per row makes that sum n, the number of rows. A nonzero n modulo q is
a contradiction. The recognizer selects the first suitable divisor in
2 through 16. It checks full rows of width 3 through 256 and limits a
component to 256 rows. These are engineering bounds.

### Forward residue flags

At cut i between rows, F(i,r) indicates that the running count may
have residue r. Only the following implications are required.

- Start with F(0,0) and forbid F(n,n mod q).
- For each row bit p and residue r, F(i,r) and p=b imply F(i+1,r+b).
  Residue indices wrap modulo q.

Initially every row prefix is false and only residue zero is active
at every cut. Fresh unit clauses set this state. Processing x appends
it to each incident row's prefix OR. A RUP exclusion of x against the
previous prefix uses the original pair exclusions, the initial false
unit and the OR definitions. Consequently the prefix increases by
exactly x, with no carry.

Between the first and last incident rows, suppose j incidences precede
a cut. Define each new flag by a fresh multiplexor. When x is false it
copies the old flag r. When x is true it copies the old flag r−j.
At the last cut the shift is h(x) mod q = 0, so no change is needed
there or beyond. To re-establish a transition, first guard it by ¬x.
Under x, the entering flag recovers the old residue. The old row bit
is zero for touched rows and unchanged elsewhere. The previous
transition and the output multiplexor propagate the new residue.
For a touched row and b=0 the OR implication already supplies the guard.
Under the negated unguarded goal the guard forces x false, so one more
RUP step reuses the old transition. Thus no exactly-one clauses over
the flags are necessary. At the end, each original row forces its final
prefix true. Following n transitions reaches the forbidden flag.

For a column whose extreme incident rows differ by d, the four costs
are 4h for OR updates, 4qd for multiplexors, 2q(d+1) for transitions,
and 2q(d+1)−qh for guards. Including initialization, final row units
and the empty clause, the exact totals are

| Quantity | Count |
|---|---|
| Additions | q(3n+1)+2n+1 + Σₓ [4h(x)+8qd(x)+4q−qh(x)] |
| Fresh variables | q(n+1)+n + Σₓ [h(x)+qd(x)] |

Each original pair must still be found. The number of hints in one
prefix exclusion grows with prefix length. Linear additions per row
for prefix ORs therefore do not imply linear total hint bytes.

[Lean](../formal/NPFormal/ModularSweep.lean) checks the prefix arithmetic,
rotation, transition transport, final obstruction and the interchange
of the two incidence sums. The recognizer, hint IDs and cost accounting
remain executable code. [Evidence tests](../benchmarks/atlas12/test_evidence.py)
check the formula on the three retired complete hypergraphs.

### Projection, grouped choices and counters

The [projector](lifted_hall.cpp) now buffers the product and row
definitions, checks them by propagation, and checks every cross-row
pair before sending any clauses to the output stream. It repeats
the deterministic pair lookups to stream exclusions and passes just
their IDs to the dense Hall tail. Its prefix count is unchanged.
The new tail adds (11k³−6k²−2k)/3 clauses. The screening cost estimate
k²(k+1)n² is capped at two million. The implementation retains finite
limits on the definitions it buffers.

A second route groups choices by cross-row exclusion components and
introduces a disjunction for each group in a row. A group can contain
several simultaneous true literals. Its disjunction excludes the
corresponding disjunction of another row only if all cross pairs have
original exclusions. A missing pair aborts the attempt. The resulting
rectangle uses the same dense proof tail.

The counter route removes a proposed family of disjoint demand clauses
and finds connected components of the remaining clauses. A candidate
resource upper bound b requires a propagation conflict for **every**
(b+1)-subset of that resource's input choices. Ordered input IDs
certify these exclusions by RUP, after which the existing capacitated
Hall translation proves a deficit. This uses only the proven upper
bound. It does not infer a lower bound or equivalence from a one-sided
totalizer. Search tries capacities 1 through 3, at most 25 demands,
and one member of each resource per demand. It can miss valid systems
with ambiguous rows or shared auxiliary variables. It does not implement
arbitrary weighted cutting planes or general division.

## Atlas 1.3 guarded windows and division

### Conditional Hall

The [dense compiler](dense_hall.cpp) accepts a common assumption a.
Every initial row is guarded by ¬a. All exclusions and auxiliary
definitions are unconditional. Every contracted row retains ¬a, so
negating that row supplies a for exactly the old RUP hints. The final
clause is ¬a. The number of additions is unchanged from RR145. The
ordinary unguarded call still ends with the empty clause.

### Circular packing

[window.cpp](window.cpp) scans the flat arena. It looks for n wide
clauses of width n and n disjoint compressed rows of width k. The
wide clauses only propose an order. Pairwise exclusions between the
aligned compressed alternatives give a row graph. A clique on k+1
rows is a direct Hall witness. When there are just k rows in the
candidate clique, expand each compressed alternative along a tree of
implications u → (v ∨ w). The proof uses those implications in reverse
tree order to establish coverage, without assuming the reverse gate.

For maximum expanded group size D, take g = gcd(n,D), b = n/g, h = D/g.
Each row has b consecutive bins of g leaves. Require (k−1)h < b < kh.
A bin is a fresh disjunction. For every pair of rows, every bin and
every relative offset from 1−h through h−1, check a binary implication
path from each leaf to the negation of each opposite leaf. Save the
union of the relevant paths in propagation order. These give one
exclusion per leaf against the opposite bin and one exclusion between
the bins. All planning must finish before the first proof addition.

Each h consecutive bins form a window. Precompute the windows for
every start and each non-anchor row. Exclusions between corresponding
windows follow by resolving the bin exclusions against the two OR
definitions. Under a chosen anchor bin s, the available offsets are
h through b−h. Windows starting at s + rh for r = 1 through k−2 cover
these offsets. Use the already excluded offsets and the forward OR
implications to prove each guarded row. The k−1 remaining rows cannot
fit k−2 windows. Derive ¬anchor for each s, then use the anchor
disjunction.

For H(t) = (11t³−6t²−2t)/3, the exact addition count is

| Part | Additions |
|---|---:|
| Bin definitions and row coverage | kb(g+1)+k |
| Bin exclusions | C(k,2)b(2h−1)(g+1) |
| Window definitions | (k−1)b(h+1) |
| Window exclusions | C(k−1,2)b(h+1) |
| Guarded rows, Hall contractions and final conflict | b(k−1+H(k−2))+1 |

Fresh variables total kb + (k−1)b + b·2((k−2)³−(k−2))/3. Path lengths
affect proof bytes. The detector has order, search and memory limits.
Examples include n ≤ 640, 4 ≤ k ≤ 20, h ≤ 10 and b ≤ 120 for the
anchored route. On large files the first 512 clauses must include at
least 16 units, 128 binaries and 500 units or binaries in total.
Inputs above 150 MB or ten million clauses skip this route. Ordinary
small inputs still use the standard frontend deadline.

### Repeated choices and division

[threshold.cpp](threshold.cpp) considers m equal-width demands, with
each signed input in at most d of them. A selection of x inputs covers
at most dx demands. Thus x ≥ ⌈m/d⌉. For a common positive coefficient
d, the integer lower bound is (m+d−1) div d. Rounding down m/d loses
information whenever m has a remainder.

The recognizer seeks a sequential counter for u = (m−1) div d. The
only requirements are certified propagation of thresholds through
each input, increment on selection and exclusion of overflow. A true
input takes rank j when previous threshold j−1 holds and threshold j
does not. Threshold zero is true. High thresholds beyond the prefix
length are treated as false. Negating all available ranks forces the
previous flags in sequence and leads to overflow or the last rank.
Taking rank j forces threshold j at every later input. Two distinct
inputs therefore cannot occupy that rank. This argument permits
spurious high flags in a one-way encoding.

Give each demand containing a particular input a distinct occurrence
index in 0 through d−1. For the first du+1 demands form a rectangle
with du columns indexed by rank and occurrence. Cells are disjunctions
of rank witnesses and may be empty. A repeated input never contributes
to the same column twice. Other pairs are excluded by rank propagation.
Apply the ordinary dense Hall proof. The detector tries widths 4–16,
5–64 demands, at most 100 inputs, 2 ≤ u ≤ 24 and du ≤ 48, with further
size and incidence limits. The actual clauses supplying each threshold
transition are mandatory. This is a restricted cover cut.

[WindowHall.lean](../formal/NPFormal/WindowHall.lean) checks the
offset argument, the guarded rectangle, the two example counts,
ceiling division, the gap and rank lemmas and the slot injection.
It does not verify C++ extraction, arbitrary LRAT files or optimality.
The [recorded replays](../benchmarks/atlas13/README.md) and small
LRAT and DRAT tests cover executable certificates.

## Atlas 2.0 development. Sparse Hall from exclusion components

The automatic frontend tries this pass when Hall and table scans are enabled.
The input bounds are 30,000 variables and 250,000 clauses. Take all nonbinary
clauses as signed choice rows, including units. Require different widths,
variable-disjoint rows, at most 512 rows, width at most 512 and at most
8,192 choices. This sufficient condition leaves the existing detectors
available if extraction fails.

Use an edge between distinct choices a and b only for an input binary
(¬a ∨ ¬b). Ignore binaries outside this signed graph. After deduplication
a connected component of size s is a slot exactly when every vertex has
degree s−1 and each comes from a different row. An isolated choice is a
private slot. Check the full component before using it. Connectivity on
its own would allow a path of length two to hide two compatible endpoints.

A satisfying assignment selects at least one choice in each row. Picking
any one true choice per row gives a matching since two chosen literals
in one slot would violate their binary. The existing augmenting-path
search supplies a failed alternating tree with k+1 rows and k slots.
Every reached slot is occupied. Every reached row except the root is
the distinct mate of one of those slots. The implementation can stop
after a suitable failure. The [independent audit](../benchmarks/atlas20/interval.py)
computes a maximum matching and checks a matching lower bound against
the alternating-set upper bound.

### Cost of the sparse proof

Use the RR136 contraction with the original input IDs, even for one-literal
rows. For pivot (r,c), let D be the other rows in c, d = |D|, and J the
other columns in r. In each j in J, let a_j count old cells in D and
b_j count occupied cells outside D and r. Replace the d cells by

    y_ij ↔ x_ij ∨ (x_ic ∧ x_rj).

Missing cells are false. An occupied old cell requires an extra forward
clause. The exact counts at this pivot are

    fresh variables = d |J|
    additions = h + Σ_{j in J} (3d + a_j + d b_j + d(d−1)/2).

Here h counts rewritten rows through the first empty clause, usually d.
The four summands count three defining clauses per cell, the optional
forward clauses, new versus stationary exclusions and new versus new
exclusions. The final empty clause is already in h. Sum over the pivot
plan. The 255-slot limit and 500,000 preflight work budget still apply.

[ComponentHall.lean](../formal/NPFormal/ComponentHall.lean) proves the
witness contradiction, the elimination of a forced slot from every other
row and preservation of row coverage and mutexes under a pivot. The code
for extraction, plan selection, accounting and hint generation remains
outside this Lean result. The [replay records](../benchmarks/atlas20/README.md)
use the original formula as the checker input.

## Atlas 2.0 experimental live clauses

Build with `python -B -m np.native_sat.build --live-only`. The separate
`atlas-live` program connects a CaDiCaL 3.1.0 proof tracer to an
IPASIR-UP propagator. It requires a new LRAT output path. Use the
existing checker on the original CNF for every UNSAT result. SAT models
are evaluated on the original formula before returning. UNKNOWN may
leave a proof prefix, which cannot certify an answer.

### Maintaining the proof

Reserve the m input IDs. Each live solver ID maps to an external clause
and a proof label. A derived CDCL step translates each antecedent through
this map. A deletion makes the premise unavailable to the next snapshot.
The emitted trace can retain it. Extra clauses leave previously valid
RUP derivations valid, and the structural RAT steps pivot on extension
variables fresh to that transaction. The driver disables CDCL factoring,
rejects solver RAT witnesses, restored originals, unexpected extension
variables and unmapped antecedents. It supports a single solve call.

Let D be the decisions in a prefix and G the disjunction of their
negations. Discard clauses satisfied by D and remove falsified guard
literals. A residual clause C with source ID i needs no extra premise.
When replaying a guarded RUP step the checker assumes the negation of
G, which leaves precisely C in i. A shortened clause using additional
unit propagation needs the unit reasons followed by i. We give each
shortening its own label. Dropping entire clauses is safe for a
refutation of this relaxation.

The [adapter](live/lift.hpp) accepts local text LRAT from component
Hall, clique Hall or graph parity. It maps premise and derived IDs,
including the signs of negative RAT targets. It shifts each new variable
above all preceding proof variables. Each addition C becomes C ∨ G with
the old pivot first. For RUP the guard is false by assumption. For
extension RAT every opposite-pivot clause was introduced in this same
transaction. Its resolvent carries the same G and the original local
check still applies. The final empty clause therefore becomes G. At
depth zero G is empty. Failed or expired transactions are discarded
before supplying any clause.

CaDiCaL reports a submitted external clause as a new original. The
[bridge](live/main.cpp) accepts this event only if its literals match
both the supplied clause and the last derived clause in the pending
transaction. It emits that transaction and maps the new solver ID to
its final proof label. The checker receives no additional axiom.
[LiveGuard.lean](../formal/NPFormal/LiveGuard.lean) proves conditional
discharge, preservation of live models and extension existence outside
the prefix. It does not formalize LRAT syntax, callback ordering, ID
management or the upstream solver.

### Prototype bounds

By default, at most 30,000 variables and 250,000 original clauses. A live database
over 500,000 clauses or 12 million literal occurrences, or a proof over
two million labels at a callback, terminates the experiment with an
error. The local adapter skips redundant clauses wider than two and
any row wider than 512. It limits a transaction to 50,000 additions
and applies further recognizer limits. The default 20 ms per prefix
is cooperative. Local compilation, replay preparation and external
callbacks can overrun it. The complete [evaluation](../benchmarks/atlas20/LIVE.md)
keeps the active, observation-only and plain variants separate.

The [choice study](../benchmarks/atlas20/CHOICE.md) allows depths
through eight. With `--wide` the limits are one million variables,
2.5 million input rows, 3.5 million live clauses, 25 million live
literal occurrences, eight million labels at a callback and 250,000
staged additions. The file-size and row-width checks still apply.
Snapshots above 100,000 variables or 800,000 clauses are filtered to
candidate variables. The filter discards an entire clause if any
variable lies outside the selection. The remaining variables are
numbered densely. Proof import inverts the numbering and shifts new
variables above all earlier global variables. An empty selection or
a cap yields no conclusion about the original formula.

With `--screen`, [candidate selection](live/candidates.hpp) runs
before attaching the propagator. It looks for cross-row exclusion
support, small heterogeneous choices and at least three distinct
same-parity ternary patterns on a triple. Only selected variables
are observed at positive depth. An empty selection leaves the
propagator detached. Decisions on other variables are omitted from
guards. Each imported proof still has to work from just its own
guard and the live proof premises. Neither the screen nor the solver
trail can supply a free premise.

With `--verbose`, a reverse walk follows signed hint IDs from the
conclusion through the staged additions. The resulting premise counts
exclude unused staged consequences. Derived units and binaries also
carry the solver ID, proof label, redundancy flag and signed literals.
Derived includes simplification and previous external transactions.
Establishing that a particular clause was indispensable would require
a separate deletion test.
