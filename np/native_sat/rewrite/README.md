# Certified symmetry and clause factoring

The [0.8 controller](../../benchmarks/atlas08/README.md) defaults to
`--mode auto`. Select `--mode adaptive` to skip the structural frontend,
or `--mode stock` for the unmodified backend. The adaptive compiler,
`lex`, `chain` and `relabel` route every completed rewrite to CaDiCaL
for LRAT even when the requested fallback was Kissat. Use revision
`1762ba5` to reproduce the historical 0.7 Kissat chain experiment.
Build `python -m np.native_sat.build --frontend-only` as well for `auto`.

See [certified block sorting](CHAIN.md) for the later `lex`, `chain`
and `relabel` modes. The one-bit proof and counts below apply to `sym`.
The [overlapping pair compiler](PAIRS.md) adds growing prefix keys,
the `pairs` and `pairs-relabel` experiments and a fallback in `adaptive`.

These are opt-in experiments for Atlas 0.6. They leave the default solver and
the standalone 0.5 frontend unchanged. The [paired measurements](../../benchmarks/atlas06/README.md)
include a loss on a case solved by stock CaDiCaL.

Build the [pinned tools](../README.md) first. From the repository root run

```sh
python -m np.native_sat.build --dependencies-only
python -m np.benchmarks.blind25.build
python -m np.native_sat.rewrite.build
python -m np.native_sat.rewrite.run input.cnf --mode sym --backend cadical --proof answer.lrat
python -m np.native_sat.rewrite.run input.cnf --mode sbva --backend kissat --proof answer.drat
python -m unittest np.tests.test_native_rewrite
```

The driver accepts `--mode stock`, `factor` (enable built-in factoring),
`structural` (Kissat's built-in structural tie-break), `bva`, `sbva` and
`sym`. The latter three run a separate C++17 process. A skipped rewrite
or a miss on `--cap-ms` (default 250) passes the original input to the
backend. The overall `--seconds` limit includes startup, rewriting, backend
search and model or proof assembly. Independent checking follows. A checker
timeout is UNKNOWN. A rejected proof or model raises an error. Only verified
answers can produce exit 10 or 20.

## One signed involution

[Heule, Hunt and Wetzler](https://www.cs.cmu.edu/~mheule/publications/sbp.pdf)
gave an earlier treatment of symmetry breaking in DRAT. Here the compiler
derives one comparison in fresh coordinates. It assumes no general PR rule
and makes no claim that an arbitrary lex-leader is RUP or RAT.

Try swapping two disjoint rows whose choices are paired by a perfect
matching of binary exclusions. For a matched pair of signed literals the
relative sign determines how their underlying variables map. Other
candidates come from individual variable transpositions and two copies of
signed incidence refinement rooted at the candidate variables. Refinement
is a heuristic. Accept only if the action commutes with negation, squares
to the identity, and the sorted image of every touched clause is an input
clause. No single-variable sign flips. At most one comparison per invocation.

Let σ move s underlying variables and touch t clauses, counting clauses
fixed as sets. Let h count moved literal occurrences in these clauses.
Choose a positive moved variable a and b = σ(a), possibly negative.
Introduce q and one y per moved variable x. Write σ(x) for the corresponding
signed **input** literal. The RAT pivot is always the first literal below.

```text
q ↔ a ∧ ¬b             (-q a)       (-q -b)        (q -a b)
y ↔ if q then σ(x)    (-y q x)     (-y -q σ(x))
         else x        ( y q -x)    ( y -q -σ(x))
```

For each block the first two clauses are vacuous RAT. Each remaining clause
lists the two negative IDs of that block's first clauses. The resolvents
are tautologies. For each touched input clause C let D replace moved
variables by y with signs preserved. Derive D ∨ q by RUP using the normal
gate implications and C. Derive D by RUP using the split just derived,
the swapped implications and σ(C). With D = ¬y(a) ∨ y(b) perform the same
two steps using the selector definition, extending y to signed literals.
Under a violation, q false contradicts q ∨ ¬a ∨ b. With q true the swapped
value of a forces b, contradicting ¬q ∨ ¬b.

Delete the t original touched clauses, all definitions and all split clauses.
The backend receives m+1 clauses with header bound n+s+1. The proof uses
exactly **s+1 fresh variables, 4s+2t+5 additions, 4s+2t+4 deleted IDs and
4s+2h+3t+8 hint entries** (excluding deletion IDs and terminators).
This is an accounting identity for this compiler. It gives no minimum.

On SAT, read the moved variables from y and the others directly. Conversely
every input model can be mapped to an ordered model by applying σ iff q.
The [Lean module](../../formal/NPFormal/CertifiedRewrite.lean) proves this
under a symmetry hypothesis, including gate semantics. For signed actions
use the signed literal set as the coordinate type. The finite permutation
check, sign conventions, parser and hint generation are tested separately.

## Clause rectangles

For every original clause of width 2–8, index each possible residual
disjunction after removing one literal. Greedily grow a rectangle of r
literals Lᵢ and c common tails Rⱼ. Only commit when rc > r+c. Each original
clause can be used once. Derived clauses do not seed later rectangles.

1. Add (z ∨ Rⱼ) for each tail by vacuous RAT on fresh z.
2. Add (¬z ∨ Lᵢ). For every opposing clause the RAT hint pair is its
   negative ID and the positive ID of (Lᵢ ∨ Rⱼ). The latter is the resolvent.
3. Delete the rc original clauses. Each rectangle uses one fresh variable,
   r+c additions, 2rc hints and saves rc−r−c clauses.

The `sbva` mode uses the [three-hop heuristic of Haberlandt, Green and
Heule](https://doi.org/10.4230/LIPIcs.SAT.2023.10) when candidates tie
on the number of retained tails. A loop-free edge weight counts shared
input clauses regardless of sign. Three sparse multiplications compute
the score on the original graph. The `bva` control uses the same search
and literal order without these scores. The bounded single pass differs
from a full iterative SBVA implementation.

Given a satisfying assignment, z can be true exactly when every Lᵢ is true
and false exactly when every Rⱼ is true. Both extensions are possible.
Lean proves existence and the condition for two extensions. Neither
rewrite is suitable as a general constant-divisor counting reduction.
In particular, symmetry can eliminate models and leave unused header
variables free.

## Proof handoff and limits

Deletion makes the backend's input exactly the live clause set. Extra
premises can invalidate RAT steps. The rewritten DIMACS uses increasing
live IDs. The joiner maps backend input IDs through that list and offsets
derived IDs by the last prefix ID minus the new input count. It translates
positive hints, negative RAT hints and deletions, preserving signs and order.
Literal fields keep their DIMACS numbers. DRAT concatenates directly.
Every final proof is checked against the **original** CNF. Small-case tests
also replay every prefix step, including steps unused by the backend.

Skip over 150 MB, two million declared variables or clauses, 1.2 million
literal occurrences, empty or tautological clauses, repeated literals or
duplicate clauses. Symmetry rejects moved units, support over 4,096 and
more than 50,000 touched clauses. Rectangle growth uses at most 256 tails
per seed, 64 literals, 512 candidates per tail, 4,096 committed rectangles
and bounded work for scoring and intersections. These limits constrain
the heuristic search. They do not establish completeness of recognition.

## Atlas 1.0 symmetry proposals

When neither direct block discovery nor the slice heuristic yields
three blocks, automatic selection now tries
[paired individualization and refinement](individualize.hpp). Two copies
of the signed incidence structure start with the same colours. Mark a
candidate transposition in opposite order on the two copies. Refine
literal colours via their complements and incident clauses for six
rounds. For a signed transposition, the paired colour signatures of a
literal and its mate must be reversed. If the required mate remains
ambiguous, individualize a candidate and recurse. Unchanged signatures
default to the identity.

The search caps depth at six, visits at most 120 nodes, and has a
separate work counter. It considers seed classes of size 3–128, support
up to 512 variables and at most 64 blocks. A hash collision can waste
a trial. Every successful image must still pass the original
[`Search::check`](lex.hpp) clause lookup. Intersect the moved supports
of two compatible swaps to find a common block. Reject intersecting
leaves and verify every exchange in the selected plan. Pure sign flips,
arbitrary generators and all symmetries of a formula are outside the
scope of this search.

The `ready` file adds an `ir_nodes` field. A positive value on an applied
plan identifies an IR proposal. The automatic screen also admits
binary-heavy files up to 300,000 clauses with at most 12,000 variables
if at least 90% of a sample of 128–512 lines looks binary. The 8 MB size
gate and discovery deadline remain active.

On three independent directed implication triangles the [regression
test](../../tests/test_native_domains.py) checks every LRAT prefix hint
and every used exchange. Signed shuffles preserve eight source models.
Sorting leaves four distinct projected representatives. This is a
decision reduction. Model counts need a separate orbit calculation.

With `--backend cadical-factor` the factor adapter runs only on an
untouched CaDiCaL fallback. Successful automatic rewrites always use
plain CaDiCaL and a joined LRAT proof. With `--backend ae` untouched
inputs use AE-Kissat-MAB and DRAT. See the [held-out comparison](../../benchmarks/atlas10/RESULTS.md).

## Atlas 1.1 local refinement

The [IR proposer](individualize.hpp) now starts from the common signed
colouring and records where the two individualized copies differ.
At each of six rounds it visits clauses incident to those variables,
once per clause using a timestamp. Equal signatures send no messages.
Only touched literals are updated. When a vertex has equal signatures
again it reverts to its shared baseline colour. On descent the proposer
reapplies the pinned pairs, without copying two whole colour arrays at
every recursive node. The four initial global rounds in `Search` remain.

This local procedure can discard common refinements. It is an incomplete
proposal heuristic. The unchanged signed clause check still verifies
each exchange before the LRAT compiler may act.

Every initial class of size at least three may seed a probe. Each class
tries at most 64 candidate mates against its first member, with the
existing overall limits on nodes, recursion and fuel. Up to 4,096 moved
variables are allowed. The temporary `ir` file records search nodes,
clause visits, remaining fuel and proposed block count. Its visits count
a joint scan of both signatures once and exclude the shared initial
colouring and the final exact checks.

The original disjoint-block compiler can handle a useful subgroup of
pair-indexed actions. For vertex permutations on edges, fix three
vertices a, b and c. The block of a contains edge bc and all edges
from a to vertices outside the triple. Define the other two blocks
cyclically. They are disjoint, and swapping two blocks realizes the
corresponding vertex exchange. An exchange introducing a fourth vertex
can change the anchor, so this construction does not sort the full
pair-indexed group. An isolated swap still fails the automatic
three-block requirement.

[Tests](../../tests/test_native_hall11.py) exercise the edge action,
a 129-variable colour class and an exchange moving 514 variables.
Discovery success alone is not a solve. The original model or joined
proof remains the acceptance criterion.
