# Boolean constraint family

This expansion implements ranks 30–34 together, independently of the contiguous
ranked prefix: signed/positive exact-one SAT, signed/positive NAE-3-SAT, and
circuit SAT. There are 30 implemented canonical ranked relations. Their raw
count-recovery and explicit normalized-exact views each cover 900 ordered cells.
The 899-record program remains active; this is a family milestone, not a claim
that all inventory entries have executable specifications.

[Models and native solvers](families/boolean.py), [direct transformations](transforms/boolean.py),
[exact parameter maps](encodings/boolean_sizes.py), [tests](tests/test_boolean_family.py),
[portable cases](fixtures/boolean.json), [positive/strict evidence](results/counting_examples.json).

## Witness conventions

`TripleFormula(nvars, clauses, kind)` counts full Boolean assignments, including
unused variables. Every constraint has exactly three literal occurrences.
Signed exact-one and signed NAE retain repetitions and opposite literals.
Positive exact-one also permits repetitions, as in Schaefer's relation-based
formulation. Positive NAE represents three-element hyperedges and requires
three distinct positive variable IDs. These restrictions are validated, not
silently coerced. Every raw triple is retained in the parameter counts.

Exact-one requires the sum of the three literal values to equal one. NAE
requires that sum to be one or two. A repeated literal can therefore force a
value or make a constraint impossible; converting a triple to a set would be
incorrect. Empty conjunctions retain every declared variable assignment.

`normalized-nae-3sat` and `normalized-positive-nae-3sat` are separately named
relations: the first declared variable is false. With no variables, there is
one empty witness. Raw NAE keeps both complementary assignments. No absolute
orientation is silently imposed on a raw problem.

`CircuitSAT` uses topologically ordered Boolean DAG nodes. Inputs precede gates;
gate arguments reference earlier nodes. The output is a node index or an
explicit Boolean constant, with integer zero distinct from Boolean false.
Supported gates are NOT, AND, OR, XOR and constants. AND/OR allow arbitrary
fanin, including zero. Witnesses contain input bits only; unused inputs count,
whereas gate values never become independent witness choices.

## Reusable native engine

The [finite-table engine](families/table_engine.py) performs support propagation,
deterministic branching and memoized counting. A triple has at most eight
local rows, even with repeated/opposite literals. Scope variables are deduplicated
only while building a consistent truth table; literal-occurrence semantics are
evaluated before deciding which rows survive. Tautological tables can disappear
without deleting their declared variables. Unconstrained domains contribute
their full product to counts.

This kernel is reusable for finite-domain CSP work. It is not a conversion to
SAT and is not a claim of competitive CSP performance. Circuit search evaluates
partial gate values, rejects forced false outputs, and aggregates free inputs
when the output is already true. A constant true circuit with 100 inputs counts
as 2^100 without enumerating those assignments.

## Exact-one OR shared with Hamiltonian gadgets

For input literals a,b, use four fresh variables z,u,v,w and three exact-one
constraints:

```
R(a, -z, u)
R(b, -z, v)
R(u, v, w)
```

They have a unique extension for every input pair:
z=a OR b, u=z AND NOT a, v=z AND NOT b, w=NOT(u OR v).
The equations prohibit a false z when either input is true, and prohibit a
true z when both inputs are false. Each remaining slack is determined.
All 64 input/helper assignments are checked independently.

This is the existing exact-one relation used in the Hamiltonian port compiler,
now factored into [one shared kernel](families/boolean_gadgets.py). The graph
construction and the Boolean family call that kernel. No novelty claim is made.

For SAT clauses of widths w_j, let G=Σmax(w_j−1,0). When m>0 and no clause is
empty, use a false/true pair F,T with R(F,F,T), OR-chain each clause, and force
its last literal with R(last,F,F). Exact output counts are:

**n'=n+2+4G, m'=1+m+3G, L'=3m'.**

An empty conjunction instead retains n variables and zero constraints. An empty
clause maps to R(x,x,x), a one-variable, one-constraint false instance.

To remove signed literals from exact-one SAT, create one complement wire per
distinct negatively used variable. Let there be r such variables. If r>0, add
a forced F,T pair and R(x,not_x,F) for each complement wire. Replace negative
occurrences by those wires:

**n'=n+r+2, m'=m+r+1.**

If r=0, inclusion is the identity. Every auxiliary value is fixed by the
original assignment; the transformation is bijective, not merely equisatisfiable.

## NAE OR and the two global phases

With a reference bit F=0, these constraints uniquely define z=a OR b:

```
NAE(a,b,-z)
NAE(-a,z,F)
NAE(-b,z,F)
```

The second and third constraints force a→z and b→z; the first excludes the
remaining wrong output. If F=1, global complementation gives the other phase.
Add one reference bit before the n original input bits, OR-chain each clause,
and finish it with NAE(last,F,F). With the same G:

**n'=n+1+G, m'=m+3G.**

Raw target assignments have exactly two lifts of each source assignment, one
per reference-bit value: **#target=2·#source**. The decoder XORs the original
wire values with F, and exact recovery divides by two. The explicitly
normalized target fixes the first bit F to false and is bijective. Both
algorithms are checked on the same positive source cases. Even an empty SAT
universe has a nonempty target reference bit, so the factor remains two.
Empty clauses emit the fixed false NAE(F,F,F) instance.

## Signed NAE to positive three-element hyperedges, exactly

Opposite literals in a triple make it tautological; drop that constraint while
retaining all original variables. A triple containing only one distinct literal
is impossible and maps to the complete 3-uniform hypergraph on five vertices:
every two-coloring has a monochromatic triple.

For the other cases, let r be the number of distinct negative variables after
tautology removal, b the number of two-literal-support triples, and t the number
of three-literal-support triples. If r=b=0, use direct positive inclusion.
Otherwise anchor a five-vertex block at the **first source variable**, F1.
Add F2,T1,T2,T3, and all triples among those five vertices except (T1,T2,T3).
There are nine such hyperedges. The block has exactly the two complementary
colorings with F1=F2 and T1=T2=T3 opposite. Once F1's source value is given,
the block's entire extension is unique; no extra phase factor is introduced.
The 32 colorings of the block are exhaustively checked.

For each complement wire y of x, use NAE(x,y,F2) and NAE(x,y,T1), forcing
x≠y. A binary-support source triple NAE(a,a,b) means a≠b and uses the same
two constraints. All target hyperedges have three distinct vertices. Then:

**n'=n+r+4, m'=9+2r+2b+t.**

The raw map is an ordinary bijection, as is the normalized map between its
explicitly normalized variants. Tests count both directions and all small
signed/repeated triple cases.

## CNF, circuits and exact size accounting

Exact-one to CNF emits one at-least-one clause and three pair exclusions per
triple: **n'=n, m'=4m, L'=9m**. NAE emits the clause and its sign complement:
**n'=n, m'=2m, L'=6m**. Normalized inputs with n>0 add one negative unit.
These clauses have width at most three and contain no auxiliary choices. A repeated one-literal triple, or a complete NAE hypergraph on the first five variables, carries a proved zero-solution certificate and instead emits the fixed empty clause (n=0,m=1,L=k=0). The five-vertex test accepts either uniform clause sign. Every one-edge-deleted near miss is tested and retains its two raw solutions.

SAT to circuit retains all original inputs, caches negative wires, emits an
OR only for clauses of width at least two, and adds a final AND only when m>1.
With r negatively used variables and h long clauses:

**g'=r+h+int(m>1)**,
**wires'=r+Σ(long clause widths)+(m if m>1 else 0)**.

Empty conjunctions use constant true while retaining n inputs; empty clauses
use a fixed false circuit. Input-witness maps are the identity.

Circuit to CNF visits only reachable gates, retains every original input,
aliases NOT and unary AND/OR, shares required constants, and fully defines every
emitted auxiliary gate. Unreachable source gate values are not source witnesses
and need no target bits. Arbitrary OR, folded AND, XOR and width-three splitting
use the established exact circuit cost algebra. The non-emitting arithmetic
backend computes the full destination vector from this deterministic source
program; it does not infer counts by inspecting an emitted CNF.

### Checked SAT and circuit compilers

The Lean circuit model uses ordered gate slots and separate constructors for
Boolean output constants and node indices. The B08 proofs verify the actual
clause and inversion banks, their exact gate and wire counts, and the witness
bijection at both SAT widths. In the direct inversion-bank class, every
distinct negatively used input requires its own inverter and incoming wire.
The bank attains both bounds. Clause sharing or rewriting the formula changes
the construction class. [Circuit model](research/circuits/BooleanCircuitModel.lean) ·
[B08 proof](research/circuits/SatCircuitCompiler.lean) · [B08 replay](results/sat-circuit-lean.json).

For B07, the backward pass finds the least dependency-closed set containing
the output node. This minimizes the number of retained original gates among
such sets. The forward proof follows the numbered signed wires, shares one
forced constant only when a live gate needs it, and applies the same AND fold,
XOR clauses, OR definition and width-three prefix splits as the Python
constructor. All source assignments determine unique extension bits. The final
unit restricts these assignments to those with a true circuit output.
The proof applies to both widths, including circuits with dead gates, zero
inputs, unused inputs, direct constants and repeated arguments.
[Reachability proof](research/circuits/CircuitReachability.lean) ·
[B07 proof](research/circuits/CircuitSatCompiler.lean) · [B07 replay](results/circuit-cnf-lean.json).

For a node output, let c indicate a required shared constant, a count the
binary steps of all live AND folds, x count live XOR gates, and D list the
arities of live OR gates of arity at least two. Set e to zero for SAT and to
Σ max(d−2,0) over D for 3SAT. The checked totals are
**n′ = n+c+a+x+|D|+e**, **m′ = 1+c+3a+4x+Σ(d+1)+3e**, and
**L′ = 1+c+7a+12x+Σ(3d+1)+6e**. The final unit contributes one clause and
one occurrence. A direct false output gives (0,1,0). A direct true output
gives (n,0,0). [Cost theorem](research/circuits/CircuitCosts.lean).

The two receipts check 190 B08 and 60 B07 direct fixtures against Python,
including independent exhaustive target counts on every direct fixture.
They also check 67 composed exact routes on 213 fixtures and both factor-two
routes from circuit SAT to the two raw NAE targets on six fixtures. Lean proves the
typed witness equivalences for every input. Agreement between the Lean and
Python implementations is established on the replay fixtures. The two
minima concern the inversion bank and the dependency-closed slice.

### Gate definition minima and an AND improvement

For d≥1 distinct input pins and one output pin, any CNF over those pins
that defines the full OR table needs d+1 clauses, 3d+1 literal occurrences
and width d+1. The ordinary full OR definition attains all three minima.
The all-zero assignment is an isolated model, forcing d+1 clauses.
Rejecting all-zero inputs with output true requires a clause mentioning
every pin. Every other clause needs at least two literals because both
the all-zero and all-one assignments satisfy the definition.
[Lean proof](research/circuits/CircuitGateMinimum.lean).

For a live AND of arity d>2, the B07 binary fold uses d−1 auxiliaries,
3d−3 clauses and 7d−7 literal occurrences before any output assertion.
In unrestricted CNF, a single OR definition on the negated input literals
with a negated output uses one auxiliary, d+1 clauses and 3d+1 occurrences.
Lean proves strict savings on all three measures and a unique extension
for every input. For width three, prefix splitting of the OR definition
ties the fold on variables and uses strictly more clauses and literals
than the fold. This compares two specific layouts. The existing B07-SAT
registry entry still uses the fold, while the separate checked candidate
exercises the direct layout on 32 exhaustive target inventories.
[Gate comparison and replay](results/circuit-gate-minimum-lean.json).

All 148 registered primitive variants now have named positive fixtures. All
19 nonbijective variants have strict count-increase fixtures and exact
comparisons on the same source instance, with any target-convention change
explicit. The family tests include all 522 normalized CNFs through two variables,
all 256 subsets of the eight full-width three-variable clauses, raw repeated
triples, local gadget truth tables, random DAGs, constants, unused inputs,
normalization, malformed topological references and count-safe compositions.

## Sources and limits

### A native Steiner transfer exposed by positive testing

The expanded positive grid exercises real Hamiltonian and TSP witnesses, so
some routes end in nonempty Steiner networks rather than fixed false graphs.
Naive edge-subset enumeration was unsuitable for those encoded instances.
The native Steiner engine now checks the weighted root/set/element structure
directly from the graph, terminals, weights and budget. It then runs the shared
exact-cover search kernel on that native incidence view. The budget theorem
above the existing exact-cover-to-Steiner constructor supplies the bijection.
No source instance or reduction metadata is trusted by this recognizer.

Relabeled networks, modified weights, budgets immediately above/below the
required value, empty sets and small edge-subset oracles test the recognition
boundary. A hundred independent zero-cost leaves count as 2^100 without
enumeration. The general edge-tree solver remains the fallback for unmatched
instances. This is a specialized solver transfer, not a general Steiner SOTA
claim. [Implementation](families/steiner.py), [tests](tests/test_steiner_transfer.py).

Schaefer's [1978 paper](https://doi.org/10.1145/800133.804350) is the primary
classification reference; its indexed introduction includes repeated-variable
exact-one constraints. The full hosted PDF returned 403 in this pass, so no
unseen gadget proof is attributed to it. Creignou and Hermann's
[1996 counting classification](https://doi.org/10.1006/inco.1996.0016) is a
related primary reference; the publisher abstract was inspected, not its full
reduction proofs. Our concrete gadgets have local equations and independent
finite truth-table checks above.

The exact baselines are designed for readable transformations. General circuit
rewriting and minimum-size CNF synthesis remain outside the checked circuit
minima. The native solver measurements reported here concern the specified
fixtures and recognition classes.
