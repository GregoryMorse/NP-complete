# General signed equality with one-bit right-hand sides

The fixed two-port frontier extends to an arbitrary-arity equality constructor.
For any signed linear expression S and integer target T, introduce Boolean t:

```
S - T*t <= 0
-S + (T-1)*t <= -1
```

If t=0 the rows require S<=0 and S>=1, a contradiction. If t=1 they require
S=T. Thus every valid source witness has the unique extension t=1, including
T=0 and signed coefficients. `UnitRHSEqualityCore.lean` contains this algebra
and the exact signed-width complement identity for the two helper coefficients.
The complete constructor, ordinary encoder/decoder inverses, finite counts,
declared-field widths, nonzeros and dense payload formulas are now checked by
Lean 4.35.0. Declared unsigned subset-sum adapters and polynomial bit bounds
use the same proofs. A generic `ILPFreeBit` library appends a free bit to any
signed Boolean ILP while preserving its declared headers and all original rows.
It proves both ordinary inverse laws against source-model/tag pairs, the exact
factor two, division and full destination parameters. `UnitRHSStrict` reuses it
for both signed equality and declared subset sum.

For subset sum this gives N=n+1, M=2, RHS bits=1,
NNZ=2*nnz(items)+[T!=0]+[T!=1], and coefficient field
max(A, signed_width(-T)), where A is the actual signed field needed by all
items and their negations, with minimum width one. The helper coefficient
signed_width(T-1) equals signed_width(-T). Dense payload is 2*(n+1)*bA+2.
At T=0 the original already has one-bit RHS and dominates this larger reference,
so the instance-specific portfolio should omit it. The strict reference has
N=n+2, the same rows/nonzeros/fields, payload 2*(n+2)*bA+2 and factor two.
The exact form dominates its free-bit padding; the latter is a counted test
reference, not a new frontier primitive.

The canonical verifier audits 46 declarations across four modules and checks
the actual typed Lean maps against independent Python integer arithmetic and
complete native ILP model sets. Its equality fixture requires
2,542 profiles (1,271 paired exact/strict source cases), 20,020 source worlds,
60,060 target worlds, 5,424 inverse pairs in each direction and 22 rejected
corruptions. Every one of the 786 positive strict cases doubles its original
count; all 485 negative pairs remain zero. Coverage includes zero dimensions,
unused coordinates, signed coefficients and targets, 128-bit power boundaries
and 218 declared subset-sum cases in each mode. For example, items [1,1] with
target 1 have two source models, two exact targets and four strict targets.
No target-world sampling is used in this audit.

The separate pre-integration replay used a 1.3 GB process-tree memory cap
and measured peak commit 1,291,390,976 bytes. Only propext, Classical.choice
and Quot.sound are permitted by the axiom audit. Canonical proof, fixture and
source/dependency hashes are recorded in [formal/verification.json](formal/verification.json);
that receipt determines current admission. This adds shared proof components,
not newly registered primitives or whole-grid optimality.

```powershell
python np/formal/verify.py
python -m unittest np.tests.test_linear_equality -v
```

The same two-row idea is unsafe for arbitrary knapsack pairs without an extra
condition or a forced-bit row. Counterexample: one zero-weight, profit-one
item, capacity zero, goal two. The source is infeasible, but t=0 and selecting
the item satisfy the naive paired rows. A unit row -t<=-1 restores correctness.
When the goal is positive and every zero upper-weight item also has zero lower
weight, a separate support argument may prove the unit redundant. These
branches need independent exact-count and boundary fixtures before admission.

The fixed-XOR Pareto theorem is a separate lower-bound result. These general
equality constructors establish correctness and exact costs, not optimality
over all subset-sum/knapsack transformations. One-bit RHS is the target format's
minimum field width; that alone is not a whole-transformation optimum.
