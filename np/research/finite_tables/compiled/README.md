# Signed clauses to finite and binary CSP

This optional compiler replaces the final SAT to CSP conversion on
43 finite and 43 binary routes. The registered C06 and C07 algorithms
are unchanged. Both targets use the ordinary positive-table relation.
Decision uses the same bijection as exact counting.

## Interface and costs

Fix the incoming bijection and retain all declared Boolean variables.
Remove tautologies and duplicate literals and clauses. Sort each clause
by variable, then sort clauses lexicographically by signed literals.
Set the arity cap \(c=2\) for binary CSP or \(c=3\) for the finite
compiler. Every clause must implement OR on its own inputs in isolation.

* A short clause of width \(d\le c\) permits any conjunction of tables
  on its own coordinates, without helpers. A table that rejects the
  all-false literal word must read every coordinate. Otherwise a single
  flip outside its scope goes undetected. That table alone already needs
  \(2^d-1\) different tuples. [Lean proof](TableDirectMinimum.lean).
* Each wide clause uses a private hidden variable with arbitrary domain
  and one binary constraint to each retained port. A label accepts a
  product of Boolean sets. A label cannot accept two different singleton
  words without accepting zero. Assigning a label to the first true
  literal gives exactly one extension. The [pair charging argument](../../../formal/NPFormal/CSP/StarTupleGeneral.lean)
  also bounds tuples even when rivals add more labels. [Application](TableMinimum.lean).
* Keep every declared variable, including unused ones. An empty
  conjunction leaves every assignment available. An empty clause emits
  the empty relation on zero coordinates. Its solution count is zero
  for every contract.

Write \(H(d)=d^2+\binom{d}{2}\). The following contributions add across
the normalized input. \(q_i\) is the copy count on wide clause \(i\).
\(b\) counts extra free Boolean coordinates. The [size proof](TableCosts.lean)
counts the actual tables, including all tuple entries.

| Contribution | Variables | Domain values | Tables | Scope incidences | Tuples | Tuple entries |
|---|---:|---:|---:|---:|---:|---:|
| Declared and free | \(n+b\) | \(2(n+b)\) | 0 | 0 | 0 | 0 |
| Short \(d\) | 0 | 0 | 1 | \(d\) | \(2^d-1\) | \(d(2^d-1)\) |
| Wide \(d\) | 1 | \(dq_i\) | \(d\) | \(2d\) | \(q_iH(d)\) | \(2q_iH(d)\) |

Direct enumeration is limited to widths through three. The wide tables
grow quadratically for the emitted choices. Variable identifier bits,
domain label bits and both payloads remain available through
[the target parameters](../../../families/csp.py). The proof optimizes
the six displayed counts.

## Counting and the two strict optima

For the baseline use \(b=0\) and every \(q_i=1\). Lean checks the
[ordinary witness bijection](TableWitness.lean) with one tag digit per
wide clause and one bit per free coordinate. Each local label encodes
the first true position times \(q_i\) plus the digit. The number of
lifts is \(2^b\prod_i q_i\). The [typed reductions](TableCompiler.lean)
prove the exact and divisor-two count laws after any fixed bijection
to SAT.

For an internal strict tag, demand at least two extensions on **every
independent combination** of positive local words. If every star had
even one positive word with a unique extension, selecting those words
together would give only one extension. Consequently some star has at
least two extensions everywhere. This proof allows larger nonuniform
fibers. It establishes a lower bound. The two emitted layouts themselves
have a uniform divisor of two.

| Construction | Extra variables | Extra domain values | Extra tuples | Extra tuple entries |
|---|---:|---:|---:|---:|
| Free bit | 1 | 2 | 0 | 0 |
| Double a shortest wide clause of width \(d\) | 0 | \(d\) | \(H(d)\) | \(2H(d)\) |

Both preserve table and incidence counts. Since \(d\ge3\), neither
dominates the other. The [frontier proof](TableFrontier.lean) uses
monotonicity of both \(d\) and \(H(d)\) to rule out improvements by
any other internal placement. With no wide clause, both preferences
return the free bit.

This comparison excludes sharing helpers, changing the incoming
bijection, and exploiting correlations between positive words on
overlapping clauses. In particular, C06 may add a helper to a short
clause. For one ternary clause this costs 18 tuple entries versus 21
for the direct finite table. The registered binary composition uses
30 entries versus 24 here. The binary construction improves all six
coordinates on this example.

## Example and verification

```python
from np.model import CNF
from np.reductions import recover_count
from np.research.finite_tables.compiled.routes import build, vector

p = CNF(3, ((1, 2, 3),))
exact = build(p)
free = build(p, contract='strict_division')
internal = build(p, contract='strict_division', save_variable=True)
assert vector(exact.target) == (4, 9, 3, 6, 12, 24)
assert vector(free.target) == (5, 11, 3, 6, 12, 24)
assert vector(internal.target) == (4, 12, 3, 6, 24, 48)
assert recover_count(internal, 14) == 7
```

With the audited Lean library available, run these from the repository root.

```text
python -m np.research.finite_tables.compiled.verify
python -m unittest np.tests.test_clause_tables np.tests.test_clause_tables_context
```

The [receipt](../../../results/clause-tables-lean.json) audits 65
declarations. The replay compares 624 outputs on 104 inputs, the
domains, ordered scopes, tuples up to row order, all six dimensions
and 5,280 witness round trips. It checks 516 full route inventories
and another 172 with the variable-saving preference. Independent
[tests](../../../tests/test_clause_tables.py) include all 256 signed
ternary subsets, a 64-literal clause and 10,761 strict cost comparisons.
The Lean theorems are general for the defined class. Python correspondence
is tested on finite data. No claim of publication priority is made.
