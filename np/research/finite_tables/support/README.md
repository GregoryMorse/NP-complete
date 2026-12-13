# Smaller positive tables after a fixed conversion

The opt-in [compiler](routes.py) takes explicit finite or binary CSP
tables. It keeps all variables, prunes unsupported rows and values,
and omits tables already implied by the remaining domains. The output
has exactly the same complete assignments. A separate mode attaches
one independent bit for count recovery by division.

## Worked example

On a Boolean path, the first edge requires equality. The second edge
forces the middle bit to zero. Both edge tables become redundant once
the first two domains shrink to singletons.

```python
from np.families.csp import FiniteCSP
from np.research.finite_tables.support import routes

p = FiniteCSP(((0, 1),) * 3, (
    ((0, 1), ((0, 0), (1, 1))),
    ((1, 2), ((0, 0), (0, 1))),
), 'binary-csp')
q = routes.build(p).target
assert routes.vector(p) == (3, 6, 2, 4, 4, 8)
assert q.domains == ((0,), (0,), (0, 1))
assert routes.vector(q) == (3, 4, 0, 0, 0, 0)
tagged = routes.build(p, contract='strict_division')
assert routes.vector(tagged.target) == (4, 6, 0, 0, 0, 0)
```

The two assignments are 000 and 001. Each acquires two distinct
extensions under strict division. The default `exact` mode and
`decision` share the smaller construction. Use `through_prefix`
with a bijective reduction or `route` with a checked consumer record
to run the compiler on a fixed conversion's output.

## Construction and size

1. Keep a row only if each other table has some row agreeing on
   **all** shared variables at once. Repeat to stability. An empty
   table removes support even across disjoint scopes. Each productive
   parallel round deletes at least one row, so the initial total row
   count bounds the number of such rounds. Python indexes shared
   columns and revisits a table after its row set changes.
2. Keep a value in the original domain of variable v if it occurs in
   a surviving row of every incident table. An isolated variable keeps
   its entire domain. Call the resulting domain D′ᵥ.
3. For scope Sᵢ, count the **original** rows that fit the new domains.
   Drop table i when that count equals the product of the domain sizes
   on Sᵢ. Normalization excludes duplicate rows and repeated variables.
   A full predicate can lose rows to a neighboring equality and still
   be redundant. Testing only the surviving rows would miss this case.
   The implementation never has to enumerate the product.

Write A for the retained indices, kᵢ for scope length and rᵢ for
surviving row count. The six returned coordinates are simultaneous.

| Quantity | Exact and decision | Extra for strict division |
| --- | --- | --- |
| Variables | n | 1 |
| Total domain values | ∑ᵥ size(D′ᵥ) | 2 |
| Tables | size(A) | 0 |
| Scope incidences | ∑ᵢ∈A kᵢ | 0 |
| Tuples | ∑ᵢ∈A rᵢ | 0 |
| Tuple entries | ∑ᵢ∈A kᵢ rᵢ | 0 |

These are structural counts. Label bit lengths, running time and
alternative encodings of the incoming instance are outside the bound.

## Which alternatives does Lean cover?

* **Schedules.** [SupportCore](SupportCore.lean) proves that every
  legal sequence of partial deletions contains the computed fixed
  point. All stable schedules agree on row sets. [SupportTables](SupportTables.lean),
  [SupportFull](SupportFull.lean) and [SupportEmit](SupportEmit.lean)
  prove assignment preservation, the fullness test and output typing.
  [The schedule bound](SupportMinimum.lean) compares even early stops
  with the same emission rule.
* **Local replacements.** A competitor keeps the variables and all
  surviving values. Each original constraint gets its own conjunction
  of positive tests on subsets of its scope. The conjunction must accept
  live rows and reject every original missing word over surviving
  values. In a binary scope a missing pair cannot be excluded by unary
  tests since both values have support. A test on both variables must
  pay for every live row. [SupportLocal](SupportLocal.lean) and
  [SupportMinimum](SupportMinimum.lean) permit every such binary
  conjunction with distinct columns per test, including reversed
  column order. For higher arity, allow constants, unary tests and
  full scopes. Arbitrary subscopes also qualify if some missing word
  has every proper projection supported by a live row.
* **Assignment equivalence on satisfiable binary forests.**
  [SupportForest](SupportForest.lean) assumes that from any chosen
  root constraint one can add all others, each meeting the union of
  earlier scopes in at most one variable. Disconnected components are
  allowed. Every surviving value and row extends to a solution.
  Place a forbidden pair at the root and extend over every other
  edge. All those other edges see rows that occur in real solutions.
  [SupportEquivalent](SupportEquivalent.lean) proves that equality of
  complete assignment sets therefore forces the local conditions.
  Rivals still keep the variables and use original scopes or subsets.
  This stronger comparison requires a solution and the ordering.
* **Strict division.** [SupportTag](SupportTag.lean) proves the lower
  bound for a disjoint additional component with at least two solutions.
  The free bit attains it. [SupportRoutes](SupportRoutes.lean) proves
  exact and doubled witness counts after bijective prefixes, including
  recovery by division by two. Tags shared with existing labels and
  auxiliary variables shared across predicates are outside this class.

A triangle explains the forest hypothesis. With x = y, y = z and
z ≠ x, every bit has local support and there is no solution.
Replace the last predicate with the pairs 00, 01 and 10. Both values
still survive everywhere, yet the only solution is 000. Three
singleton domains and no predicates give a smaller assignment-equivalent
representation in this cyclic case.

## Coverage and validation

The [audit](../../../results/table-support-lean.json) lists 98
registered routes and two direct table inputs. This covers all 50
sources for both targets. The 86 pairs with a separate
[signed clause construction](../compiled/README.md) count once in
the atlas. The two comparisons fix different interfaces.

The audit checks 87 Lean declarations, 600 complete witness inventories
and 102 Python versus Lean output profiles, including 20 composed
examples. At least one coordinate decreased on 73 profiles. This is
finite implementation evidence. The general theorems apply to the
Lean definitions. The [tests](../../../tests/test_table_support.py)
also enumerate all 8,192 Boolean predicate combinations across a
three-edge path and a three-edge star.

Run from the repository root.

```sh
python -m unittest np.tests.test_table_support np.tests.test_table_support_context
python -m np.research.finite_tables.support.verify
```

See [RR116](../../../RESEARCH_RESULTS.md) and
[prior work P133 and P134](../../../PAPERS.md) for the distinction
between tuple support and size minimality.
