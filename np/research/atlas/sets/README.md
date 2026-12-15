# Minimum set requirements

[Open the ten comparisons](https://gregorymorse.github.io/NP-complete/atlas/#map=sets)
or [trace two identical tests in Exact Cover](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-SM03&example=fixture&gadget=requirements&part=2).

Fix the earlier stages, all indexed choices and any signed cardinality
bound. Each requirement is a group of choice indices. Hitting Set stores
the groups directly. The other three problems store the transpose, so
the group for element e lists all choices containing e. Two equal
choices still have their own bits. An empty choice still has its bit.

| Target | Pairs | Group test | A justifies B when | Groups to keep |
|---|---:|---|---|---|
| Set Cover | 2 | At least one | A ⊆ B | Inclusion minima |
| Hitting Set | 3 | At least one | A ⊆ B | Inclusion minima |
| Exact Cover | 2 | Exactly one | A = B | One of each distinct group |
| Set Packing | 3 | At most one | B ⊆ A | Inclusion maxima of size at least two |

The counts in the table refer to the [comparison index](../comparisons.csv).
The coverage and hitting rows together refer to five pairs.

## Scope and proof

Each nontrivial requirement on each side must have a single justifying
group on the other side. Only packing groups of size zero or one are
vacuous. The competitor can introduce new groups, reorder them, repeat
them and even pay for vacuous packing rows. Implications that need several
groups together or depend on the budget are outside this comparison.

[SetBasis](SetBasis.lean) instantiates the [shared basis algorithm](../basis/AtlasBasis.lean).
After dropping vacuous rows it returns mutually incomparable groups. For
each retained group A choose a competitor group B justifying A. In the
other direction some original group justifies B, hence a retained group
C justifies B. Then C justifies A, so C equals A by incomparability.
Antisymmetry now gives A = B. Thus the competitor contains every retained
group. This argument also works for packing, where a stronger group can
have *more* incidences.

For the retained list R the exact output dimensions are

- Hitting Set has n elements and |R| sets. The other three have |R|
  elements and n sets, where n is the original witness width.
- The total incidence count is the sum of |A| over A in R.
- Both |R| and the incidence count attain their separate lower bounds.
  The proof works for every nonnegative additive price on groups.

[SetMaps](SetMaps.lean) constructs the four typed output matrices. For
packing, only the overlaps of distinct choices must agree. Removing a
singleton can change diagonal overlap. The witness map and inverse are
identity on the original bits in all four cases. The counting theorem
also applies after an arbitrary typed parsimonious prefix.

## Validation

Run `python -B -m np.research.atlas.sets.verify` from the repository root
with the audited Lean library available. The [receipt](../../../results/atlas-sets-lean.json)
pins the source closure and records the axiom audit and replay.

The [probe](SetProbes.lean) runs the typed output maps and enumerates
accepted words on the resulting groups. The [Python replay](verify.py)
checks the records up to group order, both dimensions, idempotence and
equality of the accepted word sets. It compares with the original and
optimized Python predicates and a separate all-pairs inclusion oracle.
The census includes every Boolean incidence matrix with both dimensions
from zero through three, each signed budget from −1 through n + 1 when
applicable, and three profiles on each of ten atlas routes.

| Check | Result |
|---|---:|
| Distinct typed inputs | 12,712 |
| Candidate assignments | 94,822 |
| Accepted assignments | 20,184 |
| Inputs with fewer requirements | 11,570 |
| Requirements removed across all inputs | 19,366 |
| Incidences removed across all inputs | 29,382 |

These are checks of the Python correspondence on the stated inputs.
The universal Lean results apply to the mathematical compiler under the
specified one-group rules. There is no claim of a globally shortest
encoding or proof that arbitrary Python execution agrees with Lean.
