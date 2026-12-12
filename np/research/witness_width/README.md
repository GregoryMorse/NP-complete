# Worst-case witness width across problems

The question is how many **ordinary target witness bits** a count-preserving
converter can guarantee using in the worst case, given `n` source witness bits.
For a vertex subset this counts vertices. For Binary ILP it counts binary
columns. For Circuit SAT it counts primary inputs. It excludes the description
of the graph, coefficients, clauses, gates and the code for the converter.

## A tight bound independent of the gadget

Consider Independent Set → Vertex Cover. On the edgeless graph with minimum
size zero, all `2^n` vertex subsets are independent. There are only `2^b`
subsets of a target with `b` vertices. Every exact reduction therefore needs
at least `n` vertices on this input, regardless of how it constructs the
target. Complementing the chosen subset uses exactly `n` on every input.

[WordBudget.lean](WordBudget.lean) generalizes the argument.

* A `Space` identifies the full candidate witness type with bit strings.
  The count filters a complete duplicate-free enumeration by validity.
* A saturated source has an instance of every width `n` accepting all
  `2^n` words. An exact map using at most `n` bits transports saturation.
* A `Plan s t d` has an actual product bijection with `2^d` tags and
  uses at most `n+d` output bits. Composition adds the overheads.
* For every `n`, the same full input forces **every** target carrying at
  least `2^(n+d)` solutions to use at least `n+d` bits. Thus the upper
  bound is attained and optimal over all constructions for this measure.

For `d=0` this gives the exact optimum `n`. For `d=1` the optimum is
`n+1` even if competitors choose different integer divisors on different
inputs, provided each positive input requires a divisor of at least two.
A contract allowing divisor one on the hard inputs falls outside this
second lower bound. Decision alone gives no such capacity guarantee.

[WidthStars.lean](WidthStars.lean) proves pointwise optimality whenever
more than half the source words are accepted. For Independent Set with
threshold at most zero and a vertex touching all edges, every subset
omitting the center works, and the singleton center works too. Equality
at half is insufficient. One forced bit can leave just half the words valid
and can be removed with reconstruction.

[WidthRigidity.lean](WidthRigidity.lean) proves a second result for the six
ordered conversions among Independent Set, Vertex Cover and Clique.
On their canonical full inputs, matching the optimal order forces zero
edges for the first two targets and a complete graph for Clique. The direct
map also minimizes signed threshold width among tied outputs.

## Implementations and scope

[plans.py](plans.py) binds 38 registered exact primitives to typed terms
from [WidthGraphs](WidthGraphs.lean) and [WidthAdapters](WidthAdapters.lean).
It enumerates the reachable ordered pairs, omitting identities and retaining
both direct graph-to-ILP encodings. The search chooses a short example path.
The lower bound holds independently of the search.

| Contract | Plans | Ordered pairs | Worst-case bits |
| --- | ---: | ---: | ---: |
| Exact | 59 | 56 | n |
| Strict integer division | 30 | 30 | n+1 |

All strict pairs also have an exact plan. The optional [tag constructions](WidthTags.lean)
append one unused CNF variable, one zero column in ILP or one indexed zero
item in Subset Sum. The latter preserves declared item and target widths.
ILP recomputes signed widths. The division plans demonstrate attainment
within that contract and stay outside production routing.

Run from the repository root with the pinned, audited Lean library available.

```text
python -Bm np.research.witness_width.verify
python -Bm unittest np.tests.test_witness_width
```

[Verification](verify.py) generates an explicitly typed Lean declaration per
plan, audits its axioms, and [replays](WidthProbes.lean) both witness maps on
full inputs of widths zero through four. It independently counts the Python
source and target on those instances, all applicable stored cases through
six witness bits and the signed ternary cube. The graph check enumerates all
labelled graphs through order four and thresholds from -1 through n+1.
The [receipt](../../results/witness-width-lean.json) pins inputs and the
generated program. Its `plans` array lists each path, contract overhead and
theorem. The correspondence check is finite. Running time, complete encoded
size and the Python implementation itself remain separate proof obligations.
