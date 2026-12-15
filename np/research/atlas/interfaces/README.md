# Seventeen final stages in six comparison classes

The [proof map](https://gregorymorse.github.io/NP-complete/atlas/#map=interfaces)
groups these 17 exact programs by the part of the output that may vary.
Each retains the earlier steps. A competitor that replaces those steps,
changes witness conventions or abandons a required local table can fall
outside the theorem. The six classes complete the 390 final-stage
comparisons in the [index](../comparisons.csv).

## What the bounds say

| Programs | Fixed data and competitors | Attained minimum |
| --- | --- | --- |
| Perfect 3-dimensional matching to exact 3-cover or threshold matching | Reserve room for q disjoint triples even on a no instance. A reservation is an injection from 3q positions into the universe. | [3q coordinates](AtlasMatch.lean). A feasible selection itself implies room for that many selected triples. An infeasible input need not imply this, so the reservation is explicit. |
| Perfect 3-dimensional matching to Independent Set, Clique or Vertex Cover | Keep one vertex per indexed triple and preserve each two-choice compatibility test before the global threshold. | [One edge per conflict](AtlasMatch.lean) for Independent Set and Vertex Cover, one per compatible pair for Clique. The cover witness selects the complementary vertices. |
| Precoloring to lists, lists to precoloring, raw 3-coloring to coloring | Keep vertex domains and each local allowed-pair table. | [One edge per original adjacent pair with a shared color](AtlasColors.lean). Assigning that color twice detects a missing edge. Disjoint domains already force inequality. Raw 3-coloring uses a common palette and retains every edge. |
| Undirected or directed cycle, undirected path or directed path with specified endpoints to TSP | Count cities at the input of the last zero/one map. Competitors must retain them, possibly adding cities. Price a dense undirected table with positive unsigned widths. | [n(n−1)/2 + 1 payload bits](AtlasPrices.lean), including the budget. At fixed order the budget takes one bit. A weight width of one is forced for equality only when there is a pair to store. |
| Partition to Subset Sum or Knapsack, Subset Sum to Partition | Fix indexed rows up to a positive rational multiple with integral output. Include the scalar bound. Weight and profit rows may vary independently. | [Primitive coefficients](AtlasScale.lean) minimize every [field width and the payload](AtlasAmounts.lean). All integral competitors are integer multiples of the primitive row. All-zero rows use divisor one. |
| Positive exactly-one or NAE triples to their signed versions | Represent every literal multiset up to permutation, also allowing simultaneous sign reversal for NAE. | [One record per class](AtlasTriples.lean). Retain repeated literal positions within the record. |

[AtlasPairs](AtlasPairs.lean) supplies a common enumeration of unordered pairs,
a support lower bound and the count theorem for witness equivalences.
The typed maps include the original prefixes. In particular, the TSP
bound does not optimize the prefix that created the cities, and numeric
rescaling respects the convention that fixes the first Partition item.
Even if every solution satisfies an extra constraint, that alone does
not justify removing a required local compatibility test.

## Replay

Run from the repository root with the local Lean toolchain available.

```powershell
python -X utf8 -B -m np.research.atlas.interfaces.verify
python -X utf8 -B -m unittest np.tests.test_atlas_interfaces
```

[verify.py](verify.py) builds the dependency closure, audits declarations
and sends inputs to [AtlasInterfaces](AtlasInterfaces.lean). Modes 0–16
run the named constructions. Modes 17–19 isolate the numeric passes.
The [receipt](../../../results/atlas-interfaces-lean.json) records 43 local
modules, 86 audited declarations and a peak job commitment of 991,207,424
bytes. The replay includes the positive, negative and worked inputs for
each program. It deduplicates inputs before counting.

The census covers every subset of the eight possible triples in a 2 × 2 × 2
matching, every list and pin assignment on simple graphs through order
three, all undirected graphs through order four, and directed graphs
through order three including each endpoint pair. Triple tapes of length
at most two use three variables with repetition for exactly-one and four
variables with distinct positions for NAE. Numeric tests include empty
rows, zero scalars, independent divisors and integers wider than 128 bits.

The replay compares 10,443 distinct programs and inputs. It checks the
output fields, ignoring only the ordering of edges on the two list and
precoloring maps. Independent searches examine 89,336 source candidates
and 117,007 target candidates. Each of the 21,720 source solutions goes
through every forward map and back. The target search checks for extra
solutions in the reverse direction. There are 4,048 unsatisfiable and
3,968 multiple-solution cases. These are finite Python checks. The Lean
theorems quantify over their typed inputs.

[Admission](../../../optimality/atlas_routes.py) checks source digests,
audited declarations, the named profiles and the replay totals before
adding the six components. The [teaching examples](../../../atlas/proof_examples.py)
are extra traces with their own independent witness enumeration. They
leave the published comparison fixtures unchanged.
