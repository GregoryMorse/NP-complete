# Family-organized implementation program

The implementation program covers all **900 source records**. Implementation order follows mathematical families and reusable kernels, independently of the stable impact ranking. A record is not marked implemented from a name match alone. [Machine-readable ledger](family_inventory.json).

| Work family | Source records | Executable canonical records |
|---|---:|---:|
| assignment-and-scheduling | 59 | 0 |
| boolean | 45 | 9 |
| bounded-processes | 23 | 0 |
| geometry | 8 | 0 |
| graph-structure | 144 | 17 |
| linear-and-constraint | 119 | 5 |
| numeric-and-packing | 59 | 3 |
| puzzles-and-boards | 16 | 0 |
| routing-and-connectivity | 102 | 9 |
| sets-and-matching | 51 | 7 |
| strings-and-codes | 21 | 0 |
| unclassified | 253 | 0 |

## Code layout

- `families/`: precise models and deterministic native solvers, named by mathematical family.
- `transforms/`: direct constructions grouped by their target/domain techniques; no rank numbers in canonical module names.
- `encodings/`: shared functional CNF backends and independently evaluated size programs.
- `fixtures/`: portable small instances, independently enumerated expected counts, roles, boundary categories and provenance.
- `testing/`: fixture codecs and mandatory positive/strict counting audits.
- Older rank-named modules retain import compatibility only; new implementations go in the family modules. Stable reduction IDs remain valid.

## Admission and completion

Every primitive needs a positive source-count fixture. Every genuinely count-changing implementation needs a separate strict example with more target witnesses, and an exact comparison on the same source instance. Raw-coloring comparisons explicitly name the normalized target instead of calling it the same raw relation.

A family expansion needs exact parameter maps, native solver/oracle agreement, malformed-input and boundary tests, count fibers, and a technique-transfer entry. Sparse composed routes can close a selected family set; the contiguous ranked prefix is reported separately.

The broader census includes aliases, optimization formulations, promise restrictions, and unresolved classification questions. A justified alias or out-of-scope classification requires recorded evidence; keyword grouping does not satisfy that obligation.

The [Boolean wave](BOOLEAN_FAMILY.md), [linear/quadratic/CSP wave](CONSTRAINT_FAMILY.md), and [list/precoloring and graph-map wave](GRAPH_MAPS.md) are implemented. The general direction-tagged map relations and undirected-only restrictions have separate evidence obligations. The [set/matching wave](SET_MATCHING.md) and exact-cover kernel migration are also implemented. The [graph-deletion wave](GRAPH_DELETION.md) is implemented with raw bounded-subset counts and graph-only functional row elimination. The [clique-partition](CLIQUE_PARTITIONS.md) and [long-walk](LONG_WALKS.md) wave adds ranks 49, 51 and 52. Ranks 48 and 50 remain separate gates, so selected-family size and ranked prefix differ. Next: edge clique cover, bicliques and further primary-source alias audits. Solver quality and literature-optimality audits remain separate from executable coverage.
