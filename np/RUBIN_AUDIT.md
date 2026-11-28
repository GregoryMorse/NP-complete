# Rubin 1974: source audit and implemented adaptations

Verified source: Frank Rubin, *A Search Procedure for Hamilton Paths and Circuits*, JACM 21(4), 576-580, [DOI](https://doi.org/10.1145/321850.321854). The publisher fetch still returns 403, but the exact **five-page local copy** was found and read at [the verified path](<C:/Users/Gregory/Downloads/321850.321854.pdf>). SHA-256: `6fb31a6cb933a44be0869f516873c4a13d8dacb8751134055f452e8ccffc4434`. PDF pages 1-5 correspond to printed pp576-580. Relevant complete pages and diagrams were inspected; private extraction/renders remain ignored caches.

The earlier access-gap note is resolved. The Boolean guarded ports and K=4 orientation selector were locally derived, not copied from this paper. This audit now adds a published gadget and additional search rules from it. It does not claim a new discovery of Rubin's methods or reproduce the paper's figures.

## What the paper's diagrams do

Section 3, p576, connects Hamiltonian path search to cycle search by adding a vertex adjacent to every original vertex. Sections 5-6, pp577-579, give deductions on partial paths and required/deleted/undecided edges. Section 7, pp579-580, Figures 2-3, replaces components across small articulation sets with canonical skeletons, solves components and then composes solutions. The component-replacement drawings are the gadgets the user highlighted; they are not SAT clause gadgets.

The paper explicitly retains component solving and solution composition. For our #P-aware implementation, the skeleton alone is insufficient: each boundary traversal can have zero, one or many internal completions. A counting implementation must retain these multiplicities and compatible connectivity states.

## RB01: published universal-vertex gadget, with explicit count conventions

`HamiltonianPath` witnesses are vertex permutations, ordered for directed graphs and modulo reversal for undirected graphs. The empty graph has one empty spanning path; a singleton has one path. The target cycle conventions remain DHC n>=2 and UHC n>=3, with root 0 and reversal quotiented only for UHC.

Relabel source vertex u to u+1 and introduce universal vertex 0. A directed source gets arcs both from and to 0; an undirected source gets one edge to 0 per source vertex. The encoder prefixes 0 to the shifted path, and the decoder removes it. A canonical undirected path starts with the smaller endpoint, exactly matching the target cycle's second<last rule. Hence these maps are inverses; the counting proof and tiny-instance exceptions are our explicit audit of the published gadget.

| Source | Applicability | Target vertices | Target arcs/edges |
|---|---|---|---|
| Directed HP | v>=1 | v+1 | a+2v |
| Directed HP | v=0 | 2 | 2 |
| Undirected HP | v>=2 | v+1 | e+v |
| Undirected HP | v=0 or 1 | 3 | 3 |

The constants encode the one empty/singleton path without producing an invalid one-/two-vertex undirected cycle. All identifier-bit fields are in [the parameter ledger](REDUCTION_FORMULAS.md). Code is [rubin.py](rubin.py), IDs `RB01-dhp` and `RB01-uhp`. Ranks 21/22 gain native path enumeration and outgoing reductions; this does not advance the sequential square past K=4.

## Search-rule correspondence

| Paper locator | Meaning in this package | Actual implementation status |
|---|---|---|
| R1, p577 | One possible directed predecessor/successor forces its arc. | Native directed degree propagation already implements this effect. |
| R2 and D1, p577 | Degree-two requirements force edges; a fulfilled degree deletes competitors. | Native UHC edge solver already implements this effect. |
| D2, p577 | A selected incoming/outgoing arc excludes competing choices. | Native directed solver. |
| D3 and F6, p577 | Reject proper selected cycles; retain the final spanning closure. | Native path-component/subtour checks. |
| F1-F5, p577 | Infeasible degree domains or too many selected incidences fail. | Matching degree checks in the pure directed/undirected solvers; not a literal implementation of every mixed-arc rule. |
| F7/F8, pp578-579 | Every unvisited vertex must remain reachable from the partial path's tail and able to reach its root. | Added to reference `dfs_cycles`, using residual forward/reverse reachability. Internal visited vertices cannot be reused. |
| F9, p579 | A spanning cycle on >=3 vertices cannot have an articulation point in its underlying graph. | Added initial connectivity/articulation pruning to reference DFS, with iterative Tarjan implementation. |
| A1/A2, p577 | Orient mixed required/undecided arcs. | Not implemented as a mixed-graph engine; our graph type separates directed and undirected instances. |
| Section 7 / Figures 2-3 | Component replacement and reconstruction. | Exact single-spanning-path boundary messages implemented; general multi-path interface compilation remains pending. |

Rubin treats opposite arcs as an undirected pair. Our DHC relation explicitly allows a directed two-cycle, so failure rules are not imported blindly across conventions; the articulation prerequisite is applied only for >=3 vertices. The new DFS rules preserve complete witness sets on all 4,166 digraphs through v=4 and all 1,100 undirected graphs through v=5. The existing faster degree/subtour enumerators remain separate, with DFS serving as another independent check.

## Counting example for the component gadgets

Take terminals 0,3 and internal vertices 1,2, with edges `{0,1},{0,2},{1,2},{1,3},{2,3}`. There are **two** spanning paths from 0 to 3, corresponding to the two orders of the internal vertices. Close the exterior with a separate path 0-4-3. The original graph has two undirected Hamiltonian cycles, while replacing the interior by one skeleton vertex gives one.

`spanning_path_messages(component,(0,3))` records two completions in each boundary direction. Weighting the selected skeleton traversal by two recovers the original count. Joining two such components gives four cycles. These values are independently permutation-counted in [test_rubin.py](tests/test_rubin.py).

This function covers a **single spanning path through the component**. Larger separators can require several disjoint paths, subsets of used ports, directions, pairings, and exclusion of premature global cycles. A pair-count table is not claimed to implement that entire interface. This is the connection to SAT component caching and variable elimination: retain the exact boundary relation and completion-count function, not just a yes/no replacement.

All 5,266 small source graphs also test the native path solver against permutation enumeration and count the RB01 target independently. Tiny/no-solution/reversal cases and both inverse maps are included. This is finite evidence accompanying the construction argument, not a formalization or an efficiency optimality certificate.
