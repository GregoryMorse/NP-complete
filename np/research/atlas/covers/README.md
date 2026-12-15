# Which edges must a permutation cover keep?

[Explore a six-vertex example](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-H02&example=fixture&gadget=cover) · [See the 25 comparisons](https://gregorymorse.github.io/NP-complete/atlas/#map=covers) · [Replay evidence](../../../results/atlas-covers-lean.json)

For a fixed set of vertex labels, a permutation cover selects one outgoing
and one incoming arc per vertex. It can consist of several disjoint cycles.
The atlas keeps every physical edge used in at least one such cover.
This is the **unique least edge set preserving every cover**. The result
still holds if a competitor is allowed to introduce extra covers.

Consider the arcs 0 ↔ 1, 2 ↔ 3 and 1 → 2. The two disjoint two-cycles
form a cover. Using the bridge 1 → 2 would leave vertex 0 without an
incoming arc, so the bridge can be removed. The other four arcs are
necessary for that cover. There is no Hamiltonian tour in this graph.
A comparison preserving only Hamiltonian solutions could remove all arcs.

## From matching search to a minimum

The Lean implementation uses a square Boolean matrix. Rows are tails and
columns are heads. It computes the union of perfect matchings without
enumerating permutations.

1. [CoverSearch](CoverSearch.lean) starts with a permutation of the columns.
   One row may violate its constraint. The search stores a reassignment
   for each reachable position of that hole. To move it from row i to a
   fresh row j, give i the original column of j and put the freed column
   at j. Every other row remains legal. Each advance adds one row, so
   the search is closed after at most n advances.
2. [CoverMatching](CoverMatching.lean) begins with no constrained rows
   and enables them one at a time. If an assignment exists after enabling
   a row, some visited row can take the freed column. Otherwise the visited
   rows must map inside their original column set and the freed column
   must be filled from outside. This injects too many rows into that set.
   The search returns a matching exactly when one exists.
3. [CoverSupport](CoverSupport.lean) fixes any perfect matching M. In the
   contracted graph, i can step to j when i can take column M(j). An arc
   i → M(a) is usable exactly when allowed and a can reach i. The arc
   already gives the step i → a. Thus its contracted endpoints must be
   in the same strongly connected component. Moving the hole along the
   return path constructs a matching containing the arc. The other
   direction follows from the same closed-set counting argument.
4. [CoverLayout](CoverLayout.lean) projects this result back to physical
   edges, dropping the dummy and counting each undirected edge once.
   The output is a subgraph, respects symmetry and preserves all covers.
   Every competing graph that preserves all covers must contain every
   output edge. Its ordered edge list therefore contains the computed
   list as a subsequence. Equal length forces equal lists.
5. [CoverTable](CoverTable.lean) materializes each matching search once.
   It proves the feasibility flag, every supporting arc and the actual
   projected edge list correct, including the no-matching branch.

The [Python pass](../terminal.py) works with the transpose matching
representation and two iterative traversals for strongly connected
components. Lean proves the characterization independently of the chosen
matching. Its executable calculation uses repeated alternating searches.
The implementation choices differ, including where the dummy is placed.
The replay compares their projected labels exactly.

## Seven target relations

[CoverTours](CoverTours.lean) turns the successor map of a tour into a
bijection of the vertex labels. The following cases use the existing
typed graph problems and preserve the original word in both directions.

| Target | Matching layout and conventions |
|---|---|
| Directed Hamiltonian cycle | Use original arcs. Respect rooting and the two-vertex minimum. |
| Undirected Hamiltonian cycle | Expand both orientations. Preserve the canonical direction and three-vertex minimum. |
| Directed Hamiltonian path | Close through one auxiliary vertex. The empty path remains a witness. |
| Undirected Hamiltonian path | Close in both directions and retain the original reversal convention. |
| Specified directed path | Allow the auxiliary vertex to point only to the start, and only the end to point back to it. |
| Longest path | Use the free path layout when the threshold is at least the vertex count. The word must be nonempty. |
| Longest cycle | Use the undirected cycle layout under the same threshold condition. The word must contain at least three vertices. |

[CoverWalks](CoverWalks.lean) derives spanning length from the threshold
and the variable-length predicates. A threshold above the order gives
no witnesses. Below the order the Lean wrapper returns the original
instance, while the atlas pass rejects that call. Only the spanning
branch is admitted. No edge-minimum claim applies to shorter walks.

The `append` theorem family allows any exact prefix of the appropriate
type. The `counts` theorem compares arbitrary complete, duplicate-free
enumerations. The prefix stays fixed in every size comparison. Counting
permutation covers is separate from counting accepted paths and cycles.

## What was checked

Run these commands from the repository root with the audited Lean library.

```sh
python -B -m np.research.atlas.covers.verify
python -B -m unittest np.tests.test_permutation_covers
```

[verify.py](verify.py) reconstructs the inputs of all 25 final stages on
three profiles each. It also checks all labelled loop-free directed graphs
through four vertices and undirected graphs through five, every ordered
endpoint choice through three vertices, and spanning and infeasible
longest-walk thresholds. Repeated inputs are shared across clients.

* 11,142 distinct matching tables were compared with an independent subset
  recursion, including 4,560 tables without a perfect matching. The recursion
  counted 52,386 matchings and recovered 68,671 supported oriented arcs.
* 15,553 distinct typed instances gave 10,356 strict edge reductions.
  The replay compared acceptance word by word on 1,802,569 candidates,
  including 22,758 accepted words. It found 2,921 instances with a cover
  but no accepted spanning word.
* The checked build inspected 53 declarations. The largest fixture had
  16 physical vertices. These concrete comparisons complement the universal
  Lean theorems. Formal refinement of the Python control flow and optimality
  over arbitrary reductions remain open.
