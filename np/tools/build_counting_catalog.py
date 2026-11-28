"""Build a finite counting-task inventory with explicit witnesses and evidence.

Rows marked membership-only are natural finite witness counts, not assertions
that the corresponding counting task has been separately published as #P-hard.
"""

import csv
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = {
    "V79P": "https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/Valiant_permanent.pdf",
    "V79E": "https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf",
    "CH96": "https://doi.org/10.1006/inco.1996.0016",
    "DR13": "https://arxiv.org/abs/1003.3879",
    "DG00": "https://pages.cs.wisc.edu/~jyc/880/Dyer-Greenhill.pdf",
    "PB83": "https://doi.org/10.1137/0212053",
    "BW91": "https://doi.org/10.1145/103418.103441",
    "JVW90": "https://doi.org/10.1017/S0305004100068936",
    "POWER09": "https://doi.org/10.1016/j.tcs.2008.09.034",
    "EO08": "https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_15/PDF/v15i1r77.pdf",
    "H21": "LOCAL_SOURCES.md",
    "DGH26": "https://hardness.mit.edu/drafts/2026-02-16.pdf",
    "CSES": "https://cses.fi/problemset/task/1628/",
    "MC26": "https://mccompetition.org/2026/mc_description",
    "LOCAL": "DESIGN.md",
}

# family | task | counted witnesses | evidence kind | source
# C = source-backed #P-complete family; exact reduction/variant still to audit.
# M = polynomial verifier gives #P membership; no hardness claim here.
# F = explicitly tractable count/control.
# A = adjacent weighted/signed/projected task; not automatically ordinary #P.
DATA = """
Boolean|CNF-SAT|Full declared Boolean assignments|C|V79E
Boolean|Width-at-most-3 SAT|Full declared Boolean assignments|C|H21
Boolean|Circuit SAT|Input assignments, not gate evaluations counted separately|C|H21
Boolean|2-SAT|Full assignments satisfying binary clauses|C|DGH26
Boolean|Horn SAT|Full assignments satisfying Horn clauses|C|CH96
Boolean|Dual-Horn SAT|Full assignments satisfying dual-Horn clauses|C|CH96
Boolean|Monotone 2-CNF SAT|Full assignments of positive binary clauses|C|CH96
Boolean|Monotone negative 2-CNF SAT|Full assignments of negative binary clauses|C|CH96
Boolean|DNF satisfaction|Assignments satisfying at least one term, not term-assignment pairs|C|CH96
Boolean|1-in-3 SAT|Full assignments satisfying exact-one signed triples|C|CH96
Boolean|Positive 1-in-3 SAT|Full assignments satisfying exact-one positive triples|C|CH96
Boolean|NAE-3-SAT|Labeled full assignments; complement pairs retained|C|CH96
Boolean|Positive NAE-3-SAT|Full two-colorings of indexed hypergraph vertices|C|CH96
Boolean|Boolean CSP with fixed non-affine language|Assignments; exact language and constants must be fixed|C|CH96
Boolean|Finite-domain CSP with fixed language|Assignments to all declared variables|M|DR13
Boolean|Boolean affine CSP|Assignments satisfying an affine system|F|CH96
Boolean|XOR-SAT|Assignments satisfying GF(2) linear equations|F|H21
Boolean|Bounded-occurrence CNF models|Full assignments; occurrence bound specified per subnode|M|DGH26
Boolean|Planar 3-SAT models|Full assignments; exact planar incidence convention|M|DGH26
Boolean|CNF models of exact Hamming weight k|Full assignments with exactly k true variables|M|H21
Boolean|CNF models of weight at most k|Full assignments with bounded true-variable count|M|H21
Boolean|SAT with fixed input assumptions|Full assignments extending the assumptions|M|H21
Boolean|CNF+XOR models|Full assignments satisfying clauses and XOR equations|M|H21
Boolean|Models above a MaxSAT threshold|Assignments satisfying at least k clauses|M|LOCAL
Boolean|Models below a weighted soft-clause budget|Full assignments meeting hard clauses and cost bound|M|LOCAL
Boolean|SAT models on bounded treewidth input|Full assignments; decomposition and encoding explicit|M|H21
Graph|Independent sets|All vertex subsets inducing no edge, including empty|C|DG00
Graph|Bipartite independent sets (exact #BIS)|Independent subsets in an input bipartite graph|C|PB83
Graph|Exactly-k independent sets|Independent vertex subsets of size k, k in input|M|LOCAL
Graph|Maximal independent sets|Inclusion-maximal independent vertex subsets|M|LOCAL
Graph|Cliques|All clique vertex subsets; size-zero convention explicit|M|LOCAL
Graph|Exactly-k cliques|Clique vertex subsets of size k, k in input|M|LOCAL
Graph|Maximal cliques|Inclusion-maximal clique vertex subsets|M|LOCAL
Graph|Vertex covers|All covering vertex subsets|C|PB83
Graph|Bipartite vertex covers|All covering vertex subsets of bipartite graph|C|PB83
Graph|Vertex covers of size at most k|All qualifying vertex subsets|M|LOCAL
Graph|Minimal vertex covers|Inclusion-minimal covering vertex subsets|M|LOCAL
Graph|Dominating sets|All dominating vertex subsets|M|LOCAL
Graph|Dominating sets of size at most k|Qualifying closed-neighborhood dominating subsets|M|LOCAL
Graph|Minimal dominating sets|Inclusion-minimal dominating subsets|M|LOCAL
Graph|Independent dominating sets|Vertex subsets satisfying both properties|M|LOCAL
Graph|Total dominating sets|Vertex subsets dominating every vertex by a neighbor|M|LOCAL
Graph|Proper labeled 3-colorings|Maps into three fixed color labels|C|DG00
Graph|Proper labeled q-colorings, fixed q at least 3|Maps into fixed q labels|C|DG00
Graph|Proper labeled 2-colorings|Maps into two labels; zero or 2 to component count|F|DG00
Graph|List colorings|Maps respecting explicit lists and edge inequalities|M|LOCAL
Graph|Precoloring extensions|Full colorings extending fixed colors|M|LOCAL
Graph|Graph homomorphisms to fixed H|All adjacency-preserving vertex maps|M|DG00
Graph|Graph homomorphisms, G and H in input|All adjacency-preserving vertex maps|M|DG00
Graph|Graph embeddings|Injective adjacency-preserving maps, not images modulo automorphisms|M|LOCAL
Graph|Induced graph embeddings|Injective maps preserving edges and nonedges|M|LOCAL
Graph|Perfect bipartite matchings / 0-1 permanent|Matching edge sets, equivalently accepting permutations|C|V79P
Graph|Perfect matchings in general graphs|Perfect matching edge sets|C|V79E
Graph|All matchings|Matching edge subsets of arbitrary cardinality|C|V79E
Graph|Bipartite all matchings|Matching edge subsets in bipartite graph|C|V79E
Graph|Exactly-k matchings|Matching edge subsets of size k, k in input|M|LOCAL
Graph|Maximal bipartite matchings|Inclusion-maximal matching edge sets|C|DGH26
Graph|Cycle covers|Directed permutation edge sets visiting every vertex once|M|V79P
Graph|Directed Hamiltonian cycles|Directed cyclic orders modulo rotation|C|V79E
Graph|Undirected Hamiltonian cycles|Spanning cycle edge sets, modulo reversal|C|H21
Graph|Directed Hamiltonian paths|Ordered spanning vertex permutations|M|LOCAL
Graph|Endpoint-constrained directed Hamiltonian paths|Spanning paths from specified s to t|M|LOCAL
Graph|Undirected Hamiltonian paths|Spanning paths in canonical orientation|M|LOCAL
Graph|Simple s-t paths|Ordered simple paths with fixed endpoints|C|V79E
Graph|Simple cycles|Canonical simple cycle edge sets; lengths at least 3 undirected|M|LOCAL
Graph|Acyclic orientations|Edge orientations inducing no directed cycle|M|JVW90
Graph|Eulerian orientations|Edge orientations with balanced indegree/outdegree at every vertex|C|EO08
Graph|Planar Eulerian orientations|Eulerian orientations in planar input graphs|C|EO08
Graph|Alpha-orientations|Edge orientations with specified outdegree vector|M|EO08
Graph|Undirected Euler tours|Canonical edge-ID tours; start and reversal conventions explicit|M|LOCAL
Graph|Directed Euler tours|Canonical tours with a fixed root/start convention|F|LOCAL
Graph|All spanning trees|Spanning tree edge sets|F|LOCAL
Graph|Spanning forests|Acyclic spanning edge subsets|M|JVW90
Graph|Spanning connected subgraphs|Edge subsets retaining connectivity|C|PB83
Graph|s-t connected subgraphs|Edge subsets preserving s-t reachability|C|V79E
Graph|All-terminal reliability numerator at probability one half|Successful edge subsets, not rational probability|C|PB83
Graph|Two-terminal reliability numerator at probability one half|Edge subsets connecting designated terminals|C|V79E
Graph|Minimum-cardinality s-t cuts|Cut edge sets verified against polynomial min-cut value|C|PB83
Graph|Cuts above a size threshold|Canonical unordered bipartitions meeting cut bound|M|LOCAL
Graph|Balanced cuts below a size threshold|Canonical equal-size bipartitions meeting cut bound|M|LOCAL
Graph|Directed feedback vertex deletions of size at most k|Deletion subsets leaving a DAG|M|LOCAL
Graph|Feedback vertex deletions of size at most k|Deletion subsets leaving an undirected forest|M|LOCAL
Graph|Directed feedback arc deletions of size at most k|Deletion arc subsets leaving a DAG|M|LOCAL
Graph|Odd-cycle transversals of size at most k|Deletion vertex subsets leaving a bipartite graph|M|LOCAL
Graph|Steiner trees below a budget|Tree edge sets spanning terminals, no redundant connected supersets|M|LOCAL
Graph|TSP tours below a budget|Canonical tours satisfying total cost bound|M|LOCAL
Graph|Edge colorings|Maps from edges into fixed labeled colors|M|LOCAL
Sets|Exact covers|Indexed subfamilies covering each element exactly once|M|H21
Sets|Exact covers by triples|Indexed triple subfamilies exactly covering universe|M|DGH26
Sets|Set covers of size at most k|Indexed covering subfamilies meeting size bound|M|LOCAL
Sets|Hitting sets of size at most k|Universe subsets meeting every constraint set|M|LOCAL
Sets|Set packings of size exactly k|Indexed disjoint subfamilies|M|LOCAL
Sets|3-dimensional perfect matchings|Triple subsets covering all three parts exactly|M|LOCAL
Sets|3-dimensional matchings of size k|Triple subsets with no repeated coordinate|M|LOCAL
Sets|Hypergraph proper two-colorings|Full labeled vertex colorings with nonmonochromatic edges|M|CH96
Sets|Set partitions with bounded block sizes|Canonical unordered partitions, not labeled bins|M|LOCAL
Sets|Exact intersections / exact hitting sets|Universe subsets meeting each listed set exactly once|M|LOCAL
Numeric|Subset-sum solutions|Subsets of indexed integers with sum exactly T|M|CSES
Numeric|Knapsack-feasible subsets|Indexed subsets with total weight at most W|M|LOCAL
Numeric|Weight-and-profit knapsack witnesses|Indexed subsets meeting both capacity and profit bound|M|LOCAL
Numeric|Equal partitions|Unordered complementary item subsets of equal sum|M|LOCAL
Numeric|3-partitions|Canonical partitions into triples of equal sum|M|LOCAL
Numeric|Binary ILP solutions|Boolean vectors satisfying explicit inequalities|M|LOCAL
Numeric|Pseudo-Boolean solutions|Boolean vectors satisfying exact integer constraints|M|H21
Numeric|QUBO threshold solutions|Boolean vectors meeting a quadratic cost threshold|M|LOCAL
Numeric|Nonnegative integer contingency tables|Tables with prescribed margins; entries bounded by margins|M|LOCAL
Numeric|0-1 matrices with prescribed margins|Binary matrices with given row and column sums|M|LOCAL
Numeric|Linear-code words of weight k|Distinct codeword vectors, not generator preimages|M|LOCAL
Numeric|Syndrome errors of weight at most k|Binary vectors e with He=s and bounded weight|M|LOCAL
Order|Linear extensions|Topological permutations of a poset|C|BW91
Order|Antichains|Pairwise-incomparable subsets of a poset|C|PB83
Order|Order ideals|Downward-closed subsets of a poset|M|PB83
Order|Topological orders of a DAG|Full vertex permutations respecting arcs|C|BW91
Order|Precedence-feasible schedules of bounded makespan|Integral bounded start vectors with canonical machine semantics|M|LOCAL
Order|Machine assignments below a makespan bound|Assignments to labeled machines, canonical no-idle schedule rule|M|LOCAL
Order|Job orders below a tardiness bound|Permutations of indexed jobs|M|LOCAL
Strings|Accepted words of length L in a DFA|Words, L unary or explicitly bounded|F|LOCAL
Strings|Accepted words of length L in an NFA|Distinct words, not nondeterministic accepting runs|M|LOCAL
Strings|Length-L paths in an explicit automaton|State/transition sequences; integer matrix-power DP|F|LOCAL
Strings|Common subsequences of fixed length|Distinct strings embedded in all input strings|M|LOCAL
Strings|Common superstrings of bounded length|Distinct strings over an explicit alphabet|M|LOCAL
Strings|Closest strings|Strings within a Hamming radius of every input string|M|LOCAL
Puzzles|Generalized Sudoku completions|Full symbol grids, variable block size|M|H21
Puzzles|Latin-square completions|Completed labeled grids|M|H21
Puzzles|Nonogram completions|Binary grids satisfying row and column clues|M|LOCAL
Puzzles|Minesweeper consistent placements|Mine subsets satisfying all input clues|M|H21
Puzzles|Finite-board domino tilings|Tile-placement sets, not placement order|M|LOCAL
Puzzles|Planar domino tilings|Perfect matchings of the planar cell-adjacency graph|F|LOCAL
Puzzles|Bounded-region polyomino tilings|Canonical tile placements in explicitly represented area|M|DGH26
Puzzles|Slitherlink solutions|Cycle edge sets satisfying clues|M|DGH26
Puzzles|Light Up solutions|Bulb-placement subsets satisfying illumination clues|M|DGH26
Puzzles|Bounded-length classical plans|Action sequences of exactly T with explicit termination padding|M|LOCAL
Voting|Raw Banzhaf swings|Coalitions in which a given voter is pivotal|C|POWER09
Voting|Raw Shapley-Shubik pivotal permutations|Permutations in which the designated voter is pivotal|C|POWER09
Voting|Winning coalitions|Subsets meeting the weighted voting quota|M|LOCAL
Voting|Successful plurality voter-deletion subsets|Indexed voter subsets of size at most k whose deletion makes p a winner, fixed tie rule|M|LOCAL
Adjacent|Projected model counting|Distinct projected assignments with existential completion|A|MC26
Adjacent|Rational weighted model counting|Weighted sum of full assignments, not necessarily an integer|A|MC26
Adjacent|Complex-weighted Holant or CSP|Signature partition sums may be signed or complex|A|DR13
Adjacent|Signed integer permanent|Signed weighted permutation sum, not ordinary #P automatically|A|V79P
Adjacent|Tutte polynomial at arbitrary algebraic points|May be signed or complex; classify evaluation point|A|JVW90
Adjacent|Normalized voting power index|Rational normalization of raw counts|A|POWER09
Adjacent|Counts of optimal witnesses|Optimality usually lacks a polynomial verifier unless optimum is supplied/certified|A|LOCAL
Adjacent|Probability of a database query|Rational weighted world count; query/data complexity and encoding explicit|A|LOCAL
"""


def main() -> None:
    rows = []
    labels = {"C": "published_hard_family_variant_reduction_audit_pending",
              "M": "ordinary_#P_membership_by_explicit_polynomial_verifier_no_hardness_claim",
              "F": "tractable_control",
              "A": "adjacent_not_automatically_ordinary_#P"}
    for i, line in enumerate(DATA.strip().splitlines(), 1):
        family, name, witnesses, kind, source = line.split("|")
        rows.append(dict(id=f"count:{i:03}", family=family, name=name, witnesses=witnesses,
                         classification=labels[kind], evidence_kind=kind, source=source,
                         source_url=SOURCES[source], reduction_type="not_yet_audited"))
    with (ROOT / "counting_catalog.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    counts = Counter(row["evidence_kind"] for row in rows)
    summary = {"records": len(rows), "kinds": dict(counts), "sources": SOURCES,
               "note": "Membership-only rows are useful explicit associated counts, not claims of separately published hardness theorems."}
    (ROOT / "counting_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    text = ["# Counting problem inventory", "", f"**{len(rows)} explicit counting/adjacent task records.** See [CENSUS.md](CENSUS.md) for scope and [COUNTING.md](COUNTING.md) for classification and reduction rules.", "",
            "C: published hard family (precise variant/reduction audit pending). M: ordinary #P membership from the stated finite polynomial verifier, no hardness claim. F: tractable control. A: adjacent task that must not be silently labeled ordinary #P.", "",
            "[CSV](counting_catalog.csv) · [summary](counting_summary.json)", ""]
    for family in dict.fromkeys(row["family"] for row in rows):
        text += ["## " + family, "", "| ID | Task | Counted witnesses | Evidence |", "|---|---|---|---|"]
        for row in rows:
            if row["family"] == family:
                text.append(f"| `{row['id']}` | {row['name']} | {row['witnesses']} | [{row['evidence_kind']}: {row['source']}]({row['source_url']}) |")
        text.append("")
    (ROOT / "COUNTING_INVENTORY.md").write_text("\n".join(text) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
