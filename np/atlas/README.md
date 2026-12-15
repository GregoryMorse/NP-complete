# Reduction Atlas

Open [`docs/atlas/index.html`](../../docs/atlas/index.html) in a recent browser. From GitHub, download the raw file first. The gallery runs offline without a server or a Python installation. Converting your own inputs loads a browser Python runtime on demand.

[![3SAT to 3-coloring with a selected assignment and its six palette choices](../../docs/atlas/preview.png)](../../docs/atlas/index.html)

## Explore one gadget at a time

Open [**Gadgets**](https://gregorymorse.github.io/NP-complete/atlas/#gallery)
to search 42 featured examples or choose a source to filter its illustrated
targets. Each preview opens the example and witness it shows. The gallery
indexes 2,073 of 2,500 ordered pairs with at least one illustrated step.
Some routes have several steps. The diagram names the step it explains.
The **Gadget studies** section of **Example** opens a small input for a
specific part. Its label indicates any change in counting guarantee.
Use the tabs above the two instances to study the current input instead.
The diagram arrows move among occurrences. The witness arrows change the
assignment. Select **Enlarge** to zoom or fit a drawing. The left and right
arrow keys move between occurrences, or between witnesses if there is only
one occurrence. **Save SVG** exports the drawing. **Copy link** includes
the selected part and occurrence for a built-in example. In **Cycle cover** and **Set requirements**, select a physical edge or row directly in the diagram. With the diagram focused, use the arrow keys, Home and End to change parts. The same controls work in the enlarged view.

Try these views with the witness arrows.

- [Color pairs](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-GM02&example=proof&gadget=domains) compares two edges. Select the second edge to see the shared color that makes it necessary.
- [Common divisor](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-K25-partition-sum&example=proof&gadget=scaling) divides the three remaining items and their bound by six. Both indexed choices survive while the payload drops from 17 bits to eight.
- [Triple positions](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-B05-positive-nae-3sat&example=proof&gadget=records) lets you follow either input row to the same signed triple. Compare [exactly-one](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-B05-positive-1-in-3sat&example=proof&gadget=records), where two occurrences of the same variable must keep their separate slots.
- [Conflict pairs](https://gregorymorse.github.io/NP-complete/atlas/#route=C10-perfect-3-dimensional-matching-independent-set&example=proof&gadget=overlap&part=1) highlights two overlapping triples. Select another pair beneath the graph to try a different combination.

- [Set requirements](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-SM03&example=fixture&gadget=requirements&part=2) shows why two identical element tests can share a row. Select a requirement on either side to see the link. Witness arrows switch between the two exact covers. All four choice bits remain.
- [Clause clique](https://gregorymorse.github.io/NP-complete/atlas/#route=S01&example=ternary&gadget=clause-clique) pairs the seven satisfying rows of a three-literal clause with the seven vertices of a clique. Changing the witness highlights a different row and vertex. **Tuple conflicts** shows the edges to the incompatible variable values.
- [Tour through a port](https://gregorymorse.github.io/NP-complete/atlas/#route=H06-3sat&example=binary&gadget=triple) shows the directed wiring above the actual undirected vertices. The highlighted edges come from the selected tour. Advance a step to inspect the next block.
- [Exactly-one OR](https://gregorymorse.github.io/NP-complete/atlas/#route=B02-3sat&example=binary&gadget=triple-or) shows the signed input literals, output bit and three constraints that fix the helper bits. The separate **OR in CNF** view recognizes one ternary clause and both reverse implications, even when they are far apart in the output.
- [Perfect 3D matching → exact cover](https://gregorymorse.github.io/NP-complete/atlas/#route=SM05&example=fixture&gadget=matching) follows a triple into its column in the incidence matrix. The **Triples** and **Sets** tabs preserve the complete indexed lists.
- [Hamiltonian cycle → 3SAT](https://gregorymorse.github.io/NP-complete/atlas/#route=H01-uhc-3sat&example=fixture&gadget=positions) highlights the variable for each visit. The cycle encoder numbers by vertex first. The path encoders number by position first.
- [QUBO → binary ILP](https://gregorymorse.github.io/NP-complete/atlas/#route=C05&example=fixture&gadget=product) pairs a product truth table with the three inequalities in the generated matrix. Switch to **Weighted inequality** to see each coefficient and the slack.

Diagrams are bounded to keep the browser responsive. For example, OR
recognition scans at most 1,600 clauses per eligible CNF. Cycle deletion
samples up to 40 cycles of length at most six. A highlighted pattern
explains a local constraint and does not establish a size bound.
The [SVG icon](../../docs/atlas/icon.svg) is embedded in the offline
page and header. The hosted page also supplies a 180-pixel touch icon.

The [textbook excerpts at BME](https://cs.bme.hu/thalg/np2.pdf) inspired
the separate views of variable pairs, clause triangles, tour diamonds,
literal detours, color gadgets and digit columns. The atlas draws its own
constructions using the exported trace. For instance, the Subset Sum view
uses the compiler's base and binary slack weights. Diagrams for a small
part can omit shared links or abbreviate paths. The target export always
contains the full instance.

Try [the clause triangle](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-choice-decision-3sat-vertex-cover&example=ternary&w=6&gadget=clause)
for `x₁ ∨ ¬x₂ ∨ x₃`. A cover of budget five must take one endpoint of
each variable edge and two corners of the triangle. With all inputs true
the uncovered corner may stand for x₁ or x₃. Change **Extension** to see
both. Across all seven satisfying assignments the graph has twelve covers.
Click **Compare exact edges** to add the three dashed edges. They let a
corner stay uncovered only if every earlier literal is false. The graph
still has nine vertices, and now has seven covers. **Two linked clauses**
shows how blocks reuse the same variables.

For surviving widths d after normalization, the two [choice constructions](../research/subset_choices/routes.py)
use `2n + ∑d` vertices. The decision graph has `n + ∑d(d+1)/2` edges
and the exact graph has `n + ∑d²`. A surviving empty clause instead
selects the contradiction shortcut. Independent Set uses the same conflict
graph. The exact Clique and Set Packing diagrams show conflicts before
the complement and incidence adapters. The [scope](../optimality_atlas.json)
fixes the types of blocks that may be used.

## Comparisons to try

- **Circuit SAT → 3SAT** opens on a two-input OR with one output clause. Try the mixed circuit to trace all four gate shapes and their signal values. Use **Wire table** to inspect topological node IDs. The implication family uses AND, OR and explicit NOT gates, with each direction shown in the example name. The **Define every gate** option retains the older four-clause OR encoding. The asserted OR has a [Lean minimum](../research/atlas/Scopes.lean) for the retained inputs, even with arbitrary helpers.
- **3SAT → Max Cut** opens on a private square. Step through its copies, then select **Levels** or **Graph** for the full graph. The dashed contact scores one unit if its endpoints differ. The other four edges force the required polarity.

- **3SAT → 3-Coloring** opens on `(x₁ ∨ ¬x₂)`. Hover over x₂ to find both literal vertices. Step through its three satisfying assignments and the six permutations of the palette. The same 10-vertex, 18-edge graph has 18 labeled solutions and 3 solutions with normalized colors.
- **SAT → 3SAT** opens on a four-literal clause with 15 satisfying assignments. The exact construction has 15 target assignments. Select **Decision only** to see a smaller encoding with 24. Click **Extension** on a witness with two possible helper values. The construction panel lists all multiplicities.
- **3SAT → Feedback Vertex Set** has a useful boundary example with one free Boolean variable. The two source assignments yield three deletion witnesses under the decision construction. Try its exact counterpart on the same input.
- **3SAT → Directed Hamiltonian Cycle** opens on a four-vertex graph. The three possible starts after vertex 0 represent 00, 10 and 11. Change witnesses to see the selected start and arcs. Choose **Compact terminals** or **Pinned gates · H03** to compare uniform exact encodings on the same formula.
- **3SAT → Directed Hamiltonian Path** offers nine examples, from a single unit clause to all eight signed ternary clauses. The construction menu includes a general terminal encoding and the original split-root route.
- **SAT → Undirected Hamiltonian Cycle** starts with a 12-vertex graph for the two-literal example. Select **Direct · H06** for the original tour overview. The eight rows show how a 225-vertex tour encodes two inputs and six auxiliaries. Switch to **Graph** for the vertices and edges. Try the two reference constructions on the same input. Each construction remembers its own example and witness when you return.

The graph controls include a stable level layout for small graphs, a row-by-row gadget layout for Hamiltonian ports and the previous tour ordering. More than 44 circuit nodes or fan-in above eight switches to the wire table. Large diagrams use zoom and bounded previews.

Select a source, a target and a counting guarantee. Reverse direction with the swap button. A construction is offered once under its strongest guarantee. Distinct implementations with the same guarantee appear in a construction menu. The step buttons open intermediate instances, the registered size formulas and, where available, local wiring. Some routes use several direct reductions. A scoped optimality result for a component makes no claim about the full route.

**Copy link** saves the construction, example, witness, extension or palette choice and selected step in the URL fragment. A local link includes a machine-specific file path. Share the fragment with another copy of the same version, or use the full link when hosted.

## Why the tour sizes differ

Here 3SAT means width **at most** three. The two-literal example is `x₁ ∨ ¬x₂`. The three-literal example uses three distinct variables. Each number below is **vertices / arcs** for the exact directed target.

| Source and target | Small components | Compact terminals | Pinned gates, then split for paths |
|---|---:|---:|---:|
| Two literals → cycle | 4 / 9 | 20 / 40 | 75 / 154 |
| Two literals → path | 3 / 3 | 20 / 39 | 76 / 154 |
| Unit clause → path | 1 / 0 | 14 / 27 | 31 / 61 |

**Small components** uses the [bounded local tables and directed rings](../research/hamiltonian_ports/components.py). Connect variables that occur together in a clause. For each independent component of at most three variables, enumerate at most eight local assignments in variable order, including choices for unused variables. If any component is larger, the entire formula uses compact terminals. The construction never enumerates the Cartesian product. This specialization can effectively solve a tiny instance during conversion.

A block with `qᵢ` satisfying assignments has a directed ring of that many vertices, with no loop for a singleton. Connect every vertex in each block to every vertex in the next. Arcs between blocks only point forward, so a Hamiltonian path must finish each block before moving on. Its entry determines the traversal and hence the local assignment. Conversely every tuple of local choices gives one path. For cycles add vertex 0 with arcs to all first-block vertices and from all last-block vertices. Removing 0 recovers the path. Rooting at 0 quotients rotations and retains reversal.

For positive block sizes, paths use `Σqᵢ` vertices and `Σ(qᵢ for qᵢ > 1) + Σ(qᵢ qᵢ₊₁)` arcs. Cycles add one vertex and `q_first + q_last` arcs. With no variables and no clauses there is a singleton block for the empty assignment. A contradiction detected by an empty clause or an empty table emits zero vertices for cycles and two isolated vertices for paths. The repository counts one empty path.

**Compact terminals** uses the [signed exact-one compiler](../research/exact_one_reverse/compact.py). For a binary disjunction the triple `ExactlyOne(¬a, ¬b, t)` forces `t = a ∧ b` on satisfying inputs. A unit uses `ExactlyOne(a, ¬a, ¬a)`. With `g = Σ max(0, width − 2)` internal OR gates and `t` clauses of width at least two, the graph has `r = n + 4g + t` variable rows and `T = m + 3g` triples. For paths, deleting the sole return arc forces both endpoints.

**Pinned gates** uses `g = Σ(width − 1)` gates and `p = 1` when there are clauses, otherwise zero. It has `r = n + 4g + 2p` rows and `T = m + 3g + p` triples. For the two-literal example two inputs, four helper bits and two fixed bits give eight rows. Three gate constraints, one pin constraint and one output constraint give five triples. Both row encodings use `3r + 10T + 1` vertices and `6r + 21T + 1` arcs for a cycle. The old path route splits the root, adding a vertex and keeping the arc count. These formulas cover positive variable counts and no empty clause. Constant cases use separate graphs.

The **Instance minimum** badge uses [exhaustive Python enumeration](../research/hamiltonian_ports/tiny.py) of loopless simple directed graphs. Exactly three cycles require four vertices and at least nine arcs at that vertex count. Exactly three paths require three vertices and at least three arcs there. This is a lexicographic lower bound for the displayed binary example. It does not establish optimality of the general compiler.

## Import and convert

1. Select the source, target, counting guarantee and construction.
2. Choose **Import** next to Example. Choose a file, paste data, or load the current example to edit it. Select **Convert**.
3. Use **Export** on the target panel to copy the new instance or **Trace JSON** to download the whole conversion. To try a different target, select it and reopen Import. The text remains available in the tab.

Every source accepts Instance JSON in the repository format. Trace JSON supplies the **last** stage, which must match the selected source. SAT and 3SAT also accept DIMACS CNF. A DIMACS edge list works for undirected Hamiltonian cycles and paths, 3-coloring, graph coloring, clique, independent set and vertex cover. Supply `k` where the model needs a threshold or palette size. Other exchange formats are export only.

The page includes the Python constructors and parameter checks. On first conversion it downloads [Pyodide 314.0.8](https://pyodide.org/en/stable/usage/webworker.html) from jsDelivr. A dedicated worker runs the selected steps locally. The app does not upload input data or include it in links. Close the tab to discard the imported data. The browser converter accepts up to 256 KiB of input and 4 MiB of serialized instances across stages, with additional parameter caps for large intermediate expansions and a 30-second conversion timeout after loading. Cancel stops the worker.

Conversion does not require solving the instance. Small inputs use bounded enumeration and display up to eight witnesses. Exact and scaled counts follow from the corresponding factor when the source count is known. Small decision-only CNF outputs can be counted directly. A dash means unknown. The broader enumeration guarantees below refer to the built-in gallery.

## Finding an optimality result

The [**Proof map**](https://gregorymorse.github.io/NP-complete/atlas/#map)
uses alphabetical source rows and target columns. Select any square to
inspect the pair. The arrow keys move one square at a time. Home and End
jump to the ends of the row. The source menu and target list offer the
same pairs without requiring precise pointer placement.

- **Scoped size** shows one category per pair. Its filter for [clause and linear minima](https://gregorymorse.github.io/NP-complete/atlas/#map=computed) identifies 289 final stages. [Max Cut minimum](https://gregorymorse.github.io/NP-complete/atlas/#map=square) selects 49 more. In the [square example](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-K25-cut-3sat&example=binary&gadget=square), compare the best scores for the required and flipped clone. Both rows optimize over the two helper bits. [Cover support](https://gregorymorse.github.io/NP-complete/atlas/#map=covers) selects the 25 spanning graph comparisons. [Set requirements](https://gregorymorse.github.io/NP-complete/atlas/#map=sets) selects ten more. [Pairs, triples & fields](https://gregorymorse.github.io/NP-complete/atlas/#map=interfaces) selects the remaining 17. These five categories cover all 390 final-stage bounds. Use **View evidence** to read the assumptions and open the Lean declarations for a construction.
- [**Raw exact**](https://gregorymorse.github.io/NP-complete/atlas/#map=raw) uses the original solution counts. A scaled gadget can be available even when the exact reduction is impossible. The preview button identifies its counting convention.
- [**Gadgets**](https://gregorymorse.github.io/NP-complete/atlas/#map=illustrated) distinguishes 181 pairs illustrated in a single step and 1,892 with a diagram inside a composition. The other 427 have no indexed illustration. The list opens the example that the preview shows. Some pairs have only boundary cases suitable for a small trace.

The [cycle cover example](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-H02&example=fixture&gadget=cover)
fixes one retained edge in purple and completes a matching in green.
The arrows move between edges. A [disconnected example](https://gregorymorse.github.io/NP-complete/atlas/#route=AT-min-C10-st-directed-hamiltonian-path-undirected-hamiltonian-path&example=negative&gadget=cover)
shows why a perfect matching can survive when no Hamiltonian path does.
The star closes a path temporarily. The matrix and cycle view are
available for nonempty edge lists through 16 vertices.

Click a target in a proof view to open the evidence. The badge beside the example controls jumps to **Optimality & Lean proofs**. This section separates comparisons naming this construction, local step bounds, other results for the same pair and further Lean evidence.

Under the original witness conventions 2,307 exact implementations and
145 proved impossibilities close 2,452 questions. Each of the remaining
48 exact maps [would put #SAT in FP](../PARSIMONY_LIMITS.md#recovering-the-full-sat-count-through-the-nae-factor).
The weaker P = NP category is reserved for cases with only that implication.
For every gap, use the displayed divisor with the raw target count or open
the normalized construction for an exact map with a different witness rule.

The [audit manifest](../optimality_atlas.json) records 2,500 scoped comparisons, including 56 witness-width results and all 50 [position-retaining identities](../research/atlas/IdentityCost.lean). The **Exact route portfolio** filter selects 390 pairs with a [finite program comparison](../research/atlas/PORTFOLIO.md) for final and cumulative JSON bytes. **Final-stage bound** shows the independent fixed-prefix comparison for the same pairs. **Raw exact gaps** distinguishes 145 [excluded counts](../PARSIMONY_LIMITS.md) from 48 conditional barriers. Each badge indicates the specific kind of evidence. A displayed construction can be a baseline. No global optimum is recorded.

Try SAT → 3SAT on the four-literal example. The exact and decision constructions attain different triples of lower bounds. The build compares their sizes and truth tables with the four-port projection model before displaying the scoped optimum. Follow the links to [the exact lower bound](../formal/NPFormal/OR4Occurrence.lean#L97) and [the decision lower bound](../formal/NPFormal/OR4CoreBounds.lean#L48).

## Scope and evidence

The gallery combines the Python registry with [407 additional atlas routes](constructions.py) for the selected 50 relations. The `AT-` IDs are local to the gallery and importer. They do not inherit proofs from the registry. This snapshot has 3,234 choices across 2,500 ordered pairs, including identities. It displays 9,658 built-in examples. The [900-record inventory](../inventory.csv) remains separate. Only sources and targets with implemented conversions appear in the menus. The build always includes a positive and a negative example for every choice. Additional examples are limited by intermediate and output size. The largest TSP example has 5,190 cities. Large previews are labeled, and their full JSON is decompressed on export.

- **Exact** means a bijection. This implies decision preservation and counting with divisor 1.
- **Scaled** means a known uniform multiplicity for the instance. Divide the target count by the displayed factor. Across a chain these factors multiply. The factor may change with the input.
- **Exact with a normalized target** uses a distinct witness convention. Canonicalizing a palette or fixing a phase changes what counts as a witness. Raw and normalized relations have separate IDs.
- **Decision only** guarantees existence. Even matching counts for one example cannot establish a uniform multiplicity.

Source counts are exhaustive. The builder checks displayed forward witnesses and their round trips for exact and scaled maps. Their target totals follow from the stated counting contracts. For decision-only maps the builder enumerates target solutions using the CNF oracle or the native graph enumerators and groups them with the decoder. Every decision-only choice has an example with strictly more target solutions. These finite checks supply regression evidence.

## Export and reuse

Each panel offers **Export** for copying or downloading the displayed instance. **Trace JSON** downloads the full chain, including intermediate stages. A diagram is an SVG rendering of the preview and can show a subset of a large graph.

| Format | Meaning |
| --- | --- |
| Instance JSON | Lossless [portable fixture](../testing/fixtures.py) for every model, with the original integer precision. Use the trace to retain the relation ID. |
| [DIMACS CNF](https://jix.github.io/varisat/manual/0.2.0/formats/dimacs.html) | Signed one-based literals, including empty clauses and unused variables. |
| [WCNF 2021](https://maxsat-evaluations.github.io/2021/rules.html) | Hard clauses use the top weight. The decision budget is a comment. Zero-cost soft rows are omitted. |
| DIMACS graph and Graphviz DOT | Topology only. DIMACS uses one-based undirected edges. DOT uses zero-based vertices and supports arcs. Keep the JSON for colors, pins, thresholds, weights, terminals and witness semantics. |
| OPB | Binary linear constraints, with upper bounds negated. Use JSON for widths and degenerate cases. |
| TSPLIB | Explicit full distance matrix when available. Budget in a comment. Retain the tour conventions separately. |
| CSV | Selected data such as items, triples or quadratic terms. Thresholds and other fields remain in JSON. |

### Trace schema

`np.atlas.trace/v1` has a construction ID, source and target relation IDs, counting contract, overall factor, example name, ordered step IDs and `stages`. The first stage contains the source. Each subsequent stage contains the output of one step, its parameters, selected witness, count and incoming factor. Counts and factors are decimal strings. A null factor on a reduction step means no certified divisor. A null witness means no selected solution. The empty list can be a valid witness.

Optional `wiring` describes a shared SAT variable prefix, a palette with signed literal vertices and OR blocks, Hamiltonian variable rows or ring block sizes and variable lists. It uses one-based SAT variable IDs and zero-based vertices. Decision examples include the alternative extensions of the selected source witness. The common representation works even where no local port description exists.

Read a downloaded trace in Python from the repository root. This example checks the displayed witness in each stage.

```python
import json
from pathlib import Path
from np.testing.fixtures import decode_instance

trace = json.loads(Path("K25-color-3sat-3-coloring.json").read_bytes())
assert trace["schema"] == "np.atlas.trace/v1"
for stage in trace["stages"]:
    instance = decode_instance(stage["instance"])
    if stage["witness"] is not None:
        assert instance.accepts(tuple(stage["witness"]))
    print(stage["relation"], stage["count"], stage["factor"])
```

## Rebuild and verify

Run from the repository root with the project's Python environment. The build sets a 1,500 MB memory limit.

```shell
python -m np.atlas.build
python -m np.research.atlas.audit
python -m unittest -v np.tests.test_reduction_atlas np.tests.test_sat_tours np.tests.test_atlas_terminal
```

Edit the templates and scripts in `np/atlas`. The file under `docs/atlas` is generated. During UI work `--cache np/tmp/atlas.json` saves a snapshot and `--from-cache np/tmp/atlas.json` reuses it. Rebuild from the registry after changing constructors, fixtures, formulas or the data schema.

[The browser test](test_browser.js) is a standalone async expression for a freshly opened atlas page. It checks every construction choice, exercises all stored models and export menus, and tests navigation, witness switching, division, normalized counting and decision extensions. It renders first and last occurrences of each distinct illustrated step and checks the gallery index. Small circuit truth tables evaluate all input combinations and try every helper assignment. The test intercepts the download function in memory and restores the starting selection. [The online import test](test_import.js) loads the runtime and compares all 421 direct browser conversions against the gallery.

## Sharing on GitHub

A [Gist](https://docs.github.com/en/get-started/writing-on-github/editing-and-sharing-content-with-gists/creating-gists) can distribute the single HTML file or a selection of exported traces. For a live interactive site, [GitHub Pages](https://docs.github.com/en/pages/getting-started-with-github-pages/what-is-github-pages) serves the HTML, CSS and JavaScript. If the [publishing source](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site) is the repository's `docs` folder, the page lives under `/NP-complete/atlas/` on the default project site. In the repository, open **Settings → Pages → Build and deployment**, choose **Deploy from a branch**, select **main** and **/docs**, and save. This publishes the entire docs folder. The project root redirects to the atlas. After deployment, open [the hosted atlas](https://gregorymorse.github.io/NP-complete/atlas/). The builder changes no hosting settings.
