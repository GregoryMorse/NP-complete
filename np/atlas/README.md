# Reduction Atlas

Open [`docs/atlas/index.html`](../../docs/atlas/index.html) in a recent browser. From GitHub, download the raw file first. The gallery runs offline without a server or a Python installation. Converting your own inputs loads a browser Python runtime on demand.

[![3SAT to 3-coloring with a selected assignment and its six palette choices](../../docs/atlas/preview.png)](../../docs/atlas/index.html)

## Comparisons to try

- **3SAT → 3-Coloring** opens on `(x₁ ∨ ¬x₂)`. Hover over x₂ to find both literal vertices. Step through its three satisfying assignments and the six permutations of the palette. The same 10-vertex, 18-edge graph has 18 labeled solutions and 3 solutions with normalized colors.
- **SAT → 3SAT** opens on a four-literal clause with 15 satisfying assignments. The exact construction has 15 target assignments. Select **Decision only** to see a smaller encoding with 24. Click **Extension** on a witness with two possible helper values. The construction panel lists all multiplicities.
- **3SAT → Feedback Vertex Set** has a useful boundary example with one free Boolean variable. The two source assignments yield three deletion witnesses under the decision construction. Try its exact counterpart on the same input.

- **SAT → Undirected Hamiltonian Cycle** opens on a tour overview. The eight rows show how a 225-vertex tour encodes two inputs and six auxiliaries. Switch to **Graph** for the vertices and edges. Try the two reference constructions on the same input. Each construction remembers its own example and witness when you return.

Select a source, a target and a counting guarantee. Reverse direction with the swap button. A construction is offered once under its strongest registered guarantee. Distinct implementations with the same guarantee appear in a construction menu. The step buttons open intermediate instances, the registered size formulas and, where available, local wiring. Some routes use several direct reductions. A scoped optimality result for a component makes no claim about the full route.

**Copy link** saves the construction, example, witness, extension or palette choice and selected step in the URL fragment. A local link includes a machine-specific file path. Share the fragment with another copy of the same version, or use the full link when hosted.

## Import and convert

1. Select the source, target, counting guarantee and construction.
2. Choose **Import** next to Example. Choose a file, paste data, or load the current example to edit it. Select **Convert**.
3. Use **Export** on the target panel to copy the new instance or **Trace JSON** to download the whole conversion. To try a different target, select it and reopen Import. The text remains available in the tab.

Every source accepts Instance JSON in the repository format. Trace JSON supplies the **last** stage, which must match the selected source. SAT and 3SAT also accept DIMACS CNF. A DIMACS edge list works for undirected Hamiltonian cycles and paths, 3-coloring, graph coloring, clique, independent set and vertex cover. Supply `k` where the model needs a threshold or palette size. Other exchange formats are export only.

The page includes the Python constructors and parameter checks. On first conversion it downloads [Pyodide 314.0.8](https://pyodide.org/en/stable/usage/webworker.html) from jsDelivr. A dedicated worker runs the selected steps locally. The app does not upload input data or include it in links. Close the tab to discard the imported data. The browser converter accepts up to 256 KiB of input and 4 MiB of serialized instances across stages, with additional parameter caps for large intermediate expansions and a 30-second conversion timeout after loading. Cancel stops the worker.

Conversion does not require solving the instance. Small inputs use bounded enumeration and display up to eight witnesses. Exact and scaled counts follow from the corresponding factor when the source count is known. Small decision-only CNF outputs can be counted directly. A dash means unknown. The broader enumeration guarantees below refer to the built-in gallery.

## Finding an optimality result

**Proof map** in the header filters the 50 targets for any source by recorded scope, witness-width bounds or missing route evidence. Select a row to open the corresponding pair. The badge beside the example controls jumps to **Optimality & Lean proofs**. This section separates comparisons naming this construction, local step bounds, other results for the same pair and further Lean evidence.

The [audit manifest](../optimality_atlas.json) records 2,065 of 2,500 raw pairs with scoped comparisons, including 56 with witness-width results. The remaining 435 pairs have no recorded route scope. They can still have local results. No global optimum is recorded. A registered construction can serve as a baseline for a better gadget. The counting contract alone says nothing about size optimality.

Try SAT → 3SAT on the four-literal example. The exact and decision constructions attain different triples of lower bounds. The build compares their sizes and truth tables with the four-port projection model before displaying the scoped optimum. Follow the links to [the exact lower bound](../formal/NPFormal/OR4Occurrence.lean#L97) and [the decision lower bound](../formal/NPFormal/OR4CoreBounds.lean#L48).

## Scope and evidence

This is a gallery generated by the Python registry for the selected 50 relations. This snapshot has 2,827 choices across 2,500 ordered pairs, including identities. It displays 8,026 built-in examples. The [900-record inventory](../inventory.csv) remains separate. Only sources and targets with implemented conversions appear in the menus. The build always includes a positive and a negative example for every choice. Additional examples are limited by intermediate and output size. The largest TSP example has 5,190 cities. Large previews are labeled, and their full JSON is decompressed on export.

- **Exact** means a bijection. This implies decision preservation and counting with divisor 1.
- **Scaled** means a known uniform multiplicity for the instance. Divide the target count by the displayed factor. Across a chain these factors multiply. The factor may change with the input.
- **Exact with a normalized target** uses a distinct witness convention. Canonicalizing a palette or fixing a phase changes what counts as a witness. Raw and normalized relations have separate IDs.
- **Decision only** guarantees existence. Even matching counts for one example cannot establish a uniform multiplicity.

Source counts are exhaustive. The builder checks displayed forward witnesses and their round trips for exact and scaled maps. Their target totals follow from the registered counting contracts. For decision-only maps the builder enumerates target solutions using the CNF oracle or the native graph enumerators and groups them with the decoder. Every decision-only choice has an example with strictly more target solutions. These finite checks supply regression evidence.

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

Optional `wiring` describes a shared SAT variable prefix, a palette with signed literal vertices and OR blocks, or Hamiltonian variable rows. It uses one-based SAT variable IDs and zero-based vertices. Decision examples include the alternative extensions of the selected source witness. The common representation works even where no local port description exists.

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
python -m unittest -v np.tests.test_reduction_atlas
```

Edit the templates and scripts in `np/atlas`. The file under `docs/atlas` is generated. During UI work `--cache np/tmp/atlas.json` saves a snapshot and `--from-cache np/tmp/atlas.json` reuses it. Rebuild from the registry after changing constructors, fixtures, formulas or the data schema.

[The browser test](test_browser.js) is a standalone async expression for a freshly opened atlas page. It checks every construction choice, exercises all stored models and export menus, and tests navigation, witness switching, division, normalized counting and decision extensions. The test intercepts the download function in memory and restores the starting selection. [The online import test](test_import.js) loads the runtime and compares all 318 direct browser conversions against the gallery.

## Sharing on GitHub

A [Gist](https://docs.github.com/en/get-started/writing-on-github/editing-and-sharing-content-with-gists/creating-gists) can distribute the single HTML file or a selection of exported traces. For a live interactive site, [GitHub Pages](https://docs.github.com/en/pages/getting-started-with-github-pages/what-is-github-pages) serves the HTML, CSS and JavaScript. If the [publishing source](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site) is the repository's `docs` folder, the page lives under `/NP-complete/atlas/` on the default project site. In the repository, open **Settings → Pages → Build and deployment**, choose **Deploy from a branch**, select **main** and **/docs**, and save. This publishes the entire docs folder. The project root redirects to the atlas. After deployment, open [the hosted atlas](https://gregorymorse.github.io/NP-complete/atlas/). The builder changes no hosting settings.
