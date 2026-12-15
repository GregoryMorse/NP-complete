"""Write the current work ledger from executable coverage and saved evidence."""
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.registry import registry
from np.routing import route_coverage,count_recovery_coverage,exact_variant_coverage,route_registry,family_coverage


def main():
    inventory_summary=json.loads((ROOT/"inventory_summary.json").read_text(encoding="utf-8"))
    inventory_count=inventory_summary["source_records"];name_groups=inventory_summary["exact_normalized_name_groups"]
    data=registry();k=data['frontier']['implemented_k'];types=Counter(r['counting'] for r in data['implementations'])
    raw=route_coverage(k);recovery=count_recovery_coverage(k);exact=exact_variant_coverage(k)
    family_raw=family_coverage();family_exact=family_coverage(exact=True)
    from np.testing.fixtures import cases
    fixture_count=len(cases())
    invalid_count=len(json.loads((ROOT/'invalid_fixtures.json').read_text(encoding='utf-8'))['cases'])
    count_evidence=json.loads((ROOT/'results/counting_examples.json').read_text(encoding='utf-8'))
    registered_routes=route_registry()['routes']
    from np.optimality.atlas import manifest
    atlas = manifest()
    typed = atlas['registered_route_semantics']
    exact_paths = typed['bijective']
    scaled_paths = typed['constant_factor']
    outcomes = atlas['raw_exact_resolution']
    route_types=Counter(r['admission'] for r in registered_routes)
    evidence=json.loads((ROOT/'results/verification.json').read_text(encoding='utf-8'))
    current=all((ROOT.parent/p).is_file() and hashlib.sha256((ROOT.parent/p).read_bytes()).hexdigest()==digest for p,digest in evidence['sha256'].items())
    verification=(f"**{evidence['tests_run']} test methods pass**, zero failures/errors, {evidence['elapsed_seconds']:.2f} seconds; current source/data hashes and complete log in [verification.json](results/verification.json)." if current and evidence['successful'] else f"Previous full run: {evidence['tests_run']} methods, {'passed' if evidence['successful'] else 'failed'}, {evidence['elapsed_seconds']:.2f} seconds. Its source snapshot differs from the current proof batch; [saved run](results/verification.json). Current formal/integrity checks are reported separately below. Run python np/tools/verify_all.py for a new full-suite snapshot.")
    formal=json.loads((ROOT/'formal/verification.json').read_text(encoding='utf-8'))
    formal_current=formal.get('successful',False) and all((ROOT/p).is_file() and hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h for p,h in formal.get('sha256',{}).items())
    inventory_evidence_path=ROOT/'results/inventory_verification.json'
    inventory_verification='Inventory follow-up has no saved verification yet.'
    if inventory_evidence_path.is_file():
        inv=json.loads(inventory_evidence_path.read_text(encoding='utf-8'))
        inv_current=formal_current and inv.get('successful',False) and all((ROOT/p).is_file() and hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h for p,h in inv.get('sha256',{}).items())
        inventory_verification=(f"{inv['tests_run']} catalog/family/parsimony integrity checks passed for {inventory_count} records; [evidence](results/inventory_verification.json)." if inv_current else 'Inventory follow-up evidence needs refreshing.')
    papers=len(re.findall(r'^\| P\d+ \|',(ROOT/'PAPERS.md').read_text(encoding='utf-8'),re.M))
    optimality=json.loads((ROOT/'results/optimality/boolean/index.json').read_text(encoding='utf-8'))
    optimality_status=optimality['status_counts']
    strict_profiles=sum(bool(p.get('strict_count_increase')) for p in optimality['profiles'])
    opt_followup=json.loads((ROOT/'results/optimality/verification.json').read_text(encoding='utf-8'))
    opt_current=formal_current and opt_followup.get('successful',False) and all((ROOT/p).is_file() and hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h for p,h in opt_followup.get('sha256',{}).items())
    proof_followup=(f"{opt_followup['tests_run']} focused methods passed; {len(opt_followup['independently_replayed_certificates'])} certificates replayed with current source/evidence hashes. [Follow-up](results/optimality/verification.json)." if opt_current else 'Focused optimality follow-up needs refreshing.')
    staged_notes=[]
    for label,receipt,document in (
        ('Gate reference','research/arithmetic_frontend/gate_verification.json','research/arithmetic_frontend/PLAN.md'),
        ('Functional blocks','research/arithmetic_frontend/block_verification.json','research/arithmetic_frontend/FRESH_BLOCKS.md'),
        ('Half-adder bounds','research/arithmetic_frontend/half_adder/verification.json','research/arithmetic_frontend/half_adder/README.md'),
        ('Width-two obstruction','research/majority_closure/verification.json','research/majority_closure/README.md'),
        ('Parity census aliases','research/arithmetic_frontend/parity_slice_verification.json','PARITY_SUM.md')):
        receipt_path=ROOT/receipt
        if not receipt_path.is_file():continue
        staged=json.loads(receipt_path.read_text(encoding='utf-8'))
        if staged.get('archived'):
            staged_notes.append(f"[{label}]({document}): historical audit, superseded by the canonical library")
            continue
        staged_current=formal_current and staged.get('successful',False) and all(
            (ROOT.parent/p).is_file() and hashlib.sha256((ROOT.parent/p).read_bytes()).hexdigest()==h
            for p,h in staged.get('sha256',{}).items())
        count_note='compatibility only; no additional coverage' if staged.get('compatibility_only') else f"{len(staged.get('audited_declarations',{}))} declarations"
        staged_notes.append(f"[{label}]({document}): {count_note}, {'current checked hashes' if staged_current else 'evidence needs refresh'}")
    staged_proofs='; '.join(staged_notes) or 'No staged receipts.'
    promotion=formal.get('numeric_promotion')
    forward_proofs=(f"{promotion['modules']} shared numeric modules, {promotion['functional_declarations']} functional declarations and {promotion['inductive_declarations']} inductive type/constructors are included in the canonical total above; historical staged receipts add no coverage. Exact forward codecs, zero-tag bounds, raw division, counted spans and the fixed positive-target field frontier are checked. The registered forward plan now has typed policy/count/vector refinement and a direct 14-bit free-three block; broader optimality remains open. [Scope](PARTITION_FORWARD.md)." if formal_current and promotion else 'Forward numeric canonical promotion awaits a current main receipt. [Scope](PARTITION_FORWARD.md).')
    partition_payload=(
        'Lean proves dense-payload minima of 14 bits for normalized exact, 10 for raw exact, 14 for raw strict division and 16 for normalized strict division. All four have witnessed attainments. [Proof](research/partition_tags/PAYLOAD_PROOF.md).'
        if formal_current and formal.get('partition_payload_cross_language')
        else 'The written minima and independent certificate are available. Canonical Lean evidence awaits a current receipt. [Proof](research/partition_tags/PAYLOAD_PROOF.md).')
    sat_sum=(
        'Both registered SAT/3SAT variants have Lean witness bijections, exact size vectors and polynomial payload bounds. Python comparisons cover 492 profiles. [Proof](SAT_SUBSET_SUM.md).'
        if formal_current and formal.get('sat_subset_sum_cross_language')
        else 'The typed positional bridge awaits a current canonical receipt. [Proof](SAT_SUBSET_SUM.md).')
    routes=formal.get('numeric_routes_proved',[])
    numeric_route_status=(
        f"Lean verifies the witness bijections for {len(routes)} registered exact compositions and count recovery for raw SAT-to-Partition. "
        f"Python replay covers {formal['numeric_routes_cross_language']['profiles']} profiles. [Scope](NUMERIC_ROUTES.md)."
        if formal_current and routes
        else 'The typed numeric route batch awaits a current canonical receipt. [Scope](NUMERIC_ROUTES.md).')
    graph_routes=formal.get('graph_routes_proved',[])
    graph_route_status=(
        f"Lean verifies {len(graph_routes)} registered exact Hamiltonian-to-numeric routes. "
        f"Replay covers {formal['graph_routes_cross_language']['profiles']} exact and tagged profiles. [Scope](NUMERIC_ROUTES.md)."
        if formal_current and graph_routes
        else 'Hamiltonian-to-numeric evidence awaits a current canonical receipt. [Scope](NUMERIC_ROUTES.md).')
    csp_routes=formal.get('csp_routes_proved',[])
    csp_status=(
        f"Lean verifies {len(formal['csp_typed_primitives'])} exact CSP primitives and {len(csp_routes)} registered compositions. "
        f"Replay covers {formal['csp_routes_cross_language']['profiles']} route profiles. "
        f"The reverse compiler replay covers {formal['csp_table_cross_language']['reverse']['profiles']} profiles. "
        "The one-hidden-variable OR star and the helper-free one-hot block have matching scoped size minima. [Scope](research/finite_tables/CSP_TO_CNF.md)."
        if formal_current and csp_routes
        else 'Finite-table evidence awaits a current canonical receipt. [Scope](research/finite_tables/README.md).')
    subset_routes=formal.get('subset_routes_proved',[])
    subset_status=(
        f"Lean verifies six exact graph-subset CNF variants and {len(subset_routes)} registered compositions. "
        f"Direct replay covers {formal['subset_cnf_cross_language']['profiles']:,} profiles. "
        "The zero-cap outputs attain simultaneous CNF size minima. [Scope](SUBSET_DUALITY.md)."
        if formal_current and subset_routes
        else 'Graph-subset CNF evidence awaits a current canonical receipt. [Scope](SUBSET_DUALITY.md).')
    subset_destination_routes=formal.get('subset_destination_routes_proved',[])
    subset_destination_status=(
        f"Lean verifies the direct S01, SM01 and SM02 witness maps and full size formulas, with "
        f"{len(subset_destination_routes)} registered compositions. The edge-incidence packing attains the "
        "universe and incidence minima for fixed witness rows and frequency at most two. [Scope](SET_MATCHING.md)."
        if formal_current and subset_destination_routes
        else 'The SAT-to-subset and indexed packing proof batch awaits a current canonical receipt. [Scope](SET_MATCHING.md).')
    destination_focus=ROOT/'results/subset-destinations-focused.json'
    if not (formal_current and subset_destination_routes) and destination_focus.is_file():
        focused=json.loads(destination_focus.read_text(encoding='utf-8'))
        hashes=focused.get('sha256',{})
        if focused.get('successful') and hashes and all(
                (ROOT/name).is_file() and hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
                for name,digest in hashes.items()):
            subset_destination_status=(
                f"The focused Lean audit verifies {focused['routes']['routes']} exact routes and the direct "
                "S01, SM01 and SM02 maps. The batch awaits the canonical receipt. "
                "[Scope and focused evidence](SET_MATCHING.md).")
    cover_status='The Exact Cover audit is in progress. [Scope](research/exact_cover_columns/README.md).'
    cover_evidence=formal.get('indexed_cover_cross_language') if formal_current else None
    cover_receipt='formal/verification.json'
    cover_focus=ROOT/'results/exact-cover-focused.json'
    if cover_evidence is None and cover_focus.is_file():
        focused=json.loads(cover_focus.read_text(encoding='utf-8'))
        hashes=focused.get('sha256',{})
        if focused.get('successful') and hashes and all(
                (ROOT/name).is_file() and hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
                for name,digest in hashes.items()):
            cover_evidence=focused['cross_language']
            cover_receipt='results/exact-cover-focused.json'
    if cover_evidence is not None:
        cover_status=(f"Lean verifies X01 and X03 and the scoped private-column and inequality bounds. "
                      f"Replay covers {cover_evidence['sat']['profiles']:,} SAT profiles and "
                      f"{cover_evidence['ilp']['profiles']:,} incidence matrices. "
                      f"[Audit]({cover_receipt}), [scope](research/exact_cover_columns/README.md).")
    cover_frontends=formal.get('exact_cover_frontend_cross_language') if formal_current else None
    if cover_frontends:
        cover_status=(f"Lean verifies X01, X03, six X02 variants and {len(formal['exact_cover_routes_proved'])} "
                      f"registered compositions. Replay includes {cover_frontends['cnf']['profiles']:,} CNF profiles. "
                      "The compact ILP and rectangular CNF bounds apply in their stated layout classes. "
                      "[Audit](formal/verification.json), [scope](research/exact_cover_columns/README.md).")
    elif (ROOT/'results/exact-cover-sparse-focused.json').is_file():
        sparse_focus=json.loads((ROOT/'results/exact-cover-sparse-focused.json').read_text(encoding='utf-8'))
        hashes=sparse_focus.get('sha256',{})
        if sparse_focus.get('successful') and hashes and all(
                (ROOT/name).is_file() and hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest
                for name,digest in hashes.items()):
            cover_status=(f"The focused audit verifies the promoted sparse constructors and "
                          f"{len(sparse_focus['routes'])} registered compositions. Replay covers "
                          f"{sparse_focus['replay']['ExactCoverCNF']['profiles']:,} CNF profiles and "
                          f"{sparse_focus['replay']['CompactCoverILP']['profiles']:,} ILP incidence matrices. "
                          "The full library receipt is being refreshed. "
                          "[Focused audit](results/exact-cover-sparse-focused.json), "
                          "[scope](research/exact_cover_columns/README.md).")
    map_routes=formal.get('graph_map_routes_proved',[])
    map_status=(
        f"Lean verifies {len(formal['graph_map_typed_primitives'])} exact primitives, "
        f"{len(formal['graph_map_factorial_primitives'])} direct factorial-count variants, "
        f"{len(formal.get('graph_map_cnf_primitives', {}))} direct graph-to-CNF variants, and "
        f"{len(map_routes)} registered exact routes. "
        "The exact shared-anchor layout attains all four graph-size minima in the separated-start class. "
        "The emitted false format attains the one-vertex pattern bound. [Scope](GRAPH_MAPS.md)."
        if formal_current and map_routes
        else 'Graph-map evidence awaits a current canonical receipt. [Scope](GRAPH_MAPS.md).')
    path_cycle_status=(
        'Directed and undirected path-to-cycle maps have exact witness and size proofs. The endpoint-sensitive candidate has separate detected-endpoint optima. Replay covers 90 graph profiles in each layout. [Scope](research/hamiltonian_path_attachment.md).'
        if formal_current and formal.get('selected_path_cycle_cross_language')
        else 'The typed path-to-cycle batch awaits a current canonical receipt. [Scope](research/hamiltonian_path_attachment.md).')
    prefix_status=(
        'The decision-only prefix map preserves satisfiability and has exact N/M/L formulas. The OR4 proof gives 15 source and 24 target models. Replay compares both prefix variants on 1,373 profiles.'
        if formal_current and formal.get('decision_prefix_cross_language')
        else 'The typed decision-only prefix proof awaits a current canonical receipt.')
    text=f'''# Work ledger

Research snapshot **2026-12-15**. Long-term objective: all {inventory_count} source records; current priority: optimality proofs. Family-organized set: **{family_raw["k"]} canonical problems**. The contiguous ranked prefix remains **K={k}** under the user's revised policy: retain exact witness bijections and useful smaller maps with proved uniform multiplicity and exact division. [Constructions and arguments](K25.md).

| Area | Current evidence |
|---|---|
| Family closure | **{family_raw["covered_cells"]}/{family_raw["ordered_cells"]} raw-recovery and {family_exact["covered_cells"]}/{family_exact["ordered_cells"]} explicit normalized-exact cells**. [Family implementation program](FAMILIES.md), [Boolean expansion](BOOLEAN_FAMILY.md). |
| Raw exact in the family grid | {outcomes['implemented']:,} implemented, {outcomes['proved_impossible']} impossible, {outcomes['deferred']} conditional, {outcomes['unclassified']} unclassified. [Witness conventions](PARSIMONY_LIMITS.md). |
| Typed route proofs | {exact_paths['checked']:,}/{exact_paths['registered']:,} bijections and {scaled_paths['checked']}/{scaled_paths['registered']} uniform count compositions, including {exact_paths['checked_outside_raw_grid'] + scaled_paths['checked_outside_raw_grid']} paths with normalized endpoints outside the raw grid. [Proof layers and remaining obligations](K50_CLOSURE.md). |
| Scoped optimality | {atlas['scoped_route_optimality_cells']:,}/{atlas['ordered_cells']:,} pairs have at least one scoped comparison. {atlas['globally_proven_cells']} have unrestricted optima in all three contracts. [Atlas](optimality_atlas.json). |
| Raw ranked square | **{recovery['count_recovery_covered_cells']}/{k*k} count-recoverable cells**: {recovery['direct_cells']} direct cells, {recovery['composed_fallback_cells']} composed cells, {recovery['generic_identity_cells']} identities. |
| Exact variant square | **{exact['parsimony_covered_cells']}/{k*k} bijective cells**, with separately named normalized coloring at ranks 13 and 14. Raw problems remain present. |
| Raw ordinary parsimony | {raw['parsimony_covered_cells']}/{k*k} cells; contiguous prefix K=12. Raw fixed-three-coloring has a genuine count-spectrum obstruction. Count recovery is a different contract. |
| Primitive registry | {len(data['implementations'])} variants: {types['bijective']} bijective, {types['constant_factor']} proved uniform-factor, {types['decision_only']} decision-only. [Registry](reductions.json). |
| Routes | {len(registered_routes)} records: {route_types['fallback']} exact fallbacks, {route_types['count_recovery_fallback']} uniform-factor fallbacks, {route_types['reference']} reference-only. [Stage programs](routes.json). |
| Size formulas | Every primitive has a full destination parameter vector; every composed cell has an exact stage-substitution program. Numeric widths, constants, clause statistics and factors are explicit. [Ledger](REDUCTION_FORMULAS.md). |
| Native solving | All selected family relations (ranked prefix 1-{k}); shared [models/solve/count/oracle interface](lab.py). Includes list propagation, DSATUR, shared Algorithm X and cardinality polynomials, matching supports, DAG bounds, cycle trace/Hamiltonian kernels, clique counting, signed-row bounds, finite-table supports and disjoint graph-deletion/SCC counting. [Mapping conventions](GRAPH_MAPS.md). |
| Concrete transfers | Counted MaxCut elimination, Steiner incidence structure, OR kernels, hidden-variable filtering, terminal-gate elimination, matching/DAG/clique/cycle kernels, tight TSP support, and graph/ILP reasons inside SAT. [31 mechanism records](TRANSFER_LEDGER.md). General SAT explanations for the new graph-map deductions remain pending. |
| Test scope | All {family_raw["ordered_cells"]} family cells in both views on positive and negative fixture families ({4*family_raw["ordered_cells"]:,} audits); every primitive has positive count evidence; graph, numeric, clause and 128-bit boundaries. Counts, decoders, fibers and appropriate inverse laws checked. [Grid evidence](results/family_grid.json). |
| Reusable case library | **{fixture_count} counted valid cases, {invalid_count} invalid encodings**. All {count_evidence["positive_cases"]} primitives have positive examples; {count_evidence["strict_count_increase_cases"]} nonbijective variants have strict count increases and exact same-source comparisons. [Data](fixtures/), [evidence](results/counting_examples.json). |
| Full Python verification | {verification} |
| Current optimality follow-up | {proof_followup} |
| Separate Lean receipts | {staged_proofs}. Historical receipts add no coverage; live follow-ups remain separate audits. |
| Shared forward numeric proofs | {forward_proofs} |
| Isolated Partition payload | {partition_payload} |
| Positional SAT/3SAT to Subset Sum | {sat_sum} |
| Typed numeric routes | {numeric_route_status} |
| Hamiltonian-to-numeric routes | {graph_route_status} |
| Finite-table routes | {csp_status} |
| Graph-subset CNF routes | {subset_status} |
| SAT-to-subset and packing routes | {subset_destination_status} |
| Indexed Exact Cover | {cover_status} |
| Graph-mapping routes | {map_status} |
| Hamiltonian Path to Cycle | {path_cycle_status} |
| SAT to 3SAT decision prefix | {prefix_status} |
| Lean | {'Current source hashes.' if formal_current else 'Source hashes need refresh; last saved report:'} Pinned 4.35.0, {len(formal['audited_declarations'])} audited declarations, {formal.get('cross_language_total_valuations',formal['cross_language_valuations']):,} cross-language valuations. [Build evidence](formal/verification.json). Flattened fresh-ID compilation, finite counts, exact parameters, encoded-size/witness-length bounds, finite-cover checking, canonical columns, four all-helper constraint bounds, eight fixed-slot exclusions, helper-coordinate bounds, uniform-route/private-block gluing, one shared phase, additive layout bounds, general OR-k count/size bounds, complete isolated OR4/OR5/OR6 minima, symbolic prime-component/four-support exclusions, complete retained-port OR4 decision/exact/strict minima and ordinary witness maps, structural private CNF allocation and independent OR4 compiler exact/strict optimality with one global division tag, canonical Hamiltonian SAT/3-CNF witness/count/size proofs with permutation matrices and root/orientation/minimum-size cases, rotation/reversal/dihedral tags, noncanonical matrix factors and native bidirection with its retained-vertex coordinate bound, direct H02 forced-path contraction/count equality and generic unordered template-edge accounting and the uniform simple port-template (3n,2n+m) simultaneous optimum, all six registered subset-to-ILP polarity ordinary count/parameter maps, arbitrary-mask ILP bijections and exact fields, graph-witness conditional polarity optima, complete cardinality-only field frontiers and minimum dense payload, selector payload dominance and a universal two-bit unit-mode bound, base constant target-format minima and identity-row compaction dominance, all six graph-subset duality count/parameter maps, signed/common-field minima and subtraction growth, graph-complement counts, retained-format bounds and fixed-codec threshold-independent graph optimality with positive-instance factor-one uniqueness, H05Z/H05 ordinary-tour count/parameter maps, unsigned-width and weighted-cost algebra, retained-vertex complete-format payload bounds and the exact tight-budget TSP support transfer, private-unit per-fiber tags/exact parameters and two-world core capacity, monotone equal-fiber/full-capacity and generic minimal-core/autarky proofs and a verified finite core minimizer, actual-CNF Venn/consistency and unit/free-bit count/tag bridges, an all-arity OR size recurrence/typed successor and dependent completion tags are proved. Signed-row normalization, complete single-clause recognition/occurrence minima and the supported clausal ILP raw/prefix count/parameter frontend are proved; the general mixed arithmetic backend is now proved with exact and one-global-tag ordinary witness maps, full N/M/L/raw-width formulas and constructor N/M/L/ID dominance against the arithmetic reference. The shared default full-adder now has ordinary witness/count/parameter proofs and minimum-variable decision/exact/strict Pareto points in the retained five-port width-three class, with complete counted catalogue certificates. The half adder has matching retained-port minimum-variable Pareto proofs; arbitrary functional framing/programs, concatenation, source indices and final assertions have ordinary inverse/count/size proofs. Actual signed-word wiring, constant comparison, modular sum/comparison, cached evaluation and ordinary exact/strict inverse/count/size maps are proved. Integer sum comparison requires no overflow. Repeated weighted sums and complete mixed-row wiring are proved. Canonical majority closure and actual counted-cell/catalogue clients prove a maximum-clause-width minimum of three under coordinate projection for every helper count. Individual ordinary fibers have typed permutation/padding inverse and count laws. [Width scope](PROJECTED_WIDTH.md). Seeded words and rows have exact count/size proofs and a proved one-word-addition saving against the reference; the complete default ILP promotion is proved. [Seeded scope](SEEDED_ARITHMETIC.md). The sum-only retained parity cell has minimum-variable decision/exact (5,8,24) and strict (6,8,24) proofs, ordinary restriction/fiber transport and native row correspondence. [Parity scope](PARITY_SUM.md). All-width endpoint word wiring and parameterized seeded weighted-row semantics/counts/N/M/L are proved with native comparisons. [Word scope](WORD_ARITHMETIC.md). The modular seeded backend is now used by the registered ILP default; generic row/mixed/hybrid/frontends, exact grouped vectors, low-width admission and reference dominance are proved. The two-bit retained-port variable minimum is proved. The actual subset-sum/knapsack ILP adapters and subset-sum-to-knapsack map now have ordinary witness/count/field proofs, polynomial signed-payload bounds and independent complete-world fixtures. An actual-matrix all-helper XOR row minimum has exact and tagged attained codecs. Complete retained-port signed-field/NNZ/dense-payload frontiers and arbitrary signed-equality one-bit-RHS exact/division maps are now in the canonical source; current admission follows the formal receipt. [Numeric scope](NUMERIC_ILP.md), [frontier](PROJECTED_ILP.md), [equality](UNIT_RHS.md). Shared positive-partition ordinary maps, packed Subset Sum fields, certified false-format minima, count conventions and reference dominance are now canonical. [Partition scope](SUM_NORMALIZATION.md). Larger-helper M/L tradeoffs, strict-factor minima and general whole-word optimality remain open. [Promotion](MODULAR_ILP.md). [Arithmetic scope](ARITHMETIC_CIRCUITS.md). [ILP/CNF scope](ILP_CNF.md). The [hub strategy](HUBS.md) follows K=50. Machine runtime and remaining grid/solver refinements remain open. [Obligations](formal/OBLIGATIONS.md). |
| Inventory follow-up | {inventory_verification} |
| Main inventory | [catalog.csv](catalog.csv) and [PROBLEMS.md](PROBLEMS.md) retain all {inventory_count} source records; [ranked_catalog.csv](ranked_catalog.csv) is the separate 100-row queue. {name_groups} normalized name groups are not a count of distinct audited NP problems. |
| Parameters | 100 profiles, with executable models for the selected family set, including ranks 49, 51 and 52. [K25](K25.md), [constraints](CONSTRAINT_FAMILY.md), [direction-tagged graph maps](GRAPH_MAPS.md), [deletions](GRAPH_DELETION.md), [clique partitions](CLIQUE_PARTITIONS.md), [long walks](LONG_WALKS.md), [profiles](PARAMETERS.md). |
| Counting and literature | 144 counting/adjacent records, 91 indexed SAT techniques, {papers} paper/source records. [Counting](COUNTING_INVENTORY.md), [papers](PAPERS.md). |
| Optimality | Exact sizes are checked for these constructions. Global best-known size frontiers and competitive solver performance remain unproved. Useful H04F factor-two dense cases are retained beside exact H07. |
| Optimality proof program | [Three-contract Boolean program](optimality/BOOLEAN_PROOFS.md): **{len(optimality['profiles'])} profiles, {optimality_status['minimum']} local minima, {optimality_status['infeasible']} infeasibility results; {optimality['reused_proofs']} shared proofs**. {strict_profiles} strict-count profiles have same-source exact comparators. All-helper local bounds, replayable certificates and a 2 GB worker cap. [Every selected cell remains explicitly unproved globally](optimality_atlas.json); locally minimal gadgets do not certify whole routes. Further expansion is deferred for this audit. |
| Interactive atlas | [Explore the proof map](https://gregorymorse.github.io/NP-complete/atlas/#map) and [read the scope of the final-stage proofs](research/atlas/basis/README.md). |

## Reproduce

```powershell
python -m np --families
python -m np --families --normalized
python -m np --gate 25
python -m np --routes 25 --recoverable
python -m np --routes 25 --normalized
python np/formal/verify.py
python np/tools/run_boolean_optimality.py
python np/tools/verify_optimality.py
python -m np.research.color_tables.verify_normalized_routes
python -m np.research.atlas.basis.verify
python -c "from np.optimality.atlas import write_manifest; write_manifest()"
python -m np.atlas.build
python np/tools/verify_all.py
python np/tools/build_status.py
```

`--matrix` reports direct implementations only. Ordinary `--routes` preserves its exact raw meaning. The revised expansion gate separately reports ordinary raw parsimony, raw count recovery and explicit exact variants. It requires both complete supported views; an obstruction alone never fills a cell.

## Remaining research

- Literature and scenario-specific Pareto review of the implemented baseline routes; direct shortcuts where they improve size, bits, memory or propagation.
- More SAT techniques and compact native explanations, broad benchmark acquisition and held-out performance comparisons. The demonstrated mechanisms do not complete 182 named SAT/Hamiltonian directional audits.
- Primary-source classification/alias audits across the broad census, and exact counting-reduction contracts for the additional 144 records.
- Lean proofs for the new gadget compilers, arithmetic layouts and native explanation kernels. Finite counting tests do not prove unrestricted correctness.
- After the optimality audit, continue with edge clique cover, bicliques and primary-source alias audits. The selected family set also includes vertex clique partition and longest path/cycle beyond the ranked prefix. The graph-deletion wave is complete. The exact-cover kernel migration and set/matching wave are complete. Undirected-only exact incoming graph homomorphism remains a separate restriction audit. Unimplemented records and unproved aliases retain explicit pending states.
'''
    (ROOT/'STATUS.md').write_text(text,encoding='utf-8')
    print('Updated STATUS.md; verification snapshot current:',current)


if __name__=='__main__':main()
