"""Explicit encoding profiles and per-problem specializations for rank v1."""

import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# A profile records required fields, not invented parameter values or a claim
# that the executable verifier for every listed variant already exists.
PROFILES = {
    "clique-partition": ("n_v,m_e,k,b_k,directed,loops,parallel_edges,vertex_id_bits,block_id_bits,graph_endpoint_payload_bits,integer_payload_bits,kind,threshold_semantics,blocks,witness,witness_bits", "Simple undirected graph, signed upper bound and unordered nonempty clique blocks. Full restricted-growth vertex-label vector. Empty partition counts once iff k>=0. Bounds above n add no labels. See CLIQUE_PARTITIONS.md."),
    "long-walk": ("n_v,m_e,k,b_k,directed,loops,parallel_edges,vertex_id_bits,graph_endpoint_payload_bits,integer_payload_bits,kind,threshold_semantics,length_unit,minimum_vertices,empty_witness,rotation,reversal,witness,witness_length_bits,witness_bits", "Simple undirected graph and signed lower bound in vertices. Nonempty simple paths modulo reversal, or cycles of at least three vertices modulo rotation/reversal. Variable-length vertex tuple with a polynomial bit bound. See LONG_WALKS.md."),
    "edge-clique-cover": ("n_v,m_e,k,b_k,k_encoding,clique_family_order,duplicate_cliques,singleton_policy,minimality,certificate_clique_bound,certificate_bits", "Edge-covering families differ from vertex partitions. Freeze order, repeated/empty/singleton cliques, redundant versus irredundant families and a polynomial certificate bound. Binary unbounded k can make all raw bounded families exponentially long; existence truncation can change counts. Exact counting relation remains under audit."),
    "biclique": ("n_v,m_e,k_left,k_right,b_k_left,b_k_right,side_disjointness,side_orientation,induced,empty_side_policy,witness_bits", "Specify balanced/common versus two independent lower bounds; disjoint vertex sides; induced versus ordinary complete bipartite subgraph; ordered versus reversal-quotiented sides and empty-side policy. The exact counting convention remains under audit."),
    "graph-deletion": ("n_v,m_e or m_a,directed,loops,parallel_edges,vertex_id_bits,slot_id_bits,graph_endpoint_payload_bits,k,b_k,integer_payload_bits,kind,deleted_unit,threshold_semantics,minimal_only,witness_bits", "Simple loop-free labeled graph with signed deletion bound. Full vertex/arc membership vector; every deletion subset of size at most k counts, including redundant deletions. Directed two-cycles allowed. Threshold and identifier widths and endpoint payload are explicit; direction and slot domain are validated. See GRAPH_DELETION.md."),
    "cnf": ("n,m,k,k_bound,L", "n declared Boolean variables; m clauses; k maximum actual clause width (0 for no clauses); k_bound optional width promise; L=sum widths. Signed variable IDs need ceil(log2(n+1)) bits plus a sign. Duplicates and tautologies retained. Full n-bit witnesses include unused variables."),
    "graph": ("n_v,m_e or m_a,direction,loops,multiplicity,thresholds,b_threshold", "Vertex count and edge/arc count separately; vertex labels, adjacency-list/matrix encoding, maximum degree and optional graph promises. Specify each threshold's meaning, comparison and bit width. Explicit graph payload O((n_v+m) log(n_v+1)) bits; isolated vertices must survive."),
    "weighted-graph": ("n_v,m_e or m_a,b_w,B,b_B,signedness,metric,completeness", "Every integer edge weight has a declared width b_w; budget B has its own b_B. Record absent edges separately from zero weight, direction, signedness, triangle inequality and complete/sparse representation. A nonnegative n_v-edge tour has cost <=n_v(2^b_w-1), needing up to b_w+ceil(log2(n_v))+1 accumulator bits. No unit-cost arbitrary-integer arithmetic assumption."),
    "integer-linear": ("n,m,nnz,b_A,b_rhs,b_objective,B,b_B,variable_domains", "Rows, columns and nonzeros; signed coefficient, RHS and objective widths separately. Dense/sparse representation fixed. Boolean versus bounded/general integer domains explicit; witness bit length must be polynomial in encoded input."),
    "set-system": ("u,t,I,s_max,k,b_k,indexing,cost_bits,budget_bits", "u universe size, t indexed sets, I=sum set cardinalities, s_max maximum set size. Record duplicate/empty sets, threshold k and comparison, any set cost widths and cost budget. Element labels and set IDs encoded separately; count indexed choices rather than collapsing equal sets."),
    "numeric-items": ("n,b_values,target,b_target,capacity,b_capacity,profit,b_profit,dimension", "Indexed integer items, signedness and value widths; each equality target, capacity and profit threshold has a separate width. Record all input lists/matrices and unary/binary encoding. Pseudopolynomial time in a numeric value is not polynomial in its bit width."),
    "constraint": ("n,d_i,c,r_max,T,b_domain_ids,relation_representation", "n variables, explicit finite domain sizes d_i, c constraints, maximum arity r_max, T total table tuples or relation/circuit encoding length. Domain labels, table polarity and fixed versus input relation language explicit. Expanded extensional tables and succinct predicates are different input encodings."),
    "circuit": ("n_inputs,g,w,fan_in,gate_basis,output,topological_encoding", "Inputs, gates and wires counted separately; gate basis/fan-in and unique topological IDs fixed. Count input assignments, with internal gate values functionally determined."),
    "two-graphs": ("n_G,m_G,n_H,m_H,directed,loops,pattern_id_bits,host_id_bits,witness_bits,injective,induced,count_images,kind", "Pattern G maps into host H. Both graphs contribute to size and have the same explicit direction flag. Vertices have canonical IDs 0..order-1. Count full labeled mappings, not image sets; injective and induced semantics are explicit. Exact incoming currently emits DAGs. An undirected-only restriction is a separate relation audit."),
    "list-coloring": ("n_v,m_e,k,list_entries,empty_lists,list_payload_bits,vertex_id_bits,witness_bits", "Simple undirected graph and explicit subsets of labeled colors {0,1,2}; empty lists are valid NO cases. All vertices, including isolated ones, have lists. Full color-vector witnesses."),
    "precoloring": ("n_v,m_e,k,precolored,b_k,color_bits,witness_bits", "Simple undirected graph with a partial labeled three-color assignment; conflicting fixed endpoints are valid NO inputs. Repeated fixed vertices and out-of-range colors are malformed. Full extending vectors. This is an explicit totalization of the proper-partial-coloring promise."),
    "three-dimensional-matching": ("n_X,n_Y,n_Z,t,I,k,b_k,part_id_bits,coordinate_payload_bits,witness_bits,distinct_triples,perfect,threshold_semantics,kind", "Three explicit finite parts and distinct triples. General matching allows rectangular/empty parts and a signed at-least threshold. Perfect matching has equal part sizes and k=q. Count full input-triple membership vectors, without ordering multiplicities. Coordinate IDs in different parts denote different elements."),
    "assignment": ("jobs,machines,facilities,clients,nnz,b_cost,b_capacity,B,b_B", "List every job/machine or facility/client dimension and the corresponding matrices. Separate cost, demand, resource-capacity and budget widths; state labeled assignments, facility subsets or permutations as witness choices."),
    "schedule": ("jobs,machines,operations,precedence_arcs,b_processing,b_release,b_deadline,b_weight,B,b_B,resources", "Route/precedence encoding and every integer field's width required. Specify preemption, idle time, machine labels, identical/unrelated machines and bounded integral starts. Count orders, assignments or canonical schedules explicitly; never arbitrary real-time schedules."),
    "board": ("rows,columns,explicit_cells,alphabet,tile_types,clues,run_payload,b_coordinates", "Variable board dimensions, clues and rule encoding; require explicit area or unary dimensions where a filled board is the NP certificate. Fix coordinate/symbol widths, adjacency and boundary rules. Binary dimensions with exponential witness area are outside this default profile."),
    "geometry": ("objects,dimensions,b_coordinates,b_sizes,rotation,container_bits,precision_model", "Coordinates/dimensions are bounded integers/rationals with explicit widths; specify rotations, touching/overlap and witness placement precision. Membership is pending when polynomial-size certificates are unproved."),
    "strings": ("q,lengths,total_length,alphabet_size,k,b_k,radius,b_radius", "q explicit input strings, individual lengths and total length; symbol encoding and output length/distance bounds required. Count output strings rather than assembly orders; q and alphabet restrictions affect complexity."),
    "linear-code": ("rows,columns,nnz,field_bits,representation,target_length,k,b_k", "Specify GF(2) or another fixed/encoded field; generator versus parity-check matrix; vector length, target/syndrome, distance/weight bound and widths. Count codewords, messages or error vectors explicitly."),
    "bounded-process": ("variables,places,actions,transitions,arcs,b_multiplicity,b_marking,T,T_encoding", "Explicit action/transition schemas, propositional facts or token widths, initial/goal state and unary time bound T. Plans, firing sequences and reachable states have different counts. Unbounded or binary-exponential trajectories do not inherit the default NP claim."),
}


def main():
    inventory_count=json.loads((ROOT/"inventory_summary.json").read_text(encoding="utf-8"))["source_records"]
    with (ROOT / "ranked_catalog.csv").open(encoding="utf-8", newline="") as stream:
        ranked = list(csv.DictReader(stream))
    mapping = {}

    def assign(profile, ranks, note):
        for rank in ranks:
            if rank in mapping:
                raise ValueError(f"duplicate parameter profile at rank {rank}")
            mapping[rank] = (profile, note)

    assign("cnf", [1, 2, 19, 20, 30, 31, 32, 33], "Width/repetition/negation and threshold restrictions are per variant; MaxSAT adds satisfied-clause threshold, weighted partial MaxSAT adds hard/soft partition, weight bits and B.")
    assign("graph", [3,4,7,8,9,13,14,18,21,22,23,25,56,57,60,61,62,63,64,65,66,67], "Specify cardinality bound, fixed/input colors, lists/precoloring, terminal pairs or width bound as applicable; labeled versus orbit witnesses must agree with PROBLEMS.md. For tree/path decompositions require a polynomial bounded canonical certificate before counting.")
    assign("graph-deletion", [44,45,46,47], "Undirected forest, directed DAG, directed arc-DAG and bipartite residual predicates respectively. Signed at-most k, all subsets rather than minimum/minimal ones. Arc slots use canonical input-arc order. See GRAPH_DELETION.md.")
    assign("clique-partition", [49], "All unordered clique partitions of size <= signed k; canonical restricted-growth labels; complements correspond to explicitly normalized coloring. See CLIQUE_PARTITIONS.md.")
    assign("long-walk", [51,52], "Length is in vertices. Nonempty undirected paths or simple cycles, canonical reversal/rotation, all lengths >= signed k. Empty Hamiltonian paths have a separate singleton bridge. See LONG_WALKS.md.")
    assign("edge-clique-cover", [48], "Edge-clique families and certificate lengths must be fixed before a counting reduction. P88 supplies an optimization donor, not an automatic bijection.")
    assign("biclique", [50], "Balanced biclique; side orientation, disjointness and boundary policies still need an executable witness specification.")
    assign("list-coloring", [39], "Explicit list entries and empty lists; labeled colors remove any implicit palette quotient. See GRAPH_MAPS.md.")
    assign("precoloring", [40], "Record fixed color labels and their vertex IDs; do not count precolorings themselves as alternative certificates. See GRAPH_MAPS.md.")
    assign("weighted-graph", [5,24,53,54,55,58,59], "TSP: complete symmetric unsigned integer matrix, b_w-bit weights and budget B of b_B bits; tours modulo rotation/reversal. Asymmetric TSP retains orientation. Steiner witnesses are edge-set trees; routing adds vehicle/demand/capacity fields; cuts add terminal sets/pairs.")
    assign("integer-linear", [6,35,36], "Binary ILP and pseudo-Boolean use Boolean variable vectors; QUBO records both quadratic and linear coefficient widths and sparse/dense shape.")
    assign("set-system", [10,11,12,26,27,76], "Exact cover/packing/cover/hitting use distinct predicates. Packing retains indexed equal/empty rows; X3C has distinct three-element rows and a universe divisible by three. See SET_MATCHING.md. Costed partitioning adds per-set cost widths and budget.")
    assign("three-dimensional-matching", [28,29], "Distinct triples; rectangular threshold versus balanced perfect matching, with full membership vectors. See SET_MATCHING.md.")
    assign("numeric-items", [15,16,17,68,69,71], "Subset-sum target equality, knapsack capacity and profit, partition complementary-side quotient, 3-partition triple/sum promises, bin count/capacity and multidimensional capacities are separate fields.")
    assign("circuit", [34], "Count designated input bits only, not arbitrary encodings of intermediate gate evaluations.")
    assign("constraint", [37,38,87], "Binary CSP arity<=2; timetabling still needs its precise finite schema, conflict graph, room/slot counts and capacities frozen.")
    assign("two-graphs", [41,42,43], "Pattern G maps into host H; both share an explicit direction flag. Count full labeled maps/embeddings, not image sets. Exact incoming emits DAGs; undirected-only restrictions need separate evidence. See GRAPH_MAPS.md.")
    assign("assignment", [72,73,74,75,77], "Generalized assignment job-machine resources; location/median/center facility-client dimensions and p; quadratic assignment two n-by-n cost matrices and n-permutation witnesses.")
    assign("schedule", list(range(78,87)), "Machine count is fixed only for rank78; flow-shop requires >=3; unit-time and precedence assumptions are part of the instance variant. Every processing/deadline/weight/budget field has its own width.")
    assign("geometry", [70], "Integer-sided axis-aligned rectangle packing, integer bounded placement, no rotation; exact complexity/certificate restriction remains Q pending.")
    assign("board", [88,89,90,91,92], "Latin square order n; Sudoku block order b and board b^2 by b^2; nonogram run sequences; Minesweeper clue/mine rules; tiling tile set and explicit rectangle boundary conditions.")
    assign("strings", [93,94,95,96], "SCS/superstring output length, LCS lower bound, closest-string equal length and Hamming radius; alphabet and variable q explicit.")
    assign("linear-code", [97,98], "Nearest codeword specifies generator/parity-check input; syndrome decoding He=s counts error vectors with bounded Hamming weight.")
    assign("bounded-process", [99,100], "Unary step bound required; specify padding/early termination and canonical action/firing sequence witnesses before counting.")
    if set(mapping) != set(range(1,101)):
        raise ValueError(f"missing profiles: {set(range(1,101))-set(mapping)}")
    implemented=set(json.loads((ROOT/"reductions.json").read_text(encoding="utf-8"))["frontier"].get("implemented_problem_ids",[r["id"] for r in ranked[:25]]))
    records = []
    for row in ranked:
        profile, note = mapping[int(row["rank"])]
        records.append({"rank": int(row["rank"]), "id": row["id"], "profile": profile,
                        "required_parameters": PROFILES[profile][0].split(","), "specialization": note,
                        "schema_status": "executable" if row["id"] in implemented else "documented_requirements_not_executable_schema"})
    data = {"schema_version": 1, "profiles": {k: {"fields": fields.split(","), "meaning": meaning}
                                               for k, (fields, meaning) in PROFILES.items()},
            "ranked": records, "broad_inventory_schema_status": "source_only_variant_and_parameter_audit_pending"}
    (ROOT / "parameters.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    lines = ["# Parameters and bit encodings", "",
             "Use capital **K** for the growing reduction square and **k** for SAT clause width. General CNF-SAT has unbounded width; k-SAT is a bounded-width restriction. Record n,m,k and L rather than silently replacing L by km. The declared variable universe includes unused variables.", "",
             f"All 100 ranked problems have a profile and specialization below. These are required encoding fields, not invented values for instances or claims of implemented solvers. The additional {inventory_count-100} source entries remain outside this ranked parameter table; exact variant audits and separate documentation are recorded in the inventory. [Machine-readable profiles](parameters.json).", "",
             "## Implemented representations", "",
             "| Domain | Explicit fields | Witness convention |", "|---|---|---|",
             "| CNF / <=3-CNF | n,m,maximum actual k, optional k_bound,L; signed literal IDs | Full n-bit assignments; empty conjunction true, empty clause false. |",
             "| Directed HC | n_v,m_a; loop-free simple labeled graph | Root at vertex 0; retain orientation; n_v>=2. |",
             "| Undirected HC | n_v,m_e; loop-free simple labeled graph | Root 0 and second vertex < last; quotient reversal; n_v>=3. |",
             "| TSP | n_v,m_e=n_v(n_v-1)/2,b_w,B,b_B; complete symmetric unsigned matrix | Same canonical undirected tours with cost<=B. Weights <2^b_w and B<2^b_B validated. |", "",
             "| Binary ILP | n,m,nnz,b_A,b_rhs; dense signed two's-complement matrix and RHS | Full n-bit vector x, Ax<=rhs; negative coefficients, zero rows/columns allowed. Payload n*m*b_A+m*b_rhs. |",
             "| Vertex cover / independent set / clique | n_v,m_e,k,b_k,kind | Full membership vector; cover size<=k, other two size>=k; k signed, may be outside [0,n_v]. |",
             "| Exact cover | u,t,I,s_max,n_empty,f_max; identifier widths | Indexed row-subset vector; equal sets remain distinct and empty sets are free choices. Each element covered exactly once. |", "",
             "| Set cover / hitting set | u,t,I,s_max,n_empty,f_max,k,b_k; signed bound | Cover selects indexed sets; hitting selects universe elements. Count all selections of size<=k; zero dimensions and empty/equal sets retained. |", "",
             "| List / precoloring | n_v,m_e,k=3; explicit allowed lists or partial fixed labeled colors | Full color vectors; empty lists and conflicting partial colors are valid NO inputs. |",
             "| Graph maps / embeddings | n_G,m_G,n_H,m_H,directed,loops=false,injective,induced,count_images=false; vertex ID widths | Full labeled G-to-H tuples. Both graphs share direction. Exact incoming construction emits DAGs; compact undirected construction has known factorial fibers. [Scope](GRAPH_MAPS.md). |", "",
             "Integer payload is distinct from object count: the TSP weight/budget payload is m_e*b_w+b_B bits, excluding headers. A cost addition/comparison depends on b_w+log n_v and b_B. Exact vertex/edge/variable formulas never by themselves certify bit complexity. Graph IDs need log n_v bits; SAT literal IDs need log(n+1) plus a sign. Python integers are unbounded, but the instance validators enforce declared widths.", "",
             "| Set packing / X3C | Explicit u,t,I, column frequencies and row IDs; packing k and signed b_k; X3C uniformity=3 and distinct rows | Indexed equal and empty rows survive packing. X3C selects exactly u/3 rows. [Conventions](SET_MATCHING.md). |",
             "| Three-dimensional matching | n_X,n_Y,n_Z,t,I=3t,k,b_k,per-part ID widths and coordinate payload | Distinct input triples, full membership vectors; general rectangular threshold and balanced perfect variants separate. [Conventions](SET_MATCHING.md). |", "",
             "## Profiles", ""]
    for key, (fields, meaning) in PROFILES.items():
        lines += ["### " + key, "", "Required fields: `" + fields + "`.", "", meaning, ""]
    lines += ["## Constraint family representations", "",
              "| Domain | Exact executable fields and witness convention |", "|---|---|",
              "| Pseudo-Boolean SAT | n, m, nnz, equality/lower-bound counts, b_A, b_rhs; dense matrix, explicit <=/>=/= tags and signed two's-complement widths. Full Boolean vectors. |",
              "| QUBO threshold | n, q nonzero unordered pairs, nnz_linear, signed b_A, constant and b_constant, budget B and b_B; integer and coordinate payload bits separately. Full vectors satisfying the threshold, including nonoptimal ones. |",
              "| Finite / binary CSP | Explicit domain label lists; n, domain_sizes, D=sum sizes, c, r_max, T allowed rows, I scope occurrences, table_entries, per-domain value_bits, domain/table payload bits. Full label tuples; binary means arity<=2 after repeated-scope normalization. |", "",
              "Every emitted parameter is checked against the [constraint-family formulas](CONSTRAINT_FAMILY.md). Explicit tables and binary-encoded succinct predicates are different representations.", ""]
    lines += ["## Every ranked entry", "", "| Rank / ID | Profile | Specialization |", "|---|---|---|"]
    for r in records:
        lines.append(f"| {r['rank']} / `{r['id']}` | [{r['profile']}](#{r['profile']}) | {r['specialization']} |")
    (ROOT / "PARAMETERS.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {len(records)} problem parameter records and {len(PROFILES)} profiles")


if __name__ == "__main__":
    main()
