import copy
import json
import unittest
from dataclasses import replace

from np.graphs import Graph,brute_cycles,cycles
from np.hamiltonian import cnf_to_directed_cycle,cnf_to_undirected_cycle,directed_to_undirected
from np.model import CNF
from np.oracles import brute_models
from np.registry import registry,expansion_gate
from np.routing import (approved_fallback,build_path,build_route,candidate_paths,
                        compose_reductions,route_coverage,route_registry)
from np.rubin import HamiltonianPath,brute_paths
from np.tests.test_hamiltonian import all_graphs
from np.tsp import TSP,brute_tours,tours
from np.verify import audit_witnesses


class RoutingTests(unittest.TestCase):
    def test_composed_maps_and_endpoint_counts_in_graph_domain(self):
        for source in (CNF(0,()),CNF(0,((),)),CNF(1,()),CNF(2,()),
                       CNF(2,((1,2),)),CNF(3,((1,2,3),)),CNF(4,((1,2,3,4),))):
            for identifier in ("CREF-sat-dhc-uhc","CREF-sat-3sat-dhc-uhc"):
                result=build_route(identifier,source)
                self.assertFalse(result.metadata["direct"])
                audit_witnesses(result,brute_models(source),cycles(result.target))
                json.dumps(result.metadata)

    def test_approved_tsp_routes_endpoint_count_oracles_at_explicit_bounds(self):
        for identifier in ("C01-sat-tsp","C02-3sat-tsp"):
            for source in (CNF(0,()),CNF(0,((),))):
                result=build_route(identifier,source)
                audit_witnesses(result,brute_models(source),brute_tours(result.target))
        graphs=[g for n in range(3) for g in all_graphs(n)]
        graphs.append(Graph(3,((0,1),(1,2),(2,0))))
        for source in graphs:
            result=build_route("C03-dhc-tsp",source)
            actual=list(tours(result.target))
            self.assertEqual(set(actual),set(brute_tours(result.target)))
            audit_witnesses(result,brute_cycles(source),actual)

    def test_tsp_route_closed_forms_on_nontrivial_instances_without_claiming_large_counts(self):
        for source in (CNF(1,()),CNF(2,((1,2),)),CNF(4,((1,2,3,4),))):
            result=build_route("C01-sat-tsp",source)
            for witness in brute_models(source):
                target=result.encode(witness)
                self.assertTrue(result.target.accepts(target))
                self.assertEqual(result.decode(target),witness)

    def test_nonparsimonious_edge_is_not_promoted_by_composition(self):
        source=CNF(4,((1,2,3,4),))
        result=build_path("sat",["R02D","H03-3sat"],source)
        self.assertEqual(result.counting,"decision_only")
        self.assertIsNone(result.encode)
        evidence=audit_witnesses(result,brute_models(source),cycles(result.target))
        self.assertEqual((evidence.source_count,evidence.target_count),(15,24))

    def test_unmatched_instances_ids_sizes_and_invalid_witnesses_fail(self):
        first=cnf_to_directed_cycle(CNF(1,()))
        wrong=directed_to_undirected(Graph(first.target.nvertices,()))
        with self.assertRaises(ValueError):compose_reductions([first,wrong])
        second=directed_to_undirected(first.target)
        with self.assertRaises(ValueError):compose_reductions([first,replace(second,source_id="sat")])
        with self.assertRaises(AssertionError):
            compose_reductions([replace(first,predicted_size=first.source.size),second])
        result=compose_reductions([first,second])
        with self.assertRaises(ValueError):result.encode(())
        with self.assertRaises(ValueError):result.decode(())
        with self.assertRaises(ValueError):compose_reductions([])
        with self.assertRaises(ValueError):build_path("sat",["missing"],first.source)
        with self.assertRaises(ValueError):build_route("missing",first.source)

    def test_generic_identities_are_checked_for_implemented_relations(self):
        for budget in range(8):
            source=TSP(((0,1,2),(1,0,1),(2,1,0)),budget,2,3)
            result=build_path("tsp",[],source)
            audit_witnesses(result,brute_tours(source),tours(result.target))
        with self.assertRaises(ValueError):build_path("unknown",[],CNF(0,()))
        with self.assertRaises(ValueError):build_path("3sat",[],CNF(4,((1,2,3,4),)))

    def test_route_discovery_is_bounded_and_not_a_cheapest_path_claim(self):
        result=candidate_paths("sat","undirected-hamiltonian-cycle")
        self.assertIn(["H06-sat"],result["paths"])
        self.assertIn(["H03-sat","H02"],result["paths"])
        self.assertIn(["T01-sat"],candidate_paths("tsp","sat")["paths"])
        self.assertIn(["T01-sat","L01-sat"],candidate_paths("tsp","binary-ilp")["paths"])
        self.assertTrue(candidate_paths("sat","undirected-hamiltonian-cycle",limit=1)["truncated"])
        with self.assertRaises(ValueError):candidate_paths("sat","sat",max_hops=-1)

    def test_reviewed_composition_coverage_and_unchanged_active_square(self):
        report=route_coverage(5)
        self.assertEqual((report["parsimony_covered_cells"],report["composed_fallback_cells"],
                          report["generic_identity_cells"]),(25,5,1))
        gate=expansion_gate(5)
        self.assertEqual(len(gate["blocked_cells"]),0)
        self.assertEqual(gate["active_k_unchanged"],registry()["frontier"]["implemented_k"])
        self.assertTrue(expansion_gate(4)["parsimony_passed"])

    def test_unreviewed_or_count_unsafe_routes_cannot_enter_gate(self):
        record=route_registry()["routes"][0]
        self.assertTrue(approved_fallback(record,registry()))
        for key,value in (("counting","decision_only"),("review_scope","global_best_proved"),
                          ("witness_argument_recorded",False),("closed_form",{}),
                          ("steps",["H05","H06-sat"]),("steps",["R02D","H03-3sat","H02","H05"])):
            changed=copy.deepcopy(record)
            changed[key]=value
            self.assertFalse(approved_fallback(changed,registry()))
        data=copy.deepcopy(registry())
        edge=next(r for r in data["implementations"] if r["id"]=="H06-sat")
        edge["counting_tests_passed"]=False
        self.assertFalse(approved_fallback(record,data))

    def test_exact_cost_penalty_of_unnecessary_3sat_detour(self):
        for source in (CNF(2,((1,2),)),CNF(4,((1,2,3,4),)),CNF(2,((1,2,1,2),))):
            direct=cnf_to_undirected_cycle(source)
            composed=build_route("CREF-sat-3sat-dhc-uhc",source)
            excess=sum(max(len(c)-3,0) for c in source.clauses)
            self.assertEqual(composed.target.nvertices-direct.target.nvertices,477*excess)
            self.assertEqual(len(composed.target.edges)-len(direct.target.edges),648*excess)

    def test_high_degree_h07_compositions_use_the_compact_stage(self):
        source = Graph(5, tuple((u, v) for u in range(5) for v in range(u+1, 5)), False)
        routes = [row for row in route_registry()["routes"] if row["steps"][:1] == ["H07"]]
        self.assertTrue({"directed-hamiltonian-path", "undirected-hamiltonian-path",
                         "st-directed-hamiltonian-path", "longest-path"} <= {row["target"] for row in routes})
        source_cycles = list(brute_cycles(source))
        self.assertEqual(len(source_cycles), 12)
        for row in routes:
            with self.subTest(route=row["id"]):
                result = build_route(row["id"], source)
                self.assertEqual(result.counting, "bijective")
                encoded = [result.encode(cycle) for cycle in source_cycles]
                self.assertEqual(len(set(encoded)), len(source_cycles))
                self.assertTrue(all(result.target.accepts(witness) for witness in encoded))
                self.assertEqual([result.decode(witness) for witness in encoded], source_cycles)

    def test_published_path_gadget_reuses_backbone_to_reach_sat(self):
        source=HamiltonianPath(Graph(2,((0,1),),False))
        result=build_path("undirected-hamiltonian-path",["RB01-uhp","H07","H01-dhc-sat"],source)
        audit_witnesses(result,brute_paths(source),brute_models(result.target))

    def test_new_tsp_outgoing_fallbacks_counted_at_tiny_vacuous_budget_bounds(self):
        for n in (0,1,2,3):
            source=TSP(tuple(tuple(0 if u==v else 1 for v in range(n)) for u in range(n)),n,1,max(1,n.bit_length()))
            for identifier in ("C04-tsp-dhc","C05-tsp-uhc"):
                result=build_route(identifier,source)
                audit_witnesses(result,brute_tours(source),cycles(result.target))


if __name__=="__main__":unittest.main()
