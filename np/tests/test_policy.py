import copy
import unittest

from np.frontier import Candidate, Polynomial, dominance_certificate, pareto_frontier
from np.registry import build_reduction, expansion_gate, registry


class ParsimonyGateTests(unittest.TestCase):
    def test_registered_builders_run_and_match_their_contracts(self):
        from np.graphs import Graph, brute_cycles, cycles
        from np.model import CNF
        from np.oracles import brute_models
        from np.solvers import models
        from np.tsp import TSP, tours,brute_tours
        from np.rubin import HamiltonianPath,brute_paths
        from np.verify import audit_witnesses
        from np.tests.test_classic import classic_examples,witnesses
        examples = {"sat": CNF(3, ((1, 2, 3),)), "3sat": CNF(3, ((1, 2, 3),)),
                    "directed-hamiltonian-cycle": Graph(3, ((0, 1), (1, 2), (2, 0))),
                    "undirected-hamiltonian-cycle": Graph(3, ((0, 1), (1, 2), (2, 0)), False)}
        examples["directed-hamiltonian-path"] = HamiltonianPath(Graph(2,((0,1),(1,0))))
        examples["undirected-hamiltonian-path"] = HamiltonianPath(Graph(2,((0,1),),False))
        examples["tsp"]=TSP(((0,1,1),(1,0,1),(1,1,0)),3,1,2)
        examples.update(classic_examples())
        from np.tests.test_k25 import examples as k25_examples
        examples={**k25_examples(),**examples}
        for entry in registry()["implementations"]:
            result = build_reduction(entry["id"], examples[entry["source"]])
            source = brute_paths(result.source) if isinstance(result.source,HamiltonianPath) else witnesses(result.source,oracle=True)
            target = witnesses(result.target)
            audit_witnesses(result, source, target)
        with self.assertRaises(ValueError):
            build_reduction("missing", examples["sat"])

    def test_current_square_passes_and_next_square_has_explicit_missing_work(self):
        self.assertTrue(expansion_gate(12)["parsimony_passed"])
        gate = expansion_gate(13)
        self.assertFalse(gate["parsimony_passed"])
        self.assertEqual(len(gate["blocked_cells"]), 12)
        self.assertTrue(gate['count_recovery_passed'])
        self.assertTrue(gate['exact_variant_parsimony_passed'])
        self.assertEqual(gate["active_k_unchanged"], registry()["frontier"]["implemented_k"])

    def test_factor_unreviewed_composition_and_obstruction_never_bypass_gate(self):
        for field, value in (("counting", "factor"), ("counting", "projected"),
                             ("counting", "impossible"), ("direct", False),
                             ("counting_tests_passed", False), ("witness_argument_recorded", False)):
            data = copy.deepcopy(registry())
            entry = next(r for r in data["implementations"] if r["id"] == "R02P")
            entry[field] = value
            self.assertFalse(expansion_gate(2, data=data)["parsimony_passed"])


class FrontierTests(unittest.TestCase):
    def candidate(self, name, terms, counting="bijective", second=None):
        objectives = (("emitted_objects", Polynomial(tuple(terms))),)
        if second is not None:
            objectives += (("workspace_words", Polynomial(tuple(second))),)
        return Candidate(name, "A", "B", counting, "independent nonnegative n,m", objectives)

    def test_discards_strictly_dominated_formula_and_records_proof(self):
        better = self.candidate("4n+3m", [(1, 0, 4), (0, 1, 3)])
        worse = self.candidate("5n+4m", [(1, 0, 5), (0, 1, 4)])
        kept, proofs = pareto_frontier([worse, better])
        self.assertEqual([x.id for x in kept], [better.id])
        self.assertEqual(proofs[0]["worse"], worse.id)
        self.assertIsNone(dominance_certificate(worse, better))

    def test_retains_crossing_costs_and_separate_counting_contracts(self):
        first = self.candidate("4m+3n", [(0, 1, 4), (1, 0, 3)])
        second = self.candidate("2n2+m", [(2, 0, 2), (0, 1, 1)])
        kept, proofs = pareto_frontier([first, second])
        self.assertEqual(len(kept), 2)
        self.assertFalse(proofs)
        self.assertGreater(first.objectives[0][1].evaluate(2, 1), second.objectives[0][1].evaluate(2, 1))
        self.assertLess(first.objectives[0][1].evaluate(3, 1), second.objectives[0][1].evaluate(3, 1))
        cheap_decision = self.candidate("cheap-decision", [], counting="decision_only")
        self.assertIsNone(dominance_certificate(cheap_decision, first))

    def test_retains_time_space_tradeoffs_and_equal_size_alternatives(self):
        a = self.candidate("a", [(1, 0, 1)], second=[(1, 0, 3)])
        b = self.candidate("b", [(1, 0, 3)], second=[(1, 0, 1)])
        self.assertEqual(len(pareto_frontier([a, b])[0]), 2)
        a2 = self.candidate("same-size-different-structure", [(1, 0, 1)], second=[(1, 0, 3)])
        self.assertIsNone(dominance_certificate(a, a2))


if __name__ == "__main__":
    unittest.main()
