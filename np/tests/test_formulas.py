"""Recorded symbolic formulas must match every implemented destination field."""

import copy
import itertools as it
import json
import math
import unittest
from collections import Counter
from pathlib import Path

from np.formulas import evaluate_formula, formula_spec, predict_parameters, split_extension_count
from np.graphs import Graph, brute_cycles
from np.hamiltonian import cycle_to_cnf
from np.model import CNF
from np.oracles import brute_models
from np.reductions import cnf_to_3cnf
from np.registry import build_reduction, registry
from np.solvers import models
from np.tests.test_hamiltonian import all_graphs
from np.verify import audit_witnesses
from np.rubin import HamiltonianPath
from np.tsp import TSP

ROOT = Path(__file__).resolve().parents[1]


class ExactFormulaTests(unittest.TestCase):
    def test_closed_normalized_color_sizes(self):
        from np.encodings.functional import statistics
        from np.families.coloring import Coloring
        from np.research.color_tables.normalized_sizes import closed_sizes

        kind = 'normalized-graph-coloring'
        for n in range(5):
            possible = tuple(it.combinations(range(n),2))
            for mask in range(1 << len(possible)):
                graph = Graph(n,tuple(e for j,e in enumerate(possible) if mask & (1 << j)),False)
                for palette in (0,1,2,3,4,5,1 << 128):
                    source = Coloring(graph,palette,(),kind)
                    for narrow in (False,True):
                        sizes,_ = statistics(source,source_id=kind,width_three=narrow)
                        self.assertEqual(closed_sizes(source,width_three=narrow),
                                         tuple(sizes[key] for key in ('n','m','L','k')))

    def test_closed_steiner_cnf_sizes(self):
        from itertools import combinations
        from np.encodings.functional import statistics
        from np.families.steiner import SteinerTree
        from np.graphs import Graph
        from np.research.steiner.closed_sizes import closed_sizes

        for n in range(5):
            possible=tuple(combinations(range(n),2))
            for mask in range(1<<len(possible)):
                edges=tuple(e for j,e in enumerate(possible) if mask & (1<<j))
                weights=tuple((u+2*v+mask)%4 for u,v in edges)
                graph=Graph(n,edges,False)
                for terminals in dict.fromkeys(((),tuple(range(n)),tuple(range(0,n,2)))):
                    for budget in {0,sum(weights)}:
                        source=SteinerTree(graph,weights,terminals,budget,2,max(1,budget.bit_length()))
                        for narrow in (False,True):
                            stats,_=statistics(source,source_id='steiner-tree',width_three=narrow)
                            self.assertEqual(closed_sizes(source,width_three=narrow),
                                             tuple(stats[key] for key in ('n','m','L','k')))

    def test_all_registered_variants_have_current_complete_symbolic_records(self):
        data = json.loads((ROOT / "reduction_formulas.json").read_text(encoding="utf-8"))
        registered = registry()
        expected = [formula_spec(r) for r in registered["implementations"]]
        self.assertEqual(data["records"],expected)
        selected = registered["frontier"]["implemented_problem_ids"]
        self.assertEqual(data["selected_problem_ids"], selected)
        self.assertEqual(data["square_k"], len(selected))
        self.assertEqual([(cell["source"], cell["target"]) for cell in data["cells"]],
                         list(it.product(selected, repeat=2)))
        from np.testing.fixtures import examples
        schemas={identifier:instance.parameters for identifier,instance in examples().items()}
        for cell in data['cells']:
            if cell['generic_identity']:
                self.assertEqual(cell['identity_parameter_map'],{key:key+'_s' for key in schemas[cell['source']]})
        self.assertTrue(all(cell["bijective"] or cell["composed_bijective"] or cell["generic_identity"] or cell['constant_factor'] or cell['count_recovery_routes'] for cell in data["cells"]))
        self.assertTrue(all("decision_alternative_status" in cell for cell in data["cells"]))

    def test_every_parameter_including_width_and_bits_against_emitted_instances(self):
        cnfs = [CNF(0,()),CNF(0,((),)),CNF(4,()),CNF(4,((1,2,3,4),)),
                CNF(3,((1,1,-1),(2,),())),CNF(3,((1,2,3),))]
        directed = [g for n in range(4) for g in all_graphs(n)]
        undirected = [g for n in range(4) for g in all_graphs(n,False)]
        undirected += [Graph(n,tuple((u,v) for u in range(n) for v in range(u+1,n)),False) for n in (4,5,6)]
        samples = {"sat":cnfs,"3sat":[f for f in cnfs if f.is_3cnf],
                   "directed-hamiltonian-cycle":directed,"undirected-hamiltonian-cycle":undirected}
        samples["directed-hamiltonian-path"] = [HamiltonianPath(g) for g in directed]
        samples["undirected-hamiltonian-path"] = [HamiltonianPath(g) for g in undirected]
        samples["tsp"]=[TSP(tuple(tuple(0 if u==v else (u+v)%4 for v in range(n)) for u in range(n)),
                            budget,2,8) for n in (0,1,2,3,4,6) for budget in (0,255)]
        from np.tests.test_classic import classic_examples
        samples.update({k:[v] for k,v in classic_examples().items()})
        from np.tests.test_k25 import examples as k25_examples
        samples={**{k:[v] for k,v in k25_examples().items()},**samples}
        for entry in registry()["implementations"]:
            for source in samples[entry["source"]]:
                reduction = build_reduction(entry["id"],source)
                measured = reduction.target.parameters
                self.assertEqual(predict_parameters(entry,source),measured)
                self.assertEqual(evaluate_formula(formula_spec(entry),entry,source),measured)
                self.assertEqual(set(formula_spec(entry)["cases"][0]["destination"]),set(measured))

    def test_equal_n_m_k_L_need_not_determine_output_without_histogram(self):
        first = CNF(6,tuple(tuple(range(1,w+1)) for w in (1,5,6)))
        second = CNF(6,tuple(tuple(range(1,w+1)) for w in (2,4,6)))
        self.assertEqual(first.parameters,second.parameters)
        self.assertEqual(cnf_to_3cnf(first).target.nvars,11)
        self.assertEqual(cnf_to_3cnf(second).target.nvars,10)

    def test_formula_corruption_and_nonarithmetic_calls_are_detected(self):
        entry = next(r for r in registry()["implementations"] if r["id"] == "R02P")
        source = CNF(4,((1,2,3,4),))
        spec = copy.deepcopy(formula_spec(entry))
        spec["cases"][0]["destination"]["m"] += "+1"
        self.assertNotEqual(evaluate_formula(spec,entry,source),predict_parameters(entry,source))
        spec["cases"][0]["destination"]["m"] = "arbitrary_function(1)"
        with self.assertRaises(ValueError):
            evaluate_formula(spec,entry,source)

    def test_nonparsimonious_hc_encodings_both_domains_both_widths(self):
        for directed in (True,False):
            for n in range(4):
                for graph in all_graphs(n,directed):
                    for three in (True,False):
                        roots = (False,) if directed else (True,False)
                        for root in roots:
                            reduction = cycle_to_cnf(graph,root=root,canonical_orientation=False,width_three=three)
                            source = list(brute_cycles(graph))
                            result = audit_witnesses(reduction,source,brute_models(reduction.target))
                            factor = n if directed else 2 if root else 2*n
                            self.assertEqual(result.target_count,factor*len(source))

    def test_exact_R02D_matrix_fibers(self):
        for width in range(4,8):
            clause = tuple((1 if i % 2 else -1)*i for i in range(1,width+1))
            problem = CNF(width,(clause,))
            reduction = cnf_to_3cnf(problem,parsimonious=False)
            fibers = Counter(reduction.decode(w) for w in models(reduction.target))
            for bits in it.product((False,True),repeat=width):
                self.assertEqual(split_extension_count(clause,bits),fibers[bits])
        problem = CNF(5,((1,2,3,4),(-1,2,3,4,5)))
        reduction = cnf_to_3cnf(problem,parsimonious=False)
        fibers = Counter(reduction.decode(w) for w in models(reduction.target))
        for bits in it.product((False,True),repeat=5):
            self.assertEqual(math.prod(split_extension_count(c,bits) for c in problem.clauses),fibers[bits])


if __name__ == "__main__":
    unittest.main()
