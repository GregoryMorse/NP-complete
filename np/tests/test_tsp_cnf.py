import itertools as it
import unittest

from np.formulas import entry_for_reduction,evaluate_formula,formula_spec,predict_parameters
from np.model import CNF
from np.solvers import models,solve
from np.tsp import TSP,tsp_to_cnf,brute_tours
from np.verify import audit_witnesses
from np.tsp_sizes import tsp_statistics


def weighted(n,weights,budget,bits,budget_bits):
    matrix=[[0]*n for _ in range(n)]
    for (u,v),weight in zip(it.combinations(range(n),2),weights):matrix[u][v]=matrix[v][u]=weight
    return TSP(tuple(tuple(row) for row in matrix),budget,bits,budget_bits)


class TSPBooleanTests(unittest.TestCase):
    def check(self,source,**options):
        reduction=tsp_to_cnf(source,**options)
        result=audit_witnesses(reduction,brute_tours(source),models(reduction.target))
        self.assertEqual(result.source_count,result.target_count)
        return reduction

    def test_all_1024_three_vertex_weight_budget_cases_both_targets(self):
        for weights in it.product(range(4),repeat=3):
            for budget in range(16):
                source=weighted(3,weights,budget,2,4)
                for three in (False,True):self.check(source,width_three=three)

    def test_all_384_four_vertex_binary_weights_and_budgets(self):
        for weights in it.product(range(2),repeat=6):
            for budget in range(6):self.check(weighted(4,weights,budget,1,3))

    def test_degree_counter_and_single_cycle_connectivity(self):
        for n in (4,5,6):
            source=weighted(n,(1,)*(n*(n-1)//2),n,1,4)
            for strategy in ("direct","counter"):
                for three in (False,True):
                    reduction=self.check(source,width_three=three,degree_encoding=strategy)
                    if n==6:
                        triangles={(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)}
                        units=tuple((variable if edge in triangles else -variable,)
                                    for edge,variable in reduction.metadata["edge_variables"].items())
                        self.assertIsNone(solve(CNF(reduction.target.nvars,reduction.target.clauses+units)))

    def test_empty_graphs_budget_boundaries_and_counter_formula(self):
        for n in range(3):self.check(weighted(n,(0,)*(n*(n-1)//2),0,1,1))
        for n in (3,4,5):
            for budget in (0,n*(2**3-1)-1,n*(2**3-1),2**8-1):
                source=weighted(n,tuple(i%8 for i in range(n*(n-1)//2)),budget,3,8)
                for strategy in ("direct","counter"):
                    reduction=self.check(source,degree_encoding=strategy)
                    self.assertEqual(reduction.metadata["arithmetic"],budget<n*7)

    def test_large_bit_width_is_linear_and_all_maps_match(self):
        previous=None
        for bits in (8,64,128):
            weight=(1 << (bits-1))+1
            source=weighted(3,(weight,)*3,3*weight,bits,bits+2)
            for strategy in ("auto","direct","counter"):
                for three in (False,True):
                    reduction=tsp_to_cnf(source,degree_encoding=strategy,width_three=three)
                    entry=entry_for_reduction(reduction)
                    self.assertEqual(reduction.target.parameters,predict_parameters(entry,source))
                    self.assertEqual(reduction.target.parameters,evaluate_formula(formula_spec(entry),entry,source))
                    witness=reduction.encode((0,1,2))
                    self.assertTrue(reduction.target.accepts(witness))
                    self.assertEqual(reduction.decode(witness),(0,1,2))
                    self.assertLess(reduction.target.nvars,20*bits+40)
                    if previous is not None and strategy=="auto" and not three:
                        self.assertEqual(reduction.target.nvars-previous[1],10*(bits-previous[0]))
            previous=(bits,tsp_to_cnf(source).target.nvars)
        source=weighted(8,(7,)*28,56,3,6)
        for three in (False,True):
            reduction=tsp_to_cnf(source,width_three=three)
            entry=entry_for_reduction(reduction)
            self.assertEqual(reduction.target.parameters,evaluate_formula(formula_spec(entry),entry,source))
            self.assertEqual(reduction.decode(reduction.encode(tuple(range(8)))),tuple(range(8)))
            self.assertEqual(reduction.metadata["degree_encoding_resolved"],"counter")

    def test_auto_selects_minimum_literal_count_among_both_implemented_forms(self):
        for n in range(3,33):
            source=weighted(n,(1,)*(n*(n-1)//2),n,1,6)
            for three in (False,True):
                automatic=tsp_statistics(source,width_three=three)
                alternatives=[tsp_statistics(source,width_three=three,degree_encoding=kind) for kind in ("direct","counter")]
                self.assertEqual(automatic["L"],min(row["L"] for row in alternatives))


if __name__=="__main__":unittest.main()
