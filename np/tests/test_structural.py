import itertools as it
import random
import unittest

from np.circuits import CircuitCNF
from np.model import CNF
from np.solvers import models,solve
from np.structural import HamiltonianModule,StructuralStats,SubtourReason,models_with_structure
from np.tsp import TSP,tsp_to_cnf,brute_tours


def complete_tsp(n):
    return TSP(tuple(tuple(0 if u==v else 1 for v in range(n)) for u in range(n)),n,1,max(1,n.bit_length()))


class StructuralTransferTests(unittest.TestCase):
    def test_every_small_subtour_reason_holds_for_all_sixty_tours(self):
        reduction=tsp_to_cnf(complete_tsp(6))
        module=HamiltonianModule(reduction,reduction.target)
        witnesses=[reduction.encode(w) for w in brute_tours(reduction.source)]
        edge_literals=dict(module.edge_literals)
        reasons=0
        for length in (3,4,5):
            for path in it.permutations(range(6),length):
                assigned={edge_literals[tuple(sorted(edge))]:True for edge in zip(path,path[1:])}
                found=list(module.reasons(assigned))
                self.assertEqual(len(found),1)
                for reason in found:
                    self.assertTrue(module.verify_reason(reason))
                    self.assertTrue(all(any(w[abs(lit)-1]==(lit>0) for lit in reason.clause) for w in witnesses))
                    self.assertEqual(sum(abs(lit) not in assigned for lit in reason.clause),1)
                    reasons+=1
        self.assertEqual(reasons,1200)
        self.assertFalse(module.verify_reason(SubtourReason((0,1,2,3,4,5),(-1,-2,-3))))
        self.assertFalse(module.verify_reason(SubtourReason((0,1,1),(-1,-2,-3))))

    def test_periodic_native_checks_preserve_full_model_sets(self):
        reduction=tsp_to_cnf(complete_tsp(6))
        expected=set(models(reduction.target))
        self.assertEqual(len(expected),60)
        module=HamiltonianModule(reduction,reduction.target)
        base_stats=StructuralStats()
        self.assertEqual(set(models_with_structure(reduction.target,stats=base_stats)),expected)
        for interval in (1,8,32):
            stats=StructuralStats()
            actual=list(models_with_structure(reduction.target,(module,),check_every=interval,stats=stats))
            self.assertEqual(set(actual),expected)
            self.assertEqual(len(actual),len(expected))
            self.assertGreater(stats.structural_calls,0)
            self.assertGreater(stats.learned_clauses,0)

    def test_signed_renaming_clause_reordering_and_extra_free_variable(self):
        reduction=tsp_to_cnf(complete_tsp(6))
        rng=random.Random(20261027)
        names=list(range(1,reduction.target.nvars+1))
        rng.shuffle(names)
        mapping={i:(name if rng.randrange(2) else -name) for i,name in enumerate(names,1)}
        clauses=[tuple(mapping[abs(lit)]*(1 if lit>0 else -1) for lit in clause)
                 for clause in reduction.target.clauses]
        rng.shuffle(clauses)
        host=CNF(reduction.target.nvars+1,tuple(clauses)+((1,-1),clauses[0]))
        module=HamiltonianModule(reduction,host,literal_map=mapping)
        expected=set(models(host))
        actual=list(models_with_structure(host,(module,),check_every=8))
        self.assertEqual(len(expected),120)
        self.assertEqual(set(actual),expected)
        self.assertEqual(len(actual),120)
        edge_literals=dict(module.edge_literals)
        assumed={abs(edge_literals[edge]):edge_literals[edge]>0 for edge in ((0,1),(1,2))}
        reason=next(module.reasons(assumed))
        self.assertTrue(module.verify_reason(reason))
        self.assertTrue(all(any(w[abs(lit)-1]==(lit>0) for lit in reason.clause) for w in expected))

    def test_degree_pattern_alone_cannot_justify_connectivity_cuts(self):
        source=complete_tsp(6)
        reduction=tsp_to_cnf(source)
        edge_variables=reduction.metadata["edge_variables"]
        circuit=CircuitCNF(15)
        for u in range(6):
            circuit.exactly_two(tuple(edge_variables[min(u,v),max(u,v)] for v in range(6) if v!=u),encoding="direct")
        degree_only=CNF(reduction.target.nvars,tuple(circuit.clauses))
        triangles={(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)}
        units=tuple((variable if edge in triangles else -variable,) for edge,variable in edge_variables.items())
        self.assertIsNotNone(solve(CNF(degree_only.nvars,degree_only.clauses+units)))
        with self.assertRaises(ValueError):HamiltonianModule(reduction,degree_only)
        bad_map={i:1 for i in range(1,reduction.target.nvars+1)}
        with self.assertRaises(ValueError):HamiltonianModule(reduction,reduction.target,literal_map=bad_map)

    def test_no_module_reduces_to_standard_dpll_and_invalid_bindings_fail(self):
        for source in (CNF(0,()),CNF(0,((),)),CNF(3,((1,2),)),CNF(3,((1,),(-1,)))):
            self.assertEqual(set(models_with_structure(source)),set(models(source)))
        reduction=tsp_to_cnf(complete_tsp(3))
        module=HamiltonianModule(reduction,reduction.target)
        with self.assertRaises(ValueError):list(models_with_structure(CNF(0,()),(module,)))
        with self.assertRaises(ValueError):list(models_with_structure(reduction.target,(module,),check_every=0))


if __name__=="__main__":unittest.main()
