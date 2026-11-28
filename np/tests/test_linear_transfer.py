import unittest
from dataclasses import replace
from itertools import product
from np.classic import BinaryILP,ilp_to_cnf,brute_witnesses
from np.linear_transfer import LinearModule,RowReason
from np.model import CNF
from np.solvers import models
from np.structural import models_with_structure,StructuralStats


class LinearTransferTests(unittest.TestCase):
    def test_all_partial_assignments_and_independent_clause_validity(self):
        for row in product(range(-2,3),repeat=3):
            for rhs in range(-2,3):
                if rhs<sum(min(0,a) for a in row):continue
                p=BinaryILP(3,(row,),(rhs,),3,3);r=ilp_to_cnf(p);module=LinearModule(r,r.target)
                valid=list(brute_witnesses(p))
                for partial in product((None,False,True),repeat=3):
                    assigned={i+1:b for i,b in enumerate(partial) if b is not None}
                    for reason in module.reasons(assigned):
                        self.assertTrue(module.verify_reason(reason))
                        # Here mapping is identity and clauses only use source bits.
                        self.assertTrue(all(any(w[abs(x)-1]==(x>0) for x in reason.clause) for w in valid))
                        self.assertFalse(module.verify_reason(replace(reason,clause=reason.clause+(999,))))

    def test_count_safe_host_renaming_extra_constraints_and_periodic_schedule(self):
        p=BinaryILP(4,((2,2,2,2),(-1,-1,0,0)),(3,-1),3,3);r=ilp_to_cnf(p)
        mapping={i:(-i if i%2 else i) for i in range(1,r.target.nvars+1)}
        clauses=tuple(tuple(mapping[abs(x)]*(1 if x>0 else -1) for x in c) for c in r.target.clauses)
        host=CNF(r.target.nvars+1,tuple(reversed(clauses))+((mapping[1],mapping[2]),))
        module=LinearModule(r,host,literal_map=mapping)
        expected=set(models(host));self.assertEqual(len(expected),4)
        for interval in (1,3,8,32):
            stats=StructuralStats();actual=list(models_with_structure(host,(module,),check_every=interval,stats=stats))
            self.assertEqual(len(actual),len(set(actual)));self.assertEqual(set(actual),expected)
        with self.assertRaises(ValueError):LinearModule(r,CNF(host.nvars,()),literal_map=mapping)
        with self.assertRaises(ValueError):LinearModule(replace(r,target=CNF(r.target.nvars,())),host,literal_map=mapping)
        self.assertFalse(module.verify_reason(RowReason(0,(1,1),())))
        self.assertFalse(module.verify_reason(RowReason(0,(1,),())))


if __name__=='__main__':unittest.main()
