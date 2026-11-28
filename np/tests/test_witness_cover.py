import copy
from itertools import combinations,product
import json
from pathlib import Path
import unittest

from np.circuits import CircuitCNF
from np.model import CNF
from np.optimality.spec import CNFSpec,clause_universe,fibers
from np.optimality.exact import verify_certificate
from np.optimality.witness_cover import FeasibleCover,certify_exclusion,replay


ROOT=Path(__file__).resolve().parents[1]


class WitnessCoverTests(unittest.TestCase):
    def test_tiny_catalogues_against_complete_subset_enumeration(self):
        checked=0
        for truth in product((False,True),repeat=2):
            for h,q in ((0,1),(1,1),(1,2)):
                spec=CNFSpec(1,h,1,truth,'decision' if q==1 else 'uniform',q)
                pool=tuple(clause_universe(spec))
                for M,L in ((0,0),(1,0),(1,1),(2,1),(2,2)):
                    feasible=False
                    for count in range(M+1):
                        for rows in combinations(pool,count):
                            if sum(map(len,rows))>L:continue
                            counts=fibers(spec,rows)
                            if all(c>=q if wanted else c==0 for wanted,c in zip(truth,counts)):
                                feasible=True;break
                        if feasible:break
                    if feasible:
                        with self.assertRaises(FeasibleCover):certify_exclusion(spec,M,max_literals=L)
                    else:
                        certificate=certify_exclusion(spec,M,max_literals=L)
                        self.assertTrue(replay(spec,json.loads(json.dumps(certificate))))
                    checked+=1
        self.assertEqual(checked,60)

    def test_all_saved_full_adder_certificates_replay(self):
        paths=sorted((ROOT/'results/optimality/circuits/full_adder').glob('*.json'))
        self.assertEqual(len(paths),4)
        for path in paths:
            saved=json.loads(path.read_text(encoding='utf-8'))
            self.assertTrue(replay(CNFSpec(**saved['specification']),saved))
            self.assertTrue(verify_certificate(saved))
            self.assertFalse(saved['global_reduction_optimality'])
            self.assertIsNone(saved['upper_fiber_bound'])

    def test_forged_branches_worlds_budgets_and_contracts_are_rejected(self):
        path=ROOT/'results/optimality/circuits/full_adder/m9-n6.json'
        saved=json.loads(path.read_text(encoding='utf-8'));spec=CNFSpec(**saved['specification'])
        mutations=[lambda c:c['trace'][1].pop(),
            lambda c:c['trace'][1][0][0].__setitem__(0,1),
            lambda c:c.__setitem__('trace',['obstruction',0]),
            lambda c:c.__setitem__('trace',['cover',['exhausted']]),
            lambda c:c.__setitem__('trace',[]),
            lambda c:c.__setitem__('max_clauses',10),
            lambda c:c.__setitem__('minimum_models_per_positive_fiber',2),
            lambda c:c.__setitem__('upper_fiber_bound',1),
            lambda c:c['specification']['relation'].__setitem__(0,False),
            lambda c:c.__setitem__('specification_sha256','0'*64)]
        for mutate in mutations:
            changed=copy.deepcopy(saved);mutate(changed)
            with self.assertRaises(ValueError):replay(spec,changed)

    def test_incomplete_discovery_never_returns_a_certificate(self):
        saved=json.loads((ROOT/'results/optimality/circuits/full_adder/m9-n6.json').read_text(encoding='utf-8'))
        spec=CNFSpec(**saved['specification'])
        with self.assertRaises(TimeoutError):certify_exclusion(spec,9,max_nodes=1)
        for kwargs in ({'slots':True},{'slots':-1},{'slots':1,'max_literals':True},{'slots':1,'max_nodes':0}):
            with self.assertRaises(ValueError):certify_exclusion(spec,**kwargs)

    def test_joint_cell_all_signed_alias_profiles_counts_and_both_inverses(self):
        profiles=source_worlds=target_worlds=0
        for n in (1,2,3):
            literals=tuple(range(1,n+1))+tuple(range(-n,0))
            for a,b,c in product(literals,repeat=3):
                circuit=CircuitCNF(n,constant=False)
                out,carry=circuit.full_adder(a,b,c);target=circuit.finish()
                self.assertEqual((target.nvars,len(target.clauses),target.size.literals),(n+3,10,30))
                self.assertEqual((out,carry),(n+2,n+3))
                images=set()
                for w in product((False,True),repeat=n):
                    image=circuit.evaluate(w);self.assertTrue(target.accepts(image));self.assertEqual(image[:n],w)
                    total=sum(w[abs(lit)-1]==(lit>0) for lit in (a,b,c))
                    self.assertEqual((image[out-1],image[carry-1]),(bool(total%2),bool(total//2)))
                    self.assertEqual(image[n],(w[abs(b)-1]==(b>0))!=(w[abs(c)-1]==(c>0)))
                    images.add(image);source_worlds+=1
                for division in (False,True):
                    f=CNF(target.nvars+division,target.clauses);models=set()
                    for w in product((False,True),repeat=f.nvars):
                        target_worlds+=1
                        if f.accepts(w):
                            self.assertEqual(circuit.evaluate(w[:n]),w[:n+3])
                            if division:self.assertEqual(circuit.evaluate(w[:n])+(w[-1],),w)
                            models.add(w)
                    expected={image+(tag,) for image in images for tag in (False,True)} if division else images
                    self.assertEqual(models,expected)
                    self.assertEqual(len(models),(2**n)*(2 if division else 1))
                profiles+=1
        self.assertEqual((profiles,source_worlds,target_worlds),(288,2000,48000))

    def test_word_encodings_and_invalid_inputs_preserve_empty_and_free_cases(self):
        for width in range(5):
            circuits=[]
            for encoding in ('joint','gates'):
                c=CircuitCNF(2*width)
                word=c.add_words(tuple(range(1,width+1)),tuple(range(width+1,2*width+1)),encoding=encoding)
                size=c.finish().size
                expected=(5*width+1,10*width+1,30*width+1) if encoding=='joint' else (7*width+1,17*width+1,45*width+1)
                self.assertEqual((size.variables,size.clauses,size.literals),expected)
                circuits.append((c,word))
            for a,b in product(range(2**width),repeat=2):
                w=tuple(bool(a>>i&1) for i in range(width))+tuple(bool(b>>i&1) for i in range(width))
                for c,word in circuits:
                    values=c.evaluate(w);self.assertTrue(c.finish().accepts(values))
                    result=sum(int(values[lit-1])*2**i for i,lit in enumerate(word))
                    self.assertEqual(result,(a+b)%(2**width))
        c=CircuitCNF(3,constant=False)
        for args in ((0,1,2),(1,2,4),(True,1,2),(1,None,2),(1,'2',3)):
            with self.assertRaises(ValueError):c.full_adder(*args)
            self.assertEqual((c.next_variable,c.clauses,c.gates),(4,[],[]))
        with self.assertRaises(ValueError):c.full_adder(1,2,3,encoding='unknown')
        with self.assertRaises(ValueError):c.add_words((1,),(2,),encoding='unknown')
        c.gates=[(4,'unknown',(1,2))]
        with self.assertRaises(AssertionError):c.evaluate((False,False,False))


if __name__=='__main__':unittest.main()
