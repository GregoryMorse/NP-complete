import itertools as it
import unittest
from np.classic import brute_witnesses,VertexSubset
from np.set_cover import BoundedSetSystem,models,count,solve,set_duality,set_to_ilp,vertex_cover_to_set,obligations
from np.graphs import Graph
from np.registry import registry,build_reduction,expansion_gate
from np.routing import route_coverage,build_route,build_path
from np.tests.test_classic import witnesses
from np.verify import audit_witnesses
from np.model import CNF
from np.tsp import TSP


def set_examples():
    return {kind:BoundedSetSystem(2,((0,),(1,),(0,1),()),2,kind) for kind in ('set-cover','hitting-set')}


class SetCoverTests(unittest.TestCase):
    def audit(self,r):return audit_witnesses(r,witnesses(r.source,oracle=True),witnesses(r.target))

    def test_indexed_systems_thresholds_native_counts_and_dual_involution(self):
        fixtures=0
        for u in range(3):
            rows=tuple(tuple(i for i in range(u) if mask & (1<<i)) for mask in range(1<<u))
            for t in range(5):
                for family in it.product(rows,repeat=t):
                    for kind in ('set-cover','hitting-set'):
                        n=t if kind=='set-cover' else u
                        for k in range(-1,n+2):
                            p=BoundedSetSystem(u,family,k,kind);expected=set(brute_witnesses(p));actual=list(models(p))
                            self.assertEqual(len(actual),len(set(actual)));self.assertEqual(set(actual),expected)
                            self.assertEqual(count(p),len(expected));self.assertEqual(solve(p) is not None,bool(expected))
                            r=set_duality(p);self.audit(r);self.assertEqual(set_duality(r.target).target,p)
                            self.assertEqual(obligations(p),obligations(r.target))
                            self.assertEqual(actual,list(models(r.target)))
                            self.audit(set_to_ilp(p,compact=True));fixtures+=1
        self.assertEqual(fixtures,4335)

    def test_vertex_cover_direct_maps_all_small_graphs_and_boundary_thresholds(self):
        for n in range(5):
            edges=tuple(it.combinations(range(n),2))
            for mask in range(1<<len(edges)):
                g=Graph(n,tuple(e for j,e in enumerate(edges) if mask & (1<<j)),False)
                for k in range(-1,n+2):
                    p=VertexSubset(g,k,'vertex-cover')
                    for target in ('set-cover','hitting-set'):self.audit(vertex_cover_to_set(p,target_id=target))

    def test_new_registered_contracts_and_complete_12_square_boundaries(self):
        examples=set_examples();examples['vertex-cover']=VertexSubset(Graph(2,((0,1),),False),1,'vertex-cover')
        for entry in registry()['implementations']:
            if entry.get('set_family'):self.audit(build_reduction(entry['id'],examples[entry['source']]))
        coverage=route_coverage(12)
        self.assertEqual((coverage['parsimony_covered_cells'],coverage['direct_cells'],coverage['composed_fallback_cells'],coverage['generic_identity_cells']),(144,49,87,8))
        for true in (False,True):
            fixtures={'sat':CNF(0,() if true else ((),)),'3sat':CNF(0,() if true else ((),)),
                      'directed-hamiltonian-cycle':Graph(0,()),'undirected-hamiltonian-cycle':Graph(0,(),False),'tsp':TSP((),0,1,1)}
            from np.classic import BinaryILP,ExactCover
            fixtures.update({'binary-ilp':BinaryILP(0,() if true else ((),),() if true else (-1,)), 'exact-cover':ExactCover(0 if true else 1,())})
            for kind in ('vertex-cover','independent-set','clique'):
                fixtures[kind]=VertexSubset(Graph(0,(),False),0 if true else (-1 if kind=='vertex-cover' else 1),kind)
            for kind in ('set-cover','hitting-set'):fixtures[kind]=BoundedSetSystem(0,(),0 if true else -1,kind)
            for cell in coverage['cells']:
                if cell['source'] not in ('set-cover','hitting-set') and cell['target'] not in ('set-cover','hitting-set'):continue
                p=fixtures[cell['source']]
                if cell['status']=='direct':r=build_reduction(cell['direct_variants'][0],p)
                elif cell['status']=='identity':r=build_path(cell['source'],[],p)
                else:r=build_route(cell['composed_fallbacks'][0],p)
                self.audit(r)
        self.assertTrue(expansion_gate(12)['parsimony_passed'])

    def test_free_choices_and_rejected_inputs(self):
        self.assertEqual(count(BoundedSetSystem(0,((),)*100,100)),1<<100)
        self.assertEqual(count(BoundedSetSystem(100,(),100,'hitting-set')),1<<100)
        self.assertEqual(count(BoundedSetSystem(1,((),),1)),0)
        self.assertEqual(count(BoundedSetSystem(1,((),),1,'hitting-set')),0)
        with self.assertRaises(ValueError):BoundedSetSystem(2,((1,True),),1)
        with self.assertRaises(ValueError):BoundedSetSystem(0,(),True)

    def test_registered_frontier_removes_only_redundant_obligations(self):
        from np.families.domination import DominatingSet
        from np.transforms.domination import dominating_to_cover

        # The first and fourth coordinates survive, even when they become free.
        source=BoundedSetSystem(4,((1,2),(2,),(2,),(0,1,2,3)),3,'hitting-set')
        compact=build_reduction('SC02-hitting-set',source)
        reference=set_to_ilp(source)
        self.assertEqual(compact.target.matrix,((0,0,-1,0),(1,1,1,1)))
        self.assertLess(compact.target.parameters['integer_payload_bits'],reference.target.parameters['integer_payload_bits'])
        self.audit(compact)

        # An absent element is visible from the stored incidence inventory.
        sparse=BoundedSetSystem(2**127,((0,),),1)
        rejected=build_reduction('SC02-set-cover',sparse)
        self.assertEqual((rejected.target.nvars,rejected.target.matrix,rejected.target.rhs),(0,((),),(-1,)))
        self.assertFalse(rejected.target.accepts(()))

        triangle=DominatingSet(Graph(3,((0,1),(1,2),(0,2)),False),2)
        retained=build_reduction('K25-dom-cover',triangle)
        self.assertEqual((retained.target.universe,retained.target.sets),(1,((0,),(0,),(0,))))
        self.assertEqual(dominating_to_cover(triangle).target.parameters['I'],9)
        self.audit(retained)

    def test_ilp_guard_preserves_zero_and_free_witnesses_in_both_domains(self):
        examples=(
            (BoundedSetSystem(0,((),(),()),0), (False,)*3),
            (BoundedSetSystem(3,(),0,'hitting-set'), (False,)*3),
        )
        for source, sole in examples:
            reduction=build_reduction('SC02-'+source.kind,source)
            self.assertEqual(reduction.target.parameters['integer_payload_bits'],0)
            self.assertEqual(reduction.encode(sole),())
            self.assertEqual(reduction.decode(()),sole)
            self.audit(reduction)

        cover=BoundedSetSystem(1,((0,),(0,),()),3)
        for source in (cover,set_duality(cover).target):
            reduction=build_reduction('SC02-'+source.kind,source)
            self.assertEqual(reduction.target.matrix,((-1,-1,0),))
            self.assertEqual(reduction.target.coefficient_bits,1)
            self.assertEqual(reduction.target.rhs_bits,1)
            self.assertEqual(reduction.target.parameters['integer_payload_bits'],4)
            self.assertEqual(self.audit(reduction).source_count,6)

        actual=build_reduction('SC02-hitting-set',BoundedSetSystem(2**127,((),),1,'hitting-set'))
        self.assertEqual((actual.target.nvars,actual.target.rhs),(0,(-1,)))


if __name__=='__main__':unittest.main()
