import itertools
import json
import unittest

from np.families.coloring import Coloring
from np.families.set_matching import PerfectThreeMatching, ThreeMatching
from np.graphs import Graph
from np.lab import oracle_models
from np.model import CNF
from np.registry import registry
from np.research.atlas import portfolio as choice, raw
from np.research.atlas.verify import RECEIPT, ROOT
from np.routing import route_coverage, build_path
from np.tests.test_hamiltonian import all_graphs
from np.testing.fixtures import decode_instance


class RawCoverageTests(unittest.TestCase):
    def test_exact_gap_partition(self):
        data = registry()
        live = route_coverage(50,problem_ids=data['frontier']['implemented_problem_ids'])
        report = json.loads((ROOT/RECEIPT).read_bytes())['raw']
        self.assertEqual(live['covered_cells'],2307)
        self.assertEqual(report['gaps'],raw.classify(data))
        self.assertEqual(report['counts'],dict(impossible=145,would_compute_SAT_count_in_FP=46,
                                             would_imply_P_eq_NP=2))
        missing = {(c['source'],c['target']) for c in live['cells'] if c['status']=='missing'}
        self.assertEqual(missing,{(r['source'],r['target']) for r in report['gaps']})
        for row in report['gaps']:
            if row['status']=='impossible':
                n = row['excluded_count']
                p = decode_instance(report['probes'][row['source']][str(n)])
                self.assertEqual(len(set(oracle_models(p))),n)
                self.assertEqual(2 if row['target']=='3-coloring' else 3,n)

    def test_dummy_and_phase(self):
        from np.reductions import count_factor
        for p in (CNF(0,()),CNF(0,((),)),CNF(1,()),CNF(2,((1,-2),)),CNF(2,((1,),(-1,)))):
            q = raw.pad(p)
            source = list(oracle_models(p))
            padded = set(oracle_models(q))
            self.assertEqual(padded,{(False,)*q.nvars} |
                             {(*w,True,b) for w in source for b in (True,False)})
            for path in (['B03-sat-nae-3sat'],['B03-sat-nae-3sat','B06-nae-3sat']):
                r = build_path('sat',path,q)
                self.assertEqual(count_factor(r),2)
                for w in padded:
                    y = r.encode(w)
                    self.assertTrue(r.target.accepts(y))
                    self.assertEqual(r.decode(y),w)
                if r.target.nvars <= 14:
                    self.assertEqual(len(list(oracle_models(r.target))),2*len(padded))

    def test_variable_colors_all_small_graphs(self):
        for n in range(5):
            for g in all_graphs(n,False):
                for k in range(6):
                    p = Coloring(g,k)
                    count = len(list(oracle_models(p)))
                    self.assertEqual(raw.exactly_two(p),count==2)
                    if g.edges:
                        self.assertEqual(count%2,0)
                    else:
                        self.assertEqual(count,k**n)
        with self.assertRaises(ValueError):
            raw.exactly_two(Coloring(Graph(1,(),False),2,kind='normalized-graph-coloring'))


class PortfolioTests(unittest.TestCase):
    def check_bijection(self,r):
        a,b = set(oracle_models(r.source)),set(oracle_models(r.target))
        self.assertEqual({r.encode(x) for x in a},b)
        self.assertEqual({r.decode(y) for y in b},a)
        self.assertTrue(all(r.decode(r.encode(x))==x for x in a))
        self.assertTrue(all(r.encode(r.decode(y))==y for y in b))

    def test_all_perfect_boards(self):
        triples = list(itertools.product(range(2),repeat=3))
        for mask in range(256):
            board = PerfectThreeMatching(2,tuple(t for i,t in enumerate(triples) if mask>>i&1))
            self.check_bijection(choice.peel(board))
        self.check_bijection(choice.peel(PerfectThreeMatching(0,())))
        forced = PerfectThreeMatching(3,((0,0,0),(1,1,1),(2,2,2),(1,0,1),(2,1,2)))
        self.assertEqual(choice.peel(forced).target,PerfectThreeMatching(0,()))

    def test_rank_is_exact(self):
        for n in range(5):
            for g in all_graphs(n,False):
                self.check_bijection(choice.rank_colors(Coloring(g,3,kind='3-coloring')))

    def test_matrix_cost(self):
        for n in (0,1,2,9,10,99,100):
            for key in ('H05','H05Z'):
                c = choice.compile_path('undirected-hamiltonian-cycle','tsp',Graph(n,(),False),(key,))
                self.assertEqual(c.cost[0],choice.tsp_bytes(n,key=='H05Z'))

    def test_graph_prices(self):
        for p in (CNF(0,()),CNF(2,()),CNF(1,((),)),CNF(2,((-1,),(2,))),
                  CNF(3,((1,2,3),)),CNF(3,((1,-2),(3,2),(2,1),(-1,)))):
            for t,base in (('max-cut','K25-cut-sat'),
                           ('vertex-clique-partition','CP01-sat-matching'),
                           ('vertex-clique-partition','CP01-sat-palette')):
                for key in (base,'AT-min-'+base):
                    args = 'sat',t,p,(key,)
                    self.assertEqual(choice.compile_path(*args,measure=True),
                                     choice.compile_path(*args).cost,(p,key))
        for n in (0,1,9,10,11,100,101,999,1000):
            self.assertEqual(choice.digits(n),sum(len(str(i)) for i in range(n)))

    def test_switch_and_ties(self):
        self.assertEqual(choice.frontier([(1,4),(1,4),(2,3),(3,3),(1,5)]),[0,1,2])
        board = ThreeMatching((1,1,1),((0,0,0),),0)
        a = choice.best(board.kind,'set-cover',board)
        b = choice.best(board.kind,'set-cover',board,output_weight=0,total_weight=1)
        self.assertEqual((a.cost,b.cost),((97,477),(114,437)))
        self.check_bijection(a.reduction)
        self.check_bijection(b.reduction)
        with self.assertRaises(ValueError):
            choice.best(board.kind,'set-cover',board,output_weight=-1)

    def test_checked_roster(self):
        report = json.loads((ROOT/RECEIPT).read_bytes())
        self.assertEqual(report['replay']['priced'],7053)
        plans = dict(choice.roster())
        self.assertEqual(len(plans),390)
        for row in report['plans']:
            ps = plans[row['source'],row['target']]
            self.assertEqual(list(map(tuple,row['paths'])),ps)
            for profile in row['profiles']:
                costs = profile['costs']
                self.assertEqual(len(costs),len(ps))
                self.assertEqual(profile['keep'],choice.frontier(costs))
                for a,b in costs:
                    self.assertTrue(any(costs[i][0]<=a and costs[i][1]<=b for i in profile['keep']))
