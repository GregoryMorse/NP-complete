"""Cross-check the atlas terminal passes with independent witness enumerators."""

from itertools import combinations, permutations, product
import json
import random
import unittest

from np.atlas.build import CIRCUITS
from np.atlas.constructions import make_step
from np.atlas.convert import convert
from np.classic import BinaryILP, ExactCover
from np.families.boolean import CircuitSAT, TripleFormula
from np.families.linear import PseudoBoolean
from np.families.color_lists import ListColoring3, Precoloring3
from np.families.numeric import SubsetSum, Knapsack, Partition
from np.families.set_matching import SetPacking
from np.graphs import Graph
from np.lab import oracle_models, relation_ids
from np.model import CNF
from np.research.atlas.terminal import antichain, core, compact_cut, optimize, _cover_support
from np.set_cover import BoundedSetSystem


class AtlasTerminalTests(unittest.TestCase):
    def compare_circuit(self, p):
        src = set(oracle_models(p))
        for kind in ('3sat', 'sat'):
            r = make_step('AT-assert-'+kind, p)
            self.assertGreaterEqual(r.target.nvars, p.ninputs)
            self.assertTrue(kind == 'sat' or r.target.is_3cnf)
            if r.target.nvars <= 12:
                target = list(oracle_models(r.target))
                self.assertEqual({r.encode(w) for w in src}, set(target))
                self.assertEqual(len(src), len(target))
                self.assertEqual({r.decode(y) for y in target}, src)
            for w in src:
                self.assertTrue(r.target.accepts(r.encode(w)))
                self.assertEqual(r.decode(r.encode(w)), w)

    def test_examples_and_constants(self):
        for p in CIRCUITS.values():
            self.compare_circuit(p)
        for out in (True, False, 0, 1):
            self.compare_circuit(CircuitSAT(2, (), out))
        for op in ('false', 'true', 'and', 'or'):
            self.compare_circuit(CircuitSAT(0, ((op, ()),), 0))
        for op, clauses in [('or', ((1, 2),)), ('xor', ((-2, -1), (1, 2))),
                            ('and', ((1,), (2,)))]:
            p = CircuitSAT(2, ((op, (0,1)),), 2)
            r = make_step('AT-assert-3sat', p)
            self.assertEqual(r.target, CNF(2, clauses))
        self.compare_circuit(CircuitSAT(4, (('or',(0,1)), ('xor',(4,2)), ('and',(4,5))), 6))

    def test_dags(self):
        rng = random.Random(1601)
        for _ in range(220):
            gates = []
            for j in range(3,9):
                op = rng.choice(['not','or','and','xor'])
                arity = {'not':1,'xor':2}.get(op, rng.randint(1,5))
                gates.append((op,tuple(rng.randrange(j) for _ in range(arity))))
            self.compare_circuit(CircuitSAT(3,tuple(gates),8))

    def test_star_verifier(self):
        from np.families.models import SteinerTree

        g = Graph(4, ((0,1),(0,2),(0,3)), False)
        for limit in (1, 3):
            p = SteinerTree(g, (1,1,1), (0,), limit, 1, 2)
            r = make_step('AT-min-K25-verifier-steiner-tree-3sat', p)
            self.assertEqual(set(oracle_models(p)), set(oracle_models(r.target)))
            self.assertEqual(len(r.target.clauses), 3 if limit==1 else 0)

    def test_subsumption_and_cost(self):
        p = CNF(3, ((1, -3), (2, 1), (1,), (1, 1), (-2, 2), (3, -1)))
        q = core(p)
        self.assertEqual(q.clauses, ((1,),(-1,3)))
        self.assertEqual(set(oracle_models(p)), set(oracle_models(q)))
        self.assertEqual(core(CNF(3, ((), (1,)))), CNF(3, ((),)))
        for maximal in (False,True):
            universe = [frozenset(i for i in range(3) if mask>>i & 1) for mask in range(8)]
            for mask in range(256):
                rows = [r for i,r in enumerate(universe) if mask>>i & 1]
                keep = set(map(frozenset,antichain(rows,maximal=maximal)))
                self.assertEqual(keep, {r for r in rows if not any(
                    (r < s if maximal else s < r) for s in rows)})

    def test_other_records(self):
        matrix = ((1,0),(1,0),(0,1),(0,1))
        rows = ((0,1),(0,1,2),(2,),())
        graph = Graph(3, ((0,1),(0,2),(1,2)), False)
        for p in (BinaryILP(2,matrix,(1,0,1,0)),
                  PseudoBoolean(2,matrix,('>=','>=','=','='),(0,1,1,1),2,2),
                  ListColoring3(graph, ((0,),(1,),(0,1,2))),
                  Precoloring3(graph, ((0,0),(1,1))),
                  ExactCover(3,rows), SetPacking(3,rows,2),
                  BoundedSetSystem(3,rows,2,'set-cover'),
                  BoundedSetSystem(3,rows[:-1],2,'hitting-set'),
                  SubsetSum((4,8,4),8,5,5), Partition((6,6),4),
                  Knapsack((4,4),(8,16),4,8,5,6,6,6),
                  TripleFormula(3,((1,2,3),(3,2,1))),
                  TripleFormula(3,((1,2,3),(-3,-2,-1)), 'nae-3sat')):
            kind, = relation_ids(p)
            q = optimize(p,kind)
            self.assertEqual(set(oracle_models(p)),set(oracle_models(q)),kind)
            self.assertEqual(q, optimize(q,kind))

    def test_permutation_support(self):
        for directed in (False,True):
            n = 3 if directed else 4
            arcs = list((permutations if directed else combinations)(range(n),2))
            for mask in range(1<<len(arcs)):
                g = Graph(n,tuple(e for j,e in enumerate(arcs) if mask>>j&1),directed)
                for path,ends in [(False,None),(True,None)]+([(True,(0,1))] if directed else []):
                    adj = [list(row) for row in g.adjacency]
                    if path:
                        adj.append([0] if ends else list(range(n)))
                        for i in ([1] if ends else range(n)):
                            adj[i].append(n)
                    expected = set()
                    for perm in permutations(range(len(adj))):
                        if all(b in adj[a] for a,b in enumerate(perm)):
                            expected.update((a,b) if directed else tuple(sorted((a,b)))
                                            for a,b in enumerate(perm) if a<n and b<n)
                    self.assertEqual(set(_cover_support(g,path,ends).edges),expected)

    def test_square_by_independent_count(self):
        from np.families.cut_paths import models
        for p in (CNF(0,()), CNF(1,((),)), CNF(2,((-1,),)), CNF(2,((1,),(-1,))),
                  CNF(2,((1,-2),)), CNF(2,((1,1),)), CNF(3,((1,2,3),)),
                  CNF(2,((1,-2),(-1,2)))):
            r = compact_cut(p,'3sat')
            actual = list(models(r.target))
            expected = list(oracle_models(p))
            self.assertEqual(len(expected),len(actual))
            self.assertEqual({r.encode(x) for x in expected},set(actual))
            self.assertEqual({r.decode(x) for x in actual},set(expected))

    def test_import(self):
        req = dict(source='3sat',target='max-cut',steps=['AT-min-K25-cut-3sat'],
                   text='p cnf 2 1\n1 -2 0')
        out = json.loads(convert(req))
        g = json.loads(out['stages'][-1]['parameters'])
        self.assertEqual((g['n_v'],g['m_e']), (28,43))
        self.assertEqual(out['stages'][-1]['count'],'3')
