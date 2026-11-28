"""Checked proposals, certificate failures and independent complete model sets."""
from itertools import combinations, product
import json
from pathlib import Path
from unittest.mock import patch
import unittest

from np.classic import BinaryILP, VertexSubset, brute_witnesses, conflict_pairs, count, subset_to_ilp
from np.encodings.ilp_polarity import complement_variables, flip_mask
from np.encodings.subset_masks import independent_hint, acceptable
from np.graph_certificates import check_independence_certificate, certified_polarity_mask
from np.graphs import Graph
from np.verify import audit_witnesses

COSTS = ('n', 'm', 'nnz', 'b_A', 'b_rhs', 'integer_payload_bits', 'witness_bits')


def graphs(limit):
    for n in range(limit+1):
        pairs = tuple(combinations(range(n), 2))
        for code in range(2**len(pairs)):
            yield Graph(n, tuple(e for j,e in enumerate(pairs) if code>>j&1), False)


def below(a, b):
    return all(a.parameters[key] <= b.parameters[key] for key in COSTS)


class CheckedMaskTests(unittest.TestCase):
    def test_hints_match_independent_naive_degree_orders(self):
        for g in graphs(5):
            adjacency = [set() for _ in range(g.nvertices)]
            for u,v in g.edges:
                adjacency[u].add(v); adjacency[v].add(u)
            for reverse in (False, True):
                alive = set(range(g.nvertices)); expected = []
                while alive:
                    v = min(alive, key=lambda i:(len(adjacency[i]&alive), -i if reverse else i))
                    expected.append(v); alive.difference_update({v}|adjacency[v])
                actual = independent_hint(g.nvertices, g.edges, reverse)
                self.assertEqual(actual, tuple(expected))
                self.assertTrue(all(not(u in actual and v in actual) for u,v in g.edges))
                self.assertTrue(all(i in actual or any(j in actual for j in adjacency[i]) for i in range(g.nvertices)))

    def test_small_selectors_dominate_prefix_with_complete_model_inverses(self):
        improvements = 0
        for g in graphs(4):
            for kind in ('vertex-cover', 'independent-set', 'clique'):
                for k in range(-1,g.nvertices+2):
                    p = VertexSubset(g,k,kind)
                    source = set(brute_witnesses(p))
                    for mode in ('payload','unit-rhs'):
                        old = subset_to_ilp(p,encoding=mode,mask_strategy='prefix')
                        new = subset_to_ilp(p,encoding=mode)
                        self.assertTrue(below(new.target,old.target))
                        target = set(brute_witnesses(new.target))
                        self.assertEqual(len(source),len(target))
                        audit_witnesses(new,source,target)
                        improvements += new.target.parameters['integer_payload_bits'] < old.target.parameters['integer_payload_bits']
        self.assertEqual(improvements,294)

    def test_certificate_checks_all_small_labelings_and_malformed_inputs(self):
        accepted_count = rejected_count = 0
        for g in graphs(3):
            n = g.nvertices; edges = set(g.edges)
            for w in product((False,True),repeat=n):
                r = sum(w)
                for labels in product(range(r),repeat=n):
                    expected = all(not(w[u] and w[v]) for u,v in edges) and all(
                        labels[u]!=labels[v] or (u,v) in edges for u,v in combinations(range(n),2))
                    accepted = check_independence_certificate(g,w,labels)
                    self.assertEqual(accepted,expected)
                    accepted_count += accepted; rejected_count += not accepted
                    if accepted:
                        self.assertTrue(all(sum(x)<=r for x in product((False,True),repeat=n)
                                            if all(not(x[u] and x[v]) for u,v in edges)))
        self.assertGreater(accepted_count,0); self.assertGreater(rejected_count,0)
        g = Graph(3,((0,1),),False)
        w = (True,False,True); labels = (0,0,1)
        self.assertTrue(check_independence_certificate(g,w,labels))
        self.assertTrue(check_independence_certificate(g,w,labels,size=2))
        for size in (True,-1,0,1,3):
            self.assertFalse(check_independence_certificate(g,w,labels,size=size))
        for bad in ((),(True,False),(1,False,True),(True,True,True)):
            self.assertFalse(check_independence_certificate(g,bad,labels))
        for bad in ((),(0,0),(False,0,1),(-1,0,1),(2,0,1),(0,1,0)):
            self.assertFalse(check_independence_certificate(g,w,bad))
        self.assertFalse(check_independence_certificate(Graph(3,g.edges,True),w,labels))
        self.assertTrue(check_independence_certificate(Graph(0,(),False),(),()))

    def test_certified_masks_attain_all_small_fixed_row_optima(self):
        checked = 0
        for g in graphs(4):
            if not g.edges:
                continue
            n = g.nvertices; worlds = tuple(product((False,True),repeat=n))
            independent = max((w for w in worlds if all(not(w[u] and w[v]) for u,v in g.edges)),key=sum)
            labels = next(x for x in product(range(sum(independent)),repeat=n)
                          if check_independence_certificate(g,independent,x))
            for kind in ('vertex-cover','independent-set','clique'):
                graph = g if kind!='clique' else Graph(n,tuple(e for e in combinations(range(n),2) if e not in g.edges),False)
                for k in range(n+1):
                    p = VertexSubset(graph,k,kind)
                    base = subset_to_ilp(p,compact=False).target
                    mask = certified_polarity_mask(p,independent,labels)
                    actual = complement_variables(base,mask)
                    for candidate in worlds:
                        self.assertTrue(below(actual,complement_variables(base,candidate)))
                    self.assertEqual(count(actual),count(p)); checked += 1
        self.assertGreater(checked,0)
        # No-conflict certificates give an RHS optimum, not the complete
        # coefficient/RHS frontier. In the one-gap case the portfolio wins.
        p=VertexSubset(Graph(4,(),False),3,'vertex-cover')
        candidate=complement_variables(subset_to_ilp(p,compact=False).target,
            certified_polarity_mask(p,(True,)*4,(0,1,2,3)))
        registered=subset_to_ilp(p).target
        self.assertTrue(below(registered,candidate))
        self.assertFalse(below(candidate,registered))

    def test_positive_greedy_failure_and_default_shape_statistics(self):
        path = Path(__file__).resolve().parents[1]/'research/polarity_followup/positive_greedy_counterexample.json'
        case = json.loads(path.read_text(encoding='utf-8'))
        s = case['source']; edges = tuple(map(tuple,s['edges']))
        p = VertexSubset(Graph(s['n'],edges,False),s['k'],'vertex-cover')
        witness = tuple(i in case['independent_witness'] for i in range(s['n']))
        labels = tuple(case['clique_labels'])
        self.assertTrue(check_independence_certificate(p.graph,witness,labels))
        self.assertEqual([len(independent_hint(s['n'],edges,r)) for r in (False,True)],[6,6])
        prefix = subset_to_ilp(p,mask_strategy='prefix').target
        default = subset_to_ilp(p).target
        good = complement_variables(subset_to_ilp(p,encoding='identity').target,certified_polarity_mask(p,witness,labels))
        self.assertEqual([count(q) for q in (p,prefix,default,good)],[28]*4)
        self.assertEqual([q.parameters['integer_payload_bits'] for q in (prefix,default,good)],[616,616,594])
        old_order = tuple(case['independent_witness'])+tuple(i for i in range(s['n']) if not witness[i])
        relabel = {v:i for i,v in enumerate(old_order)}
        renamed = VertexSubset(Graph(s['n'],tuple(tuple(sorted((relabel[u],relabel[v]))) for u,v in edges),False),s['k'],'vertex-cover')
        self.assertEqual(p.parameters,renamed.parameters)
        renamed_target = subset_to_ilp(renamed).target
        self.assertEqual(count(renamed_target),28)
        self.assertEqual((default.rhs_bits,renamed_target.rhs_bits),(2,1))
        self.assertEqual(set(brute_witnesses(default)),{flip_mask(w,tuple(i<s['k'] for i in range(s['n']))) for w in brute_witnesses(p)})
        with self.assertRaises(ValueError):
            certified_polarity_mask(p,witness,(0,)*s['n'])

    def test_lazy_boundaries_bad_options_and_untrusted_proposals(self):
        cases = [VertexSubset(Graph(10**12,(),False),0,'vertex-cover'),
                 VertexSubset(Graph(10**12,(),False),10**12,'independent-set'),
                 VertexSubset(Graph(5,(),False),2,'independent-set'),
                 VertexSubset(Graph(3,((1,2),),False),1,'vertex-cover')]
        with patch('np.encodings.subset_masks.independent_hint',side_effect=AssertionError('unneeded hint')):
            for p in cases:
                subset_to_ilp(p)
                for mode in ('payload','unit-rhs'):
                    subset_to_ilp(p,encoding=mode)
            p = VertexSubset(Graph(3,((0,1),),False),2,'vertex-cover')
            subset_to_ilp(p,compact=False); subset_to_ilp(p,encoding='identity')
        for strategy in (None,True,1,'oracle','exhaustive'):
            with self.assertRaises(ValueError):subset_to_ilp(cases[0],mask_strategy=strategy)
        for word,mask in [((True,),()),((1,False),(True,False)),((True,False),(1,False))]:
            with self.assertRaises(ValueError):flip_mask(word,mask)
        p = VertexSubset(Graph(3,((0,1),),False),2,'vertex-cover')
        with patch('np.encodings.subset_masks.independent_hint',return_value=(0,1)):
            r = subset_to_ilp(p)
            self.assertIsNone(r.metadata['subset_ilp']['flipped_mask'])
            self.assertEqual(r.target.rhs_bits,2)
        self.assertFalse(acceptable(3,p.graph.edges,2,True,(True,True,False)))
        self.assertFalse(acceptable(3,p.graph.edges,2,True,(True,False,0)))

    def test_isolated_or_exact_strict_and_decision_complete_worlds(self):
        for n in range(10):
            p = VertexSubset(Graph(n,(),False),1,'independent-set')
            exact = subset_to_ilp(p,compact=False)
            strict = BinaryILP(n+1,((-1,)*n+(0,),),(-1,),1,1)
            source = set(w for w in product((False,True),repeat=n) if any(w))
            self.assertEqual(set(brute_witnesses(exact.target)),source)
            targets = set(brute_witnesses(strict))
            self.assertEqual(targets,{w+(b,) for w in source for b in (False,True)})
            self.assertEqual((count(exact.target),count(strict)),(2**n-1,2*(2**n-1)))
            for w in targets:self.assertEqual(w[:-1]+(w[-1],),w)
            if n>=2:
                self.assertEqual(exact.target.parameters['integer_payload_bits'],n+1)
                self.assertEqual(strict.parameters['integer_payload_bits'],n+2)
                self.assertEqual(subset_to_ilp(p).target,exact.target)
            if n:
                decision = BinaryILP(0,(),(),1,1)
                self.assertTrue(source); self.assertEqual(count(decision),1)
                if n>=2:self.assertNotEqual(len(source),count(decision))


if __name__=='__main__':unittest.main()
