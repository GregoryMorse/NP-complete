import itertools as it
import unittest

from np.model import CNF
from np.oracles import brute_models
from np.tests.test_hamiltonian import all_graphs


class CountingConventionTests(unittest.TestCase):
    def test_three_color_cyclic_action_has_no_fixed_nonempty_coloring(self):
        source=CNF(2,((1,2),(-1,-2)))
        self.assertEqual(len(list(brute_models(source))),2)
        for n in range(6):
            for graph in all_graphs(n,False):
                colorings={values for values in it.product(range(3),repeat=n)
                           if all(values[u]!=values[v] for u,v in graph.edges)}
                if n==0:self.assertEqual(len(colorings),1)
                else:
                    self.assertEqual(len(colorings)%3,0)
                    for colors in colorings:
                        shifted=tuple((color+1)%3 for color in colors)
                        self.assertIn(shifted,colorings)
                        self.assertNotEqual(shifted,colors)

    def test_raw_nae_models_come_in_complement_pairs(self):
        source=CNF(2,((1,2),))
        self.assertEqual(len(list(brute_models(source))),3)
        triples=tuple(it.product((-2,-1,1,2),repeat=3))
        for clauses in it.product(triples,repeat=2):
            solutions={bits for bits in it.product((False,True),repeat=2)
                       if all(0<sum(bits[abs(lit)-1]==(lit>0) for lit in clause)<3 for clause in clauses)}
            self.assertEqual(len(solutions)%2,0)
            self.assertEqual({tuple(not bit for bit in bits) for bits in solutions},solutions)


if __name__=="__main__":unittest.main()
