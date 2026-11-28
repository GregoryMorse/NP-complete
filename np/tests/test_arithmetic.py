import itertools as it
import unittest
from math import comb

from np.circuits import CircuitCNF
from np.model import CNF
from np.oracles import brute_models
from np.solvers import models


class FunctionalCircuitTests(unittest.TestCase):
    def test_full_adder_has_one_completion_per_input_by_independent_truth_table(self):
        circuit=CircuitCNF(3)
        a,b,c=1,2,3
        parity=circuit.xor_gate(a,b)
        total=circuit.xor_gate(parity,c)
        carry=circuit.or_gate((circuit.and_gate(a,b),circuit.and_gate(parity,c)))
        expected=list(brute_models(circuit.finish()))
        self.assertEqual(len(expected),8)
        for bits in it.product((False,True),repeat=3):
            extensions=[w for w in expected if w[:3]==bits]
            self.assertEqual(len(extensions),1)
            witness=extensions[0]
            self.assertEqual(witness,circuit.evaluate(bits))
            self.assertEqual(int(witness[total-1])+2*int(witness[carry-1]),sum(bits))

    def test_fixed_width_word_addition_and_comparison_exhaustive(self):
        width=3
        circuit=CircuitCNF(2*width)
        output=circuit.add_words(tuple(range(1,width+1)),tuple(range(width+1,2*width+1)))
        for a,b in it.product(range(1 << width),repeat=2):
            inputs=tuple(bool(value & (1 << bit)) for value in (a,b) for bit in range(width))
            witness=circuit.evaluate(inputs)
            self.assertTrue(circuit.finish().accepts(witness))
            actual=sum(int(witness[variable-1]) << bit for bit,variable in enumerate(output))
            self.assertEqual(actual,(a+b)%(1 << width))
        for bound in range(8):
            compare=CircuitCNF(width)
            compare.at_most_constant(tuple(range(1,width+1)),bound)
            actual=list(models(compare.finish()))
            values=[sum(int(w[i]) << i for i in range(width)) for w in actual]
            self.assertEqual(sorted(values),list(range(bound+1)))

    def test_exact_two_encodings_have_no_auxiliary_multiplicity(self):
        for n in range(2,8):
            for kind in ("direct","counter"):
                for three in (False,True):
                    circuit=CircuitCNF(n,width_three=three)
                    circuit.exactly_two(tuple(range(1,n+1)),encoding=kind)
                    actual=list(models(circuit.finish()))
                    expected={bits for bits in it.product((False,True),repeat=n) if sum(bits)==2}
                    self.assertEqual({w[:n] for w in actual},expected)
                    self.assertEqual(len(actual),comb(n,2))
                    self.assertTrue(all(circuit.evaluate(w[:n])==w for w in actual))


if __name__=="__main__":unittest.main()
