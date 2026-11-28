"""Prevent a port-preserving gadget minimum becoming an unrestricted claim."""
import unittest
from np.research.or4_reencoding import SOURCE,TARGET,TARGET_CODES,bits,encode,decode


class NonprojectiveScopeTests(unittest.TestCase):
    def test_smaller_isolated_or4_codec_is_bijective_but_not_a_projection_gadget(self):
        sources=[bits(u,4) for u in range(16) if SOURCE.accepts(bits(u,4))]
        targets=[bits(u,5) for u in range(32) if TARGET.accepts(bits(u,5))]
        self.assertEqual(len(sources),15);self.assertEqual(len(targets),15)
        self.assertEqual(tuple(u for u in range(32) if TARGET.accepts(bits(u,5))),TARGET_CODES)
        self.assertEqual((TARGET.nvars,len(TARGET.clauses),sum(map(len,TARGET.clauses))),(5,3,6))
        self.assertEqual({encode(w) for w in sources},set(targets))
        for source in sources:self.assertEqual(decode(encode(source)),source)
        for target in targets:self.assertEqual(encode(decode(target)),target)
        # Projection onto the first four target bits fails even decision equivalence.
        fibers=[sum(TARGET.accepts(bits(u,4)+(last,)) for last in (False,True)) for u in range(16)]
        self.assertTrue(SOURCE.accepts(bits(1,4)));self.assertEqual(fibers[1],0)
        self.assertGreater(len(set(fibers[1:])),1)
        for u in range(16):
            if not SOURCE.accepts(bits(u,4)):
                with self.assertRaises(ValueError):encode(bits(u,4))
        for u in range(32):
            if not TARGET.accepts(bits(u,5)):
                with self.assertRaises(ValueError):decode(bits(u,5))


class IsolatedOptimalityTests(unittest.TestCase):
    def test_replay_all_lower_bound_cores_and_saved_certificate(self):
        import json
        from pathlib import Path
        from np.research.or4_optimality import certificate
        actual = certificate()
        saved = json.loads((Path(__file__).resolve().parents[1]/'research/or4_optimality.json').read_text(encoding='utf-8'))
        self.assertEqual(json.loads(json.dumps(actual)), saved)
        for key in ('two_clause_core', 'five_occurrence_core'):
            self.assertFalse(any(c > 0 and c % 15 == 0 for c in actual[key]['count_spectrum']))

    def test_strict_division_has_two_models_for_every_source(self):
        from collections import Counter
        from np.model import CNF
        target = CNF(6, TARGET.clauses)
        fibers = Counter()
        for u in range(64):
            w = bits(u, 6)
            if target.accepts(w):
                source = decode(w[:5])
                self.assertTrue(SOURCE.accepts(source))
                self.assertEqual(encode(source), w[:5])
                fibers[source] += 1
        self.assertEqual(set(fibers), {bits(u, 4) for u in range(1, 16)})
        self.assertEqual(set(fibers.values()), {2})
        self.assertEqual(sum(fibers.values()), 2*15)

if __name__=='__main__':unittest.main()
