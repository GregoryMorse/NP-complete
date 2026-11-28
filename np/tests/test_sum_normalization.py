"""Ordinary native counts, inverse maps, field dominance and malformed controls."""
import json
from pathlib import Path
import unittest
from np.encodings.subset_sum import normalize
from np.families.numeric import Partition,SubsetSum
from np.formal.check_sum_normalization import check_record,reject_corruptions,source,words
from np.lab import models
from np.testing.sum_normalization import cases,expected_parameters,reference_partition
from np.transforms.numeric import partition_to_sum

ROOT=Path(__file__).resolve().parents[1]


class SumNormalizationTests(unittest.TestCase):
    def test_complete_library_native_models_maps_and_parameter_dominance(self):
        positive=zero=invalid=improved=0
        for c in cases():
            try:p=source(c)
            except (ValueError,TypeError):invalid+=1;continue
            partition=isinstance(p,Partition)
            base=reference_partition(p) if partition else p
            q=normalize(base)
            original={w for w in words(len(p.items)) if p.accepts(w)}
            target={w for w in words(len(q.items)) if q.accepts(w)}
            self.assertEqual(set(models(p)),original)
            self.assertEqual(set(models(q)),target)
            self.assertEqual(len(original),len(target))
            if partition:
                r=partition_to_sum(p)
                self.assertEqual(r.target,q)
                self.assertEqual({r.encode(w) for w in original},target)
                for w in original:self.assertEqual(r.decode(r.encode(w)),w)
                for w in target:self.assertEqual(r.encode(r.decode(w)),w)
            else:self.assertEqual(original,target)
            expected=expected_parameters(base,True)
            self.assertEqual((list(q.items),q.target,q.item_bits,q.target_bits),
                             (expected['items'],expected['target'],expected['item_bits'],expected['target_bits']))
            self.assertEqual(normalize(q),q)
            self.assertLessEqual(q.parameters['integer_payload_bits'],base.parameters['integer_payload_bits'])
            positive+=bool(original);zero+=not original
            improved+=q.parameters['integer_payload_bits']<base.parameters['integer_payload_bits']
        self.assertEqual((positive,zero,invalid,improved),(348,332,26,137))

    def test_saved_typed_codecs_corruptions_and_regenerated_library(self):
        self.assertEqual(json.loads((ROOT/'fixtures/numeric/sum_normalization.json').read_text(encoding='utf-8')),
                         dict(schema_version=1,cases=cases()))
        examples=json.loads((ROOT/'formal/sum_normalization_examples.json').read_text(encoding='utf-8'))
        for row in examples:check_record(row)
        self.assertEqual(len(reject_corruptions(examples)),23)

    def test_empty_false_free_and_removed_maximum_boundaries(self):
        for target in (0,1,1<<127):
            q=normalize(SubsetSum((),target,128,128))
            self.assertEqual((q.items,q.target,q.item_bits,q.target_bits),((),int(target>0),1,1))
        p=SubsetSum((0,)*6,0,128,128);q=normalize(p)
        self.assertEqual(q.items,p.items)
        self.assertEqual(len(list(models(q))),64)
        self.assertEqual(q.parameters['integer_payload_bits'],7)
        q=partition_to_sum(Partition((1<<127,),128)).target
        self.assertEqual((q.items,q.target,q.item_bits,q.target_bits),((),1,1,1))
        q=partition_to_sum(Partition((8,4,4),128)).target
        self.assertEqual((q.items,q.target,q.item_bits,q.target_bits),((4,4),8,3,4))
        self.assertEqual(len(list(models(q))),1)
