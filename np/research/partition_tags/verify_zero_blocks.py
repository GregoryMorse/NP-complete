"""Complete tiny arithmetic/block/partition checks; no optimum admission."""
import hashlib
from itertools import product
import json
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from np.families.numeric import SubsetSum,Partition
from np.lab import models
from np.optimality.memory import limit_memory,peak_memory
from np.research.partition_tags.zero_blocks import FREE_THREE_ITEMS,FREE_THREE_TARGET,encode_three,decode_three,encode_one_hot,decode_one_hot


def words(n):return list(product((False,True),repeat=n))


def main():
    memory=limit_memory(120);start=time.monotonic();source=words(3);cases=[];guards=[]
    for label,items,target,encode,decode in [
        ('five-items',FREE_THREE_ITEMS,FREE_THREE_TARGET,encode_three,decode_three),
        ('one-hot',(1,)*8,1,encode_one_hot,decode_one_hot)]:
        p=SubsetSum(items,target,max(items).bit_length(),target.bit_length())
        target_worlds=words(len(items));valid={w for w in target_worlds if p.accepts(w)}
        assert len(valid)==8 and set(models(p))==valid and valid=={encode(w) for w in source}
        for w in source:assert decode(encode(w))==w
        for w in target_worlds:
            if w in valid:assert encode(decode(w))==w
            else:
                try:decode(w)
                except ValueError:pass
                else:raise AssertionError('invalid block model accepted')
        for name,w in [('short',source[0][:-1]),('integer-bit',(0,False,False))]:
            try:encode(w)
            except ValueError:guards.append(label+'/'+name)
            else:raise AssertionError('malformed source accepted')
        cases.append(dict(label=label,items=items,target=target,parameters=p.parameters,
            source_worlds=8,target_worlds=len(target_worlds),source_inverses=8,target_inverses=8))
    paired=SubsetSum((1,1,2,2,4,4),7,3,3)
    assert len(list(models(paired)))==8
    values=(1,1)+tuple(2*a for a in FREE_THREE_ITEMS);p=Partition(values,3)
    normal={w for w in words(7) if p.accepts(w)}
    raw={w for w in words(7) if 2*sum(a for a,b in zip(values,w) if b)==sum(values)}
    assert normal=={(False,True)+encode_three(w) for w in source} and set(models(p))==normal
    assert len(normal)==8 and len(raw)==16 and len(raw)//2==len(source)
    for w in source:assert decode_three(((False,True)+encode_three(w))[2:])==w
    for w in normal:assert (False,True)+encode_three(decode_three(w[2:]))==w
    false=Partition((1,1)+tuple(2*a for a in (1,)*5),2)
    assert len(list(models(false)))==10
    paths=[Path(__file__).resolve(),ROOT/'np/research/partition_tags/zero_blocks.py',ROOT/'np/families/numeric.py',
        ROOT/'np/families/common.py',ROOT/'np/families/dispatch.py',ROOT/'np/lab.py',ROOT/'np/optimality/memory.py']
    result=dict(successful=True,canonical_admission=False,production_admission=False,optimality_proved=False,
        cases=cases,paired_reference=paired.parameters,
        partition=dict(items=values,parameters=p.parameters,target_worlds=128,normalized_count=8,raw_count=16),
        nonparsimonious_control_count=10,rejected_malformed=guards,
        sha256={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        memory=memory,peak_job_commit_bytes=peak_memory(),elapsed_seconds=time.monotonic()-start,
        scope='Fixed free-three-bit positive Subset Sum and partition block codecs, complete worlds and native model sets. No general zero-block compiler, Lean proof, optimum, contextual dominance or novelty admission.')
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('Free-three blocks:',[(c['label'],c['parameters']['n'],c['parameters']['integer_payload_bits']) for c in cases],
        'partition payload',p.parameters['integer_payload_bits'],'peak',peak_memory())


if __name__=='__main__':main()
