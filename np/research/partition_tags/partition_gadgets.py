"""Bounded deterministic search; every count is independently world-enumerated."""
import hashlib
from itertools import combinations_with_replacement,product
import json
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from np.optimality.memory import limit_memory,peak_memory
from np.encodings.partition_forward import partition_plan
from np.families.numeric import SubsetSum
from np.testing.zero_blocks import encode_partition_three,decode_partition_three


def count_raw(items):
    total=sum(items)
    if total%2:return 0
    target=total//2;counts=[1]+[0]*target
    for value in items:
        for t in range(target,value-1,-1):counts[t]+=counts[t-value]
    return counts[target]


def main():
    memory=limit_memory(200);start=time.monotonic();profiles=worlds=0;found=[]
    for n in range(1,8):
        for items in combinations_with_replacement(range(1,8),n):
            raw=[];normalized=[];profiles+=1
            for w in product((False,True),repeat=n):
                worlds+=1
                if 2*sum(a for a,b in zip(items,w) if b)==sum(items):
                    raw.append(w)
                    if not w[0]:normalized.append(w)
            assert len(raw)==count_raw(items)==2*len(normalized)
            if len(normalized)==8:
                bits=max(items).bit_length()
                found.append(dict(items=items,n=n,item_bits=bits,payload=n*bits))
    best=min(found,key=lambda r:(r['payload'],r['n'],r['item_bits'],r['items']))
    assert best==dict(items=(1,1,2,2,2,3,3),n=7,item_bits=2,payload=14)
    p=SubsetSum((0,0,0),0,1,1);plan=partition_plan(p)
    assert plan.items==best['items'] and plan.parameters['integer_payload_bits']==14
    source=list(product((False,True),repeat=3));target=set();raw_count=0
    for w in product((False,True),repeat=7):
        good=2*sum(a for a,b in zip(best['items'],w) if b)==sum(best['items'])
        raw_count+=good
        if good and not w[0]:
            target.add(w);decoded=decode_partition_three(w)
            assert encode_partition_three(decoded)==plan.encode(decoded)==w
            assert plan.decode(w)==decoded
    assert {encode_partition_three(w) for w in source}==target
    assert len(target)==8 and raw_count==16
    for w in source:assert decode_partition_three(plan.encode(w))==plan.decode(plan.encode(w))==w
    paths=[Path(__file__).resolve(),ROOT/'np/encodings/partition_forward.py',ROOT/'np/testing/zero_blocks.py']
    result=dict(successful=True,canonical_admission=False,lower_bound_admission=False,novelty='unestablished',
        profiles=profiles,worlds=worlds,candidates=found,best=best,
        search_bound=dict(positive_items=True,sorted_weights=True,min_n=1,max_n=7,max_weight=7,normalized_models=8),
        sorted_scope='Raw counts are invariant under coordinate permutation; nonempty normalized counts are raw/2. The search enumerates sorted representatives.',
        scope='Bounded exhaustive Python search with independent DP and full-world counts, and actual ordinary codec tests. No unrestricted item/field/payload optimum or literature-first claim. The direct point improves the former 7-item,3-bit composed reference to 7 items,2 bits.',
        sha256={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        memory=memory,peak_job_commit_bytes=peak_memory(),elapsed_seconds=time.monotonic()-start)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('Bounded search:',profiles,'profiles;',worlds,'worlds;',len(found),'attainments; best',best)


if __name__=='__main__':main()
