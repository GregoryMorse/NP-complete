"""Independent all-world checks of binary versus ternary zero-item tags."""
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
from np.transforms.numeric import sum_to_partition_reference as sum_to_partition
from np.optimality.memory import limit_memory,peak_memory


def data(items,target,base):
    total=sum(items)
    if target>total:return (1,),0
    values=[];goal=target;zeros=0
    for a in items:
        if a:values.append(a)
        else:
            tag=(total+1)*base**zeros
            values.extend((tag,tag));goal+=tag;zeros+=1
    return (sum(values)+1-goal,goal+1)+tuple(values),zeros


def encode(items,w):
    expanded=tuple(b for a,v in zip(items,w) for b in ((v,not v) if a==0 else (v,)))
    return (False,True)+tuple(not b for b in expanded)


def decode(items,w):
    selected=tuple(not b for b in w[2:]);result=[];index=0
    for a in items:
        result.append(selected[index]);index+=2 if a==0 else 1
    return tuple(result)


def main():
    start=time.monotonic();memory=limit_memory(200)
    cases=[(a,t) for n in range(6) for a in product(range(3),repeat=n) for t in range(sum(a)+2)]
    cases += [((0,)*z,0) for z in range(6,13)]
    cases += [((0,0,0,(1<<b)-1,1<<b),t) for b in (7,31,63,127,128)
              for t in (0,(1<<b)-1,1<<b,(1<<(b+1))-1,1<<(b+1))]
    stats=dict(cases=0,source_worlds=0,target_worlds=0,source_inverses=0,target_inverses=0,
               complete_profiles=0,model_set_profiles=0,strict_bit_improvements=0,
               raw_control_profiles=0,strict_positive_controls=0,zero_controls=0)
    examples=[]
    for a,t in cases:
        p=SubsetSum(a,t,max(1,max(a,default=0).bit_length()),max(1,t.bit_length()))
        old=sum_to_partition(p);values,z=data(a,t,2)
        q=Partition(values,max(1,max(values,default=0).bit_length()))
        source={w for w in product((False,True),repeat=len(a)) if sum(x for x,b in zip(a,w) if b)==t}
        actual=list(models(q));target=set(actual)
        assert len(actual)==len(target)
        expected={encode(a,w) for w in source}
        assert target==expected and len(target)==len(source)
        assert len(values)==len(old.target.items) and all(x<=y for x,y in zip(values,old.target.items))
        assert q.item_bits<=old.target.item_bits
        if t<=sum(a):
            h=(sum(a)+1)*(2**z-1)
            assert values[:2]==(sum(a)-t+h+1,t+h+1)
            assert len(values)==len(a)+z+2
            maximum=max(max(a,default=0),h+1+max(t,sum(a)-t))
            assert max(values)==maximum and q.item_bits==max(1,maximum.bit_length())
            assert q.parameters['integer_payload_bits']==(len(a)+z+2)*q.item_bits
            assert q.item_bits<=(sum(a)+1).bit_length()+z
            assert q.item_bits<=p.item_bits+(len(a)+1).bit_length()+z
            tags=[(sum(a)+1)<<j for j in range(z)]
            assert sum(tags)==h
            assert all(tag==sum(a)+1+sum(tags[:j]) for j,tag in enumerate(tags))
        else:
            assert q.items==(1,) and q.item_bits==1 and q.parameters['integer_payload_bits']==1
        for w in source:assert decode(a,encode(a,w))==w
        for w in target:assert encode(a,decode(a,w))==w
        if len(values)<=12:
            worlds=list(product((False,True),repeat=len(values)))
            assert {w for w in worlds if q.accepts(w)}==target
            raw={w for w in worlds if 2*sum(x for x,b in zip(values,w) if b)==sum(values)}
            assert raw==target|{tuple(not b for b in w) for w in target}
            assert len(raw)==2*len(source) and len(raw)//2==len(source)
            if source:
                assert len(raw)>len(source)
                stats['strict_positive_controls']+=1
            else:stats['zero_controls']+=1
            stats['raw_control_profiles']+=1
            stats['target_worlds']+=len(worlds);stats['complete_profiles']+=1
        else:stats['model_set_profiles']+=1
        if q.item_bits<old.target.item_bits:
            stats['strict_bit_improvements']+=1
            if len(examples)<8:examples.append(dict(items=a,target=t,new_values=values,
                old_values=old.target.items,new_bits=q.item_bits,old_bits=old.target.item_bits,
                source_count=len(source),target_count=len(target)))
        stats['cases']+=1;stats['source_worlds']+=2**len(a)
        stats['source_inverses']+=len(source);stats['target_inverses']+=len(target)
    result=dict(successful=True,production_admission=False,stats=stats,examples=examples,
        scope='Historical binary-pair versus frozen ternary two-anchor reference comparison. Complete exact and raw factor-two control worlds for at most 12 target bits; other cases compare complete normalized native model sets. This receipt does not describe the newer registered production policy; its universal proofs and production checks are recorded separately in PARTITION_FORWARD.md.',
        sha256={str(p.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (Path(__file__).resolve(),ROOT/'np/transforms/numeric.py',ROOT/'np/encodings/partition_forward.py',ROOT/'np/families/numeric.py',ROOT/'np/lab.py')},
        memory=memory,peak_job_commit_bytes=peak_memory(),elapsed_seconds=time.monotonic()-start)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(stats,'peak',peak_memory(),flush=True)


if __name__=='__main__':main()
