"""Witness layouts and exact fields for indexed Subset Sum to positive Partition.

The reference keeps the historical ternary/two-anchor layout. The default uses
the proved binary-tag portfolio and the smaller fixed three-free-bit candidate.
No constructor in this module calls a solver or another public reduction.
"""
from dataclasses import dataclass

from np.families.models import width


@dataclass(frozen=True)
class PartitionPlan:
    source_items: tuple
    items: tuple
    mode: str

    @property
    def parameters(self):
        n=len(self.items);bits=width(self.items)
        return dict(n=n,b_a=bits,integer_payload_bits=n*bits,witness_bits=n,
            indexed_items=True,complementation='quotiented_first_false',
            empty_partition='one_witness')

    def encode(self,w):
        if self.mode=='empty':return ()
        if self.mode=='false':return (False,)
        if self.mode=='free_three':
            code=(30,44,52,56,76,84,88,98)[sum(int(b)<<i for i,b in enumerate(w))]
            return tuple(bool(code>>i&1) for i in range(7))
        choices=tuple(b for a,v in zip(self.source_items,w)
            for b in ((v,not v) if a==0 else (v,)))
        if self.mode in ('reference','legacy','single_low'):
            choices=tuple(not b for b in choices)
        prefix=(False,) if self.mode.startswith('single_') else (False,True)
        return prefix+choices

    def decode(self,w):
        if self.mode in ('empty','false'):return ()
        if self.mode=='free_three':
            code=sum(int(b)<<i for i,b in enumerate(w))
            index=(30,44,52,56,76,84,88,98).index(code)
            return tuple(bool(index>>i&1) for i in range(3))
        choices=w[1:] if self.mode.startswith('single_') else w[2:]
        if self.mode in ('reference','legacy','single_low'):
            choices=tuple(not b for b in choices)
        result=[];index=0
        for a in self.source_items:
            result.append(choices[index]);index+=2 if a==0 else 1
        return tuple(result)


def reference_plan(p):
    """Frozen ternary-tag/two-anchor construction, including its empty layout."""
    total=sum(p.items)
    if p.target>total:return PartitionPlan(p.items,(1,),'false')
    values=[];goal=p.target;tag=total+1
    for a in p.items:
        if a:values.append(a)
        else:
            values.extend((tag,tag));goal+=tag;tag*=3
    items=(sum(values)+1-goal,goal+1)+tuple(values)
    return PartitionPlan(p.items,items,'legacy')


def partition_plan(p):
    total=sum(p.items)
    if p.target>total:return PartitionPlan(p.items,(1,),'false')
    if not p.items:return PartitionPlan(p.items,(),'empty')
    if p.items==(0,0,0) and p.target==0:
        return PartitionPlan(p.items,(1,1,2,2,2,3,3),'free_three')
    values=[];shift=0;tag=max(p.target,total-p.target)+1
    for a in p.items:
        if a:values.append(a)
        else:
            values.extend((tag,tag));shift+=tag;tag*=2
    tail=tuple(values)
    if 2*p.target<total:
        return PartitionPlan(p.items,(total-2*p.target,)+tail,'single_low')
    if total<2*p.target:
        return PartitionPlan(p.items,(2*p.target-total,)+tail,'single_high')
    reference=(total-p.target+shift+1,p.target+shift+1)+tail
    parity=(1,1)+tuple(2*a for a in tail)
    cost=lambda a:len(a)*width(a)
    return PartitionPlan(p.items,reference,'reference') if cost(reference)<=cost(parity) else (
        PartitionPlan(p.items,parity,'parity2'))
