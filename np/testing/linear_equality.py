"""Reusable signed equality boundaries and an independent integer-sum oracle."""
from itertools import product
from np.testing.numeric_ilp import cases as numeric_cases


def cases():
    result=[]
    def add(coefficients,target,label,source_bits=()):
        result.append(dict(id=f'unit-rhs/{len(result):04d}',coefficient=list(coefficients),
            target=target,label=label,source_bits=list(source_bits)))
    for n in range(4):
        for row in product(range(-2,3),repeat=n):
            lo=sum(a for a in row if a<0);hi=sum(a for a in row if a>0)
            for target in range(lo-1,hi+2):add(row,target,'complete-small-signed')
    for n in range(4,7):
        for row in ((0,)*n,(1,)+(0,)*(n-1),(-1,)+(0,)*(n-1)):
            for target in (-1,0,1):add(row,target,'many-unused-bits')
    for exponent in (7,8,31,63,127,128):
        scale=1<<exponent
        for target in (-scale-1,-scale,-1,0,1,scale,scale+1):
            add((0,scale,-scale),target,'wide-power-boundary')
    for c in numeric_cases():
        if c['kind']=='sum':add(c['upper'],c['ceiling'],'declared-subset-sum',c['bits'])
    return result


INVENTORY={c['id']:c for c in cases()}


def signed_width(values):
    return max([1]+[(z if z>=0 else -z-1).bit_length()+1 for z in values])


def parameters(c,division=False):
    a=c['coefficient'];target=c['target'];n=len(a)
    matrix=[a+[-target],[-x for x in a]+[target-1]]
    if division:matrix=[row+[0] for row in matrix]
    base=signed_width(a+[-x for x in a]);helper=signed_width([-target])
    width=signed_width([x for row in matrix for x in row])
    assert width==max(base,helper)
    assert signed_width([-target])==signed_width([target-1])
    return dict(n=n+1+int(division),matrix=matrix,rhs=[0,-1],coefficient_bits=width,rhs_bits=1,
        nonzeros=2*sum(x!=0 for x in a)+int(target!=0)+int(target!=1),
        payload_bits=2*(n+1+int(division))*width+2)


