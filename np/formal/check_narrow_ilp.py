"""Independent complete-world oracle for the one-bit-RHS XOR family."""
import json
from itertools import product
from np.classic import BinaryILP
from np.lab import models
from np.encodings.linear_equality import projected_xor_unit
from np.formal.check_numeric_ilp import strict_equal


def word(u,n):
    return tuple(bool(u>>i&1) for i in range(n))


def code(bits):
    return sum(1<<i for i,b in enumerate(bits) if b)


def check(h, matrix=None):
    n=h+3
    matrix=matrix if matrix is not None else [[0]*h+[-1,1,1],[0]*(h+1)+[-1,-1]]
    p=projected_xor_unit(h) if matrix==[[0]*h+[-1,1,1],[0]*(h+1)+[-1,-1]] else BinaryILP(n,matrix,[0,-1],2,1)
    truths=[all(sum(a for a,b in zip(row,word(u,n)) if b)<=rhs
                for row,rhs in zip(matrix,[0,-1])) for u in range(2**n)]
    target={word(u,n) for u,good in enumerate(truths) if good}
    actual=list(models(p))
    assert len(actual)==len(set(actual)) and set(actual)==target
    fibers=[];forward=[];backward=[]
    for x,y in product((False,True),repeat=2):
        completions=[w for w in target if w[-2:]==(x,y)]
        fibers.append(len(completions))
        assert len(completions)==(2**h if x!=y else 0)
        if x==y:continue
        for tag in range(2**h):
            bits=word(tag,h)+(True,x,y)
            assert bits in target and p.accepts(bits)
            decoded=(bits[-2:],code(bits[:h]))
            assert decoded==((x,y),tag)
            forward.append([int(x)+2*int(y),tag,code(bits)])
    for bits in sorted(target,key=code):
        ports,tag=bits[-2:],code(bits[:h])
        restored=word(tag,h)+(True,)+ports
        assert restored==bits and bits[h] is True and ports[0]!=ports[1]
        backward.append([code(bits),int(ports[0])+2*int(ports[1]),tag,code(restored)])
    factor=2**h
    assert len(target)==2*factor and len(target)//factor==2
    if h:assert len(target)>2
    return dict(h=h,variables=n,rows=matrix,rhs=[0,-1],coefficient_bits=2,rhs_bits=1,
        nonzeros=sum(a!=0 for row in matrix for a in row),dense_payload_bits=4*h+14,
        factor=factor,boundary_counts=fibers,target_truth=truths,
        source_inverses=forward,target_inverses=backward)


def check_record(actual):
    h=actual['h']
    if type(h) is not int or not 0<=h<=8:
        raise AssertionError('Unsupported finite narrow-ILP profile')
    for entry in actual['source_inverses']:
        if len(entry)!=5 or any(type(v) is not int for v in entry) or entry[3:]!=entry[:2]:
            raise AssertionError('Ordinary source inverse differs')
    normalized=dict(actual,source_inverses=[entry[:3] for entry in actual['source_inverses']])
    strict_equal(normalized,check(h))


def check_fixtures(output):
    records=[json.loads(line) for line in output.splitlines() if line.strip()]
    if [r['h'] for r in records]!=list(range(9)):
        raise AssertionError('Incomplete or repeated narrow-ILP profiles')
    for row in records:check_record(row)
    return dict(profiles=len(records),boundary_worlds=4*len(records),
        target_valuations=sum(len(r['target_truth']) for r in records),
        source_inverses=sum(len(r['source_inverses']) for r in records),
        target_inverses=sum(len(r['target_inverses']) for r in records),
        exact_profiles=1,strict_profiles=8)


def reject_corruptions(examples):
    import copy
    rejected=[]
    for name,matrix in (
        ('omitted-active-coefficient',[[0,1,1],[0,-1,-1]]),
        ('wrong-active-sign',[[1,1,1],[0,-1,-1]]),
        ('wrong-source-sign',[[-1,-1,1],[0,-1,-1]]),
        ('extra-allowed-11',[[-2,1,1],[0,-1,-1]])):
        try:check(0,matrix)
        except AssertionError:rejected.append(name)
        else:raise AssertionError('Accepted wrong native constructor: '+name)
    base=examples[0]
    mutations=(
        ('wrong-factor',lambda r:r.__setitem__('factor',2)),
        ('wrong-payload',lambda r:r.__setitem__('dense_payload_bits',12)),
        ('wrong-boundary-count',lambda r:r['boundary_counts'].__setitem__(0,1)),
        ('missing-world',lambda r:r['target_truth'].pop()),
        ('integer-as-truth',lambda r:r['target_truth'].__setitem__(0,0)),
        ('wrong-source-back',lambda r:r['source_inverses'][0].__setitem__(3,0)),
        ('wrong-target-back',lambda r:r['target_inverses'][0].__setitem__(3,0)),
        ('duplicate-source',lambda r:r['source_inverses'].append(r['source_inverses'][0])),
        ('missing-model',lambda r:r['target_inverses'].pop()))
    for name,mutate in mutations:
        row=copy.deepcopy(base);mutate(row)
        try:check_record(row)
        except (AssertionError,KeyError,TypeError,ValueError,IndexError):rejected.append(name)
        else:raise AssertionError('Accepted corrupted typed fixture: '+name)
    return rejected


