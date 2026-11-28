"""Complete small numeric worlds, declared-width boundaries and invalid formats."""
from itertools import product
from np.testing.numeric_ilp import cases as numeric_cases


def cases():
    result = []

    def add(kind, items, bits, label, target=0, target_bits=1):
        result.append(dict(id=f'normalize/{len(result):04d}',kind=kind,items=list(items),bits=bits,
                           label=label,target=target,target_bits=target_bits))

    for n in range(6):
        for items in product(range(1,4), repeat=n):
            add('partition',items,max(1,max(items,default=0).bit_length()),'complete-positive')
    for n in range(6):
        for items in ((1,)*n,(2,)*n,tuple(range(1,n+1))):
            add('partition',items,max(1,max(items,default=0).bit_length())+17,'padded-header')
    for exponent in (7,8,31,63,127,128):
        edge=1<<exponent
        for items in ((edge,),(edge-1,),(edge,edge),(edge,edge-1,1),(edge+1,edge-1),
                      (edge,edge,1),(1,edge-1,edge)):
            add('partition',items,max(items).bit_length()+2,'wide-boundary')
    for items,bits in (((0,),1),((-1,),2),((1,0),2),((1,),0),((2,),1),((True,),2),
                       ((1,),True),((),0),((),True),((1,),-1),((1.5,),2)):
        add('partition',items,bits,'invalid-format')
    for c in numeric_cases():
        if c['kind']=='sum':
            add('sum',c['upper'],c['bits'][0],c['label'],c['ceiling'],c['bits'][1])
    for n in range(7):
        add('sum',(0,)*n,128,'zero-free-choices',0,128)
        add('sum',(0,)*n,128,'zero-infeasible',1,128)
    for exponent in (7,8,31,63,127,128):
        edge=1<<exponent
        for items in ((),(0,),(1,2,3),(edge-1,)):
            add('sum',items,exponent+4,'wide-impossible-target',edge+1,exponent+4)
    for items,bits,target,target_bits in (((-1,),2,0,1),((True,),2,1,1),((1.5,),2,1,1),
            ((2,),1,1,1),((1,),0,1,1),((1,),True,1,1),((),0,0,1),
            ((1,),2,-1,2),((1,),2,True,2),((1,),2,1.5,2),((1,),2,2,1),
            ((1,),2,1,0),((1,),2,1,True),((),2,0,-1),((),2,0,True)):
        add('sum',items,bits,'invalid-format',target,target_bits)
    return result


def reference_partition(problem):
    """Retained literal pre-packing constructor; independent of production default."""
    from np.families.numeric import SubsetSum
    if not problem.items: items,target=(),0
    elif sum(problem.items)%2: items,target=(),1
    else: items,target=problem.items[1:],sum(problem.items)//2
    return SubsetSum(items,target,problem.item_bits,max(1,target.bit_length()))


def expected_parameters(problem, resolve):
    """Independent arithmetic vector, without constructing the target instance."""
    items=list(problem.items);target=problem.target
    if resolve and target>sum(items): items,target=[],1
    bA=max(1,max(items,default=0).bit_length()) if resolve else problem.item_bits
    bT=max(1,target.bit_length()) if resolve else problem.target_bits
    return dict(n=len(items),items=items,target=target,item_bits=bA,target_bits=bT,
                payload=len(items)*bA+bT)
