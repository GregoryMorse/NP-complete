"""Exhaustive small-value tests for the ustack gadgets (run: python3 cryptids/test_ustack.py)."""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'native')]
import ustack
def go(prog, queue=(), steps=2_000_000):
    g,halts,_,_,_=ustack.build(prog+[('halt',)], queue=queue)
    how,q,tape,h,n=ustack.run(g,steps)
    assert how=='halt' and (q,tape.get(h,'B')) in halts, (how,q,tape.get(h,'B'),prog)
    return ustack.stack(tape)
def P(vals): return [('push',v,f'v{i}') for i,v in enumerate(vals)]
R=range(0,6)
bad=0
for x,y in itertools.product(R,R):
    v=['v0','v1']
    cases={
      'dup0': (P([x,y])+[('dup','v1','d')], [x,y,y]),
      'dup1': (P([x,y])+[('dup','v0','d')], [x,y,x]),
      'drop': (P([x,y])+[('drop',)], [x]),
      'inc0': (P([x,y])+[('inc','v1')], [x,y+1]),
      'inc1': (P([x,y])+[('inc','v0')], [x+1,y]),
      'add':  (P([x,y])+[('add','s')], [x+y]),
      'rem1': (P([x,y])+[('remove','v0')], [y]),
      'rem2': (P([x,y,3])+[('remove','v0')], [y,3]),
      'mul1': (P([x,y])+[('mul','v0')], [x,x*y]),
      'mul2': (P([x,2,y])+[('mul','v0')], [x,2,x*y]),
      'repl': (P([x,y,2])+[('replace','v0')], [2,y]),
    }
    if y>=1:
        cases['dec0']=(P([x,y])+[('dec','v1')],[x,y-1])
        cases['div1']=(P([y,x])+[('div','v0')],[y,x//y])
        cases['mod1']=(P([y,x])+[('mod','v0')],[y,x%y])
        cases['div2']=(P([y,3,x])+[('div','v0')],[y,3,x//y])
        cases['mod2']=(P([y,3,x])+[('mod','v0')],[y,3,x%y])
    if x>=1:
        cases['dec1']=(P([x,y])+[('dec','v0')],[x-1,y])
    if x>=y:
        cases['sub']=(P([x,y])+[('sub','d')],[x-y])
    cases['jz']=(P([x,y])+[('jz','v0','Z'),('push',7,'n'),('goto','E'),('label','Z'),('push',9,'n'),('label','E')],[x,y,9 if x==0 else 7])
    cases['jzp']=(P([x,y])+[('jzp','Z'),('push',7,'n'),('goto','E'),('label','Z'),('push',9,'n'),('label','E')],[x,9 if y==0 else 7])
    cases['jeq1p']=(P([x,y])+[('jeq1p','Z'),('push',7,'n'),('goto','E'),('label','Z'),('push',9,'n'),('label','E')],[x,9 if y==1 else 7])
    cases['jltp']=(P([x,y])+[('jltp','v0','Z'),('push',7,'n'),('goto','E'),('label','Z'),('push',9,'n'),('label','E')],[x,9 if y<x else 7])
    cases['jltp2']=(P([x,1,y])+[('jltp','v0','Z'),('push',7,'n'),('goto','E'),('label','Z'),('push',9,'n'),('label','E')],[x,1,9 if y<x else 7])
    for name,(prog,want) in cases.items():
        try:
            q,st=go(prog)
        except AssertionError as e:
            print('FAIL',name,x,y,e); bad+=1; continue
        if st!=want:
            print('WRONG',name,x,y,st,want); bad+=1
# queue
q,st=go(P([4])+[('pushq',),('push',2,'a'),('pushq',)],queue=[3,1])
assert (q, st) == ([2, 4, 3, 1], []), (q, st)
q,st=go([('popq','k'),('popq','j')],queue=[3,0,5])
assert (q, st) == ([3], [5, 0]), (q, st)
assert bad == 0, bad
bad = 0
for x,y,z in itertools.product(range(0,6),range(1,5),range(0,3)):
    for (i,j) in [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1)]:
        vals=[x,y,z]; names=['v0','v1','v2']
        X,Y=vals[i],vals[j]
        cases={'mulnew':X*Y,'addnew':X+Y}
        if Y>=1: cases.update(divnew=X//Y, modnew=X%Y)
        for k,want in cases.items():
            q,st=go(P(vals)+[(k,names[i],names[j],'r')])
            if st!=vals+[want]: print('WRONG',k,vals,i,j,st,want); bad+=1
    for k in range(3):
        q,st=go(P([x,y,z])+[('jeq1',f'v{k}','Z'),('push',7,'n'),('goto','E'),('label','Z'),('push',9,'n'),('label','E')])
        if st[-1]!=(9 if [x,y,z][k]==1 else 7): print('WRONG jeq1',k,x,y,z,st); bad+=1
    for n in (1,2,3):
        q,st=go(P([x,y,z])+[('dropn',n)])
        if st!=[x,y,z][:3-n]: print('WRONG dropn'); bad+=1
assert bad == 0, bad
print('ustack gadgets ok')
