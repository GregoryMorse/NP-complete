"""Independent exhaustive cases, arithmetic and codecs for the typed forward portfolio.

This oracle does not call the typed constructors whose emitted maps it checks.
"""
import copy
from contextlib import closing
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from np.families.numeric import SubsetSum,Partition
from np.formal.check_numeric_ilp import strict_equal,word
from np.lab import models
from np.optimality.memory import limit_memory,peak_memory
from np.transforms.numeric import sum_to_partition,sum_to_partition_reference
from np.testing.zero_blocks import encode_partition_three,decode_partition_three
from np.formal.partition_fixture_check import check_ordinary,check_sum_map,words
from np.formal.fixture_stream import rows as stream_rows


def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def cases():
    result=[]
    def add(a,t,label,padding=0,bits=None,target_bits=None):
        result.append(dict(id=f'zero/{len(result):04d}',items=list(a),target=t,
            bits=max(1,max(a,default=0).bit_length())+padding if bits is None else bits,
            target_bits=max(1,t.bit_length())+padding if target_bits is None else target_bits,label=label))
    for n in range(5):
        for a in product(range(3),repeat=n):
            for t in range(sum(a)+2):add(a,t,'complete-nonnegative')
    for n in (5,6):
        for a in ((0,)*n,(0,)*(n-1)+(1,),(0,1)*(n//2)+(0,)*(n%2),(1,)*n):
            for t in sorted({0,sum(a)//2,sum(a),sum(a)+1}):add(a,t,'zero-and-count-boundaries')
    for a in ((),(0,),(0,0,0),(0,1,0),(1,1,1,1,0),(2,0,5,0,7),(0,2,0,2)):
        for t in sorted({0,sum(a)//2,sum(a),sum(a)+1}):add(a,t,'padded-header',17)
    for exponent in (7,8,31,63,127,128):
        edge=1<<exponent
        for a in ((0,edge),(edge-1,0,1),(0,0,edge+1),(0,edge-1,edge,0)):
            for t in sorted({0,edge-1,edge,sum(a),sum(a)+1}):add(a,t,'wide-boundary',2)
    invalid=[((-1,),0,2,1),((True,),0,2,1),((1.5,),0,2,1),((2,),0,1,1),
        ((0,),0,0,1),((0,),0,True,1),((),0,0,1),((0,),-1,2,2),((0,),True,2,2),
        ((0,),1.5,2,2),((0,),2,2,1),((0,),0,2,0),((0,),0,2,True),((),0,2,-1),((0,)*7,0,1,1)]
    for a,t,bA,bT in invalid:add(a,t,'invalid-format',bits=bA,target_bits=bT)
    return result


INVENTORY={c['id']:c for c in cases()}


def source(c):
    p=SubsetSum(c['items'],c['target'],c['bits'],c['target_bits'])
    if len(p.items)>6:raise ValueError('six source bits required')
    return p


def expanded(p):
    total=sum(p.items);radius=max(p.target,total-p.target);base=radius+1;values=[];tag=base
    for a in p.items:
        if a:values.append(a)
        else:values.extend((tag,tag));tag*=2
    z=p.items.count(0);h=base*(2**z-1);target=p.target+h
    q=SubsetSum(values,target,max(1,max(values,default=0).bit_length()),max(1,target.bit_length()))
    return q,dict(zeros=z,radius=radius,base=base,tag_mass=h)


def encode_zero(a,w):return tuple(b for x,v in zip(a,w) for b in ((v,not v) if x==0 else (v,)))


def decode_zero(a,w):
    result=[];index=0
    for x in a:result.append(w[index]);index+=2 if x==0 else 1
    return tuple(result)


def routes(p):
    q,_=expanded(p);total=sum(q.items)
    return ['zero_sum','zero_portfolio','production_portfolio','zero_reference']+(['zero_single'] if q.target<=total and total!=2*q.target else [])+(
        ['zero_parity2'] if total==2*q.target else [])


def partition_output(p,q,route):
    total=sum(q.items);choice=route
    if route=='production_portfolio':
        if p.items==(0,0,0) and p.target==0:
            return Partition((1,1,2,2,2,3,3),2),encode_partition_three,decode_partition_three,'free_three'
        return partition_output(p,q,'zero_portfolio')
    if route=='zero_portfolio':
        if p.target>sum(p.items):choice='false'
        elif not p.items and p.target==0:choice='empty'
        elif 2*q.target!=total:choice='zero_single'
        else:
            reference=(total+1-q.target,q.target+1)+q.items
            parity=(1,1)+tuple(2*a for a in q.items)
            cost=lambda a:len(a)*max(1,max(a,default=0).bit_length())
            choice='zero_reference' if cost(reference)<=cost(parity) else 'zero_parity2'
    if choice=='empty':
        values=();enc=lambda w:();dec=lambda w:()
    elif choice=='false':
        values=(1,);enc=lambda w:(False,);dec=lambda w:()
    elif choice=='zero_reference':
        values=(1,) if q.target>total else (total+1-q.target,q.target+1)+q.items
        enc=lambda w:(False,True)+tuple(not b for b in encode_zero(p.items,w))
        dec=lambda w:decode_zero(p.items,tuple(not b for b in w[2:]))
    elif choice=='zero_single':
        values=(abs(total-2*q.target),)+q.items;low=2*q.target<total
        enc=lambda w:(False,)+tuple(not b for b in encode_zero(p.items,w)) if low else (False,)+encode_zero(p.items,w)
        dec=lambda w:decode_zero(p.items,tuple(not b for b in w[1:]) if low else w[1:])
    else:
        assert choice=='zero_parity2'
        values=(1,1)+tuple(2*a for a in q.items)
        enc=lambda w:(False,True)+encode_zero(p.items,w)
        dec=lambda w:decode_zero(p.items,w[2:])
    return Partition(values,max(1,max(values,default=0).bit_length())),enc,dec,choice


def expected_keys():
    result=[]
    for c in INVENTORY.values():
        try:p=source(c)
        except (ValueError,TypeError):options=['invalid']
        else:options=routes(p)
        result.extend((c['id'],route) for route in options)
    return result


def check_keys(keys):
    assert keys==expected_keys() and len(keys)==len(set(keys)),'missing, repeated or substituted route'


def batches():
    result=[];start=0;worlds=0
    for index,c in enumerate(INVENTORY.values()):
        try:p=source(c)
        except (ValueError,TypeError):cost=1
        else:
            q,_=expanded(p);cost=0
            for route in routes(p):
                if route=='zero_sum':n=len(q.items)
                else:n=len(partition_output(p,q,route)[0].items)
                cost+=2**n
        if worlds+cost>40000 and index>start:
            result.append((start,index-start,worlds));start=index;worlds=0
        worlds+=cost
    result.append((start,len(INVENTORY)-start,worlds))
    assert sum(amount for _,amount,_ in result)==len(INVENTORY)
    return result


def check_sum(row,p,q,info):
    assert row['valid_input'] is True and set(row)=={'case','valid_input','route','parameters','zero_info',
        'source_count','target_count','forward','sources','targets'}
    strict_equal(row['zero_info'],info)
    strict_equal(row['parameters'],dict(n=len(q.items),items=list(q.items),target=q.target,
        item_bits=q.item_bits,target_bits=q.target_bits,payload=q.parameters['integer_payload_bits']))
    return check_sum_map(row,p,q,lambda w:encode_zero(p.items,w),lambda w:decode_zero(p.items,w))


def check_record(row):
    c=row['case'];strict_equal(c,INVENTORY[c['id']])
    try:p=source(c)
    except (ValueError,TypeError):
        assert set(row)=={'case','valid_input','error'} and row['valid_input'] is False
        assert type(row['error']) is str and row['error'];return dict(invalid_profiles=1)
    route=row['route'];assert route in routes(p)
    q,info=expanded(p);total=sum(q.items)
    if route=='zero_sum':
        stats=check_sum(row,p,q,info)
        exponent=len(p.items)+p.item_bits+p.target_bits;z=info['zeros']
        assert len(q.items)==len(p.items)+z and sum(q.items)==sum(p.items)+2*info['tag_mass']
        assert q.item_bits<=exponent+z+1 and q.target_bits<=exponent+z
        assert q.parameters['integer_payload_bits']<=(2*len(p.items))*(2*len(p.items)+p.item_bits+p.target_bits+1)+(2*len(p.items)+p.item_bits+p.target_bits)
        reference=[];tag=sum(p.items)+1;reference_target=p.target
        for a in p.items:
            if a:reference.append(a)
            else:reference.extend((tag,tag));reference_target+=tag;tag*=2
        if p.target<=sum(p.items):
            assert all(a<=b for a,b in zip(q.items,reference)) and q.target<=reference_target
            assert q.item_bits<=max(1,max(reference,default=0).bit_length())
        stats['zero_sum_profiles']=1
    else:
        r,enc,dec,choice=partition_output(p,q,route)
        if route=='production_portfolio':
            actual=sum_to_partition(p)
            assert actual.target==r,'production output differs from the independent oracle'
            enc,dec=actual.encode,actual.decode
        stats,_,_=check_ordinary(row,p,r,enc,dec)
        stats[route+'_profiles']=1
        if route=='production_portfolio':
            base=partition_output(p,q,'zero_portfolio')[0]
            old=sum_to_partition_reference(p).target
            payload=r.parameters['integer_payload_bits']
            assert payload<=base.parameters['integer_payload_bits']<=old.parameters['integer_payload_bits']
            assert payload<=(2*len(p.items)+2)*(4*len(p.items)+p.item_bits+p.target_bits+2)
            stats['production_'+choice]=1
            stats['production_strict_legacy_savings']=int(payload<old.parameters['integer_payload_bits'])
            stats['production_strict_base_savings']=int(payload<base.parameters['integer_payload_bits'])
        if route=='zero_portfolio':
            old=sum_to_partition_reference(p).target
            assert r.parameters['integer_payload_bits']<=old.parameters['integer_payload_bits']
            stats['portfolio_'+choice]=1
            stats['portfolio_strict_legacy_savings']=int(r.parameters['integer_payload_bits']<old.parameters['integer_payload_bits'])
        if route=='zero_reference' and p.target<=sum(p.items):
            old=sum_to_partition_reference(p).target
            assert len(r.items)==len(old.items) and all(a<=b for a,b in zip(r.items,old.items))
            assert r.item_bits<=old.item_bits
            stats['strict_legacy_payload_savings']=int(r.parameters['integer_payload_bits']<old.parameters['integer_payload_bits'])
            stats['positive_legacy_payload_savings']=int(row['source_count']>0 and r.parameters['integer_payload_bits']<old.parameters['integer_payload_bits'])
    stats.update(has_zero_profiles=int(0 in p.items),all_zero_profiles=int(bool(p.items) and not any(p.items)),
        empty_profiles=int(not p.items),padded_profiles=int(c['label']=='padded-header'),
        wide_profiles=int(c['label']=='wide-boundary'),impossible_profiles=int(p.target>sum(p.items)))
    return stats


def reject_corruptions(rows,keys):
    s=next(r for r in rows if r.get('route')=='zero_sum' and r['sources'] and 0 in r['case']['items'])
    p=next(r for r in rows if r.get('route')=='zero_reference' and r['sources'] and 0 in r['case']['items'])
    invalid=next(r for r in rows if not r['valid_input']);edits=[]
    def add(name,base,edit):
        row=copy.deepcopy(base);edit(row);edits.append((name,row))
    for key in ('n','target','item_bits','target_bits','payload'):
        add('wrong-'+key,s,lambda r,key=key:r['parameters'].__setitem__(key,r['parameters'][key]+1))
    for key in ('zeros','radius','base','tag_mass'):
        add('wrong-'+key,s,lambda r,key=key:r['zero_info'].__setitem__(key,r['zero_info'][key]+1))
    add('wrong-positive-tag',s,lambda r:r['parameters']['items'].__setitem__(0,0))
    for key in ('source_count','target_count'):
        add('wrong-'+key,s,lambda r,key=key:r.__setitem__(key,r[key]+1))
    for key in ('forward','targets','sources'):
        add('missing-'+key,s,lambda r,key=key:r[key].pop())
    add('duplicate-source',s,lambda r:r['sources'].append(copy.deepcopy(r['sources'][0])))
    add('lost-zero-choice',s,lambda r:r['sources'][0]['image'].__setitem__(1,r['sources'][0]['image'][0]))
    add('wrong-source-inverse',s,lambda r:r['sources'][0]['source_back'].__setitem__(0,not r['sources'][0]['source_back'][0]))
    add('integer-as-bit',s,lambda r:r['sources'][0]['image'].__setitem__(0,0))
    index=next(i for i,v in enumerate(s['targets']) if v['accepted'])
    add('wrong-target-inverse',s,lambda r:r['targets'][index]['target_back'].__setitem__(0,not r['targets'][index]['target_back'][0]))
    add('wrong-target-decoder',s,lambda r:r['targets'][index]['decoded'].__setitem__(0,not r['targets'][index]['decoded'][0]))
    add('missing-raw-factor',p,lambda r:r.__setitem__('raw_count',r['source_count']))
    add('wrong-phase-inverse',p,lambda r:r['phase']['forward'][0].__setitem__('back_tag',True))
    add('accepted-invalid',invalid,lambda r:r.__setitem__('valid_input',True))
    rejected=[]
    for name,row in edits:
        try:check_record(row)
        except (AssertionError,ValueError,TypeError,KeyError,IndexError):rejected.append(name)
        else:raise AssertionError('Accepted corrupted zero codec: '+name)
    for name,bad in [('missing-route',keys[:-1]),('duplicate-route',keys+[keys[0]]),
        ('substituted-route',[(c,'zero_sum' if r=='zero_reference' else r) for c,r in keys])]:
        try:check_keys(bad)
        except AssertionError:rejected.append(name)
        else:raise AssertionError('Accepted corrupted coverage: '+name)
    return rejected

