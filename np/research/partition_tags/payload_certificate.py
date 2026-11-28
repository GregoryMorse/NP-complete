"""Finite premises for the written free-three Partition payload proof.

This is a replayable mathematical certificate, not a Lean admission. The
unbounded-to-finite reduction is explained in PAYLOAD_PROOF.md.
"""
import copy
import hashlib
from itertools import product
import json
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from np.optimality.memory import limit_memory,peak_memory
from np.testing.zero_blocks import (encode_three,decode_three,
    encode_partition_three,decode_partition_three)

CHAINS=(0,0,1,0,2,2,1,0,3,3,4,3,5,2,1,0)
STRICT_MASKS=(54,58,86,90,102,106,112,150,154,166,170,176,198,202,208,224)
FIELDS=('n','raw','normalized')


def worlds(items):
    return [w for w in product((False,True),repeat=len(items))
        if 2*sum(a for a,b in zip(items,w) if b)==sum(items)]


def counts(items):
    models=worlds(items)
    return dict(n=len(items),raw=len(models),
        normalized=sum(not w or not w[0] for w in models))


def dynamic_raw(items):
    # A separate generating-function calculation; no assignment enumeration.
    coefficients={0:1}
    for a in items:
        previous=coefficients;coefficients=dict(previous)
        for s,c in previous.items():coefficients[s+a]=coefficients.get(s+a,0)+c
    return 0 if sum(items)%2 else coefficients.get(sum(items)//2,0)


def certificate():
    return dict(schema_version=1,chains=list(CHAINS),
        two_bit_six=[dict(items=list(a),**counts(a))
            for a in product((1,2,3),repeat=6)],
        two_bit_seven=[dict(items=list(a),**counts(a))
            for a in product((1,2,3),repeat=7)],
        unit=[counts((1,)*n) for n in range(16)])


def check(data):
    assert set(data)=={'schema_version','chains','two_bit_six','two_bit_seven','unit'}
    assert type(data['schema_version']) is int and data['schema_version']==1
    chains=data['chains']
    assert len(chains)==16 and set(chains)==set(range(6))
    assert all(type(c) is int for c in chains)
    for u,v in product(range(16),repeat=2):
        if chains[u]==chains[v]:assert u&v in (u,v)
    rows=data['two_bit_six']
    assert len(rows)==729
    for row,a in zip(rows,product((1,2,3),repeat=6)):
        assert set(row)=={'items',*FIELDS} and row['items']==list(a)
        assert all(type(value) is int for value in row['items'])
        assert all(type(row[k]) is int for k in FIELDS)
        raw=dynamic_raw(a)
        assert row['n']==6 and row['raw']==raw and 2*row['normalized']==raw
        # Strong enough for normalized 8*q, and raw 8*q with q>=2.
        assert not (row['normalized']>=8 and row['normalized']%4==0)
    seven=data['two_bit_seven']
    assert len(seven)==2187
    for row,a in zip(seven,product((1,2,3),repeat=7)):
        assert set(row)=={'items',*FIELDS} and row['items']==list(a)
        assert all(type(value) is int for value in row['items'])
        assert all(type(row[k]) is int for k in FIELDS)
        raw=dynamic_raw(a)
        assert row['n']==7 and row['raw']==raw and 2*row['normalized']==raw
        assert row['normalized']<16
    assert len(data['unit'])==16
    for n,row in enumerate(data['unit']):
        assert set(row)==set(FIELDS) and all(type(row[k]) is int for k in FIELDS)
        raw=dynamic_raw((1,)*n)
        assert row['n']==n and row['raw']==raw
        assert row['normalized']==(1 if n==0 else raw//2)
        if 6<=n<14:assert not (row['normalized']>=8 and row['normalized']%4==0)
        if n>=6:assert not (row['normalized']>=16 and row['normalized']%8==0)
        if 5<=n<10:assert raw!=8
    return dict(ordered_six_item_profiles=len(rows),ordered_seven_item_profiles=len(seven),
        unit_profiles=len(data['unit']),
        independently_enumerated_worlds=729*64+2187*128+sum(2**n for n in range(16)),
        normalized_six_item_spectrum=sorted({r['normalized'] for r in rows}),
        normalized_seven_item_spectrum=sorted({r['normalized'] for r in seven}))


def attaining_codecs():
    source=list(product((False,True),repeat=3))
    raw_items=(1,1,1,1,2);normalized_items=(1,1,2,2,2,3,3)
    raw=set(worlds(raw_items))
    normalized={w for w in worlds(normalized_items) if not w[0]}
    assert len(raw)==len(normalized)==8
    assert {encode_three(w) for w in source}==raw
    assert {encode_partition_three(w) for w in source}==normalized
    for w in source:
        assert decode_three(encode_three(w))==w
        assert decode_partition_three(encode_partition_three(w))==w
    for w in raw:assert encode_three(decode_three(w))==w
    for w in normalized:assert encode_partition_three(decode_partition_three(w))==w
    strict=set(worlds(normalized_items))
    images=set()
    for w,tag in product(source,(False,True)):
        image=encode_partition_three(w)
        if tag:image=tuple(not b for b in image)
        images.add(image)
        phase=image[0]
        normal=tuple(not b for b in image) if phase else image
        assert (decode_partition_three(normal),phase)==(w,tag)
    assert images==strict and len(strict)==16 and len(strict)//2==len(source)
    normalized_strict_items=(1,1,2,2,3,3,3,3)
    normalized_strict={w for w in worlds(normalized_strict_items) if not w[0]}
    strict_images=set()
    for w,tag in product(source,(False,True)):
        code=sum(int(b)<<i for i,b in enumerate(w))+8*int(tag)
        mask=STRICT_MASKS[code]
        image=tuple(bool(mask&(1<<i)) for i in range(8));strict_images.add(image)
        decoded=STRICT_MASKS.index(sum(int(b)<<i for i,b in enumerate(image)))
        assert (tuple(bool(decoded&(1<<i)) for i in range(3)),bool(decoded&8))==(w,tag)
        assert STRICT_MASKS[decoded]==mask
    assert strict_images==normalized_strict and len(normalized_strict)==16
    assert len(normalized_strict)//2==len(source)
    return dict(raw_exact=dict(items=raw_items,n=5,item_bits=2,payload=10,factor=1),
        normalized_exact=dict(items=normalized_items,n=7,item_bits=2,payload=14,factor=1),
        raw_strict=dict(items=normalized_items,n=7,item_bits=2,payload=14,factor=2),
        normalized_strict=dict(items=normalized_strict_items,n=8,item_bits=2,payload=16,factor=2),
        source_worlds=8,attaining_target_worlds=32+128+256,
        ordinary_source_inverse_pairs=48,ordinary_target_inverse_pairs=48)


def corruptions(data):
    edits=[('missing-profile',lambda d:d['two_bit_six'].pop()),
        ('missing-seven-profile',lambda d:d['two_bit_seven'].pop()),
        ('wrong-count',lambda d:d['two_bit_six'][0].__setitem__('raw',16)),
        ('wrong-normalization',lambda d:d['two_bit_six'][0].__setitem__('normalized',8)),
        ('zero-weight',lambda d:d['two_bit_six'][0]['items'].__setitem__(0,0)),
        ('empty-count',lambda d:d['unit'][0].__setitem__('normalized',0)),
        ('chain-noncomparable',lambda d:d['chains'].__setitem__(1,d['chains'][2])),
        ('boolean-counter',lambda d:d['unit'][0].__setitem__('raw',True))]
    rejected=[]
    for name,edit in edits:
        bad=copy.deepcopy(data);edit(bad)
        try:check(bad)
        except (AssertionError,KeyError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('accepted corrupt certificate: '+name)
    return rejected


def main():
    start=time.monotonic();memory=limit_memory(150)
    data=certificate();stats=check(data);attainment=attaining_codecs()
    paths=[Path(__file__).resolve(),Path(__file__).with_name('PAYLOAD_PROOF.md'),
        ROOT/'np/testing/zero_blocks.py',ROOT/'np/formal/NPFormal/Numeric/SpernerFour.lean']
    result=dict(successful=True,canonical_admission=False,lean_admission=False,
        proof_level='written universal format bound with independently replayed finite premises',
        novelty='unestablished',whole_reduction_optimality=False,
        scope='Positive indexed integer Partition weights, a positive common unsigned item field b, payload N*b, eight free source witnesses. Normalized targets fix the first bit false, except the empty target has one witness. Raw targets retain both complementary orientations. Arbitrary witness codecs are allowed; no retained-source-coordinate assumption is used. Decision-only has no counting contract.',
        minima=dict(normalized_exact=14,normalized_uniform_with_factor_one_allowed=14,
            raw_exact=10,raw_uniform_with_factor_one_allowed=10,raw_strict_uniform=14,
            normalized_strict_uniform=16,decision=0),
        lower_bounds_only={},
        stats=stats,attainment=attainment,rejected_corruptions=corruptions(data),
        certificate=data,
        sha256={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        memory=memory,peak_job_commit_bytes=peak_memory(),elapsed_seconds=time.monotonic()-start)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print({k:result[k] for k in ('successful','canonical_admission','minima','stats','rejected_corruptions','peak_job_commit_bytes')})


if __name__=='__main__':main()
