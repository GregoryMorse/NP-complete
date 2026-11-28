"""Independent complete-world checks of the actual typed normalization codecs."""
import copy
import json
from np.encodings.subset_sum import normalize
from np.families.numeric import Partition,SubsetSum
from np.formal.check_numeric_ilp import strict_equal,word
from np.lab import models
from np.testing.sum_normalization import cases,expected_parameters,reference_partition
from np.transforms.numeric import partition_to_sum

INVENTORY={c['id']:c for c in cases()}


def words(n):
    return [tuple(bool(u>>i&1) for i in range(n)) for u in range(2**n)]


def source(c):
    if c['kind']=='partition':return Partition(c['items'],c['bits'])
    return SubsetSum(c['items'],c['target'],c['bits'],c['target_bits'])


def check_record(row):
    c=row['case']
    strict_equal(c,INVENTORY[c['id']])
    try:p=source(c)
    except (TypeError,ValueError):
        strict_equal(set(row),{'case','valid_input','error'})
        assert row['valid_input'] is False and type(row['error']) is str and row['error']
        return dict(invalid_profiles=1)
    assert row['valid_input'] is True
    assert set(row)=={'case','valid_input','route','parameters','source_raw_count',
                      'source_normalized_count','target_count','phase','forward','sources','targets'}
    partition=c['kind']=='partition';packed=row['route']=='packed'
    assert row['route'] in (('reference','packed') if partition else ('packed',))
    base=reference_partition(p) if partition else p
    q=normalize(base) if packed else base
    strict_equal(row['parameters'],expected_parameters(base,packed))
    r=partition_to_sum(p) if partition and packed else None
    if r:strict_equal(r.target.parameters,q.parameters)

    def encode(w):return r.encode(w) if r else (w[1:] if partition and w else w)
    def decode(w):return r.decode(w) if r else ((False,)+w if partition and p.items else w)

    n=len(p.items);source_worlds=words(n);target_worlds=words(len(q.items))
    accepted=set();raw=set()
    assert len(row['forward'])==len(source_worlds)
    for u,(w,item) in enumerate(zip(source_worlds,row['forward'])):
        value=sum(a for a,b in zip(p.items,w) if b)
        raw_good=2*value==sum(p.items) if partition else value==p.target
        good=(not w or not w[0]) and raw_good if partition else raw_good
        assert p.accepts(w) is good
        expected=dict(u=u,accepted=good)
        if partition:expected['raw']=raw_good
        strict_equal(item,expected)
        if good:accepted.add(w)
        if raw_good:raw.add(w)
    observed=set()
    for item in row['sources']:
        assert set(item)=={'source','image','source_back'}
        w=word(item['source'],n);image=word(item['image'],len(q.items));back=word(item['source_back'],n)
        assert w in accepted and w not in observed and image==encode(w) and back==w
        assert decode(image)==w and q.accepts(image)
        observed.add(w)
    assert observed==accepted
    targets=set();assert len(row['targets'])==len(target_worlds)
    for u,(w,item) in enumerate(zip(target_worlds,row['targets'])):
        good=sum(a for a,b in zip(q.items,w) if b)==q.target
        assert q.accepts(w) is good
        expected=dict(u=u,accepted=good)
        if good:
            decoded=decode(w);assert decoded in accepted and encode(decoded)==w
            expected.update(decoded=list(decoded),target_back=list(w));targets.add(w)
        strict_equal(item,expected)
    actual=list(models(q));assert len(actual)==len(set(actual)) and set(actual)==targets
    assert len(targets)==len(accepted) and {encode(w) for w in accepted}==targets
    strict_equal(row['source_raw_count'],len(raw))
    strict_equal(row['source_normalized_count'],len(accepted))
    strict_equal(row['target_count'],len(targets))
    phase_pairs=0
    if partition and n:
        forward=[];backward=[]
        for w in source_worlds:
            if w not in accepted:continue
            for tag in (False,True):
                image=tuple(not b for b in w) if tag else w
                forward.append(dict(source=list(w),tag=tag,image=list(image),back=list(w),back_tag=tag))
        for w in source_worlds:
            if w not in raw:continue
            normalized=tuple(not b for b in w) if w[0] else w
            backward.append(dict(target=list(w),decoded=list(normalized),tag=w[0],back=list(w)))
        strict_equal(row['phase'],dict(forward=forward,backward=backward));phase_pairs=len(forward)
        assert len(raw)==2*len(accepted)
    else:
        assert row['phase'] is None and len(raw)==len(accepted)
    bp=base.parameters['integer_payload_bits'];qp=q.parameters['integer_payload_bits']
    if packed:
        assert normalize(q)==q and len(q.items)<=len(base.items)
        assert q.item_bits<=base.item_bits and q.target_bits<=base.target_bits and qp<=bp
        assert q.item_bits==max(1,max(q.items,default=0).bit_length())
        assert q.target_bits==max(1,q.target.bit_length())
    if partition:assert qp<=n*p.item_bits+n+p.item_bits
    return dict(profiles=1,source_worlds=len(source_worlds),target_worlds=len(target_worlds),
        source_inverses=len(accepted),target_inverses=len(targets),phase_inverses=phase_pairs,
        positive_profiles=int(bool(accepted)),zero_profiles=int(not accepted),
        empty_profiles=int(n==0),strict_raw_controls=int(partition and n>0 and bool(accepted)),
        strict_payload_improvements=int(packed and qp<bp),
        positive_payload_improvements=int(packed and qp<bp and bool(accepted)),
        resolved_profiles=int(packed and base.target>sum(base.items)),
        zero_free_profiles=int(not partition and bool(accepted) and 0 in p.items),
        padded_profiles=int('padded' in c['label']),wide_profiles=int('wide' in c['label']),
        partition_reference=int(partition and not packed),partition_packed=int(partition and packed),
        sum_packed=int(not partition))


def check_fixtures(output):
    stats={};seen=set()
    for line in output.splitlines():
        if not line.strip():continue
        row=json.loads(line);c=row['case'];key=(c['id'],row.get('route','invalid'))
        assert key not in seen;seen.add(key)
        for k,v in check_record(row).items():stats[k]=stats.get(k,0)+v
    expected=set()
    for c in INVENTORY.values():
        try:source(c)
        except (ValueError,TypeError):routes=('invalid',)
        else:routes=('reference','packed') if c['kind']=='partition' else ('packed',)
        expected.update((c['id'],r) for r in routes)
    assert seen==expected
    for key in ('positive_profiles','zero_profiles','strict_raw_controls','positive_payload_improvements',
                'resolved_profiles','zero_free_profiles','invalid_profiles','wide_profiles','padded_profiles'):
        assert stats[key]>0
    return stats


def sample_records(output):
    rows=[json.loads(line) for line in output.splitlines() if line.strip()]
    selected={}
    for row in rows:
        c=row['case'];key=(c['kind'],c['label'],row.get('route','invalid'))
        # Keep representative positive, zero and multi-model controls per scenario.
        key+=((row.get('target_count',0)>0),(row.get('target_count',0)>1))
        selected.setdefault(key,row)
    return list(selected.values())


def reject_corruptions(rows):
    base=next(r for r in rows if r.get('route')=='packed' and r['case']['kind']=='partition'
              and r['sources'] and r['parameters']['n']>0)
    empty=next(r for r in rows if r.get('route')=='packed' and not r['case']['items'])
    free=next(r for r in rows if r.get('route')=='packed' and r['case']['label']=='zero-free-choices'
              and r['parameters']['n']>0)
    negative=next(r for r in rows if r.get('route')=='packed' and not r['sources'])
    invalid=next(r for r in rows if not r['valid_input'])
    edits=[]
    def add(name,original,edit):
        r=copy.deepcopy(original);edit(r);edits.append((name,r))
    for key in ('n','target','item_bits','target_bits','payload'):
        add('wrong-'+key,base,lambda r,key=key:r['parameters'].__setitem__(key,r['parameters'][key]+1))
    add('wrong-tail',base,lambda r:r['parameters']['items'].__setitem__(0,999))
    for key in ('source_raw_count','source_normalized_count','target_count'):
        add('wrong-'+key,base,lambda r,key=key:r.__setitem__(key,r[key]+1))
    add('missing-source-world',base,lambda r:r['forward'].pop())
    add('missing-target-world',base,lambda r:r['targets'].pop())
    add('missing-source-model',base,lambda r:r['sources'].pop())
    add('duplicate-source-model',base,lambda r:r['sources'].append(copy.deepcopy(r['sources'][0])))
    add('wrong-source-inverse',base,lambda r:r['sources'][0]['source_back'].__setitem__(0,True))
    add('integer-as-image-bit',base,lambda r:r['sources'][0]['image'].__setitem__(0,0))
    add('wrong-target-inverse',base,lambda r:r['targets'][-1].__setitem__('target_back',[]))
    add('wrong-phase-tag',base,lambda r:r['phase']['forward'][0].__setitem__('back_tag',True))
    add('wrong-raw-empty-factor',empty,lambda r:r.__setitem__('source_raw_count',2))
    add('delete-zero-free-coordinate',free,lambda r:r['parameters'].__setitem__('n',0))
    add('lost-free-model',free,lambda r:r['sources'].pop())
    add('invented-model',negative,lambda r:r.__setitem__('target_count',1))
    add('accepted-invalid-input',invalid,lambda r:r.__setitem__('valid_input',True))
    add('wrong-validity-type',base,lambda r:r.__setitem__('valid_input',1))
    rejected=[]
    for name,row in edits:
        try:check_record(row)
        except (AssertionError,KeyError,ValueError,TypeError):rejected.append(name)
        else:raise AssertionError('Accepted corrupted normalization fixture: '+name)
    return rejected
