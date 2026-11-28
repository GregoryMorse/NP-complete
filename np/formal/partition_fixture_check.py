"""Shared independent arithmetic/model/inverse checker for typed partition maps."""
from np.formal.check_numeric_ilp import strict_equal,word
from np.lab import models


def words(n):return [tuple(bool(u>>i&1) for i in range(n)) for u in range(2**n)]


def check_ordinary(row,p,q,encode,decode):
    assert row['valid_input'] is True and set(row)=={'case','valid_input','route','parameters','source_count',
        'target_count','raw_count','phase','forward','sources','targets'}
    expected=dict(n=len(q.items),items=list(q.items),item_bits=q.item_bits,
                  payload=len(q.items)*q.item_bits)
    strict_equal(row['parameters'],expected)
    sw=words(len(p.items));tw=words(len(q.items))
    source={w for w in sw if sum(x for x,b in zip(p.items,w) if b)==p.target}
    assert len(row['forward'])==len(sw)
    for u,(w,item) in enumerate(zip(sw,row['forward'])):
        strict_equal(item,dict(u=u,accepted=w in source));assert p.accepts(w)==(w in source)
    observed=set()
    for item in row['sources']:
        assert set(item)=={'source','image','source_back'}
        w=word(item['source'],len(p.items));image=word(item['image'],len(q.items));back=word(item['source_back'],len(p.items))
        assert w in source and w not in observed and image==encode(w) and back==w
        assert q.accepts(image) and decode(image)==w;observed.add(w)
    assert observed==source
    target=set();raw=set();assert len(row['targets'])==len(tw)
    for u,(w,item) in enumerate(zip(tw,row['targets'])):
        raw_good=2*sum(x for x,b in zip(q.items,w) if b)==sum(q.items)
        good=(not w or not w[0]) and raw_good;expected=dict(u=u,accepted=good)
        assert q.accepts(w) is good
        if raw_good:raw.add(w)
        if good:
            decoded=decode(w);assert decoded in source and encode(decoded)==w
            expected.update(decoded=list(decoded),target_back=list(w));target.add(w)
        strict_equal(item,expected)
    actual=list(models(q));original=list(models(p))
    assert len(actual)==len(set(actual)) and set(actual)==target
    assert len(original)==len(set(original)) and set(original)==source
    assert target=={encode(w) for w in source}
    strict_equal(row['source_count'],len(source));strict_equal(row['target_count'],len(target))
    strict_equal(row['raw_count'],len(raw));assert len(raw)==(2 if q.items else 1)*len(source)
    if not q.items:assert row['phase'] is None
    else:
        forward=[];backward=[]
        for w in tw:
            if w not in target:continue
            for tag in (False,True):
                image=tuple(not b for b in w) if tag else w
                forward.append(dict(source=list(w),tag=tag,image=list(image),back=list(w),back_tag=tag))
        for w in tw:
            if w not in raw:continue
            normalized=tuple(not b for b in w) if w[0] else w
            backward.append(dict(target=list(w),decoded=list(normalized),tag=w[0],back=list(w)))
        strict_equal(row['phase'],dict(forward=forward,backward=backward))
    stats=dict(valid_profiles=1,source_worlds=len(sw),target_worlds=len(tw),
        source_inverses=len(source),target_inverses=len(target),phase_inverses=len(raw),
        positive_profiles=int(bool(source)),zero_profiles=int(not source),
        strict_positive_controls=int(len(raw)>len(source)))
    return stats,source,target


def check_sum_map(row,p,q,encode,decode):
    sw=words(len(p.items));tw=words(len(q.items))
    original={w for w in sw if sum(a for a,b in zip(p.items,w) if b)==p.target}
    target={w for w in tw if sum(a for a,b in zip(q.items,w) if b)==q.target}
    assert len(row['forward'])==len(sw) and len(row['targets'])==len(tw)
    for u,(w,item) in enumerate(zip(sw,row['forward'])):
        strict_equal(item,dict(u=u,accepted=w in original));assert p.accepts(w)==(w in original)
    seen=set()
    for item in row['sources']:
        assert set(item)=={'source','image','source_back'}
        w=word(item['source'],len(p.items));image=word(item['image'],len(q.items))
        back=word(item['source_back'],len(p.items))
        assert w in original and w not in seen and image==encode(w) and back==w
        assert image in target and decode(image)==w;seen.add(w)
    assert seen==original
    for u,(w,item) in enumerate(zip(tw,row['targets'])):
        expected=dict(u=u,accepted=w in target);assert q.accepts(w)==(w in target)
        if w in target:
            decoded=decode(w)
            assert decoded in original and encode(decoded)==w
            expected.update(decoded=list(decoded),target_back=list(w))
        strict_equal(item,expected)
    assert target=={encode(w) for w in original}
    for r,truth in ((p,original),(q,target)):
        actual=list(models(r));assert len(actual)==len(set(actual)) and set(actual)==truth
    strict_equal(row['source_count'],len(original));strict_equal(row['target_count'],len(target))
    return dict(valid_profiles=1,source_worlds=len(sw),target_worlds=len(tw),source_inverses=len(original),
        target_inverses=len(target),positive_profiles=int(bool(original)),zero_profiles=int(not original))
