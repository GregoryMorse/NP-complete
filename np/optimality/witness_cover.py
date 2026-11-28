"""Replayable witness-choice/weighted-cover exclusions.

Discovery is untrusted. A complete trace partitions every computed witness
choice and supplies a cover refutation at its leaves. NPFormal.WitnessCover
checks the same finite object without trusting a solver's numerical bound.
"""
from itertools import combinations
import time

from .exact import digest
from .spec import assignments,decoded_boundary,semantic_catalog


class FeasibleCover(ValueError):
    def __init__(self,chosen):
        self.chosen=tuple(chosen)
        super().__init__('a feasible cover prevents this exclusion')


def _data(spec,max_literals):
    entries=semantic_catalog(spec);worlds=tuple(assignments(spec))
    groups=tuple(tuple(u for u in worlds if decoded_boundary(spec,u)==x)
        for x,wanted in enumerate(spec.relation) if wanted)
    bad=sum(1<<u for u in worlds if not spec.relation[decoded_boundary(spec,u)])
    full=sum(1<<u for u in worlds)
    weights=tuple(len(c) if max_literals is not None else 0 for c,_ in entries)
    required=1 if spec.contract=='decision' else spec.factor
    return entries,worlds,groups,bad,full,weights,required


def certify_exclusion(spec,slots,*,max_literals=None,max_nodes=2_000_000,seconds=60):
    if type(slots) is not int or not 0<=slots<=64:
        raise ValueError('bounded nonnegative clause budget required')
    if max_literals is not None and (type(max_literals) is not int or max_literals<0):
        raise ValueError('nonnegative literal budget required')
    if type(max_nodes) is not int or max_nodes<1 or not 0<seconds<=3600:
        raise ValueError('bounded positive discovery resources required')
    entries,worlds,groups,bad,full,weights,required=_data(spec,max_literals)
    if len(groups)>64:raise ValueError('at most 64 positive fibers')
    started=time.monotonic();nodes=0;room=max_literals or 0
    def tick():
        nonlocal nodes
        nodes+=1
        if nodes>max_nodes or time.monotonic()-started>seconds:
            raise TimeoutError('witness-cover trace discovery incomplete')
    def cover(pool,left,budget,uncovered,chosen=()):
        tick()
        if not uncovered:raise FeasibleCover(chosen)
        if not left:return ['exhausted']
        affordable=[c for c in pool if weights[c]<=budget]
        union=0
        for c in affordable:union|=entries[c][1]
        missing=uncovered&~union
        if missing:return ['missing',(missing&-missing).bit_length()-1]
        maximum=max(((entries[c][1]&uncovered).bit_count() for c in pool),default=0)
        if left*maximum<uncovered.bit_count():return ['capacity',maximum]
        rows=[u for u in worlds if uncovered>>u&1]
        pivot=min(rows,key=lambda u:sum(bool(entries[c][1]>>u&1) for c in affordable))
        options=sorted((c for c in affordable if entries[c][1]>>pivot&1),
            key=lambda c:-(entries[c][1]&uncovered).bit_count())
        remaining=list(pool);branches=[]
        for c in options:
            remaining.remove(c)
            child=cover(tuple(remaining),left-1,budget-weights[c],uncovered&~entries[c][1],chosen+(c,))
            branches.append((c,child))
        trace=['missing',pivot]
        for c,child in reversed(branches):trace=['split',c,child,trace]
        return trace
    def witnesses(depth,pool):
        tick();killed=0
        for c in pool:killed|=entries[c][1]
        surviving_bad=(full&~killed)&bad
        if surviving_bad:return ['obstruction',(surviving_bad&-surviving_bad).bit_length()-1]
        if depth==len(groups):return ['cover',cover(pool,slots,room,bad)]
        return ['branch',[[list(selected),witnesses(depth+1,tuple(c for c in pool
            if not any(entries[c][1]>>u&1 for u in selected)))]
            for selected in combinations(groups[depth],required)]]
    trace=witnesses(0,tuple(range(len(entries))))
    certificate=dict(schema_version=1,kind='witness_cover_trace_v1',specification=spec.json(),
        specification_sha256=digest(spec.json()),max_clauses=slots,max_literals=max_literals,
        minimum_models_per_positive_fiber=required,upper_fiber_bound=None,
        trace=trace,discovery_nodes=nodes,elapsed_seconds=time.monotonic()-started,
        scope='All subsets of the complete frozen catalogue at these declared slots; positive fibers need at least the stated number. No unrestricted reduction optimality.',
        global_reduction_optimality=False)
    replay(spec,certificate)
    certificate['independently_proven']=True
    return certificate


def replay(spec,certificate):
    if certificate.get('kind')!='witness_cover_trace_v1' or certificate.get('schema_version')!=1:
        raise ValueError('unsupported witness-cover certificate')
    if certificate.get('specification_sha256')!=digest(spec.json()) or digest(certificate.get('specification'))!=digest(spec.json()):
        raise ValueError('certificate specification mismatch')
    slots=certificate['max_clauses'];limit=certificate['max_literals']
    if type(slots) is not int or not 0<=slots<=64 or (limit is not None and (type(limit) is not int or limit<0)):
        raise ValueError('invalid certificate budget')
    entries,worlds,groups,bad,full,weights,required=_data(spec,limit)
    if certificate['minimum_models_per_positive_fiber']!=required or certificate['upper_fiber_bound'] is not None:
        raise ValueError('unsupported fiber-bound substitution')
    def cover(t,pool,left,room,rows):
        tag=t[0]
        if tag=='exhausted':return len(t)==1 and left==0 and bool(rows)
        if tag=='missing':
            u=t[1]
            return len(t)==2 and type(u) is int and u in rows and all(not(entries[c][1]>>u&1) or weights[c]>room for c in pool)
        if tag=='capacity':
            cap=t[1]
            return len(t)==2 and type(cap) is int and cap>=0 and left*cap<len(rows) and all(sum(bool(entries[c][1]>>u&1) for u in rows)<=cap for c in pool)
        if tag=='split':
            if len(t)!=4 or type(t[1]) is not int or t[1] not in pool:return False
            c=t[1];rest=tuple(d for d in pool if d!=c)
            return cover(t[3],rest,left,room,rows) and (left==0 or weights[c]>room or
                cover(t[2],rest,left-1,room-weights[c],tuple(u for u in rows if not(entries[c][1]>>u&1))))
        return False
    negative=tuple(u for u in worlds if bad>>u&1)
    def witnesses(t,depth,pool):
        tag=t[0]
        if tag=='obstruction':
            return len(t)==2 and type(t[1]) is int and t[1] in negative and all(not(entries[c][1]>>t[1]&1) for c in pool)
        if tag=='cover':return len(t)==2 and cover(t[1],pool,slots,limit or 0,negative)
        if tag!='branch' or len(t)!=2 or depth>=len(groups):return False
        expected=tuple(combinations(groups[depth],required));branches=t[1]
        if len(branches)!=len(expected) or tuple(tuple(b[0]) for b in branches)!=expected:return False
        return all(witnesses(child,depth+1,tuple(c for c in pool if not any(entries[c][1]>>u&1 for u in selected)))
            for selected,child in branches)
    try:
        accepted=witnesses(certificate['trace'],0,tuple(range(len(entries))))
    except (IndexError,KeyError,TypeError,OverflowError) as error:
        raise ValueError('malformed witness-cover trace') from error
    if not accepted:
        raise ValueError('witness-cover certificate rejected')
    return True


def lean_trace(trace):
    def cover(t):
        if t[0]=='split':return f'(.split {t[1]} {cover(t[2])} {cover(t[3])})'
        if t[0]=='exhausted':return '.exhausted'
        return f'(.{t[0]} {t[1]})'
    tag=trace[0]
    if tag=='obstruction':return '(.obstruction '+str(trace[1])+')'
    if tag=='cover':return '(.cover '+cover(trace[1])+')'
    if tag!='branch':raise ValueError('unknown witness trace node')
    branches=trace[1];body='(.obstruction 0)'
    for selected,child in reversed(branches):
        body='(if selected == ['+','.join(map(str,selected))+'] then '+lean_trace(child)+' else '+body+')'
    return '(.branch (fun selected => '+body+'))'
