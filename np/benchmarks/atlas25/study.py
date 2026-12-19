"""Audit the fixed boundary, every placement implication, and the blocked projection."""
from collections import defaultdict, Counter
from itertools import combinations, permutations


def inspect(rows):
    # This audit uses the archived generator's literal numbering.
    # The native proof procedure never reads a pattern or a letter.
    wide=[r for r in rows if len(r)==132]
    if len(wide)!=1 or list(map(abs,wide[0]))!=list(range(1,133)):
        raise ValueError("unexpected projection")
    blocker=wide[0]
    word="".join(str(1+(-x-1)%4) for x in blocker if x<0)
    if len(word)!=33 or word[:4]!="1234":
        raise ValueError("blocked word")
    if any((v<0)!=(j%4+1==int(word[j//4])) for j,v in enumerate(blocker)):
        raise ValueError("non-one-hot blocker")
    pins={c[0] for c in rows if len(c)==1}
    if pins!={-x for x in blocker[:16]}:
        raise ValueError("unexpected symmetry pins")
    mutex={frozenset((-x,-y)) for i in range(0,132,4)
           for x,y in combinations(range(i+1,i+5),2)}
    adj=defaultdict(set)
    demands=[]
    for c in rows:
        if len(c)==30:
            demands.append(c)
        elif len(c)==2:
            if frozenset(c) in mutex:
                mutex.remove(frozenset(c))
            elif c[0]<-132 and c[1]>0:
                adj[-c[0]].add(c[1])
            else:
                raise ValueError("unexpected binary clause")
        elif len(c) not in (1,132):
            raise ValueError("unexpected side constraint")
    selectors={x for r in demands for x in r}
    if mutex or len(demands)!=24 or len(selectors)!=720 or min(selectors)<=132:
        raise ValueError("incomplete cover")
    words=set()
    for row in demands:
        pattern=set()
        for t,x in enumerate(row):
            # The positive closure of any collection of placements is
            # just the union of the individual closures.
            seen,queue={x},[x]
            for u in queue:
                for v in adj.get(u,()):
                    if v not in seen:
                        seen.add(v)
                        queue.append(v)
            letters=sorted(v-1 for v in seen if v<=132)
            if seen & selectors!={x} or [v//4 for v in letters]!=list(range(t,t+4)):
                raise ValueError("nonlocal placement")
            pattern.add("".join(str(v%4+1) for v in letters))
        if len(pattern)!=1:
            raise ValueError("misaligned starts")
        words.update(pattern)
    if words!={"".join(p) for p in permutations("1234")}:
        raise ValueError("not a permutation cover")
    starts={i:word[i:i+4] for i in range(30) if word[i:i+4] in words}
    if set(starts.values())!=words:
        raise ValueError("incomplete word")
    return word,words,dict(word=word,starts=sorted(starts),gaps=sorted(set(range(30))-starts.keys()),
                           pins=len(pins),implications=sum(map(len,adj.values())),placements=len(selectors))


def components(words,lag):
    edges={(u,v) for u in words for v in words if u!=v and
           any(u[k:]==v[:-k] for k in range(1,lag+1))}
    part={u:u for u in words}
    for u,v in sorted(edges):
        x,y=part[u],part[v]
        part={w:x if a==y else a for w,a in part.items()}
    return part,len(edges)


def count(words,slots):
    # Enumerate selected starts of distinct required patterns only.
    # A group's last selected start consumes the following gap.
    part,_=components(words,1)
    groups=set(part.values())
    visits=Counter()
    solutions=[]
    def walk(t,known,missing,spare,reserved):
        visits[t]+=1
        if t==slots:
            if not missing:
                solutions.append("".join(known))
            return
        if not reserved:
            for w in sorted(missing):
                if all(x=="?" or x==y for x,y in zip(known[t:t+4],w)):
                    remain=missing-{w}
                    final=all(part[z]!=part[w] for z in remain)
                    walk(t+1,known[:t]+w+known[t+4:],remain,spare,final)
        if reserved or spare:
            walk(t+1,known,missing,spare-int(not reserved),False)
    walk(0,"1234"+"?"*(slots-1),words,slots+1-len(words)-len(groups),False)
    return dict(nodes=sum(visits.values()),visits=[visits[i] for i in range(slots+1)],solutions=solutions)


def study(rows):
    word,words,result=inspect(rows)
    for lag in (1,2):
        part,arcs=components(words,lag)
        result["lag_le_"+str(lag)]=dict(arcs=arcs,groups=sorted(Counter(part.values()).values()))
    # Only after contracting an uninterrupted run of all four
    # rotations is there a unique external successor at lag two.
    part,_=components(words,1)
    route={}
    for w in words:
        last=w[3:]+w[:3]
        options={v for v in words if part[v]!=part[w] and last[2:]==v[:2]}
        if options!={w[1:3]+w[0]+w[3]}:
            raise ValueError("unexpected full-run continuation")
        route[w]=options.pop()
    if any(route[route[route[w]]]!=w for w in words):
        raise ValueError("expected three runs per orbit")
    a="1234"
    result["zero_spare_entries"]=[a,route[a],route[route[a]],route[route[route[a]]]]
    result["short"]=count(words,29)
    result["tight"]=count(words,30)
    if result["tight"]["solutions"]!=[word] or result["short"]["solutions"]:
        raise ValueError("enumeration disagrees")
    return result
