"""Recover the signed face-turn transitions of the two retired planning CNFs.

All indices in the reconstructed state are local. Only the clause shape
and cardinalities are assumed. No file-specific variable ranges are used.
"""
from collections import Counter, defaultdict
from itertools import combinations


def require(test, reason):
    if not test:
        raise ValueError(reason)


def parse(a):
    binary={frozenset(c) for c in a if len(c)==2}
    eo=[c for c in a if 3<=len(c)<=6 and
        all(frozenset((-x,-y)) in binary for x,y in combinations(c,2))]
    layers=[tuple(sorted(c)) for c in eo if len(c)==6]
    faces={x:i for i,row in enumerate(layers) for x in row}
    children={-x:tuple(sorted(y for y in c if y!=x)) for c in eo if len(c)==4
              for x in c if -x in faces}
    require(len(layers)==17 and set(children)==set(faces),"expected 17 six-face layers")
    active=dict(faces)
    for x,r in children.items():
        for y in r:
            active[y]=faces[x]
    action=set(map(abs,active))
    require(len(action)==408,"overlapping turn family")
    units={c[0] for c in a if len(c)==1}
    fixed={abs(x):int(x>0) for x in units if abs(x) not in action}
    aliases=defaultdict(dict)
    adj=defaultdict(Counter)
    for c in binary:
        x,y=c
        if -x in faces and -y in faces and faces[-x]!=faces[-y]:
            adj[faces[-x]][faces[-y]]+=1
            adj[faces[-y]][faces[-x]]+=1
        if frozenset((-x,-y)) in binary and abs(x) not in action and abs(y) not in action:
            aliases[abs(x)][abs(y)]=int(x*y>0)
            aliases[abs(y)][abs(x)]=int(x*y>0)
    centers={x for x in fixed if len(aliases[x])>=8}
    require(len(centers)==18,"unexpected target constants")
    triples={frozenset(c) for c in a if len(c)==3}
    g=defaultdict(set)
    side=defaultdict(set)
    for c in triples:
        guards=[-x for x in c if -x in active]
        if len(guards)!=1:
            continue
        key=guards[0]
        x,y=sorted(c-{-key},key=abs)
        if frozenset((-key,-x,-y)) not in triples:
            continue
        if abs(x) in action or abs(y) in action:
            continue
        target=side if abs(x) in centers or abs(y) in centers else g
        target[key].add((abs(x),abs(y),int(x*y>0)))
    chain=[i for i in adj if len(adj[i])==1 and not any(-x in units for x in active if active[x]==i)]
    require(len(chain)==1,"layer orientation")
    for i in chain:
        chain.extend(j for j in adj[i] if j not in chain)
    require(len(chain)==17 and sum(map(len,adj.values()))==32,"expected a path")
    layers=[layers[i] for i in chain]
    wires=[{v for x in r for k in (x,*children[x]) for a,b,_ in g[k] for v in (a,b)} for r in layers]
    states=[a&b for a,b in zip(wires,wires[1:])]
    states=[wires[0]-states[0]]+states+[wires[-1]-states[-1]]
    require(all(len(s)==144 for s in states) and len(set.union(*states))==144*18,"state layers")
    return layers,children,units,centers,aliases,g,side,states,fixed,binary


def transitions(a):
    layers,children,units,centers,aliases,g,side,states,fixed,binary=parse(a)
    # Face guards copy the unaffected bits. These repeated identities
    # provide a signed coordinate frame on every layer.
    frames=[{x:(j,0) for j,x in enumerate(sorted(states[0]))}]
    actions=[]
    for t,faces in enumerate(layers):
        prev=frames[-1]
        def orient(edge):
            x,y,h=edge
            if x not in prev:
                x,y=y,x
            require(x in prev and y in states[t+1],"nonlocal action")
            i,neg=prev[x]
            return y,(i,h^neg)
        lookup={}
        for face in faces:
            for edge in g[face]:
                y,m=orient(edge)
                require(lookup.setdefault(y,m)==m,"conflicting unchanged wires")
        require(len(lookup)==len(set(i for i,_ in lookup.values()))==144,"identity alignment")
        frames.append(lookup)
        moves={}
        for face in faces:
            for turn in children[face]:
                perm=[None]*144
                require(len(g[face])==84 and len(g[turn])==60,"turn partition")
                for edge in g[face]|g[turn]:
                    y,(x,neg)=orient(edge)
                    j,h=lookup[y]
                    perm[j]=(x,neg^h)
                require(len({x for x,h in perm})==144,"nonpermutation")
                moves[tuple(perm)]=(face,turn)
        require(len(moves)==18 and (t==0 or moves.keys()==actions[0].keys()),"turn set changed")
        actions.append(moves)
    perms=sorted(actions[0])
    names=[[d[p] for p in perms] for d in actions]
    allowed=[[m for m,(x,y) in enumerate(r) if -x not in units and -y not in units] for r in names]
    # Every action-guarded equality involving a centre is an additional
    # restriction. Store it separately from the permutation itself.
    mapping={x:(t,j,h) for t,d in enumerate(frames) for x,(j,h) in d.items()}
    pins=[{} for s in states]
    for x,(t,j,h) in mapping.items():
        if x in fixed:
            pins[t][j]=fixed[x]^h
        for y,neg in aliases[x].items():
            if y in centers:
                v=fixed[y]^neg^h
                require(pins[t].setdefault(j,v)==v,"inconsistent pin")
    require(len(pins[0])==len(pins[-1])==144,"endpoints")
    return perms,names,allowed,pins,frames,side,centers,fixed,binary


def apply(state,perm):
    return tuple(state[i]^neg for i,neg in perm)


def compose(a,b):
    # Apply a then b.
    return tuple((a[i][0],a[i][1]^h) for i,h in b)


def pieces(perms,names,pins):
    # A cubie is the set of channels moved by exactly the same faces.
    signatures=defaultdict(list)
    for i in range(144):
        sig=tuple(sorted({names[0][j][0] for j,p in enumerate(perms) if p[i]!=(i,0)}))
        signatures[sig].append(i)
    require(Counter(map(len,signatures.values()))=={6:12,9:8},"piece sizes")
    groups=sorted(signatures.values(),key=lambda x:(len(x),x))
    owner={x:i for i,g in enumerate(groups) for x in g}
    # Map each location's bits to a common signed frame by BFS. Relative
    # transitions in this frame must form a cyclic group of order 2 or 3.
    maps=[]
    for perm in perms:
        trans={}
        for j,g in enumerate(groups):
            src={owner[perm[x][0]] for x in g}
            require(len(src)==1,"split cubie")
            i=src.pop()
            local=tuple((groups[i].index(perm[x][0]),perm[x][1]) for x in g)
            trans[i]=(j,local)
        require(len(trans)==20,"piece permutation")
        maps.append(trans)
    coordinates=[]
    for start,count,q in ((0,12,2),(12,8,3)):
        identity=tuple((i,0) for i in range(3*q))
        frames={start:identity}
        queue=[start]
        for i in queue:
            for move in maps:
                j,tr=move[i]
                if j not in frames:
                    frames[j]=compose(frames[i],tr)
                    queue.append(j)
        require(len(queue)==count,"piece orbit")
        def inv(p):
            rev=[None]*len(p)
            for i,(j,b) in enumerate(p):
                rev[j]=(i,b)
            return tuple(rev)
        rotations={compose(compose(frames[i],move[i][1]),inv(frames[move[i][0]]))
                   for move in maps for i in frames}
        require(len(rotations)==q and identity in rotations,"wrong orientation group")
        gen=min(rotations-{identity})
        rot=[identity]
        for _ in range(q-1):
            rot.append(compose(rot[-1],gen))
        require(set(rot)==rotations and compose(rot[-1],gen)==identity,"noncyclic")
        def read(t,i):
            return tuple(pins[t][x] for x in groups[i])
        values=[]
        slots=range(start,start+count)
        for i in slots:
            home=apply(read(-1,i),inv(frames[i]))
            values.extend(apply(home,r) for r in rot)
        require(len(set(values))==24,"ambiguous piece identity")
        # State digits are attached to a piece, giving its current
        # location times q plus its rotation in the common frame.
        initial=[None]*count
        for i in slots:
            code=values.index(apply(read(0,i),inv(frames[i])))
            initial[code//q]=(i-start)*q+code%q
        require(None not in initial,"wrong piece multiplicities")
        actions=[]
        for move in maps:
            p=[]
            for i in slots:
                j,tr=move[i]
                turn=rot.index(compose(compose(frames[i],tr),inv(frames[j])))
                for d in range(q):
                    p.append((j-start)*q+(d+turn)%q)
            require(sum(p[::q])%q==0,"orientation changes")
            actions.append(p)
        # Which positions and orientations of each piece satisfy the pins
        # on its own occupied location, independent of all other pieces?
        legal = []
        for t, target in enumerate(pins):
            layer = []
            for i in range(count):
                good = set()
                for j in slots:
                    for h in range(q):
                        bits = apply(values[q*i+h], frames[j])
                        if all(target.get(x, bit)==bit for x,bit in zip(groups[j],bits)):
                            good.add((j-start)*q+h)
                layer.append(good)
            legal.append(layer)
        coordinates.append(dict(q=q,initial=initial,actions=actions,legal=legal))
    return groups,coordinates
