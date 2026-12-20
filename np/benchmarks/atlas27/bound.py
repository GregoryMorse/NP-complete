"""Independent semantic audit of the three retired sliding-puzzle CNFs.

Prove necessary transition constraints straight from original clause membership.
The proposed charge vector can be arbitrary. It changes strength, never soundness.
"""
from collections import defaultdict, deque
from itertools import product


def require(b):
    if not b:
        raise ValueError("unverified transport premise")


def extract(rows):
    # This independent reader deliberately accepts only the ordering of these
    # published files. Sorted coordinates carry *no* semantics until checked.
    adj = defaultdict(set)
    tri = set()
    for c in rows:
        if len(c) == 2:
            a,b = c
            adj[-a].add(b)
            adj[-b].add(a)
        elif len(c) == 3:
            tri.add(tuple(sorted(c)))

    def closure(lit):
        known = {lit}
        queue = [lit]
        for x in queue:
            for y in adj[x]:
                if y not in known:
                    known.add(y)
                    queue.append(y)
        require(not any(-x in known for x in known))
        return known

    def clause(*c):
        return tuple(sorted(c)) in tri

    # A true auxiliary variable with both ternaries forces equality.
    equal = defaultdict(set)
    for c in tri:
        for i,g in enumerate(c):
            x,y = c[(i+1)%3],c[(i+2)%3]
            if g < 0 and x*y < 0 and clause(g,-x,-y):
                equal[-g].add(tuple(sorted((abs(x),abs(y)))))
    bundles = defaultdict(dict)
    for c in tri:
        for g in c:
            if g <= 0 or len(adj[g]) < 20:
                continue
            pair = [v for v in c if v != g]
            if len(pair) != 2 or not all(-v in adj[g] for v in pair):
                continue
            key = tuple(sorted(map(abs,pair)))
            require(key[0]!=key[1])
            bundles[key][tuple(sorted(-v for v in pair))] = g
    actions = []
    for key,table in sorted(bundles.items()):
        # Every assignment to the two selectors forces some action.
        require(set(table)=={tuple(sorted(pair)) for pair in product(*[(x,-x) for x in key])})
        layer = []
        for g in sorted(table.values()):
            live = closure(g)
            arcs = {pair for x in live for pair in equal.get(x,())}
            require(len(arcs)==130)
            src,dst = [sorted(side) for side in zip(*arcs, strict=True)]
            require(len(set(src+dst))==260)
            guard, = [v for v in live if abs(v) in src]
            perm = tuple(dst.index(dict(arcs)[x]) for x in src)
            layer.append((src,dst,(src.index(abs(guard)),int(guard>0),perm)))
        require(all(a[:2]==layer[0][:2] for a in layer))
        actions.append((*layer[0][:2], sorted(a[2] for a in layer)))
    require(bool(actions))
    layers = [actions[0][0]]
    base = actions[0][2]
    for src,dst,ops in actions:
        require(src==layers[-1] and ops==base)
        layers.append(dst)

    def decode(live, wires):
        require(all(v in live or -v in live for v in wires))
        b = [v in live for v in wires]
        control = sum(int(b[i])<<i for i in range(10))
        tokens = [sum(int(b[j+k])<<k for k in range(5)) for j in range(10,130,5)]
        require(len(set(tokens))==24)
        return control,tokens

    unit, = [c[0] for c in rows if len(c)==1]
    initial = decode(closure(unit),layers[0])
    goal_clause, = [c for c in rows if len(c)>6 and min(c)>0]
    goals = []
    for lit in goal_clause:
        live = closure(lit)
        t, = [j for j,vs in enumerate(layers) if all(v in live or -v in live for v in vs)]
        goals.append((t,decode(live,layers[t])))
    require(len(goals)>0 and all(g==goals[0][1] for _,g in goals))
    ops = []
    for bit,value,perm in base:
        require(bit<10 and sorted(perm[:10])==list(range(10)))
        dest = [(perm[10+5*i]-10)//5 for i in range(24)]
        require(sorted(dest)==list(range(24)))
        require(all(perm[10+5*i+k]==10+5*dest[i]+k for i in range(24) for k in range(5)))
        ops.append((bit,value,perm[:10],dest))
    return ops, initial, goals[0][1], sorted(t for t,_ in goals)


def potentials(ops, start, target, charge):
    # All projected states lie in a product of the reachable guard automaton
    # and one token position. Compute shortest paths *without* contraction.
    require(len(charge)==len(ops) and all(0<=i<24 for i in charge))
    root,items = start
    end,wanted = target
    require(sorted(items)==sorted(wanted))
    guards,seen = [root],{root}
    reverse = defaultdict(list)
    for c in guards:
        for a,(bit,value,perm,dest) in enumerate(ops):
            if (c>>bit)&1 != value:
                continue
            d = sum(((c>>j)&1)<<v for j,v in enumerate(perm))
            if d not in seen:
                guards.append(d)
                seen.add(d)
            for i,j in enumerate(dest):
                reverse[d,j].append(((c,i),int(i==charge[a])))
    require(end in seen)
    # Check every local inequality on finite, capped potentials. The
    # unreachable value is deliberately finite and larger than the horizon.
    initial = []
    for t,label in enumerate(wanted):
        goal = (end,t)
        cost = defaultdict(lambda:1000)
        cost[goal] = 0
        q = deque([goal])
        while q:
            v = q.popleft()
            for u,edge in reverse[v]:
                if cost[u] > cost[v]+edge:
                    cost[u] = cost[v]+edge
                    (q.append if edge else q.appendleft)(u)
        require(cost[goal]==0)
        require(all(cost[u]<=cost[v]+edge for v,arcs in reverse.items() for u,edge in arcs))
        initial.append(cost[root,items.index(label)])
    return dict(control_states=len(seen), transitions=sum(map(len,reverse.values()))//24,
                charge=charge, initial=initial, bound=sum(initial))


def study(rows):
    ops,start,goal,times = extract(rows)
    # For each published permutation, try the edge closing the shortest
    # nontrivial cycle. Check all claims even when the heuristic is weak.
    def proposal(dest):
        cycles = []
        seen = set()
        for i in range(len(dest)):
            if i in seen:
                continue
            run = []
            while i not in seen:
                seen.add(i)
                run.append(i)
                i = dest[i]
            if len(run)>1:
                cycles.append(run)
        cycle = min(cycles,key=len)
        return max(cycle, key=lambda x:abs(dest[x]-x))
    charge = [proposal(op[3]) for op in ops]
    data = potentials(ops,start,goal,charge)
    return dict(data, goals=times, excluded=[t for t in times if t<data["bound"]])
