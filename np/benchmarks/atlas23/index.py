"""Translate two pinned DIMACS files to the untrusted transition/proof index."""
from .size import cases
from ..atlas22.decoder import pieces, require, transitions


def prepare(item, rows):
    ps, names, allowed, pins, frames, _, centers, fixed, binary = transitions(rows)
    cut = allowed.index(allowed[-1])
    require(cut in (10,11) and [len(a) for a in allowed]==[18]*(cut-1)+[12]+[10]*(17-cut)
            and len(pins[cut])==48,"unexpected phase structure")
    groups, _ = pieces(ps, names, pins)
    ids = {frozenset(c): j for j,c in enumerate(rows,1)}

    def cid(*lits):
        return ids[frozenset(lits)]

    def bit(t):
        result = [None]*144
        for v,(j,h) in frames[t].items():
            result[j] = -v if h else v
        return result

    wires = [bit(t) for t in range(18)]
    yield [item["n"], item["m"], cut]
    for stripe in wires:
        yield stripe
    # Raw endpoint facts cite units or a fixed centre and an implication.
    for t in (0,cut,17):
        for j,x in enumerate(wires[t]):
            if j not in pins[t]:
                yield [0,0,0]
                continue
            l = x if pins[t][j] else -x
            sign = 1 if pins[t][j] else -1
            if frozenset([l]) in ids:
                yield [sign, cid(l), 0]
            else:
                y = next(z for v in sorted(centers) for z in [v if fixed[v] else -v]
                         if frozenset((-z,l)) in binary)
                yield [sign, cid(y), cid(-y,l)]

    for t,moves in enumerate(names):
        faces = sorted({f for f,b in moves})
        hints = [cid(-b) for j,(f,b) in enumerate(moves) if j not in allowed[t]]
        hints += [cid(-f, *(b for x,b in moves if x==f)) for f in faces]
        hints.append(cid(*faces))
        yield [len(hints), *hints]
        for j,(f,b) in enumerate(moves):
            yield [b, int(j in allowed[t]), cid(-b,f)]
            if t:
                yield [ids.get(frozenset((-a,-f)),0) for a,_ in names[t-1]]
            for k,(src,flip) in enumerate(ps[j]):
                y = wires[t+1][k]
                x = wires[t][src]*(-1 if flip else 1)
                # The same two clauses suffice in both directions.
                guard = next(g for g in (f,b) if frozenset((-g,-x,y)) in ids
                             and frozenset((-g,x,-y)) in ids)
                yield [(src+1)*(-1 if flip else 1), cid(-guard,x,-y), cid(-guard,-x,y)]

    # Each symbol is a tiny conjunction of signed, aligned bits. Pull
    # the cut predicates back under all turns until the alphabet closes.
    owner = {x:i for i,g in enumerate(groups) for x in g}
    target = [tuple((x,pins[cut][x]) for x in g if x in pins[cut]) for g in groups]
    def pull(s,p):
        return tuple(sorted((p[x][0],h^p[x][1]) for x,h in s))
    alphabet = set(target)
    while True:
        new = {pull(s,p) for s in alphabet for p in ps}-alphabet
        if not new:
            break
        alphabet.update(new)
    # Interleave edges and corners. Slot order influences the size of
    # the separator, never the truth of a proof step.
    order = [x for i in range(8) for x in (i,12+i)]+list(range(8,12))
    symbols = [sorted(s for s in alphabet if owner[s[0][0]]==i) for i in order]
    for i,ss in zip(order,symbols):
        require(len(ss) in (3,4) and all(all(owner[x]==i for x,h in s) for s in ss),
                "unexpected alphabet")
        active = [j for j,s in enumerate(ss) if all(pins[0][x]==h for x,h in s)]
        require(len(active)==1, "initial symbol ambiguity")
        yield [len(ss), active[0], ss.index(target[i])]
        for s in ss:
            yield [len(s), *((x+1)*(2*h-1) for x,h in s)]
    for p in ps:
        for ss in symbols:
            words = [pull(s,p) for s in ss]
            i = order.index(owner[words[0][0][0]])
            require(set(words)==set(symbols[i]), "symbol transfer")
            yield [i, *(symbols[i].index(word) for word in words)]


if __name__=="__main__":
    for item,rows in cases():
        name = item["gbd"][:8]
        with open(name+".idx","w",encoding="ascii",newline="\n") as f:
            for record in prepare(item,rows):
                print(*record,file=f)
        print(name, "indexed", flush=True)
