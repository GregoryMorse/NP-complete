"""Independent, deletion-free LRAT replay for the ordered packing compiler.

Accept only ordered unit hints ending in a conflict, or a full list of
opposite-pivot clauses with each resolvent tautological or proved by RUP.
Empty hints are legal only for a nonempty clause with a pure pivot.
"""
from collections import defaultdict


def rup(c, hints, db):
    if not hints:
        raise ValueError("missing RUP hints")
    false = set(c)
    for i, index in enumerate(hints):
        if not 0<index<len(db):
            raise ValueError("missing premise")
        live = set(db[index])-false
        if not live:
            if i+1!=len(hints):
                raise ValueError("early conflict")
            return
        if len(live)!=1:
            raise ValueError("expected unit")
        x = live.pop()
        if -x in false:
            raise ValueError("satisfied premise")
        false.add(-x)
    raise ValueError("missing conflict")


def check(rows,proof):
    db = [None,*rows]
    occurs = defaultdict(list)
    for i,c in enumerate(rows,1):
        for x in c:
            occurs[x].append(i)
    counts = dict(rup=0,rat=0,pure=0)
    for line in proof:
        if not db[-1]:
            raise ValueError("trailing addition")
        cid,*data = map(int,line.split())
        if cid!=len(db) or not data or data[-1]!=0 or data.count(0)!=2:
            raise ValueError("bad record")
        cut = data.index(0)
        c,h = data[:cut],data[cut+1:-1]
        if len(set(map(abs,c)))!=len(c):
            raise ValueError("non-simple addition")
        if not c or (h and h[0]>0):
            rup(c,h,db)
            counts["rup"]+=1
        else:
            opposite = -c[0]
            offset = 0
            for partner in occurs[opposite]:
                if offset>=len(h) or h[offset]!=-partner:
                    raise ValueError("missing RAT partner")
                offset+=1
                end = offset
                while end<len(h) and h[end]>0:
                    end+=1
                resolvent = set(c[1:]) | (set(db[partner])-{opposite})
                if any(-x in resolvent for x in resolvent):
                    if end!=offset:
                        raise ValueError("unexpected hints for tautology")
                else:
                    rup(resolvent,h[offset:end],db)
                offset=end
            if offset!=len(h):
                raise ValueError("extra RAT hints")
            counts["rat" if h else "pure"]+=1
        db.append(c)
        for x in c:
            occurs[x].append(cid)
    if db[-1] or len(db)<=len(rows)+1:
        raise ValueError("no refutation")
    return counts
