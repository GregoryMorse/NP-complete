"""Strict independent ordered RUP replay for the small action separators."""


def validate(rows, steps):
    database = [None, *rows]
    if not steps:
        raise ValueError("no refutation")
    for pos,line in enumerate(steps):
        cid,*data = map(int,line.split())
        if cid!=len(database) or not data or data[-1]!=0 or data.count(0)!=2:
            raise ValueError("invalid addition")
        end = data.index(0)
        clause,hints = data[:end],data[end+1:-1]
        if not hints or (not clause)!=(pos==len(steps)-1):
            raise ValueError("missing hints or misplaced empty clause")
        if len(set(map(abs,clause)))!=len(clause):
            raise ValueError("non-simple clause")
        truth = {-x for x in clause}
        for j,h in enumerate(hints):
            if not 0<h<cid or truth.intersection(database[h]):
                raise ValueError("bad or satisfied premise")
            live = {x for x in database[h] if -x not in truth}
            if j+1==len(hints):
                if live:
                    raise ValueError("expected conflict")
            elif len(live)==1:
                truth.update(live)
            else:
                raise ValueError("expected unit")
        database.append(clause)
    return True


def check_mutations(src,steps):
    rows = [list(map(int,r.split()[:-1])) for r in src.read_bytes().splitlines()[1:]]
    validate(rows,steps)
    last = steps[-1].split()[0]+b" 0 "
    unrelated = next(i for i,row in enumerate(rows,1) if len(row)>2)
    stripped = last+b"0"
    wrong = last+str(unrelated).encode()+b" 0"
    for mutation in (stripped,wrong):
        try:
            validate(rows,[*steps[:-1],mutation])
        except ValueError:
            continue
        raise ValueError("strict replay accepted a mutation")
    return stripped,wrong
