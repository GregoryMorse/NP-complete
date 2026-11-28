"""Independently check complete ordinary-CNF masks and raw-row aliases."""
from np.optimality.spec import clause_universe


def check_catalogues(records,specs):
    tables={};aliases={};stats=dict(catalogues=len(specs),catalogue_entries=0,catalogue_valuations=0,
        raw_codes=0,raw_clause_valuations=0)
    for n,spec in sorted(specs.items()):
        clauses=tuple(clause_universe(spec))
        table=[r for r in records if r['kind']=='catalogue' and r['n']==n]
        codes=[r for r in records if r['kind']=='alias' and r['n']==n]
        if [r['id'] for r in table]!=list(range(len(clauses))):
            raise AssertionError('complete ordered semantic catalogue required')
        radix=2*n;total=sum(radix**k for k in range(spec.width+1))
        if [r['code'] for r in codes]!=list(range(total)):
            raise AssertionError('complete raw row-code inventory required')
        for clause,row in zip(clauses,table):
            if any(type(row[k]) is not int for k in ('n','id','mask','weight')) or row['mask']<0 or row['mask']>=2**(2**n):
                raise AssertionError('strict bounded catalogue coordinates required')
            if row['weight']!=len(clause):raise AssertionError('wrong catalogue occurrence weight')
            for u in range(2**n):
                killed=not any(bool(u>>(abs(lit)-1)&1)==(lit>0) for lit in clause)
                if bool(row['mask']>>u&1)!=killed:raise AssertionError('catalogue differs from ordinary signed clause')
            stats['catalogue_entries']+=1;stats['catalogue_valuations']+=2**n
        for row in codes:
            if any(type(row[k]) is not int for k in ('n','code','representative')) or not 0<=row['representative']<=len(table):
                raise AssertionError('strict raw representative required')
            code=row['code'];clause=[]
            while code:
                digit=(code-1)%radix;code=(code-1)//radix
                clause.append((digit//2+1)*(1 if digit%2 else -1))
            representative=row['representative'];mask=table[representative-1]['mask'] if representative else 0
            if representative and table[representative-1]['weight']>len(clause):
                raise AssertionError('raw catalogue mapping increases occurrence cost')
            for u in range(2**n):
                killed=not any(bool(u>>(abs(lit)-1)&1)==(lit>0) for lit in clause)
                if bool(mask>>u&1)!=killed:raise AssertionError('raw order/repetition/tautology alias differs')
            stats['raw_codes']+=1;stats['raw_clause_valuations']+=2**n
        tables[n]=table;aliases[n]=codes
    if len(records)!=sum(len(v) for v in tables.values())+sum(len(v) for v in aliases.values()):
        raise AssertionError('unknown or duplicated catalogue dimension')
    return stats

