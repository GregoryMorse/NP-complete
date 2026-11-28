"""Complete ordinary-model and raw-catalogue checks for the joint adder cell."""
import copy
from itertools import product
import json

from np.circuits import CircuitCNF
from np.model import CNF
from np.optimality.spec import CNFSpec


def bits(n,u):return tuple(bool(u>>i&1) for i in range(n))


def word(value,n):
    if not isinstance(value,list) or len(value)!=n or any(type(x) is not bool for x in value):
        raise AssertionError('complete strictly Boolean word required')
    return tuple(value)


def _source(record,n,division):
    source=word(record['bits'],n);tag=record['tag']
    if (division and type(tag) is not bool) or (not division and tag is not None):
        raise AssertionError('explicit exact/division tag required')
    return source,tag


def _catalogues(records):
    from np.formal.check_catalogues import check_catalogues
    relation=tuple(sum((u>>i)&1 for i in range(3))==((u>>3)&1)+2*((u>>4)&1) for u in range(32))
    return check_catalogues(records,{n:CNFSpec(5,n-5,3,relation) for n in (5,6,7)})

def _cells(records):
    expected={(n,a,b,c,d) for n in (1,2,3) for a,b,c in product(tuple(range(1,n+1))+tuple(range(-n,0)),repeat=3) for d in (False,True)}
    seen=set();stats=dict(profiles=0,source_tag_valuations=0,target_valuations=0,
        source_inverses=0,target_inverses=0,exact_target_models=0,division_target_models=0)
    for row in records:
        if any(type(row[k]) is not int for k in ('n','a','b','c','target_n')) or type(row['division']) is not bool:
            raise AssertionError('strict adder profile coordinates required')
        n,a,b,c,d=(row[k] for k in ('n','a','b','c','division'));key=n,a,b,c,d
        if key not in expected or key in seen:raise AssertionError('complete signed/aliased/count-contract inventory required')
        seen.add(key);circuit=CircuitCNF(n,constant=False);sum_bit,carry=circuit.full_adder(a,b,c)
        base=circuit.finish();target=CNF(base.nvars+int(d),base.clauses)
        if any(any(type(lit) is not int for lit in clause) for clause in row['clauses']):
            raise AssertionError('strict emitted literal coordinates required')
        if (row['target_n'],tuple(map(tuple,row['clauses'])))!=(target.nvars,target.clauses):
            raise AssertionError('actual joint-adder instance differs from Lean')
        if (len(target.clauses),target.size.literals)!=(10,30):raise AssertionError('incorrect exact adder costs')
        expected_sources={(bits(n,u),tag) for u in range(2**n) for tag in ((False,True) if d else (None,))}
        seen_sources=set();images=set();models=set()
        for value in row['sources']:
            source,tag=_source(value['source'],n,d)
            if (source,tag) not in expected_sources or (source,tag) in seen_sources:
                raise AssertionError('complete ordinary source/tag worlds required')
            seen_sources.add((source,tag));image=word(value['image'],target.nvars)
            expected_image=circuit.evaluate(source)+((tag,) if d else ())
            if image!=expected_image or not target.accepts(image) or _source(value['source_back'],n,d)!=(source,tag):
                raise AssertionError('ordinary source image/inverse differs')
            total=sum(source[abs(lit)-1]==(lit>0) for lit in (a,b,c))
            if (image[sum_bit-1],image[carry-1])!=(bool(total%2),bool(total//2)):
                raise AssertionError('actual arithmetic outputs differ')
            images.add(image)
        if seen_sources!=expected_sources:raise AssertionError('missing free/source/tag coordinate')
        if [v['u'] for v in row['targets']]!=list(range(2**target.nvars)):
            raise AssertionError('complete target assignment inventory required')
        for value in row['targets']:
            if type(value['u']) is not int or type(value['accepted']) is not bool:
                raise AssertionError('strict target truth record required')
            w=bits(target.nvars,value['u']);accepted=target.accepts(w)
            if value['accepted']!=accepted:raise AssertionError('ordinary target truth differs')
            if accepted:
                source,tag=_source(value['decoded'],n,d)
                if (source,tag)!=(w[:n],w[-1] if d else None) or word(value['target_back'],target.nvars)!=w:
                    raise AssertionError('ordinary target decode/inverse differs')
                if circuit.evaluate(source)+((tag,) if d else ())!=w:raise AssertionError('target has an unaccounted helper assignment')
                models.add(w)
        if images!=models or len(models)!=(2**n)*(2 if d else 1):raise AssertionError('ordinary full-adder count differs')
        stats['profiles']+=1;stats['source_tag_valuations']+=len(expected_sources);stats['target_valuations']+=2**target.nvars
        stats['source_inverses']+=len(images);stats['target_inverses']+=len(models)
        stats['division_target_models' if d else 'exact_target_models']+=len(models)
    if seen!=expected:raise AssertionError('missing signed/aliased/exact/division profile')
    return stats


def check_fixtures(text):
    records=[json.loads(line) for line in text.splitlines()]
    catalogue=[r for r in records if r['kind'] in ('catalogue','alias')];cells=[r for r in records if r['kind']=='cell']
    if len(catalogue)+len(cells)!=len(records):raise AssertionError('unknown adder fixture kind')
    return {**_catalogues(catalogue),**_cells(cells)}


def reject_corruptions(text):
    records=[json.loads(line) for line in text.splitlines()]
    catalog=next(i for i,r in enumerate(records) if r['kind']=='catalogue' and r['n']==6 and r['id']==1)
    raw=next(i for i,r in enumerate(records) if r['kind']=='alias' and r['n']==6 and r['code']==13)
    taut=next(i for i,r in enumerate(records) if r['kind']=='alias' and r['n']==6 and r['code']==25)
    exact=next(i for i,r in enumerate(records) if r['kind']=='cell' and (r['n'],r['a'],r['b'],r['c'],r['division'])==(3,1,2,3,False))
    strict=next(i for i,r in enumerate(records) if r['kind']=='cell' and (r['n'],r['a'],r['b'],r['c'],r['division'])==(3,1,2,3,True))
    unused=next(i for i,r in enumerate(records) if r['kind']=='cell' and (r['n'],r['a'],r['b'],r['c'],r['division'])==(3,1,1,1,False))
    mutations=[('wrong-clause-mask',catalog,lambda r:r.__setitem__('mask',r['mask']^1)),
        ('wrong-clause-weight',catalog,lambda r:r.__setitem__('weight',2)),
        ('wrong-repeated-literal-alias',raw,lambda r:r.__setitem__('representative',0)),
        ('wrong-tautology-alias',taut,lambda r:r.__setitem__('representative',1)),
        ('wrong-declared-dimension',exact,lambda r:r.__setitem__('target_n',5)),
        ('wrong-gadget-sign',exact,lambda r:r['clauses'][0].__setitem__(0,-1)),
        ('wrong-parity-output',exact,lambda r:r['sources'][0]['image'].__setitem__(3,True)),
        ('wrong-sum-output',exact,lambda r:r['sources'][0]['image'].__setitem__(4,True)),
        ('wrong-carry-output',exact,lambda r:r['sources'][0]['image'].__setitem__(5,True)),
        ('wrong-source-inverse',exact,lambda r:r['sources'][0]['source_back']['bits'].__setitem__(0,True)),
        ('wrong-target-truth',exact,lambda r:r['targets'][0].__setitem__('accepted',False)),
        ('wrong-target-inverse',exact,lambda r:r['targets'][0]['decoded']['bits'].__setitem__(0,True)),
        ('missing-target-world',exact,lambda r:r['targets'].pop()),
        ('missing-source-world',exact,lambda r:r['sources'].pop()),
        ('lost-unused-coordinate',unused,lambda r:r['sources'][0]['image'].pop(1)),
        ('wrong-division-source-tag',strict,lambda r:r['sources'][0]['source_back'].__setitem__('tag',True)),
        ('omitted-division-extension',strict,lambda r:r['sources'].pop()),
        ('forged-contract-type',exact,lambda r:r.__setitem__('division',0))]
    rejected=[]
    for name,index,mutate in mutations:
        changed=list(records);changed[index]=copy.deepcopy(records[index]);before=json.dumps(changed[index])
        mutate(changed[index])
        if before==json.dumps(changed[index]):raise AssertionError('no-op corruption '+name)
        try:check_fixtures('\n'.join(json.dumps(r,separators=(',',':')) for r in changed))
        except (AssertionError,ValueError,KeyError,IndexError,TypeError):rejected.append(name)
        else:raise AssertionError('adder checker accepted '+name)
    for kind in ('catalogue','alias','cell'):
        changed=list(records);changed.pop(next(i for i,r in enumerate(changed) if r['kind']==kind))
        try:check_fixtures('\n'.join(json.dumps(r,separators=(',',':')) for r in changed))
        except (AssertionError,ValueError,KeyError,IndexError,TypeError):rejected.append('missing-'+kind+'-profile')
        else:raise AssertionError('adder checker accepted missing '+kind)
    return rejected
