"""Independent actual-emitter, integer-semantics and ordinary-model checks."""
import copy
from itertools import product
import json

from np.model import CNF
from np.testing.arithmetic_circuits import cases, vector, native, oracle, literal, target_codes


def boolean_vector(value, n):
    if not isinstance(value,list) or len(value)!=n or any(type(b) is not bool for b in value):
        raise AssertionError('complete strictly Boolean vector required')
    return tuple(value)


def source(value, n, division):
    if set(value)!={'bits','tag'}:raise AssertionError('explicit source and count-tag fields required')
    bits = boolean_vector(value['bits'],n)
    tag = value['tag']
    if (division and type(tag) is not bool) or (not division and tag is not None):
        raise AssertionError('ordinary exact/division tag required')
    return bits,tag


def check_case(case, expected):
    if set(case)!=set(expected) or case!=expected:raise AssertionError('wrong source case or inventory metadata')
    if any(type(case[k]) is not str for k in ('id','kind','mode','op','target_mode')):
        raise AssertionError('strict case labels required')
    if any(type(case[k]) is not int for k in ('n','carry','bound')) or case['n']<0 or case['bound']<0:
        raise AssertionError('strict nonnegative dimensions and bounds required')
    for name in ('left','right'):
        if not isinstance(case[name],list) or any(type(v) is not int or not v for v in case[name]):
            raise AssertionError('strict nonzero signed input coordinates required')
    if not isinstance(case['extra'],list) or any(not isinstance(row,list) or any(
            type(v) is not int or not 1<=abs(v)<=case['n'] for v in row) for row in case['extra']):
        raise AssertionError('strict original-coordinate boundary clauses required')


def check_profile(row, expected):
    check_case(row['case'],expected)
    c = row['case'];n=c['n'];division=row['division']
    if type(division) is not bool:raise AssertionError('strict count-contract flag required')
    circuit,ports = native(c);base=circuit.finish()
    if (base.nvars,base.size.clauses,base.size.literals)!=vector(c):
        raise AssertionError('independent closed-form costs disagree with native emission')
    target = CNF(base.nvars+division,base.clauses)
    numbers = dict(target_n=target.nvars,M=target.size.clauses,L=target.size.literals,
                   K=target.parameters['k'],id_bits=target.parameters['variable_id_bits'],
                   witness_bits=target.nvars,factor=1+division)
    if any(type(row[k]) is not int or row[k]!=value for k,value in numbers.items()):
        raise AssertionError('wrong complete circuit parameter vector')
    if not isinstance(row['clauses'],list) or any(not isinstance(clause,list) or any(
            type(lit) is not int or not 1<=abs(lit)<=base.nvars for lit in clause) for clause in row['clauses']):
        raise AssertionError('strict ordinary raw clauses required')
    if tuple(map(tuple,row['clauses']))!=target.clauses:
        raise AssertionError('native raw clause order/sign/fresh-coordinate mismatch')
    if row['ports']!=ports or any(type(v) is not int for v in row['ports']['sums']) or any(
            type(row['ports'][key]) is not int for key in ('carry','equal')):
        raise AssertionError('wrong retained sum/carry/equality ports')
    stats = dict(profiles=1,complete_profiles=0,sampled_profiles=0,cost_profiles=0,
                 source_worlds=0,source_models=0,target_valuations=0,source_inverses=0,target_inverses=0,
                 complete_target_models=0,sampled_target_models=0,zero_width_profiles=int(not c['left'] and c['kind']!='gate'),
                 overflow_worlds=0,overflow_distinguishing_worlds=0,unused_source_worlds=0)
    if c['target_mode']=='cost':
        if n<=4 or any(row[k] for k in ('forward','sources','targets')):
            raise AssertionError('cost-only wide-ID cases must not claim valuation evidence')
        stats['cost_profiles']=1
        return stats,None
    if n>4:raise AssertionError('source enumeration exceeds the small declared bound')
    stats['complete_profiles' if c['target_mode']=='complete' else 'sampled_profiles']=1
    if [item['u'] for item in row['forward']]!=list(range(2**n)):
        raise AssertionError('complete ordered original assignment inventory required')
    forwards={};valid=set()
    for item in row['forward']:
        if type(item['u']) is not int or type(item['accepted']) is not bool:
            raise AssertionError('strict forward truth record required')
        bits=tuple(bool(item['u']>>i&1) for i in range(n))
        image=boolean_vector(item['image'],base.nvars)
        reference=oracle(c,bits)
        if image!=circuit.evaluate(bits) or image[:n]!=bits or item['accepted']!=reference['accepted']:
            raise AssertionError('operational image, retained originals or source predicate disagree')
        if base.accepts(image)!=reference['accepted']:
            raise AssertionError('native clauses do not realize the integer source predicate')
        if reference['sum_value'] is not None:
            actual=sum(int(literal(lit,image))<<i for i,lit in enumerate(ports['sums']))
            if actual!=reference['sum_value']:raise AssertionError('wrong integer sum or Boolean output')
        if ports['carry'] and literal(ports['carry'],image)!=reference['carry_value']:
            raise AssertionError('wrong final carry, including discarded carry')
        if ports['equal'] and literal(ports['equal'],image)!=reference['equal_value']:
            raise AssertionError('wrong unsigned-comparison equality prefix')
        if reference['total'] is not None and reference['total']>=2**len(c['left']):
            stats['overflow_worlds']+=1
        if c['kind']=='sum_le':
            extras=all(any(literal(lit,bits) for lit in clause) for clause in c['extra'])
            integer_truth=reference['total']<=c['bound'] and extras
            stats['overflow_distinguishing_worlds']+=reference['accepted']!=integer_truth
            if reference['total']<2**len(c['left']) and reference['accepted']!=integer_truth:
                raise AssertionError('no-overflow integer theorem failed')
        if reference['accepted']:valid.add(bits)
        forwards[bits]=image
        stats['source_worlds']+=1
        used={abs(lit) for lit in c['left']+c['right'] if abs(lit)<=n}
        if len(used)<n:stats['unused_source_worlds']+=1
    tags=(False,True) if division else (None,)
    wanted={(bits,tag) for bits in valid for tag in tags}
    seen=set();images=set()
    for item in row['sources']:
        bits,tag=source(item['source'],n,division)
        if (bits,tag) not in wanted or (bits,tag) in seen:
            raise AssertionError('complete unique valid source/tag inventory required')
        image=boolean_vector(item['image'],target.nvars)
        if image!=forwards[bits]+((tag,) if division else ()) or not target.accepts(image):
            raise AssertionError('wrong typed source encoder or free-tag position')
        if source(item['source_back'],n,division)!=(bits,tag):raise AssertionError('source inverse failed')
        seen.add((bits,tag));images.add(image);stats['source_inverses']+=1
    if seen!=wanted or len(images)!=len(wanted):raise AssertionError('missing source, free original bit or tag')
    sampled_forwards=[image+((tag,) if division else ()) for image in forwards.values() for tag in tags]
    codes=target_codes(c,target.nvars,sampled_forwards)
    if [item['u'] for item in row['targets']]!=list(codes):
        raise AssertionError('missing/duplicated target valuations or overstated target scope')
    models=set()
    for item in row['targets']:
        if type(item['u']) is not int or type(item['accepted']) is not bool:
            raise AssertionError('strict target truth record required')
        w=tuple(bool(item['u']>>i&1) for i in range(target.nvars))
        good=target.accepts(w)
        if item['accepted']!=good:raise AssertionError('wrong native target truth value')
        if good:
            decoded=source(item['decoded'],n,division)
            if decoded!=(w[:n],w[-1] if division else None) or decoded not in wanted:
                raise AssertionError('wrong structural original/tag decoder')
            if boolean_vector(item['target_back'],target.nvars)!=w:
                raise AssertionError('target inverse failed')
            models.add(w);stats['target_inverses']+=1
        elif 'decoded' in item or 'target_back' in item:
            raise AssertionError('invalid target must not claim a model decoder')
        stats['target_valuations']+=1
    if models!=images:raise AssertionError('extra target model or omitted canonical model image')
    stats['source_models']=len(wanted)
    stats['complete_target_models' if c['target_mode']=='complete' else 'sampled_target_models']=len(models)
    return stats,len(valid)


def check_records(records):
    inventory=cases();by_id={c['id']:c for c in inventory}
    expected={(c['id'],division) for c in inventory for division in (False,True)}
    keys=[(r['case']['id'],r['division']) for r in records]
    if len(keys)!=len(set(keys)) or set(keys)!=expected:
        raise AssertionError('complete unique circuit/count-contract inventory required')
    totals={};counts={}
    for row in records:
        stats,count=check_profile(row,by_id[row['case']['id']])
        for key,value in stats.items():totals[key]=totals.get(key,0)+value
        if count is not None:counts[row['case']['id'],row['division']]=stats['source_models']
    positive_pairs=zero_pairs=0
    for c in inventory:
        if c['target_mode']=='cost':continue
        exact,strict=counts[c['id'],False],counts[c['id'],True]
        if strict!=2*exact:raise AssertionError('same-source count division must be exactly two')
        positive_pairs+=exact>0;zero_pairs+=exact==0
    if not totals['overflow_distinguishing_worlds']:raise AssertionError('missing modular-vs-integer failed-premise control')
    totals.update(cases=len(inventory),positive_strict_pairs=positive_pairs,zero_strict_pairs=zero_pairs)
    return totals


def check_fixtures(text):
    return check_records([json.loads(line) for line in text.splitlines()])


def reject_corruptions(text):
    records=[json.loads(line) for line in text.splitlines()]
    inventory={c['id']:c for c in cases()}
    def find(predicate):return next(i for i,r in enumerate(records) if predicate(r))
    word=find(lambda r:r['case']['kind']=='word' and r['case']['n']==1 and len(r['case']['left'])==2
              and r['case']['extra']==[] and r['case']['mode']=='false' and not r['division'])
    strict=find(lambda r:r['case']['id']==records[word]['case']['id'] and r['division'])
    compare=find(lambda r:r['case']['kind']=='compare' and r['case']['n']==1 and len(r['case']['left'])==2
                 and r['case']['bound']==0 and not r['division'] and not r['case']['extra'])
    wide=find(lambda r:r['case']['target_mode']=='cost' and not r['division'])
    sampled=find(lambda r:r['case']['target_mode']=='samples' and not r['division'])
    changes=[
        ('wrong-word-clause-sign',word,lambda r:r['clauses'][1].__setitem__(0,-r['clauses'][1][0])),
        ('omitted-constructor-false-row',word,lambda r:r['clauses'].pop(0)),
        ('wrong-word-fresh-dimension',word,lambda r:r.__setitem__('target_n',r['target_n']+1)),
        ('wrong-word-occurrence-count',word,lambda r:r.__setitem__('L',r['L']+1)),
        ('wrong-sum-port',word,lambda r:r['ports']['sums'].__setitem__(0,1)),
        ('wrong-unused-carry-port',word,lambda r:r['ports'].__setitem__('carry',1)),
        ('wrong-integer-forward-output',word,lambda r:r['forward'][0]['image'].__setitem__(-1,True)),
        ('wrong-source-encoder',word,lambda r:r['sources'][0]['image'].__setitem__(0,not r['sources'][0]['image'][0])),
        ('wrong-source-inverse',word,lambda r:r['sources'][0]['source_back']['bits'].__setitem__(0,not r['sources'][0]['source_back']['bits'][0])),
        ('wrong-target-truth',word,lambda r:r['targets'][0].__setitem__('accepted',not r['targets'][0]['accepted'])),
        ('missing-forward-world',word,lambda r:r['forward'].pop()),
        ('missing-target-world',word,lambda r:r['targets'].pop()),
        ('missing-division-tag',strict,lambda r:r.__setitem__('sources',[s for s in r['sources'] if not s['source']['tag']])),
        ('untyped-division-tag',strict,lambda r:r['sources'][0]['source'].__setitem__('tag',None)),
        ('forged-division-factor',strict,lambda r:r.__setitem__('factor',1)),
        ('wrong-comparator-prefix-port',compare,lambda r:r['ports'].__setitem__('equal',-1)),
        ('wrong-comparator-guard-polarity',compare,lambda r:r['clauses'][1].__setitem__(0,-r['clauses'][1][0])),
        ('wrong-wide-ID-bit-width',wide,lambda r:r.__setitem__('id_bits',1)),
        ('forged-wide-ID-valuations',wide,lambda r:r['targets'].append(dict(u=0,accepted=True))),
        ('omitted-large-width-sample',sampled,lambda r:r['targets'].pop()),
        ('untyped-source-dimension',word,lambda r:r['case'].__setitem__('n',True)),
    ]
    rejected=[]
    for name,index,mutate in changes:
        changed=copy.deepcopy(records[index]);before=json.dumps(changed);mutate(changed)
        if before==json.dumps(changed):raise AssertionError('no-op corruption '+name)
        try:check_profile(changed,inventory[records[index]['case']['id']])
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('corruption accepted: '+name)
    for name,changed in (
        ('missing-case',records[:-1]),('duplicate-case',records+[records[0]]),
        ('omitted-zero-source-cases',[r for r in records if r['case']['n']!=0])):
        try:check_records(changed)
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('inventory corruption accepted: '+name)
    return rejected
