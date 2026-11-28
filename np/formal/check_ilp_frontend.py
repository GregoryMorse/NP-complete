"""Streaming independent implementation check for the complete ILP frontend."""
import copy
from functools import lru_cache
from itertools import product
import json

from np.model import CNF
from np.solvers import models
from np.testing.ilp_frontend import cases,native,parameters,accepts,target_codes


INVENTORY={c['id']:c for c in cases()}


def boolean_word(value,n):
    if not isinstance(value,list) or len(value)!=n or any(type(b) is not bool for b in value):
        raise AssertionError('strict complete Boolean word required')
    return tuple(value)


def source(value,n,division):
    if not isinstance(value,dict) or set(value)!={'bits','tag'}:raise AssertionError('typed source/tag object required')
    bits=boolean_word(value['bits'],n);tag=value['tag']
    if (division and type(tag) is not bool) or (not division and tag is not None):raise AssertionError('explicit tag contract required')
    return bits,tag


@lru_cache(maxsize=32)
def construction(identifier,prefer,three):return native(INVENTORY[identifier],prefer,three)


@lru_cache(maxsize=32)
def complete_models(identifier,prefer,three,division):
    c=INVENTORY[identifier]
    if c['scope']=='cost':raise AssertionError('cost-only huge headers must never enumerate models')
    _,r,_=construction(identifier,prefer,three)
    f=CNF(r.target.nvars+division,r.target.clauses)
    found=set()
    for value in models(f):
        if value in found:raise AssertionError('native model generator repeated a full assignment')
        found.add(value)
        if len(found)>2**c['n']*(2 if division else 1):raise AssertionError('extra auxiliary model exceeds source capacity')
    return frozenset(found)


def check_case(actual,expected):
    if actual!=expected or set(actual)!=set(expected):raise AssertionError('case inventory disagrees')
    if type(actual['n']) is not int or any(type(v) is not int for row in actual['matrix'] for v in row) \
            or any(type(v) is not int for v in actual['rhs']):raise AssertionError('strict integer source matrix required')


def check_profile(row,c):
    check_case(row['case'],c)
    prefer,three,division=(row[key] for key in ('prefer_direct','width_three','division'))
    if any(type(flag) is not bool for flag in (prefer,three,division)):raise AssertionError('strict Boolean construction flags required')
    if row['row_backend']!=('modular' if prefer else 'reference'):
        raise AssertionError('incorrect declared row backend')
    expected=parameters(c,prefer,three,division)
    p,r,circuit=construction(c['id'],prefer,three)
    target=CNF(r.target.nvars+division,r.target.clauses)
    vector=dict(target_n=expected['N'],M=expected['M'],L=expected['L'],K=expected['K'],
                id_bits=max(1,expected['N'].bit_length()),witness_bits=expected['N'],
                source_coefficient_bits=p.coefficient_bits,source_rhs_bits=p.rhs_bits,
                factor=2 if division else 1,**{key:expected[key] for key in ('delta','A','T','G','Z','C','H','S')})
    for key,value in vector.items():
        if type(row[key]) is not int or row[key]!=value:raise AssertionError('incorrect closed vector coordinate '+key)
    mode='cost' if c['scope']=='cost' else 'complete' if target.nvars<=10 else 'models'
    if row['target_mode']!=mode:raise AssertionError('overstated target valuation scope')
    if type(row['impossible']) is not bool or row['impossible']!=expected['impossible']:
        raise AssertionError('incorrect global impossible-row shortcut')
    if row['row_info']!=expected['rows']:raise AssertionError('signed normalization, row classification or row statistics disagree')
    if any(type(info[key]) is not int for info in row['row_info']
           for key in ('degree','total_weight','normalized_bound','light_weight','q','width','bound','zeros')) \
            or any(type(v) is not int for info in row['row_info'] for v in info['clause']):
        raise AssertionError('strict integer normalization statistics required')
    if any(type(v) is not int for clause in row['clauses'] for v in clause) \
            or row['clauses']!=[list(clause) for clause in target.clauses]:
        raise AssertionError('actual ordered raw clauses, signs or fresh IDs disagree')
    if (target.nvars,target.size.clauses,target.size.literals,target.parameters['k']) != \
            tuple(expected[key] for key in ('N','M','L','K')):raise AssertionError('native constructor differs from independent cost algebra')
    stats=dict(profiles=1,source_valuations=0,target_valuations=0,source_models=0,source_inverses=0,
               target_inverses=0,native_target_models=0,complete_profiles=0,model_set_profiles=0,cost_profiles=0,
               impossible_profiles=int(expected['impossible']),arithmetic_profiles=int(expected['delta']>0),
               mixed_profiles=int(expected['delta']>0 and expected['C']>0),prefix_profiles=int(expected['S']>0),
               empty_matrix_profiles=int(not c['matrix']),zero_source_profiles=int(c['n']==0),unused_source_worlds=0)
    if mode=='cost':
        if any(row[key] for key in ('forward','sources','targets')):raise AssertionError('cost-only profile must not claim valuations')
        stats['cost_profiles']=1
        return stats,None
    if c['n']>6:raise AssertionError('source enumeration exceeds declared finite cap')
    stats['complete_profiles' if mode=='complete' else 'model_set_profiles']=1
    if [item['u'] for item in row['forward']]!=list(range(2**c['n'])):
        raise AssertionError('all ordered original source assignments are required')
    accepted=set();forward={}
    for item in row['forward']:
        if type(item['u']) is not int or type(item['accepted']) is not bool:raise AssertionError('strict source truth record required')
        bits=tuple(bool(item['u']>>i&1) for i in range(c['n']))
        truth=accepts(c,bits)
        if item['accepted']!=truth or p.accepts(bits)!=truth:raise AssertionError('ordinary integer source predicate disagrees')
        if circuit is None:
            if 'image' in item or truth:raise AssertionError('impossible rows have no operational image or accepted source')
        else:
            image=boolean_word(item['image'],r.target.nvars)
            if image!=circuit.evaluate(bits) or image[:c['n']]!=bits or r.target.accepts(image)!=truth:
                raise AssertionError('wrong operational image, source coordinates or arithmetic assertion')
            forward[bits]=image
        if truth:accepted.add(bits)
        stats['source_valuations']+=1
        used={i for matrix_row in c['matrix'] for i,a in enumerate(matrix_row) if a}
        stats['unused_source_worlds']+=len(used)<c['n']
    tags=(False,True) if division else (None,)
    wanted={(bits,tag) for bits in accepted for tag in tags}
    seen=set();images=set()
    for item in row['sources']:
        bits,tag=source(item['source'],c['n'],division)
        if (bits,tag) not in wanted or (bits,tag) in seen:raise AssertionError('complete unique source/tag inventory required')
        image=boolean_word(item['image'],target.nvars)
        base=r.encode(bits)
        if image!=base+((tag,) if division else ()) or not target.accepts(image):raise AssertionError('actual reduction source map disagrees')
        if r.decode(base)!=bits or source(item['source_back'],c['n'],division)!=(bits,tag):raise AssertionError('source inverse failed')
        seen.add((bits,tag));images.add(image);stats['source_inverses']+=1
    if seen!=wanted or len(images)!=len(wanted):raise AssertionError('omitted valid source, unused coordinate or division tag')
    native_set=complete_models(c['id'],prefer,three,division)
    if native_set!=images:raise AssertionError('complete native target model set differs from the proved encoder images')
    operational=[image+((tag,) if division else ()) for image in forward.values() for tag in tags]
    codes=target_codes(target.nvars,[sum(int(b)<<i for i,b in enumerate(w)) for w in operational])
    if [item['u'] for item in row['targets']]!=list(codes):raise AssertionError('target truth inventory is incomplete or duplicated')
    checked_models=set()
    for item in row['targets']:
        if type(item['u']) is not int or type(item['accepted']) is not bool:raise AssertionError('strict target truth record required')
        bits=tuple(bool(item['u']>>i&1) for i in range(target.nvars))
        truth=target.accepts(bits)
        if item['accepted']!=truth:raise AssertionError('native target truth disagrees')
        if truth:
            decoded=source(item['decoded'],c['n'],division)
            if decoded!=(r.decode(bits[:r.target.nvars]),bits[-1] if division else None) or decoded not in wanted:
                raise AssertionError('target decoder disagrees with actual reduction or original/tag coordinates')
            if boolean_word(item['target_back'],target.nvars)!=bits:raise AssertionError('target inverse failed')
            checked_models.add(bits);stats['target_inverses']+=1
        elif 'decoded' in item or 'target_back' in item:raise AssertionError('invalid target must not claim a decoder')
        stats['target_valuations']+=1
    if checked_models!=native_set:raise AssertionError('all target models must be included among inverse-map checks')
    stats['source_models']=len(wanted);stats['native_target_models']=len(native_set)
    return stats,len(accepted)


def profile_key(row):return (row['case']['id'],row['prefer_direct'],row['width_three'],row['division'])


def inventory_keys():
    return {(identifier,prefer,three,division) for identifier in INVENTORY
            for prefer,three,division in product((False,True),repeat=3)}


def check_fixtures(text):
    expected=inventory_keys();seen=set();totals={};counts={}
    for line in text.splitlines():
        row=json.loads(line);key=profile_key(row)
        if key not in expected or key in seen:raise AssertionError('complete unique construction/case/tag inventory required')
        seen.add(key);stats,count=check_profile(row,INVENTORY[key[0]])
        for name,value in stats.items():totals[name]=totals.get(name,0)+value
        if count is not None:counts[key]=stats['source_models']
    if seen!=expected:raise AssertionError('missing construction/case/tag profile')
    positive=zero=0
    for c in INVENTORY.values():
        if c['scope']=='cost':continue
        for prefer,three in product((False,True),repeat=2):
            exact,strict=counts[c['id'],prefer,three,False],counts[c['id'],prefer,three,True]
            if strict!=2*exact:raise AssertionError('same-source exact count recovery requires factor two')
            positive+=exact>0;zero+=exact==0
    if not positive or not zero or not totals['mixed_profiles'] or not totals['prefix_profiles']:
        raise AssertionError('missing positive/negative/mixed/prefix boundary evidence')
    return dict(totals,cases=len(INVENTORY),positive_strict_pairs=positive,zero_strict_pairs=zero)


def reject_corruptions(text):
    chosen={};keys=[]
    for line in text.splitlines():
        r=json.loads(line);keys.append(profile_key(r));c=r['case']
        selectors={
            'positive':c['n']>=1 and r['sources'] and not r['division'] and not r['impossible'],
            'strict':c['n']>=1 and r['sources'] and r['division'],
            'mixed':r['delta'] and r['C'] and not r['division'],
            'prefix':r['S'] and not r['division'],
            'cost':c['scope']=='cost' and not r['division'],
            'large':r['target_mode']=='models' and not r['division'],
            'zero':c['n']==0 and r['sources'] and not r['division'],
        }
        for label,good in selectors.items():
            if good and label not in chosen:chosen[label]=r
    positive=chosen['positive'];target_index=next(i for i,r in enumerate(positive['targets']) if r['accepted'])
    edits=[
        ('wrong-row-backend','positive',lambda r:r.__setitem__('row_backend','reference' if r['row_backend']=='modular' else 'modular')),
        ('wrong-global-constant-overhead','mixed',lambda r:r.__setitem__('delta',0)),
        ('wrong-weighted-word-count','mixed',lambda r:r.__setitem__('A',r['A']+1)),
        ('wrong-modular-addition-count','mixed',lambda r:r.__setitem__('T',r['T']+1)),
        ('wrong-comparison-zero-count','mixed',lambda r:r.__setitem__('Z',r['Z']+1)),
        ('wrong-row-normalized-bound','mixed',lambda r:r['row_info'][0].__setitem__('normalized_bound',r['row_info'][0]['normalized_bound']+1)),
        ('wrong-raw-clause-sign','mixed',lambda r:r['clauses'][0].__setitem__(0,-r['clauses'][0][0])),
        ('omitted-global-false-row','mixed',lambda r:r['clauses'].pop(0)),
        ('wrong-prefix-coordinate','prefix',lambda r:r['clauses'][0].__setitem__(-1,r['case']['n']+1)),
        ('wrong-prefix-helper-count','prefix',lambda r:r.__setitem__('S',r['S']+1)),
        ('wrong-target-dimension','positive',lambda r:r.__setitem__('target_n',r['target_n']+1)),
        ('wrong-target-width','positive',lambda r:r.__setitem__('K',r['K']+1)),
        ('forged-source-truth','positive',lambda r:r['forward'][0].__setitem__('accepted',not r['forward'][0]['accepted'])),
        ('wrong-source-encoder','positive',lambda r:r['sources'][0]['image'].__setitem__(0,not r['sources'][0]['image'][0])),
        ('wrong-source-inverse','positive',lambda r:r['sources'][0]['source_back']['bits'].__setitem__(0,not r['sources'][0]['source_back']['bits'][0])),
        ('wrong-target-truth','positive',lambda r:r['targets'][0].__setitem__('accepted',not r['targets'][0]['accepted'])),
        ('wrong-target-inverse','positive',lambda r:r['targets'][target_index]['target_back'].__setitem__(0,not r['targets'][target_index]['target_back'][0])),
        ('missing-source-world','positive',lambda r:r['forward'].pop()),
        ('missing-target-world','positive',lambda r:r['targets'].pop()),
        ('omitted-positive-division-tag','strict',lambda r:r.__setitem__('sources',[s for s in r['sources'] if not s['source']['tag']])),
        ('forged-division-factor','strict',lambda r:r.__setitem__('factor',1)),
        ('untyped-division-tag','strict',lambda r:r['sources'][0]['source'].__setitem__('tag',None)),
        ('forged-large-complete-scope','large',lambda r:r.__setitem__('target_mode','complete')),
        ('wrong-wide-ID-field','cost',lambda r:r.__setitem__('id_bits',1)),
        ('forged-cost-only-valuations','cost',lambda r:r['forward'].append(dict(u=0,accepted=True))),
        ('untyped-original-dimension','positive',lambda r:r['case'].__setitem__('n',True)),
        ('omitted-empty-source-witness','zero',lambda r:r['sources'].pop()),
    ]
    rejected=[]
    for name,label,mutate in edits:
        r=copy.deepcopy(chosen[label]);before=json.dumps(r);mutate(r)
        if before==json.dumps(r):raise AssertionError('no-op corruption '+name)
        try:check_profile(r,INVENTORY[chosen[label]['case']['id']])
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('corruption accepted: '+name)
    expected=inventory_keys()
    for name,bad in [('omitted-profile',keys[:-1]),('duplicated-profile',keys+[keys[0]]),
                     ('omitted-zero-source-profiles',[key for key in keys if INVENTORY[key[0]]['n']!=0])]:
        if len(bad)==len(set(bad)) and set(bad)==expected:raise AssertionError('inventory corruption accepted: '+name)
        rejected.append(name)
    return rejected
