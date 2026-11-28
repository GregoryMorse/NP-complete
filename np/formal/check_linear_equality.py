"""Independent integer/field/model oracle for actual Lean equality codecs."""
from np.encodings.linear_equality import unit_rhs_equality
from np.lab import models
from np.testing.linear_equality import INVENTORY,parameters
from np.formal.check_numeric_ilp import strict_equal,word


def check_record(record):
    if set(record)!={'case','division','parameters','forward','sources','targets'}:
        raise AssertionError('Unexpected unit-RHS record schema')
    c=INVENTORY[record['case']['id']];strict_equal(record['case'],c)
    division=record['division']
    if type(division) is not bool:raise AssertionError('Division flag must be Boolean')
    expected=parameters(c,division);strict_equal(record['parameters'],expected)
    n=len(c['coefficient']);nt=expected['n']
    p=unit_rhs_equality(c['coefficient'],c['target'],division=division)
    strict_equal(dict(n=p.nvars,matrix=[list(row) for row in p.matrix],rhs=list(p.rhs),
        coefficient_bits=p.coefficient_bits,rhs_bits=p.rhs_bits,
        nonzeros=p.parameters['nnz'],payload_bits=p.parameters['integer_payload_bits']),expected)
    source_worlds=[tuple(bool(u>>i&1) for i in range(n)) for u in range(2**n)]
    accepted={w for w in source_worlds if sum(a for a,b in zip(c['coefficient'],w) if b)==c['target']}
    target_models=set()
    if len(record['forward'])!=2**n or len(record['targets'])!=2**nt:raise AssertionError('Every world is required')
    for u,(bits,observed) in enumerate(zip(source_worlds,record['forward'])):
        strict_equal(observed,dict(u=u,accepted=bits in accepted))
    sources=set()
    def source_key(value):
        if set(value)!={'bits','tag'}:raise AssertionError('Source bits and tag required')
        bits=word(value['bits'],n);tag=value['tag']
        if division:
            if type(tag) is not bool:raise AssertionError('Strict source tag must be Boolean')
        elif tag is not None:raise AssertionError('Exact source must have no tag')
        return bits,tag
    def describe(bits,tag):return dict(bits=list(bits),tag=tag)
    def encode(bits,tag):return bits+(True,)+( (tag,) if division else () )
    tagged={(w,tag) for w in accepted for tag in ((False,True) if division else (None,))}
    for item in record['sources']:
        if set(item)!={'source','image','source_back'}:raise AssertionError('Incomplete typed source inverse')
        source,tag=source_key(item['source']);image=word(item['image'],nt);back=source_key(item['source_back'])
        key=source,tag
        if key not in tagged or key in sources or image!=encode(source,tag) or back!=key:
            raise AssertionError('Wrong ordinary source map/inverse')
        if not p.accepts(image):raise AssertionError('Native target rejects typed image')
        sources.add(key)
    if sources!=tagged:raise AssertionError('Missing source models or tags')
    for u,observed in enumerate(record['targets']):
        bits=tuple(bool(u>>i&1) for i in range(nt));good=p.accepts(bits)
        fields=dict(u=u,accepted=good)
        if good:
            source=bits[:n];tag=bits[-1] if division else None
            if bits[n] is not True or source not in accepted:raise AssertionError('Auxiliary bit not uniquely forced')
            fields.update(decoded=describe(source,tag),target_back=list(encode(source,tag)))
            target_models.add(bits)
        strict_equal(observed,fields)
    actual=list(models(p))
    if len(actual)!=len(set(actual)) or set(actual)!=target_models:raise AssertionError('Native solver model set differs')
    if target_models!={encode(w,tag) for w,tag in tagged}:raise AssertionError('Counted fiber differs')
    if len(target_models)!=len(accepted)*(2 if division else 1):raise AssertionError('Count recovery differs')
    if division and accepted and len(target_models)<=len(accepted):raise AssertionError('Strict case must have more models')
    return dict(profiles=1,source_valuations=2**n,target_valuations=2**nt,
        source_inverses=len(sources),target_inverses=len(target_models),
        positive_profiles=int(bool(accepted)),zero_profiles=int(not accepted),
        zero_variables=int(n==0),negative_targets=int(c['target']<0),zero_targets=int(c['target']==0),
        signed_profiles=int(any(a<0 for a in c['coefficient'])),
        wide_profiles=int(c['label']=='wide-power-boundary'),
        subset_profiles=int(bool(c['source_bits'])),
        strict_positive_profiles=int(division and bool(accepted)),strict_zero_profiles=int(division and not accepted))


def check_fixtures(output):
    seen=set();stats={};examples=[];sampled=set()
    for line in output.splitlines():
        if not line.strip():continue
        row=__import__('json').loads(line);identifier=(row['case']['id'],row['division'])
        if identifier in seen:raise AssertionError('Repeated profile')
        seen.add(identifier)
        for key,value in check_record(row).items():stats[key]=stats.get(key,0)+value
        c=row['case'];key=(row['division'],c['label'],bool(row['sources']),c['target']<0,c['target']==0,len(c['coefficient'])==0)
        if key not in sampled:sampled.add(key);examples.append(row)
    if seen!={(identifier,division) for identifier in INVENTORY for division in (False,True)}:
        raise AssertionError('Incomplete exact/strict unit-RHS inventory')
    return stats,examples


def reject_corruptions(examples):
    import copy
    base=next(r for r in examples if not r['division'] and r['sources'] and r['case']['coefficient'])
    strict=next(r for r in examples if r['division'] and r['sources'] and r['case']['coefficient'])
    negative=next(r for r in examples if not r['sources'])
    changes=[]
    def add(name,original,mutate):
        row=copy.deepcopy(original);mutate(row);changes.append((name,row))
    for field in ('n','coefficient_bits','rhs_bits','nonzeros','payload_bits'):
        add('wrong-'+field,base,lambda r,field=field:r['parameters'].__setitem__(field,r['parameters'][field]+1))
    add('wrong-upper-helper',base,lambda r:r['parameters']['matrix'][0].__setitem__(-1,r['parameters']['matrix'][0][-1]+1))
    add('wrong-lower-helper',base,lambda r:r['parameters']['matrix'][1].__setitem__(-1,r['parameters']['matrix'][1][-1]+1))
    add('wrong-unit-rhs',base,lambda r:r['parameters']['rhs'].__setitem__(1,0))
    add('false-forced-bit',base,lambda r:r['sources'][0]['image'].__setitem__(-1,False))
    add('wrong-source-inverse',base,lambda r:r['sources'][0]['source_back']['bits'].__setitem__(0,not r['sources'][0]['source_back']['bits'][0]))
    add('missing-source',base,lambda r:r['sources'].pop())
    add('duplicate-source',base,lambda r:r['sources'].append(copy.deepcopy(r['sources'][0])))
    add('missing-target-world',base,lambda r:r['targets'].pop())
    add('missing-source-world',base,lambda r:r['forward'].pop())
    add('invented-model',negative,lambda r:r['targets'][0].__setitem__('accepted',True))
    add('integer-as-boolean',base,lambda r:r['sources'][0]['image'].__setitem__(-1,1))
    index=next(i for i,t in enumerate(base['targets']) if t['accepted'])
    add('wrong-target-inverse',base,lambda r:r['targets'][index]['target_back'].__setitem__(-1,False))
    add('integer-as-division-flag',base,lambda r:r.__setitem__('division',0))
    add('invented-exact-tag',base,lambda r:r['sources'][0]['source'].__setitem__('tag',False))
    add('wrong-strict-source-tag',strict,lambda r:r['sources'][0]['source_back'].__setitem__('tag',not r['sources'][0]['source_back']['tag']))
    add('integer-as-strict-tag',strict,lambda r:r['sources'][0]['source'].__setitem__('tag',1))
    add('false-strict-forced-bit',strict,lambda r:r['sources'][0]['image'].__setitem__(-2,False))
    rejected=[]
    for name,row in changes:
        try:check_record(row)
        except (AssertionError,KeyError,TypeError,ValueError,IndexError):rejected.append(name)
        else:raise AssertionError('Accepted corruption: '+name)
    return rejected
