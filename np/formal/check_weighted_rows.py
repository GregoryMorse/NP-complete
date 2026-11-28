"""Independent complete truth inventories for the clausal ILP frontend."""
from functools import lru_cache
from itertools import product
import json

from np.classic import BinaryILP, ilp_to_cnf, signed_bits
from np.encodings.weighted_rows import classify_row
from np.model import CNF
from np.classic_sizes import environment


def bits(n,u):
    return tuple(bool(u>>i&1) for i in range(n))


def word(value,n):
    if not isinstance(value,list) or len(value)!=n or any(type(x) is not bool for x in value):
        raise AssertionError('complete strictly Boolean word required')
    return tuple(value)


def integers(value):
    if not isinstance(value,list) or any(type(x) is not int for x in value):
        raise AssertionError('strict integer list required')
    return tuple(value)


def _linear(n,matrix,rhs):
    matrix=tuple(map(tuple,matrix));rhs=tuple(rhs)
    return BinaryILP(n,matrix,rhs,signed_bits(a for r in matrix for a in r),signed_bits(rhs))


@lru_cache(None)
def _clause_library(n):
    worlds=tuple(bits(n,u) for u in range(2**n))
    result={tuple(True for _ in worlds)}
    for signs in product((-1,0,1),repeat=n):
        clause=tuple(s*(i+1) for i,s in enumerate(signs) if s)
        result.add(tuple(any(w[abs(lit)-1]==(lit>0) for lit in clause) for w in worlds))
    return result


@lru_cache(None)
def _row_expected(n,code,rhs):
    row=tuple(code//7**i%7-3 for i in range(n))
    degree=sum(a for a in row if a>0)-rhs;total=sum(map(abs,row))
    light=sum(abs(a) for a in row if abs(a)<max(degree,0))
    clause=tuple(i+1 if a<=0 else -i-1 for i,a in enumerate(row) if abs(a)>=max(degree,0))
    lhs=tuple(sum(a*b for a,b in zip(row,bits(n,u))) for u in range(2**n))
    truth=tuple(value<=rhs for value in lhs)
    kind='true' if all(truth) else 'false' if not any(truth) else 'clause' if truth in _clause_library(n) else 'general'
    le=tuple(value+sum(-a for a in row if a<0) for value in lhs)
    ge=tuple(sum(a for a in row if a>0)-value for value in lhs)
    return row,degree,rhs+sum(-a for a in row if a<0),total,light,clause,truth,le,ge,kind


@lru_cache(None)
def _row_keys():
    result=set()
    for n in range(5):
        for row in product(range(-3,4),repeat=n):
            code=sum((a+3)*7**i for i,a in enumerate(row))
            lower=sum(a for a in row if a<0);upper=sum(a for a in row if a>0)
            result.update((n,code,rhs) for rhs in range(lower-1,upper+2))
    return result


@lru_cache(None)
def _profiles():
    result={}
    for n in range(3):
        for code in range(5**n):
            row=tuple(code//5**i%5-2 for i in range(n))
            for r in range(9):result[f'single/{n}/{code}/{r}']=_linear(n,(row,),(r-4,))
    for n in range(4):result[f'free/{n}']=_linear(n,(),())
    result.update(repeated=_linear(2,((1,0),(1,0)),(0,0)),
        contradictory=_linear(2,((1,0),(-1,0)),(0,-1)),
        **{'zero-true':_linear(3,((0,0,0),),(0,)), 'zero-false':_linear(3,((0,0,0),),(-1,)),
           'empty-repeated':_linear(0,((),()),(0,-1)),
           'wide':_linear(2,((2**127,-2**126),),(2**125,))})
    for n in range(3):
        for mask in range(2**(3**n)):
            rows=[];rhs=[]
            for code in range(3**n):
                if mask>>code&1:
                    digits=tuple(code//3**i%3 for i in range(n))
                    rows.append(tuple(0 if d==0 else -1 if d==1 else 1 for d in digits))
                    rhs.append(sum(d==2 for d in digits)-1)
            result[f'cnf/{n}/{mask}']=_linear(n,rows,rhs)
    for n in range(9):result[f'or/{n}']=_linear(n,((-1,)*n,),(-1,))
    result['light-support']=_linear(3,((100,1,0),),(1,))
    result['general-plus-false']=_linear(3,((1,1,1),(0,0,0)),(1,-1))
    return result


def _kind(row,rhs):
    degree=sum(a for a in row if a>0)-rhs;total=sum(map(abs,row))
    if degree<=0:return 'true'
    if degree>total:return 'false'
    return 'clause' if sum(abs(a) for a in row if abs(a)<degree)<degree else 'general'


@lru_cache(None)
def _profile_data(name):
    p=_profiles()[name]
    kinds=tuple(_kind(r,b) for r,b in zip(p.matrix,p.rhs))
    impossible='false' in kinds;supported=impossible or 'general' not in kinds
    if not supported:return p,False,False,None,None,None
    prefix=ilp_to_cnf(p,width_three=True,target_id='sat')
    return p,True,impossible,ilp_to_cnf(p),ilp_to_cnf(p,width_three=True),prefix


def check_fixtures(output):
    row_seen=set();profile_seen=set()
    stats=dict(row_profiles=0,row_valuations=0,normalization_values=0,row_cost_profiles=0,cost_coordinate_checks=0,profiles=0,supported_profiles=0,
        unsupported_profiles=0,source_valuations=0,raw_target_valuations=0,bounded_target_valuations=0,
        source_models=0,raw_target_inverses=0,bounded_target_inverses=0,positive_profiles=0,negative_profiles=0)
    for line in output.splitlines():
        item=json.loads(line)
        if item['kind']=='row':
            n,code,rhs=(item[k] for k in ('n','code','rhs'))
            if any(type(v) is not int for v in (n,code,rhs)) or (n,code,rhs) not in _row_keys() or (n,code,rhs) in row_seen:
                raise AssertionError('complete nonduplicate row inventory required')
            row_seen.add((n,code,rhs))
            row,degree,bound,total,light,clause,truth,le,ge,kind=_row_expected(n,code,rhs)
            numeric=(item[k] for k in ('degree','normalized_bound','total_weight','light_weight'))
            if any(type(v) is not int for v in numeric):raise AssertionError('strict integer normalization required')
            if (integers(item['coefficients']),item['degree'],item['normalized_bound'],item['total_weight'],item['light_weight'],integers(item['clause']),item['classification'])!=(row,degree,bound,total,light,clause,kind):
                raise AssertionError('row normalization, heavy literals or classification differs')
            if (word(item['truth'],2**n),integers(item['le_values']),integers(item['ge_values']))!=(truth,le,ge):
                raise AssertionError('complete integer row/normalization values differ')
            actual=classify_row(row,rhs)
            if (actual.kind,actual.degree,actual.light_weight)!=(kind,degree,light) or kind=='clause' and actual.clause!=clause:
                raise AssertionError('Python row classifier differs')
            if kind=='clause' and tuple(any(bits(n,u)[abs(lit)-1]==(lit>0) for lit in clause) for u in range(2**n))!=truth:
                raise AssertionError('claimed clause does not have the ordinary row truth set')
            costs=item['costs']
            if [v['three'] for v in costs]!=( [False,True] if kind=='clause' else []):
                raise AssertionError('complete clausal-row cost scenarios required')
            for value in costs:
                if type(value['three']) is not bool or any(type(value[k]) is not int for k in ('q','width','zeros')):
                    raise AssertionError('strict row cost coordinates required')
                q=sum(a!=0 for a in row);width=total.bit_length();zeros=width-bound.bit_count()
                h=len(clause);s=max(h-3,0) if value['three'] else 0
                direct=(s,1+3*s,h+6*s);reference=(3*q*width+width-1,10*q*width+3*(width-1)+zeros,30*q*width+7*(width-1)+2*zeros)
                if (value['q'],value['width'],value['zeros'],integers(value['direct']),integers(value['arithmetic']))!=(q,width,zeros,direct,reference):
                    raise AssertionError('weighted-row cost formula differs')
                if any(a>b for a,b in zip(direct,reference)):
                    raise AssertionError('claimed row dominance fails')
                p=_linear(n,(row,),(rhs,))
                predicted=environment(dict(function='ilp_to_cnf',options=dict(width_three=value['three'],encoding='arithmetic')),p)
                if reference!=(predicted['N']-n-1,predicted['M']-1,predicted['LT']-1):
                    raise AssertionError('Lean arithmetic cost differs from actual reference predictor')
                emitted=ilp_to_cnf(p,width_three=value['three']).target
                if direct!=(emitted.nvars-n,len(emitted.clauses),emitted.size.literals):
                    raise AssertionError('Lean direct cost differs from actual emitted clause')
                stats['row_cost_profiles']+=1;stats['cost_coordinate_checks']+=6
            stats['row_profiles']+=1;stats['row_valuations']+=2**n;stats['normalization_values']+=2*2**n
        elif item['kind']=='profile':
            name=item['name']
            if name not in _profiles() or name in profile_seen:raise AssertionError('complete nonduplicate conjunction inventory required')
            profile_seen.add(name)
            p,supported,impossible,raw,bounded,prefix=_profile_data(name)
            if type(item['n']) is not int or (item['n'],tuple(integers(r) for r in item['matrix']),integers(item['rhs']))!=(p.nvars,p.matrix,p.rhs):
                raise AssertionError('ordinary input matrix differs')
            if type(item['supported']) is not bool or type(item['impossible']) is not bool or (item['supported'],item['impossible'])!=(supported,impossible):
                raise AssertionError('wrong frontend admission/false-row guard')
            stats['profiles']+=1;stats['supported_profiles']+=supported;stats['unsupported_profiles']+=not supported
            if not supported:
                if set(item)!={'kind','name','n','matrix','rhs','supported','impossible'}:
                    raise AssertionError('unsupported arithmetic branch cannot claim a Lean target')
                continue
            if prefix.target_id!='sat' or prefix.target!=bounded.target:
                raise AssertionError('direct prefix-to-SAT must retain the same finite CNF')
            for label,r in (('raw',raw),('bounded',bounded)):
                if type(item[label+'_n']) is not int or item[label+'_n']!=r.target.nvars or tuple(integers(c) for c in item[label+'_clauses'])!=r.target.clauses:
                    raise AssertionError('ordinary emitted target/declared free coordinates differ')
            helpers=sum(max(len(c)-3,0) for c in raw.target.clauses)
            if type(item['helpers']) is not int or item['helpers']!=helpers:
                raise AssertionError('wrong prefix helper cost')
            if (bounded.target.nvars,len(bounded.target.clauses),bounded.target.size.literals)!=(raw.target.nvars+helpers,len(raw.target.clauses)+3*helpers,raw.target.size.literals+6*helpers):
                raise AssertionError('complete prefix size vector differs')
            sources=set();images={'raw':set(),'bounded':set()}
            if [r['u'] for r in item['sources']]!=list(range(2**p.nvars)):raise AssertionError('complete source world inventory required')
            for value in item['sources']:
                if type(value['u']) is not int:raise AssertionError('integer source index required')
                w=bits(p.nvars,value['u']);accepted=p.accepts(w)
                if type(value['accepted']) is not bool or value['accepted']!=accepted:raise AssertionError('source truth differs')
                if accepted:
                    sources.add(w)
                    for label,r in (('raw',raw),('bounded',bounded)):
                        image=word(value[label+'_image'],r.target.nvars)
                        if image!=r.encode(w) or not r.target.accepts(image) or word(value[label+'_back'],p.nvars)!=w or r.decode(image)!=w:
                            raise AssertionError('ordinary source image/inverse differs')
                        if label=='bounded' and (prefix.encode(w)!=image or prefix.decode(image)!=w):
                            raise AssertionError('direct prefix-to-SAT source codecs differ')
                        images[label].add(image)
            for label,r in (('raw',raw),('bounded',bounded)):
                targets=set();values=item[label+'_targets']
                if [v['u'] for v in values]!=list(range(2**r.target.nvars)):raise AssertionError('complete target world inventory required')
                for value in values:
                    if type(value['u']) is not int:raise AssertionError('integer target index required')
                    w=bits(r.target.nvars,value['u']);accepted=r.target.accepts(w)
                    if type(value['accepted']) is not bool or value['accepted']!=accepted:raise AssertionError('target truth differs')
                    if accepted:
                        source=word(value['decoded'],p.nvars)
                        if source not in sources or r.decode(w)!=source or word(value['target_back'],r.target.nvars)!=w or r.encode(source)!=w:
                            raise AssertionError('ordinary target decode/inverse differs')
                        if label=='bounded' and (prefix.decode(w)!=source or prefix.encode(source)!=w):
                            raise AssertionError('direct prefix-to-SAT target codecs differ')
                        targets.add(w)
                if targets!=images[label] or len(targets)!=len(sources):raise AssertionError('complete ordinary counts/images differ')
                stats[label+'_target_valuations']+=len(values);stats[label+'_target_inverses']+=len(targets)
            stats['source_valuations']+=len(item['sources']);stats['source_models']+=len(sources)
            stats['positive_profiles']+=bool(sources);stats['negative_profiles']+=not sources
        else:raise AssertionError('unknown weighted-row fixture kind')
    if row_seen!=_row_keys() or profile_seen!=set(_profiles()):raise AssertionError('missing required weighted-row profile')
    return stats


def reject_corruptions(output):
    original=[json.loads(line) for line in output.splitlines()]
    row_index=next(i for i,r in enumerate(original) if r['kind']=='row' and r['classification']=='clause')
    names={r['name']:i for i,r in enumerate(original) if r['kind']=='profile'}
    mutations=[]
    for field in ('degree','normalized_bound','total_weight','light_weight'):
        mutations.append(('wrong-'+field,lambda rows,f=field:rows[row_index].__setitem__(f,rows[row_index][f]+1)))
    mutations += [
        ('wrong-clause-sign',lambda rows:rows[row_index]['clause'].__setitem__(0,-rows[row_index]['clause'][0])),
        ('wrong-row-classification',lambda rows:rows[row_index].__setitem__('classification','general')),
        ('wrong-normalized-LE-value',lambda rows:rows[row_index]['le_values'].__setitem__(0,rows[row_index]['le_values'][0]+1)),
        ('wrong-normalized-GE-value',lambda rows:rows[row_index]['ge_values'].__setitem__(0,rows[row_index]['ge_values'][0]+1)),
        ('wrong-direct-row-cost',lambda rows:rows[row_index]['costs'][0]['direct'].__setitem__(0,1)),
        ('wrong-arithmetic-row-cost',lambda rows:rows[row_index]['costs'][0]['arithmetic'].__setitem__(2,0)),
        ('omitted-zero-variable-row',lambda rows:rows.pop(0)),
        ('omitted-row-world',lambda rows:rows[row_index]['truth'].pop()),
        ('omitted-conjunction-profile',lambda rows:rows.pop(names['free/0'])),
        ('forged-arithmetic-branch-admission',lambda rows:rows[names['single/2/24/5']].__setitem__('supported',True)),
        ('false-row-not-compacted',lambda rows:rows[names['general-plus-false']].__setitem__('raw_n',3)),
        ('omitted-free-coordinate',lambda rows:rows[names['free/3']].__setitem__('raw_n',2)),
        ('wrong-prefix-helper-count',lambda rows:rows[names['or/5']].__setitem__('helpers',0)),
        ('wrong-fresh-prefix-literal',lambda rows:rows[names['or/5']]['bounded_clauses'][0].__setitem__(2,-1)),
        ('omitted-source-world',lambda rows:rows[names['free/3']]['sources'].pop()),
        ('omitted-raw-target-world',lambda rows:rows[names['free/3']]['raw_targets'].pop()),
        ('omitted-bounded-target-world',lambda rows:rows[names['or/5']]['bounded_targets'].pop()),
        ('wrong-raw-source-image',lambda rows:rows[names['free/3']]['sources'][0]['raw_image'].__setitem__(0,True)),
        ('wrong-bounded-source-inverse',lambda rows:rows[names['free/3']]['sources'][0]['bounded_back'].__setitem__(0,True)),
        ('wrong-raw-target-inverse',lambda rows:rows[names['free/3']]['raw_targets'][0]['target_back'].__setitem__(0,True)),
        ('wrong-bounded-target-decoder',lambda rows:rows[names['free/3']]['bounded_targets'][0]['decoded'].__setitem__(0,True)),
        ('forged-bounded-target-truth',lambda rows:rows[names['or/5']]['bounded_targets'][0].__setitem__('accepted',True)),
    ]
    rejected=[]
    for name,mutate in mutations:
        rows=json.loads(json.dumps(original));before=json.dumps(rows)
        mutate(rows)
        if json.dumps(rows)==before:raise AssertionError('no-op corruption: '+name)
        try:check_fixtures('\n'.join(json.dumps(row) for row in rows))
        except (AssertionError,ValueError,KeyError,TypeError,IndexError):rejected.append(name)
        else:raise AssertionError('weighted-row checker accepted corruption: '+name)
    return rejected
