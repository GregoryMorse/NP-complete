"""Polynomial rank codecs for isolated OR clauses; never shared-port gadgets.

The even step uses (2^(2a)-1)=(2^a-1)*(2^a+1). Both plus-formula
tradeoffs are retained under explicit variables/clauses/occurrences/width costs.
No claim is made that this portfolio is globally optimal for every arity.
"""
from dataclasses import dataclass
from functools import lru_cache
from typing import Callable

from np.model import CNF
from np.reductions import cnf_to_3cnf
from np.research import or4_reencoding,or5_reencoding
from np.research.isolation import IsolatedModel,isolate_by_units


def bits(value,width):
    return tuple(bool(value & (1<<i)) for i in range(width))


def code(values,width):
    values=tuple(values)
    if len(values)!=width or any(type(v) is not bool for v in values):
        raise ValueError('fixed Boolean witness width required')
    return sum(int(v)<<i for i,v in enumerate(values))


@dataclass(frozen=True)
class ORCodec:
    arity: int
    target: CNF
    encode: Callable
    decode: Callable
    name: str
    method: str
    isolation: IsolatedModel | None = None

    @property
    def source(self):return CNF(self.arity,(tuple(range(1,self.arity+1)),))

    @property
    def cost(self):
        p=self.target.parameters
        return p['n'],p['m'],p['L'],p['k']


@dataclass(frozen=True)
class PlusCodec:
    exponent: int
    target: CNF
    encode_index: Callable
    decode_index: Callable
    style: str
    isolation: IsolatedModel

    @property
    def cardinality(self):return (1<<self.exponent)+1


@lru_cache(None,typed=True)
def plus_codec(exponent,style='star'):
    if type(exponent) is not int or exponent<0:raise ValueError('nonnegative exponent required')
    if style not in ('star','two-edge') or style=='two-edge' and exponent<3:
        raise ValueError('two-edge codec requires exponent at least three')
    a=exponent
    rows=tuple((1,i) for i in range(2,a+2)) if style=='star' else (
        ((1,2),(3,4))+tuple((1,3,i) for i in range(5,a+2)))
    target=CNF(a+1,rows)
    regular=(5,6,7,9,11,13,14,15)

    def encode_index(index):
        if type(index) is not int or not 0<=index<=(1<<a):raise ValueError('index outside counted domain')
        if style=='star':return ((False,)+(True,)*a) if index==0 else (True,)+bits(index-1,a)
        if index==0:return bits(10,4)+(True,)*(a-3)
        head,tail=divmod(index-1,1<<(a-3))
        return bits(regular[head],4)+bits(tail,a-3)

    def decode_index(values):
        values=tuple(values)
        if not target.accepts(values):raise ValueError('invalid plus-code model')
        if style=='star':return 1+code(values[1:],a) if values[0] else 0
        head=code(values[:4],4)
        if head==10:return 0
        return 1+regular.index(head)*(1<<(a-3))+code(values[4:],a-3)

    pins=(-1,) if style=='star' else (-1,-3)
    return PlusCodec(a,target,encode_index,decode_index,style,isolate_by_units(target,pins))


@lru_cache(None,typed=True)
def prefix_codec(arity):
    if type(arity) is not int or arity<0:raise ValueError('nonnegative arity required')
    source=CNF(arity,(tuple(range(1,arity+1)),))
    r=cnf_to_3cnf(source)
    return ORCodec(arity,r.target,r.encode,r.decode,'prefix-'+str(arity),'retained-port prefix',
                   isolate_by_units(r.target,((1,) if arity>3 else ())+tuple(-i for i in range(2,arity+1))) if arity else None)


def _fixed(arity,module):
    pins=(-2,-4) if arity==4 else (1,5)
    return ORCodec(arity,module.TARGET,module.encode,module.decode,'fixed-'+str(arity),'finite isolated recoding',
                   isolate_by_units(module.TARGET,pins))


def disjoint_or_codec(arity,widths):
    widths=tuple(widths)
    if type(arity) is not int or arity<1 or any(type(w) is not int or not 1<=w<=3 for w in widths):
        raise ValueError('positive source and width-one/two/three target blocks required')
    radices=tuple((1<<w)-1 for w in widths)
    from math import prod
    if prod(radices)!=(1<<arity)-1:raise ValueError('block counts do not match the source')
    rows=[];offset=0
    for w in widths:rows.append(tuple(range(offset+1,offset+w+1)));offset+=w
    target=CNF(offset,tuple(rows))

    def encode(values):
        rank=code(values,arity)-1
        if rank<0:raise ValueError('invalid source model')
        output=[]
        for w,radix in zip(widths,radices):
            rank,digit=divmod(rank,radix);output.extend(bits(digit+1,w))
        assert rank==0
        return tuple(output)

    def decode(values):
        values=tuple(values)
        if not target.accepts(values):raise ValueError('invalid disjoint target model')
        rank=0;scale=1;offset=0
        for w,radix in zip(widths,radices):
            rank+=(code(values[offset:offset+w],w)-1)*scale
            scale*=radix;offset+=w
        return bits(rank+1,arity)

    pins=[];offset=0
    for w in widths:pins.extend(-i for i in range(offset+1,offset+w));offset+=w
    return ORCodec(arity,target,encode,decode,'disjoint-'+str(widths),'mixed-radix disjoint clauses',
                   isolate_by_units(target,tuple(pins)))


def double_codec(child,plus):
    a=child.arity
    if plus.exponent!=a:raise ValueError('even-factor exponents must match')
    offset=child.target.nvars
    rows=child.target.clauses+tuple(tuple((1 if lit>0 else -1)*(abs(lit)+offset) for lit in row)
                                    for row in plus.target.clauses)
    target=CNF(offset+plus.target.nvars,rows)

    def encode(values):
        u=code(values,2*a)
        if not u:raise ValueError('invalid OR source model')
        left,right=divmod(u-1,plus.cardinality)
        return child.encode(bits(left+1,a))+plus.encode_index(right)

    def decode(values):
        values=tuple(values)
        if not target.accepts(values):raise ValueError('invalid even-factor target model')
        left=code(child.decode(values[:offset]),a)-1
        right=plus.decode_index(values[offset:])
        return bits(left*plus.cardinality+right+1,2*a)

    isolation=None
    if child.isolation is not None:
        pins=child.isolation.pins+tuple((1 if lit>0 else -1)*(abs(lit)+offset) for lit in plus.isolation.pins)
        isolation=isolate_by_units(target,pins)
    return ORCodec(2*a,target,encode,decode,'double('+child.name+','+plus.style+')','difference of squares',isolation)


def _pareto(codecs):
    # This frontier permits isolated recoding. Shared-port prefix remains an
    # independently available interface through prefix_codec.
    return tuple(c for i,c in enumerate(codecs) if not any(
        i!=j and all(x<=y for x,y in zip(d.cost,c.cost)) and any(x<y for x,y in zip(d.cost,c.cost))
        for j,d in enumerate(codecs)))


def successor_codec(child):
    """An m-model CNF becomes a (2m+1)-model CNF using a certified corner.

    Only the pins selecting that corner are guarded. Existing rows are kept.
    The special selector branch has exactly one completion.
    """
    if child.arity<1 or child.isolation is None:raise ValueError('a positive source and isolated model are required')
    from np.research.isolation import replay_isolation
    replay_isolation(child.target,child.isolation)
    n=child.target.nvars;free=n+1;selector=n+2
    rows=child.target.clauses+tuple((-selector,lit) for lit in child.isolation.pins)+((-selector,-free),)
    target=CNF(n+2,rows)

    def encode(values):
        rank=code(values,child.arity+1)-1
        if rank<0:raise ValueError('invalid OR source model')
        if rank==0:return child.isolation.values+(False,True)
        index,bit=divmod(rank-1,2)
        return child.encode(bits(index+1,child.arity))+(bool(bit),False)

    def decode(values):
        values=tuple(values)
        if not target.accepts(values):raise ValueError('invalid successor target model')
        if values[-1]:return bits(1,child.arity+1)
        index=code(child.decode(values[:n]),child.arity)-1
        return bits(2+2*index+int(values[-2]),child.arity+1)

    return ORCodec(child.arity+1,target,encode,decode,'successor('+child.name+')','certified 2m+1 lift',
                   isolate_by_units(target,(selector,)))


@lru_cache(None,typed=True)
def binary_recurrence_codec(arity):
    """Uniform all-arity signed 2-CNF forest, with logarithmic recursion depth."""
    if type(arity) is not int or arity<1:raise ValueError('positive integer arity required')
    if arity==1:return disjoint_or_codec(1,())
    a=arity//2
    result=double_codec(binary_recurrence_codec(a),plus_codec(a,'star'))
    return successor_codec(result) if arity%2 else result


def binary_recurrence_parameters(arity):
    if type(arity) is not int or arity<1:raise ValueError('positive integer arity required')
    depth=arity.bit_length()-1
    n=arity+depth+arity.bit_count()-2
    pins=depth if arity & (arity-1)==0 else (arity & -arity).bit_length()
    m=n-pins
    return dict(n=n,m=m,L=2*m,k=0 if arity==1 else 2,pins=pins,depth=depth)


def _state_frontier(codecs):
    # Future successor costs depend on the pin count. Terminal N/M/L dominance
    # alone is not a safe recursive pruning rule.
    unique={}
    for c in codecs:unique.setdefault(c.cost+(len(c.isolation.pins),),c)
    items=tuple(unique.items())
    return tuple(c for key,c in items if not any(
        other!=key and all(x<=y for x,y in zip(other,key)) for other,_ in items))


@lru_cache(None,typed=True)
def _or_states(arity):
    if arity==1:return (disjoint_or_codec(1,()),)
    if arity==0:return (prefix_codec(0),)
    candidates=[prefix_codec(arity),binary_recurrence_codec(arity)]
    if arity==4:candidates.append(_fixed(4,or4_reencoding))
    elif arity==5:candidates.append(_fixed(5,or5_reencoding))
    elif arity==6:candidates.append(disjoint_or_codec(6,(3,2,2)))
    if arity>3:
        if arity%2:
            candidates.extend(successor_codec(child) for child in _or_states(arity-1))
        else:
            a=arity//2
            for child in _or_states(a):
                for style in ('star','two-edge') if a>=3 else ('star',):
                    candidates.append(double_codec(child,plus_codec(a,style)))
    return _state_frontier(candidates)


@lru_cache(None,typed=True)
def or_codecs(arity):
    if type(arity) is not int or arity<0:raise ValueError('nonnegative arity required')
    return _pareto(_or_states(arity))
