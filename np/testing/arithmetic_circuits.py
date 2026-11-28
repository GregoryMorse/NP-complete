"""Deterministic circuit cases, exact cost vectors and integer output oracles."""
from itertools import product

from np.circuits import CircuitCNF


def cases():
    result = []
    unit_groups = set()

    def add(kind, n, left=(), right=(), *, mode='false', op='', carry=0, bound=0, label=''):
        base = dict(kind=kind,n=n,left=list(left),right=list(right),mode=mode,op=op,carry=carry,bound=bound)
        width = len(left)
        name = label or f'{kind}:{mode}:{op}:n{n}:w{width}:{len(result)}'
        variants = [('base',[])] if n > 4 else [('base',[]),('false',[[]])]
        unit_group = kind,mode,op,n
        if n and n <= 4 and unit_group not in unit_groups:
            variants.append(('source-unit',[[n]]))
            unit_groups.add(unit_group)
        if n == 3 and kind == 'gate' and left == (1,) and right == (1,):
            variants.append(('cube8',[[i+1 if b else -(i+1) for i,b in enumerate(bits)]
                                     for bits in product((False,True),repeat=3)]))
        for suffix, extra in variants:
            case = dict(base,id=name+':'+suffix,extra=extra,target_mode='cost' if n > 4 else 'complete')
            if n <= 4 and vector(case)[0]+1 > 12:
                case['target_mode'] = 'samples'
            result.append(case)

    for n in range(4):
        add('identity',n,mode='given')
    for n in range(4):
        add('gate',n,op='false')
        literals = tuple(range(1,n+1))+tuple(range(-n,0))
        for a,b in product(literals,repeat=2):
            for op in ('and','or','xor'):
                add('gate',n,(a,),(b,),mode='given',op=op)

    for n in (0,1):
        literals = tuple(range(1,n+2))+tuple(range(-n-1,0))
        for width in range(3):
            for flat in product(literals,repeat=2*width):
                add('word',n,flat[:width],flat[width:])
    for width in range(3):
        for flat in product((1,-1),repeat=2*width):
            for carry in (1,-1):
                add('word',1,flat[:width],flat[width:],mode='given',carry=carry)
    for n in (2,3):
        literals = tuple(range(1,n+1))+tuple(range(-n,0))
        for a,b in product(literals,repeat=2):
            add('word',n,(a,),(b,))
            add('word',n,(a,),(b,),mode='given',carry=-n)
        for a,b in ((1,2),(1,-1),(-2,-1),(n+1,-n-1)):
            add('word',n,(a,b),(b,a))

    for n in (0,1):
        literals = tuple(range(1,n+2))+tuple(range(-n-1,0))
        for width in range(4):
            for word in product(literals,repeat=width):
                for bound in range(2**width):
                    add('compare',n,word,bound=bound)
    for n in (2,3):
        for width in range(3):
            literals = (1,-1,n+1,-n-1)
            for word in product(literals,repeat=width):
                for bound in range(2**width):
                    add('compare',n,word,bound=bound)
    for n in (1,2):
        for word in ((1,),(-1,),(1,-1),(-1,1),(1,1)):
            for bound in range(2**len(word)):
                for equal in (1,-1):
                    add('compare',n,word,mode='given',carry=equal,bound=bound)

    for n in (0,1,2):
        literals = (n+1,-n-1) if not n else (1,-1,n+1,-n-1)
        add('sum_le',n)
        for a,b in product(literals,repeat=2):
            for bound in (0,1):
                add('sum_le',n,(a,),(b,),bound=bound)
        for a,b in product(literals,repeat=2):
            for bound in range(4):
                add('sum_le',n,(a,b),(b,a),bound=bound)

    for width in (3,7,16,65,128,129):
        for n in (0,1):
            left = tuple((n+1) if i % 2 else -(n+1) for i in range(width))
            right = tuple(-(n+1) for _ in range(width))
            add('word',n,left,right,label=f'wide-word:n{n}:w{width}')
            for bound in (0,2**(width-1),2**width-1):
                add('compare',n,left,bound=bound,label=f'wide-compare:n{n}:w{width}:b{bound}')
                add('sum_le',n,left,right,bound=bound,label=f'wide-sum-le:n{n}:w{width}:b{bound}')
    for n in ((1 << 127)-1,(1 << 128)-2):
        add('word',n,(n,-n-1),(-n,n+1),label=f'wide-ids:word:{n}')
        add('compare',n,(n,-n-1),bound=1,label=f'wide-ids:compare:{n}')
        add('sum_le',n,(n,-n-1),(-n,n+1),bound=1,label=f'wide-ids:sum-le:{n}')
    for n in (0,2):
        add('identity',n,mode='given',op='zero',label=f'zero-block:n{n}')
    assert len({case['id'] for case in result}) == len(result)
    return result


def vector(case):
    n, kind, width = case['n'], case['kind'], len(case['left'])
    z = width-case['bound'].bit_count()
    if kind == 'gate':
        m,l = {'false':(1,1),'and':(3,7),'or':(3,7),'xor':(4,12)}[case['op']]
        n += 1
    else:
        fixed = int(case['mode'] == 'false')
        m = l = fixed
        n += fixed
        if kind in ('word','sum_le'):
            n += 3*width;m += 10*width;l += 30*width
        if kind in ('compare','sum_le'):
            gates = max(width-1,0)
            n += gates;m += 3*gates+z;l += 7*gates+2*z
    return n,m+len(case['extra']),l+sum(map(len,case['extra']))


def native(case):
    n,kind,mode,op = (case[k] for k in ('n','kind','mode','op'))
    c = CircuitCNF(n,constant=(op == 'false' if kind == 'gate' else mode == 'false'))
    ports = dict(sums=[],carry=0,equal=0)
    if kind == 'gate':
        if op == 'false':
            ports['sums'] = [c.false]
        else:
            a,b = case['left'][0],case['right'][0]
            out = c.and_gate(a,b) if op == 'and' else c.or_gate((a,b)) if op == 'or' else c.xor_gate(a,b)
            ports['sums'] = [out]
    if kind in ('word','sum_le'):
        if mode == 'false':
            ports['sums'] = list(c.add_words(case['left'],case['right']))
            ports['carry'] = c.next_variable-1 if case['left'] else c.false
        else:
            carry = case['carry']
            for a,b in zip(case['left'],case['right']):
                bit,carry = c.full_adder(a,b,carry)
                ports['sums'].append(bit)
            ports['carry'] = carry
    if kind in ('compare','sum_le'):
        word = case['left'] if kind == 'compare' else ports['sums']
        initial = -c.false if mode == 'false' else case['carry']
        before = c.next_variable-1
        if mode == 'false':
            c.at_most_constant(word,case['bound'])
        else:
            equal = initial
            for i in reversed(range(len(word))):
                digit = bool(case['bound'] >> i & 1)
                if not digit:c.clause((-equal,-word[i]))
                if i:equal = c.and_gate(equal,word[i] if digit else -word[i])
        ports['equal'] = before+len(word)-1 if len(word)>1 else initial
    for row in case['extra']:
        c.clause(row)
    return c,ports


def literal(lit, bits):
    return bits[abs(lit)-1] == (lit > 0)


def unsigned(word, bits):
    return sum(int(literal(lit,bits)) << i for i,lit in enumerate(word))


def oracle(case, bits):
    """Use integer addition/comparison, independently of gates and clauses."""
    before = bits+((False,) if case['mode'] == 'false' or case['op'] == 'false' else ())
    kind,width = case['kind'],len(case['left'])
    result = dict(accepted=True,sum_value=None,carry_value=None,equal_value=None,total=None)
    if kind == 'gate':
        op = case['op']
        if op == 'false':value = False
        else:
            a,b = literal(case['left'][0],before),literal(case['right'][0],before)
            value = (int(a)+int(b)) == 2 if op == 'and' else (int(a)+int(b)) > 0 if op == 'or' else (int(a)+int(b)) % 2 == 1
        result['sum_value'] = int(value)
    if kind in ('word','sum_le'):
        carry = False if case['mode'] == 'false' else literal(case['carry'],before)
        total = unsigned(case['left'],before)+unsigned(case['right'],before)+int(carry)
        result.update(total=total,sum_value=total % (2**width),carry_value=total >= 2**width)
    if kind in ('compare','sum_le'):
        value = unsigned(case['left'],before) if kind == 'compare' else result['sum_value']
        initial = True if case['mode'] == 'false' else literal(case['carry'],before)
        result['accepted'] = not initial or value <= case['bound']
        result['equal_value'] = initial and (width <= 1 or value >> 1 == case['bound'] >> 1)
    # The fixture's extra clauses use only original coordinates or the empty
    # clause; thus this source test does not depend on the operational image.
    if any(abs(lit)>case['n'] for row in case['extra'] for lit in row):
        raise AssertionError('original-coordinate boundary clauses required')
    result['accepted'] &= all(any(literal(lit,bits) for lit in row) for row in case['extra'])
    return result


def target_codes(case, n, forward):
    if case['target_mode'] == 'complete':
        if n>12:raise AssertionError('complete target enumeration exceeds declared small limit')
        return range(2**n)
    if case['target_mode'] == 'cost':
        return ()
    images = [sum(int(b) << i for i,b in enumerate(bits)) for bits in forward]
    return sorted({0,2**n-1,*images,*(u ^ (1 << i) for u in images for i in range(n))})
