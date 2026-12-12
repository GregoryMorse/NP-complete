"""Compact the private unused-variable components of the SM10 layout."""

from itertools import product

from np.encodings.set_matching_sizes import matching_parameters
from np.families.common import DomainSize
from np.families.set_matching import PerfectThreeMatching
from np.reductions import Reduction
from np.transforms.set_matching import exact_one_to_perfect_matching


CUBE = tuple(product(range(2),repeat=3))


def paired_mask(first, second):
    choice = 2*first + second
    return tuple(i in (choice,7-choice) for i in range(8))


def pair_unused(p):
    base = exact_one_to_perfect_matching(p,source_id=p.kind)
    m = len(p.clauses)
    n_unused = p.nvars - len({abs(literal) for c in p.clauses for literal in c})
    blocks, lone = divmod(n_unused,2)
    fixed_rows = 9*m
    fixed_labels = 4*m
    triples = list(base.target.triples[:fixed_rows])
    for pair in range(blocks):
        start = fixed_labels + 2*pair
        triples.extend((start+x,start+y,start+z) for x,y,z in CUBE)
    if lone:
        triples.extend(tuple(v-2*blocks for v in row) for row in base.target.triples[-4:])
    q = fixed_labels + 2*(blocks+lone)
    target = PerfectThreeMatching(q,tuple(triples))
    params = matching_parameters((q,)*3,fixed_rows+4*n_unused,q,True)
    expected = DomainSize(tuple(sorted(params.items())))
    assert target.size == expected

    def encode(w):
        original = base.encode(w)
        result = original[:fixed_rows] + tuple(bit for start in range(fixed_rows,fixed_rows+8*blocks,8)
                                              for bit in paired_mask(original[start+2],original[start+6]))
        result += original[-4:] if lone else ()
        assert target.accepts(result)
        return result

    def decode(w):
        if not target.accepts(w):
            raise ValueError('invalid target witness')
        original = list(w[:fixed_rows])
        for start in range(fixed_rows,fixed_rows+8*blocks,8):
            choice = next(i for i in range(4) if w[start+i])
            for bit in (bool(choice//2),bool(choice%2)):
                original.extend((not bit,not bit,bit,bit))
        if lone:
            original.extend(w[-4:])
        decoded = base.decode(tuple(original))
        assert encode(decoded) == w
        return decoded

    return Reduction('sm10-paired-unused',base.source_id,base.target_id,p,target,'bijective',expected,decode,encode)
