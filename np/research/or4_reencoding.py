"""Finite scope counterexample, not a registered general SAT transformation.

The input is exactly one isolated positive OR4 clause. The bijection recodes
its four boundary bits, so it cannot replace port-preserving local gadgets.
"""
from np.model import CNF

SOURCE=CNF(4,((1,2,3,4),))
TARGET=CNF(5,((1,2),(2,3),(4,5)))
TARGET_CODES=(10,11,13,14,15,18,19,21,22,23,26,27,29,30,31)


def bits(code,width):
    return tuple(bool(code&(1<<i)) for i in range(width))


def _code(values,width):
    values=tuple(values)
    if len(values)!=width or any(type(v) is not bool for v in values):
        raise ValueError('fixed Boolean witness width required')
    return sum(int(v)<<i for i,v in enumerate(values))


def encode(values):
    code=_code(values,4)
    if code==0:raise ValueError('unsatisfying OR4 source')
    return bits(TARGET_CODES[code-1],5)


def decode(values):
    code=_code(values,5)
    try:index=TARGET_CODES.index(code)
    except ValueError:raise ValueError('invalid target model') from None
    return bits(index+1,4)
