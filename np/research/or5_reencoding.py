"""Exact fixed-size isolated OR5 codec; not a shared-port gadget."""
from np.model import CNF

SOURCE=CNF(5,((1,2,3,4,5),))
TARGET=CNF(6,((-1,-2),(-1,-3),(-1,-4),(2,-5,-6)))
TARGET_CODES=(0,1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,33,34,36,38,40,42,44,46,50,54,58,62)


def code(values,width):
    values=tuple(values)
    if len(values)!=width or any(type(v) is not bool for v in values):
        raise ValueError('fixed Boolean witness width required')
    return sum(int(v)<<i for i,v in enumerate(values))


def encode(values):
    u=code(values,5)
    if not u:raise ValueError('unsatisfying OR5 source')
    v=TARGET_CODES[u-1]
    return tuple(bool(v & (1<<i)) for i in range(6))


def decode(values):
    v=code(values,6)
    try:u=TARGET_CODES.index(v)+1
    except ValueError:raise ValueError('invalid target model') from None
    return tuple(bool(u & (1<<i)) for i in range(5))
