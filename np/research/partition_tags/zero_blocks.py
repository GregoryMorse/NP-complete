"""Fixed positive arithmetic blocks for exact indexed zero-bit reconstruction.

Research only. These are ordinary codecs, not a registered full reduction.
"""

FREE_THREE_ITEMS=(1,1,1,1,2)
FREE_THREE_TARGET=3


def _word(w,n):
    w=tuple(w)
    if len(w)!=n or any(type(b) is not bool for b in w):
        raise ValueError('complete Boolean word required')
    return w


def encode_three(w):
    a,b,mode=_word(w,3);index=int(a)+2*int(b)
    return tuple((i==index) if mode else (i!=index) for i in range(4))+(mode,)


def decode_three(w):
    w=_word(w,5)
    if sum(a for a,b in zip(FREE_THREE_ITEMS,w) if b)!=FREE_THREE_TARGET:
        raise ValueError('not a block model')
    mode=w[4];index=next(i for i in range(4) if w[i]==mode)
    return bool(index&1),bool(index&2),mode


def encode_one_hot(w):
    a,b,c=_word(w,3);index=int(a)+2*int(b)+4*int(c)
    return tuple(i==index for i in range(8))


def decode_one_hot(w):
    w=_word(w,8)
    if sum(w)!=1:raise ValueError('not a one-hot model')
    index=w.index(True)
    return bool(index&1),bool(index&2),bool(index&4)
