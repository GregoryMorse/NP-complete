"""Tagged or exact count recovery when Exact Cover has a single element."""

from np.classic import ExactCover
from np.reductions import Reduction
from np.transforms.steiner import exact_to_steiner

from .compact import reweight


def single_element_to_steiner(source: ExactCover) -> Reduction:
    """Use one budget bit and one weight bit on an indexed one-element cover."""
    if source.universe != 1:
        raise ValueError("the universe must contain exactly one element")
    target = reweight(exact_to_steiner(source).target, 1, 0)
    roots = len(source.sets)
    singleton_rows = tuple(i for i, row in enumerate(source.sets) if row)
    factor = 1 << max(0, len(singleton_rows) - 1)

    def encode_tagged(word, tag):
        flags = []
        index = 0
        for i in singleton_rows:
            if word[i]:
                flags.append(True)
            else:
                flags.append(bool(tag & (1 << index)))
                index += 1
        return tuple(word) + tuple(flags)

    def decode_tagged(word):
        source_word, flags = word[:roots], word[roots:]
        tag = 0
        index = 0
        for i, flag in zip(singleton_rows, flags, strict=True):
            if not source_word[i]:
                tag |= int(flag) << index
                index += 1
        return source_word, tag

    def encode(word):
        if not source.accepts(word):
            raise ValueError("invalid Exact Cover witness")
        return encode_tagged(word, 0)

    def decode(word):
        if not target.accepts(word):
            raise ValueError("invalid Steiner Tree witness")
        return decode_tagged(word)[0]

    return Reduction(
        id='single_element_to_steiner', source_id='exact-cover', target_id='steiner-tree',
        source=source, target=target, counting='constant_factor' if factor > 1 else 'bijective',
        predicted_size=target.size, decode=decode, encode=encode if factor == 1 else None,
        metadata={'count_factor': factor}, encode_tagged=encode_tagged, decode_tagged=decode_tagged,
    )
