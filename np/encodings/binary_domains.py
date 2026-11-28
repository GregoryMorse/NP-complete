"""Auxiliary-free CNF for an unsigned literal word bounded by a constant."""


def upper_bound_clauses(word, bound):
    word = tuple(word)
    if type(bound) is not int or not 0 <= bound < (1 << len(word)):
        raise ValueError("bound must fit the declared word")
    for j, literal in enumerate(word):
        if not bound & (1 << j):
            yield (-literal,) + tuple(
                -word[k] for k in range(j + 1, len(word)) if bound & (1 << k)
            )
