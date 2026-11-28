"""Complete-world checks against the registered C07 hidden-variable map."""
from itertools import product
import json
from math import prod

from np.families.csp import FiniteCSP
from np.reductions import count_factor
from np.transforms.constraints import binary_to_csp, csp_to_binary


def hidden_inputs():
    yield FiniteCSP((), ())
    yield FiniteCSP((), (((), ((),)),))
    yield FiniteCSP((), (((), ()),))
    yield FiniteCSP(((),), ())
    yield FiniteCSP(((0, 12), (1,)), ())
    selected = tuple(product((0, 1), repeat=3))
    for key in range(1 << len(selected)):
        rows = tuple(w for code, w in enumerate(selected) if key & (1 << code))
        yield FiniteCSP(((0, 1),) * 3, (((2, 0, 1), rows),))
    high = 2**127 + 5
    yield FiniteCSP(((2, high), (0, 11), (5, 9), (7, 8), (0, 2)),
                    (((3, 1, 0, 2), ((7, 11, high, 5), (8, 11, 2, 9))),
                     ((4,), ((0,),)),
                     ((0, 3, 1), ((2, 8, 11), (high, 7, 11), (2, 7, 0)))))
    yield FiniteCSP(((1, 15), (0, 11), (5,), (7, 8)),
                    (((2, 2, 3, 0), ((5, 5, 8, 1), (5, 5, 8, 1))),
                     ((), ((),)),
                     ((3, 2, 0), ((7, 5, 15), (8, 5, 1)))))
    yield FiniteCSP(((0, 4), (0,), (), (0,)),
                    (((1, 2, 3), ()), ((1,), ((0,),))))


def check_hidden(output, *, ordered=False):
    observed = [json.loads(line) for line in output.splitlines()]
    sources = list(hidden_inputs())
    assert len(observed) == len(sources)
    counts = dict(profiles=len(sources), source_worlds=0, target_worlds=0, inverse_pairs=0)
    for source, (domains, tables, forward, backward) in zip(sources, observed):
        reference = csp_to_binary(source)
        target = reference.target
        assert count_factor(reference) == 1
        lifted = binary_to_csp(target)
        assert count_factor(lifted) == 1 and lifted.predicted_size == lifted.target.size
        assert lifted.target.domains == target.domains and lifted.target.tables == target.tables
        assert domains == [list(d) for d in target.domains]
        lean_tables = tuple((tuple(s), tuple(map(tuple, rows))) for s, rows in tables)
        if ordered:
            assert target.tables == lean_tables
        else:
            assert sorted(target.tables) == sorted((s, tuple(sorted(rows))) for s, rows in lean_tables)
        assert reference.predicted_size == target.size
        wide = [(s, rows) for s, rows in source.tables if len(s) > 2]
        small = [(s, rows) for s, rows in source.tables if len(s) <= 2]
        assert target.parameters["n"] == source.parameters["n"] + len(wide)
        assert target.parameters["D"] == source.parameters["D"] + sum(len(rows) for _, rows in wide)
        assert target.parameters["c"] == len(small) + sum(len(scope) for scope, _ in wide)
        assert target.parameters["T"] == (sum(len(rows) for _, rows in small) +
                                           sum(len(scope)*len(rows) for scope, rows in wide))
        expected_forward = []
        for w in product(*source.domains):
            if source.accepts(w):
                image = reference.encode(w)
                assert target.accepts(image) and reference.decode(image) == w
                expected_forward.append([list(w), list(image), list(w)])
        expected_backward = []
        for w in product(*target.domains):
            if target.accepts(w):
                assert lifted.target.accepts(w) and lifted.encode(w) == lifted.decode(w) == w
                decoded = reference.decode(w)
                assert source.accepts(decoded) and reference.encode(decoded) == w
                expected_backward.append([list(w), list(decoded), list(w)])
        assert sorted(forward) == sorted(expected_forward)
        assert sorted(backward) == sorted(expected_backward)
        assert len(forward) == len(backward)
        counts["source_worlds"] += prod(map(len, source.domains))
        counts["target_worlds"] += prod(map(len, target.domains))
        counts["inverse_pairs"] += len(forward)
    return counts
