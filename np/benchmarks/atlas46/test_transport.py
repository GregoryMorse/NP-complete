"""Small independent controls. No competition corpus or native solver needed."""

import unittest
from io import BytesIO, StringIO
from itertools import product
from pathlib import Path

from np.benchmarks.atlas33.strict import check

from .booth import append, exchange
from .gates import Auxiliary
from .transport import Proof, column


def adder(xs, s, c):
    for vals in product((0, 1), repeat=len(xs)):
        r = tuple(-x if b else x for x, b in zip(xs, vals))
        for bit, x in enumerate((s, c)):
            yield (*r, x if (sum(vals) >> bit) & 1 else -x)


def tiny():
    # A full adder on one side, two half adders in reverse order on the
    # other. The second column consumes different numbers of carries.
    left = [((1, 2, 3), 4, 5)]
    right = [((3, 1), 6, 7), ((2, 6), 8, 9)]
    upper = [((5, 10), 11, 12)]
    other = [((9, 10, 7), 13, 14)]
    rows = [r for cell in left + right + upper + other for r in adder(*cell)]
    rows.extend([(11,), (-13,)])
    out = StringIO()
    p = Proof(14, rows, out)
    chains, links, bits = column(
        p, (([], []), {}), [(1, 1), (2, 2), (3, 3)], [left, right]
    )
    chains, links, bits = column(p, (chains, links), [(10, 10)], [upper, other])
    p.prove((), bits + [(len(rows) - 1, (11,)), (len(rows), (-13,))])
    return rows, out.getvalue().encode()


class Controls(unittest.TestCase):
    def test_asymmetric(self):
        rows, proof = tiny()
        stats = check(rows, len(rows), BytesIO(proof))
        for key in ("rup", "rat", "pure"):
            self.assertGreater(stats[key], 0)

    def test_rejects_bad_witnesses(self):
        rows, proof = tiny()
        with self.assertRaises(ValueError):
            check(rows[:-1] + [(13,)], len(rows), BytesIO(proof))
        lines = proof.splitlines(True)
        for i, line in enumerate(lines):
            if line.split(b" 0 ", 1)[1].startswith(b"-"):
                lines[i] = line.split(b" 0 ", 1)[0] + b" 0 0\n"
                break
        with self.assertRaises(ValueError):
            check(rows, len(rows), BytesIO(b"".join(lines)))

    def test_retiring_signs(self):
        # Both corrections come off together. A nonempty common prefix
        # forces the proof to use the smallest predecessor index too.
        s = StringIO()
        p = Auxiliary(4, [], s)
        base = []
        append(p, base, [3, 4, 1, 2])
        chains = (base.copy(), base.copy())
        out = exchange(p, chains, {}, ([1, 2], []), ([p.one, p.one], [-1, -2]), [1, 2])
        self.assertEqual(len(out), 6)
        # Shared old ports require no assumptions. Replay the entire prefix.
        import tempfile

        from np.benchmarks.atlas45.columns import prefix

        with tempfile.TemporaryDirectory() as name:
            path = Path(name) / "transfer.lrat"
            path.write_text(s.getvalue())
            self.assertGreater(prefix([], 4, path)["rup"], 0)

    def test_wrong_exchange(self):
        p = Auxiliary(2, [], StringIO())
        with self.assertRaisesRegex(ValueError, "invalid exchange"):
            exchange(p, ([], []), {}, ([], []), ([1], [2]), [1, 2])

    def test_bad_compressor(self):
        p = Proof(4, list(adder((1, 2), 3, 4)), StringIO())
        with self.assertRaisesRegex(ValueError, "not RUP"):
            p.compressor((1, 2), 3, -4)
