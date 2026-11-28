# Complete retained-port XOR signed-ILP frontier

Snapshot: 2026-11-14. Canonical proofs live in `ProjectedILPFields` (32
declarations), `ProjectedILPNarrow` (13) and `ProjectedILPFrontier` (39).
The finite [discovery program](research/projected_ilp/discovery.py) is untrusted
and is not the universal lower-bound proof. Only the standard three Lean axioms
are allowed by the canonical verifier. No whole-grid optimum follows.

The retained source has two Boolean coordinates x,y and relation x!=y. Private
coordinates remain ordinary Boolean variables; coefficient and RHS headers are
positive signed two's-complement widths. Discovery enumerates every threshold
truth table and row pair with 0..2 helpers and coefficient/RHS fields <=2 bits.
It keeps minimum-nonzero representatives under each field cap, preferring
smaller actual fields and coefficient L1 on ties. It does not list every
syntactic optimum.

The layout has h private coordinates followed by the two retained ports.
Strict division allows choosing any known divisor greater than one; this is
not a classification for a separately prescribed divisor q>2. Arbitrary
nonprojective codecs and other serialization cost models remain outside scope.

The complete frontier proved in the coordinate-projection class is:

| Contract | N | Rows | NNZ | Coefficient bits | RHS bits | Dense payload |
|---|---:|---:|---:|---:|---:|---:|
| Decision/exact, direct | 2 | 2 | 4 | 2 | 2 | 12 |
| Decision/exact, one-bit RHS | 3 | 2 | 5 | 2 | 1 | 14 |
| Strict uniform, direct plus free bit | 3 | 2 | 4 | 2 | 2 | 16 |
| Strict uniform, one-bit RHS plus free bit | 4 | 2 | 5 | 2 | 1 | 18 |

The direct rows express x+y=1. For the one-bit RHS alternative introduce t and
emit -x-y<=-1 and x+y-t<=0. They force x+y=t=1, so t is unique. Both RHS entries
fit one signed bit. A free tag doubles every good fiber; the exact form remains
smaller and no dominated strict primitive should be registered.

The universal proof proceeds beyond the finite search:

1. Every projected XOR system needs at least two rows (already canonical).
2. Nonmonotonicity in each source bit forces a positive and a negative
   coefficient occurrence in each retained column, hence NNZ>=4 and a positive
   coefficient, which forces a coefficient field of at least two bits.
3. Without helpers, accepting 01 and 10 and rejecting 11 forces a positive RHS:
   if every RHS were nonpositive, each accepted singleton makes both source
   coefficients nonpositive, so 11 also satisfies every row. Thus no-helper
   targets require RHS bits>=2.
4. A one-bit RHS field therefore requires a helper. If every helper coefficient
   were zero, setting all helpers to zero would give the same contradiction.
   Consequently one-bit RHS requires NNZ>=5.
5. For strict fibers, at least one helper is necessary (already canonical).
   With only one helper a strict positive uniform fiber fills both helper
   worlds. In particular the all-zero world satisfies both good boundaries,
   contradicting nonpositive RHS values. Thus one-bit RHS strict targets need
   at least two helpers.
6. Split on RHS width one versus at least two. These coordinate bounds and
   dense payload M*(N*bA+bR) make the corresponding attained point no larger
   in every listed coordinate. Frontier completeness is proved for arbitrary
   helper/row counts and signed coefficients in this retained class. Explicit
   incomparability and Pareto theorems prove that neither point can be removed.

The proofs include polarity witnesses, zero/full-fiber reasoning, coefficient
width/helper bounds, actual matrix NNZ accounting, arbitrary declared fields,
dense payload, all four attained vectors and ordinary exact/tagged codecs.
Compiled Lean codecs agree with independent integer arithmetic and the native
ILP solver on all 4,088 target worlds for h=0..8, including 1,022 inverse pairs
in each direction. Thirteen deliberate corruptions are rejected, including four changed native
constructors and nine malformed typed records. The authoritative admission
receipt is [formal/verification.json](formal/verification.json); its hashes
determine whether the canonical source batch is checked. No whole-grid or nonprojective optimum follows.

Replay from the workspace:

```powershell
python np/formal/verify.py
python -m unittest np.tests.test_linear_equality -v
python np/research/projected_ilp/discovery.py
```

The direct x+y=1 encoding is established prior art. It appears in Table 2 of
[Stevens and Palocsay (2017)](https://pubsonline.informs.org/doi/pdf/10.1287/ited.2017.0177)
and in the binary XOR discussion of [Gusfield's 2017 tutorial](https://www.el-kebir.net/teaching/CS598MEB/Spring_2019/ilp_tutorial.pdf),
slides/pages 66 and 69 (zero-indexed PDF pages). These sources do not establish
the novelty of this precise signed-field/count-contract frontier. The limited
search is not an exhaustive priority review.

These are elementary threshold/slack-variable ideas. Novelty is unestablished;
no literature-first claim or unrestricted reduction optimum is asserted.
