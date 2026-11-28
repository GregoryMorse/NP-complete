# First-term seeded weighted words

Snapshot: 2026-11-14. This is a proved and implementation-checked shared constructor. The complete registered ILP default now uses the modular seeded accumulator, with proved full parameter formulas and its actual low-width/maximum-width adapters. The unseeded arithmetic reference remains available. No whole-grid optimum is claimed.

For ordered terms `(literal, nonnegative coefficient)`, each coefficient masks a little-endian W-bit word: a set coefficient bit selects the literal and a zero bit selects the shared false literal. The first masked term is already the initial sum. Only the remaining `max(q-1,0)` terms require additions. Empty sums return the all-false word. Zero coefficients, repeated/opposite literals, signed constants and zero-width words remain explicit.

`SeededWords.modular` proves the result equals the selected integer total modulo `2^W` for every assignment. `no_overflow` and `chosen_width` give integer equality when the coefficient mass fits. `reference_value` proves equality to the project's existing word construction; `reference_savings` proves the exact size difference. `WeightedRows.compareWord` supplies reusable comparison semantics, costs and width bounds for any total word program, independently of how the word was computed.

For a row built with one shared false coordinate, write `A=W*max(q-1,0)`, `G=max(W-1,0)` and `Z=W-popcount(bound)`, with `0<=bound<2^W`:

| Coordinate | Exact construction | Strict factor-two reference |
|---|---|---|
| Variables N | n+1+3A+G | n+2+3A+G |
| Clauses M | 1+10A+3G+Z | same |
| Literal occurrences L | 1+30A+7G+2Z | same |
| Count | number of accepted original assignments | twice that number |

For every nonempty term list, the old row has exactly **3W more variables, 10W more clauses and 30W more occurrences**. The comparator and shared false overhead are identical. At W=0 these differences are zero. This is a proved comparison of two constructors, not a lower bound against all circuits or reductions.

The row predicate is modular unless capacity is established. `SeededRows.withFalse_integer`, `integerWitnesses` and `integer_count_eq` supply the integer interpretation under that premise. The ordinary and strict interfaces have actual typed encoders/decoders and both inverse laws; `count_eq` and `strict_count_eq` include empty fibers. The extra bit is a dominated reference useful for testing/count-contract reuse, not an additional Pareto alternative.

`SeededRows.width_three` proves maximum width three whenever `W*max(q-1,0)+G>0`. The single-term, one-bit, bound-zero row instead has raw width two. For example, the row on one original Boolean with coefficient one and bound zero emits two variables, two clauses and three occurrences, compared with five variables, twelve clauses and thirty-three occurrences in the reference. Width-zero rows retain only the false unit. The Python independent cost oracle checks all these cases; a universal exact low-width adapter for the full ILP frontend remains open.

The finite inventory exhausts n=0..1, term counts 0..2, every original/false signed literal, coefficients 0..2, W=0..2 and every in-range bound. Additional cases cover unused coordinates, three terms, wide words through 129 bits, coefficient truncation and overflow. Complete small target worlds and complete native model sets at larger widths are distinguished; large invalid worlds are sampled. All native models are included in the Lean inverse comparisons.

The audit contains 1,727 cases / 3,454 exact-or-strict profiles, 8,094 original source worlds, 498,286 target worlds and 9,858 ordinary model/inverse pairs. It checks 1,529 positive exact/strict pairs and 198 zero pairs. There are 428 zero-width profiles, 142 empty-term profiles and 1,414 overflowing source worlds. Fifty-eight corrupted evidence records are rejected. These finite comparisons supplement the universal Lean theorems.

Run `python -m unittest np.tests.test_seeded_rows`, then `python np/formal/verify.py` for the canonical Lean build, axiom audit and independent raw-clause/count/inverse checks. Regenerate the input inventory with `python -m np.tools.build_seeded_fixtures`. Six checked Lean output examples are retained in `formal/seeded_row_examples.json`; the full temporary output need not be kept. This batch uses no external code and makes no literature-first or solver-speed claim.


## Parameterized endpoint word and row proofs (2026-11-14)

The signed/aliased modular word constructor now has all-width semantics, ordinary exact/tagged witness/count maps, raw/framed N/M/L formulas and proved endpoint savings against the retained full-cell loop. A backend interface shares seeded accumulation and comparison proofs across both constructors; the reference instantiation equals the existing seeded emitter literally. The explicit modular Python word/row helper is independently checked. The registered default ILP constructor now uses the modular seeded backend. Its mixed-row promotion, actual low-width admission and grouped parameters are proved; broader contextual, whole-word and global optimality remain open.

[Exact scope, vectors and implementation evidence](WORD_ARITHMETIC.md).


2026-11-14 update: [MODULAR_ILP.md](MODULAR_ILP.md) records production promotion, generic row/mixed/hybrid interfaces and complete ILP witness/count/size proofs. This does not prove an unrestricted reduction optimum.
