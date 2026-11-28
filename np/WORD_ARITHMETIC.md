# Modular word endpoints and parameterized weighted rows

Snapshot: 2026-11-14. This proves a smaller construction than the project's retained full-adder loop. It does **not** prove unrestricted word/reduction optimality or close the k=50 grid.

[ModularWords](formal/NPFormal/ModularWords.lean) computes the low W bits of A+B with arbitrary signed/aliased existing inputs. It uses a half adder first, full adders in the middle and a sum-only cell last. Width one uses one XOR. Width zero emits nothing and works even with no source coordinates. No false coordinate is required by this word constructor.

| Word width W | Fresh coordinates H(W) | Clauses M(W) | Occurrences L(W) |
|---|---|---|---|
| 0 | 0 | 0 | 0 |
| 1 | 1 | 4 | 12 |
| W >= 2 | 3W-2 | 10W-6 | 30W-20 |

The retained full-cell loop costs (3W,10W,30W), excluding any shared false prefix. Savings are (2,6,20) at W>=2 and (2,6,18) at W=1. These are exact constructor differences. The old overflow-returning Lean interface and native full-cell reference remain available.

For n declared source coordinates, m source clauses, l source occurrences, optional new false prefix delta in {0,1}, and optional global division tag t in {0,1}, the full framed vector is N=n+delta+H(W)+t, M=m+delta+M(W), L=l+delta+L(W). Raw maximum width is max(source width, delta, 3 if W>0 else 0); the implementation checks this explicitly. Ordinary exact/tagged witness maps have both inverse laws and count preservation/recovery, including zero fibers. Universal low-width adapters for the later complete ILP migration remain separate work.

The strict padded form is larger, so it is a proof/testing reference rather than a registered useful frontier variant.

## Reusable backend contract

[WordBackends](formal/NPFormal/WordBackends.lean) packages a total word program, meaning with a provided false carry, exact cost functions and a width-three bound. Its full backend uses the retained loop; its modular backend ignores the carry and uses specialized endpoints.

[WeightedAccumulator](formal/NPFormal/WeightedAccumulator.lean) proves masking, first-term seeding, accumulation, original coordinates, modular meaning, capacity-guarded integer meaning and costs once for every admitted backend. Its full instantiation equals the old seeded constructor literally, including raw order. The modular backend is coordinatewise no larger in N/M/L for every width and term list.

[AccumulatorRows](formal/NPFormal/AccumulatorRows.lean) reuses the comparator and source predicate. It supplies ordinary exact/tagged witness inverses, counts, integer meaning with capacity and exact vectors. GuardedPrograms.sourceConstraints_valid attaches arbitrary source clauses to a guarded program while preserving earlier assertions.

Let q be the term count, A=max(q-1,0), G=max(W-1,0), and Z=W-popcount(B), with 0<=B<2^W. A row with its shared false prefix has:

| Coordinate | Exact row | Strict reference |
|---|---|---|
| N | n+1+H(W)*A+G | exact N+1 |
| M | 1+M(W)*A+3G+Z | same |
| L | 1+L(W)*A+7G+2Z | same |
| Count | accepted original assignments | twice that count |

Framed source clauses add m/l to M/L. Width is at most three without wider source clauses, and exactly three when W*A+G>0. Low-width cases remain explicit in the implementation oracle. A supplied width can truncate coefficients or overflow: unconditional meaning is total mod 2^W <= B. Integer meaning requires mass(terms)<2^W. Tests include failures of that premise.

## Native integration and evidence

[modular_words.emit](encodings/modular_words.py), exposed as CircuitCNF.add_words_modular, validates all references and equal lengths before allocation and permits a constant-free circuit. [weighted_words.emit](encodings/weighted_words.py) accepts addition='modular'; its default addition='full' remains the checked reference. The registered default ILP compiler now uses this modular seeded accumulator; its explicit arithmetic reference retains the previous loop. [Promotion proof](MODULAR_ILP.md). No new primitive/route is registered.

[WordProgramFixtures](formal/WordProgramFixtures.lean) executes actual typed Lean maps. The [independent checker](formal/check_word_programs.py) compares native literals, ports, integer results, all source worlds, complete native model sets and both inverse directions. Small target spaces are fully enumerated; wider spaces include every native model and explicitly sampled invalid worlds.

The [inventory](fixtures/circuits/word_programs.json) has 2,792 cases / 5,584 exact-or-strict profiles:

| Family | Cases | Source worlds | Target worlds checked | Source/model inverse pairs | Positive / zero strict pairs |
|---|---|---|---|---|---|
| Word endpoints | 1,054 | 5,012 | 331,566 | 3,675 | 548 / 506 |
| Modular rows | 1,738 | 8,270 | 307,990 | 9,888 | 1,535 / 203 |

There are 5,005 complete-target profiles and 579 complete-model-set profiles with invalid-world sampling. Boundaries include zero dimensions, empty/false formulas, unused coordinates, repeated/opposite literals, optional constants, all eight ternary source clauses and every seven-clause omission, discarded overflow, zero coefficients/terms and widths through 129. A separate cost-only test uses source index 2^128 without enumerating that domain.

All 300 deterministic corruptions must fail. [Thirty-four examples](formal/word_program_examples.json) are checked Lean output records. [Five Python methods](tests/test_word_programs.py) check native model sets, both count contracts, savings, atomic invalid-input rejection and large IDs.

Run python -m np.tools.build_word_program_fixtures, python -m unittest np.tests.test_word_programs, then python np/formal/verify.py. Pass a complete Lean output stream to the builder with --examples-from to regenerate examples. Canonical evidence: [formal/verification.json](formal/verification.json).

## Scope and next work

Endpoint specialization, XOR circuits, masking and seeding are established ideas; P106/P108 in [PAPERS.md](PAPERS.md) document related arithmetic constructions and simplification. No construction novelty, prior formal-library priority or measured solver-speed gain is claimed.

Cell minimum-helper theorems do not establish whole-word optima. Larger-helper M/L tradeoffs, width-four alternatives, contextual sharing/alias simplification, other decoders and whole primitive/route optimality remain open. The backend is now promoted into the complete mixed-ILP constructor with grouped costs, maximum-width/ID adapters and reference comparisons for every branch. Whole-word M/L bounds, richer simplifications and additional families remain open.


2026-11-14 update: [MODULAR_ILP.md](MODULAR_ILP.md) records production promotion, generic row/mixed/hybrid interfaces and complete ILP witness/count/size proofs. This does not prove an unrestricted reduction optimum.
