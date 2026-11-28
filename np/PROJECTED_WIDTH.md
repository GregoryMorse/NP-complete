# Counted projection and the optimal clause-width coordinate

Snapshot: 2026-11-14. The retained half-adder, full-adder, AND, OR and XOR relations have **minimum possible maximum CNF clause width three** when the decoder projects onto the prescribed boundary coordinates. The lower bound permits any number of Boolean helpers and any number of raw clauses. Exact and factor-two constructions attain it. This is one optimal size coordinate in a stated representation class; it does not close whole-gadget M/L tradeoffs or unrestricted reduction optimality.

## Representation and count contracts

For formula F, retained-coordinate map p and boundary assignment s, the actual fiber is

`{t : complete target Boolean assignment | F(t) and t composed with p = s}`.

Declared unused bits remain part of this domain. A decision representation has a nonempty fiber exactly on the valid boundary relation. A pure parsimonious representation has fiber size one there and zero elsewhere. A recoverable uniform representation has known positive fiber size q there and zero elsewhere. Positivity is necessary: the false formula has zero fibers everywhere and cannot represent a relation with a valid boundary, despite satisfying a vacuous q=0 counting condition.

The boundary includes both inputs and prescribed outputs: four bits for the half adder, five for the full adder, and three for a Boolean gate. These are not the native constructor's original-input-only witness codes. The full-adder native order is `(a,b,c,parity,sum,carry)`, retaining coordinates `(0,1,2,4,5)`. The catalogue order is `(a,b,c,sum,carry,parity)`, retaining the first five. All indices here are zero-based.

## Proof and attaining constructions

The satisfying assignments of every raw width-at-most-two CNF are closed under coordinatewise Boolean majority. This remains true after projecting away any helper coordinates. Each of the five retained relations has three valid boundaries whose majority is invalid, ruling out every such width-two representation. Empty clauses, empty formulas, repeated literals, tautologies and unused coordinates are included in the argument.

The canonical [MajorityClosure](formal/NPFormal/MajorityClosure.lean) proves this for arbitrary target coordinate types, with no finite helper budget. Its positive-count adapter and complete-world catalogue adapter transport the obstruction to exact and uniform counting. [CellWidths](formal/NPFormal/CellWidths.lean) supplies the five clients, actual canonical completions, both ordinary witness inverses, exact/factor-two fibers and matching width-three formulas. [CellWidthCodecs](formal/NPFormal/CellWidthCodecs.lean) proves the actual prefix and wanted-predicate codec laws, connecting the existing half/full-adder catalogue contracts for **every helper count, every positive required fiber count and any optional upper count**.

| Retained relation | Boundary bits | Exact target N / M / L | Factor-two target N / M / L | Maximum width |
|---|---:|---|---|---:|
| Half adder | 4 | 4 / 6 / 16 | 5 / 6 / 16 | 3 |
| Full adder | 5 | 6 / 10 / 30 | 7 / 10 / 30 | 3 |
| AND | 3 | 3 / 3 / 7 | 4 / 3 / 7 | 3 |
| OR | 3 | 3 / 3 / 7 | 4 / 3 / 7 | 3 |
| XOR | 3 | 3 / 4 / 12 | 4 / 4 / 12 | 3 |

The strict form adds one free final Boolean bit, leaves clauses/occurrences/width unchanged and doubles every valid boundary's models. Division by two recovers the exact count. Exact dominates that padding, so the strict form remains a proof/reference case rather than a new registered Pareto entry. The exact construction also supplies decision correctness; no separate decision-only emitter is needed. The previously proved minimum-variable M/L points have their own narrower width-three template hypotheses, documented in [ARITHMETIC_CIRCUITS.md](ARITHMETIC_CIRCUITS.md).

## Reusable transport API

[CountedFibers](formal/NPFormal/CountedFibers.lean) defines complete ordinary fiber models and their duplicate-free enumeration. `count_of_equiv` derives fiber cardinalities from actual typed bijections. `counted_unique` derives pure parsimony from a canonical completion and its inverse law. `paddedWitnesses` and `padded_count` give both inverse maps and exact doubling. `reindexedWitnesses` and `reindexed_count` preserve every individual fiber under a coordinate bijection, including zero fibers and duplicate boundary ports. `CellWidthCodecs` uses this transport to connect the native and reordered catalogue full adders.

These laws make no polynomial-runtime or solver-performance claim. A different decoder, aliased/constant-restricted boundary relation, shared contextual gadget or width-four size tradeoff needs its own analysis. In particular, minimizing width does not establish that the width-three construction wins every N/M/L scenario. Full primitive and route optimality flags remain false.

## Implementation evidence and boundaries

[CellWidthFixtures.lean](formal/CellWidthFixtures.lean) executes the actual typed witness maps. The [independent checker](formal/check_cell_widths.py), [case library](testing/cell_widths.py) and four [native test methods](tests/test_cell_widths.py) verify:

- Fourteen native/catalogue exact/strict cell profiles: all 240 boundaries and 552 target assignments; 108 source and target inverse pairs/models; 168 invalid fibers; all seven positive exact/strict pairs have the expected strict count increase.
- All 522 normalized CNFs through two variables, with empty/identity/duplicate boundary ports, coordinate permutations and padding: 6,200 profiles, 24,680 original worlds, 37,020 target worlds, 18,552 individual boundary fibers and 2,346 source/target inverse pairs. There are eight zero-dimensional profiles, 2,064 aliased-port profiles, 581 positive strict pairs and 2,519 zero pairs.
- 1,905 complete small prefix-code cases, 2,000 actual adder-catalogue code cases and 80 explicitly sampled wide-code cases, including 64/128/129-bit boundaries. Wide cases evaluate selected coordinate values; they never enumerate a huge Boolean universe.
- The five majority counterexamples; all 72 raw signed/repeated clauses through width two on zero through three coordinates; all 278 Boolean relations there, with 23,417 row triples and 132,130 relation triples. The finite converse check is separate from the universal Lean lower bound.
- Forty-five deliberate corruptions, including wrong retained ports, signs, fiber counts, source/target inverse maps, missing tags/worlds, zero-dimensional omissions, untyped fields, forged wide scopes and incomplete/duplicate inventories.

Small [saved examples](formal/cell_width_examples.json) retain every cell profile and selected transport/codec regressions. Regenerate them with `python np/tools/build_cell_width_examples.py <complete-lean-jsonl>`; the builder checks the full emission before saving the subset. The canonical verifier requires exact agreement with newly emitted examples. The older [research entry point](research/majority_closure/README.md) now imports the canonical proof source rather than maintaining a second copy.

Canonical build, axiom and source-hash evidence is [formal/verification.json](formal/verification.json). The majority-closure argument is established Boolean constraint theory; no new mathematical construction, literature-first formalization or solver speedup is claimed. Prior-library novelty remains unestablished. The integration and scoped optimality proof are recorded under RR016 in [RESEARCH_RESULTS.md](RESEARCH_RESULTS.md).
