# Functional blocks: promoted to the canonical library

The former staged block source, standalone verifier and duplicate half-adder data have been removed after hash-checked promotion. The [41-declaration receipt](block_verification.json) is historical: it retains its audit, original source hashes and the list of removed staging files. It is not additional current proof coverage.

The maintained sources are [FunctionalBlocks](../../formal/NPFormal/FunctionalBlocks.lean), [HalfAdderCell](../../formal/NPFormal/HalfAdderCell.lean) and [HalfAdderBounds](../../formal/NPFormal/HalfAdderBounds.lean). The canonical block interface has been extended with heterogeneous program concatenation, arbitrary initial CNF, final assertions, source-coordinate preservation, both ordinary witness inverses, exact counts, one global strict tag and additive costs/widths. Empty programs, zero-size blocks, aliases and unused original coordinates are included.

The native half-adder emitter and complete small implementation fixtures are admitted with the retained-port minimum-variable bounds. Concrete word/comparator/mixed-row wiring, contextual sharing and whole-word optimality remain open. The older five-gate reference and its all-width bit-vector recurrence remain a separate audit.

[Current statements, formulas, test coverage and prior art](../../ARITHMETIC_CIRCUITS.md). [Canonical audit](../../formal/verification.json). Reproduce from the repository root with `python np/formal/verify.py`.
