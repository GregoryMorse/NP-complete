# SAT solver targets and benchmarks

The [native comparison](native_sat/README.md) uses CaDiCaL 3.1.0,
192 SATLIB inputs and a twelve-instance 2025 pilot. Atlas 0.2 adds
[standard parity and Hall proofs](native_sat/PROOFS.md), tests multiple
counter encodings and makes live domain decisions opt-in. The next
priorities are an independent panel outside the pilot families, lowering
recognition costs on easy inputs and reducing parity proof bytes and replay time.

The goal is a competitive general-purpose SAT solver and a public set of challenges for testing what it learns from other domains. The [proof-producing CaDiCaL frontend](COMPETITIVE_SAT.md) has a certified arithmetic pass and an A/B benchmark. The [structural SAT prototype](STRUCTURAL_SAT.md) demonstrates checked graph deductions in DPLL. Add one structure-recovery or propagation pass at a time and compare it with the same solver with the pass disabled. [Existing gadget recovery](GADGET_UNFOLDING.md) · [IPASIR-UP user propagation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2023.8)

## Everyday benchmarks

| Suite | What to include | What it tells us |
| --- | --- | --- |
| Correctness and regression | The existing [counted fixtures](fixtures/) and small CNFs with empty clauses, unused variables, duplicate clauses, and contradictory units. Verify full model sets on tiny cases and check learned clauses independently. | Whether the new pass preserves semantics, variable mappings, and proof output. |
| Industrial | Hardware equivalence, bounded model checking, and planning from archived Main Track releases. Retain both SAT and UNSAT cases and multiple families from each application when available. | Whether structure recovery and proof generation pay for themselves on ordinary use. [Official benchmark and solver downloads](https://satcompetition.github.io/2026/downloads.html) |
| Structured combinatorial | Coloring, graph matching and routing, scheduling and packing, cardinality, parity, and arithmetic. Use natural encodings and independently generated variants. | Which recovered structures yield useful deductions, and how well those deductions survive a change of encoding. [Benchmark sources](BENCHMARKS.md) |
| Random controls | SATLIB and independently seeded random 3-SAT near and away from its phase transition. Keep SAT and UNSAT results separate. | The costs of discovery and dispatch where a useful module may be absent. [SATLIB](https://www.cs.ubc.ca/~hoos/SATLIB/benchm.html) |

Keep tuning and evaluation sets separate by family, generator, or release year. Treat variants of one original instance as a group. Select the held-out set before tuning and retain timeouts in the results. Record the input hash, generator and seed when applicable, encoding, solver revision, hardware, cores, memory cap, and timeout. Report checked SAT and UNSAT solves and PAR-2, which charges twice the limit for an unsolved instance. Record end-to-end time with recognition and proof generation, and record proof-checking time and size separately. Include a competitive published entrant as well as the same-core comparison. Check models and UNSAT certificates against the original DIMACS. [Competition output and proof format](https://satcompetition.github.io/2026/output.html)

## Public challenge targets

### Integer factorization across multiplier encodings

Generate reproducible semiprimes with both balanced and unequal factor widths. Keep the factors hidden from the solvers and verify each result by exact multiplication. Include infeasible factor-width cases with checkable UNSAT certificates. Use the same numbers, factor-width constraints and symmetry convention across grade-school multiplication, Karatsuba, Toom–Cook, Schönhage–Strassen, complex FFT with an exactness guarantee, and modular NTT with exact reconstruction. Schönhage–Strassen uses a modular FFT and is a separate implementation choice on this benchmark. Verify the multiplier relation, including carries, overflow and reconstruction, before timing factor search. [GMP multiplication reference](https://gmplib.org/manual/Multiplication-Algorithms.html)

**First public result.** Publish the grade-school versus Karatsuba crossover, or the absence of one across the tested widths. Give CNF size, checked solve time, and search statistics on the same inputs. Compare the unmodified CDCL solver, the candidate solver, and a native factoring baseline. Extend the ladder to Toom–Cook and then the transform-based encodings. Forward multiplication speed and the cost of recovering factors are separate measurements.

### Bitcoin SHA-256d with a 32-bit header nonce

Freeze the block template, Merkle root and all header fields apart from the 32-bit nonce. Keep the full SHA-256d computation. The 80-byte header needs three SHA-256 compression calls overall, with two per nonce attempt after caching the first chunk's state. Use independent templates and a declared threshold ladder. A planted nonce can serve as a separate functional control when its value is hidden from the solver. Compare against optimized native SHA-256d enumeration and the unmodified CDCL solver, including preparation costs. The published Frobenius nonce ladder uses a single full SHA-256 with a planted digest and is a useful control under its own specification. [Bitcoin header and target](https://developer.bitcoin.org/reference/block_chain.html#block-headers) · [Mining compression pipeline](https://nvlpubs.nist.gov/nistpubs/ir/2023/NIST.IR.8460.ipd.pdf) · [Frobenius benchmark](https://github.com/lukehutch/SAT-benchmarks/blob/main/sha256-64r-nonce-scaling/README.md)

**First public result.** Publish checked hits on held-out templates and the growth in work as the threshold tightens. Use multiple templates so a lucky early hit carries little weight. Report throughput improvements and reductions in search work separately.

### Full Bitcoin work with an extraNonce

Use a complete reproducible block template with a variable coinbase extraNonce and header nonce. Independently check the serialized coinbase, transaction ID, Merkle root, header and target. Count all extra work for coinbase and Merkle hashing, which varies with the template. Start with regtest or offline templates and progressively harder targets. Reserve a dated mainnet-difficulty target as the long-range milestone. A historic block is suitable as a validation fixture. Hide its solution from any timed search and use independently generated templates for performance claims. [Bitcoin mining workflow](https://developer.bitcoin.org/devguide/mining.html)

**Headline result.** Produce a fully checked solution to a fresh complete template at the declared target, then show repeatable gains against optimized native hashing over independent templates. Report the target, work budget, hardware, and whether the result is an offline solve or a network-accepted block.

### Busy Beaver independence and state reduction

Start from this repo's [beeping Busy Beaver constructions](../README.md#a-beeping-busy-beaver-that-quasihalts-iff-p--np) and a published halting machine such as James Chang's ZF192. The ZF192 package uses 192 working states, two symbols and a separate halt label. It states its ZF consistency and arithmetic soundness assumptions explicitly. Record the exact theory and proof statement for a ZF or ZFC claim. Count comparable working states and distinguish halt, beep-state and beep-transition conventions. Parameterize the search by the parts of the transition table or compiler being replaced. [ZF192 machine and proof package](https://raw.githubusercontent.com/jamesyc/BusyBeaver/main/ZF192/README.md)

**First public result.** Show a checked state reduction on one published machine or its verified subroutine. A headline result is a smaller comparable machine whose literal transition table has a machine-checked connection to the same logical statement. Finite tests of the table support debugging. The proof establishes the unbounded claim. An UNSAT certificate for a restricted replacement search rules out that search class.

### AES S-box multiplicative complexity

Use the FIPS 197 forward byte substitution and count two-input AND gates in an XOR-AND circuit with affine operations free. Track total gates, ordinary depth and multiplicative depth separately. Use small finite-field blocks to validate the synthesis encoding, then compare with NIST's 32-AND AES S-box reference. Verify the bit convention and exhaust all 256 inputs using an independent implementation. [FIPS 197](https://csrc.nist.gov/pubs/fips/197/final) · [NIST circuit-complexity challenges](https://csrc.nist.gov/projects/circuit-complexity)

**Headline result.** A checked circuit with fewer than 32 ANDs improves the reference upper bound if that reference still stands at publication. A 32-AND circuit with fewer XORs or lower depth is a separate result. A lower-bound claim needs a certificate and a complete account of the circuit class searched.

## Build and release order

1. Fix the proof-producing baseline and the everyday benchmark split. Reuse the counted fixtures to check the integration before measuring speed.
2. Run the first arithmetic experiment on industrial equivalence circuits and paired grade-school and Karatsuba factorization instances. Measure the production path from plain DIMACS. Record experiments supplied with circuit metadata separately so they can diagnose where automatic recovery loses time or coverage.
3. Add the 32-bit Bitcoin nonce ladder and small AES synthesis and Busy Beaver state-reduction cases as independent checks on the same infrastructure. Expand each challenge as its checked evidence improves. Keep full-difficulty Bitcoin work as the long-range milestone.

Public progress reports should include the exact scope, the prior baseline, the checked witness or certificate, and the reproducible run configuration. A competitive SAT claim needs gains on held-out ordinary families as well as any challenge result. Develop openly for now. Revisit release timing for any later competition candidate under the rules of that edition. The 2026 rules required submitted source to be available under a research-use license. [Competition rules](https://satcompetition.github.io/2026/rules.html)
