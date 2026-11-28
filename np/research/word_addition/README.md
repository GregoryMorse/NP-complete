# Two-bit modular addition: a retained-port variable minimum

Snapshot: 2026-11-14. The proof is now included in the canonical Lean library and k=50 component atlas. [Canonical evidence](../../formal/verification.json) audits it with the shared library; [focused replay](verification.json) checks that parent evidence and the typed examples again.

For two two-bit unsigned words A and B, retain six distinct Boolean coordinates
in the order [a0,b0,a1,b1,s0,s1]. The source relation is S=(A+B) mod 4. Other
coordinates are private, the decoder is coordinate projection, and every raw
CNF clause has length at most three. Clause order, repetitions, tautologies,
empty clauses, unused private bits and an unbounded number of clauses are
allowed by the lower-bound theorem.

**Decision correctness needs at least two private variables.** The same bound
holds for pure parsimony and every positive uniform counting factor. The actual
endpoint word constructor attains two private variables with pure parsimony:
N=8, M=14, L=40, maximum width three. Here N includes six retained ports; the
four fresh coordinates allocated by the native word constructor include its
two output ports. The statement establishes minimum N in this class. It does
not establish minimum M or L at that N.

A padded factor-two reference has N=9, M=14, L=40 and recovers the original
count by dividing by two. Its minimum N is not proved, and this larger variant
is not registered as a useful size frontier. Decision and exact counting use
the same smaller construction. The decision lower bound permits nonuniform
positive fibers, so it also rules out smaller decision-only gadgets.

## Proof and reuse

[Exclusion.lean](../../formal/NPFormal/TwoBitAddition/Exclusion.lean) reuses the already proved seven-variable
width-three catalogue from FullAdder.Catalogue7. That catalogue includes all
379 normalized clauses and its kernel-checked reflection covers arbitrary raw
clauses. Reusing it here does not assume the relation is a full adder.

The untrusted [discovery script](build_certificate.py) emits a [119-node
certificate](certificate.json) with 60 explicit negative-world leaves. Each
internal node considers both possible helper assignments for a required
positive boundary. Lean checks the complete computed branch inventory, the
exact eligible clause pool and each surviving negative world. No clause-count
budget, numerical MILP bound or externally asserted optimum is trusted.

[ProjectedCatalogue.lean](../../formal/NPFormal/ProjectedCatalogue.lean) adds reusable bridges from
ordinary existential projected models to coded catalogue contracts, unused-bit
projection equivalence, and closure of a search branch by one explicit negative
world. [Bounds.lean](../../formal/NPFormal/TwoBitAddition/Bounds.lean) proves integer meaning, absence of zero- and
one-helper encodings, the arbitrary-h positive-uniform lower bound and the
matching native construction. It reuses ModularWords, witness reindexing,
ordinary SAT count maps and the existing factor-two padding library. Exact and
tagged ordinary witness equivalences include both inverse laws.

## Verification

From the workspace root, run:

```powershell
python -m np.research.word_addition.build_certificate
python np/research/word_addition/verify.py
```

The verifier checks that the parent canonical receipt and its source hashes are
current and include every proof declaration with only the standard three Lean axioms, then reruns actual typed Lean clauses and witness maps against the native constructor. Run the full canonical verifier first to rebuild and kernel-audit all dependencies.
Discovery and Python certificate replay are independent: replay enumerates
clauses and evaluates literals directly instead of trusting discovery masks.

All 64 boundary fibers, all 256 exact target assignments and all 512 padded
target assignments are checked against independent integer arithmetic. The
counts are 16 and 32; every invalid fiber remains zero. The verifier also checks
48 source inverse pairs and 48 target inverse pairs emitted by the actual typed
Lean maps, including every ordinary model. Eight certificate corruptions and
eight clause/inverse-output corruptions must fail. A hard 1.8 GB Windows Job
Object cap bounds the worker and its Lean children; the measured peak is in the
receipt. No remote server or Gurobi was needed for this finite case.

The initial standalone run audited 269 declarations in 55.02 seconds with a 1,373,151,232-byte peak. Those declarations are now part of the combined canonical audit; do not count them twice. The focused replay receipt reports its own measured costs and current parent hash.

## Research status and remaining work

This is a new checked theorem in this project. Literature-first mathematical or
formalization novelty is unestablished; no new arithmetic gadget is claimed.
The construction uses the established half-adder and two-XOR sum-only pattern.
RR020 in the [central research ledger](../../RESEARCH_RESULTS.md) records that qualification and the precise scope.

The shared bridges and this proof are integrated with the mixed-ILP backend promotion. Next examine M/L tradeoffs at
minimum N, strict-factor minimum N, width-four alternatives, larger widths and
other decoders. These results do not prove a globally optimal k=50 grid or
optimal unrestricted reductions. Whole-word optimality beyond this two-bit
retained-port variable count remains open.
