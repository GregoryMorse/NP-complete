# Unary-time-bounded nondeterministic acceptance

Added 2026-10-31. Stable record: `standard:unary-bounded-ntm-acceptance`. This is an established NP-complete problem added to fill a census gap. It is unranked and has no admitted solver, reduction, counting-hardness theorem or Lean implementation. The maintained inventory has one record for this problem; the self-padded encoding below is a linked variant, not a second claimed discovery.

## Standard decision problem

Input: an explicit finite nondeterministic Turing machine M, a binary word x and a unary nonnegative time budget `1^T`. Ask whether some computation of M accepts x in at most T transitions. The machine description explicitly lists states, alphabet symbols, transition alternatives, initial/accept/reject states and tape/head conventions. Its input alphabet is binary and its tape alphabet has a distinct blank symbol. A two-symbol-only implementation must instead specify an injective self-delimiting input representation. Malformed encodings reject.

Acceptance in the initial configuration counts as time zero. Otherwise every executed transition, including one entering ACCEPT, uses one step. Rejecting/stuck branches do not accept. Reaching ACCEPT ends the accepting history; later padding is not another computation. The empty input, T=0, deterministic machines, missing transitions and branches accepting exactly at T are legitimate boundary cases.

Parameters:

| Symbol | Meaning and encoding |
|---|---|
| d | Bit length of the explicit machine description |
| q | Number of states, including declared terminal states |
| g | Tape-alphabet size, with a distinct blank symbol |
| tau | Number of indexed transition alternatives |
| b | Maximum number of alternatives available in a configuration |
| n | Bit length of x; its length/end convention is explicit |
| T | Native machine-step budget, supplied in unary |

A branch certificate contains at most T transition-choice indices; `T*ceil(log2(max(2,b)))` choice bits plus framing suffice. A canonical path representation ends at the first accepting configuration and permits no trailing choices. This defines the intended prospective count, rather than silently counting arbitrary padded certificate strings. No parsimonious/counting-hardness result is admitted here.

## Classification and primary sources

The decision problem is NP-complete under polynomial-time many-one reductions. Membership follows by guessing at most T choices and checking the explicit transition simulation. Since T is unary and description lookup/tape representation costs are polynomial in d+n+T, this is a polynomial verifier.

For hardness, fix any language A in NP with a nondeterministic machine N_A and polynomial time bound p. The map `x -> <N_A,x,1^p(|x|)>` is polynomial-time and preserves acceptance in both directions. This is the standard universal bounded-acceptance construction; neither a new hardness theorem nor a new kind of NP problem is claimed.

Primary reference: Salil Vadhan, Harvard CS221, [Lecture 8, section 3, p. 1](https://people.seas.harvard.edu/~salil/cs221/spring10/lec8.pdf), 19 February 2010, lists the equivalent NP-complete bounded-input-search formulation `{<M,1^t>: some input is accepted within t steps}` and distinguishes unary from binary time bounds. [Lecture 3, section 2](https://people.seas.harvard.edu/~salil/cs221/spring10/lec3.pdf), 1 February 2010, states the polynomial-verifier characterization of NP. The displayed NDTM formulation and written argument above specify our precise variant; they are not quoted as a verbatim theorem from Lecture 8. Sources inspected 2026-10-31.

Encoding distinctions matter: deterministic M with a fixed input and unary budget gives a P problem; replacing the unary time budget by binary in the general nondeterministic acceptance formulation gives an exponential-time completeness problem. Unrestricted acceptance and general quasihalting are outside the NP inventory. The unary nondeterministic version above is the admitted classification.

## Related self-padded verifier encoding

The user's 2026-10-31 beeping-machine brief proposes

```
L = {s : some binary c with |c| <= |s| makes prog(s) accept c within |s| steps}.
```

Here prog is a total decoding into deterministic verifier programs, with polynomial-cost bounded simulation. Program-code padding must preserve the decoded behavior while increasing the source length by only a polynomial in the original reduction input. Input words must use a specified end/length convention, especially for binary-tape machines with zero as blank. Garbled program descriptions need a total specified behavior, such as rejection.

NP membership follows once this decoding/simulation interface is fixed. To complete the hardness argument, hardwire an input x into a verifier for an arbitrary NP language, reject certificates exceeding its original polynomial witness bound, and pad its code until |s| covers every legitimate verification run and witness. These obligations are still pending for the brief's exact decoder. Do not assume an implemented reduction, matching witness counts, a smallest state count or novelty from this proposed encoding.

The brief is referenced by basename and SHA-256 in [curated_inventory.json](curated_inventory.json); this page contains the complete relevant mathematical definition and does not depend on a private Downloads file. No source copy was made. A future BBB machine for the fixed P=NP statement belongs in the research ledger; it is not another NP problem record.
