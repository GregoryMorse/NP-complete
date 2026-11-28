# Isolated OR-k: induction, bounds and encoding interfaces

Research date: 2026-10-29. [Code](research/or_family.py), [case/frontier data](research/or_family_cases.json), [tests](tests/test_or_family.py), [novelty ledger](RESEARCH_RESULTS.md). These are isolated-clause witness recodings. Variables shared with other clauses retain the ordinary prefix interface unless a separate proof permits their recoding. The textbook construction and the isolated codec solve different interface contracts; the isolated result does not establish a smaller replacement for an arbitrary shared clause.

## What is proved for every k

[ORFamily.lean](formal/NPFormal/ORFamily.lean) proves that OR-k has 2^k-1 models and gives executable rank/unrank between its full satisfying bit vectors and Fin(2^k-1). This includes k=0, whose model set is empty.

[ORFamilyBounds.lean](formal/NPFormal/ORFamilyBounds.lean) proves, for every k>=4 and every width-at-most-three target CNF of any size:

- Exact preservation of 2^k-1 models requires N>=k+1.
- A target with (2^k-1)q models for any integer q>1 requires N>=k+2.
- Every positive integer factor requires at least k+1 variables.
- [SupportCompression.lean](formal/NPFormal/SupportCompression.lean) proves at least k+1 used variables, L>=k+1 literal occurrences and 3M>=k+1 clause slots for every positive integer factor.

These bounds allow arbitrary witness recoding, signs, repeated/tautological clauses, empty clauses and declared unused bits. They are stronger in scope than port-preserving gadget bounds. The proof uses the general CNF density gap; it does not assume a target helper or clause budget. It does not prove that the bounds can be attained for every k.

## A proved arithmetic inductive step

The [all-arity recurrence](OR_RECURRENCE.md) now supplies the missing odd step and a canonical signed 2-CNF forest with N=k+floor(log2(k))+popcount(k)-2. The practical portfolio also keeps smaller bases and both plus-formula scenarios.

For every a>=0,

```
2^(2a)-1 = (2^a-1)(2^a+1).
```

A source rank u-1 splits by divmod with radix 2^a+1. The first digit represents an OR-a model, and the second a model of a plus-count formula. The inverse recombines the digits. `ORFamily.evenIndex` kernel-checks this witness equivalence for every a, including the empty a=0 case. There is no exponential model list in this construction.

For 2^a+1 models we retain two constructions:

| Construction | Preconditions | N | M | L | Width |
|---|---|---|---|---|---|
| Star: `(c OR x_i)` for i=1,...,a | a>=0 | a+1 | a | 2a | 2 when nonempty |
| Two edges `(x1 OR x2),(x3 OR x4)`, plus `(x1 OR x3 OR x_i)` for i=5,...,a+1 | a>=3 | a+1 | a-1 | 3a-5 | 2 at a=3, otherwise 3 |

In the star, c=true leaves a free bits; c=false forces all of them. In the second construction the first four bits have nine models. Eight base patterns leave the trailing a-3 bits free; the remaining pattern forces them all true. Thus its count is 8*2^(a-3)+1=2^a+1. Both have explicit polynomial-time rank/unrank. Small domains are completely enumerated; large rank boundaries through source arity 1024 are tested. Their formula semantics/layout proofs are mathematical arguments plus implementation tests; the abstract mixed-radix step is Lean checked.

The two forms have real tradeoffs. At a=6 the star has (7,6,12), while the two-edge form has (7,5,13). A binary-only target is also a distinct scenario. The isolated portfolio retains nondominated vectors in N,M,L and actual width. The shared-port prefix remains independently available through `prefix_codec`.

Even-step output costs add: N_(2a)=N_a+a+1, M_(2a)=M_a+M_plus(a), L_(2a)=L_a+L_plus(a). Odd arities now use the certified 2m+1 step in the [all-arity recurrence](OR_RECURRENCE.md); the full-iff prefix remains independently available. OR4/OR5/OR6 supply smaller checked bases. The rank arithmetic and row construction are polynomial in input/witness bit lengths; numeric counts of size 2^k use only k+1 bits.

For the repeated-doubling scheme at k=2^t, its variable recurrence is V_0=0, V_(t+1)=V_t+2^t+1. `doubling_variables_closed` proves V_t=2^t+t-1. This is a construction cost, not a claim of global optimality. For example, the current OR8 portfolio uses ten variables while the proved lower bound is nine; that gap remains open. An exploratory canonical search found no nine-variable four-clause candidate among the 3,063 tested unit-free signed representatives in its stated width patterns. It is not used as a general impossibility certificate or a proof that nine variables are impossible.

## OR6 shows nonmonotone optimal costs

```
(x1 OR x2 OR x3) AND (x4 OR x5) AND (x6 OR x7)
```

has 7*3*3=63 models, so a mixed-radix codec maps OR6 to (N,M,L)=(7,3,7). A declared unused bit gives the strict factor-two target (8,3,7), which is a dominated proof comparator. The exact prefix baseline is (9,10,24).

The complete simultaneous minimum is now Lean checked. The density theorem supplies N>=7 (or N>=8 for strict division). The generic support theorem gives at least seven used variables and L>=7. A width-three formula has at most 3M used variables, hence 3M>=7 and M>=3. Both constructions attain every coordinate simultaneously.

[SupportCompression.lean](formal/NPFormal/SupportCompression.lean) gives an executable assignment bijection between used/free coordinate vectors, preserves CNF evaluation and sizes, and proves `count(original)=count(compressed)*2^free`. Because 2^k-1 is odd, divisibility survives removal of every unused bit. The arbitrary-CNF variable theorem then applies to the compressed formula. This bridge permits signs, repeated variables/rows, tautologies and any number of unused variables. The older exhaustive two-clause 63-count spectrum remains an independent arithmetic check; it is unnecessary for the new general proof.

[IsolatedOR6.lean](formal/NPFormal/IsolatedOR6.lean) proves `size_optimum` and `strict_size_optimum`, in addition to the concrete code/vector bijection, CNF counts 63/126 and exact parameters. These theorems cover arbitrary width-three target CNFs with counts 63q for all positive integers q; the strict case quantifies q>1. Decision-only compression may drop this known-satisfiable isolated block entirely. Optimal M and L do not simply increase with k: OR5 uses four clauses/nine occurrences, while OR6 uses three/seven. This comparison concerns isolated witness recoding, not shared-variable projection gadgets.

## Whole-formula use

`recode_isolated_clauses` accepts every isolated distinct-variable row of width at least four, choosing from the current codec portfolio under explicit clause/literal/width objectives. Every variable in a selected row must occur exactly once in the entire source, including tautologies. Residual clauses use the original prefix compiler. All declared free choices and signs are reconstructed.

For selected rows i of width w_i and local costs (N_i,M_i,L_i), and residual excess s:

```
N = n + sum(N_i-w_i) + s
M = m + sum(M_i-1) + 3s
L' = L + sum(L_i-w_i) + 6s.
```

Width is the maximum selected codec width and residual prefix width. ID-bit, declared-width and witness-bit parameters are checked separately. The OR4-only compatibility entry point retains its old behavior. Whole-formula layout/refinement and unrestricted best-known optimality at every arity remain open; this is an experimental alternative, not a newly admitted primitive.

## Widening SAT and reversing gadgets

Here k-SAT means width **at most** k. For k>=3, a 3-CNF is already a k-CNF. Exactly-k conventions requiring distinct literals are different problems.

[Count-aware gadget unfolding](GADGET_UNFOLDING.md) is the nontrivial reverse direction: a 3-CNF encoding can be compressed into fewer, wider clauses while preserving or explicitly accounting for its models. It is both an instance transformation and solver preprocessing. Its recognizer checks local semantics rather than requiring an optimal or catalogued forward gadget.
