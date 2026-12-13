# Signed NAE terminals with arbitrary private helpers

A ternary OR clause with a retained reference needs **two NAE triples
for decision and four for any positive uniform count**. Both minima
use one private bit. The four-row lower bound holds even if the
private literals can read arbitrary Boolean functions of the same
hidden state. The proof checks a fixed set of linear identities at
the boundary. Its size is independent of the number of hidden states.

## A single clause

Let $r$ be the reference. The three input literals $a,b,c$ are read
relative to $r$, so the required predicate accepts all four-bit
words except 0000 and 1111. Each tuple below denotes one NAE test.

| Contract | Rows | Extensions at a fixed phase on valid inputs |
|---|---|---|
| Decision | $(a,b,¬z)$ and $(z,c,r)$ | 1 or 2 |
| Uniform | The two decision rows plus $(¬a,z,r)$ and $(¬b,z,r)$ | Exactly 1 |

When $r=0$ the two additional rows make $z=a∨b$. Complementing the
full word exchanges the two phases. For the clause $x∨y∨z$ the
source count is 7. The raw decision tape has 18 words. Its fibers
have sizes 2 and 4, so a uniform divisor cannot recover the count.
The pinned four-row tape has 7 words. The same four rows with a free
reference have 14, with a reversible tag given by the reference.

[Liśkiewicz, Ogihara and Toda, Lemma 3](https://www.sciencedirect.com/science/article/pii/S030439750300080X/pdf#page=7)
give the four constraints through complementary clause pairs. They
are the prior construction. The result investigated here is the
lower bound and its short proof. See also the [earlier one-helper
and finite-support checks](../../../SAT_NAE.md) and the general
[gadget signature viewpoint](https://drops.dagstuhl.de/storage/00lipics/lipics-vol168-icalp2020/LIPIcs.ICALP.2020.22/LIPIcs.ICALP.2020.22.pdf#page=11).

## Why three rows fail

Fix one private state. A row is then a Boolean function of the four
ports. Encode the response as a 16-bit integer, where bit $x$ records
acceptance of boundary word $x$. Bits 0 to 2 of $x$ are the arguments,
and bit 3 is the phase. The response of the whole gadget is the
bitwise intersection of its rows.

1. Each literal is a signed port or a private signal. For each of the
   $9^3$ ordered slot choices, [FiberClasses](FiberClasses.lean) checks
   that a row able to cover all fourteen positive words as private
   values vary fits one of sixteen families. Four families allow any
   test on one port. Twelve describe one of two relative signs for
   each of six port pairs. Constant responses and repeated slots are
   included. A port-only row that cannot cover a positive word is
   already impossible.
2. There are $\binom{18}{3}=816$ unordered triples of families.
   Intersect each combination of allowed responses and discard any
   intersection accepting 0000 or 1111. A correct projection cannot
   use that private state. The [kernel-checked table](FiberMasks.lean)
   verifies that each layout admits indices $i,j,k$ in 1 through 14
   for which every remaining response $M$ satisfies
   $M(i)+M(j)=M(k)$. Permuting the rows leaves the intersection
   unchanged. The table contains 36 candidate equations. Lean checks
   their indices and every application.
3. [FiberMinimum](FiberMinimum.lean) sums the chosen identity over an
   arbitrary list of private states. A projection must cover each
   positive input, yet the three corresponding counts must satisfy
   $N_i+N_j=N_k$. Any common positive value would give $2q=q$.
   Two rows could be padded to three by duplicating one. A single
   row cannot project the required relation. A separate argument
   rules out a single private state for any row count.
4. [FiberPhase](FiberPhase.lean) shows that inverting all private bits
   permutes the witnesses when every hidden signal inverts too.
   Ordinary positive and negated helper literals have this property.
   Thus uniform counts on the seven pinned positive inputs suffice,
   and any uniform raw multiplicity over complementary pairs is even.
   The four-row implementation attains the least such factor, two.

A second [Python search](../../../tests/test_nae_fibers.py) constructs
the families from truth tables and searches for identities independently.
Of the 816 layouts, 746 miss a positive input. The other 70 admit
an additive identity. These family counts include overapproximations
of the realizable responses. They do not enumerate syntactic gadgets.

## Formula costs and scope

Retain the $n$ source variables, clause order and a single reference
across the entire formula. Require an independent block for each
indexed clause, tested on independent formal ports before literal
substitution. This convention covers repeated or complementary
arguments in the emitted formula. It permits no savings from reasoning
about coincident arguments or sharing private bits between clauses.
On widths $k>3$, keep the first $k-3$ prescribed prefix steps in each
contract. Only the remaining terminal is optimized here. No such
prefix restriction is needed on 3SAT clauses.

For $m$ clauses let $G=\sum_C\max(0,|C|-2)$. With no empty clause the
simultaneous minima follow by adding the terminal bounds.

| Mode | Endpoint | Labels | Triples | Occurrences |
|---|---|---:|---:|---:|
| Decision | `nae-3sat` | $n+1+G$ | $m+G$ | $3(m+G)$ |
| Exact | `normalized-nae-3sat` | $n+1+G$ | $m+3G$ | $3(m+3G)$ |
| Strict division | `nae-3sat` | $n+1+G$ | $m+3G$ | $3(m+3G)$ |

A unit uses $(a,r,r)$ and a binary clause uses $(a,b,r)$. A nonempty
clause of width $k$ consumes $\max(0,k-2)$ fresh bits. An empty
conjunction keeps all input bits and the phase. An empty clause gives
one label with a single repeated triple, a minimum impossible output.
The variable identifier width is $\max(1,\operatorname{bitlength}(n'))$
for $n'$ emitted labels. Construction time and storage are linear in
the number of input slots and clauses for the direct Python compiler,
measured in machine words. Lean verifies the dimensions and counting
laws separately from runtime.

[Local prices](FiberBanks.lean) and [formula costs](FiberCosts.lean)
give the lower bounds and attained dimensions. [Split](FiberSplit.lean)
and [decision](FiberDecision.lean) verify deletion of the two extra rows
per gate, soundness of every accepted word and composition with a fixed
bijective prefix. The exact and tagged paths reuse the
[existing inverses](../NaeWitnesses.lean). The raw endpoint receives
decision and strict-division credit only. All 48 eligible k=50 routes
keep their existing prefixes and use an opt-in replacement for B03.

```python
from np.model import CNF
from np.reductions import recover_count
from np.research.nae_reverse.fibers.routes import build

p = CNF(3, ((1, 2, 3),))
r = build(p, contract="strict_division")
assert recover_count(r, 14) == 7
assert build(p, contract="exact").target.normalized
```

Run `python -m np.research.nae_reverse.fibers.verify` from the repository
root. The [receipt](../../../results/nae-fibers-lean.json) audits 68
declarations, compares 816 emitted tapes and 4,532 round trips on 272
CNFs, and checks 288 route inventories across both polarities. These
are finite implementation checks. The universal bounds are Lean
theorems. Publication priority of the identity proof remains open.
