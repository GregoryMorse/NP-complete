# A human lower bound for the four-input projection gadget

This supplies a combinatorial proof beside the independently replayable certificates. The target is a CNF of width at most three on the four retained input bits and one declared bit z. For every nonzero input, require exactly one extension; for input 0000 require none. Clause count is primary, then literal count. Different witness encodings and shared-work compilers are outside this theorem.

## Elementary width obstruction

An OR of r independent bits cannot be represented by a CNF of width less than r without auxiliary bits. Some clause must be false at the all-zero assignment. It contains only positive literals and omits some input. Setting only that omitted input true still falsifies the clause, contradicting the required OR relation. In our four-input gadget, every non-tautological clause without z has a falsifying subcube with at least two inputs. At least one is nonzero, so the clause destroys both extensions of a satisfying input and cannot occur.

Canonicalize tautologies and repetitions away. Every remaining clause thus contains exactly one occurrence of z or not z, and at most two input literals. Set

```
A(x) = F(x,z=0), B(x) = F(x,z=1).
```

Both are 2-CNFs after deleting satisfied clauses and the auxiliary literal. The exact extension condition says that A and B partition all nonzero inputs and are both false at zero.

An auxiliary unit clause would make one of A,B identically false, forcing the other to represent OR4 as a 2-CNF, impossible. Thus every target clause has at least two literals.

## At least four clauses

Both auxiliary polarities must occur, since A(0)=B(0)=false. Suppose there were at most three clauses. One polarity group then has a single clause, so, exchanging A and B if necessary, A is a single input clause false at zero. It is an OR of one or two positive input literals.

If A=x1, restriction x1=0 forces B=OR(x2,x3,x4). A restriction of a 2-CNF is still a 2-CNF, contradicting the width obstruction.

If A=x1 OR x2, the partition condition forces

```
B = (not x1) AND (not x2) AND (x3 OR x4).
```

This B requires at least three clauses, even without a width restriction. Consider its three false inputs 1011, 0111 and 0000. No clause entailed by B can be false at two of them: a clause's falsifying set is a Boolean subcube, and the smallest subcube containing each pair contains a true input of B (0011 for the first pair, and 0010 for either pair involving 0000). Three clauses are therefore needed to exclude these three false inputs. Together with A's one clause, this gives at least four target clauses, a contradiction.

## At least ten occurrences at four clauses

Neither A nor B can consist only of unit input clauses. Such a conjunction, if contradictory, would force the other side to be OR4. Otherwise, because it rejects zero, it contains a positive unit xi and so is false whenever xi=0. On that restriction, the other 2-CNF would have to equal the OR of the remaining three inputs, again impossible.

Thus each polarity group contains a clause with two boundary literals, corresponding to a three-literal target clause. At least two of the four target clauses have width three, and every clause has width at least two. The occurrence lower bound is 3+3+2+2=10.

The existing construction attains both bounds:

```
(x1 OR x2 OR not z)
(not x1 OR z)
(not x2 OR z)
(z OR x3 OR x4).
```

Here z is uniquely x1 OR x2. Therefore the minimum is four clauses and, at that minimum, ten occurrences. The zero-auxiliary width obstruction gives minimum five declared variables for this retained-input projection model.

## Decision and division variants

For a decision-only gadget, one target clause cannot work: a boundary-only clause cannot represent OR4, while a clause containing z can always be satisfied by choosing z, even at input zero. Two clauses attain the minimum:

```
(x1 OR x2 OR not z) AND (z OR x3 OR x4).
```

Both polarities must occur. With two clauses their existential projection is the OR of their boundary parts. All four distinct inputs must occur there, so the total target occurrence count is at least four boundary occurrences plus two auxiliary occurrences, namely six. These clauses attain six. Inputs satisfying both boundary halves have two extensions; inputs satisfying just one half have one. This is decision-preserving but not uniform-factor.

For uniform factor two with one auxiliary, both z values must survive at every nonzero input. A clause containing z has at most two boundary literals, and some nonzero input falsifies that boundary part; choosing the z value that falsifies its auxiliary literal then kills a required extension. A clause without z has the same obstruction with at most three boundary literals. Every possible clause is therefore forbidden, but the empty conjunction admits input zero. No such uniform-two gadget exists in this model.

These arguments use finite Boolean semantics, the subcube property of a falsified clause and restriction closure of 2-CNF. They give explicit lemmas for Lean independently of the enumeration checker's implementation. They do not prove arbitrary SAT-to-3SAT reductions globally optimal. The independent-clause compiler theorem in [OPTIMALITY](../OPTIMALITY.md) follows by private-witness composition and summing these bounds.

## Uniform counts with arbitrarily many private variables

The following stronger theorem allows every finite helper count and every positive integer factor q. The interface retains the four independent input ports, uses clauses of width at most three, has no extensions at 0000, and has exactly q extensions at each of the other fifteen inputs. Its minimum number of clauses is four. The one-helper exact construction above attains this lower bound. The general-q argument in this section has a symbolic Lean proof by monotone fibers and two-core full capacity, detailed below; the generic finite machine certificate separately proves q=1 over all helper counts and q=2 at the recorded fixed helper count.

Normalize tautologies and repeated literals/clauses away. At input 0000 the restricted helper CNF is unsatisfiable. Take a minimal unsatisfiable core C of these restricted clauses. No original core clause contains a negative boundary literal: that would make it true at 0000. Every input port must occur positively in an original core clause. Otherwise the one-hot input at the omitted port would leave the core unsatisfiable. In a minimal unsatisfiable CNF every active helper occurs in both polarities; a pure helper could satisfy its clauses, and minimality makes the remaining proper subset satisfiable.

Suppose there are at most three target clauses, and let c be the number in C.

* If c=1, the original clause is boundary-only and cannot contain all four ports within width three.
* If c=2, its restricted clauses must be opposite units. The four required ports fill both original clauses, giving, up to names and signs,

  `(x1 OR x2 OR y) AND (x3 OR x4 OR NOT y)`.

  Write A=x1 OR x2 and B=x3 OR x4. Exactly one of A,B true leaves one helper value; both true leave two. With no additional clause the fibers are nonuniform. There is at most one additional clause D. Factor out all helpers unused by these three clauses; they multiply every fiber by the same power of two. Let r be the number of fresh helpers occurring in D. If r>=2, a unique-y input has at most 2^r extensions, whereas an ambiguous-y input has at least 2(2^r-1)>2^r. If r=1, unique-y fibers are one or two and ambiguous-y fibers are at least two, so uniformity would require two everywhere. The nonfresh part of D would have to be true on every unique-y state and false on both y values at every ambiguous input. It cannot contain either y literal, or any boundary literal: each such literal is true somewhere in those ambiguous states. The nonfresh part would therefore be empty, contradicting the required unique-y count of two. If r=0, the unique-y states force fiber one, which would give a pure one-helper encoding with at most three clauses. The earlier one-helper lower bound excludes it.
* If c=3, all clauses belong to the core. Four boundary occurrences leave at most five helper occurrences. Since each active helper has both signs, there are at most two helpers; a minimal unsatisfiable core of size three cannot use just one. On two helpers the three clause widths are either (1,1,2) or (1,2,2). In the first pattern deleting any clause gives one helper assignment. Four ports occupy at most five available boundary positions, so some port occurs in exactly one clause; its one-hot input deletes just that clause. In the second pattern the boundary capacities are (2,1,1), forcing four distinct ports, and a port on either binary helper clause again produces exactly one helper assignment. At input 1111 at least two original clauses become true, leaving at most one nonempty clause on two helpers and therefore at least two assignments. Unused helpers scale both counts equally. Thus neither pattern is uniform.

These cases exclude all formulas of at most three clauses for every q and every helper count. The independent tests classify every minimal core of sizes three and four on two helpers and every boundary placement used above. They also enumerate all 577 possible additional clauses for the two-clause core, allowing up to three fresh helpers. Further unused helpers only multiply fibers equally.

## Occurrence and variable bounds for all uniform factors

The minimum occurrence count is ten, even if additional helpers or a larger factor are allowed. Suppose instead a counterexample has at most nine occurrences, and choose one minimizing that count. Fixing a private unit and dropping its coordinate preserves fibers; the formal implementation instead keeps the declared coordinate, doubles each fiber with a reconstruction tag and strictly decreases occurrences. The all-positive-factor statement is stable under either convention. Boundary units cannot occur because each port takes both values on satisfying OR4 inputs. Thus every remaining clause has width at least two, giving at most four clauses. The preceding theorem forces exactly four.

Again take a minimal unsatisfiable core after setting inputs to zero. A size-one core cannot contain all four essential ports. A size-two core needs at least two helper occurrences and four boundary occurrences; the two outside clauses need at least four more, totaling ten. A size-three core uses at least two helpers, hence at least four helper occurrences, plus four boundary occurrences and at least two occurrences in the outside clause, again ten. A size-four core with at least three helpers needs at least six helper occurrences plus four boundary occurrences. With only two helpers a minimal size-four core cannot contain a unit: after fixing that unit, unsatisfiability on the remaining helper has a core of size at most two, contradicting minimality. All four helper clauses must therefore be binary, requiring eight helper occurrences before the four boundary occurrences. One helper cannot have a minimal size-four core. Every case contradicts nine occurrences.

No zero-helper encoding exists: every clause of width at most three that rejects 0000 also rejects a nonzero input. Thus the exact optimum is (variables,clauses,occurrences)=(5,4,10). For a strict division factor q>1, one helper has capacity two, so only q=2 could work there; the earlier factor-two obstruction excludes it. At least two helpers are needed, and padding the exact construction by one unused bit attains (6,4,10), q=2. This strict-division point is dominated by the exact point and is retained as evidence rather than recommended as a smaller encoding.

For completeness the decision point (5,2,6) is also optimal over all helper counts. One width-three clause cannot project to OR4. For a least-occurrence decision gadget, eliminate any pure private variable by fixing its favorable value; this preserves existential projection. Each remaining private variable then occurs in both polarities. At least one is necessary by the zero-helper obstruction, and each of the four essential ports must occur, giving at least six occurrences. The split construction attains all three bounds. This decision gadget has input-dependent fibers; division by a constant does not recover source counts.

These are projection-interface lower bounds. The steps above provide explicit finite lemmas and minimal-core cases for a future Lean proof, not a proof about unrestricted polynomial reductions.

## Current Lean boundary

[WidthObstruction](../formal/NPFormal/WidthObstruction.lean) proves the essential-port width argument for every input and helper count, plus positive and strict-division helper lower bounds. [OR4Bounds](../formal/NPFormal/OR4Bounds.lean) instantiates the one-helper exact and two-helper strict lower bounds, verifies the matching exact/uniform-two constructions on every boundary assignment, and proves their exact four-clause/ten-occurrence parameters.

[OR4CoreBounds](../formal/NPFormal/OR4CoreBounds.lean) now closes the full all-helper decision minimum (5,2,6). The reusable core proof counts the n essential positive ports and both signs of every active helper; a narrow core must use at least one helper. It also reduces every at-most-three-clause uniform zero-core to two active helpers and connects that result to a verified finite minimizer. The monotone equal-fiber obstruction and two-core full-capacity theorem now close the complete all-helper four-clause minimum for every positive uniform factor. The ten-occurrence argument is fully kernel checked in OR4Occurrence using PrivateUnit per-fiber reconstruction, CoreCapacity two-world bounds and LayoutCosts.sublist_slack. Complete exact/strict size minima and both ordinary witness maps in OR4Witnesses are closed. PrivateLayout and OR4Compiler now transport them through concrete independent raw-template layouts, including the actual forward compiler and one global division bit; shared/isolated/recursive layouts remain separate. [Local proof](../research/retained_or4_cores.md), [compiler proof and scope](../research/or4_compiler_layout.md).
