# Count-aware gadget reversal

[Implementation](preprocessing/or_unfold.py), [tests](tests/test_gadget_unfold.py), [generic Lean reconstruction](formal/NPFormal/CountedProjection.lean). This is experimental preprocessing and a reversible instance transformation. It does not establish a new competitive solver technique or general unbounded gadget-discovery algorithm.

## Recognition and its scope

Given proposed private variables, include **every** source clause mentioning any of them. All other variables in that block are boundary ports. Enumerate the bounded boundary/private truth table and retain every private completion for each boundary. The rest of the formula is untouched. This occurrence guard prevents a recognized local pattern from silently ignoring constraints elsewhere.

`inspect_gadget` handles any Boolean relation in that interface. A projected OR, including irrelevant boundary ports, becomes one wider clause; constants become an empty conjunction or an empty clause. Other relations get a canonical CNF of forbidden boundary assignments. This CNF need not be minimal. Parity relations receive an XOR label. `inspect_or_gadget` filters to the one-clause/constant cases. Recognition does not rely on which forward constructor, optimality certificate or literal spelling produced the block.

`find_gadgets` and `find_or_gadgets` enumerate candidate private subsets within explicit budgets. Defaults are four private bits, eight boundary bits, twelve total interface bits, 64 source-block clauses, 256 projected clauses and 1,000 candidate subsets. The hard interface maximum is sixteen bits. Completion flags refer to the specified candidate/interface budgets; they do not mean every gadget in an arbitrary formula has been found. Search depth defaults to one private variable.

## Three reconstruction cases

| Fibers over accepted boundary assignments | Meaning | Recover original raw count |
|---|---|---|
| Every fiber has size one | Witness bijection | Compressed count |
| Every fiber has the same q>1 | Uniform extension tags | q times compressed count |
| Fiber sizes vary | Weighted dependent tags | Sum the fiber weight over compressed models |

Reversal changes the orientation: deleting q equivalent extensions requires **multiplication** to recover the original raw count. It must not be mislabeled as the existing forward `constant_factor` reduction whose destination has q times as many models. Only the bijective compression exposes `as_reduction()` under the existing interface.

The exact OR4 prefix gadget has 15 models and unfolds to 15. Adding one unused private bit gives 30 original models and 15 compressed models, with q=2. The decision-only splitter has 24 models and unfolds to 15, with nonuniform sizes one/two. A separate counterexample has fibers one/three: its total ratio is the integer two, but uniform recovery is still invalid. Every raw model decomposes into a compressed model and its own completion tag, and the inverse reconstructs the original assignment.

[CountedProjection](formal/NPFormal/CountedProjection.lean) proves this dependent-tag equivalence, uniform-factor specialization, exact specialization, decision preservation with positive fibers, dependent enumeration and weighted count summation. Complete finite enumerations have checked rank/unrank. The finite truth-table construction supplies the local witness equivalences. These are generic semantic theorems; the Python clause parser, variable-ID layout, recognizer and search loop are tested rather than fully refined in Lean.

## Solver use

`unfold_exact_or_gadgets` repeatedly applies only bijective OR compressions and carries a reconstruction stack. `project` and `extend` work in both directions. A maximum new-clause width can stop a 3-SAT-to-k-SAT unfolding at the requested bound: an OR5 prefix instance compresses partly at width four and fully at width five. The default solver is unchanged; callers can solve the reduced CNF and reconstruct afterward.

Protect variables that must remain available for future assumptions. `public_variables` records surviving original names and `translate_assumptions` relabels them. Assumptions on eliminated variables are rejected: protect them or preprocess with those assumptions already imposed. Different schedules and wide-clause propagation can affect runtime; no benchmark speedup is claimed.

Exact size formulas are N'=n-h, M'=m-r+s, L'=L-L_block+L_projection, where h is the removed private count, r the complete block row count and s the projected row count. Source-derived actual width, ID bits and declared free variables are checked against the emitted CNF.

## Tests and prior art

The case library exhausts all 256 Boolean relations on two public bits and one private bit. It checks complete raw/compressed model sets, every tag and both inverse laws. Further cases cover full prefix reversal through OR8, redundant nonoptimal encodings, private aliases, signed renaming, clause reordering, extra occurrences, protected assumptions, free variables, empty/false blocks, budget cutoffs, weighted fibers, XOR projection, and the published gate-environment counterexample.

Reversing gates is established preprocessing work. Lagniez, Lonca and Marquis's [B+E project](https://www.cril.univ-artois.fr/KC/bpe2.html) uses definability to preserve model counts while eliminating gate outputs. Fleury and Biere's [Mining definitions in Kissat with Kittens](https://link.springer.com/article/10.1007/s10703-023-00421-2), Sections 4-9, studies semantic extraction and demonstrates that omitted resolvents can make elimination unsound. Our bounded implementation independently checks full environments and all multiplicities; no external code was copied. The candidate contribution is its integration with the reduction/count/proof interfaces, subject to further prior-art review.
