# Independent review request for Atlas SAT 0.1

This is a handoff for a reviewer using Gemini in Antigravity or another tool.
Start with a clean copy of this revision. Use the public sources and the
tracked reports only. Keep the original result files immutable during review.

## Suggested prompt

Review this C++ SAT solver and its Python experiments as a skeptical solver
author. Reproduce the baseline independently, then identify the three highest
value research experiments for general SAT. For each, provide a falsifiable
prediction, nearest published prior art with links, a minimal test, a
counterexample to a naive implementation, a certificate strategy, a bounded
resource estimate and a stopping rule. Distinguish algorithmic improvements
from effects of parsing, observing variables, lucky seeds or a selected family.

First read [the design and measurements](README.md) and [input manifest](public.json).
Check the [source build](build.py), [benchmark runner](bench.py),
[model proposals](affine.cpp), [domain recovery](domains.cpp), [main](main.cpp)
and [regressions](../tests/test_native_sat.py). Try to invalidate conclusions
before tuning anything. Record the commit, toolchain, hardware and peak memory.
Run one solver at a time with the same core, proof obligations and time limit.
Validate all answers on the original input. Never count UNKNOWN, unchecked
answers or the experimental XOR certificate as competition solves.

## Questions worth answering first

1. **Can the graph result become a practical standard proof?** Audit the
   [separate Python prototype](../preprocessing/parity_graph.py). The benchmark
   timed out on a 100,000-equation graph. A post-hoc XOR sum closes it.
   Design a streaming translator from implied small XORs to a checkable
   DRAT or LRAT derivation. Compare [Gauss–Jordan proof generation](https://www.cs.cmu.edu/~bryant/pubdir/pos22.pdf)
   and [extended resolution via BDDs](https://arxiv.org/abs/2105.00885).
   Start with signed, disconnected, perturbed and satisfiable controls.
   Measure proof bytes, production time and independent replay separately.
   Stay under the 1.8 GB experiment limit.
2. **Does information-set sampling transfer?** Reproduce the PAR32 and
   [seed results](../results/atlas-sat-robustness.json). The development and
   holdout instances share a generator. Freeze a different generator
   and counter encoding, vary noise and rank, and include contradictory
   formulas and unrelated controls. Compare random independent bases,
   all observations versus leaves and a simple CDCL phase hint. Test whether
   recovered coordinates recur across small components in larger inputs.
   A failed proposal must leave the entire solution space intact.
3. **Is branching worth its overhead?** Flat75 saved conflicts and lost
   elapsed time. Isolate the observer effect with an observer-only callback.
   Compare it with no observers, pure CDCL, the current guide and a cached
   incremental score. Audit trail restoration on restarts, variable elimination
   and backtracking. Test a new coloring family and a non-coloring assignment
   family before drawing conclusions. Look for concise proof-producing
   deductions from tight Hall sets that still have a matching.

## Deliverables and controls

- List correctness findings first, with file and line numbers and a minimal CNF.
  In particular, try overlapping rows, missing binary edges, repeated literals,
  spurious parity supports, mixed-sign permutations and misleading counters.
- Predeclare a blind panel before modifying code. Keep variants of each base
  instance together. Start with balanced public SAT and UNSAT families outside
  the [2025 pilot](../results/atlas-sat-main2025.json). Repeat with multiple
  seeds and randomize solver order. Compare the 3.1.0 CLI, the same core in
  plain mode and one published competition entrant under matched conditions.
- Report paired wins, losses, shared timeouts, checked solve counts and PAR-2
  by family. Include the expensive failures. Do not divide a timeout by a
  successful runtime and call the result an observed speedup.
- Return the three ranked experiments and a concrete recommendation for
  what to build next. Separate established techniques from possible novelty.
  The [Frobenius announcement](https://x.com/LH/status/2127892868643901668)
  is motivation only. Without a common runnable artifact and identical inputs,
  this is a comparison with accessible baselines.
