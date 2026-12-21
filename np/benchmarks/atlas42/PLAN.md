# Atlas 3.5 paired transfer protocol

This is a test of the structural frontends alone on original public CNFs.
The main question is whether the new routing rules add verified decisions
without losing earlier decisions. Study 41 separately measures the mechanism
on retired graphs. The new competition pool has no remaining independent-set
instances under these exclusions. Independent-set reconfiguration is a
different problem. This sample measures broader transfer and overhead.

## Population and freeze

* Compare Atlas 3.4 at `9b7cdefd0f4bec2b92cb05468ae0d7407a1b007a` and
  Atlas 3.5 at `eb4883f94a5b8e50eb32ed86a802acf807e40b3a`. The [runner](../atlas41/run.py)
  pins the two executables, study 39 controller and lrat-check by SHA-256.
* Publish the [selection](selection.json), [exclusion list](retired.json),
  and both runners before retrieving the 32 competition formulas. Use the
  seven SHA-256 pinned GBD main tables from study 35, in year order.
  Run `python -B -m np.benchmarks.atlas42.select_cases` with those seven
  paths in a clean output directory to reproduce the manifests.
* The [selector](select_cases.py) excludes main 2025 and 2026 and all
  earlier recorded public locks through study 38 using GBD IDs and
  isohashes, deduplicates on isohash, and takes the first two eligible
  known-status entries for each of 16 combinatorial labels under the
  fixed digest order. There are 20 UNSAT and 12 SAT cases from main
  2020 through 2024. Labels can recur across studies. No replacements.
  Lock raw and compressed digests before scoring. Reject repeated raw
  digests against the listed locks or within this draw.
* Neither size nor status determines a deadline. Use one process at a
  time, one pinned idle core, low priority, a 3,500,000 KiB virtual memory
  limit per process and the existing 100 ms base screen. Keep the existing
  proof, transport, binary and support completion windows at 1,000,
  3,000, 600 and 6,000 ms from launch, with an 8 s outer limit.
  Use the unchanged controller and no CDCL fallback or symmetry rewriting.
* Run `python -B -m np.benchmarks.atlas42.run` once. The seed 350193
  shuffles inputs and arm order within each pair. Require original-CNF
  model verification or independent lrat-check verification, and
  agreement with locked status. Treat misses and timeouts as unsolved.
  Report paired outcomes, routes, completion grants and miss timings.
  This is a targeted transfer check, with no estimate of competition rank.
