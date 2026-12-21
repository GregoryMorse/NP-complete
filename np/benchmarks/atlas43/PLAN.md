# Atlas multi-year workload audit

Use the published 3.5.1 frontend and change the default committed-proof
deadline to 5,000 ms total, still clipped by the solve deadline. The
100 ms base screen and other recognition windows stay fixed. Separately
replay the retired 110,000-vertex Tseitin case with frontend defaults.
Keep study 42's scores unchanged.

## Before fetching the formulas

* Freeze the [selector](select_cases.py), [120 entry manifest](selection.json)
  and [runner](run.py). Read the seven pinned GBD main tables from
  2020 through 2026 in order. Include all statuses. Exclude the listed
  cryptographic and ambiguous labels and filename matches, retaining
  2,439 of 2,800 entries before deduplication. Use the fixed hash order
  on year and GBD ID, skipping repeated GBD IDs and isohashes as we go.
  A formula in several years has several chances to enter the draw.
  No family or SAT/UNSAT quotas, outcome filtering or replacements.
* This is a retrospective workload sample. The 120 entries include 30
  matches to prior public locks by identifier or isohash. Some other
  entries may also have been seen. There are 74 labels, 55 marked UNSAT,
  50 marked SAT and 15 with unknown status. The draw and scope were
  reviewed at the metadata stage. This is neither a fresh holdout nor a
  representative estimate for excluded classes.
* Use two idle Linux machines. Verify equal freezes and the pinned
  binary hashes before fetching. Retain the SHA-256 lock for both
  compressed and uncompressed files. One shard of 60 entries per host,
  30 physical cores each, one matched three-arm block per core at a
  time. Use deterministic arm order by digest of GBD ID and arm name.
  Each arm gets its own 4 GB decimal memory cgroup without swap,
  at low priority. Combined job limits stay below half of each host.

## Primary outcomes

Each arm runs Atlas plus one uninterrupted backend, CaDiCaL 3.1.0,
Kissat 4.0.4 or AE-Kissat-MAB, seed zero. Allow 60 s wall time including
the frontend. Require an original-CNF model check or independent proof
check with a separate 180 s proof budget, binary backend proofs and
cache advice. Only verified answers score. Report summed PAR-2 with
120 s per miss and actual solver time for successes. Checking time is
separate. Any incompatible answer or invalid proof requires investigation.

Report each family by the number of cases all three arms miss. Report
also total misses by arm, verified union, solves unique to each arm,
status, memory and proof-checking failures. Use the union only as an
oracle upper bound for selection among the recorded outcomes.
No routing policy is being trained or credited. A further diagnostic
may replay a subset after all scores are locked and must stay separate.
