# Secondary checks for the workload audit

These checks are separate from the primary scores. They were specified
after the input sizes were available and while the primary trials ran.
No primary per-arm outcomes had been retrieved.

1. Once both primary archives are complete, repeat every solver or
   checker memory kill once on its original machine, core and backend at
   12 GB without swap. Use the same binaries, seed, solve and proof limits.
   At most nine trials can be active per machine. Cases that become
   timeouts or checker failures still receive no credit. This is a
   diagnostic on a selected subset, not a 12 GB panel score.
2. As a sensitivity check, count decisions obtained by looking up the
   corresponding scored arm for a fixed routing rule. Use Atlas plus
   Kissat on inputs with at least 5 million variables or at least
   30 million clauses, otherwise Atlas plus CaDiCaL. Count this as
   a projection only. No router is included in the release.
