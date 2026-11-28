# Initial proof prototypes and counterexample

This folder preserves the initial pre-admission Lean sources and their 41-declaration receipt. That receipt is historical; its production dependency snapshot has been superseded. It is not evidence of current k=50 closure.

Current reviewed versions live in [CheckedPolarity](../../formal/NPFormal/CheckedPolarity.lean), [CliquePartitionCertificate](../../formal/NPFormal/CliquePartitionCertificate.lean) and [ILPCountBounds](../../formal/NPFormal/ILPCountBounds.lean). The actual selector and cardinality frontend bridges are in [SubsetChecked](../../formal/NPFormal/SubsetChecked.lean) and [SubsetOR](../../formal/NPFormal/SubsetOR.lean). Current audit evidence belongs to [formal/verification.json](../../formal/verification.json).

The [positive greedy counterexample](positive_greedy_counterexample.json) remains a reproducible source record: 13 vertices, both greedy hints of size six, an independent witness and seven clique classes certifying alpha=7, 28 ordinary models and payload 616 versus 594. The source instances now also appear in all three equivalent domains in the production [portable library](../../fixtures/ilp_polarity.json).

[Checked-mask scope](../../CHECKED_MASKS.md), [dense-format minima](../../ILP_COUNT_BOUNDS.md). These elementary arguments have no mathematical novelty claim; solver performance and full-grid closure remain separate.
