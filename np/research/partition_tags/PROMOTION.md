# Numeric production integration and remaining work

The original 32-module/396-entry promotion remains pinned by
`formal/numeric_promotion.json`. Four additional source modules, 52 audit entries,
now refine the production default: the direct free-three codec core/facts,
PartitionPolicy and PartitionVectors. Current admission follows the main receipt;
historical staging receipts add no coverage. Preserved baselines are in
`results/partition-promotion-baseline-formal.json` and
`results/forward-integration-baseline-{formal,full,focused}.json`.

The production plan, encoder/decoder and size predictor share
`encodings/partition_forward.py`. The unregistered `sum_to_partition_reference`
freezes the old ternary/two-anchor behavior. All current comparison experiments
call the named reference explicitly. Registry/formula generation runs routes
before formulas. The new direct (1,1,2,2,2,3,3) target uses 14 bits instead of the
old composed 21; its ordinary codec, raw phase and fields are proved.

The standard typed replay includes 823 actual production profiles. It compares
all ordinary source and target worlds, both maps, closed vectors and raw phase
counts. There are 46 corruption controls. Four additional normal unit methods
cover complete small inputs, named branch choices, padded/wide fields, reference
maps and invalid witnesses. Focused optimality must finish before full verification
hashes its outputs. Keep combined worker caps below 2 GB.

Remaining: full k=50 adapter/runtime/optimality closure; wider numeric/context
frontiers; general mixed triple/pair zero-block compilation; GCD and extremal
normalization; solver refinements and family bridges. Bounded search is not a
proof that the 14-bit point minimizes every unrestricted objective. The positive
Subset Sum frontier remains separate from its downstream Partition context.
