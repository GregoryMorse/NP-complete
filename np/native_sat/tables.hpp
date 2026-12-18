#pragma once
#include "atlas.hpp"

namespace atlas::tables {
// Bit m denotes a forbidden assignment, with coordinate 0 in the low bit.
// ids[m] cites one original premise. Duplicate clauses add no points.
struct Table {
    Row vars, ids;
    uint64_t bad = 0;
    int forbids(int m) const { return (bad >> m) & 1; }
};
using Index = std::vector<Table>;

// Variables can share a coordinate only if they occur in exactly the same tables.
struct Blocks {
    Rows vars;
    Row which;
    Blocks(int n, const Index &);
};
bool ordering(const Formula &, const Index &, const Blocks &, Stats &, FILE *, bool, const BeginProof &);
} // namespace atlas::tables
