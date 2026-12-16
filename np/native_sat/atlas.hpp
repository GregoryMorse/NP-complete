#pragma once

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <vector>

namespace atlas {
using Row = std::vector<int>;
using Rows = std::vector<Row>;
using Model = std::vector<int8_t>;  // -1 false, 0 unknown, +1 true, one based

struct Formula {
    int vars = 0;
    Rows rows;
    bool accepts(const Model &m) const {
        if (m.size() != size_t(vars) + 1) return false;
        for (const auto &row : rows) {
            bool satisfied = false;
            for (int l : row)
                if (m[std::abs(l)] == (l > 0 ? 1 : -1)) { satisfied = true; break; }
            if (!satisfied) return false;
        }
        return true;
    }
};

struct Stats {
    int parity = 0, inputs = 0, forms = 0, hypotheses = 0, completions = 0;
    int groups = 0, columns = 0, hall = 0, proof_steps = 0, guided = 0;
    int graph = 0, flips = 0, phases = 0;
    int64_t conflicts = 0, decisions = 0;
};

struct Options {
    bool affine = true, hall = true, guide = false, graph = true, lrat = false;
    bool phase = false;
    Row hints;
    uint32_t seed = 0;
};

// All candidate generators have a work limit. Only a verified original
// model or a completed Hall refutation can bypass the CDCL solver.
void hall_extension(const Formula &, Rows, FILE *, bool lrat, Stats &);
bool parity_refutation(const Formula &, FILE *, bool lrat, Stats &);
bool affine_model(const Formula &, Model &, Stats &, Options &);
int search(const Formula &, const Options &, Model &, Stats &, FILE *, const char *);
} // namespace atlas
