#pragma once

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <functional>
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
    int core_rows = 0, copies = 0, copy_steps = 0;
    bool empty = false, affine = false;
    int streaming = 0, warmup = 0, scans = 0, residual = 0, match_hints = 0;
    int64_t conflicts = 0, decisions = 0, load_us = 0;
};

struct Options {
    bool affine = true, hall = true, guide = false, graph = true, lrat = false;
    bool phase = false;
    bool stream = false, match_phase = false, parity_core = false;
    int after = -1;
    Row hints;
    uint32_t seed = 0;
};

// All candidate generators have a work limit. Only a verified original
// model or a completed Hall refutation can bypass the CDCL solver.
void hall_extension(const Formula &, Rows, FILE *, bool lrat, Stats &);
using BeginProof = std::function<void()>;
bool parity_refutation(const Formula &, FILE *, const Options &, Stats &, const BeginProof &);
bool affine_model(const Formula &, Model &, Stats &, Options &);
class Dimacs;
int search(Dimacs &, Options &, Model &, Stats &, FILE *, const char *);
} // namespace atlas
