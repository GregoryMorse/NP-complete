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

    bool complete(const Row &q,Model &answer,int passes=32) const {
        Model m(vars+1,0);
        for (int x:q) {
            if (m[std::abs(x)]*x<0) return false;
            m[std::abs(x)]=x>0 ? 1:-1;
        }
        // A seed is only a proposal. Propagate on all original clauses,
        // try false for remaining variables, then verify every clause.
        for (int pass=0;pass<passes;++pass) {
            bool changed=false;
            for (const auto &c:rows) {
                bool sat=false;
                int left=0,free=0;
                for (int x:c) {
                    int b=m[std::abs(x)];
                    if (!b) { ++left; free=x; }
                    else if ((x>0)==(b>0)) { sat=true; break; }
                }
                if (sat) continue;
                if (!left) return false;
                if (left==1) {
                    m[std::abs(free)]=free>0?1:-1;
                    changed=true;
                }
            }
            if (!changed) break;
        }
        for (auto &x:m) if (!x) x=-1;
        if (!accepts(m)) return false;
        answer=std::move(m);
        return true;
    }
};

struct Stats {
    // Only the standalone frontend arms its final LRAT destination.
    // Call after the witness and budgets are checked, before replay.
    // Dry runs and speculative traces must never extend discovery.
    FILE *completion_target = nullptr;
    void proof_ready(FILE *out) {
        if (!out || out!=completion_target) return;
        completion_target=nullptr;
        std::fputs("c proof-ready\n",stdout);
        std::fflush(stdout);
    }

    bool prefix = false;
    int rank_fold = 0, rank_leaves = 0, rank_roles = 0, join_steps = 0;
    int64_t layout_us = 0, cover_us = 0;
    int patterns = 0, distinct = 0, transport_bound = 0, payments = 0;
    int separators = 0, horizon = 0, wires = 0, forward_states = 0, backward_states = 0, reset_tries = 0;
    int windows = 0, anchors = 0, divisor = 0;
    int modulus = 0, twins = 0, bounds = 0;
    int induced = 0, cells = 0;
    int restored = 0, omission = 0, activated = 0, clique = 0, capacity = 0, lifted = 0;
    int layers = 0, mixed = 0, nodes = 0;
    int field = 0, partial = 0, or_pairs = 0, or_steps = 0;
    int parity = 0, inputs = 0, forms = 0, hypotheses = 0, completions = 0;
    int groups = 0, columns = 0, hall = 0, proof_steps = 0, guided = 0;
    int wide = 0, blocks = 0, rank = 0, order = 0, incidence = 0;
    int components = 0, sparse_cells = 0;
    int closure = 0, implied = 0, longest = 0, normalized = 0, aliases = 0;
    int recovered = 0, auxiliary = 0;
    int barrier = 0, odd = 0, parity_steps = 0;
    int bit_width = 0, differences = 0, decoder = 0, mutexes = 0, bit_fresh = 0;
    bool factored = false;
    int graph = 0, flips = 0, phases = 0;
    int core_rows = 0, copies = 0, copy_steps = 0;
    int screen_us = 0, support = 0, projected = 0, split_steps = 0, gates = 0;
    bool empty = false, affine = false;
    int streaming = 0, warmup = 0, scans = 0, residual = 0, match_hints = 0;
    int64_t conflicts = 0, decisions = 0, load_us = 0;
};

struct Options {
    bool affine = true, hall = true, guide = false, graph = true, lrat = false;
    bool resume_only = false, checkpoint = false, tables = true;
    bool phase = false, support = true;
    bool stream = false, match_phase = false, parity_core = false;
    bool unit_parity = false;
    bool discover = true, planning = true, packing = true;
    int after = -1;
    Row hints;
    uint32_t seed = 0;
};

// All candidate generators have a work limit. A structural early exit needs
// an original model or a complete refutation.
// ids[m] is the original LRAT ID forbidding the signed truth point m.
struct ParityTable { Row vars; int rhs=0; Row ids; };
bool projected_parity(const std::vector<ParityTable> &, int vars, int prefix_last,
                      FILE *, bool lrat, Stats &);
bool support_refutation(const char *, int vars, int clauses, FILE *, const Options &, Stats &);
void hall_extension(const Formula &, Rows, FILE *, bool lrat, Stats &);
using BeginProof = std::function<void()>;
bool sparse_hall(const Formula &, Rows, FILE *, bool, Stats &, const BeginProof &, bool weighted=false);
bool parity_refutation(const Formula &, FILE *, const Options &, Stats &, const BeginProof &);
bool affine_model(const Formula &, Model &, Stats &, Options &);
int field_scan(const Formula &, Model &, Stats &, FILE *, bool, bool discover);
bool implied_hall(const Formula &, Stats &, FILE *, bool);
bool lifted_hall(const Formula &,Stats &,FILE *,bool);
bool projected_hall(const Formula &,Stats &,FILE *,bool);
bool modular_cover(const Formula &,Stats &,FILE *,bool,
                   const Row *active=nullptr,const BeginProof &begin={});
bool threshold_cover(const Formula &,Stats &,FILE *,bool);
bool clique_hall(const Formula &,Stats &,FILE *,bool,const BeginProof &begin={});
int width_solve(const Formula &,int,const char *,Model &,Stats &,FILE *,bool);
bool restored_hall(const Formula &,Stats &,FILE *,bool);
bool activation_hall(const Formula &,Stats &,FILE *,bool);
bool binary_hall(const Formula &,Stats &,FILE *,bool);
bool discover_matching(const Formula &,Stats &,FILE *,bool);
int packing_scan(const Formula &, Model &, Stats &, FILE *, bool);
int planning_scan(const Formula &, Model &, Stats &, FILE *, bool);
bool mixed_model(const Formula &, Model &, Stats &);
bool or_parity(const Formula &, Stats &, FILE *, bool);
int table_scan(const Formula &, const Options &, Model &, Stats &, FILE *, const BeginProof &);
class Dimacs;
struct Arena;
bool prefix_ranks(const Arena &,int,Stats &,FILE *,bool);
bool circle_hall(const Arena &,int,Stats &,FILE *,bool);
int frontend(Dimacs &, Options &, Model &, Stats &, FILE *);
int search(Dimacs &, Options &, Model &, Stats &, FILE *, const char *);
} // namespace atlas
