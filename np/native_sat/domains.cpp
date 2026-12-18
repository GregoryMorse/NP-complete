#include "input.hpp"
#ifdef _WIN32
#include <io.h>
#else
#include <unistd.h>
#endif
#include "cadical.hpp"
#include <chrono>

#include <limits>
#include <stdexcept>
#include "domains.hpp"

namespace atlas {
namespace {
// A branching suggestion cannot remove a model. Observe only recognized
// exact-one variables. No unproved external clauses enter the DRAT trace.
class Guide final : public CaDiCaL::ExternalPropagator {
    const Domains &d;
    Model value;
    Row trail;
    std::vector<size_t> limits;
    Stats &st;
    int budget = 4000000;
public:
    Guide(const Domains &domains, int vars, Stats &stats) : d(domains), value(vars+1), st(stats) {}
    void notify_assignment(const Row &lits) override {
        for (int l : lits) {
            if (value[std::abs(l)]) continue;
            trail.push_back(std::abs(l));
            value[std::abs(l)] = l > 0 ? 1 : -1;
        }
    }
    void notify_new_decision_level() override { limits.push_back(trail.size()); }
    void notify_backtrack(size_t level) override {
        while (limits.size() > level) {
            while (trail.size() > limits.back()) { value[trail.back()] = 0; trail.pop_back(); }
            limits.pop_back();
        }
    }
    bool cb_check_found_model(const Row &) override { return true; }
    bool cb_has_external_clause(bool &) override { return false; }
    int cb_add_external_clause_lit() override { return 0; }

    int cb_decide() override {
        if (budget <= 0) return 0;
        // Minimum remaining domain, then largest residual degree. Try
        // the value that rules out the fewest options in neighboring rows.
        int best = 0, width = 65, degree = -1;
        for (const auto &row : d.rows) {
            int free = 0, cost = 0, choice = 0, cheapest = std::numeric_limits<int>::max();
            bool satisfied = false;
            for (int l : row) {
                const int v = value[std::abs(l)];
                if (v && (v > 0) == (l > 0)) { satisfied = true; break; }
                if (v) continue;
                ++free;
                int impact = 0;
                for (int y : d.excluded[slot(l)]) {
                    --budget;
                    if (!value[std::abs(y)] && d.owner[slot(y)] >= 0 &&
                        d.owner[slot(y)] != d.owner[slot(l)]) ++impact;
                }
                cost += impact;
                if (impact < cheapest) { choice = l; cheapest = impact; }
            }
            budget -= int(row.size());
            if (satisfied || !free) continue;
            if (free < width || (free == width && cost > degree)) {
                width = free; degree = cost; best = choice;
            }
        }
        if (best) ++st.guided;
        return best;
    }
};

// A delayed structural refutation is a new, standalone proof of the
// ORIGINAL input. Close CDCL tracing and erase its prefix on the same
// open handle. Never concatenate two LRAT ID spaces.
void discard_prefix(FILE *proof) {
    if (std::fflush(proof) || std::fseek(proof,0,SEEK_SET))
        throw std::runtime_error("cannot rewind preliminary trace");
#ifdef _WIN32
    int failed = _chsize_s(_fileno(proof),0);
#else
    int failed = ftruncate(fileno(proof),0);
#endif
    if (failed) throw std::runtime_error("cannot truncate preliminary trace");
}

// Traversal omits the extension stack. A matching here is only a phase
// proposal, never a proof, complete model or reason to add a clause.
class Residual : public CaDiCaL::ClauseIterator {
public:
    Formula p;
    size_t literals = 0;
    bool clause(const Row &c) override {
        if (p.rows.size() >= 90000 || c.size() > 1000000-literals) return false;
        for (int l : c) if (std::abs(l) > p.vars) return false;
        literals += c.size();
        p.rows.push_back(c);
        return true;
    }
};

void matching_phases(CaDiCaL::Solver &solver, int vars, Stats &st) {
    if (vars > 12000) return;
    Residual reduced;
    reduced.p.vars = vars;
    if (!solver.traverse_clauses(reduced)) return;
    st.residual = int(reduced.p.rows.size());
    Domains d;
    d.recover(reduced.p);
    if (!d.exact || d.rows.size()<3 || d.rows.size()>512) return;
    Matching match(d);
    match.partition();
    for (size_t i = 0; i < d.rows.size(); ++i) {
        Row path, seen(match.columns.size());
        if (!match.augment(int(i),path,seen)) return;
    }
    for (size_t i = 0; i < d.rows.size(); ++i)
        for (int x : d.rows[i]) {
            int col = match.col[slot(x)];
            solver.phase(match.mate[col] == int(i) ? x : -x);
            ++st.match_hints;
        }
}
} // namespace

int search(Dimacs &src, Options &opt, Model &m, Stats &st, FILE *proof, const char *path) {
    using Clock = std::chrono::steady_clock;
    const auto start = Clock::now();
    st.streaming = opt.stream || src.large || !eligible(src,opt);
    Arena arena;
    Domains domains;
    int delay = 0;
    if (!st.streaming) {
        arena.read(src);
        if (arena.empty) {
            st.empty = true;
            if (proof) {
                if (opt.lrat) std::fprintf(proof, "%d 0 %d 0\n",src.clauses+1,arena.empty);
                else std::fputs("0\n",proof);
            }
            return 20;
        }
        // Keep small textbook instances and large all-ternary parity
        // graphs on the original fast path. Explicit budgets override it.
        bool eager = opt.guide || (!opt.match_phase && (src.clauses <= 5000 ||
                     (opt.graph && arena.ternary == src.clauses)));
        delay = opt.resume_only ? 256 : opt.after >= 0 ? opt.after : (eager ? 0 : 256);
        if (!delay && !opt.resume_only) {
            int ans = scan(arena.unpack(src.vars),opt,m,st,proof,domains,[]{});
            if (ans) return ans;
        }
    }

    const bool live = opt.guide && domains.exact && domains.rows.size() >= 3 &&
                      domains.cells * 5 >= src.vars * 4;
    Guide guide(domains,live ? src.vars : 0,st);
    CaDiCaL::Solver solver;
    solver.set("quiet",1);
    solver.set("seed",int(opt.seed));
    if (proof) {
        if (opt.lrat) solver.set("lrat",1);
        solver.set("binary",0);
        if (!solver.trace_proof(proof,path)) throw std::runtime_error("cannot trace proof");
    }
    solver.resize(src.vars);
    if (proof && opt.lrat) solver.reserve_input_ids(src.clauses);
    if (st.streaming) {
        int done = 0, empty = 0;
        bool pending = false;
        src.read([&](int l) {
            if (!l && !pending && !empty) empty = done+1;
            if (!empty) solver.add(l);
            if (!l) ++done;
            pending = l != 0;
        });
        // An original empty clause can leave the CDCL trace empty. Validate
        // the entire input first, then cite the original clause directly.
        if (empty) {
            st.empty = true;
            if (proof) {
                solver.close_proof_trace();
                discard_prefix(proof);
                if (opt.lrat) std::fprintf(proof,"%lld 0 %d 0\n",1LL+src.clauses,empty);
                else std::fputs("0\n",proof);
            }
            return 20;
        }
    } else for (int l : arena.literals) solver.add(l);
    st.load_us = std::chrono::duration_cast<std::chrono::microseconds>(Clock::now()-start).count();

    int result = 0;
    if (opt.resume_only && st.streaming) delay = 256;
    if (delay) {
        st.warmup = delay;
        if (!solver.limit("conflicts",delay)) throw std::logic_error("conflict budget unavailable");
        result = solver.solve();
        if (!result) {
            auto begin = [&]() {
                if (!proof) return;
                solver.close_proof_trace();
                discard_prefix(proof);
            };
            int ans = opt.resume_only ? 0 : scan(arena.unpack(src.vars),opt,m,st,proof,domains,begin);
            if (ans) {
                if (ans == 10 && proof) solver.close_proof_trace();
                return ans;
            }
            if (opt.match_phase) matching_phases(solver,src.vars,st);
        }
    }
    arena = Arena{};
    if (!live) domains = Domains{};
    if (!result) {
        for (int l : opt.hints) solver.phase(l);
        st.phases = int(opt.hints.size());
        if (live) {
            solver.connect_external_propagator(&guide);
            for (const auto &row : domains.rows) for (int l : row) solver.add_observed_var(std::abs(l));
        }
        if (opt.checkpoint) {
            std::printf("c checkpoint scans %d phases %d conflicts %lld decisions %lld\n",
                        st.scans,st.phases,(long long)solver.get_statistic_value("conflicts"),
                        (long long)solver.get_statistic_value("decisions"));
            std::fflush(stdout);
        }
        result = solver.solve();
    }
    if (result == 10) {
        m.resize(src.vars + 1);
        for (int i = 1; i <= src.vars; ++i) m[i] = solver.val(i) > 0 ? 1 : -1;
    }
    st.conflicts = solver.get_statistic_value("conflicts");
    st.decisions = solver.get_statistic_value("decisions");
    if (proof) solver.close_proof_trace();
    if (live) solver.disconnect_external_propagator();
    return result;
}
} // namespace atlas
