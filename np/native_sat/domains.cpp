#include "atlas.hpp"
#include "cadical.hpp"

#include <limits>
#include <stdexcept>
#include <unordered_set>

namespace atlas {
namespace {
int slot(int l) { return 2 * std::abs(l) + (l < 0); }

// Each chosen row is an input clause with its own variable set. A binary
// (-a OR -b) proves that a and b cannot be selected together, even for
// signed literals. No semantic assumption about the input family is needed.
struct Domains {
    Rows rows, excluded;
    Row owner;
    std::unordered_set<uint64_t> pairs;
    int cells = 0;
    bool exact = true;

    static uint64_t key(int a, int b) {
        return (uint64_t(slot(a)) << 32) | unsigned(slot(b));
    }
    bool conflict(int a, int b) const { return pairs.count(key(a,b)); }

    void recover(const Formula &p) {
        if (p.vars > 12000 || p.rows.size() > 90000) return;
        excluded.resize(2 * p.vars + 2);
        owner.assign(excluded.size(), -1);
        for (auto &c : p.rows) if (c.size() == 2 && std::abs(c[0]) != std::abs(c[1])) {
            for (int i : {0,1}) {
                int a = -c[i], b = -c[1-i];
                if (pairs.insert(key(a,b)).second) excluded[slot(a)].push_back(b);
            }
        }
        if (pairs.size() < 6) return;
        Rows candidates;
        for (const auto &c : p.rows) {
            if (c.size() < 3 || c.size() > 16) continue;
            if (std::any_of(c.begin(), c.end(), [&](int l) { return excluded[slot(l)].empty(); })) continue;
            Row sorted(c);
            std::sort(sorted.begin(), sorted.end(), [](int a, int b) { return std::abs(a) < std::abs(b); });
            if (std::adjacent_find(sorted.begin(), sorted.end(), [](int a, int b) {
                return std::abs(a) == std::abs(b);
            }) == sorted.end()) candidates.push_back(std::move(sorted));
        }
        std::sort(candidates.begin(), candidates.end(), [](const Row &a, const Row &b) {
            return a.size() == b.size() ? a < b : a.size() > b.size();
        });
        for (const auto &c : candidates) {
            if (std::any_of(c.begin(), c.end(), [&](int l) {
                return owner[slot(l)] >= 0 || owner[slot(-l)] >= 0;
            })) continue;
            for (int a : c) {
                owner[slot(a)] = int(rows.size());
                for (int b : c) if (a != b && !conflict(a,b)) exact = false;
            }
            rows.push_back(c);
            cells += int(c.size());
            if (cells >= 4096) break;
        }
    }
};

// Partition choices into pairwise conflicting columns. Greedy splitting
// can miss a Hall set, but can never manufacture one. Every column contains
// at most one literal per row.
struct Matching {
    const Domains &d;
    Rows columns;
    Row col, mate;
    explicit Matching(const Domains &domains) : d(domains), col(domains.owner.size(), -1) {}

    void partition() {
        for (const auto &row : d.rows) for (int x : row) {
            if (col[slot(x)] != -1) continue;
            int id = int(columns.size());
            columns.push_back({x});
            col[slot(x)] = id;
            for (int y : d.excluded[slot(x)]) {
                if (col[slot(y)] != -1 || d.owner[slot(y)] < 0) continue;
                auto &group = columns.back();
                if (std::all_of(group.begin(), group.end(), [&](int z) {
                    return d.owner[slot(y)] != d.owner[slot(z)] && d.conflict(y,z);
                })) {
                    group.push_back(y);
                    col[slot(y)] = id;
                }
            }
        }
        mate.assign(columns.size(), -1);
    }

    bool augment(int i, Row &path, Row &visited) {
        path.push_back(i);
        for (int x : d.rows[i]) {
            int c = col[slot(x)];
            if (visited[c]) continue;
            visited[c] = 1;
            if (mate[c] < 0 || augment(mate[c],path,visited)) {
                mate[c] = i;
                return true;
            }
        }
        return false;
    }

    // Subset DP in reverse unit propagation (RUP). For |S| = j, forbid
    // choosing a column c in S for row j when rows [0,j) stay inside S.
    // Negating this clause restricts those rows to S minus c. The previous
    // layer then excludes every choice of row j-1. At full S these are
    // units, which contradict the last input row.
    void certificate(const Row &path, const Row &visited, FILE *proof, Stats &st) const {
        Row local(columns.size(), -1);
        unsigned n = 0;
        for (size_t i = 0; i < columns.size(); ++i) if (visited[i]) local[i] = int(n++);
        if (n + 1 != path.size() || n > 12) throw std::logic_error("invalid Hall witness");
        auto bit = [&](int x) {
            int c = local[col[slot(x)]];
            if (c < 0) throw std::logic_error("incomplete Hall neighborhood");
            return 1u << c;
        };
        for (unsigned s = 1; s < (1u << n); ++s) {
            unsigned j = __builtin_popcount(s);
            for (int x : d.rows[path[j]]) if (s & bit(x)) {
                ++st.proof_steps;
                if (!proof) continue;
                std::fprintf(proof, "%d ", -x);
                for (unsigned i = 0; i < j; ++i)
                    for (int y : d.rows[path[i]]) if (!(s & bit(y))) std::fprintf(proof, "%d ", y);
                std::fputs("0\n",proof);
            }
        }
        if (proof) std::fputs("0\n",proof);
        ++st.proof_steps;
        st.hall = int(path.size());
    }

    bool refute(FILE *proof, Stats &st) {
        if (d.rows.empty() || d.rows.size() > 512) return false;
        partition();
        st.columns = int(columns.size());
        for (size_t i = 0; i < d.rows.size(); ++i) {
            Row path, visited(columns.size());
            if (augment(int(i),path,visited)) continue;
            if (path.size() > 13) return false;
            certificate(path,visited,proof,st);
            return true;
        }
        return false;
    }
};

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
        int best = 0, width = 17, degree = -1;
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

} // namespace

int search(const Formula &p, const Options &opt, Model &m, Stats &st, FILE *proof, const char *path) {
    Domains domains;
    if (opt.hall || opt.guide) domains.recover(p);
    st.groups = int(domains.rows.size());
    if (opt.hall && Matching(domains).refute(proof,st)) return 20;
    Guide guide(domains,p.vars,st);
    CaDiCaL::Solver solver;
    solver.set("quiet",1);
    solver.set("seed",int(opt.seed));
    if (proof) {
        solver.set("binary",0);
        if (!solver.trace_proof(proof,path)) throw std::runtime_error("cannot trace proof");
    }
    solver.resize(p.vars);
    for (const auto &c : p.rows) {
        for (int l : c) solver.add(l);
        solver.add(0);
    }
    const bool live = opt.guide && domains.exact && domains.rows.size() >= 3 &&
                      domains.cells * 5 >= p.vars * 4;
    if (live) {
        solver.connect_external_propagator(&guide);
        for (const auto &row : domains.rows) for (int l : row) solver.add_observed_var(std::abs(l));
    }
    int result = solver.solve();
    if (result == 10) {
        m.resize(p.vars + 1);
        for (int i = 1; i <= p.vars; ++i) m[i] = solver.val(i) > 0 ? 1 : -1;
    }
    st.conflicts = solver.get_statistic_value("conflicts");
    st.decisions = solver.get_statistic_value("decisions");
    if (proof) solver.close_proof_trace();
    if (live) solver.disconnect_external_propagator();
    return result;
}
} // namespace atlas
