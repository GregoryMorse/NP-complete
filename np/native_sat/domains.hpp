#pragma once
#include "atlas.hpp"
#include <stdexcept>
#include <unordered_set>

namespace atlas {
inline int slot(int l) { return 2 * std::abs(l) + (l < 0); }

// Each chosen row is an input clause with its own variable set. A binary
// (-a OR -b) proves that a and b cannot be selected together, even for
// signed literals. No semantic assumption about the input family is needed.
struct Domains {
    Rows rows, excluded, candidates;
    bool overlap = false;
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
        for (const auto &c : p.rows) {
            if (c.size() < 3 || c.size() > 64) continue;
            if (std::any_of(c.begin(), c.end(), [&](int l) { return excluded[slot(l)].empty(); })) continue;
            Row sorted(c);
            std::sort(sorted.begin(), sorted.end(), [](int a, int b) { return std::abs(a) < std::abs(b); });
            if (std::adjacent_find(sorted.begin(), sorted.end(), [](int a, int b) {
                return std::abs(a) == std::abs(b);
            }) == sorted.end()) candidates.push_back(std::move(sorted));
        }
        select(false);
    }
    void select(bool narrow) {
        rows.clear();
        std::fill(owner.begin(),owner.end(),-1);
        exact = true;
        cells = 0;
        std::sort(candidates.begin(), candidates.end(), [narrow](const Row &a, const Row &b) {
            return a.size() == b.size() ? a < b : (narrow ? a.size() < b.size() : a.size() > b.size());
        });
        for (const auto &c : candidates) {
            if (std::any_of(c.begin(), c.end(), [&](int l) {
                return owner[slot(l)] >= 0 || owner[slot(-l)] >= 0;
            })) { overlap = true; continue; }
            for (int a : c) {
                owner[slot(a)] = int(rows.size());
                for (int b : c) if (a != b && !conflict(a,b)) exact = false;
            }
            rows.push_back(c);
            cells += int(c.size());
            if (cells >= 8192) break;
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

    bool deficit(Row &best, Row &neighborhood) {
        if (d.rows.empty() || d.rows.size() > 512) return false;
        bool fixed = !columns.empty();
        if (fixed) mate.assign(columns.size(),-1);
        else partition();
        best.clear();
        neighborhood.clear();
        for (size_t i = 0; i < d.rows.size(); ++i) {
            Row path, visited(columns.size());
            if (augment(int(i),path,visited)) continue;
            // Keep looking for a smaller deficit even after a failed match.
            if (path.size() > (fixed ? 256u : 65u) || (!best.empty() && path.size() >= best.size())) continue;
            best = std::move(path);
            neighborhood = std::move(visited);
            if (best.size() <= 4) break;
        }
        return !best.empty();
    }

    bool refute(FILE *proof, Stats &st, const Formula &p, bool lrat, const BeginProof &begin, bool weighted=false) {
        bool fixed = !columns.empty();
        Row best, neighborhood;
        bool found = deficit(best,neighborhood);
        if (!d.rows.empty() && d.rows.size()<=512) st.columns = int(columns.size());
        if (!found) return false;
        if (best.size() <= 8 && !lrat && !fixed) {
            if (proof) begin();
            certificate(best,neighborhood,proof,st);
        }
        else {
            Row local(columns.size(), -1);
            int n = 0;
            for (size_t j = 0; j < neighborhood.size(); ++j) if (neighborhood[j]) local[j] = n++;
            if (n + 1 != int(best.size())) throw std::logic_error("invalid deficit");
            Rows x(n+1,Row(n));
            for (int i = 0; i <= n; ++i) for (int v : d.rows[best[i]]) {
                int j = local[col[slot(v)]];
                if (j < 0 || x[i][j]) throw std::logic_error("invalid Hall column");
                x[i][j] = v;
            }
            if (fixed) {
                if (!sparse_hall(p,std::move(x),proof,lrat,st,begin,weighted)) return false;
            } else {
                st.proof_ready(proof);
                if (proof) begin();
                hall_extension(p,std::move(x),proof,lrat,st);
            }
            st.hall = n + 1;
        }
        return true;
    }
};


int scan(const Formula &, Options &, Model &, Stats &, FILE *, Domains &, const BeginProof &);
bool eligible(const Dimacs &, const Options &);
} // namespace atlas
