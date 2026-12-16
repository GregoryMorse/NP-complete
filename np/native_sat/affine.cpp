#include "atlas.hpp"

#include <array>
#include <map>
#include <random>

namespace atlas {
namespace {
using Bits = uint64_t;
struct Form {
    Bits bits = 0;
    bool bias = false;
    Form &operator^=(Form y) {
        bits ^= y.bits;
        bias ^= y.bias;
        return *this;
    }
    bool at(Bits x) const { return bias ^ __builtin_parityll(bits & x); }
};
struct Equation { Row vars; bool rhs; };

// For each support, collect the assignments explicitly forbidden by clauses.
// A whole parity class of forbidden tuples implies the opposite parity.
// Duplicate clauses never fill a missing tuple.
std::vector<Equation> recover(const Formula &p, Row &degree) {
    std::map<Row, unsigned> masks;
    for (const auto &row : p.rows) {
        if (row.empty() || row.size() > 3) continue;
        Row s = row;
        std::sort(s.begin(), s.end(), [](int a, int b) { return std::abs(a) < std::abs(b); });
        unsigned pattern = 0;
        bool clean = true;
        for (size_t j = 0; j < s.size(); ++j) {
            if (s[j] < 0) { pattern |= 1u << j; s[j] = -s[j]; }
            if (j && s[j] == s[j-1]) clean = false;
        }
        if (clean) masks[s] |= 1u << pattern;
    }
    std::vector<Equation> equations;
    for (const auto &[vars, mask] : masks) {
        for (unsigned rhs : {0u, 1u}) {
            unsigned forbidden = 0;
            for (unsigned x = 0; x < (1u << vars.size()); ++x)
                if (unsigned(__builtin_parity(x)) != rhs) forbidden |= 1u << x;
            if ((mask & forbidden) != forbidden) continue;
            equations.push_back({vars, bool(rhs)});
            if (vars.size() == 3) for (int v : vars) ++degree[v];
        }
    }
    return equations;
}

// Propagate expressions over the proposed independent variables across
// arbitrary chains of parity gates. Cycles or extra constraints are fine:
// these expressions are used solely to propose a full SAT witness.
void expand(const std::vector<Equation> &eqs, std::vector<Form> &forms, Row &known) {
    std::vector<Row> uses(known.size());
    Row queue;
    for (size_t i = 0; i < eqs.size(); ++i) {
        queue.push_back(int(i));
        for (int v : eqs[i].vars) uses[v].push_back(int(i));
    }
    for (size_t i = 0; i < queue.size(); ++i) {
        const auto &eq = eqs[queue[i]];
        Form f{0, eq.rhs};
        int missing = 0;
        for (int v : eq.vars) {
            if (known[v]) f ^= forms[v];
            else if (!missing) missing = v;
            else { missing = 0; break; }
        }
        if (!missing) continue;
        known[missing] = 1;
        forms[missing] = f;
        queue.insert(queue.end(), uses[missing].begin(), uses[missing].end());
    }
}

// At a low-fanout interface, a single binary implication often links an
// affine signal to a counter. Guess the value falsifying its binary literal.
// This is a soft observation. No clause is added and no value is forced.
std::vector<Form> observations(const Formula &p, const Row &known,
                               const std::vector<Form> &forms, const std::vector<Equation> &eqs,
                               int width) {
    struct Occ { int degree = 0, binary = 0, sign = 0; };
    std::vector<Occ> occ(known.size());
    for (const auto &row : p.rows) {
        bool satisfied = false, mixed = false;
        for (int l : row) {
            int v = std::abs(l);
            if (!known[v]) mixed = true;
            else if (!forms[v].bits && forms[v].bias == (l > 0)) satisfied = true;
        }
        if (satisfied || !mixed) continue;
        for (int l : row) {
            auto &o = occ[std::abs(l)];
            ++o.degree;
            if (row.size() == 2) { ++o.binary; o.sign = l; }
        }
    }
    auto candidate = [&](int v) {
        const auto &o = occ[v];
        return known[v] && forms[v].bits && o.degree <= 2 && o.binary == 1;
    };
    // Two encodings of the same counter can expose different signals.
    // Prefer leaves of the induced XOR network over intermediate sums.
    Row degree(known.size());
    for (const auto &eq : eqs)
        if (eq.vars.size() == 3 && std::all_of(eq.vars.begin(),eq.vars.end(),candidate))
            for (int v : eq.vars) ++degree[v];
    int leaves = 0;
    for (int v = 1; v <= p.vars; ++v) if (candidate(v) && degree[v] <= 1) ++leaves;
    std::vector<Form> soft;
    for (int v = 1; v <= p.vars; ++v) {
        if (!candidate(v) || (leaves >= width && degree[v] > 1)) continue;
        auto f = forms[v];
        f.bias ^= occ[v].sign < 0;
        soft.push_back(f);
    }
    return soft;
}

// Random information sets over GF(2). A shuffled independent subset
// determines a trial word. Free coordinates get seeded random bits.
Bits fit(std::vector<Form> &soft, int width, std::mt19937_64 &rng) {
    std::shuffle(soft.begin(), soft.end(), rng);
    std::array<Form,64> pivot{};
    int rank = 0;
    for (auto f : soft) {
        while (f.bits) {
            const int i = 63 - __builtin_clzll(f.bits);
            if (!pivot[i].bits) { pivot[i] = f; ++rank; break; }
            f ^= pivot[i];
        }
        if (rank == width) break;
    }
    Bits x = rng();
    for (int i = 0; i < width; ++i)
        if (pivot[i].bits && pivot[i].at(x)) x ^= Bits(1) << i;
    return x;
}

// Reusable occurrence lists for trial completions. A clause maintains
// its unresolved literal count and their XOR, so the last literal is
// available in constant time. Each occurrence is visited at most once.
struct Completion {
    struct State { int count, remaining; };
    Rows occurs;
    std::vector<State> initial;
    Row units;
    int64_t cost = 0;
    static int index(int l) { return 2 * std::abs(l) + (l < 0); }

    explicit Completion(const Formula &p) : occurs(2*p.vars+2) {
        for (auto &row : p.rows) {
            int parity = 0;
            for (int l : row) {
                occurs[index(l)].push_back(int(initial.size()));
                parity ^= l;
            }
            if (row.size() == 1) units.push_back(row.front());
            initial.push_back({int(row.size()),parity});
            cost += row.size() + 1;
        }
    }

    bool extend(const Formula &p, const Row &known, const std::vector<Form> &forms,
                Bits x, Model &m) const {
        auto state = initial;
        auto queue = units;
        m.assign(p.vars + 1, 0);
        for (int v = 1; v <= p.vars; ++v)
            if (known[v]) queue.push_back(forms[v].at(x) ? v : -v);
        for (size_t j = 0; j < queue.size(); ++j) {
            int l = queue[j], v = std::abs(l), sign = l > 0 ? 1 : -1;
            if (m[v] == sign) continue;
            if (m[v]) return false;
            m[v] = sign;
            for (int i : occurs[index(l)]) state[i].count = -1;
            for (int i : occurs[index(-l)]) {
                auto &s = state[i];
                if (s.count < 0) continue;
                if (--s.count == 0) return false;
                s.remaining ^= -l;
                if (s.count == 1) queue.push_back(s.remaining);
            }
        }
        for (auto &a : m) if (!a) a = -1;
        return p.accepts(m);
    }
};
} // namespace

bool affine_model(const Formula &p, Model &model, Stats &st, uint32_t seed) {
    if (p.vars > 30000 || p.rows.size() > 100000) return false;
    Row degree(p.vars + 1);
    auto eqs = recover(p, degree);
    st.parity = int(eqs.size());
    // A frequently reused constant is not an independent input.
    for (const auto &eq : eqs) if (eq.vars.size() == 1) degree[eq.vars[0]] = 0;
    Row known(p.vars + 1);
    std::vector<Form> forms(p.vars + 1);
    for (int v = 1; v <= p.vars; ++v) if (degree[v] >= 4) {
        if (st.inputs == 64) return false;
        forms[v].bits = Bits(1) << st.inputs++;
        known[v] = 1;
    }
    if (!st.inputs) return false;
    expand(eqs, forms, known);
    auto soft = observations(p, known, forms, eqs, st.inputs);
    st.forms = int(soft.size());
    if (st.forms < st.inputs || st.forms > 512) return false;
    std::mt19937_64 rng(seed);
    int best = st.forms + 1, tied = 0;
    const Completion completion(p);
    int64_t work = 4000000;
    // Spend more effort only on overdetermined systems with redundant observations.
    const int trials = st.forms >= st.inputs * 3 / 2 ? 4096 : 128;
    for (int k = 0; k < trials && work > 0; ++k) {
        Bits x = fit(soft, st.inputs, rng);
        ++st.hypotheses;
        int errors = 0;
        for (auto f : soft) errors += f.at(x);
        if (errors > best || (errors == best && tied >= 3)) continue;
        if (errors < best) { best = errors; tied = 0; }
        ++tied;
        ++st.completions;
        work -= completion.cost;
        if (completion.extend(p, known, forms, x, model)) return true;
    }
    model.clear();
    return false;
}
} // namespace atlas
