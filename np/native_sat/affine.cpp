#include "atlas.hpp"

#include <array>
#include <chrono>
#include <map>
#include <numeric>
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

// Keep a separate 64-bit basis per connected XOR component. Explicit
// constants can be shared across otherwise unrelated parity systems.
struct Component {
    int width = 0;
    Row vars;
    std::vector<Form> soft;
    Bits best_word = 0;
};

void observations(const Formula &p, const Row &known, const std::vector<Form> &forms,
                  const std::vector<Equation> &eqs, std::vector<Component> &components) {
    struct Occ { int degree = 0, binary = 0, sign = 0, polarity = 0; };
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
            o.polarity |= l > 0 ? 1 : 2;
            if (row.size() == 2) { ++o.binary; o.sign = l; }
        }
    }
    auto candidate = [&](int v) {
        const auto &o = occ[v];
        return known[v] && forms[v].bits && o.binary &&
               (o.polarity != 3 || (o.degree <= 2 && o.binary == 1));
    };
    // Two encodings of the same counter can expose different signals.
    // Prefer leaves of the induced XOR network over intermediate sums.
    Row degree(known.size());
    for (const auto &eq : eqs)
        if (eq.vars.size() == 3 && std::all_of(eq.vars.begin(),eq.vars.end(),candidate))
            for (int v : eq.vars) ++degree[v];
    for (auto &comp : components) {
        if (!comp.width || comp.width > 64) continue;
        int leaves = 0, vote = 0;
        for (int v : comp.vars) if (candidate(v)) {
            if (degree[v] <= 1) ++leaves;
            if (occ[v].degree > 1) vote += occ[v].polarity == 3 ? -1 : 1;
        }
        for (int v : comp.vars) {
            if (!candidate(v) || (leaves >= comp.width && degree[v] > 1)) continue;
            // Pure interfaces favor satisfying the crossing literal (unary
            // counters). Mixed ripple gates favor falsifying the binary one.
            // A single binary occurrence gives no polarity contrast.
            // Use evidence from the other signals of this component.
            auto f = forms[v];
            bool pure = occ[v].degree == 1 ? vote >= 0 : occ[v].polarity != 3;
            f.bias ^= (occ[v].sign < 0) ^ pure;
            comp.soft.push_back(f);
        }
    }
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
                const std::vector<Component> &components, const Row &root, Model &m) const {
        auto state = initial;
        auto queue = units;
        m.assign(p.vars + 1, 0);
        for (int v = 1; v <= p.vars; ++v)
            if (known[v]) queue.push_back(forms[v].at(components[root[v]].best_word) ? v : -v);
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

bool affine_model(const Formula &input, Model &model, Stats &st, Options &opt) {
    if (input.vars > 30000 || input.rows.size() > 100000) return false;
    using Clock = std::chrono::steady_clock;
    const auto stop = Clock::now() + std::chrono::milliseconds(50);

    // Deduplicate within each clause for recognition and propagation only.
    // The original rows and their IDs remain intact for CDCL and proof checks.
    Formula p;
    p.vars = input.vars;
    p.rows.reserve(input.rows.size());
    Row seen(2*p.vars+2);
    for (const auto &raw : input.rows) {
        auto &row = p.rows.emplace_back();
        row.reserve(raw.size());
        for (int l : raw) {
            int &stamp = seen[Completion::index(l)];
            if (stamp == int(p.rows.size())) continue;
            stamp = int(p.rows.size());
            row.push_back(l);
        }
    }
    Row degree(p.vars + 1), fixed(p.vars+1), root(p.vars+1);
    auto eqs = recover(p, degree);
    st.parity = int(eqs.size());
    for (const auto &eq : eqs) if (eq.vars.size() == 1) fixed[eq.vars[0]] = 1;
    std::iota(root.begin(),root.end(),0);
    auto find = [&](int v) {
        while (v != root[v]) { root[v] = root[root[v]]; v = root[v]; }
        return v;
    };
    for (const auto &eq : eqs) {
        int rep = 0;
        for (int v : eq.vars) if (!fixed[v]) {
            if (!rep) rep = find(v);
            else root[find(v)] = rep;
        }
    }
    Row known(p.vars+1);
    std::vector<Form> forms(p.vars+1);
    std::vector<Component> components(p.vars+1);
    Row active;
    for (int v = 1; v <= p.vars; ++v) {
        int r = root[v] = find(v);
        auto &comp = components[r];
        comp.vars.push_back(v);
        if (!fixed[v] && degree[v] >= 4) {
            if (!comp.width) active.push_back(r);
            ++comp.width;
        }
    }
    for (int r : active) {
        auto &comp = components[r];
        if (comp.width > 64) continue;
        int i = 0;
        for (int v : comp.vars) if (degree[v] >= 4 && !fixed[v]) {
            forms[v].bits = Bits(1) << i++;
            known[v] = 1;
        }
        st.inputs += comp.width;
    }
    if (!st.inputs) return false;
    expand(eqs,forms,known);
    observations(p,known,forms,eqs,components);
    std::mt19937_64 rng(opt.seed);
    const Completion completion(p);
    int64_t work = 4000000;
    int rounds = 8192;
    int share = std::max(1,4096/int(active.size()));
    for (int r : active) {
        auto &comp = components[r];
        auto &soft = comp.soft;
        if (int(soft.size()) < comp.width || soft.size() > 512) continue;
        st.forms += int(soft.size());
        const int trials = int(soft.size()) >= comp.width * 3 / 2 ? share : std::min(share,128);
        int best = int(soft.size())+1, tied = 0;
        // The opposite polarity is also a guess. No failed trial constrains
        // CDCL, even when the optional phase suggestions are enabled.
        for (int pass = 0; pass < 2; ++pass) {
            if (pass) for (auto &f : soft) f.bias = !f.bias;
            for (int k = 0; k < trials && rounds > 0 && work > 0; ++k) {
                if (k % 64 == 0 && Clock::now() >= stop) { rounds = 0; break; }
                --rounds;
                Bits x = fit(soft,comp.width,rng);
                ++st.hypotheses;
                int errors = 0;
                for (auto f : soft) errors += f.at(x);
                if (errors > best || (errors == best && tied >= 3)) continue;
                if (errors < best) { best = errors; tied = 0; }
                ++tied;
                ++st.completions;
                comp.best_word = x;
                work -= completion.cost;
                if (completion.extend(p,known,forms,components,root,model)) return true;
            }
        }
        if (opt.phase && best <= int(soft.size()))
            for (int v : comp.vars) if (known[v] && forms[v].bits)
                opt.hints.push_back(forms[v].at(comp.best_word) ? v : -v);
    }
    model.clear();
    return false;
}
} // namespace atlas
