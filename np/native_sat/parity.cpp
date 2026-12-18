#include "atlas.hpp"

#include <array>
#include <climits>
#include <charconv>
#include <iterator>
#include <utility>
#include <stdexcept>

namespace atlas {
namespace {
// A sign mask denotes the unique valuation forbidden by one clause.
// A gate holds an input or derived equation, with a proof ID per forbidden point.
struct Gate {
    std::array<int,3> vars{};
    int n = 0, rhs = 0;
    std::array<int,8> ids{};
    void push(int v) {
        if (n == 3) throw std::logic_error("parity arity overflow");
        vars[n++] = v;
    }
    bool has(int v) const { return std::find(vars.begin(),vars.begin()+n,v) != vars.begin()+n; }
    bool forbids(int bits) const { return __builtin_parity(unsigned(bits)) != rhs; }
};

struct Clause {
    int id = 0, n = 0;
    std::array<int,8> lits{};
    void push(int l) { lits.at(n++) = l; }
};

Clause clause(const Gate &g, int bits) {
    Clause c;
    c.id = g.ids[bits];
    for (int j = 0; j < g.n; ++j) c.push(bits >> j & 1 ? -g.vars[j] : g.vars[j]);
    return c;
}

// Only the clauses of two incident equations and one optional definition
// enter a local proof. Each derived parity clause is proved by unit propagation,
// splitting on an internal edge when needed. The checker receives exact IDs.
struct Trace {
    FILE *out;
    bool lrat;
    int id;
    Model value;
    std::vector<Clause> local;
    std::array<char,65536> buf;
    size_t used = 0;
    void flush() {
        if (used && std::fwrite(buf.data(),1,used,out) != used)
            throw std::runtime_error("parity proof write failed");
        used = 0;
    }
    Trace(FILE *out, bool lrat, int vars, int rows)
        : out(out), lrat(lrat), id(rows), value(vars+1) { local.reserve(20); }

    void line(const Clause &c, const Row &hints, bool del = false) {
        if (!out) return;
        // At most 8 literals, 15 local reasons, ID and terminators.
        if (used + 512 > buf.size()) flush();
        char *p = buf.data()+used;
        auto put = [&](int v) {
            auto r = std::to_chars(p,buf.data()+buf.size()-1,v);
            if (r.ec != std::errc{}) throw std::logic_error("proof line overflow");
            p = r.ptr;
            *p++ = ' ';
        };
        if (lrat) put(id);
        if (del) { *p++ = 'd'; *p++ = ' '; }
        if (del && lrat) put(c.id);
        else for (int i = 0; i < c.n; ++i) put(c.lits[i]);
        put(0);
        if (lrat && !del) { for (int h : hints) put(h); put(0); }
        p[-1] = '\n';
        used = size_t(p-buf.data());
    }

    void define(Gate &g) {
        // Fresh variable first. Both negative-pivot clauses precede
        // both positives. All cross-polarity resolvents are tautologies.
        Row opposite;
        for (int pass : {1,0}) for (int b = pass; b < 8; b += 2) if (g.forbids(b)) {
            g.ids[b] = ++id;
            line(clause(g,b),pass ? Row{} : opposite);
            if (pass) opposite.push_back(-id);
        }
    }

    void use(const Gate &g) {
        for (int b = 0; b < (1 << g.n); ++b) if (g.ids[b]) local.push_back(clause(g,b));
    }
    void discard(const Gate &g) {
        if (lrat && out) {
            // Batch the four IDs on a single deletion line.
            if (used + 128 > buf.size()) flush();
            char *p = buf.data()+used;
            auto put = [&](int v) {
                p = std::to_chars(p,p+12,v).ptr;
                *p++ = ' ';
            };
            put(id); *p++ = 'd'; *p++ = ' ';
            for (int i : g.ids) if (i) put(i);
            *p++ = '0'; *p++ = '\n';
            used = size_t(p-buf.data());
            return;
        }
        for (int b = 0; b < (1 << g.n); ++b) if (g.ids[b]) line(clause(g,b),{},true);
    }

    int propagate(const Clause &goal, Row &hints) {
        int assigned[8], count = 0;
        auto set = [&](int l) {
            assigned[count++] = std::abs(l);
            value[std::abs(l)] = l > 0 ? 1 : -1;
        };
        for (int i = 0; i < goal.n; ++i) set(-goal.lits[i]);
        int split = 0;
        bool progress;
        do {
            progress = false;
            split = 0;
            for (const auto &c : local) {
                int unit = 0;
                bool skip = false;
                for (int i = 0; i < c.n; ++i) {
                    int l = c.lits[i], x = value[std::abs(l)];
                    if (x == (l > 0 ? 1 : -1)) { skip = true; break; }
                    if (x) continue;
                    if (unit) { split = unit; skip = true; break; }
                    unit = l;
                }
                if (skip) continue;
                hints.push_back(c.id);
                if (!unit) {
                    while (count) value[assigned[--count]] = 0;
                    return 0;
                }
                set(unit);
                progress = true;
            }
        } while (progress);
        while (count) value[assigned[--count]] = 0;
        if (!split) throw std::logic_error("parity consequence not implied");
        return split;
    }

    int derive(Clause goal) {
        Row hints;
        hints.reserve(8);
        std::vector<Clause> temporary;
        while (int v = propagate(goal,hints)) {
            Clause stronger = goal;
            stronger.push(v);
            stronger.id = derive(stronger);
            local.push_back(stronger);
            temporary.push_back(stronger);
            hints.clear();
        }
        goal.id = ++id;
        line(goal,hints);
        for (auto &t : temporary) { if (goal.n) line(t,{},true); local.pop_back(); }
        return goal.id;
    }

    // Each flip is a fixed three-gate proof. Under a falsifying assignment
    // of (z,a,c), branch on b. The definition forces d, A forces x and B
    // conflicts. Index the reasons directly instead of searching for units.
    void rotation(const Gate &a, const Gate &b, Gate &g, const Gate &fresh) {
        auto weight = [](const Gate &gate, int v) {
            for (int i = 0; i < 3; ++i) if (gate.vars[i] == v) return 1 << i;
            throw std::logic_error("missing flip incidence");
        };
        int al = weight(a,g.vars[1]), ab = weight(a,fresh.vars[1]), ax = 7-al-ab;
        int br = weight(b,g.vars[2]), bd = weight(b,fresh.vars[2]), bx = 7-br-bd;
        Row hints;
        hints.reserve(4);
        for (int m = 0; m < 8; ++m) if (g.forbids(m)) {
            int z = m&1, left = (m>>1)&1, right = m>>2;
            Clause goal = clause(g,m), temp = goal;
            temp.push(fresh.vars[1]);
            for (int bit : {0,1}) {
                int d = z ^ bit, x = a.rhs ^ left ^ bit;
                hints.clear();
                if (bit) hints.push_back(temp.id);
                hints.push_back(fresh.ids[z+2*bit+4*(1-d)]);
                hints.push_back(a.ids[al*left+ab*bit+ax*(1-x)]);
                hints.push_back(b.ids[br*right+bd*d+bx*x]);
                if (!bit) { temp.id = ++id; line(temp,hints); }
                else { g.ids[m] = ++id; line(goal,hints); }
            }
            line(temp,{},true);
        }
    }

    void replace(const Gate &a, const Gate &b, Gate &g, Gate *fresh) {
        if (fresh) {
            value.push_back(0);
            define(*fresh);
            rotation(a,b,g,*fresh);
        } else {
            local.clear();
            use(a); use(b);
            for (int mask = 0; mask < (1 << g.n); ++mask)
                if (g.forbids(mask)) g.ids[mask] = derive(clause(g,mask));
        }
        if (g.n) { discard(a); discard(b); }
    }
};

// Recovery uses the original row numbers, including intervening irrelevant
// clauses. Duplicate clauses cannot supply a missing forbidden valuation.
std::vector<Gate> recover_graph(const Formula &p) {
    struct Entry {
        std::array<int,3> key{};
        int row, mask;
    };
    std::vector<Entry> rows;
    for (size_t i = 0; i < p.rows.size(); ++i) {
        const auto &c = p.rows[i];
        if (c.empty() || c.size() > 3) continue;
        Entry e{{},int(i)+1,0};
        std::copy(c.begin(),c.end(),e.key.begin());
        for (size_t j = 1; j < c.size(); ++j)
            for (size_t k = j; k && std::abs(e.key[k]) < std::abs(e.key[k-1]); --k)
                std::swap(e.key[k],e.key[k-1]);
        bool ok = true;
        for (size_t j = 0; j < c.size(); ++j) {
            if (e.key[j] < 0) { e.key[j] = -e.key[j]; e.mask |= 1 << j; }
            if (j && e.key[j] == e.key[j-1]) ok = false;
        }
        if (ok) rows.push_back(e);
    }
    std::sort(rows.begin(),rows.end(),[](auto &a,auto &b){return a.key < b.key;});
    std::vector<Gate> eq;
    for (size_t i = 0, j; i < rows.size(); i = j) {
        Gate g[2];
        int n = rows[i].key[2] ? 3 : rows[i].key[1] ? 2 : 1;
        int filled[2]{};
        for (j = i; j < rows.size() && rows[j].key == rows[i].key; ++j) {
            int m = rows[j].mask, rhs = 1 ^ __builtin_parity(unsigned(m));
            if (!g[rhs].ids[m]) ++filled[rhs];
            g[rhs].ids[m] = rows[j].row;
        }
        for (int rhs : {0,1}) if (filled[rhs] == (1 << (n-1))) {
            g[rhs].vars = rows[i].key;
            g[rhs].n = n;
            g[rhs].rhs = rhs;
            eq.push_back(g[rhs]);
        }
    }
    return eq;
}

// Sparse row reduction with a hard work cap. Track a DAG of pivot uses,
// not a dense row-by-row provenance matrix. An empty result means either
// no contradiction or budget exhaustion. In both cases CDCL continues.
std::vector<Gate> linear_core(const std::vector<Gate> &eq, int vars) {
    if (eq.size() > 50000) return {};
    Row pivot(vars+1,-1);
    Rows basis(eq.size()), used(eq.size());
    Row rhs(eq.size());
    size_t work = 4000000;
    for (int i = 0; i < int(eq.size()); ++i) {
        Row row(eq[i].vars.begin(),eq[i].vars.begin()+eq[i].n);
        std::sort(row.begin(),row.end());
        rhs[i] = eq[i].rhs;
        while (!row.empty() && pivot[row.back()] >= 0) {
            int k = pivot[row.back()];
            size_t cost = row.size()+basis[k].size();
            if (cost > work) return {};
            work -= cost;
            used[i].push_back(k);
            Row tmp;
            tmp.reserve(cost);
            std::set_symmetric_difference(row.begin(),row.end(),basis[k].begin(),
                                          basis[k].end(),std::back_inserter(tmp));
            row.swap(tmp);
            rhs[i] ^= rhs[k];
        }
        if (!row.empty()) {
            pivot[row.back()] = i;
            basis[i] = std::move(row);
            continue;
        }
        if (!rhs[i]) continue;

        // Replay the dependency in reverse order. Independently validate
        // the odd charge and even multiplicity of each original variable.
        Row take(i+1), check(vars+1);
        take[i] = 1;
        std::vector<Gate> core;
        int charge = 0;
        for (int j = i; j >= 0; --j) if (take[j]) {
            for (int k : used[j]) take[k] ^= 1;
            core.push_back(eq[j]);
            for (int v : eq[j].vars) if (v) check[v] ^= 1;
            charge ^= eq[j].rhs;
        }
        if (!charge || std::find(check.begin(),check.end(),1) != check.end())
            throw std::logic_error("invalid parity dependency");
        return core;
    }
    return {};
}

// Pair the incidences of each variable. Keep its first pair, then define
// one fresh alias per extra pair. This is equality, not an XOR of copies.
// All replacements in a gate are proved together, once per forbidden mask.
void pair_incidences(std::vector<Gate> &core, Trace &t, Stats &st) {
    Row count(t.value.size()), alias(t.value.size()), reason(t.value.size());
    const int first = t.id;
    for (auto &g : core) {
        int refs[3]{};
        bool changed = false;
        for (int j = 0; j < g.n; ++j) {
            int x = g.vars[j], index = count[x]++;
            if (index < 2) continue;
            if (!(index & 1)) {
                Gate copy;
                alias[x] = int(t.value.size());
                t.value.push_back(0);
                copy.push(alias[x]);
                copy.push(x);
                reason[x] = ++t.id;
                t.line(clause(copy,1),{});              // -alias OR x
                ++t.id;
                t.line(clause(copy,2),{-reason[x]});    // alias OR -x
                ++st.copies;
            }
            refs[j] = reason[x];
            g.vars[j] = alias[x];
            changed = true;
        }
        if (!changed) continue;
        for (int b = 0; b < (1<<g.n); ++b) if (g.forbids(b)) {
            Row hints;
            for (int j = 0; j < g.n; ++j) if (refs[j])
                hints.push_back(refs[j] + ((b>>j & 1) ? 0 : 1));
            hints.push_back(g.ids[b]);
            g.ids[b] = ++t.id;
            t.line(clause(g,b),hints);
        }
    }
    st.copy_steps = t.id-first;
}

// In a closed component every variable belongs to exactly two equations.
// Store the XOR of their indices so an endpoint change takes constant time.
struct Contraction {
    std::vector<Gate> eq;
    Row ends, parent, edge, stamp, dense, pos, small;
    int tick = 0;
    Contraction(std::vector<Gate> gates, int vars) : eq(std::move(gates)), ends(vars+1),
        parent(eq.size()), edge(eq.size()), stamp(eq.size()), pos(eq.size(),-1) {}

    void toggle(int i) {
        for (int v : eq[i].vars) if (v) ends[v] ^= i;
    }
    void insert(int i) {
        if (!eq[i].n) return;
        pos[i] = int(dense.size());
        dense.push_back(i);
        if (eq[i].n < 3) small.push_back(i);
    }
    void erase(int i) {
        int last = dense.back();
        dense[pos[i]] = last;
        pos[last] = pos[i];
        dense.pop_back();
        pos[i] = -1;
        toggle(i);
    }

    bool odd_component() {
        Row degree(ends.size());
        for (int i = 0; i < int(eq.size()); ++i) {
            toggle(i);
            for (int v : eq[i].vars) if (v) ++degree[v];
        }
        Row q;
        for (int root = 0; root < int(eq.size()); ++root) {
            if (stamp[root]) continue;
            bool closed = true;
            int charge = 0;
            q.clear();
            q.push_back(root);
            stamp[root] = -1;
            for (size_t j = 0; j < q.size(); ++j) {
                int i = q[j];
                charge ^= eq[i].rhs;
                for (int v : eq[i].vars) if (v) {
                    if (degree[v] != 2) { closed = false; continue; }
                    int k = ends[v] ^ i;
                    if (!stamp[k]) { stamp[k] = -1; q.push_back(k); }
                }
            }
            if (closed && charge) {
                for (int i : q) insert(i);
                return true;
            }
        }
        return false;
    }

    // Stop at the first non-tree edge. A collision-free cubic BFS doubles
    // the layer size, hence a cycle of logarithmic length suffices.
    Row cycle(int root) {
        ++tick;
        Row q{root};
        stamp[root] = tick;
        parent[root] = -1;
        edge[root] = 0;
        for (size_t k = 0; k < q.size(); ++k) {
            int u = q[k];
            for (int v : eq[u].vars) {
                if (v == edge[u]) continue;
                int w = ends[v] ^ u;
                if (stamp[w] != tick) {
                    stamp[w] = tick;
                    parent[w] = u;
                    edge[w] = v;
                    q.push_back(w);
                    continue;
                }
                Row a, b;
                for (int x = u; x != -1; x = parent[x]) a.push_back(x);
                for (int x = w; x != -1; x = parent[x]) b.push_back(x);
                int lca = -1;
                while (!a.empty() && !b.empty() && a.back() == b.back()) {
                    lca = a.back();
                    a.pop_back(); b.pop_back();
                }
                a.push_back(lca);
                a.insert(a.end(),b.rbegin(),b.rend());
                return a;
            }
        }
        throw std::logic_error("cubic component has no cycle");
    }

    // A and B share an edge. Cancel common edges. When four remain,
    // define z = b XOR d on their two off-cycle edges and replace the
    // other pair by a XOR c XOR z = charge(A) XOR charge(B).
    bool merge(int u, int w, int prev, int next, Trace &t, Stats &st) {
        Gate &a = eq[u], &b = eq[w];
        Gate g, fresh;
        g.rhs = a.rhs ^ b.rhs;
        int shared = 0;
        for (int v : a.vars) if (v && b.has(v)) ++shared;
        if (!shared) throw std::logic_error("non-incident parity nodes");
        bool flip = a.n + b.n - 2*shared == 4;
        if (flip) {
            int z = int(ends.size());
            ends.push_back(0);
            fresh.push(z);
            g.push(z);
            ++st.flips;
        }
        auto collect = [&](const Gate &x, const Gate &y, int i, int neighbor) {
            bool kept = false;
            for (int v : x.vars) if (v && !y.has(v)) {
                if (!flip || (!kept && (ends[v]^i) == neighbor)) { g.push(v); kept = true; }
                else fresh.push(v);
            }
        };
        collect(a,b,u,prev);
        collect(b,a,w,next);
        if (flip && (fresh.n != 3 || g.n != 3)) throw std::logic_error("broken parity cycle");
        t.replace(a,b,g,flip ? &fresh : nullptr);
        finished = !g.n && g.rhs;
        erase(u); erase(w);
        a = fresh; b = g;
        toggle(u); toggle(w);
        insert(u); insert(w);
        return flip;
    }

    void prove(Trace &t, Stats &st) {
        while (!dense.empty()) {
            while (!small.empty() && (pos[small.back()] < 0 || eq[small.back()].n == 3)) small.pop_back();
            if (!small.empty()) {
                int u = small.back();
                small.pop_back();
                merge(u,ends[eq[u].vars[0]]^u,-1,-1,t,st);
            } else {
                Row ring = cycle(dense.back());
                for (size_t i = 0; i+1 < ring.size(); ++i)
                    if (!merge(ring[i],ring[i+1],ring.back(),
                               i+2 < ring.size() ? ring[i+2] : -1,t,st)) break;
            }
            // An empty odd equation was just proved. A contraction may
            // split the component, leaving irrelevant components alive.
            if (finished) return;
        }
        throw std::logic_error("parity charge lost");
    }
    bool finished = false;
};
// Normalize signed coordinates. A sign change permutes both the truth
// points and their proof IDs. Gate rows must be sorted for linear_core.
ParityTable normalize(ParityTable p, int vars, int last) {
    const int d = int(p.vars.size());
    if (d < 1 || d > 8 || int(p.ids.size()) != (1 << d) || (p.rhs & ~1))
        throw std::invalid_argument("invalid projected parity table");
    int neg = 0;
    for (int j = 0; j < d; ++j) {
        int x = p.vars[j];
        if (!x || x < -vars || x > vars) throw std::invalid_argument("invalid parity literal");
        for (int i = 0; i < j; ++i)
            if (std::abs(p.vars[i]) == std::abs(x))
                throw std::invalid_argument("repeated parity variable");
        if (x < 0) neg |= 1 << j;
        p.vars[j] = std::abs(x);
    }
    Row ids = p.ids;
    for (int m = 0; m < (1 << d); ++m) {
        bool forbidden = __builtin_parity(unsigned(m)) != p.rhs;
        if (ids[m] < 0 || ids[m] > last || forbidden != (ids[m] != 0))
            throw std::invalid_argument("incomplete projected parity table");
        p.ids[m ^ neg] = ids[m];
    }
    p.rhs ^= __builtin_parity(unsigned(neg));
    return p;
}

Gate sorted_gate(const ParityTable &p) {
    Gate g;
    g.rhs = p.rhs;
    for (int v : p.vars) g.push(v);
    std::sort(g.vars.begin(), g.vars.begin()+g.n);
    for (int m = 0; m < (1 << g.n); ++m) {
        int index = 0;
        for (int i = 0; i < g.n; ++i)
            for (int j = 0; j < g.n; ++j)
                if (p.vars[i] == g.vars[j]) index |= ((m >> j) & 1) << i;
        g.ids[m] = p.ids[index];
    }
    return g;
}

// Replace a,b by z=a XOR b. For each shortened clause C, splitting on
// a needs two RUP additions. Under not-C and the chosen a, the definition
// forces b. The old truth table then supplies the conflicting clause.
void split_table(ParityTable p, Trace &t, std::vector<Gate> &eq) {
    while (p.vars.size() > 3) {
        Gate link;
        int z = int(t.value.size());
        t.value.push_back(0);
        link.push(z); link.push(p.vars[0]); link.push(p.vars[1]);
        t.define(link);
        eq.push_back(link);
        ParityTable shorter{{z},p.rhs,Row(p.ids.size()/2)};
        shorter.vars.insert(shorter.vars.end(),p.vars.begin()+2,p.vars.end());
        for (int m = 0; m < int(shorter.ids.size()); ++m) {
            if (__builtin_parity(unsigned(m)) == p.rhs) continue;
            Clause c;
            for (int i = 0; i < int(shorter.vars.size()); ++i)
                c.push((m >> i & 1) ? -shorter.vars[i] : shorter.vars[i]);
            for (int a : {0,1}) {
                int b = (m & 1) ^ a;
                int def = link.ids[(m & 1) | (a << 1) | ((b ^ 1) << 2)];
                int old = p.ids[((m & ~1) << 1) | a | (b << 1)];
                Row hints;
                if (a) hints.push_back(c.id);
                else c.push(p.vars[0]);
                hints.push_back(def);
                hints.push_back(old);
                c.id = ++t.id;
                t.line(c,hints);
                if (!a) --c.n;
            }
            shorter.ids[m] = c.id;
        }
        p = std::move(shorter);
    }
    eq.push_back(sorted_gate(p));
}
} // namespace

bool projected_parity(const std::vector<ParityTable> &tables, int vars, int prefix_last,
                      FILE *proof, bool lrat, Stats &st) {
    // The dry run must succeed before the caller writes any prefix.
    if (tables.empty() || tables.size() > 50000 || vars > 8000000 ||
        prefix_last < 0 || prefix_last > INT_MAX-1000000000) return false;
    Trace trace(proof,lrat,vars,prefix_last);
    std::vector<Gate> eq;
    for (const auto &p : tables)
        split_table(normalize(p,vars,prefix_last),trace,eq);
    st.projected = int(tables.size());
    st.gates = int(eq.size());
    st.split_steps = trace.id - prefix_last;
    int n = int(trace.value.size())-1;
    Contraction graph(std::move(eq),n);
    if (graph.odd_component()) {
        st.core_rows = int(graph.dense.size());
        if (proof) graph.prove(trace,st);
    } else {
        auto core = linear_core(graph.eq,n);
        if (core.empty()) return false;
        st.core_rows = int(core.size());
        if (proof) {
            pair_incidences(core,trace,st);
            Contraction paired(std::move(core),int(trace.value.size())-1);
            if (!paired.odd_component()) throw std::logic_error("lost projected parity dependency");
            paired.prove(trace,st);
        }
    }
    trace.flush();
    st.proof_steps = trace.id - prefix_last;
    return true;
}

bool parity_refutation(const Formula &p, FILE *proof, const Options &opt, Stats &st,
                       const BeginProof &begin) {
    if (p.vars > 1000000 || p.rows.size() > 1500000 || p.rows.size() < 2) return false;
    bool extended = opt.parity_core && p.rows.size() <= 100000;
    if (!extended) {
        size_t ternary = 0;
        for (const auto &c : p.rows) if (c.size() == 3) ++ternary;
        if (ternary < 4 || (p.rows.size() > 5000 && 2*ternary < p.rows.size())) return false;
    }
    Contraction graph(recover_graph(p),p.vars);
    if (!graph.odd_component()) {
        if (!extended && opt.unit_parity) {
            // Every recovered row uses distinct input IDs. Require the
            // entire input to consist of units and full ternary tables.
            size_t units=0, tables=0;
            for (const Gate &g:graph.eq) {
                if (g.n==1) ++units;
                if (g.n==3) ++tables;
            }
            extended=units && tables && units+4*tables==p.rows.size();
        }
        if (!extended) return false;
        auto core = linear_core(graph.eq,p.vars);
        if (core.empty()) return false;
        st.core_rows = int(core.size());
        st.graph = st.core_rows;
        if (!proof) return true;
        begin();
        Trace trace(proof,opt.lrat,p.vars,int(p.rows.size()));
        pair_incidences(core,trace,st);
        Contraction paired(std::move(core),int(trace.value.size())-1);
        if (!paired.odd_component()) throw std::logic_error("missing paired parity component");
        paired.prove(trace,st);
        trace.flush();
        st.proof_steps = trace.id - int(p.rows.size());
        return true;
    }
    st.graph = int(graph.dense.size());
    if (proof) {
        begin();
        Trace trace(proof,opt.lrat,p.vars,int(p.rows.size()));
        graph.prove(trace,st);
        trace.flush();
        st.proof_steps = trace.id - int(p.rows.size());
    }
    return true;
}
} // namespace atlas
