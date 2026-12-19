#include "domains.hpp"
#include "input.hpp"
#include "tables.hpp"

namespace atlas {
bool eligible(const Dimacs &src, const Options &opt) {
    return (opt.graph && src.vars <= 1000000 && src.clauses <= 1500000)
        || (opt.affine && src.vars <= 30000 && src.clauses <= 100000)
        || ((opt.hall || opt.guide || opt.match_phase) &&
                           src.vars <= 12000 && src.clauses <= 90000);
}

namespace {
// A choice clause may have just one option. In a nonuniform collection
// with disjoint variables, try treating every nonbinary clause as a row.
// Binary clauses touching other signed literals can safely be ignored.
// Accept a component as a slot only after checking every pair of members.
bool component_hall(const Formula &p, Stats &st, FILE *proof, bool lrat) {
    if (p.vars>30000 || p.rows.size()>250000) return false;
    Domains d;
    d.owner.assign(2*p.vars+2,-1);
    bool varied=false;
    for (const auto &row : p.rows) if (row.size()!=2) {
        if (row.empty() || row.size()>512 || d.rows.size()>=512) return false;
        if (!d.rows.empty() && row.size()!=d.rows.front().size()) varied=true;
        for (int x : row) {
            if (d.owner[slot(x)]>=0 || d.owner[slot(-x)]>=0 || ++d.cells>8192) return false;
            d.owner[slot(x)]=int(d.rows.size());
        }
        d.rows.push_back(row);
    }
    if (!varied) return false;
    Rows edges(d.owner.size());
    for (const auto &c : p.rows) if (c.size()==2) {
        int a=-c[0], b=-c[1];
        if (a==b || d.owner[slot(a)]<0 || d.owner[slot(b)]<0) continue;
        edges[slot(a)].push_back(b);
        edges[slot(b)].push_back(a);
    }
    Matching m(d);
    Row last(d.rows.size(),-1);
    for (const auto &row : d.rows) for (int x : row) {
        if (m.col[slot(x)]>=0) continue;
        int id=int(m.columns.size());
        m.col[slot(x)]=id;
        Row group{x};
        for (size_t i=0; i<group.size(); ++i) {
            int v=slot(group[i]), r=d.owner[v];
            if (last[r]==id) return false;
            last[r]=id;
            auto &adj=edges[v];
            std::sort(adj.begin(),adj.end());
            adj.erase(std::unique(adj.begin(),adj.end()),adj.end());
            for (int y : adj) if (m.col[slot(y)]<0) {
                m.col[slot(y)]=id;
                group.push_back(y);
            }
        }
        // In this simple undirected component full degree certifies a clique.
        for (int a : group) if (edges[slot(a)].size()+1!=group.size()) return false;
        m.columns.push_back(std::move(group));
    }
    if (!m.refute(proof,st,p,lrat,[]{})) return false;
    st.groups=int(d.rows.size());
    st.components=int(m.columns.size());
    return true;
}

// Interpret signed choices as edges. All clauses used as vertices must
// have explicit pair exclusions. This also admits binary choice rows.
bool incidence_hall(const Formula &p, const Domains &d, Stats &st, FILE *proof,
                    bool lrat, const BeginProof &begin) {
    if (d.pairs.empty()) return false;
    Rows rows, ends(d.owner.size());
    for (const auto &c : p.rows) {
        if (c.size()<2 || c.size()>16) continue;
        bool complete=true;
        for (size_t i=0; i<c.size() && complete; ++i)
            for (size_t j=0; j<i; ++j)
                if (std::abs(c[i])==std::abs(c[j]) || !d.conflict(c[i],c[j])) {
                    complete=false;
                    break;
                }
        if (!complete) continue;
        for (int l : c) ends[slot(l)].push_back(int(rows.size()));
        rows.push_back(c);
        if (rows.size()>4096) return false;
    }
    Row color(rows.size(),-1), column(rows.size(),-1);
    for (int root=0; root<int(rows.size()); ++root) {
        if (color[root]>=0) continue;
        Row q{root};
        color[root]=0;
        bool valid=true;
        for (size_t i=0; i<q.size(); ++i) {
            int v=q[i];
            Row neighbors;
            for (int x : rows[v]) {
                const auto &edge=ends[slot(x)];
                if (edge.size()!=2) { valid=false; continue; }
                int w=edge[0]^edge[1]^v;
                if (std::find(neighbors.begin(),neighbors.end(),w)!=neighbors.end()) valid=false;
                neighbors.push_back(w);
                if (color[w]<0) { color[w]=1-color[v]; q.push_back(w); }
                else if (color[w]==color[v]) valid=false;
            }
        }
        if (!valid || q.size()>512) continue;
        for (int side : {0,1}) {
            Domains chosen;
            chosen.owner.assign(d.owner.size(),-1);
            Matching matching(chosen);
            for (int i : q) if (color[i]!=side) {
                column[i]=int(matching.columns.size());
                matching.columns.push_back(rows[i]);
            }
            bool distinct=true;
            for (int i : q) if (color[i]==side) {
                for (int v : rows[i]) {
                    if (chosen.owner[slot(-v)]>=0) distinct=false;
                    chosen.owner[slot(v)]=int(chosen.rows.size());
                    const auto &edge=ends[slot(v)];
                    matching.col[slot(v)]=column[edge[0]^edge[1]^i];
                }
                chosen.rows.push_back(rows[i]);
            }
            if (distinct && matching.refute(proof,st,p,lrat,begin)) {
                st.incidence=st.hall;
                st.groups=int(chosen.rows.size());
                return true;
            }
        }
    }
    return false;
}
} // namespace

int scan(const Formula &p, Options &opt, Model &m, Stats &st, FILE *proof,
         Domains &domains, const BeginProof &begin) {
    ++st.scans;
    if (opt.graph && parity_refutation(p,proof,opt,st,begin)) return 20;
    if ((opt.graph || opt.affine) && opt.tables) {
        int result = table_scan(p,opt,m,st,proof,begin);
        if (result) return result;
    }
    if (opt.affine && affine_model(p,m,st,opt)) {
        st.affine = true;
        return 10;
    }
    if (!opt.hall && !opt.guide) return 0;
    domains.recover(p);
    st.groups = int(domains.rows.size());
    if (!opt.hall) return 0;
    if (Matching(domains).refute(proof,st,p,opt.lrat,begin)) return 20;
    if (domains.overlap && domains.candidates.size() < 2048 &&
        domains.candidates.front().size() != domains.candidates.back().size()) {
        Domains alternate = domains;
        alternate.select(true);
        if (Matching(alternate).refute(proof,st,p,opt.lrat,begin)) {
            st.groups = int(alternate.rows.size());
            return 20;
        }
    }
    if (opt.tables && incidence_hall(p,domains,st,proof,opt.lrat,begin)) return 20;
    return 0;
}

// Structural-only entry point. UNKNOWN leaves the output stream untouched.
// A model still needs the ordinary independent check in the caller.
int frontend(Dimacs &src, Options &opt, Model &m, Stats &st, FILE *proof) {
    if (src.large) return 0;
    bool regular=eligible(src,opt);
    if (!regular && (!opt.tables || !opt.hall || src.vars>1000000 ||
        src.clauses<=1500000 || src.clauses>10000000)) return 0;
    Arena arena;
    if (regular) arena.read(src);
    else {
        // Large packing candidates must start with a mix of units and
        // binary implications. Give unrelated inputs back after a sample.
        struct Skip {};
        int units=0, binary=0;
        try {
            src.read([&](int x){
                if (arena.literals.size()>=40000000) throw Skip{};
                arena.literals.push_back(x);
                if (x) return;
                auto w=arena.literals.size()-arena.offsets.back()-1;
                units+=w==1;
                binary+=w==2;
                arena.offsets.push_back(uint32_t(arena.literals.size()));
                if (arena.offsets.size()==513 && (units<16 || binary<128 ||
                        units+binary<500)) throw Skip{};
            });
        } catch (Skip &) { return 0; }
        return circle_hall(arena,src.vars,st,proof,opt.lrat)?20:0;
    }
    if (arena.empty) {
        st.empty = true;
        if (proof) {
            if (opt.lrat) std::fprintf(proof,"%d 0 %d 0\n",src.clauses+1,arena.empty);
            else std::fputs("0\n",proof);
        }
        return 20;
    }
    if (opt.hall && opt.tables && arena.ternary &&
        circle_hall(arena,src.vars,st,proof,opt.lrat)) return 20;
    if (opt.graph && opt.tables && tables::grouped_order(src.vars,arena,st,proof,opt.lrat)) return 20;
    Domains domains;
    auto formula = arena.unpack(src.vars);
    if (opt.hall && opt.tables && component_hall(formula,st,proof,opt.lrat)) return 20;
    if (opt.hall && opt.tables && formula.rows.size()>30000 &&
        clique_hall(formula,st,proof,opt.lrat)) return 20;
    if (opt.hall && opt.tables && modular_cover(formula,st,proof,opt.lrat)) return 20;
    if (opt.hall && opt.tables && projected_hall(formula,st,proof,opt.lrat)) return 20;
    opt.unit_parity = opt.tables && formula.vars<=8192 && formula.rows.size()<=100000;
    int result = scan(formula,opt,m,st,proof,domains,[]{});
    if (result || !opt.tables) return result;
    if (opt.hall && formula.rows.size()<=30000 &&
        clique_hall(formula,st,proof,opt.lrat)) return 20;
    if (opt.hall && lifted_hall(formula,st,proof,opt.lrat)) return 20;
    if (opt.hall && threshold_cover(formula,st,proof,opt.lrat)) return 20;
    if (opt.affine) {
        result=field_scan(formula,m,st,proof,opt.lrat);
        if (result) return result;
    }
    if (opt.graph && or_parity(formula,st,proof,opt.lrat)) return 20;
    if (opt.affine && mixed_model(formula,m,st)) return 10;
    return 0;
}
} // namespace atlas
