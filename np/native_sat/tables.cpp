#include "tables.hpp"

#include <array>
#include <stdexcept>
#include <map>
#include <iterator>

namespace atlas::tables {
Blocks::Blocks(int n, const Index &index) : which(n+1,-1) {
    Rows incidence(n+1);
    for (int i=0; i<int(index.size()); ++i)
        for (int v : index[i].vars) incidence[v].push_back(i);
    std::map<Row,int> labels;
    for (int v=1; v<=n; ++v) if (!incidence[v].empty()) {
        auto [it, fresh] = labels.emplace(std::move(incidence[v]),int(vars.size()));
        if (fresh) vars.emplace_back();
        which[v] = it->second;
        vars[it->second].push_back(v);
    }
}

namespace {
Index collect(const Formula &p, Index &large) {
    // Use fixed-size keys while grouping. Incomplete tables are harmless.
    using Key = std::array<int,8>;
    std::map<Key,int> ids;
    Index small;
    for (int i=0; i<int(p.rows.size()); ++i) {
        const Row &c = p.rows[i];
        if (c.empty() || c.size()>8) continue;
        // The model and ordering passes use 64-bit masks. Only the direct
        // parity compiler consumes the larger tables, via their premise IDs.
        bool wide = c.size()>6;
        Index &index = wide ? large : small;
        Key vars{};
        for (size_t j=0; j<c.size(); ++j) vars[j] = std::abs(c[j]);
        std::sort(vars.begin(),vars.end());
        auto first = vars.end()-c.size();
        if (std::adjacent_find(first,vars.end())!=vars.end()) continue;
        if (wide && large.size()>=8192 && !ids.count(vars)) continue;
        auto [it, fresh] = ids.emplace(vars,int(index.size()));
        if (fresh) {
            if (index.size()>=75000) return {};
            index.push_back({Row(first,vars.end()),Row(1<<c.size())});
        }
        Table &t = index[it->second];
        int m=0;
        for (int x : c) if (x<0) m |= 1 << (std::find(first,vars.end(),-x)-first);
        t.ids[m] = i+1;
        if (!wide) t.bad |= uint64_t(1)<<m;
    }
    return small;
}

bool direct(const Formula &p, const Index &small, const Index &large, Stats &st, FILE *proof,
            bool lrat, const BeginProof &begin) {
    std::vector<ParityTable> eq;
    for (const Index *part : {&small,&large}) for (const Table &t : *part) {
        int n = int(t.ids.size());
        if (n<=64 && __builtin_popcountll(t.bad)<n/2) continue;
        for (int rhs : {0,1}) {
            Row ids(n);
            int found=0;
            for (int m=0; m<n; ++m) if (__builtin_parity(unsigned(m))!=rhs && t.ids[m]) {
                ids[m] = t.ids[m];
                ++found;
            }
            if (found!=n/2) continue;
            st.wide += t.vars.size()>3;
            eq.push_back({t.vars,rhs,std::move(ids)});
            if (eq.size()>50000) return false;
        }
    }
    if (!st.wide) return false;
    Stats tail;
    auto run = [&](FILE *f) {
        tail = Stats{};
        return projected_parity(eq,p.vars,int(p.rows.size()),f,lrat,tail);
    };
    if (!run(nullptr)) return false;
    if (proof) {
        begin();
        if (!run(proof)) throw std::logic_error("parity plan changed during emission");
    }
    st.graph = tail.core_rows;
    st.core_rows = tail.core_rows;
    st.gates = tail.gates;
    st.flips = tail.flips;
    st.split_steps = tail.split_steps;
    st.copy_steps = tail.copy_steps;
    st.copies = tail.copies;
    st.proof_steps = tail.proof_steps;
    return true;
}

// For each table f, infer f(x)=f(0) XOR sum_B g_B(x_B) by restricting
// all but one block to zero. Test the identity at every point, including
// the allowed ones. Shared blocks need the identical function everywhere.
struct Equation { Row vars; int rhs=0; };

bool factor(const Table &t, const Blocks &b, Row &one, std::vector<uint64_t> &known, Equation &eq) {
    eq.rhs = t.forbids(0);
    uint64_t predicted = 0;
    for (int v : t.vars) {
        int j = b.which[v];
        if (v!=b.vars[j][0]) continue;
        int mask=0;
        for (int x : b.vars[j])
            mask |= 1 << (std::find(t.vars.begin(),t.vars.end(),x)-t.vars.begin());
        uint64_t signature = 0;
        int witness = -1;
        for (int m=0; m<int(t.ids.size()); ++m) {
            int value = t.forbids(m & mask) ^ eq.rhs;
            predicted ^= uint64_t(value)<<m;
            if ((m & mask)==m && value) {
                int local=0, bit=1;
                for (int k=1; k<=mask; k<<=1) if (mask & k) {
                    if (m & k) local |= bit;
                    bit <<= 1;
                }
                signature |= uint64_t(1)<<local;
                witness = local;
            }
        }
        if (witness<0) return false;
        if (one[j]>=0 && known[j]!=signature) return false;
        one[j]=witness;
        known[j]=signature;
        eq.vars.push_back(j);
    }
    uint64_t all = t.ids.size()==64 ? ~uint64_t(0) : (uint64_t(1)<<t.ids.size())-1;
    return (predicted ^ (eq.rhs ? all : 0)) == t.bad;
}

bool model(const Formula &p, const Index &index, const Blocks &b, Model &m, Stats &st) {
    if (b.vars.empty() || b.vars.size()>8192) return false;
    Row one(b.vars.size(),-1);
    std::vector<uint64_t> known(b.vars.size());
    std::vector<Equation> basis(b.vars.size());
    size_t fuel = 4000000;
    for (const Table &t : index) {
        Equation eq;
        if (!factor(t,b,one,known,eq)) return false;
        while (!eq.vars.empty()) {
            auto &pivot = basis[eq.vars.back()];
            if (pivot.vars.empty()) break;
            size_t cost = eq.vars.size()+pivot.vars.size();
            if (cost>fuel) return false;
            fuel-=cost;
            eq.rhs ^= pivot.rhs;
            Row tmp;
            std::set_symmetric_difference(eq.vars.begin(),eq.vars.end(),
                    pivot.vars.begin(),pivot.vars.end(),std::back_inserter(tmp));
            eq.vars.swap(tmp);
        }
        if (!eq.vars.empty()) {
            int v = eq.vars.back();
            basis[v] = std::move(eq);
            ++st.rank;
        } else if (eq.rhs) return false;
    }
    Row bits(b.vars.size());
    Model proposal(p.vars+1,-1);
    for (size_t i=0; i<bits.size(); ++i) {
        int y = basis[i].rhs;
        for (int v : basis[i].vars) y ^= bits[v];
        bits[i] = y;
        for (size_t j=0; j<b.vars[i].size(); ++j)
            if (y && (one[i]>>j & 1)) proposal[b.vars[i][j]]=1;
    }
    if (!p.accepts(proposal)) return false;
    m.swap(proposal);
    return true;
}
} // namespace
} // namespace atlas::tables

namespace atlas {
int table_scan(const Formula &p, const Options &opt, Model &m, Stats &st,
               FILE *proof, const BeginProof &begin) {
    if (p.vars>50000 || p.rows.size()>600000 ||
        std::none_of(p.rows.begin(),p.rows.end(),[](const Row &c){
            return c.size()>=4 && c.size()<=8;
        })) return 0;
    tables::Index large;
    auto index = tables::collect(p,large);
    if (opt.graph && tables::direct(p,index,large,st,proof,opt.lrat,begin)) return 20;
    if (index.empty()) return 0;
    tables::Blocks b(p.vars,index);
    st.blocks = int(b.vars.size());
    if (opt.affine && tables::model(p,index,b,m,st)) {
        st.factored = true;
        return 10;
    }
    if (opt.graph && tables::ordering(p.vars,int(p.rows.size()),index,b,st,proof,opt.lrat,begin)) return 20;
    return 0;
}
} // namespace atlas
