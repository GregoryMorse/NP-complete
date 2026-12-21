// Reconstruct XOR equations after substituting a disjunction for each bit.
// Each projected clause is derived from original IDs before parity elimination.
#include "atlas.hpp"
#include <array>
#include <map>
#include <stdexcept>

namespace atlas {
namespace {
struct Pair {
    int a, b, left=0, right=0, back=0;
};
struct Prefix {
    FILE *out;
    bool lrat;
    int id;
    int add(const Row &clause,const Row &hints) {
        ++id;
        if (out) {
            if (lrat) std::fprintf(out,"%d ",id);
            for (int l:clause) std::fprintf(out,"%d ",l);
            std::fputc('0',out);
            if (lrat) {
                for (int h:hints) std::fprintf(out," %d",h);
                std::fputs(" 0",out);
            }
            std::fputc('\n',out);
        }
        return id;
    }
};

struct OrLift {
    const Formula &p;
    std::vector<Pair> pairs;
    std::map<Row,int> original;
    std::map<std::array<int,3>,unsigned> tables;

    explicit OrLift(const Formula &p):p(p) {}

    bool recover() {
        // Literal signs need not be globally positive. A pair's two
        // positive occurrences in macro clauses are always simultaneous.
        Rows occurrences(2*p.vars+2);
        auto slot=[](int x){return 2*std::abs(x)+(x<0);};
        for (int i=0;i<int(p.rows.size());++i) {
            Row r=p.rows[i];
            std::sort(r.begin(),r.end());
            for (int x:r) occurrences[slot(x)].push_back(i);
            original.emplace(std::move(r),i+1);
        }
        std::map<Row,Row> classes;
        for (int v=1;v<=p.vars;++v) for (int l:{v,-v}) {
            auto &o=occurrences[slot(l)];
            if (!o.empty()) classes[std::move(o)].push_back(l);
        }
        Row owner(p.vars+1);
        for (const auto &[ids,ls]:classes) if (ls.size()==2) {
            int a=ls[0], b=ls[1];
            if (std::abs(a)==std::abs(b) || owner[std::abs(a)] || owner[std::abs(b)]) return false;
            pairs.push_back({a,b});
            for (int l:ls) owner[std::abs(l)] = l>0 ? int(pairs.size()) : -int(pairs.size());
        }
        if (pairs.size()<3) return false;
        for (const auto &row:p.rows) {
            Row reduced;
            for (int x:row) {
                int y=owner[std::abs(x)];
                if (!y) return false;
                reduced.push_back(x>0 ? y : -y);
            }
            std::sort(reduced.begin(),reduced.end(),[](int a,int b){return std::abs(a)<std::abs(b);});
            reduced.erase(std::unique(reduced.begin(),reduced.end()),reduced.end());
            if (reduced.size()!=3) return false;
            std::array<int,3> key{};
            int mask=0;
            for (int i=0;i<3;++i) {
                key[i]=std::abs(reduced[i])-1;
                if (i && key[i-1]==key[i]) return false;
                if (reduced[i]<0) mask |= 1<<i;
            }
            tables[key] |= 1u<<mask;
        }
        return tables.size()<=8192;
    }

    // To derive D or -z, first obtain D or -a and D or -b. Their
    // propagation under not-D conflicts with the definition -z or a or b.
    int derive(Prefix &t, const Row &negative, Row clause, Row source, Row hints) const {
        if (!negative.empty()) {
            int j=negative.back();
            Row rest(negative.begin(),negative.end()-1);
            const Pair &v=pairs[j];
            Row why;
            for (int l:{v.a,v.b}) {
                clause.push_back(-l);
                source.push_back(-l);
                int child=derive(t,rest,clause,source,hints);
                if (!child) return 0;
                why.push_back(child);
                clause.pop_back();
                source.pop_back();
            }
            why.push_back(v.back);
            // Both children have already collapsed every deeper pair.
            for (int k:rest) clause.push_back(-(p.vars+k+1));
            clause.push_back(-(p.vars+j+1));
            return t.add(clause,why);
        }
        std::sort(source.begin(),source.end());
        auto it=original.find(source);
        if (it==original.end()) return 0;
        if (hints.empty()) return it->second;
        hints.push_back(it->second);
        return t.add(clause,hints);
    }

    bool prove(FILE *out,bool lrat,Stats &st) {
        int start=int(p.rows.size());
        Prefix t{out,lrat,start};
        for (int j=0;j<int(pairs.size());++j) {
            Pair &v=pairs[j];
            int z=p.vars+j+1;
            v.left=t.add({z,-v.a},{});
            v.right=t.add({z,-v.b},{});
            v.back=t.add({-z,v.a,v.b},{-v.left,-v.right});
        }
        std::vector<ParityTable> projected;
        for (const auto &[key,bad]:tables) {
            if (bad!=0x69 && bad!=0x96) return false;
            ParityTable eq{{},bad==0x69,Row(8)};
            for (int j:key) eq.vars.push_back(p.vars+j+1);
            for (int m=0;m<8;++m) if (bad>>m&1) {
                Row neg,clause,source,hints;
                for (int i=0;i<3;++i) {
                    int j=key[i];
                    const Pair &v=pairs[j];
                    if (m>>i&1) neg.push_back(j);
                    else {
                        clause.push_back(p.vars+j+1);
                        source.insert(source.end(),{v.a,v.b});
                        hints.insert(hints.end(),{v.left,v.right});
                    }
                }
                // A missing expansion invalidates the plan even if the
                // collapsed sign table looks like a complete XOR.
                eq.ids[m]=derive(t,neg,clause,source,hints);
                if (!eq.ids[m]) return false;
            }
            projected.push_back(std::move(eq));
        }
        if (!projected_parity(projected,p.vars+int(pairs.size()),t.id,out,lrat,st)) return false;
        st.or_pairs=int(pairs.size());
        st.or_steps=t.id-start;
        st.proof_steps+=st.or_steps;
        return true;
    }
};
} // namespace

bool or_parity(const Formula &p, Stats &st, FILE *proof,bool lrat) {
    if (p.vars>20000 || p.rows.size()>100000 || p.rows.empty()) return false;
    bool long_clause=false;
    for (const auto &r:p.rows) {
        if (r.size()<3 || r.size()>6) return false;
        if (r.size()>3) long_clause=true;
    }
    if (!long_clause) return false;
    OrLift lift(p);
    Stats tail;
    if (!lift.recover() || !lift.prove(nullptr,lrat,tail)) return false;
    if (proof) {
        st.proof_ready(proof);
        tail=Stats{};
        if (!lift.prove(proof,lrat,tail)) throw std::logic_error("OR parity replay diverged");
    }
    tail.scans=st.scans;
    tail.screen_us=st.screen_us;
    st=tail;
    return true;
}
} // namespace atlas
