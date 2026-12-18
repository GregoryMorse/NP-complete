// Model finders for small finite-field systems. Recognition may strengthen
// the input, so these paths can only publish a checked SAT witness.
#include "atlas.hpp"
#include <array>
#include <map>

namespace atlas {
namespace {
// Sparse echelon rows with the largest coordinate as pivot. Each entry
// stores (variable, nonzero coefficient), in ascending variable order.
using Term = std::pair<int,int>;
struct Line {
    std::vector<Term> terms;
    int rhs = 0;
};

template<int P> struct Field {
    std::vector<Line> basis;
    int rank = 0, fuel = 4000000;
    explicit Field(int n) : basis(n) {}

    bool insert(Line a) {
        while (!a.terms.empty()) {
            auto [v,k] = a.terms.back();
            const auto &b = basis[v];
            if (b.terms.empty()) {
                // In F2 and F3 every nonzero element is self-inverse.
                for (auto &t : a.terms) t.second = (t.second*k)%P;
                a.rhs = (a.rhs*k)%P;
                basis[v] = std::move(a);
                ++rank;
                return true;
            }
            fuel -= int(a.terms.size()+b.terms.size());
            if (fuel < 0) return false;
            Line c;
            c.rhs = (a.rhs+(P-k)*b.rhs)%P;
            auto i = a.terms.cbegin(), j = b.terms.cbegin();
            while (i!=a.terms.end() || j!=b.terms.end()) {
                int x = i==a.terms.end() ? j->first :
                        j==b.terms.end() ? i->first : std::min(i->first,j->first);
                int y = 0;
                if (i!=a.terms.end() && i->first==x) y += (i++)->second;
                if (j!=b.terms.end() && j->first==x) y += (P-k)*(j++)->second;
                if (y%P) c.terms.emplace_back(x,y%P);
            }
            a = std::move(c);
        }
        return !a.rhs;
    }

    bool backfill(Row &x) {
        for (int i=0; i<int(basis.size()); ++i) {
            const auto &a = basis[i];
            if (a.terms.empty()) continue;
            fuel -= int(a.terms.size());
            if (fuel<0) return false;
            x[i] = 0;
            int y = a.rhs;
            for (auto [j,c] : a.terms) y += (P-c)*x[j];
            x[i] = y%P;
        }
        return true;
    }
};

// A ternary XOR can lose a clause when a binary subsumes it. Guess
// the common forbidden parity even if only three signs remain. The
// original CNF, including every binary, is checked for each candidate.
bool shortened(const Formula &p, Model &m, Stats &st) {
    std::map<std::array<int,3>,unsigned> groups;
    for (const auto &row:p.rows) if (row.size()==3) {
        std::array<int,3> a{};
        std::copy(row.begin(),row.end(),a.begin());
        std::sort(a.begin(),a.end(),[](int x,int y){return std::abs(x)<std::abs(y);});
        unsigned mask=0;
        for (int j=0;j<3;++j) {
            if (a[j]<0) mask |= 1u<<j;
            a[j]=std::abs(a[j]);
        }
        if (a[0]!=a[1] && a[1]!=a[2]) groups[a] |= 1u<<mask;
    }
    Field<2> field(p.vars);
    int partial=0, full=0;
    for (const auto &[a,bad]:groups) {
        int n=__builtin_popcount(bad);
        if (n<3 || (bad&0x69 && bad&0x96)) continue;
        Line eq;
        eq.rhs = (bad&0x69)!=0;
        for (int x:a) eq.terms.emplace_back(x-1,1);
        if (!field.insert(std::move(eq))) return false;
        if (n==3) ++partial; else ++full;
    }
    if (!partial || p.vars-field.rank>12) return false;
    Row bits(p.vars);
    Model candidate(p.vars+1);
    int trials = std::min(1<<(p.vars-field.rank),4000000/int(p.rows.size()+p.vars));
    for (int t=0;t<trials;++t) {
        int mask=t;
        for (int i=0;i<p.vars;++i) if (field.basis[i].terms.empty()) {
            bits[i]=mask&1;
            mask>>=1;
        }
        if (!field.backfill(bits)) return false;
        for (int i=0;i<p.vars;++i) candidate[i+1]=bits[i] ? 1 : -1;
        if (!p.accepts(candidate)) continue;
        st.field=2; st.rank=field.rank; st.projected=full+partial;
        st.partial=partial; st.hypotheses=t+1;
        m.swap(candidate);
        return true;
    }
    return false;
}

// A four-coordinate affine plane over F3 has 27 points out of 81.
// Discover the plane from forbidden tuples. Permuting the three choices
// in any row just changes the affine coordinates.
bool ternary_domain(const Formula &p, Model &m, Stats &st) {
    Rows choices;
    Row owner(p.vars+1,-1), digit(p.vars+1);
    for (const auto &r:p.rows) if (r.size()==3) {
        for (int j=0;j<3;++j) {
            int v=std::abs(r[j]);
            if (owner[v]>=0) return false;
            owner[v]=int(choices.size());
            digit[v]=j;
        }
        choices.push_back(r);
    }
    if (choices.size()*3!=size_t(p.vars)) return false;
    std::map<std::array<int,4>,std::array<bool,81>> groups;
    for (const auto &row:p.rows) if (row.size()==4) {
        std::array<Term,4> cells{};
        for (int j=0;j<4;++j) {
            int v=std::abs(row[j]);
            if (choices[owner[v]][digit[v]]!=-row[j]) return false;
            cells[j]={owner[v],digit[v]};
        }
        std::sort(cells.begin(),cells.end());
        int index=0;
        std::array<int,4> key{};
        for (int j=3;j>=0;--j) {
            key[j]=cells[j].first;
            if (j<3 && key[j]==key[j+1]) return false;
            index=index*3+cells[j].second;
        }
        groups[key][index]=true;
    }
    if (groups.empty()) return false;
    Field<3> field(int(choices.size()));
    for (const auto &[vars,bad]:groups) {
        if (std::count(bad.begin(),bad.end(),true)!=54) return false;
        bool found=false;
        for (int mask=0;mask<8 && !found;++mask) {
            Line eq;
            for (int j=0;j<4;++j) eq.terms.emplace_back(vars[j],1+((mask<<1)>>j&1));
            int rhs=-1;
            for (int t=0;t<81;++t) if (!bad[t]) {
                int sum=0, x=t;
                for (const auto &a:eq.terms) { sum+=a.second*(x%3); x/=3; }
                if (rhs<0) rhs=sum%3;
                else if (rhs!=sum%3) { rhs=-1; break; }
            }
            if (rhs<0) continue;
            eq.rhs=rhs;
            if (!field.insert(std::move(eq))) return false;
            found=true;
        }
        if (!found) return false;
    }
    Row x(choices.size());
    if (!field.backfill(x)) return false;
    Model candidate(p.vars+1);
    for (int i=0;i<int(choices.size());++i) for (int j=0;j<3;++j) {
        int l=choices[i][j];
        candidate[std::abs(l)]=((x[i]==j)==(l>0))?1:-1;
    }
    if (!p.accepts(candidate)) return false;
    st.field=3; st.rank=field.rank; st.projected=int(groups.size()); st.blocks=int(x.size());
    m.swap(candidate);
    return true;
}
} // namespace

bool field_model(const Formula &p, Model &m, Stats &st) {
    if (!p.vars || p.vars>8192 || p.rows.empty() || p.rows.size()>100000) return false;
    int widths[5]={};
    for (const auto &r:p.rows) {
        if (r.empty() || r.size()>4) return false;
        ++widths[r.size()];
    }
    if (!widths[4] && widths[2] && widths[3]>=3)
        return shortened(p,m,st);
    if (widths[4]>=54 && widths[3]*3==p.vars)
        return ternary_domain(p,m,st);
    return false;
}
} // namespace atlas
