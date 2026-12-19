// Finite fields with checked models and bounded table-elimination proofs.
#include "implications.hpp"
#include <array>
#include <map>
#include <set>

namespace atlas {
namespace {
// Sparse echelon rows with the largest coordinate as pivot. Each entry
// stores (variable, nonzero coefficient), in ascending variable order.
using Term = std::pair<int,int>;
struct Line {
    std::vector<Term> terms;
    int rhs = 0;
};

struct Field {
    const int P;
    std::vector<Line> basis;
    int rank = 0, fuel = 4000000;
    explicit Field(int n,int p=2) : P(p),basis(n) {}

    bool insert(Line a) {
        while (!a.terms.empty()) {
            auto [v,k] = a.terms.back();
            const auto &b = basis[v];
            if (b.terms.empty()) {
                int inv=1;
                while ((inv*k)%P!=1) ++inv; // prime P, k nonzero
                for (auto &t : a.terms) t.second = (t.second*inv)%P;
                a.rhs = (a.rhs*inv)%P;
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
    Field field(p.vars);
    int units=0;
    for (const auto &row:p.rows) if (row.size()==1) {
        Line eq;
        eq.rhs=row[0]>0;
        eq.terms.emplace_back(std::abs(row[0])-1,1);
        if (!field.insert(std::move(eq))) return false;
        ++units;
    }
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
    bool pure=!partial && full && 4*full+units==int(p.rows.size()) && size_t(full)==groups.size();
    if (!pure && (!partial || p.vars-field.rank>12)) return false;
    Row bits(p.vars);
    Model candidate(p.vars+1);
    int trials = pure ? 1 : std::min(1<<(p.vars-field.rank),4000000/int(p.rows.size()+p.vars));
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

// A forbidden point stores its input clause ID. Row-local shuffling for
// p>3 need not be affine. Recover digit order by conjugating a translation:
// varying coordinate h from 0 to 1 induces a p-cycle on coordinate j
// when the remaining free coordinate l has the same completion.
struct Planes {
    const choices::Cells &c;
    choices::Implications *aux;
    int p;
    Row ids, owner, pos;
    Rows label;
    using Tables=std::map<Row,Row>;
    Tables db;
    int budget=3000000;

    Planes(const choices::Cells &c,int p,choices::Implications *aux=nullptr):c(c),aux(aux),p(p),owner(c.p.vars+1,-1),pos(owner.size()) {}

    int size(int n) {
        int result=1;
        while (n--) {
            if (result>150000/p) throw choices::Limit{};
            result*=p;
        }
        if ((budget-=result)<0) throw choices::Limit{};
        return result;
    }

    bool extract() {
        Row sign(owner.size());
        for (const auto &r:c.p.rows) if (r.size()>=3)
            for (int l:r) sign[std::abs(l)]=l>0 ? -1 : 1;
        for (int id:c.ids) if (int(c.row(id).size())==p) {
            for (int j=0;j<p;++j) {
                int v=std::abs(c.row(id)[j]);
                if (owner[v]>=0) return false;
                owner[v]=int(ids.size());
                pos[v]=j;
            }
            ids.push_back(id);
        }
        if (ids.empty() || (!aux && int(ids.size())*p!=c.p.vars)) return false;
        // The complementary binary row is also an input EO clause.
        if (p==2) for (int id=1;id<=int(c.p.rows.size());++id) {
            const auto &r=c.row(id);
            if (r.size()!=2) continue;
            int x=std::abs(r[0]), y=std::abs(r[1]), i=owner[x];
            if (i<0 || x==y || owner[y]!=i || r[0]*sign[x]<=0 ||
                c.row(ids[i])[pos[x]]!=-r[0] || c.row(ids[i])[pos[y]]!=-r[1]) continue;
            ids[i]=id;
            pos[x]=0; pos[y]=1;
        }
        for (int id=1;id<=int(c.p.rows.size());++id) {
            const auto &r=c.row(id);
            if (r.size()<3) continue;
            int first=owner[std::abs(r.front())];
            if (first<0) return false;
            if (id==ids[first]) continue;
            if (r.size()>4) return false;
            std::vector<Term> coords;
            for (int l:r) {
                int v=std::abs(l), i=owner[v];
                if (i<0 || c.row(ids[i])[pos[v]]!=-l) return false;
                coords.emplace_back(i,pos[v]);
            }
            std::sort(coords.begin(),coords.end());
            Row key;
            int index=0;
            for (auto [i,j]:coords) {
                if (!key.empty() && key.back()==i) return false;
                key.push_back(i);
                index=index*p+j;
            }
            auto &bad=db[key];
            if (bad.empty()) bad.resize(size(int(key.size())));
            bad[index]=id;
        }
        label.resize(ids.size());
        return !db.empty();
    }

    bool plane(const Row &key,const Row &bad,Line &eq) {
        const int n=int(key.size());
        if (int(std::count(bad.begin(),bad.end(),0))*p!=int(bad.size())) return false;
        Row stride(n,1);
        for (int j=n-1;j>0;--j) stride[j-1]=p*stride[j];
        for (int j=0;j<n;++j) {
            auto &digits=label[key[j]];
            if (!digits.empty()) continue;
            int h=(j+1)%n, l=(j+2)%n;
            Row pair[2]={Row(p,-1),Row(p,-1)};
            for (int b:{0,1}) for (int x=0;x<p;++x) for (int y=0;y<p;++y)
                if (!bad[x*stride[j]+b*stride[h]+y*stride[l]]) {
                    if (pair[b][y]>=0) return false;
                    pair[b][y]=x;
                }
            digits.assign(p,-1);
            int x=0;
            for (int d=0;d<p;++d) {
                if (x<0 || digits[x]>=0) return false;
                digits[x]=d;
                auto it=std::find(pair[0].begin(),pair[0].end(),x);
                if (it==pair[0].end()) return false;
                x=pair[1][it-pair[0].begin()];
            }
            if (x) return false;
        }
        // Normalize the last coefficient to one. The origin and unit
        // vectors determine all coefficients. Check every allowed tuple.
        Row f(n,-1);
        for (int t=0;t<int(bad.size());++t) if (!bad[t]) {
            int sum=0,which=n-1;
            for (int j=0;j<n-1;++j) {
                int d=label[key[j]][t/stride[j]%p];
                if (d) which=j;
                sum+=d;
            }
            if (sum<=1) f[which]=label[key.back()][t%p];
        }
        if (std::find(f.begin(),f.end(),-1)!=f.end()) return false;
        eq.rhs=f.back();
        for (int j=0;j<n;++j) {
            int a=j==n-1 ? 1 : (p+eq.rhs-f[j])%p;
            if (!a) return false;
            eq.terms.emplace_back(key[j],a);
        }
        for (int t=0;t<int(bad.size());++t) if (!bad[t]) {
            int s=0;
            for (int j=0;j<n;++j) s+=eq.terms[j].second*label[key[j]][t/stride[j]%p];
            if (s%p!=eq.rhs) return false;
        }
        return true;
    }

    // Independent certificate path. Eliminate a small-scope variable
    // by joining its incident forbidden tables. A projected point is
    // impossible iff every value has a blocker. Those p clause IDs and
    // the original choice clause are an exact RUP explanation.
    bool eliminate(choices::Trace &t) {
        Row values(ids.size());
        while (!db.empty()) {
            std::map<int,std::set<int>> scope;
            for (const auto &entry:db) for (int i:entry.first) {
                if ((budget-=int(entry.first.size()))<0) throw choices::Limit{};
                scope[i].insert(entry.first.begin(),entry.first.end());
            }
            auto best=std::min_element(scope.begin(),scope.end(),[](auto &a,auto &b) {
                return a.second.size()<b.second.size();
            });
            int v=best->first;
            best->second.erase(v);
            Row key(best->second.begin(),best->second.end());
            Tables incident;
            for (auto it=db.begin();it!=db.end();) {
                if (std::binary_search(it->first.begin(),it->first.end(),v))
                    incident.insert(db.extract(it++));
                else ++it;
            }
            Row &result=db[key];
            if (result.empty()) result.resize(size(int(key.size())));
            for (int index=0;index<int(result.size());++index) if (!result[index]) {
                int x=index;
                for (auto it=key.rbegin();it!=key.rend();++it) { values[*it]=x%p; x/=p; }
                Row hints;
                for (int a=0;a<p;++a) {
                    values[v]=a;
                    for (const auto &[vars,block]:incident) {
                        if ((budget-=int(vars.size()))<0) throw choices::Limit{};
                        int pos=0;
                        for (int i:vars) pos=pos*p+values[i];
                        if (block[pos]) { hints.push_back(block[pos]); break; }
                    }
                    if (int(hints.size())!=a+1) break;
                }
                if (int(hints.size())!=p) continue;
                hints.push_back(ids[v]);
                Row clause;
                for (int i:key) clause.push_back(-c.row(ids[i])[values[i]]);
                result[index]=t.add(std::move(clause),std::move(hints));
                if (key.empty()) return true;
            }
            if (std::none_of(result.begin(),result.end(),[](int id){return id;})) db.erase(key);
        }
        return false;
    }

    int solve(Model &m,Stats &st,FILE *proof,bool lrat) {
        if (!extract()) return 0;
        Field field(int(ids.size()),p);
        int tables=int(db.size());
        for (const auto &[key,bad]:db) {
            Line eq;
            bool full=std::count(bad.begin(),bad.end(),0)==0;
            if (!full && !plane(key,bad,eq)) return 0;
            if (full || !field.insert(std::move(eq))) {
                if (field.fuel<0) return 0;
                choices::Trace trace(c.p);
                if (!eliminate(trace) || !trace.finish(proof,lrat,st)) return 0;
                st.field=p; st.blocks=int(ids.size()); st.projected=tables;
                return 20;
            }
        }
        Row x(ids.size());
        if (!field.backfill(x)) return 0;
        Model candidate(c.p.vars+1);
        for (int i=0;i<int(ids.size());++i) for (int j=0;j<p;++j) {
            int l=c.row(ids[i])[j];
            int digit=label[i].empty()?j:label[i][j];
            candidate[std::abs(l)]=((x[i]==digit)==(l>0))?1:-1;
        }
        if (aux && !aux->complete(candidate)) return 0;
        if (!c.p.accepts(candidate)) return 0;
        st.field=p; st.rank=field.rank; st.projected=tables; st.blocks=int(ids.size());
        m.swap(candidate);
        return 10;
    }
};
} // namespace

int field_scan(const Formula &p,Model &m,Stats &st,FILE *proof,bool lrat,bool discover) {
    if (!p.vars || p.vars>32000 || p.rows.empty() || p.rows.size()>160000) return 0;
    int count[12]={};
    for (const auto &r:p.rows) {
        if (r.empty() || r.size()>11) return 0;
        ++count[r.size()];
    }
    if (p.vars<=8192 && !count[4] && (count[2] || count[3]+count[1]==int(p.rows.size()))
            && count[3]>=3 && shortened(p,m,st)) return 10;
    if (!count[2] || (count[3]+count[4]<2)) return 0;
    try {
        choices::Cells cells(p);
        if (!cells.ids.empty() && count[1] && count[3] && choices::propagate(cells,st,proof,lrat)) return 20;
        for (int prime:{2,3,5,7,11}) if (!cells.ids.empty() && count[prime]*prime>=p.vars) {
            int code=Planes(cells,prime).solve(m,st,proof,lrat);
            if (code) return code;
        }
        if (!discover || count[2]<3) return 0;
        // A primary bit occurs in a demand or forbidden tuple of width
        // at least three. Binary-only auxiliaries need no field labels.
        Row primary(p.vars+1);
        int bits=0;
        for (const auto &c:p.rows) if (c.size()>2) for (int x:c)
            if (!primary[std::abs(x)]++) ++bits;
        // A missing mutex can also follow through a different primary
        // variable, even when there are no binary-only auxiliaries.
        if (bits<6) return 0;
        choices::Implications facts(p);
        facts.build_binary();
        for (int prime:{2,3,5,7,11}) {
            if (bits%prime || count[prime]*prime<bits) continue;
            Row ids,used(p.vars+1);
            int recovered=0;
            for (int id=1;id<=int(p.rows.size());++id) {
                const auto &r=p.rows[id-1];
                if (int(r.size())!=prime ||
                    std::any_of(r.begin(),r.end(),[&](int x){
                        int v=std::abs(x);
                        return !primary[v] || used[v];
                    }) || !facts.amo(r)) continue;
                ids.push_back(id);
                for (int x:r) used[std::abs(x)]=1;
                for (int x:r) for (int y:r) if (x<y && !facts.excludes(x,y)) ++recovered;
            }
            if (int(ids.size())*prime!=bits || !recovered) continue;
            choices::Cells lifted(p,std::move(ids));
            int code=Planes(lifted,prime,&facts).solve(m,st,proof,lrat);
            if (code) {
                st.recovered=recovered;
                st.auxiliary=p.vars-bits;
                return code;
            }
        }
    } catch (const choices::Limit &) {}
    return 0;
}
} // namespace atlas
