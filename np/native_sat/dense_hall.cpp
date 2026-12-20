// Dense Hall certificates. All column exclusions and row IDs are
// verified before the first extension. Prefixes avoid repeated searches
// through the complete pairwise input during rectangle contraction.
#include "domains.hpp"
#include "stream.hpp"
#include <numeric>
#include <map>

namespace atlas {
namespace {
// For a column x[0..k], p[i] abbreviates x[0] OR ... OR x[i].
// mutex[i] forbids p[i-1] together with x[i]. No prefix at k is needed.
struct Column {
    Row x,p,mutex,back,up,carry;
    explicit Column(int k):x(k+1),p(k),mutex(k+1),back(k),up(k),carry(k) {}
    void extend(Emit &t,int i) {
        if (!i) { p[i]=x[i]; return; }
        p[i]=++t.vars;
        back[i]=t.add({-p[i],p[i-1],x[i]});
        up[i]=t.add({p[i],-x[i]},{-back[i]});
        carry[i]=t.add({p[i],-p[i-1]},{-back[i]});
    }
    // c=x[k]. Earlier prefixes also exclude c, with two hints apiece.
    Row exclude_last(Emit &t,int k) const {
        Row ids(k);
        ids[k-1]=mutex[k];
        for (int i=k-2;i>=0;--i)
            ids[i]=t.add({-x[k],-p[i]},{carry[i+1],ids[i+1]});
        return ids;
    }
};

// Eliminate row and column k. y_i = a_i OR (b_i AND c), where
// a_i=x[i,j], b_i=x[i,k-1], c=x[k,j]. For each new prefix Q_i retain
// Q_i -> A_i OR B_i and Q_i -> A_i OR c. These two summaries are all
// that the next mutex needs, even at the bottom of a large rectangle.
Column reduce(Emit &t,int k,const Column &a,const Column &b,Rows &forward) {
    Column y(k-1);
    auto disjoint=a.exclude_last(t,k);
    int c=a.x[k], ab=0, ac=0;
    for (int i=0;i<k;++i) {
        int v=y.x[i]=++t.vars;
        int pos=t.add({v,-a.x[i]});
        int alt=t.add({v,-b.x[i],-c});
        forward[i].push_back(pos);
        forward[i].push_back(alt);
        if (i) {
            // RAT on -v. Only pos and alt have a positive v so far.
            y.mutex[i]=t.add({-v,-y.p[i-1]},{
                -pos,a.mutex[i],a.up[i],disjoint[i],ac,
                -alt,b.mutex[i],disjoint[i-1],ab});
        }
        if (i==k-1) break;
        int rab=t.add({-v,a.x[i],b.x[i]},{-pos,-alt});
        int rac=t.add({-v,a.x[i],c},{-pos,-alt});
        y.extend(t,i);
        if (!i) { ab=rab; ac=rac; continue; }
        ab=t.add({-y.p[i],a.p[i],b.p[i]},
                 {a.up[i],b.up[i],rab,a.carry[i],b.carry[i],ab,y.back[i]});
        ac=t.add({-y.p[i],a.p[i],c},
                 {a.up[i],rac,a.carry[i],ac,y.back[i]});
    }
    return y;
}

} // namespace

int certify(Emit &t,const CertifiedChoices &choices,int assumption) {
    const Rows &x=choices.cells;
    int n=int(x[0].size());
    Row alo;
    for (int i=0;i<=n;++i) alo.push_back(choices.row_alo(i));
    std::vector<Column> columns;
    for (int j=0;j<n;++j) {
        Column a(n);
        for (int i=0;i<=n;++i) {
            a.x[i]=x[i][j];
            if (i<n) a.extend(t,i);
            if (!i) continue;
            if (i==1) a.mutex[i]=choices.slot_mutex(i,0,j);
            else {
                Row hints;
                for (int r=0;r<i;++r) hints.push_back(choices.slot_mutex(i,r,j));
                for (int r=1;r<i;++r) hints.push_back(a.back[r]);
                a.mutex[i]=t.add({-a.x[i],-a.p[i-1]},hints);
            }
        }
        columns.push_back(std::move(a));
    }
    for (int k=n;k>1;--k) {
        Rows forward(k);
        std::vector<Column> next;
        const auto &last=columns.back();
        auto neg=last.exclude_last(t,k);
        for (int j=0;j<k-1;++j)
            next.push_back(reduce(t,k,columns[j],last,forward));
        for (int i=0;i<k;++i) {
            Row goal,hints;
            for (const auto &col:next) goal.push_back(col.x[i]);
            for (int j=0;j<k-1;++j) hints.push_back(forward[i][2*j]);
            hints.push_back(alo[i]);
            for (int j=0;j<k-1;++j) hints.push_back(forward[i][2*j+1]);
            if (i) hints.push_back(last.up[i]);
            hints.push_back(neg[i]);
            hints.push_back(alo[k]);
            if (assumption) goal.push_back(-assumption);
            alo[i]=t.add(goal,hints);
        }
        columns.swap(next);
    }
    int last=t.add(assumption?Row{-assumption}:Row{},{alo[0],alo[1],columns[0].mutex[1]});
    if (!assumption) t.flush();
    return last;
}

namespace {
// A directed entry stores one excluded alternative of a target row.
// A missing or ambiguous match may hide a clique. Emission requires
// every individual aligned pair to have an original binary clause.
struct Edge { int lit=0,id=0; };
struct Graph {
    const Formula &p;
    const Row &ids;
    int n,k;
    Row owner;
    std::vector<Edge> match;
    Rows adj;
    int64_t work=5000000;

    const Row &row(int i) const { return p.rows[ids[i]-1]; }
    Graph(const Formula &p,const Row &ids,int k):p(p),ids(ids),n(int(ids.size())),k(k),
        owner(p.vars+1,-1),match(size_t(n)*k*n),adj(n) {}
    int index(int x) const {
        int v=owner[std::abs(x)];
        return v>=0 && row(v/k)[v%k]==x ? v : -1;
    }
    Edge edge(int x,int i) const { return match[size_t(index(x))*n+i]; }
    bool build() {
        for (int i=0;i<n;++i) for (int j=0;j<k;++j) {
            int v=std::abs(row(i)[j]);
            if (owner[v]!=-1) return false;
            owner[v]=i*k+j;
        }
        Row count(n*n);
        for (int id=1;id<=int(p.rows.size());++id) {
            const Row &cl=p.rows[id-1];
            if (cl.size()!=2) continue;
            int x=index(-cl[0]),y=index(-cl[1]);
            if (x<0 || y<0 || x/k==y/k) continue;
            for (int side:{0,1}) {
                auto &e=match[size_t(x)*n+y/k];
                if (!e.id) { e={-cl[1-side],id}; ++count[x/k*n+y/k]; }
                std::swap(x,y);
            }
        }
        for (int i=0;i<n;++i) for (int j=0;j<n;++j)
            if (count[i*n+j]==k && count[j*n+i]==k) adj[i].push_back(j);
        return true;
    }

    bool try_root(int start,Stats &st,FILE *proof,bool lrat,const BeginProof &begin) {
        Row cand=adj[start], alo{ids[start]};
        Rows x{row(start)}, exclude(k);
        while (int(x.size())<=k) {
            if (int(cand.size()+x.size())<=k) return false;
            // Prefer a high-degree row, then check its exact column
            // correspondence against every earlier member of the clique.
            int v=*std::max_element(cand.begin(),cand.end(),[&](int a,int b){
                return adj[a].size()<adj[b].size();
            });
            cand.erase(std::find(cand.begin(),cand.end(),v));
            if ((work-=int64_t(k)*int(x.size())+int(cand.size()))<0) return false;
            Row fresh(k), seen(k);
            bool ok=true;
            for (int j=0;j<k;++j) {
                int y=fresh[j]=edge(x[0][j],v).lit;
                if (!y || seen[index(y)%k]++) { ok=false; break; }
                for (const Row &old:x) if (edge(old[j],v).lit!=y) { ok=false; break; }
                if (!ok) break;
            }
            if (!ok) continue;
            for (int j=0;j<k;++j) for (const Row &old:x)
                exclude[j].push_back(edge(old[j],v).id);
            x.push_back(std::move(fresh));
            alo.push_back(ids[v]);
            Row residual;
            std::set_intersection(cand.begin(),cand.end(),adj[v].begin(),adj[v].end(),
                                  std::back_inserter(residual));
            cand.swap(residual);
        }
        st.clique=st.hall=k+1;
        if (proof) {
            if (begin) begin();
            int first=int(p.rows.size());
            Emit t{proof,lrat,first,p.vars,{}};
            certify(t,x,alo,exclude);
            st.proof_steps=t.id-first;
        }
        return true;
    }
};
} // namespace

bool clique_hall(const Formula &p,Stats &st,FILE *proof,bool lrat,const BeginProof &begin) {
    if (p.vars>100000 || p.rows.size()>1500000) return false;
    Rows rows(81);
    int binary=0;
    for (int id=1;id<=int(p.rows.size());++id) {
        size_t k=p.rows[id-1].size();
        if (k==2) ++binary;
        if (k>=3 && k<=80) rows[k].push_back(id);
    }
    // Graph::build indexes the input once per viable width.
    size_t scan_budget=8000000;
    for (int k=3;k<=80;++k) {
        int n=int(rows[k].size());
        if (n<=k || n>1600 || int64_t(n)*n*k>25000000 || binary<k*k*(k+1)/2) continue;
        if (p.rows.size()>scan_budget) break;
        scan_budget-=p.rows.size();
        Graph graph(p,rows[k],k);
        if (!graph.build()) continue;
        Row order(n);
        std::iota(order.begin(),order.end(),0);
        std::stable_sort(order.begin(),order.end(),[&](int a,int b){
            return graph.adj[a].size()>graph.adj[b].size();
        });
        for (int i:order) {
            if (graph.work<0 || int(graph.adj[i].size())<k) break;
            if (graph.try_root(i,st,proof,lrat,begin)) return true;
        }
    }
    return false;
}

// A square assignment activates every one of its columns. If each
// activated column itself needs one of k-1 mutually exclusive choices,
// compose k guarded Hall certificates and a final unguarded one.
namespace {
struct Activation {
    const Formula &p;
    Rows incident;
    std::map<std::pair<int,int>,int> binary;
    Rows first,second,bridge;
    Row demands,guard,guarded;
    Rows exclusions,other;
    int k=0;

    static int idx(int x) { return 2*std::abs(x)+(x<0); }
    int lookup(int x,int y) const {
        auto it=binary.find(std::minmax(x,y));
        return it==binary.end()?0:it->second;
    }
    explicit Activation(const Formula &p):p(p),incident(2*p.vars+2) {}

    bool recover() {
        for (int id=1; id<=int(p.rows.size()); ++id) {
            const auto &c=p.rows[id-1];
            if (c.size()==2) {
                binary[std::minmax(c[0],c[1])]=id;
                for (int j:{0,1}) incident[idx(c[j])].push_back(c[1-j]);
            } else if (c.size()>4) {
                if (!k) k=int(c.size());
                if (k>24 || int(c.size())!=k) return false;
            }
        }
        if (!k || binary.size()<size_t(k*k*(k+1)/2)) return false;
        Row occupied(p.vars+1);
        for (int id=1;id<=int(p.rows.size());++id) {
            const auto &c=p.rows[id-1];
            if (int(c.size())!=k) continue;
            Row marked,free;
            for (int x:c) {
                if (occupied[std::abs(x)]++) return false;
                (incident[idx(-x)].empty()?free:marked).push_back(x);
            }
            if (int(marked.size())==k) demands.push_back(id);
            else if (marked.size()==1) {
                guard.push_back(-marked[0]);
                guarded.push_back(id);
                second.push_back(std::move(free));
            } else return false;
        }
        if (int(demands.size())!=k || int(guard.size())!=k) return false;
        exclusions.resize(k);
        for (int id:demands) {
            Row row,links;
            for (int g:guard) {
                auto &c=p.rows[id-1];
                auto it=std::find_if(c.begin(),c.end(),[&](int x){return lookup(-x,g);});
                if (it==c.end() || std::find(row.begin(),row.end(),*it)!=row.end()) return false;
                row.push_back(*it);
                links.push_back(lookup(-*it,g));
            }
            for (int j=0;j<k;++j) for (auto &old:first) {
                int e=lookup(-row[j],-old[j]);
                if (!e) return false;
                exclusions[j].push_back(e);
            }
            first.push_back(std::move(row));
            bridge.push_back(std::move(links));
        }
        // Match the second-stage slots to row zero. Check all earlier
        // rows too. Each accepted mutex must cite the exact four literals.
        std::map<Row,int> quads;
        for (int id=1;id<=int(p.rows.size());++id) if (p.rows[id-1].size()==4) {
            Row key=p.rows[id-1];
            std::sort(key.begin(),key.end());
            quads.emplace(key,id);
        }
        other.resize(k-1);
        for (int i=1;i<k;++i) {
            Row aligned;
            for (int h=0;h<k-1;++h) {
                for (int x:second[i]) {
                    Row key{-guard[0],-guard[i],-second[0][h],-x};
                    std::sort(key.begin(),key.end());
                    if (quads.count(key)) { aligned.push_back(x); break; }
                }
                if (int(aligned.size())!=h+1 ||
                    std::count(aligned.begin(),aligned.end(),aligned.back())!=1) return false;
                for (int j=0;j<i;++j) {
                    Row key{-guard[j],-guard[i],-second[j][h],-aligned.back()};
                    std::sort(key.begin(),key.end());
                    auto it=quads.find(key);
                    if (it==quads.end()) return false;
                    other[h].push_back(it->second);
                }
            }
            second[i]=std::move(aligned);
        }
        return true;
    }

    void prove(Emit &t) {
        Row unit,alo;
        for (int g=0;g<k;++g) {
            Rows cells=first, mutex=exclusions;
            mutex.erase(mutex.begin()+g);
            Row ids;
            for (int i=0;i<k;++i) {
                cells[i].erase(cells[i].begin()+g);
                Row c=cells[i];
                c.push_back(guard[g]);
                ids.push_back(t.add(c,{bridge[i][g],demands[i]}));
            }
            unit.push_back(certify(t,cells,ids,mutex,-guard[g]));
            alo.push_back(t.add(second[g],{unit[g],guarded[g]}));
        }
        for (int h=0;h<k-1;++h) for (int i=1;i<k;++i) for (int j=0;j<i;++j) {
            auto &id=other[h][i*(i-1)/2+j];
            id=t.add({-second[i][h],-second[j][h]},{unit[i],unit[j],id});
        }
        certify(t,second,alo,other);
    }
};
} // namespace

bool activation_hall(const Formula &p, Stats &st, FILE *proof, bool lrat) {
    if (p.vars>10000 || p.rows.size()>32000 || p.rows.size()<100) return false;
    int quads=0;
    for (const auto &c:p.rows) quads+=c.size()==4;
    if (quads<40) return false;
    Activation a(p);
    if (!a.recover()) return false;
    Emit t{proof,lrat,int(p.rows.size()),p.vars,{}};
    a.prove(t);
    st.hall=st.activated=a.k;
    st.proof_steps=t.id-int(p.rows.size());
    return true;
}
} // namespace atlas
