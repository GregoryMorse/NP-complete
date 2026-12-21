// Dense Hall certificates. All column exclusions and row IDs are
// verified before the first extension. Prefixes avoid repeated searches
// through the complete pairwise input during rectangle contraction.
#include "domains.hpp"
#include "stream.hpp"
#include <numeric>
#include <unordered_map>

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
            st.proof_ready(proof);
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

// A demand chooses a site, activating its guarded palette. Distinct
// demands cannot share a site, and active sites cannot share a colour.
// Carry the demand's binary address through both relations. One Hall
// rectangle on demand x colour suffices even for a non-square first stage.
namespace {
struct Activation {
    const Formula &p;
    Rows incident;
    std::unordered_map<uint64_t,int> binary;
    Rows first,second,bridge;
    Row demands,guard,guarded;
    Rows exclusions,other;
    int k=0,n=0;

    static int idx(int x) { return 2*std::abs(x)+(x<0); }
    static int pair(int a,int b) {
        if (a<b) std::swap(a,b);
        return a*(a-1)/2+b;
    }
    static uint64_t key(int x,int y) {
        if (x>y) std::swap(x,y);
        return (uint64_t(idx(x))<<32) | idx(y);
    }
    int lookup(int x,int y) const {
        auto it=binary.find(key(x,y));
        return it==binary.end()?0:it->second;
    }
    explicit Activation(const Formula &p):p(p),incident(2*p.vars+2) {}

    bool recover() {
        for (int id=1; id<=int(p.rows.size()); ++id) {
            const auto &c=p.rows[id-1];
            if (c.size()==2) {
                binary[key(c[0],c[1])]=id;
                for (int j:{0,1}) incident[idx(c[j])].push_back(c[1-j]);
            }
        }
        // Width four can be either a guarded 3-colour demand or a mutex.
        // Classify by binary incidence first, then verify every witness.
        Row occupied(p.vars+1);
        for (int id=1;id<=int(p.rows.size());++id) {
            const auto &c=p.rows[id-1];
            if (c.size()<4) continue;
            Row marked,free;
            for (int x:c) (incident[idx(-x)].empty()?free:marked).push_back(x);
            if (marked.size()==2 && c.size()==4) continue;
            for (int x:c) if (occupied[std::abs(x)]++) return false;
            if (marked.size()==c.size()) demands.push_back(id);
            else if (marked.size()==1) {
                guard.push_back(-marked[0]);
                guarded.push_back(id);
                second.push_back(std::move(free));
            } else return false;
        }
        k=int(demands.size());
        n=int(guard.size());
        if (k<4 || k>64 || n<k || n>256 ||
            int(binary.size())<n*k*(k+1)/2 ||
            int(p.rows.size())<(k-1)*n*(n-1)/2) return false;
        // RR179 plus the dense Hall tail. Cap proof work separately
        // from the demand and input bounds, before building the plan.
        const int64_t c=k-1;
        int b=0;
        while ((1<<b)<k) ++b;
        int64_t cost=n*k*b+2*n*c*b+k*c*(b+1)+c*k*(k-1)/2+n*k*c+n*k+k
                     +(11*c*c*c-6*c*c-2*c)/3;
        if (cost>1500000) return false;
        Row site(incident.size(),-1);
        for (int j=0;j<n;++j) {
            if (int(second[j].size())!=k-1) return false;
            site[idx(guard[j])]=j;
        }
        exclusions.resize(n);
        for (int id:demands) {
            const auto &c=p.rows[id-1];
            if (int(c.size())!=n) return false;
            Row row(n),links(n);
            for (int x:c) {
                int j=-1;
                for (int a:incident[idx(-x)]) if (site[idx(a)]>=0) {
                    if (j>=0) return false;
                    j=site[idx(a)];
                }
                if (j<0 || row[j]) return false;
                row[j]=x;
                links[j]=lookup(-x,guard[j]);
            }
            for (int j=0;j<n;++j) for (auto &old:first) {
                int e=lookup(-row[j],-old[j]);
                if (!e) return false;
                exclusions[j].push_back(e);
            }
            first.push_back(std::move(row));
            bridge.push_back(std::move(links));
        }
        return align();
    }

    // Decode each guarded mutex twice. Pairs touching site zero propose
    // the palette alignment. All pairs must then cover every colour.
    bool align() {
        Row owner(incident.size(),-1),colour(incident.size(),-1);
        for (int j=0;j<n;++j)
            for (int q:second[j]) owner[idx(q)]=j;
        for (int h=0;h<k-1;++h) colour[idx(second[0][h])]=h;
        other.assign(k-1,Row(n*(n-1)/2));
        for (int pass:{0,1}) {
            for (int id=1;id<=int(p.rows.size());++id) {
                const auto &c=p.rows[id-1];
                if (c.size()!=4) continue;
                int a=0,b=0;
                for (int x:c) if (owner[idx(-x)]>=0) {
                    if (!a) a=-x;
                    else if (!b) b=-x;
                    else { b=0; break; }
                }
                if (!b) continue;
                int i=owner[idx(a)],j=owner[idx(b)];
                if (i==j) continue;
                if (i>j) { std::swap(i,j); std::swap(a,b); }
                if (std::find(c.begin(),c.end(),-guard[i])==c.end() ||
                    std::find(c.begin(),c.end(),-guard[j])==c.end()) continue;
                int h=colour[idx(a)];
                if (!pass) {
                    if (i==0) colour[idx(b)]=h;
                } else if (h>=0 && colour[idx(b)]==h) other[h][pair(i,j)]=id;
            }
            if (!pass) for (auto &row:second) {
                Row aligned(k-1);
                for (int x:row) {
                    int h=colour[idx(x)];
                    if (h<0 || aligned[h]) return false;
                    aligned[h]=x;
                }
                row.swap(aligned);
            }
        }
        for (const auto &ids:other)
            if (std::find(ids.begin(),ids.end(),0)!=ids.end()) return false;
        return true;
    }

    void prove(Emit &t) const {
        int bits=0;
        while ((1<<bits)<k) ++bits;
        int c=k-1;
        Rows from(k,Row(n*bits)),to(c,Row(2*n*bits)),address(c,Row(bits));
        for (int b=0;b<bits;++b) {
            Row tag(n);
            for (int j=0;j<n;++j) {
                tag[j]=++t.vars;
                // Write the positive half before mentioning the negative
                // pivot. Each cross-bit RAT resolvent is an input mutex.
                for (int sign:{1,0}) for (int i=0;i<k;++i) if (((i>>b)&1)==sign) {
                    Row hints;
                    if (!sign) for (int v=0;v<k;++v) if ((v>>b)&1) {
                        hints.push_back(-from[v][j*bits+b]);
                        hints.push_back(exclusions[j][pair(i,v)]);
                    }
                    from[i][j*bits+b]=t.add({sign?tag[j]:-tag[j],-first[i][j]},hints);
                }
            }
            for (int h=0;h<c;++h) {
                int out=address[h][b]=++t.vars;
                // An active site using h copies its tag into h. The same
                // site gives a tautology. Every other site cites one quad.
                for (int sign:{1,0}) for (int j=0;j<n;++j) {
                    Row hints;
                    if (!sign) for (int l=0;l<n;++l) {
                        hints.push_back(-to[h][(n+l)*bits+b]);
                        if (j!=l) hints.push_back(other[h][pair(j,l)]);
                    }
                    to[h][(sign*n+j)*bits+b]=t.add({sign?out:-out,-guard[j],
                                                    -second[j][h],sign?-tag[j]:tag[j]},hints);
                }
            }
        }

        Rows y(k,Row(c)),mutex(c),unpack(k,Row(c*bits));
        Row alo;
        for (int i=0;i<k;++i) {
            Rows choices(n);
            for (int h=0;h<c;++h) {
                int z=y[i][h]=++t.vars;
                Row encode{z};
                for (int b=0;b<bits;++b)
                    encode.push_back(((i>>b)&1)?-address[h][b]:address[h][b]);
                int code=t.add(encode);
                for (int b=0;b<bits;++b)
                    unpack[i][h*bits+b]=t.add({-z,-encode[b+1]},{-code});
                for (int v=0;v<i;++v) {
                    int b=0;
                    while (!(((i^v)>>b)&1)) ++b;
                    mutex[h].push_back(t.add({-z,-y[v][h]},
                        {unpack[i][h*bits+b],unpack[v][h*bits+b]}));
                }
                for (int j=0;j<n;++j) {
                    Row hints{bridge[i][j]};
                    for (int b=0;b<bits;++b) {
                        hints.push_back(from[i][j*bits+b]);
                        hints.push_back(to[h][(((i>>b)&1)*n+j)*bits+b]);
                    }
                    hints.push_back(code);
                    choices[j].push_back(t.add({-first[i][j],-second[j][h],z},hints));
                }
            }
            Row hints;
            for (int j=0;j<n;++j) {
                Row row=y[i], ids{bridge[i][j]};
                row.push_back(-first[i][j]);
                ids.insert(ids.end(),choices[j].begin(),choices[j].end());
                ids.push_back(guarded[j]);
                hints.push_back(t.add(row,ids));
            }
            hints.push_back(demands[i]);
            alo.push_back(t.add(y[i],hints));
        }
        certify(t,y,alo,mutex);
    }
};
} // namespace

bool activation_hall(const Formula &p, Stats &st, FILE *proof, bool lrat) {
    // A fully populated 64 x 64 x 63 witness alone takes 260,256 clauses.
    if (p.vars>30000 || p.rows.size()>270000 || p.rows.size()<40) return false;
    int quads=0,wide=0,binaries=0;
    for (const auto &c:p.rows) {
        if (c.size()==4) ++quads;
        if (c.size()==2) ++binaries;
        if (c.size()>4) ++wide;
    }
    if (quads<18 || wide>304 || binaries<40 || (wide<4 && p.rows.size()>128)) return false;
    Activation a(p);
    a.binary.reserve(binaries);
    if (!a.recover()) return false;
    st.proof_ready(proof);
    Emit t{proof,lrat,int(p.rows.size()),p.vars,{}};
    a.prove(t);
    st.hall=st.activated=a.k;
    st.proof_steps=t.id-int(p.rows.size());
    return true;
}
} // namespace atlas
