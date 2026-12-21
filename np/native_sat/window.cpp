// Recover a clique of compressed choices from the flat DIMACS arena.
// Aligned cells can suffice directly. Otherwise try a circular packing
// certificate. Ordering proposes windows, binary paths certify every pair.
#include "domains.hpp"
#include "input.hpp"
#include "stream.hpp"
#include <numeric>

namespace atlas {
namespace {
struct View {
    const Arena &a;
    int n,m;
    int width(int id) const { return int(a.offsets[id]-a.offsets[id-1])-1; }
    const int *row(int id) const { return a.literals.data()+a.offsets[id-1]; }
    template<class Fn> void binary(Fn fn) const {
        for (int id=1;id<=m;++id) if (width(id)==2) {
            const int *r=row(id);
            if (std::abs(r[0])!=std::abs(r[1])) fn(r[0],r[1],id);
        }
    }
};

// Only original row literals matter. Never infer transitive exclusions
// from the clique. All k parallel exclusions must be present on each edge.
struct Aligned {
    View v;
    const Row &ids;
    int n,k;
    Row reasons,chosen;
    Rows adj;
    int fuel=1000000;
    Aligned(View v,const Row &ids,int k):v(v),ids(ids),n(int(ids.size())),k(k),
        reasons(n*n*k),adj(n) {}
    int &at(int i,int j,int c) { return reasons[(i*n+j)*k+c]; }
    bool build() {
        Row index(2*v.n+2,-1);
        for (int i=0;i<n;++i) for (int c=0;c<k;++c) {
            int s=slot(v.row(ids[i])[c]);
            if (index[s]!=-1 || index[s^1]!=-1) return false;
            index[s]=i*k+c;
        }
        v.binary([&](int a,int b,int id){
            int x=index[slot(-a)], y=index[slot(-b)];
            if (x>=0 && y>=0 && x%k==y%k)
                at(x/k,y/k,x%k)=at(y/k,x/k,x%k)=id;
        });
        for (int i=0;i<n;++i) for (int j=0;j<n;++j) if (i!=j) {
            int c=0;
            while (c<k && at(i,j,c)) ++c;
            if (c==k) adj[i].push_back(j);
        }
        return true;
    }
    bool pick(const Row &cand,int need) {
        if (!need) return true;
        for (int i=0;i+need<=int(cand.size());++i) {
            if ((fuel-=int(cand.size())+int(adj[cand[i]].size()))<0) return false;
            Row next;
            const auto &a=adj[cand[i]];
            std::set_intersection(cand.begin()+i+1,cand.end(),a.begin(),a.end(),
                                  std::back_inserter(next));
            chosen.push_back(cand[i]);
            if (pick(next,need-1)) return true;
            chosen.pop_back();
        }
        return false;
    }
    bool find(int need) {
        Row cand;
        for (int i=0;i<n;++i) if (int(adj[i].size())>=need-1) cand.push_back(i);
        fuel=1000000;
        return pick(cand,need);
    }
    void direct(Emit &t) {
        Row alo;
        Rows x,exclude(k);
        for (int i:chosen) {
            int id=ids[i];
            for (int j:chosen) {
                if (i==j) break;
                for (int c=0;c<k;++c) exclude[c].push_back(at(i,j,c));
            }
            alo.push_back(id);
            x.emplace_back(v.row(id),v.row(id)+k);
        }
        certify(t,x,alo,exclude);
    }
};

// Save an ordered slice of the implication forest for each exclusion.
// Paths shared by multiple targets appear only once in the hint list.
struct Paths {
    struct Arc { int dst,id; };
    std::vector<std::vector<Arc>> adj;
    Row seen,prev,id,used;
    int tick=0,stamp=0;
    int64_t fuel=120000000, hints=12000000;
    explicit Paths(int n):adj(n),seen(n),prev(n),id(n),used(n) {}
    bool reach(int x) {
        int start=slot(x);
        Row q{start};
        seen[start]=++tick;
        prev[start]=-1;
        for (size_t i=0;i<q.size();++i) {
            int u=q[i];
            if ((fuel-=int(adj[u].size())+1)<0) return false;
            for (auto [y,why]:adj[u]) if (seen[y]!=tick) {
                if (seen[y^1]==tick) return false;
                seen[y]=tick;
                prev[y]=u;
                id[y]=why;
                q.push_back(y);
            }
        }
        return true;
    }
    bool explain(const Row &leaves,int lo,int size,Row &out) {
        ++stamp;
        for (int r=lo;r<lo+size;++r) {
            int v=slot(-leaves[r]);
            if (seen[v]!=tick) return false;
            auto at=out.size();
            while (prev[v]!=-1 && used[v]!=stamp) {
                if (--hints<0) return false;
                used[v]=stamp;
                out.push_back(id[v]);
                v=prev[v];
            }
            std::reverse(out.begin()+at,out.end());
        }
        return true;
    }
};

struct Circle {
    View v;
    int k,n,bin=0,h=0,b=0;
    Rows leaves,expand,paths;
    explicit Circle(View v,int k,int n):v(v),k(k),n(n),leaves(k,Row(n)),expand(k) {}

    // Decode each root using only the implication u -> a OR b. The
    // widest rows supply an ordering on the leaves. They need no proof.
    bool recover(const Row &positions,const Row &roots) {
        Row pos(2*v.n+2,-1), rule(pos.size()),seen(v.n+1);
        for (int i=0;i<n;++i) for (auto r=v.row(positions[i]);*r;++r) {
            if (pos[slot(*r)]!=-1) return false;
            pos[slot(*r)]=i;
        }
        for (int id=1;id<=v.m;++id) if (v.width(id)==3)
            for (auto r=v.row(id);*r;++r) rule[slot(-*r)]=id;
        int widest=0;
        for (int i=0;i<k;++i) {
            int total=0;
            for (auto r=v.row(roots[i]);*r;++r) {
                int count=0;
                Row stack{*r};
                while (!stack.empty()) {
                    int x=stack.back();
                    stack.pop_back();
                    if (seen[std::abs(x)]++) return false;
                    int at=pos[slot(x)];
                    if (at>=0) {
                        if (leaves[i][at]) return false;
                        leaves[i][at]=x;
                        ++count;
                    } else {
                        int id=rule[slot(x)];
                        if (!id || int(expand[i].size())>=n) return false;
                        int old=int(stack.size());
                        for (auto p=v.row(id);*p;++p) if (*p!=-x) stack.push_back(*p);
                        if (int(stack.size())!=old+2) return false;
                        expand[i].push_back(id);
                    }
                }
                widest=std::max(widest,count);
                total+=count;
            }
            if (total!=n) return false;
            std::reverse(expand[i].begin(),expand[i].end());
            expand[i].push_back(roots[i]);
        }
        bin=std::gcd(n,widest);
        b=n/bin;
        h=widest/bin;
        // h adjacent bins fit one window. The k-2 remaining windows
        // cover all bins outside distance h of any fixed anchor.
        return (k-1)*h<b && b<k*h && h<=10 && b<=120 &&
               int64_t(k)*k*n*h<=1500000;
    }

    bool plan() {
        // Restrict the implication graph to the selected leaves and
        // their immediate neighbours. Omissions can only lose proofs.
        Row mark(v.n+1);
        for (auto &row:leaves) for (int x:row) mark[std::abs(x)]=2;
        v.binary([&](int x,int y,int){
            int &a=mark[std::abs(x)], &b=mark[std::abs(y)];
            if (a==2 && !b) b=1;
            if (b==2 && !a) a=1;
        });
        Paths tree(2*v.n+2);
        v.binary([&](int x,int y,int id){
            if (mark[std::abs(x)] && mark[std::abs(y)]) {
                tree.adj[slot(-x)].push_back({slot(y),id});
                tree.adj[slot(-y)].push_back({slot(x),id});
            }
        });
        for (int i=1;i<k;++i) for (int a=0;a<b;++a) for (int r=0;r<bin;++r) {
            if (!tree.reach(leaves[i][a*bin+r])) return false;
            for (int j=0;j<i;++j) for (int d=1-h;d<h;++d) {
                paths.emplace_back();
                if (!tree.explain(leaves[j],((a+d+b)%b)*bin,bin,paths.back())) return false;
            }
        }
        return true;
    }

    void prove(Emit &t) {
        using Grid=std::vector<std::vector<Disjunction>>;
        Grid cells(k,std::vector<Disjunction>(b)),window=cells;
        Row demand(k),mutex(k*k*b*(2*h-1));
        auto pair=[&](int i,int j,int a,int d)->int& {
            return mutex[((i*k+j)*b+a)*(2*h-1)+d+h-1];
        };
        size_t src=0;
        for (int i=0;i<k;++i) {
            Row row,hints;
            for (int a=0;a<b;++a) {
                Disjunction &cell=cells[i][a];
                auto it=leaves[i].begin()+a*bin;
                cell.define(t,Row(it,it+bin));
                row.push_back(cell.bit);
                hints.insert(hints.end(),cell.hits.begin(),cell.hits.end());
                Rows slice(i*(2*h-1));
                for (int r=0;r<bin;++r) for (int j=0;j<i;++j) for (int d=1-h;d<h;++d) {
                    const Disjunction &other=cells[j][(a+d+b)%b];
                    auto &why=paths[src++];
                    why.push_back(other.back);
                    slice[j*(2*h-1)+d+h-1].push_back(t.add({-it[r],-other.bit},why));
                }
                for (int j=0;j<i;++j) for (int d=1-h;d<h;++d) {
                    auto &why=slice[j*(2*h-1)+d+h-1];
                    why.push_back(cell.back);
                    pair(i,j,a,d)=t.add({-cell.bit,-cells[j][(a+d+b)%b].bit},why);
                }
            }
            hints.insert(hints.end(),expand[i].begin(),expand[i].end());
            demand[i]=t.add(row,hints);
        }

        // Reuse every window and its pairwise proof across the anchors.
        Rows exclusions(b);
        for (int s=0;s<b;++s) for (int i=1;i<k;++i) {
            Row members;
            for (int d=0;d<h;++d) members.push_back(cells[i][(s+d)%b].bit);
            window[i][s].define(t,members);
            for (int j=1;j<i;++j) {
                Row outer;
                for (int d=0;d<h;++d) {
                    Row inner;
                    for (int e=0;e<h;++e) inner.push_back(pair(i,j,(s+d)%b,e-d));
                    inner.push_back(window[j][s].back);
                    outer.push_back(t.add({-members[d],-window[j][s].bit},inner));
                }
                outer.push_back(window[i][s].back);
                exclusions[s].push_back(t.add({-window[i][s].bit,-window[j][s].bit},outer));
            }
        }
        Row dead;
        for (int s=0;s<b;++s) {
            int anchor=cells[0][s].bit;
            Rows rect(k-1),exclude;
            Row alo;
            for (int i=1;i<k;++i) {
                Row hints;
                for (int d=1-h;d<h;++d) hints.push_back(pair(i,0,(s+d+b)%b,-d));
                for (int r=1;r<=k-2;++r) {
                    int start=(s+r*h)%b;
                    auto &z=window[i][start];
                    rect[i-1].push_back(z.bit);
                    for (int j=0;j<h && r*h+j<=b-h;++j) hints.push_back(z.hits[j]);
                    if (i==1) exclude.push_back(exclusions[start]);
                }
                hints.push_back(demand[i]);
                Row goal=rect[i-1];
                goal.push_back(-anchor);
                alo.push_back(t.add(goal,hints));
            }
            dead.push_back(certify(t,rect,alo,exclude,anchor));
        }
        dead.push_back(demand[0]);
        t.add({},dead);
        t.flush();
    }
};
} // namespace

bool circle_hall(const Arena &arena,int vars,Stats &st,FILE *proof,bool lrat) {
    View v{arena,vars,int(arena.offsets.size())-1};
    int n=0;
    for (int id=1;id<=v.m;++id) n=std::max(n,v.width(id));
    if (n<7 || n>640) return false;
    Row positions;
    Rows bucket(21);
    for (int id=1;id<=v.m;++id) {
        int w=v.width(id);
        if (w==n) positions.push_back(id);
        if (w>=4 && w<=20 && w<n && int(bucket[w].size())<=n) bucket[w].push_back(id);
    }
    if (int(positions.size())!=n) return false;
    int fuel=2;
    for (int k=4;k<=20;++k) if (int(bucket[k].size())==n) {
        if (!fuel--) return false;
        Aligned g(v,bucket[k],k);
        if (!g.build()) continue;
        Emit t{proof,lrat,v.m,v.n,{}};
        if (g.find(k+1)) {
            st.proof_ready(proof);
            g.direct(t);
            st.hall=st.clique=k+1;
        } else {
            if (!g.find(k)) continue;
            Row roots;
            for (int i:g.chosen) roots.push_back(bucket[k][i]);
            Circle c(v,k,n);
            if (!c.recover(positions,roots) || !c.plan()) continue;
            st.proof_ready(proof);
            c.prove(t);
            st.anchors=c.b;
            st.clique=k;
            st.hall=k-1;
        }
        st.windows=k;
        st.proof_steps=t.id-v.m;
        return true;
    }
    return false;
}
} // namespace atlas
