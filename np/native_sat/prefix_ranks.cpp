// Exact-count automata with a deficient clique partition. All search
// happens on original literals and IDs, before committing any LRAT.
#include "input.hpp"
#include "rank_projection.hpp"
#include <chrono>

namespace atlas::ranks {
namespace {
struct State {
    int lit=0, layer=0, rank=0;
    int a=0,b=0;                    // controls incident to the state
    int child[2]={}, reverse[2]={};
    int stay=0,take=0,carry=0;      // original transition IDs
    bool touch(int v) {
        if (a==v || b==v) return true;
        if (!a) a=v;
        else if (!b) b=v;
        else return false;
        return true;
    }
};

struct Machine {
    const Arena &p;
    const int vars,m;
    int n=0,k=0,h=0,goal=0,first=0;
    int64_t steps=0;
    int excludedZero=0;
    Row triples,x,alo;
    Rows state,edge,mutex;
    std::vector<State> info;

    explicit Machine(const Arena &p,int vars):p(p),vars(vars),m(int(p.offsets.size())-1),
                                              info(vars+1) {}
    int width(int id) const { return int(p.offsets[id]-p.offsets[id-1])-1; }
    const int *row(int id) const { return &p.literals[p.offsets[id-1]]; }
    int low(int i) const { return std::max(0,k-n+i); }
    bool live(int i,int r) const { return low(i)<=r && r<=std::min(i,k); }
    const State &cell(int i,int r) const { return info[std::abs(state[i][r])]; }

    // Only proposals. In the complete bidirectional encoding, controls
    // after the first have balanced signed ternary counts. State bits
    // have strictly more occurrences of the negative state literal.
    bool recover() {
        Row pos(vars+1),neg(vars+1);
        triples.reserve(p.ternary);
        for (int id=1;id<=m;++id) if (width(id)==3) {
            triples.push_back(id);
            const int *c=row(id);
            for (int j=0;j<3;++j) ++(c[j]>0?pos[c[j]]:neg[-c[j]]);
        }
        int start=0;
        Row controls(vars+1);
        n=1;
        for (int i=1;i<=vars;++i) {
            if (pos[i]==neg[i]) {
                if (!pos[i]) continue;
                // A short final diagonal can balance at three occurrences
                // per sign. Resolve its polarity from the state ALO below.
                if (pos[i]==3) continue;
                if (pos[i]<6) return false;
                if (pos[i]==6) {
                    if (start) return false;
                    start=i;
                }
                controls[i]=1;
                ++n;
            } else info[i].lit=pos[i]<neg[i]?i:-i;
        }
        if (!start || n<5 || n>512) return false;
        for (int id:triples) {
            const int *c=row(id);
            if (controls[std::abs(c[0])] || controls[std::abs(c[1])] ||
                controls[std::abs(c[2])]) continue;
            for (int j=0;j<3;++j) {
                int w=std::abs(c[j]);
                if (!info[w].lit && pos[w]==3 && neg[w]==3) info[w].lit=c[j];
            }
        }
        Rows touched(vars+1);
        for (int id:triples) {
            const int *c=row(id);
            int j=0;
            while (j<3 && !controls[std::abs(c[j])]) ++j;
            if (j==3) continue; // a width-three state row
            int v=std::abs(c[j]);
            for (int t:{1,2}) {
                int w=std::abs(c[(j+t)%3]);
                if (!info[w].lit || !info[w].touch(v)) return false;
            }
        }
        for (int i=1;i<=vars;++i) if (info[i].lit) {
            if (!info[i].a) return false;
            touched[info[i].a].push_back(i);
            if (info[i].b) touched[info[i].b].push_back(i);
        }
        // Interior rows link adjacent controls. End rows have one owner.
        Row order(vars+1);
        x.resize(n+1);
        int v=start;
        for (int i=2;i<=n;++i) {
            if (!v || order[v]) return false;
            order[v]=i;
            x[i]=v;
            int next=0;
            for (int w:touched[v]) {
                int other=info[w].a^info[w].b^v;
                if (!other || order[other]==i-1) continue;
                if (order[other] || (next && next!=other)) return false;
                next=other;
            }
            v=next;
        }
        if (v) return false;
        Rows layers(n+1);
        for (auto &s:info) if (s.lit) {
            int a=order[s.a],b=order[s.b];
            if (a>b) std::swap(a,b);
            if (!a && (b==2 || b==n)) s.layer=b==2?1:n;
            else if (a && b==a+1) s.layer=a;
            else return false;
            layers[s.layer].push_back(s.lit);
        }
        k=int(layers[n].size())-1;
        if (k<3 || k>96 || 2*k>n+1) return false;
        for (int i=1;i<=n;++i) if (int(layers[i].size())!=std::min(i,k)+1) return false;

        // Record forward and reverse arcs by the signed control in
        // the clause. Resolve the two possible initial orientations.
        for (int id:triples) {
            const int *c=row(id);
            int j=0;
            while (j<3 && !controls[std::abs(c[j])]) ++j;
            if (j==3) continue;
            int i=order[std::abs(c[j])], sign=c[j]>0;
            int a=c[(j+1)%3],b=c[(j+2)%3];
            if (info[std::abs(a)].layer==i) std::swap(a,b);
            auto &u=info[std::abs(a)];
            auto &w=info[std::abs(b)];
            if (u.layer!=i-1 || w.layer!=i) return false;
            if (a==u.lit && b==-w.lit) {
                if (u.child[sign] && u.child[sign]!=w.lit) return false;
                u.child[sign]=w.lit;
                u.reverse[sign]=id;
            }
        }
        if (!orient(layers[1][0],layers[1][1]) &&
            !orient(layers[1][1],layers[1][0])) return false;
        for (int i=1;i<=n;++i) for (int j=0;j<int(state[i].size());++j)
            info[std::abs(state[i][j])].rank=j;
        // The diagonal is missing a same-count predecessor. Only
        // forward no-change arcs can justify its selection in general.
        for (int id:triples) {
            const int *c=row(id);
            for (int j=0;j<3;++j) {
                int i=order[std::abs(c[j])];
                if (!i || i>k || c[j]!=x[i]) continue;
                int a=c[(j+1)%3],b=c[(j+2)%3];
                if (info[std::abs(a)].layer==i) std::swap(a,b);
                auto &u=info[std::abs(a)];
                auto &w=info[std::abs(b)];
                if (-a==u.lit && b==w.lit && u.rank==w.rank) u.carry=id;
            }
        }
        return premises(order);
    }

    bool orient(int zero,int one) {
        state.assign(n+1,{});
        state[1]={zero,one};
        for (int i=2;i<=n;++i) {
            // The common child of ranks zero and one is rank one.
            auto &u=cell(i-1,0);
            auto &v=cell(i-1,1);
            bool pos=u.child[0]==v.child[1], neg=u.child[1]==v.child[0];
            if (pos==neg) return false;
            x[i]=pos?std::abs(x[i]):-std::abs(x[i]);
            auto &curr=state[i];
            curr.resize(std::min(i,k)+1);
            for (int j=0;j<int(state[i-1].size());++j) {
                const auto &s=cell(i-1,j);
                for (int step=0;step<=1 && j+step<=k;++step) {
                    int sign=pos^step;
                    int child=s.child[sign];
                    int &z=curr[j+step];
                    if (!child || (z && z!=child)) return false;
                    z=child;
                    auto &w=info[std::abs(z)];
                    (step?w.take:w.stay)=s.reverse[sign];
                }
            }
            Row test=curr;
            std::sort(test.begin(),test.end());
            if (std::adjacent_find(test.begin(),test.end())!=test.end()) return false;
        }
        return true;
    }

    static int pair(int a,int b) {
        if (a<b) std::swap(a,b);
        return a*(a-1)/2+b;
    }

    bool premises(Row &order) {
        // Find the signed selection at input one, the only control
        // without ternary transitions. It must be outside all layers.
        int z=state[1][0];
        for (int id=1;id<=m;++id) if (width(id)==2) {
            const int *c=row(id);
            if (c[0]!=z && c[1]!=z) continue;
            int y=c[0]==z?c[1]:c[0];
            if (!order[std::abs(y)] && !info[std::abs(y)].layer) {
                x[1]=y;
                first=id;
                break;
            }
        }
        if (!first) return false;
        order[std::abs(x[1])]=1;
        edge.assign(n+1,Row(n+1));
        alo.resize(k);
        mutex.resize(n+1);
        for (int i=1;i<=n;++i) {
            int r=int(state[i].size());
            mutex[i].resize(r*(r-1)/2);
        }
        Row mark(k+1);
        for (int id=1;id<=m;++id) {
            const int *c=row(id);
            int w=width(id);
            if (w==1 && *c==state[n][k]) goal=id;
            if (w==1 && *c==-state[k][0]) excludedZero=id;
            if (w<2) continue;
            const auto &a=info[std::abs(c[0])];
            if (w==2) {
                int i=order[std::abs(c[0])],j=order[std::abs(c[1])];
                if (i && j && i!=j && c[0]==-x[i] && c[1]==-x[j])
                    edge[i][j]=edge[j][i]=id;
                if (!a.layer) continue;
                const auto &b=info[std::abs(c[1])];
                if (a.layer==b.layer && a.rank!=b.rank && c[0]==-a.lit && c[1]==-b.lit)
                    mutex[a.layer][pair(a.rank,b.rank)]=id;
            }
            int i=a.layer;
            if (i && i<k && w==i+1 && c[0]==a.lit) {
                bool exact=true;
                for (int j=0;j<w;++j) {
                    const auto &b=info[std::abs(c[j])];
                    if (b.layer!=i || c[j]!=b.lit || mark[b.rank]==id) { exact=false; break; }
                    mark[b.rank]=id;
                }
                if (exact) alo[i]=id;
            }
        }
        if (!goal || (low(k) && !excludedZero)) return false;
        for (int i=1;i<=n;++i) {
            if (i<k && !alo[i]) return false;
            for (int t=low(i);t<=std::min(i,k);++t) {
                if (i<k && !cell(i,t).carry) return false;
                for (int r=low(i);r<t;++r) if (!mutex[i][pair(r,t)]) return false;
            }
        }
        return true;
    }

    Projection plan_;
    bool plan(Stats &st) {
        if (!plan_.prepare(edge,x,k,m,vars,st)) return false;
        h=plan_.h;
        const int p=h+1,d=plan_.d;
        steps=plan_.prefix+h*h*p/2+h*p+p+h+2*k*(n-k+1)+2*p+
              (11*h*h*h-6*h*h-2*h)/3+p*plan_.roles;
        for (int g=0;g<h;++g) {
            auto &slot=plan_.routes.slots[g];
            for (size_t a=0;a<slot.vertex.size();++a) {
                int i=slot.vertex[a],last=(p+d-1-plan_.side[g][a])/d;
                steps+=std::max(0,std::min(i,last)-std::max(1,low(i))+1);
            }
        }
        // Intermediate flags for conditional writers need one extra
        // implication per nonfinal side. The last side closes directly.
        if (d>1) for (int i=1;i<=n;++i) if (plan_.routes.demand[i])
            for (int t=std::max(1,low(i));t<=std::min(i,plan_.rank(p));++t)
                steps+=std::min(p,d*t)-d*(t-1)-1;
        if (steps>2000000) return false;
        plan_.report(st);
        return true;
    }

    int diagonal(Emit &out,int i) const {
        Row hints;
        // When n=2k-1, state (k,0) is already dead. Its negative
        // unit replaces the absent pairwise exclusion at that diagonal.
        if (low(i)) hints.push_back(excludedZero);
        for (int j=low(i);j<i;++j) hints.push_back(mutex[i][pair(i,j)]);
        if (i==1) hints.push_back(first);
        else {
            for (int j=0;j<i;++j) hints.push_back(cell(i-1,j).carry);
            hints.push_back(alo[i-1]);
        }
        return out.add({-state[i][i],x[i]},hints);
    }

    void prove(Emit &out) {
        if (plan_.prefix && !plan_.compile(edge,x,out)) throw std::logic_error("join changed");
        const auto &routes=plan_.routes;
        int p=h+1,d=plan_.d;
        Rows y(p,Row(h)), exclude(h);
        Projection::Writers writers(p+1,std::vector<std::vector<Projection::Writer>>(n+1));
        plan_.tag(out,y,exclude,writers,
                  [&](int i,int r){return live(i,r)?state[i][r]:0;},
                  [&](int i,int r,int s){return mutex[i][pair(r,s)];});
        // F[r] iff F[r-1] and some clique receives r. The reverse
        // direction has only tautological RAT resolvents.
        Row flag(p+1),expand(p+1),down(p+1);
        Rows up(p+1,Row(h));
        for (int r=1;r<=p;++r) {
            int f=flag[r]=++out.vars;
            Row hints;
            for (int g=0;g<h;++g) {
                Row def{f,-y[r-1][g]};
                if (r>1) def.push_back(-flag[r-1]);
                up[r][g]=out.add(def);
                hints.push_back(-up[r][g]);
            }
            if (r>1) down[r]=out.add({-f,flag[r-1]},hints);
            Row clause=y[r-1];
            clause.insert(clause.begin(),-f);
            expand[r]=out.add(clause,hints);
        }

        // Prove S[i,t] -> F[min(d*t,p)] once per live positive state.
        // On a stay, use the predecessor at t. On an increment, combine
        // its previous flag with the new writer (or keep the saturated flag).
        Row prev(k+1);
        for (int i=1;i<=n;++i) {
            Row next(k+1);
            for (int t=std::max(1,low(i));t<=std::min(i,k);++t) {
                const auto &s=cell(i,t);
                int last=std::min(d*t,p),f=flag[last];
                int select=t==i?diagonal(out,i):
                    out.add({-s.lit,x[i],f},{prev[t],s.stay});
                Row hints{select};
                if (t>1) {
                    hints.push_back(s.take);
                    hints.push_back(prev[t-1]);
                }
                for (int q=d*(t-1)+1;q<=last;++q) {
                    if (!routes.demand[i]) {
                        const auto &w=writers[q][i].at(0);
                        hints.push_back(w.id);
                        hints.push_back(up[q][w.slot]);
                    } else {
                        Row why;
                        for (auto w:writers[q][i]) {
                            why.push_back(up[q][w.slot]);
                            why.push_back(w.id);
                        }
                        why.push_back(routes.demand[i]);
                        if (q==last) hints.insert(hints.end(),why.begin(),why.end());
                        else {
                            Row advance{-s.lit,-x[i],flag[q]};
                            if (q>1) advance.push_back(-flag[q-1]);
                            hints.push_back(out.add(advance,why));
                        }
                    }
                }
                next[t]=out.add({-s.lit,f},hints);
            }
            prev.swap(next);
        }
        Row demand(p);
        int unit=out.add({flag[p]},{goal,prev[k]});
        for (int r=p;r>=1;--r) {
            demand[r-1]=out.add(y[r-1],{unit,expand[r]});
            if (r>1) unit=out.add({flag[r-1]},{unit,down[r]});
        }
        certify(out,y,demand,exclude);
    }
};
} // namespace
} // namespace atlas::ranks

namespace atlas {
bool prefix_ranks(const Arena &arena,int vars,Stats &st,FILE *proof,bool lrat) {
    if (vars<20 || vars>50000 || arena.ternary<2*vars || arena.ternary>7*vars ||
        arena.offsets.size()>1500001) return false;
    using Clock=std::chrono::steady_clock;
    auto start=Clock::now();
    ranks::Machine a(arena,vars);
    if (!a.recover()) return false;
    auto found=Clock::now();
    if (!a.plan(st)) return false;
    auto ready=Clock::now();
    st.layout_us=std::chrono::duration_cast<std::chrono::microseconds>(found-start).count();
    st.cover_us=std::chrono::duration_cast<std::chrono::microseconds>(ready-found).count();
    st.inputs=a.n;
    st.rank=a.k;
    st.columns=a.h;
    st.hall=a.h+1;
    st.prefix=true;
    st.proof_ready(proof);
    Emit out{proof,lrat,a.m,vars,{}};
    a.prove(out);
    st.proof_steps=out.id-a.m;
    if (st.proof_steps!=a.steps) throw std::logic_error("prefix count mismatch");
    return true;
}
} // namespace atlas
