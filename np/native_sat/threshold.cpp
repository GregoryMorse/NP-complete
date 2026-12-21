// A bounded division cut. If each input can meet at most d demands,
// selecting at most u inputs can meet at most d*u demands. A one-way
// sequential threshold counter supplies u mutually exclusive ranks.
// Combine rank with occurrence number and certify the resulting Hall core.
#include "domains.hpp"
#include "rank_projection.hpp"

namespace atlas {
namespace {
struct Term { int lit,id; };
struct Flag { int lit,step,carry; };
struct Rank { int bit,take,prev,stop; };

struct Chain {
    const Formula &p;
    const Row &demand;
    int d=0,limit=0;
    Row inputs,choice,used,ordered,overflow;
    std::vector<std::vector<Term>> out;
    Rows trios;
    std::vector<std::vector<Flag>> flags;
    Chain(const Formula &p,const Row &ids):p(p),demand(ids),choice(p.vars+1),
        out(2*p.vars+2),trios(p.vars+1) {}

    bool index(bool omissions=false,const Row &isolated={}) {
        Row freq(choice.size()),last(choice.size());
        for (int id:demand) for (int x:p.rows[id-1]) {
            int v=std::abs(x);
            if (last[v]==id) return false;
            last[v]=id;
            if (!choice[v]) { choice[v]=x; inputs.push_back(x); }
            else if (choice[v]!=x) return false;
            d=std::max(d,++freq[v]);
        }
        if (!d) return false;
        for (int x:isolated) {
            int v=std::abs(x);
            if (choice[v] && choice[v]!=x) return false;
            if (!choice[v]) { inputs.push_back(x); choice[v]=x; }
        }
        limit=(int(demand.size())-1)/d;
        if (omissions) {
            if (inputs.size()>160) return false;
        } else if (d<2 || limit<2 || limit>24 || d*limit>48 ||
                   inputs.size()>100 || int(inputs.size())<=limit) return false;
        for (int id=1;id<=int(p.rows.size());++id) {
            const Row &r=p.rows[id-1];
            if (r.size()==2 && std::abs(r[0])!=std::abs(r[1])) {
                for (int a:{0,1}) if (!choice[std::abs(r[1-a])])
                    out[slot(-r[a])].push_back({r[1-a],id});
            } else if (r.size()==3) {
                for (int x:r) if (choice[std::abs(x)]==-x) trios[std::abs(x)].push_back(id);
            }
        }
        for (auto &row:out) if (row.size()>64) return false;
        size_t increments=0;
        for (int x:inputs) {
            increments=std::max(increments,trios[std::abs(x)].size());
            if (out[slot(x)].size()>2 || increments>(omissions?159u:32u)) return false;
        }
        // A full internal step has one binary implication for threshold
        // one and L-1 ternary increments containing the negated signed
        // input. Use the maximum even when early columns are triangular.
        // This only proposes L. recover checks every required clause.
        if (omissions) limit=int(increments)+1;
        return true;
    }

    int arc(int a,int b) const {
        for (auto e:out[slot(a)]) if (e.lit==b) return e.id;
        return 0;
    }
    // Propose each input through the carry arc for threshold 1. Check
    // all carries, increments and overflow clauses before allocating IDs.
    bool recover(int start) {
        ordered={start};
        used.assign(p.vars+1,0);
        used[std::abs(start)]=1;
        auto initial=out[slot(start)].front();
        if (choice[std::abs(initial.lit)]) return false;
        used[std::abs(initial.lit)]=1;
        overflow={0};
        flags={{Flag{initial.lit,initial.id,0}}};
        while (ordered.size()<inputs.size()) {
            int i=int(ordered.size());
            bool last=i+1==int(inputs.size());
            const auto &a=flags.back();
            int found=0,bad=0;
            std::vector<Flag> next;
            for (int x:inputs) if (!used[std::abs(x)]) {
                int block=i>=limit?arc(x,-a.back().lit):0;
                if (i>=limit && !block) continue;
                if (last) { found=x; bad=block; break; }
                for (auto e:out[slot(x)]) {
                    if (choice[std::abs(e.lit)] || used[std::abs(e.lit)]) continue;
                    int copy=arc(a[0].lit,e.lit);
                    if (!copy) continue;
                    if (found) return false;
                    found=x;
                    bad=block;
                    next.push_back({e.lit,e.id,copy});
                }
            }
            if (!found) return false;
            ordered.push_back(found);
            overflow.push_back(bad);
            used[std::abs(found)]=1;
            if (last) break;
            used[std::abs(next[0].lit)]=1;
            for (int j=1;j<=i && j<limit;++j) {
                int y=a[j-1].lit;
                Flag f{};
                for (int id:trios[std::abs(found)]) {
                    auto &r=p.rows[id-1];
                    if (std::find(r.begin(),r.end(),-y)==r.end()) continue;
                    for (int z:r) {
                        if (choice[std::abs(z)] || used[std::abs(z)]) continue;
                        int copy=j<i?arc(a[j].lit,z):0;
                        if (j<i && !copy) continue;
                        if (f.lit) return false;
                        f={z,id,copy};
                    }
                }
                if (!f.lit) return false;
                used[std::abs(f.lit)]=1;
                next.push_back(f);
            }
            flags.push_back(std::move(next));
        }
        return true;
    }

    // z(i,j) := x_i AND previous[j-1] AND NOT previous[j].
    // Threshold zero is true. Unreachable high thresholds are omitted.
    // Negating all ranks propagates up the previous column to overflow.
    void prove(Emit &t) const {
        int n=int(inputs.size()),k=limit*d;
        Row index(p.vars+1),active(n);
        std::vector<std::vector<Rank>> rank(n);
        for (int i=0;i<n;++i) {
            int x=ordered[i];
            index[std::abs(x)]=i;
            Row cover{-x},why;
            for (int j=0;j<=i && j<limit;++j) {
                Rank r{++t.vars,0,0,0};
                cover.push_back(r.bit);
                r.take=t.add({-r.bit,x});
                Row cl{r.bit,-x},rat{-r.take};
                if (j) {
                    int prev=flags[i-1][j-1].lit;
                    r.prev=t.add({-r.bit,prev});
                    cl.push_back(-prev);
                    rat.push_back(-r.prev);
                }
                if (j<i) {
                    int stop=flags[i-1][j].lit;
                    r.stop=t.add({-r.bit,-stop});
                    cl.push_back(stop);
                    rat.push_back(-r.stop);
                }
                why.push_back(t.add(cl,rat));
                rank[i].push_back(r);
            }
            if (overflow[i]) why.push_back(overflow[i]);
            active[i]=t.add(cover,why);
        }
        Rows mutex(limit,Row(n*n));
        for (int i=0;i<n-1;++i) for (int j=0;j<int(rank[i].size());++j) {
            const Rank &r=rank[i][j];
            Row why{r.take};
            if (j) why.push_back(r.prev);
            why.push_back(flags[i][j].step);
            for (int a=i+1;a<n;++a) {
                const Rank &s=rank[a][j];
                why.push_back(s.stop);
                int id=t.add({-r.bit,-s.bit},why);
                mutex[j][a*n+i]=mutex[j][i*n+a]=id;
                why.pop_back();
                if (a+1<n) why.push_back(flags[a][j].carry);
            }
        }
        Row count(n),alo;
        Rows rect(k+1,Row(k)),exclude(k);
        std::vector<Rows> members(k+1,Rows(k));
        std::vector<std::vector<Disjunction>> cells(k+1,std::vector<Disjunction>(k));
        for (int i=0;i<=k;++i) {
            Row why,items;
            for (int x:p.rows[demand[i]-1]) {
                int a=index[std::abs(x)],occ=count[a]++;
                items.push_back(active[a]);
                for (int j=0;j<int(rank[a].size());++j) members[i][j*d+occ].push_back(a);
            }
            for (int c=0;c<k;++c) {
                auto &cell=cells[i][c];
                Row lits;
                for (int a:members[i][c]) lits.push_back(rank[a][c/d].bit);
                cell.define(t,lits);
                rect[i][c]=cell.bit;
                why.insert(why.end(),cell.hits.begin(),cell.hits.end());
                for (int r=0;r<i;++r) {
                    const auto &other=cells[r][c];
                    Row outer;
                    for (int a:members[i][c]) {
                        Row inner;
                        for (int b:members[r][c]) inner.push_back(mutex[c/d][a*n+b]);
                        inner.push_back(other.back);
                        outer.push_back(t.add({-rank[a][c/d].bit,-other.bit},inner));
                    }
                    outer.push_back(cell.back);
                    exclude[c].push_back(t.add({-cell.bit,-other.bit},outer));
                }
            }
            why.insert(why.end(),items.begin(),items.end());
            why.push_back(demand[i]);
            alo.push_back(t.add(rect[i],why));
        }
        certify(t,rect,alo,exclude);
    }
};

// Extract disjoint cliques of binary demands (x OR y). Each clique
// permits at most one omitted input. The ordered counter may interleave
// these cliques arbitrarily.
struct Omission {
    const Formula &p;
    Row demands,group;
    Chain chain;
    Rows edge;
    int count=0;
    Row selected;
    Rows exclusions;
    ranks::Projection routing;
    explicit Omission(const Formula &p):p(p),chain(p,demands) {}

    bool recover(Stats &st,bool sparse) {
        Row degree(2*p.vars+2),triple(sparse?degree.size():0);
        int ternary=0;
        for (auto &row:p.rows) {
            if (row.size()==2) for (int x:row) ++degree[slot(x)];
            if (sparse && row.size()==3) for (int x:row) ++triple[slot(x)];
            ternary+=row.size()==3;
        }
        if (!ternary) return false;
        for (int id=1;id<=int(p.rows.size());++id) {
            auto &r=p.rows[id-1];
            if (r.size()!=2) continue;
            int a=slot(r[0]),b=slot(r[1]);
            if (!sparse) {
                if (degree[a]>=3 && degree[b]>=3) demands.push_back(id);
            } else if (!triple[a] && !triple[b] && degree[a]+degree[b]>=4) {
                // In a forward counter the selected signs occur in
                // increments, their opposites in candidate edge clauses.
                // Permit leaf edges and pairs of degree-two endpoints.
                demands.push_back(id);
            }
        }
        Row isolated;
        if (sparse) {
            // A threshold flag has at most one outgoing ternary
            // increment. Repeated same-sign increments propose inputs
            // even without graph edges. Check the entire chain below.
            for (int v=1;v<=p.vars;++v) for (int x:{v,-v})
                if (!triple[slot(x)] && triple[slot(-x)]>=2) isolated.push_back(x);
        }
        if (demands.empty() || !chain.index(true,isolated)) return false;
        int n=int(chain.inputs.size()),k=n-chain.limit-1;
        if (chain.limit<2 || k<2 || k>(sparse?74:30)) return false;
        // In triangular encodings many early inputs have only one arc.
        // The first has no increment predecessor. The last can also
        // match this screen, so still verify the complete path.
        int starts=0;
        for (int x:chain.inputs) if (chain.out[slot(x)].size()==1 &&
                                    chain.trios[std::abs(x)].empty()) {
            if (++starts>4) return false;
            if (chain.recover(x)) break;
        }
        if (int(chain.ordered.size())!=n) return false;
        Row index(p.vars+1);
        for (int i=0;i<n;++i) index[std::abs(chain.ordered[i])]=i;
        edge.assign(n,Row(n));
        // Include low-degree pairs omitted from the proposal only
        // after both signs and positions have been verified.
        for (int id=1;id<=int(p.rows.size());++id) {
            const auto &r=p.rows[id-1];
            if (r.size()!=2) continue;
            int i=index[std::abs(r[0])],j=index[std::abs(r[1])];
            if (i!=j && chain.ordered[i]==r[0] && chain.ordered[j]==r[1])
                edge[i][j]=edge[j][i]=id;
        }
        if (k<=30 && partition(n,k)) return true;

        // A drop selects a false input. Lift the same signed exclusions
        // to the one-based branch/fold interface used by exact counts.
        selected.resize(n+1);
        exclusions.assign(n+1,Row(n+1));
        for (int i=0;i<n;++i) {
            selected[i+1]=-chain.ordered[i];
            for (int j=0;j<n;++j) exclusions[i+1][j+1]=edge[i][j];
        }
        if (!routing.prepare(exclusions,selected,k+1,int(p.rows.size()),p.vars,st)) return false;
        int h=routing.h,L=chain.limit,r=routing.rank(h+1);
        // Upper bounds for repair, gap definitions and conflicts,
        // projection, demand resolution and the final Hall contraction.
        int64_t cost=routing.prefix+5*n*L+4*r*(L+1)+n*r*(r-1)/2+
            2*(h+1)*routing.roles+h*h*(h+1)/2+(h+1)*(L+2)+
            (11*h*h*h-6*h*h-2*h)/3;
        if (cost>2000000) return false;
        routing.report(st);
        return true;
    }

    bool partition(int n,int k) {
        group.assign(n,-1);
        Row deg(n);
        int fuel=100000;
        for (int left=n;left;) {
            if (count>=k) return false;
            int seed=-1;
            for (int i=0;i<n;++i) if (group[i]<0) {
                deg[i]=0;
                for (int j=0;j<n;++j) if (group[j]<0 && edge[i][j]) ++deg[i];
                if (seed<0 || deg[i]<deg[seed]) seed=i;
            }
            Row neighbors, best, chosen{seed};
            for (int j=0;j<n;++j) if (group[j]<0 && edge[seed][j]) neighbors.push_back(j);
            if (neighbors.size()>20) return false;
            int cost=0;
            auto grow=[&](auto &self,size_t first,int sum)->void {
                if (--fuel<0) return;
                if (chosen.size()>best.size() || (chosen.size()==best.size() && sum<cost)) {
                    best=chosen;
                    cost=sum;
                }
                for (size_t j=first;j<neighbors.size() && fuel>0;++j) {
                    if (chosen.size()+neighbors.size()-j<best.size()) break;
                    int x=neighbors[j];
                    if (std::any_of(chosen.begin(),chosen.end(),[&](int i){return !edge[i][x];})) continue;
                    chosen.push_back(x);
                    self(self,j+1,sum+deg[x]);
                    chosen.pop_back();
                }
            };
            grow(grow,0,0);
            if (fuel<=0) return false;
            for (int i:best) { group[i]=count; --left; }
            ++count;
        }
        return count==k;
    }

    // A one-way sequential counter need not be monotone across a row.
    // Close each row under conjunction before taking diagonal gaps.
    struct Prefix { int bit=0,lower=0,raw=0,carry=0,step=0; };
    struct Gap { int bit,start,stop,missing; };
    using Columns=std::vector<std::vector<Prefix>>;
    using Events=std::vector<std::vector<Gap>>;

    void diagonal(Emit &t,const Columns &m,Events &gaps,int r,Row &cover) const {
        const int L=chain.limit;
        for (int j=0;j<=L;++j) {
            int i=r+j;
            int a=j?m[i-1][j].bit:0,b=j<L?m[i][j+1].bit:0;
            int v=++t.vars;
            auto &e=gaps[r][i];
            e={v,0,0,0};
            Row def{v},rat,hints;
            if (a) {
                e.start=t.add({-v,a});
                def.push_back(-a);
                rat.push_back(-e.start);
                hints.push_back(e.start);
            }
            if (b) {
                e.stop=t.add({-v,-b});
                def.push_back(b);
                rat.push_back(-e.stop);
                hints.push_back(e.stop);
            }
            cover.push_back(t.add(def,rat));
            if (b) hints.push_back(m[i][j+1].step);
            else {
                if (m[i-1][j].raw) hints.push_back(m[i-1][j].raw);
                hints.push_back(chain.overflow[i]);
            }
            e.missing=t.add({-v,-chain.ordered[i]},hints);
        }
    }

    // The later diagonal stops below the earlier diagonal's start.
    static void clash(const Columns &m,int i,int r,int s,const Gap &e,const Gap &d,Row &why) {
        int j=i-r+1;
        why.push_back(e.stop);
        why.push_back(m[i][j].carry);
        for (int u=j+1;u<=i-s;++u) why.push_back(m[i-1][u].lower);
        why.push_back(d.start);
    }

    void project(Emit &t,const Columns &m) {
        int n=int(chain.ordered.size()),L=chain.limit,h=routing.h,p=h+1,ranks=routing.rank(p);
        if (routing.prefix && !routing.compile(exclusions,selected,t))
            throw std::logic_error("omission join changed");
        Events gaps(ranks,std::vector<Gap>(n));
        Rows cover(ranks);
        for (int r=0;r<ranks;++r) diagonal(t,m,gaps,r,cover[r]);
        Rows y(p,Row(h)),mutex(h),cache(n,Row(ranks*ranks));
        using Projection=ranks::Projection;
        Projection::Writers writers(p+1,std::vector<std::vector<Projection::Writer>>(n+1));
        routing.tag(t,y,mutex,writers,
            [&](int v,int rank){return gaps[rank-1][v-1].bit;},
            [&](int v,int rank,int old){
                int i=v-1,r=rank-1,s=old-1;
                int &id=cache[i][r*ranks+s];
                if (!id) {
                    const auto &e=gaps[r][i],&d=gaps[s][i];
                    Row why;
                    clash(m,i,r,s,e,d,why);
                    id=t.add({-e.bit,-d.bit},why);
                }
                return id;
            });
        Row alo;
        for (int q=1;q<=p;++q) {
            int r=routing.rank(q)-1;
            Row hints;
            for (int i=r;i<=r+L;++i) {
                const auto &gap=gaps[r][i];
                Row def{-gap.bit},why{gap.missing};
                for (auto w:writers[q][i+1]) {
                    def.push_back(y[q-1][w.slot]);
                    why.push_back(w.id);
                }
                int demand=routing.routes.demand[i+1];
                if (demand) why.push_back(demand);
                hints.push_back(t.add(def,why));
            }
            hints.insert(hints.end(),cover[r].begin(),cover[r].end());
            alo.push_back(t.add(y[q-1],hints));
        }
        certify(t,y,alo,mutex);
    }

    void prove(Emit &t) {
        int n=int(chain.ordered.size()),L=chain.limit;
        std::vector<std::vector<Prefix>> m(n,std::vector<Prefix>(L+1));
        for (int i=0;i<n-1;++i) for (int j=1;j<=std::min(L,i+1);++j) {
            auto &z=m[i][j];
            auto f=chain.flags[i][j-1];
            if (j==1) { z={f.lit,0,0,f.carry,f.step}; continue; }
            const auto &prev=m[i-1][j-1];
            const auto &here=m[i][j-1];
            z.bit=++t.vars;
            z.lower=t.add({-z.bit,here.bit});
            z.raw=t.add({-z.bit,f.lit});
            int both=t.add({z.bit,-here.bit,-f.lit},{-z.lower,-z.raw});
            Row hints{here.carry};
            if (prev.raw) hints.push_back(prev.raw);
            hints.push_back(f.step);
            hints.push_back(both);
            z.step=t.add({-chain.ordered[i],-prev.bit,z.bit},hints);
            if (j<=i) {
                auto above=m[i-1][j];
                z.carry=t.add({-above.bit,z.bit},
                              {above.lower,here.carry,above.raw,f.carry,both});
            }
        }
        if (routing.h) return project(t,m);
        // For each skipped rank r, the diagonal starts at true (j=0)
        // and ends at false (j=L+1). Every drop witnesses a false x_i.
        std::vector<std::vector<Gap>> gaps(count+1,std::vector<Gap>(n));
        std::vector<std::vector<Disjunction>> cells(count+1,std::vector<Disjunction>(count));
        Rows y(count+1,Row(count)),mutex(count);
        Row alo;
        for (int r=0;r<=count;++r) {
            Rows positions(count),ids(count);
            Row cover;
            diagonal(t,m,gaps,r,cover);
            for (int i=r;i<=r+L;++i) {
                int v=gaps[r][i].bit;
                positions[group[i]].push_back(i);
                ids[group[i]].push_back(v);
            }
            Row forward;
            for (int h=0;h<count;++h) {
                auto &cell=cells[r][h];
                cell.define(t,ids[h]);
                y[r][h]=cell.bit;
                forward.insert(forward.end(),cell.hits.begin(),cell.hits.end());
            }
            forward.insert(forward.end(),cover.begin(),cover.end());
            alo.push_back(t.add(y[r],forward));
            for (int h=0;h<count;++h) for (int s=0;s<r;++s) {
                const auto &old=cells[s][h];
                Row outer;
                for (int i:positions[h]) {
                    const auto &e=gaps[r][i];
                    Row why{e.missing};
                    for (int v=s;v<=s+L;++v) if (group[v]==h) {
                        auto &d=gaps[s][v];
                        if (v!=i) {
                            why.push_back(edge[v][i]);
                            why.push_back(d.missing);
                        } else {
                            clash(m,i,r,s,e,d,why);
                        }
                    }
                    why.push_back(old.back);
                    outer.push_back(t.add({-e.bit,-old.bit},why));
                }
                outer.push_back(cells[r][h].back);
                mutex[h].push_back(t.add({-y[r][h],-old.bit},outer));
            }
        }
        certify(t,y,alo,mutex);
    }
};

} // namespace

bool threshold_cover(const Formula &p,Stats &st,FILE *f,bool lrat) {
    if (p.vars>30000 || p.rows.size()>50000) return false;
    if (std::any_of(p.rows.begin(),p.rows.end(),[](auto &r){return r.size()==3;})) {
        for (bool sparse:{false,true}) {
            Omission cover(p);
            if (!cover.recover(st,sparse)) {
                if (!cover.group.empty()) break; // already checked the complete graph
                continue;
            }
            st.proof_ready(f);
            Emit t{f,lrat,int(p.rows.size()),p.vars,{}};
            cover.prove(t);
            st.omission=cover.routing.h?cover.routing.h:cover.count;
            if (cover.routing.h) st.columns=st.omission;
            st.capacity=cover.chain.limit;
            st.hall=st.omission+1;
            st.proof_steps=t.id-int(p.rows.size());
            return true;
        }
    }
    if (p.vars>4096 || p.rows.size()>30000) return false;
    Rows bucket(17);
    for (int id=1;id<=int(p.rows.size());++id) {
        int w=int(p.rows[id-1].size());
        if (w>=4 && w<=16) bucket[w].push_back(id);
    }
    for (const Row &demand:bucket) if (demand.size()>=5 && demand.size()<=64) {
        Chain c(p,demand);
        if (!c.index()) continue;
        for (int start:c.inputs) if (c.out[slot(start)].size()==1 && c.recover(start)) {
            st.proof_ready(f);
            Emit t{f,lrat,int(p.rows.size()),p.vars,{}};
            c.prove(t);
            st.divisor=c.d;
            st.capacity=c.limit;
            st.hall=c.limit*c.d+1;
            st.proof_steps=t.id-int(p.rows.size());
            return true;
        }
    }
    return false;
}
} // namespace atlas
