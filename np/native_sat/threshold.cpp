// A bounded division cut. If each input can meet at most d demands,
// selecting at most u inputs can meet at most d*u demands. A one-way
// sequential threshold counter supplies u mutually exclusive ranks.
// Combine rank with occurrence number and certify the resulting Hall core.
#include "domains.hpp"
#include "stream.hpp"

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

    bool index() {
        Row freq(choice.size()),last(choice.size());
        for (int id:demand) for (int x:p.rows[id-1]) {
            int v=std::abs(x);
            if (last[v]==id) return false;
            last[v]=id;
            if (!choice[v]) { choice[v]=x; inputs.push_back(x); }
            else if (choice[v]!=x) return false;
            d=std::max(d,++freq[v]);
        }
        limit=(int(demand.size())-1)/d;
        if (d<2 || limit<2 || limit>24 || d*limit>48 ||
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
        for (int x:inputs) {
            if (out[slot(x)].size()>2 || trios[std::abs(x)].size()>32) return false;
        }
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
} // namespace

bool threshold_cover(const Formula &p,Stats &st,FILE *f,bool lrat) {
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
