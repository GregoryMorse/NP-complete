#pragma once
#include "stream.hpp"
#include "transport_cost.hpp"
#include <tuple>

namespace atlas::transport {

// A refutation must cover every possible goal time, including those
// preceding the attempted SAT endpoint. Never export a partial prefix.
struct Invalid {};
inline void require(bool ok) { if (!ok) throw Invalid{}; }

struct Prefix {
    const Formula &p;
    Rows added, hints;
    Model values;
    Row trail;
    int vars,words=0;
    explicit Prefix(const Formula &input):p(input),values(p.vars+1),vars(p.vars) {}
    int fresh() { values.push_back(0); return ++vars; }
    const Row &clause(int id) const {
        return id<=int(p.rows.size())?p.rows[id-1]:added[id-1-p.rows.size()];
    }
    int save(Row c,Row h={}) {
        words+=int(c.size()+h.size());
        require(words<24000000 && added.size()<900000);
        added.push_back(std::move(c));
        hints.push_back(std::move(h));
        return int(p.rows.size()+added.size());
    }
    void assign(int x) {
        int i=std::abs(x);
        require(!values[i]);
        values[i]=x>0?1:-1;
        trail.push_back(i);
    }
    // Local ordered unit replay. Only actual unit or conflict reasons
    // survive. Any failure discards the entire proposal before I/O.
    int rup(Row c,const Row &ids) {
        for (int i:trail) values[i]=0;
        trail.clear();
        for (int x:c) assign(-x);
        Row why;
        for (;;) {
            size_t before=trail.size();
            for (int id:ids) if (id) {
                int unit=0;
                bool skip=false;
                for (int x:clause(id)) {
                    int s=values[std::abs(x)]*x;
                    if (s>0 || (!s && unit)) { skip=true; break; }
                    if (!s) unit=x;
                }
                if (skip) continue;
                why.push_back(id);
                if (!unit) return save(std::move(c),std::move(why));
                assign(unit);
            }
            require(before<trail.size());
        }
    }

    struct Def { int v=0,back=0; Row forward; };
    // z = OR members. Complement all inputs and the output for AND.
    Def gate(Row args,bool conjunction) {
        for (size_t j=0;j<args.size();++j)
            for (size_t i=0;i<j;++i) require(std::abs(args[i])!=std::abs(args[j]));
        Def d;
        d.v=conjunction?-fresh():fresh();
        Row c{-d.v};
        for (int x:args) c.push_back(conjunction?-x:x);
        d.back=save(c);
        for (size_t j=1;j<c.size();++j)
            d.forward.push_back(save({d.v,-c[j]},{-d.back}));
        if (conjunction) d.v=-d.v;
        return d;
    }
    void write(Emit &out) const {
        out.vars=vars;
        for (size_t j=0;j<added.size();++j) out.add(added[j],hints[j]);
    }
};

inline void append(Row &a,const Row &b) { a.insert(a.end(),b.begin(),b.end()); }

// The only input claims are binary paths, guarded copies, and totality of
// the two-bit selector. Rebuild them using the original clause numbers.
struct Inputs {
    using Edge=std::pair<int,int>;
    Prefix &b;
    std::vector<std::vector<Edge>> out;
    std::map<Edge,std::vector<Edge>> copies;
    std::map<std::tuple<int,int,int>,int> triples;
    Row parent,reason,queue;
    int unit=0, fuel=30000000;
    static int idx(int x) { return 2*std::abs(x)+(x<0); }
    static auto key(int x,int y,int z) {
        if (x>y) std::swap(x,y);
        if (y>z) std::swap(y,z);
        if (x>y) std::swap(x,y);
        return std::make_tuple(x,y,z);
    }
    explicit Inputs(Prefix &proof):b(proof),out(2*b.vars+2),parent(out.size()),reason(out.size()) {
        for (int i=1;i<=int(b.p.rows.size());++i) {
            const Row &r=b.clause(i);
            if (r.size()==1) { require(!unit); unit=i; }
            if (r.size()==2) for (int k:{0,1}) out[idx(-r[k])].emplace_back(r[1-k],i);
            if (r.size()!=3) continue;
            triples.emplace(key(r[0],r[1],r[2]),i);
            for (int k=0;k<3;++k) if (r[k]<0) {
                int x=r[(k+1)%3],y=r[(k+2)%3];
                copies[{x,y}].emplace_back(-r[k],i);
                copies[{y,x}].emplace_back(-r[k],i);
            }
        }
        require(unit>0);
    }
    void reach(int start) {
        for (int x:queue) reason[idx(x)]=0;
        queue={start};
        reason[idx(start)]=-1;
        for (size_t j=0;j<queue.size();++j) {
            int x=queue[j];
            for (auto [y,id]:out[idx(x)]) {
                require(--fuel>=0);
                if (reason[idx(y)]) continue;
                reason[idx(y)]=id;
                parent[idx(y)]=x;
                queue.push_back(y);
            }
        }
    }
    Row path(int x) const {
        Row ids;
        require(reason[idx(x)]);
        while (reason[idx(x)]>0) {
            ids.push_back(reason[idx(x)]);
            x=parent[idx(x)];
        }
        std::reverse(ids.begin(),ids.end());
        return ids;
    }
    int copy(int g,int x,int y) {
        for (auto [e,id]:copies[{x,y}]) if (reason[idx(e)]) {
            Row ids=path(e);
            ids.push_back(id);
            return b.rup({-g,x,y},ids);
        }
        throw Invalid{};
    }
    int total(int x,int y,const Row &sel) {
        Row two;
        for (int k:{0,1}) {
            int a=k?-x:x;
            auto find=[&](int v,int z) {
                auto i=triples.find(key(v,a,z));
                require(i!=triples.end());
                return i->second;
            };
            two.push_back(b.rup({sel[k],sel[k+2],a},{find(sel[k],y),find(sel[k+2],-y)}));
        }
        return b.rup(sel,two);
    }
};

// For token i log a payment when the chosen move's charged source
// position carries its label. Rank j occurs exactly at its j-th payment.
struct Counter {
    using Def=Prefix::Def;
    std::array<Def,4> trigger;
    Def hit;
    Row level,rank,mono,advance,carry,stop,take,prior,back;
    explicit Counter(int d):level(d),rank(d),mono(d),advance(d),carry(d),stop(d),take(d),prior(d) {}
    void start(Prefix &b) {
        for (int h=0;h<int(level.size());++h) {
            level[h]=b.fresh();
            stop[h]=b.save({-level[h]});
        }
        for (int h=1;h<int(level.size());++h)
            mono[h]=b.rup({-level[h],level[h-1]},{stop[h]});
    }
    void next(Prefix &b,const Counter &prev,const Rows &terms) {
        Row terms_used;
        for (int a=0;a<4;++a) {
            trigger[a]=b.gate(terms[a],true);
            terms_used.push_back(trigger[a].v);
        }
        hit=b.gate(terms_used,false);
        for (int h=0;h<int(level.size());++h) {
            Row req{hit.v,-prev.level[h]};
            if (h) req.push_back(prev.level[h-1]);
            auto event=b.gate(req,true);
            auto count=b.gate({prev.level[h],event.v},false);
            rank[h]=event.v;
            take[h]=event.forward[0];
            stop[h]=event.forward[1];
            level[h]=count.v;
            carry[h]=count.forward[0];
            Row c{-hit.v,level[h]};
            if (h) c.push_back(-prev.level[h-1]);
            advance[h]=b.rup(c,{count.forward[0],count.forward[1],event.back});
            if (h) {
                prior[h]=event.forward[2];
                mono[h]=b.rup({-level[h],level[h-1]},
                              {carry[h-1],prev.mono[h],prior[h],count.back});
            }
            // Current threshold requires either its carry or its new rank.
            back.push_back(count.back);
        }
    }
};

// Prefix invariant for a demanded token with quota d. In control c at
// position i with residual cost D, at least d-D payments have occurred.
// Check the invariant directly by RUP in the actual wire variables.
struct FrameProof {
    Row select,guard;
    int total=0;
    std::array<Rows,4> bits;
    Rows disjoint;
};

struct Certificate {
    Prefix b;
    Inputs in;
    const Search &s;
    const Rows &wires;
    int n,m,horizon;
    Row tokens,quota;
    Rows pins;
    std::vector<FrameProof> steps;
    std::vector<std::vector<Counter>> counts;
    Rows cells,mutex;
    Row demands;

    Certificate(const Formula &p,const Search &search,const Rows &layers):
        b(p),in(b),s(search),wires(layers),n(s.n),m(int(s.step.size())),horizon(int(layers.size())-1) {}

    Row pattern(int time,int c,int t,int i) const {
        Row r;
        if (c>=0) for (int j=0;j<int(s.guards.size());++j) {
            int x=wires[time][s.guards[j]];
            r.push_back((s.states[c]>>j)&1?x:-x);
        }
        if (i>=0) for (int j=0;j<int(s.images.size());++j) {
            int x=wires[time][s.images[j][i]];
            r.push_back((s.labels[t]>>(s.images.size()-1-j))&1?x:-x);
        }
        return r;
    }
    void initialize() {
        int left=horizon+1;
        for (int t=0;t<n && left;++t) {
            int d=std::min(s.cost[t][s.initial[t]],left);
            if (!d) continue;
            tokens.push_back(t);
            quota.push_back(d);
            left-=d;
        }
        require(!left && horizon<=40 && m*n*int(tokens.size())*horizon<=1400000);
        // Verify the source unit. Keep a direct reason for each pinned bit.
        in.reach(b.clause(in.unit)[0]);
        pins.resize(wires.size());
        for (int x:wires[0]) {
            if (!in.reason[Inputs::idx(x)]) x=-x;
            Row ids{in.unit};
            append(ids,in.path(x));
            pins[0].push_back(b.rup({x},ids));
        }
    }
    void frame(int time,const Row &select,int x,int y,const Row &guard) {
        FrameProof f;
        f.total=in.total(x,y,select);
        f.select=select;
        f.disjoint.resize(4);
        for (int a=0;a<4;++a) {
            int g=select[a];
            in.reach(g);
            f.guard.push_back(b.rup({-g,guard[a]},in.path(guard[a])));
            for (int j=0;j<int(wires[time].size());++j) {
                int u=wires[time][j],v=wires[time+1][s.moves[a].dest[j]];
                f.bits[a].push_back({in.copy(g,u,-v),in.copy(g,-u,v)});
            }
            for (int k=0;k<a;++k) {
                int mask=((a^k)&1)?1:2;
                int bit=mask==1?x:y;
                if (!(a&mask)) bit=-bit;
                Row ids=in.path(bit);
                in.reach(select[k]);
                append(ids,in.path(-bit));
                int id=b.rup({-g,-select[k]},ids);
                f.disjoint[a].push_back(id);
                f.disjoint[k].push_back(id);
                in.reach(g);
            }
        }
        steps.push_back(std::move(f));
    }
    void counters(int j) {
        int t=tokens[j], d=quota[j];
        std::vector<Counter> history;
        history.emplace_back(d);
        history[0].start(b);
        for (int u=0;u<horizon;++u) {
            Rows terms;
            for (int a=0;a<4;++a) {
                Row r=pattern(u,-1,t,s.pay[a]);
                r.push_back(steps[u].select[a]);
                terms.push_back(std::move(r));
            }
            history.emplace_back(d);
            history.back().next(b,history[u],terms);
        }
        counts.push_back(std::move(history));
    }
    int need(int j,int c,int i) const {
        return quota[j]-s.cost[tokens[j]][c*n+i];
    }
    void invariant(int j,const std::vector<std::pair<int,int>> &goals,Row &ends) {
        const auto &hist=counts[j];
        int t=tokens[j];
        Row prev(m*n);
        for (int u=0;u<=horizon;++u) {
            Row next(m*n);
            for (int c=0;c<m;++c) for (int i=0;i<n;++i) {
                int h=need(j,c,i)-1;
                if (h<0) continue;
                Row claim=pattern(u,c,t,i);
                for (int &x:claim) x=-x;
                claim.push_back(hist[u].level[h]);
                int &id=next[c*n+i];
                if (!u) {
                    id=b.rup(claim,pins[0]);
                    continue;
                }
                const auto &f=steps[u-1];
                Row all;
                for (int a=0;a<4;++a) {
                    Row ids;
                    int src=-1;
                    for (int k=0;k<m;++k) if (s.step[k][a]==c) src=k;
                    for (int x:s.guards) append(ids,f.bits[a][x]);
                    ids.push_back(f.guard[a]);
                    int k=s.pos[s.inverse[a]][i];
                    if (src>=0) {
                        for (const auto &image:s.images) append(ids,f.bits[a][image[k]]);
                        int old=need(j,src,k)-1;
                        int paid=k==s.pay[a];
                        require(old>=h-paid);
                        if (old>=0) {
                            ids.push_back(prev[src*n+k]);
                            for (int r=old;r>std::max(0,h-paid);--r)
                                ids.push_back(hist[u-1].mono[r]);
                        }
                        if (paid) {
                            ids.push_back(hist[u].trigger[a].back);
                            ids.push_back(hist[u].hit.forward[a]);
                            ids.push_back(hist[u].advance[h]);
                        } else ids.push_back(hist[u].carry[h]);
                    }
                    claim.push_back(-f.select[a]);
                    all.push_back(b.rup(claim,ids));
                    claim.pop_back();
                }
                all.push_back(f.total);
                id=b.rup(claim,all);
            }
            prev.swap(next);
            for (auto [g,time]:goals) if (u==time) {
                // A goal at any permitted time implies all quotas by that time.
                Row ids=pins[u];
                ids.push_back(prev[s.goal*n+t]);
                for (int v=u+1;v<=horizon;++v) ids.push_back(hist[v].carry.back());
                ends.push_back(b.rup({-g,hist.back().level.back()},ids));
            }
        }
    }

    int payment_mutex(int u,int j,int k) {
        const auto &a=counts[j][u+1],&d=counts[k][u+1];
        Row all;
        for (int r=0;r<4;++r) {
            Row ids=a.trigger[r].forward;
            append(ids,steps[u].disjoint[r]);
            for (int v=0;v<4;++v) append(ids,d.trigger[v].forward);
            ids.push_back(d.hit.back);
            all.push_back(b.rup({-a.trigger[r].v,-d.hit.v},ids));
        }
        all.push_back(a.hit.back);
        return b.rup({-a.hit.v,-d.hit.v},all);
    }

    void hall(int goal_id,const std::vector<std::pair<int,int>> &goals) {
        // First attainment of each threshold is a demand for one step.
        // A step can serve only one threshold across all tokens.
        mutex.resize(horizon);
        for (int j=0;j<int(tokens.size());++j) {
            counters(j);
            const auto &hist=counts[j];
            Row why;
            invariant(j,goals,why);
            why.push_back(goal_id);
            int last=quota[j]-1;
            int end=b.rup({hist.back().level[last]},why);
            Row finish(last+1);
            finish[last]=end;
            for (int h=last;h>0;--h)
                finish[h-1]=b.rup({hist.back().level[h-1]},{finish[h],hist.back().mono[h]});
            for (int h=0;h<=last;++h) {
                Row row,ids{hist[0].stop[h]};
                for (int u=1;u<=horizon;++u) {
                    row.push_back(hist[u].rank[h]);
                    ids.push_back(hist[u].back[h]);
                }
                ids.push_back(finish[h]);
                demands.push_back(b.rup(row,ids));
                cells.push_back(std::move(row));
            }
            for (int u=1;u<=horizon;++u) {
                Row ex;
                for (int k=0;k<j;++k) ex.push_back(payment_mutex(u-1,j,k));
                const auto &a=hist[u];
                for (int h=0;h<=last;++h) {
                    for (int k=0;k<j;++k) {
                        const auto &d=counts[k][u];
                        for (int r=0;r<quota[k];++r)
                            mutex[u-1].push_back(b.rup({-a.rank[h],-d.rank[r]},
                                                       {a.take[h],d.take[r],ex[k]}));
                    }
                    for (int r=0;r<h;++r) {
                        Row ids{a.prior[h],a.stop[r]};
                        for (int l=h-1;l>r;--l) ids.push_back(hist[u-1].mono[l]);
                        mutex[u-1].push_back(b.rup({-a.rank[h],-a.rank[r]},ids));
                    }
                }
            }
        }
    }

    void finish(int goal_id,const std::vector<std::pair<int,int>> &goals,FILE *proof,bool lrat,Stats &st) {
        for (auto [g,time]:goals) {
            in.reach(g);
            for (int x:wires[time]) {
                if (!in.reason[Inputs::idx(x)]) x=-x;
                pins[time].push_back(b.rup({-g,x},in.path(x)));
            }
        }
        hall(goal_id,goals);
        st.proof_ready(proof);
        Emit out{proof,lrat,int(b.p.rows.size()),b.p.vars,{}};
        b.write(out);
        atlas::certify(out,cells,demands,mutex);
        st.proof_steps=out.id-int(b.p.rows.size());
        st.payments=horizon+1;
    }
};
} // namespace atlas::transport
