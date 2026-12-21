// Ordered demand rows with a common slot order. Binary implication
// paths certify same-slot conflicts and one-step separation of groups.
#include "stream.hpp"
#include <numeric>
#include <map>
#include <set>

namespace atlas {
namespace {
struct Miss {};
void need(bool b) { if (!b) throw Miss{}; }

struct Packing {
    const Formula &p;
    const int n, m;
    Row inputs, parent;
    Rows vars, groups;
    std::vector<std::vector<std::pair<int,int>>> adj;
    Rows links; // implication paths indexed by (slot,source,target,lag)
    int fuel=10000000;
    static int idx(int x) { return 2*std::abs(x)+(x<0); }
    int rep_const(int x) const {
        while (parent[x]!=x) x=parent[x];
        return x;
    }
    int rep(int x) { return x==parent[x]?x:parent[x]=rep(parent[x]); }
    const Row &path(int t,int i,int j,int lag) const {
        return links[((t*n+i)*n+j)*2+lag];
    }

    Packing(const Formula &p,const Row &ids,int width):p(p),n(int(ids.size())),m(width),
          inputs(ids),parent(n),adj(2*p.vars+2),links(m*n*n*2) {
        std::iota(parent.begin(),parent.end(),0);
        Row mark(p.vars+1);
        for (int id:ids) {
            vars.push_back(p.rows[id-1]);
            for (int x:vars.back()) need(!mark[std::abs(x)]++);
        }
        for (int id=1;id<=int(p.rows.size());++id) {
            const Row &c=p.rows[id-1];
            if (c.size()==2) for (int i:{0,1}) adj[idx(-c[i])].emplace_back(c[1-i],id);
        }
        // The geometric order is common to all rows, but either end
        // can be the origin. Put the more constrained boundary first.
        Row queue,blocked(m);
        Model fixed(adj.size());
        for (const auto &c:p.rows) if (c.size()==1 && !fixed[idx(c[0])]) {
            queue.push_back(c[0]);
            fixed[idx(c[0])]=1;
        }
        for (size_t j=0;j<queue.size();++j)
            for (const auto &arc:adj[idx(queue[j])]) if (!fixed[idx(arc.first)]) {
                fixed[idx(arc.first)]=1;
                queue.push_back(arc.first);
            }
        for (const auto &row:vars) for (int t=0;t<m;++t) blocked[t]+=fixed[idx(-row[t])];
        if (std::lexicographical_compare(blocked.begin(),blocked.end(),blocked.rbegin(),blocked.rend()))
            for (auto &row:vars) std::reverse(row.begin(),row.end());

        Row prev(adj.size()),reason(adj.size());
        for (int t=0;t<m;++t) for (int i=0;i<n;++i) {
            int x=vars[i][t];
            Row q{x};
            reason[idx(x)]=-1;
            for (size_t z=0;z<q.size();++z) for (auto [y,id]:adj[idx(q[z])]) {
                need(--fuel>0);
                if (reason[idx(y)]) continue;
                reason[idx(y)]=id;
                prev[idx(y)]=q[z];
                q.push_back(y);
            }
            for (int lag=0;lag<=1 && t+lag<m;++lag) for (int j=0;j<n;++j) {
                if (i==j) continue;
                int v=-vars[j][t+lag];
                if (!reason[idx(v)]) {
                    need(lag==1);
                    parent[rep(i)]=rep(j);
                    continue;
                }
                auto &r=links[((t*n+i)*n+j)*2+lag];
                while (v!=x) {
                    r.push_back(reason[idx(v)]);
                    need(r.size()<=64);
                    v=prev[idx(v)];
                }
                std::reverse(r.begin(),r.end());
            }
            for (int y:q) reason[idx(y)]=0;
        }
        std::map<int,Row> partition;
        for (int i=0;i<n;++i) partition[rep(i)].push_back(i);
        for (const auto &g:partition) groups.push_back(g.second);
        int slack=m+1-n-int(groups.size());
        need(groups.size()>=2 && (slack==0 || slack==1));
    }
};

// Buffer a small definitional prelude and the case tree. Commit them
// around a single guarded Hall proof only if search closes the root.
struct Trace {
    const Formula &p;
    int fresh;
    Rows rows, hints, def;
    Model val;
    Row trail;
    int64_t work=70000000;
    explicit Trace(const Formula &p):p(p),fresh(p.vars),rows(1),hints(1),def(p.vars+1),val(p.vars+1) {
        rows.insert(rows.end(),p.rows.begin(),p.rows.end());
        hints.resize(rows.size());
    }
    int add(Row clause,Row why={}) {
        need(rows.size()<180000);
        rows.push_back(std::move(clause));
        hints.push_back(std::move(why));
        return int(rows.size())-1;
    }
    // A definition v = AND literals, or its dual. The first pivot is
    // fresh, and all later RAT resolvents are tautologies.
    int gate(bool both,Row ls) {
        int v=++fresh, pivot=both?v:-v;
        val.push_back(0);
        def.emplace_back();
        Row c{pivot};
        for (int x:ls) c.push_back(both?-x:x);
        int first=add(std::move(c));
        def[v].push_back(first);
        for (int x:ls) def[v].push_back(add({-pivot,both?x:-x},{-first}));
        return v;
    }
    void include(Row &ids,int v) const {
        const auto &d=def[std::abs(v)];
        ids.insert(ids.end(),d.begin(),d.end());
    }
    int bit(int x) const { return x<0?-val[-x]:val[x]; }
    void assume(int x) {
        need(bit(x)==0);
        val[std::abs(x)]=x<0?-1:1;
        trail.push_back(x);
    }
    void clear() {
        for (int x:trail) val[std::abs(x)]=0;
        trail.clear();
    }
    // Return true only on conflict. Hints contain actual unit steps.
    bool visit(int id,Row &why) {
        const Row &c=rows[id];
        work-=1+int(c.size());
        need(work>=0);
        int u=0;
        for (int x:c) {
            int b=bit(x);
            if (b>0 || (!b && u)) return false;
            if (!b) u=x;
        }
        why.push_back(id);
        if (!u) return true;
        assume(u);
        return false;
    }
    // Keep only unit reasons needed by a conflict or by a subsequent
    // slot split. The retained subsequence is still in propagation order.
    void slice(Row &why,int assumptions,int target,bool conflict) const {
        Row keep;
        Model live(fresh+1);
        for (int x:rows[target]) live[std::abs(x)]=1;
        if (conflict) keep.push_back(target);
        int k=int(why.size())-int(conflict);
        need(k+assumptions==int(trail.size()));
        while (k>0) {
            --k;
            if (!live[std::abs(trail[k+assumptions])]) continue;
            keep.push_back(why[k]);
            for (int x:rows[why[k]]) live[std::abs(x)]=1;
        }
        why.assign(keep.rbegin(),keep.rend());
    }
    int rup(Row clause,const Row &ids) {
        Row why;
        for (int x:clause) assume(-x);
        for (;;) {
            size_t before=trail.size();
            for (int id:ids) if (visit(id,why)) {
                if (why.size()>12) slice(why,int(clause.size()),why.back(),true);
                clear();
                return add(std::move(clause),std::move(why));
            }
            need(before<trail.size());
        }
    }
};

struct Budget : Trace {
    const Packing &a;
    const int n,m,g,slack;
    Rows cell, mutexes, slot;
    Rows occ,suffix;
    Row demands, split;
    int guard=0, virtual_id=0;
    explicit Budget(const Packing &a):Trace(a.p),a(a),n(a.n),m(a.m),g(int(a.groups.size())),
        slack(m+1-n-g),cell(m+2,Row(m+1)),mutexes(m+1),slot(m+1),occ(g,Row(m)),suffix(g,Row(m)),demands(m+2),split(m+1) {
        first_occurrences();
        last_in_group();
        exclusions();
        idle_slots();
    }

    void first_occurrences() {
        for (int i=0;i<n;++i) {
            int seen=0;
            Row ids{a.inputs[i]};
            for (int t=0;t<m;++t) {
                int x=a.vars[i][t];
                int y=cell[i][t]=gate(true,seen?Row{x,-seen}:Row{x});
                include(ids,y);
                seen=gate(false,seen?Row{seen,x}:Row{x});
                include(ids,seen);
            }
            cell[i][m]=gate(false,{});
            demands[i]=rup(cell[i],ids);
        }
    }

    // One extra demand at the slot after each group's last first use.
    // The final slot m is a sentinel for a group ending at m-1.
    void last_in_group() {
        for (int h=0;h<g;++h) {
            const Row &members=a.groups[h];
            auto &end=cell[n+h];
            end[0]=gate(false,{});
            int later=0;
            Row ids{demands[members.front()]};
            for (int t=m-1;t>=0;--t) {
                Row ys;
                for (int i:members) ys.push_back(cell[i][t]);
                int used=occ[h][t]=gate(false,ys);
                end[t+1]=gate(true,later?Row{used,-later}:Row{used});
                include(ids,end[t+1]);
                include(ids,used);
                // The event cannot occur while a member is still missing.
                for (int i:members) {
                    Row c{-end[t+1]};
                    c.insert(c.end(),cell[i].begin(),cell[i].begin()+t+1);
                    Row reasons=ids;
                    reasons.push_back(demands[i]);
                    include(reasons,cell[i][m]);
                    rup(c,reasons);
                }
                later=suffix[h][t]=gate(false,later?Row{used,later}:Row{used});
                include(ids,later);
            }
            include(ids,cell[members.front()][m]);
            demands[n+h]=rup(end,ids);
        }
    }

    int incompatible(int i,int t,int j,int lag) {
        int x=cell[i][t],y=cell[j][t+lag];
        Row ids=a.path(t,i,j,lag);
        include(ids,x);
        include(ids,y);
        return rup({-x,-y},ids);
    }

    void exclusions() {
        for (int t=0;t<=m;++t) {
            Row &out=mutexes[t];
            for (int i=0;i<n;++i) for (int j=0;j<i;++j)
                out.push_back(t<m?incompatible(i,t,j,0):
                    rup({-cell[i][t],-cell[j][t]},def[cell[i][t]]));
            for (int h=0;h<g;++h) {
                int e=cell[n+h][t];
                auto &members=a.groups[h];
                for (int j=0;j<n+h;++j) {
                    int y=cell[j][t];
                    Row ids=def[e];
                    include(ids,y);
                    if (t) {
                        include(ids,occ[h][t-1]);
                        if (j>=n) {
                            // Two distinct groups cannot both finish on
                            // the same real slot. Resolve the two ORs.
                            include(ids,occ[j-n][t-1]);
                            for (int v:a.groups[j-n]) {
                                Row group=def[e];
                                include(group,occ[h][t-1]);
                                for (int u:members) {
                                    int hi=std::max(u,v),lo=std::min(u,v);
                                    group.push_back(mutexes[t-1][hi*(hi-1)/2+lo]);
                                }
                                ids.push_back(rup({-e,-cell[v][t-1]},group));
                            }
                        } else if (t<m) {
                            if (a.rep_const(j)==a.rep_const(members[0])) {
                                include(ids,suffix[h][t]);
                                include(ids,occ[h][t]);
                            } else for (int u:members)
                                ids.push_back(incompatible(u,t-1,j,1));
                        }
                    }
                    out.push_back(rup({-e,-y},ids));
                }
            }
        }
    }

    // Under guard, add a demand for an idle slot (zero slack), or
    // disjoint demands for the first and a later idle slot (one slack).
    // Hall discharges the guard once, before any word is explored.
    void idle_slots() {
        Row ids;
        int seen=0;
        for (int t=0;t<=m;++t) {
            Row neg;
            for (int i=0;i<n+g;++i) neg.push_back(-cell[i][t]);
            int z=gate(true,neg);
            split[t]=def[z][0]; // z OR all the real and end tokens
            slot[t]=rows[split[t]];
            if (!slack) cell[n+g][t]=z;
            else {
                if (!seen) seen=gate(false,{});
                include(ids,seen);
                cell[n+g][t]=gate(true,{z,-seen});
                cell[n+g+1][t]=gate(true,{z,seen});
                include(ids,cell[n+g][t]);
                include(ids,cell[n+g+1][t]);
                seen=gate(false,{seen,z});
            }
            for (int i=n+g;i<m+2;++i) for (int j=0;j<i;++j) {
                Row local=def[z];
                if (slack) include(local,cell[i][t]);
                if (j>=n+g) include(local,cell[j][t]);
                mutexes[t].push_back(rup({-cell[i][t],-cell[j][t]},local));
            }
        }
        guard=gate(false,cell.back());
        demands.back()=def[guard][0];
        if (slack) {
            include(ids,guard);
            Row c=cell[n+g];
            c.push_back(-guard);
            demands[n+g]=rup(c,ids);
        }
        virtual_id=add({-guard}); // replaced by the dense Hall tail
    }

    void write(FILE *f,bool lrat,Stats &st) const {
        st.proof_ready(f);
        Emit out{f,lrat,int(p.rows.size()),fresh,{}};
        for (int id=out.id+1;id<virtual_id;++id) out.add(rows[id],hints[id]);
        int shift=certify(out,cell,demands,mutexes,guard)-virtual_id;
        for (int id=virtual_id+1;id<int(rows.size());++id) {
            Row why=hints[id];
            for (int &h:why) if (h>=virtual_id) h+=shift;
            out.add(rows[id],why);
        }
        out.flush();
        st.proof_steps=out.id-int(p.rows.size());
    }
};

// Branch on the first unresolved token slot. Search uses only the
// prelude and the guard unit. In particular no count from an external
// enumerator can appear in the LRAT proof.
struct Words {
    Budget &b;
    Rows watch;
    Row units, decisions;
    Model &model;
    int nodes=0, hint_budget=6000000;
    Words(Budget &b,Model &model):b(b),watch(2*b.fresh+2),model(model) {
        for (int id=1;id<=b.virtual_id;++id) {
            if (b.rows[id].size()==1) units.push_back(id);
            for (int x:b.rows[id]) watch[Packing::idx(-x)].push_back(id);
        }
    }

    bool propagate(Row &why) {
        for (int id:units) if (b.visit(id,why)) return true;
        for (size_t i=0;i<b.trail.size();++i)
            for (int id:watch[Packing::idx(b.trail[i])]) if (b.visit(id,why)) return true;
        return false;
    }

    int visit() {
        need(++nodes<=20000);
        b.clear();
        Row c,why;
        for (int x:decisions) { b.assume(x); c.push_back(-x); }
        bool conflict=propagate(why);
        hint_budget-=int(why.size());
        need(hint_budget>=0);
        if (conflict) b.slice(why,int(c.size()),why.back(),true);
        else {
            int t=0;
            while (t<=b.m && std::any_of(b.slot[t].begin(),b.slot[t].end(),
                    [&](int x){return b.bit(x)>0;})) ++t;
            if (t>b.m) {
                Model candidate(b.val.begin(),b.val.begin()+b.p.vars+1);
                for (auto &x:candidate) if (!x) x=-1;
                need(b.p.accepts(candidate));
                model=std::move(candidate);
                return 0;
            }
            b.slice(why,int(c.size()),b.split[t],false);
            Row choices;
            for (int x:b.slot[t]) if (!b.bit(x)) choices.push_back(x);
            need(choices.size()>1);
            for (int x:choices) {
                decisions.push_back(x);
                int child=visit();
                decisions.pop_back();
                if (!child) return 0;
                why.push_back(child);
            }
            why.push_back(b.split[t]);
        }
        return b.add(std::move(c),std::move(why));
    }
};

// Optional placements may feed counters rather than explicit demand rows.
// Cluster short binary fanouts by the coordinates they jointly fix. Within
// each window, prefer an unused sign pattern compatible with earlier picks.
// Order is a heuristic only, and no clause or bound follows from a miss.
bool window_model(const Formula &p,Model &answer,Stats &st) {
    auto idx=[](int x){return 2*std::abs(x)+(x<0);};
    Rows adj(2*p.vars+2);
    Model leaf(p.vars+1);
    Row units;
    for (const auto &c:p.rows) {
        if (c.size()==1) units.push_back(c[0]);
        if (c.size()==3) for (int x:c) if (x>0) leaf[x]=1;
        if (c.size()==2) for (int i:{0,1}) adj[idx(-c[i])].push_back(c[1-i]);
    }
    if (units.empty()) return false;
    // Require a link from an OR clause, allowing a single-input alias
    // at the start of an OR chain. Do not treat reverse binary conflicts
    // of a coordinate as new placement decisions.
    for (int x=1;x<=p.vars;++x) if (leaf[x]==1 && adj[idx(x)].size()==1) {
        int y=adj[idx(x)][0];
        if (y>0 && !leaf[y]) leaf[y]=2;
    }
    Row choices;
    Model coordinate(p.vars+1);
    for (int i=1;i<=p.vars;++i) {
        const auto &a=adj[idx(i)];
        if (!leaf[i] || a.size()<4 || a.size()>16) continue;
        choices.push_back(i);
        for (int y:a) coordinate[std::abs(y)]=1;
    }
    if (choices.size()<16 || choices.size()>4096 || 6*int(choices.size())<p.vars) return false;
    // Index projected arcs once. Re-scanning all reverse exclusions
    // for every placement would spend the budget on irrelevant targets.
    Rows projected(adj.size());
    for (size_t u=0;u<adj.size();++u) for (int y:adj[u])
        if (coordinate[std::abs(y)]) projected[u].push_back(y);
    int fuel=4000000;
    Model mark(p.vars+1);
    auto close=[&](Row &q,bool local) {
        for (size_t j=0;j<q.size();++j) {
            int v=std::abs(q[j]);
            if (mark[v]*q[j]<0) return false;
            if (mark[v]) continue;
            mark[v]=q[j]>0 ? 1:-1;
            for (int y:(local?projected:adj)[idx(q[j])]) {
                if (--fuel<0) return false;
                if (mark[std::abs(y)]*y<=0) q.push_back(y);
            }
        }
        return true;
    };
    std::map<Row,std::map<Row,int>> groups;
    for (int x:choices) {
        if (coordinate[x]) continue;
        Row q{x};
        if (close(q,true)) {
            Row key,sign;
            for (int y:q) if (x!=y) key.push_back(std::abs(y));
            std::sort(key.begin(),key.end());
            key.erase(std::unique(key.begin(),key.end()),key.end());
            if (key.size()>=4 && key.size()<=64) {
                for (int v:key) sign.push_back(mark[v]);
                groups[key].emplace(std::move(sign),x);
            }
        }
        if (fuel<0) return false;
        for (int y:q) mark[std::abs(y)]=0;
    }
    if (groups.size()<3 || groups.size()>128 || !close(units,false)) return false;
    std::set<Row> seen;
    Row placed;
    for (const auto &group:groups) {
        if (group.second.size()<4) return false;
        for (const auto &[sign,x]:group.second) {
            if (seen.count(sign) || mark[x]<0) continue;
            Row q{x};
            if (!close(q,false)) return false;
            seen.insert(sign);
            placed.push_back(x);
            break;
        }
    }
    if (placed.size()<3 || !p.complete(placed,answer,64)) return false;
    st.distinct=int(placed.size());
    st.columns=int(groups.size());
    return true;
}
} // namespace

int packing_scan(const Formula &p,Model &model,Stats &st,FILE *proof,bool lrat) {
    if (p.vars>16000 || p.rows.size()>40000) return 0;
    Rows bucket(41);
    size_t pairs=0,literals=0;
    for (int i=0;i<int(p.rows.size());++i) {
        size_t k=p.rows[i].size();
        if (k>=4 && k<=40) bucket[k].push_back(i+1);
        pairs+=k==2;
        literals+=k;
    }
    if (pairs*2<p.rows.size() || literals>200000) return 0;
    if (pairs*4>=3*p.rows.size() &&
        std::all_of(p.rows.begin(),p.rows.end(),[](const Row &r){return r.size()<=3;}) &&
        window_model(p,model,st)) return 10;
    for (int m=40;m>=4;--m) {
        int n=int(bucket[m].size());
        if (n<2 || n>=m || n*2<m || pairs<size_t(n*m)) continue;
        try {
            Packing a(p,bucket[m],m);
            Budget b(a);
            Words search(b,model);
            int last=search.visit();
            if (last) b.write(proof,lrat,st);
            st.patterns=n;
            st.groups=b.g;
            st.columns=m;
            st.nodes=search.nodes;
            return last?20:10;
        } catch (const Miss &) {
            return 0;
        }
    }
    return 0;
}
} // namespace atlas
