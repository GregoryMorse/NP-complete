#pragma once
#include "choices.hpp"
#include <unordered_map>

namespace atlas::choices {

// Stable IDs in a temporary subformula. Every new row has an ordered RUP
// explanation. A failed search publishes nothing, including root units.
class Implications {
    struct Arc { int to,id; };
    std::vector<std::vector<Arc>> graph;
    Row seen, parent, via, canonical;
    int epoch=0, fuel=3000000;
    std::unordered_map<uint64_t,int> direct;

    void charge(int n=1) { if ((fuel-=n)<0) throw Limit{}; }

    void link(int a,int b,int id) {
        if (direct.emplace(Domains::key(a,b),id).second)
            graph[slot(a)].push_back({b,id});
    }

    // One BFS per source. Reconstruct only paths requested by a witness.
    Row visit(int source) {
        ++epoch;
        Row q{source};
        seen[slot(source)]=epoch;
        for (size_t j=0;j<q.size();++j) {
            int x=q[j];
            const auto &edges=graph[slot(x)];
            charge(1+int(edges.size()));
            for (auto [y,id]:edges) {
                int v=slot(y);
                if (seen[v]==epoch) continue;
                seen[v]=epoch;
                via[v]=id;
                parent[v]=x;
                q.push_back(y);
            }
        }
        return q;
    }

    int path(int a,int b,int &source) {
        auto key=Domains::key(a,b);
        auto it=direct.find(key);
        if (it!=direct.end()) return it->second;
        if (source!=a) { visit(a); source=a; }
        if (seen[slot(b)]!=epoch) throw Limit{};
        Row hints;
        for (int v=b;v!=a;v=parent[slot(v)]) {
            charge();
            hints.push_back(via[slot(v)]);
        }
        std::reverse(hints.begin(),hints.end());
        int id=trace.add({-a,b},std::move(hints));
        direct[key]=direct[Domains::key(-b,-a)]=id;
        return id;
    }

    // Iterative Kosaraju. The reverse neighbours of x are complements
    // of successors of -x. Representatives are chosen in opposite pairs.
    void aliases() {
        Row order, next(graph.size());
        for (int x=1;x<=p.vars;++x) for (int start:{x,-x}) {
            if (seen[slot(start)]) continue;
            Row stack{start};
            seen[slot(start)]=1;
            while (!stack.empty()) {
                int v=stack.back(),s=slot(v);
                if (next[s]==int(graph[s].size())) {
                    order.push_back(v);
                    stack.pop_back();
                } else {
                    int w=graph[s][next[s]++].to;
                    if (!seen[slot(w)]) { stack.push_back(w); seen[slot(w)]=1; }
                }
            }
        }
        std::fill(seen.begin(),seen.end(),0);
        for (auto it=order.rbegin();it!=order.rend();++it) {
            int start=*it;
            if (canonical[slot(start)]) continue;
            Row q{start};
            canonical[slot(start)]=start;
            for (size_t i=0;i<q.size();++i)
                for (auto [w,id]:graph[slot(-q[i])]) if (!canonical[slot(-w)]) {
                    canonical[slot(-w)]=start;
                    q.push_back(-w);
                }
            int rep=q.front();
            for (int x:q) if (std::abs(x)<std::abs(rep)) rep=x;
            for (int x:q) {
                if (canonical[slot(-x)]) throw Limit{};
                canonical[slot(x)]=rep;
            }
            for (int x:q) canonical[slot(-x)]=-rep;
            merged+=int(q.size())-1;
        }
    }

    // Propagate occurrences of falsified literals. Each unit reason
    // uses earlier unit IDs followed by one input clause.
    void simplify(Row &live) {
        Row pending(p.rows.size()),fixed(graph.size()),queue;
        Rows occ(graph.size());
        auto fix=[&](int x,int id) {
            if (fixed[slot(-x)]) throw Limit{};
            if (!fixed[slot(x)]) {
                fixed[slot(x)]=id;
                queue.push_back(x);
            }
        };
        Row mark(p.vars+1);
        for (int id=1;id<=trace.offset;++id) {
            const auto &c=p.rows[id-1];
            if (c.empty()) throw Limit{};
            pending[id-1]=int(c.size());
            for (int x:c) {
                if (mark[std::abs(x)]==id) throw Limit{};
                mark[std::abs(x)]=id;
                occ[slot(x)].push_back(id);
            }
            if (c.size()==1) fix(c.front(),id);
        }
        for (size_t i=0;i<queue.size();++i)
            for (int id:occ[slot(-queue[i])]) if (--pending[id-1]==1) {
                Row hints;
                int unit=0;
                for (int x:p.rows[id-1]) {
                    if (fixed[slot(-x)]) hints.push_back(fixed[slot(-x)]);
                    else unit=x;
                }
                if (!unit) throw Limit{};
                if (!fixed[slot(unit)]) {
                    hints.push_back(id);
                    fix(unit,trace.add({unit},std::move(hints)));
                }
            }
        units=int(queue.size());
        for (int id=1;id<=trace.offset;++id) {
            const Row &c=p.rows[id-1];
            if (std::any_of(c.begin(),c.end(),[&](int x){return fixed[slot(x)];})) continue;
            Row reduced,hints;
            for (int x:c) {
                if (fixed[slot(-x)]) hints.push_back(fixed[slot(-x)]);
                else reduced.push_back(x);
            }
            if (reduced.size()<2) throw Limit{};
            int k=id;
            if (!hints.empty()) {
                hints.push_back(id);
                k=trace.add(reduced,std::move(hints));
            }
            if (reduced.size()==2) {
                link(-reduced[0],reduced[1],k);
                link(-reduced[1],reduced[0],k);
            }
            live.push_back(k);
        }
    }

public:
    const Formula &p;
    Trace trace;
    Row ids, binary;
    int units=0,merged=0,expanded=0,depth=0;
    explicit Implications(const Formula &p):graph(2*p.vars+2),seen(graph.size()),
        parent(seen),via(seen),canonical(seen),p(p),trace(p) {}

    const Row &row(int id) const {
        return id<=trace.offset?p.rows.at(id-1):trace.steps.at(id-trace.offset-1).clause;
    }

    void build(bool collapse) {
        Row live;
        simplify(live);
        if (collapse) aliases();
        int source=0;
        for (int id:live) {
            const Row &cl=row(id);
            if (cl.size()==2) { binary.push_back(id); continue; }
            if (!merged) { ids.push_back(id); continue; }
            // Copy before extending the trace, whose backing store may move.
            Row c=cl, out, hints;
            bool tautology=false;
            for (int x:c) {
                int y=canonical[slot(x)];
                if (x!=y) hints.push_back(path(x,y,source));
                if (std::find(out.begin(),out.end(),-y)!=out.end()) tautology=true;
                if (std::find(out.begin(),out.end(),y)==out.end()) out.push_back(y);
            }
            if (tautology) continue;
            if (!hints.empty()) {
                hints.push_back(id);
                id=trace.add(out,std::move(hints));
            }
            ids.push_back(id);
        }
    }

    // Unmodified input graph for consumers that retain the raw choice
    // clauses, including mandatory singleton rows.
    void build_binary(const Row *omit=nullptr) {
        for (int id=1;id<=trace.offset;++id) {
            if (omit && omit->at(id)) continue;
            const Row &c=p.rows[id-1];
            if (c.size()!=2 || std::abs(c[0])==std::abs(c[1])) continue;
            link(-c[0],c[1],id);
            link(-c[1],c[0],id);
        }
    }

    // Only selected literals can be endpoints. All intermediates,
    // including signed counter auxiliaries, remain available on paths.
    void project(const Row &owner) {
        for (int v=1;v<=p.vars;++v) for (int a:{v,-v}) {
            int r=owner[slot(a)];
            if (r<0) continue;
            for (int b:visit(a)) {
                int s=owner[slot(-b)];
                if (s<=r || excludes(a,-b)) continue;
                int source=a;
                int id=path(a,b,source);
                ++expanded;
                depth=std::max(depth,int(trace.steps[id-trace.offset-1].hints.size()));
            }
        }
    }

    // Semantic one-hot recognition does not itself need an LRAT prefix.
    // Field elimination cites only the original row and forbidden tuples.
    bool amo(const Row &xs) {
        for (size_t i=1;i<xs.size();++i) {
            bool searched=false;
            for (size_t j=0;j<i;++j) {
                if (std::abs(xs[i])==std::abs(xs[j])) return false;
                if (excludes(xs[i],xs[j])) continue;
                if (!searched) { visit(xs[i]); searched=true; }
                if (seen[slot(-xs[j])]!=epoch) return false;
            }
        }
        return true;
    }

    // Extend fixed field digits through a residual 2-CNF. Try either
    // polarity of an unset bit and roll back a contradictory closure.
    bool complete(Model &candidate) {
        Model a(p.vars+1);
        Row trail;
        auto force=[&](int x) {
            int v=std::abs(x), sign=x>0?1:-1;
            if (a[v]) return a[v]==sign;
            a[v]=int8_t(sign);
            trail.push_back(x);
            return true;
        };
        auto propagate=[&](size_t i) {
            for (;i<trail.size();++i) {
                const auto &adj=graph[slot(trail[i])];
                charge(1+int(adj.size()));
                for (auto e:adj) if (!force(e.to)) return false;
            }
            return true;
        };
        for (int v=1;v<=p.vars;++v) if (candidate[v] && !force(v*candidate[v])) return false;
        for (const auto &c:p.rows) if (c.size()==1 && !force(c.front())) return false;
        if (!propagate(0)) return false;
        for (int v=1;v<=p.vars;++v) if (!a[v]) {
            size_t mark=trail.size();
            if (force(-v) && propagate(mark)) continue;
            while (trail.size()>mark) {
                a[std::abs(trail.back())]=0;
                trail.pop_back();
            }
            if (!force(v) || !propagate(mark)) return false;
        }
        candidate.swap(a);
        return true;
    }

    bool excludes(int x,int y) const { return direct.count(Domains::key(x,-y)); }

    // Prove all pair exclusions in a slot. A sequential counter needs
    // no naming pattern and no special case for its auxiliary variables.
    void mutex(const Row &xs) {
        int source=0;
        for (size_t i=0;i<xs.size();++i) for (size_t j=0;j<i;++j) {
            int x=xs[i],y=xs[j];
            charge();
            if (std::abs(x)==std::abs(y)) throw Limit{};
            if (excludes(x,y)) continue;
            int id=path(x,-y,source);
            ++expanded;
            depth=std::max(depth,int(trace.steps[id-trace.offset-1].hints.size()));
        }
    }

    Formula materialize() const {
        if (!trace.replay()) throw Limit{};
        Formula out=p;
        for (const auto &step:trace.steps) out.rows.push_back(step.clause);
        return out;
    }
};
} // namespace atlas::choices
