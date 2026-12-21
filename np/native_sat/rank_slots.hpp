#pragma once
#include "rank_tree.hpp"
#include "stream.hpp"

namespace atlas::ranks {
// A slot has one literal per possible occupant. Each pair is excluded.
// The same input may be routed to several slots across different branches.
struct Slot {
    Row vertex,lit,mutex;
    int exclude(int i,int j) const {
        if (i<j) std::swap(i,j);
        return mutex.at(i*(i-1)/2+j);
    }
};
struct Routing {
    std::vector<Slot> slots;
    Row demand; // x_i -> OR of i's literals. Zero if one literal is x_i.
    Routing(int h,int n):slots(h),demand(n+1) {}
};

struct Forest {
    std::vector<Tree> trees;
    int h=0, leaves=0;
    bool find(const Rows &edges,int limit) {
        Search s(edges,6000);
        s.clique=true;
        const auto parts=s.components();
        for (auto &v:parts) if (v.size()>96) return false;
        int lower=0;
        for (auto &v:parts) {
            trees.push_back(s.start(v));
            lower+=int(trees.back().lower.size());
            h+=trees.back().slots;
        }
        // Spend a little on every component before attempting deeper
        // trees. Stop as soon as the sum of certified capacities suffices.
        int left=int(s.fuel);
        for (int cap:{15,63,255,1023,4095}) {
            if (lower>limit) return false;
            for (auto &t:trees) {
                while (h>limit && t.slots>int(t.lower.size())) {
                    if (left<=0) return false;
                    s.fuel=std::min(cap,left);
                    int before=s.visits,lo=int(t.lower.size());
                    bool reduced;
                    try {
                        reduced=s.tighten(t,t.slots-1);
                    } catch (Search::Limit &) {
                        left-=s.visits-before;
                        break;
                    }
                    left-=s.visits-before;
                    lower+=int(t.lower.size())-lo;
                    if (!reduced) break;
                    --h;
                }
            }
            if (h<=limit) break;
        }
        for (auto &t:trees) leaves+=(int(t.nodes.size())+1)/2;
        return h<=limit && leaves<=2000;
    }
};

// Independently reconstruct the active set on each path. The search
// heuristic and lower bounds do not participate in proof checking.
class Join {
    const Rows &edge;
    const Row &x;
    int n;
    Emit &out;
    int work=500000;
    struct Invalid {};
    using Set=Search::Set;
    struct Wire {
        int vertex,idx[2]={-1,-1},forward[2]={},back[2]={};
    };

    // Greedy slot alignment reduces the number of split wires. Any
    // bijection is sound, including the identity.
    static void align(std::vector<Slot> &a,std::vector<Slot> &b) {
        for (size_t j=0;j<a.size();++j) {
            Set members;
            for (int v:a[j].vertex) members.set(v);
            int best=-1;
            size_t pick=j;
            for (size_t k=j;k<b.size();++k) {
                int score=0;
                for (int v:b[k].vertex) if (members[v]) ++score;
                if (score>best) { best=score; pick=k; }
            }
            std::swap(b[j],b[pick]);
        }
    }

    // z = ITE(x[pivot], a, b). Missing entries are constant false.
    // The pivot itself has a free slot on yes, and is absent on no.
    int mux(Wire &w,const Slot *side[2],int pivot) {
        int a=w.idx[0]<0?0:side[0]->lit[w.idx[0]];
        int b=w.idx[1]<0?0:side[1]->lit[w.idx[1]];
        if (a==b || w.vertex==pivot) return a;
        int z=++out.vars, test=x[pivot];
        Row hints;
        if (a) {
            w.forward[0]=out.add({z,-test,-a});
            hints.push_back(-w.forward[0]);
        }
        if (b) {
            w.forward[1]=out.add({z,test,-b});
            hints.push_back(-w.forward[1]);
        }
        w.back[0]=a?out.add({-z,-test,a},hints):out.add({-z,-test},hints);
        w.back[1]=b?out.add({-z,test,b},hints):out.add({-z,test},hints);
        return z;
    }

    static void conflict(Row &h,const Wire &u,const Wire &v,const Slot &s,int d) {
        if (u.idx[d]<0) { h.push_back(u.back[d]); return; }
        if (v.idx[d]<0) { h.push_back(v.back[d]); return; }
        if (u.back[d]) h.push_back(u.back[d]);
        if (v.back[d]) h.push_back(v.back[d]);
        h.push_back(s.exclude(u.idx[d],v.idx[d]));
    }

    void mergeSlot(Slot &dst,const Slot &a,const Slot &b,int pivot,Rows hints[2],Rows &rows) {
        const Slot *side[2]={&a,&b};
        std::vector<Wire> wires;
        Row index(n+1,-1);
        for (int d:{0,1}) for (int i=0;i<int(side[d]->vertex.size());++i) {
            int v=side[d]->vertex[i];
            if (index[v]<0) {
                index[v]=int(wires.size());
                wires.push_back(Wire{v});
            }
            wires[index[v]].idx[d]=i;
        }
        int count=int(wires.size());
        work-=count*(count+1)/2;
        if (work<0) throw Invalid{};
        for (int i=0;i<count;++i) {
            auto &u=wires[i];
            int z=mux(u,side,pivot);
            dst.vertex.push_back(u.vertex);
            dst.lit.push_back(z);
            rows[u.vertex].push_back(z);
            for (int d:{0,1}) if (u.forward[d]) hints[d][u.vertex].push_back(u.forward[d]);
            for (int j=0;j<i;++j) {
                const auto &v=wires[j];
                int id;
                if (u.vertex==pivot || v.vertex==pivot)
                    id=(u.vertex==pivot?v:u).back[0];
                else if (!u.back[0] && !v.back[0])
                    id=a.exclude(u.idx[0],v.idx[0]);
                else {
                    Row yes,no;
                    conflict(yes,u,v,a,0);
                    no.push_back(out.add({-z,-dst.lit[j],-x[pivot]},yes));
                    conflict(no,u,v,b,1);
                    id=out.add({-z,-dst.lit[j]},no);
                }
                if (!id) throw Invalid{};
                dst.mutex.push_back(id);
            }
        }
    }

    Routing visit(const Tree &tree,int &cursor,Set live,int slots) {
        if (cursor>=int(tree.nodes.size()) || slots<0) throw Invalid{};
        const auto &node=tree.nodes[cursor++];
        Routing r(slots,n);
        int v=node.pivot;
        if (!v) {
            if (int(node.groups.size())>slots) throw Invalid{};
            for (size_t g=0;g<node.groups.size();++g) {
                auto &s=r.slots[g];
                for (int i:node.groups[g]) {
                    if (i<1 || i>n || !live[i]) throw Invalid{};
                    live.reset(i);
                    for (int j:s.vertex) {
                        if (!edge[i][j]) throw Invalid{};
                        s.mutex.push_back(edge[i][j]);
                    }
                    s.vertex.push_back(i);
                    s.lit.push_back(x[i]);
                }
            }
            if (live.any()) throw Invalid{};
            return r;
        }
        if (v<1 || v>n || !live[v] || !slots || node.yes!=cursor) throw Invalid{};
        Set no=live;
        no.reset(v);
        Set yes=no;
        for (int i:tree.vertices) if (edge[v][i]) yes.reset(i);
        auto a=visit(tree,cursor,yes,slots-1);
        if (node.no!=cursor) throw Invalid{};
        auto b=visit(tree,cursor,no,slots);
        a.slots.push_back(Slot{{v},{x[v]},{}});
        align(a.slots,b.slots);
        Rows hints[2]={Rows(n+1),Rows(n+1)},rows(n+1);
        for (int j=0;j<slots;++j) mergeSlot(r.slots[j],a.slots[j],b.slots[j],v,hints,rows);
        for (int i:tree.vertices) if (live[i] && i!=v) {
            Row &row=rows[i];
            if (row.empty()) throw Invalid{};
            if (std::find(row.begin(),row.end(),x[i])!=row.end()) continue;
            row.push_back(-x[i]);
            int id=edge[v][i];
            if (!id) {
                if (a.demand[i]) hints[0][i].push_back(a.demand[i]);
                row.push_back(-x[v]);
                id=out.add(row,hints[0][i]);
                row.pop_back();
            }
            Row proof{id};
            proof.insert(proof.end(),hints[1][i].begin(),hints[1][i].end());
            if (b.demand[i]) proof.push_back(b.demand[i]);
            r.demand[i]=out.add(row,proof);
        }
        return r;
    }

public:
    Join(const Rows &edge,const Row &x,Emit &out):edge(edge),x(x),n(int(x.size())-1),out(out) {}
    bool compile(const Forest &forest,Routing &r) {
        try {
            Set seen;
            for (auto &t:forest.trees) {
                Set live;
                for (int i:t.vertices) {
                    if (i<1 || i>n || seen[i]) return false;
                    live.set(i);
                    seen.set(i);
                }
                int cursor=0;
                auto part=visit(t,cursor,live,t.slots);
                if (cursor!=int(t.nodes.size())) return false;
                for (int v:t.vertices) r.demand[v]=part.demand[v];
                for (auto &s:part.slots) r.slots.push_back(std::move(s));
            }
            return int(seen.count())==n && int(r.slots.size())==forest.h;
        } catch (Invalid &) { return false; }
    }
};
} // namespace atlas::ranks
