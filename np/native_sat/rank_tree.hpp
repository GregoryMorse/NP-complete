#pragma once
#include "atlas.hpp"
#include <bitset>
#include <numeric>

namespace atlas::ranks {
// A node proves alpha(live) <= slots. At a binary split the positive
// child uses one less slot. The pivot itself occupies the spare slot.
struct Branch {
    int pivot=0,yes=-1,no=-1;
    Rows groups;
};
struct Tree {
    Row vertices;
    int slots=0;
    std::vector<Branch> nodes;
    Row lower;  // independent set, for the offline bound audit
};

struct Search {
    using Set=std::bitset<513>;
    const Rows &edge;
    int n;
    Rows adj;
    int64_t fuel;
    int visits=0, leaves=0, depth=0;
    bool clique=false;
    struct Limit {};
    explicit Search(const Rows &e,int64_t fuel):edge(e),n(int(e.size())-1),adj(n+1),fuel(fuel) {
        for (int i=1;i<=n;++i) for (int j=1;j<=n;++j)
            if (edge[i][j]) adj[i].push_back(j);
    }

    Rows components() const {
        Rows result;
        Set seen;
        for (int i=1;i<=n;++i) if (!seen[i]) {
            Row q{i};
            seen.set(i);
            for (size_t j=0;j<q.size();++j) for (int v:adj[q[j]]) if (!seen[v]) {
                q.push_back(v);
                seen.set(v);
            }
            std::sort(q.begin(),q.end());
            result.push_back(std::move(q));
        }
        return result;
    }

    // Minimum residual degree first. Intersect the open neighborhoods
    // of the current clique. A tie uses recovered control position.
    Rows partition(const Row &live,int &pivot) {
        Set left;
        Row deg(n+1);
        for (int v:live) left.set(v);
        for (int v:live) {
            for (int u:adj[v]) if (left[u]) ++deg[v];
            if (!pivot || deg[v]>deg[pivot]) pivot=v;
        }
        Rows groups;
        while (left.any()) {
            int v=0;
            for (int i:live) if (left[i] && (!v || deg[i]<deg[v])) v=i;
            Row group{v};
            for (;;) {
                int best=0;
                for (int u:adj[v]) if (left[u] && (!best || deg[u]<deg[best]) &&
                    std::all_of(group.begin(),group.end(),[&](int w){return edge[u][w];}))
                    best=u;
                if (!best) break;
                group.push_back(best);
            }
            for (int i:group) {
                left.reset(i);
                for (int j:adj[i]) --deg[j];
            }
            groups.push_back(std::move(group));
        }
        return groups;
    }

    // A counterexample is an actual independent set of size bound+1.
    bool prove(Tree &tree,const Row &live,int bound,Row &counter,int level=0) {
        if (fuel--<=0) throw Limit{};
        ++visits;
        depth=std::max(depth,level);
        if (!bound && !live.empty()) { counter={live.front()}; return false; }
        int pivot=0;
        auto groups=partition(live,pivot);
        auto &nodes=tree.nodes;
        int id=int(nodes.size());
        nodes.emplace_back();
        if (int(groups.size())<=bound) {
            nodes[id].groups=std::move(groups);
            ++leaves;
            return true;
        }
        // Optional clique split unrolled into disjoint binary decisions.
        Row choices{pivot};
        if (clique) for (auto &g:groups)
            if (std::find(g.begin(),g.end(),pivot)!=g.end()) {
                for (int i:g) if (i!=pivot) choices.push_back(i);
                break;
            }
        Row remaining=live;
        for (int v:choices) {
            Row yes;
            for (int i:remaining) if (i!=v && !edge[v][i]) yes.push_back(i);
            nodes[id].pivot=v;
            nodes[id].yes=int(nodes.size());
            if (!prove(tree,yes,bound-1,counter,level+1)) {
                counter.push_back(v);
                return false;
            }
            remaining.erase(std::find(remaining.begin(),remaining.end(),v));
            ++level;
            nodes[id].no=int(nodes.size());
            if (v!=choices.back()) {
                if (fuel--<=0) throw Limit{};
                ++visits;
                id=int(nodes.size());
                nodes.emplace_back();
            }
        }
        return prove(tree,remaining,bound,counter,level);
    }

    // Maintain valid upper and lower bounds even on a capped search.
    Tree start(const Row &v) {
        Tree t;
        t.vertices=v;
        t.nodes.emplace_back();
        int dummy=0;
        t.nodes[0].groups=partition(v,dummy);
        t.slots=int(t.nodes[0].groups.size());
        for (bool reverse:{false,true}) {
            Row independent;
            Set left;
            for (int i:v) left.set(i);
            while (left.any()) {
                int next=0,degree=n+1;
                for (int i:v) if (left[i]) {
                    int d=0;
                    for (int j:adj[i]) if (left[j]) ++d;
                    if (d<degree || (reverse && d==degree)) next=i,degree=d;
                }
                independent.push_back(next);
                left.reset(next);
                for (int j:adj[next]) left.reset(j);
            }
            if (independent.size()>t.lower.size()) t.lower=std::move(independent);
        }
        return t;
    }

    bool tighten(Tree &best,int bound) {
        Tree t;
        Row counter;
        if (prove(t,best.vertices,bound,counter)) {
            best.nodes=std::move(t.nodes);
            best.slots=bound;
            return true;
        }
        best.lower=std::move(counter);
        return false;
    }
};
} // namespace atlas::ranks
