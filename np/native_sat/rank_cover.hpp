#pragma once
#include "atlas.hpp"
#include <bitset>

namespace atlas::ranks {
// A partition is only a proposal. The caller checks every pair against
// original signed clauses. Failure to find one is always inconclusive.
class Cover {
    using Set = std::bitset<513>; // positions 1..n
    int n,limit,work=4000000;
    Set all;
    std::vector<Set> adj,cliques;
    Rows containing;
    struct Limit {};
    void charge(int cost=1) {
        work-=cost;
        if (work<0) throw Limit{};
    }

    // Pivoted Bron-Kerbosch. Limit both the number of maximal cliques
    // and work spent reaching them, including unsuccessful branches.
    void enumerate(Set path,Set p,Set excluded) {
        charge(n);
        if (p.none()) {
            if (excluded.none()) {
                if (cliques.size()>=4096) throw Limit{};
                cliques.push_back(path);
            }
            return;
        }
        int pivot=0,score=-1;
        for (int v=1;v<=n;++v) if (p[v] || excluded[v]) {
            int size=int((adj[v]&p).count());
            if (size>score) { pivot=v; score=size; }
        }
        Set choices=p & ~adj[pivot];
        for (int v=1;v<=n;++v) if (choices[v]) {
            enumerate(path|Set().set(v),p&adj[v],excluded&adj[v]);
            p.reset(v);
            excluded.set(v);
        }
    }

    // Order ties by control position, independent of DIMACS numbering.
    bool peel(bool reverse, bool reciprocal) {
        Set left=all;
        Row deg(n+1);
        chosen.clear();
        while (left.any() && int(chosen.size())<limit) {
            charge(n);
            int v=0;
            for (int i=1;i<=n;++i) if (left[i]) {
                deg[i]=int((adj[i]&left).count());
                if (!v || deg[i]<deg[v] || (reverse && deg[i]==deg[v])) v=i;
            }
            Set best;
            int value=0;
            for (int j:containing[v]) {
                charge(n);
                Set c=cliques[j]&left;
                if (c.count()<best.count()) continue;
                int score=0;
                for (int i=1;i<=n;++i) if (c[i])
                    score+=reciprocal ? 1024/(1+deg[i]) : -deg[i];
                if (c.count()>best.count() || score>value) { best=c; value=score; }
            }
            chosen.push_back(best);
            left &= ~best;
        }
        return left.none();
    }

    bool branch(Set left,int room) {
        if (left.none()) return true;
        if (!room || ++nodes>2000) return false;
        int v=0;
        charge(n);
        for (int i=1;i<=n;++i) if (left[i] &&
            (!v || containing[i].size()<containing[v].size())) v=i;
        std::vector<Set> options;
        for (int j:containing[v]) {
            Set c=cliques[j]&left;
            charge(1+int(options.size()));
            if (std::any_of(options.begin(),options.end(),[&](Set a){return (a&c)==c;})) continue;
            options.erase(std::remove_if(options.begin(),options.end(),
                           [&](Set a){return (a&c)==a;}),options.end());
            options.push_back(c);
        }
        std::stable_sort(options.begin(),options.end(),[](Set a,Set b){return a.count()>b.count();});
        for (Set c:options) {
            chosen.push_back(c);
            if (branch(left&~c,room-1)) return true;
            chosen.pop_back();
            if (nodes>2000) break;
        }
        return false;
    }

    std::vector<Set> chosen;
public:
    int nodes=0;
    explicit Cover(const Rows &edges,int bound):n(int(edges.size())-1),limit(bound),
                                               adj(n+1),containing(n+1) {
        for (int i=1;i<=n;++i) {
            all.set(i);
            for (int j=1;j<=n;++j) if (edges[i][j]) adj[i].set(j);
        }
    }
    // Each copy of a clique consumes one unit of the residual demand
    // of every unsaturated member. Ties favor fresh incidences. Copies
    // are allowed and need not form a Krausz decomposition.
    bool multi(const Row &part,int d,int cap,Rows &groups,int &budget) const {
        Row need(n+1);
        for (int v:part) need[v]=d;
        int left=d*int(part.size());
        while (left && int(groups.size())<cap) {
            int best=-1,size=0,score=0;
            for (int j=0;j<int(cliques.size());++j) {
                if ((budget-=n)<0) return false;
                int a=0,b=0;
                for (int v:part) if (need[v] && cliques[j][v]) {
                    ++a;
                    b+=need[v];
                }
                if (a>size || (a==size && b>score)) { best=j; size=a; score=b; }
            }
            if (best<0) return false;
            groups.emplace_back();
            for (int v:part) if (need[v] && cliques[best][v]) {
                groups.back().push_back(v);
                --need[v];
                --left;
            }
        }
        return !left;
    }

    bool find(Rows &members) {
        try {
            enumerate({},all,{});
            for (int j=0;j<int(cliques.size());++j)
                for (int v=1;v<=n;++v) if (cliques[j][v]) containing[v].push_back(j);
            if (!peel(false,false) && !peel(true,false) &&
                !peel(false,true) && !peel(true,true)) {
                chosen.clear();
                if (!branch(all,limit)) return false;
            }
        } catch (Limit &) { return false; }
        for (Set c:chosen) {
            members.emplace_back();
            for (int v=1;v<=n;++v) if (c[v]) members.back().push_back(v);
        }
        return true;
    }
};
} // namespace atlas::ranks
