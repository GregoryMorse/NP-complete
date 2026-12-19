#pragma once
#include "choices.hpp"
#include <numeric>

namespace atlas::choices {

// An untrusted Tutte-set proposer. Contract odd alternating cycles during
// augmentation, then collect outer vertices from the failed searches.
// Only the independently counted odd components enter a certificate.
class Blossom {
    const Rows &g;
    int n, fuel=3000000;
    Row mate,base,parent,outer,queue;
    void charge() { if (--fuel<0) throw Limit{}; }

    int ancestor(int x,int y) {
        Row marked(n);
        for (;;) {
            charge();
            x=base[x];
            marked[x]=1;
            if (mate[x]<0) break;
            x=parent[mate[x]];
        }
        while (!marked[base[y]]) {
            charge();
            y=parent[mate[base[y]]];
        }
        return base[y];
    }
    void mark(int v,int child,int root,Row &cycle) {
        while (base[v]!=root) {
            charge();
            cycle[base[v]]=cycle[base[mate[v]]]=1;
            parent[v]=child;
            child=mate[v];
            v=parent[child];
        }
    }
    void push(int v) {
        if (!outer[v]) { outer[v]=1; queue.push_back(v); }
    }
    int search(int root) {
        std::iota(base.begin(),base.end(),0);
        parent.assign(n,-1);
        outer.assign(n,0);
        queue.clear();
        push(root);
        for (size_t i=0;i<queue.size();++i) {
            int v=queue[i];
            for (int w:g[v]) {
                charge();
                if (base[v]==base[w] || mate[v]==w) continue;
                if (outer[w]) {
                    int r=ancestor(v,w);
                    Row cycle(n);
                    mark(v,w,r,cycle);
                    mark(w,v,r,cycle);
                    for (int u=0;u<n;++u) if (cycle[base[u]]) {
                        base[u]=r;
                        push(u);
                    }
                } else if (parent[w]<0) {
                    parent[w]=v;
                    if (mate[w]<0) return w;
                    push(mate[w]);
                }
            }
        }
        return -1;
    }

public:
    explicit Blossom(const Rows &g):g(g),n(int(g.size())),mate(n,-1),base(n) {}
    Row barrier() {
        for (int r=0;r<n;++r) if (mate[r]<0) {
            int v=search(r);
            while (v>=0) {
                charge();
                int u=parent[v],next=mate[u];
                mate[u]=v;
                mate[v]=u;
                v=next;
            }
        }
        Row exposed(n),cut(n);
        for (int r=0;r<n;++r) if (mate[r]<0) {
            if (search(r)>=0) throw Limit{};
            for (int v:queue) exposed[v]=1;
        }
        for (int i=0;i<n;++i) if (exposed[i])
            for (int v:g[i]) if (!exposed[v]) cut[v]=1;
        return cut;
    }
};

// For component i, boundary[i][j] contains the edge literals incident
// to cut vertex j. Input or normalized row IDs name the exact-one rows.
struct Barrier {
    Rows components;
    std::vector<Rows> boundary;
    int slots=0;
};
bool certify_barrier(const Formula &,const Barrier &,FILE *,bool,Stats &,const BeginProof &);
} // namespace atlas::choices
