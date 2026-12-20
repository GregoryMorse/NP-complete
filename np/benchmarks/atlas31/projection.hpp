#pragma once
// Exact existential projection of disjoint regions. Census only.
#include "compare.hpp"

namespace pocket {
// Store a truth table only for a bucket's surviving neighbours.
using Table = std::vector<unsigned char>;
struct Projection {
    const Database &db;
    const Forest &f;
    Row bit, local;
    Rows premises;
    int width=0, inputs=0, literals=0, cells=0;

    Projection(const Database &db,const Forest &f):db(db),f(f),bit(db.n+1,-1),local(db.n+1,-1) {}

    Table project(const Row &order) {
        width=inputs=literals=cells=0;
        premises.clear();
        std::vector<Table> good(order.size());
        for (int i=0;i<int(order.size());++i) {
            int v=order[i];
            local[v]=i;
            auto &u=f.nodes[v];
            int d=int(u.adj.size()), len=1<<d;
            width=std::max(width,d);
            cells+=len;
            Table pair(2*len,1);
            bit[v]=0;
            for (int j=0;j<d;++j) bit[u.adj[j]]=j+1;
            for (int id:db.occ[v]) {
                const Row &c=db.rows[id];
                if (c.empty()) continue;
                if (std::any_of(c.begin(),c.end(),[&](int x){
                    int rank=f.nodes[std::abs(x)].rank;
                    return rank && rank<u.rank;
                })) continue;
                ++inputs;
                premises.push_back(c);
                literals+=int(c.size());
                int fixed=0,free=2*len-1;
                for (int x:c) {
                    int j=bit[std::abs(x)];
                    if (j<0) throw std::logic_error("clause outside bag");
                    free&=~(1<<j);
                    if (x<0) fixed|=1<<j;
                }
                for (int a=free;;a=(a-1)&free) {
                    pair[a|fixed]=0;
                    if (!a) break;
                }
            }
            for (int w=u.first; w; w=f.nodes[w].sibling) {
                Row bits;
                for (int x:f.nodes[w].adj) {
                    if (bit[x]<0) throw std::logic_error("child outside bag");
                    bits.push_back(bit[x]);
                }
                auto &child=good.at(local[w]);
                for (int a=0;a<2*len;++a) if (pair[a]) {
                    int k=0;
                    for (int j=0;j<int(bits.size());++j) k|=((a>>bits[j])&1)<<j;
                    pair[a]=child[k];
                }
            }
            for (int j=0;j<len;++j) pair[j]=pair[2*j] || pair[2*j+1];
            pair.resize(len);
            good[i]=std::move(pair);
            bit[v]=-1;
            for (int x:u.adj) bit[x]=-1;
        }
        return std::move(good.back());
    }
};

struct Cover {
    Rows clauses;
    int units=0,binaries=0, literals=0;
    Cover(const Row &boundary,const Table &good) {
        int b=int(boundary.size()), n=1<<b, all=n-1;
        Table uncovered(n);
        for (int a=0;a<n;++a) uncovered[a]=!good[a];
        auto impossible=[&](int mask,int value) {
            int free=all^mask;
            for (int s=free;;s=(s-1)&free) {
                if (good[s|value]) return false;
                if (!s) return true;
            }
        };
        auto add=[&](int mask,int value) {
            Row c;
            for (int i=0;i<b;++i) if ((mask>>i)&1)
                c.push_back((value>>i)&1?-boundary[i]:boundary[i]);
            literals+=int(c.size());
            clauses.push_back(std::move(c));
            int free=all^mask;
            for (int s=free;;s=(s-1)&free) {
                uncovered[s|value]=0;
                if (!s) break;
            }
        };
        // Include all forced bits and all prime binary implicates.
        // Primarity here means neither of the corresponding units holds.
        int forced=0;
        for (int i=1;i<n;i*=2) for (int v:{0,i}) if (impossible(i,v)) {
            add(i,v); ++units; forced|=i;
        }
        for (int i=1;i<n;i*=2) for (int j=1;j<i;j*=2) if (!(forced&(i|j)))
            for (int v:{0,i,j,i|j}) if (impossible(i|j,v)) { add(i|j,v); ++binaries; }
        // Cover remaining forbidden valuations by greedily dropping bits.
        // This is exact but makes no claim to a minimum-cardinality cover.
        for (int a=0;a<n;++a) if (uncovered[a]) {
            int mask=all;
            for (int i=1;i<n;i*=2) if (impossible(mask^i,a&(mask^i))) mask^=i;
            add(mask,a&mask);
        }
    }
};

} // namespace pocket
