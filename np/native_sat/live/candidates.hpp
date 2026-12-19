#pragma once
#include "../components.hpp"
#include <array>
#include <map>

namespace atlas::live {
// A scheduling hint only. Never infer a clause from the screen. A k-slot
// clique needs k cross exclusions per choice. Allow one missing neighbor
// for learning. Keep heterogeneous disjoint rows and near-XOR tables too.
struct Candidates {
    Row marked;
    int count=0, uniform=0, irregular=0, tables=0;

    void mark(int x) {
        if (!marked[std::abs(x)]) { marked[std::abs(x)]=1; ++count; }
    }

    explicit Candidates(const Formula &p):marked(p.vars+1) {
        using Triple=std::array<int,3>;
        std::map<Triple,unsigned> masks;
        Row deg(2*p.vars+2), owner(p.vars+1,-1);
        std::vector<std::vector<const Row *>> groups(81);
        int cells=0, rows=0, first=0;
        bool disjoint=true, mixed=false;
        for (const auto &c:p.rows) {
            if (c.size()==2) {
                if (std::abs(c[0])!=std::abs(c[1]))
                    for (int l:c) ++deg[slot(-l)];
                continue;
            }
            if (c.size()>=3 && c.size()<=80) groups[c.size()].push_back(&c);
            if (c.size()==3) {
                Triple key{c[0],c[1],c[2]};
                std::sort(key.begin(),key.end(),[](int a,int b){return std::abs(a)<std::abs(b);});
                int bits=0;
                for (int &x:key) { bits=2*bits+(x<0); x=std::abs(x); }
                if (key[0]!=key[1] && key[1]!=key[2]) masks[key]|=1u<<bits;
            }
            if (++rows>512 || c.empty() || c.size()>512) disjoint=false;
            if (!first) first=int(c.size());
            mixed |= first!=int(c.size());
            if (disjoint) for (int x:c) {
                int &i=owner[std::abs(x)];
                if (i!=-1 || ++cells>8192) disjoint=false;
                i=rows;
            }
        }
        if (mixed && disjoint) {
            int linked=0;
            for (const auto &c:p.rows) if (c.size()!=2)
                for (int x:c) linked+=deg[slot(x)]>0;
            if (linked>=rows && 2*linked>=cells) {
                irregular=rows;
                for (const auto &c:p.rows) if (c.size()!=2)
                    for (int x:c) mark(x);
            }
        }
        for (int k=3;k<=80;++k) {
            auto &g=groups[k];
            if (int(g.size())<=k) continue;
            // Each candidate must have external support. Discount the
            // common within-row AMO encoding before counting neighbors.
            Row own(2*p.vars+2,-1);
            for (int i=0;i<int(g.size());++i) for (int x:*g[i]) {
                int &v=own[slot(x)];
                v=v==-1 ? i : -2;
            }
            Row cross(own.size());
            for (const auto &c:p.rows) if (c.size()==2) {
                int x=slot(-c[0]),y=slot(-c[1]);
                if (own[x]>=0 && own[y]>=0 && own[x]!=own[y]) { ++cross[x]; ++cross[y]; }
            }
            std::vector<const Row *> pool;
            for (auto c:g)
                if (std::all_of(c->begin(),c->end(),[&](int x){return cross[slot(x)]>=k-1;}))
                    pool.push_back(c);
            if (int(pool.size())<=k) continue;
            uniform+=int(pool.size());
            for (auto c:pool) for (int x:*c) mark(x);
        }
        for (auto &[key,m]:masks) {
            auto three=[](unsigned x){ x&=x-1; return (x&(x-1))!=0; };
            if (three(m&0x69u) || three(m&0x96u)) {
                ++tables;
                for (int x:key) mark(x);
            }
        }
    }
};
} // namespace atlas::live
