// Offline diagnostic. No residual or learnt clause is exported to a solver.
#pragma once
#include "../../native_sat/input.hpp"
#include <queue>
#include <set>
#include <numeric>
#include <iostream>

namespace pocket {
using atlas::Row;
using atlas::Rows;
using Count = int64_t;
struct Conflict {};
struct Database {
    int n, fixed=0, bve=0;
    Rows rows, occ;
    Row units, todo;
    std::vector<char> pending;
    atlas::Model val;
    bool schedule=false;
    explicit Database(atlas::Dimacs &src)
        : n(src.vars),occ(n+1),pending(n+1),val(n+1) {
        rows.reserve(src.clauses);
        Row c,seen(n+1);
        bool taut=false;
        src.read([&](int x){
            if (x) {
                int v=std::abs(x);
                if (seen[v]==-x) taut=true;
                if (!seen[v]) { c.push_back(x); seen[v]=x; }
                return;
            }
            for (int l:c) seen[std::abs(l)]=0;
            if (!taut) insert(c);
            taut=false;
            c.clear();
        });
        propagate();
    }
    void touch(int x) {
        int v=std::abs(x);
        if (schedule && !pending[v] && !val[v]) {
            pending[v]=true;
            todo.push_back(v);
        }
    }
    void insert(const Row &c) {
        if (c.empty()) throw Conflict{};
        if (c.size()==1) units.push_back(c.front());
        for (int l:c) {
            occ[std::abs(l)].push_back(int(rows.size()));
            touch(l);
        }
        rows.push_back(c);
    }
    void erase(Row &c) {
        if (schedule) for (int l:c) touch(l);
        c.clear(); // occurrence lists are lazy, row IDs never recycled
    }
    void propagate() {
        while (!units.empty()) {
            int x=units.back(), v=std::abs(x);
            units.pop_back();
            if (val[v]*x<0) throw Conflict{};
            if (val[v]) continue;
            val[v]=x>0?1:-1;
            ++fixed;
            for (int id:occ[v]) {
                Row &c=rows[id];
                if (c.empty()) continue;
                auto it=std::find_if(c.begin(),c.end(),[&](int l){return std::abs(l)==v;});
                if (it==c.end()) throw std::logic_error("stale live occurrence");
                if (*it==x) { erase(c); continue; }
                *it=c.back();
                c.pop_back();
                if (c.empty()) throw Conflict{};
                if (c.size()==1) units.push_back(c.front());
                if (schedule) for (int l:c) touch(l);
            }
            occ[v].clear();
        }
    }
    // Complete resolution on <=3 distinct live neighbours. Deduplicate
    // resolvents locally, reject any increase in the live clause count.
    bool eliminate(int v) {
        Row vars;
        std::set<Row> pos,neg,res;
        int original=0;
        for (int id:occ[v]) {
            const Row &c=rows[id];
            if (c.empty()) continue;
            if (c.size()>4) return false;
            ++original;
            Row side;
            bool plus=false;
            for (int l:c) {
                int u=std::abs(l);
                if (u==v) { plus=l>0; continue; }
                if (std::find(vars.begin(),vars.end(),u)==vars.end()) {
                    if (vars.size()==3) return false;
                    vars.push_back(u);
                }
                side.push_back(l);
            }
            std::sort(side.begin(),side.end());
            (plus?pos:neg).insert(std::move(side));
        }
        if (!original) return false;
        for (auto &a:pos) for (auto &b:neg) {
            Row c;
            std::set_union(a.begin(),a.end(),b.begin(),b.end(),std::back_inserter(c));
            if (std::any_of(c.begin(),c.end(),[&](int l){
                    return std::binary_search(c.begin(),c.end(),-l);})) continue;
            res.insert(std::move(c));
            if (int(res.size())>original) return false;
        }
        for (int id:occ[v]) erase(rows[id]);
        occ[v].clear();
        for (auto &c:res) insert(c);
        ++bve;
        return true;
    }
    void simplify() {
        schedule=true;
        for (int i=n;i>=1;--i) touch(i);
        while (!todo.empty()) {
            int v=todo.back();
            todo.pop_back();
            pending[v]=false;
            if (!val[v] && eliminate(v)) propagate();
        }
        schedule=false;
    }
};

constexpr int MAX_WIDTH=14, MAX_BOUNDARY=10, MAX_INTERIOR=200, MIN_INTERIOR=5;
struct Node {
    Row adj;
    int rank=0, subtree=1, parent=0, first=0, sibling=0;
    bool pinned=false, live=false;
    void link(int w) {
        if (pinned || std::find(adj.begin(),adj.end(),w)!=adj.end()) return;
        if (adj.size()>=48) { pinned=true; adj.clear(); }
        else adj.push_back(w);
    }
};

// A subtree in the minimum-degree elimination forest is a connected
// region. Its entire external boundary is the later set of its root.
struct Forest {
    std::vector<Node> nodes;
    Row order;
    Count literals=0, clauses=0;
    int active=0, pins=0;
    explicit Forest(const Database &db):nodes(db.n+1) {
        for (auto &c:db.rows) if (!c.empty()) {
            ++clauses;
            literals+=c.size();
            for (int l:c) {
                Node &u=nodes[std::abs(l)];
                u.live=true;
                if (c.size()>49) u.pinned=true;
                if (u.pinned) continue;
                for (int x:c) if (l!=x) u.link(std::abs(x));
            }
        }
        // High degree vertices remain as external vertices forever.
        // Their neighbours keep the edge even if the reverse list is dropped.
        std::priority_queue<std::pair<int,int>> heap;
        auto push=[&](int v) {
            auto &u=nodes[v];
            if (u.live && !u.pinned && u.adj.size()<=MAX_WIDTH)
                heap.emplace(-int(u.adj.size()),-v);
        };
        for (int v=1;v<=db.n;++v) {
            active+=nodes[v].live;
            push(v);
        }
        while (!heap.empty()) {
            auto [key,neg]=heap.top();
            heap.pop();
            int v=-neg;
            Node &x=nodes[v];
            if (x.rank || x.pinned || int(x.adj.size())!=-key) continue;
            order.push_back(v);
            x.rank=int(order.size());
            for (int w:x.adj) {
                auto &y=nodes[w];
                if (y.pinned) continue;
                auto it=std::find(y.adj.begin(),y.adj.end(),v);
                if (y.rank || it==y.adj.end()) throw std::logic_error("asymmetric fill");
                y.adj.erase(it);
                for (int u:x.adj) if (u!=w) y.link(u);
                push(w);
            }
        }
        for (auto &x:nodes) pins+=x.pinned;
        for (int v:order) {
            auto &x=nodes[v];
            for (int w:x.adj) if (nodes[w].rank &&
                    (!x.parent || nodes[w].rank<nodes[x.parent].rank)) x.parent=w;
            if (x.parent) {
                Node &p=nodes[x.parent];
                p.subtree+=x.subtree;
                x.sibling=p.first;
                p.first=v;
            }
        }
    }
    bool candidate(int v) const {
        auto &x=nodes[v];
        return x.subtree>=MIN_INTERIOR && x.subtree<=MAX_INTERIOR && x.adj.size()<=MAX_BOUNDARY;
    }
    void collect(int v,Row &inside) const {
        for (int w=nodes[v].first;w;w=nodes[w].sibling) collect(w,inside);
        inside.push_back(v);
    }
    Row select(int &eligible) const {
        Row chosen;
        std::vector<char> taken(nodes.size());
        for (auto it=order.rbegin();it!=order.rend();++it) {
            int v=*it;
            auto &u=nodes[v];
            if (candidate(v)) ++eligible;
            if (taken[u.parent]) taken[v]=true;
            else if (candidate(v)) {
                chosen.push_back(v);
                taken[v]=true;
            }
        }
        return chosen;
    }
};
} // namespace pocket
