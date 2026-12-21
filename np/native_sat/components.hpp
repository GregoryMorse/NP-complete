#pragma once
#include "domains.hpp"

namespace atlas {
// A choice clause may have just one option. In a nonuniform collection
// with disjoint variables, try treating every nonbinary clause as a row.
// Binary clauses touching other signed literals can safely be ignored.
// Accept a component as a slot only after checking every pair of members.
inline bool component_hall(const Formula &p, Stats &st, FILE *proof, bool lrat, const BeginProof &begin={},
                           const Row *binary_demands=nullptr) {
    if (p.vars>(binary_demands?100000:30000) || p.rows.size()>250000) return false;
    Domains d;
    d.owner.assign(2*p.vars+2,-1);
    bool varied=false;
    for (int id=1;id<=int(p.rows.size());++id) {
        const auto &row=p.rows[id-1];
        if (row.size()==2 && !(binary_demands && id<int(binary_demands->size()) && (*binary_demands)[id])) continue;
        if (row.empty() || row.size()>512 || d.rows.size()>=512) return false;
        if (!d.rows.empty() && row.size()!=d.rows.front().size()) varied=true;
        for (int x : row) {
            if (d.owner[slot(x)]>=0 || d.owner[slot(-x)]>=0 || ++d.cells>8192) return false;
            d.owner[slot(x)]=int(d.rows.size());
        }
        d.rows.push_back(row);
    }
    if (!varied && !begin) return false;
    Rows edges(d.owner.size());
    for (const auto &c : p.rows) if (c.size()==2) {
        int a=-c[0], b=-c[1];
        if (a==b || d.owner[slot(a)]<0 || d.owner[slot(b)]<0) continue;
        if (begin && d.owner[slot(a)]==d.owner[slot(b)]) continue;
        edges[slot(a)].push_back(b);
        edges[slot(b)].push_back(a);
    }
    if (binary_demands) {
        // Ignore isolated cross-slot exclusions. A triangle only proposes
        // membership. Full pairwise coverage is still checked below.
        for (auto &row:d.rows) for (int x:row) {
            Row &adj=edges[slot(x)];
            if (adj.size()>64) return false;
            std::sort(adj.begin(),adj.end());
            adj.erase(std::unique(adj.begin(),adj.end()),adj.end());
        }
        Rows kept(edges.size());
        for (auto &row:d.rows) for (int x:row) {
            const Row &adj=edges[slot(x)];
            for (int y:adj) {
                const Row &other=edges[slot(y)];
                for (int z:adj) if (std::binary_search(other.begin(),other.end(),z)) {
                    kept[slot(x)].push_back(y);
                    break;
                }
            }
        }
        edges.swap(kept);
    }
    Matching m(d);
    Row last(d.rows.size(),-1);
    for (const auto &row : d.rows) for (int x : row) {
        if (m.col[slot(x)]>=0) continue;
        int id=int(m.columns.size());
        m.col[slot(x)]=id;
        Row group{x};
        for (size_t i=0; i<group.size(); ++i) {
            int v=slot(group[i]), r=d.owner[v];
            if (last[r]==id) return false;
            last[r]=id;
            auto &adj=edges[v];
            std::sort(adj.begin(),adj.end());
            adj.erase(std::unique(adj.begin(),adj.end()),adj.end());
            for (int y : adj) if (m.col[slot(y)]<0) {
                m.col[slot(y)]=id;
                group.push_back(y);
            }
        }
        // In this simple undirected component full degree certifies a clique.
        for (int a : group) if (edges[slot(a)].size()+1!=group.size()) return false;
        m.columns.push_back(std::move(group));
    }
    if (!m.refute(proof,st,p,lrat,begin?begin:BeginProof([]{}),binary_demands!=nullptr)) return false;
    st.groups=int(d.rows.size());
    st.components=int(m.columns.size());
    return true;
}

} // namespace atlas
