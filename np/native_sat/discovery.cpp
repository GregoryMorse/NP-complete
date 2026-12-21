// Recover matching constraints independently of the encoding of each AMO.
#include "barrier.hpp"
#include "components.hpp"
#include "implications.hpp"

namespace atlas::choices {
namespace {
struct MatchingGraph {
    Implications &facts;
    Row ids,side;
    Rows ends,adj;
    explicit MatchingGraph(Implications &f):facts(f),ends(2*f.p.vars+2) {}
    const Row &row(int i) const { return facts.row(ids[i]); }

    bool add(int id) {
        const auto &c=facts.row(id);
        if (ids.size()>=256 || c.size()>128) return false;
        for (int x:c) {
            if (!ends[slot(-x)].empty() || ends[slot(x)].size()>=2) return false;
            ends[slot(x)].push_back(int(ids.size()));
        }
        ids.push_back(id);
        return true;
    }

    bool extract() {
        for (int id:facts.ids) if (!add(id)) return false;
        if (ids.empty()) return false;
        // A degree-two row has both orientations in the formula. Grow
        // outwards only from known dangling edges to fix the polarity.
        Rows bin(ends.size());
        for (int id:facts.binary) {
            const Row &c=facts.row(id);
            if (facts.excludes(c[0],c[1]))
                for (int x:c) bin[slot(x)].push_back(id);
        }
        for (size_t i=0;i<ids.size();++i) for (int x:row(int(i))) {
            if (ends[slot(x)].size()==2) continue;
            const auto &v=bin[slot(x)];
            if (v.size()!=1 || !add(v[0])) return false;
        }
        adj.resize(ids.size());
        for (int i=0;i<int(ids.size());++i) for (int x:row(i)) {
            const Row &owners=ends[slot(x)];
            if (owners.size()!=2) return false;
            adj[i].push_back(owners[0]^owners[1]^i);
        }
        side.assign(ids.size(),-1);
        return true;
    }

    void publish(Stats &st) const {
        st.closure=int(facts.trace.steps.size());
        st.proof_steps+=st.closure;
        st.implied=facts.expanded;
        st.longest=facts.depth;
        st.normalized=facts.units;
        st.aliases=facts.merged;
    }

    // Only the slots in the failed alternating search need AMOs.
    // Demands need no exclusivity, even if they look like EO vertices.
    bool bipartite(const Row &component,int color,Stats &st,FILE *f,bool lrat) {
        Domains d;
        d.owner.resize(ends.size(),-1);
        Matching m(d);
        for (int v:component) if (side[v]!=color) {
            int j=int(m.columns.size());
            for (int x:row(v)) m.col[slot(x)]=j;
            m.columns.push_back(row(v));
        } else d.rows.push_back(row(v));
        Row path,seen;
        if (!m.deficit(path,seen)) return false;
        Row selected(m.col.size());
        for (int i:path) for (int x:d.rows[i]) selected[slot(x)]=1;
        for (size_t j=0;j<seen.size();++j) if (seen[j]) {
            Row required;
            for (int x:m.columns[j]) if (selected[slot(x)]) required.push_back(x);
            facts.mutex(required);
        }
        if (facts.trace.steps.empty()) return false; // already handled by the raw pass
        Formula q=facts.materialize();
        if (!m.refute(f,st,q,lrat,[&]{facts.trace.write(f,lrat);})) return false;
        st.groups=int(d.rows.size());
        publish(st);
        return true;
    }

    bool tutte(const Row &component,Stats &st,FILE *f,bool lrat) {
        int n=int(component.size());
        if (n>96) return false;
        Row local(ids.size(),-1);
        Rows g(n);
        for (int i=0;i<n;++i) local[component[i]]=i;
        for (int i=0;i<n;++i)
            for (int v:adj[component[i]]) g[i].push_back(local[v]);
        Row cut=Blossom(g).barrier();
        Barrier b;
        Row col(n,-1),seen=cut;
        for (int i=0;i<n;++i) if (cut[i]) col[i]=b.slots++;
        if (b.slots>32) return false;
        // Recompute the components and the boundary from the formula.
        // Do not trust the matching size, the forest or any contraction.
        for (int i=0;i<n;++i) if (!seen[i]) {
            Row part{i};
            seen[i]=1;
            for (size_t k=0;k<part.size();++k) for (int w:g[part[k]]) if (!seen[w]) {
                part.push_back(w);
                seen[w]=1;
            }
            if (part.size()%2==0) continue;
            Row rows;
            Rows edge(b.slots);
            for (int v:part) {
                int u=component[v];
                rows.push_back(ids[u]);
                for (size_t j=0;j<g[v].size();++j)
                    if (cut[g[v][j]]) edge[col[g[v][j]]].push_back(row(u)[j]);
            }
            b.components.push_back(std::move(rows));
            b.boundary.push_back(std::move(edge));
            if (int(b.components.size())==b.slots+1) break;
        }
        if (int(b.components.size())<=b.slots) return false;
        for (const Row &part:b.components) for (int id:part) {
            Row cell=facts.row(id);
            facts.mutex(cell);
        }
        for (int j=0;j<b.slots;++j) {
            Row cell;
            for (const auto &part:b.boundary)
                cell.insert(cell.end(),part[j].begin(),part[j].end());
            facts.mutex(cell);
        }
        Formula q=facts.materialize();
        if (!certify_barrier(q,b,f,lrat,st,[&]{facts.trace.write(f,lrat);})) return false;
        publish(st);
        return true;
    }

    // Hyperedges with three or more endpoints need the modular engine.
    // Recover only row pairs that could contribute to such a component.
    bool hypergraph(Stats &st,FILE *f,bool lrat) {
        Row degree(ends.size());
        for (int id:facts.ids) for (int x:facts.row(id)) ++degree[slot(x)];
        if (*std::max_element(degree.begin(),degree.end())<3) return false;
        Row active;
        for (int id:facts.ids) {
            Row c=facts.row(id);
            if (c.size()<3 || std::any_of(c.begin(),c.end(),
                [&](int x){return degree[slot(x)]<2;})) continue;
            facts.mutex(c);
            active.push_back(id);
        }
        if (active.size()<3 || facts.trace.steps.empty()) return false;
        Formula q=facts.materialize();
        if (!modular_cover(q,st,f,lrat,&active,[&]{facts.trace.write(f,lrat);})) return false;
        publish(st);
        return true;
    }

    bool search(Stats &st,FILE *f,bool lrat) {
        for (int i=0;i<int(ids.size());++i) if (side[i]<0) {
            Row group{i};
            side[i]=0;
            bool bip=true;
            for (size_t j=0;j<group.size();++j) {
                int v=group[j];
                Row neighbors;
                for (int w:adj[v]) {
                    if (side[w]<0) { side[w]=1-side[v]; group.push_back(w); }
                    if (side[w]==side[v] ||
                        std::find(neighbors.begin(),neighbors.end(),w)!=neighbors.end()) bip=false;
                    neighbors.push_back(w);
                }
            }
            if (bip) {
                for (int color:{0,1}) if (bipartite(group,color,st,f,lrat)) return true;
            } else if (tutte(group,st,f,lrat)) return true;
        }
        return false;
    }
};
} // namespace
} // namespace atlas::choices

namespace atlas {
bool discover_matching(const Formula &p,Stats &st,FILE *proof,bool lrat) {
    if (p.vars>32000 || p.rows.size()>100000) return false;
    int rows=0,binary=0,units=0;
    for (const auto &c:p.rows) {
        if (c.size()>128) return false;
        rows+=c.size()>2;
        binary+=c.size()==2;
        units+=c.size()==1;
    }
    if (!rows || rows>2048 || (!units && (binary<2 || rows>256))) return false;
    for (bool collapse:{false,true}) {
        try {
            choices::Implications facts(p);
            facts.build(collapse);
            if (collapse && !facts.merged) break;
            choices::MatchingGraph graph(facts);
            Stats candidate=st;
            if (graph.extract() ? graph.search(candidate,proof,lrat)
                                : graph.hypergraph(candidate,proof,lrat)) {
                st=candidate;
                return true;
            }
        } catch (const choices::Limit &) {}
    }
    return false;
}


// Short choices can look just like binary mutexes. Propose a disjoint
// subset on unused variables with unique signed occurrences. Keep them
// out of the implication index so paths cannot traverse the choice rows.
static bool short_choices(const Formula &p,const Row &owners,Stats &st,FILE *f,bool lrat) {
    if (p.rows.size()>30000 || p.vars>100000) return false;
    Row count(owners.size()),owner=owners;
    for (const auto &row:p.rows) for (int x:row) ++count[slot(x)];
    Row demand(p.rows.size()+1);
    int found=0;
    for (int id=1;id<=int(p.rows.size());++id) {
        const auto &r=p.rows[id-1];
        if (r.size()!=2 || std::abs(r[0])==std::abs(r[1])) continue;
        auto free=[&](int x){
            return owner[slot(x)]<0 && owner[slot(-x)]<0 &&
                   count[slot(x)]==1 && count[slot(-x)]>0;
        };
        if (!free(r[0]) || !free(r[1])) continue;
        owner[slot(r[0])]=owner[slot(r[1])]=id;
        demand[id]=1;
        if (++found>256) return false;
    }
    if (!found) return false;
    choices::Implications facts(p);
    facts.build_binary(&demand);
    facts.project(owner);
    Formula q=facts.materialize();
    Stats hit=st;
    BeginProof begin=[&]{facts.trace.write(f,lrat);};
    if (!component_hall(q,hit,f,lrat,begin,&demand)) return false;
    hit.recovered=hit.implied=hit.closure=facts.expanded;
    hit.longest=facts.depth;
    hit.proof_steps+=hit.closure;
    st=hit;
    return true;
}

// For disjoint choices the signed projection can recover nonuniform
// resource columns and fixed-width conflict cliques. Skip overlap only
// in the affected width group. All published IDs refer to the full CNF.
bool implied_hall(const Formula &p,Stats &st,FILE *f,bool lrat) {
    if (p.vars>100000 || p.rows.size()>100000 || (p.vars>32000 && p.rows.size()>30000)) return false;
    int cells=0,binaries=0;
    Rows buckets(81);
    Row ids;
    for (int id=1;id<=int(p.rows.size());++id) {
        size_t k=p.rows[id-1].size();
        if (k==2) { ++binaries; continue; }
        if (!k || k>512 || (cells+=int(k))>16384) return false;
        ids.push_back(id);
        if (k>=3 && k<=80) buckets[k].push_back(id);
    }
    if (ids.size()<2 || binaries<2) return false;
    Row owners(2*p.vars+2,-1);
    auto disjoint=[&](const Row &rows) {
        std::fill(owners.begin(),owners.end(),-1);
        for (int id:rows) for (int x:p.rows[id-1]) {
            if (owners[slot(x)]>=0 || owners[slot(-x)]>=0) return false;
            owners[slot(x)]=id;
        }
        return true;
    };
    bool all=ids.size()<=512 && disjoint(ids);
    if (!all) {
        Row selected;
        for (int k=3;k<=80;++k) if (int(buckets[k].size())>k && disjoint(buckets[k])) {
            // Different widths can share variables. Pick the largest
            // eligible set, never overwriting an owner's row.
            if (buckets[k].size()>selected.size()) selected=buckets[k];
        }
        if (selected.empty() || !disjoint(selected)) return false;
    }
    try {
        if (all && short_choices(p,owners,st,f,lrat)) return true;
        if (p.vars>32000) return false;
        choices::Implications facts(p);
        facts.build_binary();
        facts.project(owners);
        if (!facts.expanded) return false;
        Formula q=facts.materialize();
        BeginProof begin=[&]{facts.trace.write(f,lrat);};
        Stats hit=st;
        if (!clique_hall(q,hit,f,lrat,begin) &&
            (!all || !component_hall(q,hit,f,lrat,begin))) return false;
        hit.recovered=hit.implied=hit.closure=facts.expanded;
        hit.longest=facts.depth;
        hit.proof_steps+=hit.closure;
        st=hit;
        return true;
    } catch (const choices::Limit &) { return false; }
}
} // namespace atlas
