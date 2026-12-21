#pragma once
#include "rank_cover.hpp"
#include "rank_slots.hpp"

namespace atlas::ranks {
// A selected input must occupy one slot on each side. The side belongs
// to the incidence, not the clique. Two different vertices may use the
// same slot on different sides, but never simultaneously.
struct Projection {
    Forest forest;
    Routing routes{0,0};
    Rows groups,side;
    int d=1,h=0,roles=0,prefix=0;
    int64_t work=0;
    int rank(int q) const { return (q-1)/d+1; }
    int lane(int q) const { return (q-1)%d; }

    bool propose(const Rows &edge,int k,Stats &st) {
        const int n=int(edge.size())-1,limit=std::min(k-1,75);
        Cover cover(edge,limit);
        Rows members;
        bool found=cover.find(members);
        st.nodes=cover.nodes;
        if (found) {
            groups=std::move(members);
            h=int(groups.size());
            return h>0 && h<=limit;
        }
        auto parts=Search(edge,0).components();
        std::stable_sort(parts.begin(),parts.end(),[](auto &a,auto &b){return a.size()>b.size();});
        int budget=6000000;
        // Allow a bounded number of mixed proposals. A large component
        // can use fractional capacity while the suffix keeps integral
        // branch trees. Their muxes are compiled just once.
        auto folded=[&](int degree) {
            int cap=std::min(75,degree*k-1),tries=0;
            Rows sets;
            for (size_t j=0;j<parts.size();++j) {
                if (!cover.multi(parts[j],degree,cap,sets,budget)) break;
                Forest rest;
                if (j+1<parts.size()) {
                    int room=(cap-int(sets.size()))/degree;
                    if (room<int(parts.size()-j-1) || tries>=2 || parts[j+1].size()>96) continue;
                    ++tries;
                    if (!rest.find(edge,room,Rows(parts.begin()+j+1,parts.end()))) continue;
                }
                forest=std::move(rest);
                d=degree;
                groups=std::move(sets);
                h=d*forest.h+int(groups.size());
                return true;
            }
            return false;
        };
        // On dense covers try the cheap static bound before branching.
        bool early=(n>=4*k || n==2*k-1) && k<=38;
        if (early && folded(2)) return true;
        Forest integral;
        if (integral.find(edge,limit,parts)) {
            forest=std::move(integral);
            h=forest.h;
            return h>0 && h<=limit;
        }
        for (int degree=early?3:2;degree<=4;++degree) if (folded(degree)) return true;
        return false;
    }

    bool compile(const Rows &edge,const Row &x,Emit &out) {
        int n=int(x.size())-1;
        Row count(n+1);
        Search::Set seen;
        routes=Routing(0,n);
        side.clear();
        // Validate multiplicities, vertex distinctness and original edge
        // IDs before trusting any multi-cover proposal.
        for (const Row &group:groups) {
            Slot s;
            Row lanes;
            Search::Set local;
            for (int v:group) {
                if (v<1 || v>n || local[v] || count[v]>=d) return false;
                for (int u:s.vertex) {
                    if (!edge[u][v]) return false;
                    s.mutex.push_back(edge[u][v]);
                }
                seen.set(v);
                local.set(v);
                lanes.push_back(count[v]++);
                s.vertex.push_back(v);
                s.lit.push_back(x[v]);
            }
            side.push_back(std::move(lanes));
            routes.slots.push_back(std::move(s));
        }
        for (int v=1;v<=n;++v) if (seen[v] && count[v]!=d) return false;
        Routing ordinary(0,n);
        if (!Join(edge,x,out).compile(forest,ordinary,seen)) return false;
        routes.demand=std::move(ordinary.demand);
        for (int a=0;a<d;++a) for (auto &s:ordinary.slots) {
            side.emplace_back(s.vertex.size(),a);
            routes.slots.push_back(s);
        }
        return int(routes.slots.size())==h;
    }

    bool prepare(const Rows &edge,const Row &x,int k,int m,int vars,Stats &st) {
        if (!propose(edge,k,st) || h<1 || h>75 || h>=d*k) return false;
        Emit dry{nullptr,true,m,vars,{}};
        if (!compile(edge,x,dry)) return false;
        prefix=dry.id-m;
        for (auto &s:routes.slots) {
            int size=int(s.vertex.size());
            roles+=size;
            work+=int64_t(h+1)*size*(size+h+1);
        }
        return work<=16000000;
    }

    void report(Stats &st) const {
        st.rank_fold=d;
        st.rank_leaves=forest.leaves;
        st.rank_roles=roles;
        st.join_steps=prefix;
    }

    // Only the first h+1 (rank,side) pairs need writers. A reader
    // of the wrong side excludes the occupant outright. For the same
    // side, two live ranks require the local rank mutex as before.
    struct Writer { int slot,id; };
    using Writers=std::vector<std::vector<std::vector<Writer>>>;
    template<class Event,class Mutex>
    void tag(Emit &out,Rows &y,Rows &exclude,Writers &writers,Event event,Mutex mutex) const {
        std::vector<Rows> read;
        for (auto &s:routes.slots) read.emplace_back(h+2,Row(s.vertex.size()));
        for (int q=1;q<=h+1;++q) for (int g=0;g<h;++g) {
            const Slot &slot=routes.slots[g];
            int r=rank(q);
            int z=y[q-1][g]=++out.vars, size=int(slot.vertex.size());
            Row hit(size);
            for (int a=0;a<size;++a) {
                int i=slot.vertex[a];
                if (side[g][a]!=lane(q) || !event(i,r)) continue;
                hit[a]=out.add({z,-slot.lit[a],-event(i,r)});
                writers[q][i].push_back({g,hit[a]});
            }
            for (int a=0;a<size;++a) {
                int i=slot.vertex[a];
                Row clause{-z,-slot.lit[a]}, hints;
                if (hit[a]) clause.push_back(event(i,r));
                for (int b=0;b<size;++b) if (hit[b]) {
                    hints.push_back(-hit[b]);
                    if (a!=b) hints.push_back(slot.exclude(a,b));
                }
                read[g][q][a]=out.add(clause,hints);
            }
            for (int s=1;s<q;++s) {
                Row hints;
                for (int a=0;a<size;++a) if (hit[a]) {
                    int i=slot.vertex[a];
                    hints.push_back(-hit[a]);
                    hints.push_back(read[g][s][a]);
                    if (lane(q)==lane(s) && event(i,rank(s)))
                        hints.push_back(mutex(i,r,rank(s)));
                }
                exclude[g].push_back(out.add({-z,-y[s-1][g]},hints));
            }
        }
    }
};
} // namespace atlas::ranks
