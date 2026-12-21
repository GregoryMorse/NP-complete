// Undo resolution on disjoint cells of an all-different rectangle.
// A missing cell has left exactly the k resolvents (tail OR -other).
#include "stream.hpp"
#include <map>
#include <set>

namespace atlas {
namespace {
struct Demand {
    Row cells;
    int alo=0, hole=-1;
    std::map<int,int> guards;
};
using Edge=std::pair<int,int>;
Edge pair_key(int a,int b) { return {std::min(a,b),std::max(a,b)}; }
}

bool restored_hall(const Formula &p,Stats &st,FILE *proof,bool lrat) {
    // One elimination per affected row and column removes one net clause.
    // Check this cheap size signature before looking at any literals.
    int k=3;
    if (p.rows.size()>133185 || p.vars>1000000) return false;
    int m=int(p.rows.size());
    auto size=[](int n){return n+1+n*n*(n+1)/2;};
    while (k<=64 && size(k)<=m) ++k;
    if (k>64 || size(k)-m>k) return false;
    int removed=size(k)-m;
    std::map<Edge,int> binary;
    std::map<int,int> signs,columns;
    std::map<int,Row> adjacent;
    for (int id=1;id<=m;++id) {
        const auto &r=p.rows[id-1];
        if (int(r.size())==k) continue;
        if (r.size()!=2 || std::abs(r[0])==std::abs(r[1])) return false;
        int a=-r[0],b=-r[1];
        if (!binary.emplace(pair_key(a,b),id).second) return false;
        for (int x:{a,b}) if (signs.emplace(std::abs(x),x).first->second!=x) return false;
        adjacent[a].push_back(b);
        adjacent[b].push_back(a);
    }
    if (int(adjacent.size())!=k*(k+1)-removed) return false;
    // A component must be a complete k- or (k+1)-clique on surviving cells.
    Rows slots;
    for (const auto &[a,neighbours]:adjacent) {
        if (columns.count(a)) continue;
        if (int(neighbours.size())<k-1 || int(neighbours.size())>k) return false;
        Row s=neighbours;
        s.push_back(a);
        for (int x:s) {
            if (adjacent.at(x).size()+1!=s.size() ||
                !columns.emplace(x,int(slots.size())).second) return false;
            for (int y:s) if (x<y && !binary.count({x,y})) return false;
        }
        slots.push_back(std::move(s));
    }
    if (int(slots.size())!=k) return false;

    std::map<Row,Demand> demands;
    for (int id=1;id<=m;++id) {
        const auto &r=p.rows[id-1];
        if (r.size()==2) continue;
        Row key(k);
        int guard=0;
        for (int x:r) {
            auto pos=columns.find(x);
            if (pos!=columns.end()) {
                if (key[pos->second]) return false;
                key[pos->second]=x;
            } else if (guard || !columns.count(-x)) return false;
            else guard=-x;
        }
        auto &d=demands[key];
        if (!guard) {
            if (d.alo) return false;
            d.alo=id;
        } else {
            d.hole=columns.at(guard);
            if (key[d.hole] || !d.guards.emplace(guard,id).second) return false;
        }
    }
    if (int(demands.size())!=k+1) return false;
    std::set<int> used,missing;
    for (auto &[key,d]:demands) {
        for (int x:key) if (x && !used.insert(x).second) return false;
        d.cells=key;
        if (d.alo) continue;
        if (d.hole<0 || !missing.insert(d.hole).second || int(d.guards.size())!=k ||
            int(slots[d.hole].size())!=k) return false;
        for (int x:slots[d.hole]) if (!d.guards.count(x)) return false;
    }
    if (int(missing.size())!=removed || used.size()!=columns.size()) return false;

    st.proof_ready(proof);
    Emit t{proof,lrat,m,p.vars,{}};
    Rows cells,mutex(k);
    Row alo;
    for (auto &[key,d]:demands) {
        if (!d.alo) {
            int fresh=++t.vars;
            d.cells[d.hole]=fresh;
            Row clause{fresh};
            for (int x:key) if (x) clause.push_back(x);
            d.alo=t.add(clause);
            // The sole opposite pivot is the new row. Its resolvent is
            // literally an input clause, giving a one-premise RUP check.
            for (auto [x,id]:d.guards)
                binary.emplace(pair_key(fresh,x),t.add({-fresh,-x},{-d.alo,id}));
        }
        for (int j=0;j<k;++j) for (const auto &prev:cells)
            mutex[j].push_back(binary.at(pair_key(d.cells[j],prev[j])));
        cells.push_back(std::move(d.cells));
        alo.push_back(d.alo);
    }
    certify(t,cells,alo,mutex);
    st.hall=k;
    st.restored=removed;
    st.proof_steps=t.id-m;
    return true;
}
} // namespace atlas
