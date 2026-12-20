// Comparators on the same induced subformulas, using only local premises.
#pragma once
#include "pockets.hpp"
#include <map>

namespace pocket {
inline bool unit_conflict(const Rows &rows,const Row &clause) {
    // False literals under the negation of the proposed clause.
    std::set<int> falsified(clause.begin(),clause.end());
    bool changed;
    do {
        changed=false;
        for (auto &row:rows) {
            int unit=0;
            bool many=false;
            for (int l:row) if (!falsified.count(l)) {
                if (unit || falsified.count(-l)) { many=true; break; }
                unit=l;
            }
            if (many) continue;
            if (!unit) return true;
            falsified.insert(-unit);
            changed=true;
        }
    } while (changed);
    return false;
}

// Repeatedly try the same pivots without any degree cap. Allow complete
// elimination whenever the set of clauses would not grow. This models a
// local resolution baseline, not a particular solver's simplifier.
inline int stalled(const Rows &rows,const Row &inside) {
    std::set<Row> db;
    for (auto c:rows) {
        std::sort(c.begin(),c.end());
        db.insert(std::move(c));
    }
    std::set<int> alive(inside.begin(),inside.end());
    bool changed;
    do {
        changed=false;
        for (int x:inside) if (alive.count(x)) {
            Rows pos,neg;
            std::set<Row> next;
            for (auto &c:db) {
                if (std::binary_search(c.begin(),c.end(),x)) pos.push_back(c);
                else if (std::binary_search(c.begin(),c.end(),-x)) neg.push_back(c);
                else next.insert(c);
            }
            for (auto &a:pos) {
                for (auto &b:neg) {
                    Row c;
                    std::set_union(a.begin(),a.end(),b.begin(),b.end(),std::back_inserter(c));
                    c.erase(std::remove_if(c.begin(),c.end(),[&](int l){return std::abs(l)==x;}),c.end());
                    if (std::any_of(c.begin(),c.end(),[&](int l){
                            return std::binary_search(c.begin(),c.end(),-l);})) continue;
                    next.insert(std::move(c));
                    if (next.size()>db.size()) break;
                }
                if (next.size()>db.size()) break;
            }
            if (next.size()<=db.size()) {
                db.swap(next);
                alive.erase(x);
                changed=true;
            }
        }
    } while (changed && !alive.empty());
    return int(alive.size());
}

struct Compare {
    int stuck=0,stuck_vars=0,blocked_shrink=0,blocked_vars=0,local_units=0,local_bins=0;
    int blocked_rows=0,blocked_lits=0;
    std::set<int> unit_rup;
    std::set<std::pair<int,int>> bin_rup;
    void add(const Rows &rows,const Row &inside,const Rows &cover,int delta,int lits) {
        for (auto &c:cover) if (c.size()==1 || c.size()==2) {
            if (!unit_conflict(rows,c)) continue;
            if (c.size()==1) { ++local_units; unit_rup.insert(c[0]); }
            else { ++local_bins; bin_rup.insert(std::minmax(c[0],c[1])); }
        }
        int remaining=stalled(rows,inside);
        if (!remaining) return;
        ++stuck;
        stuck_vars+=remaining;
        if (delta>0 && lits>0) {
            ++blocked_shrink;
            blocked_vars+=remaining;
            blocked_rows+=delta;
            blocked_lits+=lits;
        }
    }
};
} // namespace pocket
