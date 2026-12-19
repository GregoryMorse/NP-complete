#pragma once
#include "atlas.hpp"
#include <charconv>
#include <stdexcept>

namespace atlas {
// Use only after the complete input witness has been checked. Flush at
// the end of each certificate. A null destination still counts steps.
struct Emit {
    FILE *f;
    bool lrat;
    int id,vars;
    char data[65536];
    size_t used=0;

    void flush() {
        if (used && std::fwrite(data,1,used,f)!=used) throw std::runtime_error("Hall write failed");
        used=0;
    }
    void number(int n) {
        if (used+16>sizeof(data)) flush();
        auto end=std::to_chars(data+used,data+used+12,n).ptr;
        *end++=' ';
        used=size_t(end-data);
    }
    int add(const Row &cl,const Row &h={}) {
        ++id;
        if (!f) return id;
        if (lrat) number(id);
        for (int l:cl) number(l);
        number(0);
        if (lrat) {
            for (int x:h) number(x);
            number(0);
        }
        data[used-1]='\n';
        return id;
    }
};

struct Disjunction {
    int bit=0,back=0;
    Row hits;
    void define(Emit &t,Row members) {
        bit=++t.vars;
        members.insert(members.begin(),-bit);
        back=t.add(members);
        for (size_t j=1;j<members.size();++j)
            hits.push_back(t.add({bit,-members[j]},{-back}));
    }
};

// Borrowed for one synchronous contraction. The supplying representation
// must justify a disjunction per row and every cross-row slot exclusion.
// No within-row uniqueness is required. IDs may be input or derived.
struct CertifiedChoices {
    const Rows &cells;
    const Row &rows;
    const Rows &mutex;
    int row_alo(int i) const { return rows.at(i); }
    int slot_mutex(int i,int r,int j) const { // r < i
        return mutex.at(j).at(i*(i-1)/2+r);
    }
};

// With assumption a, the supplied row clauses include -a. Exclusions
// and all extension definitions are unconditional. Returns the last ID.
int certify(Emit &,const CertifiedChoices &,int assumption=0);
inline int certify(Emit &t,const Rows &x,const Row &alo,const Rows &exclude,int assumption=0) {
    return certify(t,CertifiedChoices{x,alo,exclude},assumption);
}
} // namespace atlas
