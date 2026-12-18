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
        if (std::fwrite(data,1,used,f)!=used) throw std::runtime_error("Hall write failed");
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


// x is a (k+1)-by-k rectangle, exclude[j] lists the column mutex IDs
// for i=1..k, r=0..i-1, in that order.
void certify(Emit &,const Rows &,Row,const Rows &);
} // namespace atlas
