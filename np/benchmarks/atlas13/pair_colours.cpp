// Independent diagnostic of possible signed variable moves on a clause
// set. The fingerprints are necessary invariants only. Collisions
// can merge classes but cannot split a genuine orbit.
#include "../../native_sat/input.hpp"
#include <iostream>
#include <numeric>
#include <map>

using namespace atlas;
using U=uint64_t;
U mix(U x) {
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}

int main(int argc,char **argv) {
    bool odd=argc==3 && std::string(argv[2])=="--odd";
    if (argc!=2 && !odd) return 1;
    Dimacs d(argv[1]);
    Arena db;
    db.read(d);
    // Discard exact duplicates independent of literal order. The
    // recognizer checks membership in a clause set, not multiplicities.
    Row order(d.clauses);
    std::iota(order.begin(),order.end(),0);
    auto start=[&](int i){return db.literals.begin()+db.offsets[i];};
    for (int i:order) std::sort(start(i),start(i+1)-1);
    std::sort(order.begin(),order.end(),[&](int i,int j){
        return std::lexicographical_compare(start(i),start(i+1),start(j),start(j+1));
    });
    order.erase(std::unique(order.begin(),order.end(),[&](int i,int j){
        return std::equal(start(i),start(i+1),start(j),start(j+1));
    }),order.end());
    std::sort(order.begin(),order.end());
    Row slots;
    slots.reserve(db.literals.size());
    Row present(d.vars+1);
    for (int l:db.literals) {
        slots.push_back(2*std::abs(l)+(l<0));
        present[std::abs(l)]=1;
    }
    std::vector<U> h(2*d.vars+2),next(h.size());
    if (!odd) std::cout << "{\"distinct\":" << order.size() << ",\"rounds\":[";
    for (int step=1;step<=32;++step) {
        for (size_t j=2;j<h.size();++j) next[j]=mix(h[j]+3*mix(h[j^1]+1));
        for (int c:order) {
            unsigned lo=db.offsets[c],hi=db.offsets[c+1]-1;
            U s=hi-lo;
            for (unsigned j=lo;j<hi;++j) s+=mix(h[slots[j]]);
            U value=mix(s);
            for (unsigned j=lo;j<hi;++j) next[slots[j]]+=value;
        }
        next.swap(h);
        std::vector<std::pair<U,U>> classes;
        int flips=0;
        for (int i=1;i<=d.vars;++i) if (present[i]) {
            U a=h[2*i],b=h[2*i+1];
            if (a==b) ++flips;
            classes.emplace_back(std::min(a,b),std::max(a,b));
        }
        std::sort(classes.begin(),classes.end());
        int possible=0,large=0,largest=0;
        for (int i=0,j;i<int(classes.size());i=j) {
            for (j=i+1;j<int(classes.size()) && classes[j]==classes[i];++j) {}
            largest=std::max(largest,j-i);
            if (j-i>1) possible+=j-i;
            if (j-i>=3) large+=j-i;
        }
        if (odd) continue;
        if (step!=1) std::cout << ",";
        std::cout << "[" << step << "," << classes.size() << "," << possible
                  << "," << large << "," << largest << "," << flips << "]";
        if (!possible && !flips) break;
    }
    if (!odd) { std::cout << "]}\n"; return 0; }
    // Any permutation of odd order fixes each size-one or size-two
    // colour class pointwise, including signs. Individualize all those
    // variables and repeat on the smaller induced problem.
    Row active;
    for (int i=1;i<=d.vars;++i) if (present[i]) active.push_back(i);
    std::cout << "{\"remaining\":[";
    for (int pass=0;pass<32;++pass) {
        std::map<std::pair<U,U>,Row> groups;
        for (int i:active) groups[std::minmax(h[2*i],h[2*i+1])].push_back(i);
        active.clear();
        for (auto &[tag,g]:groups) {
            if (g.size()>2) active.insert(active.end(),g.begin(),g.end());
            else for (int v:g) {
                h[2*v]=mix(2*v);
                h[2*v+1]=mix(2*v+1);
            }
        }
        if (pass) std::cout << ",";
        std::cout << active.size();
        if (active.empty()) break;
        Row keep(d.vars+1);
        for (int v:active) keep[v]=1;
        order.erase(std::remove_if(order.begin(),order.end(),[&](int i){
            return std::none_of(start(i),start(i+1)-1,[&](int x){return keep[std::abs(x)];});
        }),order.end());
        next=h;
        for (int v:active) for (int j:{2*v,2*v+1}) next[j]=mix(h[j]+3*mix(h[j^1]+1));
        for (int c:order) {
            unsigned lo=db.offsets[c],hi=db.offsets[c+1]-1;
            U s=hi-lo;
            for (unsigned j=lo;j<hi;++j) s+=mix(h[slots[j]]);
            U value=mix(s);
            for (unsigned j=lo;j<hi;++j) if (keep[slots[j]/2]) next[slots[j]]+=value;
        }
        next.swap(h);
    }
    std::map<std::pair<U,U>,Row> classes;
    for (int i:active) {
        U a=h[2*i],b=h[2*i+1];
        if (a==b) return 2;
        classes[std::minmax(a,b)].push_back(a<b?i:-i);
    }
    auto row=[](auto lo,auto hi) {
        std::cout << "[";
        for (auto it=lo;it!=hi;++it) std::cout << (it==lo?"":",") << *it;
        std::cout << "]";
    };
    std::cout << "],\"classes\":[";
    bool first=true;
    for (auto &[key,g]:classes) {
        if (!first) std::cout << ",";
        row(g.begin(),g.end());
        first=false;
    }
    std::cout << "],\"rows\":[";
    for (auto it=order.begin();it!=order.end();++it) {
        if (it!=order.begin()) std::cout << ",";
        row(start(*it),start(*it+1)-1);
    }
    std::cout << "]}\n";
}
