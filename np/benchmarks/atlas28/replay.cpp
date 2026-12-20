// Independent verification of a wire-substitution experiment. Recheck
// every RUP step and both inclusions of the exact projected clause set.
#include "../../native_sat/input.hpp"
#include <fstream>
#include <iostream>
#include <set>

namespace {
using namespace atlas;
using U=uint32_t;
void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid wire or projection evidence");
}

struct Database {
    Arena a;
    int n,m;
    explicit Database(const std::string &path) {
        Dimacs source(path.c_str());
        n=source.vars;
        m=source.clauses;
        check(n<=3000000 && m<=35000000);
        a.offsets.reserve(m+1);
        a.literals.reserve(4*m);
        source.read([&](int x){
            check(a.literals.size()<200000000);
            a.literals.push_back(x);
            if (!x) a.offsets.push_back(U(a.literals.size()));
        });
    }
    template<class F> void visit(unsigned id,F f) const {
        check(id>0 && id<a.offsets.size());
        for (U j=a.offsets[id-1];j+1<a.offsets[id];++j) f(a.literals[j]);
    }
    void add(const Row &r) {
        a.literals.insert(a.literals.end(),r.begin(),r.end());
        a.literals.push_back(0);
        a.offsets.push_back(U(a.literals.size()));
    }
    bool equal(int id,const Row &r) const {
        auto i=a.offsets[id-1];
        return a.offsets[id]==i+r.size()+1 &&
               std::equal(r.begin(),r.end(),a.literals.begin()+i);
    }
};
using Edge=std::pair<int,int>;
struct Replay {
    Database &db;
    Model val;
    Row trail,constant,image;
    std::set<Edge> implications;
    explicit Replay(Database &x):db(x),val(x.n+1),constant(x.n+1),image(x.n+1) {}

    void assume(int x) {
        check(x && !val[std::abs(x)]);
        val[std::abs(x)]=x>0?1:-1;
        trail.push_back(std::abs(x));
    }
    void run(const std::string &prefix) {
        std::ifstream f(prefix+".lrat");
        check(f.good());
        int id,x;
        while ((f>>std::ws).peek()!=EOF) {
            check(bool(f>>id) && id==int(db.a.offsets.size()));
            Row clause;
            while (true) {
                check(bool(f>>x) && x>=-db.n && x<=db.n);
                if (!x) break;
                assume(-x);
                clause.push_back(x);
            }
            check(!clause.empty() && clause.size()<=3);
            bool conflict=false;
            while (true) {
                int h;
                check(bool(f>>h));
                if (!h) break;
                check(!conflict && h>0 && h<id);
                int free=0;
                db.visit(h,[&](int y){
                    int v=val[std::abs(y)]*y;
                    check(v<0 || (!v && (!free || y==free)));
                    if (!v) free=y;
                });
                if (!free) conflict=true;
                else assume(free);
            }
            check(conflict);
            for (int v:trail) val[v]=0;
            trail.clear();
            db.add(clause);
            if (clause.size()==1) constant[std::abs(clause[0])]=clause[0];
            if (clause.size()==2) {
                implications.emplace(-clause[0],clause[1]);
                implications.emplace(-clause[1],clause[0]);
            }
        }
        check(f.eof());
        std::ifstream map(prefix+".map");
        check(map.good());
        int y;
        while ((map>>std::ws).peek()!=EOF) {
            check(bool(map>>x>>y) && x>=-db.n && x<=db.n && x!=0 && y>=-db.n && y<=db.n);
            int i=std::abs(x);
            check(!image[i]);
            if (y==0) check(constant[i]==x);
            else {
                check(x>0 && !constant[i] && implications.count({x,y}) &&
                      implications.count({-x,-y}));
            }
            image[i]=y?y:x;
        }
        check(map.eof());
        for (int i=1;i<=db.n;++i) {
            if (constant[i]) check(image[i]==constant[i]);
            else if (image[i]) check(!image[std::abs(image[i])]);
        }
    }
};

size_t fingerprint(const Row &r) {
    size_t f=2166136261;
    for (int x:r) f=(f*16777619)^U(x);
    return f;
}
void compare(const Database &src,const Database &dst,const Replay &proof) {
    check(src.n==dst.n);
    size_t size=1;
    while (size<2u*dst.m) size*=2;
    std::vector<U> slot(size);
    Model seen(dst.m+1);
    Row r;
    for (int phase=0;phase<2;++phase) {
        const Database &d=phase?src:dst;
        for (int id=1;id<=d.m;++id) {
            r.clear();
            bool true_clause=false;
            d.visit(id,[&](int x) {
                int i=std::abs(x);
                if (!phase) { r.push_back(x); return; }
                if (proof.constant[i]) true_clause|=proof.constant[i]==x;
                else if (int y=proof.image[i]) r.push_back(x>0?y:-y);
                else r.push_back(x);
            });
            if (true_clause) continue;
            if (phase) {
                std::sort(r.begin(),r.end(),[](int a,int b){return std::abs(a)<std::abs(b);});
                r.erase(std::unique(r.begin(),r.end()),r.end());
                for (size_t j=1;j<r.size();++j) true_clause|=r[j]==-r[j-1];
                if (true_clause) continue;
            }
            size_t k=fingerprint(r)&(size-1);
            while (slot[k] && !dst.equal(slot[k],r)) k=(k+1)&(size-1);
            if (!phase) {check(!slot[k]);slot[k]=id;}
            else {check(slot[k]);seen[slot[k]]=1;}
        }
    }
    check(std::find(seen.begin()+1,seen.end(),0)==seen.end());
}
}

int main(int argc,char **argv) {
    if (argc!=3) return 2;
    try {
        Database src(argv[1]);
        Replay proof(src);
        proof.run(argv[2]);
        Database dst(std::string(argv[2])+".cnf");
        compare(src,dst,proof);
        std::cout << "VERIFIED " << src.a.offsets.size()-1-src.m << " RUP, "
                  << dst.m << " projected clauses\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
