// Offline census. All detections are syntactic witnesses, never solver clauses.
#include "../../native_sat/input.hpp"
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>

namespace {
using namespace atlas;
using U = uint32_t;
using Edge = std::array<int,2>;
using Tri = std::array<int,3>;
using Quad = std::array<int,4>;

template<class V> void unique_sort(V &v) {
    std::sort(v.begin(),v.end());
    v.erase(std::unique(v.begin(),v.end()),v.end());
}

int slot(int x) { return 2*std::abs(x)+(x<0); }

// Propagate all units on the original CNF. A compact occurrence array
// keeps the 33M-clause instance within the diagnostic memory allowance.
Model propagate(const Arena &db, int n) {
    std::vector<U> ptr(2*n+3), count;
    Row work;
    for (int x:db.literals) if (x) ++ptr[slot(x)+1];
    std::partial_sum(ptr.begin(),ptr.end(),ptr.begin());
    std::vector<U> ids(ptr.back()), pos(ptr);
    for (U i=0;i+1<db.offsets.size();++i) {
        count.push_back(db.offsets[i+1]-db.offsets[i]-1);
        if (!count.back()) throw std::runtime_error("empty clause");
        if (count.back()==1) work.push_back(db.literals[db.offsets[i]]);
        for (U j=db.offsets[i];j+1<db.offsets[i+1];++j)
            ids[pos[slot(db.literals[j])]++]=i;
    }
    Model m(n+1);
    for (size_t t=0;t<work.size();++t) {
        int x=work[t],v=std::abs(x),key=slot(-x);
        if (m[v]*x<0) throw std::runtime_error("unit conflict");
        if (m[v]) continue;
        m[v]=x>0?1:-1;
        for (U j=ptr[key];j<ptr[key+1];++j) {
            U i=ids[j];
            if (!--count[i]) throw std::runtime_error("clause conflict");
            if (count[i]!=1) continue;
            for (U k=db.offsets[i];k+1<db.offsets[i+1];++k) {
                int y=db.literals[k];
                if (!m[std::abs(y)]) work.push_back(y);
            }
        }
    }
    return m;
}

template<size_t N> using Signed=std::pair<std::array<int,N>,int>;
template<size_t N> Signed<N> sig(const Row &r) {
    Signed<N> a{};
    for (size_t i=0;i<N;++i) {
        a.first[i]=std::abs(r[i]);
        a.second|=int(r[i]<0)<<i;
    }
    return a;
}
template<size_t N> std::vector<std::array<int,N>> parity(std::vector<Signed<N>> &v) {
    std::sort(v.begin(),v.end());
    std::vector<std::array<int,N>> out;
    for (size_t i=0;i<v.size();) {
        auto key=v[i].first;
        unsigned mask=0;
        while (i<v.size() && v[i].first==key) mask|=1u<<v[i++].second;
        unsigned even=N==3?0x69:0x9669, odd=N==3?0x96:0x6996;
        if ((mask&even)==even || (mask&odd)==odd) out.push_back(key);
    }
    return out;
}

struct Census {
    std::vector<Edge> pairs;
    std::vector<Tri> clauses;
    std::vector<Signed<3>> triples;
    std::vector<Signed<4>> quads;
    std::vector<Row> inputs;
    std::vector<int> drivers;
    std::vector<char> used;
    std::vector<std::pair<Row,int>> gates;
    std::vector<Edge> two;
    size_t units=0,live=0,wide=0,duplicate=0;
    explicit Census(int n):inputs(n+1),drivers(n+1),used(n+1) {}

    bool edge(int a,int b) const {
        return std::binary_search(pairs.begin(),pairs.end(),Edge{std::min(a,b),std::max(a,b)});
    }
    static Tri sorted(int x,int y,int z) {
        Tri t{x,y,z};
        std::sort(t.begin(),t.end());
        return t;
    }
    bool has(int x,int y,int z) const {
        return std::binary_search(clauses.begin(),clauses.end(),sorted(x,y,z));
    }
    void visit(const Arena &db,const Model &m) {
        units=std::count_if(m.begin(),m.end(),[](int v){return v!=0;});
        Row r;
        for (int pass=0;pass<2;++pass) {
          if (pass) unique_sort(pairs);
          for (U i=0;i+1<db.offsets.size();++i) {
            if (pass && db.offsets[i+1]-db.offsets[i]<=3) continue;
            r.clear();
            bool sat=false;
            for (U j=db.offsets[i];j+1<db.offsets[i+1];++j) {
                int x=db.literals[j];
                if (m[std::abs(x)]*x>0) {sat=true;break;}
                if (!m[std::abs(x)]) r.push_back(x);
            }
            if (sat) continue;
            std::sort(r.begin(),r.end(),[](int a,int b){return std::abs(a)<std::abs(b);});
            bool repeat=false;
            for (size_t j=1;j<r.size();++j) repeat|=std::abs(r[j])==std::abs(r[j-1]);
            if (repeat) {duplicate+=!pass;continue;}
            if (!pass) {
                ++live;
                for (int x:r) used[std::abs(x)]=1;
                if (r.size()==2) pairs.push_back({std::min(r[0],r[1]),std::max(r[0],r[1])});
                if (r.size()==3) {
                    triples.push_back(sig<3>(r));
                    clauses.push_back(sorted(r[0],r[1],r[2]));
                }
                if (r.size()==4) quads.push_back(sig<4>(r));
                wide+=r.size()>32;
            } else if (r.size()>=3 && r.size()<=32) {
                for (int x:r) {
                    if (!std::all_of(r.begin(),r.end(),[&](int y){return x==y || edge(-x,-y);})) continue;
                    Row fanin;
                    for (int y:r) if (x!=y) fanin.push_back(-y);
                    gates.emplace_back(fanin,x);
                }
            }
        }
    }
    }
    void summarize() {
        unique_sort(gates);
        unique_sort(clauses);
        size_t repeats=0,binary=0;
        for (size_t j=0;j<gates.size();++j) {
            const auto &g=gates[j];
            if (j && gates[j-1].first==g.first) ++repeats;
            int x=std::abs(g.second);
            ++drivers[x];
            inputs[x]=g.first;
            if (g.first.size()==2) {
                ++binary;
                two.push_back({std::abs(g.first[0]),std::abs(g.first[1])});
            }
        }
        unique_sort(two);
        // Keep only uniquely oriented AND definitions in the dependency graph.
        Rows consumers(used.size());
        Row todo,depth(used.size()),pending(used.size());
        int unique=0,maxdepth=0,done=0,ambiguous=0;
        for (int i=1;i<int(used.size());++i) if (used[i]) {
            if (drivers[i]!=1) {
                ambiguous+=drivers[i]>1;
                todo.push_back(i);
                continue;
            }
            ++unique;
            for (int x:inputs[i]) {
                consumers[std::abs(x)].push_back(i);
                ++pending[i];
            }
        }
        for (size_t j=0;j<todo.size();++j) {
            int v=todo[j];
            for (int x:consumers[v]) {
                depth[x]=std::max(depth[x],depth[v]+1);
                if (!--pending[x]) {
                    todo.push_back(x);
                    ++done;
                    maxdepth=std::max(maxdepth,depth[x]);
                }
            }
        }
        // Opposite signs on the data endpoints under a single guard
        // witness conditional equality. Count unambiguous mux candidates.
        std::vector<Tri> legs;
        for (auto c:clauses) for (int i=0;i<3;++i) {
            int g=c[i],x=c[(i+1)%3],y=c[(i+2)%3];
            if (std::abs(x)>std::abs(y)) std::swap(x,y);
            if (x<0 || !has(g,-x,-y)) continue;
            legs.push_back({std::abs(g),x,g>0?std::abs(y):-std::abs(y)});
            legs.push_back({std::abs(g),std::abs(y),g>0?x:-x});
        }
        unique_sort(legs);
        int ite=0;
        for (size_t i=0;i<legs.size();) {
            size_t j=i+1;
            while (j<legs.size() && legs[i][0]==legs[j][0] && legs[i][1]==legs[j][1]) ++j;
            if (j==i+2 && legs[i][2]<0 && legs[i+1][2]>0 && -legs[i][2]!=legs[i+1][2]) ++ite;
            i=j;
        }
        auto x2=parity(triples);
        auto x3=parity(quads);
        int ha=0;
        for (auto key:x2) {
            bool yes=false;
            for (int i=0;i<3;++i) for (int j=i+1;j<3;++j)
                yes|=std::binary_search(two.begin(),two.end(),Edge{key[i],key[j]});
            ha+=yes;
        }
        std::cout << "{\"fixed\":"<<units<<",\"active\":"<<std::count(used.begin(),used.end(),1)
                  <<",\"rows\":"<<live<<",\"repeated_var_rows_skipped\":"<<duplicate
                  <<",\"wide\":"<<wide<<",\"and\":"<<gates.size()<<",\"and2\":"<<binary
                  <<",\"shared_inputs\":"<<repeats<<",\"unique_drivers\":"<<unique
                  <<",\"ambiguous\":"<<ambiguous<<",\"dag\":"<<done<<",\"max_depth\":"<<maxdepth
                  <<",\"mux_pairs\":"<<ite<<",\"xor2\":"<<x2.size()<<",\"xor3\":"<<x3.size()
                  <<",\"xor2_with_and2\":"<<ha<<"}\n";
    }
};
}

int main(int argc,char **argv) {
    if (argc!=2) return 1;
    Dimacs input(argv[1]);
    Arena db;
    // The production Arena intentionally skips giant instances. Only the
    // offline measurement may use this larger, separately bounded buffer.
    if (input.vars>3000000 || input.clauses>35000000) return 2;
    db.offsets.reserve(input.clauses+1);
    db.literals.reserve(size_t(4)*input.clauses);
    input.read([&](int x){
        if (db.literals.size()>=200000000) throw std::runtime_error("diagnostic input limit");
        db.literals.push_back(x);
        if (!x) db.offsets.push_back(U(db.literals.size()));
    });
    Census audit(input.vars);
    audit.visit(db,propagate(db,input.vars));
    audit.summarize();
}
