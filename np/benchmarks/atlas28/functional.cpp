// Offline duplicate signal audit on the two retired verification controls.
// Produce a RUP-only LRAT prefix for constants and wire identities. The
// rewritten instance is for measuring memory, not a proof of UNSAT.
#include "../../native_sat/input.hpp"
#include "../../native_sat/stream.hpp"
#include <iostream>
#include <numeric>
#include <map>
#include <tuple>

namespace {
using namespace atlas;
using U=uint32_t;
using Pair=std::array<int,2>;
using Tri=std::array<int,3>;
using Key=std::array<int,4>;

void ensure(bool ok) {
    if (!ok) throw std::runtime_error("invalid netlist premise");
}

struct Audit {
    int vars;
    Arena db;
    Emit proof;
    Model val;
    Row reason,alias,representative;
    int fixed=0,ands=0,muxes=0,shared=0,same=0;
    std::vector<Tri> binary;
    std::vector<Key> ternary;
    Audit(Dimacs &src,FILE *dest):vars(src.vars),proof{dest,true,src.clauses,vars,{}},
        val(vars+1),reason(vars+1),alias(vars+1),representative(vars+1) {
        db.offsets.reserve(src.clauses+1);
        db.literals.reserve(4*src.clauses);
        src.read([&](int x){
            ensure(db.literals.size()<200000000);
            db.literals.push_back(x);
            if (!x) db.offsets.push_back(U(db.literals.size()));
        });
    }

    // One propagated unit per variable, justified by earlier units and
    // the original triggering clause. Never assume a solver assignment.
    void constants() {
        auto slot=[](int x){return 2*std::abs(x)+(x<0);};
        std::vector<U> ptr(2*vars+3), count(db.offsets.size());
        for (int x:db.literals) if (x) ++ptr[slot(x)+1];
        std::partial_sum(ptr.begin(),ptr.end(),ptr.begin());
        std::vector<U> occ(ptr.back()),at(ptr),queue;
        for (U id=1;id<db.offsets.size();++id) {
            count[id]=db.offsets[id]-db.offsets[id-1]-1;
            ensure(count[id]>0);
            if (count[id]==1) queue.push_back(id);
            for (U i=db.offsets[id-1];i+1<db.offsets[id];++i)
                occ[at[slot(db.literals[i])]++]=id;
        }
        for (size_t j=0;j<queue.size();++j) {
            U id=queue[j];
            bool sat=false;
            int x=0;
            Row h;
            for (U i=db.offsets[id-1];i+1<db.offsets[id];++i) {
                int y=db.literals[i],w=std::abs(y);
                if (y*val[w]>0) {sat=true;break;}
                if (!val[w]) {ensure(!x);x=y;}
                else h.push_back(reason[w]);
            }
            if (sat) continue;
            ensure(x!=0);
            int v=std::abs(x);
            val[v]=x>0?1:-1;
            h.push_back(id);
            reason[v]=proof.add({x},h);
            ++fixed;
            int k=slot(-x);
            for (U l=ptr[k];l<ptr[k+1];++l)
                if (--count[occ[l]]==1) queue.push_back(occ[l]);
        }
    }

    // Sorted signed residual. Exclude tautologies from the census.
    bool residual(int id,Row &r,bool rename=false) const {
        r.clear();
        for (U i=db.offsets[id-1];i+1<db.offsets[id];++i) {
            int x=db.literals[i],v=std::abs(x);
            if (x*val[v]>0) return false;
            if (val[v]) continue;
            r.push_back(rename && alias[v]?(x>0?alias[v]:-alias[v]):x);
        }
        std::sort(r.begin(),r.end(),[](int a,int b){
            return std::abs(a)==std::abs(b)?a<b:std::abs(a)<std::abs(b);
        });
        r.erase(std::unique(r.begin(),r.end()),r.end());
        for (size_t i=1;i<r.size();++i) if (r[i-1]==-r[i]) return false;
        return true;
    }
    void hints(int id,Row &h) const {
        ensure(id>0);
        for (U i=db.offsets[id-1];i+1<db.offsets[id];++i) {
            int w=std::abs(db.literals[i]);
            if (reason[w] && std::find(h.begin(),h.end(),reason[w])==h.end())
                h.push_back(reason[w]);
        }
        h.push_back(id);
    }
    int pair(int a,int b) const {
        if (a>b) std::swap(a,b);
        auto it=std::lower_bound(binary.begin(),binary.end(),Tri{a,b,0});
        return it!=binary.end() && (*it)[0]==a && (*it)[1]==b?(*it)[2]:0;
    }
    int triple(int a,int b,int c) const {
        Key key{a,b,c,0};
        std::sort(key.begin(),key.begin()+3);
        auto it=std::lower_bound(ternary.begin(),ternary.end(),key);
        return it!=ternary.end() && std::equal(key.begin(),key.begin()+3,it->begin())?(*it)[3]:0;
    }
    void collect() {
        Row r;
        for (int id=1;id<int(db.offsets.size());++id) if (residual(id,r)) {
            if (r.size()==2) binary.push_back({std::min(r[0],r[1]),std::max(r[0],r[1]),id});
            if (r.size()==3) {
                std::sort(r.begin(),r.end());
                ternary.push_back({r[0],r[1],r[2],id});
            }
        }
        std::sort(binary.begin(),binary.end());
        std::sort(ternary.begin(),ternary.end());
    }
    bool usable(int x,int y) const {
        return std::abs(x)!=std::abs(y) && !alias[std::abs(x)] &&
               !alias[std::abs(y)] && !representative[std::abs(x)];
    }
    void identify(int x,int y) {
        ensure(usable(x,y));
        alias[std::abs(x)]=x>0?y:-y;
        representative[std::abs(y)]=1;
    }

    // Equal signed fanins imply equal outputs in both directions. Keep
    // representatives flat so SAT reconstruction needs no circuit order.
    void conjunctions() {
        std::map<Row,Pair> first;
        Row r,inputs;
        for (int id=1;id<int(db.offsets.size());++id) {
            if (db.offsets[id]-db.offsets[id-1]<4 || !residual(id,r) ||
                r.size()<3 || r.size()>32) continue;
            for (int x:r) {
                inputs.clear();
                for (int y:r) if (x!=y) {
                    if (!pair(-x,-y)) break;
                    inputs.push_back(-y);
                }
                if (inputs.size()+1!=r.size()) continue;
                auto [it,inserted]=first.emplace(inputs,Pair{x,id});
                if (inserted) continue;
                auto [y,other]=it->second;
                if (x==y) continue;
                ++shared;
                if (!usable(x,y)) continue;
                auto direction=[&](int a,int b,int clause) {
                    Row h;
                    for (int lit:inputs) hints(pair(-a,lit),h);
                    hints(clause,h);
                    proof.add({-a,b},h);
                };
                direction(x,y,other);
                direction(y,x,id);
                identify(x,y);
                ++ands;
            }
        }
    }

    // A mux is a pair of conditional equalities on the same output.
    // Normalize inversions at the output. Check both selector cases.
    void switches() {
        std::vector<Tri> legs;
        for (auto r:ternary) for (int i=0;i<3;++i) {
            int g=r[i],x=r[(i+1)%3],y=r[(i+2)%3];
            // A signed equality is usable in either direction, including
            // when the clause contains two positive data literals.
            if (std::abs(x)>std::abs(y)) std::swap(x,y);
            if (x<=0 || !triple(g,-x,-y)) continue;
            legs.push_back({g,x,-y});
            legs.push_back({g,std::abs(y),y<0?x:-x});
        }
        std::sort(legs.begin(),legs.end());
        legs.erase(std::unique(legs.begin(),legs.end()),legs.end());
        std::map<Tri,int> first;
        for (auto [g,x,u]:legs) {
            if (g<0 || alias[x]) continue;
            auto p=std::lower_bound(legs.begin(),legs.end(),Tri{-g,x,INT_MIN});
            if (p==legs.end() || (*p)[0]!=-g || (*p)[1]!=x) continue;
            int v=(*p)[2];
            if (u<0) {u=-u;v=-v;x=-x;}
            bool direct=u==v;
            int y=direct?u:first.emplace(Tri{g,u,v},x).first->second;
            if (!usable(x,y) || (!direct && (std::abs(y)==std::abs(u) || std::abs(y)==std::abs(v)))) continue;
            for (int sign:{1,-1}) {
                int a=sign*x,b=sign*y;
                Row split;
                for (int branch:{1,-1}) {
                    int cond=branch*g,d=sign*(branch==1?u:v);
                    Row h;
                    hints(triple(cond,-a,d),h);
                    if (!direct) hints(triple(cond,-d,b),h);
                    split.push_back(proof.add({cond,-a,b},h));
                }
                proof.add({-a,b},split);
            }
            identify(x,y);
            ++muxes;
            same+=direct;
        }
    }

    // Exact row deduplication by open addressing. Hash equality alone
    // never identifies clauses. Preserve the original wire numbering.
    void project(const std::string &stem) {
        proof.flush();
        binary={};ternary={};
        size_t size=1;
        while (size<db.offsets.size()*3/2) size*=2;
        std::vector<U> slots(size);
        Row kept,r,other;
        for (int id=1;id<int(db.offsets.size());++id) {
            if (!residual(id,r,true)) continue;
            uint64_t k=0;
            for (int x:r) k=(k^U(x))*0x9e3779b97f4a7c15ULL;
            k=(k^(k>>32))&(size-1);
            while (slots[k]) {
                ensure(residual(slots[k],other,true));
                if (r==other) break;
                k=(k+1)&(size-1);
            }
            if (slots[k]) continue;
            slots[k]=id;
            kept.push_back(id);
        }
        File cnf(std::fopen((stem+".cnf").c_str(),"wbx"),std::fclose);
        File map(std::fopen((stem+".map").c_str(),"wbx"),std::fclose);
        ensure(cnf && map);
        for (int i=1;i<=vars;++i) {
            if (val[i]) std::fprintf(map.get(),"%d 0\n",i*val[i]);
            if (alias[i]) std::fprintf(map.get(),"%d %d\n",i,alias[i]);
        }
        std::fprintf(cnf.get(),"p cnf %d %d\n",vars,int(kept.size()));
        Emit data{cnf.get(),false,0,vars,{}};
        for (int id:kept) {
            ensure(residual(id,r,true));
            data.add(r);
        }
        data.flush();
        ensure(!std::ferror(proof.f) && !std::ferror(cnf.get()) && !std::ferror(map.get()));
        std::cout << "{\"constants\":"<<fixed<<",\"shared\":"<<shared
                  <<",\"and_aliases\":"<<ands<<",\"mux_aliases\":"<<muxes
                  <<",\"mux_same\":"<<same<<",\"prefix\":"<<proof.id+1-db.offsets.size()
                  <<",\"rows\":"<<kept.size()<<"}\n";
    }
};
}

int main(int argc,char **argv) {
    if (argc!=4) return 2;
    std::string mode=argv[2],stem=argv[3];
    if (mode!="units" && mode!="and" && mode!="mux" && mode!="both") return 2;
    Dimacs src(argv[1]);
    if (src.vars>3000000 || src.clauses>35000000) return 2;
    File dest(std::fopen((stem+".lrat").c_str(),"wbx"),std::fclose);
    if (!dest) return 2;
    Audit audit(src,dest.get());
    audit.constants();
    if (mode!="units") audit.collect();
    if (mode=="and" || mode=="both") audit.conjunctions();
    if (mode=="mux" || mode=="both") audit.switches();
    audit.project(stem);
}
