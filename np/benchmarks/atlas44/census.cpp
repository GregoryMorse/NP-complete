// Offline gate and signature census. No inferred clause reaches a solver.
#include "../../native_sat/input.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <tuple>

namespace {
using namespace atlas;
using U = uint32_t;
using Bits = std::array<uint64_t,8>;
using Pair = std::array<int,2>;
using Tri = std::array<int,3>;
using Quad = std::array<int,4>;

template<class V> void uniq(V &v) {
    std::sort(v.begin(),v.end());
    v.erase(std::unique(v.begin(),v.end()),v.end());
}
int idx(int x) { return 2*std::abs(x)+(x<0); }

struct FormulaView {
    Arena db;
    Model unit;
    int n;
    explicit FormulaView(Dimacs &src):n(src.vars) {
        if (n>6000000 || src.clauses>20000000) throw std::runtime_error("diagnostic size limit");
        unit.resize(n+1);
        db.offsets.reserve(src.clauses+1);
        db.literals.reserve(size_t(src.clauses)*4);
        Row row;
        src.read([&](int x){
            if (x) { row.push_back(x); return; }
            uniq(row);
            if (row.empty()) throw std::runtime_error("empty input clause");
            bool taut=false;
            for (int l:row) if (l<0 && std::binary_search(row.begin(),row.end(),-l)) { taut=true; break; }
            if (!taut) {
                if (db.literals.size()+row.size()>180000000) throw std::runtime_error("literal limit");
                db.literals.insert(db.literals.end(),row.begin(),row.end());
                db.offsets.push_back(U(db.literals.size()));
            }
            row.clear();
        });
        propagate();
    }
    void propagate() {
        auto &off=db.offsets;
        auto &lit=db.literals;
        std::vector<U> ptr(2*n+3), count(off.size());
        for (int x:lit) ++ptr[idx(x)+1];
        std::partial_sum(ptr.begin(),ptr.end(),ptr.begin());
        std::vector<U> pos(ptr),occ(lit.size());
        Row queue;
        for (U i=0;i+1<off.size();++i) {
            count[i]=off[i+1]-off[i];
            if (count[i]==1) queue.push_back(lit[off[i]]);
            for (U j=off[i];j<off[i+1];++j) occ[pos[idx(lit[j])]++]=i;
        }
        for (size_t t=0;t<queue.size();++t) {
            int x=queue[t],v=std::abs(x);
            if (unit[v]*x<0) throw std::runtime_error("unit conflict");
            if (unit[v]) continue;
            unit[v]=x>0?1:-1;
            for (U j=ptr[idx(-x)];j<ptr[idx(-x)+1];++j) {
                U i=occ[j];
                if (!--count[i]) throw std::runtime_error("clause conflict");
                if (count[i]!=1) continue;
                for (U k=off[i];k<off[i+1];++k) {
                    int y=lit[k];
                    if (!unit[std::abs(y)]) queue.push_back(y);
                }
            }
        }
    }
    template<class F> void visit(F f) const {
        Row r;
        for (U i=0;i+1<db.offsets.size();++i) {
            r.clear();
            bool sat=false;
            for (U j=db.offsets[i];j<db.offsets[i+1];++j) {
                int x=db.literals[j],v=unit[std::abs(x)]*x;
                if (v>0) {sat=true; break;}
                if (!v) r.push_back(x);
            }
            if (!sat) f(r);
        }
    }
};

enum Type { INPUT, AND, MUX, MAJ, XOR };
struct Gate {
    Type op=INPUT;
    int sign=1;
    Row in;
    // Signed fanins, plus an optional inversion on the result.
    template<class F> uint64_t eval(F val) const {
        uint64_t y=val(in[0]),b=val(in[1]);
        if (op==AND || op==XOR) {
            for (size_t j=1;j<in.size();++j)
                y=op==AND ? y & val(in[j]) : y ^ val(in[j]);
        } else {
            uint64_t c=val(in[2]);
            y=op==MUX ? (y&b)|(~y&c) : (y&b)|(y&c)|(b&c);
        }
        return sign>0?y:~y;
    }
};

struct Circuit {
    int n,live=0,ambiguous=0,extra=0,feedback=0,depth=0,skipped=0,orient=0;
    std::vector<Gate> gates;
    std::vector<char> used,conflict;
    std::vector<Pair> binary;
    std::vector<Tri> ternary;
    std::vector<Quad> quads;
    Row order;
    explicit Circuit(const FormulaView &p):n(p.n),gates(n+1),used(n+1),conflict(n+1) {
        p.visit([&](const Row &r){
            ++live;
            for (int x:r) used[std::abs(x)]=1;
            if (r.size()==2) binary.push_back({r[0],r[1]});
            if (r.size()==3) ternary.push_back({r[0],r[1],r[2]});
            if (r.size()==4) quads.push_back({r[0],r[1],r[2],r[3]});
        });
        uniq(binary);
        p.visit([&](const Row &r){
            if (r.size()<3 || r.size()>17) return;
            for (int x:r) {
                bool ok=true;
                for (int y:r) if (x!=y) {
                    Pair key{std::min(-x,-y),std::max(-x,-y)};
                    if (!std::binary_search(binary.begin(),binary.end(),key)) {ok=false; break;}
                }
                if (!ok) continue;
                Row inputs;
                for (int y:r) if (x!=y) inputs.push_back(-y);
                install(x,AND,std::move(inputs));
            }
        });
        binary={};
        switches();
        parity(ternary);
        parity(quads);
        topo();
    }
    void install(int x,Type op,Row in) {
        auto &g=gates[std::abs(x)];
        if (op!=MUX) std::sort(in.begin(),in.end());
        int sign=x<0?-1:1;
        if (g.op!=INPUT) {
            if (g.op!=op || g.sign!=sign || g.in!=in) {
                ++extra;
                if (!conflict[std::abs(x)]) {conflict[std::abs(x)]=1; ++ambiguous;}
            }
            return;
        }
        g={op,sign,std::move(in)};
    }
    bool has(Tri t) const {
        std::sort(t.begin(),t.end());
        return std::binary_search(ternary.begin(),ternary.end(),t);
    }
    void switches() {
        uniq(ternary);
        std::vector<Tri> legs,edges;
        for (auto r:ternary) {
            if (has({-r[0],-r[1],-r[2]}))
                for (int j=0;j<3;++j) if (r[j]>0)
                    edges.push_back({r[j],-r[(j+1)%3],-r[(j+2)%3]});
            for (int j=0;j<3;++j) {
                int g=r[j],x=r[(j+1)%3],y=r[(j+2)%3];
                if (std::abs(x)>std::abs(y)) std::swap(x,y);
                if (x<=0 || !has({g,-x,-y})) continue;
                legs.push_back({x,g,-y});
                legs.push_back({std::abs(y),g,y<0?x:-x});
            }
        }
        uniq(legs);
        for (size_t i=0;i<legs.size();) {
            auto [x,g,d]=legs[i];
            size_t j=i+1;
            while (j<legs.size() && legs[j][0]==x && legs[j][1]==g) ++j;
            // Unique data on both legs. Equal absolute inputs are aliases or XOR.
            if (g<0 && j==i+1) {
                auto p=std::lower_bound(legs.begin(),legs.end(),Tri{x,-g,INT_MIN});
                if (p!=legs.end() && (*p)[0]==x && (*p)[1]==-g &&
                    (p+1==legs.end() || p[1][0]!=x || p[1][1]!=-g) &&
                    std::abs(d)!=std::abs((*p)[2])) install(x,MUX,{-g,d,(*p)[2]});
            }
            i=j;
        }
        legs={};
        // Three complementary clause pairs for the three majority edges.
        for (auto &e:edges) if (e[1]>e[2]) std::swap(e[1],e[2]);
        uniq(edges);
        for (size_t i=0;i<edges.size();) {
            size_t j=i+1;
            int x=edges[i][0];
            while (j<edges.size() && edges[j][0]==x) ++j;
            if (j-i>64) ++skipped;
            else for (size_t k=i;k<j;++k) for (size_t l=k+1;l<j && edges[l][1]==edges[k][1];++l) {
                int a=edges[k][1],b=edges[k][2],c=edges[l][2];
                if (b!=-c && std::binary_search(edges.begin()+i,edges.begin()+j,Tri{x,b,c}))
                    install(x,MAJ,{a,b,c});
            }
            i=j;
        }
    }
    template<size_t N> void parity(std::vector<std::array<int,N>> &rows) {
        // A complete parity table admits any orientation. Prefer a free output,
        // breaking ties by the highest ID, and count the ambiguous choices.
        auto key=[](std::array<int,N> a) {
            for (auto &l:a) l=std::abs(l);
            std::sort(a.begin(),a.end());
            return a;
        };
        std::sort(rows.begin(),rows.end(),[&](auto a,auto b){return key(a)<key(b);});
        for (size_t i=0;i<rows.size();) {
            auto k=key(rows[i]);
            U mask=0;
            do {
                U bits=0;
                for (int l:rows[i]) if (l<0)
                    bits|=1u<<(std::lower_bound(k.begin(),k.end(),-l)-k.begin());
                mask|=1u<<bits;
            } while (++i<rows.size() && key(rows[i])==k);
            U even=N==3?0x69:0x9669,odd=N==3?0x96:0x6996;
            if ((mask&even)!=even && (mask&odd)!=odd) continue;
            int x=0,free=0;
            for (int v:k) if (gates[v].op==INPUT) {x=v;++free;}
            if (!x) continue;
            orient+=free>1;
            Row fanin;
            for (int v:k) if (v!=x) fanin.push_back(v);
            install((mask&even)==even?-x:x,XOR,std::move(fanin));
        }
        rows={};
    }
    void topo() {
        Rows consumers(n+1);
        Row degree(n+1),levels(n+1);
        int left=0;
        for (int v=1;v<=n;++v) if (used[v]) {
            ++left;
            degree[v]=int(gates[v].in.size());
            if (!degree[v]) order.push_back(v);
            for (int x:gates[v].in) consumers[std::abs(x)].push_back(v);
        }
        int cut=1;
        for (size_t i=0;i<size_t(left);++i) {
            if (i==order.size()) {
                while (!used[cut] || !degree[cut]) ++cut;
                gates[cut]={}; degree[cut]=0; levels[cut]=0;
                order.push_back(cut);
                ++feedback;
            }
            int v=order[i];
            depth=std::max(depth,levels[v]);
            for (int w:consumers[v]) if (degree[w]) {
                levels[w]=std::max(levels[w],1+levels[v]);
                if (!--degree[w]) order.push_back(w);
            }
        }
    }
};

// Truth tables over at most three cut variables, complement allowed on all pins.
// Combine child functions exactly, even across reconvergent fanout.
struct Cut { Tri ids; int bits; };
int width(const Tri &a) { return a[2] ? 3 : a[1] ? 2 : 1; }
int stretch(const Cut &c,const Tri &key) {
    constexpr int pats[3]={0xaa,0xcc,0xf0};
    int vars[3]={};
    for (int i=0;i<width(c.ids);++i)
        vars[i]=pats[std::find(key.begin(),key.end(),c.ids[i])-key.begin()];
    int result=0;
    for (int a=0;a<(1<<width(c.ids));++a) if ((c.bits>>a)&1) {
        int term=255;
        for (int i=0;i<width(c.ids);++i) term&=((a>>i)&1)?vars[i]:~vars[i];
        result|=term;
    }
    return result;
}

struct Adders {
    int truncated=0;
    struct Match {
        Tri key;
        bool sum;
        int output;
        bool operator<(const Match &b) const {
            return std::tie(key,sum,output)<std::tie(b.key,b.sum,b.output);
        }
    };
    std::vector<Match> matches;
    int sums[4]={},paired[4]={},supports[4]={};
    int64_t pairs[4]={};
    explicit Adders(const Circuit &dag) {
        std::vector<std::vector<Cut>> cuts(dag.n+1);
        Row uses(dag.n+1);
        for (int v:dag.order) for (int x:dag.gates[v].in) ++uses[std::abs(x)];
        for (int v:dag.order) {
            const Gate &g=dag.gates[v];
            auto &dst=cuts[v];
            dst.push_back({{v,0,0},2});
            if (g.in.size()==2 || g.in.size()==3) {
                int budget=256;
                const Cut *parts[3]={};
                auto combine=[&](auto &self,size_t j,Tri key,int n)->bool {
                    if (j<g.in.size()) {
                        for (const Cut &c:cuts[std::abs(g.in[j])]) {
                            if (--budget<0) return false;
                            Tri next=key;
                            int m=n;
                            for (int y:c.ids) if (y && std::find(next.begin(),next.end(),y)==next.end()) {
                                if (m<3) next[m]=y;
                                ++m;
                            }
                            if (m>3) continue;
                            parts[j]=&c;
                            if (!self(self,j+1,next,m)) return false;
                        }
                        return true;
                    }
                    if (n==3) std::sort(key.begin(),key.end());
                    else if (n==2 && key[0]>key[1]) std::swap(key[0],key[1]);
                    int mask=(1<<(1<<n))-1;
                    int bits=int(g.eval([&](int x)->uint64_t{
                        int k=int(std::find(g.in.begin(),g.in.end(),x)-g.in.begin());
                        int b=stretch(*parts[k],key);
                        return U(x>0?b:~b);
                    }) & mask);
                    for (auto &old:dst) if (old.ids==key && old.bits==bits) return true;
                    if (dst.size()>=16) return false;
                    dst.push_back({key,bits});
                    if (n==2 || n==3) {
                        bool sum=n==2?(bits==6 || bits==9):(bits==0x96 || bits==0x69);
                        int pop=__builtin_popcount(U(bits));
                        bool carry=n==2 ? (pop==1 || pop==3) :
                            (bits==0xe8 || bits==0xd4 || bits==0xb2 || bits==0x71 ||
                             bits==0x17 || bits==0x2b || bits==0x4d || bits==0x8e);
                        if (sum || carry) matches.push_back({key,sum,v});
                    }
                    return true;
                };
                if (!combine(combine,0,{},0)) ++truncated;
            }
            for (int x:g.in) if (!--uses[std::abs(x)]) std::vector<Cut>().swap(cuts[std::abs(x)]);
            if (!uses[v]) std::vector<Cut>().swap(dst);
        }
        std::sort(matches.begin(),matches.end());
        std::vector<char> has(dag.n+1),both(dag.n+1);
        for (size_t i=0;i<matches.size();) {
            size_t j=i;
            int k=width(matches[i].key);
            Row carry,sum;
            while (j<matches.size() && matches[j].key==matches[i].key) {
                const auto &m=matches[j++];
                (m.sum?sum:carry).push_back(m.output);
            }
            uniq(carry); uniq(sum);
            bool paired_key=false;
            for (int x:sum) {
                int count=int(carry.size())-int(std::binary_search(carry.begin(),carry.end(),x));
                pairs[k]+=count;
                paired_key|=count!=0;
                if (!(has[x]&(1<<k))) ++sums[k];
                has[x]|=1<<k;
                if (count && !(both[x]&(1<<k))) { ++paired[k]; both[x]|=1<<k; }
            }
            supports[k]+=paired_key;
            i=j;
        }
    }
};

struct Partition {
    size_t classes=0,constant=0,repeated=0,singletons=0,largest=0,beyond=0,balanced=0;
    std::map<int,int> histogram;
    void measure(const std::vector<Bits> &sig,const Row &wires,const Row &representative,int words) {
        // Sort by all eight words. This also sorts by every prefix.
        for (size_t i=0;i<wires.size();) {
            size_t j=i+1;
            const auto &s=sig[wires[i]];
            while (j<wires.size() && std::equal(s.begin(),s.begin()+words,sig[wires[j]].begin())) ++j;
            int pop=0;
            for (int b=0;b<words;++b) pop+=__builtin_popcountll(s[b]);
            if (pop==0) constant+=j-i;
            else {
                ++classes;
                if (j==i+1) ++singletons;
                else {
                    ++histogram[int(j-i)];
                    largest=std::max(largest,j-i);
                    repeated+=j-i;
                    Row groups;
                    for (size_t p=i;p<j;++p) groups.push_back(std::abs(representative[wires[p]]));
                    uniq(groups);
                    beyond+=groups.size()-1;
                    if (pop>=8*words && pop<=56*words) balanced+=groups.size()-1;
                }
            }
            i=j;
        }
    }
    void write(std::ostream &o) const {
        o<<"{\"classes\":"<<classes<<",\"constants\":"<<constant
         <<",\"singletons\":"<<singletons<<",\"repeated_wires\":"<<repeated
         <<",\"largest\":"<<largest<<",\"beyond_structure\":"<<beyond
         <<",\"balanced_beyond\":"<<balanced<<",\"sizes\":{";
        bool first=true;
        for (auto [k,n]:histogram) {
            if (!first) o<<',';
            first=false;
            o<<'"'<<k<<"\":"<<n;
        }
        o<<"}}";
    }
};


// Short, independently checkable miters on selected nonstructural matches.
// Unexpanded inputs are independent. UNSAT proves a local identity, while
// SAT only witnesses a difference in this relaxation of the full circuit.
struct Probe {
    int a,b;
    bool balanced;
    void write(const Circuit &dag,const std::filesystem::path &file) const {
        std::map<int,int> rename;
        Rows cnf;
        Row queue;
        auto lit=[&](int x){
            auto [it,newvar]=rename.emplace(std::abs(x),int(rename.size())+1);
            if (newvar) queue.push_back(std::abs(x));
            return x<0?-it->second:it->second;
        };
        int u=lit(a),v=lit(b);
        cnf={{u,v},{-u,-v}};
        size_t start=0;
        for (int level=0;level<6 && start<queue.size();++level) {
            size_t end=std::min<size_t>(queue.size(),2048);
            for (size_t j=start;j<end;++j) {
                int w=queue[j];
                const auto &g=dag.gates[w];
                if (g.op==INPUT) continue;
                int y=lit(g.sign*w);
                Row x;
                for (int p:g.in) x.push_back(lit(p));
                if (g.op==AND) {
                    Row head{y};
                    for (int p:x) {cnf.push_back({-y,p}); head.push_back(-p);}
                    cnf.push_back(std::move(head));
                } else if (g.op==XOR) {
                    for (int mask=0;mask<(1<<int(x.size()));++mask) {
                        Row r{__builtin_parity(U(mask))?y:-y};
                        for (int k=0;k<int(x.size());++k) r.push_back(mask&(1<<k)?-x[k]:x[k]);
                        cnf.push_back(std::move(r));
                    }
                } else if (g.op==MUX) {
                    for (int s:{1,-1}) {
                        cnf.push_back({-x[0],s*x[1],-s*y});
                        cnf.push_back({ x[0],s*x[2],-s*y});
                    }
                } else {
                    for (int k=0;k<3;++k) for (int s:{1,-1})
                        cnf.push_back({s*x[k],s*x[(k+1)%3],-s*y});
                }
            }
            start=end;
            if (start==2048) break;
        }
        std::ofstream out(file);
        out<<"p cnf "<<queue.size()<<' '<<cnf.size()<<'\n';
        for (auto &row:cnf) {
            for (int x:row) out<<x<<' ';
            out<<"0\n";
        }
        if (!out) throw std::runtime_error("probe write failed");
    }
};

void probes(const Circuit &dag,const std::vector<Bits> &sig,const Row &wires,
            const Row &rep,const Model &polarity,const std::filesystem::path &dir) {
    std::vector<Probe> sample[2];
    int seen[2]={};
    std::mt19937_64 rng(44512);
    for (size_t i=0;i<wires.size();) {
        size_t j=i+1;
        auto &bits=sig[wires[i]];
        while (j<wires.size() && bits==sig[wires[j]]) ++j;
        if (j>i+1) {
            int pop=0;
            for (auto w:bits) pop+=__builtin_popcountll(w);
            if (pop) {
                bool balanced=pop>=64 && pop<=448;
                std::map<int,int> reps;
                for (size_t k=i;k<j;++k) {
                    int v=wires[k],key=std::abs(rep[v]);
                    auto it=reps.emplace(key,v).first;
                    it->second=std::min(it->second,v);
                }
                int a=reps.begin()->second;
                for (auto [key,b]:reps) if (b!=a) {
                    int n=++seen[balanced];
                    uint64_t slot=n<=64 ? n-1 : rng()%uint64_t(n);
                    if (slot>=64) continue;
                    auto &s=sample[balanced];
                    if (slot==s.size()) s.push_back({});
                    s[slot]={a,polarity[a]*polarity[b]*b,balanced};
                }
            }
        }
        i=j;
    }
    std::ofstream out(dir/"pairs.txt");
    int id=0;
    for (const auto &pool:sample) for (auto p:pool) {
        p.write(dag,dir/(std::to_string(id)+".cnf"));
        out<<id++<<' '<<p.a<<' '<<p.b<<' '<<p.balanced<<'\n';
    }
    if (!out) throw std::runtime_error("probe manifest failed");
}

struct Simulation {
    int exact=0,drivers[5]={},models=0;
    Partition first,both;
    explicit Simulation(const Circuit &dag,const FormulaView &p,Dimacs &src,const char *dir) {
        std::vector<Bits> sig(dag.n+1);
        Row rep(dag.n+1);
        std::mt19937_64 rng(4400256), second(4400512);
        // Share structurally equal functions, normalizing signed fanins.
        std::map<std::pair<Type,Row>,int> prior;
        for (int v:dag.order) {
            const auto &g=dag.gates[v];
            ++drivers[g.op];
            rep[v]=v;
            if (g.op==INPUT) {
                for (int j=0;j<8;++j) sig[v][j]=j<4?rng():second();
                continue;
            }
            Row key;
            int sign=g.sign;
            for (int x:g.in) {
                int y=x>0?rep[x]:-rep[-x];
                if (g.op==XOR && y<0) {y=-y;sign=-sign;}
                key.push_back(y);
            }
            if (g.op==MUX) {
                if (key[0]<0) {key[0]=-key[0];std::swap(key[1],key[2]);}
                if (key[1]<0) {key[1]=-key[1];key[2]=-key[2];sign=-sign;}
            } else {
                if (g.op==MAJ && std::count_if(key.begin(),key.end(),[](int x){return x<0;})>=2) {
                    sign=-sign;
                    for (int &x:key) x=-x;
                }
                std::sort(key.begin(),key.end());
            }
            auto entry=prior.emplace(std::make_pair(g.op,std::move(key)),sign*v);
            if (!entry.second) {rep[v]=sign*entry.first->second; ++exact;}
            for (int j=0;j<8;++j)
                sig[v][j]=g.eval([&](int x){return x>0?sig[x][j]:~sig[-x][j];});
        }
        prior.clear();
        // This is a relaxation. Check all remaining clauses, then re-read the input.
        Bits ok; ok.fill(~uint64_t(0));
        p.visit([&](const Row &r){
            for (int j=0;j<8;++j) if (ok[j]) {
                uint64_t sat=0;
                for (int l:r) sat|=l>0?sig[l][j]:~sig[-l][j];
                ok[j]&=sat;
            }
        });
        for (int j=0;j<8;++j) if (ok[j]) {
            models+=__builtin_popcountll(ok[j]);
            int bit=__builtin_ctzll(ok[j]);
            Model witness=p.unit;
            for (int x=1;x<=dag.n;++x) if (!witness[x]) witness[x]=((sig[x][j]>>bit)&1)?1:-1;
            if (!src.accepts(witness)) throw std::runtime_error("invalid simulated model");
        }
        Row wires;
        Model polarity(dag.n+1,1);
        for (int v:dag.order) if (dag.gates[v].op!=INPUT) {
            if (sig[v][0]&1) { polarity[v]=-1; for (auto &w:sig[v]) w=~w; }
            wires.push_back(v);
        }
        std::sort(wires.begin(),wires.end(),[&](int a,int b){return sig[a]<sig[b];});
        first.measure(sig,wires,rep,4);
        both.measure(sig,wires,rep,8);
        if (dir) probes(dag,sig,wires,rep,polarity,dir);
    }
};
}

int main(int argc,char **argv) {
    if (argc!=2 && argc!=3) return 1;
    Dimacs src(argv[1]);
    FormulaView p(src);
    Circuit dag(p);
    Adders add(dag);
    Simulation s(dag,p,src,argc==3?argv[2]:nullptr);
    int fixed=std::count_if(p.unit.begin(),p.unit.end(),[](int v){return v!=0;});
    std::cout<<"{\"fixed\":"<<fixed<<",\"active\":"<<dag.order.size()
        <<",\"residual\":"<<dag.live<<",\"free\":"<<s.drivers[INPUT]
        <<",\"and\":"<<s.drivers[AND]<<",\"mux\":"<<s.drivers[MUX]
        <<",\"maj\":"<<s.drivers[MAJ]<<",\"xor\":"<<s.drivers[XOR]
        <<",\"feedback\":"<<dag.feedback<<",\"ambiguous\":"<<dag.ambiguous
        <<",\"xor_ties\":"<<dag.orient<<",\"maj_skips\":"<<dag.skipped
        <<",\"depth\":"<<dag.depth<<",\"structural\":"<<s.exact<<",\"sim_models\":"<<s.models
        <<",\"cut_caps\":"<<add.truncated;
    for (int k:{2,3}) std::cout<<",\"xor"<<k<<"\":"<<add.sums[k]
        <<",\"paired"<<k<<"\":"<<add.paired[k]<<",\"pairs"<<k<<"\":"<<add.pairs[k]
        <<",\"supports"<<k<<"\":"<<add.supports[k];
    std::cout<<",\"sim256\":";
    s.first.write(std::cout);
    std::cout<<",\"sim512\":";
    s.both.write(std::cout);
    std::cout<<"}\n";
}
