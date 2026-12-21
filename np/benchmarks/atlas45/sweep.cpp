// Offline comparison only. Reuse the archived gate extractor without
// changing the byte-locked source of the study 44 measurements.
#include "gates.inc"
#include <deque>
#include <unordered_map>
#include <filesystem>
namespace fs=std::filesystem;
namespace {
using namespace atlas;
struct Result {
    int merged=0,structural=0,rebuilt=0,semantic=0,local=0,attempts=0,failed=0;
    int rounds=0,examples=0,split=0,confirmed=0,filtered=0,output=0;
    bool stopped=false,limited=false;
};

// Unit propagation always uses original clause numbers. Branch decisions
// are restricted to the nearby cone. Its constraints are never new axioms.
struct Proof {
    int n,m;
    Rows rows,occ;
    Model value;
    Row trail,why,need;
    size_t root=0;
    int64_t fuel;
    std::ofstream out;
    int last;
    explicit Proof(const FormulaView &p,const fs::path &dir)
        : n(p.n),m(int(p.db.offsets.size()-1)),rows(1),occ(2*n+2),
          value(n+1),why(n+1),need(n+1),fuel(150000000),out(dir/"prefix"),last(m) {
        out.exceptions(std::ios::badbit|std::ios::failbit);
        rows.reserve(m+400000);
        for (int i=1;i<=m;++i) {
            Row r(p.db.literals.begin()+p.db.offsets[i-1],p.db.literals.begin()+p.db.offsets[i]);
            if (r.size()==1 && !val(r[0])) assign(r[0],i);
            index(std::move(r));
        }
        if (propagate(0) || value!=p.unit) throw std::runtime_error("root closure");
        root=trail.size();
    }
    void index(Row r) {
        for (int x:r) occ[idx(x)].push_back(int(rows.size()));
        rows.push_back(std::move(r));
    }
    int val(int x) const {return x<0?-value[-x]:value[x];}
    void assign(int x,int id) {
        value[std::abs(x)]=x>0?1:-1;
        why[std::abs(x)]=id;
        trail.push_back(x);
    }
    int propagate(size_t start) {
        for (size_t j=start;j<trail.size();++j) {
            for (int id:occ[idx(-trail[j])]) {
                int unit=0;
                if ((fuel-=1+int(rows[id].size()))<0) return 0;
                for (int x:rows[id]) {
                    if (val(x)>0) {unit=INT_MAX;break;}
                    if (!val(x)) {
                        if (unit) {unit=INT_MAX;break;}
                        unit=x;
                    }
                }
                if (!unit) return id;
                if (unit!=INT_MAX) assign(unit,id);
            }
        }
        return 0;
    }
    void clear() {
        while (trail.size()>root) {
            int v=std::abs(trail.back());
            trail.pop_back();
            value[v]=0;why[v]=0;
        }
    }
    int emit(const Row &r,const Row &hints,bool keep=true) {
        if (hints.empty()) throw std::runtime_error("empty RUP");
        out<<++last<<' ';
        for (int x:r) out<<x<<' ';
        out<<"0 ";
        for (int j:hints) out<<j<<' ';
        out<<"0\n";
        if (keep) index(r);
        return last;
    }
    // Slice out only the antecedents of a conflict, including initial units.
    int conflict(const Row &clause,int id) {
        Row hints{id};
        auto mark=[&](int i) {
            for (int x:rows[i]) if (val(x)<0) need[std::abs(x)]=1;
        };
        mark(id);
        for (auto it=trail.rbegin();it!=trail.rend();++it) {
            int v=std::abs(*it);
            if (!need[v]) continue;
            need[v]=0;
            if (why[v]) {hints.push_back(why[v]);mark(why[v]);}
        }
        std::reverse(hints.begin(),hints.end());
        return emit(clause,hints);
    }
    int rup(const Row &clause) {
        clear();
        for (int x:clause) {
            if (val(x)) throw std::runtime_error("repeated or fixed assumption");
            assign(-x,0);
        }
        int id=propagate(root);
        return id ? conflict(clause,id) : 0;
    }
};

struct Signature {
    Bits bits;
    bool operator==(const Signature &b) const {return bits==b.bits;}
};
struct Hash {
    size_t operator()(const Signature &s) const {
        return s.bits[0]^(s.bits[1]*0x9e3779b97f4a7c15ull)^s.bits[7];
    }
};
struct Sweep {
    const Circuit &dag;
    Proof &p;
    Result r;
    Row parent,to,from;
    std::vector<Bits> sig;
    std::vector<Row> examples;
    std::map<std::pair<int,Row>,int> structural;
    std::unordered_map<Signature,int,Hash> groups;
    std::vector<uint64_t> extra;
    std::ofstream merges;
    bool full;
    std::mt19937_64 random{4501};
    int splits=0;
    Sweep(const Circuit &dag,Proof &p,const fs::path &folder,bool full)
        :dag(dag),p(p),parent(dag.n+1),to(dag.n+1),from(dag.n+1),
         sig(dag.n+1),extra(dag.n+1),merges(folder/"merges"),full(full) {
        merges.exceptions(std::ios::failbit|std::ios::badbit);
        std::iota(parent.begin(),parent.end(),0);
        std::mt19937_64 first(4400256),second(4400512);
        for (int v:dag.order) {
            const Gate &g=dag.gates[v];
            for (int j=0;j<8;++j)
                sig[v][j]=g.op==INPUT ? (j<4?first():second()) :
                    g.eval([&](int x){return x<0?~sig[-x][j]:sig[x][j];});
        }
    }
    int rep(int x) const {
        while (parent[std::abs(x)]!=std::abs(x)) x=x<0?-parent[-x]:parent[x];
        return x;
    }
    // Online hash of definitions on the current signed quotient.
    int same(int v) {
        auto &g=dag.gates[v];
        Row in;
        int sign=g.sign;
        for (int x:g.in) {
            x=rep(x);
            if (g.op==XOR && x<0) {x=-x;sign=-sign;}
            in.push_back(x);
        }
        if (g.op==MUX) {
            if (in[0]<0) {in[0]=-in[0];std::swap(in[1],in[2]);}
            if (in[1]<0) {in[1]=-in[1];in[2]=-in[2];sign=-sign;}
        } else {
            if (g.op==MAJ && std::count_if(in.begin(),in.end(),[](int x){return x<0;})>=2) {
                sign=-sign;
                for (int &x:in) x=-x;
            }
            std::sort(in.begin(),in.end());
        }
        auto [it,newkey]=structural.emplace(std::make_pair(int(g.op),std::move(in)),sign*v);
        return newkey?0:sign*it->second;
    }
    // A failed bounded probe need not have a model of the whole circuit.
    // Complete just its free inputs and evaluate all gates. Only actual
    // differing output bits may split the simulation buckets.
    void sample(int a,int b) {
        if (examples.size()>=64) return;
        Row ex{a,b};
        for (int x:p.trail) if (dag.gates[std::abs(x)].op==INPUT && dag.used[std::abs(x)])
            ex.push_back(x);
        examples.push_back(std::move(ex));
    }
    void refine() {
        if (examples.empty()) return;
        for (int v:dag.order) if (dag.gates[v].op==INPUT) extra[v]=random();
        for (size_t i=0;i<examples.size();++i)
            for (size_t j=2;j<examples[i].size();++j) {
                int x=examples[i][j];
                auto &e=extra[std::abs(x)];
                uint64_t bit=uint64_t(1)<<i;
                if (x>0) e|=bit; else e&=~bit;
            }
        auto word=[&](int x){return x<0?~extra[-x]:extra[x];};
        for (int v:dag.order) if (dag.gates[v].op!=INPUT) extra[v]=dag.gates[v].eval(word);
        for (size_t i=0;i<examples.size();++i)
            r.confirmed+=((word(examples[i][0])^word(examples[i][1]))>>i)&1;
        r.examples+=int(examples.size());
        examples.clear();
    }
    // A small DPLL proof. Two RUP children give the parent with exactly
    // those two hints. No branch assumption survives at its parent.
    int prove(Row &clause,int depth) {
        if (int id=p.rup(clause)) return id;
        if (!depth || splits<=0 || p.fuel<=0) return 0;
        Row cone{std::abs(clause[0]),std::abs(clause[1])};
        int pivot=0;
        for (size_t i=0;i<cone.size() && i<32 && !pivot;++i)
            for (int x:dag.gates[cone[i]].in) {
                x=std::abs(rep(x));
                if (!p.value[x]) {pivot=x;break;}
                if (std::find(cone.begin(),cone.end(),x)==cone.end()) cone.push_back(x);
            }
        if (!pivot) return 0;
        --splits; ++r.split;
        clause.push_back(pivot);
        int a=prove(clause,depth-1),b=0;
        clause.back()=-pivot;
        if (a) b=prove(clause,depth-1);
        clause.pop_back();
        return b ? p.emit(clause,{a,b}) : 0;
    }
    bool check(int x,int y,bool direct) {
        ++r.attempts;
        splits=full ? 32 : 0;
        int initial=r.split;
        Row a{-x,y},b{x,-y};
        int f=prove(a,6);
        int g=f ? prove(b,6) : 0;
        if (!g) {
            if (full && !direct) sample(x,y);
            ++r.failed;
            return false;
        }
        parent[x]=y;to[x]=f;from[x]=g;
        merges<<x<<' '<<y<<' '<<f<<' '<<g<<'\n';
        ++r.merged;
        if (direct) ++r.structural; else ++r.semantic;
        if (r.split!=initial) ++r.local;
        if (r.rounds>1) ++r.rebuilt;
        return true;
    }
    void run() {
        int pilots=0;
        bool semantic=true;
        for (int pass=0;pass<(full?4:1);++pass) {
            ++r.rounds;
            int before=r.merged;
            structural.clear();groups.clear();
            for (int v:dag.order) {
                if (p.fuel<=0 || p.last-p.m>=380000 || r.attempts>=120000) {
                    r.limited=true;break;
                }
                if (dag.gates[v].op==INPUT || parent[v]!=v) continue;
                int same_gate=same(v);
                if (same_gate) {
                    int y=rep(same_gate);
                    if (std::abs(y)!=v && check(v,y,true)) continue;
                }
                if (!semantic) continue;
                Signature key{sig[v]};
                bool sign=key.bits[0]&1;
                if (sign) for (auto &s:key.bits) s=~s;
                if (key.bits==Bits{}) continue;
                auto [it,newkey]=groups.emplace(key,sign?-v:v);
                if (newkey) continue;
                int y=rep(sign?-it->second:it->second);
                if (std::abs(y)==v || y==same_gate) continue;
                if (pass && extra[v]!=(y>0?extra[y]:~extra[-y])) {
                    ++r.filtered;
                    continue;
                }
                ++pilots;
                check(v,y,false);
                // Stop speculative probes on low yield. Exact hashes stay eligible.
                if ((pilots==32 && !r.semantic) || pilots==4096)
                    semantic=false;
                if (!semantic) r.stopped=true;
            }
            if (r.limited || r.merged==before) break;
            if (full) refine();
        }
        p.clear();
        merges.close();
    }

    // Chain the signed two-clause implications back from a false projected
    // literal. Cache visited vertices separately for each projected clause.
    void project(const fs::path &dir) {
        Row stamp(dag.n+1),keep,changed;
        std::vector<char> alive(p.last+1);
        for (int id=1;id<=p.m;++id) {
            const Row &old=p.rows[id];
            bool differs=false,taut=false;
            Row mapped,hints;
            for (int x:old) {
                int y=rep(x);
                differs|=x!=y;
                mapped.push_back(y);
            }
            if (!differs) {
                alive[id]=1;
                keep.push_back(id);
                continue;
            }
            uniq(mapped);
            for (int x:mapped) if (x<0 && std::binary_search(mapped.begin(),mapped.end(),-x))
                taut=true;
            if (taut) continue;
            for (int x:old) {
                size_t start=hints.size();
                while (parent[std::abs(x)]!=std::abs(x) && stamp[std::abs(x)]!=id) {
                    stamp[std::abs(x)]=id;
                    hints.push_back(x>0 ? to[x] : from[-x]);
                    x=x>0?parent[x]:-parent[-x];
                }
                std::reverse(hints.begin()+start,hints.end());
            }
            hints.push_back(id);
            changed.push_back(p.emit(mapped,hints));
        }
        int end=int(alive.size())-1;
        for (int i=1;i<=end;) {
            Row removed;
            for (;i<=end && removed.size()<2048;++i) if (!alive[i]) removed.push_back(i);
            if (removed.empty()) continue;
            p.out<<p.last<<" d ";
            for (int id:removed) p.out<<id<<' ';
            p.out<<"0\n";
        }
        p.out.close();
        keep.insert(keep.end(),changed.begin(),changed.end());
        r.output=int(keep.size());
        std::ofstream cnf(dir/"rewrite.cnf"),ids(dir/"ids"),map(dir/"map");
        cnf.exceptions(std::ios::badbit|std::ios::failbit);
        ids.exceptions(std::ios::badbit|std::ios::failbit);
        map.exceptions(std::ios::badbit|std::ios::failbit);
        ids<<r.output<<' '<<p.last<<'\n';
        cnf<<"p cnf "<<dag.n<<' '<<r.output<<'\n';
        for (int i:keep) {
            ids<<i<<'\n';
            for (int x:p.rows[i]) cnf<<x<<' ';
            cnf<<"0\n";
        }
        for (int i=1;i<=dag.n;++i) if (parent[i]!=i) map<<i<<' '<<rep(i)<<'\n';
        cnf.close();ids.close();map.close();
    }
};
}

int main(int argc,char **argv) {
    if (argc!=4) return 1;
    Dimacs src(argv[1]);
    fs::path dir(argv[2]);
    std::string mode(argv[3]);
    if (mode!="full" && mode!="rup") return 1;
    if (src.vars>1250000 || src.clauses>3000000) {
        std::cout<<"{\"skip\":\"size\"}\n";return 0;
    }
    FormulaView input(src);
    if (int(input.db.offsets.size())!=src.clauses+1) {
        std::cout<<"{\"skip\":\"tautology\"}\n";return 0;
    }
    Circuit dag(input);
    Proof p(input,dir);
    Sweep s(dag,p,dir,mode=="full");
    s.run();
    auto &r=s.r;
    if (r.merged) s.project(dir);
    std::cout<<"{\"merged\":"<<r.merged<<",\"structural\":"<<r.structural
        <<",\"semantic\":"<<r.semantic<<",\"local\":"<<r.local
        <<",\"rounds\":"<<r.rounds<<",\"later\":"<<r.rebuilt
        <<",\"attempts\":"<<r.attempts<<",\"failed\":"<<r.failed
        <<",\"examples\":"<<r.examples<<",\"confirmed\":"<<r.confirmed
        <<",\"filtered\":"<<r.filtered<<",\"splits\":"<<r.split
        <<",\"stop\":"<<r.stopped<<",\"limit\":"<<r.limited
        <<",\"steps\":"<<p.last-p.m<<",\"output\":"<<r.output<<"}\n";
}
