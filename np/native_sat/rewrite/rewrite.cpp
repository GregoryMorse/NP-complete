// Standalone equisatisfiable rewriting. Only the checked wrapper publishes answers.
#include "../input.hpp"
#include <array>
#include <chrono>
#include <fstream>
#include <map>
#include <numeric>
#include <tuple>
#include <unordered_map>

namespace {
using namespace atlas;
namespace fs = std::filesystem;
using U = uint64_t;

U mix(U x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
struct Hash {
    size_t operator()(const Row &r) const {
        U h = r.size();
        for (int l : r) h = mix(h + uint32_t(l));
        return h;
    }
};
// Original IDs remain stable as Trace grows. Store the sorted literals
// contiguously, so a lookup does not chase a separately allocated key.
// Never use a fingerprint match alone to authorize a clause image.
struct Index {
    std::vector<U> hash;
    Row ids, offset{0}, data;
    size_t mask;

    Index(int m,int literals) {
        size_t n=8;
        while (n*3<size_t(m)*4) n*=2;
        ids.resize(n);
        hash.resize(n);
        mask=n-1;
        data.reserve(literals);
        offset.reserve(m+1);
    }
    size_t locate(const Row &r,U h) const {
        size_t pos=h&mask;
        for (;ids[pos];pos=(pos+1)&mask) {
            if (hash[pos]!=h) continue;
            int id=ids[pos], start=offset[id-1];
            if (offset[id]-start==int(r.size()) &&
                std::equal(r.begin(),r.end(),data.begin()+start)) break;
        }
        return pos;
    }
    bool insert(const Row &r,int id) {
        U h=Hash{}(r);
        size_t pos=locate(r,h);
        data.insert(data.end(),r.begin(),r.end());
        offset.push_back(int(data.size()));
        if (ids[pos]) return false;
        hash[pos]=h;
        ids[pos]=id;
        return true;
    }
    int lookup(const Row &r) const { return ids[locate(r,Hash{}(r))]; }
    bool count(const Row &r) const { return lookup(r)!=0; }
    void clear() {
        std::vector<U>().swap(hash);
        Row().swap(ids);
        Row().swap(data);
        Row().swap(offset);
    }
};

std::ofstream output(const fs::path &path) {
    std::ofstream out;
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out.open(path, std::ios::binary);
    return out;
}
void write_row(std::ostream &out, const Row &r) {
    for (int l : r) out << l << ' ';
    out << '0';
}

struct TooLarge {};
struct Trace {
    Rows db{{}};                       // clause IDs are one based
    std::vector<bool> live;
    int literals=0;
    int n, m, vars, moves = 0, touched = 0, ties = 0;
    Row decode;                        // old variable -> backend representative
    bool lrat;
    std::ofstream proof;

    Trace(Dimacs &src, bool lr,int limit) : n(src.vars), m(src.clauses), vars(n), lrat(lr) {
        // Avoid doubling a multi-million row vector on the first new gate.
        db.reserve(m+1+(m>1200000 ? 450000 : 0));
        live.resize(m+1, true);
        Row c;
        src.read([&](int l) {
            if (l) {
                if (++literals>limit) throw TooLarge{};
                c.push_back(l);
            }
            else { db.emplace_back(std::move(c)); c.clear(); }
        });
    }

    int last() const { return int(db.size())-1; }
    int add(Row clause, const Row &hints = {}) {
        db.emplace_back(std::move(clause));
        live.push_back(true);
        if (lrat) proof << last() << ' ';
        write_row(proof, db.back());
        if (lrat) { proof << ' '; write_row(proof, hints); }
        proof << '\n';
        return last();
    }

    void erase(const Row &ids) {
        if (lrat) { proof << last() << " d "; write_row(proof, ids); proof << '\n'; }
        for (int id : ids) {
            if (!live[id]) throw std::logic_error("duplicate deletion");
            live[id] = false;
            if (!lrat) { proof << "d "; write_row(proof, db[id]); proof << '\n'; }
        }
    }

    void finish(const fs::path &dir) {
        proof.close();
        if (!moves) return;
        int count = int(std::count(live.begin()+1,live.end(),true));
        auto cnf = output(dir/"rewrite.cnf"), map = output(dir/"ids");
        cnf << "p cnf " << vars << ' ' << count << '\n';
        map << count << ' ' << last() << '\n';
        for (int i=1; i<=last(); ++i) if (live[i]) {
            write_row(cnf,db[i]); cnf << '\n';
            if (lrat) map << i << '\n';
        }
        cnf.close(); map.close();
        auto info = output(dir/"stats");
        info << n << ' ' << m << ' ' << vars << ' ' << count << ' ' << moves << ' '
             << touched << ' ' << last()-m << ' ' << ties << '\n';
        write_row(info,decode); info << '\n';
        info.close();
    }
};

#include "lex.hpp"

// Check the entire action, including signs and setwise-fixed touched clauses.
// Hashes only propose permutations. Index lookups compare the full sorted row.
bool involution(Trace &t, const Index &index, const Row &perm, int a) {
    Row ids, images, moved;
    for (int v=1; v<=t.n; ++v) if (perm[v]!=v) {
        int b=perm[v];
        if (std::abs(b)==v || perm[std::abs(b)]!=(b>0 ? v : -v)) return false;
        moved.push_back(v);
    }
    if (moved.size()>4096 || perm[a]==a) return false;
    for (int i=1; i<=t.m; ++i) {
        const auto &r=t.db[i];
        if (std::none_of(r.begin(),r.end(),[&](int l){return perm[std::abs(l)]!=std::abs(l);})) continue;
        if (r.size()<2 || ids.size()>=50000) return false;
        Row s;
        for (int l:r) s.push_back(l>0 ? perm[l] : -perm[-l]);
        std::sort(s.begin(),s.end());
        int image=index.lookup(s);
        if (!image) return false;
        ids.push_back(i); images.push_back(image);
    }
    if (ids.empty()) return false;
    t.moves=1; t.touched=int(ids.size());
    const int b=perm[a], q=++t.vars;
    Row drop=ids, y(t.n+1), gate(t.n+1);
    // q <-> a & !b. The leading literal is always the RAT pivot.
    int first=t.add({-q,a});
    t.add({-q,-b});
    t.add({q,-a,b},{-first,-first-1});
    for (int v:moved) {
        int w=y[v]=++t.vars;
        t.decode.push_back(v); t.decode.push_back(w);
        int i=gate[v]=t.add({-w,q,v});
        t.add({-w,-q,perm[v]});
        t.add({w,q,-v},{-i,-i-1});
        t.add({w,-q,-perm[v]},{-i,-i-1});
    }
    for (int id=first; id<=t.last(); ++id) drop.push_back(id);

    // Refuting D under !q and then under q gives D by two RUP additions.
    auto derive = [&](Row d, Row normal, Row swapped) {
        d.push_back(q);
        int split=t.add(d,normal);
        drop.push_back(split);
        d.pop_back();
        swapped.insert(swapped.begin(), split);
        t.add(std::move(d),swapped);
    };
    for (size_t j=0; j<ids.size(); ++j) {
        Row d=t.db[ids[j]], normal, swapped;
        for (int &l:d) if (int v=std::abs(l); y[v]) {
            int id=gate[v]+(l>0 ? 2 : 0);
            normal.push_back(id); swapped.push_back(id+1);
            l=l>0 ? y[v] : -y[v];
        }
        normal.push_back(ids[j]); swapped.push_back(images[j]);
        derive(std::move(d),std::move(normal),std::move(swapped));
    }
    int v=std::abs(b);
    derive({-y[a],b>0 ? y[v] : -y[v]}, {gate[a],gate[v]+(b>0 ? 2 : 0),first+2},
           {gate[a]+1,first+1});
    t.erase(drop);
    return true;
}

// Root two copies of the signed incidence graph at a and b. Pair opposite
// colour differences, leaving their intersection fixed. Ambiguity is harmless.
Row refine(const Trace &t, const Row &seed, int root) {
    std::vector<U> h(seed.begin(),seed.end()), next(t.n+1);
    h[root]=mix(h[root]+1);
    for (int round=0; round<5; ++round) {
        for (int v=1;v<=t.n;++v) next[v]=mix(h[v]);
        for (int i=1;i<=t.m;++i) {
            U s=t.db[i].size();
            for (int l:t.db[i]) s+=mix(h[std::abs(l)]+(l<0));
            for (int l:t.db[i]) next[std::abs(l)]+=mix(s+(l<0));
        }
        h.swap(next);
    }
    Row colors(t.n+1);
    for (int v=1;v<=t.n;++v) colors[v]=int(h[v]&INT_MAX);
    return colors;
}

// An exclusion that pairs each choice in one row with a unique choice
// in another suggests a row swap. The relative signs are determined by
// the two row literals. Additional side constraints can invalidate it.
bool row_swap(Trace &t, const Index &index) {
    std::map<int,Row> blocks;
    for (int i=1;i<=t.m;++i) {
        const auto &r=t.db[i];
        if (r.size()>=3 && r.size()<=128 && blocks[int(r.size())].size()<48)
            blocks[int(r.size())].push_back(i);
    }
    Row perm(t.n+1);
    int fuel=1000000, trials=0;
    for (const auto &[width,ids]:blocks) {
        for (size_t i=0;i<ids.size();++i) for (size_t j=0;j<i;++j) {
            if ((fuel-=width*width)<0 || trials>=12) return false;
            const auto &left=t.db[ids[i]], &right=t.db[ids[j]];
            std::iota(perm.begin(),perm.end(),0);
            bool ok=true;
            for (int x:left) {
                int match=0;
                for (int y:right) {
                    if (std::abs(x)==std::abs(y)) { ok=false; break; }
                    if (!index.count({std::min(-x,-y),std::max(-x,-y)})) continue;
                    if (match) { ok=false; break; }
                    match=y;
                }
                int a=std::abs(x), b=std::abs(match);
                if (!ok || !b || perm[b]!=b) { ok=false; break; }
                perm[a]=x>0 ? match : -match;
                perm[b]=match>0 ? x : -x;
            }
            if (!ok) continue;
            ++trials;
            if (involution(t,index,perm,std::abs(left.front()))) return true;
        }
    }
    return false;
}

void symmetry(Trace &t, const Index &index) {
    if (row_swap(t,index)) return;
    Row degree(t.n+1), perm(t.n+1);
    for (int i=1;i<=t.m;++i) for (int l:t.db[i]) ++degree[std::abs(l)];
    int probes=0;
    for (int i=1;i<=t.m;++i) {
        auto &r=t.db[i];
        if (r.size()<2 || r.size()>128) continue;
        int a=std::abs(r.front());
        for (size_t j=1;j<r.size();++j) {
            int b=std::abs(r[j]);
            if (degree[a]!=degree[b]) continue;
            if (++probes>12) return;
            std::iota(perm.begin(),perm.end(),0);
            std::swap(perm[a],perm[b]);
            if (involution(t,index,perm,a)) return;
            auto l=refine(t,degree,a), u=refine(t,degree,b);
            std::map<std::pair<int,int>,Row> parts;
            for (int v=1;v<=t.n;++v) if (l[v]!=u[v]) parts[{l[v],u[v]}].push_back(v);
            bool ok=true;
            std::iota(perm.begin(),perm.end(),0);
            for (const auto &[key,vs]:parts) {
                auto p=parts.find({key.second,key.first});
                if (p==parts.end() || p->second.size()!=vs.size()) { ok=false; break; }
                for (size_t k=0;k<vs.size();++k) perm[vs[k]]=p->second[k];
            }
            if (ok && perm[a]==b && involution(t,index,perm,a)) return;
        }
    }
}

// One pass of clause-disjoint rectangles over the original formula. Looking
// for shared tails stops at width 8. Structural scores use the whole input.
struct Rectangles {
    Trace &t;
    struct Tail { Row rest; std::vector<std::pair<int,int>> cells; };
    std::vector<Tail> tails;
    std::map<int,Row> occ;
    Rows incident;
    int64_t fuel=8000000, walks=4000000;
    bool structural;

    Rectangles(Trace &trace,bool tie):t(trace),incident(t.n+1),structural(tie) {
        std::unordered_map<Row,int,Hash> table;
        for (int id=1; id<=t.m; ++id) {
            const auto &c=t.db[id];
            if (structural) for (int l:c) incident[std::abs(l)].push_back(id);
            if (c.size()<2 || c.size()>8) continue;
            for (size_t j=0; j<c.size(); ++j) {
                Row rest=c;
                rest.erase(rest.begin()+j);
                int k=table.emplace(rest,int(tails.size())).first->second;
                if (k==int(tails.size())) tails.push_back({std::move(rest),{}});
                tails[k].cells.emplace_back(c[j],id);
                occ[c[j]].push_back(k);
            }
        }
    }

    // Multiply by the weighted, loop-free variable incidence matrix three
    // times, counting each pair once per shared clause. No dense matrix.
    int choose(int seed,const Row &choices) {
        if (!structural || choices.size()==1 || walks<=0) return choices.front();
        std::unordered_map<int,U> layer{{std::abs(seed),1}};
        for (int d=0;d<3;++d) {
            std::unordered_map<int,U> next;
            for (auto [x,w]:layer) for (int id:incident[x]) {
                walks-=int64_t(t.db[id].size());
                if (walks<0) return choices.front();
                for (int l:t.db[id]) if (int v=std::abs(l); v!=x) next[v]+=w;
            }
            layer.swap(next);
        }
        ++t.ties;
        int best=choices.front();
        for (int x:choices) if (layer[std::abs(x)]>layer[std::abs(best)]) best=x;
        return best;
    }

    int cell(int k,int l) {
        for (auto [v,id]:tails[k].cells) if (v==l && t.live[id]) return id;
        return 0;
    }

    void factor(const Row &left,const Row &right) {
        int z=++t.vars;
        Row drop;
        int first=t.last()+1;
        for (int k:right) {
            Row c{z};
            c.insert(c.end(),tails[k].rest.begin(),tails[k].rest.end());
            t.add(std::move(c));
        }
        for (int l:left) {
            Row hints;
            int id=first;
            for (int k:right) {
                int old=cell(k,l);
                if (!old) throw std::logic_error("incomplete rectangle");
                hints.push_back(-id++); hints.push_back(old);
                drop.push_back(old);
            }
            t.add({-z,l},hints);
        }
        t.erase(drop);
        t.touched+=int(drop.size());
        ++t.moves;
    }

    void run() {
        Row order;
        for (const auto &[l,ks]:occ) if (ks.size()>=2) order.push_back(l);
        std::stable_sort(order.begin(),order.end(),[&](int a,int b){return occ.at(a).size()>occ.at(b).size();});
        for (int seed:order) {
            if (t.moves>=4096 || fuel<=0) break;
            Row left{seed}, right;
            for (int k:occ.at(seed)) {
                if (tails[k].cells.size()<2 || tails[k].cells.size()>512) continue;
                if (cell(k,seed)) right.push_back(k);
                if (right.size()>=256) break;
            }
            int gain=0;
            while (right.size()>=2 && left.size()<64) {
                std::map<int,int> counts;
                for (int k:right) {
                    fuel-=int64_t(tails[k].cells.size());
                    if (fuel<0) break;
                    for (auto [l,id]:tails[k].cells) if (t.live[id] &&
                        std::find(left.begin(),left.end(),l)==left.end()) ++counts[l];
                }
                if (fuel<0) break;
                int best=0;
                Row choices;
                for (auto [l,c]:counts) {
                    if (c>best) { best=c; choices.clear(); }
                    if (c==best) choices.push_back(l);
                }
                int score=int(left.size())*(best-1)-1;
                // Permit a 2-by-2 intermediate only if a third row can help.
                if (best<2 || (score<=gain && !(left.size()==1 && best==2))) break;
                gain=score;
                int l=choose(seed,choices);
                left.push_back(l);
                right.erase(std::remove_if(right.begin(),right.end(),[&](int k){return !cell(k,l);}),right.end());
            }
            if (gain>0) factor(left,right);
        }
    }
};

// The retained IDs are strictly increasing. This also preserves the required
// order of negative RAT hints. Literal fields never undergo ID translation.
void join(const fs::path &dir) {
    std::ifstream ids(dir/"ids"), suffix(dir/"backend"/"proof",std::ios::binary);
    std::ofstream out(dir/"prefix",std::ios::binary|std::ios::app);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    int m,last;
    // At most eight million input rows plus the adaptive addition cap.
    if (!(ids>>m>>last) || m<=0 || m>8450000 || last<m) throw std::runtime_error("invalid map");
    Row retained(m+1);
    for (int i=1;i<=m;++i) if (!(ids>>retained[i]) || retained[i]<=retained[i-1] || retained[i]>last)
        throw std::runtime_error("invalid retained IDs");
    auto rebase=[&](int64_t id)->int64_t {
        if (id<=0 || id>INT64_MAX-last) throw std::runtime_error("invalid ID");
        return id<=m ? retained[id] : last+(id-m);
    };
    int64_t id,h;
    int lit;
    while (suffix>>id) {
        suffix >> std::ws;
        if (suffix.peek()=='d') {
            suffix.get();
            out << (id<=m ? last : rebase(id)) << " d ";
        } else {
            if (id<=m) throw std::runtime_error("nonfresh proof ID");
            out << rebase(id) << ' ';
            while (suffix>>lit && lit) out << lit << ' ';
            out << "0 ";
        }
        while (suffix>>h && h) {
            if (h==INT64_MIN) throw std::runtime_error("invalid hint");
            out << (h<0 ? -rebase(-h) : rebase(h)) << ' ';
        }
        if (!suffix) throw std::runtime_error("truncated proof");
        out << "0\n";
    }
    if (!suffix.eof()) throw std::runtime_error("malformed proof");
    out.close();
}

void rewrite(Dimacs &src, const fs::path &dir, const std::string &op, bool lr, int passes, int width) {
    bool pair=op=="pairs" || op=="pairs-relabel";
    bool extended=(pair || op=="adaptive") && src.vars<=500000;
    if ((src.large && !extended) || src.clauses>(extended?8000000:2000000) || src.vars>2000000) return;
    bool sorted=pair || op=="adaptive" || op=="lex" || op=="chain" || op=="relabel";
    if (!sorted && op!="sym" && op!="sbva" && op!="bva") throw std::invalid_argument("unknown mode");
    Trace t(src,lr,extended?30000000:1200000);
    auto start=std::chrono::steady_clock::now();
    Index index(t.m,t.literals);
    Row c;
    for (int i=1;i<=t.m;++i) {
        c=t.db[i];
        if (c.empty()) return;
        std::sort(c.begin(),c.end());
        for (int l:c) if (l>0 && std::binary_search(c.begin(),c.end(),-l)) return;
        if (std::adjacent_find(c.begin(),c.end())!=c.end() ||
            (!index.insert(c,i) && op!="adaptive" && !pair)) return;
    }
    if (extended) {
        auto log=output(dir/"index");
        auto elapsed=std::chrono::steady_clock::now()-start;
        log << t.literals << ' ' << index.ids.size() << ' '
            << std::chrono::duration_cast<std::chrono::microseconds>(elapsed).count() << '\n';
    }
    t.proof=output(dir/"prefix");
    if (sorted) lex::rewrite(t,index,op,dir,passes,width);
    else if (op=="sym") symmetry(t,index);
    else {
        index.clear();
        Rectangles(t,op=="sbva").run();
    }
    t.finish(dir);
}
} // namespace

int main(int argc,char **argv) {
    try {
        bool automatic=argc>=2 && (std::string(argv[1])=="adaptive" ||
                      std::string(argv[1])=="pairs" || std::string(argv[1])=="pairs-relabel");
        if (argc==3 && std::string(argv[1])=="join") join(argv[2]);
        else if ((argc==5 || (argc==7 && automatic)) && (std::string(argv[2])=="lrat" || std::string(argv[2])=="drat")) {
            if (!fs::create_directory(argv[4])) throw std::runtime_error("output already exists");
            atlas::Dimacs src(argv[3]);
            int p=argc==7 ? std::stoi(argv[5]) : 0, w=argc==7 ? std::stoi(argv[6]) : 0;
            if (p<0 || w<0) throw std::invalid_argument("negative budget");
            if (automatic && std::string(argv[2])!="lrat")
                throw std::invalid_argument("adaptive sorting requires LRAT");
            rewrite(src,argv[4],argv[1],std::string(argv[2])=="lrat",p,w);
        } else throw std::invalid_argument("expected mode format input new-directory or join directory");
        return 0;
    } catch (const TooLarge &) {
        return 0;
    } catch (const std::exception &e) {
        std::fprintf(stderr,"rewrite: %s\n",e.what());
        return 1;
    }
}
