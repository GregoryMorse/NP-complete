#pragma once
// Shared signed support search. A miss or partial prefix means UNKNOWN.
// No learnt clause is trusted by the harness without checking its RUP hints.
#include "input.hpp"
#include <algorithm>
#include <charconv>
#include <chrono>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <iterator>
#include <unordered_map>
#include <utility>

namespace support {
using Word = uint64_t;
using List = std::vector<int>;
using Clock = std::chrono::steady_clock;
constexpr int WIDTH = 256, MAX_ROWS = 65536, MAX_SLOTS = 150000;
constexpr int MAX_STEPS = 300000, MAX_HINTS = 30000000;
inline Word bit(int i) { return Word(1) << (i & 63); }
inline int pop(Word w) { return __builtin_popcountll(w); }
inline Word key(int a, int b) {
    if (a > b) std::swap(a,b);
    return Word(a) << 32 | unsigned(b);
}
inline void check(bool ok) {
    if (!ok) throw std::logic_error("inconsistent support plan");
}
inline double seconds(Clock::time_point t) {
    return std::chrono::duration<double>(Clock::now()-t).count();
}
struct Stop {};
struct Stats {
    int vars=0, clauses=0, eligible=0, binaries=0, edges=0, active=0, groups=0;
    int rows=0, rounds=0, calls=0, rounds_changed=0, requests=0;
    int units=0, pairs=0, steps=0, width=0, scans=0;
    bool sweep_limit=false, truncated=false, dense=false, exhausted=false, closed=false;
    double extract=0, plan=0, proof=0;
    bool screened=false, passed=false, priority=false;
    double screen=0;
    int sample=0, sample_binary=0;
    std::string residual="null";
    void print() const {
        std::cout << std::boolalpha << "{";
#define FIELD(x) std::cout << "\"" #x "\":" << x << ","
        FIELD(screened); FIELD(passed); FIELD(screen); FIELD(sample); FIELD(sample_binary);
        FIELD(priority); FIELD(residual);
        FIELD(vars); FIELD(clauses); FIELD(eligible); FIELD(binaries); FIELD(edges);
        FIELD(active); FIELD(groups); FIELD(rows); FIELD(rounds); FIELD(calls);
        FIELD(rounds_changed); FIELD(requests); FIELD(units); FIELD(pairs);
        FIELD(steps); FIELD(width); FIELD(scans); FIELD(truncated); FIELD(dense);
        FIELD(sweep_limit); FIELD(exhausted); FIELD(closed); FIELD(extract); FIELD(plan);
#undef FIELD
        std::cout << "\"proof\":" << proof << "}\n";
    }
};

struct Row {
    int id, start=0;
    List choices;
};
struct Graph {
    const char *path;
    Stats &st;
    int words=0, stride=0;
    std::vector<Row> rows;
    List lit, index, group, opposite;
    std::vector<List> incidence, twins, sparse;
    std::vector<Word> dense;

    // Input slots are signed. Only allocate membership for selected rows.
    int lookup(int l) const { return index[2*std::abs(l)+(l<0)]; }
    bool edge(int a, int b) const {
        if (stride) return dense[size_t(a)*stride+b/64] & bit(b);
        return std::binary_search(sparse[a].begin(),sparse[a].end(),b);
    }
    template<class F> void binaries(F f) {
        ++st.scans;
        atlas::Dimacs in(path);
        check(in.vars==st.vars && in.clauses==st.clauses);
        int a=0, b=0, id=0, size=0;
        in.read([&](int l) {
            if (l) {
                if (!size) a=-l;
                else if (size==1) b=-l;
                if (size<3) ++size;
                return;
            }
            ++id;
            if (size==2 && std::abs(a)!=std::abs(b)) {
                int i=lookup(a), j=lookup(b);
                if (i>=0 && j>=0) f(i,j,id);
            }
            size=0;
        });
    }

    void prioritize(atlas::Dimacs &in,List &buf,int &slots) {
        // Only pay for the extra passes on the explicit priority path.
        // Tier 0 has a binary neighbor for every choice, tier 1 for some.
        std::vector<bool> supported(index.size());
        int id=0;
        in.read([&](int l){
            if (l) { if (buf.size()<3) buf.push_back(l); return; }
            if (buf.size()==2) {
                ++st.binaries;
                if (std::abs(buf[0])!=std::abs(buf[1]))
                    for (int v:buf) supported[2*std::abs(v)+(v>0)]=true;
            }
            buf.clear();
        });
        for (int tier=0;tier<3;++tier) {
            if (rows.size()>=MAX_ROWS || lit.size()>=MAX_SLOTS || slots>=1000000) {
                st.truncated=true;
                break;
            }
            ++st.scans;
            atlas::Dimacs src(path);
            id=0;
            src.read([&](int l){
                if (l) { if (buf.size()<=WIDTH) buf.push_back(l); return; }
                ++id;
                if (buf.size()>=3 && buf.size()<=WIDTH) {
                    int n=0;
                    for (int v:buf) n+=supported[2*std::abs(v)+(v<0)];
                    if (tier==(n==int(buf.size())?0:n?1:2)) keep(id,buf,slots);
                }
                buf.clear();
            });
            if (tier<2 && st.truncated) break;
        }
    }

    // Reindex live signed choices, discard dead edges and hash twins anew.
    // Original DIMACS clause IDs and signs survive compaction.
    Graph(const Graph &old,const List &unit,Stats &s): path(old.path),st(s) {
        st.vars=old.st.vars;
        st.clauses=old.st.clauses;
        index.assign(old.index.size(),-1);
        int slots=0;
        for (const Row &r:old.rows) {
            List v;
            for (int x:r.choices)
                for (int a:old.twins[x]) if (!unit[a]) v.push_back(old.lit[a]);
            check(!v.empty());
            keep(r.id,v,slots);
        }
        check(!st.truncated);
        st.rows=int(rows.size());
        st.active=int(lit.size());
        st.dense=st.active<=12288;
        if (st.dense) {
            stride=(st.active+63)/64;
            dense.resize(st.active*stride);
        } else sparse.resize(st.active);
        for (int i=0;i<st.active;++i) {
            int a=old.lookup(lit[i]);
            auto add=[&](int b){
                if (unit[b]) return;
                int j=lookup(old.lit[b]);
                if (stride) dense[i*stride+j/64]|=bit(j);
                else sparse[i].push_back(j);
                if (i<j) ++st.edges;
            };
            if (old.stride) {
                for (int j=0;j<old.stride;++j)
                    for (Word w=old.dense[a*old.stride+j];w;w&=w-1)
                        add(j*64+__builtin_ctzll(w));
            } else {
                for (int b:old.sparse[a]) add(b);
                if (!stride) std::sort(sparse[i].begin(),sparse[i].end());
            }
        }
        compress();
    }

    Graph(const char *file, Stats &s, bool priority=false): path(file), st(s) {
        atlas::Dimacs in(path);
        st.vars=in.vars;
        st.clauses=in.clauses;
        if (st.vars>8000000 || st.clauses>INT_MAX-MAX_STEPS) {
            st.truncated=true;
            return;
        }
        ++st.scans;
        index.assign(2*st.vars+2,-1);
        List buf;
        int id=0, slots=0;
        if (priority) prioritize(in,buf,slots);
        else in.read([&](int l) {
            if (l) {
                if (buf.size()<=WIDTH) buf.push_back(l);
                return;
            }
            ++id;
            if (buf.size()==2) ++st.binaries;
            if (buf.size()>=3 && buf.size()<=WIDTH) keep(id,buf,slots);
            buf.clear();
        });
        st.rows=int(rows.size());
        st.active=int(lit.size());
        if (!st.active) return;
        if (st.active<=12288) {
            st.dense=true;
            stride=(st.active+63)/64;
            dense.resize(st.active*stride);
        } else sparse.resize(st.active);
        if (st.binaries) binaries([&](int a, int b, int) {
            if (stride) {
                if (edge(a,b)) return;
                dense[a*stride+b/64] |= bit(b);
                dense[b*stride+a/64] |= bit(a);
            } else {
                if (st.edges>=16000000) { st.truncated=true; return; }
                sparse[a].push_back(b);
                sparse[b].push_back(a);
            }
            ++st.edges;
        });
        if (!stride) {
            st.edges=0;
            for (auto &v:sparse) {
                std::sort(v.begin(),v.end());
                v.erase(std::unique(v.begin(),v.end()),v.end());
                st.edges+=int(v.size());
            }
            st.edges/=2;
        }
        compress();
    }

    void keep(int id, List &buf, int &slots) {
        std::sort(buf.begin(),buf.end(),[](int a,int b){return std::abs(a)<std::abs(b);});
        for (size_t i=1;i<buf.size();++i)
            if (std::abs(buf[i-1])==std::abs(buf[i])) return;
        ++st.eligible;
        if (rows.size()>=MAX_ROWS || slots+buf.size()>1000000 ||
            lit.size()+buf.size()>MAX_SLOTS) { st.truncated=true; return; }
        slots+=int(buf.size());
        for (int &l:buf) {
            int &v=index[2*std::abs(l)+(l<0)];
            if (v<0) {
                v=int(lit.size());
                lit.push_back(l);
                incidence.emplace_back();
            }
            incidence[v].push_back(int(rows.size()));
            l=v;
        }
        rows.push_back({id,0,buf});
    }

    void compress() {
        group.resize(st.active);
        opposite.resize(st.active);
        std::unordered_multimap<Word,int> buckets;
        for (int a=0; a<st.active; ++a) {
            opposite[a]=lookup(-lit[a]);
            // Opposite signs of an active variable stay singleton. Equality
            // of signatures is always checked, including after a hash hit.
            Word h=0;
            auto mix=[&](Word v) { h=(h^v)*1099511628211ULL; };
            for (int r:incidence[a]) mix(r+1);
            if (stride) for (int i=0;i<stride;++i) mix(dense[a*stride+i]);
            else for (int b:sparse[a]) mix(b);
            int g=-1;
            if (opposite[a]<0) {
                auto bounds=buckets.equal_range(h);
                for (auto it=bounds.first;it!=bounds.second;++it) {
                    int b=it->second;
                    if (incidence[a]!=incidence[b]) continue;
                    if (stride ? std::equal(&dense[a*stride],&dense[a*stride]+stride,
                                            &dense[b*stride]) : sparse[a]==sparse[b]) {
                        g=group[b];
                        break;
                    }
                }
            }
            if (g<0) {
                if (opposite[a]<0) buckets.emplace(h,a);
                g=int(twins.size());
                twins.emplace_back();
            }
            group[a]=g;
            twins[g].push_back(a);
        }
        st.groups=int(twins.size());
        // Break MRV ties by putting rows disjoint from the initial row first.
        List order(st.rows), rank(st.rows), neighbor(st.rows);
        std::iota(order.begin(),order.end(),0);
        for (int a:rows.front().choices)
            for (int r:incidence[a]) if (r) neighbor[r]=1;
        std::stable_sort(order.begin(),order.end(),[&](int a,int b){return neighbor[a]<neighbor[b];});
        std::vector<Row> sorted;
        for (int r:order) {
            rank[r]=int(sorted.size());
            sorted.push_back(std::move(rows[r]));
        }
        rows.swap(sorted);
        for (auto &v:incidence) {
            for (int &r:v) r=rank[r];
            std::sort(v.begin(),v.end());
        }
        for (Row &r:rows) {
            for (int &a:r.choices) a=group[a];
            auto before=[&](int g,int h) {
                auto &x=incidence[twins[g][0]], &y=incidence[twins[h][0]];
                return x!=y ? x<y : g<h;
            };
            std::sort(r.choices.begin(),r.choices.end(),before);
            r.choices.erase(std::unique(r.choices.begin(),r.choices.end()),r.choices.end());
            r.start=words;
            words+=int((r.choices.size()+63)/64);
        }
    }
};

// A node records one row and a child for each remaining choice in it.
// Only whole twin classes can be disabled between rounds.
struct Node {
    int row=-1;
    std::vector<std::pair<int,Node>> children;
};
struct Lemma {
    List path;
    Node tree;
};
using Batch = std::vector<Lemma>;

struct Search {
    Graph &g;
    Stats &st;
    int64_t fuel=250000000;
    std::vector<Word> masks, initial;
    std::vector<List> locations, extra;
    std::vector<bool> dead;
    std::vector<Batch> batches;
    std::map<Word,Lemma> partial;
    List path;
    int steps=0, hints=0;
    void charge(int64_t n) {
        fuel-=n;
        if (fuel<0) throw Stop{};
    }
    explicit Search(Graph &graph, bool units_only=false):g(graph),st(g.st),initial(g.words),
        locations(st.groups),extra(st.groups),dead(st.groups) {
        for (auto &row:g.rows) {
            for (int j=0;j<int(row.choices.size());++j) {
                int pos=row.start*64+j;
                locations[row.choices[j]].push_back(pos);
                initial[pos/64]|=bit(pos);
            }
        }
        // Dense word masks for small instances, sparse occurrence lists otherwise.
        if (!units_only && int64_t(st.groups)*g.words<=6000000 && st.groups<=8192) {
            masks.resize(size_t(st.groups)*g.words);
            for (int x=0;x<st.groups;++x) {
                int a=g.twins[x][0];
                for (int y=0;y<st.groups;++y) {
                    int b=g.twins[y][0];
                    if (g.opposite[a]==b || g.edge(a,b)) {
                        charge(locations[y].size());
                        for (int p:locations[y]) masks[x*g.words+p/64]|=bit(p);
                    }
                }
            }
        }
    }

    void remove(std::vector<Word> &v,int x) {
        charge(locations[x].size());
        for (int p:locations[x]) v[p/64]&=~bit(p);
    }
    template<class F> void neighbors(int x,F apply) {
        int a=g.twins[x][0];
        if (g.opposite[a]>=0) apply(g.group[g.opposite[a]]);
        if (g.stride) {
            charge(g.stride);
            for (int j=0;j<g.stride;++j)
                for (Word w=g.dense[a*g.stride+j];w;w&=w-1) {
                    int b=j*64+__builtin_ctzll(w);
                    if (g.twins[g.group[b]][0]==b) apply(g.group[b]);
                }
        } else {
            charge(g.sparse[a].size());
            for (int b:g.sparse[a])
                if (g.twins[g.group[b]][0]==b) apply(g.group[b]);
        }
        charge(extra[x].size());
        for (int y:extra[x]) apply(y);
    }

    std::vector<Word> extend(const std::vector<Word> &live,int x) {
        charge(g.words);
        auto v=live;
        if (!masks.empty()) {
            for (int i=0;i<g.words;++i) v[i]&=~masks[x*g.words+i];
            for (int y:extra[x]) remove(v,y);
        } else neighbors(x,[&](int y){remove(v,y);});
        return v;
    }

    bool visit(Node &out,const std::vector<Word> &live,int depth) {
        if (++st.calls>500000) throw Stop{};
        charge(st.rows+g.words);
        std::vector<char> skip(st.rows);
        for (int x:path)
            for (int r:g.incidence[g.twins[x][0]]) skip[r]=1;
        std::vector<std::pair<int,int>> order;
        for (int i=0;i<st.rows;++i) if (!skip[i]) {
            auto &r=g.rows[i];
            int n=0;
            for (int j=0;j<int(r.choices.size());j+=64) n+=pop(live[r.start+j/64]);
            if (!n) { out.row=i; return true; }
            if (depth) order.emplace_back(n,i);
        }
        if (!depth) return false;
        std::sort(order.begin(),order.end());
        for (auto item:order) {
            int i=item.second;
            if (skip[i]) continue;
            auto &r=g.rows[i];
            bool complete=true;
            out.children.clear();
            for (int j=0;j<int(r.choices.size()) && complete;j+=64) {
                for (Word w=live[r.start+j/64];w;w&=w-1) {
                    int x=r.choices[j+__builtin_ctzll(w)];
                    path.push_back(x);
                    Node child;
                    complete=visit(child,extend(live,x),depth-1);
                    if (complete) {
                        if (path.size()==2 && partial.size()<256)
                            partial.try_emplace(key(path[0],x),Lemma{path,child});
                        out.children.emplace_back(x,std::move(child));
                    }
                    path.pop_back();
                    if (!complete) {
                        // Any such row requires the same failing branch.
                        charge(g.incidence[g.twins[x][0]].size());
                        for (int k:g.incidence[g.twins[x][0]]) skip[k]=1;
                        break;
                    }
                }
            }
            if (complete) { out.row=i; return true; }
        }
        return false;
    }

    // Bound even the fully expanded proof, before committing to a lemma.
    bool fits(const Node &t,int64_t mult) {
        int n=1;
        for (int x:g.rows[t.row].choices) n+=int(g.twins[x].size());
        if (steps+mult>MAX_STEPS || hints+mult*n>MAX_HINTS) return false;
        steps+=int(mult);
        hints+=int(mult*n);
        for (auto &child:t.children)
            if (!fits(child.second,mult*g.twins[child.first].size())) return false;
        return true;
    }
    bool accept(Lemma &l,Batch &batch) {
        int64_t mult=1;
        for (int x:l.path) mult*=g.twins[x].size();
        int old=steps, budget=hints;
        if (!fits(l.tree,mult)) {
            steps=old;
            hints=budget;
            st.exhausted=true;
            return false;
        }
        batch.push_back(std::move(l));
        return true;
    }

    // A unit must block the first live choice, even on very wide rows.
    // Test only its neighbors against the rest of the row. Newly found
    // units don't change the active positions until the next round.
    void singles(Batch &batch) {
        for (int i=0;i<st.rows;++i) {
            auto &r=g.rows[i];
            int pos=0;
            while (pos<int(r.choices.size()) && !(initial[r.start+pos/64]&bit(pos))) ++pos;
            if (pos==int(r.choices.size())) return;
            int y=r.choices[pos];
            auto test=[&](int x){
                if (dead[x]) return;
                int a=g.twins[x][0];
                for (int j=pos+1;j<int(r.choices.size());++j) {
                    charge(1);
                    if (!(initial[r.start+j/64]&bit(j))) continue;
                    int z=r.choices[j], c=g.twins[z][0];
                    if (g.opposite[a]==c || g.edge(a,c)) continue;
                    charge(extra[x].size());
                    if (std::find(extra[x].begin(),extra[x].end(),z)==extra[x].end()) return;
                }
                Lemma l{{x},Node{i,{}}};
                if (accept(l,batch)) dead[x]=true;
            };
            neighbors(y,test);
        }
    }

    // Index short rows in the reverse direction. Enumerate potential
    // blockers of one position, then of the first remaining position.
    // Every one- or two-choice cover can be enumerated this way.
    void sweep() {
        std::vector<Word> blocks(st.groups);
        List touched;
        for (int i=0;i<st.rows;++i) {
            auto &row=g.rows[i];
            if (row.choices.size()>64) continue;
            Word live=initial[row.start];
            if (!live) break;
            auto add=[&](int x,int pos) {
                if (dead[x]) return;
                if (!blocks[x]) touched.push_back(x);
                blocks[x]|=bit(pos);
            };
            for (Word w=live;w;w&=w-1) {
                int pos=__builtin_ctzll(w);
                neighbors(row.choices[pos],[&](int x){add(x,pos);});
            }
            charge(touched.size());
            if (partial.size()<2048) {
                for (int x:touched) {
                    if (dead[x] || !(blocks[x] & (live & -live))) continue;
                    Word left=live & ~blocks[x];
                    charge(touched.size());
                    for (int y:touched) {
                        if (dead[y] || (left & ~blocks[y])) continue;
                        int a=g.twins[x][0], b=g.twins[y][0];
                        if (g.opposite[a]==b || g.edge(a,b)) continue;
                        charge(extra[x].size());
                        if (std::find(extra[x].begin(),extra[x].end(),y)!=extra[x].end()) continue;
                        partial.try_emplace(key(x,y),Lemma{{x,y},Node{i,{}}});
                        if (partial.size()>=2048) break;
                    }
                    if (partial.size()>=2048) break;
                }
            }
            if (partial.size()>=2048) break;
            for (int x:touched) blocks[x]=0;
            touched.clear();
        }
    }

    void probe(const List &order, int first, int depth, Batch &batch) {
        for (size_t j=0;j<order.size();++j) {
            int x=order[j];
            if (dead[x]) continue;
            path={x};
            auto v=extend(initial,x);
            int maxdepth=j<g.rows[first].choices.size()?depth:std::min(depth,1);
            for (int d=0;d<=maxdepth;++d) {
                Node child;
                if (!visit(child,v,d)) continue;
                Lemma unit{{x},std::move(child)};
                if (accept(unit,batch)) dead[x]=true;
                break;
            }
            if (j+1==g.rows[first].choices.size() &&
                std::all_of(g.rows[first].choices.begin(),g.rows[first].choices.end(),
                            [&](int y){return dead[y];})) break;
        }
    }

    void plan(int depth,bool units_only=false) {
        // Search the first (smallest) row iteratively. On a miss, keep
        // successes and sweep other choices at low depth while fuel lasts.
        int first=int(std::min_element(g.rows.begin(),g.rows.end(),[](auto &a,auto &b){
            return a.choices.size()<b.choices.size();
        })-g.rows.begin());
        List order=g.rows[first].choices;
        std::vector<char> seen(st.groups);
        for (int x:order) seen[x]=1;
        for (int x=0;x<st.groups;++x) if (!seen[x]) order.push_back(x);
        int pair_rounds=0;
        for (int pass=0;pass<64;++pass) {
            ++st.rounds;
            partial.clear();
            Batch batch;
            try {
                singles(batch);
                // Reserve most of the work budget for deep support trees.
                if (batch.empty() && !st.sweep_limit && pair_rounds<8 && depth) {
                    ++pair_rounds;
                    auto reserve=std::max<int64_t>(0,fuel-20000000);
                    fuel-=reserve;
                    try { sweep(); }
                    catch (const Stop &) { st.sweep_limit=true; }
                    fuel=std::max<int64_t>(0,fuel)+reserve;
                }
                if (!units_only && batch.empty() && partial.empty()) probe(order,first,depth,batch);
            } catch (const Stop &) { st.exhausted=true; }
            // No tree in this batch used any of these facts.
            for (auto &l:batch)
                for (int p:locations[l.path[0]]) initial[p/64]&=~bit(p);
            for (int r=0;r<st.rows;++r) {
                auto &xs=g.rows[r].choices;
                if (std::all_of(xs.begin(),xs.end(),[&](int x){return dead[x];})) {
                    if (!batch.empty()) batches.push_back(std::move(batch));
                    Lemma root{{},Node{r,{}}};
                    Batch last;
                    if (accept(root,last)) {
                        batches.push_back(std::move(last));
                        st.closed=true;
                    }
                    return;
                }
            }
            for (auto &[k,l]:partial) {
                int x=l.path[0], y=l.path[1];
                if (!dead[x] && !dead[y] && accept(l,batch)) {
                    extra[x].push_back(y);
                    extra[y].push_back(x);
                }
            }
            if (batch.empty()) return;
            batches.push_back(std::move(batch));
            ++st.rounds_changed;
            if (st.exhausted) return;
        }
        st.exhausted=true;
    }
};

// Dry replay marks only the original signed pairs the proof will cite.
// A ranked bitset (dense) or dictionary (sparse) indexes precisely those IDs.
struct Sources {
    Graph &g;
    std::vector<Word> needed;
    List rank, ids;
    std::unordered_map<Word,int> sparse;
    bool ready=false;
    explicit Sources(Graph &graph):g(graph) {
        size_t n=g.lit.size();
        if (g.stride) needed.resize((n*(n-1)/2+63)/64);
    }
    int *locate(int a,int b,bool mark) {
        if (!g.stride) {
            if (mark) {
                if (sparse.size()>=2000000) throw Stop{};
                return &sparse[key(a,b)];
            }
            auto it=sparse.find(key(a,b));
            return it==sparse.end()?nullptr:&it->second;
        }
        if (a>b) std::swap(a,b);
        int p=int(size_t(b)*(b-1)/2)+a;
        int w=p/64;
        if (mark) { needed[w]|=bit(p); return nullptr; }
        if (!(needed[w]&bit(p))) return nullptr;
        return &ids[rank[w]+pop(needed[w]&(bit(p)-1))];
    }
    int reason(int a,int b) {
        int *id=locate(a,b,!ready);
        if (!ready) return 1;
        check(id && *id);
        return *id;
    }
    void recover() {
        int n=int(sparse.size());
        for (auto w:needed) { rank.push_back(n); n+=pop(w); }
        ids.resize(n);
        g.st.requests=n;
        if (n) g.binaries([&](int a,int b,int id){
            if (int *p=locate(a,b,false)) *p=id;
        });
        ready=true;
    }
};

struct Trace {
    Graph &g;
    Sources &src;
    FILE *file;
    int id;
    List trail;
    std::unordered_map<Word,int> lemmas;
    bool lrat=true;
    Trace(Graph &graph,Sources &sources,FILE *out):
        g(graph),src(sources),file(out),id(g.st.clauses) {}

    void line(const int *hints,int n) {
        List goal;
        for (int a:trail) goal.push_back(-g.lit[a]);
        write(goal,hints,n);
    }
    void write(const List &goal,const int *hints,int n) {
        char buf[4096], *p=buf;
        auto put=[&](int x){
            auto r=std::to_chars(p,buf+sizeof(buf)-1,x);
            check(r.ec==std::errc{});
            p=r.ptr;
            *p++=' ';
        };
        if (lrat) put(id);
        for (int a:goal) put(a);
        if (lrat) {
            put(0);
            for (int j=0;j<n;++j) put(hints[j]);
        }
        *p++='0'; *p++='\n';
        if (std::fwrite(buf,1,p-buf,file)!=size_t(p-buf))
            throw std::runtime_error("cannot write LRAT");
        auto &s=g.st;
        ++s.steps;
        s.width=std::max(s.width,int(goal.size()));
        s.units+=goal.size()==1;
        s.pairs+=goal.size()==2;
    }
    int emit(const Node &t) {
        int hints[WIDTH+1], n=0;
        size_t j=0;
        auto &row=g.rows[t.row];
        for (int x:row.choices) {
            bool sub=j<t.children.size() && t.children[j].first==x;
            for (int b:g.twins[x]) {
                // -a in the row is false under the hypothesis a already.
                if (g.opposite[b]>=0 &&
                    std::find(trail.begin(),trail.end(),g.opposite[b])!=trail.end()) {
                    check(!sub);
                    continue;
                }
                int why=0;
                if (sub) {
                    trail.push_back(b);
                    why=emit(t.children[j].second);
                    trail.pop_back();
                } else {
                    auto unit=lemmas.find(key(b,b));
                    if (unit!=lemmas.end()) why=unit->second;
                    for (int a:trail) {
                        if (why) break;
                        if (g.edge(a,b)) why=src.reason(a,b);
                        else {
                            auto pair=lemmas.find(key(a,b));
                            if (pair!=lemmas.end()) why=pair->second;
                        }
                    }
                }
                check(why>0 && why<=id);
                hints[n++]=why;
            }
            j+=sub;
        }
        check(j==t.children.size());
        hints[n++]=row.id;
        ++id;
        if (file) line(hints,n);
        return id;
    }
    void expand(const Lemma &l,std::vector<std::pair<Word,int>> &pending) {
        if (trail.size()<l.path.size()) {
            for (int a:g.twins[l.path[trail.size()]]) {
                trail.push_back(a);
                expand(l,pending);
                trail.pop_back();
            }
            return;
        }
        int k=emit(l.tree);
        if (!trail.empty()) pending.emplace_back(key(trail.front(),trail.back()),k);
    }
    void replay(const std::vector<Batch> &plans) {
        for (auto &batch:plans) {
            std::vector<std::pair<Word,int>> pending;
            for (auto &lemma:batch) expand(lemma,pending);
            lemmas.insert(pending.begin(),pending.end());
        }
    }
};

#include "support_lift.hpp"

// A routing heuristic, never a proof rule. Stop after a bounded sample.
inline bool screen(const char *file,Stats &st) {
    auto t=Clock::now();
    st.screened=true;
    atlas::Dimacs in(file);
    st.vars=in.vars;
    st.clauses=in.clauses;
    if (in.vars && in.vars<=MAX_SLOTS && in.clauses>=64LL*in.vars) {
        int n=0, tokens=0;
        try {
            in.read([&](int l){
                if (++tokens>65536) throw Stop{};
                if (l) ++n;
                else {
                    st.sample_binary+=n==2;
                    n=0;
                    if (++st.sample==2048) throw Stop{};
                }
            });
        } catch (const Stop &) {}
        st.passed=st.sample && st.sample_binary*4>=3*st.sample;
    }
    st.screen=seconds(t);
    return st.passed;
}

// The research CLI may emit partial RUP prefixes. The solver passes an
// already-open proof and a continuation, and never exports a partial prefix.
using Finish = std::function<bool(const std::vector<atlas::ParityTable> &,int,FILE *)>;
inline void solve(const char *file,const char *proof,std::string mode,Stats &st,
                  FILE *stream=nullptr,bool lrat=true,const Finish &finish={},
                  atlas::Stats *frontend=nullptr) {
    if (mode=="auto" || mode=="gate") {
        if (!screen(file,st) || mode=="gate") return;
    }
    auto t=Clock::now();
    st.priority=mode=="priority";
    Graph g(file,st,st.priority);
    st.extract=seconds(t);
    if (!st.rows || mode=="scan") return;
    if (mode=="auto" && (st.truncated || st.edges<64LL*st.rows)) return;
    if (!st.edges && std::all_of(g.opposite.begin(),g.opposite.end(),
                                [](int x){return x<0;})) return;
    bool disjoint=true;
    for (int a=0;a<st.active;++a)
        if (g.incidence[a].size()!=1 || g.opposite[a]>=0) disjoint=false;
    bool lift=mode=="lift" || (mode=="auto" && disjoint);
    bool unary=mode=="units" || st.priority || lift;
    int depth=unary?0:(mode=="auto"?3:mode[0]-'0');
    t=Clock::now();
    std::vector<Batch> plans;
    try {
        Search s(g,unary);
        s.plan(depth,unary);
        plans=std::move(s.batches);
    } catch (const Stop &) { st.exhausted=true; }
    st.plan=seconds(t);
    if (plans.empty() && !lift) return;
    t=Clock::now();
    Sources sources(g);
    try {
        Trace(g,sources,nullptr).replay(plans);
    } catch (const Stop &) {
        st.closed=false;
        st.exhausted=true;
        return;
    }
    std::unique_ptr<Lift> extra;
    std::vector<atlas::ParityTable> equations;
    if (lift && disjoint && !st.closed && !st.exhausted && !st.truncated) {
        extra=std::make_unique<Lift>(g,sources,plans);
        try {
            st.closed=extra->run(finish?&equations:nullptr,mode=="auto");
            if (!equations.empty())
                st.closed=finish(equations,extra->start+int(extra->steps.size()),nullptr);
        }
        catch (const Stop &) { st.exhausted=true; }
        extra->report();
    }
    if (finish && (!st.closed || !stream)) return;
    if (plans.empty() && (!extra || extra->steps.empty())) return;
    sources.recover();
    if (frontend && st.closed) frontend->proof_ready(stream);
    atlas::File out(proof?std::fopen(proof,"wbx"):nullptr,std::fclose);
    if (proof && !out) throw std::runtime_error("proof path must be new and writable");
    Trace trace(g,sources,proof?out.get():stream);
    trace.lrat=lrat;
    trace.replay(plans);
    if (extra) extra->emit(trace);
    if (!equations.empty() && !finish(equations,trace.id,stream))
        throw std::logic_error("projected core changed during replay");
    if (out && std::fclose(out.release())) throw std::runtime_error("cannot close LRAT");
    st.proof=seconds(t);
}
} // namespace support
