// Bounded transition systems. Return only complete models or proved conflicts.
#include "stream.hpp"
#include "transport_proof.hpp"
#include <array>
#include <map>
#include <memory>
#include <set>
#include <unordered_map>

namespace atlas {
namespace {
using Mask=uint64_t;
using Pair=std::pair<int,int>;
int bits(Mask x) {
    int r=0;
    for (;x;x&=x-1) ++r;
    return r;
}

// One-way implications propagate an active set. A reset word exists
// if the first image fits inside the preimage of a terminal singleton.
// On ties prefer a permutation to a map that collapses states.
struct Link {
    int guard=0;
    std::vector<Pair> edges;
    Mask image=0;
};
struct Letter {
    std::array<Link,2> arcs;
    Row states;
    int prev=-2, next=-1;
};

bool reset_word(const Formula &p, Model &model, Stats &st) {
    std::vector<Letter> step;
    Row control(p.vars+1,-1), producer(p.vars+1,-1), index(p.vars+1);
    for (const auto &c:p.rows) if (c.size()==2 && c[0]>0 && c[1]>0) {
        step.emplace_back();
        for (int i=0;i<2;++i) {
            if (control[c[i]]>=0) return false;
            control[c[i]]=int(step.size())-1;
            step.back().arcs[i].guard=c[i];
        }
    }
    int t=int(step.size());
    if (t<2 || t>4096) return false;
    for (const auto &c:p.rows) {
        if (c.size()==2 && (c[0]>0)==(c[1]>0)) continue;
        int a=0, x=0, y=0;
        for (int v:c) {
            if (v>0 && control[v]<0 && !y) y=v;
            else if (v<0 && control[-v]>=0 && !a) a=-v;
            else if (v<0 && control[-v]<0 && !x) x=-v;
            else return false;
        }
        if (!a || !y) return false;
        int i=control[a];
        auto &s=step[i];
        if (producer[y]==-1) {
            if (s.states.size()>=64) return false;
            producer[y]=i;
            index[y]=int(s.states.size());
            s.states.push_back(y);
        }
        if (producer[y]!=i) return false;
        auto &arc=s.arcs[s.arcs[0].guard!=a];
        arc.edges.emplace_back(x,y);
        arc.image|=Mask(1)<<index[y];
    }
    int initial=-1;
    for (int i=0;i<t;++i) {
        Letter &s=step[i];
        if (s.states.empty()) return false;
        for (auto &a:s.arcs) {
            if (!a.image) return false;
            Mask domain=0;
            for (auto &[x,y]:a.edges) {
                int prev=producer[x];
                if (x && prev<0) return false;
                if (s.prev==-2) s.prev=prev;
                if (s.prev!=prev) return false;
                if (x) {
                    x=index[x];
                    if (domain>>x&1) return false;
                    domain|=Mask(1)<<x;
                }
                y=index[y];
            }
            if (s.prev>=0 && bits(domain)!=int(step[s.prev].states.size())) return false;
        }
        int &next=s.prev<0 ? initial : step[s.prev].next;
        if (next!=-1) return false;
        next=i;
        if (bits(s.arcs[0].image)<bits(s.arcs[1].image))
            std::swap(s.arcs[0],s.arcs[1]);
    }
    Row order;
    for (int i=initial;i>=0;i=step[i].next) order.push_back(i);
    if (int(order.size())!=t) return false;
    const auto &last=step[order.back()];
    if (last.states.size()*p.rows.size()>10000000) return false;
    for (size_t goal=0;goal<last.states.size();++goal) {
        Model m(p.vars+1,-1);
        Mask target=Mask(1)<<goal;
        for (int k=t-1;k>=0;--k) {
            const auto &s=step[order[k]];
            for (int v:s.states) if (target>>index[v]&1) m[v]=1;
            Mask best=0;
            int pick=0;
            for (const auto &a:s.arcs) {
                if (!k) {
                    if (!(a.image&~target)) { pick=a.guard; break; }
                    continue;
                }
                Mask pre=0;
                for (auto [x,y]:a.edges) if (target>>y&1) pre|=Mask(1)<<x;
                if (bits(pre)>bits(best)) { best=pre; pick=a.guard; }
            }
            if (!pick) break;
            m[pick]=1;
            target=best;
            if (!k && p.accepts(m)) {
                model=std::move(m);
                st.horizon=t;
                st.wires=int(last.states.size());
                st.reset_tries=int(goal)+1;
                return true;
            }
        }
    }
    return false;
}

// Extract simultaneous guarded equalities behind a complete two-bit
// selector. Every action must pair the same wires, exactly once.
struct Move {
    int select=0;
    Row requires_true;
    std::vector<Pair> copy;
};
struct Frame {
    std::array<Move,4> moves;
    Row wires;
    int count=4, alo=0;
    Pair controls{};
    std::set<int> neighbors;
};
using State=std::array<Mask,3>;
struct Hash {
    size_t operator()(const State &a) const {
        Mask h=0;
        for (auto v:a) {
            v=(v^(v>>30))*0xbf58476d1ce4e5b9ULL;
            v=(v^(v>>27))*0x94d049bb133111ebULL;
            h=h*31+(v^(v>>31));
        }
        return size_t(h);
    }
};
using Frontier=std::unordered_map<State,Mask,Hash>;

void set_bit(State &s,int k) { s[k/64]|=Mask(1)<<(k%64); }
State combine(State a,const State &b) {
    for (int i=0;i<3;++i) a[i]^=b[i];
    return a;
}

// Tabulate a signed permutation by bytes. Preconditions on the output
// can also be checked when running the transition backwards.
struct Transfer {
    State flip{}, before{}, after{}, need{}, result{};
    std::vector<std::array<State,256>> lut;

    bool build(const Move &m,const Row &src,const Row &dst) {
        auto position=[](const Row &r,int v) {
            auto it=std::lower_bound(r.begin(),r.end(),v);
            return it==r.end() || *it!=v ? -1 : int(it-r.begin());
        };
        lut.resize((src.size()+7)/8);
        for (auto [x,y]:m.copy) {
            int a=std::abs(x),b=std::abs(y);
            if (position(src,a)<0) std::swap(a,b);
            int i=position(src,a), j=position(dst,b);
            if (i<0 || j<0) return false;
            if ((x>0)==(y>0)) set_bit(flip,j);
            set_bit(lut[i/8][1<<(i%8)],j);
        }
        for (auto &tab:lut)
            for (int k=1;k<256;++k)
                tab[k]=combine(tab[k&(k-1)],tab[k&-k]);
        for (int x:m.requires_true) {
            int i=position(src,std::abs(x)), j=position(dst,std::abs(x));
            if (i>=0) {
                set_bit(before,i);
                if (x>0) set_bit(need,i);
            } else if (j>=0) {
                set_bit(after,j);
                if (x>0) set_bit(result,j);
            } else return false;
        }
        return true;
    }
    bool apply(const State &in, State &out) const {
        for (int i=0;i<3;++i) if ((in[i]&before[i])!=need[i]) return false;
        out=flip;
        for (size_t i=0;i<lut.size();++i)
            out=combine(out,lut[i][255&(in[i/8]>>(8*(i%8)))]);
        for (int i=0;i<3;++i) if ((out[i]&after[i])!=result[i]) return false;
        return true;
    }
};

// Small disjoint meets propose forbidden partial assignments at the cut.
// Replay every suffix word under each proposed assignment, then every
// prefix word under the resulting clauses. No search table is a premise.
struct Split { Row choices; int alo; };

struct Separator {
    const Formula &p;
    Rows added, hints;
    Row cuts;
    int fuel=30000000;

    explicit Separator(const Formula &p):p(p) {}

    // Assume the negation of the candidate. A hint is emitted only for
    // an actual unit or conflict in the current trail.
    bool conflict(const Row &cl,Row &why) {
        Model a(p.vars+1,0);
        for (int x:cl) a[std::abs(x)]=x>0?-1:1;
        bool change=true;
        while (change) {
            change=false;
            int m=int(p.rows.size());
            for (int j=0;j<m+int(cuts.size());++j) {
                int id=j<m?j+1:cuts[j-m];
                const Row &c=j<m?p.rows[j]:added[id-m-1];
                fuel-=int(c.size())+1;
                if (fuel<0) return false;
                int open=0;
                bool skip=false;
                for (int x:c) {
                    int b=a[std::abs(x)];
                    if (b ? (b>0)==(x>0) : open!=0) { skip=true; break; }
                    if (!b) open=x;
                }
                if (skip) continue;
                why.push_back(id);
                if (!open) return true;
                a[std::abs(open)]=open>0?1:-1;
                change=true;
            }
        }
        return false;
    }
    int prove(Row &cl,const std::vector<Split> &branch,size_t i=0) {
        if (added.size()>=20000) return 0;
        Row why;
        if (i==branch.size()) {
            if (!conflict(cl,why)) return 0;
        } else {
            for (int x:branch[i].choices) {
                cl.push_back(-x);
                int child=prove(cl,branch,i+1);
                cl.pop_back();
                if (!child) return 0;
                why.push_back(child);
            }
            // Either the children force both polarities of one bit,
            // or they falsify every literal in the original action row.
            if (branch[i].alo) why.push_back(branch[i].alo);
        }
        added.push_back(cl);
        hints.push_back(std::move(why));
        return int(p.rows.size()+added.size());
    }

    bool build(const Row &vs,const Frontier &front,const Frontier &back,
               const std::vector<Split> &past,const std::vector<Split> &future) {
        if (front.size()>128 || back.size()>1024) return false;
        // The resolver requires fresh branching variables along each
        // path, disjoint from the proposed separator literals.
        std::set<int> seen(vs.begin(),vs.end());
        for (auto list:{&past,&future}) for (auto &s:*list) {
            for (int x:s.choices) if (x>0 && !seen.insert(x).second) return false;
        }
        for (const auto &entry:front) {
            const State &a=entry.first;
            Row clause;
            // Keep one differing wire per outstanding suffix state.
            State chosen{};
            for (const auto &b:back) {
                State diff=combine(a,b.first);
                if ((diff[0]&chosen[0]) || (diff[1]&chosen[1]) || (diff[2]&chosen[2])) continue;
                int i=0;
                while (i<int(vs.size()) && !(diff[i/64]>>(i%64)&1)) ++i;
                if (i==int(vs.size())) return false;
                set_bit(chosen,i);
                clause.push_back((a[i/64]>>(i%64)&1)?-vs[i]:vs[i]);
            }
            int id=prove(clause,future);
            if (!id) return false;
            cuts.push_back(id);
        }
        Row empty;
        return prove(empty,past)!=0;
    }

    void write(FILE *proof,bool lrat,Stats &st) const {
        st.proof_ready(proof);
        Emit out{proof,lrat,int(p.rows.size()),p.vars,{}};
        for (size_t j=0;j<added.size();++j) out.add(added[j],hints[j]);
        out.flush();
        st.separators=int(cuts.size());
        st.proof_steps=int(added.size());
    }
};

struct Planner {
    const Formula &p;
    Rows adj, conjunction;
    std::vector<Frame> frames;
    Rows wires;
    Row order, units;
    int fuel=4000000;
    explicit Planner(const Formula &p):p(p),adj(2*p.vars+2),conjunction(p.vars+1){}
    static int idx(int v) { return 2*std::abs(v)+(v<0); }

    // Direct ALO rows of actions. Under a guard g, (-g,x,y)
    // and (-g,-x,-y) say the two signed literals disagree.
    void direct(const std::vector<std::vector<Pair>> &copies) {
        for (size_t id=0;id<p.rows.size();++id) {
            const auto &c=p.rows[id];
            if (c.size()<2 || c.size()>4) continue;
            Frame f;
            f.alo=int(id)+1;
            f.count=int(c.size());
            bool valid=true;
            for (int j=0;j<f.count && valid;++j) {
                int g=c[j];
                if (g<0 || copies[g].size()<2 || copies[g].size()>192) { valid=false; break; }
                fuel-=int(copies[g].size());
                if (fuel<0) return;
                auto &m=f.moves[j];
                m.select=g;
                m.copy=copies[g];
                Row vs;
                for (auto [x,y]:m.copy) {
                    vs.push_back(x);
                    vs.push_back(std::abs(y));
                }
                std::sort(vs.begin(),vs.end());
                if (j==0) f.wires=vs;
                valid=vs==f.wires && std::adjacent_find(vs.begin(),vs.end())==vs.end();
            }
            if (valid) frames.push_back(std::move(f));
            if (frames.size()>64) return;
        }
    }

    bool extract() {
        for (const auto &c:p.rows) {
            if (c.size()==1) units.push_back(c[0]);
            if (c.size()==2) for (int i:{0,1}) adj[idx(-c[i])].push_back(c[1-i]);
        }
        for (auto &r:adj) std::sort(r.begin(),r.end());
        std::map<Pair,Row> seeds;
        std::vector<std::vector<Pair>> half(p.vars+1);
        for (const auto &c:p.rows) {
            if (c.size()<3 || c.size()>65) continue;
            for (size_t i=0;i<c.size();++i) {
                int g=c[i];
                if (g<0 && c.size()==3) {
                    int x=c[(i+1)%3],y=c[(i+2)%3];
                    if (std::abs(x)>std::abs(y)) std::swap(x,y);
                    half[-g].emplace_back(x,y);
                }
                if (g<=0 || adj[idx(g)].size()<c.size()-1) continue;
                const Row &a=adj[idx(g)];
                Row children;
                for (int x:c) if (x!=g && std::binary_search(a.begin(),a.end(),-x))
                    children.push_back(-x);
                if (children.size()!=c.size()-1) continue;
                if (children.size()==2)
                    seeds[std::minmax(std::abs(children[0]),std::abs(children[1]))].push_back(g);
                conjunction[g]=std::move(children);
            }
        }
        std::vector<std::vector<Pair>> copies(p.vars+1);
        for (int i=1;i<=p.vars;++i) {
            auto &a=half[i];
            std::sort(a.begin(),a.end());
            for (auto [x,y]:a) if (x>0 && std::binary_search(a.begin(),a.end(),Pair{-x,-y}))
                copies[i].emplace_back(x,y);
        }
        for (auto &[key,gs]:seeds) {
            if (gs.size()!=4 || key.first==key.second) continue;
            Frame f;
            f.controls=key;
            int codes=0;
            for (int g:gs) {
                auto &c=conjunction[g];
                if (c.size()!=2) return false;
                int code=0;
                for (int x:c) if (x>0) code|=std::abs(x)==key.first ? 1:2;
                if (codes>>code&1) return false;
                codes|=1<<code;
                Move &m=f.moves[code];
                m.select=g;
                Row members;
                for (int h:adj[idx(g)]) {
                    if (h==c[0] || h==c[1]) continue;
                    if (h<0 || (conjunction[h].empty() && copies[h].empty())) {
                        m.requires_true.push_back(h);
                        continue;
                    }
                    auto wire=[&](int e) {
                        if (e<=0 || copies[e].size()!=1 || members.size()>=384) return false;
                        m.copy.push_back(copies[e][0]);
                        members.push_back(copies[e][0].first);
                        members.push_back(std::abs(copies[e][0].second));
                        return true;
                    };
                    if (conjunction[h].empty()) {
                        if (!wire(h)) return false;
                    } else for (int e:conjunction[h]) if (!wire(e)) return false;
                }
                std::sort(members.begin(),members.end());
                if (members.empty() || std::adjacent_find(members.begin(),members.end())!=members.end())
                    return false;
                if (f.wires.empty()) f.wires=members;
                if (f.wires!=members) return false;
            }
            frames.push_back(std::move(f));
            if (frames.size()>64) return false;
        }
        if (frames.empty()) direct(copies);
        if (fuel<0) return false;
        int n=int(frames.size());
        if (n<2 || n>64) return false;
        Rows owner(p.vars+1);
        for (int t=0;t<n;++t) for (int v:frames[t].wires) {
            if (owner[v].size()>1) return false;
            if (!owner[v].empty()) {
                int j=owner[v][0];
                frames[j].neighbors.insert(t);
                frames[t].neighbors.insert(j);
            }
            owner[v].push_back(t);
        }
        int t=-1;
        for (int j=0;j<n;++j) {
            if (frames[j].neighbors.size()==1) t=j;
            else if (frames[j].neighbors.size()!=2) return false;
        }
        int last=-1;
        while (t>=0) {
            order.push_back(t);
            Row src;
            for (int x:frames[t].wires) {
                auto &a=owner[x];
                if (last<0 ? a.size()==1 : std::find(a.begin(),a.end(),last)!=a.end())
                    src.push_back(x);
            }
            if (2*src.size()!=frames[t].wires.size()) return false;
            wires.push_back(src);
            int next=-1;
            for (int j:frames[t].neighbors) if (j!=last) next=j;
            last=t;
            t=next;
        }
        if (int(order.size())!=n) return false;
        wires.emplace_back();
        for (int x:frames[last].wires) if (owner[x].size()==1) wires.back().push_back(x);
        return wires.back().size()==wires.front().size();
    }

    Model closure(Row q) {
        Model a(p.vars+1,0);
        for (size_t j=0;j<q.size();++j) {
            if (--fuel<0) return {};
            int x=q[j],v=std::abs(x),b=x>0?1:-1;
            if (a[v]==-b) return {};
            if (a[v]) continue;
            a[v]=int8_t(b);
            auto &r=adj[idx(x)];
            if (r.size()>size_t(fuel)) { fuel=-1; return {}; }
            q.insert(q.end(),r.begin(),r.end());
        }
        return a;
    }
    bool pins(const Model &a,const Row &vs,State &out) {
        if (a.empty()) return false;
        out={};
        for (int j=0;j<int(vs.size());++j) {
            if (!a[vs[j]]) return false;
            if (a[vs[j]]>0) set_bit(out,j);
        }
        return true;
    }

    // Long stationary chains can admit a cheaper projected search than
    // building both balls. Only a separate checked proof can close a miss.
    bool stationary(const State &start,const State &goal,Row q,Model &answer,Stats &st,
                    int target,FILE *proof,bool lrat) {
        int width=int(wires[0].size());
        transport::Actions actions;
        for (int t=0;t<int(order.size());++t) {
            const auto &f=frames[order[t]];
            if (f.count!=4) return false;
            auto at=[&](int layer,int x) {
                const auto &v=wires[layer];
                auto it=std::lower_bound(v.begin(),v.end(),std::abs(x));
                return it==v.end() || *it!=std::abs(x) ? -1:int(it-v.begin());
            };
            for (int a=0;a<4;++a) {
                auto &m=f.moves[a];
                if (m.requires_true.size()!=1) return false;
                int lit=m.requires_true[0], k=at(t,lit);
                Row dest(width,-1);
                for (auto [x,y]:m.copy) {
                    if ((x>0)==(y>0)) return false;
                    if (at(t,x)<0) std::swap(x,y);
                    int i=at(t,x),j=at(t+1,y);
                    if (i<0 || j<0) return false;
                    dest[i]=j;
                }
                // If both endpoints are pinned either orientation may
                // have been chosen. Pull an output guard back along the
                // verified unsigned permutation in the reverse orientation.
                if (k<0) {
                    int j=at(t+1,lit);
                    if (j<0) return false;
                    auto it=std::find(dest.begin(),dest.end(),j);
                    if (it==dest.end()) return false;
                    k=int(it-dest.begin());
                }
                int guard=(lit>0?1:-1)*(k+1);
                if (!t) actions[a]={dest,guard};
                else if (guard!=actions[a].guard || dest!=actions[a].dest) return false;
            }
        }
        Row src,dst,word;
        for (int x=0;x<width;++x) {
            src.push_back((start[x/64]>>(x%64))&1);
            dst.push_back((goal[x/64]>>(x%64))&1);
        }
        transport::Search search(actions);
        if (!search.recover(src,dst) || !search.distances()) return false;
        st.transport_bound=search.lower;
        bool found=search.walk(0,search.initial,-1,int(order.size()),word);
        st.nodes=search.work;
        if (!found && search.lower>int(order.size()) && target) {
            // Check every alternative of the goal clause. All premises and
            // all payments must replay before committing any proof output.
            for (size_t id=0;id<p.rows.size();++id) {
                const auto &c=p.rows[id];
                if (c.size()<2 || c.size()>65 || *std::min_element(c.begin(),c.end())<1 ||
                    std::find(c.begin(),c.end(),target)==c.end()) continue;
                try {
                    std::vector<std::pair<int,int>> goals;
                    for (int g:c) {
                        auto live=closure({g});
                        State state{};
                        int layer=-1;
                        for (int i=0;i<int(wires.size());++i) if (pins(live,wires[i],state)) {
                            if (layer>=0 || state!=goal) return false;
                            layer=i;
                        }
                        if (layer<0) return false;
                        goals.emplace_back(g,layer);
                    }
                    transport::Certificate cert(p,search,wires);
                    cert.initialize();
                    for (int i:order) {
                        const auto &f=frames[i];
                        Row select,guard;
                        for (int a=0;a<4;++a) {
                            select.push_back(f.moves[a].select);
                            guard.push_back(f.moves[a].requires_true[0]);
                        }
                        cert.frame(int(cert.steps.size()),select,f.controls.first,f.controls.second,guard);
                    }
                    cert.finish(int(id)+1,goals,proof,lrat,st);
                    st.horizon=int(order.size());
                    st.wires=width;
                    return true;
                } catch (const transport::Invalid &) {
                    return false;
                }
            }
        }
        if (!found) return false;
        for (size_t t=0;t<word.size();++t)
            q.push_back(frames[order[t]].moves[word[t]].select);
        if (!p.complete(q,answer,80)) return false;
        st.horizon=int(order.size());
        st.wires=width;
        return true;
    }

    bool search(Model &answer,Stats &st,FILE *proof,bool lrat) {
        if (!extract()) return false;
        Model root=closure(units);
        State start{},goal{};
        if (!pins(root,wires.front(),start)) {
            std::reverse(order.begin(),order.end());
            std::reverse(wires.begin(),wires.end());
            if (!pins(root,wires.front(),start)) return false;
        }
        int target=0;
        if (!pins(root,wires.back(),goal)) {
            // A disjunction can permit several goal times. Try the
            // endpoint only. Failure leaves every alternative open.
            for (const auto &c:p.rows) {
                if (c.size()<2 || c.size()>65 ||
                    !std::all_of(c.begin(),c.end(),[](int v){return v>0;})) continue;
                for (int v:c) {
                    if (fuel<0) return false;
                    if (!conjunction[v].empty() && pins(closure({v}),wires.back(),goal)) {
                        target=v;
                        break;
                    }
                }
                if (target) break;
            }
            if (!target) return false;
        }
        // Only a complete, oriented chain with actual transfers across
        // every adjacent frame qualifies for the longer wall budget.
        int last=0;
        int longest=0;
        for (int t=0;t<int(order.size());++t) {
            const auto &f=frames[order[t]];
            const auto &src=wires[t];
            if (src.size()!=wires[t+1].size()) return false;
            longest=std::max(longest,t+1-last);
            for (int k=0;k<f.count;++k) {
                for (auto [x,y]:f.moves[k].copy)
                    if (std::binary_search(src.begin(),src.end(),std::abs(x))==
                        std::binary_search(src.begin(),src.end(),std::abs(y))) return false;
                for (int x:f.moves[k].requires_true)
                    if (!std::binary_search(f.wires.begin(),f.wires.end(),std::abs(x))) return false;
            }
            State pinned{};
            if (pins(root,wires[t+1],pinned)) last=t+1;
        }
        // Beyond the two radius-14 balls, try additive distances before
        // streaming a middle bridge. Keep the original fallback up to 32.
        std::fputs("c transport-ready\n",stdout);
        std::fflush(stdout);
        if (longest>28) {
            Row seed=units;
            if (target) seed.push_back(target);
            if (stationary(start,goal,std::move(seed),answer,st,target,proof,lrat)) return true;
            if (longest>32) return false;
        }
        // A fully pinned internal state separates two independent word
        // searches. Partial pins filter both forward and reverse images.
        Row q=units;
        if (target) q.push_back(target);
        const int n=int(order.size());
        int budget=80000000;
        State source=start;
        int from=0, left=0, right=0;
        for (int i=1;i<=n;++i) {
            State dest=goal;
            if (i<n && !pins(root,wires[i],dest)) continue;
            if (!segment(from,i,source,dest,root,q,budget,left,right)) {
                if (!certificate) return false;
                certificate->write(proof,lrat,st);
                st.horizon=n;
                st.wires=int(wires[0].size());
                return true;
            }
            source=dest;
            from=i;
        }
        if (!p.complete(q,answer)) return false;
        st.horizon=n;
        st.wires=int(wires[0].size());
        st.forward_states=left;
        st.backward_states=right;
        st.nodes=80000000-budget;
        return true;
    }

    std::unique_ptr<Separator> certificate;

    void certify(int first,int cut,int n,const Frontier &front,const Frontier &back) {
        if (n-first>10 || p.vars>4096 || p.rows.size()>20000) return;
        std::vector<Split> past,future;
        for (int j=first;j<n;++j) {
            auto &frame=frames[order[j]];
            auto &side=j<cut?past:future;
            if (frame.alo) side.push_back({p.rows[frame.alo-1],frame.alo});
            else for (int x:{frame.controls.first,frame.controls.second})
                side.push_back({{x,-x},0});
        }
        auto proof=std::make_unique<Separator>(p);
        if (proof->build(wires[cut],front,back,past,future)) certificate=std::move(proof);
    }

    bool segment(int first,int n,State start,State goal,const Model &root,
                 Row &q,int &budget,int &left_peak,int &right_peak) {
        // Keep only the outer two balls. Stream the middle few turns
        // depth first, starting on the smaller side of the join.
        const int cut=first+std::min((n-first)/2,14), right=std::max(cut,n-14);
        if (right-cut>4) return false;
        Frontier front{{start,0}},back{{goal,0}};
        using Ops=std::array<Transfer,4>;
        auto compile=[&](Ops &ops,int t,bool reverse) {
            const auto &frame=frames[order[t]];
            for (int k=0;k<frame.count;++k) {
                Move m=frame.moves[k];
                for (int j:{t,t+1}) for (int x:wires[j])
                    if (root[x]) m.requires_true.push_back(x*root[x]);
                if (!ops[k].build(m,wires[t+reverse],wires[t+!reverse])) return false;
            }
            return true;
        };
        auto expand=[&](Frontier &from,int t,bool reverse) {
            Ops ops;
            if (!compile(ops,t,reverse)) return false;
            Frontier next;
            next.reserve(std::min<size_t>(3*from.size(),500000));
            for (auto &[s,word]:from) for (int k=0;k<frames[order[t]].count;++k) {
                if (--budget<0) return false;
                State out;
                if (!ops[k].apply(s,out)) continue;
                next.emplace(out,(word<<2)|k);
                if (next.size()>500000) return false;
            }
            from.swap(next);
            return !from.empty();
        };
        for (int i=first;i<cut;++i) if (!expand(front,i,false)) return false;
        for (int i=n;i>right;--i) if (!expand(back,i-1,true)) return false;
        left_peak=std::max(left_peak,int(front.size()));
        right_peak=std::max(right_peak,int(back.size()));
        const bool reverse=back.size()<front.size();
        const auto &begin=reverse?back:front, &end=reverse?front:back;
        std::vector<Ops> bridge(right-cut);
        for (int i=cut;i<right;++i)
            if (!compile(bridge[i-cut],i,reverse)) return false;
        Row choice(n);
        Mask match=0;
        auto connect=[&](auto &self,int d,const State &s)->bool {
            if (d==right-cut) {
                auto it=end.find(s);
                if (it==end.end()) return false;
                match=it->second;
                return true;
            }
            int i=reverse?right-1-d:cut+d;
            for (int k=0;k<frames[order[i]].count;++k) {
                if (--budget<0) return false;
                State out;
                choice[i]=k;
                if (bridge[i-cut][k].apply(s,out) && self(self,d+1,out)) return true;
            }
            return false;
        };
        for (const auto &[s,word]:begin) {
            if (budget<=0) return false;
            if (!connect(connect,0,s)) continue;
            Mask a=reverse?match:word, b=reverse?word:match;
            for (int i=first;i<cut;++i) choice[i]=(a>>(2*(cut-1-i)))&3;
            for (int i=right;i<n;++i) choice[i]=(b>>(2*(i-right)))&3;
            for (int i=first;i<n;++i)
                q.push_back(frames[order[i]].moves[choice[i]].select);
            return true;
        }
        if (right==cut) certify(first,cut,n,front,back);
        return false;
    }
};
} // namespace

int planning_scan(const Formula &p,Model &m,Stats &st,FILE *proof,bool lrat) {
    if (p.vars>150000 || p.rows.size()>250000) return 0;
    size_t pairs=0,ternary=0,units=0,literals=0;
    for (const auto &c:p.rows) {
        pairs+=c.size()==2;
        ternary+=c.size()==3;
        units+=c.size()==1;
        literals+=c.size();
        if (literals>1200000) return 0;
    }
    if (pairs<2 || !ternary) return 0;
    if (pairs+ternary==p.rows.size()) return reset_word(p,m,st)?10:0;
    if (!units || ternary<16) return 0;
    if (!Planner(p).search(m,st,proof,lrat)) return 0;
    return (st.separators || st.payments)?20:10;
}
} // namespace atlas
