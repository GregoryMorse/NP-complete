// Proof components for selection by signed compare-exchange.
// Included after Trace, inside the rewrite tool's private namespace.
namespace lex {

// A gate maps a signed literal to one of two signed inputs. In branch b,
// up[b] propagates truth to its input, down[b] propagates falsity.
struct Wire {
    int lit = 0;
    int up[2]{}, down[2]{};
};
using Wires = std::vector<Wire>;

Wire mux(Trace &t, int y, int q, int a, int b) {
    int i=t.add({-y,q,a});
    t.add({-y,-q,b});
    t.add({y,q,-a},{-i,-i-1});
    t.add({y,-q,-b},{-i,-i-1});
    return {y,{i,i+1},{i+2,i+3}};
}

// The first suffix is active implicitly. For each later suffix p_i,
// active implies x_i <= y_i and equality forces the next suffix active.
// Layout: (!p_i !x_i y_i), (!p_i !x_i p_next), (!p_i y_i p_next).
struct Order {
    Row active, clauses;
    int id(int i,int kind) const { return clauses[3*i+kind]; }
};

Row obligation(const Row &p, int i, int kind, int x, int y) {
    Row c;
    if (i) c.push_back(-p[i]);
    if (kind!=2) c.push_back(-x);
    if (kind!=1) c.push_back(y);
    if (kind) c.push_back(p[i+1]);
    return c;
}

// Suffix comparison g_i = majority(x_i,!y_i,g_next), ending in x & !y.
// When q=g_0 is false the negative g's witness x<=y. Otherwise the
// positive g's witness y<=x. The last reverse comparison uses g -> x.
struct Selector {
    Row g;
    Order forward, reverse;

    Selector(Trace &t,const Row &x,const Row &y,int r) {
        g.resize(r);
        forward.clauses.resize(3*r-2);
        reverse.clauses.resize(3*r-2);
        for (int i=r-1;i>=0;--i) {
            int v=g[i]=++t.vars;
            int k=t.add({v,-x[i],y[i]});
            forward.clauses[3*i]=k;
            if (i==r-1) {
                reverse.clauses[3*i]=t.add({-v,x[i]},{-k});
                t.add({-v,-y[i]},{-k});
            } else {
                int h=g[i+1];
                forward.clauses[3*i+1]=t.add({v,-x[i],-h});
                forward.clauses[3*i+2]=t.add({v,y[i],-h});
                Row against{-k,-k-1,-k-2};
                reverse.clauses[3*i]=t.add({-v,-y[i],x[i]},against);
                reverse.clauses[3*i+1]=t.add({-v,-y[i],h},against);
                reverse.clauses[3*i+2]=t.add({-v,x[i],h},against);
            }
        }
        forward.active=reverse.active=g;
        for (int &v:forward.active) v=-v;
    }
    int q() const { return g.front(); }
};

void split(Trace &t, int q, Row c, const Row &normal, Row swapped, Row &out) {
    c.push_back(q);
    int id=t.add(c,normal);
    c.pop_back();
    swapped.insert(swapped.begin(),id);
    out.push_back(t.add(std::move(c),swapped));
}

// Either endpoint may be stationary (zero reason IDs). A null normal
// premise denotes min(A,B)<=A in the identity branch, where equality
// follows directly from the left-hand wire and every suffix is active.
Order conditional(Trace &t,int q,const Wires &x,const Wires &y,
                  const Order *normal,const Order &swapped) {
    int r=int(swapped.active.size());
    Order out;
    Wires flags(r);
    out.active.resize(r);
    for (int i=1;i<r;++i) {
        int f=out.active[i]=++t.vars, b=swapped.active[i];
        if (normal) flags[i]=mux(t,f,q,normal->active[i],b);
        else {
            int id=t.add({-f,-q,b});
            t.add({f,q},{-id});
            t.add({f,-q,-b},{-id});
            flags[i]={f,{0,id},{id+1,id+2}};
        }
    }
    for (int i=0;i<r;++i) for (int kind=0;kind<(i+1==r ? 1 : 3);++kind) {
        Row c=obligation(out.active,i,kind,x[i].lit,y[i].lit);
        auto hints=[&](int b,const Order *p) {
            Row ids;
            if (!p) return Row{kind ? flags[i+1].down[0] : x[i].up[0]};
            if (i) ids.push_back(flags[i].up[b]);
            if (kind!=2 && x[i].up[b]) ids.push_back(x[i].up[b]);
            if (kind!=1 && y[i].down[b]) ids.push_back(y[i].down[b]);
            if (kind) ids.push_back(flags[i+1].down[b]);
            ids.push_back(p->id(i,kind));
            return ids;
        };
        split(t,q,std::move(c),hints(0,normal),hints(1,&swapped),out.clauses);
    }
    return out;
}

// Witness X<=Z by the conjunction of the witness bits of X<=Y and
// Y<=Z. The middle bit need never be guessed. Its forced value gives
// both continuations whenever the composite clause demands one.
Order transitive(Trace &t,const Row &x,const Row &z,const Order &a,const Order &b) {
    int r=int(a.active.size());
    Order out;
    out.active.resize(r);
    Row gates(r);
    for (int i=1;i<r;++i) {
        int v=out.active[i]=++t.vars;
        int k=gates[i]=t.add({-v,a.active[i]});
        t.add({-v,b.active[i]});
        t.add({v,-a.active[i],-b.active[i]},{-k,-k-1});
    }
    for (int i=0;i<r;++i) for (int kind=0;kind<(i+1==r ? 1 : 3);++kind) {
        Row h;
        if (i) h={gates[i],gates[i]+1};
        if (!kind) h.insert(h.end(),{a.id(i,0),b.id(i,0)});
        if (kind==1) h.insert(h.end(),{a.id(i,1),a.id(i,0),b.id(i,1),gates[i+1]+2});
        if (kind==2) h.insert(h.end(),{b.id(i,2),b.id(i,0),a.id(i,2),gates[i+1]+2});
        out.clauses.push_back(t.add(obligation(out.active,i,kind,x[i],z[i]),h));
    }
    return out;
}

Wires fixed(const Row &r) {
    Wires w;
    for (int x:r) w.push_back({x});
    return w;
}

// Proposals use colours on signed literals, with negation as a distinguished
// edge. A collision can only waste a probe. No colour implies a symmetry.
int slot(int l) { return 2*std::abs(l)+(l<0); }

using Colours = std::vector<U>;
Colours refine_signed(const Trace &t) {
    Colours h(2*t.n+2), next(h.size());
    for (int step=0;step<4;++step) {
        for (size_t j=2;j<h.size();++j) next[j]=mix(h[j]+3*mix(h[j^1]+1));
        for (int i=1;i<=t.m;++i) {
            U s=t.db[i].size();
            for (int l:t.db[i]) s+=mix(h[slot(l)]);
            for (int l:t.db[i]) next[slot(l)]+=mix(s);
        }
        next.swap(h);
    }
    return h;
}

struct Action {
    Row ids, images;
};
using Plan = std::map<std::pair<int,int>,Action>;

// Index touched clauses by their ORIGINAL ID. Each comparison acts on the
// current representatives of the same input positions, never on a previous
// ordering constraint. Those constraints have their own transport proofs.
struct Search {
    Trace &t;
    const Index &index;
    Rows incident;
    Row perm;
    int64_t fuel=12000000;
    Colours colour;

    Search(Trace &trace,const Index &idx):t(trace),index(idx),incident(t.n+1),
                                          perm(t.n+1),colour(refine_signed(t)) {
        for (int i=1;i<=t.m;++i) for (int l:t.db[i]) incident[std::abs(l)].push_back(i);
    }

    bool check(const Row &a,const Row &b,Action &act) {
        for (size_t i=0;i<a.size();++i) {
            int x=a[i],y=b[i];
            perm[std::abs(x)]=x>0 ? y : -y;
            perm[std::abs(y)]=y>0 ? x : -x;
        }
        auto clear=[&] {
            for (const Row *r:{&a,&b}) for (int x:*r) perm[std::abs(x)]=0;
        };
        // Reject failed images before materialising high-degree supports.
        // A pass here never authorises an exchange without the full test.
        for (int x:a) {
            const Row &ids=incident[std::abs(x)];
            if (ids.size()<32) continue;
            for (int id:{ids.front(),ids[ids.size()/2],ids.back()}) {
                Row c=t.db[id];
                for (int &l:c) if (int v=perm[std::abs(l)]) l=l>0 ? v : -v;
                std::sort(c.begin(),c.end());
                if (!index.count(c)) { clear(); return false; }
            }
        }
        for (const Row *r:{&a,&b}) for (int x:*r) {
            const Row &ids=incident[std::abs(x)];
            act.ids.insert(act.ids.end(),ids.begin(),ids.end());
        }
        std::sort(act.ids.begin(),act.ids.end());
        act.ids.erase(std::unique(act.ids.begin(),act.ids.end()),act.ids.end());
        for (int id:act.ids) {
            Row c=t.db[id];
            fuel-=int64_t(c.size());
            if (fuel<0 || c.size()<2) break;
            for (int &l:c) if (int v=perm[std::abs(l)]) l=l>0 ? v : -v;
            std::sort(c.begin(),c.end());
            auto found=index.find(c);
            if (found==index.end()) break;
            act.images.push_back(found->second);
        }
        clear();
        return act.ids.size()==act.images.size();
    }

    Row align(const Row &a,const Row &b) {
        Row aligned;
        for (int x:a) {
            int match=0;
            for (int y:b) {
                if (colour[slot(x)]!=colour[slot(y)]) continue;
                if (!index.count({std::min(-x,-y),std::max(-x,-y)})) continue;
                if (match) return {};
                match=y;
            }
            if (!match || std::find(aligned.begin(),aligned.end(),match)!=aligned.end()) return {};
            aligned.push_back(match);
        }
        return aligned;
    }


    // A row can describe one part of a larger interchangeable block.
    // Extend around a uniquely coloured literal using its binary neighbours.
    Row expand(const Row &r) {
        if (r.size()<3 || r.size()>32) return {};
        for (int x:r) {
            if (std::count_if(r.begin(),r.end(),[&](int y){
                return colour[slot(x)]==colour[slot(y)];})!=1) continue;
            Row b{x};
            for (int y:r) if (x!=y) b.push_back(y);
            for (int id:incident[std::abs(x)]) {
                if (--fuel<=0) return {};
                const Row &c=t.db[id];
                if (c.size()!=2) continue;
                int v=std::abs(c[0])==std::abs(x) ? c[1] : c[0];
                if (std::find(b.begin(),b.end(),v)==b.end() &&
                    std::find(b.begin(),b.end(),-v)==b.end()) b.push_back(v);
                if (b.size()>64) return {};
            }
            if (b.size()>r.size()) return b;
        }
        return {};
    }

    // Corresponding coordinates often co-occur with equal relative
    // signs in a fixed long clause or in a guarded pair exclusion.
    Row cooccurrence(const Row &a,const Row &b) {
        Row out;
        for (int x:a) {
            Row options;
            for (int y:b) if (colour[slot(x)]==colour[slot(y)]) options.push_back(y);
            int match=0;
            if (options.size()==1) match=options.front();
            else for (int id:incident[std::abs(x)]) {
                const auto &c=t.db[id];
                fuel-=int64_t(c.size())*int64_t(options.size()+1);
                if (fuel<=0) return {};
                bool pos=std::find(c.begin(),c.end(),x)!=c.end();
                for (int y:options) if (std::find(c.begin(),c.end(),pos ? y : -y)!=c.end()) {
                    if (match && match!=y) return {};
                    match=y;
                }
            }
            if (!match || std::find(out.begin(),out.end(),match)!=out.end()) return {};
            out.push_back(match);
        }
        return out;
    }

    Rows expanded_group(const Row &ids) {
        Rows group;
        for (int id:ids) {
            Row b=expand(t.db[id]);
            if (b.empty()) continue;
            if (group.empty()) { group.push_back(std::move(b)); continue; }
            if (b.size()!=group[0].size()) continue;
            bool overlap=false;
            for (const Row &a:group) for (int x:a)
                if (std::find(b.begin(),b.end(),x)!=b.end() ||
                    std::find(b.begin(),b.end(),-x)!=b.end()) overlap=true;
            if (overlap) continue;
            Row copy=cooccurrence(group[0],b);
            Action act;
            if (!copy.empty() && check(group[0],copy,act)) group.push_back(std::move(copy));
            if (fuel<=0) break;
        }
        return group;
    }

    Rows discover(size_t limit=64) {
        std::map<std::pair<int,U>,Row> buckets;
        for (int i=1;i<=t.m;++i) {
            const auto &r=t.db[i];
            if (r.size()<2 || r.size()>128) continue;
            U h=0;
            for (int l:r) h+=mix(colour[slot(l)]);
            auto &ids=buckets[{int(r.size()),h}];
            if (ids.size()<limit) ids.push_back(i);
        }
        // Try choice clauses before the much more numerous binary exclusions.
        Rows best;
        std::vector<bool> used(t.n+1);
        int probes=0;
        for (auto it=buckets.rbegin();it!=buckets.rend();++it) {
            const Row &ids=it->second;
            if (ids.size()<=best.size() || ids.size()<2) continue;
            auto wide=expanded_group(ids);
            if (wide.size()>=2 && wide.size()>best.size()) best=std::move(wide);
            if (ids.size()<=best.size()) continue;
            for (size_t i=0;i+1<ids.size() && i<6;++i) {
                Rows group{t.db[ids[i]]};
                for (int x:group[0]) used[std::abs(x)]=true;
                for (size_t j=i+1;j<ids.size() && group.size()<limit;++j) {
                    const Row &cand=t.db[ids[j]];
                    if (std::any_of(cand.begin(),cand.end(),[&](int l){return used[std::abs(l)];})) continue;
                    if (++probes>1024 || fuel<=0) break;
                    Row b=align(group[0],cand);
                    Action act;
                    if (b.empty() || !check(group[0],b,act)) {
                        b=cand;
                        Row order(b.size());
                        std::iota(order.begin(),order.end(),0);
                        auto cmp=[&](int x,int y){return colour[slot(x)]<colour[slot(y)];};
                        std::stable_sort(order.begin(),order.end(),[&](int x,int y){
                            return cmp(group[0][x],group[0][y]);
                        });
                        std::stable_sort(b.begin(),b.end(),cmp);
                        Row aligned(b.size());
                        for (size_t p=0;p<b.size();++p) aligned[order[p]]=b[p];
                        act={};
                        if (check(group[0],aligned,act)) b=std::move(aligned);
                        else b.clear();
                    }
                    if (!b.empty()) {
                        for (int x:b) used[std::abs(x)]=true;
                        group.push_back(std::move(b));
                    }
                }
                for (const auto &row:group) for (int x:row) used[std::abs(x)]=false;
                if (group.size()>=2 && group.size()>best.size()) best=std::move(group);
                if (best.size()==limit || probes>1024 || fuel<=0) return best;
                if (best.size()==ids.size()) break;
            }
        }
        return best;
    }
};

#include "adaptive.hpp"
#include "individualize.hpp"

struct Compiler {
    Trace &t;
    const Plan &plan;
    const Rows &block;
    Rows row;
    Row live;                        // input ID -> its current image
    Wires link;                      // original variable -> current signed wire

    Compiler(Trace &trace,const Plan &p,const Rows &group)
        :t(trace),plan(p),block(group),row(group),live(t.m+1),link(t.n+1) {
        std::iota(live.begin(),live.end(),0);
    }

    void transport(const Action &act,const Selector &cmp) {
        Row changed;
        t.touched+=int(act.ids.size());
        for (size_t j=0;j<act.ids.size();++j) {
            Row d=t.db[act.ids[j]], normal, swapped;
            for (int &l:d) {
                const auto &w=link[std::abs(l)];
                if (!w.lit) continue;
                bool positive=(l>0)==(w.lit>0);
                if (w.up[0]) {
                    const auto *h=positive ? w.down : w.up;
                    normal.push_back(h[0]); swapped.push_back(h[1]);
                }
                l=positive ? w.lit : -w.lit;
            }
            normal.push_back(live[act.ids[j]]);
            swapped.push_back(live[act.images[j]]);
            split(t,cmp.q(),std::move(d),normal,std::move(swapped),changed);
        }
        for (size_t j=0;j<changed.size();++j) live[act.ids[j]]=changed[j];
    }

    Wires exchange(int i,int q,const Row &a,const Row &b) {
        Wires out;
        for (size_t k=0;k<a.size();++k) {
            int v=++t.vars;
            Wire w=mux(t,a[k]>0 ? v : -v,q,a[k],b[k]);
            link[std::abs(block[i][k])]=w;
            row[i][k]=w.lit;
            out.push_back(w);
        }
        return out;
    }

    void compile(bool ordered,int passes,int width) {
        int k=int(row.size());
        std::vector<Order> bound(k);
        Row keep;
        for (int i=0;i<passes;++i) {
            std::vector<Order> pair(k), decrease(k);
            Rows prior(k);
            for (int j=i+1;j<k;++j) {
                Row a=row[i], b=row[j];
                Selector cmp(t,a,b,width);
                Wires lo=exchange(i,cmp.q(),a,b), hi=exchange(j,cmp.q(),b,a);
                transport(plan.at({i,j}),cmp);
                for (int p:{i,j}) for (int x:block[p]) {
                    Wire &w=link[std::abs(x)];
                    w=Wire{w.lit};  // stationary until this block moves again
                }
                pair[j]=conditional(t,cmp.q(),lo,hi,&cmp.forward,cmp.reverse);
                if (j>i+1) {
                    decrease[j]=conditional(t,cmp.q(),lo,fixed(a),nullptr,cmp.reverse);
                    prior[j]=std::move(a);
                }
                if (i) bound[i]=conditional(t,cmp.q(),fixed(row[i-1]),lo,&bound[i],bound[j]);
                ++t.moves;
            }
            if (i) keep.insert(keep.end(),bound[i].clauses.begin(),bound[i].clauses.end());
            // Work backwards from the last minimum. Each old minimum
            // needs one link, independent of how many outputs follow it.
            bound[k-1]=std::move(pair[k-1]);
            if (i+2<k) {
                Order path=std::move(decrease[k-1]);
                for (int j=k-2;j>i;--j) {
                    bound[j]=transitive(t,row[i],row[j],path,pair[j]);
                    if (j>i+1) path=transitive(t,row[i],prior[j],path,decrease[j]);
                }
            }
        }
        // The last selected minimum bounds every unselected row. No
        // comparison between two members of the tail is required.
        for (int j=passes;j<k;++j)
            keep.insert(keep.end(),bound[j].clauses.begin(),bound[j].clauses.end());
        std::vector<bool> retain(t.last()+1);
        for (int i=1;i<=t.m;++i) retain[live[i]]=true;
        // The relabel control has the identical remapped clauses and header.
        if (ordered) for (int id:keep) retain[id]=true;
        Row drop;
        for (int id=1;id<=t.last();++id) if (!retain[id]) drop.push_back(id);
        t.erase(drop);
        for (auto &r:block) for (int l:r) {
            t.decode.push_back(std::abs(l));
            t.decode.push_back(std::abs(link[std::abs(l)].lit));
        }
    }
};

void rewrite(Trace &t,const Index &idx,const std::string &mode,const fs::path &dir,
             int max_passes,int width) {
    const bool adaptive=mode=="adaptive";
    Search search(t,idx);
    Rows group=search.discover(adaptive ? 256 : 64);
    bool slice=false;
    int ir=0;
    if (adaptive) {
        search.fuel=4000000;
        auto alt=Slice(search).discover();
        if (!alt.empty() && (group.size()<3 || alt.size()*alt[0].size()>group.size()*group[0].size())) {
            group.swap(alt);
            slice=true;
        }
        if (group.size()<3) {
            search.fuel=4000000;
            Individualize proposer(search);
            group=proposer.discover();
            ir=proposer.nodes;
            auto log=output(dir/"ir");
            log << ir << ' ' << proposer.scanned << ' ' << proposer.fuel << ' ' << group.size() << '\n';
            slice=false;
        }
    }
    if (group.empty() || (adaptive && group.size()<3)) return;
    if (mode=="lex") group.resize(2);
    int k=int(group.size()), r=int(group.front().size());
    Ranking ranking=adaptive ? rank(search,group) : Ranking{r};
    int w=width ? std::min(r,width) : ranking.width;
    Plan plan;
    int total=0, passes=0;
    search.fuel=16000000;
    // The first pass certifies all star generators. Hence every pair
    // touches the same number of clauses. Still check each used swap.
    int first=0;
    int limit=max_passes ? std::min(max_passes,k-1) : k-1;
    for (int i=0;i<limit;++i) {
        if (adaptive && i) {
            auto next=counts(k,r,w,i+1,0);
            if (int64_t(next.moves)*first>120000 ||
                next.additions+2LL*next.moves*first>450000) break;
        }
        for (int j=i+1;j<k;++j) {
            auto &act=plan[{i,j}];
            if (!search.check(group[i],group[j],act)) return;
            if (i==0 && j==1) first=int(act.ids.size());
            total+=int(act.ids.size());
            if (total>(adaptive?120000:700000)) return;
        }
        ++passes;
    }
    Budget cost=counts(k,r,w,passes,total);
    if (cost.additions>(adaptive?450000:2500000)) return;
    if (adaptive) {
        auto ready=output(dir/"ready");
        ready << k << ' ' << r << ' ' << w << ' ' << passes << ' '
              << ranking.guard << ' ' << ranking.runner << ' ' << ranking.multiplicity
              << ' ' << slice << ' ' << ir << '\n';
        ready.close();
    }
    Compiler(t,plan,group).compile(mode!="relabel",passes,w);
    if (t.moves!=cost.moves || t.last()-t.m!=cost.additions || t.touched!=total ||
        t.vars-t.n!=cost.fresh)
        throw std::logic_error("lex proof accounting");
    auto out=output(dir/"blocks");
    for (auto &row:group) { write_row(out,row); out << '\n'; }
    out.close();
}
} // namespace lex
