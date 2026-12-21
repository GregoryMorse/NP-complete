// A path of residue flags certifies an impossible sum of exact-one rows.
// Each input literal updates only the interval between its extreme rows.
// No one-hot constraints on the residue flags are needed.
#include "barrier.hpp"
#include "stream.hpp"
#include <numeric>
#include <unordered_map>

namespace atlas {
namespace {
uint64_t pair_key(int a,int b) { return Domains::key(std::min(a,b),std::max(a,b)); }
using Pairs=std::unordered_map<uint64_t,int>;

// component already has BFS order. Compare it with degree-ordered BFS
// and DFS using the actual hyperedge spans (not graph bandwidth).
// Reversing any order leaves every span unchanged.
void order_rows(Row &component,const Row &literals,Rows &incident) {
    int n=int(component.size());
    int64_t links=0;
    for (int x:literals) {
        int64_t size=incident[slot(x)].size();
        links+=size*(size-1);
    }
    if (links>32*n || n<5) return;
    Rows adj(n);
    for (int x:literals) {
        const Row &edge=incident[slot(x)];
        for (int i:edge) for (int j:edge) if (i!=j) adj[i].push_back(j);
    }
    for (Row &a:adj) {
        std::sort(a.begin(),a.end());
        a.erase(std::unique(a.begin(),a.end()),a.end());
    }
    for (Row &a:adj) std::stable_sort(a.begin(),a.end(),[&](int i,int j){
        return adj[i].size()<adj[j].size();
    });
    Row best(n),pos(n),used(n);
    std::iota(best.begin(),best.end(),0);
    auto score=[&](const Row &rank) {
        int sum=0;
        for (int x:literals) {
            int lo=n,hi=0;
            for (int i:incident[slot(x)]) {
                lo=std::min(lo,rank[i]);
                hi=std::max(hi,rank[i]);
            }
            sum+=hi-lo;
        }
        return sum;
    };
    int cost=score(best);
    for (int root=0;root<n;++root) for (bool dfs:{false,true}) {
        std::fill(used.begin(),used.end(),0);
        int next=0;
        Row queue{root};
        for (size_t j=0;j<queue.size();) {
            int i=dfs?queue.back():queue[j++];
            if (dfs) queue.pop_back();
            if (used[i]) continue;
            used[i]=1;
            pos[i]=next++;
            if (dfs) queue.insert(queue.end(),adj[i].rbegin(),adj[i].rend());
            else queue.insert(queue.end(),adj[i].begin(),adj[i].end());
        }
        int trial=score(pos);
        if (trial<cost) { best=pos; cost=trial; }
    }
    Row old=component;
    for (int i=0;i<n;++i) component[best[i]]=old[i];
    for (int x:literals) for (int &i:incident[slot(x)]) i=best[i];
}

struct Prefix {
    int bit=0, zero=0;
    Row inputs, back, up, hit;
    // new = old OR x. Under x, old is false by pairwise exclusion.
    struct Link { int back, up, hit, mutex; };
    Link append(Emit &t,int x,const Pairs &pairs) {
        Row hints;
        for (int a:inputs) hints.push_back(pairs.at(pair_key(a,x)));
        hints.push_back(zero);
        hints.insert(hints.end(),back.begin(),back.end());
        int prev=bit;
        int mutex=t.add({-prev,-x},hints);
        bit=++t.vars;
        inputs.push_back(x);
        back.push_back(t.add({-bit,prev,x}));
        up.push_back(t.add({bit,-prev},{-back.back()}));
        hit.push_back(t.add({bit,-x},{-back.back()}));
        return {back.back(),up.back(),hit.back(),mutex};
    }
    int finish(Emit &t,int alo,Row exits) const {
        Row hints;
        for (int i=int(hit.size())-1;i>=0;--i) {
            hints.push_back(hit[i]);
            if (i) hints.push_back(up[i]);
        }
        hints.push_back(alo);
        exits.push_back(bit);
        return t.add(exits,hints);
    }
};

// Flags along a cut. With x=b, a new flag at r is equivalent to
// the previous flag at r-b*shift. Save both directions for local RUP.
struct Cut {
    Row flag, in[2], out[2];
    explicit Cut(int q):flag(q),in{Row(q),Row(q)},out{Row(q),Row(q)} {}
    void rotate(Emit &t,int x,int shift) {
        int q=int(flag.size());
        Row old=flag;
        for (int r=0;r<q;++r) {
            int v=flag[r]=++t.vars;
            int a=old[r], b=old[(r+q-shift)%q];
            int i=in[0][r]=t.add({v,x,-a});
            int j=in[1][r]=t.add({v,-x,-b});
            out[0][r]=t.add({-v,x,a},{-i,-j});
            out[1][r]=t.add({-v,-x,b},{-i,-j});
        }
    }
};

struct Sweep {
    Emit &t;
    const Pairs &pairs;
    int n,q;
    std::vector<Prefix> p;
    std::vector<Cut> cut;
    Rows step;
    int start, target;
    Sweep(Emit &t,const Pairs &pairs,int n,int q):
        t(t),pairs(pairs),n(n),q(q),p(n),cut(n+1,Cut(q)),step(n,Row(2*q)) {
        // Initially all row bits are zero. Only state 0 is reachable.
        Row last(q);
        for (int i=0;i<=n;++i) {
            Row unit(q);
            for (int r=0;r<q;++r) {
                int v=cut[i].flag[r]=++t.vars;
                unit[r]=t.add({r?-v:v});
            }
            if (!i) start=unit[0];
            else {
                Prefix &a=p[i-1];
                a.bit=++t.vars;
                a.zero=t.add({-a.bit});
                for (int r=0;r<q;++r) {
                    int prev=cut[i-1].flag[r];
                    step[i-1][2*r]=t.add({-prev,a.bit,cut[i].flag[r]},{r?last[r]:unit[0]});
                    step[i-1][2*r+1]=t.add({-prev,-a.bit,cut[i].flag[(r+1)%q]},{a.zero});
                }
            }
            last.swap(unit);
        }
        target=last[n%q];
    }

    void update(int x,const Row &rows) {
        int lo=rows.front(), hi=rows.back(), seen=0;
        for (int i=lo;i<=hi;++i) {
            bool touch=seen<int(rows.size()) && rows[seen]==i;
            int before=seen%q;
            Prefix::Link link{};
            if (touch) {
                link=p[i].append(t,x,pairs);
                ++seen;
            }
            if (i<hi) cut[i+1].rotate(t,x,seen%q);
            const auto &a=cut[i], &b=cut[i+1];
            Row next(2*q);
            for (int r=0;r<q;++r) for (int bit:{0,1}) {
                int dst=(r+bit)%q;
                Row clause{-a.flag[r],bit?-p[i].bit:p[i].bit,b.flag[dst]};
                // First prove x -> transition. When x updates this
                // row and bit=0 the guard is already an OR implication.
                int guard=link.hit;
                if (!touch || bit) {
                    Row hints;
                    if (i>lo) hints.push_back(a.out[1][r]);
                    if (touch) hints.push_back(link.mutex);
                    hints.push_back(step[i][2*((r+q-before)%q)+(touch?0:bit)]);
                    if (i<hi) hints.push_back(b.in[1][dst]);
                    clause.push_back(-x);
                    guard=t.add(clause,hints);
                    clause.pop_back();
                }
                // The guard forces x=false under the negated goal.
                Row hints{guard};
                if (i>lo) hints.push_back(a.out[0][r]);
                if (touch) hints.push_back(bit?link.back:link.up);
                hints.push_back(step[i][2*r+bit]);
                if (i<hi) hints.push_back(b.in[0][dst]);
                next[2*r+bit]=t.add(clause,hints);
            }
            step[i].swap(next);
        }
    }

    int finish(const Row &ids,const Rows &exits={},const Row &clause={}) {
        Row hints{start};
        for (int i=0;i<n;++i) {
            hints.push_back(p[i].finish(t,ids[i],exits.empty()?Row{}:exits[i]));
            hints.push_back(step[i][2*(i%q)+1]);
        }
        hints.push_back(target);
        return t.add(clause,hints);
    }
};
} // namespace

bool modular_cover(const Formula &p,Stats &st,FILE *f,bool lrat,
                   const Row *active,const BeginProof &begin) {
    if (p.vars>32000 || p.rows.size()>600000) return false;
    Row candidates;
    int binary=0;
    for (int id=1;id<=int(p.rows.size());++id) {
        int w=int(p.rows[id-1].size());
        if (w==2) ++binary;
        if (!active && w>=3 && w<=256) candidates.push_back(id);
    }
    // A normalized view retains original proof IDs, including replacements.
    // Only the active demand IDs participate in incidence counting.
    if (active) for (int id:*active) {
        size_t w=p.rows.at(id-1).size();
        if (w>=3 && w<=256) candidates.push_back(id);
    }
    if (candidates.size()<3 || candidates.size()>2048 || binary<3) return false;
    // Preselect by incidence before indexing potentially many binary clauses.
    Row freq(2*p.vars+2);
    for (int id:candidates) for (int x:p.rows[id-1]) ++freq[slot(x)];
    auto eligible=[&](int id) {
        const auto &r=p.rows[id-1];
        return std::all_of(r.begin(),r.end(),[&](int x){return freq[slot(x)]>1;});
    };
    if (std::count_if(candidates.begin(),candidates.end(),eligible)<3) return false;
    Pairs pairs;
    pairs.reserve(binary);
    for (int id=1;id<=int(p.rows.size());++id) {
        const Row &r=p.rows[id-1];
        if (r.size()==2) pairs.emplace(pair_key(-r[0],-r[1]),id);
    }
    Rows incident(freq.size());
    Row ids;
    int budget=2000000;
    for (int id:candidates) if (eligible(id)) {
        const Row &r=p.rows[id-1];
        bool ok=true;
        for (int i=0;i<int(r.size()) && ok;++i) for (int j=0;j<i;++j) {
            if (--budget<0) return false;
            if (std::abs(r[i])==std::abs(r[j]) || !pairs.count(pair_key(r[i],r[j]))) {
                ok=false;
                break;
            }
        }
        if (!ok) continue;
        for (int x:r) incident[slot(x)].push_back(id);
        ids.push_back(id);
    }
    Row used(p.rows.size()+1), marked(freq.size()), local(used.size());
    for (int root:ids) if (!used[root]) {
        Row component{root}, literals;
        used[root]=1;
        int divisor=0;
        for (size_t i=0;i<component.size();++i) {
            int id=component[i];
            local[id]=int(i);
            for (int x:p.rows[id-1]) if (!marked[slot(x)]) {
                marked[slot(x)]=1;
                literals.push_back(x);
                const auto &edge=incident[slot(x)];
                divisor=std::gcd(divisor,int(edge.size()));
                for (int other:edge) if (!used[other]) {
                    used[other]=1;
                    component.push_back(other);
                }
            }
        }
        int n=int(component.size()), q=2;
        if (divisor<=1 || n%divisor==0 || n>256) continue;
        while (q<=16 && (divisor%q || !(n%q))) ++q;
        if (q>16) continue;
        for (int x:literals) for (int &r:incident[slot(x)]) r=local[r];
        order_rows(component,literals,incident);
        int64_t work=0;
        for (int x:literals) {
            auto &rows=incident[slot(x)];
            std::sort(rows.begin(),rows.end());
            work+=int64_t(q)*(rows.back()-rows.front()+1);
        }
        if (work>150000) continue;
        st.proof_ready(f);
        if (f && begin) begin();
        Emit t{f,lrat,int(p.rows.size()),p.vars,{}};
        Sweep sweep(t,pairs,n,q);
        for (int x:literals) sweep.update(x,incident[slot(x)]);
        sweep.finish(component);
        t.flush();
        st.modulus=q;
        st.groups=n;
        st.columns=int(literals.size());
        st.proof_steps=t.id-int(p.rows.size());
        return true;
    }
    return false;
}
// Conditional parity certificates for odd components of G - S.
// Every internal edge updates two rows. Under the negated boundary clause
// every row must select internally, which the unshifted final cut forbids.
bool choices::certify_barrier(const Formula &p,const Barrier &b,FILE *f,bool lrat,
                              Stats &st,const BeginProof &begin) {
    const int k=b.slots;
    if (k<0 || k>32 || int(b.components.size())!=k+1 ||
        b.boundary.size()!=b.components.size()) return false;
    Pairs pairs;
    for (int id=1;id<=int(p.rows.size());++id) {
        const auto &c=p.rows[id-1];
        if (c.size()==2) pairs.emplace(pair_key(-c[0],-c[1]),id);
    }

    struct Part { Row ids,literals,clause; Rows exits; };
    std::vector<Part> parts(k+1);
    Rows incident(2*p.vars+2);
    Row boundary(incident.size()),owner(p.vars+1,-1);
    int64_t work=0;
    for (int i=0;i<=k;++i) {
        Part &part=parts[i];
        part.ids=b.components[i];
        int n=int(part.ids.size());
        if (n%2!=1 || int(b.boundary[i].size())!=k) return false;
        part.exits.resize(n);
        for (const auto &group:b.boundary[i]) for (int x:group) {
            if (++boundary[slot(x)]!=1) return false;
            part.clause.push_back(x);
        }
        // Each component has its own internal edges and boundary literals.
        for (int r=0;r<n;++r) {
            const auto &row=p.rows[part.ids[r]-1];
            for (int x:row) {
                int &src=owner[std::abs(x)];
                if (src>=0 && src!=i) return false;
                src=i;
                if (boundary[slot(x)]) {
                    if (++boundary[slot(x)]!=2) return false;
                    part.exits[r].push_back(x);
                } else {
                    auto &v=incident[slot(x)];
                    if (v.empty()) part.literals.push_back(x);
                    v.push_back(r);
                }
            }
            for (int x:row) for (int y:row)
                if (x<y && !pairs.count(pair_key(x,y))) return false;
        }
        for (int x:part.clause) if (boundary[slot(x)]!=2) return false;
        for (int x:part.literals) {
            auto &v=incident[slot(x)];
            if (v.size()!=2 || v[0]==v[1]) return false;
            work+=v[1]-v[0]+1;
        }
        if (work>40000) return false;
    }
    for (int j=0;j<k;++j) for (int i=1;i<=k;++i) for (int r=0;r<i;++r)
        for (int x:b.boundary[i][j]) for (int y:b.boundary[r][j])
            if (!pairs.count(pair_key(x,y))) return false;

    st.proof_ready(f);
    if (f) begin();
    const int first=int(p.rows.size());
    Emit t{f,lrat,first,p.vars,{}};
    Row boundary_ids;
    for (auto &part:parts) {
        if (part.ids.size()==1) boundary_ids.push_back(part.ids.front());
        else {
            Sweep sweep(t,pairs,int(part.ids.size()),2);
            for (int x:part.literals) sweep.update(x,incident[slot(x)]);
            boundary_ids.push_back(sweep.finish(part.ids,part.exits,part.clause));
        }
    }
    st.parity_steps=t.id-first;
    st.barrier=k;
    st.odd=k+1;
    st.groups=k+1;
    if (k) {
        // The slot need not be adjacent to every component. An empty
        // disjunction gets its own fresh false wire. Nonempty cells can
        // contain several original edges to the same cut vertex.
        Rows cells(k+1,Row(k)),back(cells),exclude(k);
        Row alo;
        for (int i=0;i<=k;++i) {
            Row hints;
            for (int j=0;j<k;++j) {
                Disjunction cell;
                cell.define(t,b.boundary[i][j]);
                cells[i][j]=cell.bit;
                back[i][j]=cell.back;
                hints.insert(hints.end(),cell.hits.begin(),cell.hits.end());
            }
            hints.push_back(boundary_ids[i]);
            alo.push_back(t.add(cells[i],hints));
        }
        for (int j=0;j<k;++j) for (int i=1;i<=k;++i) for (int r=0;r<i;++r) {
            Row hints;
            for (int x:b.boundary[i][j]) {
                Row reasons;
                for (int y:b.boundary[r][j]) reasons.push_back(pairs.at(pair_key(x,y)));
                reasons.push_back(back[r][j]);
                hints.push_back(t.add({-x,-cells[r][j]},reasons));
            }
            hints.push_back(back[i][j]);
            exclude[j].push_back(t.add({-cells[i][j],-cells[r][j]},hints));
        }
        certify(t,CertifiedChoices{cells,alo,exclude});
        st.hall=k+1;
        st.columns=k;
    }
    t.flush();
    st.proof_steps=t.id-first;
    return true;
}
} // namespace atlas
