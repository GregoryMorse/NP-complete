// Reduce derived choice systems to the existing Hall proof compiler.
// Every derived row and every column mutex has an LRAT prefix. Keep the
// prefix private until propagation and the complete rectangle check pass.
#include "choices.hpp"
#include <numeric>
#include <set>

namespace atlas {
namespace {
using choices::Trace;
using choices::Limit;

bool close(Trace &t,Rows matrix,Stats &st,FILE *proof,bool lrat) {
    int k=int(matrix.size())-1;
    if (k<2 || k>24 || !t.replay()) return false;
    Formula p=t.source;
    p.vars=t.vars;
    for (const auto &step:t.steps) p.rows.push_back(step.clause);
    Row used(p.vars+1);
    std::set<Row> db;
    for (int i=t.offset;i<int(p.rows.size());++i) {
        Row c=p.rows[i];
        std::sort(c.begin(),c.end());
        db.insert(std::move(c));
    }
    for (int i=0;i<=k;++i) {
        if (int(matrix[i].size())!=k) return false;
        Row row;
        for (int j=0;j<k;++j) if (int x=matrix[i][j]) {
            if (x<=t.source.vars || x>p.vars || used[x]++) return false;
            row.push_back(x);
            for (int a=0;a<i;++a) if (int y=matrix[a][j])
                if (!db.count({-std::max(x,y),-std::min(x,y)})) return false;
        }
        std::sort(row.begin(),row.end());
        if (row.size()<2 || !db.count(row)) return false;
    }
    if (proof) {
        t.write(proof,lrat);
        st.proof_steps=0;
        hall_extension(p,std::move(matrix),proof,lrat,st);
        st.proof_steps+=int(t.steps.size());
    }
    st.hall=k+1;
    return true;
}

using Pair=std::pair<int,int>;
Pair key(int x,int y) { return {std::min(x,y),std::max(x,y)}; }

// Selector rows choose vertices. Two selected vertices imply an edge,
// while equal colours imply its negation. Recover the incidence and
// palettes from these implications, without reading variable numbers.
struct Palette {
    const Formula &p;
    const Row &select,&paint;
    int k,n;
    std::map<Pair,int> mutex;
    std::map<Pair,Pair> implies; // input pair -> (consequent, clause)
    std::map<int,Pair> ends;
    Row family,vertex;
    Rows colours;

    Palette(const Formula &p,const Row &a,const Row &b):
        p(p),select(a),paint(b),k(int(a.size())-1),n(int(b.size())),
        family(p.vars+1),vertex(p.vars+1,-1),colours(n) {}

    const Row &row(int id) const { return p.rows[id-1]; }
    bool recover() {
        for (int id:select) for (int l:row(id)) {
            if (family[std::abs(l)]) return false;
            family[std::abs(l)]=-1;
        }
        for (int i=0;i<n;++i) for (int l:row(paint[i])) {
            if (family[std::abs(l)]) return false;
            family[std::abs(l)]=i+1;
        }
        for (int id=1;id<=int(p.rows.size());++id) {
            const auto &r=row(id);
            if (r.size()==2) mutex.emplace(key(-r[0],-r[1]),id);
            if (r.size()!=3) continue;
            for (int i=0;i<3;++i) {
                int g=r[i],a=-r[(i+1)%3],b=-r[(i+2)%3];
                if (family[std::abs(g)]) continue;
                int u=family[std::abs(a)],v=family[std::abs(b)];
                if (!u || !v) continue;
                implies.emplace(key(a,b),Pair{g,id});
                if (u>0 && v>0) ends.emplace(-g,key(u-1,v-1));
            }
        }
        for (int i=0;i<=k;++i) {
            Row seen(n);
            for (int x:row(select[i])) {
                Row count(n);
                for (int y:row(select[(i+1)%(k+1)])) {
                    auto found=implies.find(key(x,y));
                    if (found==implies.end()) continue;
                    auto edge=ends.find(found->second.first);
                    if (edge==ends.end()) continue;
                    ++count[edge->second.first];
                    ++count[edge->second.second];
                }
                int v=int(std::max_element(count.begin(),count.end())-count.begin());
                if (count[v]!=n-1 || seen[v]++) return false;
                vertex[std::abs(x)]=v;
            }
        }
        colours[0]=row(paint[0]);
        for (int v=1;v<n;++v) {
            for (int x:colours[0]) for (int y:row(paint[v])) {
                auto i=implies.find(key(x,y));
                if (i==implies.end()) continue;
                if (ends.at(-i->second.first)==Pair{0,v}) colours[v].push_back(y);
            }
            if (int(colours[v].size())!=k) return false;
        }
        return true;
    }

    struct Product { int x,y,z,first,second; };
    bool certify(Stats &st,FILE *f,bool lrat) {
        Trace t(p);
        Rows hall(k+1,Row(k)), defs=hall;
        std::vector<std::vector<std::vector<Product>>> cells(k+1,
            std::vector<std::vector<Product>>(k));
        for (int i=0;i<=k;++i) {
            Rows force(n);
            for (int h=0;h<k;++h) {
                Row choices,reverse;
                for (int x:row(select[i])) {
                    int y=colours[vertex[std::abs(x)]][h], z=++t.vars;
                    int a=t.add({-z,x}), b=t.add({-z,y});
                    t.add({z,-x,-y},{-a,-b});
                    cells[i][h].push_back({x,y,z,a,b});
                    choices.push_back(z);
                }
                hall[i][h]=t.disjunction(choices,reverse);
                defs[i][h]=reverse[0]-1;
                for (int r=0;r<n;++r) {
                    force[r].push_back(reverse[r]);
                    force[r].push_back(cells[i][h][r].second+1);
                }
            }
            Row hints;
            for (int r=0;r<n;++r) {
                int x=row(select[i])[r];
                Row clause=hall[i];
                clause.push_back(-x);
                force[r].push_back(paint[vertex[std::abs(x)]]);
                hints.push_back(t.add(std::move(clause),std::move(force[r])));
            }
            hints.push_back(select[i]);
            t.add(hall[i],std::move(hints));
            for (int j=0;j<i;++j) for (int h=0;h<k;++h) {
                Row all;
                for (auto a:cells[i][h]) {
                    Row ids;
                    for (auto b:cells[j][h]) {
                        Row why{a.first,b.first};
                        auto direct=mutex.find(key(a.x,b.x));
                        if (direct!=mutex.end()) why.push_back(direct->second);
                        else {
                            auto e=implies.find(key(a.x,b.x)), ne=implies.find(key(a.y,b.y));
                            if (e==implies.end() || ne==implies.end() ||
                                e->second.first!=-ne->second.first) return false;
                            why.insert(why.end(),{a.second,b.second,e->second.second,ne->second.second});
                        }
                        ids.push_back(t.add({-a.z,-b.z},std::move(why)));
                    }
                    ids.push_back(defs[j][h]);
                    all.push_back(t.add({-a.z,-hall[j][h]},std::move(ids)));
                }
                all.push_back(defs[i][h]);
                t.add({-hall[i][h],-hall[j][h]},std::move(all));
            }
        }
        if (!close(t,std::move(hall),st,f,lrat)) return false;
        st.lifted=n;
        return true;
    }
};

bool colour_hall(const Formula &p,Stats &st,FILE *f,bool lrat) {
    Rows by(65);
    for (int i=0;i<int(p.rows.size());++i) {
        int n=int(p.rows[i].size());
        if (n>=3 && n<=64) by[n].push_back(i+1);
    }
    for (int k=3;k<=12;++k) {
        int n=int(by[k].size());
        if (n<=k || n>64 || int(by[n].size())!=k+1 || k*k*(k+1)*n*n>200000) continue;
        Palette a(p,by[n],by[k]);
        if (a.recover() && a.certify(st,f,lrat)) return true;
    }
    return false;
}

// A resource with explicit forbidden (b+1)-tuples can supply b slots.
// Slot t is occupied by x if x is selected and neither this choice nor
// this slot was used earlier. All conditions have direct definition IDs.
struct Resource {
    Row members;
    int capacity=0;
    std::map<Row,int> forbidden;
    struct Slot { int lit,forward,back; Row previous; };
    std::vector<std::vector<Slot>> slots;

    // Assume x true but all its slots false. For each slot one earlier
    // occupant must then exist. Repeated occupants violate a definition.
    // Distinct occupants plus x violate the input cardinality clause.
    int explain(Trace &t,int i,Row &path) {
        Row clause{-members[i]},hints;
        for (auto &s:slots[i]) clause.push_back(s.lit);
        int j=int(path.size()), repeat=0;
        for (int h=0;h<j;++h) {
            clause.push_back(-slots[path[h]][h].lit);
            if (h<j-1 && path[h]==path.back()) repeat=slots[path.back()][j-1].previous[h];
        }
        if (repeat) hints.push_back(repeat);
        else if (j==capacity) {
            Row key{members[i]};
            for (int h=0;h<j;++h) {
                key.push_back(members[path[h]]);
                hints.push_back(slots[path[h]][h].back);
            }
            std::sort(key.begin(),key.end());
            auto found=forbidden.find(key);
            if (found==forbidden.end()) throw Limit{};
            hints.push_back(found->second);
        } else {
            for (int r=0;r<i;++r) {
                path.push_back(r);
                hints.push_back(explain(t,i,path));
                path.pop_back();
            }
            hints.push_back(slots[i][j].forward);
        }
        return t.add(std::move(clause),std::move(hints));
    }

    void allocate(Trace &t,Row &activation,Rows &copies) {
        slots.resize(members.size());
        for (int i=0;i<int(members.size());++i) {
            int x=members[i];
            for (int j=0;j<capacity;++j) {
                int z=++t.vars;
                Row def{z,-x};
                for (auto &u:slots[i]) def.push_back(u.lit);
                for (int r=0;r<i;++r) def.push_back(slots[r][j].lit);
                int id=t.add(std::move(def));
                Slot cell{z,id,t.add({-z,x},{-id}),{}};
                for (auto &u:slots[i]) cell.previous.push_back(t.add({-z,-u.lit},{-id}));
                for (int r=0;r<i;++r) t.add({-z,-slots[r][j].lit},{-id});
                slots[i].push_back(std::move(cell));
                copies[std::abs(x)].push_back(z);
            }
            Row path;
            activation[std::abs(x)]=explain(t,i,path);
        }
    }
};

bool capacities(const Formula &p,Stats &st,FILE *f,bool lrat) {
    if (p.vars>4096 || p.rows.size()>30000) return false;
    Row occurrences(2*p.vars+2);
    for (const auto &cl:p.rows) for (int x:cl) ++occurrences[slot(x)];
    Row demand,parent(p.vars+1),owner(p.vars+1);
    std::iota(parent.begin(),parent.end(),0);
    auto root=[&](int x){
        while (parent[x]!=x) { parent[x]=parent[parent[x]]; x=parent[x]; }
        return x;
    };
    for (int id=1;id<=int(p.rows.size());++id) {
        const auto &cl=p.rows[id-1];
        if (cl.size()<2 || cl.size()>24) continue;
        if (!std::all_of(cl.begin(),cl.end(),[&](int x){
            return occurrences[slot(x)]==1 && occurrences[slot(-x)]>=2;
        })) continue;
        demand.push_back(id);
        for (int x:cl) owner[std::abs(x)]=id;
    }
    if (demand.size()<3 || demand.size()>256) return false;
    std::map<Row,int> clauses;
    for (int id=1;id<=int(p.rows.size());++id) {
        const auto &cl=p.rows[id-1];
        if (cl.size()<2 || cl.size()>4) continue;
        Row vars;
        for (int l:cl) if (owner[std::abs(l)] && occurrences[slot(-l)]==1) vars.push_back(-l);
        if (vars.size()!=cl.size()) continue;
        std::sort(vars.begin(),vars.end());
        if (std::adjacent_find(vars.begin(),vars.end())!=vars.end()) continue;
        for (int x:vars) parent[root(std::abs(x))]=root(std::abs(vars.front()));
        clauses.emplace(vars,id);
    }
    std::map<int,Resource> groups;
    for (int id:demand) {
        std::set<int> seen;
        for (int x:p.rows[id-1]) {
            int g=root(std::abs(x));
            if (!seen.insert(g).second) return false;
            groups[g].members.push_back(x);
        }
    }
    for (const auto &[xs,id]:clauses) {
        Resource &r=groups[root(std::abs(xs[0]))];
        if (r.capacity && r.capacity!=int(xs.size())-1) return false;
        r.capacity=int(xs.size())-1;
        r.forbidden.emplace(xs,id);
    }
    // Expand resources only in the matching graph first. An unsuccessful
    // augmenting path identifies the exact Hall core to certify.
    int count=0;
    std::map<int,int> start;
    for (const auto &[g,r]:groups) {
        if (!r.capacity) return false;
        start[g]=count;
        count+=r.capacity;
    }
    Row mate(count,-1),seen,core;
    std::function<bool(int)> match=[&](int id) {
        core.push_back(id);
        for (int x:p.rows[id-1]) {
            int g=root(std::abs(x));
            for (int j=start[g];j<start[g]+groups[g].capacity;++j) {
                if (seen[j]) continue;
                seen[j]=1;
                if (mate[j]<0 || match(mate[j])) { mate[j]=id; return true; }
            }
        }
        return false;
    };
    for (int id:demand) {
        seen.assign(count,0);
        core.clear();
        if (match(id)) continue;
        int k=int(core.size())-1;
        if (k<2 || k>24) return false;
        Row col(count,-1),activation(p.vars+1);
        Rows copies(p.vars+1),matrix(k+1,Row(k));
        int pos=0,cap=0;
        for (int j=0;j<count;++j) if (seen[j]) col[j]=pos++;
        if (pos!=k) return false;
        Trace t(p);
        for (auto &[g,r]:groups) if (seen[start[g]]) {
            cap=std::max(cap,r.capacity);
            auto &m=r.members;
            m.erase(std::remove_if(m.begin(),m.end(),[&](int l){
                return std::find(core.begin(),core.end(),owner[std::abs(l)])==core.end();
            }),m.end());
            r.allocate(t,activation,copies);
        }
        if (cap<2) return false;
        for (int i=0;i<=k;++i) {
            Row clause,hints;
            for (int l:p.rows[core[i]-1]) {
                int v=std::abs(l), first=start[root(v)];
                for (int j=0;j<int(copies[v].size());++j) {
                    int h=col[first+j];
                    if (h<0) return false;
                    matrix[i][h]=copies[v][j];
                    clause.push_back(copies[v][j]);
                }
                hints.push_back(activation[v]);
            }
            hints.push_back(core[i]);
            t.add(std::move(clause),std::move(hints));
        }
        if (!close(t,std::move(matrix),st,f,lrat)) return false;
        st.capacity=cap;
        return true;
    }
    return false;
}
} // namespace

bool lifted_hall(const Formula &p,Stats &st,FILE *f,bool lrat) {
    if (p.vars>20000 || p.rows.size()>100000) return false;
    try {
        return colour_hall(p,st,f,lrat) || capacities(p,st,f,lrat);
    } catch (const Limit &) { return false; }
}
} // namespace atlas
