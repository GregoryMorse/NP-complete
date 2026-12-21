// Exact Boolean bucket elimination. A zero table entry permits bit zero,
// -1 chooses bit one, and a positive ID excludes both extensions.
#include "atlas.hpp"
#include "stream.hpp"
#include <fstream>
#include <set>
#include <stdexcept>
#include <utility>

namespace atlas {
namespace {
struct Bucket {
    Row later, clauses, children, table;
};
struct Step { int variable, mask, zero, one; };

Row read_order(const char *file,int n) {
    Row order;
    if (!file) return order;
    std::ifstream in(file);
    if (!in) throw std::invalid_argument("cannot read elimination order");
    Row seen(n+1);
    std::string token;
    while (in>>token) {
        size_t used=0;
        int x=std::stoi(token,&used);
        if (used!=token.size() || x<=0 || x>n || seen[x]++)
            throw std::invalid_argument("expected a permutation of the DIMACS variables");
        order.push_back(x);
    }
    if (!in.eof() || int(order.size())!=n)
        throw std::invalid_argument("incomplete elimination order");
    return order;
}

// Complete the remaining neighborhood at each step. The actual fill
// graph, never a claimed width or separator, controls table allocation.
bool plan(const Formula &p,Row &order,std::vector<Bucket> &b,int limit,Stats &st) {
    const bool supplied=!order.empty();
    std::vector<std::set<int>> adj(p.vars+1);
    Row ids, seen(p.vars+1);
    int edges=0;
    for (int id=1;id<=int(p.rows.size());++id) {
        const auto &c=p.rows[id-1];
        Row vars;
        bool taut=false;
        for (int x:c) {
            int v=std::abs(x);
            if (seen[v]==-x) { taut=true; break; }
            if (!seen[v]) vars.push_back(v);
            seen[v]=x;
        }
        for (int v:vars) seen[v]=0;
        if (taut) continue;
        if (int(vars.size())>limit+1) return false;
        ids.push_back(id);
        for (int x:vars) for (int y:vars) if (x<y && adj[x].insert(y).second) {
            adj[y].insert(x);
            if (++edges>1000000) return false;
        }
    }
    std::set<std::pair<int,int>> heap;
    auto key=[&](int x){return std::make_pair(int(adj[x].size()),x);};
    if (!supplied) for (int x=1;x<=p.vars;++x) heap.insert(key(x));
    Row rank(p.vars+1);
    for (int i=0;i<p.vars;++i) {
        if (!supplied) {
            order.push_back(heap.begin()->second);
            heap.erase(heap.begin());
        }
        int x=order[i], d=int(adj[x].size());
        rank[x]=i;
        st.induced=std::max(st.induced,d);
        if (d>limit || (st.cells+=(1<<d))>4000000) return false;
        auto &later=b[x].later;
        later.assign(adj[x].begin(),adj[x].end());
        for (int y:later) {
            if (!supplied) heap.erase(key(y));
            adj[y].erase(x);
            for (int z:later) if (y!=z) adj[y].insert(z);
            if (!supplied) heap.insert(key(y));
        }
    }
    for (int id:ids) {
        const auto &c=p.rows[id-1];
        int x=std::abs(c.front());
        for (int l:c) if (rank[std::abs(l)]<rank[x]) x=std::abs(l);
        b[x].clauses.push_back(id);
    }
    int64_t work=0;
    for (int x:order) {
        auto &bag=b[x];
        if (!bag.later.empty()) {
            int y=*std::min_element(bag.later.begin(),bag.later.end(),
                                    [&](int a,int c){return rank[a]<rank[c];});
            b[y].children.push_back(x);
        }
        // Every child is earlier than its parent. Bound even dense scans.
        int64_t units=bag.clauses.size()+1;
        for (int child:bag.children) units+=b[child].later.size();
        work+=units*(2LL<<bag.later.size());
        if (work>200000000) return false;
    }
    return true;
}

void emit(const Formula &p,const std::vector<Bucket> &b,const std::vector<Step> &steps,
          Emit &out,Stats &st) {
    int m=out.id;
    Row map(steps.size());
    map.back()=1;
    // Slice from the empty clause. Parents always precede their children.
    for (int i=int(steps.size())-1;i>=0;--i) if (map[i]) {
        for (int id:{steps[i].zero,steps[i].one}) if (id>m) map[id-m-1]=1;
    }
    // lrat-check counts unassigned occurrences, including duplicate pivots.
    // Normalize only original clauses actually needed as unit premises.
    Row units(m+1);
    auto unit=[&](int id,int pivot){
        if (id>m) return map[id-m-1];
        if (units[id]) return units[id];
        const Row &c=p.rows[id-1];
        if (std::count(c.begin(),c.end(),pivot)==1) return units[id]=id;
        Row simple=c;
        std::sort(simple.begin(),simple.end());
        simple.erase(std::unique(simple.begin(),simple.end()),simple.end());
        return units[id]=out.add(simple,{id});
    };
    for (size_t i=0;i<steps.size();++i) if (map[i]) {
        const auto &s=steps[i];
        Row clause;
        int mask=s.mask;
        for (int v:b[s.variable].later) {
            clause.push_back(mask&1?-v:v);
            mask>>=1;
        }
        int lo=unit(s.zero,s.variable);
        int hi=s.one<=m?s.one:map[s.one-m-1];
        map[i]=out.add(clause,{lo,hi});
    }
    out.flush();
    st.proof_steps=out.id-m;
}
} // namespace

int width_solve(const Formula &p,int limit,const char *file,Model &answer,
                Stats &st,FILE *proof,bool lrat) {
    if (p.vars>50000 || p.rows.size()>200000) return 0;
    Row order=read_order(file,p.vars);
    Emit out{proof,lrat,int(p.rows.size()),p.vars,{}};
    for (int i=0;i<int(p.rows.size());++i) if (p.rows[i].empty()) {
        st.proof_ready(proof);
        out.add({},{i+1});
        out.flush();
        st.proof_steps=1;
        return 20;
    }
    std::vector<Bucket> b(p.vars+1);
    if (!plan(p,order,b,limit,st)) return 0;
    std::vector<Step> steps;
    Row bit(p.vars+1,-1);
    for (int x:order) {
        auto &bag=b[x];
        int len=1<<bag.later.size(), all=2*len-1;
        bit[x]=0;
        for (int j=0;j<int(bag.later.size());++j) bit[bag.later[j]]=j+1;
        Row reason(2*len);
        for (int id:bag.clauses) {
            int fixed=0, free=all;
            for (int l:p.rows[id-1]) {
                int flag=1<<bit[std::abs(l)];
                free&=~flag;
                if (l<0) fixed|=flag;
            }
            // All extensions of the unique falsifying subassignment.
            for (int sub=free;;sub=(sub-1)&free) {
                reason[sub|fixed]=id;
                if (!sub) break;
            }
        }
        for (int y:bag.children) {
            const auto &child=b[y];
            Row bits;
            for (int v:child.later) {
                if (bit[v]<0) throw std::logic_error("uncovered separator");
                bits.push_back(bit[v]);
            }
            for (int a=0;a<=all;++a) if (!reason[a]) {
                int index=0;
                for (int j=0;j<int(bits.size());++j) index|=((a>>bits[j])&1)<<j;
                if (child.table[index]>0) reason[a]=child.table[index];
            }
        }
        bit[x]=-1;
        for (int v:bag.later) bit[v]=-1;
        bag.table.resize(len);
        for (int a=0;a<len;++a) {
            int lo=reason[2*a], hi=reason[2*a+1];
            if (lo && hi) {
                // Negating the separator clause forces x, then conflict.
                steps.push_back({x,a,lo,hi});
                bag.table[a]=int(p.rows.size()+steps.size());
            } else bag.table[a]=lo?-1:0;
        }
        if (len==1 && bag.table[0]>0) {
            st.proof_ready(proof);
            emit(p,b,steps,out,st);
            return 20;
        }
    }
    answer.assign(p.vars+1,0);
    for (auto it=order.rbegin();it!=order.rend();++it) {
        const auto &bag=b[*it];
        int a=0;
        for (int j=0;j<int(bag.later.size());++j) if (answer[bag.later[j]]>0) a|=1<<j;
        if (bag.table[a]>0) throw std::logic_error("blocked reconstruction");
        answer[*it]=bag.table[a]?1:-1;
    }
    if (!p.accepts(answer)) throw std::logic_error("invalid elimination witness");
    return 10;
}
} // namespace atlas
