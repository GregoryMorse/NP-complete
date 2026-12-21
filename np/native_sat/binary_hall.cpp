// Binary all-different -> certified Hall rectangle. Discovery uses only
// incidences. Validate every bit pattern and every pair before writing.
#include "stream.hpp"
#include <array>
#include <map>
#include <numeric>
#include <stdexcept>

namespace atlas {
namespace {
constexpr int max_bits=16, max_slots=64, max_steps=1150000;
using Pair=std::pair<int,int>;
int slot_of(int x) { return 2*std::abs(x)+(x<0); }
int literal(int x,int value) { return value ? x : -x; }

// An OR of difference witnesses. Each signed witness d has two input
// implications d -> (x != y), with possibly complemented data bits.
struct Diff { int x,y,lo,hi; };
struct Edge {
    int disjunction=0;
    Row bits;
    std::vector<Diff> diff;
};

std::vector<Edge> differences(const Formula &p,int width) {
    // Index signed ternaries by the literal carrying the implication.
    using Entry=std::array<int,3>;
    std::vector<std::vector<Entry>> index(2*p.vars+2);
    for (int i=0;i<int(p.rows.size());++i) {
        const auto &c=p.rows[i];
        if (c.size()!=3) continue;
        for (int j=0;j<3;++j) {
            int x=c[(j+1)%3],y=c[(j+2)%3];
            if (std::abs(x)>std::abs(y)) std::swap(x,y);
            if (std::abs(x)==std::abs(y) || std::abs(x)==std::abs(c[j]) ||
                std::abs(y)==std::abs(c[j])) continue;
            index[slot_of(-c[j])].push_back({x,y,i+1});
        }
    }
    std::vector<Edge> edges;
    for (int i=0;i<int(p.rows.size());++i) {
        const auto &row=p.rows[i];
        if (int(row.size())!=width) continue;
        Edge e;
        e.disjunction=i+1;
        for (int d:row) {
            const auto &v=index[slot_of(d)];
            if (v.size()>8) break;
            bool found=false;
            for (auto [x,y,a]:v) if (x>0 && !found)
                for (auto [u,w,b]:v) if (x==-u && y==-w) {
                    e.diff.push_back({x,y,a,b});
                    e.bits.push_back(x);
                    e.bits.push_back(std::abs(y));
                    found=true;
                    break;
                }
            if (!found) break;
        }
        if (int(e.diff.size())!=width) continue;
        std::sort(e.bits.begin(),e.bits.end());
        if (std::adjacent_find(e.bits.begin(),e.bits.end())==e.bits.end())
            edges.push_back(std::move(e));
    }
    return edges;
}

struct Ban { int mask,value,id; };
struct Node {
    int children[2]={0,0}; // negative = input ID ruling out this branch
    int wire=0, back=0, cover=0;
    Row walk;
};

struct Domain {
    Row bits,values;
    std::vector<Ban> bans;
    std::vector<Node> nodes;
    std::map<int,int> leaves;
    int definitions=0, internal=0;

    // The mask uses local bit order. Stop immediately at a forbidden
    // prefix, even if a clause mentions only some earlier positions.
    int grow(int depth,int value,int &fuel) {
        int mask=(1<<depth)-1;
        if ((fuel-=int(bans.size())+1)<0) return 0;
        for (auto b:bans)
            if ((b.mask&mask)==b.mask && (b.mask&value)==b.value) return -b.id;
        nodes.emplace_back();
        int id=int(nodes.size())-1;
        if (depth) definitions+=depth==1?2:3;
        if (depth==int(bits.size())) {
            values.push_back(value);
            leaves[value]=id;
            if (int(values.size())>max_slots) return 0;
        } else {
            ++internal;
            for (int v:{0,1}) {
                int child=grow(depth+1,value|(v<<depth),fuel);
                if (!child) return 0;
                nodes[id].children[v]=child;
            }
        }
        return id;
    }

    bool build(int &fuel) {
        nodes.emplace_back(); // 0 is a failed build
        return grow(0,0,fuel)>0 && !values.empty();
    }
    const Node &leaf(int value) const { return nodes.at(leaves.at(value)); }

    // One cached path proves each leaf's bit values. A cover states that
    // an active prefix reaches at least one of its surviving leaves.
    Row emit(Emit &t,int id=1,int depth=0) {
        auto &p=nodes[id];
        if (depth==int(bits.size())) return {p.wire};
        Row goal, hints;
        if (p.children[0]<0 || p.children[1]<0) hints=p.walk;
        for (int v:{0,1}) {
            int child=p.children[v];
            if (child<0) { hints.push_back(-child); continue; }
            auto &c=nodes[child];
            int x=literal(bits[depth],v), z=c.wire=++t.vars;
            int a=t.add({-z,x});
            c.walk.push_back(a);
            if (depth) {
                int b=t.add({-z,p.wire});
                c.walk.push_back(b);
                c.walk.insert(c.walk.end(),p.walk.begin(),p.walk.end());
                c.back=t.add({z,-x,-p.wire},{-a,-b});
            } else c.back=t.add({z,-x},{-a});
            auto leaves_below=emit(t,child,depth+1);
            goal.insert(goal.end(),leaves_below.begin(),leaves_below.end());
            if (c.cover) hints.push_back(c.cover);
            hints.push_back(c.back);
        }
        Row clause=goal;
        if (depth) clause.push_back(-p.wire);
        p.cover=t.add(clause,hints);
        return goal;
    }
};

// A cell pair is forbidden either by an explicit input clause or by
// forcing every witness in one difference disjunction false.
struct Relation {
    const Edge *edge=nullptr;
    std::map<int,Pair> direct; // first point -> (second point, clause)
};

struct Decoder {
    const Formula &p;
    const int b;
    const bool xor_mode;
    Row owner,pos;
    std::vector<Domain> rows;
    std::map<Pair,Relation> pairs;
    int k=0;
    Rows aligned;

    Decoder(const Formula &p,int b,bool diff)
        :p(p),b(b),xor_mode(diff),owner(p.vars+1,-1),pos(p.vars+1) {}

    bool partition(const std::vector<Edge> &edges) {
        // Bits in one row occur in exactly the same pair scopes. This
        // survives renaming, phase changes and clause/literal shuffling.
        Rows occurrences(p.vars+1);
        for (int i=0;i<int(edges.size());++i)
            for (int x:edges[i].bits) occurrences[x].push_back(i);
        std::map<Row,Row> blocks;
        for (int x=1;x<=p.vars;++x) if (!occurrences[x].empty())
            blocks[occurrences[x]].push_back(x);
        // With just one pair of rows, incidence alone gives no partition.
        // Try the natural split. All later validation still applies.
        if (blocks.size()==1 && int(blocks.begin()->second.size())==2*b) {
            Row &all=blocks.begin()->second;
            blocks[{}]=Row(all.begin()+b,all.end());
            all.resize(b);
        }
        if (blocks.size()<2 || blocks.size()>128) return false;
        for (auto &[key,bits]:blocks) {
            if (int(bits.size())!=b) return false;
            for (int j=0;j<b;++j) { owner[bits[j]]=int(rows.size()); pos[bits[j]]=j; }
            rows.emplace_back();
            rows.back().bits=std::move(bits);
        }
        for (const auto &e:edges) {
            int i=owner[e.bits.front()],j=i;
            for (int x:e.bits) if (owner[x]!=i) { j=owner[x]; break; }
            if (j==i) return false;
            if (j<i) std::swap(i,j);
            for (int x:e.bits) if (owner[x]!=i && owner[x]!=j) return false;
            auto &rel=pairs[{i,j}];
            if (xor_mode) {
                for (int d:p.rows[e.disjunction-1]) if (owner[std::abs(d)]>=0) return false;
                for (auto d:e.diff) if (owner[d.x]==owner[std::abs(d.y)]) return false;
                rel.edge=&e;
            } else {
                int first=0,second=0;
                for (int x:p.rows[e.disjunction-1]) if (x<0)
                    (owner[-x]==i?first:second)|=1<<pos[-x];
                auto [it,ok]=rel.direct.emplace(first,Pair{second,e.disjunction});
                if (!ok && it->second.first!=second) return false;
            }
        }
        return true;
    }

    bool domains() {
        for (int i=0;i<int(p.rows.size());++i) {
            const auto &c=p.rows[i];
            if (c.empty() || int(c.size())>b) continue;
            int r=owner[std::abs(c.front())];
            if (r<0) continue;
            int mask=0,value=0;
            for (int x:c) {
                int v=std::abs(x), bit=1<<pos[v];
                if (owner[v]!=r || (mask&bit)) { mask=0; break; }
                mask|=bit;
                if (x<0) value|=bit;
            }
            if (mask) rows[r].bans.push_back({mask,value,i+1});
        }
        int fuel=12000000;
        for (auto &row:rows) {
            if (!row.build(fuel)) return false;
            if (!k) k=int(row.values.size());
            if (int(row.values.size())!=k) return false;
        }
        return k<int(rows.size());
    }

    int map_value(const Relation &rel,int i,int value) const {
        if (!rel.edge) {
            auto it=rel.direct.find(value);
            return it==rel.direct.end() ? -1 : it->second.first;
        }
        int result=0;
        for (auto d:rel.edge->diff) {
            int x=d.x,y=std::abs(d.y);
            if (owner[x]!=i) std::swap(x,y);
            int bit=((value>>pos[x])&1)^(d.y<0);
            result|=bit<<pos[y];
        }
        return result;
    }

    bool align() {
        aligned.push_back(rows[0].values);
        for (int j=1;j<=k;++j) {
            Row points;
            for (int i=0;i<j;++i) {
                auto it=pairs.find({i,j});
                if (it==pairs.end()) return false;
                for (int s=0;s<k;++s) {
                    int target=map_value(it->second,i,aligned[i][s]);
                    if (!i) points.push_back(target);
                    else if (target!=points[s]) return false;
                }
            }
            Row legal=rows[j].values, check=points;
            std::sort(legal.begin(),legal.end());
            std::sort(check.begin(),check.end());
            if (check!=legal) return false;
            aligned.push_back(std::move(points));
        }
        return true;
    }

    bool prove(FILE *proof,bool lrat,Stats &st) {
        int decoder=0;
        for (int i=0;i<=k;++i) decoder+=rows[i].definitions+rows[i].internal;
        int mutex=k*k*(k+1)/2;
        int tail=(11*k*k*k-6*k*k-2*k)/3;
        if (decoder+mutex+tail>max_steps) return false;
        st.bit_width=b;
        st.differences=xor_mode;
        st.groups=st.hall=k+1;
        st.columns=k;
        st.decoder=decoder;
        st.mutexes=mutex;
        int base=int(p.rows.size());
        st.proof_ready(proof);
        Emit t{proof,lrat,base,p.vars,{}};
        Rows cells(k+1), exclusions(k);
        Row alo;
        for (int i=0;i<=k;++i) {
            rows[i].emit(t);
            alo.push_back(rows[i].nodes[1].cover);
            for (int v:aligned[i]) cells[i].push_back(rows[i].leaf(v).wire);
        }
        if (t.id-base!=decoder) throw std::logic_error("decoder count mismatch");
        for (int j=1;j<=k;++j) for (int i=0;i<j;++i) {
            const auto &rel=pairs.at({i,j});
            for (int s=0;s<k;++s) {
                int a=aligned[i][s], c=aligned[j][s];
                auto &left=rows[i].leaf(a), &right=rows[j].leaf(c);
                Row hints=left.walk;
                hints.insert(hints.end(),right.walk.begin(),right.walk.end());
                if (rel.edge) {
                    for (auto d:rel.edge->diff) {
                        int v=owner[d.x]==i?a:c;
                        hints.push_back((v>>pos[d.x])&1 ? d.hi : d.lo);
                    }
                    hints.push_back(rel.edge->disjunction);
                } else hints.push_back(rel.direct.at(a).second);
                exclusions[s].push_back(t.add({-left.wire,-right.wire},hints));
            }
        }
        certify(t,CertifiedChoices{cells,alo,exclusions});
        st.proof_steps=t.id-base;
        st.bit_fresh=t.vars-p.vars;
        if (st.proof_steps!=decoder+mutex+tail) throw std::logic_error("Hall count mismatch");
        return true;
    }
};

bool recognize(const Formula &p,const std::vector<Edge> &edges,int b,bool diff,
               Stats &st,FILE *proof,bool lrat) {
    if (edges.empty()) return false;
    Decoder d(p,b,diff);
    return d.partition(edges) && d.domains() && d.align() && d.prove(proof,lrat,st);
}

// Large direct encodings need only a small complete conflict subgraph.
// Incidence classes and edge counts merely propose a candidate. The same
// decoder as for a complete rectangle validates every actual exclusion.
bool sparse_direct(const Formula &p,int b,Stats &st,FILE *proof,bool lrat) {
    if (b<2 || b>6 || p.vars>20000 || p.rows.size()>450000) return false;
    const int k=1<<b;
    if (p.rows.size()%k || p.rows.size()<size_t(k*k*(k+1)/2)) return false;
    Rows occ(p.vars+1);
    for (int i=0;i<int(p.rows.size());++i)
        for (int x:p.rows[i]) occ[std::abs(x)].push_back(i);
    std::map<Row,Row> blocks;
    for (int x=1;x<=p.vars;++x) if (int(occ[x].size())>=k*k)
        blocks[std::move(occ[x])].push_back(x);
    Row label(p.vars+1,-1);
    int n=0;
    for (const auto &block:blocks) if (int(block.second.size())==b) {
        for (int x:block.second) label[x]=n;
        ++n;
    }
    if (n<=k || n>4096) return false;
    std::map<Pair,Row> candidates;
    for (int i=0;i<int(p.rows.size());++i) {
        int u=-1,v=-1;
        bool ok=true;
        for (int x:p.rows[i]) {
            int t=label[std::abs(x)];
            if (t<0) { ok=false; break; }
            if (u<0) u=t;
            else if (t!=u) {
                if (v>=0 && t!=v) { ok=false; break; }
                v=t;
            }
        }
        if (ok && v>=0) candidates[std::minmax(u,v)].push_back(i);
    }
    Rows adj(n);
    std::vector<std::vector<bool>> edge(n,std::vector<bool>(n));
    for (const auto &[pair,ids]:candidates) if (int(ids.size())==k) {
        auto [a,c]=pair;
        adj[a].push_back(c);
        adj[c].push_back(a);
        edge[a][c]=edge[c][a]=true;
    }
    int fuel=12000000, attempts=0;
    for (int root=0;root<n;++root) {
        Row rem=adj[root], clique{root};
        while (int(clique.size())<=k && rem.size()+clique.size()>size_t(k)) {
            if ((fuel-=int(rem.size()*rem.size()))<0) return false;
            int best=-1, degree=-1;
            for (int x:rem) {
                int score=0;
                for (int y:rem) score+=edge[x][y];
                if (score>degree) { degree=score; best=x; }
            }
            clique.push_back(best);
            rem.erase(std::remove_if(rem.begin(),rem.end(),
                      [&](int x){return !edge[best][x];}),rem.end());
        }
        if (int(clique.size())<=k) continue;
        if (++attempts>8) return false;
        std::vector<Edge> core;
        for (int u:clique) for (int v:clique) if (u<v)
            for (int i:candidates.at({u,v})) {
                Row bits=p.rows[i];
                for (int &x:bits) x=std::abs(x);
                std::sort(bits.begin(),bits.end());
                if (std::adjacent_find(bits.begin(),bits.end())!=bits.end()) return false;
                core.push_back({i+1,std::move(bits),{}});
            }
        if (recognize(p,core,b,false,st,proof,lrat)) return true;
    }
    return false;
}
} // namespace

bool binary_hall(const Formula &p,Stats &st,FILE *proof,bool lrat) {
    if (p.vars<2 || p.vars>50000 || p.rows.size()<3 || p.rows.size()>450000) return false;
    std::array<int,2*max_bits+1> count{};
    int width=0;
    for (const auto &c:p.rows) {
        if (c.empty() || c.size()>2*max_bits) return false;
        int w=int(c.size());
        width=std::max(width,w);
        ++count[w];
    }
    int b=width/2;
    if (width%2==0 && count[width]==int(p.rows.size()) && p.vars>(1<<std::min(6,b))*b &&
        sparse_direct(p,b,st,proof,lrat)) return true;
    if (p.rows.size()>250000) return false;
    if (width%2==0 && p.vars<=128*b && count[width]>0) {
        bool direct=true;
        for (int w=b+1;w<width;++w) if (count[w]) direct=false;
        if (direct) {
            std::vector<Edge> edges;
            for (int i=0;i<int(p.rows.size());++i) if (int(p.rows[i].size())==width) {
                Row bits=p.rows[i];
                for (int &x:bits) x=std::abs(x);
                std::sort(bits.begin(),bits.end());
                if (std::adjacent_find(bits.begin(),bits.end())!=bits.end()) return false;
                edges.push_back({i+1,std::move(bits),{}});
            }
            if (recognize(p,edges,b,false,st,proof,lrat)) return true;
        }
    }
    // A standalone witness encoding needs two implications per bit
    // and pair. Avoid allocating the ternary index on unrelated shapes.
    // Domain clauses can far outnumber witnesses. Bound the index itself
    // instead of requiring a minimum fraction of ternaries.
    if (width<3 || width>max_bits || count[3]<4 || count[3]>160000 ||
        (width==3 && p.rows.size()>8192)) return false;
    for (int w=width;w>=(width==3?2:width);--w) {
        if (!count[w] || count[3]<2*w) continue;
        if (recognize(p,differences(p,w),w,true,st,proof,lrat)) return true;
    }
    return false;
}
} // namespace atlas
