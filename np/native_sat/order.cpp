#include "tables.hpp"
#include "input.hpp"

#include <array>
#include <charconv>
#include <stdexcept>
#include <unordered_map>

namespace atlas::tables {
namespace {
// A compressed clause forbids one value for each of two or three XOR
// coordinates. Keep it only when every underlying preimage is forbidden.
struct Premise {
    const Table *table;
    std::array<int,3> bits{};       // 1-based block numbers
    std::array<int,3> forbidden{};  // raw XOR values in block order
    int size=0;
    int id=0;
};
struct Rule { int consequence, premise; };
uint64_t key(int a,int b) {
    return (uint64_t(std::min(a,b))<<32) | unsigned(std::max(a,b));
}
struct Order {
    const Blocks &b;
    std::vector<Premise> premises;
    std::unordered_map<uint64_t,Rule> rules;
    Row flip, origin, seeds;
    Order(const Blocks &b) : b(b), flip(b.vars.size()+1,-1), origin(flip) {}

    bool recover(const Index &index) {
        if (b.vars.size()<3 || b.vars.size()>4096) return false;
        for (const auto &block : b.vars) if (block.size()!=2) return false;
        premises.reserve(index.size());
        rules.reserve(index.size());
        for (const Table &t : index) {
            if (t.vars.size()!=4 && t.vars.size()!=6) return false;
            Premise row{&t};
            int first = __builtin_ctzll(t.bad);
            if (__builtin_popcountll(t.bad)!=(1<<(t.vars.size()/2))) return false;
            for (size_t j=0; j<t.vars.size(); ++j) {
                int v = t.vars[j], a = b.which[v];
                if (b.vars[a][0]!=v) continue;
                auto second = std::find(t.vars.begin(),t.vars.end(),b.vars[a][1]);
                int mask = (1<<j) | (1<<(second-t.vars.begin()));
                int bit = __builtin_parity(unsigned(mask & first));
                for (uint64_t m=t.bad; m; m&=m-1)
                    if (__builtin_parity(unsigned(mask & __builtin_ctzll(m)))!=bit) return false;
                row.bits[row.size]=a+1;
                row.forbidden[row.size++]=bit;
                // Binary exclusions determine a consistent sign convention.
                if (t.vars.size()==4) {
                    if (flip[a+1]!=-1) return false;
                    flip[a+1] = 1-bit;
                }
            }
            premises.push_back(std::move(row));
        }
        if (std::find(flip.begin()+1,flip.end(),-1)!=flip.end()) return false;
        for (int i=0; i<int(premises.size()); ++i) {
            const auto &p = premises[i];
            int neg[3]{}, n=0, head=0;
            for (int j=0; j<p.size; ++j) {
                int a=p.bits[j];
                if (flip[a]^p.forbidden[j]) neg[n++]=a;
                else head=a;
            }
            if (!n && p.size==3) seeds.push_back(i);
            else if (n!=2 ||
                     !rules.emplace(key(neg[0],neg[1]),Rule{head,i}).second)
                return false;
        }
        if (seeds.size()<3 || seeds.size()>80) return false;
        // A candidate predecessor arc composes with every incoming arc of
        // its source. Ambiguity only disqualifies this search strategy.
        for (int v=1; v<int(origin.size()); ++v) {
            for (int r=0; r<int(seeds.size()); ++r) {
                bool match=true;
                for (int y : premises[seeds[r]].bits)
                    if (!rules.count(key(v,y))) { match=false; break; }
                if (!match) continue;
                if (origin[v]>=0) return false;
                origin[v]=r;
            }
            if (origin[v]<0) return false;
        }
        return true;
    }
};

// Derive each lifted premise on demand, retaining original signed DIMACS
// IDs. Only the local gate clauses require RAT. The rest is ordinary RUP.
struct Writer {
    Order &o;
    FILE *out;
    bool lrat;
    int base, id;
    std::vector<std::array<int,8>> defs;
    Writer(Order &o, int vars, int count, FILE *out, bool lrat)
        : o(o), out(out), lrat(lrat), base(vars), id(count), defs(o.flip.size()) {}
    int emit(const Row &clause, const Row &hints) {
        ++id;
        if (out) {
            // The search bounds both the widest row and the longest
            // hint chain by the number of seeds plus a constant.
            char line[2304], *end=line;
            auto put=[&](int x){
                auto r=std::to_chars(end,line+sizeof(line)-1,x);
                if (r.ec!=std::errc{}) throw std::logic_error("order proof line overflow");
                end=r.ptr;
                *end++=' ';
            };
            if (lrat) put(id);
            for (int x : clause) put(x);
            put(0);
            if (lrat) {
                for (int h : hints) put(h);
                put(0);
            }
            end[-1]='\n';
            if (std::fwrite(line,1,end-line,out)!=size_t(end-line))
                throw std::runtime_error("order proof write failed");
        }
        return id;
    }
    void define(int v) {
        auto [a,b] = std::pair{o.b.vars[v-1][0],o.b.vars[v-1][1]};
        Row opposite;
        for (int z : {1,0}) for (int m=z; m<8; m+=2) {
            if (__builtin_parity(unsigned(m))==o.flip[v]) continue;
            int k = emit({z ? -base-v : base+v, m&2 ? -a : a, m&4 ? -b : b},
                         z ? Row{} : opposite);
            defs[v][m]=k;
            if (z) opposite.push_back(-k);
        }
    }
    // For z fixed to its forbidden value, split on a. The definition
    // forces b. The first child's clause forces a in the second child.
    int split(const Premise &p, int j, int mask, Row &clause, Row hints, Row gates) {
        if (j==p.size) {
            hints.insert(hints.end(),gates.begin(),gates.end());
            int old=p.table->ids[mask];
            if (!old) throw std::logic_error("incomplete XOR preimage");
            hints.push_back(old);
            return emit(clause,hints);
        }
        int v=p.bits[j], z=p.forbidden[j]^o.flip[v];
        const Row &pair=o.b.vars[v-1], &vars=p.table->vars;
        auto bit = [&](int x){return 1<<(std::find(vars.begin(),vars.end(),x)-vars.begin());};
        for (int a : {0,1}) {
            int b=p.forbidden[j]^a;
            gates.push_back(defs[v][z+2*a+4*(1-b)]);
            if (!a) clause.push_back(pair[0]);
            int k = split(p,j+1, mask | a*bit(pair[0]) | b*bit(pair[1]),clause,hints,gates);
            if (a) return k;
            clause.pop_back();
            gates.pop_back();
            hints.push_back(k);
        }
        throw std::logic_error("missing branch");
    }
    int lift(int i) {
        auto &p=o.premises[i];
        if (!p.id) {
            Row c;
            for (int j=0; j<p.size; ++j) {
                int v=p.bits[j];
                c.push_back((p.forbidden[j]^o.flip[v]) ? -base-v : base+v);
            }
            p.id=split(p,0,0,c,{},{});
        }
        return p.id;
    }

    bool prove() {
        for (auto &p : o.premises) p.id=0;
        for (int v=1; v<int(o.flip.size()); ++v) define(v);
        Rows incoming;
        Row why;
        for (int i : o.seeds) {
            const auto &bits=o.premises[i].bits;
            incoming.emplace_back(bits.begin(),bits.end());
            why.push_back(lift(i));
        }
        // Eliminate row r. If row i chose v from r, every possible y
        // for r either conflicts with v or forces its own successor t
        // for i. The new row is (old row minus v) union all such t.
        for (int r=0; r<int(incoming.size()); ++r) {
            for (int i=r+1; i<int(incoming.size()); ++i) {
                Row next;
                int v=0;
                for (int x : incoming[i]) {
                    if (o.origin[x]!=r) next.push_back(x);
                    else if (v) return false;
                    else v=x;
                }
                if (!v) continue;
                Row hints{why[i]};
                for (int y : incoming[r]) {
                    auto it=o.rules.find(key(v,y));
                    if (it==o.rules.end()) return false;
                    auto [t,reason]=it->second;
                    if (t) next.push_back(t);
                    hints.push_back(lift(reason));
                }
                hints.push_back(why[r]);
                std::sort(next.begin(),next.end());
                next.erase(std::unique(next.begin(),next.end()),next.end());
                if (next.size()>o.seeds.size() || std::binary_search(next.begin(),next.end(),v))
                    return false;
                for (int y : incoming[r])
                    if (y==v || std::binary_search(next.begin(),next.end(),y)) return false;
                Row c;
                for (int x : next) c.push_back(base+x);
                why[i]=emit(c,hints);
                if (next.empty()) return true;
                incoming[i]=std::move(next);
            }
        }
        return false;
    }
};
} // namespace

bool ordering(int vars, int count, const Index &index, const Blocks &b, Stats &st,
              FILE *proof, bool lrat, const BeginProof &begin) {
    Order order(b);
    if (!order.recover(index)) return false;
    Writer plan(order,vars,count,nullptr,lrat);
    if (!plan.prove()) return false;
    st.order=int(order.seeds.size());
    if (proof) {
        begin();
        Writer replay(order,vars,count,proof,lrat);
        if (!replay.prove() || replay.id!=plan.id) throw std::logic_error("order replay diverged");
        st.proof_steps=replay.id-count;
    }
    return true;
}

// Some encoders put the complete preimage of a clause in consecutive
// rows. Check the arity, variable set and every sign mask in one pass
// over flat storage. On any mismatch the unordered collector still runs.
bool grouped_order(int vars, const Arena &arena, Stats &st, FILE *proof, bool lrat) {
    const int count=int(arena.offsets.size())-1;
    if (count<8 || count>600000 || vars>50000) return false;
    Index index;
    index.reserve(std::min(count/8,75000));
    Row slot(vars+1);
    for (int i=0; i<count;) {
        int n=int(arena.offsets[i+1]-arena.offsets[i])-1;
        if ((n!=4 && n!=6) || index.size()>=75000) return false;
        int runs=1<<(n/2);
        if (runs>count-i) return false;
        Table t;
        t.vars.reserve(n);
        for (int j=0;j<n;++j) t.vars.push_back(std::abs(arena.literals[arena.offsets[i]+j]));
        std::sort(t.vars.begin(),t.vars.end());
        for (int j=0;j<n;++j) slot[t.vars[j]]=1<<j;
        t.ids.resize(1<<n);
        for (int q=0;q<runs;++q,++i) {
            if (int(arena.offsets[i+1]-arena.offsets[i])!=n+1) return false;
            int seen=0, m=0;
            for (int j=0;j<n;++j) {
                int x=arena.literals[arena.offsets[i]+j];
                int bit=slot[std::abs(x)];
                seen |= bit;
                if (x<0) m |= bit;
            }
            if (seen+1!=(1<<n) || t.ids[m]) return false;
            t.ids[m]=i+1;
            t.bad |= uint64_t(1)<<m;
        }
        for (int v : t.vars) slot[v]=0;
        index.push_back(std::move(t));
    }
    Blocks b(vars,index);
    if (!ordering(vars,count,index,b,st,proof,lrat,[&]{st.proof_ready(proof);})) return false;
    ++st.scans;
    st.blocks=int(b.vars.size());
    return true;
}
} // namespace atlas::tables
