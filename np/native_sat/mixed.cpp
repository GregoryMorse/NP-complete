// Model search for Boolean puzzles mixing parity constraints and choices.
// Incremental GF(2) pivots persist across a branch. No proof publication:
// a failed or exhausted branch means UNKNOWN to the caller.
#include "atlas.hpp"
#include <array>
#include <map>
#include <set>

namespace atlas {
namespace {
struct Puzzle {
    const Formula &p;
    struct Eq { Row vars; bool rhs=false; };
    std::vector<Eq> basis;
    Row pivots;
    Model value;
    Row assigned;
    Rows side;
    int fuel=3000000, nodes=0, linear=0;
    struct Limit {};
    explicit Puzzle(const Formula &p):p(p),basis(p.vars+1),value(p.vars+1) {}

    void spend(int amount) {
        if ((fuel-=amount)<0) throw Limit{};
    }

    bool insert(Eq a) {
        while (!a.vars.empty()) {
            int v=a.vars.back();
            auto &b=basis[v];
            if (b.vars.empty()) {
                pivots.push_back(v);
                b=std::move(a);
                return true;
            }
            spend(int(a.vars.size()+b.vars.size()));
            Row residual;
            std::set_symmetric_difference(a.vars.begin(),a.vars.end(),
                    b.vars.begin(),b.vars.end(),std::back_inserter(residual));
            a.vars.swap(residual);
            a.rhs^=b.rhs;
        }
        return !a.rhs;
    }

    bool fix(int l) {
        int v=std::abs(l), sign=l>0?1:-1;
        if (value[v]) return value[v]==sign;
        if (!insert({{v},l>0})) return false;
        assigned.push_back(v);
        value[v]=int8_t(sign);
        return true;
    }

    bool lift() {
        using Triple=std::array<int,3>;
        std::map<Triple,unsigned> tables;
        for (auto r:p.rows) {
            if (r.empty() || r.size()>3) return false;
            if (r.size()==1) { if (!fix(r.front())) return false; continue; }
            if (r.size()==2) { side.push_back(r); continue; }
            std::sort(r.begin(),r.end(),[](int a,int b){return std::abs(a)<std::abs(b);});
            Triple key{};
            int mask=0;
            for (int j=0;j<3;++j) {
                key[j]=std::abs(r[j]);
                if (r[j]<0) mask|=1<<j;
                if (j && key[j]==key[j-1]) return false;
            }
            tables[key]|=1u<<mask;
        }
        for (auto &[key,bad]:tables) {
            if (bad==0x69 || bad==0x96) {
                if (!insert({Row(key.begin(),key.end()),bad==0x69})) return false;
                ++linear;
            } else for (int i=0;i<8;++i) if ((bad>>i)&1) {
                Row c;
                for (int j=0;j<3;++j) c.push_back((i>>j)&1?-key[j]:key[j]);
                side.push_back(std::move(c));
            }
        }
        return linear>=2 && !side.empty();
    }

    // Expand each pivot into free coordinates, exposing every constant
    // affine form. Free coordinates set to false give a trial completion.
    bool complete(Model &candidate) {
        std::vector<Eq> expression(p.vars+1);
        for (int i=1;i<=p.vars;++i) {
            auto &a=expression[i];
            const auto &b=basis[i];
            if (b.vars.empty()) a.vars.push_back(i);
            else {
                a.rhs=b.rhs;
                for (int j:b.vars) if (j!=i) {
                    const auto &term=expression[j];
                    spend(1+int(a.vars.size()+term.vars.size()));
                    Row next;
                    std::set_symmetric_difference(a.vars.begin(),a.vars.end(),
                            term.vars.begin(),term.vars.end(),std::back_inserter(next));
                    a.vars.swap(next);
                    a.rhs^=term.rhs;
                }
            }
            candidate[i]=a.rhs?1:-1;
            if (a.vars.empty() && !value[i]) {
                assigned.push_back(i);
                value[i]=candidate[i];
            }
        }
        return p.accepts(candidate);
    }

    bool search(int depth,Model &answer) {
        if (++nodes>511 || depth>32) throw Limit{};
        int pick=0;
        for (;;) {
            spend(p.vars+int(p.rows.size()));
            if (complete(answer)) return true;
            auto before=assigned.size();
            Row score(p.vars+1);
            std::set<std::pair<int,int>> pairs;
            for (const auto &r:side) {
                Row remaining;
                bool sat=false;
                for (int l:r) {
                    int sign=value[std::abs(l)];
                    if (!sign) remaining.push_back(l);
                    else if ((l>0)==(sign>0)) { sat=true; break; }
                }
                if (sat) continue;
                if (remaining.empty()) return false;
                if (remaining.size()==1) {
                    if (!fix(remaining[0])) return false;
                } else {
                    for (int l:remaining) score[std::abs(l)]+=remaining.size()==2?3:1;
                    if (remaining.size()!=2) continue;
                    int a=remaining[0], b=remaining[1];
                    if (std::abs(a)>std::abs(b)) std::swap(a,b);
                    if (std::abs(a)==std::abs(b)) continue;
                    if (pairs.count({-a,-b}) &&
                        !insert({{std::abs(a),std::abs(b)},(a<0)==(b<0)})) return false;
                    pairs.emplace(a,b);
                }
            }
            if (before!=assigned.size()) continue;
            if (complete(answer)) return true;
            if (before!=assigned.size()) continue;
            pick=int(std::max_element(score.begin(),score.end())-score.begin());
            break;
        }
        if (!pick) return false;
        size_t a=assigned.size(), b=pivots.size();
        for (int l:{pick,-pick}) {
            if (fix(l) && search(depth+1,answer)) return true;
            while (assigned.size()>a) { value[assigned.back()]=0; assigned.pop_back(); }
            while (pivots.size()>b) { basis[pivots.back()]={}; pivots.pop_back(); }
        }
        return false;
    }
};
} // namespace

bool mixed_model(const Formula &p,Model &m,Stats &st) {
    if (p.vars>4096 || p.rows.size()>25000 || p.rows.size()<9) return false;
    Puzzle puzzle(p);
    Model trial(p.vars+1);
    try {
        if (!puzzle.lift() || !puzzle.search(0,trial)) return false;
    } catch (const Puzzle::Limit &) { return false; }
    st.mixed=puzzle.linear;
    st.nodes=puzzle.nodes;
    m.swap(trial);
    return true;
}
} // namespace atlas
