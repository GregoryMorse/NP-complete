#include "atlas.hpp"

#include <charconv>
#include <climits>
#include <map>
#include <stdexcept>

namespace atlas {
namespace {
using Context = std::initializer_list<const Row *>;

// The only nontrivial RAT resolvents here need two old columns and the
// definitions for the current column. Replaying only that slice avoids
// searching through every earlier rectangle for every LRAT hint.
class HallTrace {
    const Formula &p;
    FILE *out;
    Stats &st;
    int first;
    Rows added;
    Model values;
    Row trail, hints;
    std::vector<char> buffer;
    size_t used = 0;
    int false_unit = 0;

    const Row &clause(int id) const {
        return id <= first ? p.rows[id-1] : added.at(id-first-1);
    }
    void assign(int l) {
        values[std::abs(l)] = l > 0 ? 1 : -1;
        trail.push_back(std::abs(l));
    }
    bool assume(int l) {
        int value = values[std::abs(l)];
        if (!value) assign(l);
        return !value || value == (l > 0 ? 1 : -1);
    }
    bool step(int id) {
        int unit = 0;
        for (int l : clause(id)) {
            int value = values[std::abs(l)];
            if (value == (l > 0 ? 1 : -1)) return false;
            if (value) continue;
            if (unit) return false;
            unit = l;
        }
        hints.push_back(id);
        if (!unit) return true;
        assign(unit);
        return false;
    }
    void explain(const Row &goal, int opposite, Context context) {
        for (int v : trail) values[v] = 0;
        trail.clear();
        for (int l : goal) if (!assume(-l)) return;
        if (opposite) {
            // The first literal is the extension pivot on both clauses.
            const auto &c = clause(opposite);
            if (c.front() != -goal.front()) throw std::logic_error("wrong RAT pivot");
            for (size_t j = 1; j < c.size(); ++j) if (!assume(-c[j])) return;
        }
        if (false_unit && step(false_unit)) return;
        size_t prior;
        do {
            prior = trail.size();
            for (const Row *slice : context)
                for (int id : *slice) if (step(id)) return;
        } while (trail.size() != prior);
        throw std::logic_error("missing Hall propagation reason");
    }
    void number(int n) {
        if (used + 16 > buffer.size()) flush();
        auto end = std::to_chars(buffer.data()+used,buffer.data()+used+12,n).ptr;
        *end++ = ' ';
        used = size_t(end-buffer.data());
    }
    int emit(const Row &c) {
        int id = first + ++st.proof_steps;
        if (lrat) number(id);
        for (int l : c) number(l);
        number(0);
        if (lrat) {
            for (int h : hints) number(h);
            number(0);
            added.push_back(c);
        }
        buffer[used-1] = '\n';
        hints.clear();
        return id;
    }

public:
    bool lrat;
    HallTrace(const Formula &p, FILE *out, bool lrat, Stats &st, int bound)
        : p(p), out(out), st(st), first(int(p.rows.size())), values(bound+1),
          buffer(65536), lrat(lrat) {}
    void flush() {
        if (used && std::fwrite(buffer.data(),1,used,out) != used)
            throw std::runtime_error("Hall proof write failed");
        used = 0;
    }
    void fix_false(int v) { false_unit = emit({-v}); }
    int rat(Row c, const Row &opposites = {}, Context context = {}) {
        if (lrat) for (int id : opposites) {
            hints.push_back(-id);
            explain(c,id,context);
        }
        return emit(c);
    }
    int rup(const Row &c, Context context) {
        if (lrat) explain(c,0,context);
        return emit(c);
    }
};

// Select original premise IDs by literal, independent of input row ordering.
void premises(const Formula &p, const Rows &x, Rows &amo, Rows &at_least) {
    Row column(2*p.vars+2,-1), row(column);
    auto slot = [](int v){return 2*std::abs(v)+(v<0);};
    Row size(x.size());
    for (size_t i = 0; i < x.size(); ++i)
        for (size_t j = 0; j < x[i].size(); ++j) if (int v = x[i][j]) {
            row[slot(v)] = int(i);
            column[slot(v)] = int(j);
            ++size[i];
        }
    for (int r = 0; r < int(p.rows.size()); ++r) {
        const auto &c = p.rows[r];
        if (c.size() == 2) {
            int j = column[slot(-c[0])];
            if (j >= 0 && j == column[slot(-c[1])] && c[0] != c[1]) amo[j].push_back(r+1);
        }
        if (!c.empty()) {
            int i = row[slot(c.front())];
            if (i < 0 || !at_least[i].empty() || int(c.size()) != size[i]) continue;
            Row expected;
            for (int v : x[i]) if (v) expected.push_back(v);
            if (std::is_permutation(c.begin(),c.end(),expected.begin())) at_least[i].push_back(r+1);
        }
    }
}
} // namespace

// Cook's shrinking rectangle with grouped at-most-one constraints
// (Grosof, Zhang and Heule, arXiv:2207.11284). Missing cells use a fresh
// false variable. Only the original rows and explicit signed column mutexes
// are premises. No within-row exclusivity is required.
void hall_extension(const Formula &p, Rows x, FILE *proof, bool lrat, Stats &st) {
    if (!proof) return;
    int n = int(x.size())-1, fresh = p.vars;
    if (n < 2 || n > 64) throw std::logic_error("unsupported Hall order");
    HallTrace t(p,proof,lrat,st,p.vars+2*n*n*n+1);
    Rows amo(n), at_least(n+1);
    if (lrat) premises(p,x,amo,at_least);
    int zero = 0;
    for (auto &row : x) for (int &v : row) if (!v) {
        if (!zero) { zero = ++fresh; t.fix_false(zero); }
        v = zero;
    }
    for (int k = n; k >= 2; --k) {
        Rows y(k,Row(k-1)), new_amo(k-1), new_rows(k), forward(k);
        for (int j = 0; j < k-1; ++j) {
            Row group, definitions;
            auto &mutex = new_amo[j];
            for (int i = 0; i < k; ++i) {
                int a = x[i][j], b = x[i][k-1], c = x[k][j];
                int v = y[i][j] = ++fresh;
                // v represents a OR (b AND c). The last row only needs
                // the forward direction. Keep v first for RAT.
                Row pos{t.rat({v,-a}),t.rat(b == c ? Row{v,-b} : Row{v,-b,-c})};
                forward[i].insert(forward[i].end(),pos.begin(),pos.end());
                if (i < k-1) {
                    definitions.push_back(t.rat(a == b ? Row{-v,a} : Row{-v,a,b},pos));
                    definitions.push_back(t.rat(a == c ? Row{-v,a} : Row{-v,a,c},pos));
                }
                // The only positive occurrences of v are in pos. Both
                // resolvents propagate to conflict within this slice.
                for (int u : group)
                    mutex.push_back(t.rat({-v,-u},pos,{&amo[j],&amo[k-1],&definitions,&mutex}));
                group.push_back(v);
                if (group.size() == 3 && i+2 < k) {
                    int z = ++fresh;
                    int def = t.rat({-z,group[0],group[1],group[2]});
                    mutex.push_back(def);
                    for (int u : group) mutex.push_back(t.rat({z,-u},{def}));
                    group = {z};
                }
            }
        }
        for (int i = 0; i < k; ++i)
            new_rows[i].push_back(t.rup(y[i],{&forward[i],&at_least[i],&amo[k-1],&at_least[k]}));
        x.swap(y);
        amo.swap(new_amo);
        at_least.swap(new_rows);
    }
    t.rup({},{&at_least[0],&at_least[1],&amo[0]});
    t.flush();
}

// Eliminate one occupied pivot (r,c) at a time. Only neighbors of r
// crossed with neighbors of c need new cells. A preflight caps both fill
// and pair work before taking ownership of a delayed proof stream.
namespace {
struct Pivot { int r,c; Row across,down; };
bool plan_sparse(Rows x, std::vector<Pivot> &plan, int &cells,bool weighted) {
    int n=int(x.size())-1;
    Row live(n+1,1);
    Rows rows(n+1),cols(n);
    auto link=[&](int i,int j) {
        rows[i].push_back(j);
        cols[j].push_back(i);
    };
    for (int i=0;i<=n;++i) for (int j=0;j<n;++j) if (x[i][j]) link(i,j);
    int64_t budget=500000, lookahead=8000000;
    while (true) {
        for (int i=0;i<=n;++i) if (live[i] && rows[i].empty()) return true;
        int r=-1,c=-1,score=INT_MAX;
        for (int i=0;i<=n;++i) for (int j:rows[i]) {
            int fill=(int(rows[i].size())-1)*(int(cols[j].size())-1);
            if (fill>=score) continue;
            // Each new cell competes with the surviving members of its
            // column. Penalize growth of columns that are already dense.
            if (weighted) {
                if ((lookahead-=fill+int(rows[i].size()))<0) return false;
                for (int v:rows[i]) if (v!=j)
                    for (int u:cols[j]) if (!x[u][v]) fill+=int(cols[v].size());
            }
            if (fill<score) { score=fill; r=i; c=j; }
        }
        if (r<0) return false;
        Pivot step{r,c,rows[r],cols[c]};
        auto remove=[](Row &v,int a) {v.erase(std::lower_bound(v.begin(),v.end(),a));};
        remove(step.across,c);
        remove(step.down,r);
        for (int j:step.across) {
            budget-=(4+int(cols[j].size())+int(step.down.size()))*int(step.down.size());
            if (budget<0) return false;
        }
        for (int i:step.down) {
            remove(rows[i],c);
            for (int j:step.across) {
                ++cells;
                if (!x[i][j]) { link(i,j); x[i][j]=1; }
            }
            std::sort(rows[i].begin(),rows[i].end());
        }
        for (int j:step.across) {
            std::sort(cols[j].begin(),cols[j].end());
            remove(cols[j],r);
        }
        rows[r].clear();
        cols[c].clear();
        live[r]=0;
        plan.push_back(std::move(step));
    }
}
} // namespace

bool sparse_hall(const Formula &p, Rows x, FILE *proof, bool lrat,
                 Stats &st, const BeginProof &begin, bool weighted) {
    const int n=int(x.size())-1;
    if (n<1 || n>255) return false;
    int cells=0;
    std::vector<Pivot> plan;
    if (!plan_sparse(x,plan,cells,weighted)) return false;
    st.sparse_cells=cells;
    if (!proof) return true;
    Rows old(n),alo(n+1);
    premises(p,x,old,alo);
    for (const auto &ids : alo) if (ids.empty()) return false;
    auto edge=[](int a,int b){return std::pair{std::min(a,b),std::max(a,b)};};
    std::map<std::pair<int,int>,int> exclusion;
    for (const auto &ids : old) for (int k : ids) {
        const Row &cl=p.rows[k-1];
        exclusion.emplace(edge(-cl[0],-cl[1]),k);
    }
    st.proof_ready(proof);
    begin();
    HallTrace t(p,proof,lrat,st,p.vars+cells);
    int fresh=p.vars;
    for (auto &[r,c,across,down] : plan) {
        Rows forward(n+1);
        for (int j : across) {
            int y=x[r][j];
            Row next(n+1);
            Rows pos(n+1),back(n+1);
            for (int i : down) {
                int a=x[i][j], b=x[i][c], v=next[i]=++fresh;
                // v <-> a OR (b AND y), omitting a if the cell is absent.
                if (a) pos[i].push_back(t.rat({v,-a}));
                pos[i].push_back(t.rat({v,-b,-y}));
                for (int z : {b,y})
                    back[i].push_back(t.rat(a ? Row{-v,a,z} : Row{-v,z},pos[i]));
                forward[i].insert(forward[i].end(),pos[i].begin(),pos[i].end());
            }
            // Only mutexes touching a new literal change. Resolving on
            // that literal uses at most four old mutexes and two definitions.
            for (int i : down) for (int k=0;k<=n;++k) {
                if (k==r || (next[k] && k<=i)) continue;
                int a=x[i][j], b=x[k][j], u=next[k]?next[k]:b;
                if (!u) continue;
                Row ids;
                auto use=[&](int v,int w){
                    if (v && w) ids.push_back(exclusion.at(edge(v,w)));
                };
                use(a,b); use(a,y); use(y,b);
                if (next[k]) use(x[i][c],x[k][c]);
                int v=next[i];
                exclusion[edge(v,u)]=t.rat({-v,-u},pos[i],{&ids,&back[k]});
            }
            for (int i : down) x[i][j]=next[i];
        }
        for (int i : down) {
            Row pivot{exclusion.at(edge(x[i][c],x[r][c]))};
            x[i][c]=0;
            Row goal;
            for (int v : x[i]) if (v) goal.push_back(v);
            int k=t.rup(goal,{&forward[i],&alo[i],&pivot,&alo[r]});
            if (goal.empty()) { t.flush(); return true; }
            alo[i]={k};
        }
        x[r].assign(n,0);
    }
    throw std::logic_error("sparse Hall plan lost its deficit");
}

} // namespace atlas
