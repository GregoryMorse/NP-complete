// Offline LRAT compiler for a supplied exact-count prefix layout and
// vertex clique partition. Every clause reference is an exact DIMACS lookup.
// Usage: prefix INPUT.cnf NEW.lrat < partition   (n k h, then n group IDs)
#include "input.hpp"
#include "stream.hpp"
#include <iostream>
#include <map>

namespace {
using namespace atlas;
struct Plan {
    int n,k,h;
    Row group;
    Rows members,state;
    std::map<Row,int> index;

    int id(Row c) const {
        std::sort(c.begin(),c.end());
        auto it=index.find(c);
        if (it==index.end()) throw std::invalid_argument("missing premise");
        return it->second;
    }
    int low(int i) const { return std::max(0,k-n+i); }
    bool live(int i,int rank) const { return low(i)<=rank && rank<=std::min(i,k); }

    explicit Plan(Dimacs &src) {
        if (!(std::cin>>n>>k>>h) || n<1 || n>512 || k<3 || k>96 || 2*k>n || h<2 || h>=k ||
            src.clauses>2500000 || src.large) throw std::invalid_argument("shape");
        group.resize(n+1);
        members.resize(h);
        state.resize(n+1);
        int next=n;
        for (int i=1;i<=n;++i) {
            if (!(std::cin>>group[i]) || group[i]<0 || group[i]>=h)
                throw std::invalid_argument("group");
            members[group[i]].push_back(i);
            for (int j=0;j<=std::min(i,k);++j) state[i].push_back(++next);
        }
        if (next>src.vars) throw std::invalid_argument("layout");
        Row row;
        int line=0;
        src.read([&](int x){
            if (x) { row.push_back(x); return; }
            std::sort(row.begin(),row.end());
            index.emplace(row,++line);
            row.clear();
        });
        for (const auto &clique:members) for (int i:clique) for (int j:clique)
            if (i<j) id({-i,-j});
    }

    // One indicator per (rank,group). A selected vertex writes its
    // post-increment rank there. Its converse needs only a graph edge
    // per different writer, never an at-least-one per clique.
    void tag(Emit &out,Rows &y,Rows &mutex,Rows &hit) const {
        Rows read(h+2,Row(n+1));
        for (int r=1;r<=h+1;++r) for (int g=0;g<h;++g) {
            int z=y[r-1][g]=++out.vars;
            for (int i:members[g]) if (live(i,r))
                hit[r][i]=out.add({z,-i,-state[i][r]});
            for (int i:members[g]) {
                Row clause{-z,-i}, hints;
                if (live(i,r)) clause.push_back(state[i][r]);
                for (int j:members[g]) if (hit[r][j]) {
                    hints.push_back(-hit[r][j]);
                    if (i!=j) hints.push_back(id({-i,-j}));
                }
                read[r][i]=out.add(clause,hints);
            }
            // Pivot on the NEW rank. Its only positive occurrences are
            // the guarded writes. Use the other rank's read, then row AMO.
            for (int s=1;s<r;++s) {
                Row hints;
                for (int i:members[g]) if (hit[r][i]) {
                    hints.push_back(-hit[r][i]);
                    hints.push_back(read[s][i]);
                    if (live(i,s)) hints.push_back(id({-state[i][r],-state[i][s]}));
                }
                mutex[g].push_back(out.add({-z,-y[s-1][g]},hints));
            }
        }
    }

    // At the right edge there is no previous state with count i.
    // If input i is false every possible predecessor stays put.
    int diagonal(Emit &out,int i) const {
        int z=state[i][i];
        Row hints;
        for (int j=0;j<i;++j) hints.push_back(id({-z,-state[i][j]}));
        if (i==1) hints.push_back(id({1,state[1][0]}));
        else {
            for (int j=0;j<i;++j) hints.push_back(id({-state[i-1][j],i,state[i][j]}));
            hints.push_back(id(state[i-1]));
        }
        return out.add({-z,i},hints);
    }

    // Missing rank r blocks all states t>=r. The input's final unit
    // supplies the contradiction. A shared flag keeps these lines binary.
    int demand(Emit &out,int r,const Row &y,const Row &hit,const Row &diag) const {
        int d=++out.vars;
        Row wide=y;
        wide.insert(wide.begin(),-d);
        int expand=out.add(wide);
        Row upper;
        for (int z:y) upper.push_back(out.add({d,-z},{-expand}));
        Row prev(k+1);
        for (int i=r;i<=n;++i) {
            Row next(k+1);
            for (int t=r;t<=std::min(i,k);++t) {
                int s=state[i][t];
                if (!live(i,t)) { next[t]=id({-s}); continue; }
                Row hints;
                if (t==i) hints.push_back(diag[i]);
                else {
                    hints.push_back(prev[t]);
                    hints.push_back(id({-s,i,state[i-1][t]}));
                }
                if (t==r) {
                    hints.push_back(upper[group[i]]);
                    hints.push_back(hit[i]);
                } else {
                    hints.push_back(prev[t-1]);
                    hints.push_back(id({-s,-i,state[i-1][t-1]}));
                }
                next[t]=out.add({-s,d},hints);
            }
            prev.swap(next);
        }
        int reached=out.add({d},{id({state[n][k]}),prev[k]});
        return out.add(y,{reached,expand});
    }

    void prove(Emit &out) const {
        Rows y(h+1,Row(h)), mutex(h), hit(h+2,Row(n+1));
        tag(out,y,mutex,hit);
        Row diag(k+1),alo;
        for (int i=1;i<=k;++i) diag[i]=diagonal(out,i);
        for (int r=1;r<=h+1;++r)
            alo.push_back(demand(out,r,y[r-1],hit[r],diag));
        int prefix=out.id;
        certify(out,y,alo,mutex);
        std::cout << prefix << ' ' << out.id << ' ' << out.vars << '\n';
    }
};
}

int main(int argc,char **argv) {
    try {
        if (argc!=3) return 2;
        atlas::Dimacs input(argv[1]);
        Plan plan(input);
        atlas::File f(std::fopen(argv[2],"wbx"),std::fclose);
        if (!f) throw std::runtime_error("new proof required");
        atlas::Emit out{f.get(),true,input.clauses,input.vars,{}};
        plan.prove(out);
        if (std::fclose(f.release())) throw std::runtime_error("close failed");
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
