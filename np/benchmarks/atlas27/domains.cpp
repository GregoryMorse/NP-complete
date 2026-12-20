// Offline, SAT-only domain search. Never infer UNSAT or alter the frontend.
#include "../../native_sat/input.hpp"
#include <iostream>
#include <random>
using namespace atlas;
int main(int argc,char **argv) {
    if (argc!=4) return 1;
    Dimacs src(argv[1]);
    if (src.vars>10000 || src.clauses>500000) return 1;
    Arena a;
    a.read(src);
    const auto p=a.unpack(src.vars);
    int n=p.vars;
    std::mt19937 rng(std::stoul(argv[2]));
    int limit=std::stoi(argv[3]);
    if (limit<1 || limit>1000000) return 1;
    Rows binary(n+1),domains,cover,inc(n+1);
    Row owner(n+1,-1),locked,units;
    for (auto &c:p.rows) {
        if (c.empty()) return 1;
        if (c.size()==2 && c[0]<0 && c[1]<0) {
            binary[-c[0]].push_back(-c[1]);
            binary[-c[1]].push_back(-c[0]);
        } else if (*std::min_element(c.begin(),c.end())<0) return 1;
    }
    for (auto &b:binary) std::sort(b.begin(),b.end());
    for (auto &c:p.rows) {
        if (c[0]<0) continue;
        if (c.size()==1) {units.push_back(c[0]); continue;}
        bool domain=c.size()>=3 && c.size()<=64;
        for (int x:c) {
            if (!domain) break;
            for (int y:c) if (x!=y &&
                !std::binary_search(binary[x].begin(),binary[x].end(),y)) {
                domain=false;
                break;
            }
        }
        if (domain) {
            for (int x:c) {
                if (owner[x]>=0) return 1;
                owner[x]=int(domains.size());
            }
            domains.push_back(c);
        } else {
            for (int x:c) inc[x].push_back(int(cover.size()));
            cover.push_back(c);
        }
    }
    if (std::count(owner.begin(),owner.end(),-1)!=1) return 1;
    int m=int(domains.size());
    Row selected(m),ban(n+1),score(n+1),hits(cover.size()),stamp(cover.size());
    locked.resize(m);
    for (int x:units) {
        if (locked[owner[x]] && selected[owner[x]]!=x) return 1;
        selected[owner[x]]=x;
        locked[owner[x]]=1;
    }
    auto update=[&](int x,int delta) {
        for (int y:binary[x]) if (owner[x]!=owner[y]) score[y]+=delta;
        for (int i:inc[x]) hits[i]+=delta;
    };
    for (int d=0;d<m;++d) {
        if (!locked[d]) selected[d]=domains[d][rng()%domains[d].size()];
        update(selected[d],1);
    }
    int best=int(p.rows.size()),best_at=0,id=0;
    Row bad,unsat;
    for (int t=0;t<=limit;++t) {
        bad.clear();
        unsat.clear();
        int losses=0;
        for (int d=0;d<m;++d) {
            int k=score[selected[d]];
            losses+=k;
            if (k && !locked[d]) bad.push_back(d);
        }
        for (int i=0;i<int(hits.size());++i) if (!hits[i]) unsat.push_back(i);
        losses=losses/2+int(unsat.size());
        if (losses<best) { best=losses;best_at=t; }
        if (!losses || t==limit) break;
        // A random violated demand may introduce additional movable rows.
        if (!unsat.empty()) {
            auto &c=cover[unsat[rng()%unsat.size()]];
            for (int x:c) if (!locked[owner[x]]) bad.push_back(owner[x]);
        }
        if (bad.empty()) break;
        int choice=0,delta=100000000,ties=0;
        int offset=int(rng()%bad.size());
        for (int j=0;j<std::min(5,int(bad.size()));++j) {
            int d=bad[(offset+j)%bad.size()],old=selected[d],lost=0;
            ++id;
            for (int i:inc[old]) if (hits[i]==1) { stamp[i]=id; ++lost; }
            for (int x:domains[d]) if (x!=old) {
                int change=score[x]-score[old]+lost;
                for (int i:inc[x]) if (!hits[i] || stamp[i]==id) --change;
                if (ban[x]>t && losses+change>=best) continue;
                if (change<delta) { ties=0;delta=change; }
                if (change==delta && rng()%++ties==0) choice=x;
            }
        }
        if (!choice || rng()%100<2) {
            auto &c=domains[bad[offset]];
            choice=c[rng()%c.size()];
        }
        int d=owner[choice];
        ban[selected[d]]=t+6+int(rng()%9);
        update(selected[d],-1);
        selected[d]=choice;
        update(choice,1);
    }
    std::cerr << m << " " << best << " " << best_at << "\n";
    if (best) return 0;
    Model model(n+1,-1);
    for (int x:selected) model[x]=1;
    if (!p.accepts(model)) return 1;
    std::cout << "s SATISFIABLE\nv ";
    for (int x=1;x<=n;++x) std::cout << x*model[x] << " ";
    std::cout << "0\n";
    return 10;
}
