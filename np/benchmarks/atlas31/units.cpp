// Emit a small slice of original premises for checking local forced literals.
#include "projection.hpp"

namespace pocket {
// Full unit closure on the simplified CNF with the candidate negated.
bool global_conflict(const Database &db,const Row &clause,atlas::Model &value) {
    Row trail;
    auto put=[&](int x){
        int v=std::abs(x);
        if (!value[v]) { value[v]=x>0?1:-1; trail.push_back(v); }
        return value[v]*x>0;
    };
    for (int x:clause) put(-x);
    bool conflict=false;
    for (size_t i=0;i<trail.size() && !conflict;++i) {
        for (int id:db.occ[trail[i]]) {
            auto &c=db.rows[id];
            if (c.empty()) continue;
            bool many=false;
            int last=0;
            for (int x:c) {
                int state=value[std::abs(x)]*x;
                if (state>0 || (!state && last)) { many=true; break; }
                if (!state) last=x;
            }
            if (!many && (!last || !put(last))) { conflict=true; break; }
        }
    }
    for (int v:trail) value[v]=0;
    return conflict;
}

void find(const Database &db,Row &needed,int stage) {
    Forest f(db);
    Projection p(db,f);
    atlas::Model value(db.n+1);
    int eligible=0;
    for (int v:f.select(eligible)) {
        Row inside;
        f.collect(v,inside);
        Table good=p.project(inside);
        if (std::none_of(good.begin(),good.end(),[](int b){return b;})) continue;
        Cover cover(f.nodes[v].adj,good);
        for (auto &c:cover.clauses) if (c.size()==1 || (stage==2 && c.size()==2)) {
            bool local=unit_conflict(p.premises,c);
            if (stage==2 && c.size()==2 && local) continue;
            bool full=global_conflict(db,c,value);
            if (local && !full) throw std::logic_error("UP mismatch");
            std::cout<<"unit "<<stage<<" "<<c[0]<<" "<<(c.size()==2?c[1]:0)<<" "<<local<<" "<<full;
            if ((stage==0 && !local) || (stage==2 && !full)) for (int x:inside) {
                std::cout<<" "<<x;
                needed[x]=1;
            }
            std::cout<<"\n";
        }
    }
}

// Save every original incident clause and every possible root-UP reason.
// The proof compiler selects and justifies the premises it actually needs.
void slice(const char *file,const Database &db,const Row &needed) {
    atlas::Dimacs input(file);
    Row row;
    int id=0;
    input.read([&](int x){
        if (x) { row.push_back(x); return; }
        ++id;
        int satisfied=0, free=0, hit=0;
        for (int l:row) {
            int v=std::abs(l);
            satisfied+=db.val[v]*l>0;
            free+=db.val[v]==0;
            hit+=needed[v];
        }
        if (!satisfied && hit) std::cout<<"premise "<<id;
        else if (satisfied==1 && !free) std::cout<<"reason "<<id;
        else { row.clear(); return; }
        for (int l:row) std::cout<<" "<<l;
        std::cout<<"\n";
        row.clear();
    });
}
} // namespace pocket

int main(int argc,char **argv) {
    if (argc!=2 && !(argc==3 && std::string(argv[2])=="residual")) return 1;
    atlas::Dimacs input(argv[1]);
    pocket::Database db(input);
    pocket::Row needed(db.n+1);
    pocket::find(db,needed,argc==2?0:2);
    pocket::slice(argv[1],db,needed);
    if (argc==3) return 0;
    db.simplify();
    pocket::find(db,needed,1);
}
