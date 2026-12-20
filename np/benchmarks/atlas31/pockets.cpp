#include "projection.hpp"

namespace pocket {
struct Summary {
    int eligible=0, chosen=0, interior=0, profiled=0, cut=0, unsat=0;
    int total=0, constrained=0, with_units=0, with_bins=0, units=0, bins=0;
    int shrink=0, saved_vars=0, shrink_units=0, shrink_bins=0, shrink_total=0;
    int max_size=0, max_width=0;
    Count cells=0, saved_rows=0, saved_lits=0;
    std::map<int,int> sizes, boundaries;
    std::set<int> unique_units;
    std::set<std::pair<int,int>> unique_bins;
};

void census(const Database &db,bool debug) {
    Forest f(db);
    Projection p(db,f);
    Summary s;
    Compare cmp;
    Row chosen=f.select(s.eligible);
    s.chosen=int(chosen.size());
    for (int v:chosen) {
        auto &root=f.nodes[v];
        s.interior+=root.subtree;
        ++s.sizes[root.subtree];
        ++s.boundaries[int(root.adj.size())];
        s.max_size=std::max(s.max_size,root.subtree);
    }
    for (int v:chosen) {
        if (s.cells>=500000000) { s.cut=s.chosen-s.profiled; break; }
        const Row &boundary=f.nodes[v].adj;
        Row inside;
        f.collect(v,inside);
        Table good=p.project(inside);
        ++s.profiled;
        s.cells+=p.cells;
        s.max_width=std::max(s.max_width,p.width);
        int feasible=std::accumulate(good.begin(),good.end(),0);
        if (!feasible) ++s.unsat;
        else if (feasible==int(good.size())) ++s.total;
        else ++s.constrained;
        Cover cover(boundary,feasible?good:Table(good.size(),1));
        s.units+=cover.units;
        s.bins+=cover.binaries;
        s.with_units+=cover.units>0;
        s.with_bins+=cover.binaries>0;
        for (auto &c:cover.clauses) {
            if (c.size()==1) s.unique_units.insert(c[0]);
            if (c.size()==2) s.unique_bins.insert(std::minmax(c[0],c[1]));
        }
        if (feasible && int(cover.clauses.size())<p.inputs && cover.literals<p.literals) {
            ++s.shrink;
            s.shrink_units+=cover.units;
            s.shrink_bins+=cover.binaries;
            s.shrink_total+=feasible==int(good.size());
            s.saved_vars+=int(inside.size());
            s.saved_rows+=p.inputs-int(cover.clauses.size());
            s.saved_lits+=p.literals-cover.literals;
        }
        if (feasible) cmp.add(p.premises,inside,cover.clauses,
                              p.inputs-int(cover.clauses.size()),p.literals-cover.literals);
        if (debug) {
            std::cout<<"region";
            for (int x:inside) std::cout<<" "<<x;
            std::cout<<" 0";
            for (int x:boundary) std::cout<<" "<<x;
            std::cout<<" 0 ";
            for (int x:good) std::cout<<x;
            std::cout<<"\n";
            for (auto &c:cover.clauses) {
                std::cout<<"clause";
                for (int x:c) std::cout<<" "<<x;
                std::cout<<"\n";
            }
        }
    }
    int explicit_bins=0;
    if (!s.unique_bins.empty()) for (auto &c:db.rows)
        if (c.size()==2) explicit_bins+=s.unique_bins.erase(std::minmax(c[0],c[1]));
    int distinct=int(s.unique_units.size()), novel_bins=int(s.unique_bins.size());
    int extra=0;
    for (auto &pair:s.unique_bins) extra+=!cmp.bin_rup.count(pair);
    std::cout<<"{\"active\":"<<f.active<<",\"clauses\":"<<f.clauses<<",\"literals\":"<<f.literals
             <<",\"pinned\":"<<f.pins<<",\"peeled\":"<<f.order.size()
             <<",\"fixed\":"<<db.fixed<<",\"eliminated\":"<<db.bve;
#define VALUE(k) std::cout<<",\"" #k "\":"<<s.k
    VALUE(eligible); VALUE(chosen); VALUE(interior); VALUE(profiled); VALUE(cut);
    VALUE(unsat); VALUE(total); VALUE(constrained); VALUE(with_units); VALUE(with_bins);
    VALUE(units); VALUE(bins); VALUE(shrink); VALUE(saved_vars); VALUE(shrink_units);
    VALUE(shrink_bins); VALUE(shrink_total); VALUE(saved_rows); VALUE(saved_lits);
    VALUE(cells); VALUE(max_size); VALUE(max_width);
#undef VALUE
    auto hist=[](const char *name,const std::map<int,int> &bins) {
        std::cout<<",\""<<name<<"\":{";
        bool comma=false;
        for (auto [x,count]:bins) {
            if (comma) std::cout<<",";
            comma=true;
            std::cout<<"\""<<x<<"\":"<<count;
        }
        std::cout<<"}";
    };
#define METRIC(k) std::cout<<",\"" #k "\":"<<cmp.k
    METRIC(stuck); METRIC(stuck_vars); METRIC(blocked_shrink); METRIC(blocked_vars);
    METRIC(blocked_rows); METRIC(blocked_lits); METRIC(local_units); METRIC(local_bins);
#undef METRIC
    std::cout<<",\"beyond_local_units\":"<<s.unique_units.size()-cmp.unit_rup.size()
             <<",\"beyond_local_bins\":"<<extra;
    hist("sizes",s.sizes);
    hist("boundaries",s.boundaries);
    std::cout<<",\"distinct_units\":"<<distinct<<",\"explicit_bins\":"<<explicit_bins
             <<",\"new_bins\":"<<novel_bins<<"}\n"<<std::flush;
}
} // namespace pocket

int main(int argc,char **argv) {
    if (argc<2 || argc>3) return 1;
    try {
        atlas::Dimacs src(argv[1]);
        pocket::Database db(src);
        for (int stage=0;stage<2;++stage) {
            if (stage) db.simplify();
            if (argc==3) {
                std::cout<<"stage "<<stage<<"\n";
                for (auto &c:db.rows) if (!c.empty()) {
                    std::cout<<"row";
                    for (int x:c) std::cout<<" "<<x;
                    std::cout<<"\n";
                }
            }
            pocket::census(db,argc==3);
        }
    } catch (pocket::Conflict &) { std::cout<<"{\"conflict\":true}\n"; }
}
