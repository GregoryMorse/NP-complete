#pragma once
#include "input.hpp"
#include <map>
#include <string_view>

namespace atlas {
// Only a budget hint. Neither a proof premise nor authorization to use
// a partial trace. Check the original non-streaming file on a bounded prefix.
inline void completion_signal(const Dimacs &in,const Options &opt,const char *path) {
    const int n=in.vars, m=in.clauses;
    const bool support=opt.graph && opt.support && n>0 && n<=150000 &&
                       m>=1000000 && m>=64LL*n;
    const bool direct=opt.tables && opt.hall && n>0 && n<=20000 &&
                      m>=50000 && m<=450000 && !in.large;
    if ((!support && !direct) || std::string_view(path)=="-") return;
    std::error_code ec;
    if (!std::filesystem::is_regular_file(path,ec)) return;
    Dimacs sample(path);
    if (sample.vars!=n || sample.clauses!=m) return;
    struct Stop {};
    int rows=0, pairs=0, wide=0, width=0, tokens=0, covered=0;
    Row row;
    std::vector<char> seen(support?n+1:0);
    Rows occ(direct?n+1:0);
    bool uniform=direct;
    int first_width=0, twice=0;
    bool equal_width=true;
    try {
        sample.read([&](int x){
            if (++tokens>65536) throw Stop{};
            if (x) { row.push_back(std::abs(x)); return; }
            int d=int(row.size());
            if (!rows) width=d;
            uniform &= d==width && d>=4 && d<=12 && d%2==0;
            if (uniform) for (int v:row) occ[v].push_back(rows);
            pairs+=d==2;
            if (support && d>=4 && d<=256) {
                if (!wide) first_width=d;
                ++wide;
                equal_width &= d==first_width;
                for (int v:row) {
                    if (!seen[v]) ++covered;
                    if (seen[v]==1) ++twice;
                    if (seen[v]==2) --twice;
                    if (seen[v]<3) ++seen[v];
                }
            }
            row.clear();
            if (++rows==2048 || (!support && !uniform)) throw Stop{};
        });
    } catch (const Stop &) {}
    if (rows!=2048) return;
    if (support && pairs*4>=rows*3 && wide>=4 && 2*covered>=n) {
        // A complete, uniform two-incidence sample suggests an expanded
        // assignment. In an m-fold square encoding width^2 / n = m.
        // Overlapping rows cannot use the disjoint parity lift. Keep
        // the base deadline outside dense, low-multiplicity search.
        // This is a timing policy only. The standalone search still runs.
        if (twice==n && equal_width &&
            (n>12288 || first_width*first_width>2*n)) return;
        std::fputs("c support-ready\n",stdout);
        std::fflush(stdout);
    } else if (uniform && m%(1<<(width/2))==0) {
        // Bit bundles have identical occurrence lists. Require substantial
        // repeated evidence, not just a uniform clause width.
        std::map<Row,int> groups;
        int repeated=0, bundled=0;
        for (auto &ids:occ) if (ids.size()>=2) {
            ++repeated;
            ++groups[std::move(ids)];
        }
        for (auto &g:groups) if (g.second==width/2) bundled+=g.second;
        if (bundled>=4*width && bundled*2>=repeated) {
            std::fputs("c binary-ready\n",stdout);
            std::fflush(stdout);
        }
    }
}
} // namespace atlas
