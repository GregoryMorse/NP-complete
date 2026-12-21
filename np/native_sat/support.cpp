#include "support_engine.hpp"
#include <string_view>

namespace atlas {
bool support_refutation(const char *file,int vars,int clauses,FILE *proof,
                        const Options &opt,Stats &stats) {
    // Check the cheap header predicate before reopening any regular file.
    if (!opt.support || opt.stream || !opt.graph || !vars || vars>support::MAX_SLOTS ||
        clauses<64LL*vars || std::string_view(file)=="-") return false;
    std::error_code ec;
    if (!std::filesystem::is_regular_file(file,ec)) return false;
    support::Stats s;
    Stats tail;
    auto finish=[&](const std::vector<ParityTable> &tables,int last,FILE *out){
        tail=Stats{};
        return projected_parity(tables,vars,last,out,opt.lrat,tail);
    };
    support::solve(file,nullptr,"auto",s,proof,opt.lrat,finish,&stats);
    stats.screen_us=int(s.screen*1e6);
    stats.support=s.rows;
    if (!s.closed) return false;
    stats.projected=tail.projected;
    stats.core_rows=tail.core_rows;
    stats.gates=tail.gates;
    stats.split_steps=tail.split_steps;
    stats.copies=tail.copies;
    stats.copy_steps=tail.copy_steps;
    stats.flips=tail.flips;
    stats.proof_steps=proof?s.steps+tail.proof_steps:0;
    return true;
}
} // namespace atlas
