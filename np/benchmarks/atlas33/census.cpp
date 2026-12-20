// Untimed post-score census. Consult the release's actual readiness predicate.
#include "completion.hpp"
#include "support_engine.hpp"

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const char *path = argv[1];
    atlas::Options options;
    atlas::Dimacs in(path);
    atlas::completion_signal(in, options, path);
    if (std::string_view(argv[2]) == "sample") return 0;
    std::map<int,int> widths;
    int width = 0;
    in.read([&](int x){
        if (x) ++width;
        else { ++widths[width]; width = 0; }
    });
    for (auto [k,count] : widths) std::cout << k << ' ' << count << ' ';
    std::cout << '\n';
    if (std::string_view(argv[2]) != "gi") return 0;
    support::Stats stats;
    auto finish = [&](const std::vector<atlas::ParityTable> &tables, int last, FILE *out) {
        atlas::Stats tail;
        return atlas::projected_parity(tables, in.vars, last, out, true, tail);
    };
    support::solve(path, nullptr, "auto", stats, nullptr, true, finish);
    stats.print();
}
