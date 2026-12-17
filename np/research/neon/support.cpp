#include "../../native_sat/support_engine.hpp"

int main(int argc,char **argv) {
    try {
        if (argc<3 || argc>4)
            throw std::invalid_argument("usage: support INPUT.cnf NEW.lrat [0|1|2|3|scan|gate|units|priority|lift|auto]");
        std::string option=argc==4?argv[3]:"3";
        if (!std::set<std::string>{"0","1","2","3","scan","gate","units","priority","lift","auto"}.count(option))
            throw std::invalid_argument("bad search mode");
        support::Stats stats;
        support::solve(argv[1],argv[2],option,stats);
        stats.print();
        return stats.closed?20:0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
