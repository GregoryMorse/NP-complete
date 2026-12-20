// Observe the frozen recognizer without changing its search budget.
#include "../../native_sat/input.hpp"
#include "../../native_sat/planning.cpp"
#include <iostream>

using namespace atlas;
int main(int argc,char **argv) {
    if (argc!=2) return 1;
    Dimacs input(argv[1]);
    Arena db;
    db.read(input);
    Formula problem=db.unpack(input.vars);
    Planner a(problem);
    if (!a.extract()) return 2;
    auto root=a.closure(a.units);
    State initial{},goal{};
    if (!a.pins(root,a.wires.front(),initial)) {
        std::reverse(a.order.begin(),a.order.end());
        std::reverse(a.wires.begin(),a.wires.end());
        if (!a.pins(root,a.wires.front(),initial)) return 3;
    }
    int choices=0, endpoint=0;
    for (auto &row:problem.rows) {
        if (row.size()<2 || row.size()>65 || *std::min_element(row.begin(),row.end())<0) continue;
        for (int x:row) if (!a.conjunction[x].empty()) {
            auto m=a.closure({x});
            for (size_t t=0;t<a.wires.size();++t) if (a.pins(m,a.wires[t],goal)) {
                ++choices;
                if (t==a.order.size()) endpoint=x;
            }
        }
    }
    if (!endpoint || !a.pins(a.closure({endpoint}),a.wires.back(),goal)) return 4;
    int last=0,gap=0;
    for (int t=1;t<=int(a.order.size());++t) {
        State v{};
        gap=std::max(gap,t-last);
        if (a.pins(root,a.wires[t],v)) last=t;
    }
    std::cout << "{\"frames\":" << a.order.size() << ",\"width\":" << a.wires[0].size()
              << ",\"goal_pins\":" << choices << ",\"gap\":" << gap
              << ",\"actions\":[";
    for (int k=0;k<4;++k) {
        auto &m=a.frames[a.order[0]].moves[k];
        if (k) std::cout<<",";
        std::cout<<"[" << m.copy.size() << "," << m.requires_true.size() << "]";
    }
    std::cout << "]}\n";
}
