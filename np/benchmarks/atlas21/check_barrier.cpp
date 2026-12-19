// Independently compare Gallai-Edmonds proposals with exact matching
// enumeration. No SAT encoding, input labels or solver results are used.
#include "../../native_sat/barrier.hpp"
#include <iostream>
#include <random>
using namespace atlas;

static bool perfect(const Rows &g,unsigned mask) {
    if (!mask) return true;
    unsigned i=__builtin_ctz(mask);
    mask^=1u<<i;
    for (int j:g[i]) if ((mask>>j)&1)
        if (perfect(g,mask^(1u<<j))) return true;
    return false;
}

static int checked=0,negative=0,nonempty=0;
static void check(const Rows &g) {
    int n=int(g.size());
    Row cut=choices::Blossom(g).barrier();
    Row visited=cut;
    int odd=0,k=std::accumulate(cut.begin(),cut.end(),0);
    for (int i=0;i<n;++i) if (!visited[i]) {
        Row q{i};
        visited[i]=1;
        for (size_t j=0;j<q.size();++j)
            for (int w:g[q[j]]) if (!visited[w]) { visited[w]=1; q.push_back(w); }
        odd+=int(q.size()&1);
    }
    bool no=odd>k;
    if (no==perfect(g,(1u<<n)-1)) throw std::logic_error("incorrect barrier");
    ++checked;
    negative+=no;
    nonempty+=no && k>0;
}

int main() {
    for (int n=0;n<=6;++n)
        for (int bits=0;bits<(1<<(n*(n-1)/2));++bits) {
            Rows g(n);
            int k=0;
            for (int i=0;i<n;++i) for (int j=0;j<i;++j)
                if (bits&(1<<k++)) {g[i].push_back(j);g[j].push_back(i);}
            check(g);
        }
    std::cout << checked << ' ' << negative << ' ' << nonempty << '\n';
    checked=negative=nonempty=0;
    std::mt19937 rand(2101);
    for (int it=0;it<20000;++it) {
        int n=7+int(rand()%8);
        Rows g(n);
        unsigned density=5+rand()%55;
        for (int i=0;i<n;++i) for (int j=0;j<i;++j)
            if (rand()%100<density) {g[i].push_back(j);g[j].push_back(i);}
        check(g);
    }
    std::cout << checked << ' ' << negative << ' ' << nonempty << '\n';
}
