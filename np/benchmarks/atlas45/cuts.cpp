// Emit signed full and half adders from the archived cut enumerator.
// Truth functions must be recoverable from the common support alone.
#include "gates.inc"
namespace {
int evaluate(const Circuit &dag,int x,Tri support,std::map<int,int> &cache,int &fuel) {
    if (--fuel<0) throw 0;
    if (x<0) return 255^evaluate(dag,-x,support,cache,fuel);
    if (support[0]==x) return 0xaa;
    if (support[1]==x) return 0xcc;
    if (support[2]==x) return 0xf0;
    if (cache.count(x)) return cache.at(x);
    const auto &g=dag.gates[x];
    if (g.op==INPUT) throw 0;
    return cache[x]=int(g.eval([&](int a){return evaluate(dag,a,support,cache,fuel);})&255);
}
}
int main(int argc,char **argv) {
    if (argc!=2) return 1;
    Dimacs src(argv[1]);
    FormulaView p(src);
    Circuit dag(p);
    Adders cuts(dag);
    std::map<Tri,std::array<Row,2>> hits;
    for (auto &m:cuts.matches) hits[m.key][m.sum].push_back(m.output);
    std::vector<std::tuple<int,Row,int,int>> results;
    Row rank(dag.n+1);
    int ordinal=0;
    for (int v:dag.order) rank[v]=++ordinal;
    for (auto &[key,match]:hits) {
        if (match[0].empty() || match[1].empty()) continue;
        uniq(match[0]);uniq(match[1]);
        int k=width(key),mask=(1<<(1<<k))-1;
        for (int sum:match[1]) for (int carry:match[0]) {
            if (sum==carry) continue;
            std::map<int,int> cache;
            int fuel=128,s,c;
            try {
                s=evaluate(dag,sum,key,cache,fuel)&mask;
                c=evaluate(dag,carry,key,cache,fuel)&mask;
            } catch (int) {continue;}
            for (int signs=0;signs<(1<<k);++signs) {
                int lo=0,hi=0;
                for (int i=0;i<(1<<k);++i) {
                    int count=__builtin_popcount(unsigned(i^signs));
                    lo|=(count&1)<<i;
                    hi|=(count>>1)<<i;
                }
                if ((s!=lo && (s^mask)!=lo) || (c!=hi && (c^mask)!=hi)) continue;
                Row in;
                for (int j=0;j<k;++j) in.push_back(signs&(1<<j)?-key[j]:key[j]);
                results.emplace_back(rank[sum],in,s==lo?sum:-sum,c==hi?carry:-carry);
                break;
            }
        }
    }
    std::sort(results.begin(),results.end());
    for (const auto &[level,in,s,c]:results) {
        std::cout<<s<<' '<<c;
        for (int x:in) std::cout<<' '<<x;
        std::cout<<'\n';
    }
}
