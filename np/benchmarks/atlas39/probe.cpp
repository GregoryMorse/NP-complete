// Input: n k, then undirected edges (one-based). Output: groups at
// leaves, pivot indices at internal nodes in preorder, lower witnesses.
#include "rank_tree.hpp"
#include <iostream>

using namespace atlas;
using namespace atlas::ranks;
void row(const Row &v) {
    std::cout << '[';
    for (size_t i=0;i<v.size();++i) std::cout << (i?",":"") << v[i];
    std::cout << ']';
}
void tree(const Tree &t) {
    std::cout << "{\"vertices\":";
    row(t.vertices);
    std::cout << ",\"slots\":" << t.slots << ",\"lower\":";
    row(t.lower);
    std::cout << ",\"preorder\":[";
    bool first=true;
    for (auto &node:t.nodes) {
        if (!first) std::cout << ',';
        first=false;
        if (node.pivot) { std::cout << node.pivot; continue; }
        std::cout << '[';
        for (size_t j=0;j<node.groups.size();++j) {
            if (j) std::cout << ',';
            row(node.groups[j]);
        }
        std::cout << ']';
    }
    std::cout << "]}";
}
int main(int argc,char **argv) {
    if (argc!=4) return 1;
    int n,k;
    if (!(std::cin>>n>>k) || n<1 || n>512 || k<2 || k>n) return 1;
    Rows edges(n+1,Row(n+1));
    int a,b;
    while (std::cin>>a>>b) {
        if (a<1 || a>=b || b>n || edges[a][b]) return 1;
        edges[a][b]=edges[b][a]=1;
    }
    Search search(edges,std::stoi(argv[1]));
    search.clique=std::stoi(argv[2]);
    bool split=std::stoi(argv[3]),capped=false;
    Row all(n);
    std::iota(all.begin(),all.end(),1);
    auto parts=split?search.components():Rows{all};
    std::vector<Tree> trees;
    for (auto &v:parts) trees.push_back(search.start(v));
    try {
        for (auto &t:trees) {
            if (parts.size()==1) {
                if (t.slots>=k && int(t.lower.size())<k) search.tighten(t,k-1);
            } else while (t.slots>int(t.lower.size())) {
                search.tighten(t,(t.slots+int(t.lower.size())-1)/2);
            }
        }
    } catch (Search::Limit &) { capped=true; }
    std::cout << "{\"visited\":" << search.visits << ",\"prunes\":" << search.leaves
              << ",\"depth\":" << search.depth << ",\"capped\":" << int(capped) << ",\"trees\":[";
    for (size_t i=0;i<trees.size();++i) {
        if (i) std::cout << ',';
        tree(trees[i]);
    }
    std::cout << "]}\n";
}
