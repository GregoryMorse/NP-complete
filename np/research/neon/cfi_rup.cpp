// Standalone proof search for signed doubled assignment CNFs. No CDCL calls.
// Unknown on unsupported structures or budget exhaustion. Check the LRAT file.
#include "../../native_sat/input.hpp"
#include <bitset>
#include <charconv>
#include <iostream>
#include <utility>

namespace {
constexpr int N = 64;
using Mask = uint64_t;
using Domains = std::array<Mask,2*N>;
using Covered = std::bitset<2*N>;
using Cell = std::array<int,2>;

struct Miss {};
void require(bool b) { if (!b) throw Miss{}; }
Mask bit(int j) { return Mask(1)<<j; }

struct Node {
    int cell = -1, row = -1;
    std::vector<Node> children;
};

struct Instance {
    int k = 0, count = 0;
    std::vector<Cell> cells;
    std::vector<int> row_id, ids;
    std::vector<Domains> allowed;
    int calls = 0;

    static size_t key(int a,int b) {
        int i = std::abs(a), j = std::abs(b);
        if (i>j) std::swap(i,j);
        require(i!=j);
        return size_t(j-1)*(j-2)/2 + i-1;
    }
    int cell(int r,int j) const { return r<k ? r*k+j : j*k+(r-k); }

    explicit Instance(atlas::Dimacs &src) {
        while (k<N && 2*k*k<src.vars) ++k;
        require(k>=2 && src.vars==2*k*k);
        // Keep a compact random-access original reason table. No clause objects.
        ids.resize(size_t(src.vars)*(src.vars-1)/2);
        std::vector<int> sign(src.vars+1), original;
        std::vector<Cell> ends(src.vars+1, Cell{-1,-1});
        atlas::Row clause;
        src.read([&](int l) {
            if (l) {
                require(int(clause.size())<2*k);
                clause.push_back(l);
                return;
            }
            ++count;
            bool binary = clause.size()==2;
            require(binary || int(clause.size())==2*k);
            int i = int(original.size());
            for (int lit : clause) {
                int v = std::abs(lit);
                int expect = binary ? -lit : lit;
                require(!sign[v] || sign[v]==expect);
                sign[v] = expect;
                if (!binary) {
                    require(i<2*k && ends[v][1]<0 && ends[v][0]!=i);
                    ends[v][ends[v][0]>=0] = i;
                }
            }
            if (binary) ids[key(clause[0],clause[1])] = count;
            else original.push_back(count);
            clause.clear();
        });
        require(int(original.size())==2*k);
        // The opposite endpoints of the first long clause define the right side.
        Covered right;
        for (int v=1; v<=src.vars; ++v) {
            require(ends[v][1]>=0);
            if (!ends[v][0]) right.set(ends[v][1]);
        }
        require(int(right.count())==k);
        int a=0, b=k;
        std::vector<int> pos(2*k);
        row_id.resize(2*k);
        for (int i=0; i<2*k; ++i) {
            pos[i] = right[i] ? b++ : a++;
            row_id[pos[i]] = original[i];
        }
        cells.resize(k*k);
        for (int v=1; v<=src.vars; ++v) {
            int i = pos[ends[v][0]], j = pos[ends[v][1]];
            if (i>j) std::swap(i,j);
            require(i<k && j>=k);
            Cell &c = cells[i*k+j-k];
            require(!c[1]);
            c[c[0]!=0] = sign[v];
        }
        allowed.resize(k*k);
        for (int u=0; u<k*k; ++u) {
            const Cell &x = cells[u];
            require(x[0] && x[1] && !ids[key(x[0],x[1])]);
            allow(u,u);
            for (int v=0; v<u; ++v) {
                const Cell &y = cells[v];
                int n = 0;
                for (int l : x) for (int m : y) n += ids[key(l,m)]!=0;
                if (n==4) continue;
                require(!n && u/k!=v/k && u%k!=v%k);
                allow(u,v);
                allow(v,u);
            }
        }
    }

    void allow(int u,int v) {
        allowed[u][v/k] |= bit(v%k);
        allowed[u][k+v%k] |= bit(v/k);
    }

    // Heuristics choose the tree only. The proof uses the uncompressed rows.
    bool search(Node &node, Covered covered, const Domains &live, int depth) {
        require(++calls<=2000000);
        std::array<std::pair<int,int>,2*N> order;
        int n = 0;
        for (int r=0; r<2*k; ++r) if (!covered[r]) {
            if (!live[r]) { node.row = r; return true; }
            if (depth) order[n++] = {__builtin_popcountll(live[r]),r};
        }
        if (!depth) return false;
        std::sort(order.begin(),order.begin()+n);
        Covered skip;
        for (int i=0; i<n; ++i) {
            int r = order[i].second;
            if (skip[r]) continue;
            node.children.clear();
            bool good = true;
            for (Mask m=live[r]; m; m &= m-1) {
                int x = cell(r,__builtin_ctzll(m));
                Domains next{};
                for (int j=0; j<2*k; ++j) next[j] = live[j] & allowed[x][j];
                Node &child = node.children.emplace_back();
                child.cell = x;
                Covered used = covered;
                used.set(x/k).set(k+x%k);
                if (!search(child,used,next,depth-1)) {
                    // Both incident rows require this very same failed child.
                    skip.set(x/k).set(k+x%k);
                    good = false;
                    break;
                }
            }
            if (good) { node.row = r; return true; }
        }
        return false;
    }

    Node plan() {
        Node root;
        root.row = 0;
        for (int x=0; x<k; ++x) {
            Covered used;
            used.set(0).set(k+x);
            int depth = 0;
            for (;; ++depth) {
                require(depth<=3);
                Node candidate;
                candidate.cell = x;
                if (search(candidate,used,allowed[x],depth)) {
                    root.children.push_back(std::move(candidate));
                    break;
                }
            }
        }
        return root;
    }
};

struct Trace {
    const Instance &p;
    FILE *file;
    int id;
    std::array<int,4> path{};
    int emit(const Node &node, int depth=0) {
        std::array<int,2*N> hints;
        size_t child = 0;
        int n = 0;
        for (int j=0; j<p.k; ++j) {
            int x = p.cell(node.row,j);
            bool sub = child<node.children.size() && node.children[child].cell==x;
            for (int b : p.cells[x]) {
                int reason = 0;
                if (sub) {
                    path.at(depth) = b;
                    reason = emit(node.children[child],depth+1);
                } else {
                    for (int i=0; i<depth && !reason; ++i)
                        reason = p.ids[Instance::key(path[i],b)];
                }
                require(reason!=0);
                hints[n++] = reason;
            }
            if (sub) ++child;
        }
        require(child==node.children.size() && id<INT_MAX);
        // Falsifying the goal asserts every signed literal in path. Each
        // reason forces one literal of the original long clause false.
        char line[2048], *cursor = line;
        auto put = [&](int v) {
            auto ptr = std::to_chars(cursor,line+sizeof(line)-1,v);
            require(ptr.ec==std::errc{});
            cursor = ptr.ptr;
            *cursor++ = ' ';
        };
        put(++id);
        for (int i=0; i<depth; ++i) put(-path[i]);
        put(0);
        for (int i=0; i<n; ++i) put(hints[i]);
        put(p.row_id[node.row]);
        put(0);
        cursor[-1] = '\n';
        size_t size = size_t(cursor-line);
        if (std::fwrite(line,1,size,file)!=size) throw std::runtime_error("proof write failed");
        return id;
    }
};
} // namespace

int main(int argc,char **argv) {
    try {
        if (argc!=3) throw std::invalid_argument("usage: cfi-rup INPUT.cnf NEW.lrat");
        atlas::Dimacs src(argv[1]);
        Instance instance(src);
        Node plan = instance.plan();
        atlas::File file(std::fopen(argv[2],"wbx"),std::fclose);
        if (!file) throw std::runtime_error("proof path must be new and writable");
        Trace t{instance,file.get(),instance.count};
        t.emit(plan);
        if (std::fclose(file.release())) throw std::runtime_error("cannot close proof");
        std::cout << "c search calls " << instance.calls << " additions " << t.id-instance.count
                  << "\ns UNSATISFIABLE\n";
        return 20;
    } catch (const Miss &) {
        std::cout << "s UNKNOWN\n";
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
