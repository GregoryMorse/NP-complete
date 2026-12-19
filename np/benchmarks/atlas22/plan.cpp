// Exact bounded reachability in the relaxed two-phase move system.
// Coordinates are extracted from clauses by decoder.py and study.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#ifdef NDEBUG
#error Run the diagnostic with assertions enabled.
#endif

using namespace std;
using State = array<unsigned char,20>; // piece -> q*slot + orientation
using Move = array<int,24>;
using Next = array<int,18>;
using Table = vector<Next>;

int read_int() {
    int x;
    if (!(cin>>x)) throw runtime_error("truncated coordinates");
    return x;
}

// One move on the orientations of the occupants of all slots. The sum
// determines the last digit, so there are q^(24/q - 1) codes.
struct Orientation {
    int q, n, size=1;
    array<Move,18> move;
    Table next;

    explicit Orientation(int q): q(q), n(24/q) {
        for (auto &p:move) for (int &x:p) x=read_int();
        for (int j=1;j<n;++j) size*=q;
        next.resize(size);
        for (int i=0;i<size;++i) {
            State pos{};
            int sum=0, code=i;
            for (int j=0;j<n-1;++j) {
                pos[j]=j*q+code%q;
                sum+=code%q;
                code/=q;
            }
            pos[n-1]=(n-1)*q+(q-sum%q)%q;
            assert(index(pos.data())==i);
            for (int m=0;m<18;++m) {
                State s{};
                transform(pos.begin(),pos.begin()+n,s.begin(),[&](int x){return move[m][x];});
                next[i][m]=index(s.data());
            }
        }
    }

    int index(const unsigned char *p) const {
        int a[12]={}, sum=0, code=0;
        for (int j=0;j<n;++j) sum+=(a[p[j]/q]=p[j]%q);
        assert(sum%q==0);
        for (int j=n-2;j>=0;--j) code=code*q+a[j];
        return code;
    }
};

// The last four edge pieces must occupy the last four slots at the cut.
struct Slice {
    Table next;
    array<int,4096> id{};
    explicit Slice(const Orientation &e) {
        vector<int> masks;
        for (int a=4095;a>=0;--a) if (__builtin_popcount(a)==4) {
            id[a]=int(masks.size());
            masks.push_back(a);
        }
        next.resize(masks.size());
        for (int a:masks) for (int m=0;m<18;++m) {
            int b=0;
            for (int j=0;j<12;++j) if (a>>j&1) b|=1<<(e.move[m][2*j]/2);
            next[id[a]][m]=id[b];
        }
    }
    int index(const State &s) const {
        int mask=0;
        for (int i=8;i<12;++i) mask|=1<<(s[i]/2);
        return id[mask];
    }
};

// Reversibility makes BFS from the solved projection a lower bound
// for every full path to any admissible suffix start.
struct Bound {
    int width;
    vector<unsigned char> d;
    Bound(const Table &x,const Table &y):width(int(y.size())),d(x.size()*width,255) {
        vector<int> queue{0};
        d[0]=0;
        for (size_t i=0;i<queue.size();++i) {
            int p=queue[i];
            for (int m=0;m<18;++m) {
                int k=x[p/width][m]*width+y[p%width][m];
                if (d[k]!=255) continue;
                d[k]=d[p]+1;
                queue.push_back(k);
            }
        }
        // Independently check the local inequalities used by the
        // lower-bound lemma, including the zero at the required fibre.
        assert(d[0]==0);
        for (size_t i=0;i<d.size();++i)
            for (int m=0;m<18;++m)
                assert(d[i]<=1+d[x[i/width][m]*width+y[i%width][m]]);
    }
    int operator()(int i,int j) const { return d[i*width+j]; }
};

using Word=vector<int>;
struct Search {
    Orientation edges{2}, corners{3};
    Slice slice{edges};
    Bound e{edges.next,slice.next}, c{corners.next,slice.next};
    State initial{},goal{};
    int cut=0, tail=0;
    Next face{}, inverse{};
    Word restricted, path;
    bool canonical[19][18]{};
    uint64_t nodes=0, hits=0, overlap=0;
    vector<pair<State,Word>> frontier;
    unordered_map<uint64_t,uint64_t> back;
    Word witness;
    unordered_set<uint64_t> reached;

    Search() {
        for (auto &x:initial) x=read_int();
        for (int i=0;i<20;++i) goal[i]=i<12?2*i:3*(i-12);
        cut=read_int(); tail=17-cut;
        for (int &x:face) x=read_int();
        for (int &x:inverse) x=read_int();
        for (int i=0;i<10;++i) restricted.push_back(read_int());
        for (int i=0;i<=18;++i) for (int j=0;j<18;++j) {
            canonical[i][j]=true;
            if (i==18) continue;
            bool commute=true;
            for (auto part:{&edges,&corners}) {
                auto &a=part->move[i], &b=part->move[j];
                for (int x=0;x<24;++x) if (a[b[x]]!=b[a[x]]) commute=false;
            }
            if (face[i]==face[j] || (commute && face[i]>face[j])) canonical[i][j]=false;
        }
    }
    State step(const State &s,int m) const {
        State t{};
        for (int i=0;i<12;++i) t[i]=edges.move[m][s[i]];
        for (int i=12;i<20;++i) t[i]=corners.move[m][s[i]];
        return t;
    }

    // Exact 56-bit representation on the phase boundary. No probabilistic
    // fingerprinting. Both orientations and the slice are already fixed.
    uint64_t key(const State &s) const {
        uint64_t r=0;
        for (int i=0;i<20;++i) {
            int q=i<12?2:3, slot=s[i]/q;
            bool small=i>=8 && i<12;
            assert(s[i]%q==0 && (slot>=8)==small);
            r=(r<<(small?2:3))|(slot%8);
        }
        return r;
    }

    void suffix(const State &s,int prev,int depth,uint64_t word) {
        back.emplace(key(s),word);
        if (depth==tail) return;
        for (int m:restricted) if (canonical[prev][m])
            suffix(step(s,m),m,depth+1,(word<<5)|(inverse[m]+1));
    }

    void prefix(int x,int y,int z,int prev,int left) {
        ++nodes;
        if (e(x,z)>left || c(y,z)>left) return;
        if (!x && !y && !z) {
            State s=initial;
            for (int m:path) s=step(s,m);
            ++hits;
            overlap+=back.count(key(s));
            if (reached.insert(key(s)).second) frontier.emplace_back(s,path);
        }
        if (!left) return;
        for (int m=0;m<18;++m) if (canonical[prev][m]) {
            path.push_back(m);
            prefix(edges.next[x][m],corners.next[y][m],slice.next[z][m],m,left-1);
            path.pop_back();
        }
    }

    bool extend(const State &s,int prev,int left) {
        if (!left) {
            auto it=back.find(key(s));
            if (it==back.end()) return false;
            witness=path;
            for (auto w=it->second;w;w>>=5) witness.push_back(int(w&31)-1);
            return true;
        }
        for (int m:restricted) if (canonical[prev][m]) {
            path.push_back(m);
            if (extend(step(s,m),m,left-1)) return true;
            path.pop_back();
        }
        return false;
    }

    void run() {
        auto x=edges.index(initial.data()), y=corners.index(initial.data()+12), z=slice.index(initial);
        suffix(goal,18,0,0);
        prefix(x,y,z,18,cut);
        uint64_t orderedNodes=nodes, orderedHits=hits;
        size_t distinct=back.size();
        // Re-run the disjointness check allowing every same-face repeat
        // and both orders of every commuting pair. Keep the BFS bounds.
        assert(overlap==0 && !frontier.empty());
        auto ordered=move(reached);
        reached.clear();
        frontier.clear();
        for (auto &row:canonical) fill(begin(row),end(row),true);
        nodes=hits=0;
        back.clear();
        suffix(goal,18,0,0);
        prefix(x,y,z,18,cut);
        assert(back.size()==distinct && overlap==0 && hits>=orderedHits && reached==ordered);
        // From here every forward extension is allowed. At the first
        // successful depth, no meeting with a shorter suffix was possible.
        int extra=0;
        for (int d=1;d<=7 && witness.empty();++d) {
            extra=d;
            for (const auto &item:frontier) {
                path=item.second;
                if (extend(item.first,18,d)) break;
            }
        }
        assert(!witness.empty() && witness.size()==path.size()+tail);
        cout<<"{\"edge_bound\":"<<e(x,z)<<",\"corner_bound\":"<<c(y,z)
            <<",\"ordered_nodes\":"<<orderedNodes<<",\"ordered_hits\":"<<orderedHits
            <<",\"prefix_nodes\":"<<nodes<<",\"prefix_hits\":"<<hits
            <<",\"boundary_states\":"<<reached.size()<<",\"extra\":"<<extra
            <<",\"prefix_length\":"<<(path.size()-extra)
            <<",\"suffix_states\":"<<back.size()<<",\"joins\":"<<overlap<<",\"walk\":[";
        for (size_t i=0;i<witness.size();++i) cout<<(i?",":"")<<witness[i];
        cout<<"]}\n";
    }
};

#ifndef ATLAS_PLAN_LIBRARY
int main() { Search s; s.run(); }
#endif
