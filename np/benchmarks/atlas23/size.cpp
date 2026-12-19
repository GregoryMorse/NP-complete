#define ATLAS_PLAN_LIBRARY
// Reuse exactly the coordinate system and distance tables of RR163.
#include "../atlas22/plan.cpp"

struct Census : Search {
    int mask[17][19]{};
    uint64_t visits[12]{}, pruned[12]{}, cutPaths=0;
    unordered_set<uint64_t> cuts,meet;
    uint64_t backwards[5]{},distinct[5]{},leaves=0, joins=0;
    unordered_set<uint64_t> layers[5];

    void dfs(int x,int y,int z,int prev,int left) {
        ++visits[left];
        if (e(x,z)>left || c(y,z)>left) { ++pruned[left]; return; }
        if (!left) {
            State s=initial;
            for (int m:path) s=step(s,m);
            ++cutPaths;
            cuts.insert(key(s));
            return;
        }
        for (int m=0;m<18;++m) if (mask[cut-left][prev]>>m&1) {
            path.push_back(m);
            dfs(edges.next[x][m],corners.next[y][m],slice.next[z][m],m,left-1);
            path.pop_back();
        }
    }

    // Direction matters for the three ordered opposite-face exclusions.
    void reverseWalk(const State &s,int next,int depth) {
        ++backwards[depth];
        layers[depth].insert(key(s));
        if (depth==tail-3) return;
        for (int m:restricted) if (next==18 || (mask[17-depth][m]>>next&1))
            reverseWalk(step(s,inverse[m]),m,depth+1);
    }

    void forward(const State &s,int prev,int depth) {
        if (depth==3) {
            ++leaves;
            joins+=layers[tail-3].count(key(s));
            meet.insert(key(s));
            return;
        }
        for (int m:restricted) if (mask[cut+depth][prev]>>m&1)
            forward(step(s,m),m,depth+1);
    }

    void report() {
        for (auto &row:mask) for (int &x:row) x=read_int();
        dfs(edges.index(initial.data()),corners.index(initial.data()+12),slice.index(initial),18,cut);
        reverseWalk(goal,18,0);
        // The RR163 set includes all shorter words and allows even a
        // repeated face. Use it as an independent superset of the cut.
        prefix(edges.index(initial.data()),corners.index(initial.data()+12),slice.index(initial),18,cut);
        for (uint64_t x:cuts) assert(reached.count(x));
        auto dump=[](const char *name,uint64_t *a,int k) {
            cout<<'"'<<name<<"\":[";
            for(int i=0;i<=k;++i) cout<<(i?",":"")<<a[i];
            cout<<"],";
        };
        cout<<"{";
        dump("visits",visits,cut);
        dump("pruned",pruned,cut);
        for(auto b:{&e,&c}) {
            uint64_t bins[12]{};
            for(auto d:b->d) for(int i=d;i<=cut;++i) ++bins[i];
            dump(b==&e?"edge":"corner",bins,cut);
        }
        for(int i=0;i<=tail-3;++i) distinct[i]=layers[i].size();
        dump("back_words",backwards,tail-3);
        dump("back_states",distinct,tail-3);
        cout<<"\"cut_paths\":"<<cutPaths<<",\"cut_states\":"<<cuts.size()
            <<",\"relaxed\":"<<frontier.size();
        for(int pass=0;pass<2;++pass) {
            leaves=joins=0;
            meet.clear();
            for(const auto &item:frontier) if(pass || cuts.count(key(item.first)))
                forward(item.first,18,0);
            cout<<(pass?",\"all\":":",\"exact\":")<<"{\"leaves\":"<<leaves
                <<",\"distinct\":"<<meet.size()<<",\"joins\":"<<joins<<"}";
        }
        cout<<"}\n";
    }
};
int main() { Census s; s.report(); }
