#pragma once
#include "atlas.hpp"
#include <array>
#include <map>
#include <numeric>

namespace atlas::transport {

// A stationary permutation action. guard is signed and one-based, tested
// on the source. Other clauses are checked after proposing a complete word.
struct Action {
    Row dest;
    int guard=0;
};
using Actions=std::array<Action,4>;

struct Partition {
    Row rep;
    explicit Partition(int n):rep(n) { std::iota(rep.begin(),rep.end(),0); }
    int find(int x) {
        while (rep[x]!=x) { rep[x]=rep[rep[x]]; x=rep[x]; }
        return x;
    }
    void join(int x,int y) { rep[find(x)]=find(y); }
};

// Split a transport system into a small control automaton and parallel
// lanes. A token is the tuple of bits transported at the same position in
// each lane. Neither grid coordinates nor tile labels are input parameters.
struct Search {
    const Actions &moves;
    int n=0,goal=-1,limit=500000;
    Row inverse=Row(4,-1), lane, initial;
    Rows pos, step, cost, images;
    Row guards,states,pay,labels;
    int lower=0,work=0;
    explicit Search(const Actions &a):moves(a),pos(4) {}

    bool recover(const Row &start,const Row &end) {
        int w=int(start.size());
        if (!w || w>192 || end.size()!=start.size()) return false;
        Partition orbit(w);
        for (auto &a:moves) {
            if (int(a.dest.size())!=w || !a.guard || std::abs(a.guard)>w) return false;
            Row count(w);
            for (int i=0;i<w;++i) {
                int j=a.dest[i];
                if (j<0 || j>=w || count[j]++) return false;
                orbit.join(i,j);
            }
        }
        for (int a=0;a<4;++a) {
            for (int b=0;b<4;++b) {
                int i=0;
                while (i<w && moves[b].dest[moves[a].dest[i]]==i) ++i;
                if (i==w) inverse[a]=b;
            }
            if (inverse[a]<0 || inverse[a]==a) return false;
        }
        for (int i=0;i<4;++i) if (inverse[inverse[i]]!=i) return false;
        Row control(w),index(w,-1);
        for (auto &a:moves) control[orbit.find(std::abs(a.guard)-1)]=1;
        std::map<int,Row> blocks;
        for (int x=0;x<w;++x) {
            int root=orbit.find(x);
            if (control[root]) {
                index[x]=int(guards.size());
                guards.push_back(x);
            } else blocks[root].push_back(x);
        }
        if (guards.size()>20 || blocks.empty() || blocks.size()>16) return false;
        lane=blocks.begin()->second;
        n=int(lane.size());
        if (n<3 || n>32) return false;
        for (int i=0;i<n;++i) index[lane[i]]=i;
        for (int a=0;a<4;++a)
            for (int x:lane) pos[a].push_back(index[moves[a].dest[x]]);

        Row from(n),to(n);
        for (const auto &block:blocks) {
            if (int(block.second.size())!=n) return false;
            // Extend a proposed image of position zero along all four arcs.
            Row image;
            bool matched=false;
            for (int first:block.second) {
                image.assign(n,-1);
                image[0]=first;
                Row queue{0};
                bool valid=true;
                for (size_t t=0;t<queue.size() && valid;++t) {
                    int i=queue[t];
                    for (int a=0;a<4;++a) {
                        int j=pos[a][i],x=moves[a].dest[image[i]];
                        if (image[j]<0) { image[j]=x; queue.push_back(j); }
                        if (image[j]!=x) { valid=false; break; }
                    }
                }
                if (valid && int(queue.size())==n) { matched=true; break; }
            }
            if (!matched) return false;
            images.push_back(image);
            for (int i=0;i<n;++i) {
                from[i]=2*from[i]+start[image[i]];
                to[i]=2*to[i]+end[image[i]];
            }
        }
        labels=to;
        initial.assign(n,-1);
        for (int i=0;i<n;++i) {
            int j=int(std::find(to.begin(),to.end(),from[i])-to.begin());
            if (j==n || initial[j]!=-1) return false;
            initial[j]=i;
        }

        // Build only the reachable control component.
        int src=0,dst=0;
        for (int x:guards) {
            src|=start[x]<<index[x];
            dst|=end[x]<<index[x];
        }
        states={src};
        for (size_t c=0;c<states.size();++c) {
            if (states.size()>64) return false;
            int bits=states[c];
            if (bits==dst) goal=int(c);
            step.emplace_back(4,-1);
            for (int a=0;a<4;++a) {
                int g=moves[a].guard,next=0;
                if (((bits>>index[std::abs(g)-1])&1)!=(g>0)) continue;
                for (int x:guards) next|=((bits>>index[x])&1)<<index[moves[a].dest[x]];
                int j=int(std::find(states.begin(),states.end(),next)-states.begin());
                if (j==int(states.size())) states.push_back(next);
                step[c][a]=j;
            }
        }
        return goal>=0;
    }

    // Charge just one departing position per action. Inverse actions
    // charge the same edge backwards. Uncharged edges can be contracted.
    // Prefer a partition separating all token positions at every control.
    bool distances() {
        int count=int(step.size()), size=count*n;
        Row active;
        for (int a=0;a<4;++a) if (a<inverse[a]) active.push_back(a);
        for (int x=0;x<n;++x) for (int y=0;y<n;++y) {
            pay.resize(4);
            pay[active[0]]=x;
            pay[active[1]]=y;
            for (int a:active) pay[inverse[a]]=pos[a][pay[a]];
            Partition p(size);
            for (int c=0;c<count;++c) for (int a=0;a<4;++a) if (step[c][a]>=0)
                for (int i=0;i<n;++i) if (pay[a]!=i)
                    p.join(c*n+i,step[c][a]*n+pos[a][i]);
            bool good=true;
            Row seen(size,-1);
            for (int c=0;c<count && good;++c) for (int i=0;i<n;++i) {
                int v=p.find(c*n+i);
                if (seen[v]==c) { good=false; break; }
                seen[v]=c;
            }
            if (!good) continue;
            Rows reverse(size);
            for (int c=0;c<count;++c) for (int a=0;a<4;++a) if (step[c][a]>=0)
                reverse[p.find(step[c][a]*n+pos[a][pay[a]])].push_back(p.find(c*n+pay[a]));
            for (int t=0;t<n;++t) {
                Row q{p.find(goal*n+t)},d(size,10000);
                d[q[0]]=0;
                for (size_t k=0;k<q.size();++k) for (int v:reverse[q[k]])
                    if (d[v]>d[q[k]]+1) { d[v]=d[q[k]]+1; q.push_back(v); }
                cost.emplace_back(size);
                for (int j=0;j<size;++j) cost.back()[j]=d[p.find(j)];
                lower+=cost.back()[initial[t]];
            }
            return true;
        }
        return false;
    }

    bool walk(int c,const Row &where,int previous,int left,Row &word) {
        if (++work>limit) return false;
        int bound=0;
        bool at_goal=c==goal;
        for (int t=0;t<n;++t) {
            bound+=cost[t][c*n+where[t]];
            if (bound>left) return false;
            at_goal &= where[t]==t;
        }
        if (!left) return at_goal;
        Row next(n);
        for (int a=0;a<4 && work<limit;++a) {
            if (step[c][a]<0 || (!at_goal && previous>=0 && inverse[a]==previous)) continue;
            for (int t=0;t<n;++t) next[t]=pos[a][where[t]];
            word.push_back(a);
            if (walk(step[c][a],next,a,left-1,word)) return true;
            word.pop_back();
        }
        return false;
    }
};
} // namespace atlas::transport
