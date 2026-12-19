#pragma once
#include "proof.hpp"

namespace plan {
// Backward suffix states use concrete bits. Split on a balanced bit
// until one goal preimage remains, then test just enough bits to exclude the forward sample.
struct Suffix {
    System &s;
    Proof &p;
    const int mid;
    struct Node {
        int bit=-1;
        Selector branch;
        int child[2]{};
        And terminal;
        Bits pattern{};
        Row needed;
        int var() const { return bit<0?terminal.var:branch.var; }
    };
    vector<Node> nodes;
    using It=vector<Bits>::iterator;

    int tree(It a,It b) {
        int index=int(nodes.size());
        nodes.emplace_back();
        int best=0, test=-1;
        for (int j=0;j<144;++j) {
            int n=int(count_if(a,b,[&](const Bits &r){return r[j]>0;}));
            int balance=min(n,int(b-a)-n);
            if (balance>best) { best=balance; test=j; }
        }
        if (test<0) {
            nodes[index].pattern=*a;
            return index;
        }
        It c=partition(a,b,[&](const Bits &r){return r[test]<0;});
        int lo=tree(a,c), hi=tree(c,b);
        Node &z=nodes[index];
        z.bit=test;
        z.child[0]=lo; z.child[1]=hi;

        return index;
    }

    // Select a sufficient subset of raw tests per backward singleton.
    // Mistakes here can only abort emission or fail independent replay.
    void distinguish(const Bits &a) {
        int i=0;
        while (nodes[i].bit>=0) i=nodes[i].child[a[nodes[i].bit]>0];
        auto &z=nodes[i];
        for (int j:z.needed) if (a[j]!=z.pattern[j]) return;
        for (int j=0;j<144;++j) if (a[j]!=z.pattern[j]) {
            z.needed.push_back(j);
            return;
        }
        throw runtime_error("suffix intersection");
    }
    void sample(const Bits &a,Word &w,int t) {
        if (t==mid) { distinguish(a); return; }
        for (int m=0;m<18;++m) {
            const Layer &l=s.layer[t];
            if (t<s.cut && m!=w[t]) continue;
            if (!(l.mask>>m&1) || (t && l.move[m].ban[w[t-1]])) continue;
            w[t]=m;
            Bits b{};
            for (int j=0;j<144;++j) {
                int x=l.move[m].src[j];
                b[j]=x>0?a[x-1]:-a[-x-1];
            }
            sample(b,w,t+1);
        }
    }
    void compile() {
        for (auto it=nodes.rbegin();it!=nodes.rend();++it) {
            auto &z=*it;
            if (z.bit<0) {
                Row terms;
                for (int j:z.needed) terms.push_back(s.wires[mid][j]*z.pattern[j]);
                z.terminal.define(p,move(terms));
            } else {
                int wire=s.wires[mid][z.bit];
                z.branch.define(p,{-wire,wire,0,0},
                                {nodes[z.child[0]].var(),nodes[z.child[1]].var(),0,0});
            }
        }
    }
    Bits pull(const Word &w) const {
        Bits a=s.value[17];
        for (int t=16;t>=mid;--t) {
            Bits b{};
            for (int i=0;i<144;++i) {
                int x=s.layer[t].move[w[t]].src[i];
                b[abs(x)-1]=x>0?a[i]:-a[i];
            }
            a=b;
        }
        return a;
    }
    void enumerate(Word &w,int t,vector<Bits> &out) {
        if (t<mid) { out.push_back(pull(w)); return; }
        for (int i=0;i<18;++i) if (s.layer[t].mask>>i&1) {
            if (t<16 && s.layer[t+1].move[w[t+1]].ban[i]) continue;
            w[t]=i;
            enumerate(w,t-1,out);
        }
    }

    void evaluate(Trail &tr,int i,bool yes) const {
        const Node &z=nodes[i];
        if (z.bit<0) {
            for (size_t k=0;k<z.needed.size();++k) {
                int j=z.needed[k];
                if (tr.bit(j)==z.pattern[j]) continue;
                check(!yes,"backward state mismatch");
                tr.why.push_back(z.terminal.no[k]);
                return;
            }
            check(yes,"suffix intersection");
            tr.why.push_back(z.terminal.yes);
        } else {
            int b=tr.bit(z.bit)>0;
            evaluate(tr,z.child[b],yes);
            tr.why.push_back(yes?z.branch.yes[b]:z.branch.no[b]);
        }
    }

    int positive;
    long long leaves=0;
    explicit Suffix(System &s):s(s),p(s.p),mid(13) {
        Word w{};
        vector<Bits> patterns;
        enumerate(w,16,patterns);
        check(!patterns.empty(),"no suffix patterns");
        tree(patterns.begin(),patterns.end());
    }

    void certify() {
        compile();
        Word w{};
        int out=nodes[0].var();
        auto leaf=[&](const Word &word) {
            Trail tr(s,word,17,mid);
            evaluate(tr,0,true);
            Row c=s.guard(word,mid,17);
            c.push_back(out);
            return p.add(c,tr.why);
        };
        positive=s.split(w,16,mid-1,-1,mid,17,out,leaf);
        p.report("suffix");
    }

    // The full first-phase word is fixed here. Discharge its remaining
    // possible steps up to the suffix meet by the positive root unit.
    int exclude(Word w) {
        auto leaf=[&](const Word &word) {
            ++leaves;
            Trail tr(s,word,0,mid);
            evaluate(tr,0,false);
            tr.why.push_back(positive);
            return p.add(s.guard(word,0,mid),tr.why);
        };
        return s.split(w,s.cut,mid,1,0,mid,0,leaf);
    }
};
} // namespace plan
