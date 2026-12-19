// Stream a hinted LRAT separator between two finite sets of move words.
// The index is untrusted. Only the original CNF goes to the checker.
#pragma once
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
#ifdef __linux__
#include <fcntl.h>
#include <unistd.h>
#include <sys/stat.h>
#endif

namespace plan {
using namespace std;
using Row=vector<int>;
using Word=array<int,17>;
using Bits=array<int,144>;

inline void check(bool ok,const char *reason) {
    if (!ok) throw runtime_error(reason);
}

inline int read() {
    int x;
    check(bool(cin>>x),"truncated index");
    return x;
}

inline Row input() {
    Row r(read());
    for (int &x:r) x=read();
    return r;
}

struct Proof {
    int vars=read(), id=read(), base=id, original=vars;
    long long hints=0,bytes=0;
    char buf[1<<16];
    int used=0;
    bool binary=false;
    long long advised=0;
    void flush() {
        check(fwrite(buf,1,used,stdout)==size_t(used),"write error");
        bytes+=used;
#ifdef __linux__
        constexpr long long block=64LL<<20;
        if (binary && bytes-advised>=block) {
            struct stat st{};
            int fd=fileno(stdout);
            if (!fstat(fd,&st) && S_ISREG(st.st_mode)) {
                check(!fflush(stdout) && !fdatasync(fd),"flush error");
                check(!posix_fadvise(fd,advised,block,POSIX_FADV_DONTNEED),"fadvise error");
            }
            advised+=block;
        }
#endif
        used=0;
    }
    void number(int n) {
        if (used+16>=int(sizeof buf)) flush();
        if (binary) {
            uint32_t v=uint32_t(n<0 ? -int64_t(n) : n)*2u+(n<0);
            while (v>=128) { buf[used++]=char(128|(v&127)); v>>=7; }
            buf[used++]=char(v);
            return;
        }
        auto result=to_chars(buf+used,buf+sizeof buf-1,n);
        check(result.ec==errc{},"integer conversion");
        used=int(result.ptr-buf);
        buf[used++]=' ';
    }
    int add(const Row &clause,const Row &why={}) {
        if (binary) {
            if (used==int(sizeof buf)) flush();
            buf[used++]='a';
        }
        number(++id);
        for (int x:clause) number(x);
        number(0);
        for (int i:why) number(i);
        number(0);
        if (!binary) buf[used-1]='\n';
        hints+=why.size();
        return id;
    }
    void report(const char *label) {
        flush();
        cerr<<label<<" additions "<<id-base<<" fresh "<<vars-original
            <<" hints "<<hints<<" bytes "<<bytes<<'\n';
    }
};

// A term with a single defining direction and one reverse RAT clause
// per input. The definition's pivot is fresh in the whole proof.
struct And {
    int var=0, yes=0;
    Row inputs, no;
    void define(Proof &p,Row xs) {
        inputs=move(xs);
        var=++p.vars;
        Row pos{var};
        for (int x:inputs) pos.push_back(-x);
        yes=p.add(pos);
        for (int x:inputs) no.push_back(p.add({-var,x},{-yes}));
    }
};

// A selector accepts any matching term (symbol AND optional child).
// For each possible rejection, negate each term by citing ONE failed
// input. We need only the all-absent case and the single matching
// symbol cases. Each reverse resolvent is syntactically tautological.
// No global one-hot assumption on the symbols is made.
struct Selector {
    int var=0, absent=0;
    array<int,4> yes{}, no{};
    void define(Proof &p,const array<int,4> &tag,const array<int,4> &child) {
        var=++p.vars;
        Row rat,neg{-var};
        array<int,4> at{};
        for (int i=0;i<4;++i) if (tag[i]) {
            at[i]=int(neg.size());
            neg.push_back(tag[i]);
            Row term{var,-tag[i]};
            if (child[i]) term.push_back(-child[i]);
            yes[i]=p.add(term);
            rat.push_back(-yes[i]);
        }
        if (tag[0]!=-tag[1] || !tag[0]) absent=p.add(neg,rat);
        for (int i=0;i<4;++i) if (child[i]) {
            neg[at[i]]=child[i];
            no[i]=p.add(neg,rat);
            neg[at[i]]=tag[i];
        }
    }
};

struct Turn {
    int lit, face;
    int ban[18]{};
    Bits src{},dst{};
    int why[144][2]{};
};

struct Layer {
    int mask=0, alo=0;
    Turn move[18];
};

struct System {
    Proof &p;
    const int cut=read();
    Bits wires[18]{}, value[18]{}, unit[18]{};
    Layer layer[17];
    explicit System(Proof &p):p(p) {
        check(cut==10 || cut==11,"unexpected horizon");
        for (auto &row:wires) for (auto &x:row) x=read();
        for (int t:{0,cut,17}) for (int j=0;j<144;++j) {
            int v=read(), a=read(), b=read();
            value[t][j]=v;
            if (v) unit[t][j]=b?p.add({wires[t][j]*v},{a,b}):a;
        }
        for (int t=0;t<17;++t) {
            Row why=input(), row;
            Layer &l=layer[t];
            for (int m=0;m<18;++m) {
                Turn &r=l.move[m];
                r.lit=read();
                if (read()) {
                    row.push_back(r.lit);
                    l.mask|=1<<m;
                }
                r.face=read();
                if (t) for (int u=0;u<18;++u) {
                    int ban=read();
                    if (!ban) continue;
                    auto &prev=layer[t-1].move[u];
                    r.ban[u]=p.add({-prev.lit,-r.lit},{prev.face,r.face,ban});
                }
                for (int j=0;j<144;++j) {
                    int x=read();
                    check(x && abs(x)<=144,"source index");
                    r.src[j]=x;
                    r.dst[abs(x)-1]=(x<0?-1:1)*(j+1);
                    for (int &id:r.why[j]) id=read();
                }
            }
            l.alo=p.add(row,why);
        }
    }
    Row guard(const Word &w,int a,int b) const {
        Row r;
        for (int t=a;t<b;++t) r.push_back(-layer[t].move[w[t]].lit);
        return r;
    }
    // Case split on turns, using the exact directed adjacent-face
    // exclusions in the direction in which the word is being built.
    template<class Leaf>
    int split(Word &w,int t,int end,int dir,int first,int last,int output,Leaf &leaf) {
        if (t==end) return leaf(w);
        const auto &l=layer[t];
        Row hints;
        for (int m=0;m<18;++m) if (l.mask>>m&1) {
            int ban=0;
            if (dir==1 && t>first) ban=l.move[m].ban[w[t-1]];
            if (dir==-1 && t+1<last) ban=layer[t+1].move[w[t+1]].ban[m];
            w[t]=m;
            hints.push_back(ban?ban:split(w,t+dir,end,dir,first,last,output,leaf));
        }
        hints.push_back(l.alo);
        Row c=guard(w,dir==1?first:t+1,dir==1?t:last);
        if (output) c.push_back(output);
        return p.add(c,hints);
    }
};

// Generate only the unit hints for the wires used in a particular
// trie traversal. For a backwards trace, the clause justifying the
// opposite forward bit propagates the required predecessor.
struct Trail {
    const System &s;
    const Word &word;
    int source,target;
    int val[18][144]{};
    Row why;
    Trail(const System &s,const Word &word,int source,int target):
        s(s),word(word),source(source),target(target) {
        for (int t=min(source,target);t<max(source,target);++t)
            why.push_back(s.layer[t].move[word[t]].face);
    }
    int force(int t,int j) {
        int &v=val[t][j];
        if (v) return v;
        if (t==source) {
            check(s.unit[t][j]!=0,"wire has no pin");
            why.push_back(s.unit[t][j]);
            return v=s.value[t][j];
        }
        bool up=t>source;
        int k=up?t-1:t;
        const auto &r=s.layer[k].move[word[k]];
        int x=up?r.src[j]:r.dst[j];
        int i=abs(x)-1;
        int before=force(up?t-1:t+1,i);
        v=x>0?before:-before;
        why.push_back(up?r.why[j][v>0]:r.why[i][before<0]);
        return v;
    }
    int bit(int j) { return force(target,j); }
};
} // namespace plan
