// Reconstruct the text emitted by the pinned solvers from binary proofs.
// This is a format adapter only. The independent proof checkers decide validity.
#include <charconv>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

static char out[65536];
static size_t used;
static void flush() {
    if (std::fwrite(out,1,used,stdout)!=used) std::exit(2);
    used=0;
}
static void number(int n) {
    if (used+20>sizeof out) flush();
    auto p=std::to_chars(out+used,out+used+14,n).ptr;
    *p++=' ';
    used=p-out;
}

static int read_number() {
    unsigned code=0;
    for (int shift=0;shift<=28;shift+=7) {
        int c=std::getc(stdin);
        if (c==EOF || (shift==28 && c>15) || (shift && c==0)) std::exit(3);
        code|=unsigned(c&127)<<shift;
        if (!(c&128)) {
            if (code==1) std::exit(3);
            int n=int(code>>1);
            return code&1 ? -n : n;
        }
    }
    std::exit(3);
}

int main(int argc,char **argv) {
#ifdef _WIN32
    if (_setmode(_fileno(stdin),_O_BINARY)<0 || _setmode(_fileno(stdout),_O_BINARY)<0) return 2;
#endif
    if (argc!=2) return 1;
    // The pinned LRAT checker only accepts signed 32-bit identifiers.
    // Zero selects DRAT. Otherwise supply the input clause count.
    int latest=0;
    auto end=argv[1]+std::strlen(argv[1]);
    auto parsed=std::from_chars(argv[1],end,latest);
    if (parsed.ec!=std::errc{} || parsed.ptr!=end || latest<0) return 1;
    const bool lrat=latest>0;
    bool any=false;
    for (int tag;(tag=std::getc(stdin))!=EOF;) {
        if (tag!='a' && tag!='d') return 3;
        any=true;
        if (lrat) {
            if (tag=='a') {
                latest=read_number();
                if (latest<=0) return 3;
            }
            number(latest);
        }
        if (tag=='d') {
            if (used+2>sizeof out) flush();
            out[used++]='d';
            out[used++]=' ';
        }
        for (int n=lrat && tag=='a'?2:1;n>0;) {
            int v=read_number();
            number(v);
            if (!v) --n;
        }
        out[used-1]='\n';
    }
    if (!any || std::ferror(stdin)) return 3;
    flush();
    return std::fflush(stdout)!=0;
}
