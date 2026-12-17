#pragma once
#include "atlas.hpp"

#include <array>
#include <climits>
#include <filesystem>
#include <memory>
#include <stdexcept>
#include <string>
#ifdef _WIN32
#include <random>
#endif

namespace atlas {
using File = std::unique_ptr<FILE, decltype(&std::fclose)>;

inline File spool_input(FILE *src, bool &large) {
#ifdef _WIN32
    // tmpfile() can require write access to the drive root on Windows.
    File tmp(nullptr, std::fclose);
    std::random_device random;
    for (int i = 0; i < 8 && !tmp; ++i) {
        auto path = std::filesystem::temp_directory_path() /
                    ("atlas-" + std::to_string(random()) + ".cnf");
        tmp.reset(_wfopen(path.c_str(), L"w+bxD"));
    }
#else
    File tmp(std::tmpfile(), std::fclose);
#endif
    if (!tmp) throw std::runtime_error("cannot spool non-seekable input");
    std::array<char, 65536> buf;
    uint64_t bytes = 0;
    while (size_t n = std::fread(buf.data(), 1, buf.size(), src)) {
        bytes += n;
        if (std::fwrite(buf.data(), 1, n, tmp.get()) != n)
            throw std::runtime_error("cannot write input spool");
    }
    large = bytes > 150000000;
    if (std::ferror(src) || std::fseek(tmp.get(), 0, SEEK_SET))
        throw std::runtime_error("cannot read input spool");
    return tmp;
}

// Read signed literals without allocating line strings, including tokens
// spanning a block boundary. Both passes use the same open file and grammar.
class Dimacs {
    File file{nullptr, std::fclose};
    std::array<unsigned char, 65536> buffer;
    size_t pos = 0, end = 0;
    int ch = EOF;
    bool bol = true;

    void next() {
        if (pos == end) {
            end = std::fread(buffer.data(), 1, buffer.size(), file.get());
            pos = 0;
            if (!end) {
                if (std::ferror(file.get())) throw std::runtime_error("DIMACS read failed");
                ch = EOF;
                return;
            }
        }
        ch = buffer[pos++];
    }
    static bool space(int c) { return c == ' ' || (c >= '\t' && c <= '\r'); }
    void skip() {
        for (;;) {
            while (space(ch)) {
                if (ch == '\n' || ch == '\r') bol = true;
                next();
            }
            if (!bol || ch != 'c') break;
            while (ch != EOF && ch != '\n' && ch != '\r') next();
        }
    }
    void horizontal() {
        if (!space(ch) || ch == '\r' || ch == '\n') throw std::invalid_argument("invalid DIMACS header");
        do next(); while (space(ch) && ch != '\r' && ch != '\n');
    }
    int number() {
        int n = 0;
        if (ch < '0' || ch > '9') throw std::invalid_argument("expected DIMACS integer");
        do {
            int digit = ch - '0';
            if (n > (INT_MAX - digit) / 10) throw std::invalid_argument("DIMACS integer overflow");
            n = 10*n + digit;
            next();
        } while (ch >= '0' && ch <= '9');
        if (ch != EOF && !space(ch)) throw std::invalid_argument("invalid DIMACS delimiter");
        return n;
    }
    void header() {
        bol = true;
        pos = end = 0;
        next();
        skip();
        if (ch != 'p') throw std::invalid_argument("missing DIMACS header");
        next();
        horizontal();
        for (char c : {'c','n','f'}) {
            if (ch != c) throw std::invalid_argument("expected cnf");
            next();
        }
        horizontal();
        vars = number();
        if (vars > 100000000) throw std::invalid_argument("variable limit exceeded");
        horizontal();
        clauses = number();
        while (space(ch) && ch != '\n' && ch != '\r') next();
        if (ch != EOF && ch != '\n' && ch != '\r') throw std::invalid_argument("extra DIMACS header field");
    }
public:
    int vars = 0, clauses = 0;
    bool large = false;
    explicit Dimacs(const char *path) {
        if (std::string(path) == "-") {
            file = spool_input(stdin,large);
        } else {
            file.reset(std::fopen(path, "rb"));
            if (!file) throw std::runtime_error("cannot open input");
            std::error_code ec;
            if (!std::filesystem::is_regular_file(path, ec)) {
                file = spool_input(file.get(),large);
            } else {
                auto bytes = std::filesystem::file_size(path, ec);
                large = ec || bytes > 150000000;
            }
        }
        header();
    }
    template<class Emit> void read(Emit emit) {
        bool pending = false;
        int left = clauses;
        for (;;) {
            skip();
            if (ch == EOF || (bol && ch == '%')) break;
            if (!left) throw std::invalid_argument("too many clauses");
            bol = false;
            bool negative = ch == '-';
            if (negative) next();
            int v = number();
            if (v > vars) throw std::invalid_argument("literal out of range");
            if (!v) --left;
            pending = v != 0;
            emit(negative ? -v : v);
        }
        if (pending || left) throw std::invalid_argument("incomplete DIMACS");
    }
    bool accepts(const Model &m) {
        int n = vars, count = clauses;
        if (std::fseek(file.get(), 0, SEEK_SET)) throw std::runtime_error("cannot rewind DIMACS");
        header();
        if (vars != n || clauses != count || m.size() != size_t(n)+1) return false;
        bool good = true, hit = false;
        read([&](int l) {
            if (l) hit |= m[std::abs(l)] == (l > 0 ? 1 : -1);
            else { good &= hit; hit = false; }
        });
        return good;
    }
};

// Bounded input for the structural recognizers. Only materialize vectors
// for an actual scan. Clause offsets include a zero terminator per clause.
struct Arena {
    Row literals;
    std::vector<uint32_t> offsets{0};
    int ternary = 0, empty = 0;
    void read(Dimacs &src) {
        offsets.reserve(src.clauses + 1);
        literals.reserve(4*src.clauses);
        src.read([&](int l) {
            if (literals.size() >= 75000000) throw std::runtime_error("clause arena limit");
            literals.push_back(l);
            if (l) return;
            auto size = literals.size() - offsets.back() - 1;
            if (size == 3) ++ternary;
            if (!size && !empty) empty = int(offsets.size());
            offsets.push_back(uint32_t(literals.size()));
        });
    }
    Formula unpack(int vars) const {
        Formula p;
        p.vars = vars;
        p.rows.reserve(offsets.size()-1);
        for (size_t i = 1; i < offsets.size(); ++i)
            p.rows.emplace_back(literals.begin()+offsets[i-1], literals.begin()+offsets[i]-1);
        return p;
    }
};
} // namespace atlas
