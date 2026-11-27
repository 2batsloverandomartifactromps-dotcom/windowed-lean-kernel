// Plan expression-table eviction at fixed line boundaries in a lean4export 3.1 file.
// The checker treats this plan as a hint. Missing entries fail lookup.
#include <array>
#include <bit>
#include <cerrno>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
#include <unistd.h>

namespace fs = std::filesystem;
using Id = std::uint32_t;
// Partition cross-window uses on disk. Reducing one range at a time bounds
// the last-use table independently of the size of the complete expression DAG.
constexpr unsigned bucket_bits = 24;
constexpr Id bucket_size = 1u << bucket_bits;
constexpr Id cache_size = 1u << 18;
struct Use { Id id; Id window; };
struct CloseFile { void operator()(FILE* f) const { std::fclose(f); } };
using File = std::unique_ptr<FILE, CloseFile>;

// Most expression IDs in large exports have eight digits. Decode the eight
// validated ASCII digits in parallel, leaving all other forms to from_chars.
static std::from_chars_result parse_index(const char* p, const char* end, Id& index) {
    if constexpr (std::endian::native == std::endian::little) {
        if (end - p >= 9 && (static_cast<unsigned char>(p[8]) - unsigned('0')) > 9) {
            std::uint64_t word;
            std::memcpy(&word, p, sizeof(word));
            constexpr std::uint64_t high = 0xf0f0f0f0f0f0f0f0;
            constexpr std::uint64_t ascii = 0x3030303030303030;
            if ((word & high) == ascii && ((word + 0x0606060606060606) & high) == ascii) {
                // With the ASCII high nibbles removed, combine adjacent digits,
                // then pairs, then groups of four with no carries across lanes.
                word -= ascii;
                word = (word * 10 + (word >> 8)) & 0x00ff00ff00ff00ff;
                word = (word * 100 + (word >> 16)) & 0x0000ffff0000ffff;
                index = static_cast<Id>(word * 10000 + (word >> 32));
                return {p + 8, {}};
            }
        }
    }
    return std::from_chars(p, end, index);
}

// Recognize exactly one canonical row, including its terminating newline.
static const char* read_application(const char* p, const char* end, Id& arg, Id& fn, Id& id) {
    constexpr std::string_view app = "{\"app\":{\"arg\":";
    if (!std::string_view(p, end).starts_with(app)) return nullptr;
    auto a = parse_index(p + app.size(), end, arg);
    if (a.ec != std::errc{} || !std::string_view(a.ptr, end).starts_with(",\"fn\":")) return nullptr;
    auto f = parse_index(a.ptr + 6, end, fn);
    if (f.ec != std::errc{} || !std::string_view(f.ptr, end).starts_with("},\"ie\":")) return nullptr;
    auto i = parse_index(f.ptr + 7, end, id);
    if (i.ec != std::errc{} || end - i.ptr < 2 || i.ptr[0] != '}' || i.ptr[1] != '\n') return nullptr;
    return i.ptr + 2;
}

struct Lifetimes {
    Id rows_per_window = 1u << 20;
    std::uint64_t next_boundary = 1u << 20;
    fs::path scratch_dir;
    std::array<File, 256> buckets;
    std::vector<Use> recent_uses = std::vector<Use>(cache_size);
    std::uint64_t scratch_bytes = 0;
    explicit Lifetimes(const fs::path& dir) : scratch_dir(dir) {
        fs::create_directories(dir);
    }
    FILE* bucket(Id id) {
        auto& file = buckets[id >> bucket_bits];
        if (!file) {
            auto path = (scratch_dir / "uses-XXXXXX").string();
            int fd = mkstemp(path.data());
            if (fd < 0) throw std::runtime_error("cannot create scratch file");
            if (unlink(path.c_str()) != 0) {
                close(fd);
                throw std::runtime_error("cannot unlink scratch file");
            }
            file.reset(fdopen(fd, "w+b"));
            if (!file) { close(fd); throw std::runtime_error("cannot open scratch file"); }
        }
        return file.get();
    }
    std::vector<Id> starts{0};
    std::vector<std::uint64_t> sizes{0};
    Id expressions = 0;
    Id window = 0;
    std::uint64_t rows = 0;

    void use(Id id) {
        if (id >= expressions) throw std::runtime_error("forward expression reference");
        if (id >= starts.back()) return;
        auto& hit = recent_uses[(id * 2654435761u) >> (32-18)];
        if (hit.id == id && hit.window == window) return;
        hit = {id, window};
        if (fwrite(&hit, sizeof(hit), 1, bucket(id)) != 1)
            throw std::runtime_error("cannot write last-use data");
        scratch_bytes += sizeof(hit);
    }

    void count_row(std::size_t bytes) {
        if (rows == next_boundary) {
            next_boundary += rows_per_window;
            ++window;
            starts.push_back(expressions);
            sizes.push_back(0);
        }
        sizes.back() += bytes;
        ++rows;
    }

    void line(std::string_view s, size_t bytes) {
        count_row(bytes);
        // Walk quoted tokens to avoid interpreting keys inside a string literal.
        // The actual Lean parser independently validates every row.
        const char *p = s.data(), *end = p + s.size();
        bool entry = false;
        Id entry_id = 0;
        while (p < end) {
            if (*p++ != '"') continue;
            auto start = p;
            while (p < end && *p != '"') {
                if (*p++ == '\\' && p < end) ++p;
            }
            if (p == end) throw std::runtime_error("unterminated string");
            std::string_view key(start, p++);
            while (p < end && (*p == ' ' || *p == '\t')) ++p;
            if (p == end || *p != ':') continue;
            ++p;
            while (p < end && (*p == ' ' || *p == '\t')) ++p;
            if (p == end || *p < '0' || *p > '9') continue;
            bool ref = key=="arg" || key=="fn" || key=="type" || key=="value" ||
                key=="body" || key=="rhs" || key=="struct" || key=="expr";
            if (!ref && key != "ie") continue;
            Id id;
            auto n = std::from_chars(p, end, id);
            if (n.ec != std::errc{}) throw std::runtime_error("unrepresentable index");
            p = n.ptr;
            if (ref) use(id);
            else { entry = true; entry_id = id; }
        }
        if (entry) bind(entry_id);
    }

    void bind(Id id) {
        if (id != expressions || expressions == std::numeric_limits<Id>::max())
            throw std::runtime_error("expected dense expression IDs fitting uint32");
        ++expressions;
    }

    void write(const fs::path& dir) {
        std::vector<std::vector<Id>> keep(starts.size()), drop(starts.size());
        std::size_t born = 0;
        for (std::size_t slot = 0; slot < buckets.size(); ++slot) {
            auto& file = buckets[slot];
            if (!file) continue;
            if (fseek(file.get(), 0, SEEK_SET) != 0) throw std::runtime_error("cannot rewind scratch file");
            const Id first = static_cast<Id>(slot) << bucket_bits;
            std::vector<Id> last(std::min(bucket_size, expressions-first));
            std::array<Use, 4096> buffer;
            size_t n;
            while ((n=fread(buffer.data(), sizeof(Use), buffer.size(), file.get())) > 0)
                for (size_t i=0; i<n; ++i) last.at(buffer[i].id-first) = buffer[i].window;
            if (ferror(file.get())) throw std::runtime_error("cannot read last-use data");
            file.reset();
            for (Id offset = 0; offset < last.size(); ++offset) {
                if (last[offset] == 0) continue;
                Id id = first + offset;
                while (born+1 < starts.size() && starts[born+1] <= id) ++born;
                keep[born].push_back(id);
                drop[last[offset]].push_back(id);
            }
        }
        std::uint64_t live=0, peak=0, carried=0;
        fs::create_directories(dir);
        std::ofstream manifest(dir / "sizes");
        manifest.exceptions(std::ios::failbit | std::ios::badbit);
        std::array<char, 64 * 1024> encoded;
        for (std::size_t w=0; w<starts.size(); ++w) {
            manifest << sizes[w] << '\n';
            std::ofstream f(dir / (std::to_string(w)+".plan"), std::ios::binary);
            f.exceptions(std::ios::failbit | std::ios::badbit);
            std::size_t used = 0;
            auto flush = [&] {
                f.write(encoded.data(), used);
                used = 0;
            };
            auto word = [&](Id v) {
                encoded[used++] = char(v);
                encoded[used++] = char(v >> 8);
                encoded[used++] = char(v >> 16);
                encoded[used++] = char(v >> 24);
                if (used == encoded.size()) flush();
            };
            word(static_cast<Id>(drop[w].size()));
            for (auto id : drop[w]) word(id);
            for (auto id : keep[w]) word(id);
            if (used != 0) flush();
            f.close();
            live -= drop[w].size();
            live += keep[w].size();
            peak = std::max(peak, live);
            carried += keep[w].size();
        }
        manifest.close();
        std::cout << "rows=" << rows << " expressions=" << expressions << " windows=" << starts.size()
                  << " scratch_bytes=" << scratch_bytes << " cross_window_ids=" << carried << " peak_live_at_boundary=" << peak << '\n';
    }
};

// Parse complete rows in the read buffer. Keep only the unfinished row between
// reads, including for pipes and inputs whose final row has no newline.
static void read_rows(Lifetimes& life, std::uint64_t& seen_rows) {
    std::vector<char> block(1u << 20);
    std::string spanning;
    auto consume = [&](std::string_view row, std::size_t bytes) {
        while (!row.empty() && row.back() == '\r') row.remove_suffix(1);
        ++seen_rows;
        life.line(row, bytes);
    };
    for (;;) {
        const auto n = read(STDIN_FILENO, block.data(), block.size());
        if (n < 0) {
            if (errno == EINTR) continue;
            throw std::runtime_error("read failed");
        }
        if (n == 0) {
            if (!spanning.empty()) consume(spanning, spanning.size());
            return;
        }
        const char* p = block.data();
        const char* end = p + n;
        while (p < end) {
            if (spanning.empty()) {
                Id arg, fn, id;
                if (const auto* next = read_application(p, end, arg, fn, id)) {
                    ++seen_rows;
                    life.count_row(next - p);
                    life.use(arg);
                    life.use(fn);
                    life.bind(id);
                    p = next;
                    continue;
                }
            }
            const auto* newline = static_cast<const char*>(std::memchr(p, '\n', end - p));
            if (!newline) {
                spanning.append(p, end - p);
                break;
            }
            if (spanning.empty()) {
                const auto size = static_cast<std::size_t>(newline - p);
                consume({p, size}, size + 1);
            } else {
                spanning.append(p, newline - p);
                consume(spanning, spanning.size() + 1);
                spanning.clear();
            }
            p = newline + 1;
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 4) {
        std::cerr << "usage: retention PLAN_DIR [ROWS_PER_WINDOW [FIRST_WINDOW_ROWS]] < solution.ndjson\n";
        return 2;
    }
    Id window_rows = 1u << 20;
    auto read_count = [](const char* arg, Id& count) {
        const char* end = arg + std::strlen(arg);
        auto n = std::from_chars(arg, end, count);
        return n.ec == std::errc{} && n.ptr == end && count;
    };
    if (argc >= 3 && !read_count(argv[2], window_rows)) return 2;
    Id first_window_rows = window_rows;
    if (argc == 4 && !read_count(argv[3], first_window_rows)) return 2;
    std::uint64_t seen_rows = 0;
    try {
        Lifetimes life(argv[1]);
        life.rows_per_window = window_rows;
        life.next_boundary = first_window_rows;
        read_rows(life, seen_rows);
        life.write(argv[1]);
    } catch (const std::exception& e) {
        std::cerr << "line " << seen_rows << ": " << e.what() << '\n';
        return 1;
    }
}
