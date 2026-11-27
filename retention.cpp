// Plan expression-table eviction at fixed line boundaries in a lean4export 3.1 file.
// The checker treats this plan as a hint. Missing entries fail lookup.
#include <array>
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

struct Lifetimes {
    Id rows_per_window = 1u << 20;
    Id first_window_rows = 1u << 20;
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

    void line(std::string_view s, size_t bytes) {
        if (rows >= first_window_rows && (rows - first_window_rows) % rows_per_window == 0) {
            ++window;
            starts.push_back(expressions);
            sizes.push_back(0);
        }
        sizes.back() += bytes;
        ++rows;
        // The common form is about 93% of the solution. Require the entire row.
        constexpr std::string_view app = "{\"app\":{\"arg\":";
        if (s.starts_with(app)) {
            auto p = s.data() + app.size(), end = s.data() + s.size();
            Id arg, fn, id;
            auto a = std::from_chars(p, end, arg);
            if (a.ec == std::errc{} && std::string_view(a.ptr, end).starts_with(",\"fn\":")) {
                auto f = std::from_chars(a.ptr + 6, end, fn);
                if (f.ec == std::errc{} && std::string_view(f.ptr, end).starts_with("},\"ie\":")) {
                    auto i = std::from_chars(f.ptr + 7, end, id);
                    if (i.ec == std::errc{} && std::string_view(i.ptr, end) == "}") {
                        use(arg); use(fn); bind(id); return;
                    }
                }
            }
        }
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
        for (std::size_t w=0; w<starts.size(); ++w) {
            manifest << sizes[w] << '\n';
            std::ofstream f(dir / (std::to_string(w)+".plan"), std::ios::binary);
            f.exceptions(std::ios::failbit | std::ios::badbit);
            auto word = [&](Id v) {
                char bytes[4] = {char(v), char(v>>8), char(v>>16), char(v>>24)};
                f.write(bytes, 4);
            };
            word(static_cast<Id>(drop[w].size()));
            for (auto id : drop[w]) word(id);
            for (auto id : keep[w]) word(id);
            f.close();
            live -= drop[w].size();
            live += keep[w].size();
            peak = std::max(peak, live);
            carried += keep[w].size();
        }
        std::cout << "rows=" << rows << " expressions=" << expressions << " windows=" << starts.size()
                  << " scratch_bytes=" << scratch_bytes << " cross_window_ids=" << carried << " peak_live_at_boundary=" << peak << '\n';
    }
};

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
    char* line = nullptr;
    size_t capacity = 0;
    std::uint64_t seen_rows = 0;
    try {
        Lifetimes life(argv[1]);
        life.rows_per_window = window_rows;
        life.first_window_rows = first_window_rows;
        ssize_t size;
        while ((size = getline(&line, &capacity, stdin)) >= 0) {
            const size_t bytes = static_cast<size_t>(size);
            while (size && (line[size-1] == '\n' || line[size-1] == '\r')) --size;
            ++seen_rows;
            life.line({line, static_cast<size_t>(size)}, bytes);
        }
        if (ferror(stdin)) throw std::runtime_error("read failed");
        life.write(argv[1]);
    } catch (const std::exception& e) {
        std::cerr << "line " << seen_rows << ": " << e.what() << '\n';
        free(line);
        return 1;
    }
    free(line);
}
