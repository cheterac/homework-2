#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <forward_list>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <sys/stat.h>
#ifdef _WIN32
#include <direct.h>
#endif

using Point = std::pair<double, double>;
constexpr double pi = 3.14159265358979323846;

int positive_mod(int value, int modulus) {
    const int remainder = value % modulus;
    return remainder < 0 ? remainder + modulus : remainder;
}

std::string join_path(const std::string& directory, const std::string& filename) {
    if (directory.empty()) return filename;
    const char last = directory[directory.size() - 1];
    if (last == '/' || last == '\\') return directory + filename;
    return directory + "/" + filename;
}

bool is_directory(const std::string& path) {
    struct stat info;
    if (stat(path.c_str(), &info) != 0) return false;
#ifdef _WIN32
    return (info.st_mode & _S_IFDIR) != 0;
#else
    return S_ISDIR(info.st_mode);
#endif
}

void create_one_directory(const std::string& path) {
    if (is_directory(path)) return;
#ifdef _WIN32
    const int result = _mkdir(path.c_str());
#else
    const int result = mkdir(path.c_str(), 0755);
#endif
    if (result != 0 && !is_directory(path))
        throw std::runtime_error("Не удалось создать каталог: " + path);
}

void create_directories(const std::string& path) {
    std::string prefix;
    for (std::size_t i = 0; i < path.size(); ++i) {
        prefix += path[i];
        if (path[i] == '/' || path[i] == '\\') {
#ifdef _WIN32
            if (prefix.size() == 3 && prefix[1] == ':') continue;
#endif
            if (!prefix.empty()) create_one_directory(prefix);
        }
    }
    if (!path.empty()) create_one_directory(path);
}

struct SlotValue {
    bool occupied;
    int value;
    SlotValue() : occupied(false), value(0) {}
    SlotValue& operator=(int key) { occupied = true; value = key; return *this; }
    explicit operator bool() const { return occupied; }
    int operator*() const { return value; }
    bool has_value() const { return occupied; }
};

class DeterministicRandom {
    static constexpr int n_ = 624;
    std::array<std::uint32_t, n_> mt_{};
    int index_ = n_;

    void init_genrand(std::uint32_t seed) {
        mt_[0] = seed;
        for (int i = 1; i < n_; ++i)
            mt_[i] = 1812433253U * (mt_[i - 1] ^ (mt_[i - 1] >> 30)) + i;
        index_ = n_;
    }

    void init_by_array(const std::vector<std::uint32_t>& key) {
        init_genrand(19650218U);
        int i = 1, j = 0;
        int k = std::max(n_, static_cast<int>(key.size()));
        for (; k > 0; --k) {
            mt_[i] = (mt_[i] ^ ((mt_[i - 1] ^ (mt_[i - 1] >> 30)) * 1664525U))
                     + key[j] + static_cast<std::uint32_t>(j);
            ++i; ++j;
            if (i >= n_) { mt_[0] = mt_[n_ - 1]; i = 1; }
            if (j >= static_cast<int>(key.size())) j = 0;
        }
        for (k = n_ - 1; k > 0; --k) {
            mt_[i] = (mt_[i] ^ ((mt_[i - 1] ^ (mt_[i - 1] >> 30)) * 1566083941U))
                     - static_cast<std::uint32_t>(i);
            ++i;
            if (i >= n_) { mt_[0] = mt_[n_ - 1]; i = 1; }
        }
        mt_[0] = 0x80000000U;
        index_ = n_;
    }

public:
    explicit DeterministicRandom(std::uint64_t seed) {
        std::vector<std::uint32_t> key;
        do {
            key.push_back(static_cast<std::uint32_t>(seed & 0xffffffffULL));
            seed >>= 32;
        } while (seed);
        init_by_array(key);
    }

    std::uint32_t next_u32() {
        static constexpr std::uint32_t matrix_a = 0x9908b0dfU;
        static constexpr std::uint32_t upper_mask = 0x80000000U;
        static constexpr std::uint32_t lower_mask = 0x7fffffffU;
        if (index_ >= n_) {
            for (int kk = 0; kk < n_ - 397; ++kk) {
                std::uint32_t y = (mt_[kk] & upper_mask) | (mt_[kk + 1] & lower_mask);
                mt_[kk] = mt_[kk + 397] ^ (y >> 1) ^ ((y & 1U) ? matrix_a : 0U);
            }
            for (int kk = n_ - 397; kk < n_ - 1; ++kk) {
                std::uint32_t y = (mt_[kk] & upper_mask) | (mt_[kk + 1] & lower_mask);
                mt_[kk] = mt_[kk + (397 - n_)] ^ (y >> 1) ^ ((y & 1U) ? matrix_a : 0U);
            }
            std::uint32_t y = (mt_[n_ - 1] & upper_mask) | (mt_[0] & lower_mask);
            mt_[n_ - 1] = mt_[396] ^ (y >> 1) ^ ((y & 1U) ? matrix_a : 0U);
            index_ = 0;
        }
        std::uint32_t y = mt_[index_++];
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c5680U;
        y ^= (y << 15) & 0xefc60000U;
        y ^= y >> 18;
        return y;
    }

    std::uint64_t getrandbits(int bits) {
        if (bits <= 0) return 0;
        if (bits <= 32) return next_u32() >> (32 - bits);
        std::uint64_t low = next_u32();
        std::uint64_t high = next_u32() >> (64 - bits);
        return low | (high << 32);
    }

    std::uint64_t randbelow(std::uint64_t bound) {
        int bits = 0;
        for (std::uint64_t x = bound; x; x >>= 1) ++bits;
        std::uint64_t value;
        do value = getrandbits(bits); while (value >= bound);
        return value;
    }

    std::vector<std::uint64_t> sample_indices(std::uint64_t population, std::size_t count) {
        std::vector<std::uint64_t> result;
        result.reserve(count);
        std::uint64_t setsize = 21;
        if (count > 5) {
            std::uint64_t power = 1;
            while (power < count * 3) power *= 4;
            setsize += power;
        }
        if (population <= setsize) {
            std::vector<std::uint64_t> pool(population);
            std::iota(pool.begin(), pool.end(), 0);
            for (std::size_t i = 0; i < count; ++i) {
                auto j = randbelow(population - i);
                result.push_back(pool[j]);
                pool[j] = pool[population - i - 1];
            }
        } else {
            std::unordered_set<std::uint64_t> selected;
            selected.reserve(count * 2);
            for (std::size_t i = 0; i < count; ++i) {
                auto j = randbelow(population);
                while (selected.find(j) != selected.end()) j = randbelow(population);
                selected.insert(j);
                result.push_back(j);
            }
        }
        return result;
    }

    void shuffle(std::vector<int>& values) {
        for (int i = static_cast<int>(values.size()) - 1; i > 0; --i) {
            int j = static_cast<int>(randbelow(static_cast<std::uint64_t>(i + 1)));
            std::swap(values[i], values[j]);
        }
    }
};

#if __cplusplus < 201703L
constexpr int DeterministicRandom::n_;
#endif

class HashChains {
    std::vector<std::forward_list<int>> buckets_;
    bool ordered_;

public:
    HashChains(int size, bool ordered) : buckets_(size), ordered_(ordered) {}

    void insert(int key) {
        auto& chain = buckets_[positive_mod(key, static_cast<int>(buckets_.size()))];
        auto previous = chain.before_begin();
        if (ordered_) {
            for (auto current = chain.begin(); current != chain.end() && *current < key; ++current)
                ++previous;
        }
        chain.insert_after(previous, key);
    }

    std::pair<int, bool> search(int key) const {
        const auto& chain = buckets_[positive_mod(key, static_cast<int>(buckets_.size()))];
        int probes = 0;
        for (int value : chain) {
            ++probes;
            if (value == key) return {probes, true};
            if (ordered_ && value > key) break;
        }
        return {probes, false};
    }
};

std::vector<int> sample_range(std::uint64_t seed, int population, int count) {
    DeterministicRandom random(seed);
    auto indices = random.sample_indices(population, count);
    std::vector<int> result;
    result.reserve(count);
    for (auto i : indices) result.push_back(static_cast<int>(i));
    return result;
}

std::vector<int> sorted_absent(const std::unordered_set<int>& present, int limit) {
    std::vector<int> result;
    result.reserve(limit - static_cast<int>(present.size()));
    for (int key = 0; key < limit; ++key) if (present.find(key) == present.end()) result.push_back(key);
    return result;
}

std::string number(double value, int precision = 6) {
    std::ostringstream out;
    out << std::fixed << std::setprecision(precision) << value;
    return out.str();
}

std::string degrees(double angle) {
    std::ostringstream out;
    out << angle << "°";
    return out.str();
}

bool same_points(const std::vector<Point>& left, const std::vector<Point>& right) {
    if (left.size() != right.size()) return false;
    for (std::size_t i = 0; i < left.size(); ++i)
        if (std::hypot(left[i].first - right[i].first, left[i].second - right[i].second) > 1e-6) return false;
    return true;
}

void write_chain_csv(const std::string& path, const std::vector<int>& sizes,
                     const std::vector<double>& plain_miss, const std::vector<double>& ordered_miss,
                     const std::vector<double>& plain_hit, const std::vector<double>& ordered_hit) {
    std::ofstream f(path, std::ios::binary);
    f << "\xEF\xBB\xBF" << "элементов;обычная, промах;сортированная, промах;обычная, попадание;сортированная, попадание\n";
    for (std::size_t i = 0; i < sizes.size(); ++i)
        f << sizes[i] << ';' << number(plain_miss[i]) << ';' << number(ordered_miss[i])
          << ';' << number(plain_hit[i]) << ';' << number(ordered_hit[i]) << '\n';
}

struct ProbeRow {
    std::string label;
    int target = 0;
    int inserted = 0;
    double insert_mean = 0;
    double hit_mean = 0;
    double miss_mean = 0;
    bool success = true;
};

enum class Method { Linear, Quadratic, Random, Double };

struct OpenAddressing {
    int size;
    Method method;
    bool ordered;
    std::vector<SlotValue> slots;
    std::vector<int> quadratic_offsets;
    std::unordered_map<int, std::vector<int>> cache;

    OpenAddressing(int n, Method m, bool o) : size(n), method(m), ordered(o), slots(n) {
        if (method == Method::Quadratic) {
            std::int64_t period = 1;
            while (period < size) period *= 2;
            // Треугольные смещения образуют перестановку по модулю степени двойки.
            for (std::int64_t i = 0; i < period; ++i) {
                const auto offset = i * (i + 1) / 2 % period;
                if (offset < size) quadratic_offsets.push_back(static_cast<int>(offset));
            }
        }
    }

    const std::vector<int>& indices(int key) {
        auto found = cache.find(key);
        if (found != cache.end()) return found->second;
        const int home = positive_mod(key, size);
        std::vector<int> result;
        result.reserve(size);
        if (method == Method::Linear) {
            for (int i = 0; i < size; ++i) result.push_back((home + i) % size);
        } else if (method == Method::Quadratic) {
            for (int offset : quadratic_offsets) result.push_back((home + offset) % size);
        } else if (method == Method::Random) {
            std::vector<int> offsets(size - 1);
            std::iota(offsets.begin(), offsets.end(), 1);
            DeterministicRandom random(static_cast<std::uint32_t>(key) ^ 0x5A17U);
            random.shuffle(offsets);
            result.push_back(home);
            for (int offset : offsets) result.push_back((home + offset) % size);
        } else {
            // При простом N любой шаг из 1..N-1 взаимно прост с N.
            const int step = 1 + positive_mod(key, size - 1);
            for (int i = 0; i < size; ++i)
                result.push_back(static_cast<int>((home + std::int64_t(i) * step) % size));
        }
        return cache.emplace(key, std::move(result)).first->second;
    }

    std::pair<int, bool> insert(int key) {
        auto backup = ordered ? slots : std::vector<SlotValue>{};
        int probes = 0;
        int pending = key;
        while (true) {
            bool swapped = false;
            for (int index : indices(pending)) {
                ++probes;
                auto current = slots[index];
                if (!current) { slots[index] = pending; return {probes, true}; }
                if (*current == pending) return {probes, true};
                if (ordered && *current > pending) {
                    slots[index] = pending;
                    pending = *current;
                    swapped = true;
                    break;
                }
            }
            if (!swapped) {
                if (ordered) slots = std::move(backup);
                return {probes, false};
            }
        }
    }

    std::pair<int, bool> search(int key) {
        int probes = 0;
        for (int index : indices(key)) {
            ++probes;
            auto current = slots[index];
            if (!current) return {probes, false};
            if (*current == key) return {probes, true};
            if (ordered && *current > key) return {probes, false};
        }
        return {probes, false};
    }

    int count() const {
        return static_cast<int>(std::count_if(slots.begin(), slots.end(), [](const auto& x){ return x.has_value(); }));
    }
};

double mean_search(OpenAddressing& table, const std::vector<int>& keys, bool expect_found) {
    if (keys.empty()) return 0;
    std::uint64_t total = 0;
    for (int key : keys) {
        const auto result = table.search(key);
        if (result.second != expect_found) throw std::logic_error("Ошибка поиска в хеш-таблице.");
        total += result.first;
    }
    return static_cast<double>(total) / keys.size();
}

const std::array<std::tuple<std::string, Method, bool>, 6> methods = {{
    {"линейное", Method::Linear, false},
    {"квадратичное", Method::Quadratic, false},
    {"псевдослучайное", Method::Random, false},
    {"двойное хеширование", Method::Double, false},
    {"упорядоченное квадратичное", Method::Quadratic, true},
    {"упорядоченное двойное", Method::Double, true}
}};

std::vector<ProbeRow> open_experiment(std::uint32_t seed) {
    constexpr int table_size = 101;
    const std::vector<int> targets = {50, 60, 70, 80, 90};
    auto keys = sample_range(seed, 10'000'000, 90);
    std::unordered_set<int> key_set(keys.begin(), keys.end());
    DeterministicRandom miss_rng(seed + 2);
    std::vector<int> misses;
    while (misses.size() < 500) {
        int candidate = static_cast<int>(miss_rng.randbelow(10'000'000));
        if (key_set.find(candidate) == key_set.end()) misses.push_back(candidate);
    }

    std::vector<ProbeRow> rows;
    for (const auto& method_data : methods) {
        const std::string& label = std::get<0>(method_data);
        const Method method = std::get<1>(method_data);
        const bool ordered = std::get<2>(method_data);
        for (int target : targets) {
            OpenAddressing table(table_size, method, ordered);
            std::uint64_t insert_total = 0;
            int attempts = 0;
            bool success = true;
            for (int i = 0; i < target; ++i) {
                const std::pair<int, bool> result = table.insert(keys[i]);
                insert_total += result.first;
                ++attempts;
                if (!result.second) { success = false; break; }
            }
            const std::vector<int> hits(keys.begin(), keys.begin() + table.count());
            rows.push_back({label, target, table.count(),
                            attempts ? static_cast<double>(insert_total) / attempts : 0.0,
                            mean_search(table, hits, true), mean_search(table, misses, false), success});
        }
    }
    return rows;
}

void write_open_csv(const std::string& path, const std::vector<ProbeRow>& rows) {
    std::ofstream f(path, std::ios::binary);
    f << "\xEF\xBB\xBF" << "метод;запрошено;фактически вставлено;среднее проб при вставке;успешный поиск;неуспешный поиск;статус\n";
    for (const auto& r : rows)
        f << r.label << ';' << r.target << ';' << r.inserted << ';' << number(r.insert_mean)
          << ';' << number(r.hit_mean) << ';' << number(r.miss_mean) << ';'
          << (r.success ? "ок" : "сбой вставки") << '\n';
}

void write_chain_svg(const std::string& path, const std::vector<int>& sizes,
                     const std::vector<double>& plain, const std::vector<double>& ordered) {
    std::ofstream f(path);
    f << R"(<svg xmlns="http://www.w3.org/2000/svg" width="940" height="510" viewBox="0 0 940 510"><rect width="940" height="510" fill="white"/>)";
    f << R"(<text x="470" y="34" text-anchor="middle" font-family="Arial" font-size="20" font-weight="bold">Среднее число проб при поиске отсутствующего ключа</text>)";
    const double x0=88, y0=78, pw=790, ph=275;
    auto sx=[&](double x){ return x0+(x-50)/200.0*pw; };
    auto sy=[&](double y){ return y0+ph-y/26.0*ph; };
    for (int y=0;y<=25;y+=5) {
        f << "<line x1=\"88\" y1=\"" << sy(y) << "\" x2=\"878\" y2=\"" << sy(y) << "\" stroke=\"#e2e8f0\"/>";
        f << "<text x=\"74\" y=\"" << sy(y)+5 << "\" text-anchor=\"end\" font-family=\"Arial\" font-size=\"13\">" << y << "</text>";
    }
    f << R"(<line x1="88" y1="353" x2="878" y2="353" stroke="#334155"/><line x1="88" y1="78" x2="88" y2="353" stroke="#334155"/>)";
    for (int x : sizes) {
        f << "<line x1=\"" << sx(x) << "\" y1=\"78\" x2=\"" << sx(x) << "\" y2=\"353\" stroke=\"#f1f5f9\"/>";
        f << "<text x=\"" << sx(x) << "\" y=\"375\" text-anchor=\"middle\" font-family=\"Arial\" font-size=\"13\">" << x << "</text>";
    }
    auto plot=[&](const std::vector<double>& values, const char* color){
        f << "<polyline fill=\"none\" stroke=\"" << color << "\" stroke-width=\"3\" points=\"";
        for (std::size_t i=0;i<sizes.size();++i) f << sx(sizes[i]) << ',' << sy(values[i]) << ' ';
        f << "\"/>";
        for (std::size_t i=0;i<sizes.size();++i) f << "<circle cx=\"" << sx(sizes[i]) << "\" cy=\"" << sy(values[i]) << "\" r=\"5\" fill=\"" << color << "\"/>";
    };
    plot(plain,"#2563eb"); plot(ordered,"#ea580c");
    f << R"svg(<text x="483" y="410" text-anchor="middle" font-family="Arial" font-size="14">Число элементов</text><text x="24" y="215" text-anchor="middle" font-family="Arial" font-size="14" transform="rotate(-90 24 215)">Проверенные узлы</text>)svg";
    f << R"(<line x1="235" y1="423" x2="275" y2="423" stroke="#2563eb" stroke-width="3"/><text x="283" y="428" font-family="Arial" font-size="14">Обычные цепочки</text><line x1="505" y1="423" x2="545" y2="423" stroke="#ea580c" stroke-width="3"/><text x="553" y="428" font-family="Arial" font-size="14">Сортированные цепочки</text>)";
    f << R"(<text x="470" y="480" text-anchor="middle" font-family="Arial" font-size="12">10 блоков, 1500 запросов отсутствующих ключей</text></svg>)";
}

void write_open_svg(const std::string& path, const std::vector<ProbeRow>& rows) {
    const std::array<const char*,6> colors={"#2563eb","#dc2626","#16a34a","#9333ea","#0891b2","#c2410c"};
    std::ofstream f(path);
    f << R"(<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="785" viewBox="0 0 1120 785"><rect width="1120" height="785" fill="white"/><text x="560" y="34" text-anchor="middle" font-family="Arial" font-size="22" font-weight="bold">Среднее число проб в открытой адресации, N = 101</text>)";
    const int xs[]={50,60,70,80,90};
    auto ypanel=[&](bool miss){ return miss?398:68; };
    for (int panel=0;panel<2;++panel) {
        const bool miss = panel == 1;
        const int y0 = ypanel(miss), ph = 230;
        double maximum = 0;
        for (const auto& row : rows) maximum = std::max(maximum, miss ? row.miss_mean : row.hit_mean);
        const int step = std::max(1, static_cast<int>(std::ceil(maximum / 5)));
        const int ymax = 5 * step;
        f << "<text x=\"560\" y=\"" << y0-16 << "\" text-anchor=\"middle\" font-family=\"Arial\" font-size=\"16\" font-weight=\"bold\">"
          << (miss?"Среднее число проб для отсутствующего ключа":"Среднее число проб для найденного ключа") << "</text>";
        auto sx=[&](double x){return 88+(x-50)/40.0*930;};
        auto sy=[&](double y){return y0+ph-y/ymax*ph;};
        for(int y=0;y<=ymax;y+=step) {
            f << "<line x1=\"88\" y1=\"" << sy(y) << "\" x2=\"1018\" y2=\"" << sy(y) << "\" stroke=\"#e2e8f0\"/>";
            f << "<text x=\"75\" y=\"" << sy(y)+4 << "\" text-anchor=\"end\" font-family=\"Arial\" font-size=\"12\">" << y << "</text>";
        }
        f << "<line x1=\"88\" y1=\"" << y0+ph << "\" x2=\"1018\" y2=\"" << y0+ph << "\" stroke=\"#334155\"/><line x1=\"88\" y1=\"" << y0 << "\" x2=\"88\" y2=\"" << y0+ph << "\" stroke=\"#334155\"/>";
        for(int x:xs) {
            f << "<line x1=\"" << sx(x) << "\" y1=\"" << y0 << "\" x2=\"" << sx(x) << "\" y2=\"" << y0+ph << "\" stroke=\"#f1f5f9\"/>";
            f << "<text x=\"" << sx(x) << "\" y=\"" << y0+ph+22 << "\" text-anchor=\"middle\" font-family=\"Arial\" font-size=\"12\">" << x << "</text>";
        }
        f << "<text x=\"553\" y=\"" << y0+ph+48 << "\" text-anchor=\"middle\" font-family=\"Arial\" font-size=\"13\">Запрошенное число ключей</text>";
        for(std::size_t m=0;m<methods.size();++m) {
            std::vector<std::pair<int,double>> data;
            for (const auto& row : rows)
                if (row.label == std::get<0>(methods[m]))
                    data.push_back({row.target, miss ? row.miss_mean : row.hit_mean});
            f << "<polyline fill=\"none\" stroke=\"" << colors[m] << "\" stroke-width=\"2.5\" points=\"";
            for(const auto& point:data) f << sx(point.first) << ',' << sy(point.second) << ' ';
            f << "\"/>";
            for(const auto& point:data) f << "<circle cx=\"" << sx(point.first) << "\" cy=\"" << sy(point.second) << "\" r=\"4.5\" fill=\"" << colors[m] << "\"/>";
        }
    }
    for(std::size_t i=0;i<methods.size();++i) {
        int col=i%3, row=i/3, x=118+col*320, y=716+row*24;
        f << "<line x1=\"" << x << "\" y1=\"" << y << "\" x2=\"" << x+28 << "\" y2=\"" << y << "\" stroke=\"" << colors[i] << "\" stroke-width=\"3\"/>";
        f << "<text x=\"" << x+37 << "\" y=\"" << y+5 << "\" font-family=\"Arial\" font-size=\"12\">" << std::get<0>(methods[i]) << "</text>";
    }
    f << R"(<text x="560" y="770" text-anchor="middle" font-family="Arial" font-size="11" fill="#64748b">Средние значения рассчитаны отдельно для успешных и неуспешных запросов</text></svg>)";
}

void write_polyline_svg(const std::string& path, const std::string& title, const std::vector<Point>& points, const std::string& color) {
    if (points.empty()) return;
    double minx=points[0].first,maxx=minx,miny=points[0].second,maxy=miny;
    for(const auto& point:points){minx=std::min(minx,point.first);maxx=std::max(maxx,point.first);miny=std::min(miny,point.second);maxy=std::max(maxy,point.second);}
    double scale=std::min(720.0/std::max(1e-9,maxx-minx),620.0/std::max(1e-9,maxy-miny));
    std::ofstream f(path);
    f << R"(<svg xmlns="http://www.w3.org/2000/svg" width="800" height="720" viewBox="0 0 800 720"><rect width="800" height="720" fill="white"/>)";
    f << "<text x=\"400\" y=\"28\" text-anchor=\"middle\" font-family=\"Arial\" font-size=\"18\" font-weight=\"bold\">" << title << "</text><polyline fill=\"none\" stroke=\"" << color << "\" stroke-width=\"1.5\" points=\"";
    for(const auto& point:points) f << 40+(point.first-minx)*scale << ',' << 660-(point.second-miny)*scale << ' ';
    f << "\"/></svg>";
}

void write_koch_comparison_svg(const std::string& path, const std::vector<std::pair<std::string, std::vector<Point>>>& variants) {
    std::ofstream f(path);
    f << R"(<svg xmlns="http://www.w3.org/2000/svg" width="1020" height="390" viewBox="0 0 1020 390"><rect width="1020" height="390" fill="white"/>)";
    for (std::size_t i = 0; i < variants.size(); ++i) {
        const auto& points = variants[i].second;
        double minx = points.front().first, maxx = minx, miny = points.front().second, maxy = miny;
        for (const auto& point : points) {
            minx = std::min(minx, point.first); maxx = std::max(maxx, point.first);
            miny = std::min(miny, point.second); maxy = std::max(maxy, point.second);
        }
        double scale = std::min(290.0 / std::max(1e-9, maxx - minx), 290.0 / std::max(1e-9, maxy - miny));
        double panel_x = 20 + i * 340;
        f << "<text x=\"" << panel_x + 150 << "\" y=\"24\" text-anchor=\"middle\" font-family=\"Arial\" font-size=\"17\" font-weight=\"bold\">"
          << variants[i].first << "</text><polyline fill=\"none\" stroke=\"#c2410c\" stroke-width=\"1.4\" points=\"";
        for (const auto& point : points) f << panel_x + 10 + (point.first - minx) * scale << ',' << 350 - (point.second - miny) * scale << ' ';
        f << "\"/>";
    }
    f << "</svg>";
}

void koch_recursive(double length, double heading, int depth, double angle,
                    Point start, std::vector<Point>& points, std::uint64_t& calls) {
    ++calls;
    if(depth==0) {
        points.emplace_back(start.first+length*std::cos(heading), start.second+length*std::sin(heading));
        return;
    }
    double turn=angle*pi/180.0, part=length/(2+2*std::cos(turn));
    Point current=start;
    for(double offset : {0.0,turn,-turn,0.0}) {
        koch_recursive(part,heading+offset,depth-1,angle,current,points,calls);
        current=points.back();
    }
}

std::vector<Point> koch_iterative(double side,int depth,double angle,
                                  const std::vector<Point>& starts,const std::vector<double>& headings,
                                  std::uint64_t& steps) {
    struct Segment { Point start; double heading,length; };
    std::vector<Segment> segments;
    for(std::size_t i=0;i<starts.size();++i) segments.push_back({starts[i],headings[i],side});
    double turn=angle*pi/180.0, den=2+2*std::cos(turn);
    for(int d=0;d<depth;++d) {
        std::vector<Segment> next;
        for(auto s:segments) {
            ++steps;
            double part=s.length/den;
            std::array<double,4> hs={s.heading,s.heading+turn,s.heading-turn,s.heading};
            Point p=s.start;
            for(double h:hs) {
                next.push_back({p,h,part});
                p={p.first+part*std::cos(h),p.second+part*std::sin(h)};
            }
        }
        segments=std::move(next);
    }
    std::vector<Point> points;
    if(!segments.empty()) points.push_back(segments.front().start);
    for(auto s:segments) {
        ++steps;
        if(std::hypot(points.back().first-s.start.first,points.back().second-s.start.second)>1e-6) points.push_back(s.start);
        points.emplace_back(s.start.first+s.length*std::cos(s.heading),s.start.second+s.length*std::sin(s.heading));
    }
    return points;
}

std::vector<Point> koch_snowflake(int depth, double angle, const std::string& path,
                                  std::uint64_t& calls, std::uint64_t& iterative_steps) {
    double side=1.0,h=std::sqrt(3.0)/2;
    // Обходим треугольник по часовой стрелке, чтобы выступы смотрели наружу.
    std::vector<Point> starts={{0,0},{1,0},{0.5,-h}};
    std::vector<double> headings={0,-2*pi/3,-4*pi/3};
    std::vector<Point> points={starts[0]};
    for(int i=0;i<3;++i) {
        koch_recursive(side,headings[i],depth,angle,starts[i],points,calls);
    }
    auto iterative=koch_iterative(side,depth,angle,starts,headings,iterative_steps);
    if (!same_points(points, iterative)) throw std::runtime_error("Рекурсивная и итеративная снежинки Коха расходятся.");
    write_polyline_svg(path,"Снежинка Коха, угол "+degrees(angle),points,"#c2410c");
    return points;
}

const std::unordered_map<char, std::string> hilbert_rules = {
    {'A', "-BF+AFA+FB-"},
    {'B', "+AF-BFB-FA+"}
};

void hilbert_recursive(char pattern, int depth, std::string& commands,
                       std::uint64_t& calls, std::uint64_t& steps) {
    ++calls;
    if (depth == 0) return;
    for (char symbol : hilbert_rules.at(pattern)) {
        ++steps;
        if (symbol == 'A' || symbol == 'B')
            hilbert_recursive(symbol, depth - 1, commands, calls, steps);
        else
            commands.push_back(symbol);
    }
}

std::string hilbert_iterative(int depth, std::uint64_t& steps) {
    std::string text = "A";
    for (int level = 0; level < depth; ++level) {
        std::string next;
        for (char symbol : text) {
            ++steps;
            const auto rule = hilbert_rules.find(symbol);
            if (rule == hilbert_rules.end())
                next.push_back(symbol);
            else
                next += rule->second;
        }
        text = std::move(next);
    }
    std::string commands;
    for (char symbol : text) {
        ++steps;
        if (symbol != 'A' && symbol != 'B') commands.push_back(symbol);
    }
    return commands;
}

void append_segment(std::vector<Point>& points, double dx, double dy) {
    const Point start = points.back();
    points.emplace_back(start.first + dx, start.second + dy);
}

std::vector<Point> hilbert_points(const std::string& commands) {
    std::vector<Point> points = {{0, 0}};
    Point heading = {1, 0};
    for (char command : commands) {
        if (command == 'F') append_segment(points, heading.first, heading.second);
        else if (command == '+') heading = {-heading.second, heading.first};
        else if (command == '-') heading = {heading.second, -heading.first};
    }
    return points;
}

// Вправо, вниз, влево, вверх. Ось y направлена вверх.
const std::array<Point, 4> sierpinski_directions = {{{1, 0}, {0, -1}, {-1, 0}, {0, 1}}};

void sierpinski_part(int direction, int depth, std::vector<Point>& points, std::uint64_t& calls) {
    ++calls;
    if (depth == 0) return;
    const int clockwise = (direction + 1) % 4;
    const int counterclockwise = (direction + 3) % 4;
    const Point forward = sierpinski_directions[direction];
    const Point right = sierpinski_directions[clockwise];
    const Point left = sierpinski_directions[counterclockwise];

    sierpinski_part(direction, depth - 1, points, calls);
    append_segment(points, forward.first + right.first, forward.second + right.second);
    sierpinski_part(clockwise, depth - 1, points, calls);
    append_segment(points, 2 * forward.first, 2 * forward.second);
    sierpinski_part(counterclockwise, depth - 1, points, calls);
    append_segment(points, forward.first + left.first, forward.second + left.second);
    sierpinski_part(direction, depth - 1, points, calls);
}

std::vector<Point> sierpinski_curve(int depth, std::uint64_t& calls) {
    std::vector<Point> points = {{0, 0}};
    for (int direction = 0; direction < 4; ++direction) {
        sierpinski_part(direction, depth, points, calls);
        const Point current = sierpinski_directions[direction];
        const Point next = sierpinski_directions[(direction + 1) % 4];
        append_segment(points, current.first + next.first, current.second + next.second);
    }
    return points;
}

struct Triangle { std::array<Point,3> v; };
void gasket_recursive(const Triangle& t,int depth,std::vector<Triangle>& out,std::uint64_t& calls) {
    ++calls;
    if(depth==0){out.push_back(t);return;}
    auto mid=[](Point a,Point b){return Point{(a.first+b.first)/2,(a.second+b.second)/2};};
    Point ab=mid(t.v[0],t.v[1]),bc=mid(t.v[1],t.v[2]),ca=mid(t.v[2],t.v[0]);
    gasket_recursive({{{t.v[0],ab,ca}}},depth-1,out,calls);
    gasket_recursive({{{ab,t.v[1],bc}}},depth-1,out,calls);
    gasket_recursive({{{ca,bc,t.v[2]}}},depth-1,out,calls);
}
std::vector<Triangle> gasket_iterative(const Triangle& t,int depth,std::uint64_t& steps) {
    std::vector<Triangle> out;
    std::vector<std::pair<Triangle,int>> stack={{t,depth}};
    while(!stack.empty()) {
        const std::pair<Triangle, int> item = stack.back();
        stack.pop_back();
        ++steps;
        const Triangle& cur = item.first;
        const int d = item.second;
        if(d==0){out.push_back(cur);continue;}
        auto mid=[](Point a,Point b){return Point{(a.first+b.first)/2,(a.second+b.second)/2};};
        Point ab=mid(cur.v[0],cur.v[1]),bc=mid(cur.v[1],cur.v[2]),ca=mid(cur.v[2],cur.v[0]);
        stack.push_back({{{{ca,bc,cur.v[2]}}},d-1});
        stack.push_back({{{{ab,cur.v[1],bc}}},d-1});
        stack.push_back({{{{cur.v[0],ab,ca}}},d-1});
    }
    return out;
}
void write_gasket_svg(const std::string& path,const std::vector<Triangle>& tris) {
    std::ofstream f(path);
    f << R"(<svg xmlns="http://www.w3.org/2000/svg" width="720" height="650" viewBox="0 0 720 650"><rect width="720" height="650" fill="white"/>)";
    for(const auto& t:tris) {
        f << "<polygon points=\"";
        for(const auto& point:t.v) f << point.first*680+20 << ',' << 610-point.second*680 << ' ';
        f << "\" fill=\"#111827\"/>";
    }
    f << "</svg>";
}
struct Square { double x,y,s; };
void carpet_recursive(double x,double y,double side,int depth,std::vector<Square>& out,std::uint64_t& calls) {
    ++calls;
    if(depth==0){out.push_back({x,y,side});return;}
    double child=side/3;
    for(int row=0;row<3;++row) for(int col=0;col<3;++col) {
        if(row==1&&col==1) continue;
        carpet_recursive(x+col*child,y+row*child,child,depth-1,out,calls);
    }
}
std::vector<Square> carpet_iterative(double x,double y,double side,int depth,std::uint64_t& steps) {
    std::vector<Square> out;
    std::vector<std::tuple<double,double,double,int>> stack={{x,y,side,depth}};
    while(!stack.empty()) {
        const std::tuple<double, double, double, int> item = stack.back();
        stack.pop_back();
        ++steps;
        const double left = std::get<0>(item);
        const double bottom = std::get<1>(item);
        const double length = std::get<2>(item);
        const int d = std::get<3>(item);
        if(d==0){out.push_back({left,bottom,length});continue;}
        double child=length/3;
        for(int row=2;row>=0;--row) for(int col=2;col>=0;--col)
            if(row!=1||col!=1) stack.emplace_back(left+col*child,bottom+row*child,child,d-1);
    }
    return out;
}
void write_carpet_svg(const std::string& path,const std::vector<Square>& squares) {
    std::ofstream f(path);
    f << R"(<svg xmlns="http://www.w3.org/2000/svg" width="720" height="720" viewBox="0 0 720 720"><rect width="720" height="720" fill="white"/>)";
    for(auto s:squares) f << "<rect x=\"" << 20+s.x*680 << "\" y=\"" << 20+(1-s.y-s.s)*680 << "\" width=\"" << s.s*680 << "\" height=\"" << s.s*680 << "\" fill=\"#111827\"/>";
    f << "</svg>";
}

struct FractalRow {
    std::string name;
    int depth;
    std::uint64_t elements, calls, recursive_steps, iterative_steps;
};

void write_fractal_csv(const std::string& path,const std::vector<FractalRow>& rows) {
    std::ofstream f(path,std::ios::binary);
    f << "\xEF\xBB\xBF" << "структура;глубина;отрезков или элементов;вызовов рекурсивной функции;"
          "шагов рекурсивной версии;шагов итеративной версии\n";
    for (const auto& row : rows) {
        f << row.name << ';' << row.depth << ';' << row.elements << ';' << row.calls << ';';
        if (row.recursive_steps != 0) f << row.recursive_steps;
        f << ';';
        if (row.iterative_steps != 0) f << row.iterative_steps;
        f << '\n';
    }
}

void run_fractals(const std::string& out,double angle) {
    std::vector<FractalRow> rows;
    std::vector<std::pair<std::string, std::vector<Point>>> koch_comparison;
    std::vector<std::tuple<double, std::string, std::string>> koch_variants = {
        {60, "koch_60.svg", "Снежинка Коха 60°"},
        {80, "koch_80.svg", "Снежинка Коха 80°"},
        {angle, "koch_angle.svg", "Снежинка Коха " + degrees(angle) + " (параметр)"}
    };
    for(std::size_t i = 0; i < koch_variants.size(); ++i) {
        const double a = std::get<0>(koch_variants[i]);
        const std::string& name = std::get<1>(koch_variants[i]);
        const std::string& label = std::get<2>(koch_variants[i]);
        std::uint64_t calls = 0, iterative_steps = 0;
        auto points = koch_snowflake(4, a, join_path(out, name), calls, iterative_steps);
        rows.push_back({label, 4, points.size() - 1, calls, calls, iterative_steps});
        koch_comparison.push_back({i == 2 ? "Угол из параметра " + degrees(a) : degrees(a), std::move(points)});
    }
    write_koch_comparison_svg(join_path(out, "koch_comparison.svg"), koch_comparison);
    const int hilbert_depth = 4;
    std::uint64_t hilbert_calls = 0, hilbert_rec_steps = 0, hilbert_iter_steps = 0;
    std::string hilbert_commands;
    hilbert_recursive('A', hilbert_depth, hilbert_commands, hilbert_calls, hilbert_rec_steps);
    if (hilbert_commands != hilbert_iterative(hilbert_depth, hilbert_iter_steps))
        throw std::runtime_error("Рекурсивная и итеративная кривые Гильберта расходятся.");
    const auto hilbert = hilbert_points(hilbert_commands);
    write_polyline_svg(join_path(out, "hilbert.svg"), "Кривая Гильберта, порядок 4", hilbert, "#1d4ed8");
    rows.push_back({"Кривая Гильберта", hilbert_depth, hilbert.size() - 1,
                    hilbert_calls, hilbert_rec_steps, hilbert_iter_steps});

    const int sierpinski_depth = 4;
    std::uint64_t sierpinski_calls = 0;
    const auto curve = sierpinski_curve(sierpinski_depth, sierpinski_calls);
    if (curve.front() != curve.back())
        throw std::runtime_error("Кривая Серпинского должна быть замкнутой.");
    write_polyline_svg(join_path(out, "sierpinski_curve.svg"),
                       "Кривая Серпинского, порядок 4", curve, "#7c3aed");
    rows.push_back({"Кривая Серпинского", sierpinski_depth, curve.size() - 1, sierpinski_calls, 0, 0});

    double h=std::sqrt(3.0)/2;
    Triangle t{{{{0,0},{1,0},{0.5,h}}}};
    std::vector<Triangle> tris; std::uint64_t gasket_calls=0, gasket_steps=0;
    gasket_recursive(t,5,tris,gasket_calls);
    auto itris=gasket_iterative(t,5,gasket_steps);
    if (!std::equal(tris.begin(), tris.end(), itris.begin(), itris.end(),
                    [](const Triangle& a, const Triangle& b) { return a.v == b.v; }))
        throw std::runtime_error("Рекурсивная и итеративная салфетки Серпинского расходятся.");
    write_gasket_svg(join_path(out, "sierpinski_gasket.svg"),tris);
    rows.push_back({"Салфетка Серпинского",5,tris.size(),gasket_calls,gasket_calls,gasket_steps});

    std::vector<Square> squares; std::uint64_t carpet_calls=0, carpet_steps=0;
    carpet_recursive(0,0,1,3,squares,carpet_calls);
    auto isquares=carpet_iterative(0,0,1,3,carpet_steps);
    if (!std::equal(squares.begin(), squares.end(), isquares.begin(), isquares.end(),
                    [](const Square& a, const Square& b) { return a.x == b.x && a.y == b.y && a.s == b.s; }))
        throw std::runtime_error("Рекурсивный и итеративный ковры Серпинского расходятся.");
    write_carpet_svg(join_path(out, "sierpinski_carpet.svg"),squares);
    rows.push_back({"Ковёр Серпинского",3,squares.size(),carpet_calls,carpet_calls,carpet_steps});
    write_fractal_csv(join_path(out, "fractal_metrics.csv"),rows);
}

void run_chain(const std::string& out,std::uint32_t seed) {
    std::vector<int> sizes={50,100,150,200,250};
    auto all_keys=sample_range(seed,1'000'000,250);
    std::unordered_set<int> present(all_keys.begin(),all_keys.end());
    auto absent=sorted_absent(present,1'000'000);
    DeterministicRandom query_rng(seed+1);
    auto query_indices=query_rng.sample_indices(absent.size(),1500);
    std::vector<int> queries; for(auto i:query_indices) queries.push_back(absent[i]);
    std::vector<double> plain_miss, ordered_miss, plain_hit, ordered_hit;
    for(int n:sizes) {
        HashChains plain(10, false), ordered(10, true);
        for (int i = 0; i < n; ++i) {
            plain.insert(all_keys[i]);
            ordered.insert(all_keys[i]);
        }
        std::uint64_t pm = 0, om = 0, ph = 0, oh = 0;
        for (int key : queries) {
            pm += plain.search(key).first;
            om += ordered.search(key).first;
        }
        for (int i = 0; i < n; ++i) {
            ph += plain.search(all_keys[i]).first;
            oh += ordered.search(all_keys[i]).first;
        }
        plain_miss.push_back(static_cast<double>(pm) / queries.size());
        ordered_miss.push_back(static_cast<double>(om) / queries.size());
        plain_hit.push_back(static_cast<double>(ph) / n);
        ordered_hit.push_back(static_cast<double>(oh) / n);
    }
    write_chain_csv(join_path(out, "chain_results.csv"), sizes, plain_miss, ordered_miss, plain_hit, ordered_hit);
    write_chain_svg(join_path(out, "hash_chaining.svg"), sizes, plain_miss, ordered_miss);
}

int main(int argc,char** argv) try {
    double angle=80;
    std::uint32_t seed=2026;
    std::string out="outputs";
    for(int i=1;i<argc;++i) {
        std::string arg=argv[i];
        if (arg == "--angle" && i + 1 < argc) {
            const std::string value = argv[++i];
            std::size_t end;
            angle = std::stod(value, &end);
            if (end != value.size() || !std::isfinite(angle) || angle < 1 || angle > 110)
                throw std::invalid_argument("Угол должен быть числом от 1 до 110 градусов.");
        } else if (arg == "--seed" && i + 1 < argc) {
            const std::string value = argv[++i];
            if (value.empty() || value.find_first_not_of("0123456789") != std::string::npos)
                throw std::invalid_argument("Seed должен быть неотрицательным целым числом.");
            const auto parsed = std::stoull(value);
            if (parsed > std::numeric_limits<std::uint32_t>::max())
                throw std::invalid_argument("Seed должен помещаться в 32 бита.");
            seed = static_cast<std::uint32_t>(parsed);
        }
        else if(arg=="--out"&&i+1<argc) out=argv[++i];
        else { std::cerr << "Использование: solution [--angle 1..110] [--seed N] [--out DIR]\n"; return 2; }
    }
    create_directories(out);
    run_chain(out,seed);
    auto rows=open_experiment(seed);
    write_open_csv(join_path(out, "hash_results.csv"),rows);
    write_open_svg(join_path(out, "hash_open_addressing.svg"),rows);
    run_fractals(out,angle);
    std::cout << "Готово. CSV и SVG-файлы сохранены в " << out << ".\n";
    return 0;
} catch (const std::exception& error) {
    std::cerr << "Ошибка: " << error.what() << '\n';
    return 1;
}
