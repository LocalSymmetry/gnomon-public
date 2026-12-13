// Exact, finite separation tests for power sums on integer partitions.
// Build with GCC or Clang in C++17 mode. No external libraries.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Key = __uint128_t;
using Count = std::uint64_t;

// We need only rows through n=102 and columns through r=7.
Count choose(int x, int r) {
    if (r > x) return 0;
    Count value = 1;
    for (int i = 1; i <= r; ++i) value = value * (x + 1 - i) / i;
    return value;
}

Count partition_count(int n) {
    std::vector<Count> count(n + 1);
    count[0] = 1;
    for (int x = 1; x <= n; ++x)
        for (int t = x; t <= n; ++t) count[t] += count[t - x];
    return count[n];
}

// Walk partitions by increasing non-unit parts. At each node the remainder
// may be filled with ones in exactly one way. Ones contribute zero to the key.
template<class T>
void enumerate(int remaining, int least, T key,
               const std::vector<T>& weight, std::vector<T>& keys) {
    keys.push_back(key);
    for (int x = least; x <= remaining; ++x)
        enumerate(remaining - x, x, key + weight[x], weight, keys);
}

template<class T>
void verify_keys(int n, int k, const std::vector<T>& weight) {
    std::vector<T> keys;
    Count total = partition_count(n);
    keys.reserve(total);
    enumerate(n, 2, T(0), weight, keys);
    if (keys.size() != total) throw std::runtime_error("partition count mismatch");
    std::sort(keys.begin(), keys.end());
    if (std::adjacent_find(keys.begin(), keys.end()) != keys.end())
        throw std::runtime_error("repeated key, cannot certify separation");
    std::cout << "k=" << k << " n=" << n << " distinct=" << total << std::endl;
}

void check(int n, int k) {
    // Mixed-radix digits sum_i binom(part_i, r), r = 2,...,k.
    // The digit upper bounds follow by counting all r-subsets.
    std::vector<Key> weight(n + 1);
    Key place = 1;
    for (int r = 2; r <= k; ++r) {
        Count base = choose(n, r) + 1;
        if (place > ~Key(0) / base) throw std::overflow_error("key too wide");
        for (int x = 2; x <= n; ++x) weight[x] += place * choose(x, r);
        place *= base;
    }
    verify_keys(n, k, weight);
}

// At order 7, distinct projections certify distinct vectors. A repeated
// projection would be inconclusive and triggers a hard failure. All arithmetic
// for this projection is unsigned, deliberately modulo 2^64.
void check_seven() {
    const int n = 102;
    std::vector<Count> weight(n + 1);
    Count coefficient = 0x9e3779b97f4a7c15ULL;
    for (int r = 1; r <= 7; ++r) {
        coefficient = coefficient * 6364136223846793005ULL + 1442695040888963407ULL;
        if (r >= 2) {
            for (int x = 2; x <= n; ++x) weight[x] += coefficient * choose(x, r);
        }
    }
    verify_keys(n, 7, weight);
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--seven") {
        check_seven();
        return 0;
    }
    if (argc != 1) return 2;
    const int last_unique[] = {0, 0, 5, 13, 27, 47, 89};
    for (int k = 2; k <= 6; ++k) check(last_unique[k], k);
}
