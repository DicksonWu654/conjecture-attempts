#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef __uint128_t u128;

static const u64 powers[] = {
    1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000,
    1000000000, 10000000000, 100000000000, 1000000000000, 10000000000000,
    100000000000000, 1000000000000000, 10000000000000000, 100000000000000000,
    1000000000000000000, UINT64_C(10000000000000000000)
};

static unsigned int digits(u64 n)
{
    unsigned int length = 1;
    while (length < 19 && n >= powers[length]) ++length;
    return length;
}

static uint16_t *sieve(unsigned int limit)
{
    uint16_t *smallest = calloc(limit / 2 + 1, sizeof(*smallest));
    if (!smallest) exit(1);
    for (unsigned int p = 3; p <= limit / p; p += 2)
        if (smallest[p / 2] == 0)
            for (unsigned int multiple = p * p; multiple <= limit; multiple += 2 * p)
                if (smallest[multiple / 2] == 0) smallest[multiple / 2] = p;
    return smallest;
}

static int matches(unsigned int n, unsigned int scale, const uint16_t *smallest)
{
    unsigned int remaining = n;
    unsigned int prefix = 0;
    while (remaining > 1) {
        unsigned int p = remaining % 2 == 0 ? 2 : smallest[remaining / 2];
        if (p == 0) p = remaining;
        unsigned int e = 0;
        do {
            remaining /= p;
            ++e;
        } while (remaining % p == 0);
        u64 prime_scale = powers[digits(p)];
        unsigned int exponent_scale = powers[digits(e)];
        u64 block_scale = prime_scale * exponent_scale;
        if (block_scale > scale) return 0;
        scale /= block_scale;
        u64 appended = prefix * block_scale + p * (u64)exponent_scale + e;
        if (appended != n / scale) return 0;
        prefix = appended;
    }
    return scale == 1;
}

static void interval(void)
{
    enum { LIMIT = 100000000 };
    uint16_t *smallest = sieve(LIMIT);
    unsigned int scale = 10;
    unsigned int hits = 0;
    for (unsigned int n = 2; n <= LIMIT; ++n) {
        if (n == scale) scale *= 10;
        if (matches(n, scale, smallest)) {
            printf("hit n=%u\n", n);
            ++hits;
        }
        if (n % 10000000 == 0) {
            printf("interval complete through n=%u hits=%u\n", n, hits);
            fflush(stdout);
        }
    }
    free(smallest);
}

static int is_prime(u64 n)
{
    if (n < 2 || n % 2 == 0) return n == 2;
    for (u64 d = 3; d <= n / d; d += 2)
        if (n % d == 0) return 0;
    return 1;
}

struct tuple_search {
    const unsigned int *primes;
    size_t prime_count;
    u64 prefixes;
    u64 roots;
    u64 hits;
    u64 lowest;
    u64 factors[9];
    unsigned int exponents[9];
};

static int compare(u64 product, u64 p, unsigned int e, u64 scale, u64 offset)
{
    u64 encoded = offset + p * scale;
    u128 value = product;
    for (unsigned int i = 0; i < e; ++i) {
        value *= p;
        if (value > encoded) return 1;
    }
    return value == encoded ? 0 : -1;
}

static void check_last(struct tuple_search *search, unsigned int depth,
                       u64 prefix, u64 product, unsigned int remaining, u64 after)
{
    for (unsigned int k = 1; k <= 2 && k < remaining; ++k) {
        u64 scale = powers[k];
        u64 place = powers[remaining - k - 1];
        u64 lo = place > after ? place : after + 1;
        u64 hi = 10 * place - 1;
        if (lo > hi) continue;

        for (unsigned int e = powers[k - 1]; e < scale && e < 64; ++e) {
            u64 offset = prefix * powers[remaining] + e;
            u64 candidate;
            if (e == 1) {
                if (product <= scale) continue;
                u64 coefficient = product - scale;
                if (offset % coefficient) continue;
                candidate = offset / coefficient;
                if (candidate < lo || candidate > hi) continue;
            } else {
                if (compare(product, lo, e, scale, offset) > 0) break;
                if (compare(product, hi, e, scale, offset) < 0) continue;
                u64 left = lo, right = hi;
                while (left < right) {
                    u64 mid = left + (right - left) / 2;
                    if (compare(product, mid, e, scale, offset) < 0) left = mid + 1;
                    else right = mid;
                }
                if (compare(product, left, e, scale, offset) != 0) continue;
                candidate = left;
            }
            u64 n = offset + candidate * scale;
            if (n < search->lowest) continue;
            ++search->roots;
            if (!is_prime(candidate)) continue;
            ++search->hits;
            printf("hit n=%" PRIu64 " factors=", n);
            for (unsigned int i = 0; i < depth; ++i)
                printf("%" PRIu64 "^%u*", search->factors[i], search->exponents[i]);
            printf("%" PRIu64 "^%u\n", candidate, e);
            fflush(stdout);
        }
    }
}

static void extend(struct tuple_search *search, unsigned int depth, u64 prefix,
                   u64 product, unsigned int remaining, size_t start)
{
    ++search->prefixes;
    u64 after = start ? search->primes[start - 1] : 1;
    check_last(search, depth, prefix, product, remaining, after);
    if (remaining < 4) return;
    u64 upper = (prefix + 1) * powers[remaining] - 1;
    u64 max_prime = powers[(remaining - 2) / 2] - 1;
    for (size_t i = start; i < search->prime_count; ++i) {
        u64 p = search->primes[i];
        if (p > max_prime || (u128)product * p * p > upper) break;
        unsigned int p_digits = digits(p);
        u64 prime_prefix = prefix * powers[p_digits] + p;
        u128 next_product = product;
        for (unsigned int e = 1; ; ++e) {
            next_product *= p;
            if (next_product * (p + 1) > upper) break;
            unsigned int e_digits = e < 10 ? 1 : 2;
            unsigned int suffix = remaining - p_digits - e_digits;
            if (suffix < p_digits + 1) break;
            u64 next_prefix = prime_prefix * powers[e_digits] + e;
            u64 low = next_prefix * powers[suffix];
            u64 high = low + powers[suffix] - 1;
            if (high < search->lowest || next_product * (p + 1) > high) continue;
            if (high / next_product == (low - 1) / next_product) continue;
            search->factors[depth] = p;
            search->exponents[depth] = e;
            extend(search, depth + 1, next_prefix, next_product, suffix, i + 1);
        }
    }
}

static void tuples(unsigned int first, unsigned int last)
{
    unsigned int bound = powers[(last - 2) / 2] - 1;
    uint16_t *smallest = sieve(bound);
    size_t count = 1;
    for (unsigned int p = 3; p <= bound; p += 2)
        count += smallest[p / 2] == 0;
    unsigned int *primes = malloc(count * sizeof(*primes));
    if (!primes) exit(1);
    primes[0] = 2;
    size_t index = 1;
    for (unsigned int p = 3; p <= bound; p += 2)
        if (smallest[p / 2] == 0) primes[index++] = p;
    free(smallest);

    for (unsigned int length = first; length <= last; ++length) {
        struct tuple_search search = {
            .primes = primes,
            .prime_count = count,
            .lowest = powers[length - 1]
        };
        if (length == 9) ++search.lowest;
        printf("tuples start digits=%u\n", length);
        fflush(stdout);
        extend(&search, 0, 0, 1, length, 0);
        printf("tuples complete digits=%u range=%" PRIu64 "..%" PRIu64
               " prefixes=%" PRIu64 " integer_roots=%" PRIu64 " hits=%" PRIu64 "\n",
               length, search.lowest, powers[length] - 1,
               search.prefixes, search.roots, search.hits);
        fflush(stdout);
    }
    free(primes);
}

int main(int argc, char **argv)
{
    if (argc == 2 && strcmp(argv[1], "interval") == 0) {
        interval();
        return 0;
    }
    if (argc == 4 && strcmp(argv[1], "tuples") == 0) {
        char *end;
        unsigned long first = strtoul(argv[2], &end, 10);
        if (end == argv[2] || *end || first < 9) return 2;
        unsigned long last = strtoul(argv[3], &end, 10);
        if (end == argv[3] || *end || last < first || last > 19) return 2;
        tuples(first, last);
        return 0;
    }
    return 2;
}
