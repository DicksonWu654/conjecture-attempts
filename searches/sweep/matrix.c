#include <gmp.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned int power_mod(unsigned int a, unsigned int e, unsigned int p)
{
    unsigned int result = 1;
    while (e > 0) {
        if (e % 2 != 0) result = result * a % p;
        a = a * a % p;
        e /= 2;
    }
    return result;
}

static unsigned int entry(const unsigned char *composite, unsigned int row,
                          unsigned int col, unsigned int first_odd)
{
    unsigned int odd = first_odd + 2 * row;
    unsigned int even = 2 + 2 * col;
    return !composite[odd * odd + even * even];
}

static void rank_prefix(const unsigned char *composite, unsigned int order,
                        unsigned int first_odd, unsigned int p, bool *full)
{
    uint32_t *storage = malloc((size_t)order * order * sizeof(*storage));
    uint32_t **rows = malloc(order * sizeof(*rows));
    if (!storage || !rows) exit(1);
    for (unsigned int i = 0; i < order; ++i) {
        rows[i] = storage + (size_t)i * order;
        for (unsigned int j = 0; j < order; ++j)
            rows[i][j] = entry(composite, i, j, first_odd);
    }
    for (unsigned int n = 1; n <= order; ++n) full[n] = true;
    for (unsigned int k = 0; k < order; ++k) {
        unsigned int pivot = k;
        while (pivot < order && rows[pivot][k] == 0) ++pivot;
        for (unsigned int n = k + 1; n <= pivot; ++n) full[n] = false;
        if (pivot == order) break;
        uint32_t *pivot_row = rows[pivot];
        rows[pivot] = rows[k];
        rows[k] = pivot_row;
        unsigned int inverse = power_mod(pivot_row[k], p - 2, p);
        for (unsigned int i = k + 1; i < order; ++i) {
            uint32_t *restrict row = rows[i];
            if (row[k] == 0) continue;
            unsigned int scale = p - row[k] * inverse % p;
            for (unsigned int j = k + 1; j < order; ++j)
                row[j] = (row[j] + scale * pivot_row[j]) % p;
        }
    }
    free(rows);
    free(storage);
}

static int exact_sign(const unsigned char *composite, unsigned int order,
                      unsigned int first_odd)
{
    mpz_t *storage = malloc((size_t)order * order * sizeof(*storage));
    mpz_t **rows = malloc(order * sizeof(*rows));
    if (!storage || !rows) exit(1);
    for (unsigned int i = 0; i < order; ++i) {
        rows[i] = storage + (size_t)i * order;
        for (unsigned int j = 0; j < order; ++j)
            mpz_init_set_ui(rows[i][j], entry(composite, i, j, first_odd));
    }
    mpz_t previous, value;
    mpz_init_set_ui(previous, 1);
    mpz_init(value);
    int sign = 1;
    for (unsigned int k = 0; k + 1 < order; ++k) {
        unsigned int pivot = k;
        while (pivot < order && mpz_sgn(rows[pivot][k]) == 0) ++pivot;
        if (pivot == order) {
            sign = 0;
            break;
        }
        if (pivot != k) {
            mpz_t *swap = rows[pivot];
            rows[pivot] = rows[k];
            rows[k] = swap;
            sign = -sign;
        }
        for (unsigned int i = k + 1; i < order; ++i) {
            for (unsigned int j = k + 1; j < order; ++j) {
                mpz_mul(value, rows[i][j], rows[k][k]);
                mpz_submul(value, rows[i][k], rows[k][j]);
                mpz_divexact(rows[i][j], value, previous);
            }
        }
        mpz_set(previous, rows[k][k]);
    }
    sign *= mpz_sgn(rows[order - 1][order - 1]);
    for (size_t k = 0; k < (size_t)order * order; ++k) mpz_clear(storage[k]);
    mpz_clears(previous, value, NULL);
    free(rows);
    free(storage);
    return sign;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    char *end;
    unsigned long first = strtoul(argv[1], &end, 10);
    if (end == argv[1] || *end || first < 2) return 2;
    unsigned long last = strtoul(argv[2], &end, 10);
    if (end == argv[2] || *end || last < first || last > 16384) return 2;
    const unsigned int bound = 2 * last * last;
    unsigned char *composite = calloc((size_t)bound + 1, 1);
    bool *full = malloc((last / 2 + 1) * sizeof(*full));
    bool *fallback = malloc((last / 2 + 1) * sizeof(*fallback));
    if (!composite || !full || !fallback) return 1;
    for (unsigned int p = 2; p <= bound / p; ++p)
        if (!composite[p])
            for (unsigned int m = p * p; m <= bound; m += p)
                composite[m] = 1;

    for (unsigned int parity = 0; parity <= 1; ++parity) {
        unsigned int order = (last - parity) / 2;
        if (order == 0) continue;
        const unsigned int first_odd = 1 + 2 * parity;
        unsigned int primary_count = 0, secondary_count = 0, exact_count = 0, hits = 0;
        printf("start n=%lu..%lu parity=%u max_order=%u\n", first, last, parity, order);
        fflush(stdout);
        rank_prefix(composite, order, first_odd, 65521, full);
        for (unsigned int s = 1; s <= order; ++s) {
            unsigned int n = 2 * s + parity;
            if (n < first) continue;
            if (full[s]) {
                ++primary_count;
                continue;
            }
            rank_prefix(composite, s, first_odd, 65519, fallback);
            if (fallback[s]) {
                ++secondary_count;
                continue;
            }
            ++exact_count;
            int sign = exact_sign(composite, s, first_odd);
            printf("exact n=%u block determinant sign=%d\n", n, sign);
            if (sign == 0) ++hits;
        }
        printf("complete parity=%u primary=%u secondary=%u exact=%u singular=%u\n",
               parity, primary_count, secondary_count, exact_count, hits);
        fflush(stdout);
    }
    free(composite);
    free(full);
    free(fallback);
    return 0;
}
