#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned long trial_factor(unsigned long n)
{
    if (n % 2 == 0) return 2;
    for (unsigned long d = 3; d <= n / d; d += 2)
        if (n % d == 0) return d;
    return 0;
}

int main(int argc, char **argv)
{
    if (argc < 2) return 2;
    mpz_t fermat;
    mpz_init(fermat);
    for (int arg = 1; arg < argc; ++arg) {
        char *end;
        unsigned long n = strtoul(argv[arg], &end, 10);
        if (end == argv[arg] || *end || n > 31) return 2;
        printf("start n=%lu\n", n);
        fflush(stdout);
        mpz_set_ui(fermat, 1);
        mpz_setbit(fermat, 1UL << n);
        size_t capacity = mpz_sizeinbase(fermat, 10) + 2;
        char *decimal = malloc(capacity);
        if (!decimal) return 1;
        mpz_get_str(decimal, 10, fermat);
        uint64_t sum = 0;
        size_t digits = strlen(decimal);
        for (size_t i = 0; i < digits; ++i) sum += (unsigned)(decimal[i] - '0');
        free(decimal);
        unsigned long factor = trial_factor(sum);
        if (factor) {
            printf("n=%lu digits=%zu digit_sum=%lu composite=%lu*%lu\n",
                   n, digits, (unsigned long)sum, factor, (unsigned long)sum / factor);
        } else {
            printf("n=%lu digits=%zu digit_sum=%lu prime (trial division through sqrt)\n",
                   n, digits, (unsigned long)sum);
        }
        fflush(stdout);
    }
    mpz_clear(fermat);
    return 0;
}
