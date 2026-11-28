#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>

int main(void)
{
    enum { LAST_INDEX = 1000, PRIME_BOUND = 8000000, TRIAL_BOUND = 1000 };
    unsigned char *composite = calloc(PRIME_BOUND + 1, 1);
    if (!composite) return 1;
    for (unsigned int p = 2; p <= PRIME_BOUND / p; ++p)
        if (!composite[p])
            for (unsigned int m = p * p; m <= PRIME_BOUND; m += p)
                composite[m] = 1;
    mpz_t previous, product, small_primes, gcd;
    mpz_inits(previous, product, small_primes, gcd, NULL);
    mpz_set_ui(previous, 1);
    mpz_set_ui(small_primes, 1);
    for (unsigned int p = 2; p <= TRIAL_BOUND; ++p)
        if (!composite[p]) mpz_mul_ui(small_primes, small_primes, p);

    unsigned int next = 2;
    unsigned int primes_used = 0;
    unsigned int screened = 0;
    unsigned int tested = 0;
    unsigned int hits = 0;
    for (unsigned int n = 2; n <= LAST_INDEX; ++n) {
        mpz_set_ui(product, 1);
        for (unsigned int k = 0; k < n; ++k) {
            while (next <= PRIME_BOUND && composite[next]) ++next;
            if (next > PRIME_BOUND) return 1;
            mpz_mul_ui(product, product, next++);
            ++primes_used;
        }
        mpz_sub(previous, product, previous);
        if (mpz_sgn(previous) <= 0) return 1;
        if (n <= 5) gmp_printf("a(%u)=%Zd\n", n, previous);
        if (n > 2) {
            mpz_gcd(gcd, previous, small_primes);
            if (mpz_cmp_ui(gcd, 1) != 0) {
                ++screened;
            } else {
                ++tested;
                int result = mpz_probab_prime_p(previous, 32);
                if (result) {
                    ++hits;
                    gmp_printf("hit n=%u gmp=%d a(n)=%Zd\n", n, result, previous);
                }
            }
        }
        if (n % 100 == 0) {
            printf("through n=%u primes=%u last_prime=%u gcd_screened=%u primality_tested=%u hits=%u\n",
                   n, primes_used, next - 1, screened, tested, hits);
            fflush(stdout);
        }
    }
    mpz_clears(previous, product, small_primes, gcd, NULL);
    free(composite);
    return 0;
}
