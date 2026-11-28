# Finite searches

These runs found no counterexample or new prime in the reported ranges. GCC and G++ build the search programs. The sweep programs use GMP. Python 3 runs the independent checks.

| Source | Checked range | Method |
| --- | --- | --- |
| [A071524](https://oeis.org/A071524) | Matrix sizes 29–16,384 inclusive | Each parity reduces to a nested family of determinant blocks. Eliminate modulo 65,521 and retest zeros modulo 65,519. If necessary, use exact Bareiss elimination. The independent check recovers the 14 known singular sizes in 2–128. |
| [A067599](https://oeis.org/A067599) | 2–100,000,000 and 100,000,001–9,999,999,999,999,999,999 inclusive | Sieve the first interval. For the second, enumerate increasing prime tuples with digit and divisibility bounds, then solve for the last prime by exact integer arithmetic. |
| [A100474](https://oeis.org/A100474) | Computed indices 2–1,000 and tested 3–1,000 | Generate 500,499 primes ending at 7,376,497 and apply the recurrence. The independent check found proper divisors for 917 terms and strong Miller–Rabin compositeness witnesses for 81. |
| [A108301](https://oeis.org/A108301) | Fermat indices 28–31, with 27 for calibration | Form the Fermat numbers exactly and sum their decimal digits. GMP and Python’s decimal implementation agreed. The digit sums at 28–31 were 363,621,635, 727,264,094, 1,454,462,846, and 2,909,138,567, divisible by 5, 2, 2, and 29 respectively. |
| [A004290](https://oeis.org/A004290) | All six ranges below | Breadth-first search over residues computes the least decimal 0–1 multiple. An independent subset-sum verifier checked the six maxima and benchmarks. |

| A004290 exponent | Inclusive input range | Index attaining the maximum | Digits in maximum | Benchmark digits |
| --- | --- | --- | --- | --- |
| 1 | 0–8 | 6 | 4 | 9 |
| 2 | 0–98 | 72 | 12 | 18 |
| 3 | 0–998 | 792 | 21 | 27 |
| 4 | 0–9,998 | 7,992 | 30 | 36 |
| 5 | 0–99,998 | 76,923 | 43 | 45 |
| 6 | 0–999,998 | 729,927 | 49 | 54 |

The exhaustive run computed every positive input through 999,999, including the six benchmarks. For larger inputs, the fold search tested each $n=f(10^t-1)/q\ge999{,}999$ at its first applicable exponent, for $2\le q\le10{,}000$, $7\le t\le72$, $q\mid10^t-1$, and $f=2^u5^v<q$ with $u,v\ge0$. This gave 2,123 $(q,t)$ pairs and 58,613 parameter tuples. Two minima matched the benchmark length at exponents 32 and 44 and were verified to be strictly smaller in value.

The long-division screen covered every $2\le q\le10{,}000{,}000$ coprime to 10, totaling 3,999,999 denominators. For each denominator, put $r=\lfloor\log_{10}q\rfloor$, $H=\max\{e:2^e10^r<q\}$, and $\Delta=9r+H$. Some numerator $1\le j<q$ gave at least $\Delta$ initial fractional digits of $j/q$ without a 9. Only $q=103$ and $q=139$ attained exactly $\Delta$. This screen treats the larger-repunit family when $t>\Delta$ and $q\mid10^t-1$. Smaller periods have the finite coverage above.

## Reproduce the sweep

From the repository root, run the following. The Fermat checks require several GiB of memory.

```sh
cd searches/sweep
gcc -O3 -Wall -Wextra -Werror -o matrix matrix.c -lgmp
gcc -O3 -Wall -Wextra -Werror -o fixed fixed.c -lgmp
gcc -O3 -Wall -Wextra -Werror -o recurrence recurrence.c -lgmp
gcc -O3 -Wall -Wextra -Werror -o fermat fermat.c -lgmp
./matrix 2 8192
./matrix 8193 16384
./fixed interval
./fixed tuples 9 19
./recurrence
./fermat 27 28 29 30 31
python3 -B check_matrix.py 2 128
python3 -B check_recurrence.py
python3 -B check_fermat.py 27 28 29 30 31
```

## Reproduce the A004290 search

```sh
cd searches/a4290
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic search.cpp -o search
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic gap_search.cpp -o gap_search
./search 6 4
python3 -B fold_search.py 10000 72
./gap_search 10000000
python3 -B verify.py 6 9 19 72 97 99 792 999 7992 9999 76923 99999 729927 999999
python3 -B verify_fold_tie.py
```
