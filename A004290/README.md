# A004290 record inequality, partial

Let $a(n)$ be the least positive multiple of $n$ whose decimal digits are 0 and 1. Lean uses the upstream definition, with $a(0)=0$. The open question asks whether $a(n)<a(10^k-1)$ for every $n<10^k-1$. [A004290](https://oeis.org/A004290) · [Formal Conjectures statement and definition](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/OEIS/4290.lean)

| Checked theorem or family | Conclusion |
| --- | --- |
| Benchmark and existence | $a(10^k-1)=(10^{9k}-1)/9$ for every $k$. The minimum exists and is attained at every positive modulus. |
| Small exponents | Full strict inequality at $k=0,1,2$, with respective ranges empty, 0–8, and 0–98. |
| Small indices | Strict for $n<9k$ and for admissible $n=9k$. In particular $n=0$ works for $k>0$. |
| Divisors of $10^t-1$ | Strict for admissible $n$ with $n\mid 10^t-1$ and $1\le t\le k$, including the proper divisors of the benchmark modulus. |
| Divisors of $10^t+1$ | Strict for $n\mid 10^t+1$, $k\ge1$, and $0\le t<9k$. |
| Congruence to 2 | Strict for $0<n<10^t$, $t>0$, $4t<9k$, and $10^t\equiv2\pmod n$. This includes divisors of $10^k-2$ for $k\ge1$. |
| Reachable residues | Strict if $n>0$, $t+1<9k$, and a sum of powers from positions $0,\dots,t-1$ is congruent to $-10^t$ modulo $n$. |
| Prime powers | For $p$ prime and $p^e<10^k-1$, a tie is impossible. The strict inequality holds if $p^e$ divides the benchmark **value** $a(10^k-1)$. |

## Proof

Write $R_j=(10^j-1)/9$. For positive $k$, pad a candidate word to $9k$ digits and split it into nine blocks of width $k$. Modulo $10^k-1$ the word equals the sum of these blocks. The all-ones word gives sum $9R_k=10^k-1$. Every positive smaller 0–1 word gives a sum strictly between zero and that endpoint. For a proper divisor of $10^k-1$, use its decimal digits as column totals. Put a one in the first $d$ of the nine blocks in a column of total $d$. The resulting word is positive, divisible by $n$, and missing at least one digit. A smaller exponent $t$ uses the same construction and the strictly increasing benchmarks.

Two of $R_0,\dots,R_n$ agree modulo any positive $n$. Their difference is a positive 0–1 multiple with at most $n$ digits. For $n\ge10$, using $R_0,\dots,R_{n-1},10$ gives a strict comparison with $R_n$. A collision with 10 gives either 10 itself or a repunit with its tens digit removed. The collision with $R_1$ would require $n\mid9$. At $k=1$ the permitted range is already below $9k$. At $k=2$ Lean checks 98 positive witnesses supplied as bit masks, plus the zero-index case.

The word $10^t+1$ supplies the plus-divisor case for $t>0$. For $t=0$ its divisors are handled by the small range. When $10^t\equiv2\pmod n$, encode each decimal digit of $n$ by four bits across four blocks. The blocks have weights $1,2,4,8$ modulo $n$, so their concatenation is divisible by $n$ and has at most $4t$ digits. In the reachable-residue case, the position $t$ supplies the leading one and the assumed residue supplies the lower digits.

For a prime power dividing $R_{9k}$, factor that repunit as $R_t(1+10^t+10^{2t})$ with $t=3k$. A prime other than 3 divides at most one factor. Both factors are smaller 0–1 words. For powers of 3 use $v_3(R_j)=v_3(j)$, so a power of 3 dividing $R_{9k}$ divides $9k$ and the linear bound applies. A tie would force divisibility of the benchmark because the minimum is attained.

More generally, the strict inequality at positive $n$ is equivalent to a nonempty proper subset of the $9k$ positions whose powers of ten sum to zero modulo $n$. This includes smaller words of the same length. The general strict record inequality remains open, including the possibility of an exceeding prime power outside the proved families.

## Prior work

David Radcliffe posed the record question on OEIS. FUNG Cheok Yin proved the benchmark formula. Wu gave the pigeonhole digit bound. The partial job’s literature search found no general proof and left priority for the special families open. An independent residue check reconstructed all 98 positive witnesses for $k=2$ and matched the benchmark and divisor families for $k=1$ through 5. [OEIS discussion](https://oeis.org/A004290/internal) · [FUNG’s benchmark proof](https://oeis.org/wiki/User%3AFUNG_Cheok_Yin/proof%28i%29_A004290) · [Wu, *Pigeonholes and Repunits*](https://doi.org/10.4169/amer.math.monthly.121.06.529)

## Reproduce

```sh
cd A004290
lake exe cache get
lake build
```
