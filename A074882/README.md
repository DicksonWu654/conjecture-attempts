# A074882 strict inequality

For a positive integer $n$, count the integers from 1 through $\sigma(n)=\sum_{d\mid n}d$ that are coprime to $n$. The count is strictly less than $n$ when $n$ has two distinct prime divisors. For $n=1$ and prime powers the count equals $n$. The Lean result proves the strict case. [A074882](https://oeis.org/A074882) · [A000961](https://oeis.org/A000961)

## Proof

For a finite set of primes $S$, let $C_S(x)$ count integers from 1 through $x$ divisible by none of those primes. Put $D_S=\prod_{r\in S}(1-1/r)$ and $E_S(x)=C_S(x)-xD_S$. Adding a prime $p$ subtracts exactly $C_S(x/p)$ from the count, so $E_{S\cup\{p\}}(x)=E_S(x)-E_S(x/p)$. The empty-set error $\lfloor x\rfloor-x$ lies in $(-1,0]$. For a singleton the difference has absolute value less than 1. Induction then gives $|E_S(x)|<2^{|S|-1}$ for every nonempty $S$ and $x\ge0$. Lean uses rational cutoffs.

Take $S$ to be the prime divisors of $n$ and put $A_r=r^{v_r(n)}$, $B_r=A_r-1/r$. The geometric sums in $\sigma(n)$ give $\sigma(n)D_S=\prod_{r\in S}B_r$, while $n=\prod_{r\in S}A_r$. For distinct primes $p,q\in S$,

$$
A_pA_q-B_pB_q=\frac{pA_p+qA_q-1}{pq}
\ge 2+\frac{(p-q)^2-1}{pq}\ge 2.
$$

For all the other primes $0\le B_r\le A_r$ and $A_r\ge2$. Hence $n-\sigma(n)D_S\ge2^{|S|-1}$. The strict error bound at $x=\sigma(n)$ puts the count below $n$.

## Prior work

Ashwin Sah posed the equivalent order-statistic statement as Problem 1 of the 2018 USA IMO Team Selection Test, administered in December 2017. The $n$-th positive integer coprime to $n$ exceeds $\sigma(n)$ exactly when fewer than $n$ values are counted through that cutoff. Evan Chen’s notes include a short block-counting solution. The second solution, credited to Borsenco and Chen, uses the same density product, error bound, and prime-gap estimate as the Lean proof. This is a formalization of a known olympiad theorem. [Contest paper](https://web.evanchen.cc/exams/IMO-2018-TST.pdf#page=1) · [Solutions](https://web.evanchen.cc/exams/sols-TST-IMO-2018.pdf#page=3) · [2020 discussion](https://math.stackexchange.com/questions/3775883/usa-tst-2018-p1-prove-that-the-n-textth-smallest-positive-integer-relati)

## Reproduce

```sh
cd A074882
lake exe cache get
lake build
```
