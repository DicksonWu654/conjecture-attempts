# A366561 signed divisor sum

Let $T(n,k)$ count the pairs $1\le x,y\le n$ with $\gcd(x^2-y^2,n)=k$. For positive $n,k$ with $k\mid n$, Oudra's identity is

$$
T(n,k)=\gcd(n,2)(-1)^k\varphi(n/k)
\sum_{d\mid k}(-1)^{k/d}(k/d)\varphi(dn/k).
$$

Lean also proves the A054523 version for every positive $n,k$. Write $H(n,k)=\varphi(n/k)$ if $k\mid n$ and $0$ otherwise. Replace the two totients above by $H(n,k)$ and $H(dn,k)$. This covers the published triangle and its zero extension for $k>n$. The source supplies conventions for positive indices. [A366561](https://oeis.org/A366561) · [A054523](https://oeis.org/A054523)

If $k$ fails to divide $n$, then $T(n,k)=0$. The converse fails at $(4,2)$. Squares modulo 4 are 0 or 1, and their difference has residue 0, 1, or 3. None has gcd 2 with 4. Lean checks the cell and the negation of the universal biconditional.

## Proof

Count the pairs as residues modulo $n$. The map $(x,y)\mapsto(u,v)=(x-y,x+y)$ has coordinate product $x^2-y^2$. Its fibers correspond to solutions of $2y=v-u$. For odd $n$ every fiber has size 1. For even $n$ the size is 2 for equal parity and 0 otherwise.

On the set $S$ of residue pairs with $\gcd(uv,n)=k$, put $W=\sum_{(u,v)\in S}(-1)^{\gcd(u,n)}$. For odd $n$, all the gcds and $k$ are odd, giving $T(n,k)=(-1)^k W$. For even $n$, the fiber size is $(-1)^k\big((-1)^{\gcd(u,n)}+(-1)^{\gcd(v,n)}\big)$. This gives 2 when the parities agree and 0 when they differ. Swapping $u$ and $v$ preserves $S$, so the two signed sums are equal. In both cases $T(n,k)=\gcd(n,2)(-1)^k W$.

Fix $g=\gcd(u,n)$. Canceling $g$ and then the factor $u/g$, which is coprime to $n/g$, gives $\gcd(uv,n)=g\gcd(v,n/g)$. This requires $g\mid k$. There are $\varphi(n/g)$ choices for $u$. There are $\varphi(n/k)$ choices for $v$ modulo $n/g$, each with $g$ lifts modulo $n$. Group the sum by $g$ and substitute $d=k/g$. The A054523 form follows by the definition of $H$, with the nondivisor columns vanishing.

## Prior work

Ridouane Oudra proposed the signed form and the zero biconditional in 2025. The odd case is a direct consequence of Corollary 11 of Tóth's 2014 paper, which builds on older work of Cohen. The diagonal counts recorded since 2003 in A062803 also determine the full triangle by reduction modulo divisors followed by Möbius inversion. The review found no earlier proof of the exact signed two-index presentation. The identity is a routine counting result. [A366561 history](https://oeis.org/history?seq=A366561) · [Tóth, Corollary 11](https://cs.uwaterloo.ca/journals/JIS/VOL17/Toth/toth12.pdf) · [Cohen](https://doi.org/10.1215/S0012-7094-54-02102-X) · [A062803](https://oeis.org/A062803)

## Reproduce

```sh
cd A366561
lake exe cache get
lake build
```
