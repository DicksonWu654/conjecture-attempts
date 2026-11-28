# Erdős #677 at length five, partial

Write $M(n,k)$ for the LCM of $n+1,\ldots,n+k$. If $m\ge n+5$ and an integer in the earlier block is $p^e$ for prime $p$ and $e>0$, then $M(m,5)\ne M(n,5)$. The theorem uses the upstream `Finset.lcmInterval` definition. The case of two prime-power-free blocks at length five and the unrestricted problem remain open here. [Erdős #677](https://www.erdosproblems.com/677) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/677.lean)

## Proof

Put $P(n)=\prod_{i=1}^5(n+i)$. Every factor divides $M(n,5)$, and $M(n,5)$ divides $P(n)$. The sum of the five polynomials $P(n)/(n+i)$ with coefficients $1,-4,6,-4,1$ is 24. Multiply the identity by $M(n,5)$. Each summand is now a multiple of $P(n)$, so $P(n)\mid24M(n,5)$.

If the LCMs agree and $q=p^e$ is in the earlier block, a term of the later block is divisible by $q$. Disjointness makes that term at least $2q$. Thus $m+5\ge2(n+1)$. For $n\ge75$ this gives $10(m+5)\ge19(n+5)$, which implies $10(m+i)\ge19(n+i)$ for every $1\le i\le5$. The same termwise inequalities hold when $n<75$ and $m\ge146$. Since $(19/10)^5>24$, they imply $P(m)>24P(n)$, contrary to $P(m)\le24M(m,5)=24M(n,5)\le24P(n)$.

In the remaining rectangle $0\le n<75$ and $0\le m<146$, Lean checks every disjoint pair by kernel reduction.

## Prior work

Cambie treats length two. Danesh and Bianchetti analyze lengths three and four and exclude prime powers in the later block of any collision. Their work supplies related product bounds. A linked Lean project formalizes prime-power support and other reductions. The partial job found no earlier statement of the length-five exclusion with a prime power in the earlier block. [Erdős forum](https://www.erdosproblems.com/forum/thread/677) · [Cambie](https://arxiv.org/abs/2410.09138) · [Danesh and Bianchetti, §§5-6 and 8](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf) · [Related Lean project](https://github.com/qrdlgit/erdos677)

## Reproduce

```sh
cd Erdos677
lake exe cache get
lake build
```
