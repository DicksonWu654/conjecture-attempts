# Partial results for Erdős #677

Let $M(n,k)$ be the least common multiple of $n+1,\ldots,n+k$. The problem asks whether the LCMs of two disjoint blocks of the same positive length are always different. Write $n$ for the earlier start and $m$ for the later start, so $n+k\le m$. Call an equality of the two LCMs a collision. The unrestricted problem remains open in this work, including the full cases at lengths five and six. [Erdős #677](https://www.erdosproblems.com/677) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/677.lean)

## What Lean proves

| Result | Scope |
| --- | --- |
| Length-five small cofactor | No collision if either block contains $ap^e$, with $1\le a\le8$, $p$ prime, and $e\ge1$. The starts are unbounded. For example, $54,55,56,57,58$ contains $54=2\cdot3^3$ and contains no prime power. |
| Earlier prime power | For $2\le k\le1024$, no collision if the earlier block contains a positive power of a prime. |
| Doubled pair | For $2\le k\le1024$, no collision if some later term equals twice an earlier term. |
| Collision restriction | At every positive length, a collision with either of the preceding two witnesses forces all three inequalities $k\ge1025$, $m\ge396738$, and $m<729k$. |

The length-one case follows from the two unequal single terms. The interval LCM definition is copied verbatim from Formal Conjectures. The certificate's executable LCM is proved equal to it. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Upstream definition](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean#L27)

## How the Lean proof works

At length five, the product of the five terms equals the LCM times a divisor of 24. Under equality of the two LCMs, a prime power $q=p^e$ dividing a term in either block divides a term in the other. If the small-cofactor witness is later, the earlier multiple has a smaller positive cofactor. It therefore suffices to compare an earlier $aq$ with a later $bq$, where $a<b$. For $m\ge8200$, the product comparison forces $q\ge600$ and $b\le16$. Each block's terms lie within four of its indicated multiple. Scaling by $600/q$ gives two inequalities in $a$, $b$, and the two divisors of 24. Exact arithmetic rules out all 5,888 possibilities. A separate certificate covers all disjoint pairs at $m<8200$. [Five-term proof](IntervalLCM/Five.lean) · [Finite rows](IntervalLCM/FiveRows.lean)

For a doubled pair, let $u$ be an earlier term with $2u$ in the later block. Each prime power of an odd later term $y$ divides some earlier term $x$, so it divides $|2x-y|$. This number is nonzero because $y$ is odd, and it is at most $3(k-1)$ because $x$ is within $k-1$ of $u$ and $y$ is within $k-1$ of $2u$. Thus every odd later term divides $M(0,3(k-1))$. With $j=\lfloor(k-2)/2\rfloor$, the product of $j+1$ successive odd terms divides $2^j j!M(0,3(k-1))$. Their product is at least $(m+1)^{j+1}$. The bound $M(0,h)\le3^h$ then gives $m+1\le729k$. [Dilation proof](IntervalLCM/Dilation.lean) · [Progression estimate](https://arxiv.org/pdf/0803.0290)

For an earlier prime power, transport gives a later multiple. A multiplier of two is the doubled case. A multiplier of at least three instead gives $3(n+1)\le m+k$. Comparing the LCM with binomial coefficients and bounding $M(0,k)$ by $2.98^k$ gives $100(m+1)\le298(n+k)$. The two bounds imply $m<596k$. Lean proves its numerical bound using a multinomial argument and finite checks for small arguments. [Dilation proof](IntervalLCM/Dilation.lean) · [Scale proof](IntervalLCM/Scale.lean) · [Hanson's multinomial method](https://doi.org/10.4153/CMB-1972-007-7)

The certificates use exact LCM checks and prime chains. A prime in the later block exceeds every earlier term and rules out all earlier partners. For a single later start, the checker can instead take a prime factor of a later term and test each earlier start where that prime could occur. The independent review recomputed 73,930 window LCMs covering 121,059,644 disjoint pairs in the finite rectangles for lengths 2 through 33, including the added length-five rectangle. It found zero collisions and independently checked the five prime-chain maximum gaps of 34, 36, 52, 86, and 112. In the delivered Lean proof, these chains also cover the remaining starts $m<396738$ at $k\ge1025$. [Certificate checker](IntervalLCM/Dilation.lean) · [Certificate data and bounds](IntervalLCM/Certificates.lean)

## The all-length paper argument

Pierre Dusart, *Estimates of Some Functions Over Primes without R.H.*, arXiv:1002.0442v1 (2 February 2010), Proposition 6.8, proves that for each real $x\ge396738$ there is a prime $p$ with $x<p\le x(1+1/(25\ln^2 x))$. In the range left by Lean, take $x=m$. Since $\ln m>6$, we have $25\ln^2 m>900>729$. Hence
$$
m<p\le m+\frac{m}{25\ln^2 m}<m+\frac{m}{729}<m+k.
$$
This prime divides the later LCM. It exceeds every earlier term, so it cannot divide the earlier LCM. This closes both witness-bearing cases at every length on paper. In Lean, the corresponding implication takes `ShortPrimeInterval` as an explicit hypothesis. The Palomar statements are the four unconditional results in the table. [Dusart, arXiv v1, Proposition 6.8](https://arxiv.org/pdf/1002.0442v1) · [Conditional Lean implication](Solution.lean)

## Prior work and scope

- Danesh and Bianchetti already exclude a prime power in the later block and settle adjacent blocks and lengths three and four. Their length-five transport bound and exact search through later start 150,000 together imply the two-sided cofactor result. The exact cofactor statement did not turn up in the review. The proof here uses a different argument, with exact scaled inequalities and a shorter rectangle. An earlier local Lean proof covered an earlier prime power at length five. Cambie gives the elementary length-two result. [Danesh and Bianchetti, Proposition 6, Theorems 19-21, Section 6.4, and equation (290)](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf) · [Cambie, Section 1](https://arxiv.org/pdf/2410.09138)
- The unrestricted finite LCM rectangles here lie inside Danesh and Bianchetti's published search for lengths up to 150 and later starts up to 150,000. The prime-chain coverage follows from published gap records. For cross-block multipliers of at least three, the published product ratio bound, prime gaps, and Dusart's estimate already imply exclusion. The cutoffs 1024 and 396738 describe the particular Lean certificates. [Danesh and Bianchetti, Lemma 1 and equations (5), (12), and (290)](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf) · [Prime-gap records](https://sweet.ua.pt/tos/gaps.html#c)
- The uniform doubled-pair bound $m<729k$ is the clearest apparently new step. Scaling the difference to $2x-y$ bounds it in terms of the length alone. Danesh and Bianchetti's Proposition 16 uses differences at the original gap. Their Theorem 23 gives a superlinear lower bound on the later start for sufficiently large collision lengths. Work on equal prime support gives related finiteness results, and an earlier Lean development treats fixed-gap finiteness. The independent review found no published uniform doubled-pair exclusion. [Danesh and Bianchetti](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf) · [Lebowitz-Lockard](https://arxiv.org/abs/2507.09899) · [Venkat](https://hexagonmath.org/pdf/2611.00599v1) · [Earlier Lean development](https://github.com/qrdlgit/erdos677/tree/d64211ecdc02693a11a7bf0468be10f06b6ec48d)

These results exclude specific families of inputs. Their sizes give no estimate of how hypothetical collisions are distributed. The published genus-two reduction for length five still requires a complete treatment of the relevant points, and the published length-six reduction also leaves cases open. [Danesh and Bianchetti, Sections 6.4 and 8.2](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf)

## Reproduce

From the repository root, run:

```sh
cd Erdos677
lake exe cache get
lake build
cd ..
./scripts/verify-comparator.sh Erdos677
```

The kernel certificates can take several minutes to build from scratch.
