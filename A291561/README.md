# A291561 closed form

Let $T(r,c)$ be $(2r-1)!$ times the coefficient of $x^{2r-1}y^{2c-1}$ in $\arcsin(y\sin x)$. The sequence is $a(n)=-T(n+1,n)$ for $n\ge1$. Lean proves Scheuerle's expression

$$
a(n)=\frac{4^n n\,\Gamma(n-1/2)\Gamma(n+3/2)}{3\pi}
=\frac{n(2n-2)!(2n+2)!}{3\,4^n(n-1)!(n+1)!}.
$$

The Lean definition uses the formal substitution inverse of the sine series over the rationals. The outer power-series variable represents $y$, the inner one $x$. [A291561](https://oeis.org/A291561) · [A291560](https://oeis.org/A291560)

## Proof

Let $A(z)$ be the inverse sine series. Differentiating $\sin A(z)=z$ gives $\cos(A(z))A'(z)=1$. With $\sin^2 A+\cos^2 A=1$, differentiating once more yields $(1-z^2)A''=zA'$. Its constant and linear coefficients are 0 and 1. Comparing coefficients gives $(j+2)(j+1)[z^{j+2}]A=j^2[z^j]A$. Thus the coefficient of $z^{2m+1}$ is $(2m)!/(4^m(m!)^2(2m+1))$. [DLMF arcsine expansion](https://dlmf.nist.gov/4.24.E1)

Only the term with $m=n-1$ contributes to $y^{2n-1}$. To obtain $x^{2n+1}$ in $(\sin x)^{2n-1}$, take $-x^3/6$ from one factor and $x$ from each of the others. This gives $-(2n-1)/6$. Multiplication by $-(2n+1)!$ and the arcsine coefficient gives $(2n+1)!(2n-2)!/(6\,4^{n-1}((n-1)!)^2)$, which simplifies to the factorial form above. [DLMF sine expansion](https://dlmf.nist.gov/4.19.E1)

Starting at $\Gamma(1/2)=\sqrt\pi$ and applying the gamma recurrence yields $\Gamma(m+1/2)=\sqrt\pi(2m)!/(4^m m!)$. Use $m=n-1$ and $m=n+1$ to obtain the gamma expression, including $n=1$. [Gamma recurrence](https://dlmf.nist.gov/5.5.E1) · [Half-integer value](https://dlmf.nist.gov/5.4.E6)

## Prior work

The main diagonal of A291560 was already recorded in 2017. Its later finite sum for the entire triangle also specializes to this diagonal. Sequence Machine reports an equivalent double-factorial formula from 2022, supported by 18 matching terms. Its Lean page gives a program without an equivalence proof. The review found no prior proof of the exact closed form in the sources checked. The derivation is routine coefficient extraction. [A291560 history](https://oeis.org/history?seq=A291560) · [A291561 history](https://oeis.org/history?seq=A291561) · [Sequence Machine](https://sequencedb.net/s/A291561) · [Sequence Machine program](https://sequencedb.net/lean/A291561#P14283478984760239409)

## Reproduce

```sh
cd A291561
lake exe cache get
lake build
```
