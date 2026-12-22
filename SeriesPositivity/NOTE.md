# A multiplier for the first even gap

For the [series and hypotheses](README.md), write $\preceq$ for
coefficientwise order. After replacing $x$ by $rx$ with
$r\gt 0$, the largest possible denominator at first gap $d=2m$ has the alternating
exponential through degree $d-1$, zero at $d$, and only the even exponential
terms starting at $d+2$. This is the extremal case of Engbers–Galvin–Smyth,
Corollary 5.2.

Suppose $G$ is the given denominator and $G\preceq F$. It suffices to find
$g\succeq0$ with $g(0)=1$ and $Fg\preceq1$. Indeed $u=G^{-1}$ satisfies
$u=g+(1-Gg)u$. The factor $1-Gg$ has nonnegative coefficients and zero
constant term, so induction on degree proves $u\succeq0$.

## The geometric bound

For $d\ge10$ use $r=m$, $E=e^{rx}$, $T=(rx)^d/d!$, $z=rx/(d+1)$,
$D=1-z^2$ and $N=D-z$. Bound the extremal denominator from above by

$$
F=E^{-1}-T N/D.
$$

The correction $Tz/D$ dominates every missing odd term of the alternating
exponential above $d$, since $d!/(d+i)!\le(d+1)^{-i}$.
This geometric bound makes the coefficient calculations polynomial in the shift
operator $z$.

Put $B=EN/D$. For a positive constant $c$ and index $J$, let
$S_n=c(3r)^i/i!$ with $i=\min(n,J)$ and $V=ES$. Use

$$
g=E(1+TB+T^2B^2+T^3S/D^3).
$$

The [multiplier identity](Multiplier.lean) gives

$$
1-Fg=\frac{T^3}{D^3}\left(N^3 E^3-S+T(N/D)V\right),
$$

$$
g-E=\frac{T}{D^2}\left(DNE^2+TN^2E^3+T^2 V/D\right).
$$

The coefficients of $S$ and $V$ are nondecreasing since $J\le3r$.
Write $b=r/(d+1)$ and take $b+qb^2\le q\le1$. Convolution gives
$(N/D)V\succeq(1-q)V$ and $V/D\succeq V$.
Also $V_n\ge U_n=c(4r)^i/i!$ by binomial expansion through $J$ and
monotonicity thereafter. Thus it suffices to prove

$$
S\preceq N^3 E^3+(1-q)TU,\qquad
0\preceq DNE^2+TN^2E^3+T^2U.
$$

## Uniform estimates

For $d\ge240$ take $c=1/400$, $q=2/3$ and $J=\lceil0.56d\rceil$.
All decimals below are exact. At degree $n$, dividing the coefficient of
$z^i E^a$ by that of $E^a$ gives the falling factorial
$n^{\underline i}/(a(d+1))^i$. The [polynomial bounds](Polynomial.lean)
give $N^3 E^3$ and $N^2 E^3$ at least $1/400$ and $1/100$ of $E^3$ respectively
through $1.56d$. The square bound improves to $1/2$ through $0.56d$.

The delicate range for the second inequality is $n=d+k\le1.56d$.
Let $i=\lfloor0.236d\rfloor$. Relative to $E^2$, the deficit of $DNE^2$
is at most $\max(0,k-i)/d$. At $k=i$, the ratio of the coefficient of
$TE^3$ to that of $E^2$ is at least $0.3/d$. To see this, split the
exponent $2r$ in proportions $250:59$. The term indexed by $(d,i)$
is a mode and therefore at least the sum divided by $d+i+1$.
Rescaling that term contributes
$(309/500)^d(927/118)^i\ge3/8$. Successive ratios grow by the factor
$3(d+k+1)/(2(k+1))$, giving at least $2(k-i)/d$ for $k\gt i$.
Multiplying by the improved square bound $1/2$ covers the deficit.

In the middle range $0.56d\lt k\le1.56d$, write $e_a(j)=a^j/j!$.
The [mode estimates](Mode.lean#L223-L224) and [near-peak bound](Mode.lean#L173-L174) give

$$
200e_{2r}(2r)\le e_r(d)e_{3r}(r)\le e_r(d)e_{3r}(k).
$$

The square bound $1/100$ now gives $[x^{d+k}]TN^2E^3\ge 2e_{2r}(2r)$.
This offsets the [largest possible loss](Mode.lean#L258-L260) from $DNE^2$.

For the tails, splitting $3r$ in proportions $2:1$ places the mode at
$(2m,m)$. The [same comparison](Mode.lean) and elementary
growth estimates give $[x^n]TU$ at least 25 times the largest coefficient of
$E^3$ when $n\gt 1.56d$. This covers the signed losses in both inequalities
after the [appropriate shifts](Uniform.lean).

## Finite ranges

For $10\le d\le238$ use $J=\lfloor3d/5\rfloor$.

| Even gap | $c$ | $q$ |
| --- | --- | --- |
| 10 | $10/27$ | $58/100$ |
| 12 through 22 | $1/3$ | $2/3$ |
| 24 through 238 | $1/10$ | $2/3$ |

Set $L=\max(48,2d+6)$. For each of the [115 gaps](Certificate.lean),
the [rational checker](Finite.lean) verifies both inequalities at
$0\le n\lt L+d$. At and beyond $L$, every
negative monomial contribution in the three exponential products decreases
in magnitude, since its shift is at most six. Two further inequalities at
$L$ bound those losses against the constant tails of $S$ and $U$. This
covers every $n\ge L+d$.

For $d=2,4$ the [direct proof](Small.lean) uses the
multipliers of Theorems 5.3–5.4 at scale two. For $d=6,8$ take $r=d/2$
and $g_n=r^i/i!$ with $i=\min(n,d-1)$. In all four cases a finite product
check and a geometric bound on the remaining factorial tail suffice.
