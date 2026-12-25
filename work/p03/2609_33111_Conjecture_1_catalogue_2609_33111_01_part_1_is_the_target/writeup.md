# Conjecture 1(1) of arXiv:2609.33111: proof

**Source.** B. Brent, *Dynamics of multiples of zeta by exponential functions*, arXiv:2609.33111, Section 1.3, Conjecture 1. An earlier version is arXiv:1708.02671.

**Definitions (from the paper, Section 1.1).** $V_z(s)=\zeta(s)e^{zs}$ for $z\in\mathbb C$, and $\Phi_z$ is the set of fixed points of $V_z$, i.e. $\Phi_z=\{s\in\mathbb C\setminus\{1\}:\ \zeta(s)e^{zs}=s\}$. The paper says that "Conjecture 1 has no ray restriction", so $z$ ranges over all of $\mathbb C$.

**Statement (Conjecture 1, clause (1)).** For every $z\in\mathbb C$, the set $\{\operatorname{Im}\varphi:\varphi\in\Phi_z\}$ is nonempty and unbounded.

Clause (2) is the uniqueness of a nearest zeta fixed point $\psi_\rho$ for each Riemann zero $\rho$. It is **not** addressed here.

**Verdict.** Clause (1) holds for every $z$: we prove that $\{|\operatorname{Im}\varphi|:\varphi\in\Phi_z\}$ is unbounded. This settles one of the two clauses, so the overall verdict is *partial*. The case $z=0$ was already known: Li and Steuding (Monatsh. Math. 198 (2022), DOI 10.1007/s00605-022-01709-x) give an asymptotic count of the fixed points of $\zeta$. I saw that result only as a search extract, not the full text. The proof below does not use it.

Throughout, $s=\sigma+it$. The tools are Rouché's theorem, the argument principle, Jensen's formula, Stirling's formula and polynomial growth of $\zeta$ in vertical strips (Titchmarsh, *The theory of the Riemann zeta-function*, Ch. 4–5, 9.4). These are all classical.

## Case A: $\operatorname{Im} z\neq 0$

Write $z=a+ib$ with $b\ne0$. Choose integers $k$ with $kb>0$ and $|k|\to\infty$.

**Step A1: solutions of $e^{zs}=s$.** Put $w=zs$. The equation becomes $f(w):=e^w-w/z=0$. Let $w_k^0=2\pi i k+\log(2\pi i k/z)$, using the principal logarithm. Then $e^{w_k^0}=2\pi i k/z$ and $f(w_k^0)=-\log(2\pi i k/z)/z$. For $|v|=1/2$,
$$f(w_k^0+v)=\tfrac{2\pi i k}{z}(e^v-1)-\tfrac{\log(2\pi i k/z)+v}{z}.$$
We have $|e^v-1|\ge |v|-(e^{|v|}-1-|v|)=0.5-0.1487>0.35$. The first term therefore has modulus $>0.35\cdot2\pi|k|/|z|$. The second has modulus $\le(\log(2\pi|k|/|z|)+\pi+1/2)/|z|$. For $|k|$ large the first term is larger. The function $e^v-1$ has exactly one zero in $|v|<1/2$. By Rouché, $f$ has a zero $w_k=w_k^0+v_k$ with $|v_k|<1/2$. Put $s_k=w_k/z$, so that $e^{zs_k}=s_k$. Since $1/z=(a-ib)/|z|^2$ and $\theta_k:=\arg(2\pi i k/z)\in(-\pi,\pi]$, we get
$$|z|^2\operatorname{Re}s_k=2\pi kb+a\log\tfrac{2\pi|k|}{|z|}-b\theta_k+\operatorname{Re}(v_k\bar z),\qquad |z|^2\operatorname{Im}s_k=2\pi ka-b\log\tfrac{2\pi|k|}{|z|}+a\theta_k+\operatorname{Im}(v_k\bar z).$$
Because $kb=|k||b|>0$, we get $\operatorname{Re}s_k\ge(2\pi|k||b|-|a|\log(2\pi|k|/|z|)-\pi|b|-|z|/2)/|z|^2\to+\infty$.

- If $a\ne0$, then $|\operatorname{Im}s_k|\ge(2\pi|k||a|-|b|\log(2\pi|k|/|z|)-\pi|a|-|z|/2)/|z|^2\to\infty$.
- If $a=0$, then $|\operatorname{Im}s_k|\ge(|b|\log(2\pi|k|/|b|)-|b|/2)/b^2\to\infty$.

In both cases $|s_k|\to\infty$.

**Step A2: fixed points near $s_k$.** For $\sigma\ge2$:
- $|\zeta(s)-1|\le\zeta(\sigma)-1\le 2^{-\sigma}+\int_2^\infty x^{-\sigma}dx=2^{-\sigma}(1+2/(\sigma-1))\le3\cdot2^{-\sigma}$;
- hence $|\zeta(s)|\ge1/4$.

On $\sigma\ge2$, let $G(s)=e^{zs}-s/\zeta(s)$ and $H(s)=e^{zs}-s$. Both are holomorphic there, and $|G-H|=|s||\zeta-1|/|\zeta|\le12|s|2^{-\sigma}$.

Let $r=1/(2|z|)$ and $s=s_k+u$ with $|u|=r$. Then $H(s)=s_k(e^{zu}-1)-u$ and $|zu|=1/2$, so $|H(s)|\ge0.35|s_k|-r$. Also $|G-H|\le12(|s_k|+r)2^{r-\operatorname{Re}s_k}$. Since $\operatorname{Re}s_k\to\infty$ and $|s_k|\to\infty$, for large $|k|$ two things hold: the disc lies in $\sigma>2$, and $|G-H|<|H|$ on its boundary.

$H$ vanishes at $s_k$, so by Rouché $G$ has a zero $\varphi_k$ with $|\varphi_k-s_k|<r$. Since $\zeta(\varphi_k)\ne0$, this gives $\zeta(\varphi_k)e^{z\varphi_k}=\varphi_k$. Also $\operatorname{Re}\varphi_k>1$, so $\varphi_k\in\Phi_z$. Finally $|\operatorname{Im}\varphi_k|\ge|\operatorname{Im}s_k|-r\to\infty$. $\square$

## Case B: $z=c\in\mathbb R$ (this includes $z=0$ and all $z\le0$)

Let $g(s)=\zeta(s)e^{cs}/s$ and $h=g-1$. For $t>0$, the zeros of $h$ are exactly the fixed points with $t>0$ (there $s\ne0,1$). Fix $T$ large and take $T'>T$. Choose $T,T'$ so that $h$ has no zero on the horizontal lines $t=T$ and $t=T'$ within the box; this is possible because zeros are isolated. Let $N(T,T')$ be the number of zeros of $h$ in $R=[-2,3]\times[T,T']$. By the argument principle, $2\pi N=\Delta_{\partial R}\arg h$ with positive orientation.

**Right edge $\sigma=3$.** $|g(3+it)|\le\zeta(3)e^{3c}/t<1/2$ for $t\ge T$ large. So $\operatorname{Re}h<-1/2$ there, and $|\Delta\arg h|\le\pi$.

**Left edge $\sigma=-2$, traversed downward.** Use $\zeta(s)=\chi(s)\zeta(1-s)$ with $\chi(s)=2^s\pi^{s-1}\sin(\pi s/2)\Gamma(1-s)$. At $s=-2+it$:
- $\sin(\pi s/2)=-i\sinh(\pi t/2)$, which has constant argument;
- $\Gamma(1-s)=\overline{\Gamma(3+it)}$.

Stirling gives $\operatorname{Im}\log\Gamma(3+it)=t\log t-t+O(1)$. Hence the continuous argument satisfies $\arg\chi(-2+it)=-t\log(t/2\pi e)+O(1)$. Also $|\chi(-2+it)|=\frac{\sinh(\pi t/2)}{4\pi^3}\sqrt{\frac{\pi t}{\sinh\pi t}}\,|(2+it)(1+it)|\asymp t^{5/2}$.

The other factors are controlled as follows:
- $\operatorname{Re}\zeta(3-it)\ge2-\zeta(3)>0.79$, so $|\zeta(3-it)|>0.79$ and $\arg\zeta(3-it)\in(-\pi/2,\pi/2)$;
- $\arg e^{cs}=ct$;
- $\arg(1/s)\in(-\pi,0)$.

So $|g(-2+it)|\gg t^{3/2}>2$ for large $t$. Then $h=g(1-1/g)$ with $\arg(1-1/g)\in(-\pi/6,\pi/6)$. Going down from $T'$ to $T$, this gives
$$\Delta\arg h=T'\log\tfrac{T'}{2\pi e}-T\log\tfrac{T}{2\pi e}-c(T'-T)+O(1).$$

**Horizontal edges $t=T_0\in\{T,T'\}$.** Suppose $\operatorname{Re}h$ has $n$ zeros on the segment. Between consecutive zeros, $h$ stays in an open half-plane, so $|\Delta\arg h|\le(n+1)\pi$. Let
$$\mathcal H(w)=\tfrac12\big(h(w+iT_0)+\overline{h(\bar w+iT_0)}\big).$$
It is holomorphic on $|w-3|\le6$ when $T_0>8$. It equals $\operatorname{Re}h(\sigma+iT_0)$ for real $w=\sigma$, and $|\mathcal H(3)|\ge1/2$.

On the region $-3\le\sigma\le9$, $|t-T_0|\le6$ we have $|\zeta(s)|\ll T_0^{7/2}$ (functional equation plus the convexity bound), $|e^{cs}|\le e^{9|c|}$ and $1/|s|\le1$. So $\log\max_{|w-3|\le6}|\mathcal H|\le\frac72\log T_0+O(1)$. Jensen's formula with radii $5$ and $6$ then gives $n\le(\log M(6)-\log|\mathcal H(3)|)/\log(6/5)=O(\log T_0)$.

**Conclusion.** $2\pi N(T,T')\ge T'\log(T'/2\pi e)-|c|T'-C\log T'-C_T\to\infty$ as $T'\to\infty$. Each bounded rectangle contains only finitely many zeros. So $\Phi_c$ contains points of arbitrarily large imaginary part, and the count is about $(T'/2\pi)\log T'$, as in the Riemann–von Mangoldt formula. $\square$

Cases A and B together cover every $z\in\mathbb C$, which proves Conjecture 1(1). Nonemptiness follows from unboundedness.

## Numerical checks (check.py)

Case A: from the centres $s_k$ (refined roots of $e^w=w/z$), Newton's method on $F(s)=\zeta(s)e^{zs}-s$ converges to fixed points well inside the radius $r$. This was checked for $z=i,\,1+i,\,-1+0.5i,\,-2-i,\,0.3i,\,-5+0.01i$ and $k=5,20,80$.

Case B: argument-principle counts on $[-2,3]\times[100,150]$ for $z=0,-1,1,2,-3$ are compared with the main term $\frac1{2\pi}[t\log(t/2\pi e)-ct]_{100}^{150}$. The results are in the section "Numerical output" below.

## What remains uncertain

- The proof uses standard analytic facts with $O$-constants that are not explicit: complex Stirling and polynomial growth of $\zeta$ for $\sigma\ge-3$. They are cited, not re-derived. Nothing beyond them is needed.
- Clause (2) of Conjecture 1 is open and not addressed.
- There is no Lean proof. Mathlib (December 2026) lacks Rouché's theorem, the argument principle and complex Stirling. `draft.lean` contains the exact statement and the proof plan.

## References

- B. Brent, arXiv:2609.33111; earlier version arXiv:1703.08779 / arXiv:1708.02671. These are the source text; the earlier versions were seen only as search extracts.
- W. Li, J. Steuding, *Fixed points of the Riemann zeta function and Dirichlet series*, Monatsh. Math. 198 (2022). Seen as a search extract only; it covers $z=0$.
- E. C. Titchmarsh, *The theory of the Riemann zeta-function*, 2nd ed., §§4.12, 5.1, 9.4.

Sources not searched: Zenodo, the Palomar registry and Semantic Scholar (blocked), and GitHub (rate-limited during the prior-art lookup).
