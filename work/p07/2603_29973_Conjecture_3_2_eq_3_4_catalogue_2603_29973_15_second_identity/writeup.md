# Sun, arXiv:2603.29973v3, Conjecture 3.2, eq. (3.4): a sign misprint, and a proof of the corrected identity

## Source and statement

Zhi-Wei Sun, *Various conjectural series identities*, arXiv:2603.29973v3, p. 8, Conjecture 3.2 (dated 2026-01-25). With
a_n = C(2n,n)^2 C(3n,n)/(-12)^{3n} and H_n = 1+1/2+...+1/n, eq. (3.4) as printed (checked on the PDF page) is

  sum_{n>=0} a_n [ (51n+7)(3H_{3n} - 7H_n) - (180n+93)/(2n+1) ] = 36 sqrt3 log(108)/pi.   (3.4)

## Verdict

* **(3.4) as printed is false** (left side -91.8375..., right side 92.9301...). Proof below; also proved in Lean (`solution.lean`).
* This is evidently a sign misprint, not a refutation of what the author meant. **With `+ (180n+93)/(2n+1)` the identity is true.** Proof below, together with (3.3), which is true as printed. These two proofs are not formalized in Lean.
* The corrected identity follows quickly from two parametric formulas of Guillera (2009). We do not claim to be the first to prove it: a Zenodo record by Z. He (24871228) reportedly treats Conjectures 3.2-3.4, and we could not open it.

## 1. The printed identity is false

Let b_n be the bracket in (3.4). The term n=0 is -93.
For n>=1, 0 <= H_m <= m gives |3H_{3n}-7H_n| <= 9n, and 0 <= (180n+93)/(2n+1) <= 93, so |b_n| <= 459n^2+63n+93 <= 138 (9/2)^n
(n=1: 615 <= 621; then induction).
Also C(2n,n) <= 4^n and C(3n,n) <= 8^n, so |a_n| <= (128/1728)^n = (2/27)^n.
Hence |a_n b_n| <= 138/3^n, and every partial sum with at least one term is at most -93 + 138(1/3+1/9+...) = -93+69 = -24.
The limit is therefore <= -24, while the right side of (3.4) is positive. QED

## 2. The corrected identities

**Theorem.**
(A) sum a_n [ (51n+7)(H_{2n}+H_n) - (39n+21)/(2n+1) ] = -36 sqrt3 log 3/pi (this is (3.3));
(B) sum a_n [ (51n+7)(3H_{3n}-7H_n) + (180n+93)/(2n+1) ] = 36 sqrt3 log 108/pi.

Note a_n = (-1/16)^n (1/2)_n(1/3)_n(2/3)_n/n!^3. For real k>=0 put
D_t(k) = (t)_k(1-t)_k/(1)_k^2, with (x)_k = Gamma(x+k)/Gamma(x), and W(n,k) = (1/2+k/2)_n (1+k/2)_n (1+k)_n n!.

Pair 1: B1 = (1/2-k)_n(1/2+k)_n(1/3)_n(2/3)_n / W * D_{1/3}(k),
 R1 = [(51n+7)(2n+1)+k(90n+24k+28)]/(2n+k+1), S1 = 16n(6n-3k-2)/(2n-2k-1).

Pair 2: B2 = (1/2)_n(1/2+2k)_n(1/3+k)_n(2/3+k)_n / W * D_{1/4}(k),
 R2 = [(51n+7)(2n+1)+k(114n+36k+37)]/(2n+k+1), S2 = -9n(6n^2+30nk+13n-7k-3)/((3k+1)(3k+2)).

(These are (22)-(31) of J. Guillera, *On WZ-pairs which prove Ramanujan series*, arXiv:0904.0406.)
Let G_i=(-1/16)^n B_i R_i, F_i=(-1/16)^n B_i S_i. In F_1 the factor 2n-2k-1 cancels against the last factor of (1/2-k)_n when n>=1, and F_i(0,k)=0.

**Step 1 (WZ).** F_i(n+1,k)-F_i(n,k) = G_i(n,k+1)-G_i(n,k). After division by B_i this is a rational identity, which `verify_wz.py` checks symbolically; values of k where a denominator vanishes follow by continuity.

**Step 2 (bounds, k>=0).** Comparing factors for each j>=0:
* pair 1: |1/2-k+j| <= 1/2+k+j <= 2(1/2+k/2+j), 1/2+k+j <= 2(1+k/2+j), and (1/3+j)(2/3+j) <= (1+k+j)(1+j). So |(-1/16)^n B1| <= 4^{-n} D_{1/3}(k).
* pair 2: 1/3+k+j <= 1+k+j, 2/3+k+j <= 2(1/2+k/2+j), 1/2+2k+j <= 4(1+k/2+j), 1/2+j <= 1+j. So |(-1/16)^n B2| <= 2^{-n} D_{1/4}(k).

D_t is continuous on [0,oo) and D_t(k) ~ k^{-1}/(Gamma(t)Gamma(1-t)), so (1+k)D_t(k) is bounded. Moreover 0 <= R_i <= 165n+44+36k.
So |G_i(n,k)| <= C(n+1)2^{-n} uniformly in k>=0. For fixed k, F_i(n,k)->0 as n->oo (same bounds; in pair 1 the cancelled form loses only one factor of size O(n+k)).

**Step 3 (the sum is constant).** Let f_i(k)=sum_n G_i(n,k). Summing Step 1 over n gives f_i(k+1)=f_i(k), hence f_i(k)=lim_{m->oo} f_i(k+m), and by dominated convergence the limit may be taken termwise:
* pair 1: for n>=1 the n-th term tends to 0, since the k-dependent ratio of shifted factorials is O(k^{-n}); the n=0 term is D_{1/3}(k)(7+k(24k+28))/(k+1) -> 24/(Gamma(1/3)Gamma(2/3)) = 24 sqrt3/(2 pi) = 12 sqrt3/pi.
* pair 2: the n-th term tends to 36/(Gamma(1/4)Gamma(3/4)) * (-1/16)^n (1/2)_n/n! * 8^n, with sum 36/(pi sqrt2) * (1+1/2)^{-1/2} = 12 sqrt3/pi.

So f_1(k)=f_2(k)=12 sqrt3/pi for all real k>=0. (Carlson's theorem is not needed.)

**Step 4 (derivative at k=0+).** On 0<=k<=1/4 all factors are positive, the logarithmic k-derivatives of the shifted factorials are O(n+1), and R_i and dR_i/dk are O(n+1). The k-derivative of the n-th term is thus O((n+1)^2 2^{-n}) uniformly, and we may differentiate termwise from the right at 0.
Write G_i = D * g_i. Then sum_n g_i(n,k) = (12 sqrt3/pi)/D(k), so

 sum_n d/dk g_i(n,0) = -(12 sqrt3/pi) (log D)'(0), where -(log D_t)'(0) = 2psi(1)-psi(t)-psi(1-t), equal to 3 log 3 for t=1/3 and 6 log 2 for t=1/4.

Use (1/2+k/2)_n(1+k/2)_n = 4^{-n}(1+k)_{2n}, whose logarithmic derivative at 0 is H_{2n}; that of (1+k)_n is H_n; that of (1/2-k)_n(1/2+k)_n is 0; that of (1/2+2k)_n is 2(2H_{2n}-H_n); that of (1/3+k)_n(2/3+k)_n is 3H_{3n}-H_n. Also R_i(n,0)=51n+7, R1'(0)=(39n+21)/(2n+1), R2'(0)=(63n+30)/(2n+1). Therefore

(27') sum a_n[ -(51n+7)(H_{2n}+H_n) + (39n+21)/(2n+1) ] = 36 sqrt3 log 3/pi,
(31') sum a_n[ (51n+7)(3H_{3n}+3H_{2n}-4H_n) + (63n+30)/(2n+1) ] = 72 sqrt3 log 2/pi.

(27') is (A). Adding 3*(27') to (31'): the harmonic part becomes 3H_{3n}-7H_n, the rational part (63n+30+117n+63)/(2n+1) = (180n+93)/(2n+1), and the right side 36 sqrt3(log 4+log 27)/pi = 36 sqrt3 log 108/pi. This is (B). QED

This also shows how the sign arises: the rational term must be +(180n+93)/(2n+1).

## 3. Verification

* `solution.lean`: negation of the printed statement, with convergence stated as the limit of partial sums. Checker: PASS, id own_arXiv_2603_29973_Conjecture_3_2_eq_3_d5189088; only the standard axioms.
* `verify.py`: 90-digit evaluation. Printed (3.4): difference -184.77; corrected: about 1e-89; (3.3): about 1e-90.
* `verify_wz.py`: both WZ equations hold symbolically; f_i(k)=12 sqrt3/pi to about 50 digits at six values of k; (27') and (31') hold to about 50 digits.

## 4. What remains uncertain

Only priority and prior notice of the misprint. Zenodo, Semantic Scholar and the Palomar registry could not be opened, and the GitHub search for the arXiv number was refused by a rate limit. Web searches found no mention of the sign.

## References

1. Z.-W. Sun, Various conjectural series identities, arXiv:2603.29973v3.
2. J. Guillera, On WZ-pairs which prove Ramanujan series, arXiv:0904.0406v3, Section 5, (21)-(31).
3. Z. He, Zenodo record 24871228 (not opened).
