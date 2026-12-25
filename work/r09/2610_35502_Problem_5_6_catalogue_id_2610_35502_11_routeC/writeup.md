# Problem 5.6 of arXiv:2610.35502: a restricted Besicovitch projection theorem

**Source.** Survey on Favard length and rectifiability, arXiv:2610.35502, Section 5 ("Restricted projections"), Problem 5.6.

**Statement.** Let gamma(theta) = (cos 2 pi theta, sin 2 pi theta, 1)/sqrt 2 and rho_theta(x) = x . gamma(theta) for x in R^3.
Let E in R^3 be compact, purely 1-unrectifiable, 0 < H^1(E) < infinity. Then H^1(rho_theta(E)) = 0 for a.e. theta in [0,1).

**Verdict.** The answer to the question is yes. Complete proof below; statement and proof are formalized in `solution.lean`,
accepted by the project's Lean checker (id `own_arXiv_2610_35502_Problem_5_6_4be0c9c1`, axioms propext, Classical.choice, Quot.sound).

*Convention.* The survey defines pure 1-unrectifiability (Def. 2.2, stated in the plane) as H^1(E cap Gamma)=0 for every (rotated)
Lipschitz graph Gamma. The Lean file uses the same definition in R^3. Demanding this for all rectifiable curves is a formally stronger hypothesis, so
the theorem covers that convention too.

## Idea

The form x1^2+x2^2-x3^2 and the family of planes gamma(theta)^perp are preserved by Lorentz maps. Near a good parameter theta0 we work in
boosted coordinates in which the parameter interval of length ~s around theta0 becomes the bulk of the circle. There the good parameters have almost full
measure, and cones around a *spacelike* plane consist of vectors that lie in gamma(theta)^perp for some theta in the interval.
The boost is s^{-2}-Lipschitz, which seems to cost a factor s^{-2}; this is exactly paid for by the
bounded density of the projected measure, which gains s^2. No 0-or-infinity density step is used.

## Notation

mu = H^1 restricted to E. R_t(w) = w1 cos 2 pi t + w2 sin 2 pi t + w3 = sqrt2 rho_t(w). Fix theta0 and 0 < s <= 1. Put phi = 2 pi theta0,
A = w1 cos phi + w2 sin phi, and

    a = (w3 + A)/s^2,   b = (-w1 sin phi + w2 cos phi)/s,   k = w3 - A,   N(w) = max(|a|,|b|,|k|),   H(w) = a + k.

Then |w| <= 2N(w) and N(w) <= 2|w|/s^2. With tau = 2 pi (t - theta0),

    R_t(w) = (s^2 a - k)/2 cos tau + s b sin tau + (s^2 a + k)/2,

and if tan(tau/2) = s v, then (1+s^2v^2) R_t(w) = s^2 (a + 2 b v + k v^2).   (1)

## Step 1. Good pairs

For M = 0,1,2,... let Z_M be the set of (x,t) in E x R such that

* (i) mu{y : |R_t(y-x)| < q} <= M q for all q > 0 (rational q suffice, up to a factor 2);
* (ii) no y in E with 0 < |y-x| <= 1/(M+1) has R_t(y-x) = 0.

Z_M is Borel. *If (mu x Leb)(Z_M) = 0 for every M, the theorem follows.* Indeed for a.e. t all sections {x : (x,t) in Z_M} are then mu-null, and so are their
images under the Lipschitz map R_t. For Lebesgue-a.e. u the fibre E cap R_t^{-1}(u) is finite (cut E into grid cells of side 1/n; the
number of cells hit by the fibre has integral <= 2H^1(E); let n -> infinity with Fatou), and the push-forward of mu under R_t has finite upper density
at u. If both hold, every x in E over u belongs to some section of Z_M. So R_t(E) is null.

Fix M, let M' = 2M and eta = 1/(10^7 (2M+1)). By Lebesgue's density theorem, for every x almost every t in the section Z_x is a density point of Z_x. So Z_M is, up to a null set,
the union over n of

    W_n = {(x,t) in Z_M : |[t-2s,t+2s] \ Z_x| <= eta s/2},   s = 1/(n+1).

It is enough to show that for each n and theta0 the set A = {x : (x,theta0) in W_n} is H^1-null. For x in A choose a compact K_x in
Z_x cap [theta0-2s, theta0+2s] with |[theta0-2s,theta0+2s] \ K_x| <= eta s.

## Step 2. Roots

**Lemma 1.** If |H(w)| <= N(w)/4, then R_t(w) = 0 for some t with |t-theta0| <= s.

By (1) we need a root v in [-2,2] of q(v) = a+2bv+kv^2. Let n = N(w). If |b| >= n/4, then q(1)q(-1) = H^2 - 4b^2 <= 0. Otherwise |a| or |k| equals n,
so |a| >= 3n/4, and q(0)q(2) = a(4H - 3a + 4b) <= -3a^2 + 2n|a| <= 0. Finally |t-theta0| = |arctan(sv)|/pi <= 2s/pi.

**Lemma 2.** If N(w) <= h and |t-theta0|, |t'-theta0| <= 2s, then |R_t(w)-R_t'(w)| <= 100 s h |t-t'|.

The coefficients of cos tau and sin tau are at most h and sh, and |tau| <= 4 pi s, so the t-derivative is at most 2 pi (4 pi s h + s h) < 100 s h.

## Step 3. Mass of the spacelike cone

**Lemma 3.** Let x in A, 0 < h <= 1/(2(M+1)). Then
mu{y : N(y-x) <= h, |H(y-x)| <= N(y-x)/4} <= 800 M' eta s^2 h.

Discard y = x, a null set. For the other y let g(y) be a root from Lemma 1. As |y-x| <= 2h <= 1/(M+1), condition (ii) gives g(y) not in K = K_x.
Let d(y) = dist(g(y),K) > 0 and r(y) = d(y)/2. The interval B(g(y), r(y)) lies in [theta0-2s,theta0+2s] \ K (d(y) <= s because eta <= 1).
By Vitali there are countably many y_i with disjoint B(g(y_i), r_i) such that every g(y) lies in some B(g(y_i), 5 r_i); and sum r_i <= eta s.
Let v_i in K be nearest to g(y_i). If |g(y)-g(y_i)| <= 5r_i, then |g(y)-v_i| <= 7 r_i, and Lemma 2 gives
|R_{v_i}(y-x)| = |R_{v_i}(y-x) - R_{g(y)}(y-x)| <= 700 s h r_i. By (i) at (x,v_i) such y have mass at most 800 M' s h r_i. Sum over i.

This is the key gain: the bound is a small multiple of s^2 h.

## Step 4. Cone lemma

**Lemma 4.** Let x0 in R^3, 0 < 8 delta <= 1/(M+1), B = {y in A : N(y-x0) <= delta}. Then mu(B) <= 1.2*10^6 M' eta s^2 delta.

For x in B let h(x) = sup{N(y-x) : y in B, |H(y-x)| <= N(y-x)/16} <= 2 delta.

*h(x) = 0.* For two such points N(y-x) <= 16|H(y-x)|, so |y-x| <= 32|H(y-x)|. As H is linear, these points lie on a rotated Lipschitz graph and have
measure 0 by pure unrectifiability.

*h = h(x) > 0.* Choose y in B with N(y-x) > 3h/4, |H(y-x)| <= N(y-x)/16. Let z in B with |H(z-x)| <= h/16. Then N(z-x) <= h by definition of h.
If |H(z-x)| > N(z-x)/4, then N(z-x) < h/4, so N(z-y) > h/2, while |H(z-y)| <= h/16+h/16 = h/8 < N(z-y)/4; also N(z-y) <= 2h.
So z lies in the cone of Lemma 3 at x with radius h or at y with radius 2h, and the slab {z in B : |H(z-x)| <= h/16} has mass at most 2400 M' eta s^2 h.
Apply Vitali on the line to the intervals B(H(x), h(x)/80). They lie in B(H(x0), 3 delta), of length 6 delta, so
mu{h>0} <= 2400*80 M' eta s^2 * 6 delta <= 1.2*10^6 M' eta s^2 delta.

## Step 5. Conclusion

Let U have small positive diameter d and meet A at x. By N(w) <= 2|w|/s^2, U cap A lies in {y in A : N(y-x) <= 2d/s^2}, so Lemma 4 gives

    mu(U cap A) <= 1.2*10^6 M' eta s^2 * 2d/s^2 = 2.4*10^6 M' eta d <= d/2,

since M' eta <= 10^{-7}. (Sets of diameter 0 are null.) Hence 2 H^1(U cap A) <= diam U for all sets U of small diameter, so 2 H^1|_A <= H^1
by the definition of Hausdorff measure. Evaluated on A: 2H^1(A) <= H^1(A) < infinity, so H^1(A) = 0. QED

## Remarks and what remains uncertain

* The proof uses the special curve (the circle) through the exact identity (1). General non-degenerate curves and Problem 5.7 (projections to planes) are not treated.
* Prior art: no solution was found. The project lookup and web searches gave nothing; GitHub issue search was rate limited, and Zenodo, Palomar and Semantic Scholar
  could not be reached, so this check is incomplete. Texts of 2606.00381, 2608.10253, 1104.3453, 2511.12636, 2206.14044 and 1302.6550 were searched by keyword only,
  not read in full; no statement about this one-parameter family of lines was seen there.
* Another agent of this project (folder ending in routeB) found independently, at the same time, a proof with the same main idea (cones around a tilted plane, absolute strip widths). It was not used here.

## References

* arXiv:2610.35502, the survey, Problem 5.6 and Definition 2.2.
* K. Fassler, T. Orponen, On restricted families of projections in R^3, arXiv:1302.6550.
* P. Mattila, Geometry of Sets and Measures in Euclidean Spaces, Chapters 15 and 18 (the classical proof; cited from memory).
