# Schiffer domains with u < c are balls: Problem 5.4 of arXiv:2611.11620, Problem 5.2 of arXiv:2611.11615

**Verdict: already solved.** Both answers are *yes*. After the substitution v = c - u the question is a special
case of a published theorem, D. Ruiz, Arch. Ration. Mech. Anal. 247 (2023), no. 40, arXiv:2201.09762, **Theorem 6.1**
(a version of Serrin's 1971 theorem that explicitly allows zero Neumann datum). We found no place where this
is said about the Schiffer problem, so we record the reduction, and a self-contained proof. No novelty is claimed.

## Statement

N >= 2, Omega in R^N a bounded domain with C^2 boundary, lambda = k^2 > 0, c > 0, u in C^2(closure Omega) nonconstant,
Delta u + lambda u = 0 in Omega, u = c and d_nu u = 0 on the boundary. (H1): u < c in Omega.
(a) Does (H1) imply that Omega is a ball? (b) For N >= 3, if u has exactly one critical point in Omega, is
kR* <= j_{N/2,1}, hence Omega a ball? (The boundary may have several components.)

## 1. Reduction to the published theorem

Ruiz, Theorem 6.1: let Omega in R^N be a C^2 domain, f in C([0,oo)) and C^1(0,oo), phi in C^3(closure Omega),
-Delta phi = f(phi), phi > 0 in Omega, phi = 0 and d_nu phi = c_0 on the boundary; if c_0 = 0 assume also f(0) != 0.
Then Omega is a ball and phi is radially symmetric and strictly decreasing.

Put v = c - u. Then v > 0 in Omega by (H1), v = d_nu v = 0 on the boundary and -Delta v = lambda v - lambda c =: f(v), with
f affine and f(0) = -lambda c != 0. The C^3 (indeed analytic) regularity up to the boundary follows from
Kinderlehrer-Nirenberg (1977), since Delta v = lambda c != 0 on the boundary where v = grad v = 0. So (a) holds.
Since f is Lipschitz, Serrin's original argument (1971) with C^2 regularity also applies; section 2 gives it.

(b): a single critical point implies (H1) (proof of Corollary 5.3 of 2611.11620, for all N). By (a) Omega is a ball, and
by Theorem 5.1 there (equality for the ball under (H1)) kR* = j_{N/2,1}.

## 2. Self-contained proof of (a)

Extend v by 0 outside Omega; call it V. Then V >= 0, Omega = {V > 0}.

**Boundary facts.** Let p be a boundary point with outer unit normal nu.
Grad v = 0 on the boundary (tangential derivatives vanish as v = 0 there). So V is differentiable
everywhere, with zero gradient off Omega. Differentiating grad v = 0 along the boundary, D^2v(p) tau = 0 for tangent tau;
as Delta v(p) = lambda c, D^2v(p) = lambda c nu(x)nu (tensor square). Hence:
(B1) if nu.e > 0, then near p the set Omega lies below a graph in direction e, D^2v(e,e) > 0 there, and v = d_e v = 0 on the
graph; so V(a) > V(b) whenever a, b are near p, b in Omega and b - a is a positive multiple of e.
(B2) if nu.e = 0 (e a unit vector), then V(p+s(e-nu)) - V(p+s(-e-nu)) = o(s^2) as s -> 0+, both main terms being lambda c s^2/2.
(B3) there is an interior ball at p.

**Barrier.** Let B = B(y,rho), and w >= 0 be continuous on its closure, C^2 in B, Delta w <= 0.
(L1) If w >= m > 0 on B(y,r), 0 < r < rho, then w(x) >= kappa m (rho - |x-y|) in B, kappa = kappa(N,r,rho) > 0.
(L2) If instead this is assumed only on the half ball B+ = B with (x-y).e > 0 and w >= m (x-y).e on
|x-y| <= rho/2 in B+, then w(x) >= kappa m (x-y).e (rho - |x-y|) in B+.
Proof. Take z = exp(-alpha|x-y|^2) - exp(-alpha rho^2) for (L1), and z times (x-y).e for (L2). On the annulus (half annulus)
Delta z is at least exp(-alpha|x-y|^2)(4 alpha^2|x-y|^2 - 2 alpha(N+2)), times (x-y).e for (L2), so it is > 0 for alpha large.
For small eps, w - eps z >= 0 on the boundary of the region, and Delta(w - eps z) < 0 inside excludes an interior minimum.
(L1) gives the strong maximum principle (w > 0 or w = 0 identically on connected open sets) and Hopf's lemma.

**Moving planes.** Fix a unit vector e. Let R_t be the reflection in T_t = {x.e = t}, H_t = {x.e > t}, and let
P(t) be: V(R_t x) >= V(x) for all x in H_t. P(t) holds if t >= max of x.e on closure Omega (V = 0 on H_t), and fails if
t <= min (V(R_t x) = 0 < V(x) for x in Omega). P is a closed condition. Let t0 be the least number with P(t) for all t >= t0.
Put w = V o R_{t0} - V >= 0 on H = H_{t0}. On Omega cap H, V o R_{t0} >= V > 0, so R_{t0} x is in Omega and Delta w = -lambda w <= 0.

*Claim: w vanishes at some point of Omega cap H.* Suppose w > 0 on Omega cap H (possibly empty). By the choice of t0 there are
s_n -> t0 from below and x_n in H_{s_n} with V(R_{s_n} x_n) < V(x_n). So x_n is in Omega, and we may assume x_n -> x.
Then x is in closure Omega, x.e >= t0, and V(R_{t0} x) <= V(x).
1. x in Omega cap H: contradicts w(x) > 0.
2. x in Omega cap T_{t0}: w(x) = 0, and Hopf's lemma in the ball B(x+delta e, delta), contained in Omega cap H for small delta, gives
   d_e w(x) = -2 d_e V(x) > 0. So V is strictly decreasing in direction e near x, against V(R_{s_n} x_n) < V(x_n).
3. x in the boundary of Omega, x in H: V(x) = 0, so V(q) = 0 at q = R_{t0} x, and grad V(q) = 0 since V >= 0 has a minimum there.
   Take an interior ball B(y,rho) at x inside Omega cap H. By (L1), w(x+s(y-x)/rho) >= const*s, while
   w <= V o R_{t0} = o(s) there: contradiction.
4. x in the boundary of Omega and in T_{t0}, nu = nu(x).
   - nu.e > 0: contradicts (B1) with b = x_n, a = R_{s_n} x_n.
   - nu.e < 0: for small s, a = x - s nu is in Omega cap H, so by P(t0) V(b) >= V(a) > 0 for b = R_{t0} a. So b is in Omega,
     and a - b is a positive multiple of e; (B1) for the direction -e gives V(a) > V(b): contradiction.
   - nu.e = 0: take an interior ball B(y,rho), y = x - rho nu in T_{t0}. Its half ball B+ lies in Omega cap H. By step 2 at the points
     of T_{t0} and compactness of the closed ball of radius rho/2 (in Omega), w >= m (z-y).e there on B+. By (L2) at z = x+s(e-nu), where
     |z-y|^2 = rho^2 - 2 rho s + 2 s^2, we get w(z) >= const*s^2. But R_{t0} z = x+s(-e-nu), so w(z) = o(s^2) by (B2): contradiction.

*Symmetry.* Let G be the set of x in Omega near which V o R_{t0} = V. It is open, and nonempty by the claim and the strong maximum
principle. It is closed in Omega: let x in Omega be a limit of G. If x is in H then w(x) = 0, so w = 0 near x. If R_{t0} x
is in H then V(R_{t0} x) = V(x) > 0 and the same holds at R_{t0} x. If x is in T_{t0}, then w vanishes somewhere in a half ball around x
in Omega cap H, hence on all of it, and by reflection near x. As Omega is connected, G = Omega. So V o R_{t0} = V on Omega, and
then everywhere (if V(x) = 0 < V(R_{t0} x), apply the identity at R_{t0} x).

**Conclusion.** For every unit e, V is invariant under the reflection R_{e,t(e)}, and P(t) holds for all t >= t(e). The coordinate
reflections compose to the point reflection in some o. Conjugating R_{e,t(e)} by it gives invariance under
R_{e, 2 o.e - t(e)}; the composition of the two is a translation by a multiple of e, trivial since Omega is bounded and nonempty. So
t(e) = o.e for all e, V is invariant under all reflections through o, and V is a function of |x-o|. If x is in Omega and
0 <= tau < |x-o|, take e = (x-o)/|x-o| and t = (tau+|x-o|)/2 >= 0 (relative to o): P gives V(o+tau e) >= V(x) > 0. So Omega contains
the ball around o through x, for each x in Omega, and being open and bounded it is a ball. QED

Holes in Omega need no separate treatment: V = 0 there, and all steps above are for arbitrary boundary points.

## 3. Part (b) in full

*One critical point implies (H1).* By D^2v = lambda c nu(x)nu on the boundary, u < c somewhere in Omega, so min u < c is attained
in Omega at a critical point. If u >= c somewhere in Omega, then the maximum of u over the closure is >= c and is attained
in Omega (at the given point if the maximum equals c), a second critical point. So u < c in Omega, and Omega = B_R by (a).

*Then kR = j_{N/2,1}.* u is radial (V is), u = f(r), and by regularity at 0 f(r) = A r^{1-N/2} J_{N/2-1}(kr), f'(r) = -A k r^{1-N/2} J_{N/2}(kr).
So J_{N/2}(kR) = 0. Suppose f' has a first zero r1 in (0,R). E = f'^2 + k^2 f^2 has E' = -2(N-1) f'^2/r, so E(0) > E(r1) > E(R), i.e.
|f(0)|, |f(r1)| > c. By (H1) f(0) and f(r1) are < -c. Then f''(0) = -k^2 f(0)/N > 0, so f increases on (0,r1), while
f''(r1) = -k^2 f(r1) > 0 says that f decreases just before r1: contradiction. Hence kR* = kR = j_{N/2,1}.

## What was checked, and what remains uncertain

- Read in full text: the relevant parts of 2611.11620 and 2611.11615, and Theorems 5.1 and 6.1 of 2201.09762 with the proof
  of 5.1. The proof of 6.1 is given there only as "exactly the same guidelines"; section 2 above does not depend on it.
- Serrin 1971, Reichel 1995 and Kinderlehrer-Nirenberg 1977 are cited from memory or through other papers, not opened.
- An earlier explicit remark on the Schiffer problem (Aviles 1986, Willms-Gladwell 1994, Liu 2007) was not excluded; those
  papers were not accessible. Zenodo, Palomar and Semantic Scholar could not be searched, and GitHub searches were partly rate limited.
- No computation was used. There is no Lean formalization.

## References

1. D. Seck, arXiv:2611.11620, Theorem 5.1, Corollary 5.3, Problem 5.4; arXiv:2611.11615, Problem 5.2.
2. D. Ruiz, Symmetry results for compactly supported steady solutions of the 2D Euler equations, Arch. Ration. Mech. Anal. 247 (2023), no. 40, arXiv:2201.09762, Theorem 6.1.
3. J. Serrin, A symmetry problem in potential theory, Arch. Rational Mech. Anal. 43 (1971), 304-318.
4. W. Reichel, Radial symmetry by moving planes for semilinear elliptic BVPs on annuli and other non-convex domains, Pitman Res. Notes 325 (1995), 164-182.
5. D. Kinderlehrer, L. Nirenberg, Regularity in free boundary problems, Ann. Scuola Norm. Sup. Pisa 4 (1977), 373-391.
