# A restricted Besicovitch projection theorem (Problem 5.6 of arXiv:2610.35502)

**Source.** Survey on Favard length and rectifiability, arXiv:2610.35502, Problem 5.6.

**Statement.** gamma(theta) = (cos 2 pi theta, sin 2 pi theta, 1)/sqrt 2, rho_theta(x) = x . gamma(theta).
Let E in R^3 be compact, purely 1-unrectifiable, 0 < H^1(E) < infinity. Then H^1(rho_theta(E)) = 0 for a.e. theta in [0,1).

**Verdict.** True; complete proof below.

**Normalisation.** Put g(theta) = (cos theta, sin theta, 1), theta real, and rho_theta(x) = x . g(theta). This changes
neither null sets of theta nor nullity of the projections. mu = H^1 restricted to E.

## Idea

The usual proof uses cones around the plane g(theta0)^perp. This plane is tangent to the light cone, and
near the tangency secants may be slightly timelike and be orthogonal to no g(theta). We use the cone around w^perp instead,
w = (g(theta0-t)+g(theta0+t))/2. If e is orthogonal to w then e.g(theta0-t) and e.g(theta0+t) have opposite signs, so e is
orthogonal to some g(theta) with |theta-theta0| <= t. So w^perp is made only of directions seen by nearby projections.
Second point: strips are measured by their absolute width, not by their width relative to the distance; this removes the
logarithmic loss that otherwise comes from secants at intermediate distance from the light cone.

## Step 1. Good pairs

For n >= 1 let G_n be the set of (x,theta) in E x R with
(i) no z in E, 0 < |z-x| <= 1/n, has rho_theta(z-x)=0;
(ii) mu{z : |rho_theta(z-x)| < l} <= n l for all l > 0.
G_n is Borel. *If (mu x Leb)(G_n)=0 for all n, the theorem holds.* For a.e. theta all sections G_n^theta are mu-null, so
their images under rho_theta are null. For Lebesgue-a.e. t in rho_theta(E): the fibre E cap rho_theta^{-1}(t) is finite
(Eilenberg: the integral of #(E cap rho_theta^{-1}(t)) dt is <= C H^1(E)), and the push-forward of mu has finite upper density at t
(Lebesgue differentiation). Hence any x in E over t lies in G_n^theta for some n, so rho_theta(E) is null.

Suppose now that (mu x Leb)(G_n) > 0, M = n, delta = 1/n, and let eta = 10^{-9}/M. By Lebesgue's density theorem in theta and Fubini there
are theta0, tau0 in (0,1/2] and a Borel A in E with mu(A) > 0 such that for x in A, writing G_x = {theta : (x,theta) in G_n},

  (1)  |[theta0-u, theta0+u] \ G_x| <= eta u  for 0 < u <= 2 tau0.

Put tau = tau0. For v in R^3 let v1 = v.(cos theta0, sin theta0, 0), v2 = v.(-sin theta0, cos theta0, 0), v3 its last coordinate. Then
rho_{theta0+phi}(v) = v1 cos phi + v2 sin phi + v3. Put q(v) = w.v = v1 cos tau + v3, N(v) = |v2| + tau |v1|. So

  (2)  rho_{theta0+phi}(v) = q(v) + v1 (cos phi - cos tau) + v2 sin phi.

## Step 2. Annulus estimate

**Lemma.** Let x in A, 0 < 2h <= delta, D >= tau h/8, and let S be the set of z in E such that v = z-x satisfies
|v| <= 2h, |q(v)| <= 2 tau^2 h/1000, D/4 <= N(v) <= D. Then mu(S) <= 2080 M eta tau^2 h.

*Zeros.* Either |v2| >= D/8 >= tau h/64 or |v1| >= D/(8 tau) >= h/64. In the first case |v2| sin tau >= tau^2 h/128 > |q(v)|, so by (2) the
values at phi = -tau, tau have opposite signs. In the second case, say v1 > 0: at phi=0 the value is
q + v1(1-cos tau) >= q + .4 tau^2 h/64 > 0, and the mean of the values at -2tau, 2tau is q - v1(cos tau - cos 2tau) <= q - .6 tau^2 h/64 < 0.
In both cases there is phi(z) in [-2tau,2tau] with rho_{theta0+phi(z)}(v) = 0.

*Location.* By (2), |v2||sin phi(z)| <= 2 tau^2 h/1000 + 2h * 2 tau^2 <= 5 tau^2 h, so |v2||phi(z)| <= 10 tau^2 h. If |v2| >= D/8, then
|phi(z)| <= 80 tau^2 h/D. Otherwise D <= 8 tau |v1| <= 16 tau h and |phi(z)| <= 2 tau <= 80 tau^2 h/D. So |phi(z)| <= u := min(2 tau, 80 tau^2 h/D).

*Counting.* By (i), theta0+phi(z) is not in G_x (z is not x because N(v) > 0). Let O be an open set containing [-u,u] \ (G_x - theta0), |O| <= 2 eta u,
and K = [-u,u] \ O, nonempty and compact, contained in G_x - theta0. For z in S let r(z) = dist(phi(z),K) > 0, attained at e(z). By Vitali there are countably many
z_i in S with disjoint intervals B(phi(z_i), r(z_i)) whose 5-fold enlargements cover phi(S). Each B(phi(z_i),r_i) cap [-u,u] lies in O and has length >= r_i, so
sum r_i <= 2 eta u. If |phi(z)-phi(z_i)| <= 5 r_i then |phi(z)-e(z_i)| <= 6 r_i; the phi-derivative of (2) is at most |v1||phi|+|v2| <= 2N(v) <= 2D on
[-2tau,2tau], so |rho_{theta0+e(z_i)}(z-x)| <= 12 D r_i, and by (ii) such z have mass at most 13 M D r_i. Summing, mu(S) <= 26 M D eta u <= 2080 M eta tau^2 h. QED

## Step 3. Slabs

Let A' be a subset of A with d = diam A' <= delta/2, and s = tau^2/1000. We show mu(A') <= d/2.
For x in A' let h(x) = sup{|y-x| : y in A', |q(y-x)| <= s|y-x|} <= d.

*h = 0.* Any two distinct points x,y with h(x)=0 satisfy |q(y-x)| > s|y-x|; so these points lie on the image of a Lipschitz map defined on a
bounded interval, a rectifiable curve, and form a mu-null set.

*h = h(x) > 0.* Let Q = {z in A' : |q(z-x)| <= sh}. If z in Q had |z-x| > h, then |q(z-x)| <= s|z-x| would contradict the definition of h. So |z-x| <= h on Q
and differences v of points of Q satisfy |v| <= 2h, |q(v)| <= 2sh. There is y in Q with |y-x| >= h/2, |q(y-x)| <= s h. Since |v| <= 2|v1|+|v2|+|q(v)|, N(y-x) >= tau h/8.
Let D = sup N(z-z') over z,z' in Q, so D >= tau h/8, and pick a,b in Q with N(a-b) >= D/2. Each z in Q has N(z-a) >= D/4 or N(z-b) >= D/4, so the
Lemma, applied at a and at b, gives mu(Q) <= 4160 M eta tau^2 h = 4.16*10^6 M eta * s h.

*Sum.* By Vitali choose countably many x_i with disjoint B(q(x_i), s h(x_i)/5) whose 5-fold enlargements cover q({h>0}). As |q(v)| <= 2|v| these intervals lie in an interval of length 6d, so
sum s h(x_i)/5 <= 6d, and mu(A') <= 5 * 4.16*10^6 M eta * 6d < d/2.

## Step 4. Conclusion

By Step 3 the measure 2 mu|_A satisfies 2 mu|_A(S) <= diam S whenever diam S <= delta/2 (apply it to A' = A cap S). By the definition of Hausdorff measure,
2 mu|_A <= H^1. Evaluating on A gives 2 mu(A) <= mu(A), so mu(A)=0, a contradiction. QED

## Status and remarks

- This argument was found independently of the routeC agent, which proves the same theorem with the same main idea and has a Lean proof accepted by the checker
  (id own_arXiv_2610_35502_Problem_5_6_4be0c9c1). For that reason this folder's verdict is "duplicate".
- `draft.lean` compiles without sorry. It contains Steps 2 and 3 with these constants (`annulus`, `slab_mass`, `small_piece`). It does not contain
  a formal statement of the problem, nor Steps 1 and 4 or the Lipschitz graph step; those are proved only on paper here.
- "Purely 1-unrectifiable" may be read with Lipschitz graphs (Definition 2.2 of the survey, stated there for the plane) or with rectifiable curves. The proof uses only
  Lipschitz graphs over the line spanned by w (case h = 0), so it covers both readings.
- The proof is written for this curve only. Other non-degenerate curves were not checked.
- Prior art: web searches found no earlier solution; arXiv:2311.14667 (January 2024) lists the restricted Besicovitch-Federer theorem in R^3 as open. The GitHub issue search was rate
  limited, and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so novelty is not established.

## References

arXiv:2610.35502 (Problem 5.6, Definition 2.2); arXiv:2311.14667 (closing remarks); arXiv:2208.06896 (dim > 1 case, abstract and introduction read); P. Mattila, Geometry of Sets and
Measures in Euclidean Spaces, Chapters 15 and 18 (classical proof, cited from memory).
