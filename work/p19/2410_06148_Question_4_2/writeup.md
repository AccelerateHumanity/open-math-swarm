# A copy of H with |c(H')| <= alpha Delta(H), alpha < 2, in every balanced colouring of K_n

**Source.** L. Hollom, A. Mond, J. Portier, *Almost colour-balanced spanning forests in complete graphs*, arXiv:2410.06148, Question 4.2.

**Statement.** Let H be a graph on n vertices with maximum degree Delta and let c : E(K_n) -> {-1,+1} be balanced (its values sum to 0). Is there a copy H' of H in K_n with |c(H')| <= alpha Delta, for some universal constant alpha < 2? (In display (4.2) the paper writes F' for H'. It notes just before the question that |c(H')| <= Delta + delta <= 2 Delta is always attainable.)

**Verdict.** Yes. The proof below gives alpha = 2 - 10^{-4}; no attempt was made to optimise.

## Notation

Copies are images of bijections f : V(H) -> V(K_n), and c(f) = sum over edges yz of H of c(f(y)f(z)). +1 is red, -1 is blue. For w in V(H), s_w(f) = sum over y in N(w) of c(f(w)f(y)). f.(uv) is f with the images of u and v exchanged. All c(f) average to 0 over f.

Suppose the claim fails for some H, c, with Delta >= 1: |c(f)| > alpha Delta for all f. Then both signs occur, and since transpositions generate the symmetric group there is a **critical pair**: f and u, v in V(H) with c(f) > 0 > c(f.(uv)). Write f' = f.(uv), a = f(u), b = f(v).

**Three-vertex formula.** Let w be a third vertex and d = f(w). For z in {u,v,w} and a position p put t_z(p) = sum over y in N(z)\{u,v,w} of c(p f(y)). For a bijection g agreeing with f outside {u,v,w},

c(g) = K + t_u(g(u)) + t_v(g(v)) + t_w(g(w)) + (colours of the at most 3 edges of H inside {u,v,w}),

K independent of g. We write g as the triple (g(u),g(v),g(w)): f = (a,b,d), f' = (b,a,d). Put p = t_w(a) - t_w(d), q = t_w(b) - t_w(d).

Small degrees (Delta < 10^4) are treated exactly: there alpha Delta > 2 Delta - 1, so |c(f)| >= 2 Delta for all f. Large degrees (Delta >= 5000) use a robust version and an averaging argument.

## Part A. 2 <= Delta < 10^4

Here |c(f)| >= 2 Delta for all f. (Balance is used only to have both signs.)

**A0.** For a critical pair, c(f) - c(f') >= 4 Delta, while the change is at most 2|N(u)\N[v]| + 2|N(v)\N[u]| <= 4 Delta. So equality holds everywhere: c(f) = 2 Delta, c(f') = -2 Delta, u and v are non-adjacent of degree Delta with disjoint neighbourhoods, a is red to f(N(u)) and blue to f(N(v)), b is blue to f(N(u)) and red to f(N(v)). In particular n >= 2 Delta + 2.

Replacing (c,f) by (-c,f') keeps a critical pair and changes the sign of the colour assigned to ab. So we may assume **c(ab) = -1**.

**A1.** *Let (f;u,v) be critical with c(ab) = -1 and w in N(u). Then (f;w,v) is critical, c(f(w)b) = -1, deg w = Delta and all H-edges at w are red under f.*

Proof. w is not adjacent to v. With d = f(w): c(ad) = 1, c(bd) = -1, t_u(a) = Delta-1 = -t_u(b), t_v(b) = Delta = -t_v(a), and c(f) = 2 Delta gives K = -t_w(d). Let x = t_v(d) in [-Delta,Delta], y = t_u(d) in [-(Delta-1),Delta-1]; |p|,|q| <= 2 Delta - 2.
- (d,b,a) has value y + Delta + 1 + p >= -2 Delta + 4, so it is >= 2 Delta: y + p >= Delta - 1, hence p >= 0.
- (b,d,a) has value -(Delta-1) - 1 + x + p = x + p - Delta <= 2 Delta - 2, so it is <= -2 Delta: x + p <= -Delta. With p >= 0: x = -Delta, p = 0 and then y = Delta - 1.
- (a,d,b) has value Delta - 1 - 1 + x + q = q - 2 <= 2 Delta - 4, so q <= -2 Delta + 2, i.e. q = -2 Delta + 2. Hence t_w(d) = Delta - 1, so w has Delta - 1 neighbours besides u, all joined in red; the edge uw is red too.
- The value of (a,d,b) = f.(vw) is -2 Delta, so (f;w,v) is critical. QED

(By symmetry in u,v the same holds for w in N(v), with (f;u,w).)

**A2.** *Let (f;u,v) be critical and w distinct from u,v and adjacent to neither. Then deg w = Delta and the H-edges at w are all red or all blue under f.* (Valid also for Delta = 1.)

Proof. Now t_u(a) = t_v(b) = Delta, t_u(b) = t_v(a) = -Delta, K = -t_w(d); x, y in [-Delta,Delta]. Suppose |p|, |q| < 2 Delta.
(d,b,a) has value Delta + y + p >= p > -2 Delta, so it is >= 2 Delta and p >= 0. (b,d,a) has value -Delta + x + p <= p < 2 Delta, so it is <= -2 Delta, whence p <= 0 and, as p = 0, x = -Delta. (a,d,b) has value Delta + x + q = q, contradiction with |q| < 2 Delta. So |p| or |q| equals 2 Delta, which forces |t_w(d)| = Delta. QED

**A3.** *If Delta >= 2 and (f;u,v) is critical with c(ab) = -1, then all H-edges are red under f.*

Proof. By A0-A2 every vertex is monochromatic under f, and u, v and their neighbours are red. Suppose w is all blue. Then w is not in N[u] or N[v]; t_w(d) = -Delta, so p, q >= 0. The value of (d,a,b) is -Delta + y + q and of (b,d,a) is -Delta + x + p. If both were negative, then y + q <= -Delta and x + p <= -Delta, so x = y = -Delta and p = q = 0, and (a,d,b) would have value 0. So one of them is positive. By symmetry between u and v let it be g = (d,a,b) = f'.(uw). (f' is negative, g is positive.)

- If c(bd) = -1: (g;w,u) is critical with colour c(g(w)g(u)) = c(bd) = -1. Let m in N(w). By A1 all edges at m are red under g. m is not adjacent to u or v (their neighbours are red under f, but the edge mw is blue), and m is not u or v. As Delta >= 2, m has a neighbour y other than w, and y is not u, v, so g and f agree at m and y: the edge my is red under f. But mw is blue under f, contradicting A2 for m.
- If c(bd) = +1: for the colouring -c, (f';u,w) is critical with colour -1 (f'(u) = b, f'(w) = d). Let m in N(u). By A1 all edges at m have colour +1 under -c and f', i.e. they are blue under f'. m has a neighbour y other than u, and y is not v because N(u), N(v) are disjoint and v is not adjacent to m. So f and f' agree at m, y and my is blue under f, but m is red under f by A1. Contradiction. QED

**Conclusion of Part A.** H is Delta-regular and all its edges are red under f, so 2 Delta = c(f) = n Delta/2 and n = 4. But n >= 2 Delta + 2 >= 6. Contradiction.

## Part B. Delta = 1

By A0-A2 (whose proofs cover Delta = 1; in A1 the bounds read y = p = q = 0), H is a perfect matching. Work with perfect matchings M of K_n directly: |c(M)| >= 2 for all M. A0, A1 (after possibly replacing c by -c) give a matching M with c(M) = 2 and two of its edges X = aa*, Y = bb*, both red, with the four edges between X and Y blue. Call (M;X,Y) *good*. For a vertex z let z* be its partner in M.

If M' arises from M by re-matching the vertices of some edges of M whose colours sum to s to new edges whose colours sum to s', then 2 - s + s' != 0 (the value is even and at least 2 in absolute value).

**B1.** *Let (M;X,Y) be good and z a vertex outside X and Y. Then c(za) = c(za*) = -c(zb) = -c(zb*), and c(zz*) = c(za)c(z*a).*

Proof. The edges of M other than X, Y have sum 0. So if a blue edge exists outside X, Y, so does a red one, and conversely.

*Blue edge zz\*.* Here s = 1 for the three edges X, Y, zz*, so s' != -1. The matchings {ij, i*z, j*z*} with i in X, j in Y (ij is blue) give c(i*z) + c(j*z*) != 0. So z has one colour x to both vertices of X, and z* has the same colour x to both vertices of Y; likewise, exchanging z and z*, z* has a colour y to X and z has colour y to Y. Re-matching X and zz* to {za*, z*a} (s = 0) gives x + y != -2. Suppose x = y = 1. Take a red edge ww* outside X, Y; for X, Y, zz*, ww* we have s = 2, s' != 0. The matchings {z i, z* i*, w j, w* j*} (i in X, j in Y) and those with X, Y exchanged give that c(wj) + c(w*j*) is not -2; the re-matching of Y and ww* to {wj, w*j*} (s = 2) gives that this sum is not 0; so c(wj) = c(w*j*) = 1 for all j in Y, and similarly for X. Then {ab, a*w, b*w*} together with X, Y, ww* (s = 3, s' != 1) has s' = 1, contradiction. So x = -y, which is the claim for z and z*, and c(zz*) = -1 = xy.

*Red edge ww\*.* Take a blue edge zz* outside X, Y. By the first case, naming suitably, z is red to X and z* is red to Y. Re-matching X, ww* (s = 2, s' != 0) gives c(wi) = c(w*i*) for i in X, and similarly for j in Y. For i in X, j in Y: {i*j*, wi, w*j} (s = 3, s' != 1) gives that c(wi), c(w*j) are not both 1; {z i*, z* j*, w i, w* j} (s = 2, s' != 0) gives that they are not both -1. So c(w*j) = -c(wi) for all i in X, j in Y, so w is constant on X, w* is constant on Y with the opposite colour; and c(wj*) = c(w*j). This is the claim, and c(w*a) = c(wa*) = c(wa) gives c(ww*) = 1 = c(wa)c(w*a). QED

**B2.** *Let (M;X,Y) be good. Put g(a) = 1 and g(z) = c(za) for z != a. Then c(zz') = g(z)g(z') for all z != z'.*

Proof. B1 gives this if one of z, z' lies in X or Y, or if z' = z*. Let z, z' be outside X, Y, z' != z*.
- zz* red: then g(z) = g(z*). If g(z) = -1, all edges between X and zz* are blue, so (M;X,zz*) is good, and B1 for it gives c(z'z) = -c(z'a) = -g(z'). If g(z) = 1, then all edges between Y and zz* are blue, (M;zz*,Y) is good and c(z'z) = -c(z'b) = c(z'a) = g(z').
- zz* blue: then g(z*) = -g(z). If g(z) = 1, replace X, zz* in M by az, a*z*, of colours 1, -1. The new matching has the same value and (az,Y) is good for it, so B1 gives c(z'a) = c(z'z), as z' is not in {a,z} or Y; if z' = a* there is nothing to prove. If g(z) = -1, then c(zb) = 1, and replacing Y, zz* by bz, b*z* gives in the same way c(z'z) = c(z'b) = -g(z'). QED

**B3. Contradiction.** By B2 the sum of all colours is ((sum g)^2 - n)/2. Balance gives (n - 2p)^2 = n, where p is the number of z with g(z) = -1. Let beta be the number of blue edges of M: these are the edges with exactly one end in {g = -1}, so p = beta mod 2; and c(M) = n/2 - 2 beta = 2, so n = 4 beta + 4. Then (2 beta + 2 - p)^2 = beta + 1, so p = beta + 1 mod 2. Contradiction.

(Without balance the statement for Delta = 1 is false: the colourings found in B2, two red cliques of suitable parity joined in blue, are exactly the exceptions. The parity in B3 is what saves the balanced case.)

## Part C. Delta >= 5000

Let eps = 10^{-4}, L = (2 - eps) Delta, |c(f)| > L for all f, and kappa = 2 eps Delta + 6 <= 0.0014 Delta.

**C1.** *If (f;u,v) is critical, then |s_w(f)| >= (15/16) Delta for every w in V(H). Also n >= 2 Delta - 2 kappa.*

Proof. c(f) - c(f') > 2L and the edges inside {u,v,w} contribute at most 3 to each value, so t_u(a) + t_v(b) - t_u(b) - t_v(a) >= 4 Delta - kappa. Each term is at most Delta in absolute value. So t_u(a), t_v(b) >= Delta - kappa and t_u(b), t_v(a) <= -(Delta - kappa). This gives the claim for w = u, v, and the bound on n, because a has at least Delta - kappa red and Delta - kappa blue edges. Let w be another vertex and C = K + t_w(d). From c(f) > L, c(f') < -L we get |C| <= kappa. Suppose |p|, |q| < 2 Delta - 10 kappa.
- (d,b,a): value >= -kappa - Delta + Delta - kappa + p - 3 > -L, so it is > L, so p >= L - kappa - 2 Delta - 3 >= -2 kappa.
- (b,d,a): value <= kappa - Delta + kappa + Delta + p + 3 < L, so it is < -L, so t_v(d) <= -L + kappa + Delta + 2 kappa + 3 <= -Delta + 4 kappa.
- (a,d,b): absolute value <= kappa + |t_u(a) + t_v(d)| + |q| + 3 <= kappa + 4 kappa + |q| + 3 < 2 Delta - 4 kappa < L, a contradiction.

So |p| or |q| is at least 2 Delta - 10 kappa, whence |t_w(d)| >= Delta - 10 kappa and |s_w(f)| >= Delta - 11 kappa >= (15/16) Delta. QED

In particular all degrees in H are at least 15 Delta/16.

**C2.** *Let N = n - 1. Some vertex a of K_n has red degree R >= N/6 and blue degree B >= N/6.*

Proof. Otherwise every vertex is of red type (blue degree < N/6) or blue type (red degree < N/6). Let there be rho and beta of them, rho + beta = n, beta <= rho by symmetry. Among the rho beta edges between the types fewer than rho N/6 are blue (if rho > 0) and at most beta N/6 are red, so rho beta < nN/6, and rho >= n/2 gives beta < N/3. The sum of all blue degrees is at most rho N/6 + beta N = nN/6 + (5/6) beta N < nN/6 + (5/18) N^2 < nN/2. But this sum is nN/2. Contradiction. QED

Fix such an a, any x in V(H), and let k = deg x, 15 Delta/16 <= k <= Delta. For f with f(x) = a let r(f) be the number of red edges at x under f. Call f *mid* if f(x) = a and Delta/32 < r(f) < k - Delta/32. For mid f, |s_x(f)| = |2r(f) - k| < 15 Delta/16.

**C3.** *All f with f(x) = a and Delta/32 + 1 < r(f) < k - Delta/32 - 1 have the same sign of c(f).*

Proof. If f is mid then c(f) and c(f.(yz)) have the same sign for all y, z: otherwise one of f and f.(yz) is a positive member of a critical pair, for c or for -c, with f in the role of f; apply C1 to it. So it is enough to join f_1 to f_2 (both as in the claim) by transpositions through mid bijections. If f_1 != f_2, take y with f_1(y) != f_2(y) and exchange in f_1 the images of y and of f_1^{-1}(f_2(y)); this increases the number of agreements with f_2, fixes x and changes r by at most 1. If r(f_1) < r(f_2), choose y in N(x) with f_1(y) blue and f_2(y) red to a, so that r does not decrease; symmetrically if r(f_1) > r(f_2). So r always stays within distance 1 of the interval between its two end values. QED

Replacing c by -c if necessary, c(f) > L for all f of C3.

**C4 (averaging).** For feasible r let Q(r) be the mean of c(f) over f with f(x) = a and r(f) = r. *Q is a polynomial of degree at most 2 in r.* Indeed the images of the edges at x contribute 2r - k. Let rho, chi, beta be the mean colours of the edges inside the red neighbourhood of a, between the two neighbourhoods, and inside the blue one. An edge yz of H - x has mean colour

- y, z in N(x): [r(r-1) rho + 2r(k-r) chi + (k-r)(k-r-1) beta] / (k(k-1)),
- y in N(x), z not: [r(R-r) rho + (r(B-k+r) + (k-r)(R-r)) chi + (k-r)(B-k+r) beta] / (k(N-k)),
- y, z not in N(x): the first formula with r, k replaced by R - r, N - k.

If f is uniform among all f with f(x) = a, then r(f) is hypergeometric, with mean mu = kR/N and variance Var = k R B (N-k) / (N^2 (N-1)). So E Q(r) = E[c(f) | f(x) = a]. In this mean each edge at x has mean colour (R-B)/N and, as the total of all colours is 0, each other edge has mean colour -(R-B)/(N(N-1)/2). With 0 <= 2 e(H - x) <= N Delta we get

|E Q| = |R-B|/N * |k - 2e(H-x)/(N-1)| <= Delta N/(N-1) < 1.5 Delta < L.

**C5 (contradiction).** Let l = floor(mu), and W = E[(r-l)(r-l-1)], which is >= 0 as r is an integer and equals Var + (mu-l)(mu-l-1) <= Var <= k/3. Let t = ceil(sqrt(k)). Write Q(r) = A(r) + G (r-l)(r-l-1) with A affine. Then E Q = A(mu) + G W. All four integers l - t, l, l+1, l+1+t are values of r as in C3 and feasible: by C1 and C2, mu lies in [k/6, 5k/6], k >= 4687, and Delta/32 + 1 < k/6 - 1 - t; feasibility (r <= R and k - r <= B) follows from k/N < 0.51 and R, B >= N/6: l + 1 + t <= 0.51 R + 1 + t <= R, since 0.49 R >= 0.49 k/(6 * 0.51) > 1 + t, and the same for blue. So Q > L at these four points. A convex combination of the values at l, l+1 is A(mu), and a convex combination of the values at l - t, l + 1 + t is A(mu) + G t(t+1) (the combinations have mean mu). Since 0 <= W <= t(t+1), E Q = A(mu) + G W is a convex combination of these two numbers, so E Q > L. This contradicts C4. QED

Parts A, B, C together (Delta = 0 is trivial) prove the statement with alpha = 2 - 10^{-4}.

## Checks

- `check_exact.py` (SAT, all 2-colourings, balanced or not): for all regular H with Delta >= 2 on 6 and 7 vertices and all 2-regular H on 8 vertices no colouring has copies of both signs and all |c| >= 2 Delta (Part A). For Delta = 1 the solutions on 4 and 8 vertices (6 and 112) are all of the form c(zz') = +-g(z)g(z'), as in B2, and there are none on 6.
- `check_mean.py`: the formula for Q(r) in C4 agrees with brute force on random small instances.

- `solution.lean`: complete formal proof (Lean 4 with Mathlib), accepted by the project's checker, id `own_arXiv_2410_06148_Question_4_2_534fab1c`; axioms used: propext, Classical.choice, Quot.sound. It follows the argument above, with alpha = 19999/10000; it treats Delta < 5000 exactly and Delta >= 5000 by averaging.

## Prior art, and what could not be searched

No settlement was found in three web searches. The abstract and introduction of arXiv:2604.09449 (Hogan, Scott, Tsarev) give O(Delta^2 k^2 log 2Delta) for general H, which does not give a constant below 2; arXiv:2601.18789 (Banerjee, Hollom) is about H-factors (seen in search extracts only). The case Delta = 1 (perfect matchings) is close to known results on zero-sum perfect matchings; the proof in Part B is self-contained. GitHub search was almost entirely refused (rate limit): the one query that worked found only an issue whose title concerns the forest bound Delta/2 + 18, and that issue was not opened. Zenodo, the Palomar registry and Semantic Scholar could not be opened. So an independent earlier answer cannot be excluded.
