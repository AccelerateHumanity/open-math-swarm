# Good roots of the full twist are conjugate (Digne-Michel), for every finite Coxeter group and every diagram automorphism

**Source.** arXiv:2611.16017, Conjecture 1.0.3 = 3.1.7, attributed there to Digne-Michel, *Endomorphisms of Deligne-Lusztig varieties* (arXiv:math/0509011), Conjecture 2.2. (The 2006 text asks for slightly more: a morphism in the category D^+ of positive "cyclic shift" conjugations between any two roots. We prove braid conjugacy, which is what 2611.16017 states.)

**Verdict.** Claimed proof. The search for a counterexample found none and led to the proof below. Known before: delta = 1 (Bessis, Finite complex reflection arrangements are K(pi,1), Thm 12.4(ii), as quoted in the source). The argument does not use Bessis's theorem.

## 0. Statement

(W,S) finite Coxeter system, Br its Artin group, **w** in Br the lift of w (product of a reduced word), w0 the longest element, N = l(w0), FT = **w0**^2, delta an automorphism of W preserving S. In Br x| <delta>, c.delta is a *root* for d>=1 if (**c** delta)^d = FT delta^d, and it is *good* if also l((c delta)^i) = i l(c) for 1 <= i <= floor(d/2), with l(x delta^j) = l(x).

**Theorem.** Fix delta and d. If c delta, c' delta are good roots for d, there is g in Br with g **c** delta g^-1 = **c'** delta.

With [BM97, 3.17 and 6.8] (every root is conjugate to a good one, quoted in the source as Theorem 3.1.6) all roots are then conjugate.

Assume W nontrivial.

## 1. Notation and standard facts

V is the (Euclidean, essential) reflection representation, with unit roots, and C the open chamber. D = Aut(W,S) is the group of diagram automorphisms; it acts on V by isometries preserving C, and on W and Br. We compute in Gamma = Br x| D, which contains Br x| <delta>.

(F0) If l(uv) = l(u)+l(v) then **uv** = **u** **v** (Matsumoto). There is a homomorphism l: Gamma -> Z, 1 on generators and 0 on D.

(F1) l(w) = number of root hyperplanes separating C and wC; H_s separates C from wC iff l(sw) < l(w).

(F2) Let omega in D. W^omega acts faithfully on V^omega as a finite reflection group with chamber C^omega = C cap V^omega (nonempty) and simple reflections t_I = longest element of W_I, I an omega-orbit on S (Steinberg). Its hyperplanes are the H_alpha cap V^omega. For u,v in W^omega, lengths add in W iff they add in W^omega: indeed l(uv)=l(u)+l(v) iff no H_alpha separates both C from uC and uC from uvC; test this with p, up, uvp, where p in C^omega. The same criterion in V^omega is additivity of the length l_omega. So factorizations that are length-additive in W^omega lift to products in Br, and all lifts **t_I** are fixed by omega.

(F3) Let eta in D be conjugation by w0. On V, w0 eta = -1. The element Z = **w0** eta of Gamma is central, and Z^2 = FT. (eta is central in D and **w0** is D-fixed.)

## 2. Reduction

**Lemma 1.** Let c delta be a good root for d; put b = **c** delta. There are m >= 1 and commuting omega, tau in D, depending only on d and delta, and z in W^omega such that y := **z** tau satisfies

  (*) y^m = **w0** tau^m,  m l(z) = N,  and w0 tau^m = -1 on V^omega,

and such that b is obtained from y by b = y (d even) or b = y^2 delta^d (d odd, omega = delta^d).

*Proof.* Lengths give d l(c) = 2N.

*d = 2m.* Goodness gives (c delta)^m = u delta^m with l(u) = m l(c) = N, so u = w0, and since lengths add along the way b^m = **w0** delta^m. Take y=b, z=c, tau=delta, omega = eta delta^m. As c delta commutes with its power w0 delta^m, which acts on W as omega, c is omega-fixed. On V, w0 delta^m = -eta delta^m = -omega, which is -1 on V^omega.

*d = 2p+1.* d=1 would give l(c)=2N>N, impossible, so p >= 1. Put sigma = delta^d. FT is central in Br and delta-fixed, so b commutes with b^d = FT sigma, hence with sigma; so sigma(c)=c. Goodness gives b^p = **u** delta^p with l(u) = p l(c) <= N. Let y = b^-p Z. Then
 y = delta^-p **u**^-1 **w0** eta = **z** tau, with z = delta^-p(u^-1 w0), tau = delta^-p eta, l(z) = N - p l(c) = N/d.
As Z is central and Z^2 = FT:
 y^2 = b^-2p Z^2 = b b^-d FT = b sigma^-1;  y^d = (b^d)^-p Z^d = (Z^2 sigma)^-p Z^d = sigma^-p Z.
Take m = d, omega = sigma. b and Z commute with sigma, so z is sigma-fixed. The D-part of y^d is tau^d = eta sigma^-p, so y^d = **w0** tau^d, and w0 tau^d = (w0 eta) sigma^-p is -1 on V^sigma. QED

It suffices to prove:

**Proposition.** Let m, omega, tau be as in (*), and let z, z' in W^omega both satisfy (*). Then **z** tau and **z'** tau are conjugate by a product g of the elements **t_I**^{+-1}.

Indeed g commutes with omega, so for d odd it also conjugates b = y^2 omega to b' = y'^2 omega.

If m = 1 then l(z)=N, z = z' = w0. From now on m >= 2 and theta = pi/m. Replace (W,S,V,C) by (W^omega, {t_I}, V^omega, C^omega): write W_0, V_0, C_0, l_0, and let N_0 be the number of hyperplanes in V_0. tau acts on V_0 as an isometry preserving C_0, and y = z tau is an isometry of V_0 with y^m = -1. By (*) and (F2), w0 = z tau(z) ... tau^{m-1}(z) is length-additive in W_0, so m l_0(z) = N_0.

For a chamber E = gC_0 (g in W_0) put y_E = g^-1 y g = z_E tau with z_E in W_0, and let Y_E = **z_E** tau in Gamma. For a root beta of W_0 and v in V_0 put a_j(v) = <y^j v, beta>, so a_{j+m} = -a_j.

## 3. Crossing a wall

**Lemma 2.** Let u in V_0 lie on exactly one hyperplane H_beta, with a_1(u) a_{-1}(u) < 0, and let E, E' = s_beta E be the two chambers at u. Then Y_E and Y_{E'} are conjugate by some **t**^{+-1}, t a simple reflection of W_0, and l_0(z_E) = l_0(z_{E'}).

*Proof.* E = gC_0, E' = gtC_0 with gtg^-1 = s_beta. So y_{E'} = t z_E tau(t) tau. Near u the signs of a_1, a_{-1} are constant and opposite; so H_beta separates E from exactly one of yE, y^-1 E. Apply g^-1, and write z=z_E. H_t separates C_0 from zC_0 iff l_0(tz)<l_0(z); and it separates C_0 from y_E^-1 C_0 = tau^-1 z^-1 C_0 iff H_{tau(t)} separates C_0 from z^-1 C_0, iff l_0(z tau(t)) < l_0(z). So exactly one of these holds.

If z = t z_1 with l_0(z_1) = l_0(z)-1 and l_0(z tau(t)) > l_0(z), then l_0(z_1 tau(t)) = l_0(z_1)+1, since otherwise l_0(z tau(t)) <= 1 + l_0(z) - 2. So z_{E'} = z_1 tau(t) is length-additive and Y_{E'} = **z_1** tau(**t**) tau = **t**^-1 Y_E **t**.
If z = z_1 tau(t) and l_0(tz) > l_0(z), then likewise z_{E'} = t z_1 is length-additive and Y_{E'} = **t** Y_E **t**^-1. QED

## 4. Moving to the eigenspace

Let A = y + y^-1 (self-adjoint) and P = ker(A - 2 cos theta) in V_0. Eigenvalues of y are e^{ik theta}, k odd, so 2 cos theta is the largest possible eigenvalue of A, attained exactly for e^{+-i theta}.

**Lemma 3.** Let y = z tau satisfy (*). There is a chamber E with E cap P nonempty and Y_E conjugate to Y_{C_0} = **z** tau by a product of **t**^{+-1}.

*Proof.* For a chamber E and root beta let n_beta(E) be the number of j in {0,...,m-1} for which a_j, a_{j+1} have opposite signs on E. As a_m = -a_0, n_beta is odd, so >= 1. Summing over hyperplanes, sum n_beta(E) = sum_j #{hyperplanes separating y^jE, y^{j+1}E} = m l_0(z_E). For E=C_0 this is N_0, so all n_beta(C_0) = 1.

Let p: V_0 -> P be the orthogonal projection (it commutes with y). *No root beta is orthogonal to P*: take v in C_0. As n_beta=1 and a_{j+m}=-a_j, after replacing beta by -beta if necessary there is r with a_r,...,a_{r+m-1} > 0. Then the real part of e^{i theta (r + (m-1)/2)} * sum_{j=r}^{r+2m-1} a_j e^{-i theta j} is 2 sum_{j=r}^{r+m-1} a_j cos(theta (j-r-(m-1)/2)) > 0, all cosines being positive. This Fourier coefficient only depends on the component of v in the eigenspaces for e^{+-i theta}, i.e. it is computed by <y^j p(v), beta>. So <y^j p(v), beta> is not zero for some j, and beta is not orthogonal to P.

Choose v in C_0 generic: (i) v_t = exp(tA)v never lies on two different hyperplanes (the bad v form a countable union of images of R x L, codim L = 2, so a null set); (ii) p(v) is on no hyperplane (possible by the last paragraph). For each beta, <v_t,beta> is analytic in t and nonzero at t=0, so there are finitely many crossings in bounded time. As t -> infinity, e^{-2t cos theta} v_t -> p(v), so for large t v_t is in the chamber of p(v), which meets P.

*Every crossing is of the type in Lemma 2.* By induction all n_beta = 1 before the crossing. Let u = v_{t0} be on H_beta only. If a_1(u) = 0 or a_{-1}(u) = 0 then y^{-+1} beta is orthogonal to u, so y beta = +-beta, A beta = +-2 beta, and <v_t,beta> = e^{+-2t}<v,beta> never vanishes, a contradiction. If a_1(u), a_{-1}(u) have the same sign, say positive (change beta to -beta), then d/dt a_0(v_t) = a_1 + a_{-1} > 0 at t0, so just before t0 we have a_0 < 0 < a_1, a_{-1}. These are two sign changes, at steps -1 -> 0 and 0 -> 1, distinct mod m as m >= 2, so n_beta >= 2, a contradiction. So a_1(u)a_{-1}(u) < 0 and Lemma 2 applies. l_0(z_E) does not change, so sum n_beta(E') = N_0 and again all n_beta(E') = 1. QED

## 5. Springer's theorem and moving inside P

Let z, z' satisfy (*). By Lemma 3 we may replace **z** tau, **z'** tau by conjugates y_1 = z_1 tau, y_2 = z_2 tau for which P_i = ker(y_i + y_i^-1 - 2 cos theta) meets C_0. (Only this property is used from now on, not (*).)

**Lemma 4 (Springer, Regular elements of finite reflection groups, Thm 6.4).** There is h in W_0 with y_2 = h y_1 h^-1.

*Proof (for completeness).* Let zeta = e^{i theta}, and V(x) = ker(x - zeta) on V_0 tensor C. P_i tensor C = V(y_i) + conjugate of V(y_i). If V(y_i) were in a (complexified, real) hyperplane, so would be its conjugate and P_i; so V(y_i) contains regular vectors. Let f_1..f_n be basic invariants of W_0 chosen as eigenvectors, f_i(tau v) = e_i f_i(v), d_i = deg f_i, and pi = (f_i): V_0 tensor C -> C^n the quotient map. The union U of all V(w tau), w in W_0, is {v : f_i(zeta v) = f_i(tau v) for all i} = pi^-1(L), L = {x_i = 0 whenever zeta^{d_i} is not e_i}, a coordinate subspace. At a regular v in V(y_i), pi is a local isomorphism, and V(y_i) is the only V(w tau) through v (w tau v = y_i v forces w tau = y_i), so dim V(y_i) = dim L. pi is finite, so pi(V(y_i)) is closed of dimension dim L in L, hence equals L. Take v in V(y_1) regular; there is v' in V(y_2) with pi(v')=pi(v), i.e. v' = hv, h in W_0. Then y_2 h v = zeta h v = h y_1 v, so h^-1 y_2 h = y_1, both being in W_0 tau and v regular. QED

Write y = y_1, P = P_1. Both C_0 and D_0 := h^-1 C_0 meet P (h^-1 maps P_2 to P_1). Moreover y_{D_0} = h y h^-1 = y_2. So it remains to go from C_0 to D_0 by crossings as in Lemma 2.

On P let J = (y - cos theta)/sin theta; J^2 = -1. For a root beta let L_beta = {u in P: <u,beta> = <yu,beta> = 0}. It is J-stable, so of even dimension, and it is not P, as P meets a chamber. So it has real codimension >= 2, and P minus the union of all L_beta is path connected. Take in it a polygonal path K from a point of C_0 to a point of D_0. By compactness there is k > 0 with |<u,beta>| + |<yu,beta>| >= k for all u in K and all beta. Perturb the vertices of K slightly in V_0 so that the new path K' has ends in C_0 and D_0, meets no intersection of two different hyperplanes, and crosses hyperplanes finitely often. Let u' in K' be on H_beta, within e of u in K. Then |<u,beta>| <= e, |<yu,beta>| >= k - e, and <y^-1 u,beta> = 2 cos theta <u,beta> - <yu,beta>. For e small, <yu',beta> and <y^-1 u',beta> are therefore nonzero of opposite signs. So Lemma 2 applies at every crossing of K', and Y_{C_0} = **z_1** tau is conjugate to Y_{D_0} = **z_2** tau by a product of **t**^{+-1}. This proves the Proposition and the Theorem. QED

## 5b. A second, shorter proof of the Proposition from a published theorem

This replaces the wall-crossing arguments (Lemmas 2, 3 and the path at the end of section 5) by the theorem of He and Nie (*Minimal length elements of finite Coxeter groups*, arXiv:1108.0282, Theorem 3.2(2); earlier Geck-Pfeiffer, and Geck-Kim-Pfeiffer in the twisted case): *two minimal length elements of a conjugacy class of W_0 tau are strongly conjugate*, i.e. joined by a chain of steps y -> y' = x y x^-1, x in W_0, l(y) = l(y'), with l(xy) = l(x)+l(y) or l(y x^-1) = l(x)+l(y).

1. A strong conjugation lifts to Br. In the first case xy = y'x and both products are length-additive, so **x** Y = Y' **x**; in the second yx^-1 = x^-1y' and the same argument applies to **x^-1**.
2. Let y = z tau, y' = z' tau satisfy (*). The Fourier paragraph of Lemma 3, applied with E = C_0, shows that no root is orthogonal to P(y); likewise for y'. So V(y), V(y') contain regular vectors, and by Lemma 4 y and y' are conjugate under W_0.
3. y has minimal length in its class: if w is conjugate to y then w^m = -1 on V_0, so every hyperplane separates w^jC_0 and w^{j+1}C_0 for some 0 <= j < m, whence m l_0(w) >= N_0 = m l_0(y). The same holds for y'.

By He-Nie y and y' are strongly conjugate in W_0 tau, and by 1 and (F2) their lifts are conjugate. QED

The reduction in Lemma 1 is essential: good roots need not have minimal length in their class in W delta. (In W = S_{n+1}, delta = 1, d = n, good roots have length n+1, but their class, the n-cycles, contains elements of length n-1.)

## 6. Computer check

`check.py` (this folder) lists all good roots for each d dividing 2N (roots are tested by Garside normal forms in the braid monoid, independently of the proof), checks the identities of Lemma 1 for each, and then counts classes under the single steps of Lemma 2 by generators of W^omega. The proof does not say that these steps connect *all* solutions of (*) without leaving them (section 5 forgets (*)), but this was so in every case: always one class, and no step left the set. Cases: A1-A5, 2A2-2A6, B2-B4, twisted I2(4..8), D4, 2D4, 3D4, D5, 2D5, 2D6, H3, H4, F4, 2F4, 2E6, and reducible examples (A1^2, A1^4, A2^2, A2^3, A3^2 with factors permuted, also with an extra flip, and A1 x A2). For twisted A4, d=4 the steps are by generators of W^omega = B2, which is why conjugation by single simple reflections of A4 passes through roots that are not good; for twisted A5, d=3, W^omega = B3.

Run: `python3 check.py` and `python3 check.py big`.

## 7. What remains uncertain

- The proof has been checked by its author (an AI system) line by line and by computer in the cases above, not by a referee. The Lean file `draft.lean` contains the statement and the group identities of Lemma 1; the geometric part is not formalized.
- Novelty: web searches and the text of arXiv:2611.16017, 1110.4863, 2205.06383, math/0509011 show no proof for twisted delta. GitHub search was unavailable (rate limit), and Zenodo, the Palomar registry and Semantic Scholar are blocked on the machine used. Bessis's paper was not opened. Given section 5b, the result is a short consequence of Lemma 1, Springer and He-Nie, so it may be known to experts. Another agent in this project (folder ending in _routeB) independently wrote a different, topological proof via Brieskorn's theorem.

## References

- arXiv:2611.16017; F. Digne, J. Michel, arXiv:math/0509011 and arXiv:1110.4863.
- D. Bessis, Finite complex reflection arrangements are K(pi,1), Thm 12.4 (quoted from the source).
- M. Broue, J. Michel, Sur certains elements reguliers des groupes de Weyl et les varietes de Deligne-Lusztig associees (quoted from the source).
- X. He, S. Nie, Minimal length elements of finite Coxeter groups, arXiv:1108.0282, Theorem 3.2.
- T. A. Springer, Regular elements of finite reflection groups, 1974. R. Steinberg, Endomorphisms of linear algebraic groups, 1968 (fixed points of diagram automorphisms).
