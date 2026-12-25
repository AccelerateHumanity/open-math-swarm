# Convex bodies whose Banach-Mazur distance to the simplex exceeds the dimension

**Source.** "Banach-Mazur distance and related methods of comparing convex bodies", arXiv:2611.21947, Problem 8(i):
*For n >= 3, do there exist K_n, L_n in C^n with d_BM(K_n, L_n) > n?*
Here C^n is the set of convex bodies in R^n (compact, convex, non-empty interior), and
d_BM(C,D) = inf{ lambda : D ⊂ a(C) ⊂ h_lambda(D) }, a affine, h_lambda a homothety with positive ratio lambda (Definition 1).

**Verdict.** Yes, for every n >= 3.

> **Theorem.** For every n >= 3 there is a convex body K in R^n with d_BM(K,T) > n, T the n-simplex. K can be taken
> with smooth support function and arbitrarily close to the Euclidean ball.

The proof is an existence proof: the body is a generic symmetric smooth body plus a small odd perturbation, and no
numerical value of the excess is given. Part (ii) of Problem 8 is not touched.

Status: complete pen-and-paper proof, with numerical tests of the formulas. The Lean file is a draft, not an accepted proof.

## 0. Notation

A simplex is given by its vertices x = (x_0,...,x_n), affinely independent; X ⊂ (R^n)^{n+1} is the open set of all such x.
Let l_i be its barycentric coordinates (affine, l_i(x_j)=delta_ij) and nu_i = nu_i(x) the gradient of l_i:
l_i(y) = l_i(0) + <nu_i,y>. Then

* (0.1) sum_i nu_i = 0, and this is the only linear relation up to scalars (the nu_i span R^n). So for n >= 2 the nu_i are
  non-zero and pairwise non-parallel.
* (0.2) sum_i <nu_i,x_i> = sum_i (1 - l_i(0)) = n + 1 - 1 = n.
* (0.3) The derivative of x -> nu(x) in direction t=(t_j) is (N t)_i = - sum_j <nu_i,t_j> nu_j.
  (Differentiate l_i^{x+st}(x_j+st_j) = delta_ij: the derivative of l_i is the affine function with value -<nu_i,t_j> at x_j.)
  Hence <Nt,s> = - sum_{i,j} <nu_i,t_j><nu_j,s_i>, so N is a symmetric operator on (R^n)^{n+1}.
* nu_i(-x) = -nu_i(x), and N is the same operator at x and -x.

h_K is the support function of K. For a body K put F_K(x) = sum_i h_K(-nu_i(x)).

**Lemma 1.** If d_BM(K,T) < mu then there is x in X with all x_i in K and F_K(x) < mu.

Proof. There are a simplex S with vertices x_i in K, lambda < mu and b with K ⊂ lambda S + b. On lambda S + b we have
l_i(lambda z + b) = lambda l_i(z) + c_i with constants c_i, and summing over i gives sum c_i = 1 - lambda. As l_i >= 0 on S,
l_i >= c_i on K, i.e. h_K(-nu_i) = l_i(0) + max_K(-l_i) <= l_i(0) - c_i. Summing, F_K(x) <= 1 - (1 - lambda) = lambda. ∎

(In fact d_BM(K,T) = min F_K(x) over simplices with vertices in K; only the lemma is needed.)

**Smooth symmetric bodies.** Let h be an even, positively 1-homogeneous function, C^∞ on R^n \ {0}, with D²h(v) positive
definite on v^⊥ for v ≠ 0; it is the support function of a body M = -M. grad h(v) is the unique point of M at which <v,.>
is maximal. Put H_i = D²h(nu_i): symmetric, H_i nu_i = 0, H_i >= 0. H = diag(H_0,...,H_n) on (R^n)^{n+1}.

Call x in X **critical** (for M) if x_i = grad h(nu_i(x)) for all i. (These are the critical points of the volume of
simplices inscribed in M.) If x is critical, so is -x.

**Lemma 2.** If x in X, all x_i in M and F_M(x) <= n, then x is critical. Every critical x has F_M(x) = n.
The critical set is compact.

Proof. M = -M, so F_M(x) = sum h(nu_i) >= sum <nu_i,x_i> = n by (0.2). Equality forces h(nu_i) = <nu_i,x_i> for each i, i.e.
x_i = grad h(nu_i). Conversely h(nu_i) = <nu_i, grad h(nu_i)>. For compactness: F_M(x) <= n means that M lies in the simplex
{l_i >= l_i(0) - h(-nu_i)}, a homothet of S with ratio F_M(x) (nonnegative since S ⊂ M), so vol S >= n^{-n} vol M; the
simplices with vertices in M and volume >= c > 0 form a compact subset of X, and criticality is a closed condition. ∎

The same volume bound holds for any body K: S ⊂ K and F_K(x) <= mu imply vol S >= mu^{-n} vol K.   (0.4)

## 1. A generic symmetric body

**Proposition 3.** Let n >= 2. There is h as above, arbitrarily close to |v|, such that

(a) at every critical x the operator 1 - HN is invertible; consequently there are finitely many critical x;

(b) if x, x' are critical and nu_i(x) is parallel to nu_j(x') for some i, j, then x' is ±x up to a renumbering of the vertices.

Proof. Let P be the space of homogeneous polynomials of degree 2m on R^n, m = 2n+2, and h_p(v) = |v| + p(v)/|v|^{2m-1}, p in a
small ball U around 0 in P. h_p is even, 1-homogeneous and has positive definite Hessian on v^⊥ if U is small.

*Interpolation.* Let v_1,...,v_k be non-zero and pairwise non-parallel, k <= 2n+2. Then
p -> (grad (p/|v|^{2m-1})(v_j))_j from P to (R^n)^k is onto.
For j fixed let q_j be the product over l ≠ j of the squares of linear forms vanishing at v_l and not at v_j, and p = q_j |v|^{2r} Q
with Q a quadratic form and 2(k-1)+2r+2 = 2m. Then p vanishes to second order at v_l, l ≠ j. Near v_j the function is f = phi Q
with phi homogeneous of degree -1 and phi(v_j) ≠ 0. If w were orthogonal to grad f(v_j) for all Q, then
phi(v_j) dQ(v_j)[w] + Q(v_j) dphi(v_j)[w] = 0 for all Q. If w = c v_j, Euler's identity gives c f(v_j) = 0 for all Q, so c = 0.
If w is not parallel to v_j, take Q = l² with l(v_j) = 1 and l(w) = s arbitrary: 2s phi(v_j) + dphi(v_j)[w] = 0 for all s, which
is impossible. So the gradients at v_j fill R^n, with zero gradient at the other points.

*(a).* Let Phi(p,x) = (x_i - grad h_p(nu_i(x)))_i, U × X -> R^{n(n+1)}. By (0.1) and interpolation (k = n+1), d_pPhi is onto. So
Phi^{-1}(0) is a manifold of dimension dim P, and by Sard's theorem almost every p is a regular value of its projection to U.
For such p, d_xPhi is invertible at every critical x (parametric transversality; dim X = n(n+1)). By (0.3), d_xPhi = 1 - HN.
Then critical points are isolated, and by Lemma 2 there are finitely many.

*(b).* Let x, x' be critical for h_p, and let I be the set of i such that nu_i(x) is parallel to some nu_j(x'); this j = sigma(i)
is unique and sigma is injective by (0.1). Let k = |I| >= 1 and nu_{sigma(i)}(x') = a_i nu_i(x). As h_p is even, grad h_p is odd and
0-homogeneous, so x'_{sigma(i)} = s_i x_i, s_i = sign a_i.

If k = n+1: 0 = sum_i nu_{sigma(i)}(x') = sum a_i nu_i(x), so all a_i are equal by (0.1), all s_i are equal, and x' = ±x up to numbering.

Suppose 1 <= k <= n and fix I, sigma, s (finitely many choices). Let W be the set of (x,x') in X × X with x'_{sigma(i)} = s_i x_i for
i in I. W is the intersection of a linear space of dimension 2n(n+1) - nk with the complement of the zero set of a polynomial.
W is not empty (take x_i, i in I, linearly independent, and the other vertices generic). Let Y ⊂ W be the set where nu_i(x) is parallel to
nu_{sigma(i)}(x') for i in I and no other pair (nu_i(x), nu_j(x')) is parallel. Y is semialgebraic, and dim Y < dim W: fix i in I and
a point of W; there is j not in sigma(I), as k <= n; x'_j can be moved freely in W; the facet of x' opposite to x'_{sigma(i)} contains x'_j and
n-1 >= 1 other vertices, and moving x'_j off its hyperplane gives a different hyperplane which still meets the old one, so its normal
direction changes. Hence the condition nu_i(x) || nu_{sigma(i)}(x') is not identically satisfied near any point of W; it is
polynomial (after multiplication by determinants), so it defines a set of smaller dimension.
Write Y as a finite union of smooth manifolds Y_a of dimension <= dim W - 1 = n(2n+2-k) - 1. On U × Y_a consider
Psi(p,x,x') = ( x_i - grad h_p(nu_i(x)), i = 0..n ;  x'_j - grad h_p(nu_j(x')), j not in sigma(I) ) in R^{n(2n+2-k)}.
The 2n+2-k vectors nu_i(x), nu_j(x') occurring here are pairwise non-parallel on Y, so d_pPsi is onto by interpolation. Then
Psi^{-1}(0) is a manifold of dimension dim P + dim Y_a - n(2n+2-k) < dim P, and its projection to U is a null set.
So for almost every p in U no such pair of critical simplices exists. ∎

## 2. The perturbation

Let n >= 3 and fix h, M from Proposition 3. Choose representatives x^1,...,x^r of the critical simplices modulo sign and
numbering. All the vectors nu_i(x^a) (a = 1..r, i = 0..n) are pairwise non-parallel, by (0.1) and (b).

*Choice of beta.* For x = x^a choose beta = (beta_0,...,beta_n) by <nu_i,beta_j> = a_ij, where a is the symmetric matrix with
a_01 = a_23 = 1, a_12 = a_30 = -1 (and the symmetric entries) and all other entries 0. This is possible since the column sums of
a are 0 (0.1); n >= 3 is used for the four indices. The diagonal of a is zero, so beta_i ⟂ nu_i, and

(2.1)  -<N beta, beta> = sum_{i,j} <nu_i,beta_j><nu_j,beta_i> = sum a_ij a_ji = 8 > 0.

Put gamma = beta - H N beta. As H_i has range in nu_i^⊥, gamma_i ⟂ nu_i.

*Choice of g.* Let g be odd, 1-homogeneous, C^∞ on R^n \ {0} and equal to <gamma_i^a, .> near ±nu_i(x^a) for all a, i: take
g(v) = sum_{a,i} psi_{a,i}(v) <gamma_i^a, v> with psi_{a,i} even, 0-homogeneous, smooth bump functions, equal to 1 near the line of
nu_i(x^a), with disjoint supports outside 0. Then at v = ±nu_i(x^a): g(v) = 0 and grad g(v) = gamma_i^a.

For small eps > 0, h_eps = h + eps g is convex, hence the support function of a convex body K_eps, and h_eps still has positive
definite Hessian on v^⊥. As h is even and g odd, h_eps(-v) = h_eps(v) - 2 eps g(v).

**Theorem 4.** d_BM(K_eps, T) > n for all sufficiently small eps > 0.

## 3. Proof of Theorem 4

Suppose not. Then there are eps -> 0 (a sequence, index suppressed) with d_BM(K_eps,T) <= n < n + eps³, and by Lemma 1 simplices y = y(eps)
with vertices in K_eps and F_{K_eps}(y) <= n + eps³. By (0.4) their volumes are bounded below, so after passing to a subsequence y -> x in X with
vertices in M and F_M(x) <= n. By Lemma 2, x is critical. After renumbering, x = x^a or x = -x^a. In both cases, with
nu_i = nu_i(x), H_i = D²h(nu_i), N taken at x, beta = beta^a, gamma = gamma^a, we have

* g(nu_i) = 0, grad g(nu_i) = gamma_i, gamma = beta - HNbeta, beta_i ⟂ nu_i and (2.1),

because passing from x^a to -x^a changes the signs of all nu_i and leaves N, H and grad g (even) unchanged.

Write delta = y - x -> 0, nu'_i = nu_i(y), and
 slack_i = h_eps(nu'_i) - <nu'_i,y_i> >= 0  (as y_i in K_eps),  m_i = y_i - grad h_eps(nu'_i).
By (0.2) for y,

(3.1)  eps³ >= F_{K_eps}(y) - n = sum_i [h_eps(nu'_i) - 2 eps g(nu'_i)] - sum_i <nu'_i,y_i> = sum_i slack_i - 2 eps sum_i g(nu'_i).

*Step 1: delta = O(eps).* There is r such that, for all small eps, r|v| - h_eps(v) is convex; so K_eps is a summand of a ball of
radius r and lies in the ball of radius r that touches it from outside at grad h_eps(nu'_i). For a point y_i of that ball,
|m_i|² <= 2r slack_i/|nu'_i|. Hence slack_i >= c|m_i|² with c > 0 independent of eps.
The map Theta(y) = (y_i - grad h(nu_i(y)))_i vanishes at x and has the invertible derivative 1 - HN there, so |delta| <= C|Theta(y)|
<= C(|m| + C' eps). Finally |g(nu'_i)| <= C''|delta| because g(nu_i) = 0. Inserting this in (3.1),
c|m|² <= C'''eps(|m| + eps) + eps³, so |m| = O(eps) and delta = O(eps).

*Step 2: the limit.* Pass to a subsequence with delta/eps -> t. Then (nu'_i - nu_i)/eps -> (Nt)_i, and

 g(nu'_i)/eps -> <gamma_i,(Nt)_i>,   m/eps -> mhat := t - HNt - gamma.

For fixed w = (w_i) we have <nu'_i + eps w_i, y_i> <= h_eps(nu'_i + eps w_i), so
slack_i >= h_eps(nu'_i) - h_eps(nu'_i + eps w_i) + eps<w_i,y_i> = eps<w_i,m_i> - (eps²/2)<w_i,H_i w_i> + o(eps²).
Divide (3.1) by eps² and let eps -> 0:

(3.2)  0 >= <w, mhat> - ½<w,Hw> - 2<gamma,Nt>   for every w.

*Step 3: the choice w = 2N beta.* Use gamma = beta - HNbeta and the symmetry of N and H:

 <w, t - HNt> = 2<beta,Nt> - 2<HNbeta,Nt> = 2<gamma,Nt>,

so the terms with t cancel in (3.2), and what remains is

 0 >= -<w,gamma> - ½<w,Hw> = -2<Nbeta,beta> + 2<Nbeta,HNbeta> - 2<Nbeta,HNbeta> = -2<Nbeta,beta> = 16

by (2.1). This is a contradiction. ∎

Theorem 4 with L = T answers Problem 8(i) affirmatively for all n >= 3. (For n = 2 the pentagon is known. The argument also works there with another matrix a: zero diagonal and
a_ij = q_i + q_j/2 for i ≠ j, q = (1,-1,0); its column sums are 0 and sum a_ij a_ji = 3/2 > 0.)

## 4. Why first order is not enough, and the ball in R^3

For symmetric M and any critical x, the first-order change of F under h -> h + eps g is -(2 eps) sum g_odd(nu_i) at x and the opposite at -x.
So an odd perturbation can only help if sum_i g(nu_i) = 0 at every critical simplex, and then the sign is decided at second order.
For M the unit ball the critical simplices are the inscribed regular simplices. For a harmonic polynomial g of odd degree k the
condition is P_k(1) + n P_k(-1/n) = 0 (P_k the Legendre polynomial of dimension n). For k = 5 this reads
(n-2)(n-3)(n+1) = 0, so degree 5 works exactly for n = 2 (cos 5 theta, compare the pentagon) and n = 3. This gives a concrete family
|v| + eps p_5(v)/|v|^4 in R^3, used below as a numerical test. This section is a remark; the proof does not use it.

## 5. Numerical tests (not part of the proof)

* `check_perturbation.py`: minimises F over inscribed simplices for |v| + eps p_5/|v|^4. The second-order formula predicts
  (min F - n)/eps² -> 16 for n = 2 and 0.11221 for n = 3 with the harmonic drawn there. Computed: 13.77, 14.88, 15.45 (n = 2) and
  0.1071, 0.1096, 0.1109 (n = 3) for eps = 0.02, 0.01, 0.005. The minimisation is a multistart local search.
* `check_generic.py`: random symmetric smooth bodies for n = 3, 4, 5; critical simplices found by Newton's method (maxima and saddles of the volume);
  beta scaled by 0.3, so the bound of Step 3 is 16·0.09 = 1.44. Local minimisation of F near x and near -x gives (F-n)/eps² = 1.44 to about three
  digits for eps = 1e-4 and 2e-5, at every critical simplex tested. For eps = 1e-3 and n = 5 four of the runs leave the neighbourhood of the critical
  simplex (distance about 2000 eps), where the locally defined g has no meaning. An earlier run with bodies much closer to the ball and
  eps = 0.02, 0.01 gave negative values throughout, consistent with the same effect (condition number of 1 - HN about 50 to 600); with
  those parameters the test says nothing about the local statement.

The square antiprism of the brief (numerical distance 3.0293) was not needed and its distance remains unproved here.

## 6. Prior art and what was not checked

`cloud/prior.py` (GitHub, local list of recent papers) and two web searches found no solution. Zenodo, the Palomar registry and Semantic Scholar
are blocked on this machine. The paper's definition, Problem 8 and the text around it were read in the source.
No one else has checked this proof yet.

## References

* arXiv:2611.21947, Definition 1, Problem 8.
* Sard's theorem and parametric transversality; Schneider, *Convex Bodies: The Brunn-Minkowski Theory*, Section 3.2 (summands of balls). Standard facts, cited from memory.

## Lean draft

`draft.lean` compiles with one `sorry`, the theorem `core` (Sections 1 to 3: there are a body K and mu > n with F_K >= mu for all inscribed simplices).
Proved there: the statement of the problem, its reduction to `core` (Lemma 1, existence of a finite ratio, existence of the simplex), identity (0.2), and the
algebra of Step 3 (`second_order`).
