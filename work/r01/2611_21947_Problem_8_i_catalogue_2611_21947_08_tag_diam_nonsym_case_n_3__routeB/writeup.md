# Bodies in R^n at Banach-Mazur distance more than n from the simplex

**Source.** "Banach-Mazur distance and related methods of comparing convex bodies", arXiv:2611.21947, Problem 8(i):
"For n >= 3, do there exist K_n, L_n in C^n with (i) d_BM(K_n,L_n) > n?" C^n: convex bodies in R^n (compact, convex,
non-empty interior). Definition 1: d_BM(C,D) = inf{lambda : D ⊂ a(C) ⊂ h_lambda(D)}, a affine, h_lambda a homothety with
positive ratio lambda.

**Verdict.** Claimed proof of a positive answer for all n >= 3.

> **Theorem.** For every n >= 3 there is a convex body C in R^n, arbitrarily close to the Euclidean ball, with
> d_BM(C,T) > n, where T is the n-simplex.

This is an existence proof; no explicit excess is given. Part (ii) is not touched. The square antiprism claim of the brief
is not needed and was not proved.

**Status and independence.** The proof is on paper; Lean is a draft (linear algebra proved, analytic core `sorry`). No outside person has
checked it. The folder ...routeC contains a proof with the same construction and the same second-order choice, written by another agent.
The proof below was worked out before I read that one; afterwards I compared them. They agree, and use different
arguments for the separation step (Lemma 4 here, a dimension count there). I went through that dimension count as well and found no gap.

## 1. The distance to a simplex

For a nondegenerate simplex S = conv(v_0,...,v_n) let lambda_i(x) = <u_i,x> + c_i be its barycentric coordinates. From
x = sum lambda_i(x) v_i and sum lambda_i = 1:

(1) sum u_i = 0, sum_i <u_i,x> v_i = x for all x (equivalently sum_i <v_i,x> u_i = x);  sum c_i = 1.
(2) sum <u_i,v_i> = n (trace of (1)).

Let Z be the closed set of all (u,v) satisfying (1). Conversely (1) characterises these pairs: if (u,v) is in Z, the u_i span R^n,
so sum u_i = 0 is their only linear relation up to a factor; any n of them are independent, and for n >= 2 they are non-zero and
pairwise non-parallel. As sum_j (<u_i,v_j> - delta_ij) u_j = 0, we get <u_i,v_j> = delta_ij - b_i, which says that the v_j are the vertices of a
simplex with barycentric gradients u_i.

h_C denotes the support function.

**Lemma 1.** d_BM(C,T) = min sum_i h_C(-u_i) over all (u,v) in Z with all v_i in C.

*Proof.* A positive homothetic copy of S containing S has the form {x : lambda_i(x) >= -m_i}, with ratio 1 + sum m_i. It contains C iff
m_i >= max_C(-lambda_i) = h_C(-u_i) - c_i. The least ratio is 1 + sum (h_C(-u_i) - c_i) = sum h_C(-u_i). The minimum is attained: put 0 in
int C; then h_C(-u) >= r|u|, so in a minimising sequence u and v are bounded, and Z is closed. ∎

## 2. The operator K

Fix (u,v) in Z. For w = (w_0,...,w_n) in (R^n)^{n+1} put (Kw)_i = - sum_j <u_i,w_j> u_j. Write <x,w> = sum <x_i,w_i>.

**Lemma 2.** (a) <x,Kw> = - sum_{i,j} <u_i,w_j><u_j,x_i> = <Kx,w>. Also sum_i (Kw)_i = 0.
(b) If (u+eta, v+w) is in Z, then eta_i = (Kw)_i - sum_j <eta_i,w_j> u_j.
(c) If sum eta_i = 0, then: sum_i ( <v_i,x> eta_i + <w_i,x> u_i ) = 0 for all x iff eta = Kw.
(d) If n >= 3 there is delta in (R^n)^{n+1} with <u_i,delta_i> = 0 for all i and <K delta, delta> = -8.

*Proof.* (a) is clear. (b) Expand eta_i = sum_j <v_j,eta_i> u_j. Here
<v_j,eta_i> = <u_i+eta_i, v_j+w_j> - <u_i+eta_i, w_j> - <u_i,v_j> = (delta_ij - b'_i) - (delta_ij - b_i) - <u_i,w_j> - <eta_i,w_j>;
the terms not depending on j vanish after summation since sum u_j = 0.
(c) As sum eta_i = 0 there is a unique matrix X with eta_i = X u_i. Then sum_i <v_i,x> eta_i = X x. So the condition is
X x = - sum_j <w_j,x> u_j for all x, i.e. eta_i = X u_i = (Kw)_i.
(d) Let a be the symmetric (n+1)x(n+1) matrix with a_01 = a_23 = 1, a_12 = a_30 = -1 (and symmetric entries), all others 0.
Its column sums vanish, so delta_j := sum_k a_kj v_k satisfies <u_i,delta_j> = a_ij (use <u_i,v_k> = delta_ik - b_i).
Then a_ii = 0 and <K delta,delta> = - sum a_ij a_ji = -8. ∎

## 3. Symmetric bodies and critical simplices

Let 𝓗 be the set of even positively 1-homogeneous functions h on R^n, C^∞ off 0, with Hess h(x) positive definite on x^⊥ for x ≠ 0.
Such h is the support function of a body M = -M, and grad h(x) is the only point of M where <x,.> is maximal.

Let (u,v) in Z, v_i in M. By (2), sum h(-u_i) = sum h(u_i) >= sum <u_i,v_i> = n, with equality iff v_i = grad h(u_i) for all i. Call u
**critical** for h if sum u_i = 0 and (u, grad h(u)) is in Z, where grad h(u) = (grad h(u_i))_i. If u is critical so are -u and all
renumberings of u; these form the **class** of u.

Let H_i = Hess h(u_i), H = diag(H_i); H_i is symmetric and H_i u_i = 0. A critical u is **nondegenerate** if 1 - KH is injective
on (R^n)^{n+1}. (A solution of eta = KH eta has sum eta_i = 0.) By Lemma 2(c) this says that the derivative at u of
G_h : 𝓤 -> R^{n×n}, G_h(u) = sum u_i ⊗ grad h(u_i), is invertible, where 𝓤 is the n²-dimensional open set of spanning u with
sum u_i = 0. The critical u are the solutions of G_h(u) = I.

**Lemma 3.** Arbitrarily close to |x| there is h in 𝓗 all of whose critical u are nondegenerate. Then their number is finite.

*Proof.* If h is in 𝓗 with |x|/2 <= h <= 2|x| and u is critical, then sum h(u_i) = n gives |u_i| <= 2n, and |grad h(u_i)| <= 2. So u lies in the
projection Q of the compact set {(u,v) in Z : |u_i| <= 2n, |v_i| <= 2}; Q is a compact subset of 𝓤. For u in 𝓤 the lines R u_i are distinct, so for even
smooth 1-homogeneous q the gradients grad q(u_i) =: p_i can be prescribed arbitrarily (use <p_i,x> near u_i times a cut-off depending on
the line, extended evenly), and q -> sum u_i ⊗ grad q(u_i) is onto R^{n×n}, since the u_i span. By compactness finitely many q_1..q_N do this
for all u in a neighbourhood V of Q. For small theta in R^N, h_theta = |x| + sum theta_k q_k is in 𝓗 and satisfies the bounds. The map (u,theta) -> G_{h_theta}(u)
on V has surjective theta-derivative, so by the parametric transversality theorem (Sard), for almost every theta the matrix I is a regular value of
G_{h_theta} on V. All critical u lie in Q ⊂ V. They are isolated, and the critical set is closed in Q, hence finite. ∎

**Lemma 4.** h in Lemma 3 can be chosen such that, in addition, critical u, u' from different classes have no common line: u_i is never parallel to u'_j.

*Proof.* First, two critical u,u' with the same set of lines are in the same class: after renumbering u'_i = c_i u_i, and sum c_i u_i = 0 gives c_i = c; as grad h is odd and
0-homogeneous, G_h(cu) = |c| G_h(u), so c = ±1. Hence for different classes the set I of indices i with u_i parallel to some u'_j is a proper subset of {0..n}
(the n+1 lines of u are distinct, and so are those of u').

Take h as in Lemma 3, with critical u^1,...,u^m. For even smooth 1-homogeneous q and small |tau|, h + tau q has exactly m critical points u^a(tau): the implicit function theorem gives one near each
u^a, smooth in tau, nondegenerate, and there are no others because a limit of critical points for tau -> 0 is critical for h. Since -u and the renumberings of a
critical point are critical, classes correspond to classes. Pairs (u^a_i,u^b_j) that are not parallel stay so for small tau. So the number P of parallel pairs from different classes does
not increase. Choose h, within any given neighbourhood of |x|, with P minimal. Suppose P > 0, for classes of a and b, and let I be as above for (a,b); I is non-empty and proper, N its complement.
By minimality, for every q all parallel pairs persist for small tau. Differentiating G_{h+tau q}(u(tau)) = I with Lemma 2(c), with p_i = grad q(u_i):

(3) u̇ = K(H u̇ + p).

Let p = (p_i) be any vector with p_i = 0 for i in I. There is q with grad q(u^a_i) = p_i for all i and grad q = 0 at all u^b_j (the lines of u^a_i, i in N, are not lines of u^b). By (3) and
nondegeneracy, u̇^b = 0. Since u^a_i(tau) stays parallel to u^b_j(tau) for i in I, eta := u̇^a satisfies eta_i = s_i u_i for i in I (u = u^a). Put w = H eta + p. For i in I we have w_i = s_i H_i u_i + 0 = 0,
so by (3), for i in I,  s_i u_i + sum_{j in N} <u_i,w_j> u_j = 0.
If |I| >= 2, at least one vector u_l is missing in this relation, so all coefficients vanish: <u_i,w_j> = 0 for j in N. If |I| = 1, all coefficients are equal, so <u_i,w_j> is the same for all j in N.
But p -> w is a linear map from {p : p_I = 0} to {w : w_I = 0}, and it is injective (w = 0 gives eta = Kw = 0, then p = w - H eta = 0), so it is onto: the w_j, j in N, are arbitrary.
Since N is non-empty, and |N| = n >= 2 when |I| = 1, this is a contradiction. So P = 0. ∎

## 4. The body

Let n >= 3, h as in Lemma 4, u^1,...,u^r representatives of the classes. For each a take delta = delta^a from Lemma 2(d) for the pair (u^a, grad h(u^a)) and put

 y = K delta,  g = delta - H y.

Then <g_i,u_i> = <delta_i,u_i> - <y_i,H_i u_i> = 0. All lines R u^a_i (all a,i) are distinct, so there is an odd, 1-homogeneous f, C^∞ off 0, with f(x) = <g^a_i,x> near ±u^a_i for all a,i.
Thus f = 0 and grad f = g^a_i at ±u^a_i. For small eps > 0, h_eps = h + eps f is convex and is the support function of a body C_eps.

**Theorem.** d_BM(C_eps,T) > n for all sufficiently small eps > 0.

## 5. Proof

Suppose there are eps -> 0 with d_BM(C_eps,T) <= n. By Lemma 1 there are (u',v') in Z with v'_i in C_eps and sum h_eps(-u'_i) <= n. Since h_eps(-x) = h_eps(x) - 2 eps f(x), (2) gives

(4) sum_i [h_eps(u'_i) - <u'_i,v'_i>] <= 2 eps sum_i f(u'_i),  and every bracket is >= 0.

u',v' are bounded; for a subsequence (u',v') -> (u,v) in Z, v_i in M, sum h(-u_i) <= n. By Section 3, v = grad h(u) and u is critical. After renumbering, u = ±u^a. In both cases f(u_i) = 0,
grad f(u_i) = g_i, and y = K delta, g = delta - Hy, <K delta,delta> = -8 hold for the operators K, H at u, because K and H are the same for u and -u and grad f is even. Also Hess h, u_i are fixed from now on. Let

 eta = u' - u,  w = v' - v,  both -> 0.

**Step A: eta = O(eps), w = O(eps).** As f(u_i) = 0, the right side of (4) is O(eps|eta|), so each bracket B_i is O(eps|eta|). Let r_i = v'_i - grad h_eps(u'_i). For small fixed s > 0, <u'_i + s r_i, v'_i> <= h_eps(u'_i + s r_i)
and Taylor's formula (r_i is bounded, u'_i stays away from 0) give s|r_i|² <= B_i + C s²|r_i|². With s small, |r_i|² <= C B_i. So |r| <= C (eps|eta|)^{1/2}. Then
w_i = grad h_eps(u'_i) - grad h(u_i) + r_i = H_i eta_i + O(|eta|² + eps + (eps|eta|)^{1/2}). By Lemma 2(b), eta = Kw + O(|eta||w|). Together
(1 - KH) eta = O(|eta|² + eps + (eps|eta|)^{1/2}) (note |w| = O(|eta| + eps + (eps|eta|)^{1/2})). 1 - KH is injective, so |eta| <= C(|eta|² + eps + (eps|eta|)^{1/2}); as eta -> 0 this gives |eta| = O(eps), and then |w| = O(eps).

**Step B: a test direction.** As v'_i is in C_eps, <u'_i + 2 eps y_i, v'_i> <= h_eps(u'_i + 2 eps y_i). Hence, with (4) and Taylor's formula at u'_i,

 2 eps sum f(u'_i) >= sum [h_eps(u'_i) - h_eps(u'_i + 2 eps y_i) + 2 eps <y_i,v'_i>]
   = 2 eps sum <y_i, v'_i - grad h_eps(u'_i)> - 2 eps² sum <y_i,H_i y_i> + o(eps²).

Divide by 2 eps. By Step A, sum f(u'_i) = <g,eta> + O(eps²) and v' - grad h_eps(u') = w - H eta - eps g + O(eps²). So

 <g,eta> >= <y,w> - <y,H eta> - eps <y,g> - eps <y,Hy> + o(eps).

Insert g = delta - Hy. On the left <delta,eta> - <Hy,eta>; on the right -eps<y,delta> + eps<y,Hy> - eps<y,Hy>. The terms <y,H eta> and <y,Hy> cancel:

 <delta,eta> - <y,w> >= - eps <y,delta> + o(eps).

By Lemma 2, <y,w> = <K delta,w> = <delta,Kw> = <delta,eta> + O(|eta||w|) = <delta,eta> + O(eps²). So 0 >= - eps <K delta,delta> + o(eps) = 8 eps + o(eps), a contradiction. ∎

With K_n = C_eps, L_n = T this answers Problem 8(i) positively for every n >= 3.

*Remarks.* (i) The computation predicts d_BM(C_eps,T) - n ≈ -2 eps² max_a <K delta^a,delta^a> (minimum over the classes of 2 eps² sum a_ij a_ji). (ii) For symmetric bodies the distance is exactly n. The first-order change of sum h(-u_i) at u and at -u has
opposite signs, so the effect can only be of second order. (iii) For n = 2 the pentagon is known; Lemma 2(d) needs another matrix there.

## 6. Numerical check (not part of the proof)

`check3.py SEED EPS,...` (n = 3; needs numpy, scipy, jax): h(x) = (sum_k <l_k,x>^4)^{1/4} + 0.3|x| with 6 random l_k; Newton's method from 4000 starts for the critical simplices; an odd f with the prescribed data at all of them (delta scaled,
chosen to make f small); local minimisation of sum h_eps(-u_i) over simplices in C_eps from ± each critical simplex and from random starts.

| seed | classes | eps | smallest predicted d-3 | local minima / prediction | 600 random starts, min(d-3) / prediction |
|---|---|---|---|---|---|
| 0 | 8 | 1e-3 | 3.0615e-11 | 0.999 to 1.001 | 0.99996 |
| 0 | 8 | 1e-2 | 3.0615e-9 | 0.992 to 1.007 | 0.9999 |
| 1 | 10 | 1e-2 | 4.124e-8 | 0.608 to 1.122 | 0.998 |
| 2 | 8 | 1e-2 | 6.362e-7 | 0.845 to 1.145 | 0.998 |

The seed 0 rows are from an earlier run of the script with 400 instead of 900 basis functions of smaller degree for f (constants changed since). With that earlier version seed 1 gave negative values, linear in eps: f missed its prescribed data by about 1e-6
(printed as "interp err"), which matters because a non-zero f(u_i) has a first-order effect of opposite sign at u and -u. After the interpolation was repaired (error 3e-11) the values are as in the table. For large eps (0.5 and 1 at seed 0) the minimum drops below 3; the theorem is only about small eps.
These are local searches in floating point and prove nothing. For eps = 2e-3 the random starts did not finish in the time limit (seeds 1 and 2); the local minima there were 0.957 to 1.034 and 0.970 to 1.030 times the prediction.

## 7. What remains uncertain

* No independent human check. The points to read most carefully are Lemma 4 and Step A.
* Prior art: `cloud/prior.py` found no solution on GitHub or in the local list of recent papers; four web searches found none (extracts only). Zenodo, the Palomar registry and Semantic Scholar are blocked on this machine and were not searched.
* `cloud/prior.py` returned one pull request naming the paper (Open Math Agents 329898). I fetched its branch: it only adds a proposal on a linear stability problem, unrelated to Problem 8. A second GitHub search was refused (rate limit).
* `draft.lean`: proved are (2), Lemma 2(a),(b), the realisation of a matrix by delta, and the formula for <K delta,delta>. Lemma 1 (proved in the routeC draft in one direction), Lemmas 3, 4 and Section 5 are not formalised.

## References

* arXiv:2611.21947, Definition 1, Problem 8, Section 4.
* Parametric transversality theorem and Sard's theorem (standard; e.g. Guillemin-Pollack, *Differential Topology*, Chapter 2), cited from memory.
