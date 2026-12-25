# arXiv:2610.17988 (O. Clarke, "The equivariant Ehrhart theory of polytopes with order-two symmetries: Part II"), Question 8.8

## Statement (as printed)

Setting: G = <sigma> has order two and acts on R^{n+1} through rho: G -> GL_{n+1}(Z), preserving height. P is an
n-dimensional G-invariant lattice polytope at height one. p and q are the dimensions of the (+1)- and (-1)-eigenspaces
(p + q = n + 1, so rho ⊗ C = p chi0 + q chi1). chi(k) in R(G) is the permutation character on the lattice points of kP,
and phi_P[t] is defined by sum_k chi(k) t^k = phi_P[t] / det(I - t rho). phi_P is *effective* if every coefficient is a
genuine representation. For a class a chi0 + b chi1 this means a, b >= 0.

**Question 8.8.** For which sets E of odd positive integers is there a sigma-invariant lattice polytope P such that
phi_{mP} is effective exactly for the even positive integers m together with the m in E? *"The dichotomy above
suggests that E is either empty or the set of all odd positive integers."*

(Even m are always effective: [Stapledon 2011, Cor. 7.14], whose proof the paper repairs via [Stapledon 2025, Thms 1.4, 1.5].)

## Verdict: partial

The suggested dichotomy is **false**. E = {3, 5, 7, 9, ...} (all odd m >= 3) occurs. It is realised by both of the
paper's counterexamples to the Effectiveness Conjecture, Example 5.6 (p = 4, q = 3) and Example 5.7 (p = 5, q = 2).
For each of them phi_P is not effective, but phi_{mP} is effective for every m >= 2. Moreover (Theorem B below) every set E that occurs is empty or the
complement in the odd numbers of a finite divisor-closed set F. E is empty exactly when phi_P is not a polynomial.
The full classification (which F occur besides {} and {1}) remains open.

## Proof

**Lemma 1 (section formula).** Let m be odd and let S_m be the R(G)-linear operator on R(G)[[t]] that keeps the
monomials t^{mk} and sets all others to zero. Then

  phi_{mP}[t^m] = S_m( phi_P(t) · J_m(t)^p · K_m(t)^q ),
  where J_m = 1 + t + ... + t^{m-1} and K_m = sum_{j<m} t^j chi1^j.

*Proof.* The lattice points of k(mP) are those of (km)P, so sum_k chi_{mP}(k) t^{mk} = S_m(EES_P(t)). In R(G),
det(I - t rho) = (1 - t)^p (1 - t chi1)^q, because det(I - t(-)) is multiplicative on direct sums and equals
1 - t chi for a character chi of degree one. For odd m we have chi1^m = chi1, so
det(I - t^m rho) = (1 - t^m)^p (1 - t^m chi1)^q, which is a series in t^m. S_m is linear over R(G)[[t^m]], so

  phi_{mP}[t^m] = det(I - t^m rho) · S_m(EES_P) = S_m(det(I - t^m rho) · phi_P / det(I - t rho)).

Finally (1 - t^m)/(1 - t) = J_m and (1 - t^m chi1)/(1 - t chi1) = sum_{j<m} (t chi1)^j = K_m. ∎

(This is the formula used in the brief. It holds for every P and is a polynomial identity once phi_P is a polynomial.)

**Lemma 2.** For m >= 2, (t - t^2 + t^3) J_m = t + (t^3 + t^4 + ... + t^m) + t^{m+2}, which has nonnegative coefficients.
*Proof:* induction on m. This is also checked in Lean (`Swarm.key`, `Swarm.key_nn` in draft.lean). ∎

**Theorem.** Let P be a sigma-invariant lattice polytope with p >= 1 and phi_P = c0(t) chi0 + (t - t^2 + t^3) chi1,
where c0 has nonnegative coefficients. Then phi_{mP} is effective for every odd m >= 3.

*Proof.* Write K_m = E_m + O_m chi1, where E_m (resp. O_m) is the sum of the even (resp. odd) powers t^j with j < m.
Both have nonnegative coefficients. Elements a + b chi1 of R(G)[t] in which a and b both have nonnegative coefficients
are closed under products, because (a + b chi1)(c + d chi1) = (ac + bd) + (ad + bc) chi1. So K_m^q = X + Y chi1 with
X, Y >= 0. Also

  phi_P · J_m^p = (c0 J_m · J_m^{p-1}) + ((t - t^2 + t^3) J_m · J_m^{p-1}) chi1,

and both components are >= 0 by Lemma 2. Hence phi_P J_m^p K_m^q = A + B chi1 with A, B >= 0 coefficientwise. Applying
S_m keeps a subset of these coefficients, so by Lemma 1 every coefficient of phi_{mP} is a chi0 + b chi1 with
a, b >= 0, i.e. effective. ∎ (This argument is formalized in draft.lean, theorem `Swarm.core`.)

**Application.** The paper states:
- Example 5.6: phi_P = (1 + t^2 + t^4) chi0 + (t - t^2 + t^3) chi1, with p = 4, q = 3.
- Example 5.7: phi_P = (1 + t^2 + t^3) chi0 + (t - t^2 + t^3) chi1, with p = 5, q = 2.

In both, phi_P is not effective (the t^2 coefficient is chi0 - chi1), so 1 ∉ E. By the Theorem, every odd m >= 3 lies
in E. Even m are effective by the cited result of Stapledon. So **E = {odd m >= 3}**, which is neither empty nor the
set of all odd positive integers.

## Second contribution: structure of every possible E (added by a second agent)

**Theorem B.** Let P be a sigma-invariant lattice polytope as in the question, and let E(P) be the set of odd m with
phi_{mP} effective.
1. If phi_P is not a polynomial, then E(P) is empty.
2. If phi_P is a polynomial, then E(P) contains every sufficiently large odd m.
3. E(P) is closed under multiplication by odd integers: if m is in E(P) and k is odd, then km is in E(P).

So every set E that occurs is either empty or of the form {odd m} \ F, where F is a **finite** set of odd numbers
that is closed under taking divisors. The empty set occurs (Example 2.3). F = {} occurs (no obstructing face,
Prop. 6.5). F = {1} occurs (Examples 5.6, 5.7, and Ziegler's Example 9.2, see below). This reduces Question 8.8 to
one problem: which finite divisor-closed sets F occur? No example with F containing 3 is known.

*Proof of 1.* By Prop. 6.5(a) of the paper, phi_{mP} is not polynomial for any odd m, so it is not effective.

*Proof of 3.* If m is in E(P), then mP is a sigma-invariant lattice polytope with phi_{mP} effective. By Conjecture 8.7,
which was proved by another agent of this swarm with a Lean proof accepted by the checker
(id own_arXiv_2610_17988_Conjecture_8_7_8e34795c), phi_{k(mP)} is effective for every k >= 1.

*Proof of 2.* If q = 0, then rho(s) is an integral involution with all eigenvalues 1, so rho(s) = I. Every
chi_{kP} is then a multiple of chi0, phi_P = h*_P chi0 is effective, and E(P) is the set of all odd m. Assume q >= 1,
so n = p + q - 1 >= p. Fix an odd m and write phi_{mP} = sum_i (a_i chi0 + b_i chi1) t^i with a_i, b_i in Z. Put
h_i = a_i + b_i (the h*-vector of mP) and g_i = a_i - b_i (the coefficients of phi_{mP}(sigma)). Then phi_{mP} is
effective iff h_i >= |g_i| for all i. phi_{mP} is a polynomial, by Prop. 6.5(a) or directly from Lemma 1.

(i) *Degrees.* deg h* <= n. By Lemma 8.1 of the paper, applied to mP, phi_{mP}(sigma) = H_m(t) (1+t)^{q-p}, with
H_m(t) = (1-t^2)^p sum_k N(mk) t^k. Here N(k) is the number of sigma-fixed lattice points of kP, which is the
Ehrhart quasi-polynomial of the rational (p-1)-polytope P^sigma, of denominator 2, in the fixed lattice. So
deg H_m <= 2p-1 (Ehr = h/(1-t^D)^{d+1} with deg h < D(d+1), here D = 2 and d = p-1). Since g is a polynomial,
deg g <= 2p-1+q-p = n in both cases p >= q and p < q. So only 0 <= i <= n matters. For i = 0, h_0 = 1 = g_0 = N(0).

(ii) *Upper bound for g.* N(k) <= C (k+1)^{p-1} for all k >= 0, because it is a quasi-polynomial of degree p-1. Also
H_{m,j} = sum_l (-1)^l binom(p,l) N(m(j-2l)) and j <= 2p-1. Hence |H_{m,j}| <= 2^p C (2pm)^{p-1}. The coefficients
of (1+t)^{-r} up to degree n are bounded by binom(n+r,r), and those of (1+t)^{q-p} for q > p by 2^{q-p}. So
|g_i| <= C' m^{p-1} for all i, where C' does not depend on m.

(iii) *Lower bound for h.* As in Lemma 1, but with the trivial character, h*_{mP}(t^m) = S_m(h*_P(t) J_m(t)^{n+1})
(Beck-Stapledon). h*_P has nonnegative coefficients and h*_0 = 1 (Stanley), so h_i >= c_{mi}, where
c_s = [t^s] J_m^{n+1}. The polynomial J_m^{n+1} is symmetric about (n+1)(m-1)/2 and unimodal, as a product of
symmetric unimodal (indeed log-concave without internal zeros) polynomials. Moreover c_s = binom(s+n, n) for
s <= m-1. Let m >= n+1 and s0 = m-n-1 >= 0. Then s0 has mirror image (n+1)(m-1)-s0 = nm. For 1 <= i <= n we have
s0 <= mi <= nm, so h_i >= c_{mi} >= c_{s0} = binom(m-1, n).

Since n >= p, binom(m-1,n) ~ m^n/n! exceeds C' m^{p-1} for all large m, so h_i >= |g_i| for 1 <= i <= n and all
large odd m. ∎

## Computer search for an exotic E (refutation side; nothing found)

E depends only on (phi_P, p, q), through Lemma 1. Two families of realisable data were scanned.
- `search1.py` covers Ziegler's family R(Q) (paper, Example 9.2): phi = (1+t+t^2) f chi0 + t f chi1 with
  f = h*_Q/(1+t), p = dim Q + 3 and q = 1. Q runs over all one-row Hermite normal form simplices
  conv{0, e_1, ..., e_{r-1}, (a, N)} with r <= 12 and N <= 4, and r <= 6 with N <= 8. Every case with
  h*_Q(-1) = 0 and f not nonnegative gives E ∩ [1,21] = {3, ..., 21} (r <= 12, N <= 4) or {3, ..., 15}.
  Ziegler's 13-dimensional example gives {3, 5, 7, 9} in [1, 9].
- `search2.py` covers free joins of up to 4 copies of Ex. 5.6, Ex. 5.7 and Ziegler's 8-dimensional example. The
  equivariant H*-series is multiplicative under free joins, and p and q add ([24, Lemma 2.22]). Every case gives
  {3, ..., 15} in [1, 15].

In all of these cases 3 is in E. Whether some P has phi_P polynomial and phi_{3P} not effective is open.

## Independent verification of the input data (not taken on trust from the paper)

- `facets.py` computes exact facet inequalities of both polytopes from the vertices printed in the paper.
- `count.cpp` counts, by brute force, all lattice points of kP and the sigma-fixed ones for k = 0..21
  (`counts5.6.txt`, `counts5.7.txt`).
- `verify.py` recomputes phi_P from these counts:
  - h* = (1-t)^7 Ehr_P. Its coefficients in degrees 7..21 are checked to vanish.
  - H = (1-t^2)^p sum N(k) t^k. It has degree <= 2p-1 by Stanley's theorem for 2P^sigma, and its coefficients in
    degrees 2p..21 are checked to vanish.
  - It checks that phi(sigma) = H/(1+t)^{p-q} is an exact polynomial division.

  The output reproduces the paper's phi_P exactly for both examples (`verify_output.txt`).
- `phi.py` computes phi_{3P} **directly from the counts of 3kP** (k <= 7), without using the section formula:
  - Ex. 5.6: (a,b) = (1,0),(53,53),(377,351),(623,623),(377,351),(53,53),(1,0)
  - Ex. 5.7: (a,b) = (1,0),(59,48),(413,364),(698,639),(337,300),(31,26)

  Both are effective and agree with the section formula. It also gives phi_{5P}, ..., phi_{11P}, by extrapolating
  the Ehrhart (quasi-)polynomials, which were verified on all 22 data points (`phi_output.txt`). All are effective.
- `verify.py` also evaluates the section formula for all odd m <= 41 and checks Lemma 2 for m <= 200. These checks
  are redundant with the proof.

## Further observations (exploratory, not claimed)

- `lp*.py`: linear-programming relaxations of the necessary conditions (Ehrhart-type inequalities only) do not force
  phi_{3P} to be effective for large p. So the method above does not show that every polynomial phi_P has all large
  odd dilates effective. Whether other sets E occur (for instance E = {odd m >= 5}, or E = ∅ with phi_P polynomial)
  is open.
- E = ∅ occurs with phi_P non-polynomial (Example 2.3 and Prop. 6.5 of the paper). E = all odd m occurs whenever P
  has no obstructing face (Prop. 6.5).

## What is uncertain

- The proof relies on the vertices printed in the paper and on standard Ehrhart theory. I recomputed phi_P from those
  vertices, so a misprint in the paper's phi_P would have been caught.
- The Lean file proves only the algebraic core (Lemma 2 and the Theorem, given phi_P and the section formula). It does
  not formalize lattice polytopes, equivariant Ehrhart series, Lemma 1, or the computation of phi_P.

## Prior art

prior.py found only two open trureturing preregistration issues for Conjectures 8.5 and 8.7, and nothing on Question 8.8.
GitHub search was rate limited. Zenodo, Palomar and Semantic Scholar were blocked (not searched). Web searches
(extracts only) found only the paper itself and its predecessor, arXiv:2209.00755.

## References

- O. Clarke, arXiv:2610.17988, Examples 5.6, 5.7, Prop. 6.5, Question 8.8.
- A. Stapledon, Equivariant Ehrhart theory, Adv. Math. 226 (2011); arXiv:2311.17273v3.
- R. P. Stanley, Decompositions of rational convex polytopes (1980).

Second agent (2026-12-25): prior.py (arXiv 2610.17988, phrases "equivariant Ehrhart effective", "equivariant Ehrhart
order two", "effective dilates polytope") returned no hits. Zenodo, Palomar and Semantic Scholar were blocked again.
A web search returned only the predecessor paper arXiv:2209.00755, Stapledon's arXiv:2311.17273, and a preprints.org
note on an S_3 counterexample, all as extracts. Nothing addresses Question 8.8.
