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
For each of them phi_P is not effective, but phi_{mP} is effective for every m >= 2. The full classification asked
for in Question 8.8 (which sets E occur) remains open. The proof below is complete for this one set E.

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
