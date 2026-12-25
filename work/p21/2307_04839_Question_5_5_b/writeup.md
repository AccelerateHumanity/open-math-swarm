# Question 5.5 (b) of arXiv:2307.04839: the answer is yes

**Source.** C. A. Athanasiadis, T. Douvropoulos, K. Kalampogia-Evangelinou, *Two classes of posets with
real-rooted chain polynomials*, arXiv:2307.04839v3 (Electron. J. Combin. 31(4), 2024, P4.16), Question 5.5 (b).

**Statement.** Let W be a finite Coxeter group of rank n = r+1 >= 1, NC_W = [e, γ] its noncrossing partition
lattice in the absolute order, Δ(NC_W) the order complex of NC_W without its minimum and maximum, and
h(Δ(NC_W), x) = Σ_{i=0}^r h_i x^i. Is h_0/h_r <= h_1/h_{r-1} <= ... <= h_r/h_0?
The paper does not assume W irreducible in the question, and neither does the proof below.

**Verdict.** Yes, for every finite Coxeter group. The proof is complete on paper, given two facts used in
the paper: the product formula for the zeta polynomial of NC_W, and identity (2) below, which is reproved here.
The Lean file `draft.lean` proves the combinatorial part (Steps 2-4), but not the expansion of Step 1:
it has one `sorry` and is **not** a formal proof of the statement.

## Step 1. The expansion (essentially in the paper)

Let Z(m) be the number of multichains x_1 <= ... <= x_m in NC_W, Z(0) = 1. Then (paper, (8); removing the
minimum and maximum, which are cone points of the order complex, does not change h)

    Σ_{m>=0} Z(m) x^m = h(Δ(NC_W), x) / (1-x)^{n+1}.                                    (1)

For W irreducible with degrees d_1, ..., d_n and Coxeter number h, Z(m) = Π (mh + d_i)/d_i
(Chapoton; Armstrong, Theorem 3.5.2), and mh + d_i = (h - d_i) m + d_i (m+1) with d_i <= h. For general W,
NC_W is the product of the lattices of the irreducible components and Z is multiplicative. Hence

    Z(m) = Σ_{k=0}^n c_k m^k (m+1)^{n-k},   c_k >= 0,   c_0 = 1

(c_0 = Z(0) = 1; also c_n = 0, since the largest degree equals h, but this is not needed).

Define p_{n,k}(x) = Σ_s e_{n,k}(s) x^s by p_{0,0} = 1 and, for 0 <= j <= n+1,

    p_{n+1,j} = x Σ_{k<j} p_{n,k} + Σ_{k=j}^{n} p_{n,k}.                                 (R)

(p_{n,k} is the descent enumerator of the permutations in S_{n+1} with w(1) = k+1; delete the first letter.)

**Lemma 1.** Σ_{m>=0} m^k (m+1)^{n-k} x^m = p_{n,k}(x)/(1-x)^{n+1} for 0 <= k <= n (with 0^0 = 1).      (2)

*Proof.* Induction on n; n = 0 is the geometric series. As (m+1) - m = 1, telescoping gives
Σ_{k<j} m^k (m+1)^{n-k} = (m+1)^{n+1} - m^j (m+1)^{n+1-j} and
Σ_{k=j}^n m^k (m+1)^{n-k} = m^j (m+1)^{n+1-j} - m^{n+1}.
So for m >= 1 the coefficient of x^m in p_{n+1,j}/(1-x)^{n+1} is, using the first sum at m-1 and the second at m,
[m^{n+1} - (m-1)^j m^{n+1-j}] + [m^j (m+1)^{n+1-j} - m^{n+1}] = F(m) - F(m-1), where F(m) = m^j (m+1)^{n+1-j}.
For m = 0 it is 0^j = F(0). Thus p_{n+1,j}/(1-x)^{n+1} = (1-x) Σ F(m) x^m. ∎

By (1) and (2),

    h_s = Σ_{k=0}^n c_k e_{n,k}(s)   for 0 <= s <= r.                                    (3)

## Step 2. Elementary facts from (R)

Put e_{n,k}(s) = 0 for s < 0. By induction from (R):

* e_{n,k}(s) = 0 for s > n.
* p_{n,n} = x p_{n,0} for n >= 1, because both sides are x Σ_{k<n} p_{n-1,k}.
* e_{n,0}(s) > 0 for 0 <= s <= n-1, and e_{n,0}(s) = 0 for s >= n when n >= 1. (Here p_{n+1,0} = Σ_k p_{n,k}
  contains p_{n,0}, and also p_{n,n} = x p_{n,0} if n >= 1. The vanishing follows from p_{n,n} = x p_{n,0}.)
* e_{n,k}(s) = e_{n,n-k}(n-s) (reversal; on permutations, w -> n+2-w).

By (3), c_0 = 1 and the third fact, h_0, ..., h_r > 0, so the ratios make sense.

## Step 3. A cyclic likelihood-ratio order

For polynomials f, g with nonnegative coefficients write f ⊴ g if f(s) g(s+1) >= f(s+1) g(s) for all s in Z,
where f(s) is the coefficient of x^s.

**Lemma 2.** For every n:
(A) p_{n,k} ⊴ p_{n,l} for 0 <= k <= l <= n;
(B) p_{n,l} ⊴ x p_{n,k} for all 0 <= k, l <= n, that is, e_{n,l}(s+2) e_{n,k}(s) <= e_{n,l}(s+1) e_{n,k}(s+1).

*Proof.* Induction on n; n = 0 is immediate. Let [f, g]_s = f(s) g(s+1) - f(s+1) g(s), which is bilinear
and antisymmetric.

(A) for n+1: let a <= b and L = Σ_{k<a} p_{n,k}, M = Σ_{a<=k<b} p_{n,k}, R = Σ_{b<=k<=n} p_{n,k}. Then
p_{n+1,a} = xL + M + R and p_{n+1,b} = xL + xM + R, so after cancellation

    [p_{n+1,a}, p_{n+1,b}] = [xL, xM] + [M, xL] + [M, xM] + [M, R] + [R, xM].

The first and fourth terms are >= 0 by (A) for n, the other three by (B) for n.

(B) for n+1: write N = n+1 and g(s) = e_{N,0}(s). If s+2 > N the left side is 0. If s < 0 it is 0 too.
Otherwise 0 <= s < s+1 <= N-1, so g(s), g(s+1) > 0. By (A), p_{N,l} ⊴ p_{N,N} = x p_{N,0} and p_{N,0} ⊴ p_{N,k}:

    g(s) e_{N,l}(s+2) <= e_{N,l}(s+1) g(s+1),      e_{N,k}(s) g(s+1) <= g(s) e_{N,k}(s+1).

Multiply the two and cancel g(s) g(s+1) > 0. ∎

## Step 4. Conclusion

The claim is h_i h_{r-i-1} <= h_{i+1} h_{r-i} for 0 <= i < r. Put j = r-i-1, so i + j = n-2. By (3) it suffices that

    e_{n,k}(i) e_{n,l}(j) <= e_{n,k}(i+1) e_{n,l}(j+1)     for all 0 <= k, l <= n.

By reversal, with m = n-l, e_{n,l}(j) = e_{n,m}(i+2) and e_{n,l}(j+1) = e_{n,m}(i+1). So this is
e_{n,k}(i) e_{n,m}(i+2) <= e_{n,k}(i+1) e_{n,m}(i+1), which is Lemma 2 (B). ∎

**Remarks.** (i) Only (3) with c_k >= 0 and c_0 > 0 was used, so the inequalities hold for every graded poset with
minimum and maximum whose Z(m) is such a combination. (ii) For W of type A_1^n, NC_W is the Boolean lattice, h is
palindromic and all the inequalities are equalities. (iii) Part (a), on convex ear decompositions, is not addressed.

## Checks

`verify.py` (exact arithmetic) checks: the recursion against permutations for n <= 7; Lemmas 1 and 2, the reversal and the
termwise inequality of Step 4 for n <= 16; expansion (3) and the final inequalities for all types A, B, D of rank <= 12,
H3, H4, F4, E6, E7, E8, I_2(5), I_2(7), I_2(8), I_2(30), and 1194 reducible groups with two or three factors; agreement
with the h-polynomials printed in the paper for H3 to E8; and, for A3, A4, B3, B4, D4, D5, the h-vector computed directly from chains
in the group.

## What remains uncertain

* Mathematically: the product formula for Z is cited, not reproved. It is a standard theorem, known case by case.
* The question may have been answered elsewhere. We searched GitHub, a local copy of public trackers and of recent arXiv
  papers, and the web, and found nothing. Zenodo, Semantic Scholar and the Palomar registry could not be opened.
* Lean: `hpoly_expansion` in `draft.lean` (equation (3) for the actual lattice) is a `sorry`. The theorem `core`,
  i.e. Steps 2-4 starting from (3), compiles and uses only the standard axioms.

## References

* The source paper, arXiv:2307.04839v3, especially (8), (10), the first proof of Theorem 1.3 (a), and Question 5.5.
* D. Armstrong, *Generalized noncrossing partitions and combinatorics of Coxeter groups*, Mem. AMS 202 (2009), no. 949,
  Theorem 3.5.2 (cited through the source paper, not opened).
* F. Chapoton, *Enumerative properties of generalized associahedra*, Sém. Lothar. Combin. 51 (2004) (from memory, not opened).
