# Minimum nonplanar weight of C_{q,m} = RM_q((m-2)(q-1)+3, m): a partial result

Source: arXiv:2612.06746, "Weight Spectra and Geometric Structure of a Family of Generalized
Reed--Muller Codes", Theorem 1.2 and Section 7 (Conclusion).

## Statement (checked against the paper)

C_{q,m} = RM_q((m-2)(q-1)+3, m). A word is *planar* if its support lies in an affine 2-flat.
Theorem 1.2: for m >= 3 the minimum weight of a nonplanar word lies in [L_q, 2q(q-4)], where
L_9 = 90 and L_q = 2q^2-10q-1 for q >= 11. For q = 9 the minimum is 90 = 2q(q-4). The paper's Section 7
leaves open the exact minimum for q >= 11 (q = 11: [131, 154]) and the supports that attain it.
The brief states this correctly. Note also: Prop. 5.2 of the paper gives minimum 64 = 2q(q-4) for q = 8, so
the conjectured value 2q(q-4) holds for q = 8 and 9.

## Verdict: partial (no full resolution)

Prior art: cloud/prior.py found nothing (GitHub issue search was rate-limited; Zenodo, Palomar and Semantic
Scholar were blocked and **not searched**). The paper is from December 2026.

## New rigorous result

**Proposition.** Let q >= 7 and f in C_{q,3} be nonplanar with wt(f) < 2q(q-4). Then in every parallel
class of affine planes, at most 2 planes miss supp(f).

The paper's Lemma 3.11 gives this only for wt(f) < B_q = min{2q(q-4), q+2(q-4)(q-1)}. For q >= 9, B_q equals
2q^2-9q+8. The gap is the case n = 3 empty planes with N = 1 line slice, where the paper uses only the
bound "second weight >= 2q-2". Here we close that case.

**Claim A.** Let s be in F_q[x,y] with total degree <= q-1, and let its degree-(q-1) homogeneous part be c x^{q-1}
with c != 0. Then either supp(s) is a single line x = a and wt(s) = q, or wt(s) >= 2q.

*Proof.* Write s = c x^{q-1} + sum_{j=0}^{q-2} h_j(x) y^j with deg h_j <= q-2-j. Each row y = b gives
a polynomial in x with x^{q-1} coefficient c, so s != 0. For each a, s(a,y) is a polynomial in y of degree
<= q-2. Let E = {a : s(a,.) = 0} and e = |E| <= q-1. For j >= 1, h_j vanishes on E and has degree
<= q-2-j, so h_j = 0 whenever j >= q-1-e.
- If e = q-1, then s depends on x only and is nonzero at exactly one a. So s is a line word of weight q.
- If e <= q-2, every a not in E gives a nonzero polynomial s(a,y) of degree <= q-2-e. That column has
  at least e+2 nonzeros, so wt(s) >= (q-e)(e+2) >= 2q, because this concave function equals 2q at e = 0
  and at e = q-2. QED

This was checked exhaustively for q = 5 (all 5^10 words; script `claimA_check.py`). The only weights
seen were 5 (the 5 line words) and weights >= 10.

**Proof of the Proposition.** Suppose some class t = const has n empty planes with 3 <= n <= q-2.
(n = q-1 means f is planar.)

- **n >= 4.** This is the paper's argument. f = P_n(t) g with deg g <= q+2-n <= q-2. Each of the q-n
  active slices has weight >= q(n-2), so wt(f) >= q(q-n)(n-2) >= 2q(q-4).
- **n = 3.** f = P_3(t) g with deg g <= q-1. Polynomial division by the monic linear factors t-c lowers
  the total degree by one each time. All q-3 active slices g_c are nonzero words of RM_q(q-1,2) with the
  same top homogeneous part G. Nonzero weights of RM_q(q-1,2) are q (exactly the nonzero constants on a
  line) or >= 2q-2. Let N be the number of slices of weight q.
  - **N = 0.** wt >= (q-3)(2q-2) > 2q(q-4).
  - **N >= 1.** A weight-q slice is lambda(1-L^{q-1}). After a linear change of (x,y), G = c x^{q-1}
    with c != 0. By Claim A, every slice is either a vertical line word with value -c, or has weight >= 2q.
    - **N = 1.** wt >= q + (q-4)2q > 2q(q-4).
    - **N >= 2.** Let mu(t) = sum_{x,y} g(t,x,y) x y^{q-1}. By the degree bound mu is affine in t. On a
      line slice x = a_t it equals c a_t, so a_t = alpha(t) with alpha affine. The shear x -> x - alpha(t)
      preserves degrees. After it, every line slice equals G_0 = -c(1-x^{q-1}). Then g - G_0 = P_N(t) h with
      deg h <= q-1-N. Each of the q-3-N other slices has h_c != 0, so wt(h_c) >= q(N+1) and wt(g_c) >= Nq.
      Hence wt(f) >= Nq + Nq(q-3-N) = Nq(q-2-N), which is >= 2q(q-4) for 2 <= N <= q-4.
      If N = q-3, the support lies in the plane x = 0 (after the shear), so f is planar.

So n in [3, q-2] forces planarity or wt(f) >= 2q(q-4). QED

## Further observations (not new theorems)

- **Two parallel planes.** A word supported on two parallel planes has weight >= 2q(q-4). Its slices are
  quartics with a common nonzero quartic part, and the minimum weight of RM_q(4,2) is q(q-4).
- **Two intersecting planes.** f = (1-t^{q-1})a(x,y) + (1-x^{q-1})b(t,y) with cubics a and b. A cubic has
  at most 3q affine zeros, so each off-line part is >= q^2-4q, and again wt >= 2q(q-4). This bound is
  attained, e.g. by a = prod_{i=1}^{3}(x-b_i) with b_i != 0 and b = -a(0,0) prod_{i=1}^{3}(t-c_i)
  with c_i != 0, rescaled by 1/prod(-c_i) so that a(0,y)+b(0,y)=0. So the minimum 2q(q-4) is attained by at least two support types: two parallel planes,
  and two intersecting planes.
- **Open part.** What remains is the case where every parallel class has at most 2 empty planes.
  The bound there is the paper's Lemma 6.1 fibre-moment accounting:
  w >= wt(A_0) + (k-1)wt(H_k) + sum s(u). That gives only 2q^2-11q+(q-1), which is 3q short of
  2q(q-4) when k = 2 or k = q-7. The final step also falls short: the count of points outside Pi is
  bounded by q(q-4) + 2q/(q-7) instead of below q(q-4). We did not close these gaps.

## Uncertainty

The Proposition is fully proved above. It relies only on standard facts: the minimum weight q(q-d) of
RM_q(d,2) for d < q, its words of weight q being constants on a line, and its second weight 2q-2 for
d = q-1. The exact minimum for q >= 11 remains open. There is no Lean formalization.
