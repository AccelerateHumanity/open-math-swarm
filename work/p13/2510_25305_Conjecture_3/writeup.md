# Conjecture 3 of Grunbaum and Yaakobi (arXiv:2510.25305): proof

**Source.** Y. Grunbaum, E. Yaakobi, *General Coverage Models: Structure, Monotonicity, and Shotgun
Sequencing*, arXiv:2510.25305v1, Conjecture 3.

**Statement.** Let U_{n,l} be the set of uniform l-regular hypergraphs on [n]: nonempty sets F of
l-subsets of [n] such that every element of [n] lies in the same number d of members of F. Draw members
of F independently and uniformly (with replacement); let T_H be the first time the drawn sets cover [n].
Then for every H in U_{n,l}, with m = floor(n/l) and H_m = 1 + 1/2 + ... + 1/m,

    m * H_m <= E[T_H].

**Verdict.** True. Proved below; statement and proof are accepted in Lean 4 with Mathlib
(`solution.lean`, id `own_arXiv_2510_25305_Conjecture_3_80707fcc`, axioms propext, Classical.choice,
Quot.sound).

**Credit.** The main idea is not new. For l | n the bound, for an arbitrary distribution on l-subsets, is
Theorems 5.1 and 5.4 of N. I. Zderzhikov and D. A. Shabanov, arXiv:2611.38970 (November 2026), and their
proof is an injective coding of covering sequences by coloured tickets. The induction below is a
rearrangement of that argument for regular hypergraphs; regularity makes it work directly for every n,
divisible by l or not. Their paper does not mention Conjecture 3. The conjecture also follows from their
theorem by a short reduction (last section).

## Proof

Let N = |F|, m = floor(n/l) (so m >= 1, since F is nonempty and l >= 1). Double counting gives nd = Nl,
and ml <= n, so mdl <= nd = Nl and

    (1)  md <= N.

**Theorem (tail bound).** For every k >= 0, P(T_H <= k) <= P(C_m <= k), where C_m is the collection time of
the classical coupon collector with m equally likely coupons.

*Tickets.* Let X = F x [m] (m copies of each edge) and Y = [m] x [N], both of size mN. In Y the class
C_c = {c} x [N] has N elements. A sequence z in X^k *covers* if the edges in it cover [n]. The number of
covering sequences in X^k is m^k * cov_k, where cov_k is the number of covering sequences in F^k. The number
of sequences in Y^k meeting all m classes is N^k * surj_k, where surj_k is the number of maps from [k] onto
[m]. So it suffices to prove m^k cov_k <= N^k surj_k.

*Candidates.* If g is a set of fewer than m tickets of X, its edges cover at most (m-1)l < n points. Let v be
an uncovered point and E(g) the set of tickets whose edge contains v. Then E(g) is disjoint from g, has md <= N
elements by (1), and every covering sequence contains a ticket of E(g).

*Claim.* Let g ⊆ A ⊆ X, h ⊆ B ⊆ Y with |A| = |B| and |g| = |h|, and let J ⊆ [m] with |g| + |J| = m, where
C_c ⊆ B and C_c is disjoint from h for all c in J. Then

    #{z in A^k : z contains all of g, z covers}
      <= #{w in B^k : w contains all of h, w meets C_c for every c in J}.

Induction on |J|.

- J empty. Drop "z covers". A bijection A -> B taking g to h, applied to each entry, gives the inequality.
- J = J' ∪ {c}. Then |g| < m. Put E = E(g) ∩ A, so |E| <= N = |C_c|, and every z counted on the left meets E.
  We show, by a second induction on |E|, for all A, B, E, D with E ⊆ A \ g, D ⊆ (C_c ∩ B) \ h, |E| <= |D|,
  |A| = |B|, and C_c' ⊆ B \ h for c' in J':

      #{z in A^k : z contains g, covers, meets E}
        <= #{w in B^k : w contains h, meets C_c' for all c' in J', meets D}.

  If E is empty the left side is 0. Otherwise take t in E and y in D. Sequences z that contain t number at most
  #{w in B^k : w contains h ∪ {y}, meets every C_c', c' in J'} by the outer induction hypothesis with g ∪ {t} and
  h ∪ {y}. (y is not in any C_c' because the classes are disjoint.) Sequences z that avoid t lie in (A \ {t})^k
  and meet E \ {t}; by the inner hypothesis they number at most #{w in (B \ {y})^k : w contains h, meets every
  C_c', meets D \ {y}}. The two sets of w are disjoint (one contains y, the other avoids it) and both lie in
  the right-hand set. This proves the inner statement; D = C_c gives the claim.

With A = X, B = Y, g = h = ∅ and J = [m] the claim is m^k cov_k <= N^k surj_k. QED

**Conclusion.** E[T_H] = sum_{k>=0} P(T_H > k) >= sum_{k>=0} P(C_m > k) = E[C_m] = m H_m. QED

The Lean file proves the last equality as an inequality ">=" from the recursion for the probability of missing
one of s specified coupons, p(k+1, s) = (s/m) p(k, s-1) + (1 - s/m) p(k, s), summed over k.

## Exact numerical check

`check.py` computes, in rational arithmetic, all regular families for n <= 5 and for n = 6, l != 3, and for the
other (n, l) with n <= 7 either all of them or a random sample, 871 families in total (samples are not
deduplicated). For each it verifies the tail bound for k <= 12 and E[T_H] >= m H_m. No violation. Equality in
the expectation was seen when l | n, e.g. (n, l) = (6, 2): 11/2.

## Lean formalization

`IsUniformRegular n l F`: F nonempty, all members of size l, all points of the same degree.
`drawMeasure F`: the infinite product over the natural numbers of the uniform law on F (a probability measure,
also proved in the file). `coverTime`: the infimum in [0, ∞] of the t for which the first t draws cover [n].
`expectedCoverTime F`: its Lebesgue integral. `Statement`: for all n, all l >= 1 and all F with
`IsUniformRegular n l F`, floor(n/l) * H_{floor(n/l)} <= expectedCoverTime F.

## The conjecture as a corollary of arXiv:2611.38970

Fix Y ⊆ [n] with |Y| = ml and replace each draw S by an l-subset of Y containing S ∩ Y (a fixed choice for each
S). If the draws cover [n], the new ones cover Y. So T_H is at least the collection time of i.i.d. draws from
some distribution on l-subsets of an ml-set, whose mean is at least m H_m by their Theorem 5.4 (trivially if
m = 1). This version needs no regularity.

## What remains uncertain

Novelty only. Searches (web, trackers) found no source that settles Conjecture 3. GitHub searches were partly
rate-limited, and Zenodo, the Palomar registry and Semantic Scholar could not be reached.

## References

- Y. Grunbaum, E. Yaakobi, arXiv:2510.25305.
- N. I. Zderzhikov, D. A. Shabanov, *Extremal distributions for (a:b)-cuts in hypergraphs and the coupon
  collector's problem with group drawings*, arXiv:2611.38970.
- D. Berend, T. Sher, *On a conjecture on uniform group drawings in the coupon collector problem*,
  arXiv:2509.17201.
- arXiv:2606.28216 (Fano-plane counterexample to Conjecture 2 of the same paper; does not treat Conjecture 3).
