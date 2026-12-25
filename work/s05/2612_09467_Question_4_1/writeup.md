# Yoshizaki, arXiv:2612.09467, Question 4.1: the answer is yes

## Source and statement

H. Yoshizaki, *Pre-period independence of periodic integer continued fraction expansions of sqrt(m)*, arXiv:2612.09467v1, Question 4.1 (p. 8).

Notation as in the paper: M(c) = [[c,1],[1,0]], M(c1,...,cn) = M(c1)...M(cn), [c1,...,cn] = M(c1,...,cn)·∞ with 1/0 = ∞, 1/∞ = 0, a + ∞ = ∞. A PICF [b1..bN, overline(a1..aℓ)] is the limit of its truncations. It is of (N,ℓ)-type, and it is non-degenerate if b2...bN a1...aℓ ≠ 0 (b1 may be 0).

**Question 4.1.** Let m be a positive non-square integer and N, ℓ ≥ 1. If √m has an (N,ℓ)-type PICF expansion, does it also have a non-degenerate (1,ℓ)-type one? Equivalently, is M_{1,ℓ} = M*_{1,ℓ} for every ℓ?

The brief states this correctly. Theorem 1.4 of the paper covers ℓ ≤ 3.

**Verdict: yes, for every ℓ.** The proof below adds two lemmas to the paper's own tools: Lemma 2.4, Lemma 2.5, the proof of Theorem 1.2, and the Brock–Elkies–Jordan criterion (Prop. 2.1/2.2).

## Setup

Let m ≥ 2 be non-square. Take integers u, v with v ≠ 0 and u² − m v² = ±1, and put E = [[u, mv],[v, u]]. E acts on Q ∪ {∞} as a Möbius map and is an automorphism of the Farey graph F. Its fixed points are ±√m, which are irrational, so E fixes no vertex. E is hyperbolic: its eigenvalues u ± v√m are real, distinct and have product ±1. Hence E^j(r) tends to the attracting fixed point as j → +∞, and to the other fixed point as j → −∞, for every rational r.

**Fact 0 (from the proof of Lemma 2.5 in the paper).** Suppose integers c0, ..., cℓ satisfy M(c0) M(c1,...,cℓ) M(c0)^{-1} = ±[[u', mu''],[u'', u']] with u'' ≠ 0 and u'² − m u''² = (−1)^ℓ. Then [c0, overline(c1,...,cℓ)] converges to ±√m. Conditions (i)–(iii) of Prop. 2.2 hold:
- (i) because u'' ≠ 0;
- (ii) automatically, via the determinant;
- (iii) because Tr² = 4u'² ≥ 4, where u' ≠ 0 since m ≥ 2. For ℓ odd, (−1)^ℓ Tr² < 0.

Prop. 2.1 then gives the value ±√m. Negating every entry negates the value, so a sign error costs nothing, and negation keeps non-degeneracy.

**Definition.** Let ℓ satisfy (−1)^ℓ = u² − m v². Define L(E) = min{ n ≥ 1 : n ≡ ℓ (mod 2), and u/v has an ICF of length n }. The set is non-empty whenever u/v has any ICF, because [.., c] = [.., c−1, 1] lengthens an ICF by 1.

## Lemma A (a shortest ICF of the right parity is non-degenerate)

Let L = L(E) and let u/v = [c0, ..., c_{L−1}] be any ICF of length L. Let c_L be the integer from Lemma 2.5. If L = 1, use instead the paper's expansion √(u²+1) = [±u, ±2u]. Then c1, ..., c_{L−1}, c_L are all non-zero. Hence [c0, overline(c1,...,c_L)] (negated if necessary) is a non-degenerate (1,L)-type PICF expansion of √m.

*Proof.* Path language (Lemma 2.4): x_i = M(c0,...,c_{i−1})∞, so x_0 = ∞, x_1 = c0, x_L = u/v = E∞. Consecutive vertices are adjacent, and c_i = 0 (i ≥ 1) exactly when x_{i+1} = x_{i−1}.

(a) Interior zeros. If c_i = 0 with 1 ≤ i ≤ L−2, then M(a)M(0)M(b) = M(a+b) gives an ICF of u/v of length L−2 ≥ 1, which contradicts minimality. If c_{L−1} = 0: for L = 2 the value is [c0, 0] = ∞ ≠ u/v; for L ≥ 3 the value equals [c0, ..., c_{L−3}], of length L−2. Both cases are contradictions.

(b) The closing entry. By (3)/(4) in the paper, M(c0,...,c_L) = ±E·M(c0). So x_{L+1} := M(c0,...,c_L)∞ = E(x_1), and c_L = 0 exactly when E x_1 = x_{L−1}.
- L = 1: then E x_1 = x_0 = ∞ would mean E²∞ = ∞. But (E²)_{21} = 2uv ≠ 0.
- L = 2: then E x_1 = x_1, but E fixes no rational point.
- L ≥ 3: suppose E x_1 = x_{L−1}. Put p = L − 2 ≥ 1 and y_{j+kp} = E^k x_{j+1} for 0 ≤ j < p and k ∈ Z. Consecutive y's are adjacent: across a block boundary, y_{p−1} = x_{L−2} is adjacent to x_{L−1} = E x_1 = y_p. So (y_k) is a bi-infinite E-invariant path of period p. If some y_i = ∞, then y_i → ... → y_{i+p} = E∞ is an ICF of u/v of length L−2, a contradiction.
- Otherwise (y_k) avoids ∞. Conjugating by x ↦ −x (a Farey automorphism that fixes ∞ and negates ICFs) lets us assume u, v > 0. If u = v, then m = 2 and E(−1) = ∞ is on the path, which is impossible. Otherwise 1 < u/v ≤ (m+1)/2, as in the proof of Theorem 1.2, so E(−1) = (m − u/v)/(u/v − 1) ≥ 1.
- The path tends to ±√m at its two ends, and −√m < −1 < 1 < √m. By Prop. 2.3 it passes through −1, say y_s = −1. The sub-path from y_s = −1 to y_{s+p} = E(−1) ≥ 1 avoids ∞, so it passes through 1 at some index t with s < t ≤ s+p. Here t − s ≥ 2, since −1 and 1 are not adjacent.
- Then ∞ → 1 = y_t → ... → y_{s+p} = E(−1) → E(∞) is a path of length p + 2 − (t − s) ≤ L − 2 from ∞ to u/v. (E(−1) is adjacent to E(∞) because −1 is adjacent to ∞.) This is the paper's shortcut. Padding by 1s gives an ICF of length exactly L − 2 ≡ L, which contradicts minimality.

So the expansion from Lemma 2.5 has all of c1, ..., c_L non-zero, and Fact 0 gives convergence to ±√m. ∎

## Lemma B (padding by two keeps non-degeneracy)

For (s,z) ∈ {(1,−2), (−1,2), (2,−1), (−2,1)} and all x, y:

M(x+z) M(s) M(z) M(y+s) = −M(x) M(y).

This is checked symbolically and in Lean (`Mq_pad`). The four z values are distinct and the four s values are distinct, so for any x, y at least two choices give x+z ≠ 0 and y+s ≠ 0 (Lean: `pad_choice`).

Hence a non-degenerate (1,L)-type expansion [b, overline(a1, a2, ..., aL)] with L ≥ 2 gives the non-degenerate (1,L+2)-type tuple (b, a1+z, s, z, a2+s, a3, ..., aL). Its monodromy changes from E to −E, which has the same form with (u,v) ↦ (−u,−v). By Fact 0 this tuple converges to ±√m; negate if necessary. For L = 1, the expansion [b, overline(a, a, a)] is non-degenerate of type (1,3).

## Theorem

If √m has an (N,ℓ)-type PICF expansion, it has a non-degenerate (1,ℓ)-type one.

*Proof.* The proof of Theorem 1.2 produces E = BAB^{-1} = [[u, mv],[v, u]] with v ≠ 0 and u² − m v² = (−1)^ℓ, together with a path of length at most ℓ from ∞ to u/v. Padding gives an ICF of length exactly ℓ, so L(E) ≤ ℓ and L(E) ≡ ℓ (mod 2). Lemma A gives a non-degenerate (1, L(E)) expansion. Applying Lemma B (ℓ − L(E))/2 times gives a non-degenerate (1,ℓ) expansion. ∎

As the paper notes, this also gives M*_{1,ℓ} = M*_{N,ℓ} for all N and ℓ.

## Computer checks (scripts in this folder)

- `search.py` decides exactly, for every Pell matrix E with L(E) ≤ 9 and m ≤ 300, whether a non-degenerate closable path of length L(E) exists. The search is exact because, at slack ≤ 2, candidate integers are bounded. It found no failures.
- `stats.py` (m ≤ 60, first three powers) found that *every* path of length L(E) closes correctly, as Lemma A predicts.
- `verify.py` covers all powers with L ≤ 9 and m ≤ 200. It checks that the completed expansions are non-degenerate and checks their values numerically (60 digits).
- `pipeline.py` runs the full construction of the proof (geodesic, parity padding, Lemma 2.5, Lemma A assertion, Lemma B padding) for all (m, ℓ) with m ≤ 400 and ℓ ≤ 12 and m ∈ M_{1,ℓ}: 1851 pairs. It checks M(b)AM(b)^{-1} = ±[[u,mv],[v,u]] exactly and the value ±√m numerically (80 digits). There were no failures.

## Lean

`draft.lean` compiles (with `sorry` only in `solution`). It contains:
- a faithful `Statement`: truncations as M(c1..cn)·∞; convergence in R ∪ {∞} to √m, stated as "eventually finite and tending to √m";
- proved helper lemmas `Mq_zero` (M(a)M(0)M(b) = M(a+b)), `Mq_pad` and `pad_choice` (Lemma B).

A full formal proof would also need the Brock–Elkies–Jordan convergence criterion (or a direct convergence proof), Lemma 2.5 and the Theorem 1.2 path argument. That is a long formalization and is left to a specialist.

## What remains uncertain

- The proof relies on the paper's Prop. 2.1/2.2 (Brock–Elkies–Jordan Thm 4.3) and on the proof of Theorem 1.2. I re-derived the parts I use, but did not re-check the BEJ criterion itself.
- Related work: an open GitHub issue in the-omega-institute/trureturing (#45305, 18 Dec 2026, with #43032 for ℓ = 4) describes an unreviewed Lean candidate claiming the same result. Its files are not on the repository's main branch, and I could not check it. I did not use it, apart from noticing that its padding identity matches Lemma B.
- Sources not searched (blocked): Zenodo, Palomar, Semantic Scholar, citing papers.

## References

- H. Yoshizaki, arXiv:2612.09467.
- B. W. Brock, N. D. Elkies, B. W. Jordan, Acta Arith. 197 (2021) 379–420.
- A. F. Beardon, M. Hockman, I. Short, Michigan Math. J. 61 (2012).
