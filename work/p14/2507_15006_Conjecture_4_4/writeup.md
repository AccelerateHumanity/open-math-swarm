# Leaves of the numerical semigroup tree can have type close to 2g/3

**Source.** J. Chappelon, J. L. Ramírez Alfonsín, D. I. Stamate, *Numerical semigroup tree: type-representation*, arXiv:2507.15006v2, Conjecture 4.4.

**Statement.** Let g >= 2, g = 4q + r, 0 <= r < 4, q >= 0. If a numerical semigroup L of genus g is a leaf, then t(L) <= 2q-1 if r = 0, 1; t(L) <= 2q if r = 2; t(L) <= 2q+1 if r = 3.

Here t(L) is the number of pseudo-Frobenius numbers (x in Z \ L with x + s in L for all nonzero s in L). The descendants of L are obtained by removing one minimal generator larger than the Frobenius number F; a leaf has no descendants, i.e. no minimal generator exceeds F.

**Verdict: false.** The smallest failing genus is 33. The conjecture fails for every g >= 80, and the largest type of a leaf of genus g is 2g/3 - O(sqrt g), not about g/2.

**The source's own table.** Table 5 of the paper lists l(33,16) = 1, one leaf of genus 33 and type 16, while the conjectured bound at g = 33 = 4*8+1 is 15. So the paper's data already contradict the conjecture; Table 2, on which it is based, stops at genus 30. The semigroup is not identified there. It is given below.

## 1. Two explicit counterexamples

**Genus 33.** m = 25,
L = {0, 25, 26, 28, 30, 31} ∪ {38,...,48} ∪ {50, 51, ...}.
Gaps: 1-24, 27, 29, 32-37, 49, so g = 33 and F = 49.
Pseudo-Frobenius numbers: 13, 14, 15, 16, 17, 20, 22, 27, 29, 32, 33, 34, 35, 36, 37, 49, so t = 16 > 15.

**Genus 34** (the one formalized in Lean). m = 26,
L = {0, 26, 27, 29, 31, 32} ∪ {39,...,50} ∪ {52, 53, ...}.
Gaps: 1-25, 28, 30, 33-38, 51, so g = 34 and F = 51.
Pseudo-Frobenius numbers: 13, 14, 15, 16, 17, 18, 21, 23, 28, 30, 33, 34, 35, 36, 37, 38, 51, so t = 17 > 16 = 2q (34 = 4*8+2).

*Leaf check for genus 34.* A minimal generator x > 51 cannot have x - 26 in L, so x = 26 + y with y a gap, y >= 26, i.e. x in {54, 56, 59, 60, 61, 62, 63, 64, 77}. But 54 = 27+27, 56 = 27+29, 59 = 27+32, 60 = 29+31, 61 = 29+32, 62 = 31+31, 63 = 31+32, 64 = 32+32, 77 = 27+50.

## 2. The family

Let h >= 1 and let D ⊆ [1,h], |D| = k, satisfy [1,h] ⊆ D ∪ (D+D). Put u = 2h+1, m = u+1 = 2h+2, S = D ∪ [h+1, 2h], and

  L = {0, m} ∪ (m + S) ∪ [2m, ∞).

**Theorem 1.** L is a numerical semigroup and a leaf, with F = 2m-1, g = 3h-k+2 and t = 2h-2k+1.

*Proof.* The sum of two nonzero elements is >= 2m, hence in L. Let T = [1,u] \ S = ([1,h] \ D) ∪ {u}, so |T| = h-k+1. The gaps are 1,...,m-1 and m + T. Hence F = m+u = 2m-1 and g = (2h+1) + (h-k+1) = 3h-k+2.

*Leaf.* Let x > F, so x >= 2m. If x - m is in L then x = m + (x-m) is a sum of two nonzero elements. Otherwise x = 2m + v with v in T. If v <= h, then v = d+d' with d, d' in D and x = (m+d)+(m+d'). If v = u, take d in D (nonempty, since 1 must be in D); then u-d lies in [h+1,2h] ⊆ S and x = (m+d)+(m+u-d).

*Type.* A negative x is not pseudo-Frobenius: x >= -m is needed for x + m to be in L; if x = -m, then x+(m+1) = 1 is not in L (1 is in D, so m+1 is in L); if -m < x < 0, then 0 < x+m < m is not in L. Gaps m+v, v in T: adding any nonzero element gives >= 2m, so all h-k+1 of them are pseudo-Frobenius. Gaps p in [1,u]: p + (m+s) must be in L for all s in S ∪ {0}. For s = 0 this says p in S. For s in S it says that p+s is in S or p+s > u. If p is in D, then s = u-p is in [h+1,2h] ⊆ S and p+s = u is not in S, so p fails. If p is in [h+1,2h], write p = u-x with x in [1,h]. Taking s = x shows that x in S fails, so x must be in T. Conversely let x be in T and s in S: if s < x, then p+s = u-(x-s) with 1 <= x-s <= h, so p+s is in [h+1,2h] ⊆ S; s = x is impossible; if s > x, then p+s > u. So exactly the h-k numbers u-x with x in [1,h] \ D qualify, and t = (h-k+1)+(h-k) = 2h-2k+1. ∎

Consequently 2g - 3t = 4k+1. The conjectured bound is at most (g-1)/2 for every g, so L violates the conjecture as soon as t > (g-1)/2, which is h >= 3k. The basis D = {1,3,5,6}, h = 12, k = 4 gives the genus 34 example.

*Variant.* If h is not in D, then m = 2h+1, u = 2h, S = D ∪ [h+1, 2h-1] gives in the same way a leaf with g = 3h-k+1, t = 2h-2k. The same D and h give the genus 33 example. (The two examples are verified directly; the variant's formulas were checked by brute force for all D with h <= 12 and are not used below.)

## 3. The largest type of a leaf is 2g/3 - O(sqrt g)

**Theorem 2.** Every leaf of genus g >= 1 has t <= (2g-1)/3. For every g >= 33 there is a leaf of genus g with t >= (2g - 8 sqrt(g) - 17)/3.

*Upper bound.* Here m >= 2 and F >= m-1. If F < 2m-1, then 2m-1 is in L; it is not a sum of two nonzero elements, so it is a minimal generator larger than F, a contradiction. So F >= 2m-1. The standard bound t <= m-1 gives F >= 2t+1. Also g >= F+t-g: the F+1-g elements s < F of L give gaps F-s, and a pseudo-Frobenius number p ≠ F is not of this form, since p = F-s with s ≠ 0 would give F = p+s in L; so g >= (F+1-g)+(t-1). Hence 2g >= F+t >= 3t+1.

*Lower bound.* For h >= 1 and a with a^2 >= h+1, the set {1,...,a-1} ∪ {a, 2a, ...} cut to [1,h] satisfies the basis condition and has at most (a-1) + floor(h/a) <= 2a-2 elements; adding elements of [1,h] keeps the condition. Let A = ceil(sqrt g), let k be the element of {2A, 2A+1, 2A+2} with k ≡ 2-g (mod 3), and h = (g+k-2)/3. Then k <= 2 sqrt(g) + 4, so h+1 <= (g + 2 sqrt(g) + 5)/3 <= g <= A^2, and a = A gives a basis of size <= 2A-2 <= k. Also k <= h is equivalent to g >= 2k+2, which holds if g >= 4 sqrt(g) + 10, true for g >= 33. Theorem 1 gives a leaf of genus 3h-k+2 = g and type (2g-4k-1)/3 >= (2g - 8 sqrt(g) - 17)/3. ∎

**Corollary.** The conjecture fails for every g >= 80. For g >= 315, (2g - 8 sqrt(g) - 17)/3 > (g-1)/2, because g - 16 sqrt(g) - 31 > 0. For 80 <= g <= 314 the script `coverage.py` finds explicit bases D, checks the basis condition and applies Theorem 1.

## 4. Computations

- `enum.cpp` enumerates all numerical semigroups of genus <= 33 (24896206 of genus 33). The conjecture holds for 2 <= g <= 32. At g = 33 exactly one leaf violates it, the one in section 1. The maximal types and their multiplicities agree with Table 5 of the paper.
- `verify.py`, `verify33.py` compute g, F, t, minimal generators and the leaf property directly from the definitions for both examples, and confirm the family's formulas on every admissible (D,h) with h <= 12 (2157 cases, and 1057 for the variant).
- `coverage.py` handles 34 <= g < 400 with Theorem 1. `cpsearch.py` (CP-SAT) searches leaves with F = 2m-1 in the genera that remain; every hit is re-verified by brute force.
- Together these give counterexamples for g = 33 and for all g >= 34 except possibly 35, 36, 39, 40, 43, 47, 51. For these seven, two separate CP-SAT models report that no counterexample exists, one of them (`review/small_genera.py`) without assuming F = 2m-1 (a solver result, not a proof). Corrected after review: an earlier version also listed 46, 48, 52, 54, 55, 59, 60, 63, 71; witnesses for these are in `review/cpsearch_rerun.out` and were checked by brute force twice.

## 5. Lean

`solution.lean` proves `¬ Statement` through the genus 34 example (accepted, id own_arXiv_2507_15006_Conjecture_4_4_e639bcd9, axioms propext, Classical.choice, Quot.sound). Theorems 1 and 2 are not formalized.

## 6. What remains uncertain

- The status of the seven genera listed above, and the exact maximal type as a function of g.
- Prior art: web searches found no resolution. GitHub phrase searches were refused by rate limits (only the search by arXiv number was answered, with no hit); Zenodo, Semantic Scholar and the Palomar registry could not be opened.

## References

- J. Chappelon, J. L. Ramírez Alfonsín, D. I. Stamate, *Numerical semigroup tree: type-representation*, arXiv:2507.15006v2.
- R. Fröberg, G. Gottlieb, R. Häggkvist, *On numerical semigroups*, Semigroup Forum 35 (1987), 63-83 (type; cited through the source paper, not opened).
