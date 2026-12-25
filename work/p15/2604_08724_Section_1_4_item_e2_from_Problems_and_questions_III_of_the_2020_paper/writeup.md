# Lower index 2 and arbitrary upper index (Hooshmand, item (e2))

**Source.** M. H. Hooshmand, *Subindices and subfactors of infinite groups and numbers*, arXiv:2604.08724v1, Section 1.4, item (e2) (p. 9; originally in Problems and questions III of the 2020 paper), marked "It is still open".

**Statement.** Let α ≥ ℵ₀ be a cardinal. Prove or disprove: there exist an abelian and also a non-abelian group G with a subset A such that |G:A|⁻ = 2 and |G:A|⁺ = α. Moreover, there are two finite and infinite such groups if α is finite.

Here B ⊆ G is a *right subfactor related to A* if it is inclusion-maximal with AB direct (ab = a'b' forces a = a', b = b'), and |G:A|⁻, |G:A|⁺ are the infimum and supremum of |B| over these B. For finite α we need α ≥ 2, since the lower index is at most the upper one. We read the last sentence as: for finite α ≥ 2 there are finite and infinite examples, abelian as well as non-abelian.

**Verdict.** True, in this strongest reading. Statement and proof are checked in Lean 4 with Mathlib (`solution.lean`, id `own_arXiv_2604_08724_Section_1_4_e2_a7c69f72`; axioms propext, Classical.choice, Quot.sound). The same sets also have left lower index 2 and left upper index α (Remark 1, not in the Lean file).

## The groups and the subset

Let F be a field with 2 ≠ 0 and l ∈ F. Let H(F,l) be F³ with

  (x,y,z)(x',y',z') = (x+x', y+y', z+z'+l·x·y').

This is a group with (x,y,z)⁻¹ = (−x, −y, −z+lxy). For l = 0 it is the abelian group F³; for l = 1 it is the Heisenberg group, which is not abelian: (1,0,0) and (0,1,0) do not commute.

Let C ⊆ F with 0 ∉ C and C = −C. Put

  A = {(x, y, x²+y²) : x, y ∈ F} ∪ {(x, y, x²+y²+x) : x ∉ C, y ∈ F}.

**Lemma 1.** A⁻¹A = G \ (0×0×C).

*Proof.* g = (d,e,z) lies in A⁻¹A iff a, ag ∈ A for some a.

If d = e = 0 and a = (x,y,x²+y²+t), ag = (x,y,x²+y²+t'), then z = t'−t with t, t' ∈ {0,x}, and x ∉ C whenever t or t' is a nonzero x. So z ∈ {0, x, −x}, which is not in C. Conversely, if d = e = 0 and z ∉ C, take a = (z,0,z²); then ag = (z,0,z²+z) ∈ A.

If (d,e) ≠ (0,0), look for a = (u,v,u²+v²) with ag = (u+d, v+e, (u+d)²+(v+e)²). This is the equation

  (2d − le)u + 2e·v = z − d² − e².

If e ≠ 0, take u = 0 and solve for v. If e = 0, then d ≠ 0 and the coefficient of u is 2d ≠ 0. ∎

AB is direct iff bb'⁻¹ ∉ A⁻¹A for all distinct b, b' ∈ B (from ab = a'b' iff a'⁻¹a = b'b⁻¹, and A ≠ ∅). By Lemma 1 this means: any two distinct elements of B have the same x, the same y, and z-coordinates differing by an element of C. Call T ⊆ F a *clique* if s−t ∈ C for all distinct s, t ∈ T. So the sets B with AB direct are the sets {(x,y)}×T with T a clique (and ∅), and the right subfactors are the sets {(x,y)}×T with T a maximal clique.

**Lemma 2.** Suppose (i) every clique has at most α elements, (ii) some clique has at least α elements, (iii) there is b ∈ C such that no x ∈ C has x−b ∈ C. Then |G:A|⁻ = 2 and |G:A|⁺ = α.

*Proof.* {0,b} is a clique, and it is maximal by (iii). No maximal clique has fewer than 2 elements, as {t} ⊂ {t,t+b}. So the lower index is 2. By Zorn's lemma the clique in (ii) lies in a maximal one, which has exactly α elements by (i). ∎

## The fields and the sets C

**Finite α = n ≥ 2.** Let F = ℚ, or F = ℤ/p with p > 6n prime, and

  C = {±1, …, ±(n−1)} ∪ {±2n}.

In F, an integer of absolute value at most 6n is 0 only if it is the integer 0. So C = −C and 0 ∉ C.

* (iii) with b = 2n: let x = k and x−2n = m in F, with k, m in the integer list. Then |k−2n−m| ≤ 6n, so k−2n = m as integers. If |k| < n, then −3n < m < −n, so m = −2n and k = 0, impossible. If k = 2n, then m = 0, impossible. If k = −2n, then m = −4n, impossible.
* (ii) {0, 1, …, n−1} is a clique.
* (i) Let T be a clique. If s−t = 2n for some s, t ∈ T and r ∈ T is another element, then x = r−t contradicts (iii), as x and x−2n = r−s are in C. So T = {s,t} has 2 ≤ n elements. Otherwise all differences are integers of absolute value less than n. Fix t₀ ∈ T and write s−t₀ = k(s) with |k(s)| < n. For s, t ∈ T with s−t = m, |m| < n, we get k(s)−k(t) = m as integers. So k(s) ≡ k(t) mod n forces k(s) = k(t) and s = t. Hence T injects into ℤ/n and |T| ≤ n.

F = ℤ/p gives finite groups of order p³ and F = ℚ gives infinite ones.

**Infinite α.** Let I be a set with |I| = α, R = ℚ[X_i : i ∈ I], and F the fraction field of R. Then |F| = α. Let P be the set of polynomials with constant term 0, and

  C = (P \ {0}) ∪ {1, −1}.

* (i) |T| ≤ |F| = α.
* (ii) {X_i : i ∈ I} is a clique with α elements.
* (iii) with b = 1: let x ∈ C with x−1 ∈ C. If x ∈ P, x ≠ 0, then x−1 has constant term −1, so x−1 = −1 and x = 0, impossible. If x = 1, then x−1 = 0 ∉ C. If x = −1, then x−1 = −2 ∉ C.

In both cases l = 0 gives the abelian and l = 1 the non-abelian group. ∎

## Remarks

1. *Left indices.* AA⁻¹ is the same set G \ (0×0×C): for (d,e) ≠ (0,0) the equation becomes 2d·u + (2e − ld)v = z − d² − e², again solvable, and for d = e = 0 the element is central. Hence the left subfactors of A are the same sets, and |G:A|₋ = 2, |G:A|₊ = α as well.
2. For infinite α the group constructed has order α, so it is an infinite group with lower index 2 and upper index |G|.
3. The reformulation by maximal independent sets of a Cayley graph is due to Kabenyuk (arXiv:2602.06770, 2602.22876).

## Computer check

`check.py` computes A⁻¹A and AA⁻¹ directly from the definition for (p,n) = (13,2), (17,2), (19,3) and l = 0, 1, and lists the maximal cliques of the graph on ℤ/p. The complement is 0×0×C each time, and the maximal cliques have smallest size 2 and largest size n.

## What remains uncertain

* Only the reading of "two finite and infinite such groups". The Lean statement proves all four combinations (finite/infinite, abelian/non-abelian), which covers the readings we can think of.
* Priority. The paper marks the item open (April 2026) and we found no later solution. The search was incomplete: Zenodo, the Palomar registry and Semantic Scholar could not be opened, and part of the GitHub queries hit a rate limit.

## Correction (December 25, 2026): partly known before

M. Kabenyuk, 'Factors in infinite groups', 26 February 2026, https://arxiv.org/abs/2602.22876 , Lemmas 1, 2 and 4, covers the infinite groups with a finite value. We found no earlier source for the infinite value.

Only the remaining part is without an earlier source that we could find.

## References

* M. H. Hooshmand, arXiv:2604.08724.
* M. Kabenyuk, *Factors in infinite groups*, arXiv:2602.22876; *Factors in finite groups and well-covered graphs*, arXiv:2602.06770.
* *Subindices and subfactors of Z_n and k-index stability of finite groups*, arXiv:2607.08805.
