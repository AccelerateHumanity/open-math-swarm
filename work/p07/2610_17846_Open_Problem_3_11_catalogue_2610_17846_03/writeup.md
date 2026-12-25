# Order continuous orthogonally additive operators are order bounded, in ZF

**Source.** A. Uyar, *Order Boundedness of Order Continuous Orthogonally Additive Operators*,
arXiv:2610.17846v1, Open Problem 3.11 (and Open Problem 3.10).

**Open Problem 3.11.** "Can Theorem 3.9 be proved in ZF, without assuming the axiom of choice?"
Theorem 3.9: if X is an (Archimedean) Riesz space in which every nonzero band contains a nonzero
projection band, and Y is an (Archimedean) Riesz space, then every order continuous orthogonally
additive operator T: X -> Y is order bounded. The paper proves it with the Hausdorff maximal
principle, and gives a ZF proof for atomic X and a ZF+DC proof for Dedekind complete X.

**Verdict.** Yes. The proof below is in ZF. It does not use the hypothesis on bands, so it also
answers Open Problem 3.10 affirmatively.

> **Theorem (ZF).** Let X be an Archimedean Riesz space, Y a Riesz space and T: X -> Y order
> continuous and orthogonally additive. Then T is order bounded.

Conventions (paper, Definitions 2.3, 2.4, 2.6, 2.7). x ⊥ y means |x| ∧ |y| = 0. T is orthogonally
additive if T(x+y) = Tx + Ty for x ⊥ y. A net x_i order converges to x if there is a net z_β ↓ 0
such that for every β, |x_i - x| ≤ z_β for all large i. T is order continuous if x_i -> x implies
T x_i -> T x. Index sets are directed preordered sets.

## 0. Elementary facts

All are proved from the axioms of lattice ordered groups; no representation theorem is used.

(a) For a, b, c ≥ 0: a∧(b+c) ≤ a∧b + a∧c. *Proof.* Let s = a∧(b+c). Then s-c ≤ a and s-c ≤ b, so
s - a∧b ≤ c. Also s - a∧b ≤ s ≤ a. So s - a∧b ≤ a∧c.

(b) By (a), if a, b, c ≥ 0 and a∧b = a∧c = 0 then a∧(b+c) = 0. Hence a∧b = 0 implies
(ma)∧(nb) = 0 for m, n ∈ ℕ.

(c) If b∧c = 0 (b, c ≥ 0) then b+c = b∨c, since b+c = b∧c + b∨c. Consequently
a∧(b+c) = a∧b + a∧c for a ≥ 0: "≤" is (a), and a∧b, a∧c are disjoint, so their sum is their
supremum, which is ≤ a∧(b+c).

(d) If w, a, r ≥ 0, w∧r = 0 and w ≤ a+r, then w ≤ a: w = w∧(a+r) ≤ w∧a + w∧r = w∧a.

(e) If v ≥ 0, a ≥ 0 and nv ≤ a for all n ∈ ℕ, then v = 0 (X is Archimedean).

## 1. An approximation lemma

**Lemma 1.** Let a, d ≥ 0 and U = {u : 0 ≤ u ≤ a, u ∧ d = 0}. On ℕ × U with the product order put
a_(n,u) = a∧nd + u. This is an increasing net and a_(n,u) ↑ a; hence it order converges to a.

*Proof.* U contains 0 and is closed under ∨ (by (b), since u∨u' ≤ u+u'), so ℕ × U is directed. The
net is clearly increasing. By (b), a∧nd ⊥ u, so a_(n,u) = (a∧nd)∨u ≤ a.

Let w be a lower bound of all a - a_(n,u). As these are ≥ 0, v = w∨0 is a lower bound too.

*v ∧ d = 0.* Fix n, put g = a - nd and s = n(v∧d). With u = 0 we get v ≤ a - a∧nd = g⁺. So
v∧d ≤ g⁺ is disjoint from g⁻, and s∧g⁻ = 0 by (b). Also s ≤ nd = a - g ≤ a + g⁻. By (d), s ≤ a.
So n(v∧d) ≤ a for every n, and v∧d = 0 by (e).

*v = 0.* We show kv ≤ a by induction on k. For k = 0 this is a ≥ 0. If kv ≤ a, then kv ∈ U by (b),
and the index (0, kv) gives v ≤ a - kv, that is (k+1)v ≤ a. By (e), v = 0.

So w ≤ 0 and inf(a - a_(n,u)) = 0. ∎

## 2. The valuation identity

**Lemma 2.** For x, y ≥ 0: T(x∨y) + T(x∧y) = T(x) + T(y).

*Proof.* Put p = (x-y)⁺, q = (y-x)⁺, so p∧q = 0, x ≤ y+p, y ≤ x+q; put d = p+q.

If u ≥ 0 and u∧d = 0, then u∧p = u∧q = 0, and by (d) the conditions u ≤ x, u ≤ y, u ≤ x∧y,
u ≤ x∨y are equivalent (for the last one use x∨y ≤ x+q). So the set U of Lemma 1 is the same for
a = x, y, x∨y, x∧y, and we get four nets over the *same* index set ℕ × U converging to these four
elements.

Let a be any of the four. By (c), a∧nd = a∧np + a∧nq, and a∧np, a∧nq, u are pairwise disjoint, so

    T(a∧nd + u) = T(a∧np) + T(a∧nq) + T(u).

Next, y∧np ≤ x and (x∨y)∧np ≤ x: both elements are disjoint from q and ≤ x+q, so (d) applies.
Hence (x∨y)∧np = x∧np and (x∧y)∧np = y∧np. Symmetrically (x∨y)∧nq = y∧nq and
(x∧y)∧nq = x∧nq. Therefore, for every index (n,u),

    T((x∨y)∧nd+u) + T((x∧y)∧nd+u) = T(x∧nd+u) + T(y∧nd+u).

By order continuity each of the four terms order converges in Y, to T(x∨y), T(x∧y), T(x), T(y).
If t is the absolute value of the difference of the two sides of the claim, then
t ≤ z¹_β + z²_γ + z³_δ + z⁴_ε for all β, γ, δ, ε, where the zⁱ ↓ 0 are the four dominating nets.
Taking infima one after the other gives t ≤ 0. ∎

## 3. Local boundedness

**Lemma 3.** For c ∈ X and e ≥ 0 there are n ∈ ℕ and w ∈ Y with |T(x)| ≤ w whenever
|x - c| ≤ e/(n+1).

*Proof.* (As in the paper's Lemma 3.5.) Let I be the set of all pairs (n, x) with
|x - c| ≤ e/(n+1), with (n,x) ≤ (m,y) iff they are equal or n < m. It is directed, since
(max(n,m)+1, c) dominates (n,x) and (m,y). The net (n,x) ↦ x order converges to c, dominated by
e/(n+1) ↓ 0. So T(x) order converges to T(c) along I; in particular there are z ∈ Y and
(n₀,x₀) ∈ I with |T(x) - T(c)| ≤ z for all (n,x) ≥ (n₀,x₀), hence for all (n₀+1, x) ∈ I. Take
n = n₀+1 and w = z + |T(c)|. ∎

## 4. Proof of the theorem

Let e ≥ 0 and let S be the set of s ∈ [0,1] for which T([0,se]) is order bounded. Then 0 ∈ S; put
σ = sup S. Apply Lemma 3 at c = σe, and let δ = 1/(n+1) and w be as given there. Choose s ∈ S with
s > σ - δ, and w' with |T| ≤ w' on [0,se]. Put t = min(σ+δ, 1); then s ≤ σ ≤ t.

For 0 ≤ x ≤ te, Lemma 2 with y = se gives

    T(x) = T(x∨se) + T(x∧se) - T(se).

Here x∧se ∈ [0,se], so |T(x∧se)| ≤ w'. And se ≤ x∨se ≤ te gives |x∨se - σe| ≤ δe, so
|T(x∨se)| ≤ w. Hence |T(x)| ≤ w + w' + |T(se)| on [0,te], that is t ∈ S. So t ≤ σ, which forces
t = 1 (as δ > 0). Thus T([0,e]) is order bounded.

The map x ↦ T(-x) is also order continuous and orthogonally additive, so T([-e,0]) is order bounded
too. For |x| ≤ e we have x = x⁺ + (-x⁻) with x⁺ ⊥ -x⁻, so T(x) = T(x⁺) + T(-x⁻) is bounded by a
fixed element. Every order bounded set lies in some [-e,e]. ∎

## 5. Why this is a ZF proof

- The nets to which order continuity is applied (Lemmas 1 to 3) are defined explicitly. Their index
  sets, ℕ × U and I, contain *all* admissible elements, so nothing is selected.
- Existential statements are instantiated only finitely often: the four dominating nets in
  Lemma 2; z and (n₀,x₀) in Lemma 3; n, w, s, w' in Section 4. This is ordinary logic, not choice.
  In particular S is defined by "there is a bound", and no bound is chosen for each s ∈ S. No
  sequence is constructed by successive choices, so DC is not used either.
- The supremum of a nonempty bounded subset of ℝ exists in ZF. No compactness is needed.
- The lattice identities are derived in Section 0 from the axioms. No prime ideals, maximal chains
  or representation theorems occur, and no cited result is used.

## 6. Lean

`solution.lean` (accepted by the project's checker, id
`own_arXiv_2610_17846_Open_Problem_3_11_74956f48`) contains a formal proof, in Lean 4 with Mathlib, of
the theorem in the generality above (`Swarm.general`), and of Theorem 3.9 as stated in the paper
(`Swarm.Statement`, `Swarm.solution`), following Sections 0 to 4 step by step. **It verifies the
mathematics, not the metamathematical claim**: Mathlib uses the axiom of choice throughout, and
"provable in ZF" is not expressed in the Lean statement. That claim rests on Section 5.

## 7. Remarks and what remains uncertain

- The Archimedean property of Y is not used; that of X is used in (e) and in Lemma 3.
- Prior art: web searches found nothing beyond the paper itself. Several services (Zenodo, Semantic
  Scholar, a problem registry) could not be reached, and GitHub issue search was rate limited, so
  the search is incomplete.
- Reference [11, Theorem 7.1] of the paper (an order continuous, order bounded operator on C[0,1])
  is consistent with the theorem. I did not open the paper's references; none is used.

## References

1. A. Uyar, arXiv:2610.17846v1 (2026).
2. Y. A. Abramovich, G. Sirotkin, On order convergence of nets, Positivity 9 (2005), 287-292 (the
   linear case; cited as in 1).
