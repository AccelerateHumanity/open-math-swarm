# Connected ω-limit sets of Cournot maps: Conjecture 1.2 of arXiv:2610.27229 is false

**Source.** J. L. García Guirao, *Connected ω-limit sets of Cournot maps: periodic orbits, realization and almost every point*, arXiv:2610.27229, Conjecture 1.2 and Problem 1. That paper attributes the conjecture to A. Linero Bas and M. Muñoz Guillermo, Mathematics 9 (2021) 452, section 6.

**Statement.** I = [0,1]; F(x,y) = (f₂(y), f₁(x)) with f₁, f₂ : I → I continuous; ω_G(z) is the set of accumulation points of (Gⁿ(z)). For every such F and every z ∈ I², ω_F(z) is connected if and only if
(C1) π₁(ω_F(z)) and π₂(ω_F(z)) are connected, and (C2) ω_{F²}(z) ∩ ω_{F²}(F(z)) ≠ ∅.

**Verdict.** False. The "if" direction fails for f₁ = id and f₂ = the full tent map. The disproof is checked in Lean (`solution.lean`).

## The example

Let T(t) = 1 − |2t − 1| and F(x,y) = (T(y), x). Then F² = T × T.

**Coding.** Let σ be the shift on Σ = {0,1}^ℕ. For a ∈ Σ put b_n = a_0 + … + a_n mod 2 and x(a) = Σ b_n 2^{−n−1}. The map x : Σ → I is continuous. If a_0 = 0 then x(a) = x(σa)/2; if a_0 = 1 then x(a) = 1 − x(σa)/2 (in that case the digits b_1, b_2, … are the complements of those of σa). Hence

(1) T(x(a)) = x(σa).

The map x is onto: given binary digits b of a point, take a_0 = b_0 and a_{n+1} = b_n + b_{n+1} mod 2.

Let c(a) be the bitwise complement of a, let h(a) = (x(a), x(c(a))), A = h(Σ) and B = F(A). Since c commutes with σ, (1) gives F²∘h = h∘σ.

**The point.** Choose a* ∈ Σ whose shift orbit accumulates at every point of Σ (every finite word occurs in a* at arbitrarily late positions). Put z = h(a*).

**The ω-limit sets.** F^{2n}(z) = h(σⁿa*) and F^{2n+1}(z) = F(h(σⁿa*)). By continuity every point of A is in ω_{F²}(z) and every point of B is in ω_{F²}(F(z)). The orbit stays in A ∪ B, which is compact. So ω_{F²}(z) = A, ω_{F²}(F(z)) = B and ω_F(z) = A ∪ B.

**(C1) holds.** π₁(A) = x(Σ) = I. As F(x,y) = (T(y), x), also π₂(B) = π₁(A) = I. Both projections of A ∪ B equal I.

**(C2) holds.** x(0^∞) = 0 and x(1^∞) = 2/3, so (2/3, 0) = h(1^∞) ∈ A and (0, 2/3) = h(0^∞) ∈ A. Moreover F(0, 2/3) = (T(2/3), 0) = (2/3, 0), so (2/3, 0) ∈ A ∩ B.

**A ∪ B is not connected.** Let

U = {x < 9/32 and y < 13/32}, V = {x > 9/32 or y > 13/32}.

These are disjoint open sets.

*A ∪ B ⊂ U ∪ V.* The first four symbols of a confine x(a) and x(c(a)) to explicit intervals of length 1/16, by the recursion above. This puts A in 16 closed boxes and B in the 16 images. Each of the 32 boxes lies in U or in V. The check is exact: `verify.py`, and the lemma `sep_real` in Lean.

*Both sets are met.* (2/3, 0) ∈ A ∩ V. For a = 01^∞ we get h(a) = (1/3, 1), and F(1/3, 1) = (0, 1/3) ∈ B ∩ U.

So ω_F(z) is not connected although (C1) and (C2) hold. ∎

## Remark: the set is totally disconnected (not part of the Lean file)

x(a) = x(a') with a ≠ a' only when {a, a'} = {w010^∞, w110^∞}. Their complements end in 1^∞ and are not identified by x, so h is injective and A is a Cantor set. If F(h(a)) = F(h(a')) with a ≠ a', then x(a) = x(a'), so {a, a'} is a pair as above. Also x(σc(a)) = x(σc(a')), and since both sequences end in 1^∞ this forces σc(a) = σc(a'), i.e. w is empty. So B is a Cantor set with one pair of points identified, which is again compact and totally disconnected. A union of two closed zero-dimensional sets is zero-dimensional, so ω_F(z) is totally disconnected, while both its projections are all of I.

## Consistency with the known cases

The set has empty interior, so Theorem 1.1 of the paper does not apply. Both ω_T(x(a*)) and ω_T(x(c(a*))) equal I, which is infinite, so Theorem A does not apply. Theorem E concerns Lebesgue almost every point; z lies in the null set A.

## Lean

`solution.lean` proves `¬ Statement`, where `Statement` quantifies over all continuous f₁, f₂ : I → I and all z ∈ I × I. ω is defined by `MapClusterPt` along `atTop`, and "connected" is `IsConnected`. These sets are nonempty by compactness, so `IsConnected` and `IsPreconnected` agree here. The proof uses only the inclusions needed (A ⊂ ω_{F²}(z), B ⊂ ω_{F²}(F(z)), A ∪ B ⊂ ω_F(z) ⊂ A ∪ B). The checker reported PASS, id `own_arXiv_2610_27229_Conjecture_1_2_e6fe7ffc`, with axioms propext, Classical.choice and Quot.sound.

## Prior art and what remains uncertain

- The mathematics is machine-checked. The remaining risk is priority, and the wording of the 2021 source.
- The 2021 article was not opened. The conjecture is taken from its quotation in arXiv:2610.27229, which was read.
- Web searches and the tracker lookup found no earlier proof or counterexample. Zenodo, the Palomar registry and Semantic Scholar could not be reached, and part of the GitHub search was rate-limited.
- One GitHub issue names the paper (the-omega-institute/trureturing 26272). By its title it concerns Problem 2, the letter H; its text could not be opened.
- Not addressed: which condition should replace (C2), and which nowhere dense sets occur as ω-limit sets.

## References

- J. L. García Guirao, arXiv:2610.27229.
- A. Linero Bas and M. Muñoz Guillermo, *A full description of ω-limit sets of Cournot maps having non-empty interior and some economic applications*, Mathematics 9 (2021), no. 4, 452 (not opened).
