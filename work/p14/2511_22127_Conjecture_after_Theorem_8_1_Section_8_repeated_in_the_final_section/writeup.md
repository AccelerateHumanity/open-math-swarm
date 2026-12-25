# Weak commutativity x* → y* = y* → x* from (AT1) in all semi-Heyting algebras

**Source.** J. M. Cornejo, H. P. Sankappanavar, *Connexive logics and connexive semi-Heyting algebras*, arXiv:2511.22127v1, conjecture after Theorem 8.1 (Section 8), repeated in the final section.

**Definitions.** A semi-Heyting algebra is (A, ∨, ∧, →, 0, 1) with
(SH1) (A, ∨, ∧, 0, 1) a lattice with 0 and 1; (SH2) x ∧ (x → y) = x ∧ y; (SH3) x ∧ (y → z) = x ∧ ((x ∧ y) → (x ∧ z)); (SH4) x → x = 1. Put x* := x → 0. (AT1) is the identity (x* → x)* = 1.

**Conjecture.** If a semi-Heyting algebra A satisfies (AT1), then A satisfies x* → y* = y* → x*.

**Verdict: true.** The paper proves it under the extra identity x* ∨ x** = 1 (Theorem 8.1), and proves the converse in general (Theorem 8.3). So (AT1) and the identity are equivalent in all semi-Heyting algebras.

## Proof

1. *x\* is the pseudocomplement of x.* x ∧ x* = x ∧ 0 = 0 by (SH2). If u ∧ x = 0, then by (SH3) and (SH4) u ∧ x* = u ∧ ((u ∧ x) → 0) = u ∧ (0 → 0) = u, so u ≤ x*. Consequently x ≤ x** and x*** = x*.
2. *0 → 1 = 0* (also in the paper). 1* = 1 ∧ 1* = 0. (AT1) at x = 1 gives (0 → 1)* = 1, so 0 → 1 = (0 → 1) ∧ (0 → 1)* = 0.
3. Let a = x*, b = y*, c = a → b. *Claim: b ∧ c ≤ a.* Put u = b ∧ a*. Then u ∧ a = 0 and u ∧ b = u, so by (SH3) u ∧ c = u ∧ (0 → u). Also by (SH3) and step 2, u ∧ (0 → u) = u ∧ ((u ∧ 0) → (u ∧ 1)) = u ∧ (0 → 1) = 0. Hence (b ∧ c) ∧ a* = 0, and b ∧ c ≤ a** = a by step 1.
4. *c ∧ b = c ∧ a.* By step 3, c ∧ b ≤ c ∧ a. By (SH2), c ∧ a = a ∧ b ≤ b, so c ∧ a ≤ c ∧ b.
5. By (SH3), step 4 and (SH4), c ∧ (b → a) = c ∧ ((c ∧ b) → (c ∧ a)) = c ∧ 1 = c. So a → b ≤ b → a. Exchanging x and y gives equality. ∎

Regularity is used only for a in one direction and for b in the other.

## Checks

- `solution.lean` contains the statement and this proof in Lean 4 with Mathlib.
- `enumerate.py` lists every semi-Heyting operation on seven distributive lattices with at most 6 elements, including the non-Stone lattice 2x2 with a new top. The counts 2, 10, 160 on chains of 2, 3, 4 elements agree with those quoted in the paper. There are 22 algebras with (AT1), and none violates the identity. The hypothesis is thus not vacuous, also outside the Stone case (2 algebras there).

## Prior art and what remains uncertain

Web searches and our trackers showed no earlier solution. Not searched: Zenodo, the Palomar registry, Semantic Scholar citations (hosts blocked). The GitHub issue search by arXiv number gave no answer (rate limit); the content search "connexive semi-Heyting" there returned nothing. The argument is short, so an unrecorded earlier proof is possible.

The proof idea was sketched by the scouting agent of this project; it was checked, completed and formalized here.

## Reference

J. M. Cornejo, H. P. Sankappanavar, arXiv:2511.22127v1 (27 Nov 2025).
