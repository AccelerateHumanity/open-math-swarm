import Mathlib

/-!
Draft (statements only, proofs missing) for arXiv:2502.12712, Conjecture 5.4,
core case `F = ℕ^s`. The full conjecture (arbitrary factorial `F` with `F_red`
finitely generated) reduces to this core case (see writeup.md, Section 2), using
`c_mon = sup (c_eq, c_adj)` and `c_adj ∈ {0,3}` (Cor. 5.3 of the paper).
What the write-up proves is `CoreEqCatenaryFinite 2` (and the easy case `s = 1`).
-/

namespace Swarm

/-- A nonempty upward-closed subset of `ℕ^s` not containing `0`; `{0} ∪ I` is then a
conductor submonoid of the free abelian monoid `ℕ^s`, and every conductor submonoid of
`ℕ^s` has this form. -/
def IsConductorIdeal {s : ℕ} (I : Set (Fin s → ℕ)) : Prop :=
  I.Nonempty ∧ (0 : Fin s → ℕ) ∉ I ∧ ∀ x ∈ I, ∀ y, x ≤ y → y ∈ I

/-- Atoms of `{0} ∪ I`: elements of `I` that are not a sum of two elements of `I`. -/
def IsAtom {s : ℕ} (I : Set (Fin s → ℕ)) (u : Fin s → ℕ) : Prop :=
  u ∈ I ∧ ¬ ∃ v ∈ I, ∃ w ∈ I, u = v + w

/-- `z` is a factorization of `a` of length `k` in `{0} ∪ I`. -/
def IsFact {s : ℕ} (I : Set (Fin s → ℕ)) (a : Fin s → ℕ) (k : ℕ)
    (z : Multiset (Fin s → ℕ)) : Prop :=
  (∀ u ∈ z, IsAtom I u) ∧ Multiset.card z = k ∧ z.sum = a

/-- The usual distance of factorizations: `max(|z / gcd(z,z')|, |z' / gcd(z,z')|)`. -/
def factDist {α : Type*} [DecidableEq α] (z z' : Multiset α) : ℕ :=
  max (Multiset.card (z - z')) (Multiset.card (z' - z))

/-- The equal catenary degree of `{0} ∪ I` is finite: there is `N` such that any two
factorizations of the same element and the same length are joined by a chain of
factorizations of that element and that length with consecutive distances `≤ N`. -/
def EqCatenaryFinite {s : ℕ} (I : Set (Fin s → ℕ)) : Prop :=
  ∃ N : ℕ, ∀ (a : Fin s → ℕ) (k : ℕ) (z z' : Multiset (Fin s → ℕ)),
    IsFact I a k z → IsFact I a k z' →
    ∃ c : List (Multiset (Fin s → ℕ)),
      c.head? = some z ∧ c.getLast? = some z' ∧ (∀ w ∈ c, IsFact I a k w) ∧
      c.IsChain (fun x y => factDist x y ≤ N)

/-- Core case of Conjecture 5.4 of arXiv:2502.12712 in rank `s`. -/
def CoreEqCatenaryFinite (s : ℕ) : Prop :=
  ∀ I : Set (Fin s → ℕ), IsConductorIdeal I → EqCatenaryFinite I

/-- The rank-2 case proved in writeup.md (proof not yet formalized). -/
def Statement : Prop := CoreEqCatenaryFinite 2

theorem solution : Statement := by
  sorry

end Swarm
