import Mathlib

namespace Swarm

universe u

/-- A semi-Heyting algebra (Sankappanavar; arXiv:2511.22127, Section 1.3): a lattice with least
element `0` (written `⊥`) and greatest element `1` (written `⊤`), together with a binary operation
`→` (written `imp`) satisfying the identities (SH2), (SH3) and (SH4). -/
class SemiHeyting (A : Type u) extends Lattice A, BoundedOrder A where
  /-- The implication `x → y`. -/
  imp : A → A → A
  /-- (SH2): `x ∧ (x → y) = x ∧ y`. -/
  sh2 : ∀ x y : A, x ⊓ imp x y = x ⊓ y
  /-- (SH3): `x ∧ (y → z) = x ∧ ((x ∧ y) → (x ∧ z))`. -/
  sh3 : ∀ x y z : A, x ⊓ imp y z = x ⊓ imp (x ⊓ y) (x ⊓ z)
  /-- (SH4): `x → x = 1`. -/
  sh4 : ∀ x : A, imp x x = ⊤

open SemiHeyting

/-- The operation `x* := x → 0` of a semi-Heyting algebra. -/
def star {A : Type u} [SemiHeyting A] (x : A) : A := imp x ⊥

/-- The identity (AT1), Aristotle's first thesis: `(x* → x)* = 1` for all `x`. -/
def AT1 (A : Type u) [SemiHeyting A] : Prop := ∀ x : A, star (imp (star x) x) = ⊤

/-- The conjecture after Theorem 8.1 of J. M. Cornejo and H. P. Sankappanavar, "Connexive logics
and connexive semi-Heyting algebras", arXiv:2511.22127: every semi-Heyting algebra satisfying
(AT1) satisfies the identity `x* → y* = y* → x*`. -/
def Statement : Prop :=
  ∀ (A : Type u) [SemiHeyting A], AT1 A → ∀ x y : A, imp (star x) (star y) = imp (star y) (star x)

section
variable {A : Type u} [SemiHeyting A]

/-- `x ∧ x* = 0`. -/
lemma inf_star (x : A) : x ⊓ star x = ⊥ := by
  unfold star; rw [sh2, inf_bot_eq]

/-- `x*` is the pseudocomplement of `x`. -/
lemma le_star {u x : A} (h : u ⊓ x = ⊥) : u ≤ star x := by
  have h1 := sh3 u x ⊥
  rw [h, inf_bot_eq, sh4, inf_top_eq] at h1
  exact inf_eq_left.mp h1

/-- Elements of the form `x*` are regular. -/
lemma star_star_star_le (x : A) : star (star (star x)) ≤ star x := by
  apply le_star
  have h : x ≤ star (star x) := le_star (inf_star x)
  have h2 : star (star (star x)) ⊓ star (star x) = ⊥ := by rw [inf_comm]; exact inf_star _
  exact le_bot_iff.mp ((inf_le_inf_left _ h).trans h2.le)

/-- (AT1) implies `0 → 1 = 0`. -/
lemma imp_bot_top (h : AT1 A) : imp (⊥ : A) ⊤ = ⊥ := by
  have h0 : star (⊤ : A) = ⊥ := by have := inf_star (⊤ : A); rwa [top_inf_eq] at this
  have h1 := h ⊤
  rw [h0] at h1
  have h2 := inf_star (imp (⊥ : A) ⊤)
  rwa [h1, inf_top_eq] at h2

/-- One inequality of the conjecture. -/
lemma imp_le (h : AT1 A) (x y : A) : imp (star x) (star y) ≤ imp (star y) (star x) := by
  have key : star y ⊓ imp (star x) (star y) ≤ star x := by
    refine le_trans (le_star ?_) (star_star_star_le x)
    generalize star y = b
    have hab : star x ⊓ star (star x) = ⊥ := inf_star _
    generalize star (star x) = d at *
    generalize star x = a at *
    have e1 : (b ⊓ d) ⊓ a = ⊥ := by rw [inf_assoc, inf_comm d a, hab, inf_bot_eq]
    have e2 : (b ⊓ d) ⊓ b = b ⊓ d := inf_eq_left.mpr inf_le_left
    have e3 : (b ⊓ d) ⊓ imp a b = ⊥ := by
      have s := sh3 (b ⊓ d) ⊥ ⊤
      rw [imp_bot_top h, inf_bot_eq, inf_top_eq] at s
      rw [sh3, e1, e2, ← s]
    rw [inf_right_comm]; exact e3
  generalize star y = b at *
  generalize star x = a at *
  have ha : a ⊓ imp a b = a ⊓ b := sh2 a b
  have h1 : imp a b ⊓ b = imp a b ⊓ a := by
    apply le_antisymm
    · exact le_inf inf_le_left (by rw [inf_comm]; exact key)
    · refine le_inf inf_le_left ?_
      rw [inf_comm, ha]; exact inf_le_right
  have h2 := sh3 (imp a b) b a
  rw [h1, sh4, inf_top_eq] at h2
  exact inf_eq_left.mp h2

end

theorem solution : Statement.{u} := by
  intro A _ h x y
  exact le_antisymm (imp_le h x y) (imp_le h y x)

end Swarm
