import Mathlib

/- DRAFT: the statement and the elementary lemmas compile; `solution` still depends on the
lemmas marked `sorry`. The complete argument is in writeup.md, whose labels are used here. -/

namespace Swarm

open CategoryTheory

/-- The set of irreducible complex characters of `G`: characters of simple finite-dimensional
complex representations (isomorphic representations have the same character, and over `ℂ`
non-isomorphic ones have different characters). -/
def irrChars (G : Type) [Group G] : Set (G → ℂ) :=
  {χ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ}

/-- `s(G)`: the sum of all entries of the complex character table (rows: irreducible characters,
columns: conjugacy classes; a character is constant on classes, so any representative serves). -/
noncomputable def tableSum (G : Type) [Group G] : ℂ :=
  ∑ᶠ χ ∈ irrChars G, ∑ᶠ C : ConjClasses G, χ (Quotient.out C)

/-- `Γ_e(G)`: the sum of the degrees of the irreducible characters. -/
noncomputable def degreeSum (G : Type) [Group G] : ℂ :=
  ∑ᶠ χ ∈ irrChars G, χ 1

/-- Property S: `s(G) ≤ 2 Γ_e(G)`. Both sums are (real) integers, so real parts are compared. -/
def PropertyS (G : Type) [Group G] : Prop :=
  (tableSum G).re ≤ 2 * (degreeSum G).re

/-- Conjecture 1.3 of Ayyer, Dey and Paul, arXiv:2406.06036:
Property S holds for all alternating groups. -/
def Statement : Prop := ∀ n : ℕ, PropertyS (alternatingGroup (Fin n))

/-- `t n`: the number of `x` in `S_n` with `x ^ 2 = 1` (recurrence form). -/
def t : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => t (n + 1) + (n + 1) * t n

lemma t_pos : ∀ n, 0 < t n
  | 0 => by simp [t]
  | 1 => by simp [t]
  | n + 2 => by have := t_pos (n + 1); simp only [t]; omega

lemma t_le_succ : ∀ n, t n ≤ t (n + 1)
  | 0 => by simp [t]
  | n + 1 => by simp only [t]; omega

lemma t_mono : Monotone t := monotone_nat_of_le_succ t_le_succ

/-- `(m+2) t_m ≤ t_{m+2}`. -/
lemma t_two_step (m : ℕ) : (m + 2) * t m ≤ t (m + 2) := by
  have := t_le_succ m
  simp only [t]; nlinarith

/-- Used in (D): `(k+j) t_k ≤ t_{k+j}` for `j ≥ 2`. -/
lemma t_jump (k j : ℕ) (hj : 2 ≤ j) : (k + j) * t k ≤ t (k + j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 := t_two_step (k + i)
  have h2 : t k ≤ t (k + i) := t_mono (by omega)
  have h3 : k + (2 + i) = k + i + 2 := by omega
  rw [h3]
  exact (Nat.mul_le_mul_left _ h2).trans h1

/-- Finiteness of the set of irreducible characters, so that the sums above are honest. -/
lemma irrChars_finite (G : Type) [Group G] [Fintype G] : (irrChars G).Finite := by
  classical
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have key : ∀ χ ∈ irrChars G, ∀ ψ ∈ irrChars G,
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g * ψ g⁻¹ = if χ = ψ then 1 else 0 := by
    rintro _ ⟨V, hV, rfl⟩ _ ⟨W, hW, rfl⟩
    have := hV
    have := hW
    have h := FDRep.char_orthonormal V W
    have hVV := FDRep.char_orthonormal V V
    rw [ite_eq_left ⟨Iso.refl _⟩] at hVV
    by_cases hc : V.character = W.character
    · rw [ite_eq_left hc, ← hc]; exact hVV
    · rw [ite_eq_right hc, h, ite_eq_right]
      rintro ⟨i⟩
      exact hc (FDRep.char_iso i)
  have li : LinearIndependent ℂ (fun χ : irrChars G => (χ : G → ℂ)) := by
    rw [linearIndependent_iff']
    intro s c hc ψ hψ
    have h1 : ∑ χ ∈ s, c χ * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, χ.1 g * ψ.1 g⁻¹) = 0 := by
      have h2 : ∀ g : G, ∑ χ ∈ s, c χ * χ.1 g = 0 := fun g => by
        simpa using congrFun hc g
      calc _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, (∑ χ ∈ s, c χ * χ.1 g) * ψ.1 g⁻¹ := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun χ _ => by ring
        _ = 0 := by simp [h2]
    rw [Finset.sum_eq_single ψ] at h1
    · rw [key _ ψ.2 _ ψ.2] at h1; simpa using h1
    · intro χ _ hne
      rw [key _ χ.2 _ ψ.2, ite_eq_right (fun h => hne (Subtype.ext h)), mul_zero]
    · intro h; exact absurd hψ h
  exact Set.finite_coe_iff.mp li.finite

/-- (R), (C), (D), (A), (B) of the write-up. Remaining work: column orthogonality, restriction
from `S_n` to `A_n`, column sums of `S_n` as numbers of square roots, and the estimates. -/
theorem solution : Statement := by
  sorry

end Swarm
