import Mathlib

namespace Swarm

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal reflection of `E` that sends `r` to `-r`. -/
noncomputable def refl (r : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ r)ᗮ.reflection

/-- The set of reflections contained in the group `W`. -/
def reflections (W : Subgroup (E ≃ₗᵢ[ℝ] E)) : Set (E ≃ₗᵢ[ℝ] E) :=
  {t | t ∈ W ∧ ∃ r : E, r ≠ 0 ∧ t = refl r}

/-- `Δ` is a system of simple roots of `W`: a basis of `E` whose reflections generate `W`, such that
every vector whose reflection lies in `W` has coordinates of constant sign. -/
def IsSimpleSystem {n : ℕ} (W : Subgroup (E ≃ₗᵢ[ℝ] E)) (Δ : Module.Basis (Fin n) ℝ E) : Prop :=
  W = Subgroup.closure (Set.range fun i => refl (Δ i)) ∧
  ∀ r : E, r ≠ 0 → refl r ∈ W → (∀ i, 0 ≤ Δ.repr r i) ∨ (∀ i, Δ.repr r i ≤ 0)

/-- `c` is a standard Coxeter element: the product of all simple reflections, in some order. -/
def IsStandardCoxeter {n : ℕ} (Δ : Module.Basis (Fin n) ℝ E) (c : E ≃ₗᵢ[ℝ] E) : Prop :=
  ∃ l : List (Fin n), l.Nodup ∧ (∀ i, i ∈ l) ∧ c = (l.map fun i => refl (Δ i)).prod

/-- Reflection length in `W`. -/
noncomputable def refLength (W : Subgroup (E ≃ₗᵢ[ℝ] E)) (w : E ≃ₗᵢ[ℝ] E) : ℕ :=
  sInf {k | ∃ l : List (E ≃ₗᵢ[ℝ] E), l.length = k ∧ (∀ t ∈ l, t ∈ reflections W) ∧ l.prod = w}

/-- The noncrossing partitions of `W` with respect to `c`. -/
def NC (W : Subgroup (E ≃ₗᵢ[ℝ] E)) (c : E ≃ₗᵢ[ℝ] E) : Set (E ≃ₗᵢ[ℝ] E) :=
  {p | p ∈ W ∧ refLength W p + refLength W (p⁻¹ * c) = refLength W c}

/-- The underlying set of the coset `w W_p`, where `W_p` is the group of the elements of `W` that fix
every fixed point of `p`. -/
def coset (W : Subgroup (E ≃ₗᵢ[ℝ] E)) (w p : E ≃ₗᵢ[ℝ] E) : Set (E ≃ₗᵢ[ℝ] E) :=
  {g | ∃ u ∈ W, (∀ x : E, p x = x → u x = x) ∧ g = w * u}

/-- Conjecture 2.12 of T. Douvropoulos and M. Josuat-Vergès, Cluster parking functions,
arXiv:2402.03052: for a finite real reflection group `W` and a standard Coxeter element `c`, the cosets
`w W_p` with `p` noncrossing have the Helly property. -/
def Statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (W : Subgroup (E ≃ₗᵢ[ℝ] E)) (Δ : Module.Basis (Fin n) ℝ E) (c : E ≃ₗᵢ[ℝ] E),
    Finite W → IsSimpleSystem W Δ → IsStandardCoxeter Δ c →
    ∀ (k : ℕ), 3 ≤ k → ∀ w p : Fin k → (E ≃ₗᵢ[ℝ] E), (∀ i, w i ∈ W) → (∀ i, p i ∈ NC W c) →
      (∀ i j, i < j → (coset W (w i) (p i) ∩ coset W (w j) (p j)).Nonempty) →
      (⋂ i, coset W (w i) (p i)).Nonempty

/-- The counting step used in types A, B and D: if `A₃ ⊆ A₁ ∪ A₂`, `A₁ ∩ A₂ ⊆ A₃`, and the `Cᵢ` have the
same sizes and pairwise intersection sizes as the `Aᵢ`, then `C₁ ∩ C₂ ⊆ C₃`. -/
theorem counting_step {α β : Type} [DecidableEq α] [DecidableEq β]
    (A₁ A₂ A₃ : Finset α) (C₁ C₂ C₃ : Finset β)
    (hU : A₃ ⊆ A₁ ∪ A₂) (hI : A₁ ∩ A₂ ⊆ A₃) (h₃ : C₃.card = A₃.card)
    (h12 : (C₁ ∩ C₂).card = (A₁ ∩ A₂).card) (h31 : (C₃ ∩ C₁).card = (A₃ ∩ A₁).card)
    (h32 : (C₃ ∩ C₂).card = (A₃ ∩ A₂).card) : C₁ ∩ C₂ ⊆ C₃ := by
  have a := Finset.card_union_add_card_inter (A₃ ∩ A₁) (A₃ ∩ A₂)
  have b := Finset.card_union_add_card_inter (C₃ ∩ C₁) (C₃ ∩ C₂)
  have a1 : (A₃ ∩ A₁) ∪ (A₃ ∩ A₂) = A₃ := by
    rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr hU
  have a2 : (A₃ ∩ A₁) ∩ (A₃ ∩ A₂) = A₁ ∩ A₂ := by
    ext x; have := @hI x; simp only [Finset.mem_inter] at *; tauto
  have b1 : ((C₃ ∩ C₁) ∪ (C₃ ∩ C₂)).card ≤ C₃.card := by
    apply Finset.card_le_card; intro x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
  have b2 : (C₃ ∩ C₁) ∩ (C₃ ∩ C₂) = (C₁ ∩ C₂) ∩ C₃ := by
    ext x; simp only [Finset.mem_inter]; tauto
  rw [a1, a2] at a
  rw [b2] at b
  have h : (C₁ ∩ C₂) ∩ C₃ = C₁ ∩ C₂ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact Finset.inter_eq_left.mp h

/-- DRAFT: not proved in Lean. The paper proof uses the classification of finite reflection groups and a
computer check for the exceptional types; see writeup.md. -/
theorem solution : Statement := by
  sorry

end Swarm
