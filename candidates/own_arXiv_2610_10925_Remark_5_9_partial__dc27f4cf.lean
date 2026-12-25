import Mathlib

namespace Swarm

open Matrix

/-! ### Part B: representations with prescribed traces and Nielsen moves -/

/-- The triangle group `Δ(p,q,r) = ⟨x, y ∣ x^p = y^q = (xy)^r = 1⟩`. -/
abbrev TriangleGroup (p q r : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ p, FreeGroup.of 1 ^ q,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ r} : Set (FreeGroup (Fin 2)))

/-- The action of `SL₂(ℝ)` on the real projective line `ℝ ∪ {∞}` by Möbius maps. -/
noncomputable def mob : SpecialLinearGroup (Fin 2) ℝ →* Equiv.Perm (OnePoint ℝ) :=
  (MulAction.toPermHom (GL (Fin 2) ℝ) (OnePoint ℝ)).comp SpecialLinearGroup.toGL

lemma mob_apply (g : SpecialLinearGroup (Fin 2) ℝ) (x : ℝ) (h : g 1 0 * x + g 1 1 ≠ 0) :
    mob g (x : OnePoint ℝ) =
      (((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1) : ℝ) : OnePoint ℝ) := by
  have h1 : mob g (x : OnePoint ℝ) = (SpecialLinearGroup.toGL g) • (x : OnePoint ℝ) := rfl
  rw [h1, OnePoint.smul_some_eq_ite]
  exact if_neg h

lemma mob_neg (g : SpecialLinearGroup (Fin 2) ℝ) : mob (-g) = mob g := by
  have h : SpecialLinearGroup.toGL (-g) = -SpecialLinearGroup.toGL g := Units.ext rfl
  refine Equiv.ext fun x => ?_
  have h1 : mob (-g) x = (SpecialLinearGroup.toGL (-g)) • x := rfl
  have h2 : mob g x = (SpecialLinearGroup.toGL g) • x := rfl
  rw [h1, h2, h, OnePoint.neg_smul]

lemma mob_neg_one : mob (-1) = 1 := by rw [mob_neg, map_one]

/-- The trace of an element of `SL₂(ℝ)`. -/
def tr (g : SpecialLinearGroup (Fin 2) ℝ) : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ).trace

lemma tr_eq (g : SpecialLinearGroup (Fin 2) ℝ) : tr g = g 0 0 + g 1 1 := by
  simp [tr, Matrix.trace_fin_two]

lemma tr_neg (g : SpecialLinearGroup (Fin 2) ℝ) : tr (-g) = -tr g := by
  simp [tr]

lemma tr_mul_comm (g h : SpecialLinearGroup (Fin 2) ℝ) : tr (g * h) = tr (h * g) := by
  simp only [tr, SpecialLinearGroup.coe_mul]
  exact Matrix.trace_mul_comm _ _

lemma tr_inv (g : SpecialLinearGroup (Fin 2) ℝ) : tr g⁻¹ = tr g := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  simp [tr, Matrix.trace_fin_two]
  ring

/-- The basic trace identity `tr(g⁻¹h) + tr(gh) = tr(g) tr(h)`. -/
lemma tr_inv_mul (g h : SpecialLinearGroup (Fin 2) ℝ) : tr (g⁻¹ * h) = tr g * tr h - tr (g * h) := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  simp [tr, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma tr_mul_inv (g h : SpecialLinearGroup (Fin 2) ℝ) : tr (g * h⁻¹) = tr g * tr h - tr (g * h) := by
  rw [tr_mul_comm, tr_inv_mul, tr_mul_comm h g]
  ring

/-- An element of `SL₂(ℝ)` of trace `2 cos(π/n)` has `n`-th power `-1`. -/
lemma pow_eq_neg_one {n : ℕ} (hn : 2 ≤ n) (g : SpecialLinearGroup (Fin 2) ℝ)
    (ht : tr g = 2 * Real.cos (Real.pi / n)) : g ^ n = -1 := by
  set θ := Real.pi / n with hθ
  set G : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) with hG
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.det_coe
  have htr : G 0 0 + G 1 1 = 2 * Real.cos θ := by
    rw [← ht, tr_eq]
  have hsq : G * G = (2 * Real.cos θ) • G - 1 := by
    rw [← htr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | linear_combination -hdet
        | ring1
  have key : ∀ m : ℕ, Real.sin θ • G ^ m =
      Real.sin (m * θ) • G - Real.sin (m * θ - θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : Real.sin (((m + 1 : ℕ) : ℝ) * θ)
          = Real.sin (m * θ) * (2 * Real.cos θ) - Real.sin (m * θ - θ) := by
        have h0 : ((m + 1 : ℕ) : ℝ) * θ = m * θ + θ := by push_cast; ring
        rw [h0, Real.sin_add, Real.sin_sub]
        ring
      have h2 : ((m + 1 : ℕ) : ℝ) * θ - θ = m * θ := by push_cast; ring
      rw [h1, h2, pow_succ, ← smul_mul_assoc, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, hsq,
        one_mul, smul_sub, smul_smul, sub_smul]
      abel
  have hθπ : (n : ℝ) * θ = Real.pi := by
    rw [hθ]
    field_simp
  have hθ0 : 0 < θ := div_pos Real.pi_pos hn0
  have hθ1 : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ hn0]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hfin := key n
  rw [hθπ, Real.sin_pi, Real.sin_pi_sub, zero_smul, zero_sub, ← smul_neg] at hfin
  have hG' : G ^ n = -1 := smul_right_injective _ hs.ne' hfin
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
  exact hG'

/-- `Reach Γ α β γ`: some generating pair `(u, v)` of `Γ` has the property that any two elements
`U, V` of `SL₂(ℝ)` with `tr U = α`, `tr V = β`, `tr UV = γ` define a homomorphism
from `Γ` to the group of Möbius maps, `u ↦ U`, `v ↦ V`. -/
def Reach (Γ : Type*) [Group Γ] (α β γ : ℝ) : Prop :=
  ∃ u v : Γ, Subgroup.closure ({u, v} : Set Γ) = ⊤ ∧
    ∀ U V : SpecialLinearGroup (Fin 2) ℝ, tr U = α → tr V = β → tr (U * V) = γ →
      ∃ ρ : Γ →* Equiv.Perm (OnePoint ℝ), ρ u = mob U ∧ ρ v = mob V

section Moves

variable {Γ : Type*} [Group Γ] {α β γ : ℝ}

lemma Reach.swap (h : Reach Γ α β γ) : Reach Γ β α γ := by
  obtain ⟨u, v, hc, h⟩ := h
  refine ⟨v, u, by rw [Set.pair_comm, hc], fun U V hU hV hUV => ?_⟩
  obtain ⟨ρ, h1, h2⟩ := h V U hV hU (by rw [tr_mul_comm, hUV])
  exact ⟨ρ, h2, h1⟩

/-- The Nielsen move `(u, v) ↦ (u, uv)`. -/
lemma Reach.mul (h : Reach Γ α β γ) : Reach Γ α γ (α * γ - β) := by
  obtain ⟨u, v, hc, h⟩ := h
  refine ⟨u, u * v, ?_, fun U V hU hV hUV => ?_⟩
  · rw [eq_top_iff, ← hc, Subgroup.closure_le]
    have hu : u ∈ Subgroup.closure ({u, u * v} : Set Γ) := Subgroup.subset_closure (by simp)
    have huv : u * v ∈ Subgroup.closure ({u, u * v} : Set Γ) := Subgroup.subset_closure (by simp)
    intro z hz
    rcases hz with rfl | hz
    · exact hu
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      have h3 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) huv
      rwa [inv_mul_cancel_left] at h3
  · obtain ⟨ρ, h1, h2⟩ := h U (U⁻¹ * V) hU (by rw [tr_inv_mul, hU, hV, hUV]; ring)
      (by rw [mul_inv_cancel_left, hV])
    exact ⟨ρ, h1, by rw [map_mul, h1, h2, ← map_mul, mul_inv_cancel_left]⟩

/-- The Nielsen move `(u, v) ↦ (u, v⁻¹)`. -/
lemma Reach.inv (h : Reach Γ α β γ) : Reach Γ α β (α * β - γ) := by
  obtain ⟨u, v, hc, h⟩ := h
  refine ⟨u, v⁻¹, ?_, fun U V hU hV hUV => ?_⟩
  · rw [eq_top_iff, ← hc, Subgroup.closure_le]
    have hu : u ∈ Subgroup.closure ({u, v⁻¹} : Set Γ) := Subgroup.subset_closure (by simp)
    have huv : v⁻¹ ∈ Subgroup.closure ({u, v⁻¹} : Set Γ) := Subgroup.subset_closure (by simp)
    intro z hz
    rcases hz with rfl | hz
    · exact hu
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact (Subgroup.inv_mem_iff _).1 huv
  · obtain ⟨ρ, h1, h2⟩ := h U V⁻¹ hU (by rw [tr_inv, hV])
      (by rw [tr_mul_inv, hU, hV, hUV]; ring)
    exact ⟨ρ, h1, by rw [map_inv, h2, ← map_inv, inv_inv]⟩

/-- Changing the sign of a lift. -/
lemma Reach.neg (h : Reach Γ α β γ) : Reach Γ (-α) β (-γ) := by
  obtain ⟨u, v, hc, h⟩ := h
  refine ⟨u, v, hc, fun U V hU hV hUV => ?_⟩
  obtain ⟨ρ, h1, h2⟩ := h (-U) V (by rw [tr_neg, hU, neg_neg]) hV
    (by rw [neg_mul, tr_neg, hUV, neg_neg])
  exact ⟨ρ, by rw [h1, mob_neg], h2⟩

/-- For a "triangle" triple, the last two parameters can be exchanged. -/
lemma Reach.rot {a b c : ℝ} (h : Reach Γ a b (-c)) : Reach Γ a c (-b) := by
  have h1 := h.mul.inv.swap.neg.swap
  convert h1 using 1 <;> ring

/-- From a "triangle" triple `(a, b, c)` to the triple used to start the growth. -/
lemma Reach.start {a b c : ℝ} (h : Reach Γ a b (-c)) :
    Reach Γ (c * (b * c + a) - b) c (b * c + a) := by
  have h1 : Reach Γ c b (b * c + a) := by
    have h2 := h.swap.mul.swap.neg
    convert h2 using 1 <;> ring
  have h3 := h1.mul.mul.inv.swap
  convert h3 using 1
  ring

/-- Growth of the traces under the moves `(u, v) ↦ (u, uv)`. -/
lemma Reach.grow (h : Reach Γ α β γ) (hα : 2 < α) (hβ : 0 < β) (hβγ : β ≤ γ) (n : ℕ) :
    ∃ β' γ' : ℝ, Reach Γ α β' γ' ∧ 0 < β' ∧ β' ≤ γ' ∧ (α - 1) ^ n * β ≤ γ' ∧
      α ^ 2 + β' ^ 2 + γ' ^ 2 - α * β' * γ' = α ^ 2 + β ^ 2 + γ ^ 2 - α * β * γ := by
  induction n with
  | zero => exact ⟨β, γ, h, hβ, hβγ, by simpa using hβγ, rfl⟩
  | succ n ih =>
    obtain ⟨β', γ', h1, h2, h3, h4, h5⟩ := ih
    have h6 : (α - 1) * γ' ≤ α * γ' - β' := by linarith
    refine ⟨γ', α * γ' - β', h1.mul, by linarith, by nlinarith, ?_, ?_⟩
    · calc (α - 1) ^ (n + 1) * β = (α - 1) * ((α - 1) ^ n * β) := by ring
        _ ≤ (α - 1) * γ' := mul_le_mul_of_nonneg_left h4 (by linarith)
        _ ≤ α * γ' - β' := h6
    · rw [← h5]
      ring

/-- A generating pair with arbitrarily large first trace and the same commutator trace. -/
lemma Reach.large (h : Reach Γ α β γ) (hα : 2 < α) (hβ : 0 < β) (hβγ : β ≤ γ) (K : ℝ) :
    ∃ A B C : ℝ, Reach Γ A B C ∧ K ≤ A ∧ 0 < B ∧ 0 < C ∧
      A ^ 2 + B ^ 2 + C ^ 2 - A * B * C = α ^ 2 + β ^ 2 + γ ^ 2 - α * β * γ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / β) (show 1 < α - 1 by linarith)
  obtain ⟨β', γ', h1, h2, h3, h4, h5⟩ := h.grow hα hβ hβγ n
  refine ⟨γ', α, β', ?_, ?_, by linarith, h2, ?_⟩
  · have h6 := h1.mul.swap.inv
    convert h6 using 1
    ring
  · have h7 : K < (α - 1) ^ n * β := (div_lt_iff₀ hβ).1 hn
    linarith
  · rw [← h5]
    ring

end Moves

/-- The standard generating pair of the triangle group. -/
lemma reach_triangle {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    Reach (TriangleGroup p q r) (2 * Real.cos (Real.pi / p)) (2 * Real.cos (Real.pi / q))
      (-(2 * Real.cos (Real.pi / r))) := by
  refine ⟨PresentedGroup.of 0, PresentedGroup.of 1, ?_, fun U V hU hV hUV => ?_⟩
  · rw [← PresentedGroup.closure_range_of]
    congr 1
    ext z
    simp [Fin.exists_fin_two, eq_comm]
  · have h1 : mob U ^ p = 1 := by rw [← map_pow, pow_eq_neg_one hp U hU, mob_neg_one]
    have h2 : mob V ^ q = 1 := by rw [← map_pow, pow_eq_neg_one hq V hV, mob_neg_one]
    have h3 : (mob U * mob V) ^ r = 1 := by
      rw [← map_mul, ← mob_neg, ← map_pow,
        pow_eq_neg_one hr (-(U * V)) (by rw [tr_neg, hUV, neg_neg]), mob_neg_one]
    refine ⟨PresentedGroup.toGroup (f := ![mob U, mob V]) ?_, ?_, ?_⟩
    · intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · simp [h1]
      · simp [h2]
      · simp [h3]
    · rw [PresentedGroup.toGroup.of]
      rfl
    · rw [PresentedGroup.toGroup.of]
      rfl

end Swarm

/-- Probe only: this stub is deliberately false, so that a partial file can never be accepted. -/
def Statement : Prop := False
namespace Swarm
def Statement' : Prop := False
theorem solution : Statement' := by exact PROBE_END
end Swarm
