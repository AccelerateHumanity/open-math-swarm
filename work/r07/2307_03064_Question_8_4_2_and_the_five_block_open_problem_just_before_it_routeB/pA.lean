import Mathlib
namespace Swarm
open Matrix Finset Filter Topology

/-! ### Linear algebra lemma -/
section LemB
variable {S V : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

lemma overlap (J : V →ₗ[ℂ] S) (m : S →ₗ[ℂ] V) (Φs Ds : S →ₗ[ℂ] S) (Φ D' : V →ₗ[ℂ] V)
    (hΦs : Φs.IsSymmetric) (hDs : Ds.IsSymmetric) (hΦ : Φ.IsSymmetric)
    (hc : Φs ∘ₗ Ds = Ds ∘ₗ Φs) (hm : m ∘ₗ Φs = Φ ∘ₗ m) (hJ : Ds ∘ₗ J = J ∘ₗ D')
    (hmJ : m ∘ₗ J = LinearMap.id) (δ : ℝ)
    (hpos : ∀ s, δ * ‖s‖ ^ 2 ≤ (inner ℂ s (Φs s + Ds s)).re)
    (α β : ℝ) (y z : V) (hy : D' y = (α : ℂ) • y) (hz : Φ z = (β : ℂ) • z)
    (hyz : inner ℂ z y ≠ 0) : δ ≤ α + β := by
  by_contra hlt
  push Not at hlt
  set w := LinearMap.adjoint m z with hw
  have hwe : Φs w = (β : ℂ) • w := by
    apply ext_inner_right ℂ
    intro s
    have h1 : m (Φs s) = Φ (m s) := LinearMap.congr_fun hm s
    rw [hΦs, hw, LinearMap.adjoint_inner_left, h1, ← hΦ, hz, inner_smul_left, inner_smul_left,
      LinearMap.adjoint_inner_left]
  let K : Submodule ℂ S := LinearMap.ker (Φs - (β : ℂ) • LinearMap.id)
  have hK : ∀ s, s ∈ K ↔ Φs s = (β : ℂ) • s := by
    intro s; simp [K, sub_eq_zero]
  let G : S →ₗ[ℂ] S := Ds - (α : ℂ) • LinearMap.id
  have hG : ∀ s ∈ K, G s ∈ K := by
    intro s hs
    rw [hK] at hs ⊢
    have h1 : Φs (Ds s) = Ds (Φs s) := LinearMap.congr_fun hc s
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
      h1, hs, smul_sub]
    rw [smul_comm]
  have hinj : Function.Injective (G.restrict hG) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h1 : Ds (s : S) = (α : ℂ) • (s : S) := by
      have := congrArg Subtype.val hs
      simpa [G, sub_eq_zero] using this
    have h2 := (hK s).1 s.2
    have h3 := hpos s
    rw [h1, h2, ← add_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at h3
    have h4 : (((β : ℂ) + α) * (((‖(s : S)‖ : ℝ) : ℂ)) ^ 2).re = (β + α) * ‖(s : S)‖ ^ 2 := by
      norm_cast
    have h5 : δ * ‖(s : S)‖ ^ 2 ≤ (β + α) * ‖(s : S)‖ ^ 2 := by
      rw [← h4]; exact h3
    have h6 : ‖(s : S)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖(s : S)‖]
    have h7 : ‖(s : S)‖ = 0 := by nlinarith [norm_nonneg (s : S)]
    exact Subtype.ext (norm_eq_zero.1 h7)
  obtain ⟨w', hw'⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨w, (hK w).2 hwe⟩
  have h8 : G (w' : S) = w := congrArg Subtype.val hw'
  apply hyz
  have h9 : m (J y) = y := LinearMap.congr_fun hmJ y
  have h10 : Ds (J y) = (α : ℂ) • J y := by
    have := LinearMap.congr_fun hJ y
    simp only [LinearMap.comp_apply, hy, map_smul] at this
    exact this
  calc inner ℂ z y = inner ℂ w (J y) := by rw [hw, LinearMap.adjoint_inner_left, h9]
    _ = inner ℂ (Ds w' - (α : ℂ) • (w' : S)) (J y) := by rw [← h8]; simp [G]
    _ = 0 := by
      rw [inner_sub_left, hDs, h10, inner_smul_left, inner_smul_right]; simp

lemma lemB (J : V →ₗ[ℂ] S) (m : S →ₗ[ℂ] V) (Φs Ds : S →ₗ[ℂ] S) (Φ D' : V →ₗ[ℂ] V)
    (hΦs : Φs.IsSymmetric) (hDs : Ds.IsSymmetric) (hΦ : Φ.IsSymmetric) (hD' : D'.IsSymmetric)
    (pΦ : ∀ v, 0 ≤ (inner ℂ v (Φ v)).re) (pD' : ∀ v, 0 ≤ (inner ℂ v (D' v)).re)
    (hc : Φs ∘ₗ Ds = Ds ∘ₗ Φs) (hm : m ∘ₗ Φs = Φ ∘ₗ m) (hJ : Ds ∘ₗ J = J ∘ₗ D')
    (hmJ : m ∘ₗ J = LinearMap.id) (δ : ℝ) 
    (hpos : ∀ s, δ * ‖s‖ ^ 2 ≤ (inner ℂ s (Φs s + Ds s)).re) (v : V) :
    δ / 2 * ‖v‖ ^ 2 ≤ (inner ℂ v (Φ v)).re + (inner ℂ v (D' v)).re := by
  classical
  let n := Module.finrank ℂ V
  let z := hΦ.eigenvectorBasis (rfl : Module.finrank ℂ V = n)
  let b := hΦ.eigenvalues (rfl : Module.finrank ℂ V = n)
  let y := hD'.eigenvectorBasis (rfl : Module.finrank ℂ V = n)
  let a := hD'.eigenvalues (rfl : Module.finrank ℂ V = n)
  have hz : ∀ i, Φ (z i) = (b i : ℂ) • z i := fun i => hΦ.apply_eigenvectorBasis rfl i
  have hy : ∀ i, D' (y i) = (a i : ℂ) • y i := fun i => hD'.apply_eigenvectorBasis rfl i
  have key : ∀ i j, inner ℂ (z i) (y j) ≠ 0 → δ ≤ a j + b i := fun i j h =>
    overlap J m Φs Ds Φ D' hΦs hDs hΦ hc hm hJ hmJ δ hpos (a j) (b i) (y j) (z i) (hy j) (hz i) h
  -- quadratic forms
  have quad : ∀ (F : V →ₗ[ℂ] V) (hF : F.IsSymmetric) (e : OrthonormalBasis (Fin n) ℂ V)
      (c : Fin n → ℝ), (∀ i, F (e i) = (c i : ℂ) • e i) →
      (inner ℂ v (F v)).re = ∑ i, c i * ‖inner ℂ (e i) v‖ ^ 2 := by
    intro F hF e c he
    rw [← OrthonormalBasis.sum_inner_mul_inner e v (F v), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hF, he, inner_smul_left, ← inner_conj_symm v (e i)]
    have : (starRingEnd ℂ) (inner ℂ (e i) v) * ((starRingEnd ℂ) (c i : ℂ) * inner ℂ (e i) v)
       = (c i : ℂ) * ((starRingEnd ℂ) (inner ℂ (e i) v) * inner ℂ (e i) v) := by
      rw [Complex.conj_ofReal]; ring
    rw [this, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  have eigpos : ∀ (F : V →ₗ[ℂ] V) (e : OrthonormalBasis (Fin n) ℂ V)
      (c : Fin n → ℝ), (∀ i, F (e i) = (c i : ℂ) • e i) → (∀ v, 0 ≤ (inner ℂ v (F v)).re) →
      ∀ i, 0 ≤ c i := by
    intro F e c he hp i
    have := hp (e i)
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K] at this
    simpa using this
  have hb := eigpos Φ z b hz pΦ
  have ha := eigpos D' y a hy pD'
  rw [quad Φ hΦ z b hz, quad D' hD' y a hy]
  set v' : V := ∑ j ∈ univ.filter (fun j => δ / 2 ≤ a j), inner ℂ (y j) v • y j with hv'
  have hnv' : ‖v'‖ ^ 2 = ∑ j ∈ univ.filter (fun j => δ / 2 ≤ a j), ‖inner ℂ (y j) v‖ ^ 2 := by
    rw [← OrthonormalBasis.sum_sq_norm_inner_right y v', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv', inner_sum]
    simp only [inner_smul_right, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp
  have hlow : ∀ i, b i < δ / 2 → inner ℂ (z i) v = inner ℂ (z i) v' := by
    intro i hi
    conv_lhs => rw [← y.sum_repr v]
    rw [hv', inner_sum, inner_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [y.repr_apply_apply]
    · rw [inner_smul_right]
      by_cases h0 : inner ℂ (z i) (y j) = 0
      · rw [h0, mul_zero]
      · have := key i j h0; push Not at h; linarith
  have h1 : δ / 2 * ‖v'‖ ^ 2 ≤ ∑ j, a j * ‖inner ℂ (y j) v‖ ^ 2 := by
    rw [hnv', Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right h (by positivity)
    · exact mul_nonneg (ha j) (by positivity)
  by_cases hδ : δ ≤ 0
  · have : 0 ≤ ∑ i, b i * ‖inner ℂ (z i) v‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (by positivity)
    have h2 : 0 ≤ ∑ i, a i * ‖inner ℂ (y i) v‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (by positivity)
    nlinarith [sq_nonneg ‖v‖]
  push Not at hδ
  have h2 : ‖v‖ ^ 2 ≤ ∑ i, (2 / δ * (b i * ‖inner ℂ (z i) v‖ ^ 2) + ‖inner ℂ (z i) v'‖ ^ 2) := by
    rw [← OrthonormalBasis.sum_sq_norm_inner_right z v]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : b i < δ / 2
    · rw [← hlow i h]
      have := mul_nonneg (div_pos two_pos hδ).le (mul_nonneg (hb i) (sq_nonneg ‖inner ℂ (z i) v‖))
      linarith
    · push Not at h
      have h3 : 1 ≤ 2 / δ * b i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖inner ℂ (z i) v‖)
      nlinarith [sq_nonneg ‖inner ℂ (z i) v'‖]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_right z v'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hδ).le
  have h4 : δ / 2 * (2 / δ * ∑ i, b i * ‖inner ℂ (z i) v‖ ^ 2 + ‖v'‖ ^ 2)
     = ∑ i, b i * ‖inner ℂ (z i) v‖ ^ 2 + δ / 2 * ‖v'‖ ^ 2 := by
    field_simp
  linarith
end LemB
end Swarm
