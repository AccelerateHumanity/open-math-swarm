import Mathlib
namespace Swarm
open Matrix Finset Filter Topology

/-! ### Classical limit -/
section LemL
variable {ι : Type} {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  [∀ n, CompleteSpace (E n)]

/-- the value of a noncommutative polynomial at the `n`-th family of operators -/
noncomputable abbrev ev (t : ∀ n, ι → (E n →L[ℂ] E n)) (n : ℕ) :
    FreeAlgebra ℂ ι →ₐ[ℂ] (E n →L[ℂ] E n) := FreeAlgebra.lift ℂ (t n)

lemma ev_bdd (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C)
    (w : FreeAlgebra ℂ ι) : ∃ K, ∀ n, ‖ev t n w‖ ≤ K := by
  induction w with
  | grade0 r =>
    refine ⟨‖r‖, fun n => ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    refine (norm_smul_le _ _).trans ?_
    have : ‖(1 : E n →L[ℂ] E n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg r]
  | grade1 x => exact ⟨C, fun n => by simpa [ev] using hC n x⟩
  | mul a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A * B, fun n => ?_⟩
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (hA n) (hB n) (norm_nonneg _)
      ((norm_nonneg _).trans (hA n)))
  | add a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B, fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hA n) (hB n))

/-- norm of the limit along an ultrafilter -/
noncomputable def nu (t : ∀ n, ι → (E n →L[ℂ] E n)) (w : FreeAlgebra ℂ ι) : ℝ :=
  limUnder (hyperfilter ℕ : Filter ℕ) (fun n => ‖ev t n w‖)

lemma nu_tendsto (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C)
    (w : FreeAlgebra ℂ ι) :
    Tendsto (fun n => ‖ev t n w‖) (hyperfilter ℕ : Filter ℕ) (𝓝 (nu t w)) := by
  obtain ⟨K, hK⟩ := ev_bdd t C hC w
  apply tendsto_nhds_limUnder
  have hcomp : IsCompact (Set.Icc (0 : ℝ) K) := isCompact_Icc
  obtain ⟨x, _, hx⟩ := hcomp.ultrafilter_le_nhds ((hyperfilter ℕ).map (fun n => ‖ev t n w‖))
    (by
      rw [le_principal_iff]
      exact Filter.Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ))
        (fun n => ⟨norm_nonneg _, hK n⟩))
  exact ⟨x, hx⟩

/-- the seminormed ring structure given by the limit norm -/
@[reducible] noncomputable def limRing (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C) :
    SeminormedRing (FreeAlgebra ℂ ι) :=
  let p : AddGroupSeminorm (FreeAlgebra ℂ ι) :=
    { toFun := nu t
      map_zero' := tendsto_nhds_unique (nu_tendsto t C hC 0) (by simp)
      add_le' := fun a b => le_of_tendsto_of_tendsto (nu_tendsto t C hC (a + b))
        ((nu_tendsto t C hC a).add (nu_tendsto t C hC b))
        (Filter.Eventually.of_forall fun n => by
          simp only [map_add]; exact norm_add_le _ _)
      neg' := fun a => by simp [nu] }
  { (inferInstance : Ring (FreeAlgebra ℂ ι)), p.toSeminormedAddCommGroup with
    norm_mul_le := fun a b => le_of_tendsto_of_tendsto (nu_tendsto t C hC (a * b))
        ((nu_tendsto t C hC a).mul (nu_tendsto t C hC b))
        (Filter.Eventually.of_forall fun n => by
          simp only [map_mul]; exact norm_mul_le _ _) }

/-- characters of a complete normed ring whose multiplication is commutative -/
theorem char_ban {B : Type} [NormedRing B] [CompleteSpace B] (hcB : ∀ x y : B, x * y = y * x)
    (i : ℂ →+* B) (hi : ∀ r, ‖i r‖ = ‖r‖) (b : B)
    {F : Type} (q : F → B) (hd : DenseRange q) (hinv : ∀ w, 1 ≤ ‖q w * b - 1‖) :
    ∃ χ : B →+* ℂ, (∀ r, χ (i r) = r) ∧ (∀ x, ‖χ x‖ ≤ ‖x‖) ∧ χ b = 0 := by
  have hb : ¬ IsUnit b := by
    intro h
    obtain ⟨c, hc⟩ := h.exists_left_inv
    have hcont : Continuous (fun x : B => ‖x * b - 1‖) :=
      ((continuous_id.mul continuous_const).sub continuous_const).norm
    have hopen : IsOpen {x : B | ‖x * b - 1‖ < 1} := isOpen_lt hcont continuous_const
    obtain ⟨w, hw⟩ := hd.exists_mem_open hopen ⟨c, by
      change ‖c * b - 1‖ < 1
      rw [hc, sub_self, norm_zero]; exact one_pos⟩
    exact absurd (hinv w) (not_le.2 hw)
  letI iB : NormedCommRing B := { (inferInstance : NormedRing B) with mul_comm := hcB }
  letI iA : Algebra ℂ B := i.toAlgebra
  have halg : ∀ r : ℂ, algebraMap ℂ B r = i r := fun r => rfl
  letI iNA : NormedAlgebra ℂ B :=
    { iA with
      norm_smul_le := fun r x => by
        rw [Algebra.smul_def, ← hi r]
        exact norm_mul_le _ _ }
  haveI : NormOneClass B := ⟨by
    have := hi 1
    rw [map_one] at this
    rw [this, norm_one]⟩
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hb
  exact ⟨(WeakDual.CharacterSpace.toAlgHom χ).toRingHom, fun r => AlgHomClass.commutes χ r,
    fun x => AlgHom.norm_apply_le_self χ x, hχ⟩

/-- existence of a character of a seminormed almost commutative algebra killing `a` -/
theorem char_exists {F : Type} [SeminormedRing F] [Algebra ℂ F]
    (h1 : ∀ r : ℂ, ‖algebraMap ℂ F r‖ = ‖r‖) (hcF : ∀ x y : F, ‖x * y - y * x‖ = 0)
    (a : F) (hinv : ∀ w : F, 1 ≤ ‖w * a - 1‖) :
    ∃ ψ : F →ₐ[ℂ] ℂ, (∀ w, ‖ψ w‖ ≤ ‖w‖) ∧ ψ a = 0 := by
  have hq : ∀ w, ‖(UniformSpace.Completion.coeRingHom w : UniformSpace.Completion F)‖ = ‖w‖ :=
    fun w => UniformSpace.Completion.norm_coe w
  have hc2 : ∀ x y : F, (x : UniformSpace.Completion F) * y = y * x := by
    intro x y
    have := hq (x * y - y * x)
    rw [hcF, norm_eq_zero, map_sub, sub_eq_zero, map_mul, map_mul] at this
    exact this
  have hcB : ∀ x y : UniformSpace.Completion F, x * y = y * x := by
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)
    | ih x y => exact hc2 x y
  obtain ⟨χ, hχ1, hχn, hχ⟩ := char_ban hcB
    ((UniformSpace.Completion.coeRingHom (α := F)).comp (algebraMap ℂ F))
    (fun r => (hq _).trans (h1 r)) (UniformSpace.Completion.coeRingHom a)
    (UniformSpace.Completion.coeRingHom (α := F)) UniformSpace.Completion.denseRange_coe
    (fun w => by
      have h2 := hq (w * a - 1)
      rw [map_sub, map_mul, map_one] at h2
      rw [h2]; exact hinv w)
  let ψ : F →ₐ[ℂ] ℂ := { χ.comp UniformSpace.Completion.coeRingHom with commutes' := fun r => hχ1 r }
  exact ⟨ψ, fun w => (hχn _).trans (hq w).le, hχ⟩

theorem classical_limit (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C)
    (σ : ι → ι) (hσ : ∀ n i, star (t n i) = t n (σ i))
    (hcomm : ∀ i j, Tendsto (fun n => ‖t n i * t n j - t n j * t n i‖) atTop (𝓝 0))
    (a : FreeAlgebra ℂ ι) (u : ∀ n, E n) (hu : ∀ n, ‖u n‖ = 1)
    (hau : Tendsto (fun n => ‖ev t n a (u n)‖) atTop (𝓝 0)) :
    ∃ c : ι → ℂ, (∀ i, c (σ i) = star (c i)) ∧ FreeAlgebra.lift ℂ c a = 0 := by
  have hUle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hEn : ∀ n, ‖(1 : E n →L[ℂ] E n)‖ = 1 := by
    intro n
    haveI : Nontrivial (E n) := ⟨⟨u n, 0, fun h => by
      have := hu n; rw [h, norm_zero] at this; exact zero_ne_one this⟩⟩
    exact norm_one
  have hle0 : ∀ w (f : ℕ → ℝ), (∀ n, ‖ev t n w‖ ≤ f n) →
      Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 0) → nu t w = 0 := by
    intro w f h1 h2
    exact tendsto_nhds_unique (nu_tendsto t C hC w)
      (squeeze_zero (fun n => norm_nonneg _) h1 h2)
  have hcomm0 : ∀ x y z : FreeAlgebra ℂ ι, nu t (x * y - y * x) = 0 → nu t (x * z - z * x) = 0 →
      nu t (x * (y * z) - (y * z) * x) = 0 := by
    intro x y z hy hz
    obtain ⟨Y, hY⟩ := ev_bdd t C hC y
    obtain ⟨Z, hZ⟩ := ev_bdd t C hC z
    have h1 := (nu_tendsto t C hC (x * y - y * x)).mul_const Z
    have h2 := (nu_tendsto t C hC (x * z - z * x)).const_mul Y
    rw [hy] at h1
    rw [hz] at h2
    refine hle0 _ (fun n => ‖ev t n (x * y - y * x)‖ * Z + Y * ‖ev t n (x * z - z * x)‖) ?_
      (by simpa using h1.add h2)
    intro n
    have e : x * (y * z) - (y * z) * x = (x * y - y * x) * z + y * (x * z - z * x) := by
      noncomm_ring
    rw [e, map_add, map_mul, map_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · exact mul_le_mul_of_nonneg_left (hZ n) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (hY n) (norm_nonneg _)
  have hadd0 : ∀ x y z : FreeAlgebra ℂ ι, nu t (x * y - y * x) = 0 → nu t (x * z - z * x) = 0 →
      nu t (x * (y + z) - (y + z) * x) = 0 := by
    intro x y z hy hz
    have h1 := nu_tendsto t C hC (x * y - y * x)
    have h2 := nu_tendsto t C hC (x * z - z * x)
    rw [hy] at h1
    rw [hz] at h2
    refine hle0 _ (fun n => ‖ev t n (x * y - y * x)‖ + ‖ev t n (x * z - z * x)‖) ?_
      (by simpa using h1.add h2)
    intro n
    have e : x * (y + z) - (y + z) * x = (x * y - y * x) + (x * z - z * x) := by
      noncomm_ring
    rw [e, map_add]
    exact norm_add_le _ _
  have hswap : ∀ x y : FreeAlgebra ℂ ι, nu t (x * y - y * x) = 0 → nu t (y * x - x * y) = 0 := by
    intro x y h
    rw [← h]
    simp only [nu]
    congr 1
    ext n
    rw [← neg_sub, map_neg, norm_neg]
  have hs0 : ∀ (x : FreeAlgebra ℂ ι) (r : ℂ),
      nu t (x * algebraMap ℂ _ r - algebraMap ℂ _ r * x) = 0 := by
    intro x r
    rw [Algebra.commutes, sub_self]
    exact hle0 _ (fun _ => 0) (by simp) tendsto_const_nhds
  have hc1 : ∀ i (x : FreeAlgebra ℂ ι),
      nu t (FreeAlgebra.ι ℂ i * x - x * FreeAlgebra.ι ℂ i) = 0 := by
    intro i x
    induction x with
    | grade0 r => exact hs0 _ r
    | grade1 j =>
      refine hle0 _ _ (fun n => le_rfl) ?_
      simpa [ev] using (hcomm i j).mono_left hUle
    | mul a b ha hb => exact hcomm0 _ _ _ ha hb
    | add a b ha hb => exact hadd0 _ _ _ ha hb
  have hc2 : ∀ (x y : FreeAlgebra ℂ ι), nu t (x * y - y * x) = 0 := by
    intro x y
    induction y with
    | grade0 r => exact hs0 _ r
    | grade1 j => exact hswap _ _ (hc1 j x)
    | mul a b ha hb => exact hcomm0 _ _ _ ha hb
    | add a b ha hb => exact hadd0 _ _ _ ha hb
  have hn1 : ∀ r : ℂ, nu t (algebraMap ℂ _ r) = ‖r‖ := by
    intro r
    refine tendsto_nhds_unique (nu_tendsto t C hC _) ?_
    have : ∀ n, ‖ev t n (algebraMap ℂ _ r)‖ = ‖r‖ := by
      intro n
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, norm_smul, hEn, mul_one]
    simp only [this]
    exact tendsto_const_nhds
  have hinv : ∀ w, 1 ≤ nu t (w * a - 1) := by
    intro w
    obtain ⟨K, hK⟩ := ev_bdd t C hC w
    have h2 : ∀ n, 1 ≤ ‖ev t n (w * a - 1)‖ + K * ‖ev t n a (u n)‖ := by
      intro n
      have e : u n = ev t n w (ev t n a (u n)) - ev t n (w * a - 1) (u n) := by
        simp [map_sub, map_mul]
      have e1 : ‖u n‖ ≤ ‖ev t n w (ev t n a (u n))‖ + ‖ev t n (w * a - 1) (u n)‖ := by
        conv_lhs => rw [e]
        exact norm_sub_le _ _
      have e2 := (ev t n (w * a - 1)).le_opNorm (u n)
      have e3 := (ev t n w).le_opNorm (ev t n a (u n))
      have e4 := mul_le_mul_of_nonneg_right (hK n) (norm_nonneg (ev t n a (u n)))
      rw [hu n] at e1 e2
      linarith
    have h3 : Tendsto (fun n => ‖ev t n (w * a - 1)‖ + K * ‖ev t n a (u n)‖)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (nu t (w * a - 1) + K * 0)) :=
      (nu_tendsto t C hC _).add ((hau.mono_left hUle).const_mul K)
    have h4 := ge_of_tendsto' h3 h2
    linarith
  obtain ⟨ψ, hψ, hψa⟩ : ∃ ψ : FreeAlgebra ℂ ι →ₐ[ℂ] ℂ, (∀ w, ‖ψ w‖ ≤ nu t w) ∧ ψ a = 0 :=
    @char_exists (FreeAlgebra ℂ ι) (limRing t C hC) _ hn1 hc2 a hinv
  have hreal : ∀ w : FreeAlgebra ℂ ι, (∀ n, star (ev t n w) = ev t n w) → (ψ w).im = 0 := by
    intro w hw
    have key : ∀ s : ℝ, ((ψ w).im + s) ^ 2 ≤ nu t w ^ 2 + s ^ 2 := by
      intro s
      have h1 : ‖ψ (w + algebraMap ℂ _ (Complex.I * s))‖ ≤ nu t (w + algebraMap ℂ _ (Complex.I * s)) := by
        exact hψ _
      have h2 : nu t (w + algebraMap ℂ _ (Complex.I * s)) ^ 2 ≤ nu t w ^ 2 + s ^ 2 := by
        refine le_of_tendsto_of_tendsto' ((nu_tendsto t C hC _).pow 2)
          (((nu_tendsto t C hC w).pow 2).add_const (s ^ 2)) fun n => ?_
        rw [map_add, AlgHom.commutes, sq, ← CStarRing.norm_star_mul_self, star_add, hw n]
        have e : (ev t n w + star (algebraMap ℂ (E n →L[ℂ] E n) (Complex.I * s))) *
            (ev t n w + algebraMap ℂ _ (Complex.I * s)) =
            ev t n w * ev t n w + algebraMap ℂ _ ((s : ℂ) ^ 2) := by
          have e1 : star (algebraMap ℂ (E n →L[ℂ] E n) (Complex.I * s)) =
              - algebraMap ℂ _ (Complex.I * s) := by
            rw [← algebraMap_star_comm, ← map_neg]
            congr 1
            simp
          rw [e1, add_mul, mul_add, mul_add, neg_mul, neg_mul, Algebra.commutes]
          have e2 : ((s : ℂ) ^ 2) = -(Complex.I * s * (Complex.I * s)) := by
            linear_combination ((s : ℂ) ^ 2) * Complex.I_sq
          have e3 : algebraMap ℂ (E n →L[ℂ] E n) (Complex.I * s * (Complex.I * s)) =
            algebraMap ℂ _ (Complex.I * s) * algebraMap ℂ _ (Complex.I * s) := map_mul _ _ _
          rw [e2, map_neg, e3]; abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [sq]; exact norm_mul_le _ _
        · rw [Algebra.algebraMap_eq_smul_one, norm_smul, hEn, mul_one]; simp
      have h3 : ((ψ w).im + s) ^ 2 ≤ ‖ψ (w + algebraMap ℂ _ (Complex.I * s))‖ ^ 2 := by
        rw [map_add, AlgHom.commutes, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        nlinarith [mul_self_nonneg (ψ w).re]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    by_contra hne
    have h5 := key ((nu t w ^ 2 + 1) / (2 * (ψ w).im))
    have h6 : 2 * (ψ w).im * ((nu t w ^ 2 + 1) / (2 * (ψ w).im)) = nu t w ^ 2 + 1 := by
      field_simp
    nlinarith [sq_nonneg (ψ w).im]
  refine ⟨fun i => ψ (FreeAlgebra.ι ℂ i), fun i => ?_, ?_⟩
  · have hσ2 : ∀ n, star (t n (σ i)) = t n i := by intro n; rw [← hσ, star_star]
    have h1 := hreal (FreeAlgebra.ι ℂ i + FreeAlgebra.ι ℂ (σ i)) (by
      intro n; simp only [ev, map_add, FreeAlgebra.lift_ι_apply, star_add, hσ, hσ2]
      rw [← hσ n (σ i), hσ2, add_comm])
    have h2 := hreal (Complex.I • (FreeAlgebra.ι ℂ i - FreeAlgebra.ι ℂ (σ i))) (by
      intro n; simp only [ev, map_sub, map_smul, FreeAlgebra.lift_ι_apply, star_sub, star_smul]
      rw [hσ2, hσ]
      simp only [RCLike.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
    simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im,
      Complex.sub_im, Complex.sub_re, Complex.I_re, Complex.I_im] at h1 h2
    apply Complex.ext
    · simp; linarith
    · simp; linarith
  · have : FreeAlgebra.lift ℂ (fun i => ψ (FreeAlgebra.ι ℂ i)) = ψ := by
      ext i; simp
    rw [this]; exact hψa
end LemL
end Swarm
