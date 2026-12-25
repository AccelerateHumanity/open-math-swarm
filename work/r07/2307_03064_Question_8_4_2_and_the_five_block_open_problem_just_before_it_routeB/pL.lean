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
noncomputable def limRing (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C) :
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

theorem classical_limit (t : ∀ n, ι → (E n →L[ℂ] E n)) (C : ℝ) (hC : ∀ n i, ‖t n i‖ ≤ C)
    (σ : ι → ι) (hσ : ∀ n i, star (t n i) = t n (σ i))
    (hcomm : ∀ i j, Tendsto (fun n => ‖t n i * t n j - t n j * t n i‖) atTop (𝓝 0))
    (a : FreeAlgebra ℂ ι) (u : ∀ n, E n) (hu : ∀ n, ‖u n‖ = 1)
    (hau : Tendsto (fun n => ‖ev t n a (u n)‖) atTop (𝓝 0)) :
    ∃ c : ι → ℂ, (∀ i, c (σ i) = star (c i)) ∧ FreeAlgebra.lift ℂ c a = 0 := by
  letI iF : SeminormedRing (FreeAlgebra ℂ ι) := limRing t C hC
  have hnorm : ∀ w : FreeAlgebra ℂ ι, ‖w‖ = nu t w := fun w => rfl
  have hUle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let B := UniformSpace.Completion (FreeAlgebra ℂ ι)
  let q : FreeAlgebra ℂ ι →+* B := UniformSpace.Completion.coeRingHom
  have hq : ∀ w, ‖q w‖ = nu t w := fun w => UniformSpace.Completion.norm_coe w
  have hEn : ∀ n, ‖(1 : E n →L[ℂ] E n)‖ = 1 := by
    intro n
    haveI : Nontrivial (E n) := ⟨⟨u n, 0, fun h => by have := hu n; rw [h, norm_zero] at this; exact zero_ne_one this⟩⟩
    exact norm_one
  have hq0 : ∀ w, Tendsto (fun n => ‖ev t n w‖) atTop (𝓝 0) → q w = 0 := by
    intro w hw
    rw [← norm_eq_zero, hq]
    exact tendsto_nhds_unique (nu_tendsto t C hC w) (hw.mono_left hUle)
  have hgen : ∀ i j, Commute (q (FreeAlgebra.ι ℂ i)) (q (FreeAlgebra.ι ℂ j)) := by
    intro i j
    rw [commute_iff_eq, ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
    apply hq0
    simpa [ev] using hcomm i j
  have hscal : ∀ (r : ℂ) (x : FreeAlgebra ℂ ι), Commute (q (algebraMap ℂ _ r)) (q x) := by
    intro r x
    rw [commute_iff_eq, ← map_mul, ← map_mul, Algebra.commutes]
  have hc1 : ∀ i (x : FreeAlgebra ℂ ι), Commute (q (FreeAlgebra.ι ℂ i)) (q x) := by
    intro i x
    induction x with
    | grade0 r => exact (hscal r _).symm
    | grade1 j => exact hgen i j
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  have hc2 : ∀ (y x : FreeAlgebra ℂ ι), Commute (q y) (q x) := by
    intro y x
    induction y with
    | grade0 r => exact hscal r _
    | grade1 j => exact hc1 j x
    | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
    | add a b ha hb => rw [map_add]; exact ha.add_left hb
  have hcB : ∀ x y : B, x * y = y * x := by
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih x y => exact hc2 x y
  letI iB : NormedCommRing B := { (inferInstance : NormedRing B) with mul_comm := hcB }
  letI iA : Algebra ℂ B := (q.comp (algebraMap ℂ (FreeAlgebra ℂ ι))).toAlgebra
  have halg : ∀ r : ℂ, algebraMap ℂ B r = q (algebraMap ℂ _ r) := fun r => rfl
  have hnalg : ∀ r : ℂ, ‖algebraMap ℂ B r‖ = ‖r‖ := by
    intro r
    rw [halg, hq]
    refine tendsto_nhds_unique (nu_tendsto t C hC _) ?_
    have : ∀ n, ‖ev t n (algebraMap ℂ _ r)‖ = ‖r‖ := by
      intro n
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, norm_smul, hEn, mul_one]
    simp only [this]
    exact tendsto_const_nhds
  letI iNA : NormedAlgebra ℂ B :=
    { iA with
      norm_smul_le := fun r x => by
        rw [Algebra.smul_def, ← hnalg r]
        exact norm_mul_le _ _ }
  haveI : NormOneClass B := ⟨by
    have := hnalg 1
    rwa [map_one, norm_one] at this⟩
  have hnu : ¬ IsUnit (q a) := by
    intro h
    obtain ⟨b, hb⟩ := h.exists_left_inv
    obtain ⟨w, hw⟩ : ∃ w : FreeAlgebra ℂ ι, ‖q w * q a - 1‖ < 1 / 2 := by
      have hd : DenseRange (q : FreeAlgebra ℂ ι → B) := UniformSpace.Completion.denseRange_coe
      have hcont : Continuous (fun x : B => ‖x * q a - 1‖) := by fun_prop
      have hopen : IsOpen {x : B | ‖x * q a - 1‖ < 1 / 2} := isOpen_lt hcont continuous_const
      obtain ⟨w, hw⟩ := hd.exists_mem_open hopen ⟨b, by
        change ‖b * q a - 1‖ < 1 / 2
        rw [hb]; norm_num⟩
      exact ⟨w, hw⟩
    have h1 : q w * q a - 1 = q (w * a - 1) := by simp
    rw [h1, hq] at hw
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
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
  have hχn : ∀ x : B, ‖χ x‖ ≤ ‖x‖ := fun x => AlgHom.norm_apply_le_self χ x
  -- the character as an algebra hom on the free algebra
  let ψ : FreeAlgebra ℂ ι →ₐ[ℂ] ℂ :=
    { toFun := fun w => χ (q w)
      map_one' := by rw [map_one, map_one]
      map_mul' := fun x y => by rw [map_mul, map_mul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun x y => by rw [map_add, map_add]
      commutes' := fun r => by
        rw [← halg]
        exact AlgHomClass.commutes χ r }
  have hψ : ∀ w, ψ w = χ (q w) := fun w => rfl
  have hreal : ∀ w : FreeAlgebra ℂ ι, (∀ n, star (ev t n w) = ev t n w) → (ψ w).im = 0 := by
    intro w hw
    have key : ∀ s : ℝ, ((ψ w).im + s) ^ 2 ≤ nu t w ^ 2 + s ^ 2 := by
      intro s
      have h1 : ‖ψ (w + algebraMap ℂ _ (Complex.I * s))‖ ≤ nu t (w + algebraMap ℂ _ (Complex.I * s)) := by
        rw [hψ, ← hq]; exact hχn _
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
          rw [e1, add_mul, mul_add, mul_add, Algebra.commutes, neg_mul, neg_mul, ← map_mul]
          have e2 : ((s : ℂ) ^ 2) = -(Complex.I * s * (Complex.I * s)) := by
            linear_combination (-(s : ℂ) ^ 2) * Complex.I_sq
          rw [e2, map_neg]; abel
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
    rw [this, hψ]; exact hχ
end LemL
end Swarm
