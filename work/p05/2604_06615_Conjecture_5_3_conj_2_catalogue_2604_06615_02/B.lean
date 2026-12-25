/-! ### Linear algebra: two positive eigenvalues -/

theorem two_pos_eig {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (u w : Fin N → ℝ)
    (hpos : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      0 < (a • u + b • w) ⬝ᵥ A.mulVec (a • u + b • w)) :
    ¬ (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card ≤ 1 := by
  intro hcard
  obtain ⟨a, b, hab, hv⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, 0 < hA.eigenvalues i →
      (hA.eigenvectorBasis i).ofLp ⬝ᵥ (a • u + b • w) = 0 := by
    by_cases h : ∃ i, 0 < hA.eigenvalues i
    · obtain ⟨i, hi⟩ := h
      have huniq : ∀ j, 0 < hA.eigenvalues j → j = i := fun j hj =>
        Finset.card_le_one.mp hcard j (by simp [hj]) i (by simp [hi])
      set e := (hA.eigenvectorBasis i).ofLp
      by_cases hu : e ⬝ᵥ u = 0
      · exact ⟨1, 0, by simp, fun j hj => by rw [huniq j hj]; simpa using hu⟩
      · refine ⟨-(e ⬝ᵥ w), e ⬝ᵥ u, Or.inr hu, fun j hj => ?_⟩
        rw [huniq j hj, dotProduct_add, dotProduct_smul, dotProduct_smul]
        simp only [smul_eq_mul]; ring
    · exact ⟨1, 0, by simp, fun i hi => absurd ⟨i, hi⟩ h⟩
  have h0 := hpos a b hab
  set v := a • u + b • w
  have hexp : v = ∑ i, ((hA.eigenvectorBasis i).ofLp ⬝ᵥ v) • (hA.eigenvectorBasis i).ofLp := by
    have := hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
    have h2 := congrArg WithLp.ofLp this
    rw [WithLp.ofLp_sum] at h2
    conv_lhs => rw [show v = (WithLp.toLp 2 v).ofLp from rfl, ← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WithLp.ofLp_smul, OrthonormalBasis.repr_apply_apply]
    congr 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hmul : A.mulVec v = ∑ i, ((hA.eigenvectorBasis i).ofLp ⬝ᵥ v) •
      (hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp) := by
    conv_lhs => rw [hexp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis]
  rw [hmul, dotProduct_sum] at h0
  refine absurd h0 (not_lt.mpr (Finset.sum_nonpos fun i _ => ?_))
  rw [dotProduct_smul, dotProduct_smul, dotProduct_comm v, smul_eq_mul, smul_eq_mul]
  by_cases hi : 0 < hA.eigenvalues i
  · rw [hv i hi]; simp
  · nlinarith [mul_self_nonneg ((hA.eigenvectorBasis i).ofLp ⬝ᵥ v), not_lt.mp hi]

