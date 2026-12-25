
/-- The definitions are not vacuous: the circle of length `1` is a billiard table. -/
theorem circle_isBilliardTable :
    IsBilliardTable (fun q => -(Complex.I / (2 * Real.pi)) * e (2 * Real.pi * q)) := by
  have hpi := Real.pi_pos
  have hθ : ∀ q : ℝ, HasDerivAt (fun q : ℝ => 2 * Real.pi * q) (2 * Real.pi) q := fun q => by
    simpa using (hasDerivAt_id q).const_mul (2 * Real.pi)
  have hs : ContDiff ℝ ∞ (fun q : ℝ => 2 * Real.pi * q) := contDiff_const.mul contDiff_id
  apply table_of_angle (θ := fun q => 2 * Real.pi * q)
    (contDiff_const.mul (e_contDiff.comp hs)) hs
  · intro q; rw [(hθ q).deriv]; positivity
  · intro q; ring
  · intro q
    simp only
    rw [show 2 * Real.pi * (q + 1) = 2 * Real.pi * q + 2 * Real.pi by ring, e_two_pi]
  · intro q
    have h1 := ((e_hasDeriv (2 * Real.pi * q)).scomp q (hθ q)).const_mul
      (-(Complex.I / (2 * Real.pi)))
    refine h1.congr_deriv ?_
    have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
    rw [Complex.I_sq]; ring
