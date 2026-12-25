
/-! ## Incidences in the twist family -/

noncomputable def cs : Fin 3 → ℝ := ![1, -1/2, -1/2]
noncomputable def sn : Fin 3 → ℝ := ![0, √3/2, -(√3/2)]

/-- `sin (A + 2πm/3)`, expanded. -/
noncomputable def s3 (m : Fin 3) (A : ℝ) : ℝ := Real.sin A * cs m + Real.cos A * sn m

noncomputable def fA (y : ℝ) : Fin 3 → ℝ :=
  ![Real.sin y, Real.sin (Real.pi/3 - y), -(Real.sin y + Real.sin (Real.pi/3 - y))]
noncomputable def fB (z : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin z, Real.sin z + Real.sin (Real.pi/3 - z), -Real.sin (Real.pi/3 - z)]

lemma s3_y (y : ℝ) (m : Fin 3) : s3 m y = 1 * fA y (m + 0) := by
  fin_cases m <;> simp [s3, fA, cs, sn, Real.sin_sub] <;> ring

lemma s3_neg (z : ℝ) (m : Fin 3) : s3 m (-z) = 1 * fB z (m + 0) := by
  fin_cases m <;> simp [s3, fB, cs, sn, Real.sin_sub] <;> ring

lemma s3_a (z : ℝ) (m : Fin 3) : s3 m (Real.pi/3 - z) = -1 * fB z (m + 2) := by
  fin_cases m <;> simp [s3, fB, cs, sn, Real.sin_sub, Real.cos_sub] <;>
    first | linear_combination (0 : ℝ) * sq3 | linear_combination (1/4) * Real.sin z * sq3 |
      linear_combination (-1/4) * Real.sin z * sq3

lemma s3_b (z : ℝ) (m : Fin 3) : s3 m (z - Real.pi/3) = -1 * fA z (m + 1) := by
  fin_cases m <;> simp [s3, fA, cs, sn, Real.sin_sub, Real.cos_sub] <;>
    first | linear_combination (0 : ℝ) * sq3 | linear_combination (1/4) * Real.sin z * sq3 |
      linear_combination (-1/4) * Real.sin z * sq3

lemma D_pos (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (k : Fin 3) : ∃ b c : Fin 3, b ≠ c ∧
    ∀ m A, (star (W m) * (ph A * (W b - W c))).re = √3 * (σ * s3 (k - m) A) := by
  rcases hσ with rfl | rfl <;> fin_cases k
  · refine ⟨2, 1, by decide, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨0, 2, by decide, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨1, 0, by decide, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨1, 2, by decide, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨2, 0, by decide, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨0, 1, by decide, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
