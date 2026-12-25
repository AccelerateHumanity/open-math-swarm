s=open('a2.lean').read()
def r(a,b):
    global s
    assert s.count(a)>=1,a
    s=s.replace(a,b,1)
r("lemma edge_L2 (μ","""lemma int_lin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u v : Ω → ℝ} (hu : Integrable u P) (hv : Integrable v P) (A B C : ℝ) :
    ∫ w, (A * u w + B * v w + C) ∂P = A * ∫ w, u w ∂P + B * ∫ w, v w ∂P + C := by
  have h1 : Integrable (fun w => A * u w) P := hu.const_mul A
  have h2 : Integrable (fun w => B * v w) P := hv.const_mul B
  have h3 : Integrable (fun w => A * u w + B * v w) P := h1.add h2
  rw [integral_add h3 (integrable_const _), integral_add h1 h2, integral_const_mul,
    integral_const_mul]
  simp

lemma edge_L2 (μ""")
r("""        (edg n w : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ - (edg n w : ℝ) * (2 * a * (n : ℝ)⁻¹) + a ^ 2 := by
      intro w; rw [div_eq_mul_inv]; ring
    simp_rw [this]
    rw [integral_add (((i2 n).mul_const _).sub ((i1 n).mul_const _)) (integrable_const _),
      integral_sub ((i2 n).mul_const _) ((i1 n).mul_const _), integral_mul_const,
      integral_mul_const]
    simp only [integral_const, probReal_univ, one_smul, he, hq]
    ring""","""        ((n : ℝ) ^ 2)⁻¹ * (edg n w : ℝ) ^ 2 + (-(2 * a * (n : ℝ)⁻¹)) * (edg n w : ℝ) + a ^ 2 := by
      intro w; rw [div_eq_mul_inv]; ring
    simp_rw [this]
    rw [int_lin (i2 n) (i1 n)]
    simp only [he, hq]
    ring""")
r("""        (edg n w : ℝ) ^ 2 - (edg n w : ℝ) * (2 * e n) + e n ^ 2 := by intro w; ring
    simp_rw [this] at h0
    rw [integral_add ((i2 n).sub ((i1 n).mul_const _)) (integrable_const _),
      integral_sub (i2 n) ((i1 n).mul_const _), integral_mul_const] at h0
    simp only [integral_const, probReal_univ, one_smul] at h0
    change 0 ≤ q n - e n * (2 * e n) + e n ^ 2 at h0
""","""        1 * (edg n w : ℝ) ^ 2 + (-(2 * e n)) * (edg n w : ℝ) + e n ^ 2 := by intro w; ring
    simp_rw [this] at h0
    rw [int_lin (i2 n) (i1 n)] at h0
    change 0 ≤ 1 * q n + (-(2 * e n)) * e n + e n ^ 2 at h0
""")
r("""        (edg m w : ℝ) ^ 2 + (edg n w' : ℝ) * (2 * edg m w) + (edg n w' : ℝ) ^ 2 := by
        intro w'; ring
      simp_rw [this]
      rw [integral_add ((integrable_const _).add ((i1 n).mul_const _)) (i2 n),
        integral_add (integrable_const _) ((i1 n).mul_const _), integral_mul_const]
      simp only [integral_const, probReal_univ, one_smul, he, hq]; ring
    simp_rw [this]
    rw [integral_add ((i2 m).add ((i1 m).mul_const _)) (integrable_const _),
      integral_add (i2 m) ((i1 m).mul_const _), integral_mul_const]
    simp only [integral_const, probReal_univ, one_smul, he, hq]
    apply le_of_eq; ring""","""        1 * (edg n w' : ℝ) ^ 2 + (2 * edg m w) * (edg n w' : ℝ) + (edg m w : ℝ) ^ 2 := by
        intro w'; ring
      simp_rw [this]
      rw [int_lin (i2 n) (i1 n)]
      simp only [he, hq]; ring
    have h' : ∀ w, ∫ w', ((edg m w : ℝ) + edg n w') ^ 2 ∂PP μ =
        1 * (edg m w : ℝ) ^ 2 + (2 * e n) * (edg m w : ℝ) + q n := by
      intro w; rw [this]; ring
    simp_rw [h']
    rw [int_lin (i2 m) (i1 m)]
    simp only [he, hq]
    apply le_of_eq; ring""")
r("(ind_sg μ hd).measure_inter (prc_meas Set.univ M x) (prc_meas Set.univ M y)","(Indep_iff _ _ _).1 (ind_sg μ hd) _ _ (prc_meas Set.univ M x) (prc_meas Set.univ M y)")
r("""    rw [integral_finsetSum _ fun x _ => i0 n x]
""","""    rw [integral_finsetSum (I n) (f := fun (x : ℕ) w => (Ful n x).indicator (fun _ => (1 : ℝ)) w)
      fun x _ => i0 n x]
""")
r("""    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i3 n x y]
    have hx""","""    rw [integral_finsetSum (I n) (f := fun (x : ℕ) w => ∑ y ∈ I n,
      (Ful n x ∩ Ful n y).indicator (fun _ => (1 : ℝ)) w)
      fun x _ => integrable_finsetSum _ fun y _ => i3 n x y]
    have hx""")
r("""      rw [integral_finsetSum _ fun y _ => i3 n x y]
""","""      rw [integral_finsetSum (I n) (f := fun (y : ℕ) w =>
        (Ful n x ∩ Ful n y).indicator (fun _ => (1 : ℝ)) w) fun y _ => i3 n x y]
""")
r("""        cou (I n) n w ^ 2 * ((n : ℝ) ^ 2)⁻¹ - cou (I n) n w * (2 * c * (n : ℝ)⁻¹) + c ^ 2 := by
      intro w; rw [div_eq_mul_inv]; ring
    simp_rw [this]
    rw [integral_add (((i2 n).mul_const _).sub ((i1 n).mul_const _)) (integrable_const _),
      integral_sub ((i2 n).mul_const _) ((i1 n).mul_const _), integral_mul_const,
      integral_mul_const, m1]
    simp only [integral_const, probReal_univ, one_smul, hk]
    ring""","""        ((n : ℝ) ^ 2)⁻¹ * cou (I n) n w ^ 2 + (-(2 * c * (n : ℝ)⁻¹)) * cou (I n) n w + c ^ 2 := by
      intro w; rw [div_eq_mul_inv]; ring
    simp_rw [this]
    rw [int_lin (i2 n) (i1 n), m1]
    simp only [hk]
    ring""")
open('a2.lean','w').write(s)
