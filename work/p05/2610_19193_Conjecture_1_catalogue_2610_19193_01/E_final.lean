/-! ### From closed regions to half-open tilings, and the lower bound -/

theorem interior_region (r : Rect) :
    interior r.region = Ioo r.x (r.x + r.w) ×ˢ Ioo r.y (r.y + r.h) := by
  rw [Rect.region, interior_prod_eq, interior_Icc, interior_Icc]

theorem til_of_mondrian {n : ℕ} (hn : 0 < n) {R : Fin 7 → Rect} (h : IsMondrian n R) :
    Til n R := by
  have hpos : ∀ i, (0 : ℝ) < (R i).w ∧ (0 : ℝ) < (R i).h := fun i => by exact_mod_cast h.pos i
  have hsq : ∀ i p, p ∈ (R i).region → p ∈ Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n := fun i p hp => by
    rw [← h.cover]; exact mem_iUnion.2 ⟨i, hp⟩
  refine ⟨by exact_mod_cast hn, h.pos, fun i => ?_, fun a b a0 a1 b0 b1 => ?_, fun i j a b hi hj => ?_⟩
  · obtain ⟨p1, p2⟩ := hpos i
    have h1 := hsq i ((R i).x, (R i).y) ⟨⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩⟩
    have h2 := hsq i ((R i).x + (R i).w, (R i).y + (R i).h)
      ⟨⟨by simp, le_rfl⟩, ⟨by simp, le_rfl⟩⟩
    exact ⟨h1.1.1, h2.1.2, h1.2.1, h2.2.2⟩
  · by_contra hc
    push Not at hc
    have hev : ∀ i, ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), (a + δ, b + δ) ∉ (R i).region := by
      intro i
      have hi := hc i
      by_cases c1 : a < (R i).x
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 c1)] with δ hδ hm
        linarith [hm.1.1, hδ.2]
      by_cases c2 : (R i).x + (R i).w ≤ a
      · filter_upwards [self_mem_nhdsWithin] with δ hδ hm
        have hδ : (0 : ℝ) < δ := hδ
        linarith [hm.1.2]
      by_cases c3 : b < (R i).y
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 c3)] with δ hδ hm
        linarith [hm.2.1, hδ.2]
      by_cases c4 : (R i).y + (R i).h ≤ b
      · filter_upwards [self_mem_nhdsWithin] with δ hδ hm
        have hδ : (0 : ℝ) < δ := hδ
        linarith [hm.2.2]
      exact absurd ⟨not_lt.1 c1, not_le.1 c2, not_lt.1 c3, not_le.1 c4⟩ hi
    have hall := eventually_all.2 hev
    obtain ⟨δ, h1, h2, h3⟩ := (hall.and (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 a1))
      (Ioo_mem_nhdsGT (sub_pos.2 b1)) : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
        δ ∈ Ioo 0 ((n : ℝ) - a) ∧ δ ∈ Ioo 0 ((n : ℝ) - b))).exists
    have : (a + δ, b + δ) ∈ ⋃ i, (R i).region := by
      rw [h.cover]
      exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact h1 i hi
  · by_contra hij
    have hd := h.disjoint i j hij
    rw [interior_region, interior_region] at hd
    obtain ⟨i1, i2, i3, i4⟩ := hi
    obtain ⟨j1, j2, j3, j4⟩ := hj
    obtain ⟨δ, h1, h2, h3, h4⟩ : ∃ δ : ℝ, δ ∈ Ioo 0 ((R i).x + (R i).w - a) ∧
        δ ∈ Ioo 0 ((R i).y + (R i).h - b) ∧ δ ∈ Ioo 0 ((R j).x + (R j).w - a) ∧
        δ ∈ Ioo 0 ((R j).y + (R j).h - b) := by
      have hh : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), δ ∈ Ioo 0 ((R i).x + (R i).w - a) ∧
        δ ∈ Ioo 0 ((R i).y + (R i).h - b) ∧ δ ∈ Ioo 0 ((R j).x + (R j).w - a) ∧
        δ ∈ Ioo 0 ((R j).y + (R j).h - b) :=
        Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 i2))
          (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 i4))
            (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 j2)) (Ioo_mem_nhdsGT (sub_pos.2 j4))))
      exact hh.exists
    have m1 : (a + δ, b + δ) ∈ Ioo (R i).x ((R i).x + (R i).w) ×ˢ Ioo (R i).y ((R i).y + (R i).h) :=
      ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h1.1], by linarith [h2.2]⟩⟩
    have m2 : (a + δ, b + δ) ∈ Ioo (R j).x ((R j).x + (R j).w) ×ˢ Ioo (R j).y ((R j).y + (R j).h) :=
      ⟨⟨by linarith [h1.1], by linarith [h3.2]⟩, ⟨by linarith [h1.1], by linarith [h4.2]⟩⟩
    exact Set.disjoint_left.1 hd m1 m2

/-- the areas add up to at least the area of the square -/
theorem area_sum {n : ℕ} {R : Fin 7 → Rect} (h : IsMondrian n R) :
    n * n ≤ ∑ i, (R i).area := by
  open MeasureTheory in
  have hv : ∀ (a b c d : ℝ), 0 ≤ b → 
      volume (Icc a (a + b) ×ˢ Icc c (c + d)) = ENNReal.ofReal (b * d) := by
    intro a b c d hb
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hb]
  have h1 : MeasureTheory.volume (Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n) ≤
      ∑ i, MeasureTheory.volume (R i).region := by
    rw [← h.cover]; exact MeasureTheory.measure_iUnion_fintype_le _ _
  have h2 := hv 0 n 0 n (Nat.cast_nonneg _)
  rw [zero_add] at h2
  rw [h2] at h1
  have h3 : ∀ i, MeasureTheory.volume (R i).region = ENNReal.ofReal (((R i).area : ℕ) : ℝ) := by
    intro i
    rw [Rect.region, hv _ _ _ _ (Nat.cast_nonneg _), Rect.area, Nat.cast_mul]
  simp only [h3] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)] at h1
  exact_mod_cast h1

theorem lower {n : ℕ} (hn : 10 ^ 6 ≤ n) {R : Fin 7 → Rect} (h : IsMondrian n R) :
    280 ≤ defect R := by
  by_contra hc
  have hT := til_of_mondrian (by omega) h
  have near : ∀ i j, (R i).area ≤ (R j).area + 279 := by
    intro i j
    have h1 : (R i).area ≤ ⨆ i, (R i).area :=
      le_ciSup (f := fun i => (R i).area) (Set.finite_range _).bddAbove i
    have h2 : (⨅ i, (R i).area) ≤ (R j).area :=
      ciInf_le (f := fun i => (R i).area) (OrderBot.bddBelow _) j
    unfold defect at hc
    omega
  have hs := area_sum h
  have hlow : ∀ i, n * n ≤ 7 * (R i).area + 7 * 279 := by
    intro i
    have : ∑ j, (R j).area ≤ ∑ _j : Fin 7, ((R i).area + 279) :=
      Finset.sum_le_sum fun j _ => near j i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hle : ∀ i, (R i).w ≤ n ∧ (R i).h ≤ n := by
    intro i
    obtain ⟨s1, s2, s3, s4⟩ := hT.sub i
    constructor
    · have : ((R i).w : ℝ) ≤ n := by linarith
      exact_mod_cast this
    · have : ((R i).h : ℝ) ≤ n := by linarith
      exact_mod_cast this
  have hN : Nice R := by
    refine ⟨fun i => ?_, near, h.noncongruent⟩
    have h1 := hlow i
    obtain ⟨h2, h3⟩ := hle i
    simp only [Rect.area] at h1
    constructor
    · by_contra h4
      have h5 : (R i).w * (R i).h ≤ 1000 * n := Nat.mul_le_mul (by omega) h3
      nlinarith
    · by_contra h4
      have h5 : (R i).w * (R i).h ≤ n * 1000 := Nat.mul_le_mul h2 (by omega)
      nlinarith
  exact no_tiling hT (fun ρ P => leaf_false hn hT hN ρ P)

/-! ### The construction of O'Kuhn and Slaughter -/

/-- the seven rectangles, with `p = q + 2 v`, `7 q - p = 2 u` -/
noncomputable def con (q u v : ℕ) : Fin 7 → Rect :=
  ![⟨14 * u, 0, 7 * (9 * q + 2 * v), 5 * (q + 2 * u)⟩,
    ⟨0, 0, 14 * u, 15 * (4 * q + v)⟩,
    ⟨0, 15 * (4 * q + v), 56 * q + 14 * v, 15 * u⟩,
    ⟨56 * q + 14 * v, 5 * (6 * q + 2 * u), 7 * (q + 2 * u), 5 * (9 * q + 2 * v)⟩,
    ⟨42 * q, 5 * (q + 2 * u), 63 * q, 25 * q⟩,
    ⟨14 * u, 5 * (q + 2 * u), 14 * v, 25 * (q + v)⟩,
    ⟨42 * q, 5 * (6 * q + 2 * u), 14 * (q + v), 25 * v⟩]

theorem con_mondrian {q u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : u + v = 3 * q) :
    IsMondrian (105 * q) (con q u v) := by
  have hq : 0 < q := by omega
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (u : ℝ) = 3 * q - v := by
    have : (u : ℝ) + v = 3 * q := by exact_mod_cast h
    linarith
  have hvq : (v : ℝ) < 3 * q := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [con] <;> omega
  · ext ⟨x, y⟩
    simp only [mem_iUnion, Rect.region, mem_prod, mem_Icc, Fin.exists_fin_succ, con]
    simp
    rw [h']
    constructor
    · rintro (h | h | h | h | h | h | h) <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      by_cases c1 : y ≤ 15 * (4 * q + v)
      · by_cases c2 : x ≤ 14 * (3 * q - v)
        · right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        by_cases c3 : y ≤ 5 * (q + 2 * (3 * q - v))
        · left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        by_cases c4 : x ≤ 42 * q
        · right; right; right; right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        by_cases c5 : y ≤ 5 * (6 * q + 2 * (3 * q - v))
        · right; right; right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        by_cases c6 : x ≤ 56 * q + 14 * v
        · right; right; right; right; right; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        · right; right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · by_cases c6 : x ≤ 56 * q + 14 * v
        · right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
        · right; right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro i j hij
    rw [interior_region, interior_region, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩ ⟨⟨k1, k2⟩, k3, k4⟩
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (simp [con] at h1 h2 h3 h4 k1 k2 k3 k4; rw [h'] at *; linarith)
  · intro i j hij hc
    have hu2 : u = 3 * q - v := by omega
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (simp [con, Rect.Congruent] at hc; omega)

theorem con_defect {q u v : ℕ} (h : u + v = 3 * q) (hE : 9 * q ^ 2 = 2 * v ^ 2 + 2 * q * v + 1) :
    defect (con q u v) ≤ 280 := by
  have h' : (u : ℤ) = 3 * q - v := by omega
  have hE' : 9 * (q : ℤ) ^ 2 = 2 * (v : ℤ) ^ 2 + 2 * q * v + 1 := by exact_mod_cast hE
  have key : ∀ i, 1575 * q ^ 2 ≤ (con q u v i).area + 175 ∧
      (con q u v i).area ≤ 1575 * q ^ 2 + 105 := by
    intro i
    zify
    fin_cases i <;> simp [con, Rect.area] <;> (try rw [h']) <;> constructor <;> nlinarith
  have h1 : (⨆ i, (con q u v i).area) ≤ 1575 * q ^ 2 + 105 := ciSup_le fun i => (key i).2
  have h2 : 1575 * q ^ 2 - 175 ≤ ⨅ i, (con q u v i).area :=
    le_ciInf fun i => by have := (key i).1; omega
  unfold defect
  omega

/-- infinitely many solutions of the Pell type equation, in the variables `q`, `v` -/
theorem pell (N : ℕ) : ∃ q v : ℕ, N ≤ q ∧ 0 < v ∧ v < 3 * q ∧
    9 * q ^ 2 = 2 * v ^ 2 + 2 * q * v + 1 := by
  induction N with
  | zero => exact ⟨3, 5, by norm_num⟩
  | succ N ih =>
    obtain ⟨q, v, h1, h2, h3, h4⟩ := ih
    -- `p = q + 2 v`, `(p, q) ↦ (170 p + 741 q, 39 p + 170 q)`
    refine ⟨209 * q + 78 * v, 351 * q + 131 * v, by omega, by omega, by omega, ?_⟩
    zify at h4 ⊢
    linear_combination h4

theorem solution : Statement := by
  unfold Statement
  apply le_antisymm
  · apply liminf_le_of_frequently_le'
    rw [frequently_atTop]
    intro N
    obtain ⟨q, v, h1, h2, h3, h4⟩ := pell N
    refine ⟨105 * q, by omega, ?_⟩
    have hs : (3 * q - v) + v = 3 * q := by omega
    refine (iInf₂_le (con q (3 * q - v) v) (con_mondrian (by omega) h2 hs)).trans ?_
    exact_mod_cast con_defect hs h4
  · apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop (10 ^ 6)] with n hn
    refine le_iInf₂ fun R hR => ?_
    exact_mod_cast lower hn hR

