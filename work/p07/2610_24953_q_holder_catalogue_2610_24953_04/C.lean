
/-! ### Consequences for the frequency function -/

lemma avg_neg_pt (h : Good f) (x r : ℝ) : avg f (-x) r = - avg f x r := by
  unfold avg
  split_ifs with h0
  · exact h.odd x
  · have : ∫ t in (-x - r)..(-x + r), f t = - ∫ t in (x - r)..(x + r), f t := by
      rw [h.int, h.int, show -x + r = -(x - r) by ring, show -x - r = -(x + r) by ring,
        h.even, h.even]; ring
    rw [this]; ring

lemma avg_neg_fun (x r : ℝ) : avg (fun t => - f t) x r = - avg f x r := by
  unfold avg
  split_ifs with h0
  · rfl
  · rw [integral_neg]; ring

lemma freq_neg (h : Good f) (x : ℝ) : freq (fun t => - f t) x = freq f (-x) := by
  unfold freq
  simp only [avg_neg_fun, avg_neg_pt h]

lemma avg_bdd {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x r : ℝ) (hr : 0 ≤ r) : avg f x r ≤ B := by
  unfold avg
  split_ifs with h0
  · exact (abs_le.1 (hB x)).2
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    have := norm_integral_le_of_norm_le_const (a := x - r) (b := x + r) (f := f) (C := B)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hB t)
    rw [Real.norm_eq_abs, show x + r - (x - r) = 2 * r by ring, abs_of_pos (show 0 < 2 * r by linarith)] at this
    have h2 := (abs_le.1 this).2
    rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith

lemma freq_mem {B : ℝ} (hB : ∀ x, |f x| ≤ B) {x : ℝ} {C : Set ℝ} (hC : C.Finite)
    (hx : ∀ r, 0 < r → (∀ s, 0 ≤ s → avg f x s ≤ avg f x r) → r ∈ C ∨ avg f x r ≤ avg f x 0) :
    freq f x ∈ insert 0 C := by
  have hbd : BddAbove (Set.range fun s : Set.Ici (0:ℝ) => avg f x s) := by
    refine ⟨B, ?_⟩; rintro _ ⟨s, rfl⟩; exact avg_bdd hB x s s.2
  unfold freq
  set A := {r : ℝ | 0 ≤ r ∧ avg f x r = ⨆ s : Set.Ici (0 : ℝ), avg f x s} with hA
  by_cases h0 : (0:ℝ) ∈ A
  · left
    exact le_antisymm (csInf_le ⟨0, fun r hr => hr.1⟩ h0) (le_csInf ⟨0, h0⟩ fun r hr => hr.1)
  · have hsub : A ⊆ C := by
      intro r hr
      have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; exact h0 hr)
      have hm : ∀ s, 0 ≤ s → avg f x s ≤ avg f x r := by
        intro s hs; rw [hr.2]; exact le_ciSup hbd (⟨s, hs⟩ : Set.Ici (0:ℝ))
      rcases hx r hr0 hm with h1 | h1
      · exact h1
      · exact absurd ⟨le_rfl, le_antisymm (by rw [← hr.2]; exact hm 0 le_rfl)
          (by rw [← hr.2]; exact h1)⟩ h0
    rcases A.eq_empty_or_nonempty with he | hne
    · left; rw [he]; exact Real.sInf_empty
    · right; exact hsub (hne.csInf_mem (hC.subset hsub))

lemma avg_per {P : ℝ} (hP : Function.Periodic f P) (n : ℤ) (x r : ℝ) :
    avg f (x - n * P) r = avg f x r := by
  have hn : ∀ t, f (t - n * P) = f t := fun t => hP.sub_int_mul_eq n
  unfold avg
  split_ifs with h0
  · exact hn x
  · have : ∫ t in (x - r)..(x + r), f t = ∫ t in (x - r)..(x + r), f (t - n * P) := by
      simp only [hn]
    rw [this, integral_comp_sub_right (fun t => f t)]
    congr 2 <;> ring

lemma freq_finite (h : Good f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : (Set.range (freq f)).Finite := by
  have p1 := pi_lo
  have hP : (0:ℝ) < 2 * π + 1/5 := by linarith
  have hfin : (insert 0 Crit ∪ freq f '' {0, 1/10, π, π + 1/10, -(1/10), -π, -(π + 1/10)}).Finite :=
    (crit_finite.insert 0).union (Set.Finite.image _ (by simp))
  refine hfin.subset ?_
  rintro _ ⟨x, rfl⟩
  set n := round (x / (2 * π + 1/5)) with hn
  have hz := abs_sub_round (x / (2 * π + 1/5))
  have hz' : |x - n * (2 * π + 1/5)| ≤ π + 1/10 := by
    have : x - n * (2 * π + 1/5) = (x / (2 * π + 1/5) - n) * (2 * π + 1/5) := by field_simp
    rw [this, abs_mul, abs_of_pos hP]; nlinarith
  have hfr : freq f x = freq f (x - n * (2 * π + 1/5)) := by
    unfold freq; simp only [avg_per (P := 2 * π + 1/5) h.per]
  rw [hfr]
  set z := x - n * (2 * π + 1/5)
  by_cases hE : z ∈ ({0, 1/10, π, π + 1/10, -(1/10), -π, -(π + 1/10)} : Set ℝ)
  · right; exact ⟨z, hE, rfl⟩
  left
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hE
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hE
  rw [abs_le] at hz'
  apply freq_mem hB crit_finite
  intro r hr hm
  rcases lt_or_gt_of_ne e1 with hh | hh
  · have hav : ∀ s, avg f z s = - avg f (-z) s := by
      intro s; rw [avg_neg_pt h]; ring
    have := h.min (y := -z) (r := r) (by linarith)
      (lt_of_le_of_ne (by linarith) (fun hc => e7 (by linarith)))
      (fun hc => e5 (by linarith)) (fun hc => e6 (by linarith)) hr
      (fun s hs => by have := hm s hs; rw [hav s, hav r] at this; linarith)
    rcases this with h1 | h1
    · exact Or.inl h1
    · right; rw [hav r, hav 0]; linarith
  · left
    exact h.max hh (lt_of_le_of_ne hz'.2 e4) e2 e3 hr hm

/-! ### Construction -/

/-- one period of the example -/
noncomputable def F (z : ℝ) : ℝ :=
  if 0 ≤ z then Max.max (-s0 * z) (sin (z - 1/10)) else Min.min (-s0 * z) (sin (z + 1/10))

/-- The counterexample: the `(2π+1/5)`-periodic extension of `F` on `[-(π+1/10), π+1/10]`. -/
noncomputable def ex (x : ℝ) : ℝ := F (x - round (x / (2 * π + 1/5)) * (2 * π + 1/5))

lemma F_pos {z : ℝ} (hz : 0 ≤ z) : F z = Max.max (-s0 * z) (sin (z - 1/10)) := ite_eq_left hz

lemma F_odd (z : ℝ) : F (-z) = - F z := by
  have key : ∀ z, 0 < z → F (-z) = - F z := by
    intro z hz
    unfold F
    rw [ite_eq_right (by linarith), ite_eq_left hz.le, ← min_neg_neg,
      show -z + 1/10 = -(z - 1/10) by ring, sin_neg, mul_neg]
  rcases lt_trichotomy z 0 with h | h | h
  · have := key (-z) (by linarith)
    rw [neg_neg] at this; linarith
  · subst h
    have : F 0 = 0 := by
      rw [F_pos le_rfl, mul_zero, max_eq_left]
      rw [zero_sub, sin_neg]
      linarith [sin_pos_of_pos_of_lt_pi (x := 1/10) (by norm_num) (by linarith [pi_lo])]
    simp [this]
  · exact key z h

lemma F_zero : F 0 = 0 := by
  have := F_odd 0; rw [neg_zero] at this; linarith

lemma F_lip_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : |F b - F a| ≤ 9 * (b - a) := by
  rw [F_pos ha, F_pos (ha.trans hab)]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [abs_le]; constructor <;> nlinarith [s0_gt, s0_lt]
  · refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith)]; linarith

lemma F_lip {a b : ℝ} (hab : a ≤ b) : |F b - F a| ≤ 9 * (b - a) := by
  rcases le_total 0 a with ha | ha
  · exact F_lip_pos ha hab
  · rcases le_total b 0 with hb | hb
    · have := F_lip_pos (a := -b) (b := -a) (by linarith) (by linarith)
      rw [F_odd, F_odd] at this
      rw [show F b - F a = -F a - -F b by ring]; linarith
    · have h1 := F_lip_pos (a := 0) (b := -a) le_rfl (by linarith)
      have h2 := F_lip_pos (a := 0) (b := b) le_rfl hb
      rw [F_odd, F_zero] at h1
      rw [F_zero] at h2
      rw [abs_le] at *
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma F_L : F (π + 1/10) = 0 := by
  have p1 := pi_lo
  rw [F_pos (by linarith), show π + 1/10 - 1/10 = π by ring, sin_pi, max_eq_right]
  nlinarith [s0_gt]

lemma F_L' : F (-(π + 1/10)) = 0 := by rw [F_odd, F_L, neg_zero]

lemma round_near (x : ℝ) :
    |x - round (x / (2 * π + 1/5)) * (2 * π + 1/5)| ≤ π + 1/10 := by
  have p1 := pi_lo
  have hP : (0:ℝ) < 2 * π + 1/5 := by linarith
  have hz := abs_sub_round (x / (2 * π + 1/5))
  have : x - round (x / (2 * π + 1/5)) * (2 * π + 1/5)
      = (x / (2 * π + 1/5) - round (x / (2 * π + 1/5))) * (2 * π + 1/5) := by field_simp
  rw [this, abs_mul, abs_of_pos hP]; nlinarith

lemma ex_eq (x : ℝ) (n : ℤ) (hn : |x - n * (2 * π + 1/5)| ≤ π + 1/10) :
    ex x = F (x - n * (2 * π + 1/5)) := by
  have p1 := pi_lo
  have hm := round_near x
  unfold ex
  set m := round (x / (2 * π + 1/5))
  rw [abs_le] at hn hm
  rcases lt_trichotomy m n with h | h | h
  · have h1 : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
    have e1 : x - m * (2 * π + 1/5) = π + 1/10 := by nlinarith [hn.1, hm.2]
    have e2 : x - n * (2 * π + 1/5) = -(π + 1/10) := by nlinarith [hn.1, hm.2]
    rw [e1, e2, F_L, F_L']
  · rw [h]
  · have h1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    have e1 : x - m * (2 * π + 1/5) = -(π + 1/10) := by nlinarith [hn.2, hm.1]
    have e2 : x - n * (2 * π + 1/5) = π + 1/10 := by nlinarith [hn.2, hm.1]
    rw [e1, e2, F_L, F_L']

lemma ex_lip {x y : ℝ} (hxy : x ≤ y) : |ex y - ex x| ≤ 9 * (y - x) := by
  have p1 := pi_lo
  have hx := round_near x
  have hy := round_near y
  have hmono : round (x / (2 * π + 1/5)) ≤ round (y / (2 * π + 1/5)) := by
    rw [round_eq, round_eq]
    apply Int.floor_mono
    have := div_le_div_of_nonneg_right hxy (show (0:ℝ) ≤ 2 * π + 1/5 by linarith)
    linarith
  unfold ex
  set n := round (x / (2 * π + 1/5))
  set m := round (y / (2 * π + 1/5))
  rw [abs_le] at hx hy
  rcases eq_or_lt_of_le hmono with h | h
  · rw [← h]
    have := F_lip (a := x - n * (2 * π + 1/5)) (b := y - n * (2 * π + 1/5)) (by linarith)
    linarith
  · have h1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    have a1 := F_lip (a := x - n * (2 * π + 1/5)) (b := π + 1/10) hx.2
    have a2 := F_lip (a := -(π + 1/10)) (b := y - m * (2 * π + 1/5)) (by linarith [hy.1])
    rw [F_L] at a1
    rw [F_L'] at a2
    rw [abs_le] at *
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

lemma ex_good : Good ex := by
  have p1 := pi_lo
  have hsin : ∀ z, 1/100 ≤ z → z ≤ π + 1/10 → F z = sin (z - 1/10) := by
    intro z h1 h2
    rw [F_pos (by linarith)]
    apply max_eq_right
    rcases le_total z (1/10) with h3 | h3
    · have a1 : sin (1/10 - z) ≤ sin (9/100) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have a2 : sin (z - 1/10) = - sin (1/10 - z) := by rw [← sin_neg]; congr 1; ring
      have a3 : sin (9/100) = s0 / 100 := by unfold s0; ring
      rw [a2]; nlinarith [s0_gt]
    · have := sin_nonneg_of_nonneg_of_le_pi (x := z - 1/10) (by linarith) (by linarith)
      nlinarith [s0_gt]
  have harc : ∀ z, 0 ≤ z → z ≤ 1/100 → F z = - s0 * z := by
    intro z h1 h2
    rw [F_pos h1]
    apply max_eq_left
    have a1 : sin (9/100) ≤ sin (1/10 - z) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have a2 : sin (z - 1/10) = - sin (1/10 - z) := by rw [← sin_neg]; congr 1; ring
    have a3 : sin (9/100) = s0 / 100 := by unfold s0; ring
    rw [a2]; nlinarith [s0_gt]
  constructor
  · have : LipschitzWith 9 ex := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total x y with h | h
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]; exact ex_lip h
      · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact ex_lip h
    exact this.continuous
  · intro x
    have hx := round_near x
    have e : -x - ((-round (x / (2 * π + 1/5)) : ℤ) : ℝ) * (2 * π + 1/5)
        = -(x - round (x / (2 * π + 1/5)) * (2 * π + 1/5)) := by push_cast; ring
    rw [ex_eq (-x) (-round (x / (2 * π + 1/5))) (by rw [e, abs_neg]; exact hx), e, F_odd]; rfl
  · intro x
    have hx := round_near x
    have e : x + (2 * π + 1/5) - ((round (x / (2 * π + 1/5)) + 1 : ℤ) : ℝ) * (2 * π + 1/5)
        = x - round (x / (2 * π + 1/5)) * (2 * π + 1/5) := by push_cast; ring
    rw [ex_eq _ (round (x / (2 * π + 1/5)) + 1) (by rw [e]; exact hx), e]; rfl
  · intro x hx
    have hx' := abs_le.1 hx
    have := ex_eq x 0 (by rw [abs_le]; push_cast; constructor <;> linarith [hx'.1, hx'.2])
    rw [this]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rcases le_total 0 x with h | h
    · exact harc x h hx'.2
    · have := harc (-x) (by linarith) (by linarith [hx'.1])
      rw [F_odd] at this; linarith
  · intro x h1 h2
    rcases le_total x (π + 1/10) with h | h
    · have := ex_eq x 0 (by rw [abs_le]; push_cast; constructor <;> linarith)
      rw [this]
      simp only [Int.cast_zero, zero_mul, sub_zero]
      exact hsin x h1 h
    · have := ex_eq x 1 (by rw [abs_le]; push_cast; constructor <;> linarith)
      rw [this]
      have e : x - ((1:ℤ):ℝ) * (2 * π + 1/5) = -(2 * π + 1/5 - x) := by push_cast; ring
      rw [e, F_odd, hsin _ (by linarith) (by linarith), ← sin_neg,
        show -(2 * π + 1/5 - x - 1/10) = (x - 1/10) - 2 * π by ring, sin_sub_two_pi]

lemma ex_bdd (x : ℝ) : |ex x| ≤ 36 := by
  have hx := abs_le.1 (round_near x)
  have p2 := pi_hi
  unfold ex
  set z := x - round (x / (2 * π + 1/5)) * (2 * π + 1/5)
  rcases le_total 0 z with h | h
  · have := F_lip h
    rw [F_zero, sub_zero] at this; linarith [hx.2]
  · have := F_lip h
    rw [F_zero, zero_sub, abs_neg] at this; linarith [hx.1]

lemma ex_not_sin (a b c d : ℝ) (h : ∀ x, ex x = a + b * sin (c * x + d)) : False := by
  have p1 := pi_lo
  have g := ex_good
  have hd : HasDerivAt ex (b * (cos (c * (1/100) + d) * (c * 1))) (1/100) := by
    have : ex = fun x => a + b * sin (c * x + d) := funext h
    rw [this]
    exact (((((hasDerivAt_id (1/100:ℝ)).const_mul c).add_const d).sin).const_mul b).const_add a
  have h1 : HasDerivWithinAt ex (-s0) (Icc 0 (1/100)) (1/100) := by
    have : HasDerivAt (fun x : ℝ => -s0 * x) (-s0) (1/100) := by
      simpa using (hasDerivAt_id (1/100:ℝ)).const_mul (-s0)
    exact this.hasDerivWithinAt.congr
      (fun x hx => g.arc x (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)) (g.arc _ (by norm_num [abs_le]))
  have h2 : HasDerivWithinAt ex (cos (1/100 - 1/10)) (Icc (1/100) 1) (1/100) := by
    have : HasDerivAt (fun x : ℝ => sin (x - 1/10)) (cos (1/100 - 1/10)) (1/100) :=
      (hasDerivAt_sin _).comp_sub_const _ _
    exact this.hasDerivWithinAt.congr
      (fun x hx => g.sn x hx.1 (by linarith [hx.2])) (g.sn _ le_rfl (by linarith))
  have u1 := (uniqueDiffOn_Icc (show (0:ℝ) < 1/100 by norm_num) (1/100) (by norm_num)).eq_deriv _
    h1 hd.hasDerivWithinAt
  have u2 := (uniqueDiffOn_Icc (show (1/100:ℝ) < 1 by norm_num) (1/100) (by norm_num)).eq_deriv _
    h2 hd.hasDerivWithinAt
  have hc : 0 < cos (1/100 - 1/10) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith [s0_gt]

open scoped NNReal

lemma ex_holder (α : ℝ≥0) (h0 : 0 < α) (h1 : α ≤ 1) : ∃ C : ℝ≥0, HolderWith C α ex := by
  refine ⟨72, ?_⟩
  intro x y
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hl : dist (ex x) (ex y) ≤ 9 * dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]; exact ex_lip h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact ex_lip h
  have h72 : ((72:ℝ≥0):ℝ) = 72 := by norm_num
  rw [h72]
  have hα : (0:ℝ) < α := by exact_mod_cast h0
  have hα1 : (α:ℝ) ≤ 1 := by exact_mod_cast h1
  rcases le_total (dist x y) 1 with h | h
  · have : dist x y ≤ dist x y ^ (α:ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h3 | h3
      · rw [← h3]; exact Real.rpow_nonneg le_rfl _
      · calc dist x y = dist x y ^ (1:ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h3 h hα1
    have := dist_nonneg (x := x) (y := y)
    nlinarith
  · have h3 : 1 ≤ dist x y ^ (α:ℝ) := Real.one_le_rpow h hα.le
    have h4 : dist (ex x) (ex y) ≤ 72 := by
      rw [Real.dist_eq]
      have a1 := abs_le.1 (ex_bdd x)
      have a2 := abs_le.1 (ex_bdd y)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    linarith

/-- The rigidity question for the joint range of the frequency functions
(Steinerberger, arXiv:1410.0588, remark after Theorem 2; Garzón–Madrid, arXiv:2610.24953,
Hölder-class question), in its weakest form: for at least one Hölder exponent `0 < α ≤ 1`, every
periodic `f : ℝ → ℝ` of class `C^α` for which `R(f) ∪ R(-f)` (the set of all values of `r_f` and
`r_{-f}`) is finite is a single frequency `f(x) = a + b sin (c x + d)`.
Its negation says that rigidity fails for every exponent `α ∈ (0, 1]`. -/
def Statement : Prop :=
  ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ f : ℝ → ℝ,
    (∃ C : ℝ≥0, HolderWith C α f) →
    (∃ P : ℝ, 0 < P ∧ Function.Periodic f P) →
    (Set.range (freq f) ∪ Set.range (freq (fun x => - f x))).Finite →
    ∃ a b c d : ℝ, ∀ x, f x = a + b * sin (c * x + d)

/-- The answer is negative for every exponent. -/
theorem solution : ¬ Statement := by
  rintro ⟨α, h0, h1, H⟩
  have hfin := freq_finite ex_good ex_bdd
  obtain ⟨a, b, c, d, h⟩ := H ex (ex_holder α h0 h1)
    ⟨2 * π + 1/5, by linarith [pi_lo], ex_good.per⟩ (by
      refine hfin.union (hfin.subset ?_)
      rintro _ ⟨x, rfl⟩
      exact ⟨-x, (freq_neg ex_good x).symm⟩)
  exact ex_not_sin a b c d h
