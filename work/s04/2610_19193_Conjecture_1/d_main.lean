
/-! ### Lower bound -/

theorem interior_region (R : Rect) : interior R.region = Ioo R.l R.r ×ˢ Ioo R.b R.t := by
  rw [Rect.region, interior_prod_eq, interior_Icc, interior_Icc]

/-- a Mondrian partition is a half-open tiling -/
theorem IsMondrianPartition.tile {n : ℕ} {P : Finset Rect} (h : IsMondrianPartition n P) :
    Tile n n P := by
  have hsz : ∀ R ∈ P, R.l < R.r ∧ R.b < R.t := by
    intro R hR
    obtain ⟨w, k, hw, hk, h1, h2⟩ := h.int_sides R hR
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Rect.width, Rect.height] at h1 h2
    constructor <;> linarith
  have hin : ∀ R ∈ P, R.region ⊆ Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n := by
    intro R hR
    rw [← h.cover]
    exact Set.subset_biUnion_of_mem (u := fun R : Rect => R.region) hR
  constructor
  · intro R hR
    obtain ⟨h1, h2⟩ := hsz R hR
    have a1 := hin R hR (show ((R.l, R.b) : ℝ × ℝ) ∈ R.region from
      ⟨⟨le_rfl, h1.le⟩, ⟨le_rfl, h2.le⟩⟩)
    have a2 := hin R hR (show ((R.r, R.t) : ℝ × ℝ) ∈ R.region from
      ⟨⟨h1.le, le_rfl⟩, ⟨h2.le, le_rfl⟩⟩)
    exact ⟨a1.1.1, h1, a2.1.2, a1.2.1, h2, a2.2.2⟩
  · intro R hR S hS hne
    have hd := h.disjoint R hR S hS hne
    obtain ⟨h1, h2⟩ := hsz R hR
    obtain ⟨h3, h4⟩ := hsz S hS
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2, c3, c4⟩ := hcon
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt (lt_min h1 c2) (lt_min c1 h3))
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt (lt_min h2 c4) (lt_min c3 h4))
    rw [max_lt_iff] at hu1 hv1
    rw [lt_min_iff] at hu2 hv2
    rw [interior_region, interior_region] at hd
    exact Set.disjoint_left.1 hd (show ((u, v) : ℝ × ℝ) ∈ _ from
      ⟨⟨hu1.1, hu2.1⟩, ⟨hv1.1, hv2.1⟩⟩) ⟨⟨hu1.2, hu2.2⟩, ⟨hv1.2, hv2.2⟩⟩
  · intro u v hu hu' hv hv'
    -- a slightly shifted point
    have shift : ∀ z w : ℝ, ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), (z < w → z + e < w) := by
      intro z w
      by_cases hzw : z < w
      · have : ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), e < w - z :=
          eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))
        filter_upwards [this] with e he _
        linarith
      · exact Eventually.of_forall fun e h => absurd h hzw
    have hall : ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), ∀ R ∈ P,
        (u < R.l → u + e < R.l) ∧ (v < R.b → v + e < R.b) := by
      rw [Finset.eventually_all]
      intro R _
      exact (shift u R.l).and (shift v R.b)
    obtain ⟨e, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
      (((shift u n).and (shift v n)).and hall |>.and self_mem_nhdsWithin).exists
    have he : 0 < e := h4
    have hmem : ((u + e, v + e) : ℝ × ℝ) ∈ ⋃ R ∈ P, R.region := by
      rw [h.cover]
      exact ⟨⟨by simp only; linarith, (h1 hu').le⟩, ⟨by simp only; linarith, (h2 hv').le⟩⟩
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨R, hR, ⟨⟨g1, g2⟩, ⟨g3, g4⟩⟩⟩ := hmem
    simp only at g1 g2 g3 g4
    obtain ⟨k1, k2⟩ := h3 R hR
    refine ⟨R, hR, ?_, by linarith, ?_, by linarith⟩
    · by_contra hcon
      linarith [k1 (not_le.1 hcon)]
    · by_contra hcon
      linarith [k2 (not_le.1 hcon)]

theorem area_diff_le_defect (P : Finset Rect) (R S : Rect) (hR : R ∈ P) (hS : S ∈ P) :
    R.area - S.area ≤ defect P := by
  have hfin : (Rect.area '' (P : Set Rect)).Finite := P.finite_toSet.image _
  have h1 := le_csSup hfin.bddAbove (Set.mem_image_of_mem Rect.area (Finset.mem_coe.2 hR))
  have h2 := csInf_le hfin.bddBelow (Set.mem_image_of_mem Rect.area (Finset.mem_coe.2 hS))
  unfold defect
  linarith

open Classical in
theorem lower (n : ℕ) (hn : 1000000000 ≤ n) (P : Finset Rect) (hP : IsMondrianPartition n P)
    (hc : P.card = 7) : 280 ≤ defect P := by
  by_contra hlt
  push Not at hlt
  have hnR : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hT := hP.tile
  obtain ⟨τ, x, y, hτ, hr⟩ := exists_type 6 n n (by linarith) (by linarith) P hT hc
  have hdiff : ∀ i ∈ τ, ∀ j ∈ τ, |(ev x y i).area - (ev x y j).area| < 280 := by
    intro i hi j hj
    have h1 := area_diff_le_defect P _ _ ((hr.mem _).2 ⟨i, hi, rfl⟩) ((hr.mem _).2 ⟨j, hj, rfl⟩)
    have h2 := area_diff_le_defect P _ _ ((hr.mem _).2 ⟨j, hj, rfl⟩) ((hr.mem _).2 ⟨i, hi, rfl⟩)
    rw [abs_lt]
    constructor <;> linarith
  -- integer sides
  have hint : ∀ i ∈ τ, ∃ w h : ℤ, 0 < w ∧ 0 < h ∧ (ev x y i).width = w ∧ (ev x y i).height = h := by
    intro i hi
    obtain ⟨w, h, h1, h2, h3, h4⟩ := hP.int_sides _ ((hr.mem _).2 ⟨i, hi, rfl⟩)
    exact ⟨w, h, by exact_mod_cast h1, by exact_mod_cast h2, by rw [h3]; simp, by rw [h4]; simp⟩
  have hpos : ∀ i ∈ τ, x i.l < x i.r ∧ y i.b < y i.t := by
    intro i hi
    have := hT.pos _ ((hr.mem _).2 ⟨i, hi, rfl⟩)
    exact ⟨this.2.1, this.2.2.2.2.1⟩
  -- length and injectivity
  have hlen : ∀ σ ∈ types 7, σ.length = 7 := by decide +kernel
  have hPim : (τ.map (ev x y)).toFinset = P := by
    ext R
    rw [List.mem_toFinset, List.mem_map, hr.mem]
  have hnd : (τ.map (ev x y)).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    change (τ.map (ev x y)).toFinset.card = (τ.map (ev x y)).length
    rw [hPim, hc, List.length_map, hlen τ hτ]
  have hinj : ∀ i ∈ τ, ∀ j ∈ τ, i ≠ j → ¬ (ev x y i).Congruent (ev x y j) := by
    intro i hi j hj hne
    apply hP.noncongruent _ ((hr.mem _).2 ⟨i, hi, rfl⟩) _ ((hr.mem _).2 ⟨j, hj, rfl⟩)
    intro he
    exact hne (List.inj_on_of_nodup_map hnd hi hj he)
  -- areas are large
  have hbig : ∀ i ∈ τ, 280 ≤ (ev x y i).width ∧ 280 ≤ (ev x y i).height := by
    -- two of eight diagonal points lie in the same rectangle
    have hpt : ∀ j : Fin 8, ∃ R ∈ P, R.l ≤ (j : ℕ) * (n / 8 : ℝ) ∧ (j : ℕ) * (n / 8 : ℝ) < R.r ∧
        R.b ≤ (j : ℕ) * (n / 8 : ℝ) ∧ (j : ℕ) * (n / 8 : ℝ) < R.t := by
      intro j
      have h1 : ((j : ℕ) : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.2
      have h2 : (j : ℕ) * (n / 8 : ℝ) < n := by nlinarith
      exact hT.cov _ _ (by positivity) h2 (by positivity) h2
    choose F hF1 hF2 using hpt
    obtain ⟨j, -, k, -, hjk, hFe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin 8))) (t := P) (f := F) (by rw [hc]; simp)
      (fun j _ => hF1 j)
    have hlarge : ∃ R ∈ P, (n : ℝ) ^ 2 / 64 ≤ R.area := by
      have main : ∀ j k : Fin 8, j < k → F j = F k → (n : ℝ) ^ 2 / 64 ≤ (F j).area := by
        intro j k hlt he
        have h1 := hF2 j
        have h2 := hF2 k
        rw [← he] at h2
        have h3 : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hlt
        have h4 : (n / 8 : ℝ) ≤ (F j).width := by simp only [Rect.width]; nlinarith
        have h5 : (n / 8 : ℝ) ≤ (F j).height := by simp only [Rect.height]; nlinarith
        calc (n : ℝ) ^ 2 / 64 = (n / 8) * (n / 8) := by ring
          _ ≤ (F j).width * (F j).height :=
            mul_le_mul h4 h5 (by positivity) (le_trans (by positivity) h4)
      rcases lt_or_gt_of_ne hjk with h | h
      · exact ⟨F j, hF1 j, main j k h hFe⟩
      · exact ⟨F k, hF1 k, main k j h hFe.symm⟩
    obtain ⟨R, hR, hRa⟩ := hlarge
    intro i hi
    have hiP := (hr.mem _).2 ⟨i, hi, rfl⟩
    have h1 := area_diff_le_defect P _ _ hR hiP
    have hq := hT.pos _ hiP
    have hw0 : 0 < (ev x y i).width := by simp only [Rect.width]; linarith
    have hh0 : 0 < (ev x y i).height := by simp only [Rect.height]; linarith
    have hw1 : (ev x y i).width ≤ n := by simp only [Rect.width]; linarith
    have hh1 : (ev x y i).height ≤ n := by simp only [Rect.height]; linarith
    have h2 : (n : ℝ) ^ 2 / 64 - 280 < (ev x y i).width * (ev x y i).height := by
      have : (ev x y i).area = (ev x y i).width * (ev x y i).height := rfl
      linarith
    constructor
    · by_contra hcon
      push Not at hcon
      nlinarith
    · by_contra hcon
      push Not at hcon
      nlinarith
  have hok : Ok τ := by
    have hnd' : τ.Nodup := hnd.of_map _
    refine (List.Pairwise.and_mem.1 hnd').imp ?_
    rintro i j ⟨hi, hj, hne⟩
    have hnc := hinj i hi j hj hne
    have hdf := hdiff i hi j hj
    obtain ⟨w, h, -, -, e1, e2⟩ := hint i hi
    obtain ⟨w', h', -, -, e3, e4⟩ := hint j hj
    obtain ⟨b1, b2⟩ := hbig i hi
    constructor
    · rintro ⟨g1, g2⟩
      have hw : (ev x y i).width = (ev x y j).width := by simp only [ev, Rect.width, g1, g2]
      have hne' : h - h' ≠ 0 := by
        intro h0
        apply hnc
        left
        refine ⟨hw, ?_⟩
        rw [e2, e4]
        exact_mod_cast (by omega : h = h')
      have h1 : (1 : ℝ) ≤ |((h - h' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne'
      have h2 : (ev x y i).area - (ev x y j).area = (ev x y i).width * ((h - h' : ℤ) : ℝ) := by
        simp only [Rect.area]; rw [← hw, e2, e4]; push_cast; ring
      rw [h2, abs_mul, abs_of_pos (by linarith)] at hdf
      nlinarith
    · rintro ⟨g1, g2⟩
      have hw : (ev x y i).height = (ev x y j).height := by simp only [ev, Rect.height, g1, g2]
      have hne' : w - w' ≠ 0 := by
        intro h0
        apply hnc
        left
        refine ⟨?_, hw⟩
        rw [e1, e3]
        exact_mod_cast (by omega : w = w')
      have h1 : (1 : ℝ) ≤ |((w - w' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne'
      have h2 : (ev x y i).area - (ev x y j).area = (ev x y i).height * ((w - w' : ℤ) : ℝ) := by
        simp only [Rect.area]; rw [← hw, e1, e3]; push_cast; ring
      rw [h2, abs_mul, abs_of_pos (by linarith)] at hdf
      nlinarith
  obtain ⟨c, hcc, rfl⟩ := certs_complete τ hτ hok
  have hclose := close c hcc n hnR x y hr.x0 hr.x1 hr.y0 hr.y1 hpos
    (fun i hi j hj => (hdiff i hi j hj).le)
  obtain ⟨-, -, -, -, -, -, hfin⟩ := certs_good c hcc
  unfold GoodFin at hfin
  split at hfin
  · -- congruent pair
    obtain ⟨i, hi, j, hj, hne, g1, g2⟩ := hfin
    obtain ⟨w, h, -, -, e1, e2⟩ := hint i hi
    obtain ⟨w', h', -, -, e3, e4⟩ := hint j hj
    obtain ⟨c1, c2⟩ := hclose i hi
    obtain ⟨c3, c4⟩ := hclose j hj
    rw [e1, g1, abs_lt] at c1
    rw [e2, g2, abs_lt] at c2
    rw [e3, abs_lt] at c3
    rw [e4, abs_lt] at c4
    have z1 := int_zero (w - w') (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have z2 := int_zero (h - h') (by push_cast; rw [abs_lt]; constructor <;> linarith)
    apply hinj i hi j hj hne
    left
    rw [e1, e2, e3, e4, sub_eq_zero.1 z1, sub_eq_zero.1 z2]
    exact ⟨rfl, rfl⟩
  · -- the `√19` tiling
    rename_i f i1 i2 i4 i5 i6 _
    obtain ⟨m1, m2, m4, m5, m6, r1, r2, r3, r4, r5, r6⟩ := hfin
    -- oriented side lengths
    have hor : ∀ i ∈ c.τ, ∃ w h : ℤ, 0 < h ∧ (ev x y i).area = ((w * h : ℤ) : ℝ) ∧
        |(w : ℝ) - n * val c.d (if f then dh c i else dw c i)| < 1 / 1000 ∧
        |(h : ℝ) - n * val c.d (if f then dw c i else dh c i)| < 1 / 1000 := by
      intro i hi
      obtain ⟨w, h, p1, p2, e1, e2⟩ := hint i hi
      obtain ⟨c1, c2⟩ := hclose i hi
      rw [e1] at c1
      rw [e2] at c2
      cases f
      · exact ⟨w, h, p2, by rw [Rect.area, e1, e2]; push_cast; ring, by simpa using c1,
          by simpa using c2⟩
      · exact ⟨h, w, p1, by rw [Rect.area, e1, e2]; push_cast; ring, by simpa using c2,
          by simpa using c1⟩
    obtain ⟨w1, h1, -, -, u1, -⟩ := hor i1 m1
    obtain ⟨w2, h2, -, A2, u2, v2⟩ := hor i2 m2
    obtain ⟨w4, h4, -, -, -, v4⟩ := hor i4 m4
    obtain ⟨w5, h5, p5, -, u5, v5⟩ := hor i5 m5
    obtain ⟨w6, h6, -, A6, u6, v6⟩ := hor i6 m6
    replace r1 := congrArg (val c.d) r1
    replace r2 := congrArg (val c.d) r2
    replace r3 := congrArg (val c.d) r3
    replace r4 := congrArg (val c.d) r4
    replace r5 := congrArg (val c.d) r5
    replace r6 := congrArg (val c.d) r6
    simp only [val_smul, val_sub] at r1 r2 r3 r4 r5 r6
    generalize val c.d (if f then dh c i1 else dw c i1) = W1 at *
    generalize val c.d (if f then dh c i2 else dw c i2) = W2 at *
    generalize val c.d (if f then dh c i5 else dw c i5) = W5 at *
    generalize val c.d (if f then dh c i6 else dw c i6) = W6 at *
    generalize val c.d (if f then dw c i2 else dh c i2) = H2 at *
    generalize val c.d (if f then dw c i4 else dh c i4) = H4 at *
    generalize val c.d (if f then dw c i5 else dh c i5) = H5 at *
    generalize val c.d (if f then dw c i6 else dh c i6) = H6 at *
    push_cast at r1 r2 r3 r4 r5 r6
    replace r1 := congrArg (fun z => (n : ℝ) * z) r1
    replace r2 := congrArg (fun z => (n : ℝ) * z) r2
    replace r3 := congrArg (fun z => (n : ℝ) * z) r3
    replace r4 := congrArg (fun z => (n : ℝ) * z) r4
    replace r5 := congrArg (fun z => (n : ℝ) * z) r5
    replace r6 := congrArg (fun z => (n : ℝ) * z) r6
    try simp only at r1 r2 r3 r4 r5 r6
    rw [abs_lt] at u1 u2 u5 u6 v2 v4 v5 v6
    have s1 := int_zero (25 * w5 - 63 * h5) (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s2 := int_zero (5 * w1 - 7 * h4) (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s3 := int_zero (10 * h2 - 15 * h4 + 3 * h5)
      (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s4 := int_zero (5 * w2 - 21 * h5 + 5 * w1)
      (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s5 := int_zero (w6 - w1 + w5) (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s6 := int_zero (2 * h6 - 5 * h4 + 7 * h5)
      (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have hfinal := s19_end w1 h4 w2 h2 w5 h5 w6 h6 p5 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have hd := hdiff i6 m6 i2 m2
    rw [A6, A2] at hd
    have : |w6 * h6 - w2 * h2| < 280 := by exact_mod_cast hd
    omega

/-! ### Upper bound -/

/-- arbitrarily large solutions of `p² - 19 q² = -2` -/
theorem pell (N : ℕ) : ∃ p q : ℕ, N ≤ q ∧ 3 ≤ q ∧ p ^ 2 + 2 = 19 * q ^ 2 := by
  induction N with
  | zero => exact ⟨13, 3, by norm_num, by norm_num, by norm_num⟩
  | succ N ih =>
    obtain ⟨p, q, h1, h2, h3⟩ := ih
    refine ⟨170 * p + 741 * q, 39 * p + 170 * q, by omega, by omega, ?_⟩
    nlinarith

/-- the seven rectangles of the construction -/
noncomputable def fam (p q : ℝ) : Fin 7 → Rect := ![
  ⟨7 * (7 * q - p), 105 * q, 0, 5 * (8 * q - p)⟩,
  ⟨0, 7 * (7 * q - p), 0, 15 / 2 * (7 * q + p)⟩,
  ⟨0, 7 * (7 * q + p), 15 / 2 * (7 * q + p), 105 * q⟩,
  ⟨7 * (7 * q + p), 105 * q, 5 * (13 * q - p), 105 * q⟩,
  ⟨42 * q, 105 * q, 5 * (8 * q - p), 5 * (13 * q - p)⟩,
  ⟨7 * (7 * q - p), 42 * q, 5 * (8 * q - p), 15 / 2 * (7 * q + p)⟩,
  ⟨42 * q, 7 * (7 * q + p), 5 * (13 * q - p), 15 / 2 * (7 * q + p)⟩]

set_option maxHeartbeats 4000000 in
theorem fam_cong (p q : ℝ) (hqR : 3 ≤ q) (lo : (43 / 10 : ℝ) * q < p) (hi : p < 44 / 10 * q) :
    ∀ i j, i ≠ j → ¬ (fam p q i).Congruent (fam p q j) := by
  intro i j hij hc
  fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | (simp [fam, Rect.Congruent, Rect.width, Rect.height] at hc
       rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith)

set_option maxHeartbeats 4000000 in
theorem fam_disj (p q : ℝ) (hqR : 3 ≤ q) (lo : (43 / 10 : ℝ) * q < p) (hi : p < 44 / 10 * q) (i j : Fin 7) (hne : i ≠ j) :
    Disjoint (interior (fam p q i).region) (interior (fam p q j).region) := by
  rw [interior_region, interior_region, Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  fin_cases i <;> fin_cases j <;> first
    | exact hne rfl
    | (simp [fam] at a1 a2 a3 a4 b1 b2 b3 b4; linarith)

set_option maxHeartbeats 4000000 in
theorem fam_cover (p q : ℝ) (hqR : 3 ≤ q) (lo : (43 / 10 : ℝ) * q < p) (hi : p < 44 / 10 * q) (u v : ℝ) :
    (∃ i, ((fam p q i).l ≤ u ∧ u ≤ (fam p q i).r) ∧ ((fam p q i).b ≤ v ∧ v ≤ (fam p q i).t)) ↔
      (0 ≤ u ∧ u ≤ 105 * q) ∧ (0 ≤ v ∧ v ≤ 105 * q) := by
  constructor
  · rintro ⟨i, ⟨a1, a2⟩, ⟨a3, a4⟩⟩
    fin_cases i <;> simp [fam] at a1 a2 a3 a4 <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    rcases le_total u (7 * (7 * q - p)) with ha | ha
    · rcases le_total v (15 / 2 * (7 * q + p)) with hf | hf
      · exact ⟨1, by simp [fam]; exact ⟨⟨a1, ha⟩, ⟨a3, hf⟩⟩⟩
      · exact ⟨2, by simp [fam]; exact ⟨⟨a1, by linarith⟩, ⟨hf, a4⟩⟩⟩
    · rcases le_total v (5 * (8 * q - p)) with hd | hd
      · exact ⟨0, by simp [fam]; exact ⟨⟨ha, a2⟩, ⟨a3, hd⟩⟩⟩
      · rcases le_total u (42 * q) with hb | hb
        · rcases le_total v (15 / 2 * (7 * q + p)) with hf | hf
          · exact ⟨5, by simp [fam]; exact ⟨⟨ha, hb⟩, ⟨hd, hf⟩⟩⟩
          · exact ⟨2, by simp [fam]; exact ⟨⟨a1, by linarith⟩, ⟨hf, a4⟩⟩⟩
        · rcases le_total v (5 * (13 * q - p)) with he | he
          · exact ⟨4, by simp [fam]; exact ⟨⟨hb, a2⟩, ⟨hd, he⟩⟩⟩
          · rcases le_total u (7 * (7 * q + p)) with hc | hc
            · rcases le_total v (15 / 2 * (7 * q + p)) with hf | hf
              · exact ⟨6, by simp [fam]; exact ⟨⟨hb, hc⟩, ⟨he, hf⟩⟩⟩
              · exact ⟨2, by simp [fam]; exact ⟨⟨a1, hc⟩, ⟨hf, a4⟩⟩⟩
            · exact ⟨3, by simp [fam]; exact ⟨⟨hc, a2⟩, ⟨he, a4⟩⟩⟩

set_option maxHeartbeats 2000000 in
open Classical in
theorem upper (p q : ℕ) (hq : 3 ≤ q) (h : p ^ 2 + 2 = 19 * q ^ 2) :
    ∃ P, IsMondrianPartition (105 * q) P ∧ P.card = 7 ∧ defect P ≤ 280 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hR : (p : ℝ) ^ 2 + 2 = 19 * (q : ℝ) ^ 2 := by exact_mod_cast h
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have lo : (43 / 10 : ℝ) * q < p := by
    apply lt_of_pow_lt_pow_left₀ 2 hp0
    nlinarith
  have hi : (p : ℝ) < 44 / 10 * q := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = q + 2 * m := by
    have h1 : ((p : ℤ) ^ 2 + 2) % 2 = (19 * (q : ℤ) ^ 2) % 2 := by
      have : (p : ℤ) ^ 2 + 2 = 19 * (q : ℤ) ^ 2 := by exact_mod_cast h
      rw [this]
    have h2 : ((p : ℤ) - q) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one p with a | a <;>
      rcases Int.emod_two_eq_zero_or_one q with b | b <;>
      simp [pow_two, Int.add_emod, Int.mul_emod, a, b] at h1 <;> omega
    exact ⟨((p : ℤ) - q) / 2, by omega⟩
  have hmR : (p : ℝ) = q + 2 * m := by exact_mod_cast hm
  have hcong := fam_cong p q hqR lo hi
  have hinj : Function.Injective (fam p q) := by
    intro i j hij
    by_contra hne
    apply hcong i j hne
    rw [hij]
    exact Or.inl ⟨rfl, rfl⟩
  have nat : ∀ (z : ℤ) (r : ℝ), r = z → 0 < r → ∃ w : ℕ, 0 < w ∧ r = w := by
    intro z r h1 h2
    rw [h1] at h2
    have h3 : 0 < z := by exact_mod_cast h2
    refine ⟨z.toNat, by omega, ?_⟩
    rw [h1]
    exact_mod_cast (Int.toNat_of_nonneg h3.le).symm
  have sides : ∀ (R : Rect) (z w : ℤ), R.width = z → R.height = w → 0 < R.width → 0 < R.height →
      ∃ w h : ℕ, 0 < w ∧ 0 < h ∧ R.width = w ∧ R.height = h := by
    intro R z w h1 h2 h3 h4
    obtain ⟨a, a1, a2⟩ := nat z _ h1 h3
    obtain ⟨b, b1, b2⟩ := nat w _ h2 h4
    exact ⟨a, b, a1, b1, a2, b2⟩
  refine ⟨Finset.univ.image (fam p q), ?_, ?_, ?_⟩
  · constructor
    · intro R hR
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
      fin_cases i
      · apply sides _ (7 * (8 * q + p)) (5 * (8 * q - p)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (7 * q - p)) (15 * (4 * q + m)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (7 * q + p)) (15 * (3 * q - m)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (8 * q - p)) (5 * (8 * q + p)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (63 * q) (25 * q) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (p - q)) (25 * (q + m)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (p + q)) (25 * m) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
    · intro R hR S hS hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hS
      exact fam_disj p q hqR lo hi i j (fun h => hne (by rw [h]))
    · ext ⟨u, v⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.iUnion_exists,
        Set.iUnion_iUnion_eq', Set.mem_iUnion, Rect.region, Set.mem_prod, Set.mem_Icc]
      push_cast
      exact fam_cover p q hqR lo hi u v
    · intro R hR S hS hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hS
      exact hcong i j (fun h => hne (by rw [h]))
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · have hA : ∀ i, 1575 * (q : ℝ) ^ 2 - 175 ≤ (fam p q i).area ∧
        (fam p q i).area ≤ 1575 * (q : ℝ) ^ 2 + 105 := by
      intro i
      fin_cases i <;> simp [fam, Rect.area, Rect.width, Rect.height] <;>
        constructor <;> nlinarith
    have hne : (Rect.area '' ((Finset.univ.image (fam p q) : Finset Rect) : Set Rect)).Nonempty :=
      ⟨_, Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))⟩
    have h1 : sSup (Rect.area '' ((Finset.univ.image (fam p q) : Finset Rect) : Set Rect)) ≤
        1575 * (q : ℝ) ^ 2 + 105 := by
      apply csSup_le hne
      rintro _ ⟨R, hR, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hR)
      exact (hA i).2
    have h2 : 1575 * (q : ℝ) ^ 2 - 175 ≤
        sInf (Rect.area '' ((Finset.univ.image (fam p q) : Finset Rect) : Set Rect)) := by
      apply le_csInf hne
      rintro _ ⟨R, hR, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hR)
      exact (hA i).1
    unfold defect
    linarith

theorem solution : Statement := by
  unfold Statement
  apply le_antisymm
  · apply liminf_le_of_frequently_le'
    rw [frequently_atTop]
    intro N
    obtain ⟨p, q, h1, h2, h3⟩ := pell N
    obtain ⟨P, hP, hc, hd⟩ := upper p q h2 h3
    refine ⟨105 * q, by omega, ?_⟩
    refine (iInf_le _ ⟨P, hP, hc⟩).trans ?_
    change ((defect P : ℝ) : EReal) ≤ ((280 : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.2 hd
  · apply le_liminf_of_le
    · isBoundedDefault
    · filter_upwards [eventually_ge_atTop 1000000000] with n hn
      apply le_iInf
      rintro ⟨P, hP, hc⟩
      change ((280 : ℝ) : EReal) ≤ ((defect P : ℝ) : EReal)
      exact EReal.coe_le_coe_iff.2 (lower n hn P hP hc)

end Swarm
