/-- the points whose value is within `H` of `x` -/
noncomputable def near (c s : ℝ) (F : Finset ℕ) (H x : ℝ) : Finset (ℕ × ℕ) :=
  (F ×ˢ F).filter (fun p => |vl c s p - x| ≤ H)

lemma half {F T0 L : Finset ℕ} {k l ν : ℕ} (h : Blk F T0 L k l ν) (D : Finset ℕ) (A n : ℕ → ℕ)
    (h1 : ∀ i ∈ D, ∀ j ∈ D, (A i : ℤ) - A j = n j - n i) (hF : ∀ i ∈ D, A i ∈ F)
    (hn : ∀ i ∈ D, n i ≤ ν ^ 2) : (D.image n).card ≤ 3 * ν := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have hs : D.image n ⊆ (D.image A).image (fun a => A i0 + n i0 - a) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨A i, Finset.mem_image_of_mem _ hi, ?_⟩
    have := h1 i hi i0 hi0
    omega
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans (sparse h _ ?_ ?_))
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact hF i hi
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    have := h1 i hi j hj
    have := hn j hj
    omega

lemma chainL {F T0 L : Finset ℕ} {k l ν M0 : ℕ} (h : Blk F T0 L k l ν) (hM : 1 ≤ M0)
    (hν : ν = 7 * M0) {η c s δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hg : Gen k l ν η c s)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hδ : δ = η / (2 * ν ^ 2)) (x : ℝ)
    (hx : ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card ≤ M0)
    (p0 : ℕ × ℕ) (hp0 : p0 ∈ F ×ˢ F) (hp0x : |vl c s p0 - x| ≤ 2) :
    ∃ p ∈ F ×ˢ F, |vl c s p - x| ≤ 2 * ν ^ 2 + 3 ∧ δ ≤ T2 c s δ F (vl c s p) := by
  by_contra hh
  push Not at hh
  have hνr : (7 : ℝ) ≤ ν := by rw [hν]; push_cast; have : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
                               linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδN : (ν : ℝ) ^ 2 * δ = η / 2 := by rw [hδ]; field_simp
  have ex : ∀ p : ℕ × ℕ, ∃ r : (ℕ × ℕ) × Bool, p ∈ F ×ˢ F → |vl c s p - x| ≤ 2 * ν ^ 2 + 3 →
      r.1 ∈ F ×ˢ F ∧ |vl c s p - vl c s r.1 - (if r.2 then c else s)| ≤ δ := by
    intro p
    by_cases hp : p ∈ F ×ˢ F ∧ |vl c s p - x| ≤ 2 * ν ^ 2 + 3
    · obtain ⟨q, hq, e, he⟩ := T2_low hδ0.le hp.1 (hh p hp.1 hp.2)
      exact ⟨(q, e), fun _ _ => ⟨hq, he⟩⟩
    · exact ⟨(p, true), fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose nx hnx using ex
  let st : ℕ → (ℕ × ℕ) × ℕ × ℕ := fun l => Nat.rec (p0, 0, 0) (fun _ q => ((nx q.1).1,
    if (nx q.1).2 then (q.2.1 + 1, q.2.2) else (q.2.1, q.2.2 + 1))) l
  have st0 : st 0 = (p0, 0, 0) := rfl
  have stS : ∀ i, st (i + 1) = ((nx (st i).1).1,
    if (nx (st i).1).2 then ((st i).2.1 + 1, (st i).2.2) else ((st i).2.1, (st i).2.2 + 1)) :=
    fun i => rfl
  have hsum : ∀ i, (st i).2.1 + (st i).2.2 = i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [stS]; dsimp only; split_ifs <;> dsimp only <;> omega
  have mn : Monotone fun i => (st i).2.1 := monotone_nat_of_le_succ fun i => by
    rw [stS]; dsimp only; split_ifs <;> simp
  have mn' : Monotone fun i => (st i).2.2 := monotone_nat_of_le_succ fun i => by
    rw [stS]; dsimp only; split_ifs <;> simp
  have pos : ∀ i ≤ ν ^ 2, |vl c s (st i).1 - (vl c s p0 - (st i).2.1 * c - (st i).2.2 * s)| ≤ i * δ →
      |vl c s (st i).1 - x| ≤ ν ^ 2 + 3 := by
    intro i hi hv
    have h1 : (i : ℝ) ≤ ν ^ 2 := by exact_mod_cast hi
    have h2 : (i : ℝ) * δ ≤ 1 := by nlinarith
    have h3 : ((st i).2.1 : ℝ) + (st i).2.2 = i := by exact_mod_cast hsum i
    have h4 : |((st i).2.1 : ℝ) * c| ≤ (st i).2.1 := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hc
    have h5 : |((st i).2.2 : ℝ) * s| ≤ (st i).2.2 := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hs
    rw [abs_le] at *
    constructor <;> linarith [hv.1, hv.2, h4.1, h4.2, h5.1, h5.2, hp0x.1, hp0x.2]
  have inv : ∀ i ≤ ν ^ 2, (st i).1 ∈ F ×ˢ F ∧
      |vl c s (st i).1 - (vl c s p0 - (st i).2.1 * c - (st i).2.2 * s)| ≤ i * δ := by
    intro i
    induction i with
    | zero => intro _; rw [st0]; simpa using hp0
    | succ i ih =>
      intro hi
      obtain ⟨i1, i2⟩ := ih (by omega)
      have i3 := pos i (by omega) i2
      obtain ⟨j1, j2⟩ := hnx (st i).1 i1 (by nlinarith [sq_nonneg (ν : ℝ)])
      rw [stS]
      refine ⟨j1, ?_⟩
      dsimp only
      split_ifs with hb
      · rw [ite_eq_left hb] at j2
        push_cast
        rw [abs_le] at *
        constructor <;> linarith [i2.1, i2.2, j2.1, j2.2]
      · rw [ite_eq_right hb] at j2
        push_cast
        rw [abs_le] at *
        constructor <;> linarith [i2.1, i2.2, j2.1, j2.2]
  set I := Finset.range (ν ^ 2 + 1) with hI
  have hIm : ∀ i ∈ I, i ≤ ν ^ 2 := fun i hi => by rw [hI, Finset.mem_range] at hi; omega
  have himg : I.image (fun i => cls k l (st i).1) ⊆ (near c s F (4 * ν ^ 2 + 10) x).image (cls k l) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i1, i2⟩ := inv i (hIm i hi)
    have i3 := pos i (hIm i hi) i2
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨i1, by nlinarith [sq_nonneg (ν : ℝ)]⟩)
  have hfib : ∀ a ∈ I.image (fun i => cls k l (st i).1),
      (I.filter fun i => cls k l (st i).1 = a).card ≤ 6 * ν := by
    intro a _
    set D := I.filter fun i => cls k l (st i).1 = a with hD
    have hDI : ∀ i ∈ D, i ≤ ν ^ 2 := fun i hi => hIm i (Finset.mem_filter.1 hi).1
    have hdiff : ∀ i ∈ D, ∀ j ∈ D, (((st i).1.1 : ℤ) - (st j).1.1 = (st j).2.1 - (st i).2.1) ∧
        (((st i).1.2 : ℤ) - (st j).1.2 = (st j).2.2 - (st i).2.2) := by
      intro i hi j hj
      obtain ⟨i1, i2⟩ := inv i (hDI i hi)
      obtain ⟨j1, j2⟩ := inv j (hDI j hj)
      have q1 := hsum i
      have q2 := hsum j
      have q3 := hDI i hi
      have q4 := hDI j hj
      refine same h hg i1 j1 ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
        _ _ ?_ ?_ ?_
      · rw [abs_le]; zify at q1 q2 q3 q4; constructor <;> linarith [Int.natCast_nonneg (st i).2.1, Int.natCast_nonneg (st i).2.2, Int.natCast_nonneg (st j).2.1, Int.natCast_nonneg (st j).2.2]
      · rw [abs_le]; zify at q1 q2 q3 q4; constructor <;> linarith [Int.natCast_nonneg (st i).2.1, Int.natCast_nonneg (st i).2.2, Int.natCast_nonneg (st j).2.1, Int.natCast_nonneg (st j).2.2]
      · have h1 : (i : ℝ) ≤ ν ^ 2 := by exact_mod_cast q3
        have h2 : (j : ℝ) ≤ ν ^ 2 := by exact_mod_cast q4
        have h3 : (i : ℝ) * δ ≤ η / 2 := by nlinarith
        have h4 : (j : ℝ) * δ ≤ η / 2 := by nlinarith
        push_cast
        rw [abs_le] at *
        constructor <;> linarith [i2.1, i2.2, j2.1, j2.2]
    have c1 := chain_card _ _ mn mn' D (fun i _ => hsum i)
    have c2 := half h D (fun i => (st i).1.1) (fun i => (st i).2.1)
      (fun i hi j hj => (hdiff i hi j hj).1)
      (fun i hi => (Finset.mem_product.1 (inv i (hDI i hi)).1).1)
      (fun i hi => by have := hsum i; have := hDI i hi; omega)
    have c3 := half h D (fun i => (st i).1.2) (fun i => (st i).2.2)
      (fun i hi j hj => (hdiff i hi j hj).2)
      (fun i hi => (Finset.mem_product.1 (inv i (hDI i hi)).1).2)
      (fun i hi => by have := hsum i; have := hDI i hi; omega)
    omega
  have hcard := Finset.card_le_mul_card_image I (6 * ν) hfib
  have h1 := (Finset.card_le_card himg).trans hx
  have h2 : ν ^ 2 + 1 ≤ 6 * ν * M0 := by
    calc ν ^ 2 + 1 = I.card := by simp [hI]
      _ ≤ _ := hcard
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  rw [hν] at h2
  nlinarith

lemma stepC {F T0 L : Finset ℕ} {k l ν M0 : ℕ} (h : Blk F T0 L k l ν) (hM : 1 ≤ M0)
    (hν : ν = 7 * M0) {η c s δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hg : Gen k l ν η c s)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hδ : δ = η / (2 * ν ^ 2)) (x : ℝ)
    (hx : ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card ≤ M0)
    (w : ℝ) (hw : |w - x| ≤ 2 * ν ^ 2 + 3) :
    ∃ a < ν ^ 2, T2 c s δ F (w + ((a + 1 : ℕ) : ℝ) * c) ≤ 0 := by
  by_contra hh
  push Not at hh
  have hνr : (7 : ℝ) ≤ ν := by rw [hν]; push_cast; have : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
                               linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : 2 * δ ≤ η := by
    have : (ν : ℝ) ^ 2 * δ = η / 2 := by rw [hδ]; field_simp
    have h4 : (4 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 hδ0.le
    linarith
  have ex : ∀ a : ℕ, ∃ r : (ℕ × ℕ) × Bool, a < ν ^ 2 → r.1 ∈ F ×ˢ F ∧
      |w + ((a + 1 : ℕ) : ℝ) * c - vl c s r.1 - (if r.2 then c + s else 0)| ≤ δ := by
    intro a
    by_cases ha : a < ν ^ 2
    · obtain ⟨q, hq, e, he⟩ := T2_pos hδ0.le (hh a ha)
      exact ⟨(q, e), fun _ => ⟨hq, he⟩⟩
    · exact ⟨((0, 0), true), fun h1 => absurd h1 ha⟩
  choose q hq using ex
  set I := Finset.range (ν ^ 2) with hI
  have himg : I.image (fun i => (cls k l (q i).1, (q i).2)) ⊆
      (near c s F (4 * ν ^ 2 + 10) x).image (cls k l) ×ˢ (Finset.univ : Finset Bool) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    rw [hI, Finset.mem_range] at hi
    obtain ⟨i1, i2⟩ := hq i hi
    refine Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨i1, ?_⟩),
      Finset.mem_univ _⟩
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ ν ^ 2 := by exact_mod_cast hi
    have h4 : |((i + 1 : ℕ) : ℝ) * c| ≤ (i + 1 : ℕ) := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hc
    have h5 : |(if (q i).2 then c + s else 0 : ℝ)| ≤ 2 := by
      split_ifs
      · exact (abs_add_le _ _).trans (by linarith)
      · simp
    have h6 := sq_nonneg (ν : ℝ)
    rw [abs_le] at *
    constructor <;> linarith [i2.1, i2.2, h4.1, h4.2, h5.1, h5.2, hw.1, hw.2]
  have hfib : ∀ a ∈ I.image (fun i => (cls k l (q i).1, (q i).2)),
      (I.filter fun i => (cls k l (q i).1, (q i).2) = a).card ≤ 3 * ν := by
    intro a _
    set D := I.filter fun i => (cls k l (q i).1, (q i).2) = a with hD
    have hDI : ∀ i ∈ D, i < ν ^ 2 := fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hdiff : ∀ i ∈ D, ∀ j ∈ D, (((q i).1.1 : ℤ) - (q j).1.1 = (i : ℤ) - j) := by
      intro i hi j hj
      obtain ⟨i1, i2⟩ := hq i (hDI i hi)
      obtain ⟨j1, j2⟩ := hq j (hDI j hj)
      have q3 := hDI i hi
      have q4 := hDI j hj
      have e := (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm
      simp only [Prod.mk.injEq] at e
      rw [e.2] at i2
      refine (same h hg i1 j1 e.1 ((i : ℤ) - j) 0 ?_ ?_ ?_).1
      · rw [abs_le]; zify at q3 q4; constructor <;> linarith [Int.natCast_nonneg i, Int.natCast_nonneg j]
      · simp
      · push_cast at *
        rw [abs_le] at *
        constructor <;> linarith [i2.1, i2.2, j2.1, j2.2]
    have hinj : (D.image fun i => (q i).1.1).card = D.card := by
      refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
      have := hdiff i hi j hj
      rw [hij] at this; omega
    rw [← hinj]
    refine sparse h _ ?_ ?_
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_product.1 (hq i (hDI i hi)).1).1
    · intro y hy z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      have := hdiff i hi j hj
      have := hDI i hi
      omega
  have hcard := Finset.card_le_mul_card_image I (3 * ν) hfib
  have h1 := Finset.card_le_card himg
  rw [Finset.card_product] at h1
  have h2 : ν ^ 2 ≤ 3 * ν * (M0 * 2) := by
    calc ν ^ 2 = I.card := by simp [hI]
      _ ≤ _ := hcard
      _ ≤ _ := Nat.mul_le_mul_left _ (h1.trans (by simpa using hx))
  rw [hν] at h2
  nlinarith

lemma mult {F T0 L : Finset ℕ} {k l ν M0 : ℕ} (h : Blk F T0 L k l ν)
    {η c s H : ℝ} (hη : 0 < η) (hg : Gen k l ν η c s) (x : ℝ)
    (hx : ((near c s F H x).image (cls k l)).card ≤ M0) :
    (near c s F H x).card ≤ (⌊2 * H / η⌋₊ + 1) * M0 := by
  refine (Finset.card_le_mul_card_image _ (⌊2 * H / η⌋₊ + 1) ?_).trans (Nat.mul_le_mul_left _ hx)
  intro a _
  have : ((near c s F H x).filter fun p => cls k l p = a).card ≤
      (Finset.range (⌊2 * H / η⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⌊(vl c s p - x + H) / η⌋₊) ?_ ?_
    · intro p hp
      have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      rw [abs_le] at h1
      simp only [Finset.coe_range, Set.mem_Iio]
      refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      gcongr; linarith
    · intro p hp q hq hpq
      have p1 := Finset.mem_filter.1 hp
      have q1 := Finset.mem_filter.1 hq
      have p2 := Finset.mem_filter.1 p1.1
      have q2 := Finset.mem_filter.1 q1.1
      have p3 := abs_le.1 p2.2
      have q3 := abs_le.1 q2.2
      simp only at hpq
      have p4 : 0 ≤ (vl c s p - x + H) / η := div_nonneg (by linarith) hη.le
      have q4 : 0 ≤ (vl c s q - x + H) / η := div_nonneg (by linarith) hη.le
      have a1 := Nat.floor_le p4
      have a2 := Nat.lt_floor_add_one ((vl c s p - x + H) / η)
      have b1 := Nat.floor_le q4
      have b2 := Nat.lt_floor_add_one ((vl c s q - x + H) / η)
      rw [hpq] at a1 a2
      have e : (vl c s p - x + H) / η - (vl c s q - x + H) / η = (vl c s p - vl c s q) / η := by
        ring
      have g1 : (vl c s p - vl c s q) / η < 1 := by linarith
      have g2 : -1 < (vl c s p - vl c s q) / η := by linarith
      rw [div_lt_iff₀ hη] at g1
      rw [lt_div_iff₀ hη] at g2
      have := same h hg p2.1 q2.1 (p1.2.trans q1.2.symm) 0 0 (by simp) (by simp)
        (by rw [abs_le]; constructor <;> push_cast <;> linarith)
      ext <;> omega
  simpa using this
