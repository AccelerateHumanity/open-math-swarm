/-! ### The recognised patterns cannot occur when the defect is at most 279 and `n` is large -/

/-- sides at least `1000`, areas within `279`, pairwise noncongruent -/
structure Nice (Q : Fin 7 → Rect) : Prop where
  big : ∀ i, 1000 ≤ (Q i).w ∧ 1000 ≤ (Q i).h
  near : ∀ i j, (Q i).area ≤ (Q j).area + 279
  nc : ∀ i j, i ≠ j → ¬ (Q i).Congruent (Q j)

/-- a coordinate, possibly reflected -/
noncomputable def cv (n : ℝ) (f : Bool) (v : ℝ) : ℝ := bif f then n - v else v

/-- image of a rectangle under a symmetry of the square -/
noncomputable def tr (n : ℝ) (fx fy sw : Bool) (r : Rect) : Rect :=
  bif sw then ⟨bif fx then n - (r.y + r.h) else r.y, bif fy then n - (r.x + r.w) else r.x, r.h, r.w⟩
  else ⟨bif fx then n - (r.x + r.w) else r.x, bif fy then n - (r.y + r.h) else r.y, r.w, r.h⟩

theorem Nice.tr {Q : Fin 7 → Rect} (h : Nice Q) (n : ℝ) (fx fy sw : Bool) :
    Nice (fun i => tr n fx fy sw (Q i)) := by
  cases sw
  · exact ⟨fun i => h.big i, fun i j => h.near i j, fun i j hij => h.nc i j hij⟩
  · refine ⟨fun i => ⟨(h.big i).2, (h.big i).1⟩, fun i j => ?_, fun i j hij hc => h.nc i j hij ?_⟩
    · have := h.near i j
      simp only [Rect.area, Swarm.tr, Bool.cond_true] at this ⊢
      rw [Nat.mul_comm (Q i).h, Nat.mul_comm (Q j).h]; exact this
    · simp only [Rect.Congruent, Swarm.tr, Bool.cond_true] at hc ⊢
      tauto

theorem rmem_iff {P : List SR} {q : SR} (h : rmem P q = true) : q ∈ P := by
  simp only [rmem, List.any_eq_true, req, Bool.and_eq_true] at h
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := h
  have : q = b := by
    ext
    · exact Nat.eq_of_beq_eq_true h1
    · exact Nat.eq_of_beq_eq_true h2
    · exact Nat.eq_of_beq_eq_true h3
    · exact Nat.eq_of_beq_eq_true h4
  exact this ▸ hb

/-- `PR` for a function `V` interpreting the symbols -/
def PV (R : Fin 7 → Rect) (V : ℕ → ℝ) (P : List SR) : Prop :=
  ∀ q ∈ P, ∃ i, (R i).x = V q.1 ∧ (R i).y = V q.2.1 ∧ (R i).x + (R i).w = V q.2.2.1 ∧
    (R i).y + (R i).h = V q.2.2.2

theorem mk_tile {n : ℝ} {R : Fin 7 → Rect} {V : ℕ → ℝ} {P : List SR} (hP : PV R V P)
    {fx fy sw : Bool} {X0 Y0 X1 Y1 : ℕ} (h : rmem P (mk fx fy sw X0 Y0 X1 Y1) = true) :
    ∃ i, (tr n fx fy sw (R i)).x = cv n fx (V X0) ∧ (tr n fx fy sw (R i)).y = cv n fy (V Y0) ∧
      (tr n fx fy sw (R i)).x + (tr n fx fy sw (R i)).w = cv n fx (V X1) ∧
      (tr n fx fy sw (R i)).y + (tr n fx fy sw (R i)).h = cv n fy (V Y1) := by
  obtain ⟨i, h1, h2, h3, h4⟩ := hP _ (rmem_iff h)
  refine ⟨i, ?_⟩
  cases fx <;> cases fy <;> cases sw <;>
    simp only [mk, tr, cv, Bool.cond_true, Bool.cond_false] at h1 h2 h3 h4 ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem full_false {R : Fin 7 → Rect} (hN : Nice R) {V : ℕ → ℝ} {P : List SR} (hP : PV R V P)
    (h : fullC P = true) : False := by
  simp only [fullC, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨i, h1, h2, h3, h4⟩ := hP a ha
  obtain ⟨j, k1, k2, k3, k4⟩ := hP b hb
  have n1 := hN.near i j
  have n2 := hN.near j i
  obtain ⟨b1, b2⟩ := hN.big i
  obtain ⟨b3, b4⟩ := hN.big j
  have b1' : (1000 : ℝ) ≤ (R i).w := by exact_mod_cast b1
  have b2' : (1000 : ℝ) ≤ (R i).h := by exact_mod_cast b2
  simp only [Rect.area] at n1 n2
  rcases h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [Nat.eq_of_beq_eq_true e1] at h3
    rw [Nat.eq_of_beq_eq_true e2] at h2
    rw [Nat.eq_of_beq_eq_true e3] at h4
    have hij : i ≠ j := by rintro rfl; linarith
    have hh : (R i).h = (R j).h := by
      have : ((R i).h : ℝ) = (R j).h := by linarith
      exact_mod_cast this
    have hw : (R i).w ≠ (R j).w := fun hw => hN.nc i j hij (Or.inl ⟨hw, hh⟩)
    rw [hh] at n1 n2
    rcases Nat.lt_or_gt_of_ne hw with hlt | hlt <;> nlinarith
  · rw [Nat.eq_of_beq_eq_true e1] at h4
    rw [Nat.eq_of_beq_eq_true e2] at h1
    rw [Nat.eq_of_beq_eq_true e3] at h3
    have hij : i ≠ j := by rintro rfl; linarith
    have hh : (R i).w = (R j).w := by
      have : ((R i).w : ℝ) = (R j).w := by linarith
      exact_mod_cast this
    have hw : (R i).h ≠ (R j).h := fun hw => hN.nc i j hij (Or.inl ⟨hh, hw⟩)
    rw [hh] at n1 n2
    rcases Nat.lt_or_gt_of_ne hw with hlt | hlt <;> nlinarith

theorem pinZ (wA hA wB hB wC hC wD hD : ℤ) (a1 : 1000 ≤ wA) (a2 : 1000 ≤ hA) (_b1 : 1000 ≤ wB)
    (b2 : 1000 ≤ hB) (c1 : 1000 ≤ wC) (c2 : 1000 ≤ hC) (d1 : 1000 ≤ wD) (d2 : 1000 ≤ hD)
    (hw : wA + wB = wD + wC) (hh : hA + hD = hB + hC)
    (n1 : wA * hA ≤ wC * hC + 279) (n2 : wC * hC ≤ wA * hA + 279)
    (n3 : wB * hB ≤ wD * hD + 279) (n4 : wD * hD ≤ wB * hB + 279) : wA = wC ∧ hA = hC := by
  obtain ⟨s, rfl⟩ : ∃ s, wA = wC + s := ⟨wA - wC, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, hA = hC + t := ⟨hA - hC, by ring⟩
  obtain rfl : wD = wB + s := by linarith
  obtain rfl : hB = hD + t := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exfalso
    rcases le_or_gt t 0 with ht | ht
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -t) (by linarith : (0:ℤ) ≤ wC + s),
        mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ -s)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ t) (by linarith : (0:ℤ) ≤ wB),
        mul_le_mul_of_nonneg_left d2 (by linarith : (0:ℤ) ≤ -s)]
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · exfalso; nlinarith
    · exact ⟨by ring, by ring⟩
    · exfalso; nlinarith
  · exfalso
    rcases le_or_gt 0 t with ht | ht
    · nlinarith [mul_nonneg ht (by linarith : (0:ℤ) ≤ wC + s),
        mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ s)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -t) (by linarith : (0:ℤ) ≤ wB),
        mul_le_mul_of_nonneg_left d2 (by linarith : (0:ℤ) ≤ s)]

theorem pin_core {Q : Fin 7 → Rect} (hN : Nice Q) {x0 x1 x2 x3 y0 y1 y2 y3 : ℝ} {iA iB iC iD : Fin 7}
    (hA : (Q iA).x = x0 ∧ (Q iA).y = y0 ∧ (Q iA).x + (Q iA).w = x2 ∧ (Q iA).y + (Q iA).h = y1)
    (hB : (Q iB).x = x2 ∧ (Q iB).y = y0 ∧ (Q iB).x + (Q iB).w = x3 ∧ (Q iB).y + (Q iB).h = y2)
    (hD : (Q iD).x = x0 ∧ (Q iD).y = y1 ∧ (Q iD).x + (Q iD).w = x1 ∧ (Q iD).y + (Q iD).h = y3)
    (hC : (Q iC).x = x1 ∧ (Q iC).y = y2 ∧ (Q iC).x + (Q iC).w = x3 ∧ (Q iC).y + (Q iC).h = y3) :
    False := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  obtain ⟨c1, c2, c3, c4⟩ := hC
  obtain ⟨d1, d2, d3, d4⟩ := hD
  have hB' : (1000 : ℝ) ≤ (Q iB).h := by exact_mod_cast (hN.big iB).2
  have hne : iA ≠ iC := by rintro rfl; linarith
  have ew : ((Q iA).w : ℤ) + (Q iB).w = (Q iD).w + (Q iC).w := by
    have : ((Q iA).w : ℝ) + (Q iB).w = (Q iD).w + (Q iC).w := by linarith
    exact_mod_cast this
  have eh : ((Q iA).h : ℤ) + (Q iD).h = (Q iB).h + (Q iC).h := by
    have : ((Q iA).h : ℝ) + (Q iD).h = (Q iB).h + (Q iC).h := by linarith
    exact_mod_cast this
  have bg : ∀ i, (1000 : ℤ) ≤ (Q i).w ∧ (1000 : ℤ) ≤ (Q i).h := fun i => by
    exact_mod_cast hN.big i
  have nr : ∀ i j, ((Q i).w : ℤ) * (Q i).h ≤ (Q j).w * (Q j).h + 279 := fun i j => by
    exact_mod_cast hN.near i j
  obtain ⟨h1, h2⟩ := pinZ _ _ _ _ _ _ _ _ (bg iA).1 (bg iA).2 (bg iB).1 (bg iB).2 (bg iC).1 (bg iC).2
    (bg iD).1 (bg iD).2 ew eh (nr iA iC) (nr iC iA) (nr iB iD) (nr iD iB)
  exact hN.nc iA iC hne (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)

theorem pin_false {R : Fin 7 → Rect} (hN : Nice R) {V : ℕ → ℝ} {P : List SR} (hP : PV R V P)
    (fx : Bool) (h : pinC P fx = true) : False := by
  simp only [pinC, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨A, _, hA, C, _, hB, hD, hC⟩ := h
  obtain ⟨iA, hA⟩ := mk_tile (n := 0) hP hA
  obtain ⟨iB, hB⟩ := mk_tile (n := 0) hP hB
  obtain ⟨iC, hC⟩ := mk_tile (n := 0) hP hC
  obtain ⟨iD, hD⟩ := mk_tile (n := 0) hP hD
  exact pin_core (hN.tr 0 fx false false) hA hB hD hC

theorem symZ (w1 h1 w2 h2 w3 h3 w4 h4 w5 h5 w6 h6 : ℤ)
    (a1 : 1000 ≤ w1) (a2 : 1000 ≤ h1) (b1 : 1000 ≤ w2) (b2 : 1000 ≤ h2) (c1 : 1000 ≤ w3)
    (c2 : 1000 ≤ h3) (d1 : 1000 ≤ w4) (d2 : 1000 ≤ h4) (e1 : 1000 ≤ w5) (e2 : 1000 ≤ h5)
    (f1 : 1000 ≤ w6) (f2 : 1000 ≤ h6)
    -- 1 = bottom left, 2 = bottom right, 3 = top left, 4 = top right, 5 = lower, 6 = upper middle
    (k1 : w1 + w2 = w3 + w4) (k2 : w1 + w6 = w3 + w5) (k3 : h1 + h5 = h2) (k4 : h3 + h6 = h4)
    (n1 : w1 * h1 ≤ w3 * h3 + 279) (n2 : w3 * h3 ≤ w1 * h1 + 279)
    (n3 : w2 * h2 ≤ w4 * h4 + 279) (n4 : w4 * h4 ≤ w2 * h2 + 279)
    (n5 : w5 * h5 ≤ w6 * h6 + 279) (n6 : w6 * h6 ≤ w5 * h5 + 279) : w1 = w3 ∧ h1 = h3 := by
  obtain ⟨s, rfl⟩ : ∃ s, w1 = w3 + s := ⟨w1 - w3, by ring⟩
  obtain rfl : w4 = w2 + s := by linarith
  obtain rfl : w5 = w6 + s := by linarith
  obtain ⟨u, rfl⟩ : ∃ u, h1 = h3 + u := ⟨h1 - h3, by ring⟩
  obtain ⟨t, rfl⟩ : ∃ t, h5 = h6 + t := ⟨h5 - h6, by ring⟩
  subst k3 k4
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exfalso
    have hu : 0 < u := by
      by_contra hu
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -u) (by linarith : (0:ℤ) ≤ w3 + s),
        mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ -s)]
    have ht : 0 < t := by
      by_contra ht
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -t) (by linarith : (0:ℤ) ≤ w6 + s),
        mul_le_mul_of_nonneg_left f2 (by linarith : (0:ℤ) ≤ -s)]
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ u + t) (by linarith : (0:ℤ) ≤ w2),
      mul_le_mul_of_nonneg_left d2 (by linarith : (0:ℤ) ≤ -s)]
  · rcases lt_trichotomy u 0 with ht | rfl | ht
    · exfalso; nlinarith
    · exact ⟨by ring, by ring⟩
    · exfalso; nlinarith
  · exfalso
    have hu : u < 0 := by
      by_contra hu
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ u) (by linarith : (0:ℤ) ≤ w3 + s),
        mul_le_mul_of_nonneg_left c2 (by linarith : (0:ℤ) ≤ s)]
    have ht : t < 0 := by
      by_contra ht
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ t) (by linarith : (0:ℤ) ≤ w6 + s),
        mul_le_mul_of_nonneg_left f2 (by linarith : (0:ℤ) ≤ s)]
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -(u + t)) (by linarith : (0:ℤ) ≤ w2),
      mul_le_mul_of_nonneg_left d2 (by linarith : (0:ℤ) ≤ s)]

theorem sym_false {n : ℝ} {R : Fin 7 → Rect} (hN : Nice R) {V : ℕ → ℝ} (V0 : V 0 = 0) (V1 : V 1 = n)
    {P : List SR} (hP : PV R V P) (fx sw : Bool) (h : symC P fx sw = true) : False := by
  simp only [symC, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨A, _, h1, B, _, h2, C, _, h6, h3, h4, h5⟩ := h
  have z0 : cv n fx (V (bif fx then 1 else 0)) = 0 := by cases fx <;> simp [cv, V0, V1]
  have z1 : cv n fx (V (bif fx then 0 else 1)) = n := by cases fx <;> simp [cv, V0, V1]
  obtain ⟨i1, a1, a2, a3, a4⟩ := mk_tile (n := n) hP h1
  obtain ⟨i2, b1, b2, b3, b4⟩ := mk_tile (n := n) hP h2
  obtain ⟨i3, c1, c2, c3, c4⟩ := mk_tile (n := n) hP h3
  obtain ⟨i4, d1, d2, d3, d4⟩ := mk_tile (n := n) hP h4
  obtain ⟨i5, e1, e2, e3, e4⟩ := mk_tile (n := n) hP h5
  obtain ⟨i6, f1, f2, f3, f4⟩ := mk_tile (n := n) hP h6
  have hQ := hN.tr n fx false sw
  rw [z0] at a1 c1
  rw [z1] at b3 d3
  generalize hQe : (fun i => tr n fx false sw (R i)) = Q at hQ
  have hQe' : ∀ i, tr n fx false sw (R i) = Q i := fun i => congrFun hQe i
  simp only [hQe'] at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 f1 f2 f3 f4
  have bg : ∀ i, (1000 : ℤ) ≤ (Q i).w ∧ (1000 : ℤ) ≤ (Q i).h := fun i => by
    exact_mod_cast hQ.big i
  have bg' : ∀ i, (1000 : ℝ) ≤ (Q i).h := fun i => by exact_mod_cast (hQ.big i).2
  have nr : ∀ i j, ((Q i).w : ℤ) * (Q i).h ≤ (Q j).w * (Q j).h + 279 := fun i j => by
    exact_mod_cast hQ.near i j
  have k1 : ((Q i1).w : ℤ) + (Q i2).w = (Q i3).w + (Q i4).w := by
    have : ((Q i1).w : ℝ) + (Q i2).w = (Q i3).w + (Q i4).w := by linarith
    exact_mod_cast this
  have k2 : ((Q i1).w : ℤ) + (Q i6).w = (Q i3).w + (Q i5).w := by
    have : ((Q i1).w : ℝ) + (Q i6).w = (Q i3).w + (Q i5).w := by linarith
    exact_mod_cast this
  have k3 : ((Q i1).h : ℤ) + (Q i5).h = (Q i2).h := by
    have : ((Q i1).h : ℝ) + (Q i5).h = (Q i2).h := by linarith
    exact_mod_cast this
  have k4 : ((Q i3).h : ℤ) + (Q i6).h = (Q i4).h := by
    have : ((Q i3).h : ℝ) + (Q i6).h = (Q i4).h := by linarith
    exact_mod_cast this
  have hne : i1 ≠ i3 := by
    rintro rfl
    linarith [bg' i1, bg' i5, bg' i6]
  obtain ⟨r1, r2⟩ := symZ _ _ _ _ _ _ _ _ _ _ _ _ (bg i1).1 (bg i1).2 (bg i2).1 (bg i2).2 (bg i3).1
    (bg i3).2 (bg i4).1 (bg i4).2 (bg i5).1 (bg i5).2 (bg i6).1 (bg i6).2 k1 k2 k3 k4
    (nr i1 i3) (nr i3 i1) (nr i2 i4) (nr i4 i2) (nr i5 i6) (nr i6 i5)
  exact hQ.nc i1 i3 hne (Or.inl ⟨by exact_mod_cast r1, by exact_mod_cast r2⟩)

/-! #### The Blanche Descartes layout -/

/-- the deviations of the two sides from an exact solution have product at most `279² / M` -/
theorem dev_up {W H u v M : ℝ} (hW : 0 < W) (hH : 0 < H) (hM : W * H = M)
    (hw : 0 < W + u) (hh : 0 < H + v) (h1 : (W + u) * (H + v) ≤ M + 279)
    (h2 : M - 279 ≤ (W + u) * (H + v)) : u * v * M ≤ 279 ^ 2 := by
  have hM0 : 0 < M := hM ▸ mul_pos hW hH
  rcases le_or_gt (u * v) 0 with h | h
  · nlinarith
  have e : u * H + v * W + u * v = (W + u) * (H + v) - M := by rw [← hM]; ring
  have e2 : (u * H) * (v * W) = u * v * M := by rw [← hM]; ring
  rcases lt_or_ge 0 u with hu | hu
  · have hv : 0 < v := by by_contra hv; nlinarith
    have p1 := mul_pos hu hH
    have p2 := mul_pos hv hW
    nlinarith
  · have hu : u < 0 := lt_of_le_of_ne hu (by rintro rfl; simp at h)
    have hv : v < 0 := by by_contra hv; nlinarith
    have p1 : 0 < (-u) * (H + v) := mul_pos (by linarith) hh
    have p2 : 0 < (-v) * (W + u) := mul_pos (by linarith) hw
    have p3 : 0 < -(u * H) := by nlinarith
    have p4 : 0 < -(v * W) := by nlinarith
    -- x = -uH, y = -vW satisfy uv < x, uv < y, x + y ≤ 279 + uv
    have q1 : u * v < -(u * H) := by nlinarith
    have q2 : u * v < -(v * W) := by nlinarith
    have q3 : -(u * H) - (v * W) ≤ 279 + u * v := by linarith
    have q4 : -(u * H) ≤ 279 := by linarith
    have q5 : -(v * W) ≤ 279 := by linarith
    nlinarith [mul_le_mul q4 q5 p4.le (by norm_num : (0:ℝ) ≤ 279)]

theorem dev_bd {W H u v M : ℝ} (hM : W * H = M) (hM1 : 10 ^ 6 ≤ M)
    (h1 : (W + u) * (H + v) ≤ M + 279) (h2 : M - 279 ≤ (W + u) * (H + v))
    (h3 : u * v * M ≤ 279 ^ 2) (h4 : -(6 * 279 ^ 2) ≤ u * v * M) :
    |u * H| ≤ 1000 ∧ |v * W| ≤ 1000 := by
  have e : u * H + v * W + u * v = (W + u) * (H + v) - M := by rw [← hM]; ring
  have e2 : (u * H) * (v * W) = u * v * M := by rw [← hM]; ring
  have b1 : u * v ≤ 1 := by nlinarith
  have b2 : -1 ≤ u * v := by nlinarith
  have s1 : u * H + v * W ≤ 280 := by linarith
  have s2 : -280 ≤ u * H + v * W := by linarith
  have s3 : (u * H - v * W) ^ 2 ≤ 1400 ^ 2 := by
    have : (u * H + v * W) ^ 2 ≤ 280 ^ 2 := sq_le_sq' (by linarith) s1
    nlinarith
  obtain ⟨t1, t2⟩ := abs_le_of_sq_le_sq' s3 (by norm_num)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- divide by a side of length at least `n / 7` -/
theorem dev_small {n H u c : ℝ} (hn : 10 ^ 6 ≤ n) (hc : 1 / 7 ≤ c) (hH : H = c * n)
    (h : |u * H| ≤ 1000) : |u| < 1 / 100 := by
  have h0 : n / 7 ≤ H := by rw [hH]; nlinarith
  have hp : 0 < H := by linarith
  rw [abs_mul, abs_of_pos hp] at h
  by_contra hu
  push Not at hu
  nlinarith

theorem sq19 (x q : ℤ) (hq : 0 < q) : x ^ 2 ≠ 19 * q ^ 2 := by
  intro h
  have hi : Irrational (√((19 : ℕ) : ℝ)) := Nat.Prime.irrational_sqrt (by norm_num)
  apply hi
  refine ⟨|(x : ℚ) / q|, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h' : (x : ℝ) ^ 2 = 19 * (q : ℝ) ^ 2 := by exact_mod_cast h
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  rw [div_pow, h']; field_simp

theorem int_zero (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this

/-- the integer points on the rational plane through the exact solution -/
theorem lattice {n a b d e f A5 A1 : ℤ} (hn : 0 < n) (r1 : 5 * b - 2 * n = 0)
    (r2 : 21 * (e - d) - 5 * n = 0) (r3 : 21 * d - 15 * a - n = 0)
    (r4 : 14 * f + 15 * a - 14 * n = 0) (h5 : A5 = (b - a) * (f - d)) (h1 : A1 = a * f)
    (n1 : A5 ≤ A1 + 279) (n2 : A1 ≤ A5 + 279) : False := by
  obtain ⟨q, hq⟩ : ∃ q, n = 105 * q := ⟨3 * b - 5 * (e - d), by linarith⟩
  obtain ⟨t, ht⟩ : ∃ t, a = 14 * t := ⟨105 * q - f - a, by linarith⟩
  have hb : b = 42 * q := by linarith
  have hd2 : d = 10 * t + 5 * q := by linarith
  have hf : f = 105 * q - 15 * t := by linarith
  have hq0 : 0 < q := by linarith
  have E : A5 - A1 = 280 * (15 * q ^ 2 - 14 * q * t + 2 * t ^ 2) := by
    rw [h5, h1, hb, hd2, hf, ht]; ring
  have E0 : 15 * q ^ 2 - 14 * q * t + 2 * t ^ 2 = 0 := by
    generalize 15 * q ^ 2 - 14 * q * t + 2 * t ^ 2 = z at E ⊢
    omega
  exact sq19 (2 * t - 7 * q) q hq0 (by linear_combination 2 * E0)

set_option maxHeartbeats 400000 in
theorem blaZ (n a b c d e f : ℤ) (hn : 10 ^ 6 ≤ n) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcn : c < n) (hd : 0 < d) (hde : d < e) (hef : e < f) (hfn : f < n) (A : Fin 7 → ℤ)
    (hA0 : A 0 = (n - a) * d) (hA1 : A 1 = a * f) (hA2 : A 2 = c * (n - f))
    (hA3 : A 3 = (n - c) * (n - e)) (hA4 : A 4 = (n - b) * (e - d))
    (hA5 : A 5 = (b - a) * (f - d)) (hA6 : A 6 = (c - b) * (f - e))
    (hnear : ∀ i j, A i ≤ A j + 279) : False := by
  have hn0 : 0 < n := by linarith
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 19 := ⟨√19, Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩
  have s1 : 4.35 < s := by nlinarith
  have s2 : s < 4.36 := by nlinarith
  have hsum : A 0 + A 1 + A 2 + A 3 + A 4 + A 5 + A 6 = n ^ 2 := by
    rw [hA0, hA1, hA2, hA3, hA4, hA5, hA6]; ring
  have hup : ∀ i, 7 * A i ≤ n ^ 2 + 7 * 279 := fun i => by
    linarith [hnear i 0, hnear i 1, hnear i 2, hnear i 3, hnear i 4, hnear i 5, hnear i 6]
  have hlo : ∀ i, n ^ 2 - 7 * 279 ≤ 7 * A i := fun i => by
    linarith [hnear 0 i, hnear 1 i, hnear 2 i, hnear 3 i, hnear 4 i, hnear 5 i, hnear 6 i]
  have hup' : ∀ i, (A i : ℝ) ≤ (n : ℝ) ^ 2 / 7 + 279 := fun i => by
    have : (7 : ℝ) * A i ≤ (n : ℝ) ^ 2 + 7 * 279 := by exact_mod_cast hup i
    linarith
  have hlo' : ∀ i, (n : ℝ) ^ 2 / 7 - 279 ≤ (A i : ℝ) := fun i => by
    have : (n : ℝ) ^ 2 - 7 * 279 ≤ (7 : ℝ) * A i := by exact_mod_cast hlo i
    linarith
  have hnR : (10 : ℝ) ^ 6 ≤ n := by exact_mod_cast hn
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hcn' : (c : ℝ) < n := by exact_mod_cast hcn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hde' : (d : ℝ) < e := by exact_mod_cast hde
  have hef' : (e : ℝ) < f := by exact_mod_cast hef
  have hfn' : (f : ℝ) < n := by exact_mod_cast hfn
  have hA0' : (A 0 : ℝ) = (n - a) * d := by exact_mod_cast hA0
  have hA1' : (A 1 : ℝ) = a * f := by exact_mod_cast hA1
  have hA2' : (A 2 : ℝ) = c * (n - f) := by exact_mod_cast hA2
  have hA3' : (A 3 : ℝ) = (n - c) * (n - e) := by exact_mod_cast hA3
  have hA4' : (A 4 : ℝ) = (n - b) * (e - d) := by exact_mod_cast hA4
  have hA5' : (A 5 : ℝ) = (b - a) * (f - d) := by exact_mod_cast hA5
  have hA6' : (A 6 : ℝ) = (c - b) * (f - e) := by exact_mod_cast hA6
  clear hA0 hA1 hA2 hA3 hA4 hA6 hsum
  set N : ℝ := (n : ℝ) with hN
  have hN0 : 0 < N := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = N ^ 2 / 7 := ⟨_, rfl⟩
  have hM1 : 10 ^ 6 ≤ M := by rw [hM]; nlinarith
  rw [← hM] at hup' hlo'
  -- the exact solution
  have key : ∀ (i : Fin 7) (W H w h : ℝ), 0 < W → 0 < H → W * H = M → 0 < w → 0 < h →
      (A i : ℝ) = w * h → (w - W) * (h - H) * M ≤ 279 ^ 2 ∧
      (-(6 * 279 ^ 2) ≤ (w - W) * (h - H) * M → |(w - W) * H| ≤ 1000 ∧ |(h - H) * W| ≤ 1000) := by
    intro i W H w h hW hH hWH hw hh hAi
    have h1 : (W + (w - W)) * (H + (h - H)) ≤ M + 279 := by
      have := hup' i; rw [hAi] at this; linarith
    have h2 : M - 279 ≤ (W + (w - W)) * (H + (h - H)) := by
      have := hlo' i; rw [hAi] at this; linarith
    have h3 := dev_up hW hH hWH (by linarith) (by linarith) h1 h2
    exact ⟨h3, fun h4 => dev_bd hWH hM1 h1 h2 h3 h4⟩
  have P : ∀ x : ℝ, 0 < x → 0 < x * N := fun x hx => mul_pos hx hN0
  obtain ⟨u0, v0⟩ := key 0 ((8 + s) / 15 * N) ((8 - s) / 21 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 315) * hs) (by linarith) hd' hA0'
  obtain ⟨u1, v1⟩ := key 1 ((7 - s) / 15 * N) ((7 + s) / 14 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 210) * hs) ha' (by linarith) hA1'
  obtain ⟨u2, v2⟩ := key 2 ((7 + s) / 15 * N) ((7 - s) / 14 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 210) * hs) (by linarith) (by linarith) hA2'
  obtain ⟨u3, v3⟩ := key 3 ((8 - s) / 15 * N) ((8 + s) / 21 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 315) * hs) (by linarith) (by linarith) hA3'
  obtain ⟨u4, v4⟩ := key 4 (3 / 5 * N) (5 / 21 * N) _ _ (P _ (by norm_num)) (P _ (by norm_num))
    (by rw [hM]; ring) (by linarith) (by linarith) hA4'
  obtain ⟨u5, v5⟩ := key 5 ((s - 1) / 15 * N) ((5 + 5 * s) / 42 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (N ^ 2 / 126) * hs) (by linarith) (by linarith) hA5'
  obtain ⟨u6, v6⟩ := key 6 ((1 + s) / 15 * N) ((5 * s - 5) / 42 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (N ^ 2 / 126) * hs) (by linarith) (by linarith) hA6'
  -- the products of the deviations add up to zero
  have hz : ((N - a) - (8 + s) / 15 * N) * (d - (8 - s) / 21 * N) * M +
      (a - (7 - s) / 15 * N) * (f - (7 + s) / 14 * N) * M +
      (c - (7 + s) / 15 * N) * ((N - f) - (7 - s) / 14 * N) * M +
      ((N - c) - (8 - s) / 15 * N) * ((N - e) - (8 + s) / 21 * N) * M +
      ((N - b) - 3 / 5 * N) * ((e - d) - 5 / 21 * N) * M +
      ((b - a) - (s - 1) / 15 * N) * ((f - d) - (5 + 5 * s) / 42 * N) * M +
      ((c - b) - (1 + s) / 15 * N) * ((f - e) - (5 * s - 5) / 42 * N) * M = 0 := by ring
  obtain ⟨x0, y0⟩ := v0 (by linarith)
  obtain ⟨x1, y1⟩ := v1 (by linarith)
  obtain ⟨x2, y2⟩ := v2 (by linarith)
  obtain ⟨x4, y4⟩ := v4 (by linarith)
  have da := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 + s) / 14) rfl x1
  have df := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 - s) / 15) rfl y1
  have dc := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 - s) / 14) rfl x2
  have dd := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (8 + s) / 15) rfl y0
  have db := dev_small hnR (by norm_num : (1:ℝ) / 7 ≤ 5 / 21) rfl x4
  have de := dev_small hnR (by norm_num : (1:ℝ) / 7 ≤ 3 / 5) rfl y4
  rw [abs_lt] at da df dc dd db de
  have r1 : 5 * b - 2 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [db.1, db.2])
  have r2 : 21 * (e - d) - 5 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [de.1, de.2])
  have r3 : 21 * d - 15 * a - n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [da.1, da.2, dd.1, dd.2])
  have r4 : 14 * f + 15 * a - 14 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [da.1, da.2, df.1, df.2])
  exact lattice hn0 r1 r2 r3 r4 hA5 (by exact_mod_cast hA1') (hnear 5 1) (hnear 1 5)

theorem bla_false {n : ℕ} (hn : 10 ^ 6 ≤ n) {R : Fin 7 → Rect} (hN : Nice R) {V : ℕ → ℝ}
    (V0 : V 0 = 0) (V1 : V 1 = n) {P : List SR} (hP : PV R V P) (fx fy sw : Bool)
    (h : blaC P fx fy sw = true) : False := by
  simp only [blaC, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨A, _, h2, B, _, h6, C, _, h4, h1, h3, h5, h7⟩ := h
  have z0 : ∀ g : Bool, cv n g (V (bif g then 1 else 0)) = 0 := by
    intro g; cases g <;> simp [cv, V0, V1]
  have z1 : ∀ g : Bool, cv n g (V (bif g then 0 else 1)) = n := by
    intro g; cases g <;> simp [cv, V0, V1]
  obtain ⟨i1, a1, a2, a3, a4⟩ := mk_tile (n := n) hP h1
  obtain ⟨i2, b1, b2, b3, b4⟩ := mk_tile (n := n) hP h2
  obtain ⟨i3, c1, c2, c3, c4⟩ := mk_tile (n := n) hP h3
  obtain ⟨i4, d1, d2, d3, d4⟩ := mk_tile (n := n) hP h4
  obtain ⟨i5, e1, e2, e3, e4⟩ := mk_tile (n := n) hP h5
  obtain ⟨i6, f1, f2, f3, f4⟩ := mk_tile (n := n) hP h6
  obtain ⟨i7, g1, g2, g3, g4⟩ := mk_tile (n := n) hP h7
  have hQ := hN.tr n fx fy sw
  simp only [z0, z1] at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 f1 f2 f3 f4 g1 g2 g3 g4
  generalize hQe : (fun i => tr n fx fy sw (R i)) = Q at hQ
  have hQe' : ∀ i, tr n fx fy sw (R i) = Q i := fun i => congrFun hQe i
  simp only [hQe'] at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 e1 e2 e3 e4 f1 f2 f3 f4 g1 g2 g3 g4
  have bg : ∀ i, (1000 : ℤ) ≤ (Q i).w ∧ (1000 : ℤ) ≤ (Q i).h := fun i => by
    exact_mod_cast hQ.big i
  have nr : ∀ i j, ((Q i).w : ℤ) * (Q i).h ≤ (Q j).w * (Q j).h + 279 := fun i j => by
    exact_mod_cast hQ.near i j
  have w1 : ((Q i1).w : ℤ) = n - (Q i2).w := by
    have : ((Q i1).w : ℝ) = n - (Q i2).w := by linarith
    exact_mod_cast this
  have w4 : ((Q i4).w : ℤ) = n - (Q i3).w := by
    have : ((Q i4).w : ℝ) = n - (Q i3).w := by linarith
    exact_mod_cast this
  have w5 : ((Q i5).w : ℤ) = n - ((Q i2).w + (Q i6).w) := by
    have : ((Q i5).w : ℝ) = n - ((Q i2).w + (Q i6).w) := by linarith
    exact_mod_cast this
  have w7 : ((Q i7).w : ℤ) = (Q i3).w - ((Q i2).w + (Q i6).w) := by
    have : ((Q i7).w : ℝ) = (Q i3).w - ((Q i2).w + (Q i6).w) := by linarith
    exact_mod_cast this
  have k3 : ((Q i3).h : ℤ) = n - (Q i2).h := by
    have : ((Q i3).h : ℝ) = n - (Q i2).h := by linarith
    exact_mod_cast this
  have k4 : ((Q i4).h : ℤ) = n - ((Q i1).h + (Q i5).h) := by
    have : ((Q i4).h : ℝ) = n - ((Q i1).h + (Q i5).h) := by linarith
    exact_mod_cast this
  have k6 : ((Q i6).h : ℤ) = (Q i2).h - (Q i1).h := by
    have : ((Q i6).h : ℝ) = (Q i2).h - (Q i1).h := by linarith
    exact_mod_cast this
  have k7 : ((Q i7).h : ℤ) = (Q i2).h - ((Q i1).h + (Q i5).h) := by
    have : ((Q i7).h : ℝ) = (Q i2).h - ((Q i1).h + (Q i5).h) := by linarith
    exact_mod_cast this
  let I : Fin 7 → Fin 7 := ![i1, i2, i3, i4, i5, i6, i7]
  refine blaZ n (Q i2).w ((Q i2).w + (Q i6).w) (Q i3).w (Q i1).h ((Q i1).h + (Q i5).h) (Q i2).h
    (by exact_mod_cast hn) (by linarith [(bg i2).1]) (by linarith [(bg i6).1])
    (by linarith [(bg i7).1]) (by linarith [(bg i4).1]) (by linarith [(bg i1).2])
    (by linarith [(bg i5).2]) (by linarith [(bg i7).2]) (by linarith [(bg i3).2])
    (fun j => ((Q (I j)).w : ℤ) * (Q (I j)).h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun i j => nr _ _)
  · change ((Q i1).w : ℤ) * (Q i1).h = _; rw [w1]
  · rfl
  · change ((Q i3).w : ℤ) * (Q i3).h = _; rw [k3]
  · change ((Q i4).w : ℤ) * (Q i4).h = _; rw [w4, k4]
  · change ((Q i5).w : ℤ) * (Q i5).h = _; rw [w5]; ring
  · change ((Q i6).w : ℤ) * (Q i6).h = _; rw [k6]; ring
  · change ((Q i7).w : ℤ) * (Q i7).h = _; rw [w7, k7]

theorem whole_false {n : ℝ} {R : Fin 7 → Rect} (hT : Til n R) {V : ℕ → ℝ} (V0 : V 0 = 0)
    (V1 : V 1 = n) {P : List SR} (hP : PV R V P) (h : wholeC P = true) : False := by
  obtain ⟨i, h1, h2, h3, h4⟩ := hP _ (rmem_iff h)
  simp only [V0, V1] at h1 h2 h3 h4
  have : ∀ j, j = i := by
    intro j
    obtain ⟨s1, s2, s3, s4⟩ := hT.sub j
    obtain ⟨p1, p2⟩ := hT.pos j
    have p1' : (0 : ℝ) < (R j).w := by exact_mod_cast p1
    have p2' : (0 : ℝ) < (R j).h := by exact_mod_cast p2
    exact hT.disj j i (R j).x (R j).y ⟨le_rfl, by linarith, le_rfl, by linarith⟩
      ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h01 := (this 0).trans (this 1).symm
  exact absurd h01 (by decide)

theorem leaf_false {n : ℕ} (hn : 10 ^ 6 ≤ n) {R : Fin 7 → Rect} (hT : Til n R) (hN : Nice R)
    (ρ : ℕ → ℝ → Prop) (P : List SR) (hf : Fn ρ) (h0 : ρ 0 0) (h1 : ρ 1 n) (hP : PR R ρ P)
    (h : leafC P = true) : False := by
  classical
  let V : ℕ → ℝ := fun s => if hs : ∃ v, ρ s v then hs.choose else 0
  have hV : ∀ s v, ρ s v → v = V s := by
    intro s v hs
    have hs' : ∃ v, ρ s v := ⟨v, hs⟩
    simp only [V, dite_eq_left hs']
    exact hf _ _ _ hs hs'.choose_spec
  have hPV : PV R V P := by
    intro q hq
    obtain ⟨i, a1, a2, a3, a4⟩ := hP q hq
    exact ⟨i, hV _ _ a1, hV _ _ a2, hV _ _ a3, hV _ _ a4⟩
  have V0 : V 0 = 0 := (hV _ _ h0).symm
  have V1 : V 1 = n := (hV _ _ h1).symm
  simp only [leafC, Bool.or_eq_true] at h
  rcases h with h | h | h | h | (h | h | h | h) | (h | h | h | h) | h | h | h | h
  · exact full_false hN hPV h
  · exact whole_false hT V0 V1 hPV h
  · exact pin_false hN hPV _ h
  · exact pin_false hN hPV _ h
  · exact sym_false hN V0 V1 hPV _ _ h
  · exact sym_false hN V0 V1 hPV _ _ h
  · exact sym_false hN V0 V1 hPV _ _ h
  · exact sym_false hN V0 V1 hPV _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h
  · exact bla_false hn hN V0 V1 hPV _ _ _ h

