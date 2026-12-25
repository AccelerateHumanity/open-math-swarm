/-! ### The four shapes -/

section shapes
variable {n : ℕ} {ζ : n.Partition}

theorem box_lt (a : Fin n) : col ζ a < (rowLens ζ).getD (row ζ a) 0 := by
  unfold row col
  rw [List.getD_eq_getElem _ _ (tableau ζ a).1.2]
  exact (tableau ζ a).2.2

theorem box_ex {i j : ℕ} (h : j < (rowLens ζ).getD i 0) : ∃ a, row ζ a = i ∧ col ζ a = j := by
  have hi : i < (rowLens ζ).length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (not_lt.1 hc)] at h
    omega
  rw [List.getD_eq_getElem _ _ hi] at h
  refine ⟨(tableau ζ).symm ⟨⟨i, hi⟩, ⟨j, h⟩⟩, ?_, ?_⟩ <;> simp [row, col]

theorem sort_replicate (m a : ℕ) :
    (Multiset.replicate m a).sort (· ≥ ·) = List.replicate m a := by
  apply List.eq_replicate_iff.2
  constructor
  · simp
  · intro b hb; rw [Multiset.mem_sort] at hb; exact Multiset.eq_of_mem_replicate hb

theorem lens_ones (n : ℕ) : rowLens (partOnes n) = List.replicate n 1 := sort_replicate n 1

theorem lens_three (n : ℕ) (hn : 7 ≤ n) :
    rowLens (partThree n hn) = 3 :: List.replicate (n - 3) 1 := by
  unfold rowLens partThree
  rw [Multiset.sort_cons, sort_replicate]
  intro b hb; rw [Multiset.eq_of_mem_replicate hb]; norm_num

theorem lens_hook (n : ℕ) (hn : 7 ≤ n) :
    rowLens (partHook n hn) = (n - 2) :: List.replicate 2 1 := by
  unfold rowLens partHook
  rw [Multiset.sort_cons, sort_replicate]
  intro b hb; rw [Multiset.eq_of_mem_replicate hb]; show 1 ≤ n - 2; omega

theorem lens_two (n : ℕ) (hn : 7 ≤ n) :
    rowLens (partTwoTwo n hn) = 2 :: 2 :: List.replicate (n - 4) 1 := by
  unfold rowLens partTwoTwo
  rw [Multiset.sort_cons, Multiset.sort_cons, sort_replicate]
  · intro b hb; rw [Multiset.eq_of_mem_replicate hb]; norm_num
  · intro b hb
    rcases Multiset.mem_cons.1 hb with h | h
    · rw [h]
    · rw [Multiset.eq_of_mem_replicate h]; norm_num

theorem getD_rep (m i : ℕ) : (List.replicate m 1).getD i 0 ≤ 1 := by
  by_cases h : i < m
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]; omega

theorem shape_ones (a : Fin n) : col (partOnes n) a = 0 := by
  have h := box_lt (ζ := partOnes n) a
  rw [lens_ones] at h
  have := getD_rep n (row (partOnes n) a)
  omega

theorem shape_three (hn : 7 ≤ n) : ∃ w x y : Fin n, w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
    (row (partThree n hn) w = 0 ∧ row (partThree n hn) x = 0 ∧ row (partThree n hn) y = 0) ∧
    (∀ a, a ≠ x → a ≠ y → col (partThree n hn) a = 0) := by
  have L := lens_three n hn
  obtain ⟨w, hw, hw'⟩ := box_ex (ζ := partThree n hn) (i := 0) (j := 0) (by rw [L]; simp)
  obtain ⟨x, hx, hx'⟩ := box_ex (ζ := partThree n hn) (i := 0) (j := 1) (by rw [L]; simp)
  obtain ⟨y, hy, hy'⟩ := box_ex (ζ := partThree n hn) (i := 0) (j := 2) (by rw [L]; simp)
  refine ⟨w, x, y, ?_, ?_, ?_, ⟨hw, hx, hy⟩, ?_⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · intro a h1 h2
    have h := box_lt (ζ := partThree n hn) a
    rw [L] at h
    rcases hr : row (partThree n hn) a with _ | r
    · rw [hr] at h
      simp only [List.getD_cons_zero] at h
      by_contra h0
      have h12 : col (partThree n hn) a = 1 ∨ col (partThree n hn) a = 2 := by omega
      rcases h12 with h3 | h3
      · exact h1 (rc_inj (hr.trans hx.symm) (h3.trans hx'.symm))
      · exact h2 (rc_inj (hr.trans hy.symm) (h3.trans hy'.symm))
    · rw [hr, List.getD_cons_succ] at h
      have := getD_rep (n - 3) r
      omega

theorem shape_hook (hn : 7 ≤ n) : ∃ w x y : Fin n, w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
    (col (partHook n hn) w = 0 ∧ col (partHook n hn) x = 0 ∧ col (partHook n hn) y = 0) ∧
    (∀ a, a ≠ x → a ≠ y → row (partHook n hn) a = 0) := by
  have L := lens_hook n hn
  obtain ⟨w, hw, hw'⟩ := box_ex (ζ := partHook n hn) (i := 0) (j := 0) (by rw [L]; simp; omega)
  obtain ⟨x, hx, hx'⟩ := box_ex (ζ := partHook n hn) (i := 1) (j := 0) (by rw [L]; simp)
  obtain ⟨y, hy, hy'⟩ := box_ex (ζ := partHook n hn) (i := 2) (j := 0) (by rw [L]; simp)
  refine ⟨w, x, y, ?_, ?_, ?_, ⟨hw', hx', hy'⟩, ?_⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · intro a h1 h2
    have h := box_lt (ζ := partHook n hn) a
    rw [L] at h
    rcases hr : row (partHook n hn) a with _ | r
    · rfl
    · exfalso
      rw [hr, List.getD_cons_succ] at h
      have h3 := getD_rep 2 r
      have hc : col (partHook n hn) a = 0 := by omega
      have hr2 : r < 2 := by
        by_contra hge
        rw [List.getD_eq_default _ _ (by simpa using hge)] at h
        omega
      have h12 : r = 0 ∨ r = 1 := by omega
      rcases h12 with rfl | rfl
      · exact h1 (rc_inj (hr.trans hx.symm) (hc.trans hx'.symm))
      · exact h2 (rc_inj (hr.trans hy.symm) (hc.trans hy'.symm))

/-- here `u, v` are the two boxes of the second column -/
theorem shape_two (hn : 7 ≤ n) : ∃ w u x v : Fin n,
    (w ≠ u ∧ w ≠ x ∧ w ≠ v ∧ u ≠ x ∧ u ≠ v ∧ x ≠ v) ∧
    (row (partTwoTwo n hn) w = row (partTwoTwo n hn) u ∧
      row (partTwoTwo n hn) x = row (partTwoTwo n hn) v ∧
      col (partTwoTwo n hn) u = col (partTwoTwo n hn) v) ∧
    (∀ a, a ≠ u → a ≠ v → col (partTwoTwo n hn) a = 0) := by
  have L := lens_two n hn
  obtain ⟨w, hw, hw'⟩ := box_ex (ζ := partTwoTwo n hn) (i := 0) (j := 0) (by rw [L]; simp)
  obtain ⟨u, hu, hu'⟩ := box_ex (ζ := partTwoTwo n hn) (i := 0) (j := 1) (by rw [L]; simp)
  obtain ⟨x, hx, hx'⟩ := box_ex (ζ := partTwoTwo n hn) (i := 1) (j := 0) (by rw [L]; simp)
  obtain ⟨v, hv, hv'⟩ := box_ex (ζ := partTwoTwo n hn) (i := 1) (j := 1) (by rw [L]; simp)
  refine ⟨w, u, x, v, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega
  · intro a h1 h2
    have h := box_lt (ζ := partTwoTwo n hn) a
    rw [L] at h
    rcases hr : row (partTwoTwo n hn) a with _ | _ | r
    · rw [hr] at h
      simp only [List.getD_cons_zero] at h
      by_contra h0
      exact h1 (rc_inj (hr.trans hu.symm) (by omega))
    · rw [hr] at h
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h
      by_contra h0
      exact h2 (rc_inj (hr.trans hv.symm) (by omega))
    · rw [hr, List.getD_cons_succ, List.getD_cons_succ] at h
      have := getD_rep (n - 4) r
      omega

end shapes

/-! ### Coefficients of the four Young symmetrizers -/

section coeffs
variable {n : ℕ} {ζ : n.Partition}

/-- indicator of `s x = x'` and `s y = y'` -/
def ind (s : Perm (Fin n)) (x x' y y' : Fin n) : ℂ := if s x = x' ∧ s y = y' then 1 else 0

theorem y_pq {p q : Perm (Fin n)} (hp : IsP ζ p) (hq : IsQ ζ q) :
    (youngSymmetrizer ζ).coeff (p * q) = sg q := by
  rw [semi_y.pq hp hq, y_one, mul_one]

theorem cover_ones : Cover (partOnes n) := fun g =>
  Or.inl ⟨1, g, fun _ => rfl, fun a => by rw [shape_ones, shape_ones], (one_mul g).symm⟩

theorem y_ones (g : Perm (Fin n)) : (youngSymmetrizer (partOnes n)).coeff g = sg g := by
  have := y_pq (ζ := partOnes n) (p := 1) (q := g) (fun _ => rfl)
    (fun a => by rw [shape_ones, shape_ones])
  rwa [one_mul] at this

/-- signed sum over the bijections of `{w, x, y}` -/
noncomputable def br (s : Perm (Fin n)) (w x y : Fin n) : ℂ :=
  ind s x x y y - ind s x y y x - ind s x w y y - ind s x x y w + ind s x w y x + ind s x y y w

/-- a permutation agreeing with `g` on `x, y`, if both images lie in `{w, x, y}` -/
theorem six (g : Perm (Fin n)) {w x y : Fin n} (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) :
    (∃ p : Perm (Fin n), p x = g x ∧ p y = g y ∧ sg p = br g w x y ∧
      (p = 1 ∨ p = swap x y ∨ p = swap w x ∨ p = swap w y ∨ p = swap w x * swap x y ∨
        p = swap w y * swap x y)) ∨
    ((∃ a b, a ≠ b ∧ (a = w ∨ a = x ∨ a = y) ∧ (b = w ∨ b = x ∨ b = y) ∧
      a ≠ g x ∧ a ≠ g y ∧ b ≠ g x ∧ b ≠ g y) ∧ br g w x y = 0) := by
  have hg : g x ≠ g y := fun h => hxy (g.injective h)
  have s1 : swap w x x = w := swap_apply_right _ _
  have s2 : swap w x y = y := swap_apply_of_ne_of_ne hwy.symm hxy.symm
  have s3 : swap w y y = w := swap_apply_right _ _
  have s4 : swap w y x = x := swap_apply_of_ne_of_ne hwx.symm hxy
  have s5 : swap x y x = y := swap_apply_left _ _
  have s6 : swap x y y = x := swap_apply_right _ _
  by_cases h : (g x = w ∨ g x = x ∨ g x = y) ∧ (g y = w ∨ g y = x ∨ g y = y)
  · left
    obtain ⟨h1 | h1 | h1, h2 | h2 | h2⟩ := h
    · exact absurd (h1.trans h2.symm) hg
    · exact ⟨swap w x * swap x y, by simp [s5, s2, s6, s1, h1, h2] <;> skip, by
        simp [s5, s2, s6, s1, h1, h2], by
        simp [br, ind, h1, h2, sg_mul, sg_swap, *, hwx.symm, hwy.symm, hxy.symm], by simp⟩
    · exact ⟨swap w x, by simp [h1], by simp [s2, h2], by
        simp [br, ind, h1, h2, sg_swap, *, hwx.symm, hwy.symm, hxy.symm], by simp⟩
    · exact ⟨swap w y, by simp [s4, h1], by simp [h2], by
        simp [br, ind, h1, h2, sg_swap, *, hwx.symm, hwy.symm, hxy.symm], by simp⟩
    · exact absurd (h1.trans h2.symm) hg
    · exact ⟨1, by simp [h1], by simp [h2], by
        simp [br, ind, h1, h2, sg_one, *, hwx.symm, hwy.symm, hxy.symm], by simp⟩
    · exact ⟨swap w y * swap x y, by simp [s5, s3, h1, h2], by simp [s6, s4, h1, h2], by
        simp [br, ind, h1, h2, sg_mul, sg_swap, *, hwx.symm, hwy.symm, hxy.symm], by simp⟩
    · exact ⟨swap x y, by simp [h1], by simp [h2], by
        simp [br, ind, h1, h2, sg_swap, *, hwx.symm, hwy.symm, hxy.symm], by simp⟩
    · exact absurd (h1.trans h2.symm) hg
  · right
    constructor
    · by_cases e1 : g x = w ∨ g x = x ∨ g x = y
      · have e2 : ¬ (g y = w ∨ g y = x ∨ g y = y) := fun e => h ⟨e1, e⟩
        push Not at e2
        obtain ⟨a1, a2, a3⟩ := e2
        rcases e1 with e | e | e
        · exact ⟨x, y, hxy, by simp, by simp, by rw [e]; exact hwx.symm, a2.symm,
            by rw [e]; exact hwy.symm, a3.symm⟩
        · exact ⟨w, y, hwy, by simp, by simp, by rw [e]; exact hwx, a1.symm,
            by rw [e]; exact hxy.symm, a3.symm⟩
        · exact ⟨w, x, hwx, by simp, by simp, by rw [e]; exact hwy, a1.symm,
            by rw [e]; exact hxy, a2.symm⟩
      · push Not at e1
        obtain ⟨a1, a2, a3⟩ := e1
        by_cases e : g y = w
        · exact ⟨x, y, hxy, by simp, by simp, a2.symm, by rw [e]; exact hwx.symm, a3.symm,
            by rw [e]; exact hwy.symm⟩
        by_cases e' : g y = x
        · exact ⟨w, y, hwy, by simp, by simp, a1.symm, by rw [e']; exact hwx, a3.symm,
            by rw [e']; exact hxy.symm⟩
        · exact ⟨w, x, hwx, by simp, by simp, a1.symm, Ne.symm e, a2.symm, Ne.symm e'⟩
    · unfold br ind
      rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]
      · ring
      all_goals (rintro ⟨h1, h2⟩; exact h (by simp [h1, h2]))

theorem three_main (hn : 7 ≤ n) : ∃ w x y : Fin n, w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
    Cover (partThree n hn) ∧
    ∀ g, (youngSymmetrizer (partThree n hn)).coeff g = sg g * br g w x y := by
  obtain ⟨w, x, y, hwx, hwy, hxy, ⟨rw0, rx0, ry0⟩, hcol⟩ := shape_three hn
  have key : ∀ g : Perm (Fin n), (∃ p q, IsP (partThree n hn) p ∧ IsQ (partThree n hn) q ∧
      g = p * q ∧ sg q = sg g * br g w x y) ∨
      ((∃ a b, a ≠ b ∧ row (partThree n hn) (g a) = row (partThree n hn) (g b) ∧
        col (partThree n hn) a = col (partThree n hn) b) ∧ br g w x y = 0) := by
    intro g
    rcases six g hwx hwy hxy with ⟨p, hx, hy, hs, hp⟩ | ⟨⟨a, b, hab, ha, hb, h1, h2, h3, h4⟩, h0⟩
    · left
      have e1 : IsP (partThree n hn) (swap x y) := IsP_swap (rx0.trans ry0.symm)
      have e2 : IsP (partThree n hn) (swap w x) := IsP_swap (rw0.trans rx0.symm)
      have e3 : IsP (partThree n hn) (swap w y) := IsP_swap (rw0.trans ry0.symm)
      refine ⟨p, p⁻¹ * g, ?_, ?_, by group, ?_⟩
      · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun _ => rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e2.mul e1
        · exact e3.mul e1
      · have fx : (p⁻¹ * g) x = x := by
          rw [Perm.mul_apply, ← hx, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        have fy : (p⁻¹ * g) y = y := by
          rw [Perm.mul_apply, ← hy, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        intro a
        by_cases ax : a = x
        · rw [ax, fx]
        by_cases ay : a = y
        · rw [ay, fy]
        rw [hcol a ax ay, hcol]
        · intro h; exact ax ((p⁻¹ * g).injective (h.trans fx.symm))
        · intro h; exact ay ((p⁻¹ * g).injective (h.trans fy.symm))
      · rw [sg_mul, sg_inv, hs, mul_comm]
    · right
      refine ⟨⟨g⁻¹ a, g⁻¹ b, fun h => hab (g⁻¹.injective h), ?_, ?_⟩, h0⟩
      · rw [← Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Perm.one_apply]
        have : ∀ c, (c = w ∨ c = x ∨ c = y) → row (partThree n hn) c = 0 := by
          rintro c (rfl | rfl | rfl) <;> assumption
        rw [this a ha, this b hb]
      · have : ∀ c, c ≠ g x → c ≠ g y → col (partThree n hn) (g⁻¹ c) = 0 := by
          intro c h1 h2
          apply hcol
          · intro h; exact h1 (Perm.inv_eq_iff_eq.1 h)
          · intro h; exact h2 (Perm.inv_eq_iff_eq.1 h)
        rw [this a h1 h2, this b h3 h4]
  refine ⟨w, x, y, hwx, hwy, hxy, ?_, ?_⟩
  · intro g
    rcases key g with ⟨p, q, hp, hq, e, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨p, q, hp, hq, e⟩
    · exact Or.inr h
  · intro g
    rcases key g with ⟨p, q, hp, hq, e, hs⟩ | ⟨h, h0⟩
    · rw [← hs, e, y_pq hp hq]
    · rw [semi_y.zero h, h0, mul_zero]

theorem hook_main (hn : 7 ≤ n) : ∃ w x y : Fin n, w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
    Cover (partHook n hn) ∧
    ∀ g, (youngSymmetrizer (partHook n hn)).coeff g⁻¹ = br g w x y := by
  obtain ⟨w, x, y, hwx, hwy, hxy, ⟨rw0, rx0, ry0⟩, hcol⟩ := shape_hook hn
  have key : ∀ g : Perm (Fin n), (∃ p q, IsP (partHook n hn) p ∧ IsQ (partHook n hn) q ∧
      g⁻¹ = p * q ∧ sg q = br g w x y) ∨
      ((∃ a b, a ≠ b ∧ row (partHook n hn) (g⁻¹ a) = row (partHook n hn) (g⁻¹ b) ∧
        col (partHook n hn) a = col (partHook n hn) b) ∧ br g w x y = 0) := by
    intro g
    rcases six g hwx hwy hxy with ⟨p, hx, hy, hs, hp⟩ | ⟨⟨a, b, hab, ha, hb, h1, h2, h3, h4⟩, h0⟩
    · left
      have e1 : IsQ (partHook n hn) (swap x y) := IsQ_swap (rx0.trans ry0.symm)
      have e2 : IsQ (partHook n hn) (swap w x) := IsQ_swap (rw0.trans rx0.symm)
      have e3 : IsQ (partHook n hn) (swap w y) := IsQ_swap (rw0.trans ry0.symm)
      refine ⟨g⁻¹ * p, p⁻¹, ?_, IsQ.inv ?_, by group, ?_⟩
      rotate_left
      · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun _ => rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e2.mul e1
        · exact e3.mul e1
      · rw [sg_inv, hs]
      · have fx : (g⁻¹ * p) x = x := by
          rw [Perm.mul_apply, hx, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        have fy : (g⁻¹ * p) y = y := by
          rw [Perm.mul_apply, hy, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        intro a
        by_cases ax : a = x
        · rw [ax, fx]
        by_cases ay : a = y
        · rw [ay, fy]
        rw [hcol a ax ay, hcol]
        · intro h; exact ax ((g⁻¹ * p).injective (h.trans fx.symm))
        · intro h; exact ay ((g⁻¹ * p).injective (h.trans fy.symm))
    · right
      refine ⟨⟨a, b, hab, ?_, ?_⟩, h0⟩
      · have : ∀ c, c ≠ g x → c ≠ g y → row (partHook n hn) (g⁻¹ c) = 0 := by
          intro c h1 h2
          apply hcol
          · intro h; exact h1 (Perm.inv_eq_iff_eq.1 h)
          · intro h; exact h2 (Perm.inv_eq_iff_eq.1 h)
        rw [this a h1 h2, this b h3 h4]
      · have : ∀ c, (c = w ∨ c = x ∨ c = y) → col (partHook n hn) c = 0 := by
          rintro c (rfl | rfl | rfl) <;> assumption
        rw [this a ha, this b hb]
  refine ⟨w, x, y, hwx, hwy, hxy, ?_, ?_⟩
  · intro g
    rcases key g⁻¹ with ⟨p, q, hp, hq, e, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨p, q, hp, hq, by rw [← e, inv_inv]⟩
    · rw [inv_inv] at h; exact Or.inr h
  · intro g
    rcases key g with ⟨p, q, hp, hq, e, hs⟩ | ⟨h, h0⟩
    · rw [← hs, e, y_pq hp hq]
    · rw [semi_y.zero h, h0]

/-- the bracket for the shape `(2,2,1,...)` -/
noncomputable def bs (s : Perm (Fin n)) (w u x v : Fin n) : ℂ :=
  ind s u u v v + ind s u v v u - ind s u w v v - ind s u v v w - ind s u u v x - ind s u x v u
    + ind s u w v x + ind s u x v w

theorem two_main (hn : 7 ≤ n) : ∃ w u x v : Fin n,
    (w ≠ u ∧ w ≠ x ∧ w ≠ v ∧ u ≠ x ∧ u ≠ v ∧ x ≠ v) ∧
    Cover (partTwoTwo n hn) ∧
    ∀ g, (youngSymmetrizer (partTwoTwo n hn)).coeff g = sg g * bs g w u x v := by
  obtain ⟨w, u, x, v, ⟨hwu, hwx, hwv, hux, huv, hxv⟩, ⟨r1, r2, c1⟩, hcol⟩ := shape_two hn
  have e1 : IsP (partTwoTwo n hn) (swap w u) := IsP_swap r1
  have e2 : IsP (partTwoTwo n hn) (swap x v) := IsP_swap r2
  have qq : ∀ q : Perm (Fin n), (q u = u ∧ q v = v) ∨ (q u = v ∧ q v = u) →
      IsQ (partTwoTwo n hn) q := by
    intro q hq a
    by_cases au : a = u
    · rcases hq with h | h <;> rw [au, h.1]
      exact c1.symm
    by_cases av : a = v
    · rcases hq with h | h <;> rw [av, h.2]
      exact c1
    have k1 : q a ≠ q u := fun h => au (q.injective h)
    have k2 : q a ≠ q v := fun h => av (q.injective h)
    rw [hcol a au av, hcol]
    · rcases hq with h | h
      · rwa [h.1] at k1
      · rwa [h.2] at k2
    · rcases hq with h | h
      · rwa [h.2] at k2
      · rwa [h.1] at k1
  have mk : ∀ (g p : Perm (Fin n)), IsP (partTwoTwo n hn) p → sg p = bs g w u x v →
      ((g u = p u ∧ g v = p v) ∨ (g u = p v ∧ g v = p u)) →
      (∃ p q, IsP (partTwoTwo n hn) p ∧ IsQ (partTwoTwo n hn) q ∧
      g = p * q ∧ sg q = sg g * bs g w u x v) := by
    intro g p hp hs h
    refine ⟨p, p⁻¹ * g, hp, qq _ ?_, by group, by rw [sg_mul, sg_inv, hs, mul_comm]⟩
    simp only [Perm.mul_apply, Perm.inv_eq_iff_eq]
    exact h
  have s1 : swap w u u = w := swap_apply_right _ _
  have s2 : swap w u v = v := swap_apply_of_ne_of_ne hwv.symm huv.symm
  have s3 : swap x v v = x := swap_apply_right _ _
  have s4 : swap x v u = u := swap_apply_of_ne_of_ne hux huv
  have s5 : swap w u x = x := swap_apply_of_ne_of_ne hwx.symm hux.symm
  have key : ∀ g : Perm (Fin n), (∃ p q, IsP (partTwoTwo n hn) p ∧ IsQ (partTwoTwo n hn) q ∧
      g = p * q ∧ sg q = sg g * bs g w u x v) ∨
      ((∃ a b, a ≠ b ∧ row (partTwoTwo n hn) (g a) = row (partTwoTwo n hn) (g b) ∧
        col (partTwoTwo n hn) a = col (partTwoTwo n hn) b) ∧ bs g w u x v = 0) := by
    intro g
    have zz : ∀ c d, c ≠ d → row (partTwoTwo n hn) c = row (partTwoTwo n hn) d →
        c ≠ g u → c ≠ g v → d ≠ g u → d ≠ g v →
        (∃ a b, a ≠ b ∧ row (partTwoTwo n hn) (g a) = row (partTwoTwo n hn) (g b) ∧
        col (partTwoTwo n hn) a = col (partTwoTwo n hn) b) := by
      intro c d hcd hr h1 h2 h3 h4
      refine ⟨g⁻¹ c, g⁻¹ d, fun h => hcd (g⁻¹.injective h), ?_, ?_⟩
      · rw [← Perm.mul_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Perm.one_apply, hr]
      · rw [hcol, hcol]
        · intro h; exact h3 (Perm.inv_eq_iff_eq.1 h)
        · intro h; exact h4 (Perm.inv_eq_iff_eq.1 h)
        · intro h; exact h1 (Perm.inv_eq_iff_eq.1 h)
        · intro h; exact h2 (Perm.inv_eq_iff_eq.1 h)
    by_cases H1 : (g u = w ∨ g u = u) ∧ (g v = x ∨ g v = v)
    · left
      obtain ⟨h1 | h1, h2 | h2⟩ := H1
      · exact mk g (swap w u * swap x v) (e1.mul e2)
          (by simp [bs, ind, h1, h2, sg_mul, sg_swap, *, hwu.symm, hwx.symm, hwv.symm, hux.symm, huv.symm, hxv.symm])
          (by simp [*])
      · exact mk g (swap w u) e1
          (by simp [bs, ind, h1, h2, sg_mul, sg_swap, *, hwu.symm, hwx.symm, hwv.symm, hux.symm, huv.symm, hxv.symm])
          (by simp [*])
      · exact mk g (swap x v) e2
          (by simp [bs, ind, h1, h2, sg_mul, sg_swap, *, hwu.symm, hwx.symm, hwv.symm, hux.symm, huv.symm, hxv.symm])
          (by simp [*])
      · exact mk g 1 (fun _ => rfl)
          (by simp [bs, ind, h1, h2, sg_one, *, hwu.symm, hwx.symm, hwv.symm, hux.symm, huv.symm, hxv.symm])
          (by simp [*])
    by_cases H2 : (g u = x ∨ g u = v) ∧ (g v = w ∨ g v = u)
    · left
      obtain ⟨h1 | h1, h2 | h2⟩ := H2
      · exact mk g (swap w u * swap x v) (e1.mul e2)
          (by simp [bs, ind, h1, h2, sg_mul, sg_swap, *, hwu.symm, hwx.symm, hwv.symm, hux.symm, huv.symm, hxv.symm])
          (by simp [*])
      · exact mk g (swap x v) e2
          (by simp [bs, ind, h1, h2, sg_mul, sg_swap, *, hwu.symm, hwx.symm, hwv.symm, hux.symm, huv.symm, hxv.symm])
          (by simp [*])
      · exact mk g (swap w u) e1
          (by simp [bs, ind, h1, h2, sg_mul, sg_swap, *, hwu.symm, hwx.symm, hwv.symm, hux.symm, huv.symm, hxv.symm])
          (by simp [*])
      · exact mk g 1 (fun _ => rfl)
          (by simp [bs, ind, h1, h2, sg_one, *, hwu.symm, hwx.symm, hwv.symm, hux.symm, huv.symm, hxv.symm])
          (by simp [*])
    right
    constructor
    · by_cases K : g u = w ∨ g u = u ∨ g v = w ∨ g v = u
      · refine zz x v hxv r2 ?_ ?_ ?_ ?_ <;> grind
      · push Not at K
        exact zz w u hwu r1 K.1.symm K.2.2.1.symm K.2.1.symm K.2.2.2.symm
    · unfold bs ind
      rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right,
        ite_eq_right, ite_eq_right]
      · ring
      all_goals (rintro ⟨h1, h2⟩; first | exact H1 (by simp [h1, h2]) | exact H2 (by simp [h1, h2]))
  refine ⟨w, u, x, v, ⟨hwu, hwx, hwv, hux, huv, hxv⟩, ?_, ?_⟩
  · intro g
    rcases key g with ⟨p, q, hp, hq, e, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨p, q, hp, hq, e⟩
    · exact Or.inr h
  · intro g
    rcases key g with ⟨p, q, hp, hq, e, hs⟩ | ⟨h, h0⟩
    · rw [← hs, e, y_pq hp hq]
    · rw [semi_y.zero h, h0, mul_zero]

end coeffs

