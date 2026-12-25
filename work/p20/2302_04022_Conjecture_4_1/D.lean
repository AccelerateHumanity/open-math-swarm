
/-! ### The three shapes -/

section Shapes

variable {n : ℕ} {r c : Fin n → ℕ}

/-- indicator that `g` sends entry `u` to row `v` -/
noncomputable def E (r : Fin n → ℕ) (g : Perm (Fin n)) (u : Fin n) (v : ℕ) : ℂ :=
  if r (g u) = v then 1 else 0

lemma E_left {p : Perm (Fin n)} (hp : ∀ i, r (p i) = r i) (g : Perm (Fin n)) (u : Fin n) (v : ℕ) :
    E r (p * g) u v = E r g u v := by simp [E, hp]

lemma E_swap (g : Perm (Fin n)) (i j u : Fin n) (v : ℕ) :
    E r (g * swap i j) u v = E r g (swap i j u) v := by simp [E]

lemma E_conj_one {b : Fin n} {v : ℕ} (hr : ∀ i, r i = v ↔ i = b) (τ x : Perm (Fin n)) (u : Fin n) :
    E r (x⁻¹ * τ * x) u v = D τ x u b := by
  unfold E D
  have : r ((x⁻¹ * τ * x) u) = v ↔ τ (x u) = x b := by
    rw [hr]; exact x.symm_apply_eq
  simp only [this]

lemma E_conj_two {b b' : Fin n} (hb : b ≠ b') {v : ℕ} (hr : ∀ i, r i = v ↔ i = b ∨ i = b')
    (τ x : Perm (Fin n)) (u : Fin n) :
    E r (x⁻¹ * τ * x) u v = D τ x u b + D τ x u b' := by
  unfold E D
  have : r ((x⁻¹ * τ * x) u) = v ↔ τ (x u) = x b ∨ τ (x u) = x b' := by
    rw [hr]; exact or_congr x.symm_apply_eq x.symm_apply_eq
  simp only [this]
  have : ¬ (τ (x u) = x b ∧ τ (x u) = x b') := fun h => hb (x.injective (h.1.symm.trans h.2))
  split_ifs <;> simp_all

/-- function for the shape `(n-1,1)` -/
noncomputable def d1 (r : Fin n → ℕ) (a b : Fin n) (g : Perm (Fin n)) : ℂ := E r g b 1 - E r g a 1

lemma d1_adm {a b : Fin n} (hab : a ≠ b)
    (hc : ∀ i j, i ≠ j → c i = c j → (i = a ∧ j = b) ∨ (i = b ∧ j = a)) : Adm r c (d1 r a b) := by
  constructor
  · intro p g hp; simp only [d1, E_left hp]
  · intro i j g hij h
    simp only [d1, E_swap]
    rcases hc i j hij h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma d1_sum (hn : 7 ≤ n) {a b : Fin n} (hab : a ≠ b) (hr : ∀ i, r i = 1 ↔ i = b)
    (τ : Perm (Fin n)) :
    ∑ x : Perm (Fin n), d1 r a b (x⁻¹ * τ * x) = W n 1 * cF1 τ - W n 2 * cP1 τ := by
  simp only [d1, E_conj_one hr, Finset.sum_sub_distrib]
  rw [sF1 τ hn, sP1 τ hn ((inj2 _ _).2 hab)]

/-- function for the shape `(n-2,2)` -/
noncomputable def d2 (r : Fin n → ℕ) (a b a' b' : Fin n) (g : Perm (Fin n)) : ℂ :=
  (E r g b 1 - E r g a 1) * (E r g b' 1 - E r g a' 1)

lemma d2_adm {a b a' b' : Fin n} (hi : Function.Injective ![a, b, a', b'])
    (hc : ∀ i j, i ≠ j → c i = c j → (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
      (i = a' ∧ j = b') ∨ (i = b' ∧ j = a')) : Adm r c (d2 r a b a' b') := by
  rw [inj4] at hi
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hi
  constructor
  · intro p g hp; simp only [d2, E_left hp]
  · intro i j g hij h
    simp only [d2, E_swap]
    rcases hc i j hij h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [swap_apply_def, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm,
        h6.symm]

lemma d2_sum (hn : 7 ≤ n) {a b a' b' : Fin n} (hi : Function.Injective ![a, b, a', b'])
    (hr : ∀ i, r i = 1 ↔ i = b ∨ i = b') (τ : Perm (Fin n)) :
    ∑ x : Perm (Fin n), d2 r a b a' b' (x⁻¹ * τ * x) =
      W n 2 * cF2 τ + W n 2 * cC2 τ - 2 * (W n 3 * cPF τ) - 2 * (W n 3 * cP2 τ)
        + 2 * (W n 4 * cPP τ) := by
  rw [inj4] at hi
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hi
  have e : ∀ x : Perm (Fin n), d2 r a b a' b' (x⁻¹ * τ * x) =
      D τ x b b * D τ x b' b' + D τ x b b' * D τ x b' b
      - D τ x a b * D τ x b' b' - D τ x a' b' * D τ x b b
      - D τ x a b' * D τ x b' b - D τ x a' b * D τ x b b'
      + D τ x a b * D τ x a' b' + D τ x a b' * D τ x a' b := by
    intro x
    simp only [d2, E_conj_two h5 hr]
    linear_combination D_mul_zero τ x (q := b) h5 + D_mul_zero τ x (q := b') h5
      - D_mul_zero τ x (q := b) h4 - D_mul_zero τ x (q := b') h4
      - D_mul_zero τ x (q := b) h3 - D_mul_zero τ x (q := b') h3
      + D_mul_zero τ x (q := b) h2 + D_mul_zero τ x (q := b') h2
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sF2 τ hn (p := b) (q := b') (by rw [inj2]; grind),
    sC2 τ hn (p := b) (q := b') (by rw [inj2]; grind),
    sPF τ hn (p := a) (q := b) (s := b') (by rw [inj3]; grind),
    sPF τ hn (p := a') (q := b') (s := b) (by rw [inj3]; grind),
    sP2 τ hn (p := a) (q := b') (s := b) (by rw [inj3]; grind),
    sP2 τ hn (p := a') (q := b) (s := b') (by rw [inj3]; grind),
    sPP τ hn (p := a) (q := b) (s := a') (t := b') (by rw [inj4]; grind),
    sPP τ hn (p := a) (q := b') (s := a') (t := b) (by rw [inj4]; grind)]
  ring

/-- function for the shape `(n-3,2,1)` -/
noncomputable def d3 (r : Fin n → ℕ) (a b w a' b' : Fin n) (g : Perm (Fin n)) : ℂ :=
  (E r g w 2 * E r g b 1 - E r g w 2 * E r g a 1 - E r g b 2 * E r g w 1 - E r g a 2 * E r g b 1
    + E r g b 2 * E r g a 1 + E r g a 2 * E r g w 1) * (E r g b' 1 - E r g a' 1)

lemma d3_adm {a b w a' b' : Fin n} (hi : Function.Injective ![a, b, w, a', b'])
    (hc : ∀ i j, i ≠ j → c i = c j →
      ((i = a ∨ i = b ∨ i = w) ∧ (j = a ∨ j = b ∨ j = w)) ∨
      ((i = a' ∨ i = b') ∧ (j = a' ∨ j = b'))) : Adm r c (d3 r a b w a' b') := by
  rw [inj5] at hi
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := hi
  constructor
  · intro p g hp; simp only [d3, E_left hp]
  · intro i j g hij h
    simp only [d3, E_swap]
    rcases hc i j hij h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
      first
      | exact absurd rfl hij
      | (simp [swap_apply_def, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm,
          h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm] <;> ring)

lemma d3_sum (hn : 7 ≤ n) {a b w a' b' : Fin n} (hi : Function.Injective ![a, b, w, a', b'])
    (hr : ∀ i, r i = 1 ↔ i = b ∨ i = b') (hr2 : ∀ i, r i = 2 ↔ i = w) (τ : Perm (Fin n)) :
    ∑ x : Perm (Fin n), d3 r a b w a' b' (x⁻¹ * τ * x) =
      W n 3 * cF3 τ - 3 * (W n 4 * cPFF τ) + 3 * (W n 5 * cPPF τ) - W n 3 * cC3 τ
        + 3 * (W n 4 * cP3 τ) - 3 * (W n 5 * cP2P τ) := by
  rw [inj5] at hi
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := hi
  have e : ∀ x : Perm (Fin n), d3 r a b w a' b' (x⁻¹ * τ * x) =
      -- source of `w` is `w`
      D τ x b b * D τ x b' b' * D τ x w w + D τ x b b' * D τ x b' b * D τ x w w
      - D τ x a' b' * D τ x b b * D τ x w w - D τ x a' b * D τ x b b' * D τ x w w
      - D τ x a b * D τ x b' b' * D τ x w w - D τ x a b' * D τ x b' b * D τ x w w
      + D τ x a b * D τ x a' b' * D τ x w w + D τ x a b' * D τ x a' b * D τ x w w
      -- source of `w` is `b`, and `w` is a source
      - D τ x b w * D τ x w b * D τ x b' b' - D τ x b w * D τ x w b' * D τ x b' b
      + D τ x b w * D τ x w b * D τ x a' b' + D τ x a' b * D τ x b w * D τ x w b'
      -- source of `w` is `a`, and `b` is a source
      - D τ x a w * D τ x b b * D τ x b' b' - D τ x b b' * D τ x b' b * D τ x a w
      + D τ x a w * D τ x a' b' * D τ x b b + D τ x a' b * D τ x b b' * D τ x a w
      -- source of `w` is `b`, and `a` is a source
      + D τ x a b * D τ x b w * D τ x b' b' + D τ x a b' * D τ x b' b * D τ x b w
      - D τ x a b * D τ x b w * D τ x a' b' - D τ x a' b * D τ x b w * D τ x a b'
      -- source of `w` is `a`, and `w` is a source
      + D τ x a w * D τ x w b * D τ x b' b' + D τ x a w * D τ x w b' * D τ x b' b
      - D τ x a w * D τ x w b * D τ x a' b' - D τ x a w * D τ x w b' * D τ x a' b := by
    intro x
    simp only [d3, E_conj_two h7 hr, E_conj_one hr2]
    have z := fun (p p' q : Fin n) (h : p ≠ p') => D_mul_zero τ x (q := q) h
    linear_combination
      D τ x w w * (z b b' b h7 + z b b' b' h7 - z b a' b h6 - z b a' b' h6
        - z a b' b h4 - z a b' b' h4 + z a a' b h3 + z a a' b' h3)
      - D τ x b w * (z w b' b h9 + z w b' b' h9 - z w a' b h8 - z w a' b' h8)
      - D τ x a w * (z b b' b h7 + z b b' b' h7 - z b a' b h6 - z b a' b' h6)
      + D τ x b w * (z a b' b h4 + z a b' b' h4 - z a a' b h3 - z a a' b' h3)
      + D τ x a w * (z w b' b h9 + z w b' b' h9 - z w a' b h8 - z w a' b' h8)
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sF3 τ hn (p := b) (q := b') (s := w) (by rw [inj3]; grind),
    sCF τ hn (p := b) (q := b') (s := w) (by rw [inj3]; grind),
    sPFF τ hn (p := a') (q := b') (s := b) (t := w) (by rw [inj4]; grind),
    sP2F τ hn (p := a') (q := b) (s := b') (t := w) (by rw [inj4]; grind),
    sPFF τ hn (p := a) (q := b) (s := b') (t := w) (by rw [inj4]; grind),
    sP2F τ hn (p := a) (q := b') (s := b) (t := w) (by rw [inj4]; grind),
    sPPF τ hn (p := a) (q := b) (s := a') (t := b') (u := w) (by rw [inj5]; grind),
    sPPF τ hn (p := a) (q := b') (s := a') (t := b) (u := w) (by rw [inj5]; grind),
    sCF τ hn (p := b) (q := w) (s := b') (by rw [inj3]; grind),
    sC3 τ hn (p := b) (q := w) (s := b') (by rw [inj3]; grind),
    sCP τ hn (p := b) (q := w) (s := a') (t := b') (by rw [inj4]; grind),
    sP3 τ hn (p := a') (q := b) (s := w) (t := b') (by rw [inj4]; grind),
    sPFF τ hn (p := a) (q := w) (s := b) (t := b') (by rw [inj4]; grind),
    sCP τ hn (p := b) (q := b') (s := a) (t := w) (by rw [inj4]; grind),
    sPPF τ hn (p := a) (q := w) (s := a') (t := b') (u := b) (by rw [inj5]; grind),
    sP2P τ hn (p := a') (q := b) (s := b') (t := a) (u := w) (by rw [inj5]; grind),
    sP2F τ hn (p := a) (q := b) (s := w) (t := b') (by rw [inj4]; grind),
    sP3 τ hn (p := a) (q := b') (s := b) (t := w) (by rw [inj4]; grind),
    sP2P τ hn (p := a) (q := b) (s := w) (t := a') (u := b') (by rw [inj5]; grind),
    sP2P τ hn (p := a') (q := b) (s := w) (t := a) (u := b') (by rw [inj5]; grind),
    sP2F τ hn (p := a) (q := w) (s := b) (t := b') (by rw [inj4]; grind),
    sP3 τ hn (p := a) (q := w) (s := b') (t := b) (by rw [inj4]; grind),
    sP2P τ hn (p := a) (q := w) (s := b) (t := a') (u := b') (by rw [inj5]; grind),
    sP2P τ hn (p := a) (q := w) (s := b') (t := a') (u := b) (by rw [inj5]; grind)]
  ring

/-- Passing to the transposed tableau. -/
lemma adm_transpose {d : Perm (Fin n) → ℂ} (h : Adm r c d) :
    Adm c r (fun g => ((Perm.sign g : ℤ) : ℂ) * d g⁻¹) := by
  constructor
  · intro p g hp
    have hp' : ∀ i, c (p⁻¹ i) = c i := by intro i; have := hp (p⁻¹ i); simpa using this.symm
    have hs : ((Perm.sign p : ℤ) : ℂ) * ((Perm.sign p : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul]; simp
    simp only [mul_inv_rev]
    rw [adm_col h _ _ hp', Perm.sign_mul, Perm.sign_inv]
    push_cast
    linear_combination ((Perm.sign g : ℤ) : ℂ) * d g⁻¹ * hs
  · intro i j g hij hr
    have hp : ∀ x, r (swap i j x) = r x := by
      intro x; simp only [swap_apply_def]; split_ifs with h1 h2
      · rw [h1, hr]
      · rw [h2, hr]
      · rfl
    simp only [mul_inv_rev, swap_inv]
    rw [h.1 _ _ hp, Perm.sign_mul, Perm.sign_swap hij]; push_cast; ring

/-! ### Closed forms of the normalised characters -/

/-- normalised character of `(n-1,1)` on a `k`-cycle -/
noncomputable def chA (n k : ℝ) : ℝ := (n - k - 1) / (n - 1)
/-- normalised character of `(n-2,2)` on a `k`-cycle -/
noncomputable def chB (n k : ℝ) : ℝ :=
  ((n - k) * (n - k - 3) + 2 * (if k = 2 then 1 else 0)) / (n * (n - 3))
/-- normalised character of `(n-3,2,1)` on a `k`-cycle -/
noncomputable def chZ (n k : ℝ) : ℝ :=
  ((n - k) * (n - k - 2) * (n - k - 4) - 3 * (if k = 3 then 1 else 0)) / (n * (n - 2) * (n - 4))

lemma W_div (n m : ℕ) : W n m / (Fintype.card (Perm (Fin n)) : ℂ) = 1 / (n.descFactorial m : ℂ) := by
  have : (Fintype.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold W; field_simp

lemma dfac (hn : 7 ≤ n) : ((n.descFactorial 1 : ℕ) : ℂ) = n ∧ ((n.descFactorial 2 : ℕ) : ℂ) = n * (n - 1) ∧
    ((n.descFactorial 3 : ℕ) : ℂ) = n * (n - 1) * (n - 2) ∧
    ((n.descFactorial 4 : ℕ) : ℂ) = n * (n - 1) * (n - 2) * (n - 3) ∧
    ((n.descFactorial 5 : ℕ) : ℂ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
  rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

lemma nne (hn : 7 ≤ n) : (n:ℂ) ≠ 0 ∧ (n:ℂ) - 1 ≠ 0 ∧ (n:ℂ) - 2 ≠ 0 ∧ (n:ℂ) - 3 ≠ 0 ∧ (n:ℂ) - 4 ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show m + 7 ≠ 0 by omega)
  · rw [show ((m + 7 : ℕ) : ℂ) - 1 = ((m + 6 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast (by omega)
  · rw [show ((m + 7 : ℕ) : ℂ) - 2 = ((m + 5 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast (by omega)
  · rw [show ((m + 7 : ℕ) : ℂ) - 3 = ((m + 4 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast (by omega)
  · rw [show ((m + 7 : ℕ) : ℂ) - 4 = ((m + 3 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast (by omega)

lemma val1 (hn : 7 ≤ n) {τ : Perm (Fin n)} {k : ℕ} (hk : τ.support.card = k)
    (hkn : k + 1 ≤ n) :
    (W n 1 * cF1 τ - W n 2 * cP1 τ) / (Fintype.card (Perm (Fin n)) : ℂ) = ((chA n k : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hkn
  have hN : n = (c + 1) + k := by omega
  rw [vF1 hk hN, vP1 hk]
  have cc : ((c + 1 : ℕ) : ℂ) = n - k := by rw [hN]; push_cast; ring
  rw [cc, sub_div, mul_div_right_comm, mul_div_right_comm, W_div, W_div]
  obtain ⟨f1, f2, -⟩ := dfac hn
  obtain ⟨n0, n1, -⟩ := nne hn
  rw [f1, f2, chA]; push_cast; field_simp; ring

lemma val2 (hn : 7 ≤ n) {τ : Perm (Fin n)} (h : τ.IsCycle) {k : ℕ} (hk : τ.support.card = k)
    (hkn : k + 1 ≤ n) :
    (W n 2 * cF2 τ + W n 2 * cC2 τ - 2 * (W n 3 * cPF τ) - 2 * (W n 3 * cP2 τ)
        + 2 * (W n 4 * cPP τ)) / (Fintype.card (Perm (Fin n)) : ℂ) = ((chB n k : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hkn
  have hN : n = (c + 1) + k := by omega
  rw [vF2 hk hN (by omega), vC2 h hk, vPF hk hN, vP2 h hk, vPP h hk]
  have cc : ((c + 1 : ℕ) : ℂ) = n - k := by rw [hN]; push_cast; ring
  have w := W_div n
  set K : ℂ := (Fintype.card (Perm (Fin n)) : ℂ) with hK
  have hK0 : K ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have w' : ∀ m, W n m = K * (1 / (n.descFactorial m : ℂ)) := fun m => by rw [← w m]; field_simp
  obtain ⟨f1, f2, f3, f4, f5⟩ := dfac hn
  obtain ⟨n0, n1, n2, n3, n4⟩ := nne hn
  rw [cc, w', w', w', f2, f3, f4, chB]
  have q2 : ((k:ℝ) = 2) ↔ k = 2 := by norm_cast
  simp only [q2]
  split_ifs with h2
  · subst h2; push_cast; field_simp; ring
  · push_cast; field_simp; ring

lemma val3 (hn : 7 ≤ n) {τ : Perm (Fin n)} (h : τ.IsCycle) {k : ℕ} (hk : τ.support.card = k)
    (hkn : k + 1 ≤ n) :
    (W n 3 * cF3 τ - 3 * (W n 4 * cPFF τ) + 3 * (W n 5 * cPPF τ) - W n 3 * cC3 τ
        + 3 * (W n 4 * cP3 τ) - 3 * (W n 5 * cP2P τ)) / (Fintype.card (Perm (Fin n)) : ℂ)
      = ((chZ n k : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hkn
  have hN : n = (c + 1) + k := by omega
  rw [vF3 hk hN (by omega), vPFF hk hN (by omega), vPPF h hk hN, vC3 h hk, vP3 h hk, vP2P h hk]
  have cc : ((c + 1 : ℕ) : ℂ) = n - k := by rw [hN]; push_cast; ring
  have w := W_div n
  set K : ℂ := (Fintype.card (Perm (Fin n)) : ℂ) with hK
  have hK0 : K ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have w' : ∀ m, W n m = K * (1 / (n.descFactorial m : ℂ)) := fun m => by rw [← w m]; field_simp
  obtain ⟨f1, f2, f3, f4, f5⟩ := dfac hn
  obtain ⟨n0, n1, n2, n3, n4⟩ := nne hn
  rw [cc, w', w', w', f3, f4, f5, chZ]
  have q3 : ((k:ℝ) = 3) ↔ k = 3 := by norm_cast
  simp only [q3]
  by_cases h2 : k = 2
  · subst h2; norm_num; field_simp; ring
  by_cases h3 : k = 3
  · subst h3; norm_num; field_simp; ring
  simp only [h2, h3, or_self, if_false]
  push_cast; field_simp; ring

end Shapes

/-! ### The key inequality -/

/-- The multiplier `R` of the first difference. -/
noncomputable def mult (n : ℝ) : ℝ := (2 * n - 5) * (n - 5) / (3 * (n - 3))

/-- For even `k ≤ n-2`. -/
lemma key_even {n k : ℝ} (hn : 7 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 2) :
    0 < (- chB n k - chZ n k) + mult n * (chA n k - chZ n k) := by
  have n1 : 0 < n - 1 := by linarith
  have n2 : 0 < n - 2 := by linarith
  have n3 : 0 < n - 3 := by linarith
  have n4 : 0 < n - 4 := by linarith
  have n0 : 0 < n := by linarith
  have d3 : (0:ℝ) ≤ if k = 3 then 1 else 0 := by split_ifs <;> norm_num
  have e : (- chB n k - chZ n k) + mult n * (chA n k - chZ n k) =
      ((n - k - 1) * ((2*n-5)*(n-5) + (2*n-5)*(n-5)/(n-1) - (n-k)*(2*(n-k)-7))
        - 6 * (if k = 2 then 1 else 0) + 6 * (if k = 3 then 1 else 0)) / (3 * n * (n - 3)) := by
    unfold chA chB chZ mult
    generalize (if k = 2 then (1:ℝ) else 0) = u
    generalize (if k = 3 then (1:ℝ) else 0) = v
    field_simp; ring
  rw [e]
  apply div_pos _ (by positivity)
  have p : 0 < (2*n-5)*(n-5)/(n-1) := by
    apply div_pos _ n1; apply mul_pos <;> linarith
  have b : 3 < (2*n-5)*(n-5) + (2*n-5)*(n-5)/(n-1) - (n-k)*(2*(n-k)-7) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hkn)]
  split_ifs with h2 h3 h3
  · nlinarith
  · subst h2; nlinarith
  · nlinarith [mul_pos (show 0 < n - k - 1 by linarith) (show 0 < _ from lt_trans (by norm_num) b)]
  · nlinarith [mul_pos (show 0 < n - k - 1 by linarith) (show 0 < _ from lt_trans (by norm_num) b)]

/-- For odd `k ≤ n-2`. -/
lemma key_odd {n k : ℝ} (hn : 7 ≤ n) (hk : 3 ≤ k) (hkn : k = n - 2 ∨ k ≤ n - 3) :
    0 < (chB n k - chZ n k) + mult n * (chA n k - chZ n k) := by
  have n1 : 0 < n - 1 := by linarith
  have n2 : 0 < n - 2 := by linarith
  have n3 : 0 < n - 3 := by linarith
  have n4 : 0 < n - 4 := by linarith
  have n0 : 0 < n := by linarith
  have k2 : k ≠ 2 := by intro h; linarith
  rcases hkn with rfl | hkn
  · have k3 : n - 2 ≠ 3 := by intro h; linarith
    have e : (chB n (n-2) - chZ n (n-2)) + mult n * (chA n (n-2) - chZ n (n-2)) =
      ((2*n-5)*(n-5) + (2*n-5)*(n-5)/(n-1) - 6) / (3 * n * (n - 3)) := by
      unfold chA chB chZ mult
      simp only [k2, k3, if_false]
      field_simp; ring
    rw [e]
    apply div_pos _ (by positivity)
    have p : 0 < (2*n-5)*(n-5)/(n-1) := by
      apply div_pos _ n1; apply mul_pos <;> linarith
    nlinarith
  · have h1 := key_even hn (by linarith : (2:ℝ) ≤ k) (by linarith)
    have h2 : 0 ≤ chB n k := by
      unfold chB
      simp only [k2, if_false]
      apply div_nonneg _ (by positivity)
      have := mul_nonneg (show 0 ≤ n - k by linarith) (show 0 ≤ n - k - 3 by linarith)
      linarith
    linarith

/-- For `k = n-1`. -/
lemma key_top {n : ℝ} (hn : 7 ≤ n) :
    (- chB n (n-1) - chZ n (n-1)) + mult n * (chA n (n-1) - chZ n (n-1)) = 0 ∧
    0 < - chB n (n-1) - chZ n (n-1) := by
  have n1 : 0 < n - 1 := by linarith
  have n2 : 0 < n - 2 := by linarith
  have n3 : 0 < n - 3 := by linarith
  have n4 : 0 < n - 4 := by linarith
  have n0 : 0 < n := by linarith
  have k2 : n - 1 ≠ 2 := by intro h; linarith
  have k3 : n - 1 ≠ 3 := by intro h; linarith
  constructor
  · unfold chA chB chZ mult
    simp only [k2, k3, if_false]
    field_simp; ring
  · have e : - chB n (n-1) - chZ n (n-1) = ((2*n-5)*(n-5)) / (n * (n-2) * (n-3) * (n-4)) := by
      unfold chB chZ
      simp only [k2, k3, if_false]
      field_simp; ring
    rw [e]
    apply div_pos _ (by positivity)
    apply mul_pos <;> linarith
