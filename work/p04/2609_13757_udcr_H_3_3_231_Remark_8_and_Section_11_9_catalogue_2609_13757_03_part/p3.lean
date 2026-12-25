
/-! ## The twist family -/

noncomputable def ph (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

noncomputable def W : Fin 3 → ℂ := ![1, om, -1 - om]

lemma ph_add (s t : ℝ) : ph (s + t) = ph s * ph t := by
  apply Complex.ext
  · simp [ph, Real.cos_add]
  · simp [ph, Real.sin_add]; ring

/-- The Minkowski sum of three triangles with twists `θ i` and signs `ε i`. -/
noncomputable def Q (θ ε : Fin 3 → ℝ) (v : Vt) : ℂ :=
  ∑ i, (ε i : ℂ) * ph (θ i) * W (v i)

def Sg (ε : Fin 3 → ℝ) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

def T (θ : Fin 3 → ℝ) : Prop := ∀ ε, Sg ε → OK (Q θ ε)

noncomputable def mulL (c : ℂ) (hc : c ≠ 0) : ℂ ≃ₗ[ℝ] ℂ :=
  (LinearEquiv.smulOfNeZero ℂ ℂ c hc).restrictScalars ℝ

lemma mulL_apply (c : ℂ) (hc : c ≠ 0) (x : ℂ) : mulL c hc x = c * x := rfl

lemma ph_ne (t : ℝ) : ph t ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [ph] at h1 h2
  have := Real.sin_sq_add_cos_sq t
  rw [h1, h2] at this
  norm_num at this

lemma T_rot (c : ℝ) (θ : Fin 3 → ℝ) (h : T (fun i => θ i + c)) : T θ := by
  intro ε hε
  rw [← OK_lin (mulL (ph c) (ph_ne c))]
  convert h ε hε using 2 with v
  rw [mulL_apply, Q, Q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ph_add]; ring

lemma T_perm (π : Equiv.Perm (Fin 3)) (θ : Fin 3 → ℝ) (h : T (θ ∘ π)) : T θ := by
  intro ε hε
  apply OK_perm π.symm
  convert h (ε ∘ π) (fun i => hε _) using 2 with v
  unfold Q
  rw [← Equiv.sum_comp π]
  simp

def cyc (j : Fin 3) : Equiv.Perm (Fin 3) := Equiv.addRight j

lemma W_add (a b : Fin 3) : W (a + b) = W a * W b := by
  fin_cases a <;> fin_cases b <;> simp [W] <;>
    first | linear_combination om_eq | linear_combination -om_eq

lemma ph_third : ph (Real.pi / 3) = -W 2 := by
  apply Complex.ext
  · simp [ph, W, om, Real.cos_pi_div_three]; norm_num
  · simp [ph, W, om, Real.sin_pi_div_three]

lemma ph_int (k : ℤ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ j, ph (k * (Real.pi / 3)) = s * W j := by
  induction k using Int.induction_on with
  | zero => exact ⟨1, Or.inl rfl, 0, by simp [ph, W, Complex.ext_iff]⟩
  | succ i ih =>
    obtain ⟨s, hs, j, h⟩ := ih
    refine ⟨-s, by rcases hs with rfl | rfl <;> simp, j + 2, ?_⟩
    push_cast at h ⊢
    rw [add_mul, one_mul, ph_add, h, ph_third, W_add]; ring
  | pred i ih =>
    obtain ⟨s, hs, j, h⟩ := ih
    refine ⟨-s, by rcases hs with rfl | rfl <;> simp, j + 1, ?_⟩
    have e : ph ((-(i:ℤ) - 1 : ℤ) * (Real.pi / 3)) * ph (Real.pi / 3)
        = ph ((-(i:ℤ) : ℤ) * (Real.pi / 3)) := by
      rw [← ph_add]; congr 1; push_cast; ring
    have w1 : W 2 * W 1 = 1 := by rw [← W_add]; simp [W]
    rw [h, ph_third] at e
    rw [W_add]
    push_cast at e ⊢
    linear_combination (-W 1) * e - ph ((-(i:ℝ) - 1) * (Real.pi / 3)) * w1

lemma T_shift (θ θ' : Fin 3 → ℝ) (k : Fin 3 → ℤ) (hk : ∀ i, θ i = θ' i + k i * (Real.pi / 3))
    (h : T θ') : T θ := by
  intro ε hε
  choose s hs j hj using ph_int
  apply OK_relabel (fun i => (cyc (j (k i))).symm)
  convert h (fun i => ε i * s (k i)) ?_ using 2 with v
  · unfold Q
    refine Finset.sum_congr rfl fun i _ => ?_
    have : W (v i) = W ((cyc (j (k i))).symm (v i)) * W (j (k i)) := by
      rw [← W_add]; congr 1; exact ((cyc (j (k i))).apply_symm_apply (v i)).symm
    rw [this, hk, ph_add, hj]; push_cast; ring
  · intro i
    rcases hε i with h | h <;> rcases hs (k i) with h' | h' <;> simp [h, h']

/-- Reduction to `θ = (0, x, x+y)` with gaps `x ≤ y`, `x ≤ z`, `x + y + z = π/3`. -/
lemma T_all (H : ∀ x y : ℝ, 0 ≤ x → x ≤ y → 2 * x + y ≤ Real.pi / 3 → T ![0, x, x + y])
    (θ : Fin 3 → ℝ) : T θ := by
  have hp : 0 < Real.pi / 3 := by positivity
  have S : ∀ a b c : ℝ, a ≤ b → b ≤ c → c ≤ a + Real.pi / 3 → T ![a, b, c] := by
    have S0 : ∀ a b c : ℝ, a ≤ b → b - a ≤ c - b → 2 * (b - a) + (c - b) ≤ Real.pi / 3 →
        T ![a, b, c] := by
      intro a b c h1 h2 h3
      apply T_rot (-a)
      convert H (b - a) (c - b) (by linarith) h2 h3 using 1
      ext i; fin_cases i <;> simp <;> ring
    intro a b c h1 h2 h3
    by_cases A : b - a ≤ c - b ∧ b - a ≤ a + Real.pi / 3 - c
    · exact S0 a b c h1 A.1 (by linarith [A.2])
    by_cases B : c - b ≤ a + Real.pi / 3 - c
    · -- start at b
      have B' : c - b ≤ b - a := by
        by_contra h; exact A ⟨by linarith, by linarith⟩
      have := S0 b c (a + Real.pi / 3) h2 (by linarith) (by linarith)
      apply T_shift _ ![a + Real.pi / 3, b, c] ![-1, 0, 0] (by intro i; fin_cases i <;> simp)
      apply T_perm (finRotate 3)
      convert this using 1
      ext i; fin_cases i <;> rfl
    · have B' : a + Real.pi / 3 - c ≤ b - a := by
        by_contra h; exact A ⟨by linarith, by linarith⟩
      have := S0 c (a + Real.pi / 3) (b + Real.pi / 3) (by linarith) (by linarith) (by linarith)
      apply T_shift _ ![a + Real.pi / 3, b + Real.pi / 3, c] ![-1, -1, 0]
        (by intro i; fin_cases i <;> simp)
      apply T_perm (finRotate 3).symm
      convert this using 1
      ext i; fin_cases i <;> rfl
  set r : Fin 3 → ℝ := fun i => θ i - ⌊θ i / (Real.pi / 3)⌋ * (Real.pi / 3) with hr
  have r0 : ∀ i, 0 ≤ r i := fun i => by
    have := Int.floor_le (θ i / (Real.pi / 3))
    rw [le_div_iff₀ hp] at this
    simp only [hr]; linarith
  have r1 : ∀ i, r i ≤ Real.pi / 3 := fun i => by
    have := (Int.lt_floor_add_one (θ i / (Real.pi / 3))).le
    rw [div_le_iff₀ hp] at this
    simp only [hr]; linarith
  apply T_shift θ r (fun i => ⌊θ i / (Real.pi / 3)⌋) (fun i => by simp [hr])
  apply T_perm (Tuple.sort r)
  have hm := Tuple.monotone_sort r
  have := S _ _ _ (hm (show (0 : Fin 3) ≤ 1 by decide)) (hm (show (1 : Fin 3) ≤ 2 by decide))
    (by simp only [Function.comp]; linarith [r0 (Tuple.sort r 0), r1 (Tuple.sort r 2)])
  convert this using 1
  ext i; fin_cases i <;> rfl

lemma ph_of_unit {u : ℂ} (h : ‖u‖ = 1) : ∃ t, u = ph t := by
  refine ⟨u.arg, ?_⟩
  apply Complex.ext
  · have := Complex.norm_mul_cos_arg u
    rw [h, one_mul] at this; exact this.symm
  · have := Complex.norm_mul_sin_arg u
    rw [h, one_mul] at this; exact this.symm

/-- Every faithful unit-distance realization is, up to relabelling, translation and scaling,
one of the drawings `Q θ 1`. -/
lemma OK_of_T (H : ∀ θ, T θ) (p : Vt → ℂ) (hp : Faithful H33 p) : OK p := by
  obtain ⟨hinj, hd⟩ := hp
  have hd' : ∀ u v, hammingDist u v = 1 → dist (p u) (p v) = 1 := fun u v h => (hd u v).2 h
  have hus : ∀ u v, hammingDist u v = 1 → (p u - p v) * star (p u - p v) = 1 := fun u v h =>
    norm_one_mul_star (by rw [← Complex.dist_eq]; exact hd' u v h)
  have g01 : ∀ a b c, p ![a, b, c] = p ![a, 0, c] + p ![0, b, c] - p ![0, 0, c] := by
    intro a b c
    refine grid om_eq om_star (fun a b => p ![a, b, c]) ?_ ?_ ?_ ?_ ?_ a b
    · intro a b a' b' h
      have := hinj h
      exact ⟨by simpa using congrFun this 0, by simpa using congrFun this 1⟩
    · intro b; exact hus _ _ (by revert b c; decide)
    · intro a; exact hus _ _ (by revert a c; decide)
    · intro b
      exact tri_eq (hd' _ _ (by revert b c; decide)) (hd' _ _ (by revert b c; decide))
        (hd' _ _ (by revert b c; decide))
    · intro a
      exact tri_eq (hd' _ _ (by revert a c; decide)) (hd' _ _ (by revert a c; decide))
        (hd' _ _ (by revert a c; decide))
  have g02 : ∀ a b c, p ![a, b, c] = p ![a, b, 0] + p ![0, b, c] - p ![0, b, 0] := by
    intro a b c
    refine grid om_eq om_star (fun a c => p ![a, b, c]) ?_ ?_ ?_ ?_ ?_ a c
    · intro a c a' c' h
      have := hinj h
      exact ⟨by simpa using congrFun this 0, by simpa using congrFun this 2⟩
    · intro c; exact hus _ _ (by revert b c; decide)
    · intro a; exact hus _ _ (by revert a b; decide)
    · intro c
      exact tri_eq (hd' _ _ (by revert b c; decide)) (hd' _ _ (by revert b c; decide))
        (hd' _ _ (by revert b c; decide))
    · intro a
      exact tri_eq (hd' _ _ (by revert a b; decide)) (hd' _ _ (by revert a b; decide))
        (hd' _ _ (by revert a b; decide))
  have g12 : ∀ b c, p ![0, b, c] = p ![0, b, 0] + p ![0, 0, c] - p ![0, 0, 0] := by
    intro b c
    refine grid om_eq om_star (fun b c => p ![0, b, c]) ?_ ?_ ?_ ?_ ?_ b c
    · intro a c a' c' h
      have := hinj h
      exact ⟨by simpa using congrFun this 1, by simpa using congrFun this 2⟩
    · intro c; exact hus _ _ (by revert c; decide)
    · intro a; exact hus _ _ (by revert a; decide)
    · intro c
      exact tri_eq (hd' _ _ (by revert c; decide)) (hd' _ _ (by revert c; decide))
        (hd' _ _ (by revert c; decide))
    · intro a
      exact tri_eq (hd' _ _ (by revert a; decide)) (hd' _ _ (by revert a; decide))
        (hd' _ _ (by revert a; decide))
  -- one coordinate line
  have tri : ∀ f : Fin 3 → ℂ, dist (f 1) (f 0) = 1 → dist (f 2) (f 0) = 1 → dist (f 1) (f 2) = 1 →
      ∃ (c : ℂ) (t : ℝ) (π : Equiv.Perm (Fin 3)), ∀ k, (√3 : ℂ) * f (π k) = c + ph t * W k := by
    intro f h1 h2 h3
    have h3c : (√3 : ℂ) * √3 = 3 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) sq3
    set c : ℂ := (f 0 + f 1 + f 2) / 3 with hc
    -- it suffices to find a relabelling `f ∘ π = c + U W`
    have fin : ∀ π : Equiv.Perm (Fin 3), dist (f (π 1)) (f (π 0)) = 1 →
        (∀ k, f (π k) = c + (f (π 0) - c) * W k) →
        ∃ (c : ℂ) (t : ℝ) (π : Equiv.Perm (Fin 3)), ∀ k, (√3 : ℂ) * f (π k) = c + ph t * W k := by
      intro π hd h
      have hU : ‖(√3 : ℂ) * (f (π 0) - c)‖ = 1 := by
        have e : f (π 1) - f (π 0) = (√3 : ℂ) * (f (π 0) - c) * ((om - 1) / √3) := by
          have hs : (√3 : ℂ) ≠ 0 := by
            intro h; rw [h] at h3c; norm_num at h3c
          have := h 1
          simp [W] at this
          field_simp
          linear_combination this
        have n1 : ‖(om - 1) / (√3 : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
          have : ‖om - 1‖ = √3 := by
            rw [Complex.norm_def]; congr 1
            simp [Complex.normSq_apply, om]; nlinarith [sq3]
          rw [this, div_self (by positivity)]
        rw [Complex.dist_eq, e, norm_mul, n1, mul_one] at hd
        exact hd
      obtain ⟨t, ht⟩ := ph_of_unit hU
      refine ⟨√3 * c, t, π, fun k => ?_⟩
      rw [h k, ← ht]; ring
    rcases tri_eq h1 h2 h3 with h | h
    · refine fin 1 h1 fun k => ?_
      fin_cases k <;> simp [W, hc]
      · linear_combination (-(1 + 2 * om) / 3) * h + (2 / 3) * (f 1 - f 2) * om_eq
      · linear_combination ((1 + 2 * om) / 3) * h + (2 / 3) * (f 2 - f 1) * om_eq
    · refine fin (Equiv.swap 1 2) (by simpa [Equiv.swap_apply_def] using h2) fun k => ?_
      fin_cases k <;> simp [W, hc, Equiv.swap_apply_def]
      · linear_combination (-(1 + 2 * om) / 3) * h + (2 / 3) * (f 2 - f 1) * om_eq
      · linear_combination ((1 + 2 * om) / 3) * h + (2 / 3) * (f 1 - f 2) * om_eq
  obtain ⟨c0, t0, π0, e0⟩ := tri (fun k => p ![k, 0, 0]) (hd' _ _ (by decide)) (hd' _ _ (by decide))
    (hd' _ _ (by decide))
  obtain ⟨c1, t1, π1, e1⟩ := tri (fun k => p ![0, k, 0]) (hd' _ _ (by decide)) (hd' _ _ (by decide))
    (hd' _ _ (by decide))
  obtain ⟨c2, t2, π2, e2⟩ := tri (fun k => p ![0, 0, k]) (hd' _ _ (by decide)) (hd' _ _ (by decide))
    (hd' _ _ (by decide))
  apply OK_relabel ![π0, π1, π2]
  have hs : (√3 : ℂ) ≠ 0 := by
    have : √3 ≠ 0 := by positivity
    exact_mod_cast this
  rw [← OK_lin (mulL (√3 : ℂ) hs), ← OK_tr (-(c0 + c1 + c2 - 2 * √3 * p ![0, 0, 0]))]
  convert H ![t0, t1, t2] (fun _ => 1) (fun _ => Or.inl rfl) using 2 with v
  have hv : (fun i => (![π0, π1, π2] : Fin 3 → Equiv.Perm (Fin 3)) i (v i))
      = ![π0 (v 0), π1 (v 1), π2 (v 2)] := by
    ext i; fin_cases i <;> rfl
  have ex : p ![π0 (v 0), π1 (v 1), π2 (v 2)] = p ![π0 (v 0), 0, 0] + p ![0, π1 (v 1), 0]
      + p ![0, 0, π2 (v 2)] - 2 * p ![0, 0, 0] := by
    linear_combination g01 (π0 (v 0)) (π1 (v 1)) (π2 (v 2)) + g02 (π0 (v 0)) 0 (π2 (v 2))
      + g12 (π1 (v 1)) (π2 (v 2))
  rw [hv, mulL_apply, ex, Q, Fin.sum_univ_three]
  have a0 := e0 (v 0)
  have a1 := e1 (v 1)
  have a2 := e2 (v 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_one] at a0 a1 a2 ⊢
  linear_combination a0 + a1 + a2
