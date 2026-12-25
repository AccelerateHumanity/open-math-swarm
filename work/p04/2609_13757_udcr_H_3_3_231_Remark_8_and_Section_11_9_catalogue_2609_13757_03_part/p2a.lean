
/-! ## Theorem 5 of the paper: faithful realizations are Minkowski sums -/

lemma unit_tri {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (hn : star w = -1 - w) {a b c : ℂ}
    (ha : a * star a = 1) (hb : b * star b = 1) (hc : c * star c = 1)
    (h : a + w * b + (-1 - w) * c = 0) : a + b + c = 0 ∨ a - b = 0 ∧ b - c = 0 := by
  have h' : star a + (-1 - w) * star b + w * star c = 0 := by
    have := congrArg star h
    simp only [star_add, star_mul', star_sub, star_neg, star_one, star_zero, hn] at this
    linear_combination this
  have h2 : b * c + (-1 - w) * a * c + w * a * b = 0 := by
    linear_combination a * b * c * h' - b * c * ha - (-1 - w) * a * c * hb - w * a * b * hc
  have ea : a = -(w * b) - (-1 - w) * c := by linear_combination h
  have hw2 : w ^ 2 = -1 - w := by linear_combination hw
  have h3 : (-1 - w) * ((b - c) * (b - (-1 - w) * c)) = 0 := by
    rw [ea] at h2
    ring_nf at h2 ⊢
    simp only [hw2] at h2 ⊢
    linear_combination -h2
  have hne : (-1 - w) ≠ 0 := by
    intro h
    have e : w = -1 := by linear_combination -h
    rw [e] at hw; norm_num at hw
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hne) with h4 | h4
  · right
    exact ⟨by linear_combination h - (1 + w) * h4, h4⟩
  · left
    have eb : b = (-1 - w) * c := by linear_combination h4
    rw [eb] at h ⊢
    linear_combination h + c * hw

lemma unit_tri' {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (hn : star w = -1 - w) {a b c : ℂ}
    (ha : a * star a = 1) (hb : b * star b = 1) (hc : c * star c = 1)
    (h : a + (-1 - w) * b + w * c = 0) : a + b + c = 0 ∨ a - b = 0 ∧ b - c = 0 := by
  refine unit_tri (w := -1 - w) (by linear_combination hw) ?_ ha hb hc (by linear_combination h)
  rw [star_sub, star_neg, star_one, hn]

lemma add_of_cols (z : Fin 3 → Fin 3 → ℂ)
    (h1 : (z 0 1 - z 0 0) - (z 1 1 - z 1 0) = 0) (h2 : (z 0 1 - z 0 0) - (z 2 1 - z 2 0) = 0)
    (hk : ∃ k : ℂ, ∀ a, z a 2 - z a 0 = k * (z a 1 - z a 0)) :
    ∀ a b, z a b = z a 0 + z 0 b - z 0 0 := by
  obtain ⟨k, hk⟩ := hk
  have e0 := hk 0
  have e1 := hk 1
  have e2 := hk 2
  intro a b
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · ring
  · ring
  · ring
  · ring
  · linear_combination -h1
  · linear_combination e1 - e0 - k * h1
  · ring
  · linear_combination -h2
  · linear_combination e2 - e0 - k * h2

lemma add_of_rows (z : Fin 3 → Fin 3 → ℂ)
    (h1 : (z 1 0 - z 0 0) - (z 1 1 - z 0 1) = 0) (h2 : (z 1 0 - z 0 0) - (z 1 2 - z 0 2) = 0)
    (hk : ∃ k : ℂ, ∀ b, z 2 b - z 0 b = k * (z 1 b - z 0 b)) :
    ∀ a b, z a b = z a 0 + z 0 b - z 0 0 := by
  intro a b
  have := add_of_cols (fun a b => z b a) h1 h2 hk b a
  linear_combination this

lemma col2 {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (z : Fin 3 → Fin 3 → ℂ)
    (c0 : z 0 0 + w * z 0 1 + (-1 - w) * z 0 2 = 0) (c1 : z 1 0 + w * z 1 1 + (-1 - w) * z 1 2 = 0)
    (c2 : z 2 0 + w * z 2 1 + (-1 - w) * z 2 2 = 0) :
    ∃ k : ℂ, ∀ a, z a 2 - z a 0 = k * (z a 1 - z a 0) := by
  refine ⟨1 + w, fun a => ?_⟩
  have : z a 0 + w * z a 1 + (-1 - w) * z a 2 = 0 := by
    fin_cases a <;> assumption
  linear_combination w * this + (z a 2 - z a 1) * hw

lemma col2' {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (z : Fin 3 → Fin 3 → ℂ)
    (c0 : z 0 0 + (-1 - w) * z 0 1 + w * z 0 2 = 0) (c1 : z 1 0 + (-1 - w) * z 1 1 + w * z 1 2 = 0)
    (c2 : z 2 0 + (-1 - w) * z 2 1 + w * z 2 2 = 0) :
    ∃ k : ℂ, ∀ a, z a 2 - z a 0 = k * (z a 1 - z a 0) :=
  col2 (w := -1 - w) (by linear_combination hw) z (by linear_combination c0)
    (by linear_combination c1) (by linear_combination c2)

lemma row2 {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (z : Fin 3 → Fin 3 → ℂ)
    (c0 : z 0 0 + w * z 1 0 + (-1 - w) * z 2 0 = 0) (c1 : z 0 1 + w * z 1 1 + (-1 - w) * z 2 1 = 0)
    (c2 : z 0 2 + w * z 1 2 + (-1 - w) * z 2 2 = 0) :
    ∃ k : ℂ, ∀ a, z 2 a - z 0 a = k * (z 1 a - z 0 a) := col2 hw (fun a b => z b a) c0 c1 c2

lemma row2' {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (z : Fin 3 → Fin 3 → ℂ)
    (c0 : z 0 0 + (-1 - w) * z 1 0 + w * z 2 0 = 0) (c1 : z 0 1 + (-1 - w) * z 1 1 + w * z 2 1 = 0)
    (c2 : z 0 2 + (-1 - w) * z 1 2 + w * z 2 2 = 0) :
    ∃ k : ℂ, ∀ a, z 2 a - z 0 a = k * (z 1 a - z 0 a) := col2' hw (fun a b => z b a) c0 c1 c2

