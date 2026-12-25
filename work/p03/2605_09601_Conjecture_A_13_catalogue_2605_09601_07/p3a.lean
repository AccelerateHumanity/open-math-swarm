section labels
variable {M : ℕ}

/-- clockwise position -/
def clock (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) : ℕ :=
  if j.val = 0 ∨ j.val = M ∨ up j = true then j.val else 2 * M - j.val

/-- smaller diagonal -/
def IsSmaller (up : Fin (M + 1) → Bool) (p q r s : Fin (M + 1)) : Prop :=
  ∃ a b : Fin (M + 1), (a = p ∨ a = q ∨ a = r ∨ a = s) ∧ (b = p ∨ b = q ∨ b = r ∨ b = s) ∧ a < b ∧
    (∀ c, (c = p ∨ c = q ∨ c = r ∨ c = s) → c = a ∨ c = b ∨ b < c) ∧
    if up b = true then b = p ∨ b = r else a = p ∨ a = r

lemma clock_inj (up : Fin (M + 1) → Bool) : Function.Injective (clock up) := by
  intro a b h
  have := a.isLt; have := b.isLt
  unfold clock at h
  ext
  split_ifs at h <;> omega

lemma clock_cases (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) :
    ((j.val = 0 ∨ j.val = M ∨ up j = true) ∧ clock up j = j.val ∧ j.val ≤ M) ∨
    (up j = false ∧ 0 < j.val ∧ j.val < M ∧ clock up j = 2 * M - j.val) := by
  have := j.isLt
  unfold clock
  by_cases h : j.val = 0 ∨ j.val = M ∨ up j = true
  · left; rw [ite_eq_left h]; exact ⟨h, rfl, by omega⟩
  · right; rw [ite_eq_right h]; push Not at h
    exact ⟨by simpa using h.2.2, by omega, by omega, rfl⟩

/-- the vertex `j` is on the sweeping path at time `i` -/
def OnPath (up : Fin (M + 1) → Bool) (i : ℕ) (j : Fin (M + 1)) : Prop :=
  j.val = 0 ∨ j.val = M ∨ (up j = true ∧ j.val ≤ i) ∨ (up j = false ∧ i < j.val)

/-- least element of the Cambrian lattice -/
def E0 (up : Fin (M + 1) → Bool) (p q : Fin (M + 1)) : Prop :=
  p ≠ q ∧ ∃ i, i < M ∧ OnPath up i p ∧ OnPath up i q ∧
    ∀ z, OnPath up i z → ¬ (p.val < z.val ∧ z.val < q.val) ∧ ¬ (q.val < z.val ∧ z.val < p.val)

lemma E0_symm (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (h : E0 up p q) : E0 up q p := by
  obtain ⟨h1, i, h2, h3, h4, h5⟩ := h
  exact ⟨h1.symm, i, h2, h4, h3, fun z hz => (h5 z hz).symm⟩

/-- arithmetic form of `OnPath` -/
def OnP (M i j J : ℕ) : Prop := j = 0 ∨ j = M ∨ (J = j ∧ j ≤ i) ∨ (J ≠ j ∧ i < j)

lemma clock_or (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) :
    (clock up j = j.val ∧ j.val ≤ M) ∨ (0 < j.val ∧ j.val < M ∧ clock up j + j.val = 2 * M) := by
  rcases clock_cases up j with h | h
  · exact Or.inl h.2
  · exact Or.inr ⟨h.2.1, h.2.2.1, by omega⟩

lemma up_iff (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) (h0 : 0 < j.val) (h1 : j.val < M) :
    up j = true ↔ clock up j = j.val := by
  rcases clock_cases up j with h | h
  · have : up j = true := by
      rcases h.1 with h | h | h
      · omega
      · omega
      · exact h
    exact iff_of_true this h.2.1
  · refine iff_of_false (by rw [h.1]; simp) (by omega)

lemma onP_iff (up : Fin (M + 1) → Bool) (i : ℕ) (j : Fin (M + 1)) :
    OnPath up i j ↔ OnP M i j.val (clock up j) := by
  unfold OnPath OnP
  have := j.isLt
  by_cases h0 : j.val = 0
  · simp [h0]
  by_cases h1 : j.val = M
  · simp [h1]
  have := up_iff up j (by omega) (by omega)
  have h2 : up j = false ↔ clock up j ≠ j.val := by
    rw [Ne, ← this]; simp
  rw [this, h2]

set_option maxHeartbeats 1000000 in
lemma nc_arith {M i j p q r s P Q R S : ℕ} (hpq : p < q) (hrs : r < s)
    (cp : (P = p ∧ p ≤ M) ∨ (0 < p ∧ p < M ∧ P + p = 2 * M))
    (cq : (Q = q ∧ q ≤ M) ∨ (0 < q ∧ q < M ∧ Q + q = 2 * M))
    (cr : (R = r ∧ r ≤ M) ∨ (0 < r ∧ r < M ∧ R + r = 2 * M))
    (cs : (S = s ∧ s ≤ M) ∨ (0 < s ∧ s < M ∧ S + s = 2 * M))
    (e1 : p = r → P = R) (e2 : p = s → P = S) (e3 : q = r → Q = R) (e4 : q = s → Q = S)
    (h3 : OnP M i p P) (h4 : OnP M i q Q) (h3' : OnP M j r R) (h4' : OnP M j s S)
    (a1 : OnP M i r R → ¬ (p < r ∧ r < q)) (a2 : OnP M i s S → ¬ (p < s ∧ s < q))
    (a3 : OnP M j p P → ¬ (r < p ∧ p < s)) (a4 : OnP M j q Q → ¬ (r < q ∧ q < s)) :
    ¬ ((P < R ∧ R < Q ∧ Q < S) ∨ (P < S ∧ S < Q ∧ Q < R) ∨ (Q < R ∧ R < P ∧ P < S) ∨
      (Q < S ∧ S < P ∧ P < R) ∨ (R < P ∧ P < S ∧ S < Q) ∨ (R < Q ∧ Q < S ∧ S < P) ∨
      (S < P ∧ P < R ∧ R < Q) ∨ (S < Q ∧ Q < R ∧ R < P)) := by
  -- in terms of labels, two crossing chords are of one of four kinds
  intro h
  have key : (p < r ∧ r < q ∧ q < s ∧ (R = r ∧ Q = q ∨ R ≠ r ∧ Q ≠ q)) ∨
      (r < p ∧ p < s ∧ s < q ∧ (P = p ∧ S = s ∨ P ≠ p ∧ S ≠ s)) ∨
      (p < r ∧ s < q ∧ (R = r ∧ S ≠ s ∨ R ≠ r ∧ S = s)) ∨
      (r < p ∧ q < s ∧ (P = p ∧ Q ≠ q ∨ P ≠ p ∧ Q = q)) := by
    clear h3 h4 h3' h4' a1 a2 a3 a4
    rcases cp with cp | cp <;> rcases cq with cq | cq <;> rcases cr with cr | cr <;>
      rcases cs with cs | cs <;> rcases h with h | h | h | h | h | h | h | h <;> omega
  clear h e1 e2 e3 e4
  unfold OnP at *
  rcases key with ⟨k1, k2, k3, k | k⟩ | ⟨k1, k2, k3, k | k⟩ | ⟨k1, k2, k | k⟩ | ⟨k1, k2, k | k⟩
  · clear cp cs a2 a3; omega
  · clear cp cs a2 a3; omega
  · clear cr cq a1 a4; omega
  · clear cr cq a1 a4; omega
  · clear cp cq a3 a4; omega
  · clear cp cq a3 a4; omega
  · clear cr cs a1 a2; omega
  · clear cr cs a1 a2; omega

lemma E0_nc_aux (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)} (hpq : p.val < q.val)
    (hrs : r.val < s.val) (h : E0 up p q) (h' : E0 up r s) : ¬ Cross (clock up) p q r s := by
  obtain ⟨-, i, h2, h3, h4, h5⟩ := h
  obtain ⟨-, j, h2', h3', h4', h5'⟩ := h'
  simp only [onP_iff] at *
  exact fun hc => nc_arith hpq hrs (clock_or up p) (clock_or up q) (clock_or up r) (clock_or up s)
    (fun e => by rw [Fin.ext e]) (fun e => by rw [Fin.ext e]) (fun e => by rw [Fin.ext e])
    (fun e => by rw [Fin.ext e]) h3 h4 h3' h4' (fun h => (h5 r h).1) (fun h => (h5 s h).1) (fun h => (h5' p h).1)
    (fun h => (h5' q h).1) (cross_lin hc)

lemma E0_nc (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)}
    (h : E0 up p q) (h' : E0 up r s) : ¬ Cross (clock up) p q r s := by
  have hpq : p.val ≠ q.val := fun e => h.1 (Fin.ext e)
  have hrs : r.val ≠ s.val := fun e => h'.1 (Fin.ext e)
  rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hrs with h2 | h2
  · exact E0_nc_aux up h1 h2 h h'
  · exact fun hc => E0_nc_aux up h1 h2 h (E0_symm up h') (cross_swap hc)
  · exact fun hc => E0_nc_aux up h1 h2 (E0_symm up h) h'
      (cross_symm (cross_swap (cross_symm hc)))
  · exact fun hc => E0_nc_aux up h1 h2 (E0_symm up h) (E0_symm up h')
      (cross_symm (cross_swap (cross_symm (cross_swap hc))))

end labels
