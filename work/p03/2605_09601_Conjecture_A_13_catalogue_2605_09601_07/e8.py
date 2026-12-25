s=open('p3.lean').read()
s=s.replace("set_option maxHeartbeats 4000000 in\n","")
i=s.index("lemma E0_nc_aux"); j=s.index("lemma E0_nc (up")
s=s[:i]+"""/-- arithmetic form of `OnPath` -/
def OnP (M i j J : ℕ) : Prop := j = 0 ∨ j = M ∨ (J = j ∧ j ≤ i) ∨ (J ≠ j ∧ i < j)

lemma clock_or (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) :
    (clock up j = j.val ∧ j.val ≤ M) ∨ (0 < j.val ∧ j.val < M ∧ clock up j = 2 * M - j.val) := by
  rcases clock_cases up j with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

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

lemma nc_arith {M i j p q r s P Q R S : ℕ} (hpq : p < q) (hrs : r < s)
    (cp : (P = p ∧ p ≤ M) ∨ (0 < p ∧ p < M ∧ P = 2 * M - p))
    (cq : (Q = q ∧ q ≤ M) ∨ (0 < q ∧ q < M ∧ Q = 2 * M - q))
    (cr : (R = r ∧ r ≤ M) ∨ (0 < r ∧ r < M ∧ R = 2 * M - r))
    (cs : (S = s ∧ s ≤ M) ∨ (0 < s ∧ s < M ∧ S = 2 * M - s))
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
  clear h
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
    h3 h4 h3' h4' (fun h => (h5 r h).1) (fun h => (h5 s h).1) (fun h => (h5' p h).1)
    (fun h => (h5' q h).1) (cross_lin hc)

"""+s[j:]
open('p3.lean','w').write(s)
