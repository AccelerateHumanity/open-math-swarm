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

/-- last upper vertex (or `0`) before `n` -/
lemma last_up (up : Fin (M + 1) → Bool) (n : ℕ) (hn : 0 < n) : ∃ U : Fin (M + 1),
    clock up U = U.val ∧ U.val < n ∧
    ∀ z : Fin (M + 1), clock up z = z.val → z.val < n → z.val ≤ U.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun z : Fin (M + 1) => clock up z = z.val ∧ z.val < n)
    (fun z => z.val) ⟨0, by simp [hn, clock]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

/-- first lower vertex (or `M`) after `n` -/
lemma first_low (up : Fin (M + 1) → Bool) (n : ℕ) (hn : n < M) : ∃ L : Fin (M + 1),
    (L.val = M ∨ clock up L ≠ L.val) ∧ n < L.val ∧
    ∀ z : Fin (M + 1), (z.val = M ∨ clock up z ≠ z.val) → n < z.val → L.val ≤ z.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_min_image
    (Finset.univ.filter fun z : Fin (M + 1) => (z.val = M ∨ clock up z ≠ z.val) ∧ n < z.val)
    (fun z => z.val) ⟨Fin.last M, by simp [hn]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

lemma E0_mk (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (i : ℕ) (hpq : p.val < q.val) (hi : i < M)
    (hp : OnP M i p.val (clock up p)) (hq : OnP M i q.val (clock up q))
    (hz : ∀ z : Fin (M + 1), OnP M i z.val (clock up z) → ¬ (p.val < z.val ∧ z.val < q.val)) :
    E0 up p q :=
  ⟨fun e => by rw [e] at hpq; omega, i, hi, (onP_iff up i p).2 hp, (onP_iff up i q).2 hq,
    fun z h => ⟨hz z ((onP_iff up i z).1 h), by omega⟩⟩

lemma fin_clock (up : Fin (M + 1) → Bool) {a b : Fin (M + 1)} (h : a.val = b.val) :
    clock up a = clock up b := by rw [Fin.ext h]

/-- crossing chords, by labels -/
lemma cross_same (up : Fin (M + 1) → Bool) {a b c d : Fin (M + 1)} (h1 : a.val < b.val)
    (h2 : b.val < c.val) (h3 : c.val < d.val)
    (h : (clock up b = b.val ∧ clock up c = c.val) ∨ (clock up b ≠ b.val ∧ clock up c ≠ c.val)) :
    Cross (clock up) a c b d := by
  have ca := clock_or up a; have cb := clock_or up b
  have cc := clock_or up c; have cd := clock_or up d
  apply cross_of
  rcases h with h | h <;> rcases ca with ca | ca
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

lemma cross_opp (up : Fin (M + 1) → Bool) {a b c d : Fin (M + 1)} (h1 : a.val < b.val)
    (h2 : b.val < c.val) (h3 : c.val < d.val)
    (h : (clock up b = b.val ∧ clock up c ≠ c.val) ∨ (clock up b ≠ b.val ∧ clock up c = c.val)) :
    Cross (clock up) a d b c := by
  have ca := clock_or up a; have cb := clock_or up b
  have cc := clock_or up c; have cd := clock_or up d
  apply cross_of
  rcases h with h | h <;> rcases ca with ca | ca
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

lemma E0_max_aux (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (hpq : p.val < q.val)
    (H : ∀ r s, E0 up r s → ¬ Cross (clock up) p q r s) : E0 up p q := by
  have hpM := p.isLt; have hqM := q.isLt
  have cp := clock_or up p; have cq := clock_or up q
  by_cases hq : clock up q = q.val ∧ q.val < M
  · obtain ⟨U, u1, u2, u3⟩ := last_up up q.val (by omega)
    obtain ⟨L, l1, l2, l3⟩ := first_low up q.val hq.2
    have hUL : E0 up U L := by
      refine E0_mk up (q.val - 1) (by omega) (by omega) (by unfold OnP; omega)
        (by unfold OnP; omega) fun z hz => ?_
      have a1 := u3 z; have a2 := l3 z
      have a3 : z.val = q.val → clock up z = clock up q := fin_clock up
      unfold OnP at hz; omega
    have hUp : U = p := by
      by_contra hc
      have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
      have a1 := u3 p
      rcases lt_or_gt_of_ne hc with hc | hc
      · exact H U L hUL (cross_symm (cross_opp up hc hpq l2 (by omega)))
      · exact H U L hUL (cross_same up hc u2 l2 (by omega))
    subst hUp
    refine E0_mk up q.val hpq hq.2 (by unfold OnP; omega) (by unfold OnP; omega) fun z hz => ?_
    have a1 := u3 z
    unfold OnP at hz; omega
  · by_cases hz : ∃ z : Fin (M + 1), clock up z ≠ z.val ∧ p.val < z.val ∧ z.val < q.val
    · classical
      obtain ⟨z, h1, h2⟩ := Finset.exists_max_image
        (Finset.univ.filter fun z : Fin (M + 1) => clock up z ≠ z.val ∧ p.val < z.val ∧ z.val < q.val)
        (fun z => z.val) (by obtain ⟨z, hz⟩ := hz; exact ⟨z, by simpa using hz⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨U, u1, u2, u3⟩ := last_up up z.val (by omega)
      have hUz : E0 up U z := by
        refine E0_mk up (z.val - 1) u2 (by omega) (by unfold OnP; omega)
          (by unfold OnP; omega) fun w hw => ?_
        have a1 := u3 w
        unfold OnP at hw; omega
      have hUp : U = p := by
        by_contra hc
        have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
        have a1 := u3 p
        rcases lt_or_gt_of_ne hc with hc | hc
        · exact H U z hUz (cross_symm (cross_same up hc h1.2.1 h1.2.2 (by omega)))
        · exact H U z hUz (cross_opp up hc u2 h1.2.2 (by omega))
      subst hUp
      refine E0_mk up z.val hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
      have a1 := u3 w
      have a2 := h2 w
      have a3 : w.val = z.val → clock up w = clock up z := fin_clock up
      rintro ⟨g1, g2⟩
      by_cases hw2 : clock up w = w.val
      · unfold OnP at hw; omega
      · have := a2 ⟨hw2, g1, g2⟩
        unfold OnP at hw; omega
    · push Not at hz
      by_cases hp : clock up p = p.val
      · refine E0_mk up p.val hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
        have a1 := hz w
        rintro ⟨g1, g2⟩
        by_cases hw2 : clock up w = w.val
        · unfold OnP at hw; omega
        · have := a1 hw2 g1; omega
      · refine E0_mk up (p.val - 1) hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
        have a1 := hz w
        rintro ⟨g1, g2⟩
        by_cases hw2 : clock up w = w.val
        · unfold OnP at hw; omega
        · have := a1 hw2 g1; omega

lemma E0_tri (up : Fin (M + 1) → Bool) : IsTri (clock up) (E0 up) := by
  refine ⟨fun p q h => E0_symm up h, fun p h => h.1 rfl, fun p q r s h h' => E0_nc up h h', ?_⟩
  intro p q hne H
  have hpq : p.val ≠ q.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hpq with h | h
  · exact E0_max_aux up h H
  · exact E0_symm up (E0_max_aux up h fun r s h1 h2 =>
      H r s h1 (cross_symm (cross_swap (cross_symm h2))))

lemma E0_rev (up : Fin (M + 1) → Bool)
    (hup : ∀ j : Fin (M + 1), j.val ≠ 0 → j.val ≠ M → up j.rev = !up j) : Inv Fin.rev (E0 up) := by
  have h1 : ∀ i, i < M → ∀ j, OnPath up i j → OnPath up (M - 1 - i) j.rev := by
    intro i hi j hj
    have := j.isLt
    have e : j.rev.val = M - j.val := by rw [Fin.val_rev]; omega
    unfold OnPath at *
    by_cases c1 : j.val = 0
    · omega
    by_cases c2 : j.val = M
    · omega
    rw [hup j c1 c2]
    rcases hj with hj | hj | ⟨hj, hj'⟩ | ⟨hj, hj'⟩
    · omega
    · omega
    · rw [hj]; right; right; right; exact ⟨rfl, by omega⟩
    · rw [hj]; right; right; left; exact ⟨rfl, by omega⟩
  have h2 : ∀ p q, E0 up p q → E0 up p.rev q.rev := by
    rintro p q ⟨h, i, hi, hp, hq, hz⟩
    refine ⟨fun e => h (Fin.rev_injective e), M - 1 - i, by omega, h1 i hi p hp, h1 i hi q hq,
      fun z hz' => ?_⟩
    have := h1 _ (by omega) z hz'
    rw [show M - 1 - (M - 1 - i) = i by omega] at this
    have := hz _ this
    have := p.isLt; have := q.isLt; have := z.isLt
    simp only [Fin.val_rev] at *
    omega
  intro p q
  refine ⟨fun h => ?_, h2 p q⟩
  have := h2 _ _ h
  rwa [Fin.rev_rev, Fin.rev_rev] at this

/-- clock values: the position `J` of the vertex with label `j` -/
def Clk (M j J : ℕ) : Prop := (J = j ∧ j ≤ M) ∨ (0 < j ∧ j < M ∧ J + j = 2 * M)

/-- the same as `Cyc`, for numbers -/
def CycN (a b c : ℕ) : Prop := (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

lemma quad4 {P Q R S : ℕ} (h1 : CycN P Q R) (h2 : CycN R S P) :
    (P < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < P) ∨ (R < S ∧ S < P ∧ P < Q) ∨
    (S < P ∧ P < Q ∧ Q < R) := by
  unfold CycN at *; omega

set_option maxHeartbeats 1000000 in
lemma wit_up {M p q r s L Q R S LL : ℕ} (hp : 0 < p ∧ p < M) (cr : Clk M r R) (cq : Clk M q Q)
    (cs : Clk M s S) (cL : Clk M L LL)
    (one : (q < p ∧ p < r ∧ p < s) ∨ (r < p ∧ p < q ∧ p < s) ∨ (s < p ∧ p < q ∧ p < r))
    (hL : p < L) (lL : L = M ∨ LL ≠ L)
    (lr : (r = M ∨ R ≠ r) → p < r → L ≤ r) (ls : (s = M ∨ S ≠ s) → p < s → L ≤ s)
    (er : L = r → LL = R) (es : L = s → LL = S)
    (hQ : (p < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < p) ∨ (R < S ∧ S < p ∧ p < Q) ∨
      (S < p ∧ p < Q ∧ Q < R)) : LL = R ∨ CycN R LL S := by
  unfold CycN
  have hLL : M ≤ LL ∧ LL ≤ 2 * M := by unfold Clk at cL; omega
  rcases hQ with hQ | hQ | hQ | hQ <;> rcases cr with cr | cr <;> rcases cs with cs | cs <;>
    rcases cL with cL | cL <;> unfold Clk at cq <;> omega

set_option maxHeartbeats 2000000 in
lemma wit_low {M p q r s b U L P Q R S UU LL : ℕ} (hb : p < b ∧ b < M)
    (cp : Clk M p P) (cq : Clk M q Q) (cr : Clk M r R) (cs : Clk M s S)
    (cU : UU = U) (cL : Clk M L LL)
    (one : (q = b ∧ b < r ∧ b < s ∧ Q ≠ q) ∨ (r = b ∧ b < q ∧ b < s ∧ R ≠ r) ∨
      (s = b ∧ b < q ∧ b < r ∧ S ≠ s))
    (hU : U < b) (hL : b < L) (lL : L = M ∨ LL ≠ L)
    (up' : P = p → p ≤ U) (uq : Q = q → q ≤ b → q ≤ U)
    (lr : (r = M ∨ R ≠ r) → b < r → L ≤ r) (ls : (s = M ∨ S ≠ s) → b < s → L ≤ s)
    (lq : (q = M ∨ Q ≠ q) → b < q → L ≤ q)
    (ep : U = p → UU = P) (er : L = r → LL = R) (es : L = s → LL = S) (eq : L = q → LL = Q)
    (hQ : (P < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < P) ∨ (R < S ∧ S < P ∧ P < Q) ∨
      (S < P ∧ P < Q ∧ Q < R)) : (UU = P ∨ CycN P UU Q) ∧ (LL = R ∨ CycN R LL S) := by
  unfold CycN
  have hLL : M ≤ LL ∧ LL ≤ 2 * M := by unfold Clk at cL; omega
  constructor
  · clear lr ls lq er es eq lL cL hL hLL
    rcases one with one | one | one <;> rcases hQ with hQ | hQ | hQ | hQ <;>
      rcases cp with cp | cp <;> rcases cq with cq | cq <;>
      unfold Clk at cr cs <;> omega
  · clear up' uq ep cU hU
    rcases one with one | one | one <;> rcases hQ with hQ | hQ | hQ | hQ <;>
      rcases cr with cr | cr <;> rcases cs with cs | cs <;> rcases cL with cL | cL <;>
      unfold Clk at cp cq <;> omega

lemma smaller_wit (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)}
    (hQ : Quad (clock up) p q r s) (h : IsSmaller up p q r s) : Wit (clock up) (E0 up) p q r s := by
  obtain ⟨a, b, ha, hb, hab, hmin, hif⟩ := h
  have hne := quad_ne hQ
  have hab : a.val < b.val := hab
  have mp := hmin p (Or.inl rfl); have mq := hmin q (Or.inr (Or.inl rfl))
  have mr := hmin r (Or.inr (Or.inr (Or.inl rfl))); have ms := hmin s (Or.inr (Or.inr (Or.inr rfl)))
  have ip := p.isLt; have iq := q.isLt; have ir := r.isLt; have is := s.isLt
  simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at mp mq mr ms ha hb hne hif
  clear hmin
  have hbM : b.val < M := by omega
  obtain ⟨U, u1, u2, u3⟩ := last_up up (b.val + 1) (by omega)
  obtain ⟨L, l1, l2, l3⟩ := first_low up b.val hbM
  have hUL : E0 up U L := by
    refine E0_mk up b.val (by omega) hbM (by unfold OnP; omega) (by unfold OnP; omega) fun z hz => ?_
    have a1 := u3 z; have a2 := l3 z
    unfold OnP at hz; omega
  suffices hs : (Ico' (clock up) p q U ∧ Ico' (clock up) r s L) ∨
      (Ico' (clock up) p q L ∧ Ico' (clock up) r s U) by
    rcases hs with hs | hs
    · exact ⟨U, L, hUL, hs⟩
    · exact ⟨L, U, E0_symm up hUL, hs⟩
  have upb := up_iff up b (by omega) hbM
  have cL : Clk M L.val (clock up L) := clock_or up L
  have cp : Clk M p.val (clock up p) := clock_or up p
  have cq : Clk M q.val (clock up q) := clock_or up q
  have cr : Clk M r.val (clock up r) := clock_or up r
  have cs : Clk M s.val (clock up s) := clock_or up s
  have ub : clock up b = b.val → U.val = b.val := fun h => by
    have := u3 b h (by omega); omega
  have ub' : clock up b ≠ b.val → U.val < b.val := fun h => by
    have : U.val = b.val → clock up U = clock up b := fin_clock up
    omega
  have o1 := quad4 hQ.1 hQ.2
  have o2 := quad4 hQ.2 hQ.1
  have fb : ∀ z : Fin (M + 1), b.val = z.val → clock up b = clock up z := fun z => fin_clock up
  have fL : ∀ z : Fin (M + 1), L.val = z.val → clock up L = clock up z := fun z => fin_clock up
  have fU : ∀ z : Fin (M + 1), U.val = z.val → clock up U = clock up z := fun z => fin_clock up
  by_cases hub : up b = true
  · have hb1 := upb.1 hub
    have hU := ub hb1
    rw [ite_eq_left hub] at hif
    rcases hif with hif | hif
    · left
      have hbp : b = p := Fin.ext hif
      subst hbp
      have hUb : U = b := Fin.ext hU
      refine ⟨Or.inl (by rw [hUb]), ?_⟩
      rw [hb1] at o1
      exact wit_up ⟨by omega, hbM⟩ cr cq cs cL (by omega) l2 l1 (l3 r) (l3 s) (fL r) (fL s) o1
    · right
      have hbp : b = r := Fin.ext hif
      subst hbp
      have hUb : U = b := Fin.ext hU
      refine ⟨?_, Or.inl (by rw [hUb])⟩
      rw [hb1] at o2
      exact wit_up ⟨by omega, hbM⟩ cp cs cq cL (by omega) l2 l1 (l3 p) (l3 q) (fL p) (fL q) o2
  · have hb1 := mt upb.2 hub
    have hU := ub' hb1
    rw [ite_eq_right hub] at hif
    have gq := fb q; have gr := fb r; have gs := fb s; have gp := fb p
    rcases hif with hif | hif
    · left
      have hbp : a = p := Fin.ext hif
      subst hbp
      exact wit_low (b := b.val) ⟨hab, hbM⟩ cp cq cr cs u1 cL (by omega) hU l2 l1
        (fun h => u3 a h (by omega)) (fun h h' => u3 q h (by omega)) (l3 r) (l3 s) (l3 q)
        (fU a) (fL r) (fL s) (fL q) o1
    · right
      have hbp : a = r := Fin.ext hif
      subst hbp
      exact (wit_low (b := b.val) ⟨hab, hbM⟩ cr cs cp cq u1 cL (by omega) hU l2 l1
        (fun h => u3 a h (by omega)) (fun h h' => u3 s h (by omega)) (l3 p) (l3 q) (l3 s)
        (fU a) (fL p) (fL q) (fL s) o2).symm

end labels
