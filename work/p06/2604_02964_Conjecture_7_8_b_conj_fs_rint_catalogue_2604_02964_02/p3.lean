lemma next_L {l k c I} (hs : St l k c I) : ∀ t ∈ next l, t.2.2.1 = .L → c k ≠ k := by
  unfold St at hs
  cases l <;> simp only [next, List.forall_mem_cons, Corr] at hs ⊢ <;> and_intros <;>
  first
  | (intro x hx; simp at hx; done)
  | (simp; done)
  | (simp; omega)

lemma complete {k} : ∀ c I, GI k c I → ∃ x ∈ confs k, x.c = c ∧ x.I = I := by
  induction k with
  | zero =>
    intro c I h
    refine ⟨_, List.mem_singleton.2 rfl, ?_, ?_⟩
    · obtain ⟨l, -, h2, rfl⟩ := h.bool
      cases l with
      | nil => rfl
      | cons a l => have := h2 a (by simp); omega
    · ext i; simp only [Finset.notMem_empty, false_iff]
      intro hi; have := h.sub i hi; omega
  | succ k ih =>
    intro c' I h
    obtain ⟨c, g, hb, hg, hL⟩ : ∃ c g, IsBoolean (k + 1) c ∧ c' = app g k c ∧
        (g = .L → c k ≠ k) := by
      obtain ⟨c, g, hb, hg⟩ := bool_cases h.bool
      by_cases hh : g = .L ∧ c k = k
      · refine ⟨c, .R, hb, ?_, by simp⟩
        rw [hg, hh.1]
        have hc := bool_mem hb
        ext i
        simp only [app, Perm.mul_apply, simple_apply]
        have h1 := hc (k + 1) le_rfl
        have h2 := hh.2
        have i1 : c i = k ↔ i = k := ⟨fun h => c.injective (h.trans h2.symm), fun h => h ▸ h2⟩
        have i2 : c i = k + 1 ↔ i = k + 1 :=
          ⟨fun h => c.injective (h.trans h1.symm), fun h => h ▸ h1⟩
        simp only [i1, i2]
        split_ifs <;> first | rfl | omega | (subst_vars; omega)
      · exact ⟨c, g, hb, hg, fun h1 h2 => hh ⟨h1, h2⟩⟩
    subst hg
    have hc := bool_mem hb
    obtain ⟨j, I0, hsub, rfl⟩ : ∃ j I0, (∀ i ∈ I0, i < k) ∧ I = jn j k I0 := by
      refine ⟨decide (k ∈ I), I.erase k, fun i hi => ?_, ?_⟩
      · have h1 := Finset.mem_erase.1 hi
        have := h.sub i h1.2; omega
      · unfold jn
        by_cases hk : k ∈ I <;> simp [hk]
    have hlow : ∀ i < k, i ∈ jn j k I0 ↔ i ∈ I0 := fun i hi => jn_iff hi
    have hGI : GI k c I0 := by
      refine ⟨hb, hsub, ?_, ?_⟩
      · intro i hi hik
        have h1 := h.edge i ((hlow i (by omega)).2 hi) (by omega)
        have b1 := Sn_lt hc (show i < k + 1 by omega)
        have b2 := Sn_lt hc (show i + 1 < k + 1 by omega)
        rw [app_val hc g (by omega), app_val hc g (by omega)] at h1
        have : c i ≠ c (i + 1) := fun h => by have := c.injective h; omega
        cases g <;> simp only at h1 <;> split_ifs at h1 <;> omega
      · intro e he heI
        have h1 := h.con e (by omega) (fun h => heI ((hlow e he).1 h))
        rw [prv_jn he.le] at h1
        have p1 := prv_le I0 e
        have p2 := fst_le I0 e
        have b1 := Sn_lt hc (show e < k + 1 by omega)
        have b2 := Sn_lt hc (show prv I0 e < k + 1 by omega)
        rw [app_val hc g (by omega), app_val hc g (by omega)] at h1
        cases g <;> simp only at h1 <;> split_ifs at h1 <;> omega
    obtain ⟨x, hx, rfl, rfl⟩ := ih _ _ hGI
    have hs := (sound x hx).2.1
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := facts (I := x.I) hc
    have k1 : g ≠ .R → fst x.I k < k → x.c (k - 1) < x.c k := by
      intro hR hf
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have hi : i ∈ x.I := by
        by_contra hi; rw [fst_succ hi] at hf; omega
      have h1 := h.edge i ((hlow i (by omega)).2 hi) (by omega)
      rw [app_val hc g (by omega), app_val hc g (by omega)] at h1
      simp only [Nat.add_sub_cancel] at *
      cases g
      · simp only at h1; split_ifs at h1 <;> omega
      · simp only at h1; split_ifs at h1 <;> omega
      · exact absurd rfl hR
    have k2 : g ≠ .R → j = false → x.c (prv x.I k) ≤ x.c k := by
      intro hR hjf
      have h1 := h.con k (by omega) (by rw [mem_jn hsub, hjf]; simp)
      rw [prv_jn le_rfl, app_val hc g (by omega), app_val hc g (by omega)] at h1
      cases g
      · simp only at h1; split_ifs at h1 <;> omega
      · simp only at h1; split_ifs at h1 <;> omega
      · exact absurd rfl hR
    have : ∃ l' d, (l', j, g, d) ∈ next x.l := by
      unfold St at hs
      cases hl : x.l <;> rw [hl] at hs <;> simp only [Corr] at hs <;> cases g <;> cases j <;>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false,
          false_imp_iff, Bool.true_eq_false] at k1 k2 hL <;>
        first
        | (exfalso; omega)
        | (simp [next]; done)
    obtain ⟨l', d, ht⟩ := this
    refine ⟨⟨l', app g k x.c, jn j k x.I, x.r + d⟩, ?_, rfl, rfl⟩
    simp only [confs, List.mem_flatMap, step, List.mem_map]
    exact ⟨x, hx, _, ht, rfl⟩

lemma step_inj {k : ℕ} {c1 c2 : Perm ℕ} {I1 I2 : Finset ℕ} {j1 j2 : Bool} {g1 g2 : G}
    (h1 : c1 ∈ Sn (k + 1)) (h2 : c2 ∈ Sn (k + 1)) (n1 : g1 = .L → c1 k ≠ k)
    (n2 : g2 = .L → c2 k ≠ k) (s1 : ∀ i ∈ I1, i < k) (s2 : ∀ i ∈ I2, i < k)
    (hc : app g1 k c1 = app g2 k c2) (hI : jn j1 k I1 = jn j2 k I2) :
    g1 = g2 ∧ c1 = c2 ∧ j1 = j2 ∧ I1 = I2 := by
  have hj : j1 = j2 := by
    have a := mem_jn (j := j1) s1
    have b := mem_jn (j := j2) s2
    rw [hI, b] at a
    exact (Bool.eq_iff_iff.2 a).symm
  have hII : I1 = I2 := by
    ext i
    rcases Nat.lt_or_ge i k with h | h
    · rw [← jn_iff (j := j1) (I := I1) h, hI, jn_iff h]
    · constructor
      · intro hi; have := s1 i hi; omega
      · intro hi; have := s2 i hi; omega
  have e1 := DFunLike.congr_fun hc k
  have e2 := DFunLike.congr_fun hc (k + 1)
  rw [app_val h1 _ (by omega), app_val h2 _ (by omega)] at e1 e2
  have b1 := Sn_lt h1 (show k < k + 1 by omega)
  have b2 := Sn_lt h2 (show k < k + 1 by omega)
  have hg : g1 = g2 := by
    cases g1 <;> cases g2 <;> simp at e1 e2 n1 n2 ⊢ <;>
      first | omega | (split_ifs at e1 <;> omega)
  subst hg
  refine ⟨rfl, ?_, hj, hII⟩
  cases g1
  · exact hc
  · exact mul_left_cancel hc
  · exact mul_right_cancel hc

lemma confs_nodup (k) : (confs k).Pairwise fun x y => ¬ (x.c = y.c ∧ x.I = y.I) := by
  induction k with
  | zero => simp [confs]
  | succ k ih =>
    rw [confs, List.pairwise_flatMap]
    constructor
    · intro x hx
      obtain ⟨h1, h2, -⟩ := sound x hx
      rw [step, List.pairwise_map]
      have hp : (next x.l).Pairwise fun a b => ¬ (a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1) := by
        cases x.l <;> simp [next]
      refine List.Pairwise.imp_of_mem ?_ hp
      rintro a b ha hb hab ⟨h3, h4⟩
      have := step_inj (bool_mem h1.bool) (bool_mem h1.bool) (next_L h2 a ha) (next_L h2 b hb)
        h1.sub h1.sub h3 h4
      exact hab ⟨this.2.2.1, this.1⟩
    · refine List.Pairwise.imp_of_mem ?_ ih
      rintro x y hx hy hxy a ha b hb ⟨h3, h4⟩
      obtain ⟨h1, h2, -⟩ := sound x hx
      obtain ⟨h1', h2', -⟩ := sound y hy
      simp only [step, List.mem_map] at ha hb
      obtain ⟨t, ht, rfl⟩ := ha
      obtain ⟨t', ht', rfl⟩ := hb
      have := step_inj (bool_mem h1.bool) (bool_mem h1'.bool) (next_L h2 t ht) (next_L h2' t' ht')
        h1.sub h1'.sub h3 h4
      exact hxy ⟨this.2.1, this.2.2.2⟩

/-! ### Counting -/

/-- Number of configurations with state `t`. -/
def cn (L : List Conf) (t : Lab) : ℤ := (L.map fun x => if x.l = t then 1 else 0).sum

/-- Total number of records of the configurations with state `t`. -/
def rn (L : List Conf) (t : Lab) : ℤ := (L.map fun x => if x.l = t then x.r else 0).sum

lemma cn_cons (x L t) : cn (x :: L) t = (if x.l = t then 1 else 0) + cn L t := by simp [cn]
lemma rn_cons (x L t) : rn (x :: L) t = (if x.l = t then x.r else 0) + rn L t := by simp [rn]
lemma cn_append (L M t) : cn (L ++ M) t = cn L t + cn M t := by simp [cn]
lemma rn_append (L M t) : rn (L ++ M) t = rn L t + rn M t := by simp [rn]

lemma cn_nonneg (L t) : 0 ≤ cn L t := by
  induction L with
  | nil => simp [cn]
  | cons x L ih => rw [cn_cons]; split_ifs <;> omega

lemma cn_step (k : ℕ) (L : List Conf) : let M := L.flatMap (step k)
    cn M .s0 = cn L .s0 + cn L .s1 + cn L .d0 + cn L .e0 ∧
    cn M .s1 = cn L .s0 + cn L .s1 + cn L .d2 + cn L .d1 + cn L .d0 + cn L .e2 + cn L .e0 ∧
    cn M .vm = cn L .s0 + cn L .vm + cn L .d2 + cn L .d1 + cn L .d0 ∧
    cn M .vp = cn L .s1 + cn L .vp + cn L .e2 + cn L .e0 ∧
    cn M .d2 = cn L .s0 + cn L .d2 + cn L .d1 + cn L .d0 ∧
    cn M .d1 = cn L .vm ∧
    cn M .d0 = cn L .s1 + cn L .vp + cn L .d0 + cn L .e2 + 2 * cn L .e0 ∧
    cn M .e2 = cn L .d2 + cn L .e2 ∧
    cn M .e0 = cn L .d1 + cn L .d0 + cn L .e0 := by
  induction L with
  | nil => simp [cn]
  | cons x L ih =>
    obtain ⟨l, c, I, r⟩ := x
    simp only [List.flatMap_cons, cn_append, cn_cons] at ih ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    cases l <;> simp [step, next, cn] <;> and_intros <;> ring

lemma rn_step (k : ℕ) (L : List Conf) : let M := L.flatMap (step k)
    rn M .s0 = rn L .s0 + rn L .s1 + rn L .d0 + rn L .e0
      + (cn L .s0 + cn L .s1 + cn L .d0 + cn L .e0) ∧
    rn M .s1 = rn L .s0 + rn L .s1 + rn L .d2 + rn L .d1 + rn L .d0 + rn L .e2 + rn L .e0 ∧
    rn M .vm = rn L .s0 + rn L .vm + rn L .d2 + rn L .d1 + rn L .d0
      - (cn L .s0 + cn L .d2 + cn L .d1 + cn L .d0) ∧
    rn M .vp = rn L .s1 + rn L .vp + rn L .e2 + rn L .e0 ∧
    rn M .d2 = rn L .s0 + rn L .d2 + rn L .d1 + rn L .d0 ∧
    rn M .d1 = rn L .vm + cn L .vm ∧
    rn M .d0 = rn L .s1 + rn L .vp + rn L .d0 + rn L .e2 + 2 * rn L .e0
      + (cn L .s1 + cn L .vp + cn L .d0 + cn L .e2 + 2 * cn L .e0) ∧
    rn M .e2 = rn L .d2 + rn L .e2 ∧
    rn M .e0 = rn L .d1 + rn L .d0 + rn L .e0 := by
  induction L with
  | nil => simp [rn, cn]
  | cons x L ih =>
    obtain ⟨l, c, I, r⟩ := x
    simp only [List.flatMap_cons, rn_append, rn_cons, cn_cons] at ih ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    cases l <;> simp [step, next, rn] <;> and_intros <;> ring

/-- The number of configurations in state `t` after `k` steps. -/
def N (k : ℕ) (t : Lab) : ℤ := cn (confs k) t
/-- The total number of records in state `t` after `k` steps. -/
def R (k : ℕ) (t : Lab) : ℤ := rn (confs k) t

/-- The potential inequality in state `t`. -/
def Pot (k : ℕ) (κ : ℤ) (t : Lab) : Prop := 20000 * R k t ≤ (7499 * k + 400000 + κ) * N k t

lemma N1 (k : ℕ) :
    N (k + 1) .s0 = 1 * N k .s0 + 1 * N k .s1 + 1 * N k .d0 + 1 * N k .e0 ∧
    N (k + 1) .s1 = 1 * N k .s0 + 1 * N k .s1 + 1 * N k .d2 + 1 * N k .d1 + 1 * N k .d0 + 1 * N k .e2 + 1 * N k .e0 ∧
    N (k + 1) .vm = 1 * N k .s0 + 1 * N k .vm + 1 * N k .d2 + 1 * N k .d1 + 1 * N k .d0 ∧
    N (k + 1) .vp = 1 * N k .s1 + 1 * N k .vp + 1 * N k .e2 + 1 * N k .e0 ∧
    N (k + 1) .d2 = 1 * N k .s0 + 1 * N k .d2 + 1 * N k .d1 + 1 * N k .d0 ∧
    N (k + 1) .d1 = 1 * N k .vm ∧
    N (k + 1) .d0 = 1 * N k .s1 + 1 * N k .vp + 1 * N k .d0 + 1 * N k .e2 + 2 * N k .e0 ∧
    N (k + 1) .e2 = 1 * N k .d2 + 1 * N k .e2 ∧
    N (k + 1) .e0 = 1 * N k .d1 + 1 * N k .d0 + 1 * N k .e0 := by
  have h := cn_step k (confs k)
  simp only [N, confs]
  simp only at h
  omega

lemma N2 (k : ℕ) :
    N (k + 2) .s0 = 2 * N k .s0 + 3 * N k .s1 + 1 * N k .vp + 1 * N k .d2 + 2 * N k .d1 + 4 * N k .d0 + 2 * N k .e2 + 5 * N k .e0 ∧
    N (k + 2) .s1 = 3 * N k .s0 + 3 * N k .s1 + 1 * N k .vm + 1 * N k .vp + 3 * N k .d2 + 3 * N k .d1 + 5 * N k .d0 + 3 * N k .e2 + 5 * N k .e0 ∧
    N (k + 2) .vm = 3 * N k .s0 + 2 * N k .s1 + 2 * N k .vm + 1 * N k .vp + 2 * N k .d2 + 2 * N k .d1 + 4 * N k .d0 + 1 * N k .e2 + 3 * N k .e0 ∧
    N (k + 2) .vp = 1 * N k .s0 + 2 * N k .s1 + 1 * N k .vp + 2 * N k .d2 + 2 * N k .d1 + 2 * N k .d0 + 3 * N k .e2 + 3 * N k .e0 ∧
    N (k + 2) .d2 = 2 * N k .s0 + 2 * N k .s1 + 1 * N k .vm + 1 * N k .vp + 1 * N k .d2 + 1 * N k .d1 + 3 * N k .d0 + 1 * N k .e2 + 3 * N k .e0 ∧
    N (k + 2) .d1 = 1 * N k .s0 + 1 * N k .vm + 1 * N k .d2 + 1 * N k .d1 + 1 * N k .d0 ∧
    N (k + 2) .d0 = 1 * N k .s0 + 3 * N k .s1 + 2 * N k .vp + 2 * N k .d2 + 3 * N k .d1 + 4 * N k .d0 + 4 * N k .e2 + 6 * N k .e0 ∧
    N (k + 2) .e2 = 1 * N k .s0 + 2 * N k .d2 + 1 * N k .d1 + 1 * N k .d0 + 1 * N k .e2 ∧
    N (k + 2) .e0 = 1 * N k .s1 + 1 * N k .vm + 1 * N k .vp + 1 * N k .d1 + 2 * N k .d0 + 1 * N k .e2 + 3 * N k .e0 := by
  have h := N1 k
  have h' := N1 (k + 1)
  simp only [show k + 1 + 1 = k + 2 by omega] at h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9] at h'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h'
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9]
  and_intros <;> ring

lemma N4 (k : ℕ) :
    N (k + 4) .s0 = 24 * N k .s0 + 36 * N k .s1 + 11 * N k .vm + 20 * N k .vp + 28 * N k .d2 + 37 * N k .d1 + 58 * N k .d0 + 40 * N k .e2 + 70 * N k .e0 ∧
    N (k + 4) .s1 = 36 * N k .s0 + 48 * N k .s1 + 16 * N k .vm + 26 * N k .vp + 38 * N k .d2 + 48 * N k .d1 + 78 * N k .d0 + 50 * N k .e2 + 90 * N k .e0 ∧
    N (k + 4) .vm = 30 * N k .s0 + 40 * N k .s1 + 13 * N k .vm + 21 * N k .vp + 29 * N k .d2 + 38 * N k .d1 + 63 * N k .d0 + 39 * N k .e2 + 73 * N k .e0 ∧
    N (k + 4) .vp = 20 * N k .s0 + 24 * N k .s1 + 9 * N k .vm + 13 * N k .vp + 23 * N k .d2 + 26 * N k .d1 + 41 * N k .d0 + 27 * N k .e2 + 45 * N k .e0 ∧
    N (k + 4) .d2 = 21 * N k .s0 + 30 * N k .s1 + 9 * N k .vm + 16 * N k .vp + 22 * N k .d2 + 29 * N k .d1 + 47 * N k .d0 + 31 * N k .e2 + 56 * N k .e0 ∧
    N (k + 4) .d1 = 9 * N k .s0 + 10 * N k .s1 + 4 * N k .vm + 5 * N k .vp + 7 * N k .d2 + 9 * N k .d1 + 16 * N k .d0 + 8 * N k .e2 + 17 * N k .e0 ∧
    N (k + 4) .d0 = 28 * N k .s0 + 38 * N k .s1 + 14 * N k .vm + 22 * N k .vp + 35 * N k .d2 + 42 * N k .d1 + 64 * N k .d0 + 45 * N k .e2 + 74 * N k .e0 ∧
    N (k + 4) .e2 = 9 * N k .s0 + 10 * N k .s1 + 3 * N k .vm + 5 * N k .vp + 8 * N k .d2 + 9 * N k .d1 + 16 * N k .d0 + 9 * N k .e2 + 17 * N k .e0 ∧
    N (k + 4) .e0 = 11 * N k .s0 + 16 * N k .s1 + 7 * N k .vm + 10 * N k .vp + 14 * N k .d2 + 18 * N k .d1 + 27 * N k .d0 + 19 * N k .e2 + 32 * N k .e0 := by
  have h := N2 k
  have h' := N2 (k + 2)
  simp only [show k + 2 + 2 = k + 4 by omega] at h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9] at h'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h'
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9]
  and_intros <;> ring

lemma N8 (k : ℕ) :
    N (k + 8) .s0 = 6277 * N k .s0 + 8446 * N k .s1 + 2985 * N k .vm + 4716 * N k .vp + 7024 * N k .d2 + 8755 * N k .d1 + 13863 * N k .d0 + 9193 * N k .e2 + 16032 * N k .e0 ∧
    N (k + 8) .s1 = 8446 * N k .s0 + 11388 * N k .s1 + 4012 * N k .vm + 6356 * N k .vp + 9456 * N k .d2 + 11800 * N k .d1 + 18682 * N k .d0 + 12398 * N k .e2 + 21624 * N k .e0 ∧
    N (k + 8) .vm = 6839 * N k .s0 + 9226 * N k .s1 + 3251 * N k .vm + 5151 * N k .vp + 7663 * N k .d2 + 9564 * N k .d1 + 15138 * N k .d0 + 10050 * N k .e2 + 17525 * N k .e0 ∧
    N (k + 8) .vp = 4477 * N k .s0 + 6042 * N k .s1 + 2119 * N k .vm + 3367 * N k .vp + 5001 * N k .d2 + 6248 * N k .d1 + 9900 * N k .d0 + 6566 * N k .e2 + 11465 * N k .e0 ∧
    N (k + 8) .d2 = 5108 * N k .s0 + 6882 * N k .s1 + 2429 * N k .vm + 3843 * N k .vp + 5721 * N k .d2 + 7135 * N k .d1 + 11295 * N k .d0 + 7495 * N k .e2 + 13069 * N k .e0 ∧
    N (k + 8) .d1 = 1731 * N k .s0 + 2344 * N k .s1 + 822 * N k .vm + 1308 * N k .vp + 1942 * N k .d2 + 2429 * N k .d1 + 3843 * N k .d0 + 2555 * N k .e2 + 4456 * N k .e0 ∧
    N (k + 8) .d0 = 7024 * N k .s0 + 9456 * N k .s1 + 3328 * N k .vm + 5271 * N k .vp + 7840 * N k .d2 + 9782 * N k .d1 + 15503 * N k .d0 + 10272 * N k .e2 + 17935 * N k .e0 ∧
    N (k + 8) .e2 = 1731 * N k .s0 + 2344 * N k .s1 + 821 * N k .vm + 1308 * N k .vp + 1943 * N k .d2 + 2429 * N k .d1 + 3843 * N k .d0 + 2556 * N k .e2 + 4456 * N k .e0 ∧
    N (k + 8) .e0 = 2985 * N k .s0 + 4012 * N k .s1 + 1415 * N k .vm + 2236 * N k .vp + 3328 * N k .d2 + 4150 * N k .d1 + 6579 * N k .d0 + 4355 * N k .e2 + 7606 * N k .e0 := by
  have h := N4 k
  have h' := N4 (k + 4)
  simp only [show k + 4 + 4 = k + 8 by omega] at h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9] at h'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h'
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9]
  and_intros <;> ring

lemma N10 (k : ℕ) :
    N (k + 10) .s0 = 97422 * N k .s0 + 131240 * N k .s1 + 46227 * N k .vm + 73206 * N k .vp + 108908 * N k .d2 + 135887 * N k .d1 + 215246 * N k .d0 + 142726 * N k .e2 + 249064 * N k .e0 ∧
    N (k + 10) .s1 = 131240 * N k .s0 + 176820 * N k .s1 + 62292 * N k .vm + 98646 * N k .vp + 146762 * N k .d2 + 183116 * N k .d1 + 290026 * N k .d0 + 192342 * N k .e2 + 335606 * N k .e0 ∧
    N (k + 10) .vm = 106338 * N k .s0 + 143264 * N k .s1 + 50480 * N k .vm + 79931 * N k .vp + 118924 * N k .d2 + 148376 * N k .d1 + 234997 * N k .d0 + 155850 * N k .e2 + 271923 * N k .e0 ∧
    N (k + 10) .vp = 69520 * N k .s0 + 93696 * N k .s1 + 32994 * N k .vm + 52271 * N k .vp + 77756 * N k .d2 + 97032 * N k .d1 + 153675 * N k .d0 + 101932 * N k .e2 + 177851 * N k .e0 ∧
    N (k + 10) .d2 = 79359 * N k .s0 + 106910 * N k .s1 + 37665 * N k .vm + 59642 * N k .vp + 88734 * N k .d2 + 110711 * N k .d1 + 175355 * N k .d0 + 116285 * N k .e2 + 202906 * N k .e0 ∧
    N (k + 10) .d1 = 26979 * N k .s0 + 36354 * N k .s1 + 12815 * N k .vm + 20289 * N k .vp + 30190 * N k .d2 + 37665 * N k .d1 + 59642 * N k .d0 + 39565 * N k .e2 + 69017 * N k .e0 ∧
    N (k + 10) .d0 = 108908 * N k .s0 + 146762 * N k .s1 + 51669 * N k .vm + 81860 * N k .vp + 121762 * N k .d2 + 151952 * N k .d1 + 240686 * N k .d0 + 159616 * N k .e2 + 278540 * N k .e0 ∧
    N (k + 10) .e2 = 26979 * N k .s0 + 36354 * N k .s1 + 12814 * N k .vm + 20289 * N k .vp + 30191 * N k .d2 + 37665 * N k .d1 + 59642 * N k .d0 + 39566 * N k .e2 + 69017 * N k .e0 ∧
    N (k + 10) .e0 = 46227 * N k .s0 + 62292 * N k .s1 + 21926 * N k .vm + 34740 * N k .vp + 51669 * N k .d2 + 64484 * N k .d1 + 102149 * N k .d0 + 67734 * N k .e2 + 118214 * N k .e0 := by
  have h := N8 k
  have h' := N2 (k + 8)
  simp only [show k + 8 + 2 = k + 10 by omega] at h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9] at h'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h'
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9]
  and_intros <;> ring

lemma N11 (k : ℕ) :
    N (k + 11) .s0 = 383797 * N k .s0 + 517114 * N k .s1 + 182114 * N k .vm + 288452 * N k .vp + 429101 * N k .d2 + 535439 * N k .d1 + 848107 * N k .d0 + 562418 * N k .e2 + 981424 * N k .e0 ∧
    N (k + 11) .s1 = 517114 * N k .s0 + 696732 * N k .s1 + 245408 * N k .vm + 388672 * N k .vp + 578216 * N k .d2 + 721480 * N k .d1 + 1142746 * N k .d0 + 757834 * N k .e2 + 1322364 * N k .e0 ∧
    N (k + 11) .vm = 419006 * N k .s0 + 564530 * N k .s1 + 198856 * N k .vm + 314928 * N k .vp + 468518 * N k .d2 + 584591 * N k .d1 + 925926 * N k .d0 + 614042 * N k .e2 + 1071450 * N k .e0 ∧
    N (k + 11) .vp = 273966 * N k .s0 + 369162 * N k .s1 + 130026 * N k .vm + 205946 * N k .vp + 306378 * N k .d2 + 382297 * N k .d1 + 605492 * N k .d0 + 401574 * N k .e2 + 700688 * N k .e0 ∧
    N (k + 11) .d2 = 312668 * N k .s0 + 421266 * N k .s1 + 148376 * N k .vm + 234997 * N k .vp + 349594 * N k .d2 + 436215 * N k .d1 + 690929 * N k .d0 + 458192 * N k .e2 + 799527 * N k .e0 ∧
    N (k + 11) .d1 = 106338 * N k .s0 + 143264 * N k .s1 + 50480 * N k .vm + 79931 * N k .vp + 118924 * N k .d2 + 148376 * N k .d1 + 234997 * N k .d0 + 155850 * N k .e2 + 271923 * N k .e0 ∧
    N (k + 11) .d0 = 429101 * N k .s0 + 578216 * N k .s1 + 203621 * N k .vm + 322546 * N k .vp + 479809 * N k .d2 + 598733 * N k .d1 + 948327 * N k .d0 + 628924 * N k .e2 + 1097442 * N k .e0 ∧
    N (k + 11) .e2 = 106338 * N k .s0 + 143264 * N k .s1 + 50479 * N k .vm + 79931 * N k .vp + 118925 * N k .d2 + 148376 * N k .d1 + 234997 * N k .d0 + 155851 * N k .e2 + 271923 * N k .e0 ∧
    N (k + 11) .e0 = 182114 * N k .s0 + 245408 * N k .s1 + 86410 * N k .vm + 136889 * N k .vp + 203621 * N k .d2 + 254101 * N k .d1 + 402477 * N k .d0 + 266915 * N k .e2 + 465771 * N k .e0 := by
  have h := N10 k
  have h' := N1 (k + 10)
  simp only [show k + 10 + 1 = k + 11 by omega] at h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9] at h'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h'
  rw [b1, b2, b3, b4, b5, b6, b7, b8, b9]
  and_intros <;> ring

/-- After eleven steps the vector of counts is so close to the dominant eigenvector that the
potential grows. -/
lemma flux (k : ℕ) :
    0 ≤ (-12501) * N (k + 11) .s0 + (9688) * N (k + 11) .s1 + (-4458) * N (k + 11) .d0 + (9349) * N (k + 11) .e0 ∧
    0 ≤ (-14690) * N (k + 11) .s0 + (7499) * N (k + 11) .s1 + (2233) * N (k + 11) .d2 + (12281) * N (k + 11) .d1 + (-6647) * N (k + 11) .d0 + (12281) * N (k + 11) .e2 + (7160) * N (k + 11) .e0 ∧
    0 ≤ (-11974) * N (k + 11) .s0 + (7499) * N (k + 11) .vm + (4949) * N (k + 11) .d2 + (14997) * N (k + 11) .d1 + (-3931) * N (k + 11) .d0 ∧
    0 ≤ (-3104) * N (k + 11) .s1 + (7499) * N (k + 11) .vp + (1678) * N (k + 11) .e2 + (-3443) * N (k + 11) .e0 ∧
    0 ≤ (-9424) * N (k + 11) .s0 + (7499) * N (k + 11) .d2 + (17547) * N (k + 11) .d1 + (-1381) * N (k + 11) .d0 ∧
    0 ≤ (1) * N (k + 11) .vm ∧
    0 ≤ (1645) * N (k + 11) .s1 + (12248) * N (k + 11) .vp + (-12501) * N (k + 11) .d0 + (6427) * N (k + 11) .e2 + (2612) * N (k + 11) .e0 ∧
    0 ≤ (-2549) * N (k + 11) .d2 + (7499) * N (k + 11) .e2 ∧
    0 ≤ (12620) * N (k + 11) .d1 + (-6308) * N (k + 11) .d0 + (7499) * N (k + 11) .e0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := N11 k
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9]
  have p := fun t => cn_nonneg (confs k) t
  change ∀ t, 0 ≤ N k t at p
  have p1 := p .s0; have p2 := p .s1; have p3 := p .vm; have p4 := p .vp; have p5 := p .d2
  have p6 := p .d1; have p7 := p .d0; have p8 := p .e2; have p9 := p .e0
  and_intros <;> linarith

lemma R1 (k : ℕ) :
    R (k + 1) .s0 = R k .s0 + R k .s1 + R k .d0 + R k .e0
      + (N k .s0 + N k .s1 + N k .d0 + N k .e0) ∧
    R (k + 1) .s1 = R k .s0 + R k .s1 + R k .d2 + R k .d1 + R k .d0 + R k .e2 + R k .e0 ∧
    R (k + 1) .vm = R k .s0 + R k .vm + R k .d2 + R k .d1 + R k .d0
      - (N k .s0 + N k .d2 + N k .d1 + N k .d0) ∧
    R (k + 1) .vp = R k .s1 + R k .vp + R k .e2 + R k .e0 ∧
    R (k + 1) .d2 = R k .s0 + R k .d2 + R k .d1 + R k .d0 ∧
    R (k + 1) .d1 = R k .vm + N k .vm ∧
    R (k + 1) .d0 = R k .s1 + R k .vp + R k .d0 + R k .e2 + 2 * R k .e0
      + (N k .s1 + N k .vp + N k .d0 + N k .e2 + 2 * N k .e0) ∧
    R (k + 1) .e2 = R k .d2 + R k .e2 ∧
    R (k + 1) .e0 = R k .d1 + R k .d0 + R k .e0 := rn_step k (confs k)

lemma v0 : N 0 .s0 = 1 ∧
    N 0 .s1 = 0 ∧
    N 0 .vm = 0 ∧
    N 0 .vp = 0 ∧
    N 0 .d2 = 0 ∧
    N 0 .d1 = 0 ∧
    N 0 .d0 = 0 ∧
    N 0 .e2 = 0 ∧
    N 0 .e0 = 0 ∧
    R 0 .s0 = 1 ∧
    R 0 .s1 = 0 ∧
    R 0 .vm = 0 ∧
    R 0 .vp = 0 ∧
    R 0 .d2 = 0 ∧
    R 0 .d1 = 0 ∧
    R 0 .d0 = 0 ∧
    R 0 .e2 = 0 ∧
    R 0 .e0 = 0 := by
  simp [N, R, confs, cn, rn]

attribute [irreducible] N R

lemma v1 : N 1 .s0 = 1 ∧
    N 1 .s1 = 1 ∧
    N 1 .vm = 1 ∧
    N 1 .vp = 0 ∧
    N 1 .d2 = 1 ∧
    N 1 .d1 = 0 ∧
    N 1 .d0 = 0 ∧
    N 1 .e2 = 0 ∧
    N 1 .e0 = 0 ∧
    R 1 .s0 = 2 ∧
    R 1 .s1 = 1 ∧
    R 1 .vm = 0 ∧
    R 1 .vp = 0 ∧
    R 1 .d2 = 1 ∧
    R 1 .d1 = 0 ∧
    R 1 .d0 = 0 ∧
    R 1 .e2 = 0 ∧
    R 1 .e0 = 0 := by
  have h1 := N1 0
  have h2 := R1 0
  have h3 := v0
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v2 : N 2 .s0 = 2 ∧
    N 2 .s1 = 3 ∧
    N 2 .vm = 3 ∧
    N 2 .vp = 1 ∧
    N 2 .d2 = 2 ∧
    N 2 .d1 = 1 ∧
    N 2 .d0 = 1 ∧
    N 2 .e2 = 1 ∧
    N 2 .e0 = 0 ∧
    R 2 .s0 = 5 ∧
    R 2 .s1 = 4 ∧
    R 2 .vm = 1 ∧
    R 2 .vp = 1 ∧
    R 2 .d2 = 3 ∧
    R 2 .d1 = 1 ∧
    R 2 .d0 = 2 ∧
    R 2 .e2 = 1 ∧
    R 2 .e0 = 0 := by
  have h1 := N1 1
  have h2 := R1 1
  have h3 := v1
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v3 : N 3 .s0 = 6 ∧
    N 3 .s1 = 10 ∧
    N 3 .vm = 9 ∧
    N 3 .vp = 5 ∧
    N 3 .d2 = 6 ∧
    N 3 .d1 = 3 ∧
    N 3 .d0 = 6 ∧
    N 3 .e2 = 3 ∧
    N 3 .e0 = 2 ∧
    R 3 .s0 = 17 ∧
    R 3 .s1 = 16 ∧
    R 3 .vm = 6 ∧
    R 3 .vp = 6 ∧
    R 3 .d2 = 11 ∧
    R 3 .d1 = 4 ∧
    R 3 .d0 = 14 ∧
    R 3 .e2 = 4 ∧
    R 3 .e0 = 3 := by
  have h1 := N1 2
  have h2 := R1 2
  have h3 := v2
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v4 : N 4 .s0 = 24 ∧
    N 4 .s1 = 36 ∧
    N 4 .vm = 30 ∧
    N 4 .vp = 20 ∧
    N 4 .d2 = 21 ∧
    N 4 .d1 = 9 ∧
    N 4 .d0 = 28 ∧
    N 4 .e2 = 9 ∧
    N 4 .e0 = 11 ∧
    R 4 .s0 = 74 ∧
    R 4 .s1 = 69 ∧
    R 4 .vm = 31 ∧
    R 4 .vp = 29 ∧
    R 4 .d2 = 46 ∧
    R 4 .d1 = 15 ∧
    R 4 .d0 = 74 ∧
    R 4 .e2 = 15 ∧
    R 4 .e0 = 21 := by
  have h1 := N1 3
  have h2 := R1 3
  have h3 := v3
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v5 : N 5 .s0 = 99 ∧
    N 5 .s1 = 138 ∧
    N 5 .vm = 112 ∧
    N 5 .vp = 76 ∧
    N 5 .d2 = 82 ∧
    N 5 .d1 = 30 ∧
    N 5 .d0 = 115 ∧
    N 5 .e2 = 30 ∧
    N 5 .e0 = 48 ∧
    R 5 .s0 = 337 ∧
    R 5 .s1 = 314 ∧
    R 5 .vm = 158 ∧
    R 5 .vp = 134 ∧
    R 5 .d2 = 209 ∧
    R 5 .d1 = 61 ∧
    R 5 .d0 = 344 ∧
    R 5 .e2 = 61 ∧
    R 5 .e0 = 110 := by
  have h1 := N1 4
  have h2 := R1 4
  have h3 := v4
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v6 : N 6 .s0 = 400 ∧
    N 6 .s1 = 542 ∧
    N 6 .vm = 438 ∧
    N 6 .vp = 292 ∧
    N 6 .d2 = 326 ∧
    N 6 .d1 = 112 ∧
    N 6 .d0 = 455 ∧
    N 6 .e2 = 112 ∧
    N 6 .e0 = 193 ∧
    R 6 .s0 = 1505 ∧
    R 6 .s1 = 1436 ∧
    R 6 .vm = 783 ∧
    R 6 .vp = 619 ∧
    R 6 .d2 = 951 ∧
    R 6 .d1 = 270 ∧
    R 6 .d0 = 1528 ∧
    R 6 .e2 = 270 ∧
    R 6 .e0 = 515 := by
  have h1 := N1 5
  have h2 := R1 5
  have h3 := v5
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v7 : N 7 .s0 = 1590 ∧
    N 7 .s1 = 2140 ∧
    N 7 .vm = 1731 ∧
    N 7 .vp = 1139 ∧
    N 7 .d2 = 1293 ∧
    N 7 .d1 = 438 ∧
    N 7 .d0 = 1787 ∧
    N 7 .e2 = 438 ∧
    N 7 .e0 = 760 ∧
    R 7 .s0 = 6574 ∧
    R 7 .s1 = 6475 ∧
    R 7 .vm = 3744 ∧
    R 7 .vp = 2840 ∧
    R 7 .d2 = 4254 ∧
    R 7 .d1 = 1221 ∧
    R 7 .d0 = 6670 ∧
    R 7 .e2 = 1221 ∧
    R 7 .e0 = 2313 := by
  have h1 := N1 6
  have h2 := R1 6
  have h3 := v6
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v8 : N 8 .s0 = 6277 ∧
    N 8 .s1 = 8446 ∧
    N 8 .vm = 6839 ∧
    N 8 .vp = 4477 ∧
    N 8 .d2 = 5108 ∧
    N 8 .d1 = 1731 ∧
    N 8 .d0 = 7024 ∧
    N 8 .e2 = 1731 ∧
    N 8 .e0 = 2985 ∧
    R 8 .s0 = 28309 ∧
    R 8 .s1 = 28728 ∧
    R 8 .vm = 17355 ∧
    R 8 .vp = 12849 ∧
    R 8 .d2 = 18719 ∧
    R 8 .d1 = 5475 ∧
    R 8 .d0 = 28856 ∧
    R 8 .e2 = 5475 ∧
    R 8 .e0 = 10204 := by
  have h1 := N1 7
  have h2 := R1 7
  have h3 := v7
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v9 : N 9 .s0 = 24732 ∧
    N 9 .s1 = 33302 ∧
    N 9 .vm = 26979 ∧
    N 9 .vp = 17639 ∧
    N 9 .d2 = 20140 ∧
    N 9 .d1 = 6839 ∧
    N 9 .d0 = 27648 ∧
    N 9 .e2 = 6839 ∧
    N 9 .e0 = 11740 ∧
    R 9 .s0 = 120829 ∧
    R 9 .s1 = 125766 ∧
    R 9 .vm = 78574 ∧
    R 9 .vp = 57256 ∧
    R 9 .d2 = 81359 ∧
    R 9 .d1 = 24194 ∧
    R 9 .d0 = 123964 ∧
    R 9 .e2 = 24194 ∧
    R 9 .e0 = 44535 := by
  have h1 := N1 8
  have h2 := R1 8
  have h3 := v8
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v10 : N 10 .s0 = 97422 ∧
    N 10 .s1 = 131240 ∧
    N 10 .vm = 106338 ∧
    N 10 .vp = 69520 ∧
    N 10 .d2 = 79359 ∧
    N 10 .d1 = 26979 ∧
    N 10 .d0 = 108908 ∧
    N 10 .e2 = 26979 ∧
    N 10 .e0 = 46227 ∧
    R 10 .s0 = 512516 ∧
    R 10 .s1 = 544841 ∧
    R 10 .vm = 349561 ∧
    R 10 .vp = 251751 ∧
    R 10 .d2 = 350346 ∧
    R 10 .d1 = 105553 ∧
    R 10 .d0 = 529158 ∧
    R 10 .e2 = 105553 ∧
    R 10 .e0 = 192693 := by
  have h1 := N1 9
  have h2 := R1 9
  have h3 := v9
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma v11 : N 11 .s0 = 383797 ∧
    N 11 .s1 = 517114 ∧
    N 11 .vm = 419006 ∧
    N 11 .vp = 273966 ∧
    N 11 .d2 = 312668 ∧
    N 11 .d1 = 106338 ∧
    N 11 .d0 = 429101 ∧
    N 11 .e2 = 106338 ∧
    N 11 .e0 = 182114 ∧
    R 11 .s0 = 2163005 ∧
    R 11 .s1 = 2340660 ∧
    R 11 .vm = 1534466 ∧
    R 11 .vp = 1094838 ∧
    R 11 .d2 = 1497573 ∧
    R 11 .d1 = 455899 ∧
    R 11 .d0 = 2245790 ∧
    R 11 .e2 = 455899 ∧
    R 11 .e0 = 827404 := by
  have h1 := N1 10
  have h2 := R1 10
  have h3 := v10
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := h3
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h1
  obtain ⟨b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := h2
  simp only [Nat.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, b8,
    b9, b10, b11, b12, b13, b14, b15, b16, b17,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]
  norm_num

lemma pot (k : ℕ) : Pot (k + 11) (0) .s0 ∧
    Pot (k + 11) (-22189) .s1 ∧
    Pot (k + 11) (-39473) .vm ∧
    Pot (k + 11) (-32792) .vp ∧
    Pot (k + 11) (-16923) .d2 ∧
    Pot (k + 11) (-26971) .d1 ∧
    Pot (k + 11) (-8043) .d0 ∧
    Pot (k + 11) (-26971) .e2 ∧
    Pot (k + 11) (-21850) .e0 := by
  induction k with
  | zero =>
    have h := v11
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
    simp only [Pot, zero_add, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
    norm_num
  | succ k ih =>
    have h1 := N1 (k + 11)
    have h2 := R1 (k + 11)
    have h3 := flux k
    simp only [Pot] at ih ⊢
    rw [show k + 1 + 11 = k + 11 + 1 by omega]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h3
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := ih
    rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9]
    push_cast at i1 i2 i3 i4 i5 i6 i7 i8 i9 ⊢
    and_intros <;> linarith
