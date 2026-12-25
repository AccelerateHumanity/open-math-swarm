
/-! ### Patterns: the Bellman value on lists and its minimum -/

/-- the value `β` given by the Bellman recursion, for a word of distinct numbers -/
noncomputable def bval : List ℕ → ℝ
  | [] => 0
  | a :: t => G (bval (t.filter (· < a))) (bval (t.filter (a < ·)))
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_unattach, List.length_cons]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))

lemma bval_nil : bval [] = 0 := by rw [bval]
lemma bval_cons (a : ℕ) (t : List ℕ) :
    bval (a :: t) = G (bval (t.filter (· < a))) (bval (t.filter (a < ·))) := by rw [bval]

lemma bval_nonneg : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → 0 ≤ bval l
  | _, [], _ => by rw [bval_nil]
  | 0, a :: t, h => by simp at h
  | n+1, a :: t, h => by
      rw [bval_cons]
      have h' : t.length ≤ n := by simpa using h
      exact (G_ex (bval_nonneg n _ ((List.length_filter_le _ _).trans h'))
        (bval_nonneg n _ ((List.length_filter_le _ _).trans h'))).1.le

lemma bval_nn (l : List ℕ) : 0 ≤ bval l := bval_nonneg _ l le_rfl

lemma filter_len {a : ℕ} : ∀ t : List ℕ, a ∉ t →
    (t.filter (· < a)).length + (t.filter (a < ·)).length = t.length
  | [], _ => rfl
  | b :: t, h => by
      have hb : a ≠ b ∧ a ∉ t := by simpa using h
      have ih := filter_len t hb.2
      rcases lt_or_gt_of_ne hb.1 with h1 | h1
      · simp [h1, h1.not_gt]; omega
      · simp [h1, h1.not_gt]; omega

lemma S_sq_le_bval : ∀ (n : ℕ) (l : List ℕ), l.length = n → l.Nodup → S n ^ 2 ≤ bval l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hd
    match l, hl, hd with
    | [], hl, _ => simp at hl; subst hl; simp [S, bval_nil]
    | a :: t, hl, hd =>
      have hd' := List.nodup_cons.1 hd
      have hlen := filter_len t hd'.1
      simp only [List.length_cons] at hl
      have h1 := ih _ (by omega) (t.filter (· < a)) rfl (hd'.2.filter _)
      have h2 := ih _ (by omega) (t.filter (a < ·)) rfl (hd'.2.filter _)
      rw [bval_cons]
      refine le_trans ?_ (G_mono (sq_nonneg _) (sq_nonneg _) h1 h2)
      rw [← P_sq, ← hl, ← hlen]
      exact pow_le_pow_left₀ (S_nonneg _) (split_ineq _ _) 2

/-! ### Potential of a partial embedding -/

section Potential
variable (k : ℕ) (a : ℕ → ℕ)

/-- remaining word after `j` selections -/
def rem (j : ℕ) : List ℕ := (List.range' j (k - j)).map a
/-- selected values, together with `0` -/
def sel (j : ℕ) : Finset ℕ := insert 0 ((Finset.range j).image a)
/-- selected values, together with `0` and `k+1` -/
def bd (j : ℕ) : Finset ℕ := insert (k+1) (sel a j)
/-- next element of `bd` -/
noncomputable def nx (j v : ℕ) : ℕ := sInf {w | v < w ∧ w ∈ bd k a j}
/-- the remaining word inside the gap above `v` -/
noncomputable def gapw (j v : ℕ) : List ℕ := (rem k a j).filter (fun x => v < x ∧ x < nx k a j v)
/-- potential: expected remaining time under optimal play -/
noncomputable def V (j : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ v ∈ sel a j, bval (gapw k a j v) / (ξ (nx k a j v) - ξ v)
/-- `ξ` is a valid partial embedding of the first `j` letters -/
def Valid (j : ℕ) (ξ : ℕ → ℝ) : Prop :=
  ξ 0 = 0 ∧ ξ (k+1) = 1 ∧ ∀ v ∈ bd k a j, ∀ w ∈ bd k a j, v < w → ξ v < ξ w

variable {k a}

lemma nx_spec {j v : ℕ} (hv : v < k+1) : v < nx k a j v ∧ nx k a j v ∈ bd k a j :=
  Nat.sInf_mem (s := {w | v < w ∧ w ∈ bd k a j}) ⟨k+1, hv, Finset.mem_insert_self _ _⟩

lemma nx_le {j v w : ℕ} (h : v < w) (hw : w ∈ bd k a j) : nx k a j v ≤ w := Nat.sInf_le ⟨h, hw⟩

lemma nx_eq {j v w : ℕ} (h : v < w) (hw : w ∈ bd k a j) (hm : ∀ x ∈ bd k a j, v < x → w ≤ x) :
    nx k a j v = w :=
  le_antisymm (nx_le h hw) (hm _ (Nat.sInf_mem (s := {w | v < w ∧ w ∈ bd k a j}) ⟨w, h, hw⟩).2
    (Nat.sInf_mem (s := {w | v < w ∧ w ∈ bd k a j}) ⟨w, h, hw⟩).1)

/-- the word `a 0, …, a (k-1)` is an injective word in `1, …, k` -/
structure Word (k : ℕ) (a : ℕ → ℕ) : Prop where
  pos : ∀ i < k, 0 < a i
  le : ∀ i < k, a i ≤ k
  inj : ∀ i < k, ∀ j < k, a i = a j → i = j

lemma sel_lt (h : Word k a) {j v : ℕ} (hj : j ≤ k) (hv : v ∈ sel a j) : v < k+1 := by
  simp only [sel, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hv
  rcases hv with rfl | ⟨i, hi, rfl⟩
  · omega
  · have := h.le i (by omega); omega

lemma rem_succ {j : ℕ} (hj : j < k) : rem k a j = a j :: rem k a (j+1) := by
  unfold rem
  rw [show k - j = (k - (j+1)) + 1 by omega, List.range'_succ]; simp

lemma mem_rem {j x : ℕ} : x ∈ rem k a j ↔ ∃ i, j ≤ i ∧ i < k ∧ a i = x := by
  simp only [rem, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi.1, by omega, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i, by omega, rfl⟩

lemma sel_succ (j : ℕ) : sel a (j+1) = insert (a j) (sel a j) := by
  unfold sel; rw [Finset.range_add_one, Finset.image_insert, Finset.insert_comm]

lemma bd_succ (j : ℕ) : bd k a (j+1) = insert (a j) (bd k a j) := by
  unfold bd; rw [sel_succ, Finset.insert_comm]

lemma notMem_bd (h : Word k a) {j : ℕ} (hj : j < k) : a j ∉ bd k a j := by
  simp only [bd, sel, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
  have := h.pos j hj
  have := h.le j hj
  refine ⟨by omega, by omega, fun i hi he => ?_⟩
  have := h.inj i (by omega) j hj he
  omega

lemma V_nonneg (h : Word k a) {j : ℕ} (hj : j ≤ k) {ξ : ℕ → ℝ} (hξ : Valid k a j ξ) : 0 ≤ V k a j ξ := by
  refine Finset.sum_nonneg fun v hv => div_nonneg (bval_nn _) ?_
  have hs := nx_spec (a := a) (j := j) (sel_lt h hj hv)
  exact (sub_pos.2 (hξ.2.2 v (Finset.mem_insert_of_mem hv) _ hs.2 hs.1)).le

lemma V_last (ξ : ℕ → ℝ) : V k a k ξ = 0 := by
  simp [V, gapw, rem, bval_nil]

lemma V_zero (h : Word k a) {ξ : ℕ → ℝ} (hξ : Valid k a 0 ξ) : V k a 0 ξ = bval (rem k a 0) := by
  have hn : nx k a 0 0 = k+1 := by
    refine nx_eq (by omega) (Finset.mem_insert_self _ _) ?_
    intro x hx h0
    simp [bd, sel] at hx; omega
  have hg : gapw k a 0 0 = rem k a 0 := by
    unfold gapw; rw [hn, List.filter_eq_self]
    intro x hx
    obtain ⟨i, _, hi, rfl⟩ := mem_rem.1 hx
    have := h.pos i hi; have := h.le i hi
    simp; omega
  have : sel a 0 = {0} := by simp [sel]
  rw [V, this, Finset.sum_singleton, hn, hg, hξ.1, hξ.2.1]; simp

/-- one selection splits exactly one gap -/
lemma V_step (h : Word k a) {j : ℕ} (hj : j < k) : ∃ v0 ∈ bd k a j, ∃ w0 ∈ bd k a j, ∃ p q : ℝ,
    0 ≤ p ∧ 0 ≤ q ∧ v0 < w0 ∧ ∀ ξ : ℕ → ℝ, Valid k a j ξ → ∀ z : ℝ,
      (Valid k a (j+1) (Function.update ξ (a j) z) ↔ ξ v0 < z ∧ z < ξ w0) ∧
      V k a j ξ - V k a (j+1) (Function.update ξ (a j) z) =
        G p q / (ξ w0 - ξ v0) - p / (z - ξ v0) - q / (ξ w0 - z) := by
  classical
  have hA0 := h.pos j hj
  have hAk := h.le j hj
  have hnA := notMem_bd h hj
  set A := a j with hA
  have hne : ((sel a j).filter (· < A)).Nonempty := ⟨0, by simp [sel, hA0]⟩
  obtain ⟨v0, hv0m, hv0max⟩ := ((sel a j).filter (· < A)).exists_max_image id hne
  simp only [Finset.mem_filter, id] at hv0m hv0max
  obtain ⟨hv0, hv0A⟩ := hv0m
  have hv0b : v0 ∈ bd k a j := Finset.mem_insert_of_mem hv0
  set w0 := nx k a j v0 with hw0
  have hws := nx_spec (k := k) (a := a) (j := j) (v := v0) (by omega)
  rw [← hw0] at hws
  -- every boundary point is `≤ v0` or `≥ w0`
  have hdich : ∀ x ∈ bd k a j, x ≤ v0 ∨ w0 ≤ x := by
    intro x hx
    by_cases hc : v0 < x
    · exact Or.inr (nx_le hc hx)
    · exact Or.inl (not_lt.1 hc)
  have hAw : A < w0 := by
    by_contra hc
    have hne : w0 ≠ A := fun e => hnA (e ▸ hws.2)
    have hlt : w0 < A := lt_of_le_of_ne (not_lt.1 hc) hne
    have : w0 ∈ sel a j := by
      rcases Finset.mem_insert.1 hws.2 with e | e
      · omega
      · exact e
    have := hv0max w0 ⟨this, hlt⟩
    omega
  have hAsel : A ∉ sel a j := fun e => hnA (Finset.mem_insert_of_mem e)
  -- next elements at stage `j+1`
  have n1 : nx k a (j+1) v0 = A := by
    refine nx_eq hv0A (by rw [bd_succ]; exact Finset.mem_insert_self _ _) ?_
    intro x hx hlt
    rw [bd_succ, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · rcases hdich x hx with h1 | h1 <;> omega
  have n2 : nx k a (j+1) A = w0 := by
    refine nx_eq hAw (by rw [bd_succ]; exact Finset.mem_insert_of_mem hws.2) ?_
    intro x hx hlt
    rw [bd_succ, Finset.mem_insert, ← hA] at hx
    rcases hx with rfl | hx
    · omega
    · rcases hdich x hx with h1 | h1 <;> omega
  have n3 : ∀ v ∈ sel a j, v ≠ v0 → nx k a (j+1) v = nx k a j v := by
    intro v hv hne
    have hs := nx_spec (k := k) (a := a) (j := j) (v := v) (sel_lt h hj.le hv)
    refine nx_eq hs.1 (by rw [bd_succ]; exact Finset.mem_insert_of_mem hs.2) ?_
    intro x hx hlt
    rw [bd_succ, Finset.mem_insert, ← hA] at hx
    rcases hx with rfl | hx
    · rcases hdich v (Finset.mem_insert_of_mem hv) with h1 | h1
      · have := nx_le (k := k) (a := a) (j := j) (lt_of_le_of_ne h1 hne) hv0b
        omega
      · omega
    · exact nx_le hlt hx
  -- words in the gaps
  have g3 : ∀ v ∈ sel a j, v ≠ v0 → gapw k a (j+1) v = gapw k a j v := by
    intro v hv hne
    unfold gapw
    rw [n3 v hv hne, rem_succ hj, List.filter_cons, ite_eq_right]
    simp only [decide_eq_true_eq, not_and, not_lt, ← hA]
    intro hlt
    rcases hdich v (Finset.mem_insert_of_mem hv) with h1 | h1
    · have := nx_le (k := k) (a := a) (j := j) (lt_of_le_of_ne h1 hne) hv0b
      omega
    · omega
  have g0 : gapw k a j v0 = A :: (rem k a (j+1)).filter (fun x => v0 < x ∧ x < w0) := by
    unfold gapw
    rw [rem_succ hj, List.filter_cons, ite_eq_left]
    simp only [decide_eq_true_eq]; exact ⟨hv0A, hAw⟩
  have g1 : gapw k a (j+1) v0 =
      ((rem k a (j+1)).filter (fun x => v0 < x ∧ x < w0)).filter (· < A) := by
    unfold gapw
    rw [n1, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)
  have g2 : gapw k a (j+1) A =
      ((rem k a (j+1)).filter (fun x => v0 < x ∧ x < w0)).filter (A < ·) := by
    unfold gapw
    rw [n2, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)
  refine ⟨v0, hv0b, w0, hws.2, bval (gapw k a (j+1) v0), bval (gapw k a (j+1) A), bval_nn _, bval_nn _,
    hws.1, ?_⟩
  intro ξ hξ z
  set ξ' := Function.update ξ A z with hξ'
  have uA : ξ' A = z := Function.update_self _ _ _
  have uo : ∀ x, x ≠ A → ξ' x = ξ x := fun x hx => Function.update_of_ne hx _ _
  have ub : ∀ x ∈ bd k a j, ξ' x = ξ x := fun x hx => uo x fun e => hnA (e ▸ hx)
  constructor
  · constructor
    · intro hv
      have m1 : A ∈ bd k a (j+1) := by rw [bd_succ]; exact Finset.mem_insert_self _ _
      have m2 : ∀ x ∈ bd k a j, x ∈ bd k a (j+1) := fun x hx => by
        rw [bd_succ]; exact Finset.mem_insert_of_mem hx
      have h1 := hv.2.2 v0 (m2 _ hv0b) A m1 hv0A
      have h2 := hv.2.2 A m1 w0 (m2 _ hws.2) hAw
      rw [uA, ub _ hv0b] at h1
      rw [uA, ub _ hws.2] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨hz1, hz2⟩
      have mono : ∀ x ∈ bd k a j, ∀ y ∈ bd k a j, x ≤ y → ξ x ≤ ξ y := by
        intro x hx y hy hxy
        rcases hxy.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (hξ.2.2 x hx y hy hlt).le
      refine ⟨by rw [uo 0 (by omega)]; exact hξ.1, by rw [uo _ (by omega)]; exact hξ.2.1, ?_⟩
      intro x hx y hy hxy
      rw [bd_succ, Finset.mem_insert, ← hA] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · omega
      · rw [uA, ub y hy]
        rcases hdich y hy with h1 | h1
        · omega
        · exact hz2.trans_le (mono _ hws.2 _ hy h1)
      · rw [uA, ub x hx]
        rcases hdich x hx with h1 | h1
        · exact (mono _ hx _ hv0b h1).trans_lt hz1
        · omega
      · rw [ub x hx, ub y hy]; exact hξ.2.2 x hx y hy hxy
  · have e1 : V k a (j+1) ξ' = bval (gapw k a (j+1) A) / (ξ w0 - z) +
        (bval (gapw k a (j+1) v0) / (z - ξ v0) +
          ∑ v ∈ (sel a j).erase v0, bval (gapw k a j v) / (ξ (nx k a j v) - ξ v)) := by
      rw [V, sel_succ, Finset.sum_insert hAsel, n2, uA, ub _ hws.2,
        ← Finset.add_sum_erase _ _ hv0, n1, uA, ub _ hv0b]
      congr 2
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := Finset.mem_erase.1 hv
      have hs := nx_spec (k := k) (a := a) (j := j) (v := v) (sel_lt h hj.le hv'.2)
      rw [n3 v hv'.2 hv'.1, g3 v hv'.2 hv'.1, ub _ hs.2, ub _ (Finset.mem_insert_of_mem hv'.2)]
    have e2 : V k a j ξ = G (bval (gapw k a (j+1) v0)) (bval (gapw k a (j+1) A)) / (ξ w0 - ξ v0) +
          ∑ v ∈ (sel a j).erase v0, bval (gapw k a j v) / (ξ (nx k a j v) - ξ v) := by
      rw [V, ← Finset.add_sum_erase _ _ hv0, g0, bval_cons, ← g1, ← g2]
    rw [e1, e2]; ring

lemma V_meas (j : ℕ) : Measurable (V k a j) := by
  unfold V
  refine Finset.measurable_sum _ fun v _ => ?_
  show Measurable fun ξ : ℕ → ℝ => bval (gapw k a j v) / (ξ (nx k a j v) - ξ v)
  fun_prop

lemma Valid_meas (j : ℕ) : MeasurableSet {ξ : ℕ → ℝ | Valid k a j ξ} := by
  have e : ∀ v : ℕ, Measurable (fun ξ : ℕ → ℝ => ξ v) := fun v => measurable_pi_apply v
  unfold Valid
  simp only [setOf_and, setOf_forall]
  refine (measurableSet_eq_fun (e 0) measurable_const).inter
    ((measurableSet_eq_fun (e (k+1)) measurable_const).inter ?_)
  refine Finset.measurableSet_biInter _ fun v _ => Finset.measurableSet_biInter _ fun w _ =>
    MeasurableSet.iInter fun _ => measurableSet_lt (e v) (e w)

end Potential

end Swarm
