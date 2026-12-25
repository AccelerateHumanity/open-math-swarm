
/-! ### The word of a permutation -/

section Words
variable {k : ℕ} (σ : Equiv.Perm (Fin k))

/-- the word `σ 0 + 1, σ 1 + 1, …` -/
def wd (i : ℕ) : ℕ := if h : i < k then (σ ⟨i, h⟩).1 + 1 else 0

lemma wd_fin (i : Fin k) : wd σ i = (σ i).1 + 1 := by simp [wd]

lemma wd_word : Word k (wd σ) where
  pos i hi := by simp [wd, hi]
  le i hi := by simp only [wd, hi, dite_true]; exact (σ ⟨i, hi⟩).2
  inj i hi j hj h := by
    simp only [wd, hi, hj, dite_true] at h
    have := σ.injective (Fin.ext (Nat.succ_injective h))
    simpa using this

/-- the Bellman value of a permutation -/
noncomputable def bperm : ℝ := bval (rem k (wd σ) 0)

lemma bperm_nonneg : 0 ≤ bperm σ := bval_nn _

lemma S_sq_le_bperm : S k ^ 2 ≤ bperm σ := by
  refine S_sq_le_bval k _ (by simp [rem]) ?_
  unfold rem
  refine List.Nodup.map_on ?_ (List.nodup_range' (step := 1))
  intro x hx y hy hxy
  simp only [List.mem_range'_1] at hx hy
  exact (wd_word σ).inj x (by omega) y (by omega) hxy

lemma alt_even {m : ℕ} (h : 2*m+1 < k) : wd (alt k) (2*m) = 2*m+2 := by
  have h' : 2*m < k := by omega
  simp [wd, h', alt, Function.Involutive.toPerm, altFun, h]
lemma alt_odd {m : ℕ} (h : 2*m+1 < k) : wd (alt k) (2*m+1) = 2*m+1 := by
  have : (2*m+1) % 2 = 1 := by omega
  simp [wd, h, alt, Function.Involutive.toPerm, altFun, this]
lemma alt_last {m : ℕ} (h : 2*m+1 = k) : wd (alt k) (2*m) = 2*m+1 := by
  have h' : 2*m < k := by omega
  have h2 : ¬ 2*m+1 < k := by omega
  simp [wd, h', alt, Function.Involutive.toPerm, altFun, h2]

lemma alt_big {m i : ℕ} (hi : 2*m ≤ i) (hik : i < k) : 2*m < wd (alt k) i := by
  rcases Nat.even_or_odd' i with ⟨c, rfl | rfl⟩
  · by_cases h : 2*c+1 < k
    · rw [alt_even h]; omega
    · rw [alt_last (by omega)]; omega
  · rw [alt_odd hik]; omega

lemma alt_val : ∀ n m, k = 2*m+n → bval (rem k (wd (alt k)) (2*m)) = S n ^ 2
  | 0, m, h => by
      have : rem k (wd (alt k)) (2*m) = [] := by simp [rem, h]
      rw [this, bval_nil]; simp [S]
  | 1, m, h => by
      have e : rem k (wd (alt k)) (2*m+1) = [] := by simp [rem, h]
      rw [rem_succ (by omega), e, bval_cons]
      have := P_sq 0 0
      rw [P00] at this
      simp only [List.filter_nil, bval_nil, S]
      rw [show (0:ℝ)^2 = 0 by norm_num] at this
      rw [← this]
  | n+2, m, h => by
      have ih := alt_val n (m+1) (by omega)
      rw [rem_succ (by omega), rem_succ (by omega), alt_even (by omega), alt_odd (by omega), bval_cons,
        show 2*m+1+1 = 2*(m+1) by ring]
      have big : ∀ x ∈ rem k (wd (alt k)) (2*(m+1)), 2*(m+1) < x := by
        intro x hx
        obtain ⟨i, h1, h2, rfl⟩ := mem_rem.1 hx
        exact alt_big h1 h2
      have f1 : (rem k (wd (alt k)) (2*(m+1))).filter (· < 2*m+2) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; have := big x hx; simp; omega
      have f2 : (rem k (wd (alt k)) (2*(m+1))).filter (2*m+2 < ·) = rem k (wd (alt k)) (2*(m+1)) := by
        rw [List.filter_eq_self]
        intro x hx; have := big x hx; simp; omega
      have one : bval [2*m+1] = 1^2 := by
        rw [bval_cons]
        have := P_sq 0 0
        rw [P00] at this
        simp only [List.filter_nil, bval_nil]
        rw [show (0:ℝ)^2 = 0 by norm_num] at this
        rw [← this]
      rw [List.filter_cons, List.filter_cons, f1, f2, ite_eq_left (by simp), ite_eq_right (by simp), ih, one,
        ← P_sq]
      rfl

lemma bperm_alt (k : ℕ) : bperm (alt k) = S k ^ 2 := alt_val k 0 (by simp)

end Words

/-! ### Lower bound: every online algorithm needs expected time at least `bperm σ` -/

section Lower
variable {k : ℕ} {σ : Equiv.Perm (Fin k)}

lemma lower_set_card (s : Finset (Fin k)) (h : ∀ i ∈ s, ∀ j ≤ i, j ∈ s) (i : Fin k) :
    i ∈ s ↔ i.1 < s.card := by
  constructor
  · intro hi
    have : Finset.Iic i ⊆ s := fun j hj => h i hi j (Finset.mem_Iic.1 hj)
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this; omega
  · intro hi
    by_contra hn
    have : s ⊆ Finset.Iio i := fun j hj => Finset.mem_Iio.2 (by
      by_contra hc; exact hn (h j hj i (not_lt.1 hc)))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this; omega

open Classical in
/-- number of selections up to time `t` -/
noncomputable def cnt (τ : Fin k → (ℕ → ℝ) → WithTop ℕ) (t : ℕ) (ω : ℕ → ℝ) : ℕ :=
  ∑ i, if τ i ω ≤ (t : WithTop ℕ) then 1 else 0

open Classical in
/-- partial embedding at time `t` -/
noncomputable def emb (σ : Equiv.Perm (Fin k)) (τ : Fin k → (ℕ → ℝ) → WithTop ℕ) (t : ℕ) (ω : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v = k+1 then 1 else if h : 0 < v ∧ v - 1 < k then
    ∑ s ∈ Finset.range t, if τ (σ.symm ⟨v-1, h.2⟩) ω = ((s+1 : ℕ) : WithTop ℕ) then ω s else 0
  else 0

lemma cnt_meas {Ω : Type*} [MeasurableSpace Ω] {p : Fin k → Ω → Prop} [∀ i ω, Decidable (p i ω)]
    (h : ∀ i, MeasurableSet {ω | p i ω}) : Measurable fun ω => ∑ i, if p i ω then (1:ℕ) else 0 :=
  Finset.measurable_sum _ fun i _ => Measurable.ite (h i) measurable_const measurable_const

lemma sum_meas {Ω : Type*} [MeasurableSpace Ω] {t : ℕ} {p : ℕ → Ω → Prop} [∀ i ω, Decidable (p i ω)]
    {f : ℕ → Ω → ℝ} (h : ∀ i < t, MeasurableSet {ω | p i ω}) (hf : ∀ i < t, Measurable (f i)) :
    Measurable fun ω => ∑ s ∈ Finset.range t, if p s ω then f s ω else 0 :=
  Finset.measurable_sum _ fun i hi => Measurable.ite (h i (Finset.mem_range.1 hi))
    (hf i (Finset.mem_range.1 hi)) measurable_const

lemma emb_meas (A : OnlineEmbedding σ) (t : ℕ) : Measurable[history t] (emb σ A.τ t) := by
  rw [@measurable_pi_iff _ _ _ (history t)]
  intro v
  unfold emb
  by_cases h1 : v = k+1
  · simp only [h1, ite_true]; exact @measurable_const _ _ _ (history t) _
  · simp only [h1, ite_false]
    by_cases h2 : 0 < v ∧ v - 1 < k
    · simp only [h2, and_self, dite_true]
      exact @sum_meas _ (history t) t _ _ (fun s ω => ω s)
        (fun s hs => (A.stopping _).measurableSet_eq_le (by omega)) (fun s hs => coord_meas hs)
    · simp only [h2, dite_false]; exact @measurable_const _ _ _ (history t) _

lemma state_meas (A : OnlineEmbedding σ) (t : ℕ) :
    Measurable[history t] fun ω => (cnt A.τ t ω, emb σ A.τ t ω) := by
  refine @Measurable.prodMk _ _ _ _ _ (history t) _ _ ?_ (emb_meas A t)
  exact @cnt_meas k _ (history t) (fun i ω => A.τ i ω ≤ (t : WithTop ℕ)) _ (fun i => A.stopping i t)

/-- the good event for a sample -/
structure Good (σ : Equiv.Perm (Fin k)) (τ : Fin k → (ℕ → ℝ) → WithTop ℕ) (ω : ℕ → ℝ) (tm : Fin k → ℕ) : Prop where
  eq : ∀ i, τ i ω = (tm i : WithTop ℕ)
  one : ∀ i, 1 ≤ tm i
  mono : StrictMono tm
  iso : ∀ i j, ω (tm i - 1) < ω (tm j - 1) ↔ σ i < σ j
  mem : ∀ i, 0 < ω i ∧ ω i < 1

variable {τ : Fin k → (ℕ → ℝ) → WithTop ℕ} {ω : ℕ → ℝ} {tm : Fin k → ℕ}

lemma Good.cnt_iff (g : Good σ τ ω tm) (t : ℕ) (i : Fin k) : i.1 < cnt τ t ω ↔ tm i ≤ t := by
  classical
  have e : cnt τ t ω = (Finset.univ.filter fun i => tm i ≤ t).card := by
    unfold cnt
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g.eq, WithTop.coe_le_coe]
  rw [e, ← lower_set_card]
  · simp
  · intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (g.mono.monotone hj).trans hi

lemma cnt_le (t : ℕ) : cnt τ t ω ≤ k := by
  classical
  unfold cnt
  calc _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = k := by simp

lemma emb_wd (t : ℕ) (i : Fin k) : emb σ τ t ω (wd σ i) =
    ∑ s ∈ Finset.range t, if τ i ω = ((s+1 : ℕ) : WithTop ℕ) then ω s else 0 := by
  have h2 : ¬ (σ i).1 = k := (σ i).2.ne
  rw [wd_fin]; unfold emb
  simp [h2]

lemma Good.emb_sel (g : Good σ τ ω tm) {t : ℕ} {i : Fin k} (h : tm i ≤ t) :
    emb σ τ t ω (wd σ i) = ω (tm i - 1) := by
  have h1 := g.one i
  rw [emb_wd, Finset.sum_eq_single (tm i - 1)]
  · rw [ite_eq_left]; rw [g.eq]; congr 1; omega
  · intro s _ hs
    rw [ite_eq_right]; rw [g.eq]; intro e
    have := WithTop.coe_injective e; omega
  · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn

lemma emb_zero (t : ℕ) : emb σ τ t ω 0 = 0 := by simp [emb]
lemma emb_top (t : ℕ) : emb σ τ t ω (k+1) = 1 := by simp [emb]

lemma Good.valid (g : Good σ τ ω tm) (t : ℕ) : Valid k (wd σ) (cnt τ t ω) (emb σ τ t ω) := by
  refine ⟨emb_zero t, emb_top t, ?_⟩
  have cls : ∀ x ∈ bd k (wd σ) (cnt τ t ω), x = k+1 ∨ x = 0 ∨ ∃ i : Fin k, tm i ≤ t ∧ x = wd σ i := by
    intro x hx
    simp only [bd, sel, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with h | h | ⟨i, hi, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hik : i < k := hi.trans_le (cnt_le t)
      exact Or.inr (Or.inr ⟨⟨i, hik⟩, (g.cnt_iff t ⟨i, hik⟩).1 hi, rfl⟩)
  intro x hx y hy hxy
  rcases cls x hx with rfl | rfl | ⟨i, hi, rfl⟩ <;> rcases cls y hy with rfl | rfl | ⟨j, hj, rfl⟩
  · omega
  · omega
  · have := (wd_word σ).le j j.2; omega
  · rw [emb_zero, emb_top]; exact one_pos
  · omega
  · rw [emb_zero, g.emb_sel hj]; exact (g.mem _).1
  · rw [emb_top, g.emb_sel hi]; exact (g.mem _).2
  · omega
  · rw [g.emb_sel hi, g.emb_sel hj, g.iso]
    rw [wd_fin, wd_fin] at hxy
    exact Fin.lt_def.2 (by omega)

lemma Good.step_no (g : Good σ τ ω tm) {t : ℕ} (h : ∀ i, tm i ≠ t+1) :
    cnt τ (t+1) ω = cnt τ t ω ∧ emb σ τ (t+1) ω = emb σ τ t ω := by
  classical
  constructor
  · unfold cnt
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g.eq, WithTop.coe_le_coe]
    have := h i
    exact ite_congr (propext ⟨fun _ => by omega, fun _ => by omega⟩) (fun _ => rfl) (fun _ => rfl)
  · funext v
    unfold emb
    split_ifs with h1 h2
    · rfl
    · rw [Finset.sum_range_succ, ite_eq_right, add_zero]
      rw [g.eq]; intro e; exact h _ (WithTop.coe_injective e)
    · rfl

lemma Good.step_yes (g : Good σ τ ω tm) {t : ℕ} {j : Fin k} (h : tm j = t+1) :
    cnt τ t ω = j ∧ cnt τ (t+1) ω = j+1 ∧
      emb σ τ (t+1) ω = Function.update (emb σ τ t ω) (wd σ j) (ω t) := by
  classical
  have a1 : cnt τ t ω = j := by
    refine le_antisymm (not_lt.1 fun hc => ?_) (not_lt.1 fun hc => ?_)
    · have := (g.cnt_iff t j).1 hc; omega
    · have hk : cnt τ t ω < k := hc.trans j.2
      have h2 := (g.cnt_iff t ⟨_, hk⟩).not.1 (lt_irrefl _)
      have := g.mono (show (⟨_, hk⟩ : Fin k) < j from hc)
      omega
  have a2 : cnt τ (t+1) ω = j+1 := by
    refine le_antisymm (not_lt.1 fun hc => ?_) ((g.cnt_iff (t+1) j).2 h.le)
    have hk : j.1+1 < k := hc.trans_le (cnt_le _)
    have h2 := (g.cnt_iff (t+1) ⟨_, hk⟩).1 hc
    have := g.mono (show j < (⟨_, hk⟩ : Fin k) from Fin.lt_def.2 (by simp))
    omega
  refine ⟨a1, a2, ?_⟩
  funext v
  by_cases hv : v = wd σ j
  · subst hv
    rw [Function.update_self, g.emb_sel h.le, h]; simp
  · rw [Function.update_of_ne hv]
    unfold emb
    split_ifs with h1 h2
    · rfl
    · rw [Finset.sum_range_succ, ite_eq_right, add_zero]
      rw [g.eq]; intro e
      have e' := WithTop.coe_injective e
      have e2 : σ.symm ⟨v-1, h2.2⟩ = j := g.mono.injective (e'.trans h.symm)
      apply hv
      rw [wd_fin, ← e2, Equiv.apply_symm_apply]
      simp; omega
    · rfl

open Classical in
/-- total expected gain at state `(j, ξ)` when the next number is `z` -/
noncomputable def psi (k : ℕ) (a : ℕ → ℕ) (x : (ℕ × (ℕ → ℝ)) × ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range k, if x.1.1 = j ∧ Valid k a j x.1.2 then gain k a j x.1.2 x.2 else 0

lemma psi_meas (a : ℕ → ℕ) : Measurable (psi k a) := by
  classical
  unfold psi
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ?_ measurable_const
  · have m1 : Measurable fun x : (ℕ × (ℕ → ℝ)) × ℝ => x.1.1 := by fun_prop
    have m2 : Measurable fun x : (ℕ × (ℕ → ℝ)) × ℝ => x.1.2 := by fun_prop
    exact (m1 (measurableSet_singleton j)).inter (m2 (Valid_meas j))
  · exact (gain_meas j).comp (f := fun x : (ℕ × (ℕ → ℝ)) × ℝ => (x.1.2, x.2)) (by fun_prop)

lemma psi_eq {a : ℕ → ℕ} {j : ℕ} {ξ : ℕ → ℝ} (hj : j < k) (hv : Valid k a j ξ) (z : ℝ) :
    psi k a ((j, ξ), z) = gain k a j ξ z := by
  classical
  unfold psi
  rw [Finset.sum_eq_single j]
  · simp [hv]
  · intro i _ hi; rw [ite_eq_right]; rintro ⟨h, _⟩; exact hi h.symm
  · intro h; exact absurd (Finset.mem_range.2 hj) h

lemma psi_ge {a : ℕ → ℕ} {j : ℕ} {ξ : ℕ → ℝ} (hj : ¬ j < k) (z : ℝ) : psi k a ((j, ξ), z) = 0 := by
  classical
  unfold psi
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [ite_eq_right]; rintro ⟨h, _⟩; exact hj (h ▸ Finset.mem_range.1 hi)

open Classical in
lemma psi_int {a : ℕ → ℕ} (h : Word k a) {j : ℕ} {ξ : ℕ → ℝ} (hv : Valid k a j ξ) :
    ∫⁻ z, psi k a ((j, ξ), z) ∂unif = if j < k then 1 else 0 := by
  split_ifs with hj
  · simp_rw [psi_eq hj hv]; exact gain_int h hj hv
  · simp_rw [psi_ge hj]; simp

open Classical in
/-- truncated potential at time `t` -/
noncomputable def Wt (σ : Equiv.Perm (Fin k)) (τ : Fin k → (ℕ → ℝ) → WithTop ℕ) (t : ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  if cnt τ t ω < k then min (ENNReal.ofReal (V k (wd σ) (cnt τ t ω) (emb σ τ t ω))) (ENNReal.ofReal (bperm σ))
  else 0

lemma Good.W_step (g : Good σ τ ω tm) (t : ℕ) :
    Wt σ τ t ω ≤ Wt σ τ (t+1) ω + psi k (wd σ) ((cnt τ t ω, emb σ τ t ω), ω t) := by
  by_cases hj : cnt τ t ω < k
  swap
  · unfold Wt; rw [ite_eq_right hj]; exact zero_le
  by_cases hn : ∀ i, tm i ≠ t+1
  · obtain ⟨h1, h2⟩ := g.step_no hn
    unfold Wt; rw [h1, h2]; exact le_self_add
  · push Not at hn
    obtain ⟨j, hj'⟩ := hn
    obtain ⟨h1, h2, h3⟩ := g.step_yes hj'
    have v1 := g.valid t
    have v2 := g.valid (t+1)
    rw [psi_eq hj v1]
    rw [h2, h3] at v2
    rw [h1] at v1
    unfold Wt gain
    rw [h1, h2, h3, ite_eq_left j.2, ite_eq_left v2]
    have hV := V_nonneg (wd_word σ) (Nat.succ_le_of_lt j.2) v2
    set x := V k (wd σ) j (emb σ τ t ω)
    set y := V k (wd σ) (j+1) (Function.update (emb σ τ t ω) (wd σ j) (ω t)) with hy
    have key : min (ENNReal.ofReal x) (ENNReal.ofReal (bperm σ)) ≤
        min (ENNReal.ofReal y) (ENNReal.ofReal (bperm σ)) + ENNReal.ofReal (x - y) := by
      rcases le_total (ENNReal.ofReal y) (ENNReal.ofReal (bperm σ)) with h | h
      · rw [min_eq_left h]
        refine (min_le_left _ _).trans ?_
        refine le_trans (ENNReal.ofReal_le_ofReal (by linarith)) ENNReal.ofReal_add_le
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans le_self_add
    split_ifs with hk
    · exact key
    · have hk' : j.1 + 1 = k := by have := j.2; omega
      have : y = 0 := by
        rw [hy]; generalize Function.update (emb σ τ t ω) (wd σ j) (ω t) = ξ
        rw [hk']; exact V_last ξ
      rw [this] at key
      simpa using key

lemma good_ae (A : OnlineEmbedding σ) : ∀ᵐ ω ∂streamLaw, ∃ tm, Good σ A.τ ω tm := by
  filter_upwards [A.embeds, stream_mem] with ω ⟨tm, h1, h2, h3, h4⟩ h5
  exact ⟨tm, h1, h2, h3, h4, h5⟩

open Classical in
lemma ind_meas (A : OnlineEmbedding σ) (t : ℕ) :
    Measurable fun ω => if cnt A.τ t ω < k then (1:ℝ≥0∞) else 0 := by
  have : Measurable (cnt A.τ t) := ((state_meas A t).mono (history.le t) le_rfl).fst
  exact Measurable.ite (this measurableSet_Iio) measurable_const measurable_const

open Classical in
lemma W_int (A : OnlineEmbedding σ) (t : ℕ) :
    ∫⁻ ω, Wt σ A.τ t ω ∂streamLaw ≤ ∫⁻ ω, Wt σ A.τ (t+1) ω ∂streamLaw +
      ∫⁻ ω, (if cnt A.τ t ω < k then 1 else 0) ∂streamLaw := by
  have hm : Measurable fun ω => psi k (wd σ) ((cnt A.τ t ω, emb σ A.τ t ω), ω t) :=
    (psi_meas _).comp (((state_meas A t).mono (history.le t) le_rfl).prodMk (measurable_pi_apply t))
  have h1 : ∫⁻ ω, psi k (wd σ) ((cnt A.τ t ω, emb σ A.τ t ω), ω t) ∂streamLaw =
      ∫⁻ ω, (if cnt A.τ t ω < k then 1 else 0) ∂streamLaw := by
    rw [fresh (state_meas A t) (psi_meas (wd σ))]
    refine lintegral_congr_ae ?_
    filter_upwards [good_ae A] with ω ⟨tm, g⟩
    exact psi_int (wd_word σ) (g.valid t)
  rw [← h1, ← lintegral_add_right _ hm]
  refine lintegral_mono_ae ?_
  filter_upwards [good_ae A] with ω ⟨tm, g⟩
  exact g.W_step t

open Classical in
lemma W_sum (A : OnlineEmbedding σ) : ∀ n, ∫⁻ ω, Wt σ A.τ 0 ω ∂streamLaw ≤
    ∫⁻ ω, Wt σ A.τ n ω ∂streamLaw +
      ∑ t ∈ Finset.range n, ∫⁻ ω, (if cnt A.τ t ω < k then 1 else 0) ∂streamLaw
  | 0 => by simp
  | n+1 => by
      refine (W_sum A n).trans ?_
      rw [Finset.sum_range_succ]
      calc _ ≤ (∫⁻ ω, Wt σ A.τ (n+1) ω ∂streamLaw +
          ∫⁻ ω, (if cnt A.τ n ω < k then 1 else 0) ∂streamLaw) + _ := by gcongr; exact W_int A n
        _ = _ := by ring

lemma Good.run_eq (g : Good σ τ ω tm) (hk : 0 < k) :
    (⨆ i, ENat.toENNReal (τ i ω)) = (tm ⟨k-1, by omega⟩ : ℝ≥0∞) := by
  refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le ⟨k-1, by omega⟩ ?_)
  · rw [g.eq]
    have : tm i ≤ tm ⟨k-1, by omega⟩ := g.mono.monotone (Fin.le_def.2 (by simp; omega))
    exact_mod_cast this
  · rw [g.eq]; exact le_rfl

open Classical in
lemma Good.sum_le (g : Good σ τ ω tm) (hk : 0 < k) (n : ℕ) :
    ∑ t ∈ Finset.range n, (if cnt τ t ω < k then (1:ℝ≥0∞) else 0) ≤ ⨆ i, ENat.toENNReal (τ i ω) := by
  rw [g.run_eq hk, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Finset.range n).filter fun t => cnt τ t ω < k) ⊆ Finset.range (tm ⟨k-1, by omega⟩) := by
    intro t ht
    have ht' := (Finset.mem_filter.1 ht).2
    refine Finset.mem_range.2 (not_le.1 fun hc => ?_)
    have := (g.cnt_iff t ⟨k-1, by omega⟩).2 hc
    simp at this; omega
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  exact_mod_cast this

open Classical in
lemma Good.mul_le (g : Good σ τ ω tm) (hk : 0 < k) (n : ℕ) :
    (n:ℝ≥0∞) * (if cnt τ n ω < k then (1:ℝ≥0∞) else 0) ≤ ⨆ i, ENat.toENNReal (τ i ω) := by
  split_ifs with h
  · rw [g.run_eq hk, mul_one]
    have : n ≤ tm ⟨k-1, by omega⟩ := by
      by_contra hc
      have := (g.cnt_iff n ⟨k-1, by omega⟩).2 (by omega)
      simp at this; omega
    exact_mod_cast this
  · simp

lemma lower_bound (A : OnlineEmbedding σ) : ENNReal.ofReal (bperm σ) ≤ A.expectedTime := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : bperm σ = 0 := by simp [bperm, rem, bval_nil]
    rw [this]; simp
  by_cases hE : A.expectedTime = ⊤
  · rw [hE]; exact le_top
  have h0 : ∫⁻ ω, Wt σ A.τ 0 ω ∂streamLaw = ENNReal.ofReal (bperm σ) := by
    have : ∫⁻ ω, Wt σ A.τ 0 ω ∂streamLaw = ∫⁻ _ω, ENNReal.ofReal (bperm σ) ∂streamLaw := by
      refine lintegral_congr_ae ?_
      filter_upwards [good_ae A] with ω ⟨tm, g⟩
      have hc : cnt A.τ 0 ω = 0 := by
        by_contra hne
        have := (g.cnt_iff 0 ⟨0, hk⟩).1 (Nat.pos_of_ne_zero hne)
        have := g.one ⟨0, hk⟩
        omega
      have hv := g.valid 0
      unfold Wt
      rw [hc] at hv ⊢
      rw [ite_eq_left hk, V_zero (wd_word σ) hv]; exact min_self _
    rw [this]; simp
  have hs : ∀ n, ∑ t ∈ Finset.range n, ∫⁻ ω, (if cnt A.τ t ω < k then (1:ℝ≥0∞) else 0) ∂streamLaw ≤ A.expectedTime := by
    intro n
    rw [← lintegral_finsetSum _ fun t _ => ind_meas A t]
    refine lintegral_mono_ae ?_
    filter_upwards [good_ae A] with ω ⟨tm, g⟩
    exact g.sum_le hk n
  have hp : ∀ n : ℕ, (n:ℝ≥0∞) * ∫⁻ ω, (if cnt A.τ n ω < k then (1:ℝ≥0∞) else 0) ∂streamLaw ≤ A.expectedTime := by
    intro n
    rw [← lintegral_const_mul _ (ind_meas A n)]
    refine lintegral_mono_ae ?_
    filter_upwards [good_ae A] with ω ⟨tm, g⟩
    exact g.mul_le hk n
  have hW : ∀ n, ∫⁻ ω, Wt σ A.τ n ω ∂streamLaw ≤
      ENNReal.ofReal (bperm σ) * ∫⁻ ω, (if cnt A.τ n ω < k then (1:ℝ≥0∞) else 0) ∂streamLaw := by
    intro n
    rw [← lintegral_const_mul _ (ind_meas A n)]
    refine lintegral_mono fun ω => ?_
    unfold Wt
    split_ifs
    · rw [mul_one]; exact min_le_right _ _
    · simp
  have hfin : ∀ n : ℕ, 0 < n → ENNReal.ofReal (bperm σ) ≤
      ENNReal.ofReal (bperm σ) * (A.expectedTime * (n:ℝ≥0∞)⁻¹) + A.expectedTime := by
    intro n hn
    rw [← h0]
    refine (W_sum A n).trans (add_le_add ((hW n).trans ?_) (hs n))
    rw [h0]
    gcongr
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by simp; omega)) (Or.inl (by simp)), mul_comm]
    exact hp n
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (bperm σ) * (A.expectedTime * (n:ℝ≥0∞)⁻¹) + A.expectedTime)
      atTop (𝓝 (ENNReal.ofReal (bperm σ) * (A.expectedTime * 0) + A.expectedTime)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hE))
      (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero, mul_zero, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hfin)

end Lower

end Swarm
