/-! ### Part A: the generating function -/

/-- Functions from `Fin n` to `{0, ..., k-1}`. -/
def box (n k : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range k

lemma mem_box {n k : ℕ} {f : Fin n → ℕ} : f ∈ box n k ↔ ∀ i, f i < k := by
  simp [box]

lemma card_box (n k : ℕ) : (box n k).card = k ^ n := by
  simp [box]

/-- Local admissibility: weak increase, strict at the positions in `D`. -/
def adm {m : ℕ} (D : Fin m → Prop) (g : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin m, (g i.castSucc < g i.succ) ∨ (g i.castSucc = g i.succ ∧ ¬ D i)

open Classical in
noncomputable def cnt (m : ℕ) (D : Fin m → Prop) (k : ℕ) : ℕ :=
  ((box (m + 1) k).filter (adm D)).card

lemma adm.mono {m : ℕ} {D : Fin m → Prop} {g : Fin (m + 1) → ℕ} (h : adm D g) : Monotone g := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  rcases h i with h | h
  · exact h.le
  · exact h.1.le

lemma cnt_zero (m : ℕ) (D : Fin m → Prop) : cnt m D 0 = 0 := by
  classical
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro g hg
  exact absurd (mem_box.1 hg 0) (by simp)

lemma adm_snoc {m : ℕ} (D : Fin (m + 1) → Prop) (g : Fin (m + 1) → ℕ) (v : ℕ) :
    adm D (Fin.snoc g v : Fin (m + 2) → ℕ) ↔ adm (fun i => D i.castSucc) g ∧
      (g (Fin.last m) < v ∨ (g (Fin.last m) = v ∧ ¬ D (Fin.last m))) := by
  unfold adm
  rw [Fin.forall_fin_succ']
  have h1 : ∀ i : Fin m, (Fin.snoc g v : Fin (m + 2) → ℕ) i.castSucc.succ = g i.succ := by
    intro i
    rw [Fin.succ_castSucc]
    exact Fin.snoc_castSucc (α := fun _ => ℕ) v g i.succ
  have h2 : ∀ i : Fin (m + 1), (Fin.snoc g v : Fin (m + 2) → ℕ) i.castSucc = g i := by
    intro i
    exact Fin.snoc_castSucc (α := fun _ => ℕ) v g i
  have h3 : (Fin.snoc g v : Fin (m + 2) → ℕ) (Fin.last m).succ = v := by
    rw [Fin.succ_last]
    exact Fin.snoc_last (α := fun _ => ℕ) v g
  simp only [h1, h2, h3]

open Classical in
lemma cnt_succ (m : ℕ) (D : Fin (m + 1) → Prop) (k : ℕ) :
    cnt (m + 1) D k = ∑ v ∈ range k,
      if D (Fin.last m) then cnt m (fun i => D i.castSucc) v
      else cnt m (fun i => D i.castSucc) (v + 1) := by
  have hmaps : Set.MapsTo (fun g : Fin (m + 2) → ℕ => g (Fin.last (m + 1)))
      (((box (m + 2) k).filter (adm D) : Finset _) : Set (Fin (m + 2) → ℕ)) (range k) := by
    intro g hg
    have hg' := (mem_filter.1 (mem_coe.1 hg)).1
    simpa using mem_box.1 hg' _
  unfold cnt
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v < k := by simpa using hv
  have key : ∀ b : ℕ, (∀ g : Fin (m + 1) → ℕ, adm (fun i => D i.castSucc) g →
      ((g (Fin.last m) < v ∨ (g (Fin.last m) = v ∧ ¬ D (Fin.last m))) ↔ g (Fin.last m) < b)) →
      b ≤ k → 
      (((box (m + 2) k).filter (adm D)).filter fun g => g (Fin.last (m + 1)) = v).card =
      ((box (m + 1) b).filter (adm fun i => D i.castSucc)).card := by
    intro b hb hbk
    symm
    refine card_bij (fun g _ => (Fin.snoc g v : Fin (m + 2) → ℕ)) ?_ ?_ ?_
    · intro g hg
      rw [mem_filter, mem_box] at hg
      rw [mem_filter, mem_filter, mem_box, adm_snoc]
      refine ⟨⟨?_, hg.2, (hb g hg.2).2 (hg.1 _)⟩, Fin.snoc_last (α := fun _ => ℕ) v g⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last (α := fun _ => ℕ) v g]; exact hv'
      · rw [Fin.snoc_castSucc (α := fun _ => ℕ) v g j]; exact (hg.1 j).trans_le hbk
    · intro g _ g' _ h
      have := congrArg (Fin.init (α := fun _ => ℕ)) h
      simpa [Fin.init_snoc] using this
    · intro g hg
      rw [mem_filter, mem_filter, mem_box] at hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := hg
      have e : (Fin.snoc (Fin.init g) v : Fin (m + 2) → ℕ) = g := by
        rw [← h3]; exact Fin.snoc_init_self g
      refine ⟨Fin.init g, ?_, e⟩
      rw [← e, adm_snoc] at h2
      rw [mem_filter, mem_box]
      refine ⟨fun i => ?_, h2.1⟩
      exact lt_of_le_of_lt (h2.1.mono (Fin.le_last i)) ((hb _ h2.1).1 h2.2)
  split_ifs with hD
  · exact key v (fun g _ => by simp [hD]) hv'.le
  · exact key (v + 1) (fun g _ => by simp only [hD, not_false_eq_true, and_true]; omega) hv'

open Classical in
lemma gf_cnt (m : ℕ) (D : Fin m → Prop) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 2) * PowerSeries.mk (fun k => (cnt m D k : ℝ)) =
      PowerSeries.X ^ ((univ.filter D).card + 1) := by
  induction m with
  | zero =>
    have h : ∀ k, cnt 0 D k = k := by
      intro k
      unfold cnt
      rw [filter_true_of_mem, card_box]
      · simp
      · intro g _ i; exact i.elim0
    ext k
    have e : (univ.filter D) = ∅ := by
      ext i; exact i.elim0
    rw [e, pow_two, mul_assoc]
    simp only [h, card_empty, zero_add, pow_one]
    rcases k with _ | _ | k
    · simp [sub_mul]
    · simp [sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    · simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_X]
      simp
  | succ m ih =>
    have ih' := ih (fun i => D i.castSucc)
    have hc : (univ.filter D).card = (univ.filter fun i : Fin m => D i.castSucc).card +
        (if D (Fin.last m) then 1 else 0) := by
      rw [card_filter, Fin.sum_univ_castSucc, card_filter]
    have step : (1 - PowerSeries.X : PowerSeries ℝ) *
        PowerSeries.mk (fun k => (cnt (m + 1) D k : ℝ)) =
        PowerSeries.X ^ (if D (Fin.last m) then 1 else 0) *
          PowerSeries.mk (fun k => (cnt m (fun i => D i.castSucc) k : ℝ)) := by
      ext k
      rcases k with _ | k
      · split_ifs with hD
        · simp [sub_mul, cnt_zero]
        · simp [sub_mul, cnt_zero]
      · have hd : (cnt (m + 1) D (k + 1) : ℝ) - cnt (m + 1) D k =
            if D (Fin.last m) then (cnt m (fun i => D i.castSucc) k : ℝ)
              else (cnt m (fun i => D i.castSucc) (k + 1) : ℝ) := by
          rw [cnt_succ, cnt_succ, sum_range_succ]
          push_cast
          split_ifs <;> ring
        simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        rw [hd]
        split_ifs with hD
        · simp [PowerSeries.coeff_succ_X_mul]
        · simp
    rw [pow_succ, mul_assoc, step, hc, mul_left_comm, ih', ← pow_add]
    congr 1
    ring

lemma des_eq {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) :
    des w = (univ.filter fun i : Fin m => w i.succ < w i.castSucc).card := by
  unfold des
  symm
  refine card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨mem_univ _, i.succ, by simp, hi.2⟩
  · intro i _ j _ h
    exact Fin.castSucc_injective _ h
  · intro i hi
    rw [mem_filter] at hi
    obtain ⟨_, j, hj, hlt⟩ := hi
    have hi' : (i : ℕ) < m := by have := j.2; omega
    refine ⟨⟨i, hi'⟩, ?_, by ext; simp⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have e1 : (⟨i, hi'⟩ : Fin m).succ = j := by ext; simp [hj]
    have e2 : (⟨i, hi'⟩ : Fin m).castSucc = i := by ext; simp
    rw [e1, e2]; exact hlt

lemma sort_eq_iff {m : ℕ} (f : Fin (m + 1) → ℕ) (w : Equiv.Perm (Fin (m + 1))) :
    Tuple.sort f = w ↔ adm (fun i : Fin m => w i.succ < w i.castSucc) (f ∘ w) := by
  rw [eq_comm, Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
  unfold adm
  refine forall_congr' fun i => ?_
  have hne : w i.castSucc ≠ w i.succ := by
    intro h
    exact absurd (w.injective h) (Fin.castSucc_lt_succ).ne
  have : ((w.trans (Tuple.graphEquiv₁ f)) i.castSucc < (w.trans (Tuple.graphEquiv₁ f)) i.succ) ↔
      (toLex (f (w i.castSucc), w i.castSucc) < toLex (f (w i.succ), w i.succ)) := Iff.rfl
  rw [this, Prod.Lex.toLex_lt_toLex]
  simp only [Function.comp, not_lt]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2.le⟩
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h.1, lt_of_le_of_ne h.2 hne⟩

lemma card_sort {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (k : ℕ) :
    ((box (m + 1) k).filter fun f => Tuple.sort f = w).card =
      cnt m (fun i : Fin m => w i.succ < w i.castSucc) k := by
  classical
  unfold cnt
  refine card_bij (fun f _ => f ∘ w) ?_ ?_ ?_
  · intro f hf
    rw [mem_filter, mem_box, sort_eq_iff] at hf
    rw [mem_filter, mem_box]
    exact ⟨fun i => hf.1 _, hf.2⟩
  · intro f _ g _ h
    exact w.surjective.injective_comp_right h
  · intro g hg
    rw [mem_filter, mem_box] at hg
    refine ⟨g ∘ w.symm, ?_, by ext; simp⟩
    rw [mem_filter, mem_box, sort_eq_iff]
    refine ⟨fun i => hg.1 _, ?_⟩
    have : (g ∘ w.symm) ∘ w = g := by ext; simp
    rw [this]; exact hg.2

/-- The sign `-1` for a strict inversion, `1` otherwise. -/
def eps (a b : ℕ) : ℤ := if b < a then -1 else 1

/-- The product of the signs over all pairs. -/
def isgn {n : ℕ} (f : Fin n → ℕ) : ℤ := ∏ i, ∏ j ∈ Ioi i, eps (f i) (f j)

lemma isgn_cons {n : ℕ} (a : ℕ) (f : Fin n → ℕ) :
    isgn (Fin.cons a f : Fin (n + 1) → ℕ) = (∏ j, eps a (f j)) * isgn f := by
  unfold isgn
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.Ioi_zero_eq_map, prod_map]
    simp
  · refine prod_congr rfl fun i _ => ?_
    rw [Fin.Ioi_succ, prod_map]
    simp

lemma sign_sort {n : ℕ} (f : Fin n → ℕ) : ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : ℤ) = isgn f := by
  rw [← Equiv.Perm.sign_inv, Equiv.Perm.sign_eq_prod_prod_Ioi]
  unfold isgn
  push_cast
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
  have hij : i < j := mem_Ioi.1 hj
  set σ := Tuple.sort f with hσ
  have hs := (Tuple.eq_sort_iff' (σ := σ) (f := f)).1 hσ
  have h2 : (σ⁻¹ i < σ⁻¹ j) ↔ toLex (f i, i) < toLex (f j, j) := by
    have h3 : ((σ.trans (Tuple.graphEquiv₁ f)) (σ⁻¹ i) < (σ.trans (Tuple.graphEquiv₁ f)) (σ⁻¹ j)) ↔
      (toLex (f (σ (σ⁻¹ i)), σ (σ⁻¹ i)) < toLex (f (σ (σ⁻¹ j)), σ (σ⁻¹ j))) := Iff.rfl
    rw [← hs.lt_iff_lt, h3]
    simp
  rw [Prod.Lex.toLex_lt_toLex] at h2
  unfold eps
  by_cases h : f j < f i
  · have : ¬ (σ⁻¹ i < σ⁻¹ j) := by rw [h2]; simp only [not_or, not_and]; omega
    rw [ite_eq_right this]; simp [h]
  · have : (σ⁻¹ i < σ⁻¹ j) := by
      rw [h2]
      rcases lt_or_eq_of_le (not_lt.1 h) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hij⟩
    rw [ite_eq_left this]; simp [h]

lemma sum_box_succ {n k : ℕ} (F : (Fin (n + 1) → ℕ) → ℤ) :
    ∑ f ∈ box (n + 1) k, F f = ∑ a ∈ range k, ∑ g ∈ box n k, F (Fin.cons a g) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => (Fin.cons p.1 p.2 : Fin (n + 1) → ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_product, mem_range, mem_box] at hp
    rw [mem_box]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro p _ q _ h
    have := Fin.cons_injective2 h
    exact Prod.ext this.1 this.2
  · intro f hf
    rw [mem_box] at hf
    refine ⟨(f 0, Fin.tail f), ?_, Fin.cons_self_tail f⟩
    rw [mem_product, mem_range, mem_box]
    exact ⟨hf 0, fun i => hf _⟩
  · intro p _; rfl

lemma sum_isgn_add_two (n k : ℕ) :
    ∑ f ∈ box (n + 2) k, isgn f = k * ∑ f ∈ box n k, isgn f := by
  rw [sum_box_succ]
  simp_rw [sum_box_succ (n := n), isgn_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h1 : ∀ a b : ℕ, a ≠ b → eps a b = - eps b a := by
    intro a b h
    unfold eps
    rcases lt_or_gt_of_ne h with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  have h0 : ∀ a b : ℕ, eps a b * eps a b = 1 := by
    intro a b; unfold eps; split_ifs <;> rfl
  set S : ℕ → ℕ → ℤ := fun a b => ∑ g ∈ box n k,
    (∏ j, eps a (g j)) * ((∏ j, eps b (g j)) * isgn g) with hS
  have hsymm : ∀ a b, S a b = S b a := by
    intro a b; simp only [hS]; refine sum_congr rfl fun g _ => by ring
  have hdiag : ∀ a, S a a = ∑ g ∈ box n k, isgn g := by
    intro a; simp only [hS]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_assoc, ← prod_mul_distrib]
    simp [h0]
  have e : ∀ a b : ℕ, ∑ g ∈ box n k, eps a b * (∏ j, eps a (g j)) * ((∏ j, eps b (g j)) * isgn g)
      = eps a b * S a b := by
    intro a b; simp only [hS, mul_sum]; refine sum_congr rfl fun g _ => by ring
  simp_rw [e]
  have anti : ∑ a ∈ range k, ∑ b ∈ range k, (if a = b then 0 else eps a b * S a b) = 0 := by
    have : ∑ a ∈ range k, ∑ b ∈ range k, (if a = b then 0 else eps a b * S a b) =
        - ∑ a ∈ range k, ∑ b ∈ range k, (if a = b then 0 else eps a b * S a b) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      by_cases h : a = b
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), h1 b a (Ne.symm h), hsymm b a]; ring
    linarith
  have split : ∀ a ∈ range k, ∑ b ∈ range k, eps a b * S a b =
      (∑ b ∈ range k, (if a = b then 0 else eps a b * S a b)) + ∑ g ∈ box n k, isgn g := by
    intro a ha
    have : ∑ g ∈ box n k, isgn g = ∑ b ∈ range k, if a = b then eps a b * S a b else 0 := by
      rw [sum_ite_eq, ite_eq_left ha, hdiag]; simp [eps]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl split, sum_add_distrib, anti]
  simp

lemma sum_isgn (n k : ℕ) : ∑ f ∈ box n k, isgn f = (k : ℤ) ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have : box 0 k = {fun i => i.elim0} := by
      ext f; simp only [mem_box, mem_singleton]
      exact ⟨fun _ => by ext i; exact i.elim0, fun _ i => i.elim0⟩
    rw [this]; simp [isgn]
  | one =>
    have : ∀ f : Fin 1 → ℕ, isgn f = 1 := by
      intro f; unfold isgn; simp
    simp [this, card_box]
  | more n ih _ =>
    rw [sum_isgn_add_two, ih, show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, pow_succ]; ring

/-- `A_n^e` for a sign `e`. -/
noncomputable def A (n : ℕ) (e : ℤˣ) : Polynomial ℝ :=
  ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = e),
    Polynomial.X ^ (des w + 1)

/-- The values `k ^ n + e * k ^ ⌈n / 2⌉`. -/
def val (n : ℕ) (e : ℤˣ) (k : ℕ) : ℤ := (k : ℤ) ^ n + (e : ℤ) * (k : ℤ) ^ ((n + 1) / 2)

lemma sum_cnt {m : ℕ} (e : ℤˣ) (k : ℕ) :
    2 * ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin (m + 1)) => Equiv.Perm.sign w = e),
      (cnt m (fun i : Fin m => w i.succ < w i.castSucc) k : ℤ) = val (m + 1) e k := by
  have h1 : ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin (m + 1)) => Equiv.Perm.sign w = e),
      (cnt m (fun i : Fin m => w i.succ < w i.castSucc) k : ℤ) =
      ∑ f ∈ box (m + 1) k, if Equiv.Perm.sign (Tuple.sort f) = e then 1 else 0 := by
    simp_rw [← card_sort, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_ite_eq]
    simp
  have h2 : ∀ f : Fin (m + 1) → ℕ, (2 : ℤ) * (if Equiv.Perm.sign (Tuple.sort f) = e then 1 else 0) =
      1 + (e : ℤ) * isgn f := by
    intro f
    rw [← sign_sort]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort f)) with h | h <;>
    rcases Int.units_eq_one_or e with h' | h' <;> rw [h, h'] <;> decide
  rw [h1, mul_sum, sum_congr rfl fun f _ => h2 f, sum_add_distrib, ← mul_sum, sum_isgn, val]
  simp [card_box]

lemma gf (n : ℕ) (hn : 1 ≤ n) (e : ℤˣ) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (n + 1) * PowerSeries.mk (fun k => (val n e k : ℝ)) =
      ((2 * A n e : Polynomial ℝ) : PowerSeries ℝ) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : PowerSeries.mk (fun k => (val (m + 1) e k : ℝ)) =
      2 * ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin (m + 1)) => Equiv.Perm.sign w = e),
      PowerSeries.mk (fun k => (cnt m (fun i : Fin m => w i.succ < w i.castSucc) k : ℝ)) := by
    ext k
    rw [show (2 : PowerSeries ℝ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm, PowerSeries.coeff_C_mul, map_sum,
      PowerSeries.coeff_mk, ← sum_cnt]
    simp
  rw [h, mul_left_comm, mul_sum, A, Polynomial.coe_mul, ← Polynomial.coeToPowerSeries.ringHom_apply (φ := ∑ w ∈ _, _), map_sum]
  congr 1
  · exact (map_ofNat Polynomial.coeToPowerSeries.ringHom 2).symm
  · refine sum_congr rfl fun w _ => ?_
    rw [gf_cnt, des_eq]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]
    congr!

