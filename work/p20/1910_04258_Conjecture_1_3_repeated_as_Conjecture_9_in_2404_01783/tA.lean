import Mathlib

namespace Swarm

open Finset

/-- The number of descents of a permutation `w` of `n` letters: the number of positions `i` with a
next position `i + 1` such that `w (i + 1) < w i`. -/
def des {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i : Fin n => ∃ j : Fin n, (j : ℕ) = (i : ℕ) + 1 ∧ w j < w i).card

/-- The positive Eulerian polynomial `A_n^+(t)`: the sum of `t ^ (des w + 1)` over the even
permutations `w` of `n` letters. -/
noncomputable def APlus (n : ℕ) : Polynomial ℝ :=
  ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = 1),
    Polynomial.X ^ (des w + 1)

/-- The negative Eulerian polynomial `A_n^-(t)`: the sum of `t ^ (des w + 1)` over the odd
permutations `w` of `n` letters. -/
noncomputable def AMinus (n : ℕ) : Polynomial ℝ :=
  ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = -1),
    Polynomial.X ^ (des w + 1)

/-- Conjecture 1.3 of Fulman, Kim, Lee and Petersen, "On the joint distribution of descents and
signs of permutations" (arXiv:1910.04258): the polynomials `A_n^+(t)` and `A_n^-(t)` have only real
roots. That is, every complex root of `A_n^+` is real for `n ≥ 1`, and every complex root of
`A_n^-` is real for `n ≥ 2`. -/
def Statement : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, Polynomial.aeval z (APlus n) = 0 → z.im = 0) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ z : ℂ, Polynomial.aeval z (AMinus n) = 0 → z.im = 0)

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

/-! ### Part B: evaluation, reciprocity, divisibility -/

lemma hasSum_one_sub {φ : PowerSeries ℝ} {t s : ℝ}
    (h : HasSum (fun k => PowerSeries.coeff k φ * t ^ k) s) :
    HasSum (fun k => PowerSeries.coeff k ((1 - PowerSeries.X) * φ) * t ^ k) ((1 - t) * s) := by
  have h2 : HasSum (fun k => PowerSeries.coeff k (PowerSeries.X * φ) * t ^ k) (t * s) := by
    rw [← hasSum_nat_add_iff' 1]
    have := h.mul_left t
    simp only [PowerSeries.coeff_succ_X_mul, sum_range_one, PowerSeries.coeff_zero_X_mul, zero_mul,
      sub_zero]
    refine this.congr_fun ?_
    intro k; ring
  have := h.sub h2
  convert! this using 1
  · ext k; simp only [sub_mul, one_mul, map_sub]
  · ring

lemma eval_A {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {t s : ℝ}
    (h : HasSum (fun k => (val n e k : ℝ) * t ^ k) s) :
    (1 - t) ^ (n + 1) * s = 2 * (A n e).eval t := by
  have h1 : ∀ m : ℕ, HasSum (fun k => PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℝ) ^ m *
      PowerSeries.mk (fun k => (val n e k : ℝ))) * t ^ k) ((1 - t) ^ m * s) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have := hasSum_one_sub ih
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact this
  have h2 := h1 (n + 1)
  rw [gf n hn e] at h2
  have h3 : HasSum (fun k => PowerSeries.coeff k ((2 * A n e : Polynomial ℝ) : PowerSeries ℝ) * t ^ k)
      ((2 * A n e).eval t) := by
    rw [Polynomial.eval_eq_sum_range]
    simp only [Polynomial.coeff_coe]
    refine hasSum_sum_of_ne_finset_zero ?_
    intro k hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]
  rw [h2.unique h3]
  simp

/-- The sign of the reversal. -/
def rs (n : ℕ) : ℤˣ := Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))

lemma rs_mul (n : ℕ) : rs n * rs n = 1 := Int.units_mul_self _

lemma des_rev {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) : des (w * Fin.revPerm) + des w = m := by
  rw [des_eq, des_eq]
  have h1 : (univ.filter fun i : Fin m => (w * Fin.revPerm : Equiv.Perm (Fin (m + 1))) i.succ < (w * Fin.revPerm : Equiv.Perm (Fin (m + 1))) i.castSucc).card
      = (univ.filter fun i : Fin m => ¬ w i.succ < w i.castSucc).card := by
    refine card_bij (fun i _ => i.rev) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      have := hi.2
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc] at this
      exact this.not_gt
    · intro i _ j _ h
      exact Fin.rev_injective h
    · intro i hi
      rw [mem_filter] at hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
      refine lt_of_le_of_ne (not_lt.1 hi.2) ?_
      intro h
      exact absurd (w.injective h) (Fin.castSucc_lt_succ).ne
  rw [h1, add_comm, card_filter_add_card_filter_not]
  simp

lemma sum_rev {M : Type*} [AddCommMonoid M] (n : ℕ) (e : ℤˣ) (F : Equiv.Perm (Fin n) → M) :
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = e), F w =
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = e * rs n),
      F (w * Fin.revPerm) := by
  have hr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext i; simp
  symm
  refine sum_bij (fun w _ => w * Fin.revPerm) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [Equiv.Perm.sign_mul, hw.2]
    change e * rs n * rs n = e
    rw [mul_assoc, rs_mul, mul_one]
  · intro w _ v _ h; exact mul_right_cancel h
  · intro w hw
    rw [mem_filter] at hw
    refine ⟨w * Fin.revPerm, ?_, by rw [mul_assoc, hr, mul_one]⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [Equiv.Perm.sign_mul, hw.2]; rfl
  · intro w _; rfl

lemma eval_rev {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {t : ℝ} (ht : t ≠ 0) :
    (A n e).eval t = t ^ (n + 1) * (A n (e * rs n)).eval t⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold A
  rw [sum_rev, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  have h := des_rev w
  have e1 : m + 1 + 1 = (des (w * Fin.revPerm) + 1) + (des w + 1) := by omega
  rw [e1, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

lemma coeff_rev {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {k : ℕ} (hk : k ≤ n + 1) :
    (A n e).coeff k = (A n (e * rs n)).coeff (n + 1 - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold A
  rw [sum_rev, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun w _ => ?_
  have h := des_rev w
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  congr 1
  rw [eq_iff_iff]
  omega

lemma coeff_big {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {k : ℕ} (hk : n + 1 < k) :
    (A n e).coeff k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold A
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun w _ => ?_
  have h := des_rev w
  rw [Polynomial.coeff_X_pow, ite_eq_right]
  omega

/-- First index with a nonzero value. -/
def st (e : ℤˣ) : ℕ := if e = 1 then 1 else 2

lemma st_cases (e : ℤˣ) : (e = 1 ∧ st e = 1) ∨ (e = -1 ∧ st e = 2) := by
  rcases Int.units_eq_one_or e with h | h <;> subst h
  · left; decide
  · right; decide

lemma coeff_small {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {k : ℕ} (hk : k < st e) :
    (A n e).coeff k = 0 := by
  have h1 : (PowerSeries.X : PowerSeries ℝ) ^ (st e) ∣ ((2 * A n e : Polynomial ℝ) : PowerSeries ℝ) := by
    rw [← gf n hn e]
    refine Dvd.dvd.mul_left ?_ _
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    have h0 : n ≠ 0 := by omega
    have h0' : (n + 1) / 2 ≠ 0 := by omega
    rw [PowerSeries.coeff_mk]
    rcases st_cases e with ⟨he, hs⟩ | ⟨he, hs⟩
    · have : i = 0 := by omega
      subst this; simp [val, h0, h0']
    · rw [hs] at hi
      interval_cases i
      · simp [val, h0, h0']
      · simp [val, he]
  rw [PowerSeries.X_pow_dvd_iff] at h1
  have := h1 k hk
  rw [Polynomial.coeff_coe, show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
    Polynomial.coeff_C_mul] at this
  linarith

lemma natDegree_A {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) :
    (A n e).natDegree ≤ n + 1 - st (e * rs n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases h : k ≤ n + 1
  · rw [coeff_rev hn e h]
    refine coeff_small hn _ ?_
    rcases st_cases (e * rs n) with h | h <;> omega
  · exact coeff_big hn e (by omega)

lemma X_pow_dvd_A {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) : (Polynomial.X : Polynomial ℝ) ^ st e ∣ A n e := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  exact coeff_small hn e hd

/-! ### Part C: counting roots -/

lemma real_of_card {P : Polynomial ℝ} (hP : P ≠ 0) (hc : P.natDegree ≤ P.roots.card + 1)
    {z : ℂ} (hz : Polynomial.aeval z P = 0) : z.im = 0 := by
  obtain ⟨Q, hQ⟩ := Polynomial.prod_multiset_X_sub_C_dvd P
  set R := (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod with hR
  have hRd : R.natDegree = P.roots.card := Polynomial.natDegree_multiset_prod_X_sub_C_eq_card _
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hP (by rw [hQ, mul_zero])
  have hR0 : R ≠ 0 := by intro h; exact hP (by rw [hQ, h, zero_mul])
  have hd : Q.natDegree ≤ 1 := by
    have : P.natDegree = R.natDegree + Q.natDegree := by
      conv_lhs => rw [hQ]
      exact Polynomial.natDegree_mul hR0 hQ0
    omega
  rw [hQ, map_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · rw [hR, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at hz
    obtain ⟨a, _, ha⟩ := hz
    simp only [Function.comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at ha
    have : z = (a : ℂ) := sub_eq_zero.1 ha
    rw [this]; exact Complex.ofReal_im a
  · rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd] at hz hQ0
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hz
    have him := congrArg Complex.im hz
    have hre := congrArg Complex.re hz
    simp at him hre
    rcases him with h | h
    · exfalso; apply hQ0
      rw [h] at hre ⊢
      have : Q.coeff 0 = 0 := by simpa using hre
      rw [this]; simp
    · exact h

lemma exists_roots (P : Polynomial ℝ) (q : ℕ → ℝ) (s : ℕ) : ∀ h, s ≤ h →
    (∀ j, s ≤ j → j < h → q j < q (j + 1)) →
    (∀ j, s ≤ j → j ≤ h → 0 < (-1 : ℝ) ^ j * P.eval (-q j)) →
    ∃ F : Finset ℝ, F.card = h - s ∧ ∀ r ∈ F, P.eval r = 0 ∧ -q h < r ∧ r < -q s := by
  intro h hsh
  induction h, hsh using Nat.le_induction with
  | base => intro _ _; exact ⟨∅, by simp, by simp⟩
  | succ h hsh ih =>
    intro hq hs
    obtain ⟨F, hF, hr⟩ := ih (fun j h1 h2 => hq j h1 (by omega)) (fun j h1 h2 => hs j h1 (by omega))
    have hlt := hq h hsh (by omega)
    have s1 := hs h hsh (by omega)
    have s2 := hs (h + 1) (by omega) le_rfl
    have hsle : q s ≤ q h := by
      have : ∀ m, s ≤ m → m ≤ h → q s ≤ q m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ m hm ihm => intro h'; exact (ihm (by omega)).trans (hq m hm (by omega)).le
      exact this h hsh le_rfl
    have hcont : ContinuousOn (fun x => (-1 : ℝ) ^ h * P.eval x) (Set.Icc (-q (h + 1)) (-q h)) :=
      (continuous_const.mul P.continuous).continuousOn
    have hz : (0 : ℝ) ∈ Set.Ioo ((-1 : ℝ) ^ h * P.eval (-q (h + 1))) ((-1 : ℝ) ^ h * P.eval (-q h)) := by
      refine ⟨?_, s1⟩
      rw [pow_succ] at s2; linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by linarith) hcont hz
    have hx0' : P.eval x = 0 := by
      rcases mul_eq_zero.1 hx0 with h' | h'
      · exact absurd h' (pow_ne_zero _ (by norm_num))
      · exact h'
    have hnot : x ∉ F := by
      intro hmem; have := (hr x hmem).2.1; linarith [hx.2]
    refine ⟨insert x F, by rw [card_insert_of_notMem hnot, hF]; omega, ?_⟩
    intro r hrm
    rcases mem_insert.1 hrm with rfl | hrm
    · exact ⟨hx0', hx.1, by linarith [hx.2]⟩
    · obtain ⟨a, b, c⟩ := hr r hrm
      exact ⟨a, by linarith, c⟩

lemma real_of_signs {n : ℕ} (hn : 3 ≤ n) (q : ℕ → ℝ)
    (hq0 : ∀ j, 1 ≤ j → j ≤ (n + 1) / 2 → 0 < q j ∧ q j < 1)
    (hq : ∀ j, 1 ≤ j → j < (n + 1) / 2 → q j < q (j + 1))
    (hs : ∀ e : ℤˣ, ∀ j, st e ≤ j → j ≤ (n + 1) / 2 → 0 < (-1 : ℝ) ^ j * (A n e).eval (-q j))
    (e : ℤˣ) {z : ℂ} (hz : Polynomial.aeval z (A n e) = 0) : z.im = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hst : ∀ e, 1 ≤ st e ∧ st e ≤ 2 := by
    intro e; rcases st_cases e with h | h <;> omega
  have hP : ∀ e, A n e ≠ 0 := by
    intro e h0
    have := hs e ((n + 1) / 2) (by have := hst e; omega) le_rfl
    rw [h0] at this; simp at this
  have hR : ∀ e, ∃ F : Finset ℝ, F.card = (n + 1) / 2 - st e ∧
      ∀ r ∈ F, (A n e).eval r = 0 ∧ -1 < r ∧ r < 0 := by
    intro e
    have h1 := hst e
    obtain ⟨F, hF, hr⟩ := exists_roots (A n e) q (st e) ((n + 1) / 2) (by omega)
      (fun j a b => hq j (by omega) b) (hs e)
    refine ⟨F, hF, fun r hrm => ?_⟩
    obtain ⟨a, b, c⟩ := hr r hrm
    have := hq0 ((n + 1) / 2) (by omega) le_rfl
    have := hq0 (st e) (by omega) (by omega)
    exact ⟨a, by linarith, by linarith⟩
  obtain ⟨F1, c1, r1⟩ := hR e
  obtain ⟨F2, c2, r2⟩ := hR (e * rs n)
  refine real_of_card (hP e) ?_ hz
  set F3 := F2.image (fun x => x⁻¹) with hF3
  have c3 : F3.card = (n + 1) / 2 - st (e * rs n) := by
    rw [hF3, card_image_of_injective _ inv_injective, c2]
  have r3 : ∀ r ∈ F3, (A n e).eval r = 0 ∧ r < -1 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
    obtain ⟨a, b, c⟩ := r2 x hx
    constructor
    · rw [eval_rev hn1 e (inv_ne_zero c.ne), inv_inv, a, mul_zero]
    · rw [inv_lt_of_neg c (by norm_num)]; norm_num; exact b
  have hdis : Disjoint F1 F3 := by
    rw [Finset.disjoint_left]; intro x h1 h3
    linarith [(r1 x h1).2.1, (r3 x h3).2]
  set F := F1 ∪ F3 with hF
  have hFr : ∀ r ∈ F, (A n e).eval r = 0 ∧ r < 0 := by
    intro r hr
    rcases mem_union.1 hr with h | h
    · exact ⟨(r1 r h).1, (r1 r h).2.2⟩
    · exact ⟨(r3 r h).1, by linarith [(r3 r h).2]⟩
  have hle : Multiset.replicate (st e) (0 : ℝ) + F.val ≤ (A n e).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_add, Multiset.count_replicate]
    by_cases ha : 0 = a
    · subst ha
      have : Multiset.count (0 : ℝ) F.val = 0 :=
        Multiset.count_eq_zero_of_notMem (fun h => by have := (hFr 0 h).2; linarith)
      rw [this, ite_eq_left rfl, Polynomial.count_roots, add_zero,
        Polynomial.le_rootMultiplicity_iff (hP e)]
      simpa using X_pow_dvd_A hn1 e
    · rw [ite_eq_right ha, zero_add]
      by_cases hm : a ∈ F
      · rw [Multiset.count_eq_one_of_mem F.nodup hm, Multiset.one_le_count_iff_mem,
          Polynomial.mem_roots (hP e)]
        exact (hFr a hm).1
      · rw [Multiset.count_eq_zero_of_notMem hm]; exact Nat.zero_le _
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_add, Multiset.card_replicate, Finset.card_val, hF, card_union_of_disjoint hdis,
    c1, c3] at hcard
  have hd := natDegree_A hn1 e
  have h1 := hst e
  have h2 := hst (e * rs n)
  omega

end Swarm
