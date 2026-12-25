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
  have e2 : t ^ (des w + 1) * t⁻¹ ^ (des w + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ht, one_pow]
  calc t ^ (des (w * Fin.revPerm) + 1)
      = t ^ (des (w * Fin.revPerm) + 1) * (t ^ (des w + 1) * t⁻¹ ^ (des w + 1)) := by
        rw [e2, mul_one]
    _ = t ^ ((des (w * Fin.revPerm) + 1) + (des w + 1)) * t⁻¹ ^ (des w + 1) := by
        rw [pow_add t (des (w * Fin.revPerm) + 1) (des w + 1), mul_assoc]
    _ = _ := by rw [← e1]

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

/-! ### Part D: signs for small `n`, by integer arithmetic -/

/-- Coefficients of `(1 - X) * f`. -/
def dif : ℤ → List ℤ → List ℤ
  | _, [] => []
  | p, x :: l => (x - p) :: dif x l

/-- Iterated `dif`. -/
def difs : ℕ → List ℤ → List ℤ
  | 0, l => l
  | m + 1, l => dif 0 (difs m l)

/-- Homogeneous evaluation `∑ c_k (-a)^k b^(len-1-k)`; returns the value and `b ^ len`. -/
def ev (a b : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: l => let r := ev a b l; (c * r.2 - a * r.1, b * r.2)

/-- List of the coefficients of `2 A_n^e`. -/
def cf (n : ℕ) (e : ℤˣ) : List ℤ := difs (n + 1) ((List.range (n + 1)).map (val n e))

lemma dif_length (p : ℤ) (l : List ℤ) : (dif p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => simp [dif, ih]

lemma difs_length (m : ℕ) (l : List ℤ) : (difs m l).length = l.length := by
  induction m with
  | zero => rfl
  | succ m ih => rw [difs, dif_length, ih]

lemma dif_get (p : ℤ) (l : List ℤ) (k : ℕ) (hk : k < l.length) :
    (dif p l).getD k 0 = l.getD k 0 - (if k = 0 then p else l.getD (k - 1) 0) := by
  induction l generalizing p k with
  | nil => simp at hk
  | cons x l ih =>
    rcases k with _ | k
    · simp [dif]
    · have hk' : k < l.length := by simpa using hk
      simp only [dif, List.getD_cons_succ]
      rw [ih x k hk']
      rcases k with _ | k <;> simp

lemma difs_get (m : ℕ) (l : List ℤ) (φ : PowerSeries ℝ)
    (h : ∀ k < l.length, ((l.getD k 0 : ℤ) : ℝ) = PowerSeries.coeff k φ) :
    ∀ k < l.length, (((difs m l).getD k 0 : ℤ) : ℝ) =
      PowerSeries.coeff k ((1 - PowerSeries.X) ^ m * φ) := by
  induction m with
  | zero => simpa [difs] using h
  | succ m ih =>
    intro k hk
    rw [difs, dif_get _ _ _ (by rwa [difs_length]), pow_succ', mul_assoc, sub_mul, one_mul, map_sub]
    push_cast
    rw [ih k hk]
    rcases k with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
        ih k (by omega)]

lemma cf_coeff {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {k : ℕ} (hk : k < n + 1) :
    (((cf n e).getD k 0 : ℤ) : ℝ) = (2 * A n e).coeff k := by
  have := difs_get (n + 1) ((List.range (n + 1)).map (val n e))
    (PowerSeries.mk (fun k => (val n e k : ℝ))) (by
      intro k hk
      have hk' : k < n + 1 := by simpa using hk
      rw [PowerSeries.coeff_mk, List.getD_eq_getElem _ _ hk]
      simp) k (by simpa using hk)
  rw [gf n hn e, Polynomial.coeff_coe] at this
  exact this

lemma ev_spec (a b : ℤ) (hb : 0 < b) (l : List ℤ) :
    (ev a b l).2 = b ^ l.length ∧
    ((ev a b l).1 : ℝ) * b = (b : ℝ) ^ l.length *
      ∑ k ∈ range l.length, ((l.getD k 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ k := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  induction l with
  | nil => simp [ev]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp only [ev, h1, List.length_cons, pow_succ']; , ?_⟩
    simp only [ev, h1, List.length_cons]
    rw [sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    have : ∑ k ∈ range l.length, ((l.getD k 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ (k + 1) =
        -((a : ℝ) / b) * ∑ k ∈ range l.length, ((l.getD k 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ k := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
    rw [this]
    push_cast
    rw [sub_mul, mul_assoc (a : ℝ), h2, pow_succ]
    field_simp
    ring

lemma ev_sign {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) (a b : ℤ) (hb : 0 < b) (j : ℕ)
    (h : 0 < (-1) ^ j * (ev a b (cf n e)).1) :
    0 < (-1 : ℝ) ^ j * (A n e).eval (-((a : ℝ) / b)) := by
  have hl : (cf n e).length = n + 1 := by unfold cf; rw [difs_length]; simp
  have hd : (2 * A n e).natDegree < n + 1 := by
    have h1 := natDegree_A hn e
    have h2 : (2 * A n e).natDegree ≤ (A n e).natDegree := by
      rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
      exact Polynomial.natDegree_C_mul_le _ _
    rcases st_cases (e * rs n) with h | h <;> omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := (ev_spec a b hb (cf n e)).2
  rw [hl, sum_congr rfl (fun k hk => by rw [cf_coeff hn e (mem_range.1 hk)]),
    ← Polynomial.eval_eq_sum_range' hd] at h1
  have h2 : (0 : ℝ) < (-1) ^ j * (ev a b (cf n e)).1 := by exact_mod_cast h
  have h3 : 0 < ((-1 : ℝ) ^ j * (ev a b (cf n e)).1) * b := mul_pos h2 hb'
  rw [mul_assoc, h1, Polynomial.eval_mul] at h3
  have h4 : (0 : ℝ) < (b : ℝ) ^ (n + 1) := by positivity
  have h5 : 0 < (b : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ j * (A n e).eval (-((a : ℝ) / b))) := by
    have e2 : Polynomial.eval (-((a : ℝ) / b)) (2 : Polynomial ℝ) = 2 := by simp
    rw [e2] at h3
    nlinarith [h3]
  exact (mul_pos_iff_of_pos_left h4).1 h5

/-- The finite check for one `n` and a list of points `a / b`. -/
def chk (n : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  l.length = (n + 1) / 2 &&
  (l.all fun p => decide (0 < p.1 ∧ p.1 < p.2)) &&
  ((List.range ((n + 1) / 2 - 1)).all fun i =>
    decide ((l.getD i (0, 1)).1 * (l.getD (i + 1) (0, 1)).2 < (l.getD (i + 1) (0, 1)).1 * (l.getD i (0, 1)).2)) &&
  (let c := cf n 1
   (List.range ((n + 1) / 2)).all fun i =>
    decide (0 < (-1 : ℤ) ^ (i + 1) * (ev (l.getD i (0, 1)).1 (l.getD i (0, 1)).2 c).1)) &&
  (let c := cf n (-1)
   (List.range ((n + 1) / 2)).all fun i =>
    decide (i = 0 ∨ 0 < (-1 : ℤ) ^ (i + 1) * (ev (l.getD i (0, 1)).1 (l.getD i (0, 1)).2 c).1))

lemma real_of_chk {n : ℕ} (hn : 3 ≤ n) (l : List (ℕ × ℕ)) (h : chk n l = true)
    (e : ℤˣ) {z : ℂ} (hz : Polynomial.aeval z (A n e) = 0) : z.im = 0 := by
  unfold chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp : ∀ i, i < (n + 1) / 2 → 0 < (l.getD i (0, 1)).1 ∧ (l.getD i (0, 1)).1 < (l.getD i (0, 1)).2 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h2 _ (List.getElem_mem _)
  refine real_of_signs hn (fun j => ((l.getD (j - 1) (0, 1)).1 : ℝ) / ((l.getD (j - 1) (0, 1)).2 : ℝ))
    ?_ ?_ ?_ e hz
  · intro j h1 h2
    obtain ⟨a, b⟩ := hp (j - 1) (by omega)
    have a' : (0 : ℝ) < (l.getD (j - 1) (0, 1)).1 := by exact_mod_cast a
    have b' : ((l.getD (j - 1) (0, 1)).1 : ℝ) < (l.getD (j - 1) (0, 1)).2 := by exact_mod_cast b
    exact ⟨div_pos a' (a'.trans b'), (div_lt_one (a'.trans b')).2 b'⟩
  · intro j hj1 hj2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have a := hp i (by omega)
    have b := hp (i + 1) (by omega)
    have c := h3 i (by omega)
    simp only [Nat.add_sub_cancel]
    rw [div_lt_div_iff₀ (by exact_mod_cast a.1.trans a.2) (by exact_mod_cast b.1.trans b.2)]
    exact_mod_cast c
  · intro e j hj1 hj2
    have hs : 1 ≤ st e := by rcases st_cases e with h | h <;> omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have a := hp i (by omega)
    simp only [Nat.add_sub_cancel]
    have := ev_sign (n := n) (by omega) e ((l.getD i (0, 1)).1 : ℤ) ((l.getD i (0, 1)).2 : ℤ)
      (by exact_mod_cast a.1.trans a.2) (i + 1) (by
        rcases st_cases e with ⟨he, hs⟩ | ⟨he, hs⟩
        · rw [he]; exact h4 i (by omega)
        · rw [he]
          rcases h5 i (by omega) with h | h
          · omega
          · exact h)
    simpa only [Int.cast_natCast] using this

/-! ### Part E: the power series near `t = 0` -/

lemma exp_up {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 + x ≤ Real.exp (x - x ^ 2 / 4) := by
  have hy : 0 ≤ x - x ^ 2 / 4 := by nlinarith
  refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hy)
  have : (1 : ℝ) / 2 ≤ (1 - x / 4) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]

lemma exp_dn {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 - x ≤ Real.exp (-x - x ^ 2 / 2) := by
  rcases h1.lt_or_eq with h1 | h1
  · have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; exact h1)
    have h2 := sum_le_hasSum (range 2) (fun i _ => by positivity) h
    norm_num [sum_range_succ] at h2
    rw [← Real.log_le_iff_le_exp (by linarith)]
    linarith
  · subst h1; simp only [sub_self]; exact (Real.exp_pos _).le

lemma sm (n : ℕ) (e : ℤˣ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Summable (fun k : ℕ => (val n e k : ℝ) * (-q) ^ k) := by
  have h : ‖-q‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg h0.le]; exact h1
  have a := summable_pow_mul_geometric_of_norm_lt_one n h
  have b := (summable_pow_mul_geometric_of_norm_lt_one ((n + 1) / 2) h).mul_left ((e : ℤ) : ℝ)
  refine (a.add b).congr ?_
  intro k
  simp only [val]; push_cast; ring

/-- Transfer of the sign of the series to the polynomial. -/
lemma sign_transfer {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (σ : ℝ)
    (h : 0 < σ * ∑' k : ℕ, (val n e k : ℝ) * (-q) ^ k) : 0 < σ * (A n e).eval (-q) := by
  have h2 := eval_A hn e (sm n e h0 h1).hasSum
  have h3 : 0 < (1 - -q) ^ (n + 1) := pow_pos (by linarith) _
  have h4 := mul_pos h3 h
  have h5 : (1 - -q) ^ (n + 1) * (σ * ∑' k : ℕ, (val n e k : ℝ) * (-q) ^ k) =
      2 * (σ * (A n e).eval (-q)) := by
    rw [mul_left_comm, h2]; ring
  rw [h5] at h4
  linarith

lemma val_le {n : ℕ} (hn : 50 ≤ n) (e : ℤˣ) {k : ℕ} (hk : 2 ≤ k) :
    |(val n e k : ℝ) - (k : ℝ) ^ n| ≤ 1 / 100 * (k : ℝ) ^ n := by
  have h1 : (val n e k : ℝ) - (k : ℝ) ^ n = ((e : ℤ) : ℝ) * (k : ℝ) ^ ((n + 1) / 2) := by
    simp only [val]; push_cast; ring
  have h2 : |((e : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or e with h | h <;> simp [h]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [h1, abs_mul, h2, one_mul, abs_of_nonneg (by positivity)]
  have e1 : (k : ℝ) ^ n = (k : ℝ) ^ ((n + 1) / 2) * (k : ℝ) ^ (n / 2) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (100 : ℝ) ≤ (k : ℝ) ^ (n / 2) := by
    calc (100 : ℝ) ≤ 2 ^ 25 := by norm_num
      _ ≤ (k : ℝ) ^ 25 := by gcongr
      _ ≤ (k : ℝ) ^ (n / 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have : (0 : ℝ) ≤ (k : ℝ) ^ ((n + 1) / 2) := by positivity
  rw [e1]
  nlinarith

lemma val_abs {n : ℕ} (hn : 50 ≤ n) (e : ℤˣ) {k : ℕ} (hk : 2 ≤ k) :
    |(val n e k : ℝ)| ≤ 101 / 100 * (k : ℝ) ^ n := by
  have h := abs_le.1 (val_le hn e hk)
  have : (0 : ℝ) ≤ (k : ℝ) ^ n := by positivity
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

lemma exp_neg_one_le : Real.exp (-1) ≤ 368 / 1000 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := Real.exp_one_gt_d9
  norm_num at this ⊢; linarith

lemma exp_neg_two_le : Real.exp (-2) ≤ 136 / 1000 := by
  have h : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [h]
  have := exp_neg_one_le
  have := Real.exp_pos (-1)
  nlinarith

lemma zone1 {n j : ℕ} (hn : 50 ≤ n) (hj : 1 ≤ j) (hjn : 4 * j ^ 2 ≤ n) (e : ℤˣ) (hje : st e ≤ j) :
    0 < (-1 : ℝ) ^ j * ∑' k : ℕ, (val n e k : ℝ) * (-Real.exp (-((n : ℝ) / j))) ^ k := by
  set q := Real.exp (-((n : ℝ) / j)) with hq
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjn' : 4 * (j : ℝ) ^ 2 ≤ n := by exact_mod_cast hjn
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; have := div_pos hn0 hj0; linarith
  set a : ℕ → ℝ := fun i => (i : ℝ) ^ n * q ^ i with ha
  have a0 : ∀ i, 0 ≤ a i := fun i => by simp only [ha]; positivity
  have hqn : q = Real.exp (-(1 / j)) ^ n := by
    rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  have hx0 : (0 : ℝ) ≤ 1 / j := by positivity
  have hx1 : (1 : ℝ) / j ≤ 1 := by rw [div_le_one hj0]; exact hj1
  -- ratio upwards
  have up : ∀ i, j ≤ i → a (i + 1) ≤ 368 / 1000 * a i := by
    intro i hi
    have hi' : (j : ℝ) ≤ i := by exact_mod_cast hi
    have hi0 : (0 : ℝ) < i := lt_of_lt_of_le hj0 hi'
    have h1 : ((i : ℝ) + 1) * Real.exp (-(1 / j)) ≤ i * Real.exp (-(1 / (4 * j ^ 2))) := by
      have h2 : (i : ℝ) + 1 ≤ i * (1 + 1 / j) := by
        have : (1 : ℝ) ≤ i / j := by rw [le_div_iff₀ hj0]; linarith
        have e3 : (i : ℝ) * (1 + 1 / j) = i + i / j := by ring
        rw [e3]; linarith
      calc ((i : ℝ) + 1) * Real.exp (-(1 / j)) ≤ (i * Real.exp (1 / j - (1 / j) ^ 2 / 4)) * Real.exp (-(1 / j)) := by
            refine mul_le_mul_of_nonneg_right (h2.trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (exp_up hx0 hx1) hi0.le
        _ = i * Real.exp (-(1 / (4 * j ^ 2))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    have h3 : Real.exp (-(1 / (4 * (j : ℝ) ^ 2))) ^ n ≤ 368 / 1000 := by
      refine le_trans ?_ exp_neg_one_le
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have : (1 : ℝ) ≤ n * (1 / (4 * (j : ℝ) ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h1 n
    rw [mul_pow, mul_pow, ← hqn] at h4
    simp only [ha]
    push_cast
    calc ((i : ℝ) + 1) ^ n * q ^ (i + 1) = (((i : ℝ) + 1) ^ n * q) * q ^ i := by ring
      _ ≤ ((i : ℝ) ^ n * Real.exp (-(1 / (4 * (j : ℝ) ^ 2))) ^ n) * q ^ i := by gcongr
      _ ≤ ((i : ℝ) ^ n * (368 / 1000)) * q ^ i := by gcongr
      _ = 368 / 1000 * ((i : ℝ) ^ n * q ^ i) := by ring
  -- ratio downwards
  have dn : ∀ i, i + 1 ≤ j → a i ≤ 136 / 1000 * a (i + 1) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have h1 : (i : ℝ) ≤ ((i + 1) * Real.exp (-(1 / (2 * j ^ 2)))) * Real.exp (-(1 / j)) := by
      have h2 : (i : ℝ) ≤ (i + 1) * (1 - 1 / j) := by
        have : ((i : ℝ) + 1) / j ≤ 1 := by rw [div_le_one hj0]; linarith
        have e3 : ((i : ℝ) + 1) * (1 - 1 / j) = i + 1 - (i + 1) / j := by ring
        rw [e3]; linarith
      calc (i : ℝ) ≤ (i + 1) * Real.exp (-(1 / j) - (1 / j) ^ 2 / 2) := by
            refine h2.trans ?_
            exact mul_le_mul_of_nonneg_left (exp_dn hx0 hx1) (by linarith)
        _ = _ := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    have h3 : Real.exp (-(1 / (2 * (j : ℝ) ^ 2))) ^ n ≤ 136 / 1000 := by
      refine le_trans ?_ exp_neg_two_le
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have : (2 : ℝ) ≤ n * (1 / (2 * (j : ℝ) ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have h4 := pow_le_pow_left₀ hi0 h1 n
    rw [mul_pow, mul_pow, ← hqn] at h4
    simp only [ha]
    push_cast
    calc (i : ℝ) ^ n * q ^ i ≤ (((i : ℝ) + 1) ^ n * Real.exp (-(1 / (2 * (j : ℝ) ^ 2))) ^ n * q) * q ^ i := by gcongr
      _ ≤ (((i : ℝ) + 1) ^ n * (136 / 1000) * q) * q ^ i := by gcongr
      _ = 136 / 1000 * (((i : ℝ) + 1) ^ n * q ^ (i + 1)) := by ring
  have haj : 0 < a j := by simp only [ha]; positivity
  set b : ℕ → ℝ := fun k => (val n e k : ℝ) * (-q) ^ k with hb
  have habs : ∀ k, |b k| = |(val n e k : ℝ)| * q ^ k := by
    intro k; simp only [hb]; rw [abs_mul, abs_pow, abs_neg, abs_of_pos q0]
  have b2 : ∀ k, 2 ≤ k → |b k| ≤ 101 / 100 * a k := by
    intro k hk
    rw [habs]
    have := mul_le_mul_of_nonneg_right (val_abs hn e hk) (pow_pos q0 k).le
    simp only [ha]; linarith
  have b0 : b 0 = 0 := by
    have h0 : n ≠ 0 := by omega
    have h0' : (n + 1) / 2 ≠ 0 := by omega
    simp [hb, val, h0, h0']
  have b1 : |b 1| ≤ 2 * a 1 := by
    rw [habs]; simp only [ha, val]
    rcases Int.units_eq_one_or e with h | h <;> simp [h] <;> nlinarith
  -- lower part
  have low : |∑ k ∈ range j, b k| ≤ 35 / 100 * a j := by
    have key : ∀ m, 2 ≤ m → m ≤ j → |∑ k ∈ range m, b k| ≤ 35 / 100 * a m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro h
        rw [sum_range_succ, sum_range_one, b0, zero_add]
        have := dn 1 (by omega)
        have := a0 2
        norm_num at *; linarith
      | succ m hm ih =>
        intro h
        rw [sum_range_succ]
        have h1 := ih (by omega)
        have h2 := b2 m hm
        have h3 := dn m h
        have h4 := a0 (m + 1)
        refine (abs_add_le _ _).trans ?_
        linarith
    rcases Nat.lt_or_ge j 2 with h | h
    · have : j = 1 := by omega
      rw [this, sum_range_one, b0, abs_zero]
      have := a0 1; positivity
    · exact key j h le_rfl
  -- upper part
  have geo : ∀ s, a (j + 1 + s) ≤ 368 / 1000 * a j * (368 / 1000) ^ s := by
    intro s
    induction s with
    | zero => simpa using up j le_rfl
    | succ s ih =>
      have := up (j + 1 + s) (by omega)
      rw [pow_succ]
      have e1 : j + 1 + (s + 1) = j + 1 + s + 1 := by ring
      rw [e1]; linarith
  have hsum : Summable b := sm n e q0 q1
  have hi : |∑' s, b (s + (j + 1))| ≤ 60 / 100 * a j := by
    have hg : HasSum (fun s : ℕ => 101 / 100 * (368 / 1000 * a j) * (368 / 1000 : ℝ) ^ s)
        (101 / 100 * (368 / 1000 * a j) * (1 - 368 / 1000)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have := tsum_of_norm_bounded hg (f := fun s => b (s + (j + 1))) (by
      intro s
      rw [Real.norm_eq_abs, add_comm s]
      refine (b2 _ (by omega)).trans ?_
      have := geo s; linarith)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    norm_num; linarith
  have main : 98 / 100 * a j ≤ (-1 : ℝ) ^ j * b j := by
    have e1 : (-1 : ℝ) ^ j * b j = (val n e j : ℝ) * q ^ j := by
      simp only [hb]; rw [neg_pow q j]
      have : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
      calc _ = ((-1 : ℝ) ^ j * (-1) ^ j) * ((val n e j : ℝ) * q ^ j) := by ring
        _ = _ := by rw [this, one_mul]
    rw [e1]
    have hv : 98 / 100 * (j : ℝ) ^ n ≤ (val n e j : ℝ) := by
      rcases Nat.lt_or_ge j 2 with h | h
      · have hj1 : j = 1 := by omega
        rcases st_cases e with h' | h'
        · subst hj1; simp [val, h'.1]; norm_num
        · omega
      · have := (abs_le.1 (val_le hn e h)).1
        have : (0 : ℝ) ≤ (j : ℝ) ^ n := by positivity
        linarith
    have := mul_le_mul_of_nonneg_right hv (pow_pos q0 j).le
    simp only [ha]; linarith
  rw [← hsum.sum_add_tsum_nat_add (j + 1), sum_range_succ]
  have s1 : ∀ x : ℝ, -|x| ≤ (-1 : ℝ) ^ j * x := by
    intro x
    have : |(-1 : ℝ) ^ j * x| = |x| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← this]; exact neg_abs_le _
  have t1 := s1 (∑ k ∈ range j, b k)
  have t2 := s1 (∑' s, b (s + (j + 1)))
  have : (-1 : ℝ) ^ j * (∑ k ∈ range j, b k + b j + ∑' s, b (s + (j + 1))) =
    (-1 : ℝ) ^ j * (∑ k ∈ range j, b k) + (-1 : ℝ) ^ j * b j +
      (-1 : ℝ) ^ j * (∑' s, b (s + (j + 1))) := by ring
  rw [this]; linarith

/-! ### Part F: the expansion over the poles -/

lemma hasSum_tel : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1) * (n + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have h : ∀ N : ℕ, ∑ n ∈ range N, (1 : ℝ) / ((n + 1) * (n + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  simp_rw [h]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

open Complex in
/-- Lipschitz summation at `z = 1/2 + i u / (2 π)`. -/
lemma lipschitz {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    ∑' m : ℤ, 1 / ((u : ℂ) - I * Real.pi * (2 * m + 1)) ^ (k + 1) =
      ((1 / (k.factorial : ℝ) * ∑' i : ℕ, (i : ℝ) ^ k * (-Real.exp (-u)) ^ i : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let z : UpperHalfPlane := ⟨1 / 2 + I * (u / (2 * Real.pi) : ℝ), by
    have : 0 < u / (2 * Real.pi) := by positivity
    rw [Complex.add_im, Complex.I_mul_im, Complex.ofReal_re]
    norm_num
    exact this⟩
  have hz : (z : ℂ) = 1 / 2 + I * (u / (2 * Real.pi) : ℝ) := rfl
  have h := EisensteinSeries.qExpansion_identity hk z
  have e1 : cexp (2 * Real.pi * I * z) = ((-Real.exp (-u) : ℝ) : ℂ) := by
    have : (2 * Real.pi * I * z : ℂ) = Real.pi * I + ((-u : ℝ) : ℂ) := by
      rw [hz]; push_cast; field_simp; ring_nf; simp; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; push_cast; ring
  rw [e1] at h
  have hc : (-2 * Real.pi * I : ℂ) ^ (k + 1) ≠ 0 :=
    pow_ne_zero _ (by simp [hpi])
  have e2 : ∀ m : ℤ, 1 / ((u : ℂ) - I * Real.pi * (2 * m + 1)) ^ (k + 1) =
      ((-2 * Real.pi * I : ℂ) ^ (k + 1))⁻¹ * (1 / ((z : ℂ) + m) ^ (k + 1)) := by
    intro m
    have : (u : ℂ) - I * Real.pi * (2 * m + 1) = (-2 * Real.pi * I) * (z + m) := by
      rw [hz]; push_cast; field_simp; ring_nf; simp
    rw [this, mul_pow, one_div, mul_inv, one_div]
  simp_rw [e2]
  rw [tsum_mul_left, h]
  push_cast
  field_simp

open Complex in
/-- The normalized series is a cosine up to a small error. -/
lemma pole_bound {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    |(Real.pi / Real.sin θ) ^ (k + 1) * (1 / (k.factorial : ℝ) *
      ∑' i : ℕ, (i : ℝ) ^ k * (-Real.exp (-(Real.pi / Real.tan θ))) ^ i)
      - 2 * Real.cos ((k + 1) * θ)| ≤ 1 / (Real.sin θ ^ 2 * (k + 1)) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcs : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  set u := Real.pi / Real.tan θ with hu
  have hu0 : 0 < u := div_pos hpi ht
  set r := Real.pi / Real.sin θ with hr
  have hr0 : 0 < r := div_pos hpi hs
  have hur : u = r * Real.cos θ := by rw [hu, hr, Real.tan_eq_sin_div_cos]; field_simp
  have hpr : Real.pi = r * Real.sin θ := by rw [hr]; field_simp
  set f : ℤ → ℂ := fun m => (r : ℂ) ^ (k + 1) * (1 / ((u : ℂ) - I * Real.pi * (2 * m + 1)) ^ (k + 1)) with hf
  set s2 := Real.sin θ ^ 2 with hs2
  have hs20 : 0 < s2 := by positivity
  -- bound for the far poles
  have far : ∀ (m : ℤ) (n : ℕ), (2 * (m : ℝ) + 1) ^ 2 = (2 * n + 3) ^ 2 →
      ‖f m‖ ≤ 1 / (2 * s2 * (k + 1)) * (1 / (((n : ℝ) + 1) * (n + 2))) := by
    intro m n hmn
    set w : ℂ := (u : ℂ) - I * Real.pi * (2 * m + 1) with hw
    set x := 4 * ((n : ℝ) + 1) * (n + 2) * s2 with hx
    have hx0 : 0 < x := by positivity
    have hnw : ‖w‖ ^ 2 = r ^ 2 * (1 + x) := by
      have hre : w.re = u := by simp [hw]
      have him : w.im = -(Real.pi * (2 * m + 1)) := by simp [hw]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have hcs2 : Real.cos θ ^ 2 = 1 - s2 := by rw [hs2]; linarith [Real.sin_sq_add_cos_sq θ]
      calc u * u + -(Real.pi * (2 * m + 1)) * -(Real.pi * (2 * m + 1))
          = u ^ 2 + Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2 := by ring
        _ = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 * (2 * n + 3) ^ 2 := by rw [hmn, ← hur, ← hpr]
        _ = r ^ 2 * (Real.cos θ ^ 2 + s2 * (2 * n + 3) ^ 2) := by rw [hs2]; ring
        _ = _ := by rw [hcs2, hx]; ring
    have hw' : ‖w‖ = r * (1 + x) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg w), hnw, Real.sqrt_mul (sq_nonneg r),
        Real.sqrt_sq hr0.le]
    have hbern : 1 + ((k : ℝ) + 1) / 2 * x ≤ ((1 + x) ^ (1 / 2 : ℝ)) ^ (k + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have := one_add_mul_self_le_rpow_one_add (s := x) (by linarith) (p := ((k : ℝ) + 1) / 2) (by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith)
      refine this.trans (le_of_eq ?_)
      congr 1; push_cast; ring
    have e1 : ‖f m‖ = 1 / ((1 + x) ^ (1 / 2 : ℝ)) ^ (k + 1) := by
      simp only [hf]
      rw [norm_mul, norm_div, norm_pow, norm_pow, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, ← hw, hw', mul_pow]
      have : 0 < ((1 + x) ^ (1 / 2 : ℝ)) ^ (k + 1) := by positivity
      field_simp
    rw [e1, one_div_mul_one_div_rev]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have e4 : (((n : ℝ) + 1) * (n + 2)) * (2 * s2 * (k + 1)) = ((k : ℝ) + 1) / 2 * x := by
      rw [hx]; ring
    rw [e4]; linarith
  -- the two near poles
  have near : f 0 + f (-1) = ((2 * Real.cos ((k + 1) * θ) : ℝ) : ℂ) := by
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have a1 : (u : ℂ) - I * Real.pi * (2 * (0 : ℤ) + 1) = r * cexp (-(θ * I)) := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      rw [hur]; nth_rewrite 1 [hpr]; push_cast; ring
    have a2 : (u : ℂ) - I * Real.pi * (2 * (-1 : ℤ) + 1) = r * cexp (θ * I) := by
      rw [Complex.exp_mul_I]
      rw [hur]; nth_rewrite 1 [hpr]; push_cast; ring
    simp only [hf]
    rw [a1, a2, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have b1 : (r : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hrc
    have c1 : ∀ y : ℂ, (r : ℂ) ^ (k + 1) * (1 / ((r : ℂ) ^ (k + 1) * cexp y)) = cexp (-y) := by
      intro y; rw [Complex.exp_neg]; field_simp
    rw [c1, c1]
    push_cast
    rw [Complex.two_cos]
    rw [show -(((k : ℂ) + 1) * -(θ * I)) = ((k : ℂ) + 1) * θ * I by ring,
      show -(((k : ℂ) + 1) * (θ * I)) = -(((k : ℂ) + 1) * θ) * I by ring]
  set B := 1 / (2 * s2 * ((k : ℝ) + 1)) with hB
  have hBs := hasSum_tel.mul_left B
  have f1 : ∀ n : ℕ, ‖f ((n + 1 : ℕ) : ℤ)‖ ≤ B * (1 / (((n : ℝ) + 1) * (n + 2))) := by
    intro n; refine far _ n ?_; push_cast; ring
  have f2 : ∀ n : ℕ, ‖f (-(((n + 1 : ℕ) : ℤ) + 1))‖ ≤ B * (1 / (((n : ℝ) + 1) * (n + 2))) := by
    intro n; refine far _ n ?_; push_cast; ring
  have s1 : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) := Summable.of_norm_bounded hBs.summable f1
  have s2' : Summable (fun n : ℕ => f (-(((n + 1 : ℕ) : ℤ) + 1))) :=
    Summable.of_norm_bounded hBs.summable f2
  have t1 := (hasSum_nat_add_iff (f := fun n : ℕ => f (n : ℤ)) 1).1 s1.hasSum
  have t2 := (hasSum_nat_add_iff (f := fun n : ℕ => f (-((n : ℤ) + 1))) 1).1 s2'.hasSum
  have t3 := (HasSum.of_nat_of_neg_add_one t1 t2).tsum_eq
  have g1 := tsum_of_norm_bounded hBs f1
  have g2 := tsum_of_norm_bounded hBs f2
  have hL : ∑' m : ℤ, f m = (((Real.pi / Real.sin θ) ^ (k + 1) * (1 / (k.factorial : ℝ) *
      ∑' i : ℕ, (i : ℝ) ^ k * (-Real.exp (-u)) ^ i) : ℝ) : ℂ) := by
    simp only [hf]; rw [tsum_mul_left, lipschitz hk hu0, ← hr]; push_cast; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← hL, t3, ← near]
  simp only [sum_range_one, Nat.cast_zero, zero_add]
  have e3 : ∀ x y : ℂ, x + f 0 + (y + f (-1)) - (f 0 + f (-1)) = x + y := by intro x y; ring
  rw [e3]
  refine (norm_add_le _ _).trans ((add_le_add g1 g2).trans (le_of_eq ?_))
  rw [hB]; field_simp; ring

/-! ### Part G: signs at the points of the middle zone, and the theorem -/

set_option maxHeartbeats 1000000 in
lemma zone2 {n : ℕ} (hn : 50 ≤ n) (e : ℤˣ) {θ σ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2)
    (hs : (n : ℝ) / (n + 1) ^ 2 ≤ Real.sin θ ^ 2) (hσ : |σ| = 1)
    (hc : 4 / 5 ≤ σ * Real.cos ((n + 1) * θ)) :
    0 < σ * ∑' k : ℕ, (val n e k : ℝ) * (-Real.exp (-(Real.pi / Real.tan θ))) ^ k := by
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hn' : (50 : ℝ) ≤ n := by exact_mod_cast hn
  set q := Real.exp (-(Real.pi / Real.tan θ)) with hq
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; have := div_pos hpi ht; linarith
  obtain ⟨h, hh⟩ : ∃ h, h = (n + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = n / 2 := ⟨_, rfl⟩
  have hnd : h + d = n := by omega
  have hd25 : 25 ≤ d := by omega
  have hh2 : (n : ℝ) / 2 ≤ h := by
    have : n ≤ 2 * h := by omega
    have : (n : ℝ) ≤ 2 * h := by exact_mod_cast this
    linarith
  set r := Real.pi / Real.sin θ with hr
  have hr0 : 0 < r := div_pos hpi hsin
  set S : ℕ → ℝ := fun k => ∑' i : ℕ, (i : ℝ) ^ k * (-q) ^ i with hS
  have hqn : ‖-q‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg q0.le]; exact q1
  have hsplit : ∑' k : ℕ, (val n e k : ℝ) * (-q) ^ k = S n + ((e : ℤ) : ℝ) * S h := by
    have a := summable_pow_mul_geometric_of_norm_lt_one n hqn
    have b := (summable_pow_mul_geometric_of_norm_lt_one h hqn).mul_left ((e : ℤ) : ℝ)
    simp only [hS]
    rw [← tsum_mul_left, ← a.tsum_add b]
    refine tsum_congr fun k => ?_
    simp only [val, ← hh]; push_cast; ring
  have b1 := pole_bound (k := n) (by omega) h0 h1
  have b2 := pole_bound (k := h) (by omega) h0 h1
  rw [← hq, ← hr] at b1 b2
  change |r ^ (n + 1) * (1 / (n.factorial : ℝ) * S n) - _| ≤ _ at b1
  change |r ^ (h + 1) * (1 / (h.factorial : ℝ) * S h) - _| ≤ _ at b2
  set X := r ^ (n + 1) * (1 / (n.factorial : ℝ) * S n) with hX
  set Y := r ^ (h + 1) * (1 / (h.factorial : ℝ) * S h) with hY
  have hs2 : 0 < Real.sin θ ^ 2 := by positivity
  have hs' : (n : ℝ) ≤ Real.sin θ ^ 2 * (n + 1) ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hs
  have c1 : 1 / (Real.sin θ ^ 2 * ((n : ℝ) + 1)) ≤ 102 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have c2 : 1 / (Real.sin θ ^ 2 * ((h : ℝ) + 1)) ≤ 204 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have : Real.sin θ ^ 2 * (((n : ℝ) + 1) / 2) ≤ Real.sin θ ^ 2 * ((h : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ hs2.le; linarith
    nlinarith
  -- the size of the perturbation
  set P := (h.factorial : ℝ) / n.factorial * r ^ d with hP
  have hP0 : 0 < P := by positivity
  have hP1 : P ≤ 6 / 100 := by
    have f1 : (h.factorial : ℝ) * ((h : ℝ) + 1) ^ d ≤ n.factorial := by
      have := @Nat.factorial_mul_pow_le_factorial h d
      rw [hnd] at this
      exact_mod_cast this
    have f2 : r ≤ 889 / 1000 * ((h : ℝ) + 1) := by
      have g1 : r ^ 2 ≤ (889 / 1000 * ((h : ℝ) + 1)) ^ 2 := by
        rw [hr, div_pow, div_le_iff₀ hs2]
        have p1 : Real.pi ^ 2 ≤ 98697 / 10000 := by
          have := Real.pi_lt_d6; nlinarith
        have p2 : (((n : ℝ) + 1) / 2) ^ 2 ≤ ((h : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have p3 := mul_le_mul_of_nonneg_left p2 hs2.le
        have p4 : Real.sin θ ^ 2 * (((n : ℝ) + 1) / 2) ^ 2 =
          Real.sin θ ^ 2 * (n + 1) ^ 2 / 4 := by ring
        have p5 : (25 / 2 : ℝ) ≤ Real.sin θ ^ 2 * ((h : ℝ) + 1) ^ 2 := by linarith
        have p6 : (889 / 1000 * ((h : ℝ) + 1)) ^ 2 * Real.sin θ ^ 2 =
          (889 / 1000) ^ 2 * (Real.sin θ ^ 2 * ((h : ℝ) + 1) ^ 2) := by ring
        rw [p6]; linarith
      exact le_of_sq_le_sq g1 (by positivity)
    have f3 : r ^ d ≤ (889 / 1000 : ℝ) ^ 25 * ((h : ℝ) + 1) ^ d := by
      calc r ^ d ≤ (889 / 1000 * ((h : ℝ) + 1)) ^ d := pow_le_pow_left₀ hr0.le f2 d
        _ = (889 / 1000 : ℝ) ^ d * ((h : ℝ) + 1) ^ d := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hd25
    have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have hhf : (0 : ℝ) < h.factorial := by exact_mod_cast h.factorial_pos
    rw [hP, div_mul_eq_mul_div, div_le_iff₀ hnf]
    calc (h.factorial : ℝ) * r ^ d ≤ h.factorial * ((889 / 1000 : ℝ) ^ 25 * ((h : ℝ) + 1) ^ d) := by gcongr
      _ = (889 / 1000 : ℝ) ^ 25 * (h.factorial * ((h : ℝ) + 1) ^ d) := by ring
      _ ≤ (889 / 1000 : ℝ) ^ 25 * n.factorial := by gcongr
      _ ≤ 6 / 100 * n.factorial := by
          refine mul_le_mul_of_nonneg_right ?_ hnf.le
          norm_num
  have hrel : r ^ (n + 1) * (1 / (n.factorial : ℝ)) * (S n + ((e : ℤ) : ℝ) * S h) =
      X + ((e : ℤ) : ℝ) * (P * Y) := by
    have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hhf : (h.factorial : ℝ) ≠ 0 := by exact_mod_cast h.factorial_ne_zero
    have : r ^ (n + 1) = r ^ (h + 1) * r ^ d := by rw [← pow_add]; congr 1; omega
    rw [hX, hY, hP, this]
    field_simp
  have hYb : |Y| ≤ 404 / 100 := by
    have := abs_sub_abs_le_abs_sub Y (2 * Real.cos (((h : ℝ) + 1) * θ))
    have h2 : |2 * Real.cos (((h : ℝ) + 1) * θ)| ≤ 2 := by
      rw [abs_mul, abs_two]; linarith [Real.abs_cos_le_one (((h : ℝ) + 1) * θ)]
    linarith
  have he : |((e : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or e with h | h <;> simp [h]
  have hpert : |σ * (((e : ℤ) : ℝ) * (P * Y))| ≤ 25 / 100 := by
    rw [abs_mul, abs_mul, abs_mul, hσ, he, one_mul, one_mul, abs_of_pos hP0]
    calc P * |Y| ≤ 6 / 100 * (404 / 100) := by gcongr
      _ ≤ 25 / 100 := by norm_num
  have hXb : |σ * X - σ * (2 * Real.cos (((n : ℝ) + 1) * θ))| ≤ 102 / 100 := by
    rw [← mul_sub, abs_mul, hσ, one_mul]; linarith
  have h3 := (abs_le.1 hpert).1
  have h4 := (abs_le.1 hXb).1
  have h5 : 0 < σ * (X + ((e : ℤ) : ℝ) * (P * Y)) := by
    rw [mul_add]; linarith
  rw [← hrel] at h5
  rw [hsplit]
  have h6 : 0 < r ^ (n + 1) * (1 / (n.factorial : ℝ)) := by positivity
  have h7 : 0 < (r ^ (n + 1) * (1 / (n.factorial : ℝ))) * (σ * (S n + ((e : ℤ) : ℝ) * S h)) := by
    have e5 : (r ^ (n + 1) * (1 / (n.factorial : ℝ))) * (σ * (S n + ((e : ℤ) : ℝ) * S h)) =
      σ * (r ^ (n + 1) * (1 / (n.factorial : ℝ)) * (S n + ((e : ℤ) : ℝ) * S h)) := by ring
    rw [e5]; exact h5
  exact (mul_pos_iff_of_pos_left h6).1 h7

/-- The angles of the middle zone. -/
noncomputable def ang (n j : ℕ) : ℝ :=
  if j ≤ n / 2 then j * Real.pi / (n + 1) else Real.pi / 2 - Real.pi / (6 * (n + 1))

/-- The points `u_j`; the test points are `t = -exp (-u_j)`. -/
noncomputable def pt (n j : ℕ) : ℝ :=
  if 4 * j ^ 2 ≤ n then (n : ℝ) / j else Real.pi / Real.tan (ang n j)

lemma ang_pos {n j : ℕ} (hj : 1 ≤ j) : 0 < ang n j := by
  have hpi := Real.pi_pos
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  unfold ang
  split_ifs
  · positivity
  · have : Real.pi / (6 * ((n : ℝ) + 1)) < Real.pi / 2 := by
      apply div_lt_div_of_pos_left hpi (by norm_num)
      have : (0 : ℝ) ≤ n := by positivity
      linarith
    linarith

lemma ang_lt {n j : ℕ} : ang n j < Real.pi / 2 := by
  have hpi := Real.pi_pos
  unfold ang
  split_ifs with h
  · have : 2 * j ≤ n := by omega
    have : 2 * (j : ℝ) ≤ n := by exact_mod_cast this
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · have : 0 < Real.pi / (6 * ((n : ℝ) + 1)) := by positivity
    linarith

lemma ang_mono {n j : ℕ} (hj : j < (n + 1) / 2) : ang n j < ang n (j + 1) := by
  have hpi := Real.pi_pos
  unfold ang
  rw [ite_eq_left (by omega : j ≤ n / 2)]
  split_ifs with h
  · rw [div_lt_div_iff_of_pos_right (by positivity)]
    push_cast; nlinarith
  · have h1 : 2 * j + 1 = n := by omega
    have h1' : 2 * (j : ℝ) + 1 = n := by exact_mod_cast h1
    have hn : (0 : ℝ) < n + 1 := by positivity
    have e1 : Real.pi / 2 - Real.pi / (6 * ((n : ℝ) + 1)) - j * Real.pi / (n + 1) =
        (5 / 6) * (Real.pi / (n + 1)) := by
      have : (j : ℝ) = (n - 1) / 2 := by linarith
      rw [this]; field_simp; ring
    have : 0 < Real.pi / ((n : ℝ) + 1) := by positivity
    linarith

lemma pt_pos {n j : ℕ} (hn : 50 ≤ n) (hj : 1 ≤ j) : 0 < pt n j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold pt
  split_ifs
  · positivity
  · exact div_pos Real.pi_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (ang_pos hj) ang_lt)

lemma pt_anti {n j : ℕ} (hn : 50 ≤ n) (hj : 1 ≤ j) (hj2 : j < (n + 1) / 2) :
    pt n (j + 1) < pt n j := by
  have hpi := Real.pi_pos
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold pt
  by_cases h1 : 4 * (j + 1) ^ 2 ≤ n
  · have h2 : 4 * j ^ 2 ≤ n := by nlinarith
    rw [ite_eq_left h1, ite_eq_left h2]
    apply div_lt_div_of_pos_left hn0 hj0
    push_cast; linarith
  · rw [ite_eq_right h1]
    have a0 := ang_pos (n := n) (j := j + 1) (by omega)
    have a1 := ang_lt (n := n) (j := j + 1)
    by_cases h2 : 4 * j ^ 2 ≤ n
    · rw [ite_eq_left h2]
      have h3 : j + 1 ≤ n / 2 := by
        have : j ≤ n / 4 := by
          rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
        omega
      have h4 : ang n (j + 1) = ((j : ℝ) + 1) * Real.pi / (n + 1) := by
        unfold ang; rw [ite_eq_left h3]; push_cast; ring
      have h5 := Real.lt_tan a0 a1
      have h6 : Real.pi / Real.tan (ang n (j + 1)) < Real.pi / ang n (j + 1) :=
        div_lt_div_of_pos_left hpi a0 h5
      refine h6.trans_le ?_
      rw [h4]
      have h7 : Real.pi / (((j : ℝ) + 1) * Real.pi / (n + 1)) = ((n : ℝ) + 1) / (j + 1) := by
        field_simp
      rw [h7, div_le_div_iff₀ (by positivity) hj0]
      have : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
      nlinarith
    · rw [ite_eq_right h2]
      apply div_lt_div_of_pos_left hpi
        (Real.tan_pos_of_pos_of_lt_pi_div_two (ang_pos hj) ang_lt)
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [ang_pos (n := n) hj]) a1 (ang_mono hj2)

lemma ang_sin {n j : ℕ} (hn : 50 ≤ n) (hj : 1 ≤ j) (h : ¬ 4 * j ^ 2 ≤ n) :
    (n : ℝ) / (n + 1) ^ 2 ≤ Real.sin (ang n j) ^ 2 := by
  have hpi := Real.pi_pos
  have hn' : (50 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Real.mul_le_sin (ang_pos (n := n) hj).le ang_lt.le
  have h0 : 0 ≤ 2 / Real.pi * ang n j := by have := ang_pos (n := n) hj; positivity
  refine le_trans ?_ (pow_le_pow_left₀ h0 h1 2)
  unfold ang
  split_ifs with h2
  · have e1 : 2 / Real.pi * ((j : ℝ) * Real.pi / (n + 1)) = 2 * j / (n + 1) := by field_simp
    rw [e1, div_pow]
    have : n ≤ 4 * j ^ 2 := by omega
    have : (n : ℝ) ≤ 4 * j ^ 2 := by exact_mod_cast this
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · have e1 : 2 / Real.pi * (Real.pi / 2 - Real.pi / (6 * ((n : ℝ) + 1))) = 1 - 1 / (3 * (n + 1)) := by
      field_simp; ring
    rw [e1]
    have h3 : 1 / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    have h4 : (n : ℝ) / (n + 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith

lemma ang_cos {n j : ℕ} (hj2 : j ≤ (n + 1) / 2) :
    4 / 5 ≤ (-1 : ℝ) ^ j * Real.cos ((n + 1) * ang n j) := by
  have hsq : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold ang
  split_ifs with h
  · have e1 : ((n : ℝ) + 1) * (j * Real.pi / (n + 1)) = j * Real.pi := by field_simp
    rw [e1, Real.cos_nat_mul_pi, hsq]; norm_num
  · have h1 : 2 * j = n + 1 := by omega
    have h1' : 2 * (j : ℝ) = n + 1 := by exact_mod_cast h1
    have e1 : ((n : ℝ) + 1) * (Real.pi / 2 - Real.pi / (6 * (n + 1))) = j * Real.pi - Real.pi / 6 := by
      have hj0 : (j : ℝ) ≠ 0 := by
        intro h0; rw [h0] at h1'; rw [← h1'] at hn; simp at hn
      rw [← h1']; field_simp
    rw [e1, Real.cos_nat_mul_pi_sub, ← mul_assoc, hsq, one_mul, Real.cos_pi_div_six]
    have : (8 / 5 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith

lemma real_large {n : ℕ} (hn : 50 ≤ n) (e : ℤˣ) {z : ℂ} (hz : Polynomial.aeval z (A n e) = 0) :
    z.im = 0 := by
  have h01 : ∀ j, 1 ≤ j → 0 < Real.exp (-pt n j) ∧ Real.exp (-pt n j) < 1 := fun j hj =>
    ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith [pt_pos hn hj]⟩
  refine real_of_signs (by omega) (fun j => Real.exp (-pt n j)) (fun j hj _ => h01 j hj) ?_ ?_ e hz
  · intro j h1 h2
    rw [Real.exp_lt_exp]; linarith [pt_anti hn h1 h2]
  · intro e j h1 h2
    have hj : 1 ≤ j := by rcases st_cases e with h | h <;> omega
    refine sign_transfer (by omega) e (h01 j hj).1 (h01 j hj).2 _ ?_
    unfold pt
    split_ifs with h
    · exact zone1 hn hj h e h1
    · exact zone2 hn e (ang_pos hj) ang_lt (ang_sin hn hj h) (by simp [abs_pow]) (ang_cos h2)

/-! ### Part H: small `n`, and the conclusion -/

lemma chk_3 : chk 3 [(1, 3), (2, 3)] = true := by decide +kernel
lemma chk_4 : chk 4 [(1, 4), (1, 2)] = true := by decide +kernel
lemma chk_5 : chk 5 [(1, 12), (1, 3), (2, 3)] = true := by decide +kernel
lemma chk_6 : chk 6 [(1, 23), (1, 5), (1, 2)] = true := by decide +kernel
lemma chk_7 : chk 7 [(1, 54), (1, 9), (1, 2), (2, 3)] = true := by decide +kernel
lemma chk_8 : chk 8 [(1, 109), (1, 15), (1, 4), (1, 2)] = true := by decide +kernel
lemma chk_9 : chk 9 [(1, 232), (1, 24), (1, 6), (1, 2), (2, 3)] = true := by decide +kernel
lemma chk_10 : chk 10 [(1, 468), (1, 39), (1, 8), (1, 3), (1, 2)] = true := by decide +kernel
lemma chk_11 : chk 11 [(1, 967), (1, 61), (1, 12), (1, 4), (1, 2), (2, 3)] = true := by decide +kernel
lemma chk_12 : chk 12 [(1, 1948), (1, 97), (1, 17), (1, 6), (1, 3), (1, 2)] = true := by decide +kernel
lemma chk_13 : chk 13 [(1, 3963), (1, 150), (1, 24), (1, 8), (1, 4), (1, 2), (3, 4)] = true := by decide +kernel
lemma chk_14 : chk 14 [(1, 7983), (1, 234), (1, 33), (1, 10), (1, 5), (1, 2), (2, 3)] = true := by decide +kernel
lemma chk_15 : chk 15 [(1, 16094), (1, 360), (1, 47), (1, 14), (1, 6), (1, 3), (1, 2), (3, 4)] = true := by decide +kernel
lemma chk_16 : chk 16 [(1, 32244), (1, 554), (1, 65), (1, 18), (1, 8), (1, 4), (1, 2), (2, 3)] = true := by decide +kernel
lemma chk_17 : chk 17 [(1, 64877), (1, 847), (1, 90), (1, 24), (1, 10), (1, 5), (1, 3), (1, 2), (4, 5)] = true := by decide +kernel
lemma chk_18 : chk 18 [(1, 130318), (1, 1295), (1, 123), (1, 31), (1, 12), (1, 6), (1, 3), (1, 2), (2, 3)] = true := by decide +kernel
lemma chk_19 : chk 19 [(1, 260656), (1, 1974), (1, 169), (1, 40), (1, 15), (1, 7), (1, 4), (1, 3), (1, 2), (4, 5)] = true := by decide +kernel
lemma chk_20 : chk 20 [(1, 522168), (1, 3011), (1, 232), (1, 52), (1, 19), (1, 9), (1, 5), (1, 3), (1, 2), (2, 3)] = true := by decide +kernel
lemma chk_21 : chk 21 [(1, 1046053), (1, 4569), (1, 316), (1, 67), (1, 24), (1, 11), (1, 6), (1, 4), (1, 2), (2, 3), (4, 5)] = true := by decide +kernel
lemma chk_22 : chk 22 [(1, 2092285), (1, 6918), (1, 430), (1, 86), (1, 29), (1, 13), (1, 7), (1, 4), (1, 3), (1, 2), (2, 3)] = true := by decide +kernel
lemma chk_23 : chk 23 [(1, 4191714), (1, 10490), (1, 587), (1, 111), (1, 37), (1, 16), (1, 9), (1, 5), (1, 3), (1, 2), (2, 3), (5, 6)] = true := by decide +kernel
lemma chk_24 : chk 24 [(1, 8402605), (1, 15844), (1, 798), (1, 142), (1, 45), (1, 20), (1, 10), (1, 6), (1, 4), (1, 3), (1, 2), (3, 4)] = true := by decide +kernel
lemma chk_25 : chk 25 [(1, 16835902), (1, 23934), (1, 1079), (1, 182), (1, 56), (1, 24), (1, 12), (1, 7), (1, 5), (1, 3), (1, 2), (2, 3), (5, 6)] = true := by decide +kernel
lemma chk_26 : chk 26 [(1, 33682741), (1, 36140), (1, 1457), (1, 232), (1, 69), (1, 28), (1, 14), (1, 8), (1, 5), (1, 4), (1, 3), (1, 2), (3, 4)] = true := by decide +kernel
lemma chk_27 : chk 27 [(1, 67216434), (1, 54522), (1, 1978), (1, 296), (1, 84), (1, 34), (1, 17), (1, 10), (1, 6), (1, 4), (1, 3), (1, 2), (2, 3), (6, 7)] = true := by decide +kernel
lemma chk_28 : chk 28 [(1, 134407006), (1, 82134), (1, 2665), (1, 376), (1, 104), (1, 41), (1, 20), (1, 11), (1, 7), (1, 5), (1, 3), (2, 5), (2, 3), (3, 4)] = true := by decide +kernel
lemma chk_29 : chk 29 [(1, 269166482), (1, 124203), (1, 3603), (1, 478), (1, 127), (1, 49), (1, 24), (1, 13), (1, 8), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (6, 7)] = true := by decide +kernel
lemma chk_30 : chk 30 [(1, 539568891), (1, 186308), (1, 4831), (1, 606), (1, 156), (1, 59), (1, 28), (1, 15), (1, 9), (1, 6), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4)] = true := by decide +kernel
lemma chk_31 : chk 31 [(1, 1075511862), (1, 280339), (1, 6535), (1, 772), (1, 190), (1, 70), (1, 33), (1, 18), (1, 11), (1, 7), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (7, 8)] = true := by decide +kernel
lemma chk_32 : chk 32 [(1, 2156464249), (1, 423148), (1, 8758), (1, 974), (1, 232), (1, 83), (1, 38), (1, 21), (1, 12), (1, 8), (1, 6), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4)] = true := by decide +kernel
lemma chk_33 : chk 33 [(1, 4321344173), (1, 636569), (1, 11841), (1, 1231), (1, 282), (1, 99), (1, 44), (1, 24), (1, 14), (1, 9), (1, 6), (1, 5), (1, 3), (2, 5), (1, 2), (2, 3), (7, 8)] = true := by decide +kernel
lemma chk_34 : chk 34 [(1, 8592800718), (1, 953935), (1, 15842), (1, 1560), (1, 344), (1, 117), (1, 52), (1, 27), (1, 16), (1, 10), (1, 7), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (4, 5)] = true := by decide +kernel
lemma chk_35 : chk 35 [(1, 17286917762), (1, 1432998), (1, 21385), (1, 1969), (1, 420), (1, 139), (1, 61), (1, 32), (1, 18), (1, 12), (1, 8), (1, 6), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (7, 8)] = true := by decide +kernel
lemma chk_36 : chk 36 [(1, 34473718848), (1, 2157873), (1, 28535), (1, 2490), (1, 510), (1, 166), (1, 71), (1, 36), (1, 21), (1, 13), (1, 9), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (4, 5)] = true := by decide +kernel
lemma chk_37 : chk 37 [(1, 69058223138), (1, 3234073), (1, 38416), (1, 3156), (1, 621), (1, 196), (1, 82), (1, 41), (1, 24), (1, 15), (1, 10), (1, 7), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (8, 9)] = true := by decide +kernel
lemma chk_38 : chk 38 [(1, 137947506075), (1, 4892854), (1, 51448), (1, 3978), (1, 753), (1, 232), (1, 96), (1, 48), (1, 27), (1, 17), (1, 11), (1, 8), (1, 6), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (4, 5)] = true := by decide +kernel
lemma chk_39 : chk 39 [(1, 276705943017), (1, 7309822), (1, 69020), (1, 5024), (1, 914), (1, 275), (1, 111), (1, 54), (1, 31), (1, 19), (1, 12), (1, 9), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (8, 9)] = true := by decide +kernel
lemma chk_40 : chk 40 [(1, 553086782044), (1, 11024019), (1, 92755), (1, 6306), (1, 1112), (1, 326), (1, 129), (1, 62), (1, 34), (1, 21), (1, 14), (1, 10), (1, 7), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (4, 5)] = true := by decide +kernel
lemma chk_41 : chk 41 [(1, 1101063735367), (1, 16529698), (1, 123891), (1, 7990), (1, 1344), (1, 383), (1, 149), (1, 71), (1, 39), (1, 24), (1, 16), (1, 11), (1, 8), (1, 6), (1, 4), (2, 7), (2, 5), (1, 2), (2, 3), (3, 4), (9, 10)] = true := by decide +kernel
lemma chk_42 : chk 42 [(1, 2199564938289), (1, 24828042), (1, 165709), (1, 10059), (1, 1626), (1, 454), (1, 174), (1, 81), (1, 44), (1, 27), (1, 17), (1, 12), (1, 8), (1, 6), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (4, 5)] = true := by decide +kernel
lemma chk_43 : chk 43 [(1, 4409265675891), (1, 37357052), (1, 221949), (1, 12579), (1, 1971), (1, 535), (1, 200), (1, 93), (1, 50), (1, 30), (1, 19), (1, 13), (1, 9), (1, 7), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (3, 4), (9, 10)] = true := by decide +kernel
lemma chk_44 : chk 44 [(1, 8869535920236), (1, 55836506), (1, 297689), (1, 15878), (1, 2393), (1, 632), (1, 232), (1, 107), (1, 57), (1, 33), (1, 21), (1, 14), (1, 10), (1, 8), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (3, 5), (2, 3), (5, 6)] = true := by decide +kernel
lemma chk_45 : chk 45 [(1, 17600137451320), (1, 83572990), (1, 399829), (1, 19900), (1, 2884), (1, 741), (1, 268), (1, 121), (1, 64), (1, 37), (1, 24), (1, 16), (1, 11), (1, 8), (1, 6), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (3, 4), (10, 11)] = true := by decide +kernel
lemma chk_46 : chk 46 [(1, 35328313690733), (1, 126358154), (1, 533089), (1, 25186), (1, 3509), (1, 877), (1, 311), (1, 139), (1, 72), (1, 42), (1, 26), (1, 18), (1, 13), (1, 9), (1, 7), (1, 5), (1, 4), (2, 7), (2, 5), (1, 2), (3, 5), (2, 3), (5, 6)] = true := by decide +kernel
lemma chk_47 : chk 47 [(1, 70505268053065), (1, 189683850), (1, 711504), (1, 31637), (1, 4239), (1, 1031), (1, 358), (1, 158), (1, 81), (1, 47), (1, 29), (1, 19), (1, 14), (1, 10), (1, 8), (1, 6), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (3, 4), (10, 11)] = true := by decide +kernel
lemma chk_48 : chk 48 [(1, 141099133964057), (1, 282566985), (1, 950620), (1, 39782), (1, 5125), (1, 1213), (1, 416), (1, 179), (1, 91), (1, 52), (1, 32), (1, 22), (1, 15), (1, 11), (1, 8), (1, 6), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (3, 5), (3, 4), (5, 6)] = true := by decide +kernel
lemma chk_49 : chk 49 [(1, 283159572661172), (1, 425282354), (1, 1271416), (1, 50075), (1, 6204), (1, 1428), (1, 480), (1, 204), (1, 103), (1, 58), (1, 36), (1, 24), (1, 16), (1, 12), (1, 9), (1, 7), (1, 5), (1, 4), (2, 7), (1, 3), (3, 7), (3, 5), (2, 3), (3, 4), (11, 12)] = true := by decide +kernel

lemma real_all {n : ℕ} (hn : 3 ≤ n) (e : ℤˣ) {z : ℂ} (hz : Polynomial.aeval z (A n e) = 0) :
    z.im = 0 := by
  rcases Nat.lt_or_ge n 50 with h | h
  · interval_cases n
    · exact real_of_chk (by norm_num) _ chk_3 e hz
    · exact real_of_chk (by norm_num) _ chk_4 e hz
    · exact real_of_chk (by norm_num) _ chk_5 e hz
    · exact real_of_chk (by norm_num) _ chk_6 e hz
    · exact real_of_chk (by norm_num) _ chk_7 e hz
    · exact real_of_chk (by norm_num) _ chk_8 e hz
    · exact real_of_chk (by norm_num) _ chk_9 e hz
    · exact real_of_chk (by norm_num) _ chk_10 e hz
    · exact real_of_chk (by norm_num) _ chk_11 e hz
    · exact real_of_chk (by norm_num) _ chk_12 e hz
    · exact real_of_chk (by norm_num) _ chk_13 e hz
    · exact real_of_chk (by norm_num) _ chk_14 e hz
    · exact real_of_chk (by norm_num) _ chk_15 e hz
    · exact real_of_chk (by norm_num) _ chk_16 e hz
    · exact real_of_chk (by norm_num) _ chk_17 e hz
    · exact real_of_chk (by norm_num) _ chk_18 e hz
    · exact real_of_chk (by norm_num) _ chk_19 e hz
    · exact real_of_chk (by norm_num) _ chk_20 e hz
    · exact real_of_chk (by norm_num) _ chk_21 e hz
    · exact real_of_chk (by norm_num) _ chk_22 e hz
    · exact real_of_chk (by norm_num) _ chk_23 e hz
    · exact real_of_chk (by norm_num) _ chk_24 e hz
    · exact real_of_chk (by norm_num) _ chk_25 e hz
    · exact real_of_chk (by norm_num) _ chk_26 e hz
    · exact real_of_chk (by norm_num) _ chk_27 e hz
    · exact real_of_chk (by norm_num) _ chk_28 e hz
    · exact real_of_chk (by norm_num) _ chk_29 e hz
    · exact real_of_chk (by norm_num) _ chk_30 e hz
    · exact real_of_chk (by norm_num) _ chk_31 e hz
    · exact real_of_chk (by norm_num) _ chk_32 e hz
    · exact real_of_chk (by norm_num) _ chk_33 e hz
    · exact real_of_chk (by norm_num) _ chk_34 e hz
    · exact real_of_chk (by norm_num) _ chk_35 e hz
    · exact real_of_chk (by norm_num) _ chk_36 e hz
    · exact real_of_chk (by norm_num) _ chk_37 e hz
    · exact real_of_chk (by norm_num) _ chk_38 e hz
    · exact real_of_chk (by norm_num) _ chk_39 e hz
    · exact real_of_chk (by norm_num) _ chk_40 e hz
    · exact real_of_chk (by norm_num) _ chk_41 e hz
    · exact real_of_chk (by norm_num) _ chk_42 e hz
    · exact real_of_chk (by norm_num) _ chk_43 e hz
    · exact real_of_chk (by norm_num) _ chk_44 e hz
    · exact real_of_chk (by norm_num) _ chk_45 e hz
    · exact real_of_chk (by norm_num) _ chk_46 e hz
    · exact real_of_chk (by norm_num) _ chk_47 e hz
    · exact real_of_chk (by norm_num) _ chk_48 e hz
    · exact real_of_chk (by norm_num) _ chk_49 e hz
  · exact real_large h e hz

lemma cf_small (n : ℕ) (hn : 1 ≤ n) (e : ℤˣ) (k : ℕ) (hk : k < n + 1) :
    2 * (A n e).coeff k = (((cf n e).getD k 0 : ℤ) : ℝ) := by
  rw [cf_coeff hn e hk, show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
    Polynomial.coeff_C_mul]

/-- A polynomial `t ^ s` has only the root `0`. -/
lemma small_case {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) (s : ℕ)
    (h : ∀ k < n + 1, (cf n e).getD k 0 = if k = s then 2 else 0) (hs : s ≤ n)
    {z : ℂ} (hz : Polynomial.aeval z (A n e) = 0) : z.im = 0 := by
  have hA : A n e = Polynomial.X ^ s := by
    ext k
    rw [Polynomial.coeff_X_pow]
    by_cases hk : k < n + 1
    · have h1 := cf_small n hn e k hk
      rw [h k hk] at h1
      split_ifs at h1 ⊢ <;> push_cast at h1 <;> linarith
    · rw [ite_eq_right (by omega)]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have := natDegree_A hn e
      rcases st_cases (e * rs n) with h | h <;> omega
  rw [hA, map_pow, Polynomial.aeval_X] at hz
  rw [eq_zero_of_pow_eq_zero hz]; simp

/-- The conjecture holds. -/
theorem solution : Statement := by
  constructor
  · intro n hn z hz
    change Polynomial.aeval z (A n 1) = 0 at hz
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · exact small_case le_rfl 1 1 (by decide) (by norm_num) hz
      · exact small_case (by norm_num) 1 1 (by decide) (by norm_num) hz
    · exact real_all h 1 hz
  · intro n hn z hz
    change Polynomial.aeval z (A n (-1)) = 0 at hz
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      exact small_case (by norm_num) (-1) 2 (by decide) (by norm_num) hz
    · exact real_all h (-1) hz

end Swarm
