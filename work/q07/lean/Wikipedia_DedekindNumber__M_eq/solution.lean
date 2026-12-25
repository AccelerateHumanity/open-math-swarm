import FormalConjectures.Wikipedia.DedekindNumber

namespace Swarm

open Finset DedekindNumber

/-- Bitwise inclusion of natural numbers. -/
def BitSub (i j : ℕ) : Prop := ∀ m, i.testBit m = true → j.testBit m = true

/-- `(Fin n → Fin 2) ≃ Finset (Fin n)`. -/
def beta (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun g := univ.filter (fun i => g i = 1)
  invFun s i := if i ∈ s then 1 else 0
  left_inv g := by
    funext i
    have h := (g i).isLt
    by_cases hg : g i = 1
    · simp [hg]
    · simp only [mem_filter, mem_univ, true_and, hg, ite_false]
      apply Fin.ext; simp only [Fin.val_zero]
      have : (g i).val ≠ 1 := fun h' => hg (Fin.ext h')
      omega
  right_inv s := by
    ext i; by_cases hi : i ∈ s <;> simp [hi]

def code (n : ℕ) : Fin (2 ^ n) ≃ Finset (Fin n) := finFunctionFinEquiv.symm.trans (beta n)

lemma mem_code {n : ℕ} (a : Fin (2 ^ n)) (i : Fin n) :
    i ∈ code n a ↔ (a : ℕ).testBit i = true := by
  simp only [code, beta, Equiv.trans_apply, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, ← finFunctionFinEquiv_symm_apply_val,
    Fin.ext_iff]
  simp

lemma testBit_fin_high {n : ℕ} (a : Fin (2 ^ n)) (m : ℕ) (hm : n ≤ m) :
    (a : ℕ).testBit m = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) hm))

lemma code_subset {n : ℕ} (a b : Fin (2 ^ n)) :
    code n a ⊆ code n b ↔ BitSub a b := by
  constructor
  · intro h m hm
    by_cases hmn : m < n
    · have := h ((mem_code a ⟨m, hmn⟩).2 hm)
      exact (mem_code b ⟨m, hmn⟩).1 this
    · rw [testBit_fin_high a m (by omega)] at hm; exact absurd hm (by simp)
  · intro h i hi
    exact (mem_code b i).2 (h _ ((mem_code a i).1 hi))

/-- The family encoded by `k`. -/
def fam (n : ℕ) : Fin (2 ^ (2 ^ n)) ≃ Finset (Finset (Fin n)) :=
  (code (2 ^ n)).trans (code n).finsetCongr

lemma mem_fam {n : ℕ} (k : Fin (2 ^ (2 ^ n))) (a : Fin (2 ^ n)) :
    code n a ∈ fam n k ↔ (k : ℕ).testBit a = true := by
  simp only [fam, Equiv.trans_apply, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]
  exact mem_code k a

/-- Antichain predicate on codes. -/
def AntiN (n k : ℕ) : Prop :=
  ∀ i j, i < j → j < 2 ^ n → k.testBit i = true → k.testBit j = true → ¬ BitSub i j

lemma sperner_iff {n : ℕ} (k : Fin (2 ^ (2 ^ n))) :
    IsSperner (fam n k) ↔ AntiN n k := by
  unfold IsSperner IsAntichain Set.Pairwise AntiN
  constructor
  · intro h i j hij hj hi' hj' hsub
    have hi2 : i < 2 ^ n := lt_trans hij hj
    have h1 := (mem_fam k ⟨i, hi2⟩).2 hi'
    have h2 := (mem_fam k ⟨j, hj⟩).2 hj'
    have hne : code n ⟨i, hi2⟩ ≠ code n ⟨j, hj⟩ := by
      intro he
      have := congrArg Fin.val ((code n).injective he)
      simp at this; omega
    exact h h1 h2 hne ((code_subset _ _).2 hsub)
  · intro h s hs t ht hne hst
    obtain ⟨a, rfl⟩ := (code n).surjective s
    obtain ⟨b, rfl⟩ := (code n).surjective t
    rw [Finset.mem_coe, mem_fam] at hs ht
    have hsub := (code_subset a b).1 hst
    have hab : (a : ℕ) ≠ b := fun he => hne (by rw [Fin.ext he])
    have hle : (a : ℕ) ≤ b := Nat.le_of_testBit hsub
    exact h a b (lt_of_le_of_ne hle hab) b.isLt hs ht hsub

open Classical in
lemma Q_eq (i j : ℕ) :
    (∏ m ∈ Finset.range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
      if BitSub i j then 1 else 0 := by
  have hf : ∀ m, (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat) =
      if (i.testBit m = true → j.testBit m = true) then 1 else 0 := by
    intro m
    cases i.testBit m <;> cases j.testBit m <;> simp
  simp_rw [hf]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h m hm
    by_cases hml : m < i.log2 + 1
    · exact h m (Finset.mem_range.2 hml) hm
    · have : i.testBit m = false := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [this] at hm; exact absurd hm (by simp)
  · intro h m _ hm; exact h m hm

open Classical in
lemma factor_eq (k i j : ℕ) :
    (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
      if ¬ (k.testBit i = true ∧ k.testBit j = true ∧ BitSub i j) then 1 else 0 := by
  rw [Q_eq]
  by_cases hb : BitSub i j <;> cases k.testBit i <;> cases k.testBit j <;> simp [hb]

open Classical in
lemma summand_eq (n k : ℕ) (hk : k < 2 ^ (2 ^ n)) :
    (∏ j ∈ Finset.Icc 1 (2 ^ n), ∏ i ∈ Finset.range j,
      (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
        (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))) =
      if AntiN n k then 1 else 0 := by
  simp_rw [factor_eq]
  simp_rw [Finset.prod_boole]
  congr 1
  apply propext
  unfold AntiN
  constructor
  · intro h i j hij hj hi' hj' hsub
    exact h j (Finset.mem_Icc.2 ⟨by omega, by omega⟩) i (Finset.mem_range.2 hij) ⟨hi', hj', hsub⟩
  · intro h j hj i hi hc
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range] at hi
    obtain ⟨hi', hj', hsub⟩ := hc
    by_cases hjn : j < 2 ^ n
    · exact h i j hi hjn hi' hj' hsub
    · have : j = 2 ^ n := by omega
      subst this
      rw [Nat.testBit_eq_false_of_lt hk] at hj'
      exact absurd hj' (by simp)

lemma formula_eq_card (n : ℕ) :
    kisielewiczFormula n = Fintype.card {A : Finset (Finset (Fin n)) // IsSperner A} := by
  classical
  have h1 : kisielewiczFormula n = ∑ k ∈ Finset.range (2 ^ (2 ^ n)), if AntiN n k then 1 else 0 := by
    unfold kisielewiczFormula
    apply Finset.sum_congr rfl
    intro k hk
    rw [summand_eq n k (Finset.mem_range.1 hk)]
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun k => if AntiN n k then 1 else 0), Finset.sum_boole,
    Nat.cast_id, ← Fintype.card_subtype]
  exact Fintype.card_congr ((fam n).subtypeEquiv (fun k => (sperner_iff k).symm))

theorem M_eq_formula : M = kisielewiczFormula := by
  rw [M_eq_M']
  funext n
  rw [formula_eq_card]
  rfl

/-- Kisielewicz's arithmetic formula, written out explicitly. -/
def answer (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ (2 ^ n)), ∏ j ∈ Finset.Icc 1 (2 ^ n), ∏ i ∈ Finset.range j,
    (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ Finset.range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat))

theorem solution : DedekindNumber.M = answer := by
  rw [M_eq_formula]
  rfl

end Swarm
