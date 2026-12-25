import Mathlib
namespace Swarm
open Finset
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- number of `x < i` with `m x < j` -/
def rk {n : ℕ} (m : Fin n → Fin n) (i j : ℕ) : ℕ :=
  ∑ x : Fin n, if (x:ℕ) < i ∧ (m x:ℕ) < j then 1 else 0
/-- number of `x ≥ j` with `m x < i` -/
def kk {n : ℕ} (m : Fin n → Fin n) (i j : ℕ) : ℕ :=
  ∑ x : Fin n, if j ≤ (x:ℕ) ∧ (m x:ℕ) < i then 1 else 0
/-- number of `i ≤ x < j` with `m x < j` -/
def ee {n : ℕ} (m : Fin n → Fin n) (i j : ℕ) : ℕ :=
  ∑ x : Fin n, if i ≤ (x:ℕ) ∧ (x:ℕ) < j ∧ (m x:ℕ) < j then 1 else 0

variable {n : ℕ}

lemma sum_inv {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (f : Fin n → ℕ) :
    ∑ x, f (m x) = ∑ x, f x :=
  Equiv.sum_comp (Function.Involutive.toPerm m hm) f

lemma sum_lt (i : ℕ) (h : i ≤ n) : (∑ x : Fin n, if (x:ℕ) < i then 1 else 0) = i := by
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < i then 1 else 0) n, ← Finset.card_filter]
  have : (range n).filter (fun x => x < i) = range i := by ext x; simp; omega
  rw [this, card_range]

lemma rk_symm {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (i j : ℕ) : rk m i j = rk m j i := by
  unfold rk
  rw [← sum_inv hm]
  refine sum_congr rfl fun x _ => ?_
  rw [hm]; simp only [and_comm]

lemma rk_add_kk {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) {i j : ℕ} (hij : i ≤ j) (h : i ≤ n) :
    rk m i j + kk m i j = i := by
  have h1 : kk m i j = ∑ x : Fin n, if j ≤ (m x:ℕ) ∧ (x:ℕ) < i then 1 else 0 := by
    unfold kk; rw [← sum_inv hm]
    refine sum_congr rfl fun x _ => ?_
    rw [hm]
  conv_rhs => rw [← sum_lt i h]
  rw [h1, rk, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> omega

lemma even_inv {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x)
    (P : Fin n → Prop) [DecidablePred P] (hP : ∀ x, P x → P (m x)) :
    Even (∑ x : Fin n, if P x then 1 else 0) := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  refine Finset.sum_involution (fun x _ => m x) ?_ ?_ ?_ ?_
  · intro x _
    have : P (m x) ↔ P x := ⟨fun h => by simpa [hm] using hP _ h, hP x⟩
    simp only [this]
    split_ifs <;> decide
  · intro x _ _; exact hf x
  · intro x _; exact mem_univ _
  · intro x _; exact hm x

lemma even_rk {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x) (j : ℕ) :
    Even (rk m j j) :=
  even_inv hm hf (fun x => (x:ℕ) < j ∧ (m x:ℕ) < j) (fun x h => by rw [hm]; exact ⟨h.2, h.1⟩)

lemma rk_ee (m : Fin n → Fin n) {i j : ℕ} (hij : i ≤ j) : rk m j j = rk m i j + ee m i j := by
  unfold rk ee; rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> omega

lemma sum_single' (a : Fin n) (c : ℕ) : (∑ x : Fin n, if x = a then c else 0) = c := by simp

lemma kk_succ {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (a : Fin n) (j : ℕ) :
    kk m (a+1) j = kk m a j + if j ≤ (m a:ℕ) then 1 else 0 := by
  rw [← sum_single' (m a) (if j ≤ (m a:ℕ) then 1 else 0)]
  unfold kk; rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = m a
  · subst h; rw [hm]; simp
  · have : (m x:ℕ) ≠ a := fun h' => h (by rw [← hm x]; congr 1; exact Fin.ext h')
    rw [if_neg h]; split_ifs <;> omega

lemma kk_pred (m : Fin n → Fin n) (a : Fin n) (i : ℕ) :
    kk m i a = kk m i (a+1) + if (m a:ℕ) < i then 1 else 0 := by
  rw [← sum_single' a (if (m a:ℕ) < i then 1 else 0)]
  unfold kk; rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = a
  · subst h; simp
  · have : (x:ℕ) ≠ a := fun h' => h (Fin.ext h')
    rw [if_neg h]; split_ifs <;> omega

lemma ee_succ (m : Fin n → Fin n) (a : Fin n) (j : ℕ) (h : (a:ℕ) < j) :
    ee m a j = ee m (a+1) j + if (m a:ℕ) < j then 1 else 0 := by
  rw [← sum_single' a (if (m a:ℕ) < j then 1 else 0)]
  unfold ee; rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x = a
  · subst h; simp [h]
  · have : (x:ℕ) ≠ a := fun h' => h (Fin.ext h')
    rw [if_neg h]; split_ifs <;> omega

lemma ee_self (m : Fin n → Fin n) (j : ℕ) : ee m j j = 0 := by
  unfold ee; refine sum_eq_zero fun x _ => ?_
  rw [if_neg]; omega

lemma pairing {α : Type*} [DecidableEq α] : ∀ (k : ℕ) (W : Finset α), W.card = 2 * k →
    ∃ p : α → α, ∀ x ∈ W, p x ∈ W ∧ p x ≠ x ∧ p (p x) = x := by
  intro k
  induction k with
  | zero => intro W h; refine ⟨id, fun x hx => ?_⟩; simp at h; simp [h] at hx
  | succ k ih =>
    intro W h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < W.card)
    obtain ⟨p, hp⟩ := ih ((W.erase a).erase b) (by
      rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hb⟩), card_erase_of_mem ha]; omega)
    refine ⟨fun x => if x = a then b else if x = b then a else p x, fun x hx => ?_⟩
    by_cases h1 : x = a
    · subst h1; simp [hb, hab.symm]
    by_cases h2 : x = b
    · subst h2; simp [ha, h1, Ne.symm h1]
    have := hp x (by simp [h1, h2, hx])
    simp only [mem_erase] at this
    simp [h1, h2, this]

/-- `d` is realized by a graph containing all edges `x — m x` -/
def RealF (d : Fin n → ℕ) (m : Fin n → Fin n) : Prop :=
  ∃ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard = d v) ∧ ∀ x, G.Adj x (m x)

open Classical in
lemma deg_sum (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.neighborSet v).ncard = ∑ y, if G.Adj v y then 1 else 0 := by
  rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
  congr 1; ext y; simp

open Classical in
lemma balance (G : SimpleGraph (Fin n)) {i j : ℕ} (_ : i ≤ j) :
    (∑ x : Fin n, if (x:ℕ) < i then (G.neighborSet x).ncard else 0)
      + ∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ i ≤ (y:ℕ) ∧ G.Adj x y then 1 else 0)
    = (∑ x : Fin n, if j ≤ (x:ℕ) then (G.neighborSet x).ncard else 0)
      + ∑ x : Fin n, ∑ y : Fin n, (if (x:ℕ) < i ∧ (y:ℕ) < j ∧ G.Adj x y then 1 else 0) := by
  have h1 : (∑ x : Fin n, if (x:ℕ) < i then (G.neighborSet x).ncard else 0)
      = (∑ x : Fin n, ∑ y : Fin n, (if (x:ℕ) < i ∧ j ≤ (y:ℕ) ∧ G.Adj x y then 1 else 0))
      + ∑ x : Fin n, ∑ y : Fin n, (if (x:ℕ) < i ∧ (y:ℕ) < j ∧ G.Adj x y then 1 else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, deg_sum]
    by_cases hx : (x:ℕ) < i
    · rw [if_pos hx]; refine sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y <;> simp only [h, hx, and_true, and_false, true_and, ite_true, ite_false] <;> (try split_ifs) <;> omega
    · simp [hx]
  have h2 : (∑ x : Fin n, if j ≤ (x:ℕ) then (G.neighborSet x).ncard else 0)
      = (∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ (y:ℕ) < i ∧ G.Adj x y then 1 else 0))
      + ∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ i ≤ (y:ℕ) ∧ G.Adj x y then 1 else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, deg_sum]
    by_cases hx : j ≤ (x:ℕ)
    · rw [if_pos hx]; refine sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y <;> simp only [h, hx, and_true, and_false, true_and, ite_true, ite_false] <;> (try split_ifs) <;> omega
    · simp [hx]
  have h3 : (∑ x : Fin n, ∑ y : Fin n, (if (x:ℕ) < i ∧ j ≤ (y:ℕ) ∧ G.Adj x y then 1 else 0))
      = ∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ (y:ℕ) < i ∧ G.Adj x y then 1 else 0) := by
    rw [sum_comm]; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y x]; congr 1; apply propext; tauto
  omega

lemma compl_kk (m : Fin n → Fin n) (i j : ℕ) :
    kk m i j + (∑ x : Fin n, if j ≤ (x:ℕ) ∧ i ≤ (m x:ℕ) then 1 else 0)
      = ∑ x : Fin n, if j ≤ (x:ℕ) then 1 else 0 := by
  unfold kk; rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> omega

lemma sum_ge (j : ℕ) (h : j ≤ n) : (∑ x : Fin n, if j ≤ (x:ℕ) then 1 else 0) + j = n := by
  have h1 := sum_lt j h
  suffices (∑ x : Fin n, if j ≤ (x:ℕ) then 1 else 0) + (∑ x : Fin n, if (x:ℕ) < j then 1 else 0) = n by omega
  rw [← sum_add_distrib]
  have : ∀ x : Fin n, ((if j ≤ (x:ℕ) then 1 else 0) + if (x:ℕ) < j then 1 else 0) = 1 := by
    intro x; split_ifs <;> omega
  simp [this]

/-- The separating sequence. -/
lemma separate {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x)
    {i i' j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ i') (h3 : i' ≤ j) (h4 : j ≤ n) (h5 : i' ≤ i + 1)
    (h6 : i' = i + 1 → i + 3 ≤ j ∧ ∀ x : Fin n, (x:ℕ) = i → (m x:ℕ) < j)
    (hk : 1 ≤ kk m i j) (he : Even (ee m i' j)) :
    ∃ d : Fin n → ℕ, Antitone d ∧ (∀ x, 1 ≤ d x) ∧ RealF d m ∧
      ∀ m' : Fin n → Fin n, RealF d m' → kk m i j ≤ kk m' i j := by
  classical
  -- the pairing
  obtain ⟨p, hp⟩ : ∃ p : Fin n → Fin n, ∀ x : Fin n, i' ≤ (x:ℕ) → (x:ℕ) < j → (m x:ℕ) < j →
      i' ≤ (p x:ℕ) ∧ (p x:ℕ) < j ∧ (m (p x):ℕ) < j ∧ p x ≠ x ∧ p (p x) = x ∧
        (i' ≤ (m x:ℕ) → p x = m x) := by
    have hU : Even (∑ x : Fin n, if i' ≤ (x:ℕ) ∧ (x:ℕ) < j ∧ i' ≤ (m x:ℕ) ∧ (m x:ℕ) < j then 1 else 0) :=
      even_inv hm hf (fun x => i' ≤ (x:ℕ) ∧ (x:ℕ) < j ∧ i' ≤ (m x:ℕ) ∧ (m x:ℕ) < j)
        (fun x h => by rw [hm]; exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩)
    have hW : ee m i' j = (∑ x : Fin n, if i' ≤ (x:ℕ) ∧ (x:ℕ) < j ∧ i' ≤ (m x:ℕ) ∧ (m x:ℕ) < j then 1 else 0)
        + (univ.filter fun x : Fin n => i' ≤ (x:ℕ) ∧ (x:ℕ) < j ∧ (m x:ℕ) < i').card := by
      rw [Finset.card_filter, ← sum_add_distrib]; unfold ee
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> omega
    rw [hW] at he
    obtain ⟨k, hk⟩ := (Nat.even_add.1 he).1 hU
    obtain ⟨p, hp⟩ := pairing k _ (by rw [hk]; ring)
    refine ⟨fun x => if (m x:ℕ) < i' then p x else m x, fun x a b c => ?_⟩
    by_cases h : (m x:ℕ) < i'
    · have := hp x (by simp [a, b, h])
      simp only [mem_filter, mem_univ, true_and] at this
      obtain ⟨⟨q1, q2, q3⟩, q4, q5⟩ := this
      simp only [h, if_true, q3, q5]
      exact ⟨q1, q2, by omega, q4, trivial, fun h' => by omega⟩
    · simp only [h, if_false, hm]
      refine ⟨by omega, c, b, hf x, ?_, fun _ => trivial⟩
      rw [if_neg (by omega)]
  let R : Fin n → Fin n → Prop := fun x y => x ≠ y ∧
    (((x:ℕ) < j ∧ (y:ℕ) < j ∧ ((x:ℕ) < i' ∨ (y:ℕ) < i')) ∨
     ((x:ℕ) < i ∧ j ≤ (y:ℕ) ∧ ¬ ((x:ℕ) + 1 = i ∧ i ≤ (m y:ℕ))) ∨
     ((y:ℕ) < i ∧ j ≤ (x:ℕ) ∧ ¬ ((y:ℕ) + 1 = i ∧ i ≤ (m x:ℕ))) ∨
     (i' ≤ (x:ℕ) ∧ (x:ℕ) < j ∧ i' ≤ (y:ℕ) ∧ (y:ℕ) < j ∧ (m x:ℕ) < j ∧ (m y:ℕ) < j ∧ p x = y) ∨
     m x = y)
  have Rsymm : ∀ x y, R x y → R y x := by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | h | h | h
    · left; tauto
    · right; right; left; exact h
    · right; left; exact h
    · right; right; right; left
      obtain ⟨a, b, c, d, e, f, g⟩ := h
      exact ⟨c, d, a, b, f, e, by rw [← g]; exact (hp x a b e).2.2.2.2.1⟩
    · right; right; right; right; rw [← h, hm]
  let G : SimpleGraph (Fin n) := ⟨R, ⟨Rsymm⟩, ⟨fun x h => h.1 rfl⟩⟩
  have hG : ∀ x y, G.Adj x y ↔ R x y := fun _ _ => Iff.rfl
  have hGm : ∀ x, G.Adj x (m x) := fun x => ⟨(hf x).symm, by simp⟩
  have hmv : ∀ x y : Fin n, m x = y → m y = x := fun x y h => by rw [← h, hm]
  have hnj := compl_kk m i j
  have hnj2 := sum_ge (n := n) j h4
  -- degrees
  have dle : ∀ x, (G.neighborSet x).ncard ≤ n - 1 := by
    intro x
    have h := sum_single' x 1
    have : (G.neighborSet x).ncard + 1 ≤ n := by
      rw [deg_sum]
      refine le_trans (le_of_eq (congrArg (_ + ·) h.symm)) ?_
      beta_reduce
      rw [← sum_add_distrib]
      calc _ ≤ ∑ _y : Fin n, 1 := by
            refine sum_le_sum fun y _ => ?_
            by_cases hy : y = x
            · subst hy; simp
            · rw [if_neg hy]; split_ifs <;> omega
        _ = n := by simp
    omega
  have dA : ∀ x : Fin n, (x:ℕ) < i → (x:ℕ) + 1 ≠ i → (G.neighborSet x).ncard = n - 1 := by
    intro x hx hx'
    have h := sum_single' x 1
    have : (G.neighborSet x).ncard + 1 = n := by
      rw [deg_sum]
      refine Eq.trans (congrArg (_ + ·) h.symm) ?_
      beta_reduce
      rw [← sum_add_distrib]
      calc _ = ∑ _y : Fin n, 1 := by
            refine sum_congr rfl fun y _ => ?_
            by_cases hy : y = x
            · subst hy; simp
            · have : G.Adj x y := by
                refine ⟨Ne.symm hy, ?_⟩
                by_cases hj : (y:ℕ) < j
                · left; omega
                · right; left; exact ⟨hx, by omega, fun h => hx' h.1⟩
              rw [if_neg hy, if_pos this]
        _ = n := by simp
    omega
  have dL : ∀ x : Fin n, (x:ℕ) + 1 = i → (G.neighborSet x).ncard + 1 = j + kk m i j := by
    intro x hx
    have h := sum_single' x 1
    have : (G.neighborSet x).ncard + 1 + (∑ x : Fin n, if j ≤ (x:ℕ) ∧ i ≤ (m x:ℕ) then 1 else 0) = n := by
      rw [deg_sum]
      refine Eq.trans (congrArg (fun z => _ + z + _) h.symm) ?_
      beta_reduce
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc _ = ∑ _y : Fin n, 1 := by
            refine sum_congr rfl fun y _ => ?_
            by_cases hy : y = x
            · subst hy; simp; omega
            · rw [if_neg hy]
              by_cases hc : j ≤ (y:ℕ) ∧ i ≤ (m y:ℕ)
              · have : ¬ G.Adj x y := by
                  rintro ⟨_, h⟩
                  rcases h with h | h | h | h | h
                  · omega
                  · exact h.2.2 ⟨hx, hc.2⟩
                  · omega
                  · omega
                  · have := hmv _ _ h; rw [this] at hc; omega
                rw [if_neg this, if_pos hc]
              · have : G.Adj x y := by
                  refine ⟨Ne.symm hy, ?_⟩
                  by_cases hj : (y:ℕ) < j
                  · left; omega
                  · right; left; exact ⟨by omega, by omega, fun h => hc ⟨by omega, h.2⟩⟩
                rw [if_pos this, if_neg hc]
        _ = n := by simp
    omega
  have dF : ∀ x : Fin n, i ≤ (x:ℕ) → (x:ℕ) < i' → (G.neighborSet x).ncard + 1 = j := by
    intro x hx hx'
    have hmx := (h6 (by omega)).2 x (by omega)
    have h := sum_single' x 1
    rw [deg_sum]
    refine Eq.trans (congrArg (_ + ·) h.symm) ?_
    beta_reduce
    rw [← sum_add_distrib]
    conv_rhs => rw [← sum_lt j h4]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y = x
    · subst hy; simp; omega
    · rw [if_neg hy]
      by_cases hj : (y:ℕ) < j
      · have : G.Adj x y := ⟨Ne.symm hy, by left; omega⟩
        rw [if_pos this, if_pos hj]
      · have : ¬ G.Adj x y := by
          rintro ⟨_, h⟩
          rcases h with h | h | h | h | h
          · omega
          · omega
          · omega
          · omega
          · rw [h] at hmx; omega
        rw [if_neg this, if_neg hj]
  have dB : ∀ x : Fin n, i' ≤ (x:ℕ) → (x:ℕ) < j → (G.neighborSet x).ncard = i' + 1 := by
    intro x hx hx'
    have key : ∃ q : Fin n, i' ≤ (q:ℕ) ∧ q ≠ x ∧ ∀ y : Fin n, i' ≤ (y:ℕ) → (R x y ↔ y = q) := by
      by_cases hc : (m x:ℕ) < j
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hp x hx hx' hc
        refine ⟨p x, a1, a4, fun y hy => ⟨?_, ?_⟩⟩
        · rintro ⟨_, h⟩
          rcases h with h | h | h | h | h
          · omega
          · omega
          · omega
          · exact h.2.2.2.2.2.2.symm
          · rw [a6 (by rw [h]; exact hy), h]
        · rintro rfl
          exact ⟨a4.symm, by right; right; right; left; exact ⟨hx, hx', a1, a2, hc, a3, rfl⟩⟩
      · refine ⟨m x, by omega, hf x, fun y hy => ⟨?_, ?_⟩⟩
        · rintro ⟨_, h⟩
          rcases h with h | h | h | h | h
          · omega
          · omega
          · omega
          · omega
          · exact h.symm
        · rintro rfl; exact hGm x
    obtain ⟨q, q1, q2, q3⟩ := key
    have h := sum_single' q 1
    rw [deg_sum]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_lt i' (by omega : i' ≤ n)) h)
    beta_reduce
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : i' ≤ (y:ℕ)
    · simp only [hG, q3 y hy]; rw [if_neg (by omega : ¬ (y:ℕ) < i')]; simp
    · have h7 : G.Adj x y := ⟨fun h => by rw [h] at hx; omega, by left; omega⟩
      have h8 : y ≠ q := fun h => by rw [h] at hy; omega
      rw [if_pos h7, if_neg h8, if_pos (by omega)]
  have RC : ∀ x y : Fin n, j ≤ (x:ℕ) → i ≤ (y:ℕ) → (G.Adj x y ↔ y = m x) := by
    intro x y hx hy
    constructor
    · rintro ⟨_, h⟩
      rcases h with h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · exact h.symm
    · rintro rfl; exact hGm x
  have dC : ∀ x : Fin n, j ≤ (x:ℕ) → (G.neighborSet x).ncard = i := by
    intro x hx
    have hin : i ≤ n := by omega
    rw [deg_sum]
    by_cases hc : (m x:ℕ) < i
    · conv_rhs => rw [← sum_lt i hin]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : (y:ℕ) < i
      · have : G.Adj x y := ⟨fun h => by rw [h] at hx; omega, by right; right; left; omega⟩
        rw [if_pos this, if_pos hy]
      · have : ¬ G.Adj x y := by
          rw [RC x y hx (by omega)]; intro h; rw [h] at hy; omega
        rw [if_neg this, if_neg hy]
    · have e1 := sum_lt (n := n) (i-1) (by omega)
      have h := sum_single' (m x) 1
      have e2 : (i - 1) + 1 = i := by omega
      refine Eq.trans ?_ ((congrArg₂ (· + ·) e1 h).trans e2)
      beta_reduce
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : (y:ℕ) < i
      · have h8 : y ≠ m x := fun h => by rw [h] at hy; omega
        rw [if_neg h8]
        by_cases hy' : (y:ℕ) + 1 = i
        · have : ¬ G.Adj x y := by
            rintro ⟨_, h⟩
            rcases h with h | h | h | h | h
            · omega
            · omega
            · omega
            · omega
            · exact h8 h.symm
          rw [if_neg this, if_neg (by omega)]
        · have : G.Adj x y := ⟨fun h => by rw [h] at hx; omega, by right; right; left; omega⟩
          rw [if_pos this, if_pos (by omega)]
      · simp only [RC x y hx (by omega)]
        rw [if_neg (by omega : ¬ (y:ℕ) < i - 1)]; simp
  refine ⟨fun x => (G.neighborSet x).ncard, ?_, ?_, ⟨G, fun _ => rfl, hGm⟩, ?_⟩
  · intro x y hxy
    have hxy' : (x:ℕ) ≤ y := hxy
    show (G.neighborSet y).ncard ≤ (G.neighborSet x).ncard
    by_cases x1 : (x:ℕ) + 1 < i
    · rw [dA x (by omega) (by omega)]; exact dle y
    rcases eq_or_lt_of_le hxy' with hE | hlt
    · rw [Fin.ext hE]
    have hy : (G.neighborSet y).ncard ≤ i ∨ ((G.neighborSet y).ncard + 1 ≤ j ∧ i ≤ (y:ℕ) ∧ (y:ℕ) < i') ∨
       ((G.neighborSet y).ncard = i' + 1 ∧ i' ≤ (y:ℕ) ∧ (y:ℕ) < j) := by
      by_cases y1 : (y:ℕ) < i'
      · right; left; have := dF y (by omega) y1; omega
      by_cases y2 : (y:ℕ) < j
      · right; right; exact ⟨dB y (by omega) y2, by omega, y2⟩
      · left; rw [dC y (by omega)]
    have h6' : i' = i + 1 → i + 3 ≤ j := fun h => (h6 h).1
    by_cases x2 : (x:ℕ) + 1 = i
    · have := dL x x2; omega
    by_cases x3 : (x:ℕ) < i'
    · have := dF x (by omega) x3; omega
    by_cases x4 : (x:ℕ) < j
    · have := dB x (by omega) x4; omega
    · have := dC x (by omega); have := dC y (by omega); omega
  · intro x
    show 1 ≤ (G.neighborSet x).ncard
    have : 0 < (G.neighborSet x).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨m x, hGm x⟩
    omega
  · rintro m' ⟨H, hH, hHm⟩
    have b1 :
        (∑ x : Fin n, if (x:ℕ) < i then (G.neighborSet x).ncard else 0)
          + ∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ i ≤ (y:ℕ) ∧ G.Adj x y then 1 else 0)
        = (∑ x : Fin n, if j ≤ (x:ℕ) then (G.neighborSet x).ncard else 0)
          + ∑ x : Fin n, ∑ y : Fin n, (if (x:ℕ) < i ∧ (y:ℕ) < j ∧ G.Adj x y then 1 else 0) := by
      convert balance G (h2.trans h3)
    have b2 :
        (∑ x : Fin n, if (x:ℕ) < i then (H.neighborSet x).ncard else 0)
          + ∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ i ≤ (y:ℕ) ∧ H.Adj x y then 1 else 0)
        = (∑ x : Fin n, if j ≤ (x:ℕ) then (H.neighborSet x).ncard else 0)
          + ∑ x : Fin n, ∑ y : Fin n, (if (x:ℕ) < i ∧ (y:ℕ) < j ∧ H.Adj x y then 1 else 0) := by
      convert balance H (h2.trans h3)
    simp only [hH] at b2
    have c1 : (∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ i ≤ (y:ℕ) ∧ G.Adj x y then 1 else 0))
        = ∑ x : Fin n, if j ≤ (x:ℕ) ∧ i ≤ (m x:ℕ) then 1 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_single' (m x) (if j ≤ (x:ℕ) ∧ i ≤ (m x:ℕ) then 1 else 0)]
      refine sum_congr rfl fun y _ => ?_
      by_cases hc : j ≤ (x:ℕ) ∧ i ≤ (y:ℕ)
      · have := RC x y hc.1 hc.2
        by_cases hy : y = m x
        · subst hy; simp [hc, hGm x]
        · simp [hy, this]
      · by_cases hy : y = m x
        · subst hy; rw [if_pos rfl, if_neg hc, if_neg (by tauto)]
        · rw [if_neg hy, if_neg (by tauto)]
    have c2 : (∑ x : Fin n, if j ≤ (x:ℕ) ∧ i ≤ (m' x:ℕ) then 1 else 0)
        ≤ (∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ i ≤ (y:ℕ) ∧ H.Adj x y then 1 else 0)) := by
      refine sum_le_sum fun x _ => ?_
      refine le_trans ?_ (single_le_sum (f := fun y : Fin n => if j ≤ (x:ℕ) ∧ i ≤ (y:ℕ) ∧ H.Adj x y then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ (m' x)))
      simp [hHm x]
    have c3 : (∑ x : Fin n, ∑ y : Fin n, (if (x:ℕ) < i ∧ (y:ℕ) < j ∧ H.Adj x y then 1 else 0))
        ≤ ∑ x : Fin n, ∑ y : Fin n, (if (x:ℕ) < i ∧ (y:ℕ) < j ∧ G.Adj x y then 1 else 0) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : (x:ℕ) < i ∧ (y:ℕ) < j ∧ H.Adj x y
      · have : G.Adj x y := ⟨h.2.2.ne, by left; omega⟩
        rw [if_pos h, if_pos ⟨h.1, h.2.1, this⟩]
      · rw [if_neg h]; exact Nat.zero_le _
    have e2 := compl_kk m' i j
    omega

/-- preorder implies the rank inequalities -/
lemma ranks {m m' : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x)
    (hm' : ∀ x, m' (m' x) = x) (hf' : ∀ x, m' x ≠ x)
    (H : ∀ d : Fin n → ℕ, Antitone d → (∀ x, 1 ≤ d x) → RealF d m → RealF d m') :
    ∀ (k i j : ℕ), i ≤ j → j ≤ n → j - i = k → kk m i j ≤ kk m' i j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i j hij hj hk
  by_contra hlt
  push Not at hlt
  have hi : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    subst this; simp [kk] at hlt
  have fin : ∀ i', i ≤ i' → i' ≤ j → i' ≤ i + 1 →
      (i' = i + 1 → i + 3 ≤ j ∧ ∀ x : Fin n, (x:ℕ) = i → (m x:ℕ) < j) → Even (ee m i' j) → False := by
    intro i' a b c d e
    obtain ⟨d, d1, d2, d3, d4⟩ := separate hm hf hi a b hj c d (by omega) e
    have := d4 m' (H d d1 d2 d3)
    omega
  by_cases he : Even (ee m i j)
  · exact fin i le_rfl hij (by omega) (by omega) he
  have hlt' : i < j := by
    rcases eq_or_lt_of_le hij with h | h
    · subst h; rw [ee_self] at he; simp at he
    · exact h
  let f : Fin n := ⟨i, by omega⟩
  let u : Fin n := ⟨j-1, by omega⟩
  have a1 := kk_succ hm f j
  have a2 := kk_succ hm' f j
  have a3 := ih (j-(i+1)) (by omega) (i+1) j (by omega) hj rfl
  have b1 := kk_pred m u i
  have b2 := kk_pred m' u i
  have b3 := ih ((j-1)-i) (by omega) i (j-1) (by omega) (by omega) rfl
  have c1 := ee_succ m f j hlt'
  have uj : (u:ℕ) + 1 = j := by show j - 1 + 1 = j; omega
  rw [uj] at b1 b2
  change kk m (i+1) j = kk m i j + _ at a1
  change kk m' (i+1) j = kk m' i j + _ at a2
  change kk m i (j-1) = _ at b1
  change kk m' i (j-1) = _ at b2
  change ee m i j = ee m (i+1) j + _ at c1
  have hfj : (m f:ℕ) < j := by
    by_contra h
    rw [if_pos (by omega)] at a1
    split_ifs at a2 <;> omega
  rw [if_pos hfj] at c1
  have he' : Even (ee m (i+1) j) := by
    rw [c1] at he; rw [Nat.even_add_one] at he; simpa using he
  have hne : (m f:ℕ) ≠ i := fun h => hf f (Fin.ext h)
  by_cases h3 : i + 3 ≤ j
  · exact fin (i+1) (by omega) (by omega) le_rfl
      (fun _ => ⟨h3, fun x hx => by have : x = f := Fin.ext hx
                                    rw [this]; exact hfj⟩) he'
  by_cases h1 : j = i + 1
  · have : u = f := Fin.ext (by show j - 1 = i; omega)
    rw [this] at b1 b2
    rw [if_pos (by omega)] at b1
    split_ifs at b2 <;> omega
  have h2 : j = i + 2 := by omega
  have uv : (u:ℕ) = i + 1 := by show j - 1 = i + 1; omega
  have r1 := rk_add_kk hm hij (by omega)
  have r2 := rk_add_kk hm' hij (by omega)
  have r3 := rk_ee m hij
  have r4 := rk_ee m' hij
  have r5 := even_rk hm hf j
  have r6 := even_rk hm' hf' j
  have c2 := ee_succ m' f j hlt'
  have c3 := ee_succ m' u j (by omega)
  change ee m' i j = ee m' (i+1) j + _ at c2
  rw [uj, uv, ee_self] at c3
  rw [Nat.not_even_iff] at he
  rw [Nat.even_iff] at r5 r6
  split_ifs at a1 a2 b1 b2 c2 c3 <;> omega

end Swarm
