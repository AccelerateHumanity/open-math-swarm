import Mathlib
namespace Swarm
open Finset
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- `M` is a perfect matching of the complete graph on `Fin n` (vertex `i : Fin n` is the paper's
vertex `i + 1`): every vertex lies on exactly one edge of `M`. -/
def IsPM {n : ℕ} (M : SimpleGraph (Fin n)) : Prop := (⊤ : M.Subgraph).IsPerfectMatching

/-- The sequence `d` can realize `M`: some simple graph on the vertex set has degree `d i` at each
vertex `i` and contains `M`. -/
def Realizes {n : ℕ} (d : Fin n → ℕ) (M : SimpleGraph (Fin n)) : Prop :=
  ∃ G : SimpleGraph (Fin n), (∀ i, (G.neighborSet i).ncard = d i) ∧ M ≤ G

/-- `N ⪯ M`: every sequence `d₁ ≥ ⋯ ≥ dₙ ≥ 1` which realizes `M` also realizes `N`. -/
def Preceq {n : ℕ} (N M : SimpleGraph (Fin n)) : Prop :=
  ∀ d : Fin n → ℕ, Antitone d → (∀ i, 1 ≤ d i) → Realizes d M → Realizes d N

/-- `N` is obtained from `M` by replacing the two edges `e, e'` of `M` by `f, f'`. -/
def Replace {n : ℕ} (N M : SimpleGraph (Fin n)) (e e' f f' : Sym2 (Fin n)) : Prop :=
  e ∈ M.edgeSet ∧ e' ∈ M.edgeSet ∧ N.edgeSet = (M.edgeSet \ {e, e'}) ∪ {f, f'}

/-- `N` is a switch of `M`, of one of the three types: for some `w < x < y < z`,
(1) `wx, yz` are replaced by `wy, xz`; (2) `wy, xz` by `wz, xy`; (3) `wx, yz` by `wz, xy`. -/
def IsSwitch {n : ℕ} (N M : SimpleGraph (Fin n)) : Prop :=
  ∃ w x y z : Fin n, w < x ∧ x < y ∧ y < z ∧
    (Replace N M s(w, x) s(y, z) s(w, y) s(x, z) ∨
     Replace N M s(w, y) s(x, z) s(w, z) s(x, y) ∨
     Replace N M s(w, x) s(y, z) s(w, z) s(x, y))

/-- Conjecture 11 of Briggs, McDonald and Shan, "Degree sequences realizing labelled perfect
matchings" (arXiv:2510.01110): if `N ⪯ M` are perfect matchings of `K_n`, `n` even, then there is a
sequence `N = M₁ ⪯ M₂ ⪯ ⋯ ⪯ M_k = M` of perfect matchings (indexed here from `0`)
such that each `M_j` is a switch of `M_{j+1}`. -/
def Conjecture11 : Prop :=
  ∀ n : ℕ, Even n → ∀ N M : SimpleGraph (Fin n), IsPM N → IsPM M → Preceq N M →
    ∃ (k : ℕ) (S : ℕ → SimpleGraph (Fin n)), S 0 = N ∧ S k = M ∧ (∀ j ≤ k, IsPM (S j)) ∧
      ∀ j < k, Preceq (S j) (S (j + 1)) ∧ IsSwitch (S j) (S (j + 1))

/-- Conjecture 12 of the same paper: the preorder `⪯` on the perfect matchings of `K_n`, `n` even,
is antisymmetric. -/
def Conjecture12 : Prop :=
  ∀ n : ℕ, Even n → ∀ N M : SimpleGraph (Fin n), IsPM N → IsPM M →
    Preceq N M → Preceq M N → N = M

/-- Conjectures 11 and 12 of arXiv:2510.01110. -/
def Statement : Prop := Conjecture11 ∧ Conjecture12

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
      by_cases h : G.Adj x y <;> simp only [h, hx, and_true, and_false, true_and, ite_true, ite_false] <;> split_ifs <;> omega
    · simp [hx]
  have h2 : (∑ x : Fin n, if j ≤ (x:ℕ) then (G.neighborSet x).ncard else 0)
      = (∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ (y:ℕ) < i ∧ G.Adj x y then 1 else 0))
      + ∑ x : Fin n, ∑ y : Fin n, (if j ≤ (x:ℕ) ∧ i ≤ (y:ℕ) ∧ G.Adj x y then 1 else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, deg_sum]
    by_cases hx : j ≤ (x:ℕ)
    · rw [if_pos hx]; refine sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y <;> simp only [h, hx, and_true, and_false, true_and, ite_true, ite_false] <;> split_ifs <;> omega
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


/-! ### Rank inequalities imply a chain of switches -/

/-- replace the arcs `a — m a`, `b — m b` by `a — m b`, `b — m a` -/
def sw (m : Fin n → Fin n) (a b : Fin n) : Fin n → Fin n := fun x =>
  if x = a then m b else if x = b then m a else if x = m a then b else if x = m b then a else m x

lemma box (a b p c i j : ℕ) (h1 : a < b) (h2 : p < c) :
    (if a < i ∧ p < j then 1 else 0) + (if b < i ∧ c < j then 1 else 0)
    = (if a < i ∧ c < j then 1 else 0) + (if b < i ∧ p < j then 1 else 0)
      + (if a < i ∧ i ≤ b ∧ p < j ∧ j ≤ c then 1 else 0) := by
  split_ifs <;> omega

section step
variable {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x) {a b : Fin n}
  (h1 : a < b) (h2 : m a < m b) (h3 : a < m a)
include hm hf h1 h2 h3

lemma sw_dist : a ≠ b ∧ a ≠ m a ∧ a ≠ m b ∧ b ≠ m a ∧ b ≠ m b ∧ m a ≠ m b := by
  refine ⟨h1.ne, h3.ne, (h3.trans h2).ne, ?_, (hf b).symm, h2.ne⟩
  intro h
  have : m b = a := by rw [h, hm]
  rw [this] at h2; exact absurd h3 (not_lt.2 h2.le)

lemma sw_vals : sw m a b a = m b ∧ sw m a b b = m a ∧ sw m a b (m a) = b ∧ sw m a b (m b) = a ∧
    ∀ x, x ≠ a → x ≠ b → x ≠ m a → x ≠ m b → sw m a b x = m x := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := sw_dist hm hf h1 h2 h3
  refine ⟨by simp [sw], by simp [sw, d1.symm], by simp [sw, d2.symm, d4.symm],
    by simp [sw, d3.symm, d5.symm, d6.symm], fun x x1 x2 x3 x4 => by simp [sw, x1, x2, x3, x4]⟩

lemma sw_inv : ∀ x, sw m a b (sw m a b x) = x := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := sw_vals hm hf h1 h2 h3
  intro x
  by_cases x1 : x = a
  · rw [x1, v1, v4]
  by_cases x2 : x = b
  · rw [x2, v2, v3]
  by_cases x3 : x = m a
  · rw [x3, v3, v2]
  by_cases x4 : x = m b
  · rw [x4, v4, v1]
  rw [v5 x x1 x2 x3 x4, v5 (m x), hm]
  · intro h; exact x3 (by rw [← h, hm])
  · intro h; exact x4 (by rw [← h, hm])
  · intro h; exact x1 (by rw [← hm x, h, hm])
  · intro h; exact x2 (by rw [← hm x, h, hm])

lemma sw_ne : ∀ x, sw m a b x ≠ x := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := sw_vals hm hf h1 h2 h3
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := sw_dist hm hf h1 h2 h3
  intro x
  by_cases x1 : x = a
  · rw [x1, v1]; exact d3.symm
  by_cases x2 : x = b
  · rw [x2, v2]; exact d4.symm
  by_cases x3 : x = m a
  · rw [x3, v3]; exact d4
  by_cases x4 : x = m b
  · rw [x4, v4]; exact d3
  rw [v5 x x1 x2 x3 x4]; exact hf x

lemma rk_sw (i j : ℕ) : rk m i j = rk (sw m a b) i j
    + (if (a:ℕ) < i ∧ i ≤ (b:ℕ) ∧ (m a:ℕ) < j ∧ j ≤ (m b:ℕ) then 1 else 0)
    + (if (m a:ℕ) < i ∧ i ≤ (m b:ℕ) ∧ (a:ℕ) < j ∧ j ≤ (b:ℕ) then 1 else 0) := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := sw_vals hm hf h1 h2 h3
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := sw_dist hm hf h1 h2 h3
  have b1 := box a b (m a) (m b) i j h1 h2
  have b2 := box (m a) (m b) a b i j h2 h1
  have key : rk m i j + (if (a:ℕ) < i ∧ (m b:ℕ) < j then 1 else 0) + (if (b:ℕ) < i ∧ (m a:ℕ) < j then 1 else 0)
       + (if (m a:ℕ) < i ∧ (b:ℕ) < j then 1 else 0) + (if (m b:ℕ) < i ∧ (a:ℕ) < j then 1 else 0)
     = rk (sw m a b) i j + (if (a:ℕ) < i ∧ (m a:ℕ) < j then 1 else 0) + (if (b:ℕ) < i ∧ (m b:ℕ) < j then 1 else 0)
       + (if (m a:ℕ) < i ∧ (a:ℕ) < j then 1 else 0) + (if (m b:ℕ) < i ∧ (b:ℕ) < j then 1 else 0) := by
    rw [← sum_single' a (if (a:ℕ) < i ∧ (m b:ℕ) < j then 1 else 0),
      ← sum_single' b (if (b:ℕ) < i ∧ (m a:ℕ) < j then 1 else 0),
      ← sum_single' (m a) (if (m a:ℕ) < i ∧ (b:ℕ) < j then 1 else 0),
      ← sum_single' (m b) (if (m b:ℕ) < i ∧ (a:ℕ) < j then 1 else 0),
      ← sum_single' a (if (a:ℕ) < i ∧ (m a:ℕ) < j then 1 else 0),
      ← sum_single' b (if (b:ℕ) < i ∧ (m b:ℕ) < j then 1 else 0),
      ← sum_single' (m a) (if (m a:ℕ) < i ∧ (a:ℕ) < j then 1 else 0),
      ← sum_single' (m b) (if (m b:ℕ) < i ∧ (b:ℕ) < j then 1 else 0)]
    unfold rk
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases x1 : x = a
    · subst x1; simp only [v1, if_neg d1, if_neg d2, if_neg d3, if_true]; omega
    by_cases x2 : x = b
    · subst x2; simp only [v2, if_neg d1.symm, if_neg d4, if_neg d5, if_true]; omega
    by_cases x3 : x = m a
    · subst x3; simp only [v3, hm, if_neg d2.symm, if_neg d4.symm, if_neg d6, if_true]; omega
    by_cases x4 : x = m b
    · subst x4; simp only [v4, hm, if_neg d3.symm, if_neg d5.symm, if_neg d6.symm, if_true]; omega
    simp only [v5 x x1 x2 x3 x4, if_neg x1, if_neg x2, if_neg x3, if_neg x4]
  omega

end step

lemma bruhat_step {m ν : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x)
    (hν : ∀ x, ν (ν x) = x) (hfν : ∀ x, ν x ≠ x) (hne : ν ≠ m)
    (H : ∀ i j, i ≤ n → j ≤ n → rk ν i j ≤ rk m i j) :
    ∃ a b, a < b ∧ m a < m b ∧ a < m a ∧ ∀ i j, i ≤ n → j ≤ n → rk ν i j ≤ rk (sw m a b) i j := by
  classical
  have hex : (univ.filter fun x : Fin n => ν x ≠ m x).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hne (funext fun x => by
      by_contra hx
      have : x ∈ (univ.filter fun x : Fin n => ν x ≠ m x) := by simp [hx]
      rw [h] at this; simp at this)
  obtain ⟨a, ha, hamin⟩ := exists_min_image _ id hex
  simp only [mem_filter, mem_univ, true_and, id] at ha hamin
  have hlow : ∀ x : Fin n, x < a → ν x = m x := fun x hx => by
    by_contra h; exact absurd hx (not_lt.2 (hamin x h))
  have h3 : a < m a := by
    rcases lt_trichotomy (m a) a with h | h | h
    · have := hlow _ h; rw [hm] at this
      exact absurd (by rw [← this, hν]; exact this.symm ▸ rfl) ha
    · exact absurd h (hf a)
    · exact h
  -- `m a < ν a`
  have hq : m a < ν a := by
    have h := H (a+1) (ν a + 1) (by omega) (by omega)
    by_contra hc
    have hc' : (ν a : ℕ) < m a := by
      have : (ν a:ℕ) ≠ m a := fun h => ha (Fin.ext h)
      have : (ν a:ℕ) ≤ m a := not_lt.1 hc
      omega
    have : rk m (a+1) (ν a + 1) + 1 ≤ rk ν (a+1) (ν a + 1) := by
      suffices rk m (a+1) (ν a + 1) + (∑ x : Fin n, if x = a then 1 else 0) ≤ rk ν (a+1) (ν a + 1) by
        rw [sum_single'] at this; exact this
      unfold rk; rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x = a
      · subst hx; rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
      · have hx' : (x:ℕ) ≠ a := fun h => hx (Fin.ext h)
        rw [if_neg hx]
        by_cases hl : x < a
        · rw [hlow x hl]; simp
        · have : ¬ (x:ℕ) < a := hl
          rw [if_neg (by omega)]; omega
    omega
  -- choice of `b`
  have hex' : (univ.filter fun x : Fin n => a < x ∧ m a < m x ∧ m x ≤ ν a).Nonempty := by
    refine ⟨m (ν a), ?_⟩
    simp only [mem_filter, mem_univ, true_and, hm]
    refine ⟨?_, hq, le_rfl⟩
    rcases lt_trichotomy (m (ν a)) a with h | h | h
    · have := hlow _ h; rw [hm] at this
      exact absurd (by rw [← hν (m (ν a)), this, hν]) h.ne
    · exact absurd (by rw [← h, hm, h]) ha
    · exact h
  obtain ⟨b, hb, hbmin⟩ := exists_min_image _ id hex'
  simp only [mem_filter, mem_univ, true_and, id] at hb hbmin
  obtain ⟨h1, h2, h2'⟩ := hb
  have hgap : ∀ x : Fin n, a < x → x < b → (m x:ℕ) ≤ m a ∨ (ν a:ℕ) < m x := by
    intro x x1 x2
    by_contra h
    exact absurd x2 (not_lt.2 (hbmin x ⟨x1, by show (m a:ℕ) < m x; omega, by show (m x:ℕ) ≤ ν a; omega⟩))
  have L1 : ∀ i j, (a:ℕ) < i → i ≤ b → (m a:ℕ) < j → j ≤ m b → rk ν i j + 1 ≤ rk m i j := by
    intro i j i1 i2 j1 j2
    have h2'' : (m b:ℕ) ≤ ν a := h2'
    have h := H i (ν a + 1) (by omega) (by omega)
    have : rk m i (ν a + 1) + rk ν i j + 1 ≤ rk ν i (ν a + 1) + rk m i j := by
      suffices rk m i (ν a + 1) + rk ν i j + (∑ x : Fin n, if x = a then 1 else 0) ≤ rk ν i (ν a + 1) + rk m i j by
        rw [sum_single'] at this; exact this
      unfold rk; simp only [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x = a
      · subst hx; rw [if_pos rfl]; split_ifs <;> omega
      · have hx' : (x:ℕ) ≠ a := fun h => hx (Fin.ext h)
        rw [if_neg hx]
        by_cases hl : x < a
        · rw [hlow x hl]; simp
        · have hl' : ¬ (x:ℕ) < a := hl
          by_cases hi : (x:ℕ) < i
          · have := hgap x (by show (a:ℕ) < x; omega) (by show (x:ℕ) < b; omega)
            split_ifs <;> omega
          · split_ifs <;> omega
    omega
  have L2 : ∀ i j, i ≤ j → (m a:ℕ) < i → j ≤ m b → j ≤ b → rk ν i j + 2 ≤ rk m i j := by
    intro i j hij i1 j1 j2
    have h3' : (a:ℕ) < m a := h3
    have h2'' : (m b:ℕ) ≤ ν a := h2'
    have h := L1 j j (by omega) j2 (by omega) j1
    have e1 := even_rk hm hf j
    have e2 := even_rk hν hfν j
    rw [Nat.even_iff] at e1 e2
    have : rk m j j + rk ν i j ≤ rk m i j + rk ν j j := by
      unfold rk; simp only [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      by_cases hi : (x:ℕ) < i
      · split_ifs <;> omega
      · by_cases hj : (x:ℕ) < j
        · by_cases hmj : (m x:ℕ) < j
          · have g1 := hgap x (by show (a:ℕ) < x; omega) (by show (x:ℕ) < b; omega)
            have hma : m x ≠ m a := fun h => by
              have : x = a := by rw [← hm x, h, hm]
              rw [this] at hi; omega
            have hma' : (m x:ℕ) ≠ m a := fun h => hma (Fin.ext h)
            have hxa : (m x:ℕ) ≠ a := fun h => by
              have : m x = a := Fin.ext h
              have : x = m a := by rw [← this, hm]
              rw [this] at hi; omega
            have hlt : m x < a := by
              show (m x:ℕ) < a
              by_contra hc
              have g2 := hgap (m x) (by show (a:ℕ) < m x; omega) (by show (m x:ℕ) < b; omega)
              rw [hm] at g2; omega
            have h5 := hlow _ hlt
            rw [hm] at h5
            have h6 : ν x = m x := by rw [← h5, hν, h5]
            rw [h6]; split_ifs <;> omega
          · split_ifs <;> omega
        · split_ifs <;> omega
    omega
  refine ⟨a, b, h1, h2, h3, fun i j hi hj => ?_⟩
  have h3' : (a:ℕ) < m a := h3
  have r := rk_sw hm hf h1 h2 h3 i j
  have h0 := H i j hi hj
  have s1 := rk_symm hm i j
  have s2 := rk_symm hν i j
  by_cases c1 : (a:ℕ) < i ∧ i ≤ (b:ℕ) ∧ (m a:ℕ) < j ∧ j ≤ (m b:ℕ)
  · have l1 := L1 i j c1.1 c1.2.1 c1.2.2.1 c1.2.2.2
    by_cases c2 : (m a:ℕ) < i ∧ i ≤ (m b:ℕ) ∧ (a:ℕ) < j ∧ j ≤ (b:ℕ)
    · rw [if_pos c1, if_pos c2] at r
      rcases le_total i j with hij | hij
      · have := L2 i j hij (by omega) (by omega) (by omega); omega
      · have := L2 j i hij (by omega) (by omega) (by omega); omega
    · rw [if_pos c1, if_neg c2] at r; omega
  · by_cases c2 : (m a:ℕ) < i ∧ i ≤ (m b:ℕ) ∧ (a:ℕ) < j ∧ j ≤ (b:ℕ)
    · have l1 := L1 j i c2.2.2.1 c2.2.2.2 c2.1 c2.2.1
      rw [if_neg c1, if_pos c2] at r; omega
    · rw [if_neg c1, if_neg c2] at r; omega

/-! ### A switch goes down in the preorder (Lemma 10(b) of the paper) -/

lemma two_switch (G : SimpleGraph (Fin n)) {b c p q : Fin n} (h1 : G.Adj b c) (h2 : G.Adj p q)
    (h3 : ¬ G.Adj b p) (h4 : ¬ G.Adj c q) (h5 : b ≠ p) (h6 : c ≠ q) :
    ∃ H : SimpleGraph (Fin n), (∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      H.Adj b p ∧ H.Adj c q ∧ ∀ x y, G.Adj x y → s(x, y) ≠ s(b, c) → s(x, y) ≠ s(p, q) → H.Adj x y := by
  have hbc := h1.ne
  have hpq := h2.ne
  have hbq : b ≠ q := fun h => h3 (by rw [h]; exact h2.symm)
  have hcp : c ≠ p := fun h => h3 (by rw [← h]; exact h1)
  let H : SimpleGraph (Fin n) :=
    ⟨fun x y => (G.Adj x y ∧ s(x, y) ≠ s(b, c) ∧ s(x, y) ≠ s(p, q)) ∨ s(x, y) = s(b, p) ∨ s(x, y) = s(c, q),
     ⟨fun x y h => by rw [G.adj_comm, Sym2.eq_swap]; exact h⟩,
     ⟨fun x h => by
      rcases h with h | h | h
      · exact h.1.ne rfl
      · simp only [Sym2.eq_iff] at h; rcases h with h | h <;> exact h5 (by rw [← h.1, ← h.2])
      · simp only [Sym2.eq_iff] at h; rcases h with h | h <;> exact h6 (by rw [← h.1, ← h.2])⟩⟩
  have hH : ∀ x y, H.Adj x y ↔ ((G.Adj x y ∧ s(x, y) ≠ s(b, c) ∧ s(x, y) ≠ s(p, q)) ∨
      s(x, y) = s(b, p) ∨ s(x, y) = s(c, q)) := fun _ _ => Iff.rfl
  have ex : ∀ v u u' : Fin n, G.Adj v u → ¬ G.Adj v u' →
      (∀ y, H.Adj v y ↔ (y = u' ∨ (G.Adj v y ∧ y ≠ u))) →
      (H.neighborSet v).ncard = (G.neighborSet v).ncard := by
    intro v u u' e1 e2 e3
    have : H.neighborSet v = insert u' (G.neighborSet v \ {u}) := by
      ext y; simp [e3]
    rw [this]
    exact Set.ncard_exchange (by simpa using e2) (by simpa using e1)
  refine ⟨H, fun v => ?_, by rw [hH]; right; left; rfl, by rw [hH]; right; right; rfl, fun x y a b c => by rw [hH]; left; exact ⟨a, b, c⟩⟩
  by_cases v1 : v = b
  · subst v1
    refine ex _ c p h1 h3 fun y => ?_
    rw [hH]; simp only [Sym2.eq_iff, ne_eq]
    constructor
    · rintro (⟨g, h, h'⟩ | h | h)
      · right; exact ⟨g, fun e => h (Or.inl ⟨by trivial, e⟩)⟩
      · rcases h with h | h
        · exact Or.inl h.2
        · exact absurd h.1 h5
      · rcases h with h | h
        · exact absurd h.1 hbc
        · exact absurd h.1 hbq
    · rintro (h | ⟨g, h⟩)
      · right; left; left; exact ⟨by trivial, h⟩
      · left; refine ⟨g, ?_, ?_⟩
        · rintro (e | e)
          · exact h e.2
          · exact hbc e.1
        · rintro (e | e)
          · exact h5 e.1
          · exact hbq e.1
  by_cases v2 : v = c
  · subst v2
    refine ex _ b q h1.symm h4 fun y => ?_
    rw [hH]; simp only [Sym2.eq_iff, ne_eq]
    constructor
    · rintro (⟨g, h, h'⟩ | h | h)
      · right; exact ⟨g, fun e => h (Or.inr ⟨by trivial, e⟩)⟩
      · rcases h with h | h
        · exact absurd h.1 v1
        · exact absurd h.1 hcp
      · rcases h with h | h
        · exact Or.inl h.2
        · exact absurd h.1 h6
    · rintro (h | ⟨g, h⟩)
      · right; right; left; exact ⟨by trivial, h⟩
      · left; refine ⟨g, ?_, ?_⟩
        · rintro (e | e)
          · exact v1 e.1
          · exact h e.2
        · rintro (e | e)
          · exact hcp e.1
          · exact h6 e.1
  by_cases v3 : v = p
  · subst v3
    refine ex _ q b h2 (fun h => h3 h.symm) fun y => ?_
    rw [hH]; simp only [Sym2.eq_iff, ne_eq]
    constructor
    · rintro (⟨g, h, h'⟩ | h | h)
      · right; exact ⟨g, fun e => h' (Or.inl ⟨by trivial, e⟩)⟩
      · rcases h with h | h
        · exact absurd h.1 v1
        · exact Or.inl h.2
      · rcases h with h | h
        · exact absurd h.1 v2
        · exact absurd h.1 hpq
    · rintro (h | ⟨g, h⟩)
      · right; left; right; exact ⟨by trivial, h⟩
      · left; refine ⟨g, ?_, ?_⟩
        · rintro (e | e)
          · exact v1 e.1
          · exact v2 e.1
        · rintro (e | e)
          · exact h e.2
          · exact hpq e.1
  by_cases v4 : v = q
  · subst v4
    refine ex _ p c h2.symm (fun h => h4 h.symm) fun y => ?_
    rw [hH]; simp only [Sym2.eq_iff, ne_eq]
    constructor
    · rintro (⟨g, h, h'⟩ | h | h)
      · right; exact ⟨g, fun e => h' (Or.inr ⟨by trivial, e⟩)⟩
      · rcases h with h | h
        · exact absurd h.1 v1
        · exact absurd h.1 v3
      · rcases h with h | h
        · exact absurd h.1 v2
        · exact Or.inl h.2
    · rintro (h | ⟨g, h⟩)
      · right; right; right; exact ⟨by trivial, h⟩
      · left; refine ⟨g, ?_, ?_⟩
        · rintro (e | e)
          · exact v1 e.1
          · exact v2 e.1
        · rintro (e | e)
          · exact v3 e.1
          · exact h e.2
  · congr 1; ext y
    show H.Adj v y ↔ G.Adj v y
    rw [hH]; simp only [Sym2.eq_iff, ne_eq, v1, v2, v3, v4, false_and, or_false, not_false_iff, and_true]

/-- one half of Lemma 10(b) -/
lemma exch_half {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) {a b : Fin n}
    (d : a ≠ b ∧ a ≠ m a ∧ a ≠ m b ∧ b ≠ m a ∧ b ≠ m b ∧ m a ≠ m b)
    (G : SimpleGraph (Fin n)) (hG : ∀ x, G.Adj x (m x))
    (hd : (G.neighborSet (m b)).ncard ≤ (G.neighborSet (m a)).ncard)
    (hbp : ¬ G.Adj b (m a)) (hac : G.Adj a (m b)) :
    ∃ H : SimpleGraph (Fin n), (∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      H.Adj a (m b) ∧ H.Adj b (m a) ∧
      ∀ x, x ≠ a → x ≠ b → x ≠ m a → x ≠ m b → H.Adj x (m x) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d
  obtain ⟨q, q1, q2, q3⟩ : ∃ q, G.Adj (m a) q ∧ ¬ G.Adj (m b) q ∧ q ≠ m b := by
    by_contra hcon
    push Not at hcon
    have hb : b ∈ G.neighborSet (m b) := (hG b).symm
    have hb' : b ∉ G.neighborSet (m a) := fun h => hbp h.symm
    by_cases hpc : G.Adj (m a) (m b)
    · have e := Set.ncard_exchange (s := G.neighborSet (m b)) (a := m b) (b := m a)
        (by simp) (by simpa using hpc.symm)
      have : (G.neighborSet (m a)).ncard < (insert (m b) (G.neighborSet (m b) \ {m a})).ncard := by
        refine Set.ncard_lt_ncard ⟨fun y hy => ?_, fun hsub => hb' (hsub ?_)⟩ (Set.toFinite _)
        · have hy' : G.Adj (m a) y := hy
          by_cases hyc : y = m b
          · left; exact hyc
          · right; refine ⟨?_, fun h => hy'.ne h.symm⟩
            by_contra h; exact hyc (hcon y hy' h)
        · right; exact ⟨hb, d4⟩
      omega
    · have : (G.neighborSet (m a)).ncard < (G.neighborSet (m b)).ncard := by
        refine Set.ncard_lt_ncard ⟨fun y hy => ?_, fun hsub => hb' (hsub hb)⟩ (Set.toFinite _)
        have hy' : G.Adj (m a) y := hy
        by_contra h
        have := hcon y hy' h
        rw [this] at hy'; exact hpc hy'
      omega
  obtain ⟨H, h1, h2, -, h3⟩ := two_switch G (hG b) q1 hbp q2 d4 q3.symm
  refine ⟨H, h1, h3 _ _ hac ?_ ?_, h2, fun x x1 x2 x3 x4 => h3 _ _ (hG x) ?_ ?_⟩
  · simp only [ne_eq, Sym2.eq_iff]; rintro (h | h)
    · exact d1 h.1
    · exact d3 h.1
  · simp only [ne_eq, Sym2.eq_iff]; rintro (h | h)
    · exact d2 h.1
    · exact d6 h.2.symm
  · simp only [ne_eq, Sym2.eq_iff]; rintro (h | h)
    · exact x2 h.1
    · exact x4 h.1
  · simp only [ne_eq, Sym2.eq_iff]; rintro (h | h)
    · exact x3 h.1
    · exact x1 (by rw [← hm x, h.2, hm])

lemma exch {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x) {a b : Fin n}
    (h1 : a < b) (h2 : m a < m b) (h3 : a < m a) {d : Fin n → ℕ} (hd : Antitone d)
    (h : RealF d m) : RealF d (sw m a b) := by
  obtain ⟨G, hGd, hG⟩ := h
  have dd := sw_dist hm hf h1 h2 h3
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dd
  obtain ⟨v1, v2, v3, v4, v5⟩ := sw_vals hm hf h1 h2 h3
  suffices ∃ H : SimpleGraph (Fin n), (∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      H.Adj a (m b) ∧ H.Adj b (m a) ∧
      ∀ x, x ≠ a → x ≠ b → x ≠ m a → x ≠ m b → H.Adj x (m x) by
    obtain ⟨H, e1, e2, e3, e4⟩ := this
    refine ⟨H, fun v => by rw [e1, hGd], fun x => ?_⟩
    by_cases x1 : x = a
    · rw [x1, v1]; exact e2
    by_cases x2 : x = b
    · rw [x2, v2]; exact e3
    by_cases x3 : x = m a
    · rw [x3, v3]; exact e3.symm
    by_cases x4 : x = m b
    · rw [x4, v4]; exact e2.symm
    rw [v5 x x1 x2 x3 x4]; exact e4 x x1 x2 x3 x4
  by_cases hac : G.Adj a (m b)
  · by_cases hbp : G.Adj b (m a)
    · exact ⟨G, fun _ => rfl, hac, hbp, fun x _ _ _ _ => hG x⟩
    · exact exch_half hm ⟨d1, d2, d3, d4, d5, d6⟩ G hG (by rw [hGd, hGd]; exact hd h2.le) hbp hac
  · by_cases hbp : G.Adj b (m a)
    · obtain ⟨H, e1, e2, e3, e4⟩ := exch_half hm (a := m a) (b := m b)
        (by rw [hm, hm]; exact ⟨d6, d2.symm, d4.symm, d3.symm, d5.symm, d1⟩) G hG
        (by rw [hm, hm, hGd, hGd]; exact hd h1.le) (by rw [hm]; exact fun h => hac h.symm)
        (by rw [hm]; exact hbp.symm)
      rw [hm] at e2 e3
      rw [hm, hm] at e4
      exact ⟨H, e1, e3.symm, e2.symm, fun x x1 x2 x3 x4 => e4 x x3 x4 x1 x2⟩
    · obtain ⟨H, e1, e2, e2', e3⟩ := two_switch G (hG b) (hG a).symm hbp (fun h => hac h.symm) d4 d3.symm
      refine ⟨H, e1, e2'.symm, e2, fun x x1 x2 x3 x4 => e3 _ _ (hG x) ?_ ?_⟩
      · simp only [ne_eq, Sym2.eq_iff]; rintro (h | h)
        · exact x2 h.1
        · exact x4 h.1
      · simp only [ne_eq, Sym2.eq_iff]; rintro (h | h)
        · exact x3 h.1
        · exact x1 h.1

/-! ### Translation to graphs -/

/-- the graph of a fixed-point-free involution -/
def gr (m : Fin n → Fin n) (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x) : SimpleGraph (Fin n) :=
  ⟨fun x y => m x = y, ⟨fun x y h => by rw [← h, hm]⟩, ⟨fun x h => hf x h⟩⟩

lemma isPM_iff (M : SimpleGraph (Fin n)) : IsPM M ↔ ∀ v, ∃! w, M.Adj v w := by
  unfold IsPM; rw [SimpleGraph.Subgraph.isPerfectMatching_iff]; simp

lemma isPM_gr {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x) : IsPM (gr m hm hf) := by
  rw [isPM_iff]; intro v; exact ⟨m v, rfl, fun y h => Eq.symm h⟩

lemma exists_fun {M : SimpleGraph (Fin n)} (h : IsPM M) :
    ∃ (m : Fin n → Fin n) (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x), M = gr m hm hf := by
  rw [isPM_iff] at h
  choose m h1 h2 using h
  have hm : ∀ x, m (m x) = x := fun x => (h2 (m x) x (h1 x).symm).symm
  refine ⟨m, hm, fun x h => (h1 x).ne h.symm, ?_⟩
  ext x y
  exact ⟨fun h => (h2 x y h).symm, fun h => by have h' : m x = y := h
                                               rw [← h']; exact h1 x⟩

lemma realizes_gr {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x) (d : Fin n → ℕ) :
    Realizes d (gr m hm hf) ↔ RealF d m := by
  constructor
  · rintro ⟨G, a, b⟩; exact ⟨G, a, fun x => b (show m x = m x from rfl)⟩
  · rintro ⟨G, a, b⟩
    refine ⟨G, a, fun x y h => ?_⟩
    have h' : m x = y := h
    rw [← h']; exact b x

lemma rank_of_preceq {m ν : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x)
    (hν : ∀ x, ν (ν x) = x) (hfν : ∀ x, ν x ≠ x) (H : Preceq (gr ν hν hfν) (gr m hm hf)) :
    ∀ i j, i ≤ n → j ≤ n → rk ν i j ≤ rk m i j := by
  have key : ∀ i j, i ≤ j → j ≤ n → rk ν i j ≤ rk m i j := by
    intro i j hij hj
    have := ranks hm hf hν hfν (fun d d1 d2 d3 => (realizes_gr hν hfν d).1
      (H d d1 d2 ((realizes_gr hm hf d).2 d3))) _ i j hij hj rfl
    have a1 := rk_add_kk hm hij (hij.trans hj)
    have a2 := rk_add_kk hν hij (hij.trans hj)
    omega
  intro i j hi hj
  rcases le_total i j with h | h
  · exact key i j h hj
  · rw [rk_symm hm, rk_symm hν]; exact key j i h hi

lemma edges_sw {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x) {a b : Fin n}
    (h1 : a < b) (h2 : m a < m b) (h3 : a < m a) (g1 : ∀ x, sw m a b (sw m a b x) = x)
    (g2 : ∀ x, sw m a b x ≠ x) :
    Replace (gr (sw m a b) g1 g2) (gr m hm hf) s(a, m a) s(b, m b) s(a, m b) s(b, m a) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := sw_dist hm hf h1 h2 h3
  obtain ⟨v1, v2, v3, v4, v5⟩ := sw_vals hm hf h1 h2 h3
  refine ⟨rfl, rfl, ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ x y =>
  simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]
  show sw m a b x = y ↔ (m x = y ∧ _) ∨ _
  simp only [Sym2.eq_iff]
  by_cases x1 : x = a
  · subst x1; rw [v1]; constructor
    · rintro rfl; simp
    · rintro (⟨rfl, h⟩ | h)
      · simp at h
      · rcases h with (h | h) | (h | h)
        · exact h.2.symm
        · exact absurd h.1 d3
        · exact absurd h.1 d1
        · exact absurd h.1 d2
  by_cases x2 : x = b
  · subst x2; rw [v2]; constructor
    · rintro rfl; simp
    · rintro (⟨rfl, h⟩ | h)
      · simp at h
      · rcases h with (h | h) | (h | h)
        · exact absurd h.1 x1
        · exact absurd h.1 d5
        · exact h.2.symm
        · exact absurd h.1 d4
  by_cases x3 : x = m a
  · subst x3; rw [v3, hm]; constructor
    · rintro rfl; simp
    · rintro (⟨rfl, h⟩ | h)
      · simp at h
      · rcases h with (h | h) | (h | h)
        · exact absurd h.1 x1
        · exact absurd h.1 d6
        · exact absurd h.1 x2
        · exact h.2.symm
  by_cases x4 : x = m b
  · subst x4; rw [v4, hm]; constructor
    · rintro rfl; simp
    · rintro (⟨rfl, h⟩ | h)
      · simp at h
      · rcases h with (h | h) | (h | h)
        · exact absurd h.1 x1
        · exact h.2.symm
        · exact absurd h.1 x2
        · exact absurd h.1 x3
  rw [v5 x x1 x2 x3 x4]
  simp [x1, x2, x3, x4]

lemma switch_sw {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x) {a b : Fin n}
    (h1 : a < b) (h2 : m a < m b) (h3 : a < m a) (g1 : ∀ x, sw m a b (sw m a b x) = x)
    (g2 : ∀ x, sw m a b x ≠ x) : IsSwitch (gr (sw m a b) g1 g2) (gr m hm hf) := by
  have R := edges_sw hm hf h1 h2 h3 g1 g2
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := sw_dist hm hf h1 h2 h3
  rcases lt_or_gt_of_ne d4 with h | h
  · exact ⟨a, b, m a, m b, h1, h, h2, Or.inr (Or.inl R)⟩
  · rcases lt_or_gt_of_ne d5 with h' | h'
    · refine ⟨a, m a, b, m b, h3, h, h', Or.inr (Or.inr ?_)⟩
      rw [Sym2.eq_swap (a := m a) (b := b)]; exact R
    · refine ⟨a, m a, m b, b, h3, h2, h', Or.inl ?_⟩
      rw [Sym2.eq_swap (a := m a) (b := b), Sym2.eq_swap (a := m b) (b := b)]; exact R

/-- potential -/
def pot (m : Fin n → Fin n) : ℕ := ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), rk m i j

lemma chain {ν : Fin n → Fin n} (hν : ∀ x, ν (ν x) = x) (hfν : ∀ x, ν x ≠ x) :
    ∀ (K : ℕ) (m : Fin n → Fin n) (hm : ∀ x, m (m x) = x) (hf : ∀ x, m x ≠ x), pot m = K →
    (∀ i j, i ≤ n → j ≤ n → rk ν i j ≤ rk m i j) →
    ∃ (k : ℕ) (S : ℕ → SimpleGraph (Fin n)), S 0 = gr ν hν hfν ∧ S k = gr m hm hf ∧
      (∀ j ≤ k, IsPM (S j)) ∧ ∀ j < k, Preceq (S j) (S (j + 1)) ∧ IsSwitch (S j) (S (j + 1)) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro m hm hf hK H
  by_cases hne : ν = m
  · subst hne
    exact ⟨0, fun _ => gr ν hν hfν, rfl, rfl, fun _ _ => isPM_gr _ _, fun j hj => absurd hj (by omega)⟩
  obtain ⟨a, b, h1, h2, h3, h4⟩ := bruhat_step hm hf hν hfν hne H
  have g1 := sw_inv hm hf h1 h2 h3
  have g2 := sw_ne hm hf h1 h2 h3
  have r := rk_sw hm hf h1 h2 h3
  have hle : ∀ i j, rk (sw m a b) i j ≤ rk m i j := fun i j => by rw [r i j]; omega
  have hpot : pot (sw m a b) < pot m := by
    unfold pot
    refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => hle i j) ⟨a+1, by simp, ?_⟩
    refine sum_lt_sum (fun j _ => hle _ j) ⟨m a + 1, by simp, ?_⟩
    have h1' : (a:ℕ) < b := h1
    have h2' : (m a:ℕ) < m b := h2
    have := r (a+1) (m a + 1)
    rw [if_pos (by omega)] at this
    omega
  obtain ⟨k, S, s1, s2, s3, s4⟩ := ih _ (hK ▸ hpot) (sw m a b) g1 g2 rfl h4
  refine ⟨k+1, fun j => if j ≤ k then S j else gr m hm hf, by simp [s1], by simp, ?_, ?_⟩
  · intro j _
    by_cases hj : j ≤ k
    · simp only [hj, if_true]; exact s3 j hj
    · simp only [hj, if_false]; exact isPM_gr _ _
  · intro j hj
    by_cases hj' : j < k
    · simp only [show j ≤ k by omega, show j + 1 ≤ k by omega, if_true]; exact s4 j hj'
    · have : j = k := by omega
      subst this
      simp only [le_refl, if_true, show ¬ j + 1 ≤ j by omega, if_false, s2]
      refine ⟨fun d d1 _ d3 => ?_, switch_sw hm hf h1 h2 h3 g1 g2⟩
      rw [realizes_gr] at d3 ⊢
      exact exch hm hf h1 h2 h3 d1 d3

theorem solution : Statement := by
  have c11 : Conjecture11 := by
    intro n _ N M hN hM H
    obtain ⟨ν, hν, hfν, rfl⟩ := exists_fun hN
    obtain ⟨m, hm, hf, rfl⟩ := exists_fun hM
    exact chain hν hfν _ m hm hf rfl (rank_of_preceq hm hf hν hfν H)
  refine ⟨c11, ?_⟩
  intro n _ N M hN hM H H'
  obtain ⟨ν, hν, hfν, rfl⟩ := exists_fun hN
  obtain ⟨m, hm, hf, rfl⟩ := exists_fun hM
  have r1 := rank_of_preceq hm hf hν hfν H
  have r2 := rank_of_preceq hν hfν hm hf H'
  by_cases hne : ν = m
  · subst hne; rfl
  exfalso
  obtain ⟨a, b, h1, h2, h3, h4⟩ := bruhat_step hm hf hν hfν hne r1
  have h1' : (a:ℕ) < b := h1
  have h2' : (m a:ℕ) < m b := h2
  have e1 := h4 (a+1) (m a + 1) (by omega) (by omega)
  have e2 := r2 (a+1) (m a + 1) (by omega) (by omega)
  have e3 := rk_sw hm hf h1 h2 h3 (a+1) (m a + 1)
  rw [if_pos (by omega)] at e3
  omega

end Swarm
