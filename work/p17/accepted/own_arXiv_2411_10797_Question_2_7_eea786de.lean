import Mathlib

namespace Swarm

/-- The order sequence `os(G)` of a finite group `G`: the list of the orders of all elements of `G`
(with repetitions, so of length `|G|`), arranged in non-decreasing order. -/
noncomputable def orderSeq (G : Type) [Group G] [Fintype G] : List ℕ :=
  ((Finset.univ : Finset G).val.map orderOf).sort (· ≤ ·)

/-- `s` dominates `t`: the sequences have the same length and each entry of `s` is at least the
corresponding entry of `t`. -/
def Dominates (s t : List ℕ) : Prop := List.Forall₂ (fun a b => b ≤ a) s t

/-- The set of the order sequences of all groups of order `n`. -/
def orderSeqs (n : ℕ) : Set (List ℕ) :=
  {s | ∃ (G : Type) (_ : Group G) (_ : Fintype G), Fintype.card G = n ∧ s = orderSeq G}

/-- `s` is a minimal element of the poset of the order sequences of all groups of order `n`,
ordered by domination: it belongs to the poset, and the only member of the poset
dominated by `s` is `s` itself. -/
def IsMinimalOrderSeq (n : ℕ) (s : List ℕ) : Prop :=
  s ∈ orderSeqs n ∧ ∀ t ∈ orderSeqs n, Dominates s t → t = s

/-- Question 2.7 of M.-S. Lazorec, "On two problems about order sequences of finite groups",
arXiv:2411.10797, read as an assertion: if `n` is a positive integer and `G` is a simple group of
order `n`, then `os(G)` is a minimal element in the poset formed of the order sequences of
all groups of order `n` with respect to the domination relation. -/
def Statement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (G : Type) [Group G] [Fintype G], IsSimpleGroup G → Fintype.card G = n →
    IsMinimalOrderSeq n (orderSeq G)

/-! ### Domination from counting -/

lemma forall₂_of_count : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
    l₁.length = l₂.length →
    (∀ k, l₁.countP (fun x => decide (x ≤ k)) ≤ l₂.countP (fun x => decide (x ≤ k))) →
    List.Forall₂ (fun a b => b ≤ a) l₁ l₂
  | [], [], _, _, _, _ => List.Forall₂.nil
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, hl, hc => by
    rw [List.pairwise_cons] at h₁ h₂
    have hba : b ≤ a := by
      by_contra hlt
      push Not at hlt
      have h := hc a
      have h0 : (b :: l₂).countP (fun x => decide (x ≤ a)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa using hlt
        · have := h₂.1 x hx
          simp; omega
      rw [h0, List.countP_cons] at h
      simp at h
    refine List.Forall₂.cons hba (forall₂_of_count l₁ l₂ h₁.2 h₂.2 (by simpa using hl) ?_)
    intro k
    by_cases hk : a ≤ k
    · have h := hc k
      rw [List.countP_cons, List.countP_cons] at h
      simpa [hk, hba.trans hk] using h
    · have h0 : l₁.countP (fun x => decide (x ≤ k)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have := h₁.1 x hx
        simp; omega
      omega

lemma countP_orderSeq (G : Type) [Group G] [Fintype G] (k : ℕ) :
    (orderSeq G).countP (fun x => decide (x ≤ k)) =
      (Finset.univ.filter fun g : G => orderOf g ≤ k).card := by
  have : ((orderSeq G : List ℕ) : Multiset ℕ) = (Finset.univ : Finset G).val.map orderOf :=
    Multiset.sort_eq _ _
  have h2 : (orderSeq G).countP (fun x => decide (x ≤ k)) =
      Multiset.countP (fun x => x ≤ k) ((orderSeq G : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_countP]
  rw [h2, this, Multiset.countP_map]
  rfl

lemma dominates_of_card (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H]
    (hc : Fintype.card G = Fintype.card H)
    (h : ∀ k, (Finset.univ.filter fun g : G => orderOf g ≤ k).card ≤
      (Finset.univ.filter fun g : H => orderOf g ≤ k).card) :
    Dominates (orderSeq G) (orderSeq H) := by
  apply forall₂_of_count
  · exact Multiset.pairwise_sort _ _
  · exact Multiset.pairwise_sort _ _
  · simpa [orderSeq] using hc
  · intro k
    rw [countP_orderSeq, countP_orderSeq]
    exact h k

/-! ### Counting in `A₈` -/

/-- The cycle types of the even permutations of 8 points. -/
def types : Finset (Multiset ℕ) :=
  {0, {3}, {2,2}, {5}, {3,3}, {2,2,2,2}, {4,2}, {7}, {3,2,2}, {5,3}, {6,2}, {4,4}}

/-- All multisets of integers `≥ 2` with sum at most `n` (with repetitions; `f` is fuel). -/
def enum : ℕ → ℕ → List (Multiset ℕ)
  | 0, _ => [0]
  | f + 1, n => 0 :: ((List.range (n + 1)).filter (fun a => 2 ≤ a)).flatMap
      (fun a => (enum f (n - a)).map (fun m => a ::ₘ m))

lemma mem_enum : ∀ (f n : ℕ) (m : Multiset ℕ), n ≤ f → m.sum ≤ n → (∀ a ∈ m, 2 ≤ a) →
    m ∈ enum f n
  | 0, n, m, hf, hs, h2 => by
    rcases Multiset.empty_or_exists_mem m with rfl | ⟨a, ha⟩
    · simp [enum]
    · have := h2 a ha
      have := Multiset.le_sum_of_mem ha
      omega
  | f + 1, n, m, hf, hs, h2 => by
    rcases Multiset.empty_or_exists_mem m with rfl | ⟨a, ha⟩
    · simp [enum]
    · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem ha
      have ha2 := h2 a ha
      rw [Multiset.sum_cons] at hs
      simp only [enum, List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_range,
        List.mem_map, decide_eq_true_eq]
      refine Or.inr ⟨a, ⟨by omega, ha2⟩, m', ?_, rfl⟩
      exact mem_enum f (n - a) m' (by omega) (by omega)
        (fun b hb => h2 b (Multiset.mem_cons_of_mem hb))

lemma enum_types : ∀ m ∈ enum 8 8, (m.sum + Multiset.card m) % 2 = 0 → m ∈ types := by
  decide +kernel

lemma type_mem (g : alternatingGroup (Fin 8)) : (g : Equiv.Perm (Fin 8)).cycleType ∈ types := by
  have hs : Equiv.Perm.sign (g : Equiv.Perm (Fin 8)) = 1 := g.2
  rw [Equiv.Perm.sign_of_cycleType] at hs
  refine enum_types _ (mem_enum 8 8 _ le_rfl ?_ ?_) ?_
  · rw [Equiv.Perm.sum_cycleType]
    simpa using Finset.card_le_univ (g : Equiv.Perm (Fin 8)).support
  · intro a ha
    exact Equiv.Perm.two_le_of_mem_cycleType ha
  · exact Nat.even_iff.1 ((neg_one_pow_eq_one_iff_even (by decide)).1 hs)

/-- An upper bound for the number of permutations of 8 points of cycle type `m`. -/
def typeCount (m : Multiset ℕ) : ℕ :=
  Nat.factorial 8 / (Nat.factorial (8 - m.sum) * m.prod *
    (∏ n ∈ m.toFinset, Nat.factorial (m.count n)))

lemma card_type_le (m : Multiset ℕ) :
    (Finset.univ.filter fun g : alternatingGroup (Fin 8) =>
      (g : Equiv.Perm (Fin 8)).cycleType = m).card ≤ typeCount m := by
  rw [AlternatingGroup.card_of_cycleType]
  split_ifs
  · simp [typeCount, mul_assoc]
  · exact Nat.zero_le _

lemma card_A8_le (k : ℕ) :
    (Finset.univ.filter fun g : alternatingGroup (Fin 8) => orderOf g ≤ k).card ≤
      ∑ m ∈ types.filter (fun m => m.lcm ≤ k), typeCount m := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun g : alternatingGroup (Fin 8) => (g : Equiv.Perm (Fin 8)).cycleType)
    (t := types.filter (fun m => m.lcm ≤ k))]
  · apply Finset.sum_le_sum
    intro m _
    refine le_trans (Finset.card_le_card ?_) (card_type_le m)
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.2
  · intro g hg
    have hg' : orderOf g ≤ k := by simpa using hg
    have : (g : Equiv.Perm (Fin 8)).cycleType ∈ types.filter (fun m => m.lcm ≤ k) := by
      rw [Finset.mem_filter]
      refine ⟨type_mem g, ?_⟩
      rw [Equiv.Perm.lcm_cycleType, Subgroup.orderOf_coe]
      exact hg'
    exact this

lemma A8_bounds : ∀ k < 15, (∑ m ∈ types.filter (fun m => m.lcm ≤ k), typeCount m) ≤
    [0, 1, 316, 1548, 5328, 6672, 11712, 17472, 17472, 17472, 17472, 17472, 17472, 17472,
      17472].getD k 0 := by
  decide +kernel

lemma card_A8 : Fintype.card (alternatingGroup (Fin 8)) = 20160 := by
  rw [← Nat.card_eq_fintype_card, nat_card_alternatingGroup]
  simp [Nat.factorial]

/-! ### The field with four elements -/

/-- The field with four elements `0, 1, w, w + 1`. -/
inductive K | o | i | w | v
  deriving DecidableEq

namespace K

instance : Fintype K := ⟨{o, i, w, v}, by intro x; cases x <;> decide⟩

/-- Addition. -/
def add : K → K → K
  | o, x => x
  | i, o => i | i, i => o | i, w => v | i, v => w
  | w, o => w | w, i => v | w, w => o | w, v => i
  | v, o => v | v, i => w | v, w => i | v, v => o

/-- Multiplication. -/
def mul : K → K → K
  | o, _ => o
  | i, x => x
  | w, o => o | w, i => w | w, w => v | w, v => i
  | v, o => o | v, i => v | v, w => i | v, v => w

instance : Add K := ⟨add⟩
instance : Mul K := ⟨mul⟩
instance : Zero K := ⟨o⟩
instance : One K := ⟨i⟩
instance : Neg K := ⟨id⟩

instance : CommRing K where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  neg_add_cancel := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

end K

/-! ### Counting in `PSL(3, 4)` -/

open Matrix

/-- `SL(3, 4)`. -/
abbrev S := SpecialLinearGroup (Fin 3) K

/-- `PSL(3, 4)`, the quotient of `SL(3, 4)` by its centre. -/
abbrev P := S ⧸ Subgroup.center S

/-- The nine entries of a matrix, row by row. -/
abbrev T := K × K × K × K × K × K × K × K × K

/-- Sum of a function over the four elements of the field. -/
def sumK (f : K → ℕ) : ℕ := f .o + f .i + f .w + f .v

lemma sum_K (f : K → ℕ) : ∑ x, f x = sumK f := by
  have : (Finset.univ : Finset K) = {.o, .i, .w, .v} := rfl
  rw [this]
  simp [sumK, add_assoc]

/-- The matrix with given entries. -/
def toM (x : T) : Matrix (Fin 3) (Fin 3) K :=
  !![x.1, x.2.1, x.2.2.1; x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1;
     x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2]

/-- The entries of a matrix. -/
def ofM (A : Matrix (Fin 3) (Fin 3) K) : T :=
  (A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2)

lemma toM_ofM (A : Matrix (Fin 3) (Fin 3) K) : toM (ofM A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma ofM_toM (x : T) : ofM (toM x) = x := rfl

/-- An exponent `e` for which `A ^ e` is scalar when `det A = 1`, in terms of the trace `t` of `A`,
the sum `s` of its principal 2-minors, and whether `A * A` is scalar (`sq`). -/
def expo (t s : K) (sq : Bool) : ℕ :=
  match t, s with
  | .o, .o => 3
  | .o, _ => 7
  | _, .o => 7
  | .i, .i => bif sq then 2 else 4
  | .w, .v => bif sq then 2 else 4
  | .v, .w => bif sq then 2 else 4
  | _, _ => 5

/-- Evaluate `f` at `x`, forcing the evaluation of `x`. -/
def bindK {α : Type} (x : K) (f : K → α) : α :=
  match x with
  | .o => f .o
  | .i => f .i
  | .w => f .w
  | .v => f .v

lemma bindK_eq {α : Type} (x : K) (f : K → α) : bindK x f = f x := by cases x <;> rfl

/-- Equality test. -/
def eqK : K → K → Bool
  | .o, .o => true
  | .i, .i => true
  | .w, .w => true
  | .v, .v => true
  | _, _ => false

lemma eqK_iff (x y : K) : eqK x y = true ↔ x = y := by cases x <;> cases y <;> decide

open K in
/-- Whether the square of the matrix is scalar. -/
def sqK (a b c d e f g h l : K) : Bool :=
  eqK (add (mul a b) (add (mul b e) (mul c h))) .o &&
  (eqK (add (mul a c) (add (mul b f) (mul c l))) .o &&
  (eqK (add (mul d a) (add (mul e d) (mul f g))) .o &&
  (eqK (add (mul d c) (add (mul e f) (mul f l))) .o &&
  (eqK (add (mul g a) (add (mul h d) (mul l g))) .o &&
  (eqK (add (mul g b) (add (mul h e) (mul l h))) .o &&
  (eqK (add (mul a a) (add (mul b d) (mul c g))) (add (mul d b) (add (mul e e) (mul f h))) &&
   eqK (add (mul a a) (add (mul b d) (mul c g))) (add (mul g c) (add (mul h f) (mul l l)))))))))

/-- The determinant (in characteristic 2). -/
def detK (x : T) : K :=
  let (a, b, c, d, e, f, g, h, l) := x
  g * (b * f + c * e) + h * (a * f + c * d) + l * (a * e + b * d)

/-- The trace. -/
def trK (x : T) : K :=
  let (a, _, _, _, e, _, _, _, l) := x
  a + e + l

/-- The sum of the principal 2-minors (in characteristic 2). -/
def smK (x : T) : K :=
  let (a, b, c, d, e, f, g, h, l) := x
  (a * e + b * d) + l * (a + e) + (c * g + f * h)

/-- The exponent attached to a matrix. -/
def ex (x : T) : ℕ :=
  expo (trK x) (smK x)
    (let (a, b, c, d, e, f, g, h, l) := x; sqK a b c d e f g h l)

/-- The weight of a matrix: `2 ^ (20 * e)` if the determinant is 1, and 0 otherwise. -/
def wt (x : T) : ℕ := if detK x = 1 then 2 ^ (20 * ex x) else 0

/-- `2 ^ (20 * e)` if `x` is one, else 0. -/
def leaf (x : K) (e : ℕ) : ℕ :=
  match x with
  | .i => Nat.pow 2 (Nat.mul 20 e)
  | _ => 0

/-- Sum over the four elements, in raw form for evaluation in the kernel. -/
def sumR (f : K → ℕ) : ℕ := Nat.add (Nat.add (f .o) (f .i)) (Nat.add (f .w) (f .v))

lemma sumR_eq (f : K → ℕ) : sumR f = ∑ x, f x := by
  rw [sum_K]
  show f .o + f .i + (f .w + f .v) = f .o + f .i + f .w + f .v
  omega

open K in
/-- The sum of the weights of all matrices with first row `a, b, *`, organised for evaluation. -/
def tot (a b : K) : ℕ :=
  sumR fun c => sumR fun d => sumR fun e => sumR fun f =>
    bindK (add (mul b f) (mul c e)) fun p => bindK (add (mul a f) (mul c d)) fun q =>
    bindK (add (mul a e) (mul b d)) fun r => bindK (add a e) fun m =>
    sumR fun g => sumR fun h => bindK (add (mul g p) (mul h q)) fun u =>
      bindK (add (mul c g) (mul f h)) fun z =>
      sumR fun l =>
        leaf (add u (mul l r))
          (expo (add m l) (add (add r (mul l m)) z) (sqK a b c d e f g h l))

/-- The histogram of exponents over `SL(3, 4)`, packed in one number. -/
def total : ℕ :=
  948 * (2 ^ 20) ^ 2 + 6720 * (2 ^ 20) ^ 3 + 11340 * (2 ^ 20) ^ 4 + 24192 * (2 ^ 20) ^ 5 +
    17280 * (2 ^ 20) ^ 7

lemma tot_eq : (sumR fun a => sumR fun b => tot a b) = total := by decide +kernel

lemma leaf_eq (x : K) (e : ℕ) : leaf x e = if x = 1 then 2 ^ (20 * e) else 0 := by
  cases x <;> rfl

lemma wt_eq (a b c d e f g h l : K) :
    wt (a, b, c, d, e, f, g, h, l) =
      leaf (K.add (K.add (K.mul g (K.add (K.mul b f) (K.mul c e)))
          (K.mul h (K.add (K.mul a f) (K.mul c d))))
          (K.mul l (K.add (K.mul a e) (K.mul b d))))
        (expo (K.add (K.add a e) l)
          (K.add (K.add (K.add (K.mul a e) (K.mul b d)) (K.mul l (K.add a e)))
            (K.add (K.mul c g) (K.mul f h)))
          (sqK a b c d e f g h l)) := by
  rw [leaf_eq]; rfl

lemma sum_wt : ∑ x : T, wt x = total := by
  rw [← tot_eq]
  simp only [Fintype.sum_prod_type, tot, bindK_eq, wt_eq, sumR_eq]

/-- The number of matrices of determinant 1 with exponent `n`. -/
def cnt (n : ℕ) : ℕ := (Finset.univ.filter fun x : T => detK x = 1 ∧ ex x = n).card

lemma cnt_def (n : ℕ) :
    cnt n = (Finset.univ.filter fun x : T => detK x = 1 ∧ ex x = n).card := rfl

lemma cnt_lt (n : ℕ) : cnt n < 2 ^ 20 := by
  refine lt_of_le_of_lt (Finset.card_le_univ _) ?_
  have : Fintype.card K = 4 := rfl
  simp [Fintype.card_prod, this]

lemma expo_mem (t s : K) (q : Bool) :
    expo t s q = 2 ∨ expo t s q = 3 ∨ expo t s q = 4 ∨ expo t s q = 5 ∨ expo t s q = 7 := by
  cases t <;> cases s <;> cases q <;> decide

lemma wt_split (x : T) : wt x = ∑ n ∈ ({2, 3, 4, 5, 7} : Finset ℕ),
    if detK x = 1 ∧ ex x = n then 2 ^ (20 * n) else 0 := by
  unfold wt
  by_cases h : detK x = 1
  · have := expo_mem (trK x) (smK x)
      (let (a, b, c, d, e, f, g, h, l) := x; sqK a b c d e f g h l)
    change ex x = 2 ∨ ex x = 3 ∨ ex x = 4 ∨ ex x = 5 ∨ ex x = 7 at this
    rcases this with h' | h' | h' | h' | h' <;> simp [h, h']
  · simp [h]

lemma sum_ite (n : ℕ) :
    (∑ x : T, if detK x = 1 ∧ ex x = n then 2 ^ (20 * n) else 0) = cnt n * 2 ^ (20 * n) := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rfl

attribute [irreducible] cnt

lemma sum_five (F : ℕ → ℕ) : ∑ n ∈ ({2, 3, 4, 5, 7} : Finset ℕ), F n =
    F 2 + F 3 + F 4 + F 5 + F 7 := by
  simp [add_assoc]

lemma cnt_sum' : ∑ n ∈ ({2, 3, 4, 5, 7} : Finset ℕ), cnt n * 2 ^ (20 * n) = total :=
  calc _ = ∑ n ∈ ({2, 3, 4, 5, 7} : Finset ℕ),
          ∑ x : T, (if detK x = 1 ∧ ex x = n then 2 ^ (20 * n) else 0) :=
        Finset.sum_congr rfl (fun n _ => (sum_ite n).symm)
    _ = ∑ x : T, ∑ n ∈ ({2, 3, 4, 5, 7} : Finset ℕ),
          (if detK x = 1 ∧ ex x = n then 2 ^ (20 * n) else 0) := Finset.sum_comm
    _ = ∑ x : T, wt x := Finset.sum_congr rfl (fun x _ => (wt_split x).symm)
    _ = total := sum_wt

lemma dig (B x y r s : ℕ) (hx : x < B) (hr : r < B) (h : x + B * y = r + B * s) : x = r ∧ y = s := by
  have h1 := congrArg (· % B) h
  have h2 := congrArg (· / B) h
  have hB : 0 < B := by omega
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hr] at h1
  simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hr, zero_add] at h2
  exact ⟨h1, h2⟩

lemma digits (B c2 c3 c4 c5 c7 : ℕ) (hB : 60000 < B) (h2 : c2 < B) (h3 : c3 < B) (h4 : c4 < B)
    (h5 : c5 < B)
    (h : c2 * B ^ 2 + c3 * B ^ 3 + c4 * B ^ 4 + c5 * B ^ 5 + c7 * B ^ 7 =
      948 * B ^ 2 + 6720 * B ^ 3 + 11340 * B ^ 4 + 24192 * B ^ 5 + 17280 * B ^ 7) :
    c2 = 948 ∧ c3 = 6720 ∧ c4 = 11340 ∧ c5 = 24192 ∧ c7 = 17280 := by
  have h' : c2 + B * (c3 + B * (c4 + B * (c5 + B * (0 + B * c7)))) =
      948 + B * (6720 + B * (11340 + B * (24192 + B * (0 + B * 17280)))) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < B ^ 2 by positivity)
    linarith
  obtain ⟨a, h'⟩ := dig _ _ _ _ _ h2 (by omega) h'
  obtain ⟨b, h'⟩ := dig _ _ _ _ _ h3 (by omega) h'
  obtain ⟨c, h'⟩ := dig _ _ _ _ _ h4 (by omega) h'
  obtain ⟨d, h'⟩ := dig _ _ _ _ _ h5 (by omega) h'
  obtain ⟨_, h'⟩ := dig _ _ _ _ _ (by omega) (by omega) h'
  exact ⟨a, b, c, d, h'⟩

lemma digits' (f : ℕ → ℕ) (hf : ∀ n, f n < 2 ^ 20)
    (h : ∑ n ∈ ({2, 3, 4, 5, 7} : Finset ℕ), f n * 2 ^ (20 * n) = total) :
    f 2 = 948 ∧ f 3 = 6720 ∧ f 4 = 11340 ∧ f 5 = 24192 ∧ f 7 = 17280 := by
  rw [sum_five, total] at h
  simp only [pow_mul] at h
  exact digits (2 ^ 20) _ _ _ _ _ (by norm_num) (hf 2) (hf 3) (hf 4) (hf 5) h

lemma cnts : cnt 2 = 948 ∧ cnt 3 = 6720 ∧ cnt 4 = 11340 ∧ cnt 5 = 24192 ∧ cnt 7 = 17280 :=
  digits' cnt cnt_lt cnt_sum'

/-! #### Powers of a matrix of determinant one -/

lemma neg_K (x : K) : -x = x := rfl

lemma det_toM (x : T) : (toM x).det = detK x := by
  obtain ⟨a, b, c, d, e, f, g, h, l⟩ := x
  simp only [toM, detK, Matrix.det_fin_three, sub_eq_add_neg, neg_K, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma two_K (x : K) : x + x = 0 := by cases x <;> rfl

/-- Cayley-Hamilton for a matrix of determinant 1. -/
lemma cube (x : T) (hx : detK x = 1) :
    toM x * (toM x * toM x) = trK x • (toM x * toM x) + smK x • toM x + 1 := by
  have key : toM x * (toM x * toM x) =
      trK x • (toM x * toM x) + smK x • toM x + detK x • (1 : Matrix (Fin 3) (Fin 3) K) := by
    obtain ⟨a, b, c, d, e, f, g, h, l⟩ := x
    have h2 : (2 : K) = 0 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toM, trK, smK, detK, Matrix.mul_apply, Fin.sum_univ_three] <;>
      rw [← sub_eq_zero] <;> ring_nf <;>
      simp only [h2, mul_zero, neg_zero, sub_zero]
  rw [key, hx, one_smul]

/-- Multiplying `α A² + β A + γ` by `A`, on coefficients. -/
def step (t s : K) (y : K × K × K) : K × K × K := (y.1 * t + y.2.1, y.1 * s + y.2.2, y.1)

/-- The matrix `α A² + β A + γ`. -/
def ev (A : Matrix (Fin 3) (Fin 3) K) (y : K × K × K) : Matrix (Fin 3) (Fin 3) K :=
  y.1 • (A * A) + y.2.1 • A + y.2.2 • 1

lemma mul_ev (x : T) (hx : detK x = 1) (y : K × K × K) :
    toM x * ev (toM x) y = ev (toM x) (step (trK x) (smK x) y) := by
  simp only [ev, step, mul_add, Matrix.mul_smul, cube x hx, Matrix.mul_one]
  simp only [smul_add, add_smul, mul_smul]
  abel

lemma pow_ev (x : T) (hx : detK x = 1) (n : ℕ) :
    toM x ^ n = ev (toM x) ((step (trK x) (smK x))^[n] (0, 0, 1)) := by
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [pow_succ', ih, mul_ev x hx, Function.iterate_succ_apply']

lemma expo_scalar : ∀ (t s : K) (q : Bool), expo t s q ≠ 2 →
    ((step t s)^[expo t s q] (0, 0, 1)).1 = 0 ∧ ((step t s)^[expo t s q] (0, 0, 1)).2.1 = 0 := by
  decide

lemma expo_two : ∀ (t s : K) (q : Bool), expo t s q = 2 → q = true := by
  decide

lemma pow_scalar (x : T) (hx : detK x = 1) : ∃ r : K, toM x ^ ex x = r • 1 := by
  by_cases h2 : ex x = 2
  · have hq := expo_two _ _ _ h2
    obtain ⟨a, b, c, d, e, f, g, h, l⟩ := x
    simp only [sqK, Bool.and_eq_true, eqK_iff] at hq
    obtain ⟨h1, h3, h4, h5, h6, h7, h8, h9⟩ := hq
    refine ⟨a * a + (b * d + c * g), ?_⟩
    rw [h2, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [toM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply] <;>
      simp [add_assoc]
    · exact h1
    · exact h3
    · exact h4
    · exact h8.symm
    · exact h5
    · exact h6
    · exact h7
    · exact h9.symm
  · obtain ⟨h1, h3⟩ := expo_scalar _ _ _ h2
    refine ⟨((step (trK x) (smK x))^[ex x] (0, 0, 1)).2.2, ?_⟩
    rw [pow_ev x hx]
    unfold ev
    unfold ex
    rw [h1, h3]
    simp

/-- The element of `SL(3, 4)` with given entries. -/
def toS (x : {x : T // detK x = 1}) : S := ⟨toM x.1, by rw [det_toM]; exact x.2⟩

lemma toS_bij : Function.Bijective toS := by
  constructor
  · intro x y h
    have h' : toM x.1 = toM y.1 := congrArg Subtype.val h
    apply Subtype.ext
    rw [← ofM_toM x.1, h', ofM_toM]
  · intro A
    refine ⟨⟨ofM A.1, ?_⟩, ?_⟩
    · rw [← det_toM, toM_ofM]; exact A.2
    · exact Subtype.ext (toM_ofM A.1)

lemma pow_center (x : {x : T // detK x = 1}) : toS x ^ ex x.1 ∈ Subgroup.center S := by
  obtain ⟨r, hr⟩ := pow_scalar x.1 x.2
  rw [Subgroup.mem_center_iff]
  intro B
  apply Subtype.ext
  have hp : (toS x ^ ex x.1).1 = r • 1 := (Matrix.SpecialLinearGroup.coe_pow (toS x) _).trans hr
  change B.1 * (toS x ^ ex x.1).1 = (toS x ^ ex x.1).1 * B.1
  rw [hp]
  simp

lemma order_le (x : {x : T // detK x = 1}) : orderOf ((toS x : S) : P) ≤ ex x.1 := by
  apply orderOf_le_of_pow_eq_one
  · have := expo_mem (trK x.1) (smK x.1)
      (let (a, b, c, d, e, f, g, h, l) := x.1; sqK a b c d e f g h l)
    change ex x.1 = 2 ∨ ex x.1 = 3 ∨ ex x.1 = 4 ∨ ex x.1 = 5 ∨ ex x.1 = 7 at this
    omega
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact pow_center x

lemma card_center : Nat.card (Subgroup.center S) = 3 := by
  rw [Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity' (n := Fin 3) (R := K) 0).toEquiv]
  have e : rootsOfUnity (Fintype.card (Fin 3)) K ≃ {x : K // x ≠ 0} :=
    { toFun := fun u => ⟨(u.1 : K), by
        intro h
        have h1 := u.1.mul_inv
        rw [h, zero_mul] at h1
        exact absurd h1 (by decide)⟩
      invFun := fun x => ⟨⟨x.1, x.1 * x.1, by
          have := x.2; revert this; generalize x.1 = y; revert y; decide, by
          have := x.2; revert this; generalize x.1 = y; revert y; decide⟩, by
          rw [mem_rootsOfUnity]
          apply Units.ext
          rw [Units.val_pow_eq_pow_val]
          have := x.2
          simp only [Fintype.card_fin, Units.val_one, pow_succ, pow_zero, one_mul]
          revert this; generalize x.1 = y; revert y; decide⟩
      left_inv := fun u => by apply Subtype.ext; apply Units.ext; rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

noncomputable instance : Fintype P := Fintype.ofFinite P

lemma card_fiber (Q : Set P) :
    Nat.card {x : {x : T // detK x = 1} // ((toS x : S) : P) ∈ Q} = 3 * Nat.card Q := by
  have h1 := Nat.card_congr
    (QuotientGroup.preimageMkEquivSubgroupProdSet (Subgroup.center S) Q)
  rw [Nat.card_prod, card_center] at h1
  rw [← h1]
  exact Nat.card_congr ((Equiv.ofBijective toS toS_bij).subtypeEquiv (fun _ => Iff.rfl))

lemma nat_card_filter {α : Type} [Fintype α] (q : α → Prop) [DecidablePred q] :
    Nat.card {x : α // q x} = (Finset.univ.filter q).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma le_card_P (s : Finset ℕ) (k : ℕ) (hs : ∀ n ∈ s, n ≤ k) :
    ∑ n ∈ s, cnt n ≤ 3 * (Finset.univ.filter fun g : P => orderOf g ≤ k).card := by
  have h1 : (Finset.univ.filter fun g : P => orderOf g ≤ k).card =
      Nat.card {g : P | orderOf g ≤ k} := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1
    ext g; simp
  rw [h1, ← card_fiber]
  have h2 : ∑ n ∈ s, cnt n = (Finset.univ.filter fun x : T => detK x = 1 ∧ ex x ∈ s).card := by
    have hm : ∀ x ∈ (Finset.univ.filter fun x : T => detK x = 1 ∧ ex x ∈ s), ex x ∈ s := by
      intro x hx
      exact (Finset.mem_filter.1 hx).2.2
    refine Eq.trans ?_ (Finset.card_eq_sum_card_fiberwise hm).symm
    refine Finset.sum_congr rfl (fun n hn => (cnt_def n).trans (congrArg Finset.card ?_))
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨⟨a, hn⟩, rfl⟩
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  rw [h2, ← nat_card_filter]
  apply Nat.card_le_card_of_injective
    (f := fun x : {x : T // detK x = 1 ∧ ex x ∈ s} =>
      (⟨⟨x.1, x.2.1⟩, (order_le ⟨x.1, x.2.1⟩).trans (hs _ x.2.2)⟩ :
        {x : {x : T // detK x = 1} // ((toS x : S) : P) ∈ {g : P | orderOf g ≤ k}}))
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z => z.1.1) h

lemma card_S : Nat.card {x : T // detK x = 1} = 60480 := by
  have h : (Finset.univ.filter fun x : T => detK x = 1).card =
      ∑ n ∈ ({2, 3, 4, 5, 7} : Finset ℕ), cnt n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ex) (t := ({2, 3, 4, 5, 7} : Finset ℕ))]
    · apply Finset.sum_congr rfl
      intro n _
      rw [cnt_def, Finset.filter_filter]
    · intro x _
      have := expo_mem (trK x) (smK x)
        (let (a, b, c, d, e, f, g, h, l) := x; sqK a b c d e f g h l)
      change ex x = 2 ∨ ex x = 3 ∨ ex x = 4 ∨ ex x = 5 ∨ ex x = 7 at this
      simpa using this
  obtain ⟨h2, h3, h4, h5, h7⟩ := cnts
  rw [nat_card_filter, h, sum_five, h2, h3, h4, h5, h7]

lemma card_P : Fintype.card P = 20160 := by
  have h := card_fiber Set.univ
  have h1 : Nat.card {x : {x : T // detK x = 1} // ((toS x : S) : P) ∈ (Set.univ : Set P)} =
      Nat.card {x : T // detK x = 1} :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Set.mem_univ _))
  rw [h1, card_S, Nat.card_congr (Equiv.Set.univ P), Nat.card_eq_fintype_card] at h
  omega

/-! ### Conclusion -/

lemma P_two : 316 ≤ (Finset.univ.filter fun g : P => orderOf g ≤ 2).card := by
  have h := le_card_P {2} 2 (by simp)
  rw [Finset.sum_singleton, cnts.1] at h
  omega

lemma P_three : 2556 ≤ (Finset.univ.filter fun g : P => orderOf g ≤ 3).card := by
  have h := le_card_P {2, 3} 3 (by simp)
  rw [Finset.sum_pair (by decide), cnts.1, cnts.2.1] at h
  omega

lemma P_four : 6336 ≤ (Finset.univ.filter fun g : P => orderOf g ≤ 4).card := by
  have h := le_card_P {2, 3, 4} 4 (by simp)
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    cnts.1, cnts.2.1, cnts.2.2.1] at h
  omega

lemma P_five : 14400 ≤ (Finset.univ.filter fun g : P => orderOf g ≤ 5).card := by
  have h := le_card_P {2, 3, 4, 5} 5 (by simp)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    cnts.1, cnts.2.1, cnts.2.2.1, cnts.2.2.2.1] at h
  omega

lemma P_seven : 20160 ≤ (Finset.univ.filter fun g : P => orderOf g ≤ 7).card := by
  have h := le_card_P {2, 3, 4, 5, 7} 7 (by simp)
  rw [sum_five, cnts.1, cnts.2.1, cnts.2.2.1, cnts.2.2.2.1, cnts.2.2.2.2] at h
  omega

lemma P_mono {j k : ℕ} (h : j ≤ k) : (Finset.univ.filter fun g : P => orderOf g ≤ j).card ≤
    (Finset.univ.filter fun g : P => orderOf g ≤ k).card := by
  apply Finset.card_le_card
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  exact hg.trans h

lemma A8_le_P (k : ℕ) :
    (Finset.univ.filter fun g : alternatingGroup (Fin 8) => orderOf g ≤ k).card ≤
      (Finset.univ.filter fun g : P => orderOf g ≤ k).card := by
  by_cases hk : 7 ≤ k
  · calc _ ≤ Fintype.card (alternatingGroup (Fin 8)) := Finset.card_le_univ _
      _ = 20160 := card_A8
      _ ≤ _ := P_seven
      _ ≤ _ := P_mono hk
  · have h := (card_A8_le k).trans (A8_bounds k (by omega))
    refine h.trans ?_
    have h1 : 1 ≤ (Finset.univ.filter fun g : P => orderOf g ≤ 1).card :=
      Finset.card_pos.2 ⟨1, by simp⟩
    have h2 := P_two
    have h3 := P_three
    have h4 := P_four
    have h5 := P_five
    have h6 := P_mono (show 5 ≤ 6 by norm_num)
    push Not at hk
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega

/-- `os(A₈)` dominates `os(PSL(3,4))`. -/
theorem A8_dominates : Dominates (orderSeq (alternatingGroup (Fin 8))) (orderSeq P) :=
  dominates_of_card _ _ (card_A8.trans card_P.symm) A8_le_P

/-- The two order sequences are different. -/
theorem orderSeq_ne : orderSeq P ≠ orderSeq (alternatingGroup (Fin 8)) := by
  intro h
  have h1 := countP_orderSeq P 3
  rw [h, countP_orderSeq] at h1
  have h2 := (card_A8_le 3).trans (A8_bounds 3 (by omega))
  have h3 := P_three
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h2
  omega

/-- The answer to Question 2.7 is negative: for `n = 20160` the simple group `A₈` has an order
sequence that properly dominates the order sequence of `PSL(3, 4)`. -/
theorem solution : ¬ Statement := by
  intro h
  have hs : IsSimpleGroup (alternatingGroup (Fin 8)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have h1 := (h 20160 (by norm_num) (alternatingGroup (Fin 8)) hs card_A8).2 (orderSeq P)
    ⟨P, inferInstance, inferInstance, card_P, rfl⟩ A8_dominates
  exact orderSeq_ne h1

end Swarm
