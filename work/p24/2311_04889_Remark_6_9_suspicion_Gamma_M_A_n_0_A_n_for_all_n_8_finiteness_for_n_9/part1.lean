import Mathlib

namespace Swarm

open Equiv

/-! ## Definitions (Definitions 3.1 and 6.1 of arXiv:2311.04889) -/

/-- The relators of the homogeneous solution group of the linear system `M x = 0` over `ZMod 2`
(Definition 3.1 with `b = 0`, where `γ = 1`): `x_i ^ 2`; the commutator of `x_i` and `x_j` whenever
the variables `i` and `j` occur together in some equation `k`; and, for every equation `k`, the
product of the variables occurring in it (in any order: they commute by the previous relators). -/
inductive SolRel {m n : Type*} (M : Matrix m n (ZMod 2)) : FreeGroup n → Prop
  | sq (i : n) : SolRel M (FreeGroup.of i ^ 2)
  | comm (k : m) (i j : n) (hi : M k i = 1) (hj : M k j = 1) :
      SolRel M (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹)
  | row (k : m) (L : List n) (hL : L.Nodup) (hk : ∀ i, i ∈ L ↔ M k i = 1) :
      SolRel M (L.map FreeGroup.of).prod

/-- The homogeneous solution group `Γ(M, 0)` of the linear system `M x = 0` over `ZMod 2`. -/
abbrev SolutionGroup {m n : Type*} (M : Matrix m n (ZMod 2)) : Type _ :=
  PresentedGroup {r | SolRel M r}

/-- `O₂(H)`: the elements of order 2 of the group `H`. -/
abbrev O2 (H : Type*) [Group H] : Type _ := {h : H // orderOf h = 2}

open Classical in
/-- `T₂(H)`: the sets `{a, b, c}` of elements of order 2 of `H` that commute pairwise and
multiply to the identity. -/
abbrev T2 (H : Type*) [Group H] : Type _ :=
  {T : Finset (O2 H) // ∃ a b c : O2 H, T = {a, b, c} ∧ Commute (a : H) (b : H) ∧
    Commute (a : H) (c : H) ∧ Commute (b : H) (c : H) ∧ (a : H) * b * c = 1}

open Classical in
/-- The matrix `M_H` of Definition 6.1: the coefficient matrix over `ZMod 2` of the system with one
variable `x_h` for every `h ∈ O₂(H)` and one equation `x_a + x_b + x_c = 0` for every
`{a, b, c} ∈ T₂(H)`. -/
noncomputable def matrixOf (H : Type*) [Group H] : Matrix (T2 H) (O2 H) (ZMod 2) :=
  fun T h => if h ∈ T.1 then 1 else 0

/-- The statement suspected in Remark 6.9 of arXiv:2311.04889 (van Dobben de Bruyn, Roberson,
Schmidt, "Asymmetric graphs with quantum symmetry"): `Γ(M_{A_n}, 0) ≅ A_n` for all `n ≥ 8`. -/
def Statement : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    Nonempty (SolutionGroup (matrixOf (alternatingGroup (Fin n))) ≃* alternatingGroup (Fin n))

/-! ## The braid relation from six points, by a checked rewriting -/

/-- Elementary moves on words in the letters `(a, b)`. -/
inductive Op
  /-- swap two neighbouring letters -/
  | sw (p : ℕ)
  /-- delete two equal neighbouring letters -/
  | del (p : ℕ)
  /-- insert a letter twice -/
  | ins (p a b : ℕ)
  /-- insert the relator of a 4-set, or its inverse -/
  | rel (p a b c d : ℕ) (r : Bool)

/-- Swap the first two letters if they are disjoint pairs. -/
def swapHead : List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | (a, b) :: (c, d) :: l =>
      if a < b ∧ c < d ∧ b < 6 ∧ d < 6 ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then
        some ((c, d) :: (a, b) :: l) else none
  | _ => none

/-- Delete the first two letters if they are equal. -/
def delHead : List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | (a, b) :: (c, d) :: l => if a < b ∧ b < 6 ∧ a = c ∧ b = d then some l else none
  | _ => none

/-- The move at the head of the word. -/
def Op.head : Op → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | .sw _, w => swapHead w
  | .del _, w => delHead w
  | .ins _ a b, w => if a < b ∧ b < 6 then some ((a, b) :: (a, b) :: w) else none
  | .rel _ a b c d r, w => if a < b ∧ b < c ∧ c < d ∧ d < 6 then
      some ((if r then [(b, c), (a, d), (b, d), (a, c), (c, d), (a, b)]
        else [(a, b), (c, d), (a, c), (b, d), (a, d), (b, c)]) ++ w) else none

/-- The position of a move. -/
def Op.pos : Op → ℕ
  | .sw i => i
  | .del i => i
  | .ins i _ _ => i
  | .rel i _ _ _ _ _ => i

/-- Apply a head move at position `i`. -/
def atPos (f : List (ℕ × ℕ) → Option (List (ℕ × ℕ))) : ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | 0, w => f w
  | _ + 1, [] => none
  | i + 1, x :: w => (atPos f i w).map (x :: ·)

/-- Apply a list of moves. -/
def run : List Op → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [], w => some w
  | o :: os, w => (atPos o.head o.pos w).bind (run os)

section Braid

variable {G : Type*} [Group G] (t : ℕ → ℕ → G)

/-- Value of a word. -/
def ev (w : List (ℕ × ℕ)) : G := (w.map fun p => t p.1 p.2).prod

/-- The hypotheses on six points. -/
structure Six : Prop where
  sq : ∀ a b, a < b → b < 6 → t a b * t a b = 1
  comm : ∀ a b c d, a < b → c < d → b < 6 → d < 6 → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    t a b * t c d = t c d * t a b
  four : ∀ a b c d, a < b → b < c → c < d → d < 6 →
    t a b * t c d * (t a c * t b d) * (t a d * t b c) = 1

variable {t}

theorem head_ev (h : Six t) (o : Op) (w w' : List (ℕ × ℕ)) (e : o.head w = some w') :
    ev t w = ev t w' := by
  cases o with
  | sw i =>
    match w, e with
    | [], e => simp [Op.head, swapHead] at e
    | [_], e => simp [Op.head, swapHead] at e
    | (a, b) :: (c, d) :: l, e =>
      simp only [Op.head, swapHead] at e
      split_ifs at e with hc
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
      cases e
      simp only [ev, List.map_cons, List.prod_cons, ← mul_assoc]
      rw [h.comm a b c d h1 h2 h3 h4 h5 h6 h7 h8]
  | del i =>
    match w, e with
    | [], e => simp [Op.head, delHead] at e
    | [_], e => simp [Op.head, delHead] at e
    | (a, b) :: (c, d) :: l, e =>
      simp only [Op.head, delHead] at e
      split_ifs at e with hc
      obtain ⟨h1, h2, rfl, rfl⟩ := hc
      cases e
      simp only [ev, List.map_cons, List.prod_cons, ← mul_assoc]
      rw [h.sq a b h1 h2, one_mul]
  | ins i a b =>
    simp only [Op.head] at e
    split_ifs at e with hc
    cases e
    simp only [ev, List.map_cons, List.prod_cons, ← mul_assoc]
    rw [h.sq a b hc.1 hc.2, one_mul]
  | rel i a b c d r =>
    simp only [Op.head] at e
    split_ifs at e with hc hr
    · cases e
      obtain ⟨h1, h2, h3, h4⟩ := hc
      have e1 := h.four a b c d h1 h2 h3 h4
      have inv : ∀ a b, a < b → b < 6 → (t a b)⁻¹ = t a b := fun a b h1 h2 =>
        inv_eq_of_mul_eq_one_left (h.sq a b h1 h2)
      have e2 := congrArg (·⁻¹) e1
      simp only [mul_inv_rev, inv_one, inv a b h1 (by omega), inv c d h3 (by omega),
        inv a c (by omega) (by omega), inv b d (by omega) (by omega), inv a d (by omega) (by omega),
        inv b c (by omega) (by omega)] at e2
      simp only [ev, List.map_cons, List.prod_cons, List.cons_append, List.nil_append]
      simp only [← mul_assoc] at e2 ⊢
      rw [e2, one_mul]
    · cases e
      obtain ⟨h1, h2, h3, h4⟩ := hc
      have e2 := h.four a b c d h1 h2 h3 h4
      simp only [ev, List.map_cons, List.prod_cons, List.cons_append, List.nil_append]
      simp only [← mul_assoc] at e2 ⊢
      rw [e2, one_mul]

theorem atPos_ev (h : Six t) (o : Op) (i : ℕ) (w w' : List (ℕ × ℕ))
    (e : atPos o.head i w = some w') : ev t w = ev t w' := by
  induction i generalizing w w' with
  | zero => exact head_ev h o w w' e
  | succ i ih =>
    cases w with
    | nil => simp [atPos] at e
    | cons x w =>
      simp only [atPos, Option.map_eq_some_iff] at e
      obtain ⟨v, hv, rfl⟩ := e
      have := ih w v hv
      simp only [ev, List.map_cons, List.prod_cons] at this ⊢
      rw [this]

theorem run_ev (h : Six t) (os : List Op) (w w' : List (ℕ × ℕ)) (e : run os w = some w') :
    ev t w = ev t w' := by
  induction os generalizing w with
  | nil => simp only [run, Option.some.injEq] at e; rw [e]
  | cons o os ih =>
    simp only [run, Option.bind_eq_some_iff] at e
    obtain ⟨v, hv, hv'⟩ := e
    rw [atPos_ev h o _ w v hv, ih v hv']

/-- The certificate, found by a computer search. -/
def cert : List Op :=
  [.ins 0 4 5, .ins 1 0 1, .rel 2 0 1 4 5 false, .sw 2, .sw 1, .del 0, .del 0, .sw 5, .del 4, .sw 4, .sw 3, .sw 5,
   .sw 6, .sw 3, .rel 4 0 2 4 5 true, .sw 4, .sw 3, .del 2, .sw 10, .sw 9, .sw 8, .sw 7, .del 6, .del 6, .sw 4,
   .sw 5, .ins 3 2 4, .ins 4 1 3, .rel 5 1 2 3 4 false, .ins 5 1 2, .ins 6 3 4, .rel 7 1 2 3 4 false, .sw 6,
   .del 5, .del 5, .sw 5, .sw 4, .del 3, .del 3, .del 2, .sw 5, .sw 4, .del 3, .del 3, .del 8, .sw 7, .sw 6, .ins 5 1 4,
   .ins 6 2 3, .rel 7 1 2 3 4 true, .sw 7, .sw 6, .del 5, .del 5, .sw 5, .sw 4, .del 3, .del 3, .sw 8, .sw 7, .s
   6, .del 5, .del 5, .sw 3, .sw 7, .sw 6, .sw 5, .sw 4, .sw 6, .ins 7 1 5, .ins 8 2 3, .rel 9 1 2 3 5 true, .s
   9, .sw 8, .del 7, .del 7, .sw 6, .sw 5, .del 4, .del 5, .sw 5, .sw 4, .del 3, .sw 6, .sw 5, .sw 4, .sw 6, .sw 7,
   .rel 0 0 2 3 4 false, .sw 5, .del 4, .sw 5, .del 4, .sw 3, .sw 2, .sw 1, .ins 0 3 4, .ins 1 0 2, .rel 2 0 2 3
   4 false, .ins 8 0 4, .ins 9 2 3, .rel 10 0 2 3 4 false, .sw 2, .sw 1, .del 0, .del 0, .sw 3, .del 2, .del 2,
   .sw 8, .sw 7, .del 6, .del 6, .sw 7, .del 6, .sw 7, .del 6, .sw 6, .sw 5, .del 4, .sw 5, .del 4, .sw 4, .del 3, .s
   2, .sw 1, .ins 3 3 5, .ins 4 0 2, .rel 5 0 2 3 5 false, .sw 5, .sw 4, .del 3, .del 3, .sw 2, .sw 1, .del 0, .s
   6, .del 5, .sw 6, .del 5, .sw 7, .sw 6, .sw 5, .del 4, .rel 0 1 2 4 5 false, .ins 0 1 2, .ins 1 4 5, .rel 2 1 2
   4 5 false, .sw 1, .del 0, .del 0, .sw 6, .sw 5, .del 4, .del 4, .sw 7, .del 6, .del 6, .del 5, .sw 4, .sw 3, .s
   3, .rel 4 0 1 4 5 false, .ins 4 0 1, .ins 5 4 5, .rel 6 0 1 4 5 false, .sw 5, .del 4, .del 4, .sw 4, .sw 3,
   .del 2, .sw 8, .sw 7, .del 6, .del 6, .sw 9, .del 8, .del 8, .sw 7, .del 6, .del 6, .ins 4 0 5, .ins 5 1 4, .rel 6 0
   1 4 5 true, .sw 6, .sw 5, .del 4, .del 4, .sw 4, .del 3, .sw 8, .sw 7, .del 6, .del 6, .del 5, .sw 2, .sw 4, .i
   0 1 4, .ins 1 2 5, .ins 2 1 5, .ins 3 2 4, .rel 4 1 2 4 5 true, .sw 4, .sw 3, .del 2, .del 2, .sw 2, .sw 1,
   .del 0, .del 0, .sw 6, .sw 5, .del 4, .del 4, .sw 4, .sw 3, .del 2, .del 2, .sw 2, .sw 1, .del 0, .del 0]

set_option maxRecDepth 100000 in
theorem cert_ok : run cert [(0, 1), (0, 2), (0, 1), (1, 2)] = some [] := by
  decide

/-- The braid relation on three of the six points. -/
theorem braid (h : Six t) : t 0 1 * t 0 2 * t 0 1 = t 1 2 := by
  have e := run_ev h cert _ _ cert_ok
  simp only [ev, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one] at e
  have s := h.sq 1 2 (by omega) (by omega)
  rw [← mul_assoc, ← mul_assoc] at e
  exact mul_right_cancel (e.trans s.symm)

end Braid
