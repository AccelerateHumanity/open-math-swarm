import FormalConjectures.Other.SandsSauerWoodrow

/-!
A tournament on six vertices with arcs in four colours that has no rainbow directed cycle of any
length and in which no vertex reaches every other vertex by a monochromatic directed path.
Vertex `v` reaches every vertex except `v - 1` (indices modulo 6).
-/

namespace Swarm

open SandsSauerWoodrow

/-- `M a b = some i` means `a → b` with colour `i`; `M a b = none` means there is no arc. -/
def M : Fin 6 → Fin 6 → Option (Fin 4) :=
  ![![none, some 0, some 2, none, none, none],
    ![none, none, some 1, some 0, none, none],
    ![none, none, none, some 2, some 3, some 1],
    ![some 1, none, none, none, some 0, some 3],
    ![some 3, some 1, none, none, none, some 1],
    ![some 2, some 3, none, none, none, none]]

/-- The tournament. -/
def T : Digraph (Fin 6) where Adj a b := (M a b).isSome = true

instance : DecidableRel T.Adj := fun a b => inferInstanceAs (Decidable ((M a b).isSome = true))

/-- The colour of the arc `a → b` (a default value when there is no such arc). -/
def col (a b : Fin 6) : Fin 4 := (M a b).getD 0

theorem isTournament : T.IsTournament := by
  refine ⟨?_, ?_⟩ <;> decide

theorem no_rainbow_triangle : ∀ x y z : Fin 6, T.Adj x y → T.Adj y z → T.Adj z x →
    ¬ (col x y ≠ col y z ∧ col x y ≠ col z x ∧ col y z ≠ col z x) := by
  decide +kernel

theorem no_rainbow_square : ∀ x y z w : Fin 6, T.Adj x y → T.Adj y z → T.Adj z w → T.Adj w x →
    ¬ (col x y ≠ col y z ∧ col x y ≠ col z w ∧ col x y ≠ col w x ∧
      col y z ≠ col z w ∧ col y z ≠ col w x ∧ col z w ≠ col w x) := by
  decide +kernel

/-- There is no rainbow directed cycle: with four colours such a cycle has length `3` or `4`. -/
theorem no_rainbow_cycle : ¬ ∃ (n : ℕ) (p : Fin (n + 3) → Fin 6), Function.Injective p ∧
    (∀ i, T.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ col (p i) (p (i + 1)) := by
  rintro ⟨n, p, -, hadj, hcol⟩
  have hn : n + 3 ≤ 4 := by simpa using Fintype.card_le_of_injective _ hcol
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · have h01 : ((0 : Fin (0 + 3)) ≠ 1) := by decide
    have h02 : ((0 : Fin (0 + 3)) ≠ 2) := by decide
    have h12 : ((1 : Fin (0 + 3)) ≠ 2) := by decide
    exact no_rainbow_triangle (p 0) (p 1) (p 2) (hadj 0) (hadj 1) (hadj 2)
      ⟨hcol.ne h01, hcol.ne h02, hcol.ne h12⟩
  · have h01 : ((0 : Fin (1 + 3)) ≠ 1) := by decide
    have h02 : ((0 : Fin (1 + 3)) ≠ 2) := by decide
    have h03 : ((0 : Fin (1 + 3)) ≠ 3) := by decide
    have h12 : ((1 : Fin (1 + 3)) ≠ 2) := by decide
    have h13 : ((1 : Fin (1 + 3)) ≠ 3) := by decide
    have h23 : ((2 : Fin (1 + 3)) ≠ 3) := by decide
    exact no_rainbow_square (p 0) (p 1) (p 2) (p 3) (hadj 0) (hadj 1) (hadj 2) (hadj 3)
      ⟨hcol.ne h01, hcol.ne h02, hcol.ne h03, hcol.ne h12, hcol.ne h13, hcol.ne h23⟩

/-- Bit `w` of `reach v i` says that `v` reaches `w` along arcs of colour `i`. -/
def reach : Fin 6 → Fin 4 → Nat :=
  ![![27, 1, 13, 1], ![26, 38, 2, 2], ![4, 36, 12, 21],
    ![24, 9, 8, 42], ![16, 54, 16, 17], ![32, 32, 45, 34]]

theorem not_monoReachable_pred (v : Fin 6) : ¬ MonoReachable T col v (v - 1) := by
  rintro ⟨i, h⟩
  have self : ∀ (v : Fin 6) i, (reach v i).testBit v = true := by decide +kernel
  have pred : ∀ (v : Fin 6) i, (reach v i).testBit ↑(v - 1) = false := by decide +kernel
  have closed : ∀ v i (a b : Fin 6), (reach v i).testBit a = true → T.Adj a b → col a b = i →
      (reach v i).testBit b = true := by decide +kernel
  have key : ∀ w, Relation.ReflTransGen (fun a b ↦ T.Adj a b ∧ col a b = i) v w →
      (reach v i).testBit w = true := fun w hw => by
    induction hw with
    | refl => exact self v i
    | tail _ hab ih => exact closed v i _ _ ih hab.1 hab.2
  have := key _ h
  rw [pred] at this
  exact Bool.false_ne_true this

/-- The answer to the second question on the Open Problem Garden page is negative: excluding
rainbow directed cycles of every length does not force a vertex that reaches all others by
monochromatic directed paths, already for six vertices and four colours. -/
theorem solution :
    ¬ (type_of% @SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle) := by
  intro h
  obtain ⟨v, hv⟩ := h T col isTournament no_rainbow_cycle
  exact not_monoReachable_pred v (hv (v - 1))

end Swarm
