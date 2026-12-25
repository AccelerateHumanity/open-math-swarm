import Swarm.Cown_arXiv_2502_01650_Section_6_question_6_cff29b95
open Ordinal
namespace Swarm
variable {L : Type}
-- T_{x,a}(a, b, +inf) = (a, -inf, b)
example (a b : Coord L) : rotate 0 ![a, b, .inf true] = ![a, .inf false, b] := by
  simp [rotate, Coord.neg]
-- T_{x,a}(a, -inf, c) = (a, -c, -inf)
example (a c : Coord L) : rotate 0 ![a, .inf false, c] = ![a, c.neg, .inf false] := by
  simp [rotate]
-- T_{x,+inf}(+inf, a, b) = (+inf, -b, a)
example (a b : Coord L) : rotate 0 ![.inf true, a, b] = ![.inf true, b.neg, a] := by
  simp [rotate]
-- right-hand rule about y (z -> x) and z (x -> y), centres of faces
example : rotate 1 ![(.mid : Coord L), .mid, .inf true] = ![.inf true, .mid, .mid] := by
  simp [rotate, Coord.neg]
example : rotate 2 ![(.inf true : Coord L), .mid, .mid] = ![.mid, .inf true, .mid] := by
  simp [rotate, Coord.neg]
-- a twist moves exactly the cells of its layer, by the rotation
example (i : Fin 3) (a : Coord L) (c : Cell L) (h : c.1 i = a) :
    (quarterTwist i a c).1 = rotate i c.1 := by
  simp [quarterTwist, h]
example (i : Fin 3) (a : Coord L) (c : Cell L) (h : c.1 i ≠ a) : quarterTwist i a c = c := by
  simp [quarterTwist, h]
-- (T f)(T c) = f c
example (b : BasicTwist L) (f : Config L) (c : Cell L) : b.act f (b.perm c) = f c := by
  simp [BasicTwist.act]
-- the solved colour of a cell determines its infinite coordinate
example (c : Cell L) (i : Fin 3) (s : Bool) (hc : c.1 i = .inf s) : solved L c = some (i, s) := by
  obtain ⟨v, j, hj, hu⟩ := c
  have hij : i = j := hu i (by simp only at hc; simp [hc, Coord.IsInf])
  subst hij
  have h : ∀ k, k ≠ i → ¬ (v k).IsInf := fun k hk hi => hk (hu k hi)
  simp only at hc
  simp only [solved, Option.some.injEq]
  unfold faceOf
  fin_cases i
  · simp only [Fin.zero_eta] at hc; rw [hc]; rfl
  · have h0 := h 0 (by decide)
    simp only [Fin.mk_one] at hc; rw [hc]
    cases e0 : v 0 <;> simp_all [Coord.IsInf]
  · have h0 := h 0 (by decide); have h1 := h 1 (by decide)
    simp only [Fin.reduceFinMk] at hc; rw [hc]
    cases e0 : v 0 <;> cases e1 : v 1 <;> simp_all [Coord.IsInf]
-- at a limit a cell is colourless exactly when no colour stabilises
example (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (l : Ordinal.{0})
    (hl : Order.IsSuccLimit l) (c : Cell L) : run σ f l c = none ↔
      ¬ ∃ γ : Color, ∃ β < l, ∀ η, η < l → β ≤ η → run σ f η c = some γ := by
  rw [Option.eq_none_iff_forall_ne_some, not_exists]
  exact forall_congr' fun γ => not_congr (run_limit σ f l hl c γ)
-- the statement, unpacked for a concrete cube, with no solution of any smaller length
example : ∃ f : Config ℕ, Accessible f ∧ SolvableIn f (ω ^ 2) ∧ ∀ θ < ω ^ 2, ¬ SolvableIn f θ := by
  obtain ⟨f, h, h1, h2⟩ := solution ℕ
  exact ⟨f, h, h1, fun θ hθ hs => (h2 hs).not_gt hθ⟩
#print axioms solution
end Swarm
