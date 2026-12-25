import Mathlib

namespace Swarm

open MeasureTheory Set
open scoped Pointwise

/-- Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `P` is a full-dimensional convex polytope in `ℝ^d`. -/
def IsFullPolytope {d : ℕ} (P : Set (E d)) : Prop :=
  ∃ V : Finset (E d), P = convexHull ℝ (V : Set (E d)) ∧ (interior P).Nonempty

/-- A nonempty face of `P` (for polytopes, faces are the exposed faces; `P` itself is a face). -/
def IsFace {d : ℕ} (P F : Set (E d)) : Prop := F.Nonempty ∧ IsExposed ℝ P F

/-- The number of complete flags `F 0 ⊂ F 1 ⊂ ⋯ ⊂ F d` of nonempty faces of `P ⊆ ℝ^d`. -/
noncomputable def flagNumber {d : ℕ} (P : Set (E d)) : ℕ :=
  Nat.card {F : Fin (d + 1) → Set (E d) // StrictMono F ∧ ∀ i, IsFace P (F i)}

/-- The polar body `{y | ⟨x, y⟩ ≤ 1 for all x ∈ P}`. -/
def polarBody {d : ℕ} (P : Set (E d)) : Set (E d) := {y | ∀ x ∈ P, inner ℝ x y ≤ 1}

/-- The volume of a set, as a real number. -/
noncomputable def vol {d : ℕ} (P : Set (E d)) : ℝ := (volume P).toReal

/-- Hanner polytopes (centred at the origin, up to invertible linear maps): segments, and
Cartesian products and free sums of Hanner polytopes. -/
inductive IsHanner : (n : ℕ) → Set (E n) → Prop
  | segment (e : ℝ ≃ₗ[ℝ] E 1) : IsHanner 1 (e '' Icc (-1) 1)
  | prod {m n k : ℕ} {A : Set (E m)} {B : Set (E n)} (e : (E m × E n) ≃ₗ[ℝ] E k) :
      IsHanner m A → IsHanner n B → IsHanner k (e '' (A ×ˢ B))
  | freeSum {m n k : ℕ} {A : Set (E m)} {B : Set (E n)} (e : (E m × E n) ≃ₗ[ℝ] E k) :
      IsHanner m A → IsHanner n B →
      IsHanner k (e '' convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)))

/-- `P` is affinely isomorphic to a nonempty face (possibly improper) of a Hanner polytope. -/
def IsHannerFace {d : ℕ} (P : Set (E d)) : Prop :=
  ∃ (n : ℕ) (H G : Set (E n)) (f : E n →ᵃ[ℝ] E d),
    IsHanner n H ∧ IsFace H G ∧ InjOn f G ∧ f '' G = P

/-- Conjecture 3 of M. Winter, arXiv:2610.09990. (i) For centrally symmetric full-dimensional
polytopes, `vol(P) vol(P°) = 2^d F(P)/(d!)^2` exactly for the Hanner polytopes. (ii) For
full-dimensional polytopes, `vol(P) vol((P-P)°) = F(P)/(d!)^2` exactly for the Hanner polytopes
and their faces (up to invertible linear, resp. affine, maps). -/
def Statement : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ P : Set (E d), IsFullPolytope P → -P = P →
    (vol P * vol (polarBody P) = 2 ^ d * (flagNumber P : ℝ) / (d.factorial : ℝ) ^ 2 ↔
      IsHanner d P)) ∧
  (∀ d : ℕ, 1 ≤ d → ∀ P : Set (E d), IsFullPolytope P →
    (vol P * vol (polarBody (P - P)) = (flagNumber P : ℝ) / (d.factorial : ℝ) ^ 2 ↔
      IsHannerFace P))

/- The proof is by hand in writeup.md; it is not formalised. -/

end Swarm
