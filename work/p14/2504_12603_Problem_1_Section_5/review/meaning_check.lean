import Mathlib

open Cardinal

namespace Swarm

/-- A Mazurkiewicz set: a subset of the plane that meets every straight line (a one-dimensional
real affine subspace) in exactly two points. -/
def IsMazurkiewicz (M : Set (ℝ × ℝ)) : Prop :=
  ∀ L : AffineSubspace ℝ (ℝ × ℝ), (L : Set (ℝ × ℝ)).Nonempty →
    Module.finrank ℝ L.direction = 1 → (M ∩ (L : Set (ℝ × ℝ))).ncard = 2

/-- The graph of a function `h : ℝ → ℝ`. -/
def graph (h : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.2 = h p.1}

/-- A Hamel function in the sense of Plotka: the graph is a basis of `ℝ²` over `ℚ`. -/
def IsHamelFunction (h : ℝ → ℝ) : Prop :=
  LinearIndependent ℚ (fun p : graph h => (p : ℝ × ℝ)) ∧ Submodule.span ℚ (graph h) = ⊤

/-- The rotation of the plane about the origin by the angle `θ`. -/
noncomputable def rot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

/-- Problem 1 (Section 5) of C.-H. Pan, "Mazurkiewicz sets and containment of
Sierpiński-Zygmund functions under rotations", arXiv:2504.12603, answered affirmatively:
there is a Mazurkiewicz set containing no graph of a Hamel function in every direction, i.e.
no rotation of it about the origin contains the graph of a Hamel function. -/
def Statement : Prop :=
  ∃ M : Set (ℝ × ℝ), IsMazurkiewicz M ∧
    ∀ θ : ℝ, ∀ h : ℝ → ℝ, IsHamelFunction h → ¬ graph h ⊆ rot θ '' M

/-- `IsMazurkiewicz` is the elementary two-point condition on all lines `{p + t d}`, `d ≠ 0`. -/
theorem isMazurkiewicz_iff (M : Set (ℝ × ℝ)) : IsMazurkiewicz M ↔
    ∀ p d : ℝ × ℝ, d ≠ 0 → ∃ x y, x ≠ y ∧ M ∩ {z | ∃ t : ℝ, z = p + t • d} = {x, y} := by
  have key : ∀ p d : ℝ × ℝ,
      ((AffineSubspace.mk' p (Submodule.span ℝ {d}) : AffineSubspace ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))
        = {z | ∃ t : ℝ, z = p + t • d} := by
    intro p d
    ext z
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton,
      Set.mem_ofPred_eq, vsub_eq_sub]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht]; abel⟩
    · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht]; abel⟩
  constructor
  · intro h p d hd
    have := h (AffineSubspace.mk' p (Submodule.span ℝ {d})) ⟨p, AffineSubspace.self_mem_mk' _ _⟩
      (by rw [AffineSubspace.direction_mk']; exact finrank_span_singleton hd)
    rw [key, Set.ncard_eq_two] at this
    exact this
  · rintro h L ⟨p, hp⟩ hL
    obtain ⟨d, hd0, hd⟩ := finrank_eq_one_iff'.1 hL
    have hs : L.direction = Submodule.span ℝ {(d : ℝ × ℝ)} := by
      ext w
      rw [Submodule.mem_span_singleton]
      constructor
      · intro hw
        obtain ⟨c, hc⟩ := hd ⟨w, hw⟩
        exact ⟨c, congrArg Subtype.val hc⟩
      · rintro ⟨c, rfl⟩
        exact L.direction.smul_mem c d.2
    have hLe : L = AffineSubspace.mk' p (Submodule.span ℝ {(d : ℝ × ℝ)}) := by
      rw [← hs]; exact (AffineSubspace.mk'_eq hp).symm
    rw [hLe, key, Set.ncard_eq_two]
    exact h p d (fun e => hd0 (Subtype.ext e))

/-- `IsHamelFunction` says that the inclusion of the graph is a `ℚ`-basis of `ℝ²`. -/
theorem isHamelFunction_iff (h : ℝ → ℝ) : IsHamelFunction h ↔
    ∃ b : Module.Basis (graph h) ℚ (ℝ × ℝ), ∀ p, b p = p := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Module.Basis.mk h1 (by rw [Subtype.range_coe]; exact h2.ge), fun p => by simp⟩
  · rintro ⟨b, hb⟩
    have e : (b : graph h → ℝ × ℝ) = fun p : graph h => (p : ℝ × ℝ) := funext hb
    have hl := b.linearIndependent
    rw [e] at hl
    refine ⟨hl, ?_⟩
    have := b.span_eq
    rwa [e, Subtype.range_coe] at this

/-- The rational scalar multiplication in use is the coordinatewise one. -/
example (q : ℚ) (p : ℝ × ℝ) : q • p = ((q : ℝ) * p.1, (q : ℝ) * p.2) := by
  ext <;> simp [Rat.smul_def]

/-- `rot θ` sends the direction `(sin θ, cos θ)` to the vertical direction. -/
example (θ : ℝ) : rot θ (Real.sin θ, Real.cos θ) = (0, 1) := by
  unfold rot
  ext
  · simp; ring
  · simp only; nlinarith [Real.sin_sq_add_cos_sq θ]

#print axioms isMazurkiewicz_iff
#print axioms isHamelFunction_iff

end Swarm
