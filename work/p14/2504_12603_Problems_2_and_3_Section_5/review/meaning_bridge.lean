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

/-- Problem 2 of C.-H. Pan, "Mazurkiewicz sets and containment of Sierpiński-Zygmund functions
under rotations", arXiv:2504.12603, Section 5, answered affirmatively: there is a Mazurkiewicz set
containing the graph of a Hamel function in every direction, i.e. every rotation of it about the
origin contains the graph of a Hamel function. -/
def Problem2 : Prop :=
  ∃ M : Set (ℝ × ℝ), IsMazurkiewicz M ∧
    ∀ θ : ℝ, ∃ h : ℝ → ℝ, IsHamelFunction h ∧ graph h ⊆ rot θ '' M

/-- Problem 3 of the same section, answered affirmatively: there is a Mazurkiewicz set that is a
union of two Hamel functions in every direction, i.e. every rotation of it about the origin is the
union of the graphs of two Hamel functions. -/
def Problem3 : Prop :=
  ∃ M : Set (ℝ × ℝ), IsMazurkiewicz M ∧
    ∀ θ : ℝ, ∃ f g : ℝ → ℝ, IsHamelFunction f ∧ IsHamelFunction g ∧
      rot θ '' M = graph f ∪ graph g

/-- Problems 2 and 3 (Section 5) of C.-H. Pan, "Mazurkiewicz sets and containment of
Sierpiński-Zygmund functions under rotations", arXiv:2504.12603: both have a positive answer. -/
def Statement : Prop := Problem2 ∧ Problem3

/-- "exactly two points on every line `p + ℝ d`" is the same as `IsMazurkiewicz`. -/
theorem maz_iff (M : Set (ℝ × ℝ)) : IsMazurkiewicz M ↔
    ∀ p d : ℝ × ℝ, d ≠ 0 → ∃ x y, x ≠ y ∧ M ∩ {q | ∃ t : ℝ, q = p + t • d} = {x, y} := by
  have key : ∀ p d : ℝ × ℝ, ((AffineSubspace.mk' p (Submodule.span ℝ {d}) :
      AffineSubspace ℝ (ℝ × ℝ)) : Set (ℝ × ℝ)) = {q | ∃ t : ℝ, q = p + t • d} := by
    intro p d
    ext q
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [ht, vsub_eq_sub]; abel⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, by rw [vsub_eq_sub]; abel⟩
  constructor
  · intro h p d hd
    have := h (AffineSubspace.mk' p (Submodule.span ℝ {d})) ⟨p, AffineSubspace.self_mem_mk' _ _⟩
      (by rw [AffineSubspace.direction_mk']; exact finrank_span_singleton hd)
    rw [key] at this
    exact Set.ncard_eq_two.1 this
  · rintro h L ⟨p, hp⟩ hL
    obtain ⟨d, hd, hs⟩ := finrank_eq_one_iff'.1 hL
    have e : L = AffineSubspace.mk' p (Submodule.span ℝ {(d : ℝ × ℝ)}) := by
      have : L.direction = Submodule.span ℝ {(d : ℝ × ℝ)} := by
        ext v
        rw [Submodule.mem_span_singleton]
        constructor
        · intro hv
          obtain ⟨c, hc⟩ := hs ⟨v, hv⟩
          exact ⟨c, congrArg Subtype.val hc⟩
        · rintro ⟨c, rfl⟩
          exact Submodule.smul_mem _ _ d.2
      rw [← this]
      exact (AffineSubspace.mk'_eq hp).symm
    rw [e, key]
    exact Set.ncard_eq_two.2 (h p d (fun h0 => hd (Subtype.ext h0)))

/-- `rot θ` is multiplication by `exp (iθ)`. -/
theorem rot_complex (θ : ℝ) (p : ℝ × ℝ) : ((⟨(rot θ p).1, (rot θ p).2⟩ : ℂ)) =
    Complex.exp (θ * Complex.I) * ⟨p.1, p.2⟩ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [rot, -Complex.ofReal_cos, -Complex.ofReal_sin, add_comm]

/-- A Mazurkiewicz set that is the union of two graphs: the two functions differ everywhere. -/
theorem two_ne (M : Set (ℝ × ℝ)) (hM : IsMazurkiewicz M) (f g : ℝ → ℝ)
    (h : M = graph f ∪ graph g) (v : ℝ) : f v ≠ g v := by
  intro e
  obtain ⟨x, y, hxy, h2⟩ := (maz_iff M).1 hM (v, 0) (0, 1) (by simp)
  have a : ∀ z ∈ ({x, y} : Set (ℝ × ℝ)), z = (v, f v) := by
    intro z hz
    rw [← h2, h] at hz
    obtain ⟨hz, t, rfl⟩ := hz
    rcases hz with hz | hz <;> simp [graph] at hz <;> simp [hz, e]
  exact hxy ((a x (by simp)).trans (a y (by simp)).symm)

#print axioms maz_iff
#print axioms rot_complex
#print axioms two_ne

end Swarm
