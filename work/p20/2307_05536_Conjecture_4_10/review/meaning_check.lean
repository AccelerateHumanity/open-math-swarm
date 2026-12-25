import Mathlib

namespace Swarm

open Filter Topology
open scoped ENNReal InnerProductSpace

/-- A sequence `e` in a complex Hilbert space `H` is a Riesz basis if it is the image of an
orthonormal (Hilbert) basis of `H` under a bounded invertible linear operator of `H` onto itself. -/
def IsRieszBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H) : Prop :=
  ∃ (b : HilbertBasis ℕ ℂ H) (T : H ≃L[ℂ] H), ∀ n, e n = T (b n)

/-- `M ⊆ H` is `ℓ¹`-bounded if there is a Riesz basis `e` of `H` such that
`sup_{x ∈ M} ∑ₙ |⟨x, eₙ⟩| < ∞` (sums and supremum taken in `[0, ∞]`). -/
def IsEllOneBounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Set H) : Prop :=
  ∃ e : ℕ → H, IsRieszBasis e ∧ ⨆ x ∈ M, ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ < ⊤

/-- Conjecture 4.10 of C. Heil and P.-T. Yu, *ℓ¹-bounded sets*, arXiv:2307.05536:
if `H` is a separable infinite-dimensional complex Hilbert space and `M` is a bounded subset of `H`
that is uniformly separated, meaning `inf_{x ≠ y ∈ M} ‖x - y‖ ≠ 0` (`Set.einfsep M` is this infimum
taken in `[0, ∞]`), then `M` is `ℓ¹`-bounded. -/
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ M : Set H, Bornology.IsBounded M → M.einfsep ≠ 0 → IsEllOneBounded M


/-- the inner product in the compiled statement is the one of `H`, linear in one slot -/
example {H : Type*} [NormedAddCommGroup H] [i : InnerProductSpace ℂ H] (x y : H) :
    @inner ℂ H (WithCStarModule.instCStarModuleComplex (E := H)).toInner x y = @inner ℂ H i.toInner x y := rfl

/-- separation hypothesis unfolded -/
example {H : Type*} [NormedAddCommGroup H] (M : Set H) :
    M.einfsep ≠ 0 ↔ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → c ≤ ‖x - y‖ := by
  rw [← pos_iff_ne_zero, Set.einfsep_pos]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨(min C 1).toReal, ENNReal.toReal_pos (by simp [hC.ne']) (by simp), ?_⟩
    intro x hx y hy hxy
    have := ENNReal.toReal_mono (edist_ne_top x y) ((min_le_left C 1).trans (h x hx y hy hxy))
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm] at this
  · rintro ⟨c, hc, h⟩
    refine ⟨ENNReal.ofReal c, by simpa using hc, fun x hx y hy hxy => ?_⟩
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy hxy)

/-- `ℓ¹`-boundedness unfolded: convergent sums with a common real bound -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : Set H) :
    IsEllOneBounded M ↔ ∃ e : ℕ → H, IsRieszBasis e ∧ ∃ C : ℝ, ∀ x ∈ M,
      Summable (fun n => ‖⟪x, e n⟫_ℂ‖) ∧ ∑' n, ‖⟪x, e n⟫_ℂ‖ ≤ C := by
  refine exists_congr fun e => and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨(⨆ x ∈ M, ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ).toReal, fun x hx => ?_⟩
    have h1 : ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ ≤ ⨆ x ∈ M, ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ :=
      le_iSup₂_of_le (f := fun x _ => ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ) x hx le_rfl
    have h2 := ENNReal.toReal_mono h.ne h1
    have h3 := ENNReal.summable_toReal (h1.trans_lt h).ne
    rw [ENNReal.tsum_toReal_eq (fun _ => eNorm_ne_top)] at h2
    simp only [toReal_eNorm] at h2 h3
    exact ⟨h3, h2⟩
  · rintro ⟨C, hC⟩
    refine lt_of_le_of_lt (iSup₂_le fun x hx => ?_) (ENNReal.ofReal_lt_top (r := C))
    obtain ⟨h1, h2⟩ := hC x hx
    have : ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ = ENNReal.ofReal (∑' n, ‖⟪x, e n⟫_ℂ‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) h1]
      simp only [ofReal_norm]
    rw [this]; exact ENNReal.ofReal_le_ofReal h2

end Swarm
