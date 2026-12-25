import Mathlib

namespace Swarm

open scoped InnerProductSpace LinearPMap ComplexConjugate ENNReal
open Filter Topology

noncomputable section

section Defs
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A conjugation on a complex Hilbert space: an antilinear map `C` with `C² = I` and
`⟨C f, C g⟩ = ⟨g, f⟩` for all `f, g`. -/
def IsConjugation (C : H →ₗ⋆[ℂ] H) : Prop :=
  (∀ f, C (C f) = f) ∧ ∀ f g, ⟪C f, C g⟫_ℂ = ⟪g, f⟫_ℂ

/-- The operator `C T C`, on its natural domain `{x | C x ∈ D(T)}`. -/
def conjBy (C : H →ₗ⋆[ℂ] H) (T : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain :=
    { carrier := {x | C x ∈ T.domain}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *; exact T.domain.add_mem ha hb
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, LinearMap.map_smulₛₗ] at *
        exact T.domain.smul_mem _ hx }
  toFun :=
    { toFun := fun x => C (T ⟨C x.1, x.2⟩)
      map_add' := fun x y => by
        rw [← map_add, ← LinearPMap.map_add]; congr 3; simp
      map_smul' := fun c x => by
        have : (⟨C (c • x).1, (c • x).2⟩ : T.domain) = (conj c) • (⟨C x.1, x.2⟩ : T.domain) := by
          ext; simp
        rw [this, LinearPMap.map_smul, LinearMap.map_smulₛₗ]; simp }

/-- The square `T²` of an unbounded operator, on its natural domain
`D(T²) = {x ∈ D(T) | T x ∈ D(T)}`. -/
def sq (T : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain :=
    { carrier := {x | ∃ h : x ∈ T.domain, T ⟨x, h⟩ ∈ T.domain}
      zero_mem' := ⟨T.domain.zero_mem, by
        have : (⟨0, T.domain.zero_mem⟩ : T.domain) = 0 := rfl
        rw [this, LinearPMap.map_zero]; exact T.domain.zero_mem⟩
      add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨T.domain.add_mem ha hb, by
        have : (⟨a + b, T.domain.add_mem ha hb⟩ : T.domain) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, LinearPMap.map_add]; exact T.domain.add_mem ha' hb'⟩
      smul_mem' := fun c x ⟨hx, hx'⟩ => ⟨T.domain.smul_mem c hx, by
        have : (⟨c • x, T.domain.smul_mem c hx⟩ : T.domain) = c • ⟨x, hx⟩ := rfl
        rw [this, LinearPMap.map_smul]; exact T.domain.smul_mem _ hx'⟩ }
  toFun :=
    { toFun := fun x => T ⟨T ⟨x.1, x.2.1⟩, x.2.2⟩
      map_add' := fun x y => by
        rw [← LinearPMap.map_add]; congr 1; ext
        simp only [Submodule.coe_add]; rw [← LinearPMap.map_add]; rfl
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [← LinearPMap.map_smul]; congr 1; ext
        simp only [Submodule.coe_smul]; rw [← LinearPMap.map_smul]; rfl }

variable [CompleteSpace H]

/-- `T` is complex selfadjoint: it is densely defined and `T = C T* C` for some conjugation `C`
(`T†` is Mathlib's Hilbert space adjoint of a partially defined operator). -/
def IsComplexSelfadjoint (T : H →ₗ.[ℂ] H) : Prop :=
  Dense (T.domain : Set H) ∧ ∃ C : H →ₗ⋆[ℂ] H, IsConjugation C ∧ T = conjBy C (T†)

end Defs

/-- Problem 7 of Benhida and Budzyński, "On complex symmetric weighted shifts", arXiv:2411.17664,
in its stronger (selfadjoint) form, answered affirmatively: on some nonzero complex separable
Hilbert space there is a complex selfadjoint operator `T` with `D(T²) = {0}`. -/
def Problem7 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    TopologicalSpace.SeparableSpace H ∧ Nontrivial H ∧
    ∃ T : H →ₗ.[ℂ] H, IsComplexSelfadjoint T ∧ (sq T).domain = ⊥

/-- Problem 5 of the same paper, answered affirmatively: on some nonzero complex separable Hilbert
space there is a complex selfadjoint operator `T` such that `T²` is closed and is not complex
selfadjoint. We moreover ask that `T²` be densely defined, so that the failure is not caused by
the domain of `T²` being too small for an adjoint to exist. -/
def Problem5 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    TopologicalSpace.SeparableSpace H ∧ Nontrivial H ∧
    ∃ T : H →ₗ.[ℂ] H, IsComplexSelfadjoint T ∧ (sq T).IsClosed ∧
      Dense ((sq T).domain : Set H) ∧ ¬ IsComplexSelfadjoint (sq T)

/-- Problems 7 and 5 of arXiv:2411.17664 (Benhida, Budzyński) both have a positive answer. -/
def Statement : Prop := Problem7 ∧ Problem5


section Checks
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

-- the inner product in `IsConjugation` is the one of the inner product space
example (C : H →ₗ⋆[ℂ] H) : IsConjugation C ↔
    (∀ f, C (C f) = f) ∧ ∀ f g, InnerProductSpace.toInner.inner (𝕜 := ℂ) (C f) (C g) =
      InnerProductSpace.toInner.inner (𝕜 := ℂ) g f := Iff.rfl

-- domains and values
example (T : H →ₗ.[ℂ] H) (x : H) :
    x ∈ (sq T).domain ↔ ∃ h : x ∈ T.domain, T ⟨x, h⟩ ∈ T.domain := Iff.rfl
example (T : H →ₗ.[ℂ] H) (x : (sq T).domain) :
    sq T x = T ⟨T ⟨x.1, x.2.1⟩, x.2.2⟩ := rfl
example (C : H →ₗ⋆[ℂ] H) (T : H →ₗ.[ℂ] H) (x : H) :
    x ∈ (conjBy C T).domain ↔ C x ∈ T.domain := Iff.rfl
example (C : H →ₗ⋆[ℂ] H) (T : H →ₗ.[ℂ] H) (x : (conjBy C T).domain) :
    conjBy C T x = C (T ⟨C x.1, x.2⟩) := rfl

variable [CompleteSpace H]
/-- complex symmetric, as in the paper -/
def IsComplexSymmetric (T : H →ₗ.[ℂ] H) : Prop :=
  Dense (T.domain : Set H) ∧ ∃ C : H →ₗ⋆[ℂ] H, IsConjugation C ∧ T ≤ conjBy C (T†)
-- the selfadjoint form of Problem 7 implies the symmetric form
example (T : H →ₗ.[ℂ] H) (h : IsComplexSelfadjoint T) : IsComplexSymmetric T :=
  ⟨h.1, h.2.imp fun _ hC => ⟨hC.1, hC.2.le⟩⟩
end Checks
end
end Swarm
