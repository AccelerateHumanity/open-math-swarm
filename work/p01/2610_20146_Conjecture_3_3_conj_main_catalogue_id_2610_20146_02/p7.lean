/-! ### The remaining inputs (not yet formalized) -/

/-- **Geometric input** (not yet formalized). For a logarithmic vector field `v` on a `W`-stable affine
open `U` of the wonderful model, `D_v` is a good Dunkl operator and the coefficients
`ε(s) v(α_s)/α_s = ε(s) ⟨v, dlog α_s⟩` are regular on `U`. Proof sketch: `α_s` is, locally on `X`, a
unit times a monomial in local equations of the components of the normal crossings divisor `D`, and
`v` preserves the ideals of these components; the residue condition along `H'_s` holds because the
local ring of `X` at the generic point of `H'_s` is the local ring of `V` at the generic point
of `H_s`. -/
theorem geometric_input {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V) (hα : HypA W α)
    (A : Subalgebra ℂ (RatFun V)) (hA : IsAffineOpen W α A) (hst : IsStable W A) :
    ∀ v, IsLogVF W α A v → dunkl W α v ∈ goodDunkl W α (normConst W) A ∧
      ∀ s ∈ refl W, dlogCoeff W α v s ∈ A := by
  sorry

/-- **Surjectivity of `ρ`** (the other half of Conjecture 3.2; not yet formalized). Proof sketch: the
`ℂ[c][ℏ]`-span of the `f w` (`f ∈ A`, `w ∈ W`) plus the left ideal `H° J + H° ℏ` contains `1` and is
stable under left multiplication by the generators: for `x = ∑ g (ℏ v + c ∑_s f_s s) ∈ J` one has
`x f = f x + ℏ g v(f) + c ∑_s g f_s (s(f) - f) s` with `f_s (s(f) - f) ∈ A` by the residue condition,
and `w⁻¹ x w ∈ J`. -/
theorem rho_surjective {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V) (hα : HypA W α)
    (A : Subalgebra ℂ (RatFun V)) (hA : IsAffineOpen W α A) (hst : IsStable W A)
    (hi : ∀ b, groupElt W A b ∈ smallCherednik W α (normConst W) A) :
    Function.Surjective (rho W α (normConst W) A hi) := by
  sorry

