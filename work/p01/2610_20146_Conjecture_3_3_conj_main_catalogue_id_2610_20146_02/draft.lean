import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Polynomial

namespace Swarm

noncomputable section

/-! ### The function field of `V` and the action of `GL(V)` -/

section Defs

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The coordinate ring `ℂ[V] = Sym(V^*)`. -/
abbrev Coord (V : Type) [AddCommGroup V] [Module ℂ V] : Type :=
  SymmetricAlgebra ℂ (Module.Dual ℂ V)

/-- The field `ℂ(V)` of rational functions on `V`; it is also the function field of every variety
birational to `V`, in particular of the wonderful model `X`. -/
def RatFun (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Type :=
  FractionRing (Coord V)

instance : Field (RatFun V) := inferInstanceAs (Field (FractionRing (Coord V)))
instance : Algebra (Coord V) (RatFun V) :=
  inferInstanceAs (Algebra (Coord V) (FractionRing (Coord V)))
instance : Algebra ℂ (RatFun V) := inferInstanceAs (Algebra ℂ (FractionRing (Coord V)))
instance : IsScalarTower ℂ (Coord V) (RatFun V) :=
  inferInstanceAs (IsScalarTower ℂ (Coord V) (FractionRing (Coord V)))
instance : IsFractionRing (Coord V) (RatFun V) :=
  inferInstanceAs (IsFractionRing (Coord V) (FractionRing (Coord V)))

/-- A linear form on `V`, as a rational function. -/
def lin : Module.Dual ℂ V →ₗ[ℂ] RatFun V :=
  (IsScalarTower.toAlgHom ℂ (Coord V) (RatFun V)).toLinearMap ∘ₗ
    SymmetricAlgebra.ι ℂ (Module.Dual ℂ V)

/-- The action of `w ∈ GL(V)` on linear forms, `β ↦ β ∘ w⁻¹`. -/
def dualAct (w : V ≃ₗ[ℂ] V) : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V :=
  (w⁻¹ : V ≃ₗ[ℂ] V).toLinearMap.dualMap

/-- The action of `w ∈ GL(V)` on polynomial functions, `f ↦ f ∘ w⁻¹`. -/
def coordAct (w : V ≃ₗ[ℂ] V) : Coord V →ₐ[ℂ] Coord V :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) ∘ₗ dualAct w)

theorem coordAct_ι (w : V ≃ₗ[ℂ] V) (β : Module.Dual ℂ V) :
    coordAct w (SymmetricAlgebra.ι ℂ _ β) = SymmetricAlgebra.ι ℂ _ (dualAct w β) :=
  SymmetricAlgebra.lift_ι_apply _ _

theorem coordAct_inv (w : V ≃ₗ[ℂ] V) (f : Coord V) : coordAct w⁻¹ (coordAct w f) = f := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι β =>
    rw [coordAct_ι, coordAct_ι]
    congr 1
    ext x
    simp [dualAct]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem coordAct_injective (w : V ≃ₗ[ℂ] V) : Function.Injective (coordAct w) :=
  Function.LeftInverse.injective (coordAct_inv w)

/-- The action of `w ∈ GL(V)` on rational functions, `f ↦ f ∘ w⁻¹`. -/
def funAct (w : V ≃ₗ[ℂ] V) : RatFun V →ₐ[ℂ] RatFun V :=
  IsFractionRing.liftAlgHom (A := Coord V) (K := RatFun V)
    (g := (IsScalarTower.toAlgHom ℂ (Coord V) (RatFun V)).comp (coordAct w))
    ((IsFractionRing.injective (Coord V) (RatFun V)).comp (coordAct_injective w))

/-! ### The reflection arrangement -/

/-- `s ∈ GL(V)` is a (complex) reflection if `s - 1` has rank one. -/
def IsReflection (s : V ≃ₗ[ℂ] V) : Prop :=
  Module.finrank ℂ (LinearMap.range (s.toLinearMap - LinearMap.id)) = 1

open Classical in
/-- The set `S` of reflections of the finite group `W`. -/
def refl (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] : Finset W :=
  Finset.univ.filter fun s => IsReflection (s : V ≃ₗ[ℂ] V)

variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

/-- The chosen linear forms `α_s`, `s ∈ S`. -/
def roots : Set (Module.Dual ℂ V) := {β | ∃ s ∈ refl W, β = α s}

/-- A flat of the arrangement, given by its annihilator `M ⊆ V^*`: `M` is spanned by the forms
`α_s` that it contains. -/
def IsFlat (M : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  Submodule.span ℂ (roots W α ∩ M) = M

/-- An irreducible flat (again given by its annihilator `M ≠ 0`): the forms `α_s` in `M` are not
distributed over the two summands of a nontrivial direct sum decomposition of `M`. The irreducible
flats form the minimal building set of De Concini and Procesi. -/
def IsIrredFlat (M : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  IsFlat W α M ∧ M ≠ ⊥ ∧ ∀ M₁ M₂ : Submodule ℂ (Module.Dual ℂ V),
    M₁ ⊔ M₂ = M → M₁ ⊓ M₂ = ⊥ → (∀ β ∈ roots W α, β ∈ M → β ∈ M₁ ∨ β ∈ M₂) →
      M₁ = ⊥ ∨ M₂ = ⊥

/-- Nested sets (for the building set of irreducible flats): sums of two or more pairwise
incomparable members are not irreducible. -/
def IsNested (N : Finset (Submodule ℂ (Module.Dual ℂ V))) : Prop :=
  (∀ B ∈ N, IsIrredFlat W α B) ∧
    ∀ T ⊆ N, 2 ≤ T.card → IsAntichain (· ≤ ·) (T : Set (Submodule ℂ (Module.Dual ℂ V))) →
      ¬ IsIrredFlat W α (T.sup id)

/-- A basis `(b_B)_{B ∈ N}` of `V^*` made of forms `α_s` and adapted to the nested set `N`:
`b_B` lies in `B` and in no smaller member of `N`. (A nested set with an adapted basis is a maximal
nested set.) -/
def IsAdapted (N : Finset (Submodule ℂ (Module.Dual ℂ V)))
    (b : Submodule ℂ (Module.Dual ℂ V) → Module.Dual ℂ V) : Prop :=
  (∀ B ∈ N, b B ∈ roots W α ∧ b B ∈ B ∧ ∀ C ∈ N, C < B → b B ∉ C) ∧
    LinearIndependent ℂ (fun B : N => b B) ∧ Submodule.span ℂ (Set.range fun B : N => b B) = ⊤

/-- The coordinate ring, inside `ℂ(V)`, of the De Concini–Procesi chart of the wonderful model
attached to a maximal nested set `N` with adapted basis `b`. The chart has coordinates `u_B`
(`B ∈ N`) with `b_B = ∏_{C ⊇ B} u_C`; every form `α_s` is `b_B · P_s(u)` for `B` the least member
of `N` containing `α_s`, and the chart is the open subset of the affine space with coordinates `u`
where all `P_s` are nonzero. So its ring is generated by the `b_B`, the `b_C / b_B` for `C ⊆ B`
(which are the monomials in the `u`'s), and the `P_s⁻¹ = b_B / α_s`. -/
def chartRing (N : Finset (Submodule ℂ (Module.Dual ℂ V)))
    (b : Submodule ℂ (Module.Dual ℂ V) → Module.Dual ℂ V) : Subalgebra ℂ (RatFun V) :=
  Algebra.adjoin ℂ
    ({f | ∃ B ∈ N, f = lin (b B)} ∪ {f | ∃ B ∈ N, ∃ C ∈ N, C ≤ B ∧ f = lin (b C) / lin (b B)} ∪
      {f | ∃ x ∈ roots W α, ∃ B ∈ N, x ∈ B ∧ (∀ C ∈ N, x ∈ C → B ≤ C) ∧ f = lin (b B) / lin x})

/-- The local ring at a prime `q` of a subring `A` of `ℂ(V)`, as a subset of `ℂ(V)`. -/
def localRing (A : Subalgebra ℂ (RatFun V)) (q : Ideal A) : Set (RatFun V) :=
  {f | ∃ a t : A, t ∉ q ∧ f = (a : RatFun V) / t}

/-- `A ⊆ ℂ(V)` is the coordinate ring `O_X(U)` of a (nonempty) affine open subset `U` of the
wonderful model `X` of the reflection arrangement (minimal building set). `X` is the separated
integral scheme with function field `ℂ(V)` covered by the charts `chartRing`; an affine open subset
is a finitely generated subalgebra all of whose local rings are local rings of `X`. -/
def IsAffineOpen (A : Subalgebra ℂ (RatFun V)) : Prop :=
  A.FG ∧ ∀ q : Ideal A, q.IsPrime → ∃ N b, IsNested W α N ∧ IsAdapted W α N b ∧
    ∃ q' : Ideal (chartRing W α N b), q'.IsPrime ∧ localRing A q = localRing _ q'

/-- `A` is stable under `W`. -/
def IsStable (A : Subalgebra ℂ (RatFun V)) : Prop :=
  ∀ w ∈ W, ∀ a ∈ A, funAct w a ∈ A

/-! ### Vector fields, the divisor `D = X ∖ V_reg`, the divisors `H'_s` -/

/-- Rational vector fields on `X`. -/
abbrev VF (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Type :=
  Derivation ℂ (RatFun V) (RatFun V)

/-- `v` is a regular vector field on `U`, where `A = O_X(U)`; that is `v ∈ T_X(U)`. -/
def IsRegularVF (A : Subalgebra ℂ (RatFun V)) (v : VF V) : Prop := ∀ a ∈ A, v a ∈ A

/-- The equation `∏_s α_s` of the union of the reflection hyperplanes. -/
def disc : RatFun V := ∏ s ∈ refl W, lin (α s)

/-- The ideal of functions on `U` vanishing on `D ∩ U = U ∖ V_reg`, the zero set of `∏ α_s`. -/
def bdryIdeal (A : Subalgebra ℂ (RatFun V)) : Set (RatFun V) :=
  {a | a ∈ A ∧ ∃ n : ℕ, ∃ b ∈ A, a ^ n = disc W α * b}

/-- `v ∈ T_X(-log D)(U)`: a regular vector field on `U` preserving the ideal of `D`. -/
def IsLogVF (A : Subalgebra ℂ (RatFun V)) (v : VF V) : Prop :=
  IsRegularVF A v ∧ ∀ a ∈ bdryIdeal W α A, v a ∈ bdryIdeal W α A

/-- The rational function `f` is regular at the generic point of the hyperplane `ker β`, which is
also the generic point of its proper transform in `X`. -/
def RegularAt (β : Module.Dual ℂ V) (f : RatFun V) : Prop :=
  ∃ p q : Coord V, ¬ SymmetricAlgebra.ι ℂ _ β ∣ q ∧
    f = algebraMap _ (RatFun V) p / algebraMap _ (RatFun V) q

/-- The rational function `f` is regular and zero at the generic point of `ker β`. -/
def VanishesAt (β : Module.Dual ℂ V) (f : RatFun V) : Prop :=
  ∃ g, RegularAt β g ∧ f = lin β * g

/-- The ideal in `A = O_X(U)` of the proper transform `H'_s` of the hyperplane `ker β`, `β = α_s`:
if the generic point of `H'_s` is in `U`, i.e. if all functions in `A` are regular there, the
functions vanishing there; and otherwise (`H'_s ∩ U = ∅`) all of `A`. -/
def hypIdeal (A : Subalgebra ℂ (RatFun V)) (β : Module.Dual ℂ V) : Set (RatFun V) :=
  {a | a ∈ A ∧ ((∀ f ∈ A, RegularAt β f) → VanishesAt β a)}

/-! ### The algebra `Rees (ℂ[c] ⊗ (D ⋊ W))` and the Dunkl operators -/

/-- The algebra `End_ℂ(ℂ(V))` of all `ℂ`-linear operators on `ℂ(V)`. -/
def Op (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Type :=
  Module.End ℂ (RatFun V)

instance : Ring (Op V) := inferInstanceAs (Ring (Module.End ℂ (RatFun V)))
instance : Algebra ℂ (Op V) := inferInstanceAs (Algebra ℂ (Module.End ℂ (RatFun V)))

/-- A `ℂ`-linear map `ℂ(V) → ℂ(V)` as an element of `Op V`. -/
def opOf (T : RatFun V →ₗ[ℂ] RatFun V) : Op V := T

/-- The ambient algebra `End_ℂ(ℂ(V))[c][ℏ]`. The algebra `D(ℂ(V)) ⋊ W` acts faithfully on `ℂ(V)`, and
the Rees algebra `⊕_i ℏ^i (ℂ[c] ⊗ F^i)` is a subalgebra of `(ℂ[c] ⊗ (D(ℂ(V)) ⋊ W))[ℏ]`; so all sheaves
of algebras of the paper have their sections in this algebra. -/
def Amb (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Type :=
  (Op V)[X][X]

instance : Ring (Amb V) := inferInstanceAs (Ring (Op V)[X][X])
instance : Algebra ℂ (Amb V) := inferInstanceAs (Algebra ℂ (Op V)[X][X])

/-- An operator on `ℂ(V)` as a constant in the ambient algebra. -/
def emb : Op V →+* Amb V := (C : (Op V)[X] →+* (Op V)[X][X]).comp C

/-- The parameter `c`. -/
def cc : Amb V := (C X : (Op V)[X][X])

/-- The Rees parameter `ℏ`. -/
def hbar : Amb V := (X : (Op V)[X][X])

/-- Multiplication operators. -/
def mulOp : RatFun V →+* Op V := (Algebra.lmul ℂ (RatFun V)).toRingHom

/-- The function `f` as an element of the ambient algebra. -/
def fn (f : RatFun V) : Amb V := emb (mulOp f)

/-- An element of `ℂ(V)[c]` as an element of the ambient algebra. -/
def scal : (RatFun V)[X] →+* Amb V := (C : (Op V)[X] →+* (Op V)[X][X]).comp (mapRingHom mulOp)

/-- The group element `w` as an element of the ambient algebra. -/
def gr (w : V ≃ₗ[ℂ] V) : Amb V := emb (opOf (funAct w).toLinearMap)

/-- `ℏ v` for a vector field `v`. -/
def hv (v : VF V) : Amb V := hbar * emb (opOf (v : RatFun V →ₗ[ℂ] RatFun V))

/-- `f = (f_s)_s` is a family of representatives of the classes `κ_s χ_{H'_s}(v)` in
`O_X⟨H'_s⟩ / O_X`. Here `χ_{H'} : T_X → O_X⟨H'⟩ / O_X = Hom(I, O_X / I)` (`I` the ideal of `H'`) sends
`v` to `(a ↦ v(a) mod I)`; in terms of a local equation `h` it is the class of `v(h)/h`. -/
def IsRep (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (v : VF V) (f : W → RatFun V) : Prop :=
  ∀ s ∈ refl W, ∀ a ∈ hypIdeal A (α s), f s * a - κ s • v a ∈ hypIdeal A (α s)

/-- The Etingof–Dunkl operators `F(U)`: the `O_X(U)`-module generated by the elements
`ℏ v + c ∑_s f_s s`, `v ∈ T_X(U)`, `f_s` in the class `κ_s χ_{H'_s}(v)`. -/
def etingofDunkl (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) : AddSubgroup (Amb V) :=
  AddSubgroup.closure {x | ∃ g ∈ A, ∃ v, IsRegularVF A v ∧ ∃ f, IsRep W α κ A v f ∧
    x = fn g * (hv v + cc * ∑ s ∈ refl W, fn (f s) * gr s)}

/-- `v = ∂_ξ`, the constant vector field in the direction `ξ ∈ V`. -/
def IsConstVF (ξ : V) (v : VF V) : Prop := ∀ β : Module.Dual ℂ V, v (lin β) = algebraMap ℂ _ (β ξ)

/-- `ε(s) v(α_s)/α_s`, where `ε = det`; for `v = ∂_ξ` this is `ε(s) ⟨ξ, α_s⟩ / α_s`. -/
def dlogCoeff (v : VF V) (s : W) : RatFun V :=
  LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap • (v (lin (α s)) / lin (α s))

/-- The standard Dunkl operator `D_v = ℏ v - c ∑_s ε(s) (v(α_s)/α_s) s`. -/
def dunkl (v : VF V) : Amb V :=
  hv v - cc * ∑ s ∈ refl W, fn (dlogCoeff W α v s) * gr s

/-- The sections over `U ∩ V_reg` of the sheaf of standard Dunkl operators: the module over
`O(U ∩ V_reg) = A[1/∏ α_s]` generated by the `D_ξ`, `ξ ∈ V`. -/
def standardDunkl (A : Subalgebra ℂ (RatFun V)) : AddSubgroup (Amb V) :=
  AddSubgroup.closure {x | ∃ g, (∃ n : ℕ, disc W α ^ n * g ∈ A) ∧ ∃ ξ v, IsConstVF ξ v ∧
    x = fn g * dunkl W α v}

/-- The good Dunkl operators `J(U) = F(U) ∩ j_* J|_{V_reg}(U)`. -/
def goodDunkl (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) : AddSubgroup (Amb V) :=
  etingofDunkl W α κ A ⊓ standardDunkl W α A

/-- The small Cherednik algebra `H_c^∘(X, W)(U)`: the `ℂ[c][ℏ]`-subalgebra generated by `O_X(U)`,
`W` and `J(U)`. -/
def smallCherednik (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) : Subalgebra ℂ (Amb V) :=
  Algebra.adjoin ℂ ({cc, hbar} ∪ {x | ∃ a ∈ A, x = fn a} ∪ {x | ∃ w ∈ W, x = gr w} ∪
    goodDunkl W α κ A)

/-- The left ideal of `H_c^∘` generated by `J` and `ℏ`. -/
def leftIdeal (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) :
    Submodule (smallCherednik W α κ A) (smallCherednik W α κ A) :=
  Submodule.span _ {x | (x : Amb V) ∈ goodDunkl W α κ A ∨ (x : Amb V) = hbar}

/-- `M_{0,c}(U) = H_{0,c}^∘ / H_{0,c}^∘ J`, where `H_{0,c}^∘ = H_c^∘ / ℏ H_c^∘`. -/
abbrev M0 (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) : Type :=
  smallCherednik W α κ A ⧸ leftIdeal W α κ A

/-- The element `∑_w b_w w` of the ambient algebra, for `b ∈ O_X(U) ⊗ ℂ[c] W`, which is written
as a function `W → A[c]`. -/
def groupElt (A : Subalgebra ℂ (RatFun V)) (b : W → A[X]) : Amb V :=
  ∑ w : W, scal ((b w).map (algebraMap A (RatFun V))) * gr w

/-- The map `ρ = π ∘ i : O_X ⊗ ℂ[c] W → M_{0,c}` over `U`. -/
def rho (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))
    (hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A) (b : W → A[X]) : M0 W α κ A :=
  Submodule.Quotient.mk ⟨groupElt W A b, hi b⟩

/-- The map `π ∘ ψ₀ : T_X(-log D) → M_{0,c}`, `v ↦ [ℏ v]`, over `U`. -/
def piPsi (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))
    (hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α κ A)
    (v : {v : VF V // IsLogVF W α A v}) : M0 W α κ A :=
  Submodule.Quotient.mk ⟨hv v.1, hψ v.1 v.2⟩

/-- The sheaf `Gau(W)` of Gaudin algebras over `U`: the image of Aguirre's morphism
`T_X(-log D) → O_X ⊗ t¹_W`, `v ↦ c ∑_{s ∈ S} ε(s) ⟨v, dlog α_s⟩ s`, which extends
`∂_ξ ↦ H_ξ = c ∑_s ε(s) (⟨ξ, α_s⟩/α_s) s` from `V_reg`. -/
def gaudin (A : Subalgebra ℂ (RatFun V)) : Set (W → A[X]) :=
  {b | ∃ v, IsLogVF W α A v ∧ (∀ s ∈ refl W, ∃ a : A, (a : RatFun V) = dlogCoeff W α v s ∧
    b s = X * C a) ∧ ∀ w ∉ refl W, b w = 0}

/-- The constants `κ_s = -ε(s) = -det(s)` in the residues `f_s ∈ κ_s χ_{H'_s}(v)` of the
Etingof–Dunkl operators. The paper writes `f_{H'_s} ∈ χ_{H'_s}(ξ)` and takes as standard Dunkl
operators `ℏ ∂_ξ - c ∑_s ε(s) (⟨ξ, α_s⟩/α_s) s`; the standard operators are Etingof–Dunkl operators
(which the definition of the good Dunkl operators `J = F ∩ j_* J|_{V_reg}` presupposes) exactly for
`κ_s = -ε(s)`. For real reflection groups `ε(s) = -1`, and this is literally the paper's convention. -/
def normConst {V : Type} [AddCommGroup V] [Module ℂ V] (W : Subgroup (V ≃ₗ[ℂ] V)) : W → ℂ :=
  fun s => -LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap

end Defs

/-! ### Basic facts on `ℂ(V)` -/

section Basic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem lin_eq (β : Module.Dual ℂ V) :
    lin β = algebraMap (Coord V) (RatFun V) (SymmetricAlgebra.ι ℂ _ β) := rfl

theorem funAct_algebraMap (w : V ≃ₗ[ℂ] V) (f : Coord V) :
    funAct w (algebraMap _ (RatFun V) f) = algebraMap _ _ (coordAct w f) := by
  unfold funAct
  erw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem funAct_smul (w : V ≃ₗ[ℂ] V) (r : ℂ) (f : RatFun V) : funAct w (r • f) = r • funAct w f := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← Algebra.smul_def]

theorem funAct_lin (w : V ≃ₗ[ℂ] V) (β : Module.Dual ℂ V) :
    funAct w (lin β) = lin (dualAct w β) := by
  rw [lin_eq, funAct_algebraMap, coordAct_ι, lin_eq]

theorem ratFun_ind {P : RatFun V → Prop} (hc : ∀ r : ℂ, P (algebraMap ℂ _ r))
    (hl : ∀ β, P (lin β)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹) (f : RatFun V) : P f := by
  have h1 : ∀ p : Coord V, P (algebraMap _ _ p) := by
    intro p
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => rw [← IsScalarTower.algebraMap_apply]; exact hc r
    | ι β => exact hl β
    | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := Coord V) f
  rw [div_eq_mul_inv]
  exact hmul _ _ (h1 p) (hinv _ (h1 q))

theorem algHom_ext_lin {f g : RatFun V →ₐ[ℂ] RatFun V} (h : ∀ β, f (lin β) = g (lin β)) :
    f = g := by
  ext x
  induction x using ratFun_ind with
  | hc r => simp
  | hl β => exact h β
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | hinv a ha => rw [map_inv₀, map_inv₀, ha]

theorem vf_ext_lin {f g : VF V} (h : ∀ β, f (lin β) = g (lin β)) : f = g := by
  ext x
  induction x using ratFun_ind with
  | hc r => simp
  | hl β => exact h β
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [Derivation.leibniz, Derivation.leibniz, ha, hb]
  | hinv a ha => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, ha]

theorem funAct_mul (w w' : V ≃ₗ[ℂ] V) (f : RatFun V) :
    funAct (w * w') f = funAct w (funAct w' f) := by
  have : funAct (w * w') = (funAct w).comp (funAct w') := by
    apply algHom_ext_lin
    intro β
    rw [AlgHom.comp_apply, funAct_lin, funAct_lin, funAct_lin]
    rfl
  rw [this]; rfl

theorem funAct_one (f : RatFun V) : funAct (1 : V ≃ₗ[ℂ] V) f = f := by
  have : funAct (1 : V ≃ₗ[ℂ] V) = AlgHom.id ℂ _ := by
    apply algHom_ext_lin
    intro β
    rw [funAct_lin]
    rfl
  rw [this]; rfl

theorem funAct_inv_cancel (w : V ≃ₗ[ℂ] V) (f : RatFun V) : funAct w⁻¹ (funAct w f) = f := by
  rw [← funAct_mul, inv_mul_cancel, funAct_one]

theorem funAct_cancel_inv (w : V ≃ₗ[ℂ] V) (f : RatFun V) : funAct w (funAct w⁻¹ f) = f := by
  rw [← funAct_mul, mul_inv_cancel, funAct_one]

theorem ι_injective : Function.Injective (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V)) := by
  intro a b h
  ext x
  have := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℂ V x)) h
  simpa [SymmetricAlgebra.lift_ι_apply] using this

theorem lin_injective : Function.Injective (lin : Module.Dual ℂ V → RatFun V) := by
  intro a b h
  rw [lin_eq, lin_eq] at h
  exact ι_injective (IsFractionRing.injective (Coord V) (RatFun V) h)

theorem lin_ne_zero {β : Module.Dual ℂ V} (h : β ≠ 0) : lin β ≠ (0 : RatFun V) := by
  intro h'
  exact h (lin_injective (by rw [h', map_zero]))

/-- Rational vector fields with prescribed values on linear forms. -/
theorem exists_vf (φ : Module.Dual ℂ V →ₗ[ℂ] RatFun V) : ∃ v : VF V, ∀ β, v (lin β) = φ β := by
  let T := TrivSqZeroExt (RatFun V) (RatFun V)
  let g0 : Coord V →ₐ[ℂ] T := SymmetricAlgebra.lift
    (((TrivSqZeroExt.inlAlgHom ℂ (RatFun V) (RatFun V)).toLinearMap ∘ₗ lin) +
      ((TrivSqZeroExt.inrHom (RatFun V) (RatFun V)).restrictScalars ℂ ∘ₗ φ))
  have hfst : ∀ p, TrivSqZeroExt.fst (g0 p) = algebraMap _ (RatFun V) p := by
    intro p
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]; rfl
    | ι β => simp [g0, SymmetricAlgebra.lift_ι_apply, lin_eq]
    | mul a b ha hb => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, TrivSqZeroExt.fst_add, ha, hb]
  have hu : ∀ y : nonZeroDivisors (Coord V), IsUnit (g0 y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst, isUnit_iff_ne_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2
  let g : RatFun V →ₐ[ℂ] T := IsLocalization.liftAlgHom (M := nonZeroDivisors (Coord V)) (f := g0) hu
  have hg : ∀ p, g (algebraMap _ _ p) = g0 p := fun p => IsLocalization.lift_eq _ _
  have hg1 : ∀ f, TrivSqZeroExt.fst (g f) = f := by
    intro f
    have : (TrivSqZeroExt.fstHom ℂ (RatFun V) (RatFun V)).comp g = AlgHom.id ℂ _ := by
      apply algHom_ext_lin
      intro β
      rw [AlgHom.comp_apply, lin_eq, hg]
      exact hfst _
    exact DFunLike.congr_fun this f
  refine ⟨Derivation.mk' ((TrivSqZeroExt.sndHom (RatFun V) (RatFun V)).restrictScalars ℂ ∘ₗ
    g.toLinearMap) ?_, ?_⟩
  · intro a b
    change TrivSqZeroExt.snd (g (a * b)) = a • TrivSqZeroExt.snd (g b) + b • TrivSqZeroExt.snd (g a)
    rw [map_mul, TrivSqZeroExt.snd_mul, hg1, hg1, op_smul_eq_smul]
  · intro β
    simp only [Derivation.coe_mk', LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [lin_eq, hg]
    simp [g0, SymmetricAlgebra.lift_ι_apply]

/-- The vector field `w v w⁻¹`. -/
def conj (w : V ≃ₗ[ℂ] V) (v : VF V) : VF V :=
  Derivation.mk' ((funAct w).toLinearMap ∘ₗ (v : RatFun V →ₗ[ℂ] RatFun V) ∘ₗ
    (funAct w⁻¹).toLinearMap) (by
      intro a b
      simp [Derivation.leibniz, funAct_cancel_inv])

theorem conj_apply (w : V ≃ₗ[ℂ] V) (v : VF V) (f : RatFun V) :
    conj w v f = funAct w (v (funAct w⁻¹ f)) := rfl

/-! ### Relations in the ambient algebra -/

theorem fn_mul (f g : RatFun V) : fn (f * g) = fn f * fn g := by simp [fn]
theorem fn_add (f g : RatFun V) : fn (f + g) = fn f + fn g := by simp [fn]
theorem fn_sub (f g : RatFun V) : fn (f - g) = fn f - fn g := by simp [fn]
theorem fn_one : fn (1 : RatFun V) = 1 := by simp [fn]
theorem fn_zero : fn (0 : RatFun V) = 0 := by simp [fn]

theorem opOf_mul_apply (S T : Op V) (f : RatFun V) :
    (show RatFun V →ₗ[ℂ] RatFun V from S * T) f =
      (show RatFun V →ₗ[ℂ] RatFun V from S) ((show RatFun V →ₗ[ℂ] RatFun V from T) f) := rfl

theorem op_ext {S T : Op V} (h : ∀ f, (show RatFun V →ₗ[ℂ] RatFun V from S) f =
    (show RatFun V →ₗ[ℂ] RatFun V from T) f) : S = T := LinearMap.ext h

theorem gr_mul (w w' : V ≃ₗ[ℂ] V) : gr (w * w') = gr w * gr w' := by
  unfold gr
  rw [← map_mul]
  exact congrArg emb (op_ext fun f => funAct_mul w w' f)

theorem gr_one : gr (1 : V ≃ₗ[ℂ] V) = 1 := by
  unfold gr
  rw [← map_one emb]
  exact congrArg emb (op_ext fun f => funAct_one f)

theorem gr_fn (w : V ≃ₗ[ℂ] V) (f : RatFun V) : gr w * fn f = fn (funAct w f) * gr w := by
  unfold gr fn
  rw [← map_mul, ← map_mul]
  exact congrArg emb (op_ext fun g => map_mul (funAct w) f g)

theorem cc_comm (x : Amb V) : cc * x = x * cc := by
  have h : ∀ y : (Op V)[X], (X : (Op V)[X]) * y = y * X := fun y => (commute_X y).eq
  have key : ∀ x : (Op V)[X][X], (C X : (Op V)[X][X]) * x = x * C X := by
    intro x
    refine Polynomial.ext fun n => ?_
    rw [coeff_C_mul, coeff_mul_C, h]
  exact key x

theorem hbar_comm (x : Amb V) : hbar * x = x * hbar := (commute_X (x : (Op V)[X][X])).eq

theorem hv_fn (v : VF V) (f : RatFun V) : hv v * fn f = fn f * hv v + hbar * fn (v f) := by
  unfold hv fn
  rw [mul_assoc, ← mul_assoc (emb (mulOp f)), ← hbar_comm, mul_assoc, ← map_mul, ← map_mul,
    ← mul_add, ← map_add]
  refine congrArg (fun z => hbar * emb z) (op_ext fun g => ?_)
  change v (f * g) = f * v g + v f * g
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]

theorem gr_hv (w : V ≃ₗ[ℂ] V) (v : VF V) : gr w * hv v = hv (conj w v) * gr w := by
  unfold hv gr
  rw [← mul_assoc, ← hbar_comm, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  refine congrArg (fun z => hbar * emb z) (op_ext fun g => ?_)
  change funAct w (v g) = conj w v (funAct w g)
  rw [conj_apply, funAct_inv_cancel]

theorem hv_smul (f : RatFun V) (v : VF V) : hv (f • v) = fn f * hv v := by
  unfold hv fn
  rw [← mul_assoc, ← hbar_comm, mul_assoc, ← map_mul]
  rfl

theorem hv_add (u v : VF V) : hv (u + v) = hv u + hv v := by
  unfold hv
  rw [← mul_add, ← map_add]
  rfl

theorem hv_zero : hv (0 : VF V) = 0 := by
  have := hv_add (0 : VF V) 0
  simpa using this

end Basic

/-! ### Commutativity of the Gaudin Hamiltonians -/

section Commute

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem unipotent_trivial (y : V ≃ₗ[ℂ] V) (hy : IsOfFinOrder y) (φ : Module.Dual ℂ V) (a : V)
    (h : ∀ x, y x = x + φ x • a) (h0 : φ a = 0) (ha : a ≠ 0) : φ = 0 := by
  have hn : ∀ n : ℕ, ∀ x, (y ^ n) x = x + ((n : ℂ) * φ x) • a := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, LinearEquiv.mul_apply, ih, h, map_add, map_smul, h0]
      push_cast
      simp only [smul_eq_mul, mul_zero, add_zero]
      module
  obtain ⟨n, hpos, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  ext x
  have := hn n x
  rw [h1] at this
  have h2 : ((n : ℂ) * φ x) • a = 0 := by simpa using this
  rcases smul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd (Nat.cast_eq_zero.mp h4) hpos.ne'
    · simpa using h4
  · exact absurd h3 ha

theorem refl_form (s : V ≃ₗ[ℂ] V) (hs : IsReflection s) (β : Module.Dual ℂ V)
    (hβ : LinearMap.ker β = LinearMap.ker (s.toLinearMap - LinearMap.id)) :
    β ≠ 0 ∧ ∃ a : V, a ≠ 0 ∧ ∀ x, s x = x + β x • a := by
  have hT : (s.toLinearMap - LinearMap.id) ≠ 0 := by
    intro h
    unfold IsReflection at hs
    rw [h, LinearMap.range_zero, finrank_bot] at hs
    exact zero_ne_one hs
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [LinearMap.ker_zero] at hβ
    exact hT (LinearMap.ker_eq_top.mp hβ.symm)
  refine ⟨hβ0, ?_⟩
  obtain ⟨x1, hx1⟩ : ∃ x, β x ≠ 0 := by
    by_contra h
    push Not at h
    exact hβ0 (LinearMap.ext h)
  have key : ∀ x, s x - x = β x • ((β x1)⁻¹ • (s x1 - x1)) := by
    intro x
    have : x - (β x * (β x1)⁻¹) • x1 ∈ LinearMap.ker β := by
      simp [hx1]
    rw [hβ] at this
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, map_sub, map_smul] at this
    have h2 : s x - x - (β x * (β x1)⁻¹) • (s x1 - x1) = 0 := by
      rw [← this]
    rw [sub_eq_zero.mp h2, smul_smul]
  refine ⟨(β x1)⁻¹ • (s x1 - x1), ?_, ?_⟩
  · intro h
    apply hT
    ext x
    have := key x
    rw [h, smul_zero] at this
    simpa using this
  · intro x
    rw [← key]; abel

/-- If two reflections of a finite group have the same root line, they have the same hyperplane. -/
theorem same_root (s t : V ≃ₗ[ℂ] V) (W : Subgroup (V ≃ₗ[ℂ] V)) [Finite W] (hs : s ∈ W) (ht : t ∈ W)
    (β γ : Module.Dual ℂ V) (hβ : β ≠ 0) (a : V) (ha : a ≠ 0) (k : ℂ) (hk : k ≠ 0)
    (h1 : ∀ x, s x = x + β x • a) (h2 : ∀ x, t x = x + γ x • (k • a)) :
    ∃ d : ℂ, γ = d • β := by
  have fin : ∀ y ∈ W, IsOfFinOrder y := fun y hy => by
    have := isOfFinOrder_of_finite (⟨y, hy⟩ : W)
    exact (Submonoid.isOfFinOrder_coe (x := (⟨y, hy⟩ : W))).mpr this
  have hβa : β a ≠ 0 := fun h => hβ (unipotent_trivial s (fin s hs) β a h1 h ha)
  obtain ⟨m, hm⟩ : ∃ m : ℂ, (t * s) a = m • a :=
    ⟨(1 + k * γ a) * (1 + β a), by
      rw [LinearEquiv.mul_apply, h1, map_add, map_smul, h2]; module⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hm
    exact ha ((LinearEquiv.map_eq_zero_iff _).mp hm)
  have hinv : (t * s)⁻¹ a = m⁻¹ • a := by
    have : (t * s)⁻¹ ((t * s) a) = a := by
      rw [← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id]
    rw [hm, map_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ hm0, one_smul, this]
  let ψ : Module.Dual ℂ V := (m⁻¹ * k) • (β a • γ - γ a • β)
  have hy : ∀ x, ((t * s)⁻¹ * (s * t)) x = x + ψ x • a := by
    intro x
    have e : (s * t) x = (t * s) x + (k * (β a * γ x - γ a * β x)) • a := by
      simp only [LinearEquiv.mul_apply, h1, h2, map_add, map_smul, smul_eq_mul]
      module
    rw [LinearEquiv.mul_apply, e, map_add, map_smul, hinv, ← LinearEquiv.mul_apply, inv_mul_cancel]
    simp only [LinearEquiv.coe_one, id, ψ, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      smul_smul]
    congr 2
    ring
  have h0 := unipotent_trivial _ (fin _ (W.mul_mem (W.inv_mem (W.mul_mem ht hs)) (W.mul_mem hs ht)))
    ψ a hy (by simp [ψ]; right; ring) ha
  refine ⟨γ a / β a, ?_⟩
  ext x
  have := DFunLike.congr_fun h0 x
  simp only [ψ, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, LinearMap.zero_apply] at this
  have h3 : β a * γ x - γ a * β x = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero (inv_ne_zero hm0) hk)
    · exact h
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h3

/-- The coefficient `⟨ξ, β⟩ / β`. -/
def om (ξ : V) (β : Module.Dual ℂ V) : RatFun V := algebraMap ℂ _ (β ξ) / lin β

/-- The 2-form `dlog β ∧ dlog γ` on `ξ, η`. -/
def wedge (ξ η : V) (β γ : Module.Dual ℂ V) : RatFun V :=
  om ξ β * om η γ - om η β * om ξ γ

theorem wedge_smul (ξ η : V) (β : Module.Dual ℂ V) (d : ℂ) : wedge ξ η β (d • β) = 0 := by
  by_cases hd : d = 0
  · simp [wedge, om, hd]
  have hd' : algebraMap ℂ (RatFun V) d ≠ 0 := by simpa using hd
  by_cases hb : lin β = (0 : RatFun V)
  · simp [wedge, om, hb]
  simp only [wedge, om, LinearMap.smul_apply, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  field_simp
  ring

theorem arnold_field {K : Type} [Field K] (a1 a2 b1 b2 c1 c2 e f d1 d2 d3 ex ey fx fy x1 y1 x2 y2 : K)
    {x3 y3 : K} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) (e1 : d1 = a1 * e + a2 * f)
    (e2 : d2 = b1 * e + b2 * f) (e3 : d3 = c1 * e + c2 * f)
    (r1 : x1 = a1 * ex + a2 * fx) (r2 : y2 = b1 * ey + b2 * fy)
    (r3 : y1 = a1 * ey + a2 * fy) (r4 : x2 = b1 * ex + b2 * fx)
    (r5 : y3 = c1 * ey + c2 * fy) (r6 : x3 = c1 * ex + c2 * fx) :
    x1 / d1 * (y2 / d2) - y1 / d1 * (x2 / d2) =
      x1 / d1 * (y3 / d3) - y1 / d1 * (x3 / d3) - (x2 / d2 * (y3 / d3) - y2 / d2 * (x3 / d3)) := by
  field_simp
  subst e1 e2 e3 r1 r2 r3 r4 r5 r6
  ring

/-- Arnold's relation. -/
theorem arnold (ξ η : V) (β γ δ e f : Module.Dual ℂ V) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (h1 : β ∈ Submodule.span ℂ {e, f}) (h2 : γ ∈ Submodule.span ℂ {e, f})
    (h3 : δ ∈ Submodule.span ℂ {e, f}) :
    wedge ξ η β γ = wedge ξ η β δ - wedge ξ η γ δ := by
  obtain ⟨a1, a2, rfl⟩ := Submodule.mem_span_pair.mp h1
  obtain ⟨b1, b2, rfl⟩ := Submodule.mem_span_pair.mp h2
  obtain ⟨c1, c2, rfl⟩ := Submodule.mem_span_pair.mp h3
  have n1 := lin_ne_zero hβ
  have n2 := lin_ne_zero hγ
  have n3 := lin_ne_zero hδ
  have L : ∀ a b : ℂ, lin (a • e + b • f) =
      algebraMap ℂ (RatFun V) a * lin e + algebraMap ℂ (RatFun V) b * lin f := by
    intro a b
    rw [map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
  have E : ∀ (a b : ℂ) (x : V), algebraMap ℂ (RatFun V) ((a • e + b • f) x) =
      algebraMap ℂ (RatFun V) a * algebraMap ℂ (RatFun V) (e x) +
        algebraMap ℂ (RatFun V) b * algebraMap ℂ (RatFun V) (f x) := by
    intro a b x
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
  simp only [wedge, om]
  exact arnold_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n1 n2 n3 (L _ _) (L _ _) (L _ _)
    (E _ _ _) (E _ _ _) (E _ _ _) (E _ _ _) (E _ _ _) (E _ _ _)

theorem mem_refl (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (s : W) :
    s ∈ refl W ↔ IsReflection (s : V ≃ₗ[ℂ] V) := by
  classical
  unfold refl
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem dual_pair (a b : V) (hli : LinearIndependent ℂ ![a, b]) (r1 r2 : ℂ) :
    ∃ φ : Module.Dual ℂ V, φ a = r1 ∧ φ b = r2 := by
  obtain ⟨g, hg⟩ := (LinearMap.exists_extend (p := Submodule.span ℂ (Set.range ![a, b]))
    ((Module.Basis.span hli).constr ℂ ![r1, r2]))
  refine ⟨g, ?_, ?_⟩
  · have := DFunLike.congr_fun hg (Module.Basis.span hli 0)
    rw [Module.Basis.constr_basis] at this
    simpa [Module.Basis.span_apply] using this
  · have := DFunLike.congr_fun hg (Module.Basis.span hli 1)
    rw [Module.Basis.constr_basis] at this
    simpa [Module.Basis.span_apply] using this

theorem finrank_pair (β γ : Module.Dual ℂ V) (n1 : β ≠ 0) (hind : ¬ ∃ d : ℂ, γ = d • β) :
    Module.finrank ℂ (Submodule.span ℂ {β, γ}) = 2 := by
  have hli2 : LinearIndependent ℂ ![β, γ] := by
    rw [LinearIndependent.pair_iff' n1]
    intro k hk
    exact hind ⟨k, hk.symm⟩
  have := finrank_span_eq_card hli2
  have e : Set.range ![β, γ] = {β, γ} := by simp [Set.pair_comm]
  rw [e] at this
  simpa using this

theorem finrank_pair_le (β γ : Module.Dual ℂ V) :
    Module.finrank ℂ (Submodule.span ℂ {β, γ}) ≤ 2 := by
  classical
  have := finrank_span_finset_le_card (R := ℂ) ({β, γ} : Finset (Module.Dual ℂ V))
  rw [Finset.coe_pair] at this
  exact this.trans Finset.card_le_two

variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

/-- The vectors `β ∘ w - β` are combinations of `α_s, α_t` if `w = s t`. -/
theorem pair_calc (s t : V ≃ₗ[ℂ] V) (β γ : Module.Dual ℂ V) (a b : V)
    (h1 : ∀ x, s x = x + β x • a) (h2 : ∀ x, t x = x + γ x • b) (φ : Module.Dual ℂ V) :
    φ ∘ₗ (s * t).toLinearMap - φ = φ a • β + (φ b + φ a * β b) • γ := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.mul_apply,
    h1, h2, map_add, map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply]
  ring

/-- The hypothesis on the forms `α_s`. -/
def HypA : Prop := ∀ s ∈ refl W, LinearMap.ker (α s) =
      LinearMap.ker ((s : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id)

theorem form_of (hα : HypA W α) (s : W) (hs : s ∈ refl W) :
    α s ≠ 0 ∧ ∃ a : V, a ≠ 0 ∧ ∀ x, (s : V ≃ₗ[ℂ] V) x = x + α s x • a :=
  refl_form (s : V ≃ₗ[ℂ] V) ((mem_refl W s).mp hs) (α s) (hα s hs)

theorem span_pair_eq (s t s' t' : W) (hs : s ∈ refl W) (ht : t ∈ refl W) (hs' : s' ∈ refl W)
    (ht' : t' ∈ refl W) (hα : HypA W α)
    (h : s * t = s' * t') (hind : ¬ ∃ d : ℂ, α t = d • α s) :
    α s' ∈ Submodule.span ℂ {α s, α t} ∧ α t' ∈ Submodule.span ℂ {α s, α t} := by
  obtain ⟨n1, a, ha, h1⟩ := form_of W α hα s hs
  obtain ⟨n2, b, hb, h2⟩ := form_of W α hα t ht
  obtain ⟨-, a', -, h1'⟩ := form_of W α hα s' hs'
  obtain ⟨-, b', -, h2'⟩ := form_of W α hα t' ht'
  have hli : LinearIndependent ℂ ![a, b] := by
    rw [LinearIndependent.pair_iff' ha]
    intro k hk
    apply hind
    have hk0 : k ≠ 0 := by rintro rfl; exact hb (by simpa using hk.symm)
    exact same_root s t W s.2 t.2 _ _ n1 a ha k hk0 h1 (by simpa [hk] using h2)
  have hsub : Submodule.span ℂ {α s, α t} ≤ Submodule.span ℂ {α s', α t'} := by
    have key : ∀ φ : Module.Dual ℂ V, φ a • α s + (φ b + φ a * α s b) • α t ∈
        Submodule.span ℂ {α s', α t'} := by
      intro φ
      rw [← pair_calc _ _ _ _ a b h1 h2 φ]
      have e : (s : V ≃ₗ[ℂ] V) * t = s' * t' := congrArg Subtype.val h
      rw [e, pair_calc _ _ _ _ a' b' h1' h2' φ]
      exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
    obtain ⟨φ1, hφ1⟩ := dual_pair a b hli 1 0
    obtain ⟨φ2, hφ2⟩ := dual_pair a b hli 0 1
    have m2 : α t ∈ Submodule.span ℂ {α s', α t'} := by
      have := key φ2
      rw [hφ2.1, hφ2.2] at this
      simpa using this
    have m1 : α s ∈ Submodule.span ℂ {α s', α t'} := by
      have := key φ1
      rw [hφ1.1, hφ1.2] at this
      have h3 := Submodule.sub_mem _ this (Submodule.smul_mem _ (0 + 1 * α s b) m2)
      simpa using h3
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact m1
    · exact m2
  have heq : Submodule.span ℂ {α s, α t} = Submodule.span ℂ {α s', α t'} := by
    apply Submodule.eq_of_le_of_finrank_le hsub
    rw [finrank_pair _ _ n1 hind]
    exact finrank_pair_le _ _
  rw [heq]
  exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩

theorem refl_conj {s w : W} (hs : s ∈ refl W) : w * s * w⁻¹ ∈ refl W := by
  have hs' : IsReflection (s : V ≃ₗ[ℂ] V) := (mem_refl W s).mp hs
  have : IsReflection ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V) := by
    unfold IsReflection at hs' ⊢
    rw [← hs']
    have e : ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id =
        (w : V ≃ₗ[ℂ] V).toLinearMap ∘ₗ ((s : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id) ∘ₗ
          ((w : V ≃ₗ[ℂ] V)⁻¹).toLinearMap := by
      ext x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        Subgroup.coe_mul, Subgroup.coe_inv, LinearEquiv.mul_apply, map_sub]
      congr 1
      rw [← LinearEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [e, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top]
    · exact LinearEquiv.finrank_map_eq (w : V ≃ₗ[ℂ] V) _
    · exact LinearEquiv.range _
  exact (mem_refl W _).mpr this

open Classical in
theorem wedge_sum (ξ η : V) (hα : HypA W α) (w : W) :
    ∑ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w), wedge ξ η (α p.1) (α p.2) = 0 := by
  have n0 : ∀ s ∈ refl W, α s ≠ 0 := fun s hs => (form_of W α hα s hs).1
  by_cases hA : ∀ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
      ∃ d : ℂ, α p.2 = d • α p.1
  · apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨d, hd⟩ := hA p hp
    rw [hd, wedge_smul]
  push Not at hA
  obtain ⟨⟨s, t⟩, hst, hind⟩ := hA
  simp only [Finset.mem_filter, Finset.mem_product] at hst
  have hpl : ∀ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
      wedge ξ η (α p.1) (α p.2) = wedge ξ η (α p.1) (α s) - wedge ξ η (α p.2) (α s) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    have := span_pair_eq W α s t p.1 p.2 hst.1.1 hst.1.2 hp.1.1 hp.1.2 hα (hst.2.trans hp.2.symm)
      (by push Not; exact hind)
    exact arnold ξ η _ _ _ (α s) (α t) (n0 _ hp.1.1) (n0 _ hp.1.2) (n0 _ hst.1.1) this.1 this.2
      (Submodule.subset_span (by simp))
  rw [Finset.sum_congr rfl hpl, Finset.sum_sub_distrib, sub_eq_zero]
  symm
  apply Finset.sum_nbij' (fun p => (p.2, p.2⁻¹ * p.1 * p.2)) (fun p => (p.1 * p.2 * p.1⁻¹, p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, ?_⟩, ?_⟩
    · simpa using refl_conj W (w := p.2⁻¹) hp.1.1
    · rw [← hp.2]; group
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨refl_conj W hp.1.2, hp.1.1⟩, ?_⟩
    rw [← hp.2]; group
  · intro p _
    ext1
    · simp only; group
    · rfl
  · intro p _
    ext1
    · rfl
    · simp only; group
  · intro p _
    rfl

end Commute

/-! ### Normal forms -/

section Gam

variable {R B ι : Type} [CommRing R] [Ring B] [Fintype ι] [DecidableEq ι] (κ : R →+* B) (y : ι → B)
  (hy : ∀ i j, y i * y j = y j * y i)

/-- Ordered monomials in commuting elements. -/
def monHom (hy : ∀ i j, y i * y j = y j * y i) : (ι → Multiplicative ℕ) →* B :=
  MonoidHom.noncommPiCoprod (fun i => powersHom B (y i)) (by
    intro i j _ a b
    simp only [powersHom_apply]
    exact (show Commute (y i) (y j) from hy i j).pow_pow _ _)

/-- The monomial `y^m`. -/
def mon (m : ι →₀ ℕ) : B := monHom y hy (fun i => Multiplicative.ofAdd (m i))

theorem mon_zero : mon y hy 0 = 1 := (monHom y hy).map_one

theorem mon_add (m m' : ι →₀ ℕ) : mon y hy (m + m') = mon y hy m * mon y hy m' := by
  unfold mon
  rw [← map_mul]
  rfl

theorem mon_single (i : ι) : mon y hy (Finsupp.single i 1) = y i := by
  have h : (fun j => Multiplicative.ofAdd ((Finsupp.single i 1 : ι →₀ ℕ) j)) =
      Pi.mulSingle i (Multiplicative.ofAdd 1) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.mulSingle_eq_of_ne h, Finsupp.single_eq_of_ne h]
  unfold mon
  rw [h]
  refine (MonoidHom.noncommPiCoprod_mulSingle (N := fun _ => Multiplicative ℕ)
    (fun i => powersHom B (y i)) i (Multiplicative.ofAdd 1)).trans ?_
  simp [powersHom_apply]

/-- `∑ r_m Y^m ↦ ∑ κ(r_m) y^m`. -/
def gam : MvPolynomial ι R →+ B where
  toFun q := q.coeff.sum fun m r => κ r * mon y hy m
  map_zero' := by simp
  map_add' p q := by
    change (p.coeff + q.coeff).sum _ = _
    rw [Finsupp.sum_add_index']
    · intro m; simp
    · intro m r s; rw [map_add, add_mul]

theorem gam_monomial (m : ι →₀ ℕ) (r : R) :
    gam κ y hy (MvPolynomial.monomial m r) = κ r * mon y hy m := by
  change (Finsupp.single m r).sum (fun m r => κ r * mon y hy m) = _
  rw [Finsupp.sum_single_index]
  simp

theorem gam_C (r : R) : gam κ y hy (MvPolynomial.C r) = κ r := by
  rw [MvPolynomial.C_apply, gam_monomial, mon_zero, mul_one]

theorem gam_C_mul (r : R) (q : MvPolynomial ι R) :
    gam κ y hy (MvPolynomial.C r * q) = κ r * gam κ y hy q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a => rw [MvPolynomial.C_mul_monomial, gam_monomial, gam_monomial, map_mul, mul_assoc]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]

theorem gam_mul_X (i : ι) (q : MvPolynomial ι R) :
    gam κ y hy (q * MvPolynomial.X i) = gam κ y hy q * y i := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, gam_monomial, gam_monomial, mon_add,
      mon_single, mul_one, mul_assoc]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

theorem y_mul_gam (hR : ∀ i r, ∃ r', y i * κ r = κ r * y i + κ r') (i : ι) (q : MvPolynomial ι R) :
    ∃ q', y i * gam κ y hy q = gam κ y hy q' := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    obtain ⟨r', hr⟩ := hR i a
    refine ⟨MvPolynomial.monomial (Finsupp.single i 1 + m) a + MvPolynomial.monomial m r', ?_⟩
    rw [map_add, gam_monomial, gam_monomial, gam_monomial, ← mul_assoc, hr, add_mul, mon_add,
      mon_single, mul_assoc]
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by rw [map_add, map_add, mul_add, hp, hq]⟩

theorem gam_map {B' : Type} [Ring B'] (f : B →+* B') (hy' : ∀ i j, f (y i) * f (y j) = f (y j) * f (y i))
    (q : MvPolynomial ι R) :
    f (gam κ y hy q) = gam (f.comp κ) (fun i => f (y i)) hy' q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [gam_C, gam_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [gam_mul_X, gam_mul_X, map_mul, hp]

end Gam

/-! ### Linear independence of the operators `f ∂^m w` -/

section Free

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Index set for a basis of `V^*`. -/
abbrev Idx (V : Type) [AddCommGroup V] [Module ℂ V] : Type :=
  Fin (Module.finrank ℂ (Module.Dual ℂ V))

/-- A basis of `V^*`. -/
def bas : Module.Basis (Idx V) ℂ (Module.Dual ℂ V) := Module.finBasis ℂ (Module.Dual ℂ V)

theorem exists_par (i : Idx V) : ∃ v : VF V, ∀ β, v (lin β) = algebraMap ℂ _ (bas.repr β i) := by
  obtain ⟨v, hv⟩ := exists_vf ((Algebra.linearMap ℂ (RatFun V)) ∘ₗ (bas (V := V)).coord i)
  exact ⟨v, fun β => by rw [hv]; rfl⟩

/-- The partial derivatives with respect to the coordinates `bas`. -/
def par (i : Idx V) : VF V := (exists_par i).choose

theorem par_lin (i : Idx V) (β : Module.Dual ℂ V) :
    par i (lin β) = algebraMap ℂ _ (bas.repr β i) := (exists_par i).choose_spec β

theorem vf_eq_sum (v : VF V) : v = ∑ i, v (lin (bas i)) • par i := by
  apply vf_ext_lin
  intro β
  have e : ∀ s : Finset (Idx V), (∑ i ∈ s, v (lin (bas i)) • par i) (lin β) =
      ∑ i ∈ s, v (lin (bas i)) * algebraMap ℂ _ (bas.repr β i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, par_lin, smul_eq_mul]
  rw [e]
  conv_lhs => rw [← bas.sum_repr β]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Derivation.map_smul, Algebra.smul_def, mul_comm]

theorem par_comm (i j : Idx V) (f : RatFun V) : par i (par j f) = par j (par i f) := by
  have : ⁅par i, par j⁆ = (0 : VF V) := by
    apply vf_ext_lin
    intro β
    rw [Derivation.commutator_apply, par_lin, par_lin]
    simp
  have h := DFunLike.congr_fun this f
  rw [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem hv_par_comm (i j : Idx V) : hv (par i) * hv (par j) = hv (par (V := V) j) * hv (par i) := by
  unfold hv
  have e : ∀ a b : Op V, hbar * emb a * (hbar * emb b) = hbar * (hbar * emb (a * b)) := by
    intro a b
    rw [mul_assoc, ← mul_assoc (emb a), ← hbar_comm, map_mul, mul_assoc]
  rw [e, e]
  exact congrArg (fun z => hbar * (hbar * emb z)) (op_ext fun f => par_comm i j f)

/-- Coefficients `ℂ(V)[c][ℏ]`. -/
abbrev Coef (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Type :=
  (RatFun V)[X][X]

/-- `ℂ(V)[c][ℏ]` inside the ambient algebra. -/
def coef : Coef V →+* Amb V :=
  (mapRingHom (mapRingHom mulOp) : (RatFun V)[X][X] →+* (Op V)[X][X])

theorem coef_CC (f : RatFun V) : coef (C (C f)) = fn f := by
  change (Polynomial.map (mapRingHom mulOp) (C (C f)) : (Op V)[X][X]) = C (C (mulOp f))
  simp

theorem coef_C (f : (RatFun V)[X]) : coef (C f) = scal f := by
  change (Polynomial.map (mapRingHom mulOp) (C f) : (Op V)[X][X]) = C (mapRingHom mulOp f)
  simp

theorem coef_X : coef (X : Coef V) = hbar := by
  change (Polynomial.map (mapRingHom mulOp) X : (Op V)[X][X]) = X
  simp

theorem coef_CX : coef (C X : Coef V) = cc := by
  change (Polynomial.map (mapRingHom mulOp) (C X) : (Op V)[X][X]) = C X
  simp

theorem mulOp_injective : Function.Injective (mulOp : RatFun V → Op V) := by
  intro f g h
  have : (show RatFun V →ₗ[ℂ] RatFun V from mulOp f) 1 =
      (show RatFun V →ₗ[ℂ] RatFun V from mulOp g) 1 := by rw [h]
  change f * 1 = g * 1 at this
  simpa using this

theorem coef_injective : Function.Injective (coef : Coef V → Amb V) :=
  Polynomial.map_injective _ (Polynomial.map_injective _ mulOp_injective)

instance : CharZero (RatFun V) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (RatFun V)).injective

/-- `∑ r_m Y^m ↦ ∑ r_m (ℏ∂)^m`. -/
def al : MvPolynomial (Idx V) (Coef V) →+ Amb V := gam coef (fun i => hv (par i)) hv_par_comm

/-- The commutator with a linear form, on symbols. -/
def Nop (β : Module.Dual ℂ V) (q : MvPolynomial (Idx V) (Coef V)) : MvPolynomial (Idx V) (Coef V) :=
  ∑ i, MvPolynomial.C (X * C (C (par i (lin β)))) * MvPolynomial.pderiv i q

theorem Nop_add (β : Module.Dual ℂ V) (p q : MvPolynomial (Idx V) (Coef V)) :
    Nop β (p + q) = Nop β p + Nop β q := by
  simp only [Nop, map_add, mul_add, Finset.sum_add_distrib]

theorem fn_algebraMap (r : ℂ) : fn (algebraMap ℂ (RatFun V) r) = algebraMap ℂ (Amb V) r := by
  unfold fn emb
  change (C (C (mulOp (algebraMap ℂ (RatFun V) r))) : (Op V)[X][X]) = algebraMap ℂ (Op V)[X][X] r
  rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
  congr 2
  refine op_ext fun f => ?_
  change algebraMap ℂ (RatFun V) r * f = r • f
  rw [Algebra.smul_def]

theorem fn_const_comm (r : ℂ) (x : Amb V) :
    fn (algebraMap ℂ _ r) * x = x * fn (algebraMap ℂ _ r) := by
  rw [fn_algebraMap, Algebra.commutes]

set_option maxHeartbeats 1000000 in
theorem al_mul_fn (β : Module.Dual ℂ V) (q : MvPolynomial (Idx V) (Coef V)) :
    al q * fn (lin β) = al (MvPolynomial.C (C (C (lin β))) * q + Nop β q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have : Nop β (MvPolynomial.C a : MvPolynomial (Idx V) (Coef V)) = 0 := by simp [Nop]
    rw [this, add_zero, ← MvPolynomial.C_mul]
    unfold al
    rw [gam_C, gam_C, ← coef_CC, ← map_mul, mul_comm]
  | add p q hp hq =>
    rw [map_add, add_mul, hp, hq, Nop_add, ← map_add]
    exact congrArg al (by ring)
  | mul_X p i hp =>
    have ra : ∀ a p n x d : MvPolynomial (Idx V) (Coef V), (a * p + n) * x + d = a * (p * x) + (n * x + d) := by
      intros; ring
    have h1 : ∀ p : MvPolynomial (Idx V) (Coef V), al (p * MvPolynomial.X i) = al p * hv (par i) :=
      fun p => gam_mul_X _ _ _ _ _
    have h2 : Nop β (p * MvPolynomial.X i) = Nop β p * MvPolynomial.X i +
        MvPolynomial.C (X * C (C (par i (lin β)))) * p := by
      unfold Nop
      simp only [MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm) ?_
      · rw [Finset.sum_eq_single i]
        · rw [MvPolynomial.pderiv_X_self, mul_one]
        · intro j _ hj
          rw [MvPolynomial.pderiv_X_of_ne hj.symm, mul_zero, mul_zero]
        · simp
    have h3 : al (MvPolynomial.C (X * C (C (par i (lin β)))) * p) =
        al p * (hbar * fn (par i (lin β))) := by
      have : al (MvPolynomial.C (X * C (C (par i (lin β)))) * p) =
          coef (X * C (C (par i (lin β)))) * al p := gam_C_mul _ _ _ _ _
      rw [this, map_mul, coef_X, coef_CC, par_lin, mul_assoc, fn_const_comm, ← mul_assoc,
        hbar_comm, mul_assoc]
    rw [h1, mul_assoc, hv_fn, mul_add, ← mul_assoc, hp, h2, ← h3, ← h1, ← map_add]
    exact congrArg al (ra _ _ _ _ _)

/-- `q` has degree `< D`. -/
def LowDeg (D : ℕ) (q : MvPolynomial (Idx V) (Coef V)) : Prop :=
  ∀ m : Idx V →₀ ℕ, D ≤ m.degree → q.coeff m = 0

theorem coeff_Nop (β : Module.Dual ℂ V) (q : MvPolynomial (Idx V) (Coef V)) (m : Idx V →₀ ℕ) :
    (Nop β q).coeff m = ∑ i, X * C (C (par i (lin β))) *
      (q.coeff (m + Finsupp.single i 1) * ((m i : Coef V) + 1)) := by
  unfold Nop
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]

theorem lowDeg_Nop {D : ℕ} (β : Module.Dual ℂ V) {q : MvPolynomial (Idx V) (Coef V)}
    (h : LowDeg (D + 1) q) : LowDeg D (Nop β q) := by
  intro m hm
  rw [coeff_Nop]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul, mul_zero]

theorem lowDeg_zero {q : MvPolynomial (Idx V) (Coef V)} (h : LowDeg 0 q) : q = 0 :=
  MvPolynomial.ext _ _ fun m => by rw [h m (Nat.zero_le _)]; rfl

theorem exists_lowDeg (q : MvPolynomial (Idx V) (Coef V)) : ∃ D, LowDeg D q := by
  refine ⟨q.support.sup Finsupp.degree + 1, fun m hm => ?_⟩
  by_contra h
  have := Finset.le_sup (f := Finsupp.degree) (MvPolynomial.mem_support_iff.mpr h)
  omega

/-- `a + N` is injective for a nonzero constant `a`. -/
theorem scalar_add_Nop_injective (β : Module.Dual ℂ V) (a : RatFun V) (ha : a ≠ 0)
    (q : MvPolynomial (Idx V) (Coef V)) (h : MvPolynomial.C (C (C a)) * q + Nop β q = 0) : q = 0 := by
  have key : ∀ D, LowDeg D q → q = 0 := by
    intro D
    induction D with
    | zero => exact lowDeg_zero
    | succ D ih =>
      intro hD
      apply ih
      intro m hm
      have h0 := congrArg (fun p : MvPolynomial (Idx V) (Coef V) => p.coeff m) h
      have h1 : (MvPolynomial.C (C (C a)) * q).coeff m + (Nop β q).coeff m = 0 := h0
      rw [lowDeg_Nop β hD m hm, add_zero, MvPolynomial.coeff_C_mul] at h1
      rcases mul_eq_zero.mp (h1.trans rfl : C (C a) * q.coeff m = 0) with h2 | h2
      · exact absurd (by simpa using h2) ha
      · exact h2
  obtain ⟨D, hD⟩ := exists_lowDeg q
  exact key D hD

theorem al_injective (q : MvPolynomial (Idx V) (Coef V)) (h : al q = 0) : q = 0 := by
  have key : ∀ D, ∀ q : MvPolynomial (Idx V) (Coef V), LowDeg D q → al q = 0 → q = 0 := by
    intro D
    induction D with
    | zero => exact fun q h _ => lowDeg_zero h
    | succ D ih =>
      intro q hD h
      have h1 : ∀ i, Nop (bas i) q = 0 := by
        intro i
        apply ih _ (lowDeg_Nop _ hD)
        have h2 := al_mul_fn (bas i) q
        have h3 : al (MvPolynomial.C (C (C (lin (bas i)))) * q) = coef _ * al q :=
          gam_C_mul _ _ _ _ _
        rw [map_add, h3, h, zero_mul, mul_zero, zero_add] at h2
        exact h2.symm
      have h2 : q = MvPolynomial.C (q.coeff 0) := by
        refine MvPolynomial.ext _ _ fun m => ?_
        by_cases hm : m = 0
        · subst hm; rw [MvPolynomial.coeff_zero_C]
        · rw [MvPolynomial.coeff_C_of_ne_zero hm]
          obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
            by_contra hcon
            push Not at hcon
            exact hm (Finsupp.ext hcon)
          have h3 := coeff_Nop (bas i) q (m - Finsupp.single i 1)
          rw [h1 i, Finset.sum_eq_single i] at h3
          · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)),
              par_lin] at h3
            have h4 := h3.symm.trans (rfl : _ = (0 : Coef V))
            rcases mul_eq_zero.mp h4 with h5 | h5
            · simp at h5
            · rcases mul_eq_zero.mp h5 with h6 | h6
              · exact h6
              · exfalso
                have : (((m - Finsupp.single i 1 : Idx V →₀ ℕ) i + 1 : ℕ) : Coef V) = 0 := by
                  push_cast; exact h6
                exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp this)
          · intro j _ hj
            rw [par_lin]
            simp [Finsupp.single_eq_of_ne hj]
          · simp
      rw [h2] at h
      have h5 : coef (q.coeff 0) = 0 := (gam_C _ _ _ _).symm.trans h
      rw [h2, coef_injective (h5.trans (map_zero coef).symm), map_zero]
  obtain ⟨D, hD⟩ := exists_lowDeg q
  exact key D q hD h

theorem dualAct_injective (w w' : V ≃ₗ[ℂ] V) (h : ∀ β, dualAct w β = dualAct w' β) : w = w' := by
  rw [← inv_inj]
  ext x
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro β
  have := DFunLike.congr_fun (h β) x
  simp only [dualAct, LinearMap.dualMap_apply, LinearEquiv.coe_coe] at this
  rw [map_sub, this, sub_self]

theorem free (W : Subgroup (V ≃ₗ[ℂ] V)) (T : Finset W) :
    ∀ q : W → MvPolynomial (Idx V) (Coef V), ∑ w ∈ T, al (q w) * gr (w : V ≃ₗ[ℂ] V) = 0 →
      ∀ w ∈ T, q w = 0 := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  intro q hq w1 hw1
  by_cases hT : ∃ w0 ∈ T, w0 ≠ w1
  · obtain ⟨w0, hw0, hne⟩ := hT
    obtain ⟨β, hβ⟩ : ∃ β, dualAct (w1 : V ≃ₗ[ℂ] V) β ≠ dualAct (w0 : V ≃ₗ[ℂ] V) β := by
      by_contra hcon
      push Not at hcon
      exact hne (Subtype.ext (dualAct_injective _ _ hcon)).symm
    let lam : W → Module.Dual ℂ V := fun w => dualAct (w : V ≃ₗ[ℂ] V) β
    let M : W → MvPolynomial (Idx V) (Coef V) → MvPolynomial (Idx V) (Coef V) := fun w p =>
      MvPolynomial.C (C (C (lin (lam w) - lin (lam w0)))) * p + Nop (lam w) p
    have step : ∀ q : W → MvPolynomial (Idx V) (Coef V),
        ∑ w ∈ T, al (q w) * gr (w : V ≃ₗ[ℂ] V) = 0 →
        ∑ w ∈ T, al (M w (q w)) * gr (w : V ≃ₗ[ℂ] V) = 0 := by
      intro q hq
      have e : ∀ w ∈ T, al (M w (q w)) * gr (w : V ≃ₗ[ℂ] V) =
          al (q w) * gr (w : V ≃ₗ[ℂ] V) * fn (lin β) -
            fn (lin (lam w0)) * (al (q w) * gr (w : V ≃ₗ[ℂ] V)) := by
        intro w _
        rw [mul_assoc, gr_fn, funAct_lin, ← mul_assoc, al_mul_fn, ← mul_assoc, ← sub_mul]
        congr 1
        have : fn (lin (lam w0)) * al (q w) =
            al (MvPolynomial.C (C (C (lin (lam w0)))) * q w) := by
          rw [← coef_CC]; exact (gam_C_mul _ _ _ _ _).symm
        rw [this, ← map_sub]
        refine congrArg al ?_
        simp only [M, map_sub, sub_mul]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq,
        zero_mul, mul_zero, sub_zero]
    have iter : ∀ n, ∑ w ∈ T, al ((M w)^[n] (q w)) * gr (w : V ≃ₗ[ℂ] V) = 0 := by
      intro n
      induction n with
      | zero => simpa using hq
      | succ n ihn =>
        have := step _ ihn
        simpa only [Function.iterate_succ_apply'] using this
    obtain ⟨D, hD⟩ := exists_lowDeg (q w0)
    have hz : (M w0)^[D] (q w0) = 0 := by
      have : ∀ n ≤ D, LowDeg (D - n) ((M w0)^[n] (q w0)) := by
        intro n
        induction n with
        | zero => intro _; simpa using hD
        | succ n ihn =>
          intro hn
          rw [Function.iterate_succ_apply']
          have e : ∀ p, M w0 p = Nop (lam w0) p := fun p => by simp [M]
          rw [e]
          apply lowDeg_Nop
          have := ihn (by omega)
          rwa [show D - n = D - (n + 1) + 1 by omega] at this
      have := this D le_rfl
      rw [Nat.sub_self] at this
      exact lowDeg_zero this
    have h1 : (M w1)^[D] (q w1) = 0 := by
      apply ih (T.erase w0) (Finset.erase_ssubset hw0) (fun w => (M w)^[D] (q w)) _ w1
        (Finset.mem_erase.mpr ⟨hne.symm, hw1⟩)
      have := iter D
      rw [← Finset.add_sum_erase _ _ hw0, hz, map_zero, zero_mul, zero_add] at this
      exact this
    have ha : lin (lam w1) - lin (lam w0) ≠ (0 : RatFun V) := by
      rw [sub_ne_zero]
      exact fun h => hβ (lin_injective h)
    have : ∀ n, (M w1)^[n] (q w1) = 0 → q w1 = 0 := by
      intro n
      induction n with
      | zero => exact id
      | succ n ihn =>
        intro h
        rw [Function.iterate_succ_apply'] at h
        exact ihn (scalar_add_Nop_injective _ _ ha _ h)
    exact this D h1
  · push Not at hT
    have : T = {w1} := by
      ext w; constructor
      · intro h; simpa using hT w h
      · intro h; rw [Finset.mem_singleton.mp h]; exact hw1
    rw [this, Finset.sum_singleton] at hq
    apply al_injective
    have h2 := congrArg (fun z => z * gr ((w1 : V ≃ₗ[ℂ] V)⁻¹)) hq
    simp only [mul_assoc, ← gr_mul, mul_inv_cancel, gr_one, mul_one, zero_mul] at h2
    exact h2

end Free

/-! ### The standard module and injectivity of `ρ` -/

section Std

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

theorem dualAct_mul (w w' : V ≃ₗ[ℂ] V) (β : Module.Dual ℂ V) :
    dualAct (w * w') β = dualAct w (dualAct w' β) := rfl

theorem dualAct_inv_cancel (w : V ≃ₗ[ℂ] V) (β : Module.Dual ℂ V) :
    dualAct w⁻¹ (dualAct w β) = β := by
  rw [← dualAct_mul, inv_mul_cancel]; rfl

/-- `α_{w s w⁻¹}` is proportional to `w α_s`. -/
theorem alpha_conj (hα : HypA W α) (w s : W) (hs : s ∈ refl W) :
    ∃ d : ℂ, d ≠ 0 ∧ α (w * s * w⁻¹) = d • dualAct (w : V ≃ₗ[ℂ] V) (α s) := by
  have hs' := refl_conj W (w := w) hs
  obtain ⟨n1, a, ha, h1⟩ := form_of W α hα s hs
  obtain ⟨n2, b, hb, h2⟩ := form_of W α hα _ hs'
  have key : ∀ x, α (w * s * w⁻¹) x • b =
      dualAct (w : V ≃ₗ[ℂ] V) (α s) x • (w : V ≃ₗ[ℂ] V) a := by
    intro x
    have h3 := h2 x
    have h4 : ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V) x = x +
        dualAct (w : V ≃ₗ[ℂ] V) (α s) x • (w : V ≃ₗ[ℂ] V) a := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, LinearEquiv.mul_apply, h1, map_add, map_smul]
      congr 1
      rw [← LinearEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [h4] at h3
    exact (add_left_cancel h3).symm
  have hwa : (w : V ≃ₗ[ℂ] V) a ≠ 0 := fun h => ha ((LinearEquiv.map_eq_zero_iff _).mp h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp hcon)
  have e : α (w * s * w⁻¹) = (φ ((w : V ≃ₗ[ℂ] V) a) / φ b) • dualAct (w : V ≃ₗ[ℂ] V) (α s) := by
    ext x
    have := congrArg φ (key x)
    simp only [map_smul, smul_eq_mul] at this
    simp only [LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  refine ⟨_, ?_, e⟩
  intro h
  rw [h, zero_smul] at e
  exact n2 e

theorem dlogCoeff_conj (hα : HypA W α) (w s : W) (hs : s ∈ refl W) (v : VF V) :
    dlogCoeff W α (conj (w : V ≃ₗ[ℂ] V) v) (w * s * w⁻¹) =
      funAct (w : V ≃ₗ[ℂ] V) (dlogCoeff W α v s) := by
  obtain ⟨d, hd, e⟩ := alpha_conj W α hα w s hs
  unfold dlogCoeff
  have hdet : LinearMap.det ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V).toLinearMap =
      LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap := by
    have : ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V).toLinearMap = (w : V ≃ₗ[ℂ] V).toLinearMap ∘ₗ
        (s : V ≃ₗ[ℂ] V).toLinearMap ∘ₗ (w : V ≃ₗ[ℂ] V).symm.toLinearMap := rfl
    rw [this, LinearMap.det_conj]
  have hd' : algebraMap ℂ (RatFun V) d ≠ 0 := by simpa using hd
  rw [hdet, e, map_smul, conj_apply, funAct_smul, funAct_lin, dualAct_inv_cancel,
    Derivation.map_smul, funAct_smul, funAct_smul, map_div₀, funAct_lin,
    Algebra.smul_def d (lin _), Algebra.smul_def d (funAct _ _), mul_div_mul_left _ _ hd']

/-- `M = ℂ(V)[c] W`, the module `D^0 ⋊ W / (Dunkl operators)`. -/
abbrev Mod : Type := MonoidAlgebra (RatFun V)[X] W

/-- Left multiplication. -/
def Lm : Mod W →+* AddMonoid.End (Mod W) := Module.toAddMonoidEnd (Mod W) (Mod W)

theorem Lm_apply (a x : Mod W) : Lm W a x = a * x := rfl

/-- The coefficientwise action of `w` on `M`. -/
def coefAct (w : V ≃ₗ[ℂ] V) : Mod W →+* Mod W :=
  MonoidAlgebra.mapRingHom W (mapRingHom (funAct w : RatFun V →+* RatFun V))

theorem coefAct_single (w : V ≃ₗ[ℂ] V) (u : W) (r : (RatFun V)[X]) :
    coefAct W w (MonoidAlgebra.single u r) =
      MonoidAlgebra.single u (r.map (funAct w : RatFun V →+* RatFun V)) := by
  unfold coefAct
  simp

theorem mod_ind {P : Mod W → Prop} (h1 : ∀ u r, P (MonoidAlgebra.single u r))
    (h2 : ∀ a b, P a → P b → P (a + b)) (x : Mod W) : P x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simpa using h1 1 0
  | add a b ha hb => exact h2 a b ha hb
  | single u r => exact h1 u r

theorem coefAct_mul (w w' : V ≃ₗ[ℂ] V) (x : Mod W) :
    coefAct W (w * w') x = coefAct W w (coefAct W w' x) := by
  induction x using mod_ind with
  | h1 u r =>
    rw [coefAct_single, coefAct_single, coefAct_single, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun f => funAct_mul w w' f
  | h2 a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem coefAct_one (x : Mod W) : coefAct W (1 : V ≃ₗ[ℂ] V) x = x := by
  induction x using mod_ind with
  | h1 u r =>
    rw [coefAct_single]
    congr 1
    have : (funAct (1 : V ≃ₗ[ℂ] V) : RatFun V →+* RatFun V) = RingHom.id _ :=
      RingHom.ext fun f => funAct_one f
    rw [this, Polynomial.map_id]
  | h2 a b ha hb => rw [map_add, ha, hb]

/-- The action of `w` on `M`. -/
def sig (w : W) : AddMonoid.End (Mod W) :=
  (AddMonoidHom.mulLeft (MonoidAlgebra.single w 1 : Mod W)).comp
    (coefAct W (w : V ≃ₗ[ℂ] V)).toAddMonoidHom

theorem sig_apply (w : W) (x : Mod W) :
    sig W w x = MonoidAlgebra.single w 1 * coefAct W (w : V ≃ₗ[ℂ] V) x := rfl

theorem sig_mul (w w' : W) : sig W (w * w') = sig W w * sig W w' := by
  refine AddMonoidHom.ext fun x => ?_
  change sig W (w * w') x = sig W w (sig W w' x)
  rw [sig_apply, sig_apply, sig_apply, map_mul, coefAct_single, ← mul_assoc,
    MonoidAlgebra.single_mul_single, Subgroup.coe_mul, coefAct_mul]
  simp

theorem sig_one : sig W 1 = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  change sig W 1 x = x
  rw [sig_apply, Subgroup.coe_one, coefAct_one, ← MonoidAlgebra.one_def, one_mul]

theorem sig_Lm (w : W) (a : Mod W) : sig W w * Lm W a =
    Lm W (MonoidAlgebra.single w 1 * coefAct W (w : V ≃ₗ[ℂ] V) a * MonoidAlgebra.single w⁻¹ 1) *
      sig W w := by
  refine AddMonoidHom.ext fun x => ?_
  change sig W w (a * x) = _ * sig W w x
  rw [sig_apply, sig_apply, map_mul, mul_assoc, mul_assoc, ← mul_assoc (MonoidAlgebra.single w⁻¹ 1),
    MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def, one_mul]

/-- Multiplication by scalars. -/
def Sc : (RatFun V)[X] →+* AddMonoid.End (Mod W) := (Lm W).comp MonoidAlgebra.singleOneRingHom

theorem Sc_eq (r : (RatFun V)[X]) : Sc W r = Lm W (MonoidAlgebra.single 1 r) := rfl

theorem Sc_comm (r : (RatFun V)[X]) (a : Mod W) : Lm W a * Sc W r = Sc W r * Lm W a := by
  rw [Sc_eq, ← map_mul, ← map_mul]
  congr 1
  induction a using mod_ind with
  | h1 u s =>
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_comm]
  | h2 a b ha hb => rw [add_mul, mul_add, ha, hb]

theorem sig_Sc (w : W) (r : (RatFun V)[X]) : sig W w * Sc W r =
    Sc W (r.map (funAct (w : V ≃ₗ[ℂ] V) : RatFun V →+* RatFun V)) * sig W w := by
  rw [Sc_eq, sig_Lm, Sc_eq, coefAct_single]
  congr 2
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp

/-- The Gaudin Hamiltonian `c ∑_s ε(s) (v(α_s)/α_s) s`. -/
def Ham (v : VF V) : Mod W :=
  ∑ s ∈ refl W, MonoidAlgebra.single s (X * C (dlogCoeff W α v s))

theorem dlogCoeff_add (u v : VF V) (s : W) :
    dlogCoeff W α (u + v) s = dlogCoeff W α u s + dlogCoeff W α v s := by
  unfold dlogCoeff
  rw [Derivation.add_apply, add_div, smul_add]

theorem dlogCoeff_smul (f : RatFun V) (v : VF V) (s : W) :
    dlogCoeff W α (f • v) s = f * dlogCoeff W α v s := by
  unfold dlogCoeff
  rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul_comm]

theorem Ham_add (u v : VF V) : Ham W α (u + v) = Ham W α u + Ham W α v := by
  unfold Ham
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dlogCoeff_add, map_add, mul_add, MonoidAlgebra.single_add]

theorem Ham_smul (f : RatFun V) (v : VF V) :
    Ham W α (f • v) = MonoidAlgebra.single 1 (C f) * Ham W α v := by
  unfold Ham
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dlogCoeff_smul, MonoidAlgebra.single_mul_single, one_mul, map_mul]
  congr 1
  ring

theorem Ham_conj (hα : HypA W α) (w : W) (v : VF V) :
    MonoidAlgebra.single w 1 * coefAct W (w : V ≃ₗ[ℂ] V) (Ham W α v) * MonoidAlgebra.single w⁻¹ 1 =
      Ham W α (conj (w : V ≃ₗ[ℂ] V) v) := by
  unfold Ham
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_nbij' (fun s => w * s * w⁻¹) (fun s => w⁻¹ * s * w)
  · intro s hs; exact refl_conj W hs
  · intro s hs; simpa using refl_conj W (w := w⁻¹) hs
  · intro s _; group
  · intro s _; group
  · intro s hs
    rw [coefAct_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      dlogCoeff_conj W α hα w s hs]
    simp

theorem exists_dir (i : Idx V) : ∃ ξ : V, ∀ β : Module.Dual ℂ V, β ξ = bas.repr β i := by
  obtain ⟨ξ, hξ⟩ := (Module.evalEquiv ℂ V).surjective ((bas (V := V)).coord i)
  refine ⟨ξ, fun β => ?_⟩
  have := DFunLike.congr_fun hξ β
  simpa using this

open Classical in
theorem Ham_comm (hα : HypA W α) (i j : Idx V) :
    Ham W α (par i) * Ham W α (par j) = Ham W α (par j) * Ham W α (par i) := by
  obtain ⟨ξ, hξ⟩ := exists_dir i
  obtain ⟨η, hη⟩ := exists_dir j
  have di : ∀ s, dlogCoeff W α (par i) s =
      LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap • om ξ (α s) := fun s => by
    unfold dlogCoeff om; rw [par_lin, hξ]
  have dj : ∀ s, dlogCoeff W α (par j) s =
      LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap • om η (α s) := fun s => by
    unfold dlogCoeff om; rw [par_lin, hη]
  rw [← sub_eq_zero]
  unfold Ham
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
    ← Finset.sum_sub_distrib]
  have e : ∀ p ∈ refl W ×ˢ refl W,
      MonoidAlgebra.single p.1 (X * C (dlogCoeff W α (par i) p.1)) *
          MonoidAlgebra.single p.2 (X * C (dlogCoeff W α (par j) p.2)) -
        MonoidAlgebra.single p.1 (X * C (dlogCoeff W α (par j) p.1)) *
          MonoidAlgebra.single p.2 (X * C (dlogCoeff W α (par i) p.2)) =
      MonoidAlgebra.single (p.1 * p.2) (X * X *
        C (LinearMap.det ((p.1 * p.2 : W) : V ≃ₗ[ℂ] V).toLinearMap •
          wedge ξ η (α p.1) (α p.2))) := by
    intro p _
    have hdet : LinearMap.det ((p.1 * p.2 : W) : V ≃ₗ[ℂ] V).toLinearMap =
        LinearMap.det (p.1 : V ≃ₗ[ℂ] V).toLinearMap * LinearMap.det (p.2 : V ≃ₗ[ℂ] V).toLinearMap :=
      LinearMap.det_comp _ _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      ← MonoidAlgebra.single_sub, di, dj, di, dj, hdet]
    congr 1
    unfold wedge
    simp only [Algebra.smul_def, map_mul, map_sub]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun p : W × W => p.1 * p.2) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun w _ => ?_
  have e2 : ∀ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
      MonoidAlgebra.single (p.1 * p.2) (X * X *
        C (LinearMap.det ((p.1 * p.2 : W) : V ≃ₗ[ℂ] V).toLinearMap •
          wedge ξ η (α p.1) (α p.2))) =
      MonoidAlgebra.single w (X * X * C (LinearMap.det (w : V ≃ₗ[ℂ] V).toLinearMap • (1 : RatFun V))) *
        MonoidAlgebra.single 1 (C (wedge ξ η (α p.1) (α p.2))) := by
    intro p hp
    rw [(Finset.mem_filter.mp hp).2, MonoidAlgebra.single_mul_single, mul_one, mul_assoc (X * X),
      ← map_mul, smul_mul_assoc, one_mul]
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
  have e3 : ∑ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
      (MonoidAlgebra.single (1 : W) (C (wedge ξ η (α p.1) (α p.2))) : Mod W) =
      MonoidAlgebra.singleOneRingHom (C (∑ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
        wedge ξ η (α p.1) (α p.2))) := by
    rw [map_sum, map_sum]; rfl
  rw [e3, wedge_sum W α ξ η hα w, map_zero, map_zero, mul_zero]

/-- The algebra in which operators and their action on `M` (at `ℏ = 0`) are recorded together. -/
def Big : Type := Amb V × AddMonoid.End (Mod W)

instance : Ring (Big W) := inferInstanceAs (Ring (Amb V × AddMonoid.End (Mod W)))

/-- First component. -/
def pr1 : Big W →+* Amb V := RingHom.fst (Amb V) (AddMonoid.End (Mod W))

/-- Second component. -/
def pr2 : Big W →+* AddMonoid.End (Mod W) := RingHom.snd (Amb V) (AddMonoid.End (Mod W))

theorem big_ext {x y : Big W} (h1 : pr1 W x = pr1 W y) (h2 : pr2 W x = pr2 W y) : x = y :=
  Prod.ext h1 h2

/-- Coefficients. -/
def kap : Coef V →+* Big W :=
  (coef.prod ((Sc W).comp (Polynomial.constantCoeff)) : Coef V →+* Amb V × AddMonoid.End (Mod W))

/-- `ℏ v`. -/
def yy (v : VF V) : Big W := (hv v, Lm W (Ham W α v))

/-- Group elements. -/
def gg (w : W) : Big W := (gr (w : V ≃ₗ[ℂ] V), sig W w)

theorem gg_mul (w w' : W) : gg W (w * w') = gg W w * gg W w' :=
  big_ext W (gr_mul _ _) (sig_mul W w w')

theorem gg_one : gg W 1 = 1 := big_ext W gr_one (sig_one W)

theorem coef_ind {P : Coef V → Prop} (h0 : ∀ f, P (C (C f))) (h1 : P (C X)) (h2 : P X)
    (ha : ∀ r s, P r → P s → P (r + s)) (hm : ∀ r s, P r → P s → P (r * s)) (r : Coef V) : P r := by
  induction r using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C f => exact h0 f
    | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
    | monomial n f h =>
      rw [pow_succ, ← mul_assoc, map_mul]; exact hm _ _ h h1
  | add p q hp hq => exact ha _ _ hp hq
  | monomial n f h => rw [pow_succ, ← mul_assoc]; exact hm _ _ h h2

theorem yy_kap (v : VF V) (r : Coef V) :
    ∃ r', yy W α v * kap W r = kap W r * yy W α v + kap W r' := by
  have key : ∃ r', hv v * coef r = coef r * hv v + coef (X * r') := by
    induction r using coef_ind with
    | h0 f => exact ⟨C (C (v f)), by rw [map_mul, coef_CC, coef_CC, coef_X, hv_fn]⟩
    | h1 => exact ⟨0, by rw [mul_zero, map_zero, add_zero, coef_CX, cc_comm]⟩
    | h2 => exact ⟨0, by rw [mul_zero, map_zero, add_zero, coef_X, hbar_comm]⟩
    | ha r s hr hs =>
      obtain ⟨r', hr⟩ := hr
      obtain ⟨s', hs⟩ := hs
      exact ⟨r' + s', by rw [map_add, mul_add, hr, hs, mul_add, map_add]; noncomm_ring⟩
    | hm r s hr hs =>
      obtain ⟨r', hr⟩ := hr
      obtain ⟨s', hs⟩ := hs
      refine ⟨r' * s + r * s', ?_⟩
      have e : coef (X * (r' * s + r * s')) = coef (X * r') * coef s + coef r * coef (X * s') := by
        rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
      rw [e, map_mul, ← mul_assoc, hr, add_mul, mul_assoc, hs, mul_add]
      noncomm_ring
  obtain ⟨r', h⟩ := key
  refine ⟨X * r', big_ext W h ?_⟩
  change Lm W (Ham W α v) * Sc W (constantCoeff r) =
    Sc W (constantCoeff r) * Lm W (Ham W α v) + Sc W (constantCoeff (X * r'))
  rw [map_mul, constantCoeff_apply X, coeff_X_zero, zero_mul, map_zero, add_zero, Sc_comm]

theorem gg_kap (w : W) (r : Coef V) : ∃ r', gg W w * kap W r = kap W r' * gg W w := by
  induction r using coef_ind with
  | h0 f =>
    refine ⟨C (C (funAct (w : V ≃ₗ[ℂ] V) f)), big_ext W ?_ ?_⟩
    · change gr _ * coef (C (C f)) = coef (C (C _)) * gr _
      rw [coef_CC, coef_CC, gr_fn]
    · change sig W w * Sc W (constantCoeff (C (C f))) = Sc W (constantCoeff (C (C _))) * sig W w
      rw [constantCoeff_apply, constantCoeff_apply, coeff_C_zero, coeff_C_zero, sig_Sc,
        Polynomial.map_C]
      rfl
  | h1 =>
    refine ⟨C X, big_ext W ?_ ?_⟩
    · change gr _ * coef (C X) = coef (C X) * gr _
      rw [coef_CX, cc_comm]
    · change sig W w * Sc W (constantCoeff (C X)) = Sc W (constantCoeff (C X)) * sig W w
      rw [constantCoeff_apply, coeff_C_zero, sig_Sc, Polynomial.map_X]
  | h2 =>
    refine ⟨X, big_ext W ?_ ?_⟩
    · change gr _ * coef X = coef X * gr _
      rw [coef_X, hbar_comm]
    · change sig W w * Sc W (constantCoeff X) = Sc W (constantCoeff X) * sig W w
      rw [constantCoeff_apply, coeff_X_zero, map_zero, mul_zero, zero_mul]
  | ha r s hr hs =>
    obtain ⟨r', hr⟩ := hr
    obtain ⟨s', hs⟩ := hs
    exact ⟨r' + s', by rw [map_add, mul_add, hr, hs, map_add, add_mul]⟩
  | hm r s hr hs =>
    obtain ⟨r', hr⟩ := hr
    obtain ⟨s', hs⟩ := hs
    exact ⟨r' * s', by rw [map_mul, ← mul_assoc, hr, mul_assoc, hs, map_mul, mul_assoc]⟩

theorem gg_yy (hα : HypA W α) (w : W) (v : VF V) :
    gg W w * yy W α v = yy W α (conj (w : V ≃ₗ[ℂ] V) v) * gg W w := by
  refine big_ext W (gr_hv _ _) ?_
  change sig W w * Lm W (Ham W α v) = Lm W (Ham W α (conj _ v)) * sig W w
  rw [sig_Lm, Ham_conj W α hα]

theorem yy_add (u v : VF V) : yy W α (u + v) = yy W α u + yy W α v := by
  refine big_ext W (hv_add _ _) ?_
  change Lm W _ = Lm W _ + Lm W _
  rw [Ham_add, map_add]

theorem yy_smul (f : RatFun V) (v : VF V) : yy W α (f • v) = kap W (C (C f)) * yy W α v := by
  refine big_ext W ?_ ?_
  · change hv _ = coef _ * hv _
    rw [coef_CC, hv_smul]
  · change Lm W _ = Sc W (constantCoeff (C (C f))) * Lm W _
    rw [Ham_smul, map_mul, constantCoeff_apply, coeff_C_zero]; rfl

theorem yy_comm (hα : HypA W α) (i j : Idx V) :
    yy W α (par i) * yy W α (par j) = yy W α (par j) * yy W α (par i) := by
  refine big_ext W (hv_par_comm i j) ?_
  change Lm W _ * Lm W _ = Lm W _ * Lm W _
  rw [← map_mul, ← map_mul, Ham_comm W α hα]

variable (hα : HypA W α)

/-- Normal forms. -/
def nf : MvPolynomial (Idx V) (Coef V) →+ Big W :=
  gam (kap W) (fun i => yy W α (par i)) (yy_comm W α hα)

theorem nf_C_mul (r : Coef V) (q : MvPolynomial (Idx V) (Coef V)) :
    nf W α hα (MvPolynomial.C r * q) = kap W r * nf W α hα q :=
  gam_C_mul (kap W) (fun i => yy W α (par i)) (yy_comm W α hα) r q

/-- All sums `∑_w (∑_m r_m y^m) w`. -/
def NF : AddSubgroup (Big W) where
  carrier := {x | ∃ q : W → MvPolynomial (Idx V) (Coef V), x = ∑ w, nf W α hα (q w) * gg W w}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨-p, by simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]⟩

theorem mem_NF (x : Big W) : x ∈ NF W α hα ↔
    ∃ q : W → MvPolynomial (Idx V) (Coef V), x = ∑ w, nf W α hα (q w) * gg W w := Iff.rfl

theorem NF_single (q : MvPolynomial (Idx V) (Coef V)) (w : W) :
    nf W α hα q * gg W w ∈ NF W α hα := by
  classical
  refine ⟨Pi.single w q, ?_⟩
  rw [Finset.sum_eq_single w]
  · rw [Pi.single_eq_same]
  · intro u _ hu
    rw [Pi.single_eq_of_ne hu, map_zero, zero_mul]
  · simp

/-- If a relation holds in the ambient algebra, it holds on `M`. -/
theorem NF_eq_zero (x : Big W) (hx : x ∈ NF W α hα) (h : pr1 W x = 0) : x = 0 := by
  obtain ⟨q, rfl⟩ := hx
  have h1 : ∀ p, pr1 W (nf W α hα p) = al p := fun p =>
    gam_map (kap W) (fun i => yy W α (par i)) (yy_comm W α hα) (pr1 W) hv_par_comm p
  have h2 : ∑ w ∈ (Finset.univ : Finset W), al (q w) * gr (w : V ≃ₗ[ℂ] V) = 0 := by
    rw [← h, map_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [map_mul, h1]; rfl
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [free W Finset.univ q h2 w (Finset.mem_univ _), map_zero, zero_mul]

theorem NF_kap (r : Coef V) (x : Big W) (hx : x ∈ NF W α hα) : kap W r * x ∈ NF W α hα := by
  obtain ⟨q, rfl⟩ := hx
  refine ⟨fun w => MvPolynomial.C r * q w, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_assoc]
  congr 1
  exact (gam_C_mul _ _ _ _ _).symm

theorem nf_par (i : Idx V) (q : MvPolynomial (Idx V) (Coef V)) :
    ∃ q', yy W α (par i) * nf W α hα q = nf W α hα q' :=
  y_mul_gam (kap W) (fun i => yy W α (par i)) (yy_comm W α hα) (fun i r => yy_kap W α (par i) r) i q

theorem nf_yy (v : VF V) (q : MvPolynomial (Idx V) (Coef V)) :
    ∃ q', yy W α v * nf W α hα q = nf W α hα q' := by
  have hs : ∀ s : Finset (Idx V), ∃ q',
      yy W α (∑ i ∈ s, v (lin (bas i)) • par i) * nf W α hα q = nf W α hα q' := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      have h0 : yy W α (0 : VF V) = 0 := by
        have := yy_add W α (0 : VF V) 0
        rw [add_zero] at this
        exact left_eq_add.mp this
      rw [Finset.sum_empty, h0, zero_mul, map_zero]
    | insert a s ha ih =>
      obtain ⟨q1, h1⟩ := ih
      obtain ⟨q2, h2⟩ := nf_par W α hα a q
      refine ⟨MvPolynomial.C (C (C (v (lin (bas a))))) * q2 + q1, ?_⟩
      rw [Finset.sum_insert ha, yy_add, add_mul, h1, yy_smul, mul_assoc, h2, map_add,
        nf_C_mul]
  obtain ⟨q', h⟩ := hs Finset.univ
  rw [← vf_eq_sum v] at h
  exact ⟨q', h⟩

theorem NF_yy (v : VF V) (x : Big W) (hx : x ∈ NF W α hα) : yy W α v * x ∈ NF W α hα := by
  obtain ⟨q, rfl⟩ := hx
  choose q' h using fun w => nf_yy W α hα v (q w)
  refine ⟨q', ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [← mul_assoc, h]

theorem gg_nf (w : W) (q : MvPolynomial (Idx V) (Coef V)) :
    ∃ q', gg W w * nf W α hα q = nf W α hα q' * gg W w := by
  have hC : ∀ r, nf W α hα (MvPolynomial.C r) = kap W r := fun r => gam_C _ _ _ _
  have hX : ∀ p i, nf W α hα (p * MvPolynomial.X i) = nf W α hα p * yy W α (par i) :=
    fun p i => gam_mul_X _ _ _ _ _
  -- products of normal forms without group elements
  have hmul : ∀ p v, ∃ p', nf W α hα p * yy W α v = nf W α hα p' := by
    intro p v
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨q', h⟩ := nf_yy W α hα v (MvPolynomial.C 1)
      rw [hC, map_one, mul_one] at h
      refine ⟨MvPolynomial.C a * q', ?_⟩
      rw [hC, h]
      exact (gam_C_mul _ _ _ _ _).symm
    | add p q hp hq =>
      obtain ⟨p', hp⟩ := hp
      obtain ⟨q', hq⟩ := hq
      exact ⟨p' + q', by rw [map_add, add_mul, hp, hq, map_add]⟩
    | mul_X p i _ =>
      have gen : ∀ a b, ∃ d, nf W α hα a * nf W α hα b = nf W α hα d := by
        intro a b
        induction a using MvPolynomial.induction_on generalizing b with
        | C a => exact ⟨MvPolynomial.C a * b, by rw [hC]; exact (gam_C_mul (kap W) _ _ a b).symm⟩
        | add p q hp hq =>
          obtain ⟨p', hp⟩ := hp b
          obtain ⟨q', hq⟩ := hq b
          exact ⟨p' + q', by rw [map_add, add_mul, hp, hq, map_add]⟩
        | mul_X p i hp =>
          obtain ⟨b', hb⟩ := nf_par W α hα i b
          obtain ⟨d, hd⟩ := hp b'
          exact ⟨d, by rw [hX, mul_assoc, hb, hd]⟩
      obtain ⟨q', h⟩ := nf_yy W α hα v (MvPolynomial.C 1)
      rw [hC, map_one, mul_one] at h
      rw [h]
      exact gen _ _
  induction q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨r', h⟩ := gg_kap W w a
    exact ⟨MvPolynomial.C r', by rw [hC, hC, h]⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by rw [map_add, mul_add, hp, hq, map_add, add_mul]⟩
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨d, hd⟩ := hmul p' (conj (w : V ≃ₗ[ℂ] V) (par i))
    exact ⟨d, by rw [hX, ← mul_assoc, hp, mul_assoc, gg_yy W α hα, ← mul_assoc, hd]⟩

theorem NF_gg (w : W) (x : Big W) (hx : x ∈ NF W α hα) : gg W w * x ∈ NF W α hα := by
  obtain ⟨q, rfl⟩ := hx
  rw [Finset.mul_sum]
  refine AddSubgroup.sum_mem (NF W α hα) fun u _ => ?_
  obtain ⟨q', h⟩ := gg_nf W α hα w (q u)
  rw [← mul_assoc, h, mul_assoc, ← gg_mul]
  exact NF_single W α hα _ _

/-- The subring generated by functions, vector fields and group elements. -/
def GG : Subring (Big W) :=
  Subring.closure (Set.range (kap W) ∪ Set.range (yy W α) ∪ Set.range (gg W))

theorem GG_le_NF (x : Big W) (hx : x ∈ GG W α) : x ∈ NF W α hα := by
  have key : ∀ x ∈ GG W α, ∀ t ∈ NF W α hα, x * t ∈ NF W α hα := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with (⟨r, rfl⟩ | ⟨v, rfl⟩) | ⟨w, rfl⟩
      · exact NF_kap W α hα r
      · exact NF_yy W α hα v
      · exact NF_gg W α hα w
    | zero => intro t _; rw [zero_mul]; exact zero_mem _
    | one => intro t ht; rwa [one_mul]
    | add a b _ _ ha hb => intro t ht; rw [add_mul]; exact add_mem (ha t ht) (hb t ht)
    | neg a _ ha => 
      intro t ht
      rw [neg_mul]; exact neg_mem (ha t ht)
    | mul a b _ _ ha hb => intro t ht; rw [mul_assoc]; exact ha _ (hb t ht)
  have h1 : (1 : Big W) ∈ NF W α hα := by
    have := NF_single W α hα (MvPolynomial.C 1) 1
    rw [gg_one, mul_one] at this
    have h2 : nf W α hα (MvPolynomial.C 1) = 1 := (gam_C _ _ _ _).trans (map_one _)
    rwa [h2] at this
  simpa using key x hx 1 h1

/-- The subring of the ambient algebra generated by functions, vector fields, group elements. -/
def RR : Subring (Amb V) :=
  Subring.closure (Set.range coef ∪ Set.range hv ∪ Set.range fun w : W => gr (w : V ≃ₗ[ℂ] V))

theorem RR_lift (x : Amb V) (hx : x ∈ RR W) : ∃ y ∈ GG W α, pr1 W y = x := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (⟨r, rfl⟩ | ⟨v, rfl⟩) | ⟨w, rfl⟩
    · exact ⟨kap W r, Subring.subset_closure (Or.inl (Or.inl ⟨r, rfl⟩)), rfl⟩
    · exact ⟨yy W α v, Subring.subset_closure (Or.inl (Or.inr ⟨v, rfl⟩)), rfl⟩
    · exact ⟨gg W w, Subring.subset_closure (Or.inr ⟨w, rfl⟩), rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | one => exact ⟨1, one_mem _, rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', h1, rfl⟩ := ha
    obtain ⟨b', h2, rfl⟩ := hb
    exact ⟨a' + b', add_mem h1 h2, rfl⟩
  | neg a _ ha =>
    obtain ⟨a', h1, rfl⟩ := ha
    exact ⟨-a', neg_mem h1, rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', h1, rfl⟩ := ha
    obtain ⟨b', h2, rfl⟩ := hb
    exact ⟨a' * b', mul_mem h1 h2, rfl⟩

theorem kap_mem (r : Coef V) : kap W r ∈ GG W α := Subring.subset_closure (Or.inl (Or.inl ⟨r, rfl⟩))
theorem yy_mem (v : VF V) : yy W α v ∈ GG W α := Subring.subset_closure (Or.inl (Or.inr ⟨v, rfl⟩))
theorem gg_mem (w : W) : gg W w ∈ GG W α := Subring.subset_closure (Or.inr ⟨w, rfl⟩)

theorem gg_snd_one (w : W) : pr2 W (gg W w) 1 = MonoidAlgebra.single w 1 := by
  change sig W w 1 = _
  rw [sig_apply, map_one, mul_one]

theorem dunkl_lift (v : VF V) : ∃ y ∈ GG W α, pr1 W y = dunkl W α v ∧ pr2 W y 1 = 0 := by
  refine ⟨yy W α v - kap W (C X) * ∑ s ∈ refl W, kap W (C (C (dlogCoeff W α v s))) * gg W s,
    sub_mem (yy_mem W α v) (mul_mem (kap_mem W α _) (sum_mem fun s _ =>
      mul_mem (kap_mem W α _) (gg_mem W α s))), ?_, ?_⟩
  · unfold dunkl
    rw [map_sub, map_mul, map_sum]
    change hv v - coef (C X) * ∑ s ∈ refl W, coef (C (C _)) * gr (s : V ≃ₗ[ℂ] V) = _
    rw [coef_CX]
    simp only [coef_CC]
  · rw [Finset.mul_sum, map_sub, map_sum]
    change Ham W α v * 1 - (∑ s ∈ refl W, pr2 W (kap W (C X) * (kap W (C (C (dlogCoeff W α v s))) *
      gg W s)) : AddMonoid.End (Mod W)) 1 = 0
    rw [mul_one, sub_eq_zero]
    have : ∀ T : Finset W, (∑ s ∈ T, pr2 W (kap W (C X) * (kap W (C (C (dlogCoeff W α v s))) *
      gg W s)) : AddMonoid.End (Mod W)) 1 =
        ∑ s ∈ T, MonoidAlgebra.single s (X * C (dlogCoeff W α v s)) := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        change pr2 W (kap W (C X) * (kap W (C (C (dlogCoeff W α v a))) * gg W a)) 1 + _ = _
        congr 1
        change (MonoidAlgebra.single 1 (constantCoeff (C X)) : Mod W) *
          (MonoidAlgebra.single 1 (constantCoeff (C (C (dlogCoeff W α v a)))) * pr2 W (gg W a) 1) = _
        rw [gg_snd_one, constantCoeff_apply, constantCoeff_apply, coeff_C_zero, coeff_C_zero,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
        simp
    rw [this]; rfl

/-- **Injectivity of `ρ`**: a combination of group elements in the left ideal generated by the Dunkl
operators and `ℏ` vanishes. -/
theorem rho_inj (hα : HypA W α) (b : W → (RatFun V)[X])
    (h : ∑ w : W, scal (b w) * gr (w : V ≃ₗ[ℂ] V) ∈
      AddSubgroup.closure {x | ∃ r ∈ RR W, ∃ d, ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d}) :
    b = 0 := by
  have lift : ∀ x ∈ AddSubgroup.closure {x | ∃ r ∈ RR W, ∃ d,
      ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d}, ∃ y ∈ GG W α, pr1 W y = x ∧ pr2 W y 1 = 0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨r, hr, d, hd, rfl⟩ := hx
      obtain ⟨r', hr', rfl⟩ := RR_lift W α r hr
      obtain ⟨d', hd', rfl, h0⟩ : ∃ y ∈ GG W α, pr1 W y = d ∧ pr2 W y 1 = 0 := by
        rcases hd with ⟨v, rfl⟩ | rfl
        · exact dunkl_lift W α v
        · refine ⟨kap W X, kap_mem W α X, coef_X, ?_⟩
          change (MonoidAlgebra.single 1 (constantCoeff X) : Mod W) * 1 = 0
          rw [constantCoeff_apply, coeff_X_zero, MonoidAlgebra.single_zero, zero_mul]
      refine ⟨r' * d', mul_mem hr' hd', rfl, ?_⟩
      change pr2 W r' (pr2 W d' 1) = 0
      rw [h0, map_zero]
    | zero => exact ⟨0, zero_mem _, rfl, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', h1, rfl, h2⟩ := ha
      obtain ⟨b', h3, rfl, h4⟩ := hb
      refine ⟨a' + b', add_mem h1 h3, rfl, ?_⟩
      change pr2 W a' 1 + pr2 W b' 1 = 0
      rw [h2, h4, add_zero]
    | neg a _ ha =>
      obtain ⟨a', h1, rfl, h2⟩ := ha
      refine ⟨-a', neg_mem h1, rfl, ?_⟩
      change -(pr2 W a' 1) = 0
      rw [h2, neg_zero]
  obtain ⟨y, hy, hy1, hy2⟩ := lift _ h
  let z : Big W := ∑ w : W, kap W (C (b w)) * gg W w
  have hz : z ∈ GG W α := sum_mem fun w _ => mul_mem (kap_mem W α _) (gg_mem W α w)
  have hz1 : pr1 W z = ∑ w : W, scal (b w) * gr (w : V ≃ₗ[ℂ] V) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change coef (C (b w)) * _ = _
    rw [coef_C]; rfl
  have hz2 : pr2 W z 1 = ∑ w : W, MonoidAlgebra.single w (b w) := by
    have : ∀ T : Finset W, pr2 W (∑ w ∈ T, (kap W (C (b w)) * gg W w)) 1 =
        ∑ w ∈ T, MonoidAlgebra.single w (b w) := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, map_add]
        change (MonoidAlgebra.single 1 (constantCoeff (C (b a))) : Mod W) * pr2 W (gg W a) 1 + _ = _
        congr 1
        rw [gg_snd_one, constantCoeff_apply, coeff_C_zero, MonoidAlgebra.single_mul_single]
        simp
    exact this Finset.univ
  have h0 := NF_eq_zero W α hα (z - y) (GG_le_NF W α hα _ (sub_mem hz hy))
    (by rw [map_sub, hz1, hy1, sub_self])
  have h1 : pr2 W z 1 = 0 := by
    have : z.2 1 - pr2 W y 1 = 0 := congrArg (fun t : Big W => t.2 1) h0
    rwa [hy2, sub_zero] at this
  rw [hz2] at h1
  funext w
  have h2 := congrArg (fun x : Mod W => x.coeff w) h1
  classical
  simpa [MonoidAlgebra.coeff_sum, Finsupp.single_apply] using h2

end Std

/-! ### Conjecture 3.2, injectivity of `ρ`, in the terms of the statement -/

section RhoInj

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

theorem fn_mem_RR (f : RatFun V) : fn f ∈ RR W := by
  rw [← coef_CC]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))

theorem hv_mem_RR (v : VF V) : hv v ∈ RR W := Subring.subset_closure (Or.inl (Or.inr ⟨v, rfl⟩))

theorem gr_mem_RR (w : W) : gr (w : V ≃ₗ[ℂ] V) ∈ RR W := Subring.subset_closure (Or.inr ⟨w, rfl⟩)

theorem dunkl_mem_RR (v : VF V) : dunkl W α v ∈ RR W := by
  unfold dunkl
  refine sub_mem (hv_mem_RR W v) (mul_mem ?_ (sum_mem fun s _ => mul_mem (fn_mem_RR W _)
    (gr_mem_RR W s)))
  rw [← coef_CX]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))

theorem standardDunkl_le (A : Subalgebra ℂ (RatFun V)) (x : Amb V) (hx : x ∈ standardDunkl W α A) :
    ∀ r ∈ RR W, r * x ∈ AddSubgroup.closure
      {x | ∃ r ∈ RR W, ∃ d, ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d} := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, -, ξ, v, -, rfl⟩ := hx
    intro r hr
    exact AddSubgroup.subset_closure ⟨r * fn g, mul_mem hr (fn_mem_RR W g), _, Or.inl ⟨v, rfl⟩,
      (mul_assoc _ _ _).symm⟩
  | zero => intro r _; rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => intro r hr; rw [mul_add]; exact add_mem (ha r hr) (hb r hr)
  | neg a _ ha => intro r hr; rw [mul_neg]; exact neg_mem (ha r hr)

theorem smallCherednik_le (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (x : Amb V)
    (hx : x ∈ smallCherednik W α κ A) : x ∈ RR W := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((h | ⟨a, -, rfl⟩) | ⟨w, hw, rfl⟩) | h
    · rcases h with rfl | rfl
      · rw [← coef_CX]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
      · rw [← coef_X]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · exact fn_mem_RR W a
    · exact gr_mem_RR W ⟨w, hw⟩
    · have h2 := standardDunkl_le W α A x (AddSubgroup.mem_inf.mp h).2 1 (one_mem _)
      rw [one_mul] at h2
      refine AddSubgroup.closure_induction (p := fun x _ => x ∈ RR W) ?_ (zero_mem _)
        (fun a b _ _ ha hb => add_mem ha hb) (fun a _ ha => neg_mem ha) h2
      rintro _ ⟨r, hr, d, hd, rfl⟩
      refine mul_mem hr ?_
      rcases hd with ⟨v, rfl⟩ | rfl
      · exact dunkl_mem_RR W α v
      · rw [← coef_X]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
  | algebraMap r =>
    rw [← fn_algebraMap]; exact fn_mem_RR W _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

theorem leftIdeal_le (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (x : smallCherednik W α κ A)
    (hx : x ∈ leftIdeal W α κ A) : (x : Amb V) ∈ AddSubgroup.closure
      {x | ∃ r ∈ RR W, ∃ d, ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d} := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with h | h
    · have := standardDunkl_le W α A x (AddSubgroup.mem_inf.mp h).2 1 (one_mem _)
      rwa [one_mul] at this
    · exact AddSubgroup.subset_closure ⟨1, one_mem _, hbar, Or.inr rfl, by rw [h, one_mul]⟩
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r x _ hx =>
    change (r : Amb V) * x ∈ _
    have hr := smallCherednik_le W α κ A r r.2
    refine AddSubgroup.closure_induction (p := fun y _ => (r : Amb V) * y ∈ AddSubgroup.closure
      {x | ∃ r ∈ RR W, ∃ d, ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d}) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r', hr', d, hd, rfl⟩
      exact AddSubgroup.subset_closure ⟨r * r', mul_mem hr hr', d, hd, (mul_assoc _ _ _).symm⟩
    · rw [mul_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro a _ ha; rw [mul_neg]; exact neg_mem ha

theorem groupElt_sub (A : Subalgebra ℂ (RatFun V)) (b b' : W → A[X]) :
    groupElt W A b - groupElt W A b' = ∑ w : W, scal ((b w - b' w).map (algebraMap A (RatFun V))) *
      gr (w : V ≃ₗ[ℂ] V) := by
  unfold groupElt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Polynomial.map_sub, map_sub, sub_mul]

/-- Injectivity of `ρ` (half of Conjecture 3.2), for every `W`-stable subalgebra `A`. -/
theorem rho_injective (hα : HypA W α) (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))
    (hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A) :
    Function.Injective (rho W α κ A hi) := by
  intro b b' h
  have h1 : (⟨groupElt W A b, hi b⟩ : smallCherednik W α κ A) - ⟨groupElt W A b', hi b'⟩ ∈
      leftIdeal W α κ A := (Submodule.Quotient.eq _).mp h
  have h2 := leftIdeal_le W α κ A _ h1
  change groupElt W A b - groupElt W A b' ∈ _ at h2
  rw [groupElt_sub] at h2
  have h3 := rho_inj W α hα _ h2
  funext w
  have h4 := congrFun h3 w
  rw [Pi.zero_apply] at h4
  have h5 : (b w - b' w).map (algebraMap A (RatFun V)) = (0 : A[X]).map (algebraMap A (RatFun V)) := by
    rw [h4, Polynomial.map_zero]
  exact sub_eq_zero.mp (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A (RatFun V)) h5)

theorem refl_fix (hα : HypA W α) (x : V) (hx : ∀ s ∈ refl W, α s x = 0) (w : V ≃ₗ[ℂ] V)
    (hw : w ∈ W) (hr : IsReflection w) : w x = x := by
  have hs : (⟨w, hw⟩ : W) ∈ refl W := (mem_refl W _).mpr hr
  obtain ⟨-, a, -, h1⟩ := form_of W α hα ⟨w, hw⟩ hs
  have e := h1 x
  rw [hx _ hs, zero_smul, add_zero] at e
  exact e

theorem closure_fix (S : Set (V ≃ₗ[ℂ] V)) (x : V) (h : ∀ w ∈ S, w x = x) :
    ∀ w ∈ Subgroup.closure S, w x = x := by
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem w hw => exact h w hw
  | one => rfl
  | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, hb, ha]
  | inv a _ ha =>
    have : a⁻¹ (a x) = x := by rw [← LinearEquiv.mul_apply, inv_mul_cancel]; rfl
    rw [ha] at this
    exact this

/-- For an essential reflection group the forms `α_s` determine a vector field. -/
theorem vf_eq_of_roots (hα : HypA W α)
    (hW : Subgroup.closure {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} = W)
    (hess : ∀ x : V, (∀ w ∈ W, w x = x) → x = 0) (u v : VF V)
    (h : ∀ s ∈ refl W, u (lin (α s)) = v (lin (α s))) : u = v := by
  have hspan : Submodule.span ℂ {β | ∃ s ∈ refl W, β = α s} = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ : ∃ φ : Module.Dual ℂ (Module.Dual ℂ V), φ ≠ 0 ∧
        ∀ β ∈ Submodule.span ℂ {β | ∃ s ∈ refl W, β = α s}, φ β = 0 := by
      obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
      exact ⟨φ, hφ1, fun β hβ => hφ2 hβ⟩
    obtain ⟨x, hx⟩ := (Module.evalEquiv ℂ V).surjective φ
    have hx' : ∀ β : Module.Dual ℂ V, φ β = β x := fun β => by
      rw [← hx]; rfl
    have hfix : ∀ w ∈ W, w x = x := by
      intro w hw
      rw [← hW] at hw
      refine closure_fix {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} x (fun w hw => refl_fix W α hα x (fun s hs => ?_) w hw.1 hw.2) w hw
      rw [← hx']
      exact hφ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
    have := hess x hfix
    apply hφ0
    ext β
    rw [hx', this, map_zero]; rfl
  apply vf_ext_lin
  intro β
  have hβ : β ∈ Submodule.span ℂ {β | ∃ s ∈ refl W, β = α s} := by rw [hspan]; trivial
  induction hβ using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact h s hs
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, Derivation.map_smul, Derivation.map_smul, ha]

end RhoInj

/-! ### Conjecture 3.3 from Conjecture 3.2 and Proposition 3.1 -/

section Reduction

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

theorem scal_C (f : RatFun V) : scal (C f) = fn f := by
  change (C (mapRingHom mulOp (C f)) : (Op V)[X][X]) = C (C (mulOp f))
  rw [coe_mapRingHom, Polynomial.map_C]

theorem scal_X : scal (X : (RatFun V)[X]) = cc := by
  change (C (mapRingHom mulOp X) : (Op V)[X][X]) = C X
  rw [coe_mapRingHom, Polynomial.map_X]

theorem fn_mem_small (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (a : RatFun V) (ha : a ∈ A) :
    fn a ∈ smallCherednik W α κ A :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))

theorem cc_mem_small (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) : cc ∈ smallCherednik W α κ A :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inl rfl))))

theorem gr_mem_small (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (w : W) :
    gr (w : V ≃ₗ[ℂ] V) ∈ smallCherednik W α κ A :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨w, w.2, rfl⟩))

theorem scal_mem_small (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (p : A[X]) :
    scal (p.map (algebraMap A (RatFun V))) ∈ smallCherednik W α κ A := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, scal_C]
    exact fn_mem_small W α κ A _ a.2
  | add p q hp hq => rw [Polynomial.map_add, map_add]; exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_mul, Polynomial.map_X, scal_X]
    exact mul_mem h (cc_mem_small W α κ A)

theorem groupElt_mem (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (b : W → A[X]) :
    groupElt W A b ∈ smallCherednik W α κ A :=
  sum_mem fun w _ => mul_mem (scal_mem_small W α κ A _) (gr_mem_small W α κ A w)

/-- The Gaudin element of a vector field whose coefficients `ε(s) v(α_s)/α_s` lie in `A`. -/
noncomputable def gElt (A : Subalgebra ℂ (RatFun V)) (v : VF V)
    (hd : ∀ s ∈ refl W, dlogCoeff W α v s ∈ A) : W → A[X] := by
  classical
  exact fun w => if h : w ∈ refl W then X * C ⟨dlogCoeff W α v w, hd w h⟩ else 0

theorem groupElt_gElt (A : Subalgebra ℂ (RatFun V)) (v : VF V)
    (hd : ∀ s ∈ refl W, dlogCoeff W α v s ∈ A) :
    groupElt W A (gElt W α A v hd) = cc * ∑ s ∈ refl W, fn (dlogCoeff W α v s) * gr s := by
  classical
  unfold groupElt
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (refl W))]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp only [gElt, dif_pos hw, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, map_mul,
      scal_X, scal_C]
    rw [mul_assoc]; rfl
  · intro w _ hw
    simp only [gElt, dif_neg hw, Polynomial.map_zero, map_zero, zero_mul]

theorem dlogCoeff_inj (hα : HypA W α) (u v : VF V) (s : W) (hs : s ∈ refl W)
    (h : dlogCoeff W α u s = dlogCoeff W α v s) : u (lin (α s)) = v (lin (α s)) := by
  unfold dlogCoeff at h
  have hdet : LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' (s : V ≃ₗ[ℂ] V)).ne_zero
  have h1 := smul_right_injective (RatFun V) hdet h
  have h2 := lin_ne_zero (form_of W α hα s hs).1
  rwa [div_left_inj' h2] at h1

/-- Conjecture 3.3 follows from Conjecture 3.2 (surjectivity of `ρ`; injectivity is
`rho_injective`) and from the fact that for a logarithmic vector field `v` the operator `D_v` is a
good Dunkl operator and the coefficients `ε(s) v(α_s)/α_s` are regular on `U`. -/
theorem reduction (hα : HypA W α)
    (hW : Subgroup.closure {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} = W)
    (hess : ∀ x : V, (∀ w ∈ W, w x = x) → x = 0) (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))
    (hG : ∀ v, IsLogVF W α A v → dunkl W α v ∈ goodDunkl W α κ A ∧
      ∀ s ∈ refl W, dlogCoeff W α v s ∈ A)
    (hS : ∀ hi, Function.Surjective (rho W α κ A hi)) :
    ∃ (hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A)
      (hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α κ A)
      (hρ : Function.Bijective (rho W α κ A hi)),
      Function.Injective ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α κ A hψ) ∧
      Set.range ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α κ A hψ) = gaudin W α A := by
  have hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A := groupElt_mem W α κ A
  have hdm : ∀ v (hl : IsLogVF W α A v), dunkl W α v ∈ smallCherednik W α κ A := fun v hl =>
    Algebra.subset_adjoin (Or.inr (hG v hl).1)
  have hsplit : ∀ v (hl : IsLogVF W α A v), hv v = dunkl W α v + groupElt W A
      (gElt W α A v (hG v hl).2) := by
    intro v hl
    rw [groupElt_gElt]
    unfold dunkl
    abel
  have hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α κ A := by
    intro v hl
    rw [hsplit v hl]
    exact add_mem (hdm v hl) (hi _)
  have hρ : Function.Bijective (rho W α κ A hi) := ⟨rho_injective W α hα κ A hi, hS hi⟩
  have key : ∀ v : {v : VF V // IsLogVF W α A v},
      (Equiv.ofBijective _ hρ).symm (piPsi W α κ A hψ v) = gElt W α A v.1 (hG v.1 v.2).2 := by
    intro v
    rw [Equiv.symm_apply_eq]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    have : (⟨hv v.1, hψ v.1 v.2⟩ : smallCherednik W α κ A) - ⟨groupElt W A (gElt W α A v.1
        (hG v.1 v.2).2), hi _⟩ = ⟨dunkl W α v.1, hdm v.1 v.2⟩ := by
      apply Subtype.ext
      change hv v.1 - _ = _
      rw [hsplit v.1 v.2, add_sub_cancel_right]
    rw [this]
    exact Submodule.subset_span (Or.inl (hG v.1 v.2).1)
  refine ⟨hi, hψ, hρ, ?_, ?_⟩
  · intro u v h
    simp only [Function.comp_apply, key] at h
    apply Subtype.ext
    apply vf_eq_of_roots W α hα hW hess
    intro s hs
    have h1 := congrFun h s
    classical
    simp only [gElt, dif_pos hs] at h1
    have h2 := congrArg (fun p : A[X] => p.coeff 1) h1
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_C_zero] at h2
    exact dlogCoeff_inj W α hα _ _ s hs (congrArg Subtype.val h2)
  · ext b
    constructor
    · rintro ⟨v, rfl⟩
      rw [Function.comp_apply, key]
      classical
      refine ⟨v.1, v.2, fun s hs => ⟨⟨_, (hG v.1 v.2).2 s hs⟩, rfl, ?_⟩, fun w hw => ?_⟩
      · simp only [gElt, dif_pos hs]
      · simp only [gElt, dif_neg hw]
    · rintro ⟨v, hv, h1, h2⟩
      refine ⟨⟨v, hv⟩, ?_⟩
      rw [Function.comp_apply, key]
      classical
      funext w
      by_cases hw : w ∈ refl W
      · obtain ⟨a, ha, hb⟩ := h1 w hw
        simp only [gElt, dif_pos hw, hb]
        congr 2
        exact Subtype.ext ha.symm
      · simp only [gElt, dif_neg hw, h2 w hw]

end Reduction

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


/-- **Conjecture 3.3** of M. McMillan, *Gaudin from Cherednik* (arXiv:2610.20146), together with
Conjecture 3.2 and Proposition 3.1 on which its formulation depends. -/
def Statement : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V),
    Subgroup.closure {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} = W →
    (∀ x : V, (∀ w ∈ W, w x = x) → x = 0) →
    (∀ s ∈ refl W, LinearMap.ker (α s) =
      LinearMap.ker ((s : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id)) →
    ∀ A : Subalgebra ℂ (RatFun V), IsAffineOpen W α A → IsStable W A →
      ∃ (hi : ∀ b, groupElt W A b ∈ smallCherednik W α (normConst W) A)
        (hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α (normConst W) A)
        (hρ : Function.Bijective (rho W α (normConst W) A hi)),
        Function.Injective ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α (normConst W) A hψ) ∧
        Set.range ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α (normConst W) A hψ) = gaudin W α A

theorem solution : Statement := by
  intro V _ _ _ W _ α hW hess hα A hA hst
  exact reduction W α hα hW hess (normConst W) A (geometric_input W α hα A hA hst)
    (rho_surjective W α hα A hA hst)

end

end Swarm
