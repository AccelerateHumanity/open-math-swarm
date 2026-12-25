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

/-- A basis `(b_B)_{B ∈ N}` of the span of the forms `α_s` (which is `V^*` if `V^W = 0`), made of
forms `α_s` and adapted to the nested set `N`: `b_B` lies in `B` and in no smaller member of `N`.
(A nested set with an adapted basis is a maximal nested set.) -/
def IsAdapted (N : Finset (Submodule ℂ (Module.Dual ℂ V)))
    (b : Submodule ℂ (Module.Dual ℂ V) → Module.Dual ℂ V) : Prop :=
  (∀ B ∈ N, b B ∈ roots W α ∧ b B ∈ B ∧ ∀ C ∈ N, C < B → b B ∉ C) ∧
    LinearIndependent ℂ (fun B : N => b B) ∧
      Submodule.span ℂ (Set.range fun B : N => b B) = Submodule.span ℂ (roots W α)

/-- The coordinate ring, inside `ℂ(V)`, of the De Concini–Procesi chart of the wonderful model
attached to a maximal nested set `N` with adapted basis `b`. The chart has coordinates `u_B`
(`B ∈ N`) with `b_B = ∏_{C ⊇ B} u_C`, and, if the `α_s` do not span `V^*`, further linear
coordinates completing the `b_B` to a basis of `V^*`; every form `α_s` is `b_B · P_s(u)` for `B` the
least member of `N` containing `α_s`, and the chart is the open subset of the affine space with these
coordinates where all `P_s` are nonzero. So its ring is generated by the linear forms, the
`b_C / b_B` for `C ⊆ B` (which are the monomials in the `u`'s), and the `P_s⁻¹ = b_B / α_s`. -/
def chartRing (N : Finset (Submodule ℂ (Module.Dual ℂ V)))
    (b : Submodule ℂ (Module.Dual ℂ V) → Module.Dual ℂ V) : Subalgebra ℂ (RatFun V) :=
  Algebra.adjoin ℂ
    ({f | ∃ β : Module.Dual ℂ V, f = lin β} ∪
      {f | ∃ B ∈ N, ∃ C ∈ N, C ≤ B ∧ f = lin (b C) / lin (b B)} ∪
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

section Reg
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem sumExtend_inl {ι : Type} {v : ι → Module.Dual ℂ V} (hs : LinearIndependent ℂ v) (i : ι) :
    Module.Basis.sumExtend hs (Sum.inl i) = v i := by
  simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
  rfl

theorem ι_prime {β : Module.Dual ℂ V} (h : β ≠ 0) :
    Prime (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) β) := by
  have hs : LinearIndependent ℂ (fun _ : Unit => β) := by
    rw [linearIndependent_unique_iff]; exact h
  let b := Module.Basis.sumExtend hs
  have hb : b (Sum.inl ()) = β := sumExtend_inl hs ()
  rw [← hb, ← MulEquiv.prime_iff (SymmetricAlgebra.equivMvPolynomial b)]
  rw [SymmetricAlgebra.equivMvPolynomial_ι_apply]
  exact MvPolynomial.X_prime

theorem algMap_ne_zero {q : Coord V} (h : q ≠ 0) : algebraMap (Coord V) (RatFun V) q ≠ 0 := by
  intro h'
  exact h (IsFractionRing.injective (Coord V) (RatFun V) (by rw [h', map_zero]))

theorem ne_zero_of_not_dvd {β : Module.Dual ℂ V} {q : Coord V}
    (h : ¬ SymmetricAlgebra.ι ℂ _ β ∣ q) : q ≠ 0 := by
  rintro rfl; exact h (dvd_zero _)

theorem reg_algMap {β : Module.Dual ℂ V} (h : β ≠ 0) (p : Coord V) :
    RegularAt β (algebraMap _ (RatFun V) p) :=
  ⟨p, 1, (ι_prime h).not_dvd_one, by simp⟩

theorem reg_lin {β : Module.Dual ℂ V} (h : β ≠ 0) (γ : Module.Dual ℂ V) :
    RegularAt β (lin γ) := reg_algMap h _

theorem reg_add {β : Module.Dual ℂ V} (h : β ≠ 0) {f g : RatFun V} (hf : RegularAt β f)
    (hg : RegularAt β g) : RegularAt β (f + g) := by
  obtain ⟨p, q, hq, rfl⟩ := hf
  obtain ⟨p', q', hq', rfl⟩ := hg
  refine ⟨p * q' + q * p', q * q', fun hd => ((ι_prime h).dvd_or_dvd hd).elim hq hq', ?_⟩
  rw [div_add_div _ _ (algMap_ne_zero (ne_zero_of_not_dvd hq))
    (algMap_ne_zero (ne_zero_of_not_dvd hq'))]
  simp only [map_add, map_mul]

theorem reg_mul {β : Module.Dual ℂ V} (h : β ≠ 0) {f g : RatFun V} (hf : RegularAt β f)
    (hg : RegularAt β g) : RegularAt β (f * g) := by
  obtain ⟨p, q, hq, rfl⟩ := hf
  obtain ⟨p', q', hq', rfl⟩ := hg
  refine ⟨p * p', q * q', fun hd => ((ι_prime h).dvd_or_dvd hd).elim hq hq', ?_⟩
  rw [div_mul_div_comm]
  simp only [map_mul]

theorem reg_const {β : Module.Dual ℂ V} (h : β ≠ 0) (r : ℂ) :
    RegularAt β (algebraMap ℂ (RatFun V) r) := by
  rw [IsScalarTower.algebraMap_apply ℂ (Coord V) (RatFun V)]
  exact reg_algMap h _

theorem reg_neg {β : Module.Dual ℂ V} (h : β ≠ 0) {f : RatFun V} (hf : RegularAt β f) :
    RegularAt β (-f) := by
  have := reg_mul h (reg_const h (-1)) hf
  simpa using this

theorem reg_inv {β : Module.Dual ℂ V} (h : β ≠ 0) {q : Coord V}
    (hq : ¬ SymmetricAlgebra.ι ℂ _ β ∣ q) : RegularAt β (algebraMap _ (RatFun V) q)⁻¹ :=
  ⟨1, q, hq, by simp⟩

/-- A vector field which is regular on linear forms at the generic point of `ker β` preserves the
local ring there. -/
theorem reg_vf {β : Module.Dual ℂ V} (h : β ≠ 0) (v : VF V)
    (hv : ∀ γ, RegularAt β (v (lin γ))) {f : RatFun V} (hf : RegularAt β f) :
    RegularAt β (v f) := by
  have h1 : ∀ p : Coord V, RegularAt β (v (algebraMap _ _ p)) := by
    intro p
    induction p using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
      simpa using reg_const h (0 : ℂ)
    | ι γ => exact hv γ
    | mul a b ha hb =>
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact reg_add h (reg_mul h (reg_algMap h _) hb) (reg_mul h (reg_algMap h _) ha)
    | add a b ha hb => rw [map_add, map_add]; exact reg_add h ha hb
  obtain ⟨p, q, hq, rfl⟩ := hf
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  refine reg_add h (reg_mul h (reg_algMap h _) (reg_mul h ?_ (h1 q)))
    (reg_mul h (reg_inv h hq) (h1 p))
  have := reg_neg h (reg_mul h (reg_inv h hq) (reg_inv h hq))
  convert this using 1
  ring

/-! Equivariance -/

theorem reg_act (w : V ≃ₗ[ℂ] V) {β : Module.Dual ℂ V} {f : RatFun V} (hf : RegularAt β f) :
    RegularAt (dualAct w β) (funAct w f) := by
  obtain ⟨p, q, hq, rfl⟩ := hf
  refine ⟨coordAct w p, coordAct w q, fun hd => hq ?_, ?_⟩
  · have := map_dvd (coordAct w⁻¹) hd
    rwa [← coordAct_ι, coordAct_inv, coordAct_inv] at this
  · rw [map_div₀, funAct_algebraMap, funAct_algebraMap]

theorem reg_smul {d : ℂ} (hd : d ≠ 0) {β : Module.Dual ℂ V} {f : RatFun V}
    (hf : RegularAt β f) : RegularAt (d • β) f := by
  obtain ⟨p, q, hq, rfl⟩ := hf
  refine ⟨p, q, fun hdv => hq ?_, rfl⟩
  rw [map_smul] at hdv
  exact (dvd_smul_of_dvd d (dvd_refl _)).trans hdv

theorem van_act (w : V ≃ₗ[ℂ] V) {β : Module.Dual ℂ V} {f : RatFun V} (hf : VanishesAt β f) :
    VanishesAt (dualAct w β) (funAct w f) := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨_, reg_act w hg, by rw [map_mul, funAct_lin]⟩

theorem van_smul {d : ℂ} (hd : d ≠ 0) {β : Module.Dual ℂ V} {f : RatFun V}
    (hf : VanishesAt β f) : VanishesAt (d • β) f := by
  obtain ⟨g, ⟨p, q, hq, rfl⟩, rfl⟩ := hf
  refine ⟨_, reg_smul hd ⟨d⁻¹ • p, q, hq, rfl⟩, ?_⟩
  rw [map_smul, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    map_inv₀]
  have : algebraMap ℂ (RatFun V) d ≠ 0 := by simpa using hd
  field_simp

variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

/-- A reflection acts trivially on its hyperplane. -/
theorem refl_dual (hα : HypA W α) (s : W) (hs : s ∈ refl W) (γ : Module.Dual ℂ V) :
    ∃ c : ℂ, dualAct (s : V ≃ₗ[ℂ] V) γ = γ + c • α s := by
  obtain ⟨n, a, ha, h1⟩ := form_of W α hα s hs
  obtain ⟨x1, hx1⟩ : ∃ x, α s x ≠ 0 := by
    by_contra h
    push Not at h
    exact n (LinearMap.ext h)
  have hfix : ∀ x, α s x = 0 → (s : V ≃ₗ[ℂ] V)⁻¹ x = x := by
    intro x hx
    have h2 : (s : V ≃ₗ[ℂ] V) x = x := by rw [h1, hx, zero_smul, add_zero]
    have h3 : (s : V ≃ₗ[ℂ] V)⁻¹ ((s : V ≃ₗ[ℂ] V) x) = x := by
      rw [← LinearEquiv.mul_apply, inv_mul_cancel]; rfl
    rwa [h2] at h3
  refine ⟨(γ ((s : V ≃ₗ[ℂ] V)⁻¹ x1) - γ x1) / α s x1, ?_⟩
  ext x
  have h4 := hfix (x - (α s x / α s x1) • x1) (by simp [hx1])
  have h5 := congrArg γ h4
  simp only [map_sub, map_smul, smul_eq_mul] at h5
  change γ ((s : V ≃ₗ[ℂ] V)⁻¹ x) = γ x + (γ ((s : V ≃ₗ[ℂ] V)⁻¹ x1) - γ x1) / α s x1 * α s x
  field_simp at h5 ⊢
  linear_combination h5

theorem refl_coord (hα : HypA W α) (s : W) (hs : s ∈ refl W) (p : Coord V) :
    ∃ p', coordAct (s : V ≃ₗ[ℂ] V) p = p + SymmetricAlgebra.ι ℂ _ (α s) * p' := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨0, by simp⟩
  | ι γ =>
    obtain ⟨c, hc⟩ := refl_dual W α hα s hs γ
    exact ⟨algebraMap ℂ _ c, by rw [coordAct_ι, hc, map_add, map_smul, Algebra.smul_def, mul_comm]⟩
  | mul a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a * b' + a' * b + SymmetricAlgebra.ι ℂ _ (α s) * a' * b', by
      rw [map_mul, ha, hb]; ring⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', by rw [map_add, ha, hb]; ring⟩

/-- `s(f) - f` vanishes on `H_s`. -/
theorem van_sub (hα : HypA W α) (s : W) (hs : s ∈ refl W) {f : RatFun V}
    (hf : RegularAt (α s) f) : VanishesAt (α s) (funAct (s : V ≃ₗ[ℂ] V) f - f) := by
  have h := (form_of W α hα s hs).1
  obtain ⟨p, q, hq, rfl⟩ := hf
  obtain ⟨p', hp'⟩ := refl_coord W α hα s hs p
  obtain ⟨q', hq'⟩ := refl_coord W α hα s hs q
  have hsq : ¬ SymmetricAlgebra.ι ℂ _ (α s) ∣ coordAct (s : V ≃ₗ[ℂ] V) q := by
    rw [hq']
    exact fun hd => hq ((dvd_add_left (dvd_mul_right _ _)).mp hd)
  refine ⟨_, ⟨p' * q - p * q', coordAct (s : V ≃ₗ[ℂ] V) q * q,
    fun hd => ((ι_prime h).dvd_or_dvd hd).elim hsq hq, rfl⟩, ?_⟩
  have n1 := algMap_ne_zero (ne_zero_of_not_dvd hsq)
  have n2 := algMap_ne_zero (ne_zero_of_not_dvd hq)
  rw [map_div₀, funAct_algebraMap, funAct_algebraMap, lin_eq, div_sub_div _ _ n1 n2,
    ← mul_div_assoc, map_mul (algebraMap (Coord V) (RatFun V)) (coordAct _ q) q]
  congr 1
  rw [hp', hq', ← map_mul, ← map_mul, ← map_mul, ← map_sub]
  congr 1
  ring

/-- `s(a) - a` is in the ideal of `H'_s`. -/
theorem sub_mem_hyp (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A) (s : W)
    (hs : s ∈ refl W) (a : RatFun V) (ha : a ∈ A) :
    funAct (s : V ≃ₗ[ℂ] V) a - a ∈ hypIdeal A (α s) :=
  ⟨sub_mem (hst s s.2 a ha) ha, fun h => van_sub W α hα s hs (h a ha)⟩

/-- `w` maps the ideal of `H'_s` to the ideal of `H'_{w s w⁻¹}`. -/
theorem hyp_act (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A) (w s : W)
    (hs : s ∈ refl W) (a : RatFun V) (ha : a ∈ hypIdeal A (α s)) :
    funAct (w : V ≃ₗ[ℂ] V) a ∈ hypIdeal A (α (w * s * w⁻¹)) := by
  obtain ⟨d, hd, e⟩ := alpha_conj W α hα w s hs
  refine ⟨hst w w.2 a ha.1, fun h => ?_⟩
  rw [e]
  refine van_smul hd (van_act _ (ha.2 fun f hf => ?_))
  have h1 := reg_act (w : V ≃ₗ[ℂ] V)⁻¹ (h _ (hst w w.2 f hf))
  rw [funAct_inv_cancel, e, map_smul, dualAct_inv_cancel] at h1
  have h2 := reg_smul (inv_ne_zero hd) h1
  rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at h2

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

end Reg

section Surj
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

section Generic
variable {R : Type} [Ring R]

theorem ring_conj (w w' g g' h h' S S' c : R) (hc : ∀ x, c * x = x * c) (e1 : w * g = g' * w)
    (e2 : w * h = h' * w) (e3 : w * S * w' = S') (e4 : w * w' = 1) :
    w * (g * (h + c * S)) * w' = g' * (h' + c * S') := by
  have h1 : w * (c * S) * w' = c * S' := by
    rw [← e3, ← mul_assoc w, ← hc w, mul_assoc, mul_assoc, mul_assoc]
  have h2 : w * h * w' = h' := by rw [e2, mul_assoc, e4, mul_one]
  rw [← mul_assoc w g, e1, mul_assoc g' w, mul_assoc g', mul_add w, add_mul, h1, h2]

theorem ring_comm (g a H va h c S T w : R) (hh : ∀ x, h * x = x * h) (hc : ∀ x, c * x = x * c)
    (e1 : H * a = a * H + h * va) (e2 : S * a = a * S + T) (e3 : a * g = g * a) :
    (g * (H + c * S) * a - a * (g * (H + c * S))) * w = g * va * w * h + c * (g * T * w) := by
  have h1 : (H + c * S) * a = a * (H + c * S) + (h * va + c * T) := by
    rw [add_mul, e1, mul_assoc, e2, mul_add c, mul_add a, ← mul_assoc a c, ← hc a, mul_assoc c a]
    abel
  have h2 : g * (H + c * S) * a - a * (g * (H + c * S)) = g * (h * va + c * T) := by
    rw [mul_assoc, h1, ← mul_assoc a, e3, mul_assoc, mul_add g]
    abel
  have h3 : g * (h * va) * w = g * va * w * h := by
    rw [← hh, ← mul_assoc g h, ← hh g, mul_assoc h, mul_assoc h]
  have h4 : g * (c * T) * w = c * (g * T * w) := by
    rw [← mul_assoc g c, ← hc g, mul_assoc c, mul_assoc c]
  rw [h2, mul_add, add_mul, h3, h4]

theorem ring_left (x a w w' : R) (e : w * w' = 1) :
    x * (a * w) = (x * a - a * x) * w + (a * w) * (w' * x * w) := by
  have : (a * w) * (w' * x * w) = a * x * w := by
    rw [mul_assoc, ← mul_assoc w, ← mul_assoc w, e, one_mul, mul_assoc]
  rw [this, sub_mul, sub_add_cancel, mul_assoc]

theorem ring_swap (h p c q : R) (hc : ∀ x, c * x = x * c) : c * (h * (p * q)) = h * (p * c * q) := by
  rw [← mul_assoc, hc, mul_assoc, ← mul_assoc c, hc p]

theorem ring_sub_add (x y a w : R) : ((x + y) * a - a * (x + y)) * w =
    (x * a - a * x) * w + (y * a - a * y) * w := by noncomm_ring

theorem ring_sub_neg (x a w : R) : (-x * a - a * -x) * w = -((x * a - a * x) * w) := by noncomm_ring

end Generic

/-! ### Stability of the good Dunkl operators under conjugation by `W` -/

theorem gr_inv_mul (w : V ≃ₗ[ℂ] V) : gr w⁻¹ * gr w = 1 := by
  rw [← gr_mul, inv_mul_cancel, gr_one]

theorem gr_mul_inv (w : V ≃ₗ[ℂ] V) : gr w * gr w⁻¹ = 1 := by
  rw [← gr_mul, mul_inv_cancel, gr_one]

/-- Conjugation of `ℏ v + c ∑ f_s s`. -/
theorem conj_op (w : W) (g : RatFun V) (v : VF V) (f : W → RatFun V) :
    gr (w : V ≃ₗ[ℂ] V) * (fn g * (hv v + cc * ∑ s ∈ refl W, fn (f s) * gr s)) *
      gr (w : V ≃ₗ[ℂ] V)⁻¹ = fn (funAct (w : V ≃ₗ[ℂ] V) g) * (hv (conj (w : V ≃ₗ[ℂ] V) v) +
        cc * ∑ s ∈ refl W, fn (funAct (w : V ≃ₗ[ℂ] V) (f (w⁻¹ * s * w))) * gr s) := by
  have hsum : gr (w : V ≃ₗ[ℂ] V) * (∑ s ∈ refl W, fn (f s) * gr s) * gr (w : V ≃ₗ[ℂ] V)⁻¹ =
      ∑ s ∈ refl W, fn (funAct (w : V ≃ₗ[ℂ] V) (f (w⁻¹ * s * w))) * gr s := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_nbij' (fun s => w * s * w⁻¹) (fun s => w⁻¹ * s * w)
    · intro s hs; exact refl_conj W hs
    · intro s hs; simpa using refl_conj W (w := w⁻¹) hs
    · intro s _; group
    · intro s _; group
    · intro s hs
      have e : w⁻¹ * (w * s * w⁻¹) * w = s := by group
      rw [e, ← mul_assoc, gr_fn, mul_assoc, mul_assoc, Subgroup.coe_mul, Subgroup.coe_mul,
        Subgroup.coe_inv, gr_mul, gr_mul, mul_assoc]
  exact ring_conj _ _ _ _ _ _ _ _ _ cc_comm (gr_fn _ _) (gr_hv _ _) hsum (gr_mul_inv _)

theorem funAct_coe_inv (w : V ≃ₗ[ℂ] V) (hw : w ∈ W) (A : Subalgebra ℂ (RatFun V))
    (hst : IsStable W A) (a : RatFun V) (ha : a ∈ A) : funAct w⁻¹ a ∈ A :=
  hst _ (W.inv_mem hw) a ha

theorem conj_regular (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A) (w : W) (v : VF V)
    (hv : IsRegularVF A v) : IsRegularVF A (conj (w : V ≃ₗ[ℂ] V) v) := by
  intro a ha
  rw [conj_apply]
  exact hst w w.2 _ (hv _ (hst _ (W.inv_mem w.2) a ha))

theorem normConst_conj (w s : W) : normConst W (w⁻¹ * s * w) = normConst W s := by
  unfold normConst
  have : ((w⁻¹ * s * w : W) : V ≃ₗ[ℂ] V).toLinearMap = (w : V ≃ₗ[ℂ] V).symm.toLinearMap ∘ₗ
      (s : V ≃ₗ[ℂ] V).toLinearMap ∘ₗ (w : V ≃ₗ[ℂ] V).symm.symm.toLinearMap := rfl
  rw [this, LinearMap.det_conj]

theorem conj_rep (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A) (w : W)
    (v : VF V) (f : W → RatFun V) (hf : IsRep W α (normConst W) A v f) :
    IsRep W α (normConst W) A (conj (w : V ≃ₗ[ℂ] V) v)
      (fun s => funAct (w : V ≃ₗ[ℂ] V) (f (w⁻¹ * s * w))) := by
  intro s hs a ha
  have hs' : w⁻¹ * s * w ∈ refl W := by simpa using refl_conj W (w := w⁻¹) hs
  have e1 : w⁻¹ * s * (w⁻¹)⁻¹ = w⁻¹ * s * w := by rw [inv_inv]
  have e2 : w * (w⁻¹ * s * w) * w⁻¹ = s := by group
  have h1 := hyp_act W α hα A hst w⁻¹ s hs a ha
  rw [e1] at h1
  have h2 := hyp_act W α hα A hst w _ hs' _ (hf _ hs' _ h1)
  rw [e2, normConst_conj, map_sub, map_mul, funAct_smul, Subgroup.coe_inv, funAct_cancel_inv] at h2
  exact h2

theorem conj_etingof (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A) (w : W)
    (x : Amb V) (hx : x ∈ etingofDunkl W α (normConst W) A) :
    gr (w : V ≃ₗ[ℂ] V) * x * gr (w : V ≃ₗ[ℂ] V)⁻¹ ∈ etingofDunkl W α (normConst W) A := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, v, hv, f, hf, rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨_, hst w w.2 g hg, _, conj_regular W A hst w v hv, _,
      conj_rep W α hα A hst w v f hf, conj_op W w g v f⟩
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
  | neg a _ ha => rw [mul_neg, neg_mul]; exact neg_mem ha

theorem disc_act (hα : HypA W α) (w : W) : ∃ d : ℂ, d ≠ 0 ∧
    disc W α = d • funAct (w : V ≃ₗ[ℂ] V) (disc W α) := by
  choose! d hd he using fun s (hs : s ∈ refl W) => alpha_conj W α hα w s hs
  refine ⟨∏ s ∈ refl W, d s, Finset.prod_ne_zero_iff.mpr hd, ?_⟩
  have h1 : disc W α = ∏ s ∈ refl W, lin (α (w * s * w⁻¹)) := by
    unfold disc
    symm
    apply Finset.prod_nbij' (fun s => w * s * w⁻¹) (fun s => w⁻¹ * s * w)
    · intro s hs; exact refl_conj W hs
    · intro s hs; simpa using refl_conj W (w := w⁻¹) hs
    · intro s _; group
    · intro s _; group
    · intro s _; rfl
  conv_lhs => rw [h1]
  unfold disc
  rw [map_prod, Algebra.smul_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [he s hs, map_smul, funAct_lin, Algebra.smul_def]

theorem conj_const (w : V ≃ₗ[ℂ] V) (ξ : V) (v : VF V) (h : IsConstVF ξ v) :
    IsConstVF (w ξ) (conj w v) := by
  intro β
  rw [conj_apply, funAct_lin, h, AlgHom.commutes]
  have : (dualAct w⁻¹ β) ξ = β (w ξ) := by
    change β ((w⁻¹)⁻¹ ξ) = _
    rw [inv_inv]
  rw [this]

theorem dunkl_eq (v : VF V) : dunkl W α v =
    hv v + cc * ∑ s ∈ refl W, fn (-dlogCoeff W α v s) * gr s := by
  unfold dunkl
  have : ∀ f : RatFun V, fn (-f) = -fn f := fun f => by simp [fn]
  simp only [this, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [sub_eq_add_neg]

theorem conj_dunkl (hα : HypA W α) (w : W) (g : RatFun V) (v : VF V) :
    gr (w : V ≃ₗ[ℂ] V) * (fn g * dunkl W α v) * gr (w : V ≃ₗ[ℂ] V)⁻¹ =
      fn (funAct (w : V ≃ₗ[ℂ] V) g) * dunkl W α (conj (w : V ≃ₗ[ℂ] V) v) := by
  rw [dunkl_eq, conj_op, dunkl_eq]
  congr 3
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : w⁻¹ * s * w ∈ refl W := by simpa using refl_conj W (w := w⁻¹) hs
  have e2 : w * (w⁻¹ * s * w) * w⁻¹ = s := by group
  have := dlogCoeff_conj W α hα w _ hs' v
  rw [e2] at this
  rw [this, map_neg]

theorem conj_standard (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A) (w : W)
    (x : Amb V) (hx : x ∈ standardDunkl W α A) :
    gr (w : V ≃ₗ[ℂ] V) * x * gr (w : V ≃ₗ[ℂ] V)⁻¹ ∈ standardDunkl W α A := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, ⟨n, hn⟩, ξ, v, hv, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨_, ⟨n, ?_⟩, _, _, conj_const _ ξ v hv,
      conj_dunkl W α hα w g v⟩
    obtain ⟨d, hd, he⟩ := disc_act W α hα w
    rw [he, _root_.smul_pow, smul_mul_assoc, ← map_pow, ← map_mul]
    exact A.smul_mem (hst w w.2 _ hn) _
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
  | neg a _ ha => rw [mul_neg, neg_mul]; exact neg_mem ha

theorem conj_good (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A) (w : W)
    (x : Amb V) (hx : x ∈ goodDunkl W α (normConst W) A) :
    gr (w : V ≃ₗ[ℂ] V) * x * gr (w : V ≃ₗ[ℂ] V)⁻¹ ∈ goodDunkl W α (normConst W) A :=
  AddSubgroup.mem_inf.mpr ⟨conj_etingof W α hα A hst w x (AddSubgroup.mem_inf.mp hx).1,
    conj_standard W α hα A hst w x (AddSubgroup.mem_inf.mp hx).2⟩

/-! ### Surjectivity of `ρ` -/

theorem hypIdeal_le (A : Subalgebra ℂ (RatFun V)) (β : Module.Dual ℂ V) (a : RatFun V)
    (ha : a ∈ hypIdeal A β) : a ∈ A := ha.1

/-- The residue condition: `f_s (s(a) - a)` is regular. -/
theorem residue (hα : HypA W α) (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A)
    (v : VF V) (hv : IsRegularVF A v) (f : W → RatFun V) (hf : IsRep W α κ A v f) (s : W)
    (hs : s ∈ refl W) (a : RatFun V) (ha : a ∈ A) :
    f s * (funAct (s : V ≃ₗ[ℂ] V) a - a) ∈ A := by
  have h1 := sub_mem_hyp W α hα A hst s hs a ha
  have h2 := (hf s hs _ h1).1
  have h3 := A.smul_mem (hv _ h1.1) (κ s)
  simpa using add_mem h2 h3

section QQ
variable (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))

theorem groupElt_add (b b' : W → A[X]) :
    groupElt W A (b + b') = groupElt W A b + groupElt W A b' := by
  unfold groupElt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Pi.add_apply, Polynomial.map_add, map_add, add_mul]

theorem groupElt_zero : groupElt W A 0 = 0 := by
  simp [groupElt]

/-- `O(U) ⊗ ℂ[c] W` plus the left ideal. -/
def QQ : AddSubgroup (Amb V) where
  carrier := {x | ∃ b, ∃ l ∈ leftIdeal W α κ A, x = groupElt W A b + (l : Amb V)}
  zero_mem' := ⟨0, 0, zero_mem _, by rw [groupElt_zero]; simp⟩
  add_mem' := by
    rintro _ _ ⟨b, l, hl, rfl⟩ ⟨b', l', hl', rfl⟩
    refine ⟨b + b', l + l', add_mem hl hl', ?_⟩
    rw [groupElt_add, Subalgebra.coe_add]
    abel
  neg_mem' := by
    rintro _ ⟨b, l, hl, rfl⟩
    refine ⟨-b, -l, neg_mem hl, ?_⟩
    have := groupElt_add W A b (-b)
    rw [add_neg_cancel, groupElt_zero] at this
    rw [Subalgebra.coe_neg, neg_add, eq_neg_of_add_eq_zero_right this.symm]

theorem QQ_left (x : Amb V) (l : smallCherednik W α κ A) (hl : l ∈ leftIdeal W α κ A)
    (e : x = (l : Amb V)) : x ∈ QQ W α κ A := ⟨0, l, hl, by rw [groupElt_zero, zero_add, e]⟩

theorem ideal_mul (r l : smallCherednik W α κ A) (hl : l ∈ leftIdeal W α κ A) :
    r * l ∈ leftIdeal W α κ A := by
  rw [← smul_eq_mul]; exact Submodule.smul_mem _ r hl

theorem QQ_left' (h l : Amb V) (hh : h ∈ smallCherednik W α κ A)
    (hl : l ∈ goodDunkl W α κ A ∨ l = hbar) : h * l ∈ QQ W α κ A := by
  have hl' : l ∈ smallCherednik W α κ A := by
    rcases hl with h | rfl
    · exact Algebra.subset_adjoin (Or.inr h)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
  have h1 : (⟨l, hl'⟩ : smallCherednik W α κ A) ∈ leftIdeal W α κ A := Submodule.subset_span hl
  refine QQ_left W α κ A _ _ (ideal_mul W α κ A ⟨h, hh⟩ _ h1) ?_
  rw [Subalgebra.coe_mul]

theorem QQ_group (b : W → A[X]) : groupElt W A b ∈ QQ W α κ A :=
  ⟨b, 0, zero_mem _, by simp⟩

theorem QQ_single (a : RatFun V) (ha : a ∈ A) (w : W) :
    fn a * gr (w : V ≃ₗ[ℂ] V) ∈ QQ W α κ A := by
  classical
  convert QQ_group W α κ A (Pi.single w (C ⟨a, ha⟩)) using 1
  unfold groupElt
  rw [Finset.sum_eq_single w]
  · rw [Pi.single_eq_same, Polynomial.map_C, scal_C]; rfl
  · intro u _ hu
    rw [Pi.single_eq_of_ne hu, Polynomial.map_zero, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem QQ_cc (x : Amb V) (hx : x ∈ QQ W α κ A) : cc * x ∈ QQ W α κ A := by
  obtain ⟨b, l, hl, rfl⟩ := hx
  rw [mul_add]
  refine add_mem ?_ (QQ_left W α κ A _ _
    (ideal_mul W α κ A ⟨cc, cc_mem_small W α κ A⟩ _ hl) (by rw [Subalgebra.coe_mul]))
  convert QQ_group W α κ A (fun w => X * b w) using 1
  unfold groupElt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_X, map_mul, scal_X, mul_assoc]

theorem QQ_gen (h : Amb V)
    (hh : ∀ a ∈ A, ∀ w : W, h * (fn a * gr (w : V ≃ₗ[ℂ] V)) ∈ QQ W α κ A) (b : W → A[X]) :
    h * groupElt W A b ∈ QQ W α κ A := by
  unfold groupElt
  rw [Finset.mul_sum]
  refine sum_mem fun w _ => ?_
  generalize b w = p
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.map_C, scal_C]; exact hh _ a.2 w
  | add p q hp hq => rw [Polynomial.map_add, map_add, add_mul, mul_add]; exact add_mem hp hq
  | monomial n a ih =>
    have := QQ_cc W α κ A _ ih
    rw [ring_swap _ _ _ _ cc_comm] at this
    rw [pow_succ, ← mul_assoc (C a) (X ^ n) X, Polynomial.map_mul (p := C a * X ^ n) (q := X), map_mul,
      Polynomial.map_X, scal_X]
    exact this

end QQ

/-- Commutators of Etingof–Dunkl operators with functions. -/
theorem comm_QQ (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A)
    (a : RatFun V) (ha : a ∈ A) (w : W) (x : Amb V)
    (hx : x ∈ etingofDunkl W α (normConst W) A) :
    (x * fn a - fn a * x) * gr (w : V ≃ₗ[ℂ] V) ∈ QQ W α (normConst W) A := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, v, hv', f, hf, rfl⟩ := hx
    have h1 : (∑ s ∈ refl W, fn (f s) * gr (s : V ≃ₗ[ℂ] V)) * fn a =
        fn a * (∑ s ∈ refl W, fn (f s) * gr (s : V ≃ₗ[ℂ] V)) +
          ∑ s ∈ refl W, fn (f s * (funAct (s : V ≃ₗ[ℂ] V) a - a)) * gr (s : V ≃ₗ[ℂ] V) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_assoc, gr_fn, ← mul_assoc, ← mul_assoc, ← add_mul, ← fn_mul, ← fn_mul, ← fn_add]
      congr 2
      ring
    have key : (fn g * (hv v + cc * ∑ s ∈ refl W, fn (f s) * gr (s : V ≃ₗ[ℂ] V)) * fn a -
        fn a * (fn g * (hv v + cc * ∑ s ∈ refl W, fn (f s) * gr (s : V ≃ₗ[ℂ] V)))) *
          gr (w : V ≃ₗ[ℂ] V) = fn (g * v a) * gr (w : V ≃ₗ[ℂ] V) * hbar + cc * ∑ s ∈ refl W,
        fn (g * (f s * (funAct (s : V ≃ₗ[ℂ] V) a - a))) * gr ((s * w : W) : V ≃ₗ[ℂ] V) := by
      have e2 : ∑ s ∈ refl W,
          fn (g * (f s * (funAct (s : V ≃ₗ[ℂ] V) a - a))) * gr ((s * w : W) : V ≃ₗ[ℂ] V) =
          fn g * (∑ s ∈ refl W, fn (f s * (funAct (s : V ≃ₗ[ℂ] V) a - a)) *
            gr (s : V ≃ₗ[ℂ] V)) * gr (w : V ≃ₗ[ℂ] V) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [fn_mul, Subgroup.coe_mul, gr_mul, mul_assoc, mul_assoc, mul_assoc]
      rw [e2, fn_mul g (v a)]
      exact ring_comm _ _ _ _ _ _ _ _ _ hbar_comm cc_comm (hv_fn _ _) h1
        (by rw [← fn_mul, ← fn_mul, mul_comm])
    rw [key]
    refine add_mem (QQ_left' W α _ A _ _ (mul_mem (fn_mem_small W α _ A _ (mul_mem hg (hv' a ha)))
      (gr_mem_small W α _ A w)) (Or.inr rfl)) (QQ_cc W α _ A _ (sum_mem fun s hs => ?_))
    exact QQ_single W α _ A _ (mul_mem hg (residue W α hα _ A hst v hv' f hf s hs a ha)) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [ring_sub_add]; exact add_mem hx hy
  | neg x _ hx =>
    rw [ring_sub_neg]; exact neg_mem hx

theorem small_QQ (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A)
    (h : Amb V) (hh : h ∈ smallCherednik W α (normConst W) A) :
    ∀ b, h * groupElt W A b ∈ QQ W α (normConst W) A := by
  induction hh using Algebra.adjoin_induction with
  | mem x hx =>
    apply QQ_gen
    intro a ha w
    rcases hx with ((h | ⟨a', ha', rfl⟩) | ⟨w', hw, rfl⟩) | h
    · rcases h with rfl | rfl
      · exact QQ_cc W α _ A _ (QQ_single W α _ A a ha w)
      · rw [hbar_comm]
        exact QQ_left' W α _ A _ _ (mul_mem (fn_mem_small W α _ A _ ha) (gr_mem_small W α _ A w))
          (Or.inr rfl)
    · rw [← mul_assoc, ← fn_mul]
      exact QQ_single W α _ A _ (mul_mem ha' ha) w
    · have h1 := QQ_single W α (normConst W) A _ (hst w' hw a ha) (⟨w', hw⟩ * w)
      rw [Subgroup.coe_mul, gr_mul, ← mul_assoc, ← gr_fn, mul_assoc] at h1
      exact h1
    · rw [ring_left _ _ _ _ (gr_mul_inv (w : V ≃ₗ[ℂ] V))]
      refine add_mem (comm_QQ W α hα A hst a ha w x (AddSubgroup.mem_inf.mp h).1)
        (QQ_left' W α _ A _ _ (mul_mem (fn_mem_small W α _ A _ ha) (gr_mem_small W α _ A w))
          (Or.inl ?_))
      have := conj_good W α hα A hst w⁻¹ x h
      rwa [Subgroup.coe_inv, inv_inv] at this
  | algebraMap r =>
    apply QQ_gen
    intro a ha w
    rw [← fn_algebraMap, ← mul_assoc, ← fn_mul]
    exact QQ_single W α _ A _ (mul_mem (A.algebraMap_mem r) ha) w
  | add x y _ _ hx hy => intro b; rw [add_mul]; exact add_mem (hx b) (hy b)
  | mul x y hxm _ hx hy =>
    intro b
    obtain ⟨b', l, hl, e⟩ := hy b
    rw [mul_assoc, e, mul_add]
    exact add_mem (hx b') (QQ_left W α _ A _ _ (ideal_mul W α _ A ⟨x, hxm⟩ _ hl)
      (by rw [Subalgebra.coe_mul]))

/-- **Surjectivity of `ρ`** (the other half of Conjecture 3.2), for every `W`-stable subalgebra. -/
theorem rho_surjective (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hst : IsStable W A)
    (hi : ∀ b, groupElt W A b ∈ smallCherednik W α (normConst W) A) :
    Function.Surjective (rho W α (normConst W) A hi) := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h1 : ∃ b, groupElt W A b = 1 := by
    classical
    refine ⟨Pi.single 1 1, ?_⟩
    unfold groupElt
    rw [Finset.sum_eq_single 1]
    · rw [Pi.single_eq_same, Polynomial.map_one, map_one, one_mul, Subgroup.coe_one, gr_one]
    · intro u _ hu
      rw [Pi.single_eq_of_ne hu, Polynomial.map_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨b1, hb1⟩ := h1
  have h2 := small_QQ W α hα A hst x hx b1
  rw [hb1, mul_one] at h2
  obtain ⟨b, l, hl, e⟩ := h2
  refine ⟨b, ?_⟩
  change Submodule.Quotient.mk _ = _
  rw [eq_comm, Submodule.Quotient.eq]
  have : (⟨x, hx⟩ : smallCherednik W α (normConst W) A) - ⟨groupElt W A b, hi b⟩ = l := by
    apply Subtype.ext
    change x - groupElt W A b = l
    rw [e, add_sub_cancel_left]
  rw [this]; exact hl

end Surj

section Comb
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

/-! ### Combinatorics of nested sets -/

theorem irred_split {K E₁ E₂ : Submodule ℂ (Module.Dual ℂ V)} (hK : IsIrredFlat W α K)
    (hd : E₁ ⊓ E₂ = ⊥) (hr : ∀ β ∈ roots W α, β ∈ K → β ∈ E₁ ∨ β ∈ E₂) : K ≤ E₁ ∨ K ≤ E₂ := by
  obtain ⟨hf, h0, hi⟩ := hK
  have h1 : (K ⊓ E₁) ⊔ (K ⊓ E₂) = K := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    conv_lhs => rw [← hf]
    rw [Submodule.span_le]
    rintro β ⟨hβ, hβK⟩
    rcases hr β hβ hβK with h | h
    · exact Submodule.mem_sup_left ⟨hβK, h⟩
    · exact Submodule.mem_sup_right ⟨hβK, h⟩
  have h2 : (K ⊓ E₁) ⊓ (K ⊓ E₂) = ⊥ :=
    le_bot_iff.mp (hd ▸ inf_le_inf inf_le_right inf_le_right)
  rcases hi _ _ h1 h2 (fun β hβ hβK => (hr β hβ hβK).imp (fun h => ⟨hβK, h⟩) (fun h => ⟨hβK, h⟩))
    with h | h
  · right
    rw [h, bot_sup_eq] at h1
    rw [← h1]; exact inf_le_right
  · left
    rw [h, sup_bot_eq] at h1
    rw [← h1]; exact inf_le_right

theorem flat_sup (T : Finset (Submodule ℂ (Module.Dual ℂ V))) (h : ∀ B ∈ T, IsFlat W α B) :
    IsFlat W α (T.sup id) := by
  apply le_antisymm
  · rw [Submodule.span_le]; exact fun x hx => hx.2
  · refine Finset.sup_le fun B hB => ?_
    have h1 : IsFlat W α B := h B hB
    unfold IsFlat at h1
    rw [id, ← h1]
    refine Submodule.span_mono fun x hx => ⟨hx.1, ?_⟩
    have : B ≤ T.sup id := Finset.le_sup (f := id) hB
    exact this hx.2

variable {W α}
variable {N : Finset (Submodule ℂ (Module.Dual ℂ V))}

theorem anti_disjoint (hN : IsNested W α N) (T : Finset (Submodule ℂ (Module.Dual ℂ V)))
    (M : Submodule ℂ (Module.Dual ℂ V)) (hM : M ∈ N) (hMT : M ∉ T) (hTN : T ⊆ N)
    (hanti : IsAntichain (· ≤ ·) (insert M (T : Set (Submodule ℂ (Module.Dual ℂ V))))) :
    M ⊓ T.sup id = ⊥ := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  by_contra hne
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hne (by simp)
  have hsubN : insert M T ⊆ N := Finset.insert_subset hM hTN
  have hcard : 2 ≤ (insert M T).card := by
    rw [Finset.card_insert_of_notMem hMT]
    have := hTne.card_pos
    omega
  refine hN.2 (insert M T) hsubN hcard (by rw [Finset.coe_insert]; exact hanti) ?_
  have hMle : M ≤ (insert M T).sup id := Finset.le_sup (f := id) (Finset.mem_insert_self M T)
  refine ⟨flat_sup W α _ fun B hB => (hN.1 B (hsubN hB)).1,
    fun h => (hN.1 M hM).2.1 (le_bot_iff.mp (h ▸ hMle)), ?_⟩
  have main : ∀ E₁ E₂ : Submodule ℂ (Module.Dual ℂ V), E₁ ⊔ E₂ = (insert M T).sup id →
      E₁ ⊓ E₂ = ⊥ → (∀ β ∈ roots W α, β ∈ (insert M T).sup id → β ∈ E₁ ∨ β ∈ E₂) →
        M ≤ E₁ → E₂ = ⊥ := by
    intro E₁ E₂ h1 h2 h3 hME
    have hsplit : ∀ B ∈ T, B ≤ E₁ ∨ B ≤ E₂ := fun B hB =>
      irred_split W α (hN.1 B (hTN hB)) h2 fun β hβ hβB => h3 β hβ
        ((Finset.le_sup (f := id) (Finset.mem_insert_of_mem hB) : B ≤ _) hβB)
    by_cases hall : ∀ B ∈ T, B ≤ E₁
    · have : (insert M T).sup id ≤ E₁ := by
        refine Finset.sup_le fun B hB => ?_
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hME
        · exact hall B hB
      rw [← h1] at this
      rw [← h2]
      exact (inf_eq_right.mpr (le_sup_right.trans this)).symm
    · exfalso
      push Not at hall
      obtain ⟨B0, hB0, hB0E⟩ := hall
      have hss : T.filter (· ≤ E₁) ⊂ T := by
        refine Finset.filter_ssubset.mpr ⟨B0, hB0, hB0E⟩
      have h4 := ih _ hss (fun h => hMT (Finset.filter_subset _ _ h))
        ((Finset.filter_subset _ _).trans hTN) (hanti.subset (Set.insert_subset_insert
          (Finset.coe_subset.mpr (Finset.filter_subset _ _))))
      apply hne
      rw [Submodule.eq_bot_iff]
      rintro y ⟨hyM, hyT⟩
      have h5 : T.sup id ≤ (T.filter (· ≤ E₁)).sup id ⊔ E₂ := by
        refine Finset.sup_le fun B hB => ?_
        rcases hsplit B hB with h | h
        · exact le_sup_of_le_left (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hB, h⟩))
        · exact le_sup_of_le_right h
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp (h5 hyT)
      have h6 : (T.filter (· ≤ E₁)).sup id ≤ E₁ :=
        Finset.sup_le fun B hB => (Finset.mem_filter.mp hB).2
      have h7 : y2 ∈ E₁ ⊓ E₂ := ⟨by
        have := E₁.sub_mem (hME hyM) (h6 hy1)
        rwa [add_sub_cancel_left] at this, hy2⟩
      rw [h2, Submodule.mem_bot] at h7
      rw [h7, add_zero] at hyM ⊢
      have : y1 ∈ M ⊓ (T.filter (· ≤ E₁)).sup id := ⟨hyM, hy1⟩
      rwa [h4, Submodule.mem_bot] at this
  intro E₁ E₂ h1 h2 h3
  rcases irred_split W α (hN.1 M hM) h2 fun β hβ hβB => h3 β hβ (hMle hβB) with h | h
  · right; exact main E₁ E₂ h1 h2 h3 h
  · left
    exact main E₂ E₁ (by rw [sup_comm]; exact h1) (by rw [inf_comm]; exact h2)
      (fun β hβ h' => (h3 β hβ h').symm) h

/-- The members of `N` containing a nonzero form are a chain. -/
theorem nested_chain (hN : IsNested W α N) {x : Module.Dual ℂ V} (hx : x ≠ 0)
    {C D : Submodule ℂ (Module.Dual ℂ V)} (hC : C ∈ N) (hD : D ∈ N) (hxC : x ∈ C) (hxD : x ∈ D) :
    C ≤ D ∨ D ≤ C := by
  classical
  by_contra h
  push Not at h
  have := anti_disjoint hN {D} C hC (by rw [Finset.mem_singleton]; rintro rfl; exact h.1 le_rfl)
    (Finset.singleton_subset_iff.mpr hD) (by
      rw [Finset.coe_singleton]
      intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact h.1
      · exact h.2
      · exact absurd rfl hab)
  rw [Finset.sup_singleton, id] at this
  have h2 : x ∈ C ⊓ D := ⟨hxC, hxD⟩
  rw [this, Submodule.mem_bot] at h2
  exact hx h2

/-- `B` is contained in no other member of `T`. -/
def IsMx (T : Finset (Submodule ℂ (Module.Dual ℂ V))) (B : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  ∀ C ∈ T, B ≤ C → C ≤ B

open Classical in
/-- The maximal members of a finite set of subspaces. -/
def maxs (T : Finset (Submodule ℂ (Module.Dual ℂ V))) : Finset (Submodule ℂ (Module.Dual ℂ V)) :=
  T.filter fun B => IsMx T B

theorem mem_maxs {T : Finset (Submodule ℂ (Module.Dual ℂ V))} {B} :
    B ∈ maxs T ↔ B ∈ T ∧ ∀ C ∈ T, B ≤ C → C ≤ B := by
  classical
  unfold maxs
  rw [Finset.mem_filter]; rfl

theorem maxs_sub (T : Finset (Submodule ℂ (Module.Dual ℂ V))) : maxs T ⊆ T :=
  fun _ h => (mem_maxs.mp h).1

theorem maxs_anti (T : Finset (Submodule ℂ (Module.Dual ℂ V))) :
    IsAntichain (· ≤ ·) (maxs T : Set (Submodule ℂ (Module.Dual ℂ V))) := by
  classical
  intro a ha b hb hab hle
  exact hab (le_antisymm hle ((mem_maxs.mp ha).2 b (maxs_sub T hb) hle))

theorem le_maxs (T : Finset (Submodule ℂ (Module.Dual ℂ V))) {B} (hB : B ∈ T) :
    ∃ M ∈ maxs T, B ≤ M := by
  classical
  obtain ⟨M, hM, h⟩ := T.exists_le_maximal hB
  exact ⟨M, mem_maxs.mpr ⟨h.1, fun C hC hle => h.2 hC hle⟩, hM⟩

/-- In the span of an antichain, every root lies in one of the members. -/
theorem root_mem (hN : IsNested W α N) (h0 : ∀ β ∈ roots W α, β ≠ 0)
    (T : Finset (Submodule ℂ (Module.Dual ℂ V))) (hTN : T ⊆ N)
    (hanti : IsAntichain (· ≤ ·) (T : Set (Submodule ℂ (Module.Dual ℂ V))))
    (x : Module.Dual ℂ V) (hx : x ∈ roots W α) (hxT : x ∈ T.sup id) : ∃ B ∈ T, x ∈ B := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  rcases Nat.lt_or_ge T.card 2 with hc | hc
  · rcases T.eq_empty_or_nonempty with rfl | hne
    · exact absurd (by simpa using hxT) (h0 x hx)
    · obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp (by have := hne.card_pos; omega : T.card = 1)
      exact ⟨B, Finset.mem_singleton_self B, by simpa using hxT⟩
  · have h1 := hN.2 T hTN hc hanti
    have hflat := flat_sup W α T fun B hB => (hN.1 B (hTN hB)).1
    have hbot : T.sup id ≠ ⊥ := fun h => h0 x hx (by rw [h] at hxT; simpa using hxT)
    unfold IsIrredFlat at h1
    push Not at h1
    obtain ⟨K₁, K₂, e1, e2, e3, n1, n2⟩ := h1 hflat hbot
    have hsplit : ∀ B ∈ T, B ≤ K₁ ∨ B ≤ K₂ := fun B hB =>
      irred_split W α (hN.1 B (hTN hB)) e2 fun β hβ hβB => e3 β hβ
        ((Finset.le_sup (f := id) hB : B ≤ _) hβB)
    have main : ∀ K₁ K₂ : Submodule ℂ (Module.Dual ℂ V), K₁ ⊔ K₂ = T.sup id → K₁ ⊓ K₂ = ⊥ →
        K₂ ≠ ⊥ → (∀ B ∈ T, B ≤ K₁ ∨ B ≤ K₂) → x ∈ K₁ → ∃ B ∈ T, x ∈ B := by
      intro K₁ K₂ e1 e2 n2 hsplit hxK
      have hss : T.filter (· ≤ K₁) ⊂ T := by
        rw [Finset.filter_ssubset]
        by_contra hcon
        push Not at hcon
        have : T.sup id ≤ K₁ := Finset.sup_le hcon
        rw [← e1] at this
        exact n2 (by rw [← e2]; exact (inf_eq_right.mpr (le_sup_right.trans this)).symm)
      have h5 : T.sup id ≤ (T.filter (· ≤ K₁)).sup id ⊔ K₂ := by
        refine Finset.sup_le fun B hB => ?_
        rcases hsplit B hB with h | h
        · exact le_sup_of_le_left (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hB, h⟩))
        · exact le_sup_of_le_right h
      obtain ⟨y1, hy1, y2, hy2, e⟩ := Submodule.mem_sup.mp (h5 hxT)
      have h6 : (T.filter (· ≤ K₁)).sup id ≤ K₁ :=
        Finset.sup_le fun B hB => (Finset.mem_filter.mp hB).2
      have h7 : y2 ∈ K₁ ⊓ K₂ := ⟨by
        have := K₁.sub_mem hxK (h6 hy1)
        rwa [← e, add_sub_cancel_left] at this, hy2⟩
      rw [e2, Submodule.mem_bot] at h7
      rw [h7, add_zero] at e
      obtain ⟨B, hB, hxB⟩ := ih _ hss ((Finset.filter_subset _ _).trans hTN)
        (hanti.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))) (e ▸ hy1)
      exact ⟨B, Finset.filter_subset _ _ hB, hxB⟩
    rcases e3 x hx hxT with h | h
    · exact main K₁ K₂ e1 e2 n2 hsplit h
    · exact main K₂ K₁ (by rw [sup_comm]; exact e1) (by rw [inf_comm]; exact e2) n1
        (fun B hB => (hsplit B hB).symm) h

variable {b : Submodule ℂ (Module.Dual ℂ V) → Module.Dual ℂ V}

theorem adapted_core (hN : IsNested W α N) (hb : IsAdapted W α N b)
    (T : Finset (Submodule ℂ (Module.Dual ℂ V))) (hTN : T ⊆ N)
    (hanti : IsAntichain (· ≤ ·) (T : Set (Submodule ℂ (Module.Dual ℂ V))))
    (M : Submodule ℂ (Module.Dual ℂ V)) (hM : M ∈ T) (x : Module.Dual ℂ V) (hxM : x ∈ M)
    (hx : x ∈ Submodule.span ℂ {y | ∃ C ∈ N, (∃ M' ∈ T, C ≤ M') ∧ y = b C}) :
    x ∈ Submodule.span ℂ {y | ∃ C ∈ N, C ≤ M ∧ y = b C} := by
  classical
  have h1 : Submodule.span ℂ {y | ∃ C ∈ N, (∃ M' ∈ T, C ≤ M') ∧ y = b C} ≤
      Submodule.span ℂ {y | ∃ C ∈ N, C ≤ M ∧ y = b C} ⊔ (T.erase M).sup id := by
    rw [Submodule.span_le]
    rintro y ⟨C, hC, ⟨M', hM', hle⟩, rfl⟩
    by_cases h : M' = M
    · subst h
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨C, hC, hle, rfl⟩)
    · refine Submodule.mem_sup_right ?_
      exact (Finset.le_sup (f := id) (Finset.mem_erase.mpr ⟨h, hM'⟩) : M' ≤ _)
        (hle (hb.1 C hC).2.1)
  have h2 : Submodule.span ℂ {y | ∃ C ∈ N, C ≤ M ∧ y = b C} ≤ M := by
    rw [Submodule.span_le]
    rintro y ⟨C, hC, hle, rfl⟩
    exact hle (hb.1 C hC).2.1
  obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.mp (h1 hx)
  have h3 := anti_disjoint hN (T.erase M) M (hTN hM) (Finset.notMem_erase M T)
    ((Finset.erase_subset _ _).trans hTN) (by
      rw [← Finset.coe_insert, Finset.insert_erase hM]; exact hanti)
  have h4 : x2 ∈ M ⊓ (T.erase M).sup id := ⟨by
    have := M.sub_mem hxM (h2 hx1)
    rwa [add_sub_cancel_left] at this, hx2⟩
  rw [h3, Submodule.mem_bot] at h4
  rw [h4, add_zero]; exact hx1

open Classical in
/-- Every member of `N` is spanned by the `b_C` with `C ⊆ B`. -/
theorem adapted_span (hN : IsNested W α N) (hb : IsAdapted W α N b) (n : ℕ) :
    ∀ M ∈ N, (N.filter fun C => M < C).card ≤ n → ∀ x ∈ M,
      x ∈ Submodule.span ℂ {y | ∃ C ∈ N, C ≤ M ∧ y = b C} := by
  classical
  have hmax : ∀ M ∈ N, (∀ C ∈ N, ¬ M < C) → ∀ x ∈ M,
      x ∈ Submodule.span ℂ {y | ∃ C ∈ N, C ≤ M ∧ y = b C} := by
    intro M hM hm x hx
    refine adapted_core hN hb (maxs N) (maxs_sub N) (maxs_anti N) M (mem_maxs.mpr
      ⟨hM, fun C hC hle => ?_⟩) x hx ?_
    · by_contra h
      exact hm C hC (lt_of_le_not_ge hle h)
    · have h1 : x ∈ Submodule.span ℂ (roots W α) := by
        have h2 : IsFlat W α M := (hN.1 M hM).1
        unfold IsFlat at h2
        rw [← h2] at hx
        exact Submodule.span_mono Set.inter_subset_left hx
      rw [← hb.2.2] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨C, rfl⟩
      exact ⟨C, C.2, le_maxs N C.2, rfl⟩
  induction n with
  | zero =>
    intro M hM hc
    refine hmax M hM fun C hC hlt => ?_
    have := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    exact Finset.notMem_empty C (this ▸ Finset.mem_filter.mpr ⟨hC, hlt⟩)
  | succ n ih =>
    intro M hM hc x hx
    by_cases hm : ∀ C ∈ N, ¬ M < C
    · exact hmax M hM hm x hx
    push Not at hm
    obtain ⟨C0, hC0, hlt0⟩ := hm
    obtain ⟨M', -, hmin⟩ := (N.filter fun C => M < C).exists_le_minimal
      (Finset.mem_filter.mpr ⟨hC0, hlt0⟩)
    obtain ⟨hM', hMM'⟩ := Finset.mem_filter.mp hmin.1
    have hcard : (N.filter fun C => M' < C).card ≤ n := by
      have : (N.filter fun C => M' < C) ⊂ N.filter fun C => M < C := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨M', hmin.1, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
        · intro C hC
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hC
          exact Finset.mem_filter.mpr ⟨h1, hMM'.trans h2⟩
      have := Finset.card_lt_card this
      omega
    have hspan := ih M' hM' hcard
    set T := maxs (N.filter fun C => C < M') with hT
    have hTN : T ⊆ N := (maxs_sub _).trans (Finset.filter_subset _ _)
    have hTlt : ∀ B ∈ T, B < M' := fun B hB => (Finset.mem_filter.mp (maxs_sub _ hB)).2
    have hMT : M ∈ T := by
      refine mem_maxs.mpr ⟨Finset.mem_filter.mpr ⟨hM, hMM'⟩, fun C hC hle => ?_⟩
      by_contra h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hC
      exact absurd (hmin.2 (Finset.mem_filter.mpr ⟨h1, lt_of_le_not_ge hle h⟩) h2.le)
        (not_le_of_gt h2)
    have hsup : T.sup id ≤ M' := Finset.sup_le fun B hB => (hTlt B hB).le
    have hnot : ¬ M' ≤ T.sup id := by
      intro h
      have he : T.sup id = M' := le_antisymm hsup h
      rcases Nat.lt_or_ge T.card 2 with hc2 | hc2
      · obtain ⟨B, hB⟩ := Finset.card_eq_one.mp
          (by have := Finset.card_pos.mpr ⟨M, hMT⟩; omega : T.card = 1)
        rw [hB, Finset.sup_singleton, id] at he
        have := hTlt B (by rw [hB]; exact Finset.mem_singleton_self B)
        exact absurd he this.ne
      · exact hN.2 T hTN hc2 (maxs_anti _) (he ▸ hN.1 M' hM')
    refine adapted_core hN hb T hTN (maxs_anti _) M hMT x hx ?_
    have h1 : {y | ∃ C ∈ N, C ≤ M' ∧ y = b C} ⊆
        insert (b M') {y | ∃ C ∈ N, (∃ B ∈ T, C ≤ B) ∧ y = b C} := by
      rintro y ⟨C, hC, hle, rfl⟩
      rcases hle.eq_or_lt with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨C, hC, le_maxs _ (Finset.mem_filter.mpr ⟨hC, hlt⟩), rfl⟩
    have h3 : Submodule.span ℂ {y | ∃ C ∈ N, (∃ B ∈ T, C ≤ B) ∧ y = b C} ≤ T.sup id := by
      rw [Submodule.span_le]
      rintro y ⟨C, hC, ⟨B, hB, hle⟩, rfl⟩
      exact (Finset.le_sup (f := id) hB : B ≤ _) (hle (hb.1 C hC).2.1)
    obtain ⟨a, z, hz, e⟩ := Submodule.mem_span_insert.mp
      (Submodule.span_mono h1 (hspan x (hMM'.le hx)))
    have hbM : a • b M' ∈ T.sup id := by
      have h4 := (T.sup id).sub_mem ((Finset.le_sup (f := id) hMT : M ≤ _) hx) (h3 hz)
      rwa [e, add_sub_cancel_right] at h4
    have ha : a = 0 := by
      by_contra ha
      apply hnot
      have h4 : b M' ∈ T.sup id := by
        have := (T.sup id).smul_mem a⁻¹ hbM
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
      intro y hy
      have h5 := Submodule.span_mono h1 (hspan y hy)
      have h6 : Submodule.span ℂ (insert (b M') {y | ∃ C ∈ N, (∃ B ∈ T, C ≤ B) ∧ y = b C}) ≤
          T.sup id := by
        rw [Submodule.span_le]
        rintro _ (rfl | hy)
        · exact h4
        · exact h3 (Submodule.subset_span hy)
      exact h6 h5
    rw [e, ha, zero_smul, zero_add]
    exact hz

/-- Every root lies in a least member of `N`. -/
theorem exists_least (hN : IsNested W α N) (hb : IsAdapted W α N b)
    (h0 : ∀ β ∈ roots W α, β ≠ 0) (x : Module.Dual ℂ V) (hx : x ∈ roots W α) :
    ∃ B ∈ N, x ∈ B ∧ ∀ C ∈ N, x ∈ C → B ≤ C := by
  classical
  have h1 : x ∈ (maxs N).sup id := by
    have h2 : Submodule.span ℂ (roots W α) ≤ (maxs N).sup id := by
      rw [← hb.2.2, Submodule.span_le]
      rintro _ ⟨C, rfl⟩
      obtain ⟨M, hM, hle⟩ := le_maxs N C.2
      exact (Finset.le_sup (f := id) hM : M ≤ _) (hle (hb.1 C C.2).2.1)
    exact h2 (Submodule.subset_span hx)
  obtain ⟨B0, hB0, hxB0⟩ := root_mem hN h0 _ (maxs_sub N) (maxs_anti N) x hx h1
  obtain ⟨B, -, hmin⟩ := (N.filter fun C => x ∈ C).exists_le_minimal
    (Finset.mem_filter.mpr ⟨maxs_sub N hB0, hxB0⟩)
  obtain ⟨hB, hxB⟩ := Finset.mem_filter.mp hmin.1
  refine ⟨B, hB, hxB, fun C hC hxC => ?_⟩
  rcases nested_chain hN (h0 x hx) hB hC hxB hxC with h | h
  · exact h
  · exact hmin.2 (Finset.mem_filter.mpr ⟨hC, hxC⟩) h

end Comb

section Chart
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-! ### Local coordinates on the charts -/

/-- On a finite partially ordered set, `y_j = ∏_{i ≥ j} u_i` can be solved for `u`. -/
theorem exists_prod {J K : Type} [Fintype J] [PartialOrder J] [Field K]
    [DecidableRel (α := J) (· ≤ ·)] (y : J → K) (hy : ∀ j, y j ≠ 0) :
    ∃ u : J → K, ∀ j, y j = ∏ i ∈ Finset.univ.filter (j ≤ ·), u i := by
  classical
  have wf : WellFounded (fun a b : J => b < a) := wellFounded_gt
  let u : J → K := wf.fix fun j ih =>
    y j / ∏ i ∈ (Finset.univ.filter (j < ·)).attach, ih i.1 (Finset.mem_filter.mp i.2).2
  have hu : ∀ j, u j = y j / ∏ i ∈ Finset.univ.filter (j < ·), u i := by
    intro j
    change wf.fix _ j = _
    rw [WellFounded.fix_eq]
    congr 1
    exact Finset.prod_attach (Finset.univ.filter (j < ·)) u
  have hne : ∀ j, u j ≠ 0 := by
    intro j
    induction j using wf.induction with
    | h j ih =>
      rw [hu]
      exact div_ne_zero (hy j) (Finset.prod_ne_zero_iff.mpr fun i hi =>
        ih i (Finset.mem_filter.mp hi).2)
  refine ⟨u, fun j => ?_⟩
  have h1 : Finset.univ.filter (j ≤ ·) = insert j (Finset.univ.filter (j < ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
    exact or_congr_left eq_comm
  rw [h1, Finset.prod_insert (by simp), hu]
  rw [div_mul_cancel₀]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hne i

/-- `n` rational functions through which all linear forms can be expressed are algebraically
independent, if `n = dim V`. -/
theorem aeval_inj {J : Type} [Finite J] (e : Module.Basis J ℂ (Module.Dual ℂ V)) (U : J → RatFun V)
    (h : ∀ β : Module.Dual ℂ V, ∃ p : MvPolynomial J ℂ, lin β = MvPolynomial.aeval U p) :
    Function.Injective (MvPolynomial.aeval U : MvPolynomial J ℂ →ₐ[ℂ] RatFun V) := by
  have hmem : ∀ p, MvPolynomial.aeval U p ∈ Algebra.adjoin ℂ (Set.range U) := fun p => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range U)) (RatFun V) := by
    refine ⟨fun x => ?_⟩
    induction x using ratFun_ind with
    | hc r =>
      exact isAlgebraic_algebraMap
        (⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ r⟩ : Algebra.adjoin ℂ (Set.range U))
    | hl β =>
      obtain ⟨p, hp⟩ := h β
      exact isAlgebraic_algebraMap
        (⟨lin β, by rw [hp]; exact hmem p⟩ : Algebra.adjoin ℂ (Set.range U))
    | hadd a b ha hb => exact ha.add hb
    | hmul a b ha hb => exact ha.mul hb
    | hinv a ha => exact ha.inv
  have hind : AlgebraicIndependent ℂ (fun j => (lin (e j) : RatFun V)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have : (MvPolynomial.aeval (fun j => (lin (e j) : RatFun V)) : MvPolynomial J ℂ →ₐ[ℂ] _) =
        (IsScalarTower.toAlgHom ℂ (Coord V) (RatFun V)).comp
          (SymmetricAlgebra.equivMvPolynomial e).symm.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
      change _ = algebraMap (Coord V) (RatFun V) ((SymmetricAlgebra.equivMvPolynomial e).symm _)
      rw [SymmetricAlgebra.equivMvPolynomial_symm_X, lin_eq]
    rw [this]
    exact (IsFractionRing.injective (Coord V) (RatFun V)).comp
      (SymmetricAlgebra.equivMvPolynomial e).symm.injective
  have hle := hind.cardinalMk_le_trdeg
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ U hle
  exact algebraicIndependent_iff_injective_aeval.mp this.1

/-- The local ring at a prime `q` of `A`, as a subalgebra of `ℂ(V)`. -/
def locAlg (A : Subalgebra ℂ (RatFun V)) (q : Ideal A) [hq : q.IsPrime] :
    Subalgebra ℂ (RatFun V) where
  carrier := localRing A q
  mul_mem' := by
    rintro _ _ ⟨a, t, ht, rfl⟩ ⟨a', t', ht', rfl⟩
    exact ⟨a * a', t * t', fun h => (hq.mem_or_mem h).elim ht ht', by
      simp [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, t, ht, rfl⟩ ⟨a', t', ht', rfl⟩
    have h1 : (t : RatFun V) ≠ 0 := fun h => ht (by
      rw [show t = 0 from Subtype.ext h]; exact q.zero_mem)
    have h2 : (t' : RatFun V) ≠ 0 := fun h => ht' (by
      rw [show t' = 0 from Subtype.ext h]; exact q.zero_mem)
    exact ⟨a * t' + t * a', t * t', fun h => (hq.mem_or_mem h).elim ht ht', by
      rw [div_add_div _ _ h1 h2]; simp⟩
  algebraMap_mem' r := ⟨algebraMap ℂ A r, 1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h), by
    simp⟩

theorem mem_locAlg (A : Subalgebra ℂ (RatFun V)) (q : Ideal A) [hq : q.IsPrime] (f : RatFun V) :
    f ∈ locAlg A q ↔ f ∈ localRing A q := Iff.rfl

theorem le_locAlg (A : Subalgebra ℂ (RatFun V)) (q : Ideal A) [hq : q.IsPrime] : A ≤ locAlg A q :=
  fun a ha => ⟨⟨a, ha⟩, 1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h), by simp⟩

theorem inv_mem_locAlg (A : Subalgebra ℂ (RatFun V)) (q : Ideal A) [hq : q.IsPrime] (t : A)
    (ht : t ∉ q) : (t : RatFun V)⁻¹ ∈ locAlg A q := ⟨1, t, ht, by simp⟩

variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

/-- Local structure of the pair `(X, D)`: `R` contains the linear forms and elements `h_j`, each of
which is a unit or a prime element, pairwise not dividing each other; every form `α_s` is a unit
times a product of some of the `h_j`, and every `h_j` divides some `α_s`. -/
def IsSNC (R : Subalgebra ℂ (RatFun V)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (h : J → RatFun V), (∀ j, h j ∈ R) ∧ (∀ j, h j ≠ 0) ∧
    (∀ j, (h j)⁻¹ ∈ R ∨ ((∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x * y = h j * z →
      (∃ x' ∈ R, x = h j * x') ∨ ∃ y' ∈ R, y = h j * y') ∧
        ∀ i, i ≠ j → ¬ ∃ z ∈ R, h i = h j * z)) ∧
    (∀ β ∈ roots W α, ∃ (T : Finset J) (p : RatFun V), p ∈ R ∧ p⁻¹ ∈ R ∧ p ≠ 0 ∧
      lin β = p * ∏ i ∈ T, h i) ∧
    (∀ j, ∃ β ∈ roots W α, ∃ z ∈ R, lin β = h j * z) ∧ ∀ β : Module.Dual ℂ V, lin β ∈ R

variable {W α}

open Classical in
theorem chart_snc (h0 : ∀ β ∈ roots W α, β ≠ 0) (N : Finset (Submodule ℂ (Module.Dual ℂ V)))
    (b : Submodule ℂ (Module.Dual ℂ V) → Module.Dual ℂ V) (hN : IsNested W α N)
    (hb : IsAdapted W α N b) (S : Subalgebra ℂ (RatFun V)) (hS : S = chartRing W α N b)
    (q : Ideal S) [hq : q.IsPrime] : IsSNC W α (locAlg S q) := by
  have hb0 : ∀ B ∈ N, lin (b B) ≠ (0 : RatFun V) := fun B hB => lin_ne_zero (h0 _ (hb.1 B hB).1)
  -- generators
  have g1 : ∀ β : Module.Dual ℂ V, lin β ∈ S := fun β => by
    rw [hS]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨β, rfl⟩))
  have g2 : ∀ B ∈ N, ∀ C ∈ N, C ≤ B → lin (b C) / lin (b B) ∈ S := fun B hB C hC h => by
    rw [hS]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨B, hB, C, hC, h, rfl⟩))
  have g3 : ∀ x ∈ roots W α, ∀ B ∈ N, x ∈ B → (∀ C ∈ N, x ∈ C → B ≤ C) →
      lin (b B) / lin x ∈ S := fun x hx B hB h h' => by
    rw [hS]; exact Algebra.subset_adjoin (Or.inr ⟨x, hx, B, hB, h, h', rfl⟩)
  -- coordinates
  obtain ⟨u, hu⟩ := exists_prod (J := N) (K := RatFun V) (fun B => lin (b B))
    (fun B => hb0 B B.2)
  have hu0 : ∀ C, u C ≠ 0 := by
    intro C h
    apply hb0 C C.2
    rw [hu C]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩) h
  have huS : ∀ C, u C ∈ S := by
    intro C
    by_cases hmax : ∀ D : N, ¬ C < D
    · have : lin (b C) = u C := by
        rw [hu C, Finset.prod_eq_single C]
        · intro D hD hne
          exact absurd (lt_of_le_of_ne (Finset.mem_filter.mp hD).2 hne.symm) (hmax D)
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩) h
      rw [← this]; exact g1 _
    · push Not at hmax
      obtain ⟨D0, hD0⟩ := hmax
      obtain ⟨D, -, hmin⟩ := (Finset.univ.filter fun D : N => C < D).exists_le_minimal
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0⟩)
      have hCD : C < D := (Finset.mem_filter.mp hmin.1).2
      have hfil : Finset.univ.filter (fun E : N => C ≤ E) =
          insert C (Finset.univ.filter fun E : N => D ≤ E) := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          rcases h.eq_or_lt with h | h
          · exact Or.inl h.symm
          · right
            have hbC := (hb.1 C C.2).2.1
            rcases nested_chain hN (h0 _ (hb.1 C C.2).1) D.2 E.2 (hCD.le hbC) (h.le hbC) with h1 | h1
            · exact h1
            · exact hmin.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) h1
        · rintro (rfl | h)
          · exact le_rfl
          · exact hCD.le.trans h
      have h1 : lin (b C) = u C * lin (b D) := by
        rw [hu C, hu D, hfil, Finset.prod_insert]
        intro h
        exact absurd (Finset.mem_filter.mp h).2 (not_le_of_gt hCD)
      have h2 : u C = lin (b C) / lin (b D) := by
        rw [h1, mul_div_cancel_right₀ _ (hb0 D D.2)]
      rw [h2]
      exact g2 D D.2 C C.2 hCD.le
  -- the basis of `V^*` and the coordinates
  let e := Module.Basis.sumExtend hb.2.1
  let U : N ⊕ Module.Basis.sumExtendIndex hb.2.1 → RatFun V :=
    Sum.elim u fun k => lin (e (Sum.inr k))
  have hfin : Finite (N ⊕ Module.Basis.sumExtendIndex hb.2.1) := Module.Finite.finite_basis e
  have hUS : ∀ j, U j ∈ S := by
    rintro (C | k)
    · exact huS C
    · exact g1 _
  let Φ : MvPolynomial (N ⊕ Module.Basis.sumExtendIndex hb.2.1) ℂ →ₐ[ℂ] RatFun V :=
    MvPolynomial.aeval U
  have hΦX : ∀ C : N, Φ (MvPolynomial.X (Sum.inl C)) = u C := fun C => by
    simp only [Φ, MvPolynomial.aeval_X]; rfl
  have hΦS : ∀ p, Φ p ∈ S := by
    intro p
    have h1 : Φ p ∈ Algebra.adjoin ℂ (Set.range U) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hUS j) h1
  have hlin : ∀ β : Module.Dual ℂ V, ∃ p, lin β = Φ p := by
    intro β
    have hβ : β ∈ Submodule.span ℂ (Set.range e) := by rw [e.span_eq]; trivial
    induction hβ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rcases j with C | k
      · refine ⟨∏ i ∈ Finset.univ.filter (C ≤ ·), MvPolynomial.X (Sum.inl i), ?_⟩
        rw [map_prod, sumExtend_inl, hu C]
        exact Finset.prod_congr rfl fun i _ => (hΦX i).symm
      · exact ⟨MvPolynomial.X (Sum.inr k), by simp only [Φ, MvPolynomial.aeval_X]; rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨p', hp'⟩ := hy
      exact ⟨p + p', by rw [map_add, map_add, hp, hp']⟩
    | smul r x _ hx =>
      obtain ⟨p, hp⟩ := hx
      exact ⟨r • p, by rw [map_smul, map_smul, hp]⟩
  have hinj : Function.Injective Φ := aeval_inj e U hlin
  -- ratios
  have hratio : ∀ B C : N, C ≤ B → ∃ p, lin (b C) = lin (b B) * Φ p := by
    intro B C hle
    refine ⟨∏ i ∈ (Finset.univ.filter (C ≤ ·)) \ (Finset.univ.filter (B ≤ ·)),
      MvPolynomial.X (Sum.inl i), ?_⟩
    rw [map_prod, hu C, hu B, mul_comm]
    rw [Finset.prod_congr rfl fun i _ => hΦX i]
    refine (Finset.prod_sdiff fun i hi => ?_).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans (Finset.mem_filter.mp hi).2⟩
  have hroot : ∀ x, ∀ B : N, x ∈ (B : Submodule ℂ (Module.Dual ℂ V)) →
      ∃ p, lin x = lin (b B) * Φ p := by
    intro x B hxB
    have h1 := adapted_span hN hb _ B B.2 le_rfl x hxB
    clear hxB
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C, hC, hle, rfl⟩ := hx
      exact hratio B ⟨C, hC⟩ hle
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨p', hp'⟩ := hy
      exact ⟨p + p', by rw [map_add, map_add, hp, hp', mul_add]⟩
    | smul r x _ hx =>
      obtain ⟨p, hp⟩ := hx
      exact ⟨r • p, by rw [map_smul, map_smul, hp, mul_smul_comm]⟩
  -- fractions
  have hfrac : ∀ f ∈ S, ∃ a t, Φ t ≠ 0 ∧ (Φ t)⁻¹ ∈ S ∧ f = Φ a / Φ t := by
    intro f hf
    rw [hS] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with (⟨β, rfl⟩ | ⟨B, hB, C, hC, hle, rfl⟩) | ⟨x, hx, B, hB, hxB, hleast, rfl⟩
      · obtain ⟨p, hp⟩ := hlin β
        exact ⟨p, 1, by simp, by simp, by simp [hp]⟩
      · obtain ⟨p, hp⟩ := hratio ⟨B, hB⟩ ⟨C, hC⟩ hle
        exact ⟨p, 1, by simp, by simp, by
          rw [map_one, div_one, hp, mul_div_cancel_left₀ _ (hb0 B hB)]⟩
      · obtain ⟨p, hp⟩ := hroot x ⟨B, hB⟩ hxB
        have hx0 : lin x ≠ (0 : RatFun V) := lin_ne_zero (h0 x hx)
        have hp0 : Φ p ≠ 0 := by
          intro h; rw [h, mul_zero] at hp; exact hx0 hp
        have e1 : lin (b B) / lin x = (Φ p)⁻¹ := by
          rw [hp]
          have := hb0 B hB
          field_simp
        refine ⟨1, p, hp0, ?_, by rw [e1, map_one, one_div]⟩
        rw [← e1]; exact g3 x hx B hB hxB hleast
    | algebraMap r => exact ⟨algebraMap ℂ _ r, 1, by simp, by simp, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, t, h1, h2, rfl⟩ := hf
      obtain ⟨a', t', h1', h2', rfl⟩ := hg
      exact ⟨a * t' + t * a', t * t', by rw [map_mul]; exact mul_ne_zero h1 h1', by
        rw [map_mul, mul_inv]; exact mul_mem h2 h2', by
        rw [div_add_div _ _ h1 h1']; simp only [map_add, map_mul]⟩
    | mul f g _ _ hf hg =>
      obtain ⟨a, t, h1, h2, rfl⟩ := hf
      obtain ⟨a', t', h1', h2', rfl⟩ := hg
      exact ⟨a * a', t * t', by rw [map_mul]; exact mul_ne_zero h1 h1', by
        rw [map_mul, mul_inv]; exact mul_mem h2 h2', by
        rw [div_mul_div_comm]; simp only [map_mul]⟩
  have hSn0 : ∀ t : S, t ∉ q → (t : RatFun V) ≠ 0 := fun t ht h => ht (by
    rw [show t = 0 from Subtype.ext h]; exact q.zero_mem)
  -- fractions in the local ring
  have hloc : ∀ f ∈ locAlg S q, ∃ a t, (⟨Φ t, hΦS t⟩ : S) ∉ q ∧ f = Φ a / Φ t := by
    rintro f ⟨x, y, hy, rfl⟩
    obtain ⟨a, t, h1, h2, e1⟩ := hfrac x x.2
    obtain ⟨a', t', h1', h2', e2⟩ := hfrac y y.2
    refine ⟨a * t', a' * t, ?_, ?_⟩
    · intro h
      apply hy
      have : y = (⟨(Φ t')⁻¹, h2'⟩ * ⟨(Φ t)⁻¹, h2⟩ : S) * ⟨Φ (a' * t), hΦS _⟩ := by
        apply Subtype.ext
        change (y : RatFun V) = (Φ t')⁻¹ * (Φ t)⁻¹ * Φ (a' * t)
        rw [e2, map_mul]
        field_simp
      rw [this]
      exact q.mul_mem_left _ h
    · rw [e1, e2, div_div_div_eq, map_mul, map_mul, mul_comm (Φ t)]
  have hSloc : S ≤ locAlg S q := le_locAlg S q
  refine ⟨N, inferInstance, u, fun j => hSloc (huS j), hu0, ?_, ?_, ?_, fun β => hSloc (g1 β)⟩
  · intro C
    by_cases hC : (⟨u C, huS C⟩ : S) ∈ q
    · right
      have hdvd : ∀ t, (⟨Φ t, hΦS t⟩ : S) ∉ q → ¬ MvPolynomial.X (Sum.inl C) ∣ t := by
        rintro _ ht ⟨r, rfl⟩
        apply ht
        have : (⟨Φ (MvPolynomial.X (Sum.inl C) * r), hΦS _⟩ : S) =
            ⟨Φ r, hΦS r⟩ * ⟨u C, huS C⟩ := by
          apply Subtype.ext
          change Φ _ = Φ r * u C
          rw [map_mul, hΦX, mul_comm]
        rw [this]
        exact q.mul_mem_left _ hC
      have hpr : Prime (MvPolynomial.X (Sum.inl C) :
          MvPolynomial (N ⊕ Module.Basis.sumExtendIndex hb.2.1) ℂ) := MvPolynomial.X_prime
      have hback : ∀ a t, (⟨Φ t, hΦS t⟩ : S) ∉ q → MvPolynomial.X (Sum.inl C) ∣ a →
          ∃ x' ∈ locAlg S q, Φ a / Φ t = u C * x' := by
        rintro _ t ht ⟨r, rfl⟩
        exact ⟨Φ r / Φ t, ⟨⟨Φ r, hΦS r⟩, ⟨Φ t, hΦS t⟩, ht, rfl⟩, by rw [map_mul, hΦX, mul_div_assoc]⟩
      constructor
      · intro x hx y hy z hz hxyz
        obtain ⟨a, t, ht, rfl⟩ := hloc x hx
        obtain ⟨a', t', ht', rfl⟩ := hloc y hy
        obtain ⟨a'', t'', ht'', rfl⟩ := hloc z hz
        have n1 : Φ t ≠ 0 := hSn0 _ ht
        have n2 : Φ t' ≠ 0 := hSn0 _ ht'
        have n3 : Φ t'' ≠ 0 := hSn0 _ ht''
        have h1 : Φ (a * a' * t'') = Φ (MvPolynomial.X (Sum.inl C) * (a'' * t * t')) := by
          simp only [map_mul, hΦX]
          field_simp at hxyz
          linear_combination hxyz
        have h2 := hinj h1
        have h3 : MvPolynomial.X (Sum.inl C) ∣ a * a' * t'' := ⟨_, h2⟩
        rcases hpr.dvd_or_dvd h3 with h3 | h3
        · rcases hpr.dvd_or_dvd h3 with h3 | h3
          · exact Or.inl (hback a t ht h3)
          · exact Or.inr (hback a' t' ht' h3)
        · exact absurd h3 (hdvd _ ht'')
      · rintro D hDC ⟨z, hz, e1⟩
        obtain ⟨a, t, ht, rfl⟩ := hloc z hz
        have n1 : Φ t ≠ 0 := hSn0 _ ht
        have h1 : Φ (MvPolynomial.X (Sum.inl D) * t) = Φ (MvPolynomial.X (Sum.inl C) * a) := by
          simp only [map_mul, hΦX]
          rw [e1]
          field_simp
        have h3 : MvPolynomial.X (Sum.inl C) ∣ MvPolynomial.X (Sum.inl D) * t := ⟨_, hinj h1⟩
        rcases hpr.dvd_or_dvd h3 with h3 | h3
        · exact hDC (Sum.inl_injective (MvPolynomial.X_dvd_X.mp h3)).symm
        · exact hdvd _ ht h3
    · left
      exact inv_mem_locAlg S q ⟨u C, huS C⟩ hC
  · intro x hx
    obtain ⟨B, hB, hxB, hleast⟩ := exists_least hN hb h0 x hx
    obtain ⟨p, hp⟩ := hroot x ⟨B, hB⟩ hxB
    have hx0 : lin x ≠ (0 : RatFun V) := lin_ne_zero (h0 x hx)
    have hp0 : Φ p ≠ 0 := by
      intro h; rw [h, mul_zero] at hp; exact hx0 hp
    have e1 : lin (b B) / lin x = (Φ p)⁻¹ := by
      rw [hp]
      have := hb0 B hB
      field_simp
    refine ⟨Finset.univ.filter ((⟨B, hB⟩ : N) ≤ ·), Φ p, hSloc (hΦS p), ?_, hp0, ?_⟩
    · rw [← e1]; exact hSloc (g3 x hx B hB hxB hleast)
    · rw [hp, mul_comm, ← hu ⟨B, hB⟩]
  · intro C
    refine ⟨b C, (hb.1 C C.2).1, ∏ i ∈ (Finset.univ.filter (C ≤ ·)).erase C, u i,
      hSloc (prod_mem fun i _ => huS i), ?_⟩
    rw [hu C]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)).symm

end Chart

section Geo
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-! ### Logarithmic vector fields -/

theorem dlog_mul (v : VF V) {f g : RatFun V} (hf : f ≠ 0) (hg : g ≠ 0) :
    v (f * g) / (f * g) = v f / f + v g / g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem dlog_prod {J : Type} (v : VF V) (h : J → RatFun V) (h0 : ∀ j, h j ≠ 0)
    (R : Subalgebra ℂ (RatFun V)) (hR : ∀ j, v (h j) / h j ∈ R) (T : Finset J) :
    v (∏ i ∈ T, h i) / ∏ i ∈ T, h i ∈ R := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, dlog_mul v (h0 a) (Finset.prod_ne_zero_iff.mpr fun i _ => h0 i)]
    exact add_mem (hR a) ih

variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

/-- For a vector field preserving the local ring `R` and the ideal of `D`, the functions
`v(α_s)/α_s` are in `R`. -/
theorem snc_log (R : Subalgebra ℂ (RatFun V)) (hR : IsSNC W α R) (v : VF V)
    (hv : ∀ x ∈ R, v x ∈ R)
    (hI : ∀ x ∈ R, (∃ n : ℕ, ∃ z ∈ R, x ^ n = disc W α * z) →
      ∃ n : ℕ, ∃ z ∈ R, v x ^ n = disc W α * z) (β : Module.Dual ℂ V) (hβ : β ∈ roots W α) :
    v (lin β) / lin β ∈ R := by
  classical
  obtain ⟨J, _, h, h1, h0, h2, h3, h4, h5⟩ := hR
  have hπR : ∏ i, h i ∈ R := prod_mem fun i _ => h1 i
  have hπ : ∃ n : ℕ, ∃ z ∈ R, (∏ i, h i) ^ n = disc W α * z := by
    have : ∀ s ∈ refl W, ∃ z ∈ R, ∏ i, h i = lin (α s) * z := by
      intro s hs
      obtain ⟨T, p, hp, hp', hp0, e⟩ := h3 (α s) ⟨s, hs, rfl⟩
      refine ⟨p⁻¹ * ∏ i ∈ Finset.univ \ T, h i, mul_mem hp' (prod_mem fun i _ => h1 i), ?_⟩
      rw [e, ← Finset.prod_sdiff (Finset.subset_univ T)]
      field_simp
    choose! z hz hz' using this
    refine ⟨(refl W).card, ∏ s ∈ refl W, z s, prod_mem hz, ?_⟩
    unfold disc
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const]
    exact Finset.prod_congr rfl hz'
  obtain ⟨n, z, hz, e⟩ := hI _ hπR hπ
  have key : ∀ j, v (h j) / h j ∈ R := by
    intro j
    rcases h2 j with hu | ⟨hp, hnd⟩
    · rw [div_eq_mul_inv]; exact mul_mem (hv _ (h1 j)) hu
    have hpow : ∀ n : ℕ, ∀ x ∈ R, (∃ z ∈ R, x ^ n = h j * z) → ∃ z ∈ R, x = h j * z := by
      intro n
      induction n with
      | zero =>
        rintro x hx ⟨z, hz, e⟩
        rw [pow_zero] at e
        exact ⟨z * x, mul_mem hz hx, by rw [← mul_assoc, ← e, one_mul]⟩
      | succ n ih =>
        rintro x hx ⟨z, hz, e⟩
        rw [pow_succ] at e
        rcases hp _ (pow_mem hx n) x hx z hz e with h | h
        · exact ih x hx h
        · exact h
    have hvπ : ∃ z ∈ R, v (∏ i, h i) = h j * z := by
      apply hpow n _ (hv _ hπR)
      obtain ⟨γ, ⟨s, hs, rfl⟩, w, hw, ew⟩ := h4 j
      refine ⟨w * (∏ t ∈ (refl W).erase s, lin (α t)) * z,
        mul_mem (mul_mem hw (prod_mem fun t _ => h5 _)) hz, ?_⟩
      rw [e]
      unfold disc
      rw [← Finset.mul_prod_erase _ _ hs, ew]
      ring
    have hprod : ∀ T : Finset J, j ∉ T → ∀ x ∈ R, (∃ z ∈ R, (∏ i ∈ T, h i) * x = h j * z) →
        ∃ z ∈ R, x = h j * z := by
      intro T
      induction T using Finset.induction_on with
      | empty => rintro _ x hx ⟨z, hz, e⟩; exact ⟨z, hz, by simpa using e⟩
      | insert a T ha ih =>
        rintro hj x hx ⟨z, hz, e⟩
        rw [Finset.prod_insert ha, mul_assoc] at e
        rcases hp _ (h1 a) _ (mul_mem (prod_mem fun i _ => h1 i) hx) z hz e with h | h
        · exact absurd h (hnd a fun h => hj (h ▸ Finset.mem_insert_self _ _))
        · exact ih (fun h => hj (Finset.mem_insert_of_mem h)) x hx h
    obtain ⟨z', hz', e'⟩ := hvπ
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Derivation.leibniz, smul_eq_mul,
      smul_eq_mul] at e'
    obtain ⟨y, hy, ey⟩ := hprod (Finset.univ.erase j) (Finset.notMem_erase _ _) (v (h j))
      (hv _ (h1 j)) ⟨z' - v (∏ i ∈ Finset.univ.erase j, h i),
        sub_mem hz' (hv _ (prod_mem fun i _ => h1 i)), by linear_combination e'⟩
    rw [ey, mul_div_cancel_left₀ _ (h0 j)]
    exact hy
  obtain ⟨T, p, hp, hp', hp0, e⟩ := h3 β hβ
  rw [e, dlog_mul v hp0 (Finset.prod_ne_zero_iff.mpr fun i _ => h0 i)]
  exact add_mem (by rw [div_eq_mul_inv]; exact mul_mem (hv _ hp) hp') (dlog_prod v h h0 R key T)

/-- A ring is the intersection of its local rings. -/
theorem mem_of_local (A : Subalgebra ℂ (RatFun V)) (f : RatFun V)
    (h : ∀ q : Ideal A, q.IsPrime → f ∈ localRing A q) : f ∈ A := by
  let D : Ideal A :=
    { carrier := {t | (t : RatFun V) * f ∈ A}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change ((a : RatFun V) + b) * f ∈ A
        rw [add_mul]; exact add_mem ha hb
      smul_mem' := by
        intro c x hx
        change ((c : RatFun V) * x) * f ∈ A
        rw [mul_assoc]; exact mul_mem c.2 hx }
  by_cases hD : D = ⊤
  · have : (1 : A) ∈ D := hD ▸ Submodule.mem_top
    change ((1 : A) : RatFun V) * f ∈ A at this
    simpa using this
  · obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal D hD
    obtain ⟨a, t, ht, e⟩ := h q hq.isPrime
    exfalso
    apply ht
    apply hle
    change (t : RatFun V) * f ∈ A
    have ht0 : (t : RatFun V) ≠ 0 := fun h => ht (by
      rw [show t = 0 from Subtype.ext h]; exact q.zero_mem)
    rw [e, mul_div_cancel₀ _ ht0]
    exact a.2

variable {W α}

theorem roots_ne (hα : HypA W α) : ∀ β ∈ roots W α, β ≠ 0 := by
  rintro _ ⟨s, hs, rfl⟩
  exact (form_of W α hα s hs).1

theorem open_snc (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hA : IsAffineOpen W α A)
    (q : Ideal A) [hq : q.IsPrime] : IsSNC W α (locAlg A q) := by
  obtain ⟨N, b, hN, hb, q', hq', e⟩ := hA.2 q hq
  have : locAlg A q = locAlg _ q' := SetLike.coe_injective e
  rw [this]
  exact chart_snc (roots_ne hα) N b hN hb _ rfl q'

theorem open_lin (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hA : IsAffineOpen W α A)
    (β : Module.Dual ℂ V) : lin β ∈ A :=
  mem_of_local A _ fun q hq => by
    obtain ⟨J, _, h, -, -, -, -, -, h5⟩ := open_snc hα A hA q
    exact h5 β

theorem loc_vf (A : Subalgebra ℂ (RatFun V)) (v : VF V) (hv : IsRegularVF A v) (q : Ideal A)
    [hq : q.IsPrime] : ∀ x ∈ locAlg A q, v x ∈ locAlg A q := by
  rintro _ ⟨a, t, ht, rfl⟩
  have h1 := inv_mem_locAlg A q t ht
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  have l := le_locAlg A q
  refine add_mem (mul_mem (l a.2) (mul_mem ?_ (l (hv _ t.2)))) (mul_mem h1 (l (hv _ a.2)))
  have := neg_mem (pow_mem h1 2)
  convert this using 1

/-- For a logarithmic vector field `v` the functions `v(α_s)/α_s` are regular. -/
theorem log_regular (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (hA : IsAffineOpen W α A)
    (v : VF V) (hv : IsLogVF W α A v) (β : Module.Dual ℂ V) (hβ : β ∈ roots W α) :
    v (lin β) / lin β ∈ A := by
  refine mem_of_local A _ fun q hq => ?_
  have hd : disc W α ∈ A := prod_mem fun s _ => open_lin hα A hA _
  refine snc_log W α (locAlg A q) (open_snc hα A hA q) v (loc_vf A v hv.1 q) ?_ β hβ
  rintro _ ⟨a, t, ht, rfl⟩ ⟨n, _, ⟨b, t', ht', rfl⟩, e⟩
  have l := le_locAlg A q
  have ht0 : (t : RatFun V) ≠ 0 := fun h => ht (by
    rw [show t = 0 from Subtype.ext h]; exact q.zero_mem)
  have ht0' : (t' : RatFun V) ≠ 0 := fun h => ht' (by
    rw [show t' = 0 from Subtype.ext h]; exact q.zero_mem)
  -- numerator in the ideal of `D`
  have h1 : (a : RatFun V) * t' ∈ bdryIdeal W α A := by
    refine ⟨mul_mem a.2 t'.2, n + 1, b * t ^ n * t' ^ n * a, mul_mem (mul_mem (mul_mem b.2
      (pow_mem t.2 n)) (pow_mem t'.2 n)) a.2, ?_⟩
    rw [div_pow] at e
    have e' : (a : RatFun V) ^ n * t' = disc W α * b * t ^ n := by
      field_simp at e
      linear_combination e
    rw [pow_succ, mul_pow]
    linear_combination (a : RatFun V) * (t' : RatFun V) ^ n * e'
  obtain ⟨h2, m, c, hc, e2⟩ := hv.2 _ h1
  -- `v (a / t) = v (a t') / (t t') + a t' v (1 / (t t'))`
  have h3 : v ((a : RatFun V) / t) = v ((a : RatFun V) * t') * ((t : RatFun V)⁻¹ * (t' : RatFun V)⁻¹) +
      (a : RatFun V) * t' * v ((t : RatFun V)⁻¹ * (t' : RatFun V)⁻¹) := by
    have : (a : RatFun V) / t = (a * t') * ((t : RatFun V)⁻¹ * (t' : RatFun V)⁻¹) := by
      field_simp
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hi : (t : RatFun V)⁻¹ * (t' : RatFun V)⁻¹ ∈ locAlg A q :=
    mul_mem (inv_mem_locAlg A q t ht) (inv_mem_locAlg A q t' ht')
  -- the radical of `(disc)` in the local ring
  let D : Ideal (locAlg A q) := Ideal.span {⟨disc W α, l hd⟩}
  have hD : ∀ x : locAlg A q, x ∈ D.radical ↔ ∃ n : ℕ, ∃ z ∈ locAlg A q,
      (x : RatFun V) ^ n = disc W α * z := by
    intro x
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
      exact ⟨n, z, z.2, by rw [← Subalgebra.coe_pow, ← hz, Subalgebra.coe_mul, mul_comm]⟩
    · rintro ⟨n, z, hz, e⟩
      exact ⟨n, Ideal.mem_span_singleton'.mpr ⟨⟨z, hz⟩, Subtype.ext (by
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, e, mul_comm])⟩⟩
  have m1 : (⟨v ((a : RatFun V) * t'), l h2⟩ : locAlg A q) ∈ D.radical :=
    (hD _).mpr ⟨m, c, l hc, e2⟩
  have m2 : (⟨(a : RatFun V) * t', l h1.1⟩ : locAlg A q) ∈ D.radical := by
    obtain ⟨k, c', hc', e3⟩ := h1.2
    exact (hD _).mpr ⟨k, c', l hc', e3⟩
  have m3 := D.radical.add_mem (D.radical.mul_mem_right ⟨_, hi⟩ m1)
    (D.radical.mul_mem_right ⟨_, loc_vf A v hv.1 q _ hi⟩ m2)
  obtain ⟨k, c', hc', e3⟩ := (hD _).mp m3
  exact ⟨k, c', hc', by rw [h3]; exact e3⟩

variable (W α)

theorem dunkl_smul (f : RatFun V) (v : VF V) : dunkl W α (f • v) = fn f * dunkl W α v := by
  unfold dunkl
  have h1 : ∑ s ∈ refl W, fn (dlogCoeff W α (f • v) s) * gr (s : V ≃ₗ[ℂ] V) =
      fn f * ∑ s ∈ refl W, fn (dlogCoeff W α v s) * gr (s : V ≃ₗ[ℂ] V) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dlogCoeff_smul, fn_mul, mul_assoc]
  rw [h1, hv_smul, mul_sub, ← mul_assoc cc, cc_comm (fn f), mul_assoc]

theorem dunkl_add (u v : VF V) : dunkl W α (u + v) = dunkl W α u + dunkl W α v := by
  unfold dunkl
  have h1 : ∑ s ∈ refl W, fn (dlogCoeff W α (u + v) s) * gr (s : V ≃ₗ[ℂ] V) =
      ∑ s ∈ refl W, fn (dlogCoeff W α u s) * gr (s : V ≃ₗ[ℂ] V) +
        ∑ s ∈ refl W, fn (dlogCoeff W α v s) * gr (s : V ≃ₗ[ℂ] V) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dlogCoeff_add, fn_add, add_mul]
  rw [h1, hv_add, mul_add]
  abel

theorem dunkl_zero : dunkl W α (0 : VF V) = 0 := by
  have := dunkl_add W α (0 : VF V) 0
  simpa using this

/-- `D_v` is an `O(U)`-combination of standard Dunkl operators. -/
theorem dunkl_standard (A : Subalgebra ℂ (RatFun V)) (v : VF V) (hl : ∀ β, v (lin β) ∈ A) :
    dunkl W α v ∈ standardDunkl W α A := by
  classical
  have key : ∀ T : Finset (Idx V), dunkl W α (∑ i ∈ T, v (lin (bas i)) • par i) ∈
      standardDunkl W α A := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty, dunkl_zero]; exact zero_mem _
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, dunkl_add, dunkl_smul]
      refine add_mem (AddSubgroup.subset_closure ⟨_, ⟨0, by simpa using hl (bas a)⟩, ?_⟩) ih
      obtain ⟨ξ, hξ⟩ := exists_dir (V := V) a
      exact ⟨ξ, par a, fun β => by rw [par_lin, hξ], rfl⟩
  rw [vf_eq_sum v]
  exact key Finset.univ

/-- `D_v` is an Etingof–Dunkl operator. -/
theorem dunkl_etingof (hα : HypA W α) (A : Subalgebra ℂ (RatFun V)) (v : VF V)
    (hv : IsRegularVF A v) (hl : ∀ β, v (lin β) ∈ A)
    (hr : ∀ s ∈ refl W, v (lin (α s)) / lin (α s) ∈ A) :
    dunkl W α v ∈ etingofDunkl W α (normConst W) A := by
  refine AddSubgroup.subset_closure ⟨1, one_mem _, v, hv, fun s => -dlogCoeff W α v s, ?_, ?_⟩
  · intro s hs a ha
    have hβ := (form_of W α hα s hs).1
    have e : -dlogCoeff W α v s * a - normConst W s • v a = normConst W s •
        (v (lin (α s)) / lin (α s) * a - v a) := by
      unfold dlogCoeff normConst
      simp only [Algebra.smul_def, map_neg]
      ring
    rw [e]
    refine ⟨A.smul_mem (sub_mem (mul_mem (hr s hs) ha.1) (hv a ha.1)) _, fun h => ?_⟩
    obtain ⟨g, hg, rfl⟩ := ha.2 h
    refine ⟨normConst W s • (- v g), ?_, ?_⟩
    · rw [Algebra.smul_def]
      exact reg_mul hβ (reg_const hβ _) (reg_neg hβ (reg_vf hβ v (fun γ => h _ (hl γ)) hg))
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]
      have := lin_ne_zero hβ
      field_simp
      ring
  · rw [fn_one, one_mul, dunkl_eq]

/-- For a logarithmic vector field `v`, the operator `D_v` is a good Dunkl operator and the
coefficients `ε(s) ⟨v, dlog α_s⟩` are regular. -/
theorem geometric_input (hα : HypA W α)
    (A : Subalgebra ℂ (RatFun V)) (hA : IsAffineOpen W α A) :
    ∀ v, IsLogVF W α A v → dunkl W α v ∈ goodDunkl W α (normConst W) A ∧
      ∀ s ∈ refl W, dlogCoeff W α v s ∈ A := by
  intro v hv
  have hl : ∀ β, v (lin β) ∈ A := fun β => hv.1 _ (open_lin hα A hA β)
  have hr : ∀ s ∈ refl W, v (lin (α s)) / lin (α s) ∈ A := fun s hs =>
    log_regular hα A hA v hv _ ⟨s, hs, rfl⟩
  exact ⟨AddSubgroup.mem_inf.mpr ⟨dunkl_etingof W α hα A v hv.1 hl hr, dunkl_standard W α A v hl⟩,
    fun s hs => A.smul_mem (hr s hs) _⟩

end Geo

/-! ### Conjecture 3.3 from Conjecture 3.2 and Proposition 3.1 -/

section Reduction

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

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

/-- The action of `H_c^∘(U)` on `M_{0,c}(U)` by left multiplication. -/
instance instSMulM0 (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) :
    SMul (smallCherednik W α κ A) (M0 W α κ A) :=
  Submodule.Quotient.instSMul (leftIdeal W α κ A)

/-- `ρ` is `O_X(U)`-linear. -/
theorem rho_linear (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))
    (hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A)
    (hf : ∀ a : A, fn (a : RatFun V) ∈ smallCherednik W α κ A) (a : A) (b b' : W → A[X]) :
    rho W α κ A hi (fun w => C a * b w + b' w) =
      (⟨fn (a : RatFun V), hf a⟩ : smallCherednik W α κ A) • rho W α κ A hi b +
        rho W α κ A hi b' := by
  have h1 : groupElt W A (fun w => C a * b w + b' w) =
      fn (a : RatFun V) * groupElt W A b + groupElt W A b' := by
    unfold groupElt
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_add, map_mul, scal_C, add_mul,
      mul_assoc]
    rfl
  unfold rho
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  exact congrArg _ (Subtype.ext h1)

/-- Conjecture 3.3 follows from Conjecture 3.2 (surjectivity of `ρ`; injectivity is
`rho_injective`) and from the fact that for a logarithmic vector field `v` the operator `D_v` is a
good Dunkl operator and the coefficients `ε(s) v(α_s)/α_s` are regular on `U`. -/
theorem reduction (hα : HypA W α)
    (hW : Subgroup.closure {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} = W)
    (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))
    (hG : ∀ v, IsLogVF W α A v → dunkl W α v ∈ goodDunkl W α κ A ∧
      ∀ s ∈ refl W, dlogCoeff W α v s ∈ A)
    (hS : ∀ hi, Function.Surjective (rho W α κ A hi)) :
    ∃ (hf : ∀ a : A, fn (a : RatFun V) ∈ smallCherednik W α κ A)
      (hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A)
      (hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α κ A)
      (hρ : Function.Bijective (rho W α κ A hi)),
      (∀ (a : A) (b b' : W → A[X]), rho W α κ A hi (fun w => C a * b w + b' w) =
        (⟨fn (a : RatFun V), hf a⟩ : smallCherednik W α κ A) • rho W α κ A hi b +
          rho W α κ A hi b') ∧
      ((∀ x : V, (∀ w ∈ W, w x = x) → x = 0) →
        Function.Injective ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α κ A hψ)) ∧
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
  refine ⟨fun a => fn_mem_small W α κ A a a.2, hi, hψ, hρ, rho_linear W α κ A hi _, ?_, ?_⟩
  · intro hess u v h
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


/-! ### Part (i) fails if `V^W ≠ 0` -/

section Fixed

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

theorem vf_pow (v : VF V) (y : RatFun V) (m : ℕ) : v (y ^ m) * y = m * y ^ m * v y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination y * ih

/-- A regular vector field killing `∏ α_s` preserves the ideal of `D`. -/
theorem kill_log (A : Subalgebra ℂ (RatFun V)) (v : VF V) (hv : IsRegularVF A v)
    (hd : v (disc W α) = 0) : IsLogVF W α A v := by
  refine ⟨hv, fun a ha => ⟨hv a ha.1, ?_⟩⟩
  obtain ⟨haA, n, c, hc, e⟩ := ha
  have key : ∀ k : ℕ, ∀ m : ℕ, ∀ c ∈ A, a ^ k * v a ^ m = disc W α * c →
      ∃ m : ℕ, ∃ c ∈ A, v a ^ m = disc W α * c := by
    intro k
    induction k with
    | zero => intro m c hc e; exact ⟨m, c, hc, by simpa using e⟩
    | succ k ih =>
      intro m c hc e
      have hk : (algebraMap ℂ (RatFun V) ((k : ℂ) + 1)) ≠ 0 := by
        rw [_root_.map_ne_zero]; exact Nat.cast_add_one_ne_zero k
      have h1 := congrArg v e
      rw [Derivation.leibniz, Derivation.leibniz, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, mul_zero, add_zero] at h1
      have h2 := vf_pow v (v a) m
      have h3 : v (a ^ (k + 1)) = (k + 1) * a ^ k * v a := by
        have := Derivation.leibniz_pow v a (k + 1)
        rw [this]
        simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
        push_cast
        ring
      refine ih (m + 2) (algebraMap ℂ (RatFun V) ((k : ℂ) + 1)⁻¹ *
        (v c * v a - m * c * v (v a))) (mul_mem (A.algebraMap_mem _)
          (sub_mem (mul_mem (hv c hc) (hv a haA)) (mul_mem (mul_mem (natCast_mem A m) hc)
            (hv _ (hv a haA))))) ?_
      rw [map_inv₀]
      rw [eq_comm, mul_left_comm, inv_mul_eq_iff_eq_mul₀ hk]
      rw [h3] at h1
      have hk' : algebraMap ℂ (RatFun V) ((k : ℂ) + 1) = (k : RatFun V) + 1 := by simp
      rw [hk']
      linear_combination (-(v a)) * h1 + a ^ (k + 1) * h2 + m * v (v a) * e
  exact key n 0 c hc (by simpa using e)

/-- If `x ≠ 0` is fixed by `W`, then `∂_x` is a nonzero logarithmic vector field which is mapped to
`0`: part (i) of Conjecture 3.3 fails on every affine open `U`. So the hypothesis `V^W = 0` in part
(i) is necessary. -/
theorem not_injective_of_fixed (hα : HypA W α) (A : Subalgebra ℂ (RatFun V))
    (hA : IsAffineOpen W α A) (x : V) (hx : ∀ w ∈ W, w x = x) (hx0 : x ≠ 0)
    (hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α (normConst W) A) :
    ¬ Function.Injective (piPsi W α (normConst W) A hψ) := by
  obtain ⟨v, hv'⟩ := exists_vf ((Algebra.linearMap ℂ (RatFun V)) ∘ₗ Module.Dual.eval ℂ V x)
  have hvx : ∀ β : Module.Dual ℂ V, v (lin β) = algebraMap ℂ _ (β x) := fun β => by rw [hv']; rfl
  have hr0 : ∀ s ∈ refl W, v (lin (α s)) = 0 := by
    intro s hs
    obtain ⟨-, a, ha, h1⟩ := form_of W α hα s hs
    have h2 := h1 x
    rw [hx s s.2, left_eq_add, smul_eq_zero] at h2
    rw [hvx, h2.resolve_right ha, map_zero]
  have hroot : ∀ β ∈ roots W α, v (lin β) = 0 := by
    rintro _ ⟨s, hs, rfl⟩; exact hr0 s hs
  have hreg : IsRegularVF A v := by
    intro a ha
    refine mem_of_local A _ fun q hq => ?_
    obtain ⟨N, b, hN, hb, q', hq', e⟩ := hA.2 q hq
    have ha' : a ∈ localRing (chartRing W α N b) q' := by
      rw [← e]; exact le_locAlg A q ha
    rw [e]
    refine loc_vf (chartRing W α N b) v (fun f hf => ?_) q' a ha'
    have hq0 : ∀ f g : RatFun V, v f = 0 → v g = 0 → v (f / g) = 0 := by
      intro f g hf hg
      rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hf, hg]
      simp
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with (⟨β, rfl⟩ | ⟨B, hB, C, hC, hle, rfl⟩) | ⟨y, hy, B, hB, -, -, rfl⟩
      · rw [hvx]; exact Subalgebra.algebraMap_mem _ _
      · rw [hq0 _ _ (hroot _ (hb.1 C hC).1) (hroot _ (hb.1 B hB).1)]; exact zero_mem _
      · rw [hq0 _ _ (hroot _ (hb.1 B hB).1) (hroot _ hy)]; exact zero_mem _
    | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g hfm hgm hf hg =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hfm hg) (mul_mem hgm hf)
  have hdisc : v (disc W α) = 0 := by
    have : ∀ T : Finset W, T ⊆ refl W → v (∏ s ∈ T, lin (α s)) = 0 := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert s T hs ih =>
        intro h
        rw [Finset.prod_insert hs, Derivation.leibniz, ih ((Finset.subset_insert _ _).trans h),
          hr0 s (h (Finset.mem_insert_self _ _))]
        simp
    exact this _ (Finset.Subset.refl _)
  have hlog := kill_log W α A v hreg hdisc
  have hlog0 : IsLogVF W α A 0 := kill_log W α A 0 (fun a _ => zero_mem _) rfl
  intro hinj
  have hdun : hv v = dunkl W α v := by
    unfold dunkl
    rw [Finset.sum_eq_zero, mul_zero, sub_zero]
    intro s hs
    have : dlogCoeff W α v s = 0 := by unfold dlogCoeff; rw [hr0 s hs, zero_div, smul_zero]
    rw [this, fn_zero, zero_mul]
  have h1 : piPsi W α (normConst W) A hψ ⟨v, hlog⟩ = piPsi W α (normConst W) A hψ ⟨0, hlog0⟩ := by
    unfold piPsi
    rw [Submodule.Quotient.eq]
    refine Submodule.subset_span (Or.inl ?_)
    change hv v - hv (0 : VF V) ∈ _
    rw [hv_zero, sub_zero, hdun]
    exact (geometric_input W α hα A hA v hlog).1
  have h2 : v = 0 := congrArg Subtype.val (hinj h1)
  apply hx0
  refine (Module.forall_dual_apply_eq_zero_iff ℂ x).mp fun β => ?_
  have h3 := hvx β
  rw [h2] at h3
  exact ((map_eq_zero _).mp h3.symm)

end Fixed

/-- **Conjecture 3.3** of M. McMillan, *Gaudin from Cherednik* (arXiv:2610.20146), together with
Proposition 3.1 and Conjecture 3.2, on which its formulation depends.

Let `W ⊂ GL(V)` be a finite complex reflection group, `X` its wonderful model, and `U ⊆ X` a
`W`-stable affine open subset, `A = O_X(U)`. Then
* (Proposition 3.1, `hψ`) `ℏ v ∈ H_c^∘(U)` for every `v ∈ T_X(-log D)(U)`;
* (Conjecture 3.2, `hρ` and the clause after it) `ρ : O_X ⊗ kW → M_{0,c}` is bijective and
  `O_X`-linear over `U`;
* (Conjecture 3.3 (i)) `ρ⁻¹ ∘ π ∘ ψ₀` is injective, if `V^W = 0`. This hypothesis is not in the
  paper, but it cannot be omitted: see `not_injective_of_fixed`;
* (Conjecture 3.3 (ii)) the image of `ρ⁻¹ ∘ π ∘ ψ₀` is `Gau(W)`. -/
def Statement : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V),
    Subgroup.closure {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} = W →
    (∀ s ∈ refl W, LinearMap.ker (α s) =
      LinearMap.ker ((s : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id)) →
    ∀ A : Subalgebra ℂ (RatFun V), IsAffineOpen W α A → IsStable W A →
      ∃ (hf : ∀ a : A, fn (a : RatFun V) ∈ smallCherednik W α (normConst W) A)
        (hi : ∀ b, groupElt W A b ∈ smallCherednik W α (normConst W) A)
        (hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α (normConst W) A)
        (hρ : Function.Bijective (rho W α (normConst W) A hi)),
        (∀ (a : A) (b b' : W → A[X]),
          rho W α (normConst W) A hi (fun w => C a * b w + b' w) =
            (⟨fn (a : RatFun V), hf a⟩ : smallCherednik W α (normConst W) A) •
              rho W α (normConst W) A hi b + rho W α (normConst W) A hi b') ∧
        ((∀ x : V, (∀ w ∈ W, w x = x) → x = 0) →
          Function.Injective ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α (normConst W) A hψ)) ∧
        Set.range ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α (normConst W) A hψ) = gaudin W α A

theorem solution : Statement := by
  intro V _ _ _ W _ α hW hα A hA hst
  exact reduction W α hα hW (normConst W) A (geometric_input W α hα A hA)
    (rho_surjective W α hα A hst)


end

end Swarm
