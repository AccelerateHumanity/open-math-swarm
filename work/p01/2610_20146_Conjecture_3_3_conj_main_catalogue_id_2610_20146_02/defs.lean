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

end

end Swarm
