import Mathlib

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

end Defs

/-- **Conjecture 3.3** of M. McMillan, *Gaudin from Cherednik* (arXiv:2610.20146), together with
Conjecture 3.2 and Proposition 3.1 on which its formulation depends. -/
def Statement : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V) (κ : W → ℂ),
    Subgroup.closure {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} = W →
    (∀ x : V, (∀ w ∈ W, w x = x) → x = 0) →
    (∀ s ∈ refl W, LinearMap.ker (α s) =
      LinearMap.ker ((s : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id)) →
    (∀ s w : W, κ (w * s * w⁻¹) = κ s) →
    ∀ A : Subalgebra ℂ (RatFun V), IsAffineOpen W α A → IsStable W A →
      ∃ (hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A)
        (hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α κ A)
        (hρ : Function.Bijective (rho W α κ A hi)),
        Function.Injective ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α κ A hψ) ∧
        Set.range ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α κ A hψ) = gaudin W α A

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
    rw [map_mul, TrivSqZeroExt.snd_mul, hg1, hg1]
    rfl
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
    ext1 n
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

end

end Swarm
