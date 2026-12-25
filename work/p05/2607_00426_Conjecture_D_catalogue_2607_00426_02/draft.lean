import Mathlib

namespace Swarm

open scoped BigOperators

/-- The ground ring `A = ℤ[v, v⁻¹]`. -/
abbrev A : Type := LaurentPolynomial ℤ

/-- The element `v` of `A`. -/
noncomputable def v : A := LaurentPolynomial.T 1

/-- The element `v⁻¹` of `A`. -/
noncomputable def vinv : A := LaurentPolynomial.T (-1)

section Setup

variable {ι V N : Type} [Finite ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ V N) (b : P.Base)

/-- `h` is the index of the highest root `α_h` with respect to the base `b`: subtracting any root
from `α_h` gives a sum of simple roots. -/
def IsHighest (h : ι) : Prop :=
  ∀ j, P.root h - P.root j ∈ AddSubmonoid.closure (P.root '' b.support)

/-- The weight lattice `X`: all `λ` with `(λ, α^∨) ∈ ℤ` for every root `α`. -/
def weightLattice : AddSubgroup V where
  carrier := {l | ∀ i, ∃ n : ℤ, P.toLinearMap l (P.coroot i) = n}
  zero_mem' := fun i => ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by simp [hm, hn]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by simp [hm]⟩

/-- Labels of the simple reflections of `W_aff`: `some i` for the simple roots, `none` for `s₀`. -/
abbrev Lab : Type := Option b.support

/-- The simple root of a label, modulo `δ` (that is, for `q = 1`): `α_i` or `α_0 = δ - α_h ≡ -α_h`. -/
def labRoot (h : ι) : Lab P b → V
  | some i => P.root i
  | none => -P.root h

/-- The simple coroot of a label: `α_i^∨` or `α_0^∨ = -α_h^∨`. -/
def labCoroot (h : ι) : Lab P b → N
  | some i => P.coroot i
  | none => -P.coroot h

/-- The coefficient of `δ` in the simple root of a label. -/
def labDelta : Lab P b → ℝ
  | some _ => 0
  | none => 1

/-- The affine simple reflection `λ + aδ ↦ λ + aδ - (λ, α_s^∨) α_s` on `X_ℝ ⊕ ℝ δ`. -/
noncomputable def simpleRefl (h : ι) (s : Lab P b) : Module.End ℝ (V × ℝ) where
  toFun x := (x.1 - P.toLinearMap x.1 (labCoroot P b h s) • labRoot P b h s,
    x.2 - P.toLinearMap x.1 (labCoroot P b h s) * labDelta P b s)
  map_add' x y := by
    ext <;> simp [add_smul, add_mul] <;> abel
  map_smul' c x := by
    ext <;> simp [mul_smul, smul_sub, mul_sub, mul_assoc]

/-- The product in `End(X_ℝ ⊕ ℝ δ)` of a word in the simple reflections. -/
noncomputable def wordProd (h : ι) (l : List (Lab P b)) : Module.End ℝ (V × ℝ) :=
  (l.map (simpleRefl P b h)).prod

/-- The affine Weyl group `W_aff`, realised by its faithful action on `X_ℝ ⊕ ℝ δ`: all products of
simple reflections (these are involutions, so this set is a group). -/
noncomputable def Waff (h : ι) : Submonoid (Module.End ℝ (V × ℝ)) :=
  Submonoid.closure (Set.range (simpleRefl P b h))

/-- The length function of `W_aff`. -/
noncomputable def len (h : ι) (x : Module.End ℝ (V × ℝ)) : ℕ :=
  sInf {n | ∃ l : List (Lab P b), l.length = n ∧ wordProd P b h l = x}

/-- The finite Weyl group `W_fin` inside `W_aff`. -/
noncomputable def Wfin (h : ι) : Submonoid (Module.End ℝ (V × ℝ)) :=
  Submonoid.closure (Set.range fun i : b.support => simpleRefl P b h (some i))

/-- `x ∈ W_aff^+`: `x` has minimal length in the coset `W_fin x`. -/
def IsMinRep (h : ι) (x : Module.End ℝ (V × ℝ)) : Prop :=
  ∀ u ∈ Wfin P b h, len P b h x ≤ len P b h (u * x)

/-- Generators of the double affine Hecke algebra at `q = 1`: `H_s` and `X_λ`. -/
abbrev Gen : Type := Lab P b ⊕ weightLattice P

/-- The free generator `H_s`. -/
noncomputable def fH (s : Lab P b) : FreeAlgebra A (Gen P b) := FreeAlgebra.ι A (Sum.inl s)

/-- The free generator `X_λ`. -/
noncomputable def fX (l : weightLattice P) : FreeAlgebra A (Gen P b) := FreeAlgebra.ι A (Sum.inr l)

/-- The alternating product `H_s H_t H_s ⋯` with `m` factors. -/
noncomputable def alt (s t : Lab P b) : ℕ → FreeAlgebra A (Gen P b)
  | 0 => 1
  | m + 1 => fH P b s * alt t s m

/-- The defining relations of the double affine Hecke algebra with `q = X_δ` specialised to `1`:
quadratic, braid, weight and Bernstein relations. The Bernstein relation is written without a
denominator, as in Remark 1.6 of the source, separately for `(λ, α_s^∨) = r` and
`(λ, α_s^∨) = -r` with `r ≥ 0`. -/
inductive Rel (h : ι) : FreeAlgebra A (Gen P b) → FreeAlgebra A (Gen P b) → Prop
  | quad (s) : Rel h ((fH P b s + algebraMap A _ v) * (fH P b s - algebraMap A _ vinv)) 0
  | braid (s t) (hst : s ≠ t)
      (hm : orderOf (simpleRefl P b h s * simpleRefl P b h t) ≠ 0) :
      Rel h (alt P b s t (orderOf (simpleRefl P b h s * simpleRefl P b h t)))
        (alt P b t s (orderOf (simpleRefl P b h s * simpleRefl P b h t)))
  | X_zero : Rel h (fX P b 0) 1
  | X_add (l m) : Rel h (fX P b l * fX P b m) (fX P b (l + m))
  | bernstein_nonneg (s) (l a : weightLattice P) (ha : (a : V) = labRoot P b h s) (r : ℕ)
      (hr : P.toLinearMap (l : V) (labCoroot P b h s) = r) :
      Rel h (fH P b s * fX P b l) (fX P b (l - r • a) * fH P b s +
        (v - vinv) • ∑ j ∈ Finset.Icc 1 r, fX P b (l - j • a))
  | bernstein_nonpos (s) (l a : weightLattice P) (ha : (a : V) = labRoot P b h s) (r : ℕ)
      (hr : P.toLinearMap (l : V) (labCoroot P b h s) = -(r : ℝ)) :
      Rel h (fH P b s * fX P b l) (fX P b (l + r • a) * fH P b s -
        (v - vinv) • ∑ j ∈ Finset.range r, fX P b (l + j • a))

/-- The double affine Hecke algebra at `q = 1`. -/
abbrev DAHA (h : ι) : Type := RingQuot (Rel P b h)

/-- The element `H_s` of the double affine Hecke algebra. -/
noncomputable def Hs (h : ι) (s : Lab P b) : DAHA P b h := RingQuot.mkAlgHom A (Rel P b h) (fH P b s)

/-- The element `X_λ` of the double affine Hecke algebra. -/
noncomputable def Xl (h : ι) (l : weightLattice P) : DAHA P b h :=
  RingQuot.mkAlgHom A (Rel P b h) (fX P b l)

/-- The affine Hecke algebra `H`, as the subalgebra generated by the `H_s`. -/
noncomputable def Haff (h : ι) : Subalgebra A (DAHA P b h) :=
  Algebra.adjoin A (Set.range (Hs P b h))

open Classical in
/-- The standard basis element `H_x`, the product of the `H_s` along a reduced word of `x`
(independent of the word by the braid relations). -/
noncomputable def Hstd (h : ι) (x : Module.End ℝ (V × ℝ)) : DAHA P b h :=
  if hx : ∃ l : List (Lab P b), l.length = len P b h x ∧ wordProd P b h l = x then
    (hx.choose.map (Hs P b h)).prod else 0

end Setup

/-- Conjecture D of J. Gruber, "Pseudo-centralizers in affine Hecke algebras" (arXiv:2607.00426).
For every irreducible reduced crystallographic root system with a base and highest root, there is
an `A`-linear map `φ` with `φ (X_λ h) = h` for `λ ∈ X`, `h ∈ H` (it is unique, since the `X_λ h` span
the double affine Hecke algebra; its existence is the PBW theorem) and for every `w ∈ W_aff^+` an
element `B_w = ∑ P_{x,w} H_x` with `P_{w,w} = 1`, `P_{x,w} = 0` for `w ≠ x ∈ W_aff^+`, and
`φ (B_w X_λ) = B_w` for all `λ ∈ X`, that is `B_w ∈ 𝓑`. -/
def Statement : Prop :=
  ∀ (ι V N : Type) [Finite ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (h : ι), IsHighest P b h →
    ∃ φ : DAHA P b h →ₗ[A] DAHA P b h,
      (∀ (l : weightLattice P), ∀ y ∈ Haff P b h, φ (Xl P b h l * y) = y) ∧
      ∀ w ∈ Waff P b h, IsMinRep P b h w →
        ∃ p : Module.End ℝ (V × ℝ) →₀ A,
          (∀ x ∈ p.support, x ∈ Waff P b h) ∧ p w = 1 ∧
          (∀ x ∈ Waff P b h, IsMinRep P b h x → x ≠ w → p x = 0) ∧
          ∀ l : weightLattice P,
            φ ((p.sum fun x c => c • Hstd P b h x) * Xl P b h l) =
              p.sum fun x c => c • Hstd P b h x

/- Proof plan (see writeup.md): PBW; central invariants act on `H = 1 ⊗ DAHA` by augmentation;
`(N+1)`-fold products of `X_λ - 1` act by zero over `ℚ(v)`; apply an `N`-fold product to
`H_{w₀} H_z`; clear denominators in the UFD `A` with Steinberg's determinant (primes not dividing
`v² - 1`) and the BGG operators (the primes `v ± 1`). -/
theorem solution : Statement := by
  sorry

end Swarm
