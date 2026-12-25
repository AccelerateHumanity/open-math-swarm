import Mathlib

/-!
# The Loewy Length Conjecture of Corso, Huneke, Polini and Ulrich is false

Let `A` be any discrete valuation ring with uniformizer `t`, and put `E = A[a, b] / (a^5, b^2)`.
The counterexample is the subring `R` of `E` which is free over `A` with basis
`1, t a, t b, t² a², t² a b, t² a² b, t² a³ b, t² a⁴, t² (a³ + a⁴ b), t³ a⁴ b`,
together with `M = coker (φ : R² → R²)`, `φ = t * !![1, a; b, 1]`.
Here `𝔪³ M = 0`, while `𝔪³` is contained in no parameter ideal `x R`.
-/

namespace Swarm

open IsLocalRing CategoryTheory

/-- The Loewy length `ℓℓ_R(M) = min {i : 𝔪^i M = 0}` of a module over a local ring
(used for modules of finite length, for which such an `i` exists). -/
noncomputable def loewyLength (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] : ℕ :=
  sInf {i : ℕ | (maximalIdeal R ^ i) • (⊤ : Submodule R M) = ⊥}

/-- `x₁, …, x_d` is a system of parameters of the local ring `R`: the number `d` of elements is the
Krull dimension of `R`, and the ideal they generate is primary to the maximal ideal. -/
def IsSystemOfParameters (R : Type*) [CommRing R] [IsLocalRing R] {d : ℕ} (x : Fin d → R) : Prop :=
  ringKrullDim R = d ∧ (Ideal.span (Set.range x)).radical = maximalIdeal R

/-- A (Noetherian) local ring is Cohen-Macaulay if some system of parameters is a regular
sequence. -/
def IsCohenMacaulayLocal (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ∃ (d : ℕ) (x : Fin d → R), IsSystemOfParameters R x ∧
    RingTheory.Sequence.IsRegular R (List.ofFn x)

/-- The generalized Loewy length
`gℓℓ(R) = min {ℓℓ_R(R/(x)) : x is a system of parameters of R}`. -/
noncomputable def generalizedLoewyLength (R : Type*) [CommRing R] [IsLocalRing R] : ℕ :=
  sInf {l : ℕ | ∃ (d : ℕ) (x : Fin d → R), IsSystemOfParameters R x ∧
    l = loewyLength R (R ⧸ Ideal.span (Set.range x))}

/-- **Loewy Length Conjecture** (Corso-Huneke-Polini-Ulrich; Conjecture A of arXiv:2404.18368),
for Cohen-Macaulay rings with infinite residue field: let `R` be a Cohen-Macaulay (Noetherian)
local ring with infinite residue field and `M` a nonzero `R`-module of finite length and finite
projective dimension. Then `ℓℓ_R(M) ≥ min {ℓℓ_R(R/(x)) : x a system of parameters of R}`. -/
def Statement : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
    IsCohenMacaulayLocal R → Infinite (ResidueField R) →
    ∀ (M : Type) [AddCommGroup M] [Module R M],
      Nontrivial M → IsFiniteLength R M →
      (∃ n : ℕ, HasProjectiveDimensionLE (ModuleCat.of R M) n) →
      generalizedLoewyLength R ≤ loewyLength R M

/-- The ring `R`: the tuple `(x0, …, x9)` stands for the element
`x0 + x1 t a + x2 t b + x3 t² a² + x4 t² a b + x5 t² a² b + x6 t² a³ b + x7 t² a⁴
  + x8 t² (a³ + a⁴ b) + x9 t³ a⁴ b` of `A[a, b] / (a^5, b^2)`. -/
@[ext] structure Ex (A : Type) (t : A) where
  x0 : A
  x1 : A
  x2 : A
  x3 : A
  x4 : A
  x5 : A
  x6 : A
  x7 : A
  x8 : A
  x9 : A

namespace Ex

variable {A : Type} [CommRing A] {t : A}

instance : Zero (Ex A t) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One (Ex A t) := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add (Ex A t) := ⟨fun x y => ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3,
  x.x4 + y.x4, x.x5 + y.x5, x.x6 + y.x6, x.x7 + y.x7, x.x8 + y.x8, x.x9 + y.x9⟩⟩
instance : Neg (Ex A t) := ⟨fun x => ⟨-x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5, -x.x6, -x.x7,
  -x.x8, -x.x9⟩⟩
instance : Mul (Ex A t) := ⟨fun x y =>
  ⟨x.x0 * y.x0,
   x.x0 * y.x1 + x.x1 * y.x0,
   x.x0 * y.x2 + x.x2 * y.x0,
   x.x0 * y.x3 + x.x3 * y.x0 + x.x1 * y.x1,
   x.x0 * y.x4 + x.x4 * y.x0 + x.x1 * y.x2 + x.x2 * y.x1,
   x.x0 * y.x5 + x.x5 * y.x0 + t * (x.x1 * y.x4 + x.x4 * y.x1 + x.x2 * y.x3 + x.x3 * y.x2),
   x.x0 * y.x6 + x.x6 * y.x0 + t * (x.x1 * y.x5 + x.x5 * y.x1 + x.x2 * y.x8 + x.x8 * y.x2)
     + t ^ 2 * (x.x3 * y.x4 + x.x4 * y.x3),
   x.x0 * y.x7 + x.x7 * y.x0 + t * (x.x1 * y.x8 + x.x8 * y.x1) + t ^ 2 * (x.x3 * y.x3),
   x.x0 * y.x8 + x.x8 * y.x0 + t * (x.x1 * y.x3 + x.x3 * y.x1),
   x.x0 * y.x9 + x.x9 * y.x0 - (x.x1 * y.x3 + x.x3 * y.x1) + (x.x1 * y.x6 + x.x6 * y.x1)
     + (x.x2 * y.x7 + x.x7 * y.x2)
     + t * (x.x3 * y.x5 + x.x5 * y.x3 + x.x4 * y.x8 + x.x8 * y.x4)⟩⟩

@[simp] lemma z0 : (0 : Ex A t).x0 = 0 := rfl
@[simp] lemma z1 : (0 : Ex A t).x1 = 0 := rfl
@[simp] lemma z2 : (0 : Ex A t).x2 = 0 := rfl
@[simp] lemma z3 : (0 : Ex A t).x3 = 0 := rfl
@[simp] lemma z4 : (0 : Ex A t).x4 = 0 := rfl
@[simp] lemma z5 : (0 : Ex A t).x5 = 0 := rfl
@[simp] lemma z6 : (0 : Ex A t).x6 = 0 := rfl
@[simp] lemma z7 : (0 : Ex A t).x7 = 0 := rfl
@[simp] lemma z8 : (0 : Ex A t).x8 = 0 := rfl
@[simp] lemma z9 : (0 : Ex A t).x9 = 0 := rfl
@[simp] lemma o0 : (1 : Ex A t).x0 = 1 := rfl
@[simp] lemma o1 : (1 : Ex A t).x1 = 0 := rfl
@[simp] lemma o2 : (1 : Ex A t).x2 = 0 := rfl
@[simp] lemma o3 : (1 : Ex A t).x3 = 0 := rfl
@[simp] lemma o4 : (1 : Ex A t).x4 = 0 := rfl
@[simp] lemma o5 : (1 : Ex A t).x5 = 0 := rfl
@[simp] lemma o6 : (1 : Ex A t).x6 = 0 := rfl
@[simp] lemma o7 : (1 : Ex A t).x7 = 0 := rfl
@[simp] lemma o8 : (1 : Ex A t).x8 = 0 := rfl
@[simp] lemma o9 : (1 : Ex A t).x9 = 0 := rfl

section
variable (x y : Ex A t)
@[simp] lemma a0 : (x + y).x0 = x.x0 + y.x0 := rfl
@[simp] lemma a1 : (x + y).x1 = x.x1 + y.x1 := rfl
@[simp] lemma a2 : (x + y).x2 = x.x2 + y.x2 := rfl
@[simp] lemma a3 : (x + y).x3 = x.x3 + y.x3 := rfl
@[simp] lemma a4 : (x + y).x4 = x.x4 + y.x4 := rfl
@[simp] lemma a5 : (x + y).x5 = x.x5 + y.x5 := rfl
@[simp] lemma a6 : (x + y).x6 = x.x6 + y.x6 := rfl
@[simp] lemma a7 : (x + y).x7 = x.x7 + y.x7 := rfl
@[simp] lemma a8 : (x + y).x8 = x.x8 + y.x8 := rfl
@[simp] lemma a9 : (x + y).x9 = x.x9 + y.x9 := rfl
@[simp] lemma n0 : (-x).x0 = -x.x0 := rfl
@[simp] lemma n1 : (-x).x1 = -x.x1 := rfl
@[simp] lemma n2 : (-x).x2 = -x.x2 := rfl
@[simp] lemma n3 : (-x).x3 = -x.x3 := rfl
@[simp] lemma n4 : (-x).x4 = -x.x4 := rfl
@[simp] lemma n5 : (-x).x5 = -x.x5 := rfl
@[simp] lemma n6 : (-x).x6 = -x.x6 := rfl
@[simp] lemma n7 : (-x).x7 = -x.x7 := rfl
@[simp] lemma n8 : (-x).x8 = -x.x8 := rfl
@[simp] lemma n9 : (-x).x9 = -x.x9 := rfl
@[simp] lemma m0 : (x * y).x0 = x.x0 * y.x0 := rfl
@[simp] lemma m1 : (x * y).x1 = x.x0 * y.x1 + x.x1 * y.x0 := rfl
@[simp] lemma m2 : (x * y).x2 = x.x0 * y.x2 + x.x2 * y.x0 := rfl
@[simp] lemma m3 : (x * y).x3 = x.x0 * y.x3 + x.x3 * y.x0 + x.x1 * y.x1 := rfl
@[simp] lemma m4 : (x * y).x4 = x.x0 * y.x4 + x.x4 * y.x0 + x.x1 * y.x2 + x.x2 * y.x1 := rfl
@[simp] lemma m5 : (x * y).x5 = x.x0 * y.x5 + x.x5 * y.x0
  + t * (x.x1 * y.x4 + x.x4 * y.x1 + x.x2 * y.x3 + x.x3 * y.x2) := rfl
@[simp] lemma m6 : (x * y).x6 = x.x0 * y.x6 + x.x6 * y.x0
  + t * (x.x1 * y.x5 + x.x5 * y.x1 + x.x2 * y.x8 + x.x8 * y.x2)
  + t ^ 2 * (x.x3 * y.x4 + x.x4 * y.x3) := rfl
@[simp] lemma m7 : (x * y).x7 = x.x0 * y.x7 + x.x7 * y.x0 + t * (x.x1 * y.x8 + x.x8 * y.x1)
  + t ^ 2 * (x.x3 * y.x3) := rfl
@[simp] lemma m8 : (x * y).x8 = x.x0 * y.x8 + x.x8 * y.x0
  + t * (x.x1 * y.x3 + x.x3 * y.x1) := rfl
@[simp] lemma m9 : (x * y).x9 = x.x0 * y.x9 + x.x9 * y.x0 - (x.x1 * y.x3 + x.x3 * y.x1)
  + (x.x1 * y.x6 + x.x6 * y.x1) + (x.x2 * y.x7 + x.x7 * y.x2)
  + t * (x.x3 * y.x5 + x.x5 * y.x3 + x.x4 * y.x8 + x.x8 * y.x4) := rfl
end

instance : CommRing (Ex A t) where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp

/-- The structure map `A → R`. -/
def C : A →+* Ex A t where
  toFun c := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] lemma c0 (c : A) : (C c : Ex A t).x0 = c := rfl
@[simp] lemma c1 (c : A) : (C c : Ex A t).x1 = 0 := rfl
@[simp] lemma c2 (c : A) : (C c : Ex A t).x2 = 0 := rfl
@[simp] lemma c3 (c : A) : (C c : Ex A t).x3 = 0 := rfl
@[simp] lemma c4 (c : A) : (C c : Ex A t).x4 = 0 := rfl
@[simp] lemma c5 (c : A) : (C c : Ex A t).x5 = 0 := rfl
@[simp] lemma c6 (c : A) : (C c : Ex A t).x6 = 0 := rfl
@[simp] lemma c7 (c : A) : (C c : Ex A t).x7 = 0 := rfl
@[simp] lemma c8 (c : A) : (C c : Ex A t).x8 = 0 := rfl
@[simp] lemma c9 (c : A) : (C c : Ex A t).x9 = 0 := rfl

/-- The retraction `R → A` killing `a` and `b`. -/
def aug : Ex A t →+* A where
  toFun x := x.x0
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma aug_apply (x : Ex A t) : aug x = x.x0 := rfl

lemma aug_surj : Function.Surjective (aug : Ex A t →+* A) := fun c => ⟨C c, rfl⟩

/-- Elements in the kernel of `R → A` are nilpotent. -/
lemma nilp (x : Ex A t) (h : x.x0 = 0) : IsNilpotent x := by
  have h2 : ∀ y : Ex A t, y.x0 = 0 → y.x1 = 0 → y.x2 = 0 → y ^ 4 = 0 := by
    intro y h0 h1 h2
    have e : (y ^ 2) ^ 2 = 0 := by
      ext <;> simp [pow_two, h0, h1, h2]
    rw [← e]; ring
  refine ⟨2 * 4, ?_⟩
  rw [pow_mul]
  exact h2 _ (by simp [pow_two, h]) (by simp [pow_two, h]) (by simp [pow_two, h])

lemma isUnit_iff (x : Ex A t) : IsUnit x ↔ IsUnit x.x0 := by
  refine ⟨fun h => h.map aug, fun h => ?_⟩
  have e : x = C x.x0 + (x - C x.x0) := by ring
  rw [e]
  refine IsNilpotent.isUnit_add_left_of_commute (nilp _ ?_) (h.map C) (Commute.all _ _)
  rw [sub_eq_add_neg]; simp

instance : IsLocalHom (aug : Ex A t →+* A) := ⟨fun x h => (isUnit_iff x).2 h⟩

instance [IsLocalRing A] : IsLocalRing (Ex A t) := RingHom.domain_isLocalRing aug

instance : Algebra A (Ex A t) := RingHom.toAlgebra C

lemma smul_def' (c : A) (x : Ex A t) : c • x = C c * x := rfl

/-- `R` is a finite `A`-module. -/
instance : Module.Finite A (Ex A t) := by
  let f : (Fin 10 → A) →ₗ[A] Ex A t :=
    { toFun := fun v => ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9⟩
      map_add' := fun v w => by ext <;> simp
      map_smul' := fun c v => by ext <;> simp [smul_def'] }
  refine Module.Finite.of_surjective f fun x =>
    ⟨![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7, x.x8, x.x9], ?_⟩
  ext <;> rfl

instance [IsNoetherianRing A] : IsNoetherianRing (Ex A t) := IsNoetherianRing.of_finite A (Ex A t)

lemma dim_eq : ringKrullDim (Ex A t) = ringKrullDim A := by
  refine le_antisymm ?_ (ringKrullDim_le_of_surjective _ aug_surj)
  refine Order.krullDim_le_of_strictMono
    (fun p : PrimeSpectrum (Ex A t) => (⟨p.asIdeal.comap C, inferInstance⟩ : PrimeSpectrum A)) ?_
  intro p q h
  have key : ∀ (p : PrimeSpectrum (Ex A t)) (x : Ex A t), x ∈ p.asIdeal ↔ C x.x0 ∈ p.asIdeal := by
    intro p x
    have hn : x - C x.x0 ∈ p.asIdeal := by
      obtain ⟨n, hn⟩ := nilp (x - C x.x0) (by rw [sub_eq_add_neg]; simp)
      exact p.isPrime.mem_of_pow_mem n (hn ▸ p.asIdeal.zero_mem)
    exact ⟨fun h => by simpa using p.asIdeal.sub_mem h hn,
      fun h => by simpa using p.asIdeal.add_mem hn h⟩
  rw [← not_le_iff_lt_of_le_or_lt] <;> sorry

section DVR

variable [IsDomain A] [IsDiscreteValuationRing A]

end DVR

end Ex
end Swarm
