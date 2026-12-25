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
  obtain ⟨h1, x, hx, hx'⟩ := SetLike.lt_iff_le_and_exists.1 (show p.asIdeal < q.asIdeal from h)
  exact SetLike.lt_iff_le_and_exists.2 (show _ ≤ _ ∧ _ from
    ⟨Ideal.comap_mono h1, x.x0, (key q x).1 hx, fun h => hx' ((key p x).2 h)⟩)

section DVR

variable [IsDomain A] [IsDiscreteValuationRing A]

lemma dim_one : ringKrullDim (Ex A t) = 1 := by
  rw [dim_eq, IsDiscreteValuationRing.ringKrullDim_eq_one]

lemma mem_m (ht : Irreducible t) (x : Ex A t) : x ∈ maximalIdeal (Ex A t) ↔ t ∣ x.x0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, ← mem_nonunits_iff, ← mem_maximalIdeal,
    ht.maximalIdeal_eq, Ideal.mem_span_singleton]

/-- Elements of `𝔪²` satisfy these divisibilities. -/
def K2 (x : Ex A t) : Prop := t ^ 2 ∣ x.x0 ∧ t ∣ x.x1 ∧ t ∣ x.x2 ∧ t ∣ x.x5 ∧ t ∣ x.x6 ∧ t ∣ x.x7 ∧
  t ∣ x.x8

/-- Elements of `𝔪³` satisfy these divisibilities. -/
def K3 (x : Ex A t) : Prop := t ^ 3 ∣ x.x0 ∧ t ^ 2 ∣ x.x1 ∧ t ^ 2 ∣ x.x2 ∧ t ∣ x.x3 ∧ t ∣ x.x4 ∧
  t ∣ x.x5 ∧ t ^ 2 ∣ x.x6 ∧ t ^ 2 ∣ x.x7 ∧ ∃ c, x.x8 = t * c ∧ t ∣ x.x9 + c

lemma mem_K2 (ht : Irreducible t) (x : Ex A t) (hx : x ∈ maximalIdeal (Ex A t) ^ 2) : K2 x := by
  rw [pow_two] at hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy =>
    obtain ⟨c, hc⟩ := (mem_m ht x).1 hx
    obtain ⟨d, hd⟩ := (mem_m ht y).1 hy
    refine ⟨⟨c * d, ?_⟩, ⟨c * y.x1 + x.x1 * d, ?_⟩, ⟨c * y.x2 + x.x2 * d, ?_⟩,
      ⟨c * y.x5 + x.x5 * d + (x.x1 * y.x4 + x.x4 * y.x1 + x.x2 * y.x3 + x.x3 * y.x2), ?_⟩,
      ⟨c * y.x6 + x.x6 * d + (x.x1 * y.x5 + x.x5 * y.x1 + x.x2 * y.x8 + x.x8 * y.x2)
        + t * (x.x3 * y.x4 + x.x4 * y.x3), ?_⟩,
      ⟨c * y.x7 + x.x7 * d + (x.x1 * y.x8 + x.x8 * y.x1) + t * (x.x3 * y.x3), ?_⟩,
      ⟨c * y.x8 + x.x8 * d + (x.x1 * y.x3 + x.x3 * y.x1), ?_⟩⟩ <;>
    simp only [m0, m1, m2, m5, m6, m7, m8, hc, hd] <;> ring
  | add x hx y hy h1 h2 =>
    obtain ⟨a0, a1, a2, a5, a6, a7, a8⟩ := h1
    obtain ⟨b0, b1, b2, b5, b6, b7, b8⟩ := h2
    exact ⟨dvd_add a0 b0, dvd_add a1 b1, dvd_add a2 b2, dvd_add a5 b5, dvd_add a6 b6,
      dvd_add a7 b7, dvd_add a8 b8⟩

lemma mem_K3 (ht : Irreducible t) (x : Ex A t) (hx : x ∈ maximalIdeal (Ex A t) ^ 3) : K3 x := by
  rw [pow_succ] at hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy =>
    obtain ⟨⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c5, h5⟩, ⟨c6, h6⟩, ⟨c7, h7⟩, ⟨c8, h8⟩⟩ := mem_K2 ht x hx
    obtain ⟨d, hd⟩ := (mem_m ht y).1 hy
    refine ⟨⟨c0 * d, ?_⟩, ⟨c0 * y.x1 + c1 * d, ?_⟩, ⟨c0 * y.x2 + c2 * d, ?_⟩,
      ⟨t * c0 * y.x3 + x.x3 * d + c1 * y.x1, ?_⟩,
      ⟨t * c0 * y.x4 + x.x4 * d + c1 * y.x2 + c2 * y.x1, ?_⟩,
      ⟨t * c0 * y.x5 + t * c5 * d
        + (t * c1 * y.x4 + x.x4 * y.x1 + t * c2 * y.x3 + x.x3 * y.x2), ?_⟩,
      ⟨c0 * y.x6 + c6 * d + (c1 * y.x5 + c5 * y.x1 + c2 * y.x8 + c8 * y.x2)
        + (x.x3 * y.x4 + x.x4 * y.x3), ?_⟩,
      ⟨c0 * y.x7 + c7 * d + (c1 * y.x8 + c8 * y.x1) + (x.x3 * y.x3), ?_⟩,
      t * c0 * y.x8 + t * c8 * d + (t * c1 * y.x3 + x.x3 * y.x1), ?_,
      ⟨t * c0 * y.x9 + x.x9 * d + (c1 * y.x6 + c6 * y.x1) + (c2 * y.x7 + c7 * y.x2)
        + (x.x3 * y.x5 + t * c5 * y.x3 + x.x4 * y.x8 + t * c8 * y.x4)
        + c0 * y.x8 + c8 * d, ?_⟩⟩ <;>
    simp only [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, h0, h1, h2, h5, h6, h7, h8, hd] <;> ring
  | add x hx y hy h1 h2 =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, c, hc, a9⟩ := h1
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, d, hd, b9⟩ := h2
    refine ⟨dvd_add a0 b0, dvd_add a1 b1, dvd_add a2 b2, dvd_add a3 b3, dvd_add a4 b4,
      dvd_add a5 b5, dvd_add a6 b6, dvd_add a7 b7, c + d, ?_, ?_⟩
    · simp only [Ex.a8, hc, hd]; ring
    · have := dvd_add a9 b9
      simp only [Ex.a9]
      convert this using 1; ring

/-- The element `t a`. -/
def ea : Ex A t := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- The element `t b`. -/
def eb : Ex A t := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩

/-- The map `φ : R² → R²`, `φ (u, v) = (t u + t a v, t b u + t v)`. -/
def phi : (Ex A t × Ex A t) →ₗ[Ex A t] (Ex A t × Ex A t) where
  toFun p := (C t * p.1 + ea * p.2, eb * p.1 + C t * p.2)
  map_add' p q := by ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    ext1 <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

lemma C_regular {c : A} (hc : c ≠ 0) (x : Ex A t) (h : C c * x = 0) : x = 0 := by
  have g0 := congrArg x0 h
  have g1 := congrArg x1 h
  have g2 := congrArg x2 h
  have g3 := congrArg x3 h
  have g4 := congrArg x4 h
  have g5 := congrArg x5 h
  have g6 := congrArg x6 h
  have g7 := congrArg x7 h
  have g8 := congrArg x8 h
  have g9 := congrArg x9 h
  simp [hc] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9
  ext <;> simp [*]

lemma phi_inj (ht : Irreducible t) : Function.Injective (phi : _ →ₗ[Ex A t] (Ex A t × Ex A t)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨u, v⟩ h
  have h1 : C t * u + ea * v = 0 := congrArg Prod.fst h
  have h2 : eb * u + C t * v = 0 := congrArg Prod.snd h
  have e : (ea * eb) * (ea * eb) = (0 : Ex A t) := by ext <;> simp [ea, eb]
  have hc : C (t ^ 4) = (C t : Ex A t) ^ 4 := map_pow _ _ _
  have h4 : t ^ 4 ≠ 0 := pow_ne_zero _ ht.ne_zero
  have hu : u = 0 := by
    refine C_regular h4 u ?_
    rw [hc]
    linear_combination (C t ^ 3 + ea * eb * C t) * h1 - (C t ^ 2 * ea + ea * eb * ea) * h2 + u * e
  have hv : v = 0 := by
    refine C_regular h4 v ?_
    rw [hc]
    linear_combination (C t ^ 3 + ea * eb * C t) * h2 - (C t ^ 2 * eb + ea * eb * eb) * h1 + v * e
  rw [hu, hv]; rfl

lemma range_of_K3 (f : Ex A t) (hf : K3 f) :
    (f, 0) ∈ LinearMap.range (phi (A := A) (t := t)) ∧
    (0, f) ∈ LinearMap.range (phi (A := A) (t := t)) := by
  obtain ⟨⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c3, h3⟩, ⟨c4, h4⟩, ⟨c5, h5⟩, ⟨c6, h6⟩, ⟨c7, h7⟩, c8, h8,
    ⟨c9, h9⟩⟩ := hf
  have h9' : f.x9 = t * c9 - c8 := by rw [← h9]; ring
  constructor
  · refine ⟨(⟨t ^ 2 * c0, t * c1, t * c2, c3, c4 + c0, c5 + c1, t * c6 + c3, t * c7, c8, c9⟩,
      ⟨0, 0, -(t * c0), 0, -c1, -c3, -c8, 0, 0, -c7⟩), ?_⟩
    ext1 <;> ext <;> simp [phi, ea, eb, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9'] <;> ring
  · refine ⟨(⟨0, -(t * c0), 0, -c1, -c2, -(c4 + c0), -(c5 + c1), -c8, -c3, -c6⟩,
      ⟨t ^ 2 * c0, t * c1, t * c2, c3, c4 + c0, c5 + c1, t * c6 + c3, t * c7, c8, c9⟩), ?_⟩
    ext1 <;> ext <;> simp [phi, ea, eb, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9'] <;> ring

variable (A t) in
/-- The module `M = coker φ`. -/
abbrev Mod : Type := (Ex A t × Ex A t) ⧸ LinearMap.range (phi (A := A) (t := t))

lemma m3_smul (ht : Irreducible t) :
    (maximalIdeal (Ex A t) ^ 3) • (⊤ : Submodule (Ex A t) (Mod A t)) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  rintro r hr n -
  obtain ⟨⟨u, v⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ n
  obtain ⟨h1, h2⟩ := range_of_K3 r (mem_K3 ht r hr)
  rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  have := Submodule.add_mem _ (Submodule.smul_mem _ u h1) (Submodule.smul_mem _ v h2)
  convert this using 1
  ext1 <;> simp [mul_comm]

lemma loewy_le (ht : Irreducible t) : loewyLength (Ex A t) (Mod A t) ≤ 3 :=
  Nat.sInf_le (m3_smul ht)

lemma mod_nontrivial (ht : Irreducible t) : Nontrivial (Mod A t) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro h
  have h1 : ((1, 0) : Ex A t × Ex A t) ∈ LinearMap.range (phi (A := A) (t := t)) := by
    rw [h]; trivial
  obtain ⟨⟨u, v⟩, hu⟩ := h1
  have := congrArg (fun p => x0 (Prod.fst p)) hu
  simp [phi, ea] at this
  exact ht.not_isUnit (IsUnit.of_mul_eq_one _ this)

lemma mod_finiteLength (ht : Irreducible t) : IsFiniteLength (Ex A t) (Mod A t) := by
  have hle : (maximalIdeal (Ex A t) ^ 3) ≤ Module.annihilator (Ex A t) (Mod A t) := by
    intro r hr
    rw [Module.mem_annihilator]
    intro n
    have : r • n ∈ (maximalIdeal (Ex A t) ^ 3) • (⊤ : Submodule (Ex A t) (Mod A t)) :=
      Submodule.smul_mem_smul hr trivial
    rwa [m3_smul ht] at this
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  refine ⟨inferInstance, ?_⟩
  let I := maximalIdeal (Ex A t) ^ 3
  have hI : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal (Ex A t)).ne_top
    (top_le_iff.1 (h ▸ Ideal.pow_le_self (by norm_num)))
  haveI : Nontrivial (Ex A t ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  haveI : IsLocalRing (Ex A t ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI : IsArtinianRing (Ex A t ⧸ I) := by
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    refine ⟨3, ?_⟩
    have : maximalIdeal (Ex A t ⧸ I) = (maximalIdeal (Ex A t)).map (Ideal.Quotient.mk I) := by
      refine le_antisymm ?_ ?_
      · intro x hx
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        refine Ideal.mem_map_of_mem _ ?_
        rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
        exact fun h => hx (h.map _)
      · rw [Ideal.map_le_iff_le_comap]
        refine le_maximalIdeal ?_
        exact Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top
    rw [this, ← Ideal.map_pow]
    exact Ideal.map_quotient_self I
  letI : Module (Ex A t ⧸ I) (Mod A t) := Module.IsTorsionBySet.module (R := Ex A t) (I := I)
    (fun n r => Module.mem_annihilator.1 (hle r.2) n)
  haveI : IsScalarTower (Ex A t) (Ex A t ⧸ I) (Mod A t) :=
    Module.IsTorsionBySet.isScalarTower (R := Ex A t) (I := I)
      (fun n r => Module.mem_annihilator.1 (hle r.2) n)
  haveI : Module.Finite (Ex A t ⧸ I) (Mod A t) := Module.Finite.of_restrictScalars_finite (Ex A t) _ _
  have h1 : IsArtinian (Ex A t ⧸ I) (Mod A t) := inferInstance
  exact (isArtinian_iff_of_surjective' I).1 h1

lemma mod_pd (ht : Irreducible t) :
    HasProjectiveDimensionLE (ModuleCat.of (Ex A t) (Mod A t)) 1 := by
  let S : ShortComplex (ModuleCat (Ex A t)) := ShortComplex.mk
    (ModuleCat.ofHom (phi (A := A) (t := t)))
    (ModuleCat.ofHom (LinearMap.range (phi (A := A) (t := t))).mkQ) (by
      ext x <;> simp)
  have hS : S.ShortExact :=
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff_function_exact]
        exact LinearMap.exact_map_mkQ_range _
      mono_f := (ModuleCat.mono_iff_injective _).2 (phi_inj ht)
      epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
  haveI : Projective S.X₁ := (IsProjective.iff_projective (Ex A t) (Ex A t × Ex A t)).1 inferInstance
  haveI : Projective S.X₂ := (IsProjective.iff_projective (Ex A t) (Ex A t × Ex A t)).1 inferInstance
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

/-- `t` is a system of parameters. -/
lemma sop_t (ht : Irreducible t) : IsSystemOfParameters (Ex A t) (fun _ : Fin 1 => (C t : Ex A t)) := by
  refine ⟨by simpa using dim_one, ?_⟩
  rw [Set.range_const]
  refine le_antisymm ?_ ?_
  · refine ((maximalIdeal.isMaximal (Ex A t)).isPrime.radical_le_iff).2 ?_
    rw [Ideal.span_singleton_le_iff_mem, mem_m ht]
    simp
  · intro x hx
    obtain ⟨c, hc⟩ := (mem_m ht x).1 hx
    have e : x = C t * C c + (x - C x.x0) := by rw [← map_mul, ← hc]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.le_radical (Ideal.mul_mem_right _ _
      (Ideal.mem_span_singleton_self _))) ?_
    obtain ⟨n, hn⟩ := nilp (x - C x.x0) (by rw [sub_eq_add_neg]; simp)
    exact ⟨n, hn ▸ Ideal.zero_mem _⟩

lemma cm (ht : Irreducible t) : IsCohenMacaulayLocal (Ex A t) := by
  refine ⟨1, _, sop_t ht, ?_⟩
  have hl : List.ofFn (fun _ : Fin 1 => (C t : Ex A t)) = [C t] := by simp
  rw [hl, RingTheory.Sequence.isRegular_iff]
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    intro x y hxy
    have hxy' : C t * x = C t * y := hxy
    exact sub_eq_zero.1 (C_regular ht.ne_zero _ (by rw [mul_sub, hxy', sub_self]))
  · intro h
    have h1 : (1 : Ex A t) ∈ Ideal.ofList [(C t : Ex A t)] • (⊤ : Submodule (Ex A t) (Ex A t)) := by
      rw [← h]; trivial
    rw [Ideal.ofList_singleton, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have := congrArg x0 hc
    simp at this
    exact ht.not_isUnit (IsUnit.of_mul_eq_one _ this.symm)

/-- The heart of the matter: `𝔪³` is contained in no proper principal ideal. -/
lemma no_param (ht : Irreducible t) (x : Ex A t) (hx : x ∈ maximalIdeal (Ex A t))
    (h : maximalIdeal (Ex A t) ^ 3 ≤ Ideal.span {x}) : False := by
  have ht0 := ht.ne_zero
  have htm : (C t : Ex A t) ∈ maximalIdeal (Ex A t) := by rw [mem_m ht]; simp
  have ham : (ea : Ex A t) ∈ maximalIdeal (Ex A t) := by rw [mem_m ht]; simp [ea]
  have hbm : (eb : Ex A t) ∈ maximalIdeal (Ex A t) := by rw [mem_m ht]; simp [eb]
  have key : ∀ p q r : Ex A t, p ∈ maximalIdeal (Ex A t) → q ∈ maximalIdeal (Ex A t) →
      r ∈ maximalIdeal (Ex A t) → p * q * r ∈ maximalIdeal (Ex A t) ^ 3 := by
    intro p q r hp hq hr
    rw [pow_succ, pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hp hq) hr
  -- normalise the leading coefficient
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 (h (key _ _ _ htm htm htm))
  have hd : x.x0 ∣ t ^ 3 := ⟨g.x0, by have := congrArg x0 hg; simp at this; rw [← this]; ring⟩
  obtain ⟨i, hi, w, hw⟩ := (dvd_prime_pow ht.prime 3).1 hd
  have hdiv : ∀ p ∈ maximalIdeal (Ex A t) ^ 3, ∃ g, p = (x * C (w : A)) * g := by
    intro p hp
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 (h hp)
    refine ⟨C ((w⁻¹ : Aˣ) : A) * g, ?_⟩
    have : (C (w : A) * C ((w⁻¹ : Aˣ) : A) : Ex A t) = 1 := by rw [← map_mul]; simp
    rw [hg]; linear_combination (-(x * g)) * this
  have hy0 : (x * C (w : A)).x0 = t ^ i := by simpa using hw
  have hym : t ∣ (x * C (w : A)).x0 := (mem_m ht _).1 (Ideal.mul_mem_right _ _ hx)
  generalize x * C (w : A) = y at hdiv hy0 hym
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have tu : ¬ t ∣ 1 := fun h => ht.not_isUnit (isUnit_of_dvd_one h)
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [hy0] at hym; exact tu (by simpa using hym)
  · -- the main case
    obtain ⟨g, hg⟩ := hdiv _ (key _ _ _ ham ham ham)
    obtain ⟨f, hf⟩ := hdiv _ (key _ _ _ ham ham hbm)
    rw [pow_one] at hy0
    have g0 := congrArg x0 hg
    have g1 := congrArg x1 hg
    have g2 := congrArg x2 hg
    have g3 := congrArg x3 hg
    have g4 := congrArg x4 hg
    have g5 := congrArg x5 hg
    have g6 := congrArg x6 hg
    have g7 := congrArg x7 hg
    have g8 := congrArg x8 hg
    have g9 := congrArg x9 hg
    have f0 := congrArg x0 hf
    have f1 := congrArg x1 hf
    have f2 := congrArg x2 hf
    have f3 := congrArg x3 hf
    have f4 := congrArg x4 hf
    have f5 := congrArg x5 hf
    have f6 := congrArg x6 hf
    have f7 := congrArg x7 hf
    have f8 := congrArg x8 hf
    have f9 := congrArg x9 hf
    simp [ea, eb, hy0, ht0] at g0 f0
    simp [ea, eb, hy0, ht0, g0] at g1 g2
    simp [ea, eb, hy0, ht0, f0] at f1 f2
    simp [ea, eb, hy0, ht0, g0, g1, g2] at g3 g4
    simp [ea, eb, hy0, ht0, f0, f1, f2] at f3 f4
    simp [ea, eb, hy0, ht0, g0, g1, g2, g3, g4] at g5 g8
    simp [ea, eb, hy0, ht0, f0, f1, f2, f3, f4] at f5 f8
    simp [ea, eb, hy0, g0, g1, g2, g3, g4, g5, ← g8] at g6 g7 g9
    simp [ea, eb, hy0, f0, f1, f2, f3, f4, ← f5, f8] at f6 f7 f9
    trace_state
    sorry
  · obtain ⟨g, hg⟩ := hdiv _ (key _ _ _ ham ham htm)
    have g0 := congrArg x0 hg
    have g1 := congrArg x1 hg
    have g3 := congrArg x3 hg
    simp [ea, hy0, ht0] at g0
    simp [ea, hy0, ht0, g0] at g1
    simp [ea, hy0, g0, g1] at g3
    exact tu ⟨g.x3, mul_left_cancel₀ ht0 (by linear_combination g3)⟩
  · obtain ⟨g, hg⟩ := hdiv _ (key _ _ _ ham htm htm)
    have g0 := congrArg x0 hg
    have g1 := congrArg x1 hg
    simp [ea, hy0, ht0] at g0
    simp [ea, hy0, g0] at g1
    exact tu ⟨g.x1, mul_left_cancel₀ (pow_ne_zero 2 ht0) (by linear_combination g1)⟩

/-- Every parameter ideal has Loewy length at least `4`. -/
lemma four_le (ht : Irreducible t) : 4 ≤ generalizedLoewyLength (Ex A t) := by
  refine le_csInf ⟨_, 1, _, sop_t ht, rfl⟩ ?_
  rintro l ⟨d, x, ⟨hd, hx⟩, rfl⟩
  have hd1 : d = 1 := by
    rw [dim_one] at hd
    exact_mod_cast hd.symm
  subst hd1
  have hr : Set.range x = {x 0} := by
    ext y; simp [Fin.exists_fin_one, eq_comm]
  rw [hr] at hx ⊢
  have hxm : x 0 ∈ maximalIdeal (Ex A t) := by
    rw [← hx]; exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
  have iff : ∀ i, (maximalIdeal (Ex A t) ^ i) •
      (⊤ : Submodule (Ex A t) (Ex A t ⧸ Ideal.span {x 0})) = ⊥ ↔
      maximalIdeal (Ex A t) ^ i ≤ Ideal.span {x 0} := by
    intro i
    constructor
    · intro h r hr
      have : r • (Ideal.Quotient.mk (Ideal.span {x 0}) 1) ∈ (maximalIdeal (Ex A t) ^ i) •
          (⊤ : Submodule (Ex A t) (Ex A t ⧸ Ideal.span {x 0})) :=
        Submodule.smul_mem_smul hr trivial
      rw [h, Submodule.mem_bot] at this
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← this, Algebra.smul_def]
      simp
    · intro h
      rw [eq_bot_iff, Submodule.smul_le]
      rintro r hr n -
      rw [Submodule.mem_bot, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 (h hr), zero_mul]
  unfold loewyLength
  obtain ⟨n, hn⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {x 0})
    (IsNoetherian.noetherian _)
  rw [hx] at hn
  refine le_csInf ⟨n, (iff n).2 hn⟩ ?_
  intro i hi
  by_contra hlt
  exact no_param ht (x 0) hxm ((Ideal.pow_le_pow_right (by omega)).trans ((iff i).1 hi))

end DVR

/-- Residue fields: `A → R` induces an embedding of any field contained in `A`. -/
lemma residue_infinite [IsLocalRing A] (k : Type) [Field k] [Infinite k] (f : k →+* A) :
    Infinite (ResidueField (Ex A t)) :=
  Infinite.of_injective (((residue (Ex A t)).comp C).comp f) (RingHom.injective _)

end Ex

/-- The conjecture fails over `A = ℂ⟦X⟧`, `t = X`, a case with algebraically closed residue
field. -/
theorem solution : ¬ Statement := by
  intro H
  have ht : Irreducible (PowerSeries.X : PowerSeries ℂ) := PowerSeries.X_irreducible
  have h := H (Ex (PowerSeries ℂ) PowerSeries.X) (Ex.cm ht)
    (Ex.residue_infinite ℂ (PowerSeries.C (R := ℂ)))
    (Ex.Mod (PowerSeries ℂ) PowerSeries.X) (Ex.mod_nontrivial ht) (Ex.mod_finiteLength ht)
    ⟨1, Ex.mod_pd ht⟩
  have h1 := Ex.four_le ht
  have h2 := Ex.loewy_le ht
  omega

end Swarm
