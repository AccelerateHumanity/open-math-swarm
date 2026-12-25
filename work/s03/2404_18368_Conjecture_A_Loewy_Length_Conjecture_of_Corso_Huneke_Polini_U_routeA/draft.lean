import Mathlib

namespace Swarm

open Polynomial IsLocalRing CategoryTheory

/-- The Loewy length `ℓℓ_R(M) = min {i : 𝔪^i M = 0}` of a module over a local ring
(only used for modules of finite length, for which such an `i` exists). -/
noncomputable def loewyLength (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] : ℕ :=
  sInf {i : ℕ | (maximalIdeal R ^ i) • (⊤ : Submodule R M) = ⊥}

/-- `x₁, …, x_d` is a system of parameters of the local ring `R`: the number `d` of elements is the
Krull dimension of `R`, and the ideal they generate is primary to the maximal ideal. -/
def IsSystemOfParameters (R : Type*) [CommRing R] [IsLocalRing R] {d : ℕ} (x : Fin d → R) : Prop :=
  ringKrullDim R = d ∧ (Ideal.span (Set.range x)).radical = maximalIdeal R

/-- **Loewy Length Conjecture** (Corso–Huneke–Polini–Ulrich; Conjecture A of arXiv:2404.18368), in
the form with infinite residue field: let `R` be a (Noetherian) local ring with infinite residue
field and `M` a nonzero `R`-module of finite length and finite projective dimension. Then
`ℓℓ_R(M) ≥ min {ℓℓ_R(R/(x)) : x a system of parameters of R}`, i.e. some system of parameters `x`
satisfies `ℓℓ_R(R/(x)) ≤ ℓℓ_R(M)`. -/
def Statement : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Infinite (ResidueField R)]
    (M : Type) [AddCommGroup M] [Module R M],
    Nontrivial M → IsFiniteLength R M → projectiveDimension (ModuleCat.of R M) ≠ ⊤ →
    ∃ (d : ℕ) (x : Fin d → R), IsSystemOfParameters R x ∧
      loewyLength R (R ⧸ Ideal.span (Set.range x)) ≤ loewyLength R M

section Construction

variable (k : Type) [Field k]

/-- The polynomial `u^16 - 2`. -/
noncomputable abbrev g : k[X] := X ^ 16 - C 2

/-- The finite `k`-algebra `K = k[u]/(u^16 - 2)`. -/
abbrev K : Type := AdjoinRoot (g k)

variable {k}

/-- The quotient map `k[u] → K`. -/
noncomputable abbrev q : k[X] →+* K k := AdjoinRoot.mk (g k)

lemma g_monic : (g k).Monic := monic_X_pow_sub_C _ (by norm_num)

lemma g_deg : (g k).natDegree = 16 := natDegree_X_pow_sub_C _

/-- Polynomials of degree at most 15 embed in `K`. -/
lemma emb {a b : k[X]} (ha : a.natDegree ≤ 15) (hb : b.natDegree ≤ 15) (h : q a = q b) : a = b := by
  have h1 := AdjoinRoot.mk_eq_mk.1 h
  have h2 : (a - b).natDegree < (g k).natDegree := by
    rw [g_deg]; exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
  exact sub_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 h2)

/-- `α + β u + γ u³`. -/
noncomputable def lin (a b c : k) : k[X] := C a + C b * X + C c * X ^ 3

lemma lin_deg (a b c : k) : (lin a b c).natDegree ≤ 3 := by unfold lin; compute_degree

lemma lin_coeff (a b c : k) (n : ℕ) : (lin a b c).coeff n =
    (if n = 0 then a else 0) + (if n = 1 then b else 0) + (if n = 3 then c else 0) := by
  unfold lin
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow, mul_ite, mul_one, mul_zero]
  congr 2
  by_cases h : n = 1 <;> simp [h, eq_comm]

lemma lin_eq_zero {a b c : k} (h : lin a b c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h3 := congrArg (fun p => Polynomial.coeff p 3) h
  simp [lin_coeff] at h0 h1 h3
  exact ⟨h0, h1, h3⟩

lemma lin_mul_coeff (a b c : k) (p : k[X]) (n : ℕ) : (lin a b c * p).coeff (n + 3) =
    a * p.coeff (n + 3) + b * p.coeff (n + 2) + c * p.coeff n := by
  have : lin a b c * p = C a * p + C b * (p * X ^ 1) + C c * (p * X ^ 3) := by unfold lin; ring
  rw [this]
  simp only [coeff_add, coeff_C_mul]
  rw [show n + 3 = (n + 2) + 1 from rfl, coeff_mul_X_pow p 1 (n+2), show n + 2 + 1 = n + 3 from rfl,
    coeff_mul_X_pow p 3 n]

/-- The unit `d = 1 + u⁴`. -/
noncomputable def dp : k[X] := 1 + X ^ 4

lemma dp_deg : (dp : k[X]).natDegree ≤ 4 := by unfold dp; compute_degree

/-- The inverse of `d` in `K`. -/
noncomputable def di : K k := q (X ^ 12 - X ^ 8 + X ^ 4 - 1)

lemma d_di : q (dp : k[X]) * di = 1 := by
  have h : q (g k) = 0 := AdjoinRoot.mk_self
  have : (dp : k[X]) * (X ^ 12 - X ^ 8 + X ^ 4 - 1) = g k + 1 := by
    unfold dp g
    rw [show (C 2 : k[X]) = 2 from rfl]; ring
  unfold di
  rw [← map_mul, this, map_add, h, map_one, zero_add]

/-- The degree one part `L = ⟨1, u, u³⟩`. -/
def InL (a : K k) : Prop := ∃ α β γ : k, a = q (lin α β γ)

/-- The degree two part `E = d⁻¹ L⁴`. -/
def InE (a : K k) : Prop :=
  ∃ p : k[X], p.natDegree ≤ 12 ∧ p.coeff 11 = 0 ∧ q dp * a = q p

lemma InL.zero : InL (0 : K k) := ⟨0, 0, 0, by simp [lin]⟩
lemma InL.add {a b : K k} : InL a → InL b → InL (a + b) := by
  rintro ⟨a1, a2, a3, rfl⟩ ⟨b1, b2, b3, rfl⟩
  refine ⟨a1 + b1, a2 + b2, a3 + b3, ?_⟩
  rw [← map_add]; congr 1; unfold lin; simp only [C_add]; ring
lemma InL.smul (c : k) {a : K k} : InL a → InL (q (C c) * a) := by
  rintro ⟨a1, a2, a3, rfl⟩
  refine ⟨c * a1, c * a2, c * a3, ?_⟩
  rw [← map_mul]; congr 1; unfold lin; simp only [C_mul]; ring
lemma InE.zero : InE (0 : K k) := ⟨0, by simp, by simp, by simp⟩
lemma InE.add {a b : K k} : InE a → InE b → InE (a + b) := by
  rintro ⟨p, h1, h2, h3⟩ ⟨p', h1', h2', h3'⟩
  exact ⟨p + p', (natDegree_add_le _ _).trans (max_le h1 h1'), by simp [h2, h2'],
    by rw [mul_add, h3, h3', map_add]⟩
lemma InE.smul (c : k) {a : K k} : InE a → InE (q (C c) * a) := by
  rintro ⟨p, h1, h2, h3⟩
  exact ⟨C c * p, (natDegree_C_mul_le _ _).trans h1, by simp [h2],
    by rw [mul_left_comm, h3, map_mul]⟩
lemma InL.mul {a b : K k} : InL a → InL b → InE (a * b) := by
  rintro ⟨a1, a2, a3, rfl⟩ ⟨b1, b2, b3, rfl⟩
  have h : (dp * (lin a1 a2 a3 * lin b1 b2 b3)).natDegree ≤ 10 :=
    natDegree_mul_le_of_le (dp_deg) (natDegree_mul_le_of_le (lin_deg _ _ _) (lin_deg _ _ _))
  exact ⟨_, h.trans (by norm_num), coeff_eq_zero_of_natDegree_lt (by omega), by simp only [map_mul]⟩

lemma coeff_one_mul' (f h : PowerSeries (K k)) : PowerSeries.coeff 1 (f * h) =
    PowerSeries.coeff 0 f * PowerSeries.coeff 1 h + PowerSeries.coeff 1 f * PowerSeries.coeff 0 h := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma coeff_two_mul' (f h : PowerSeries (K k)) : PowerSeries.coeff 2 (f * h) =
    PowerSeries.coeff 0 f * PowerSeries.coeff 2 h + PowerSeries.coeff 1 f * PowerSeries.coeff 1 h + PowerSeries.coeff 2 f * PowerSeries.coeff 0 h := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma coeff_three_mul' (f h : PowerSeries (K k)) : PowerSeries.coeff 3 (f * h) =
    PowerSeries.coeff 0 f * PowerSeries.coeff 3 h + PowerSeries.coeff 1 f * PowerSeries.coeff 2 h + PowerSeries.coeff 2 f * PowerSeries.coeff 1 h
      + PowerSeries.coeff 3 f * PowerSeries.coeff 0 h := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma coeff_zero_mul' (f h : PowerSeries (K k)) : PowerSeries.coeff 0 (f * h) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 h := by
  simp

variable (k)

/-- The ring `R = k + L t + E t² + t³ K⟦t⟧`, a subalgebra of `K⟦t⟧` over `k⟦t⟧`. -/
noncomputable def Rg : Subalgebra (PowerSeries k) (PowerSeries (K k)) where
  carrier := {f | (∃ c : k, PowerSeries.coeff 0 f = q (C c)) ∧ InL (PowerSeries.coeff 1 f) ∧ InE (PowerSeries.coeff 2 f)}
  mul_mem' := by
    rintro f h ⟨⟨a, ha⟩, h1, h2⟩ ⟨⟨b, hb⟩, h1', h2'⟩
    refine ⟨⟨a * b, by rw [coeff_zero_mul', ha, hb, C_mul, map_mul]⟩, ?_, ?_⟩
    · rw [coeff_one_mul', ha, hb, mul_comm _ (q (C b))]
      exact (h1'.smul a).add (h1.smul b)
    · rw [coeff_two_mul', ha, hb, mul_comm _ (q (C b))]
      exact ((h2'.smul a).add (h1.mul h1')).add (h2.smul b)
  add_mem' := by
    rintro f h ⟨⟨a, ha⟩, h1, h2⟩ ⟨⟨b, hb⟩, h1', h2'⟩
    exact ⟨⟨a + b, by rw [map_add, ha, hb, C_add, map_add]⟩, by rw [map_add]; exact h1.add h1',
      by rw [map_add]; exact h2.add h2'⟩
  algebraMap_mem' := by
    intro f
    have h : ∀ n, PowerSeries.coeff n (algebraMap (PowerSeries k) (PowerSeries (K k)) f)
        = q (C (PowerSeries.coeff n f)) := by
      intro n
      change PowerSeries.coeff n (PowerSeries.map (algebraMap k (K k)) f) = _
      rw [PowerSeries.coeff_map]; rfl
    refine ⟨⟨_, h 0⟩, ⟨PowerSeries.coeff 1 f, 0, 0, by rw [h]; simp [lin]⟩, ?_⟩
    refine ⟨dp * C (PowerSeries.coeff 2 f), ?_, ?_, by rw [h, map_mul]⟩
    · exact (natDegree_mul_le_of_le dp_deg (natDegree_C _).le).trans (by norm_num)
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le_of_le dp_deg (natDegree_C _).le) (by norm_num))

instance finiteK : Module.Finite k (K k) := (AdjoinRoot.powerBasis' (g_monic (k := k))).finite

instance : Module.Finite (PowerSeries k) (PowerSeries (K k)) := by
  let b := Module.finBasis k (K k)
  let φ : (Fin (Module.finrank k (K k)) → PowerSeries k) →ₗ[PowerSeries k] PowerSeries (K k) :=
    Fintype.linearCombination (PowerSeries k) (fun i => PowerSeries.C (b i))
  refine Module.Finite.of_surjective φ ?_
  intro f
  refine ⟨fun i => PowerSeries.mk fun n => b.repr (PowerSeries.coeff n f) i, ?_⟩
  ext n
  rw [Fintype.linearCombination_apply, map_sum]
  rw [← b.sum_repr (PowerSeries.coeff n f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, PowerSeries.coeff_mul_C]
  change PowerSeries.coeff n (PowerSeries.map (algebraMap k (K k)) _) * _ = _
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, Algebra.smul_def]

instance : IsNoetherianRing (Rg k) := by
  have : IsNoetherian (PowerSeries k) (PowerSeries (K k)) := inferInstance
  have h : IsNoetherian (PowerSeries k) (Rg k) :=
    isNoetherian_of_injective (Rg k).val.toLinearMap Subtype.val_injective
  exact isNoetherian_of_tower (PowerSeries k) h


variable {k}

/-- The `n`-th coefficient of an element of `R`. -/
noncomputable abbrev cf (n : ℕ) (f : Rg k) : K k := PowerSeries.coeff n (f : PowerSeries (K k))

lemma qC_ne {c : k} (h : q (C c) = 0) : c = 0 := by
  have h' : q (C c) = q (C 0) := by rw [h, C_0, map_zero]
  exact C_injective (emb (by simp) (by simp) h')

instance : Nontrivial (K k) := ⟨⟨1, 0, fun h => one_ne_zero (qC_ne (k := k) (c := 1) (by simpa using h))⟩⟩

lemma isUnit_of {f : Rg k} (hf : cf 0 f ≠ 0) : IsUnit f := by
  obtain ⟨⟨c, hc⟩, h1, h2⟩ := f.2
  have hc0 : c ≠ 0 := by
    rintro rfl; exact hf (by rw [cf, hc]; simp)
  have hcc : q (C c⁻¹) * q (C c) = (1 : K k) := by
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hc0]; simp
  have hu : IsUnit (f : PowerSeries (K k)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    exact IsUnit.of_mul_eq_one_right _ hcc
  obtain ⟨h, hh⟩ := hu.exists_right_inv
  have e0 := congrArg (PowerSeries.coeff 0) hh
  have e1 := congrArg (PowerSeries.coeff 1) hh
  have e2 := congrArg (PowerSeries.coeff 2) hh
  rw [coeff_zero_mul', hc, PowerSeries.coeff_one, if_pos rfl] at e0
  rw [coeff_one_mul', hc, PowerSeries.coeff_one, if_neg (by norm_num)] at e1
  rw [coeff_two_mul', hc, PowerSeries.coeff_one, if_neg (by norm_num)] at e2
  have m0 : PowerSeries.coeff 0 h = q (C c⁻¹) := by linear_combination q (C c⁻¹) * e0 - PowerSeries.coeff 0 h * hcc
  have m1 : PowerSeries.coeff 1 h = q (C (-c⁻¹)) * (q (C c⁻¹) * PowerSeries.coeff 1 (f : PowerSeries (K k))) := by
    rw [m0] at e1
    rw [C_neg, map_neg]
    linear_combination q (C c⁻¹) * e1 - PowerSeries.coeff 1 h * hcc
  have m1' : InL (PowerSeries.coeff 1 h) := by rw [m1]; exact (h1.smul _).smul _
  have m2 : PowerSeries.coeff 2 h = q (C (-c⁻¹)) *
      (PowerSeries.coeff 1 (f : PowerSeries (K k)) * PowerSeries.coeff 1 h
        + q (C c⁻¹) * PowerSeries.coeff 2 (f : PowerSeries (K k))) := by
    rw [m0] at e2
    rw [C_neg, map_neg]
    linear_combination q (C c⁻¹) * e2 - PowerSeries.coeff 2 h * hcc
  have hmem : h ∈ Rg k :=
    ⟨⟨_, m0⟩, m1', by rw [m2]; exact ((h1.mul m1').add (h2.smul _)).smul _⟩
  exact IsUnit.of_mul_eq_one (⟨h, hmem⟩ : Rg k) (Subtype.ext hh)

lemma isUnit_iff' {f : Rg k} : IsUnit f ↔ cf 0 f ≠ 0 := by
  refine ⟨fun h h0 => ?_, isUnit_of⟩
  obtain ⟨g, hg⟩ := h.exists_right_inv
  have := congrArg (fun z : Rg k => cf 0 z) hg
  simp only [cf, MulMemClass.coe_mul, OneMemClass.coe_one] at this h0
  rw [coeff_zero_mul', h0, zero_mul, PowerSeries.coeff_one, if_pos rfl] at this
  exact zero_ne_one this

instance : Nontrivial (Rg k) := inferInstance

instance : IsLocalRing (Rg k) := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [mem_nonunits_iff, isUnit_iff', not_not] at *
  simp only [cf, AddMemClass.coe_add, map_add] at *
  rw [ha, hb, add_zero]

lemma mem_m {f : Rg k} : f ∈ maximalIdeal (Rg k) ↔ cf 0 f = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff', not_not]

instance [Infinite k] : Infinite (ResidueField (Rg k)) := by
  let φ : k →+* ResidueField (Rg k) := (residue (Rg k)).comp
    ((algebraMap (PowerSeries k) (Rg k)).comp (PowerSeries.C : k →+* PowerSeries k))
  exact Infinite.of_injective φ φ.injective

/-- An ideal containing `𝔪²`. -/
noncomputable def J2 : Ideal (Rg k) where
  carrier := {f | cf 0 f = 0 ∧ cf 1 f = 0 ∧
    ∃ p : k[X], p.natDegree ≤ 6 ∧ p.coeff 5 = 0 ∧ cf 2 f = q p}
  zero_mem' := ⟨by simp [cf], by simp [cf], 0, by simp, by simp, by simp [cf]⟩
  add_mem' := by
    rintro a b ⟨a0, a1, p, p1, p2, p3⟩ ⟨b0, b1, r, r1, r2, r3⟩
    simp only [cf] at *
    exact ⟨by simp only [cf, AddMemClass.coe_add, map_add, a0, b0, add_zero],
      by simp only [cf, AddMemClass.coe_add, map_add, a1, b1, add_zero],
      p + r, (natDegree_add_le _ _).trans (max_le p1 r1), by simp [p2, r2],
      by simp only [cf, AddMemClass.coe_add, map_add, p3, r3]⟩
  smul_mem' := by
    rintro c a ⟨a0, a1, p, p1, p2, p3⟩
    obtain ⟨⟨e, he⟩, -, -⟩ := c.2
    simp only [cf] at *
    refine ⟨?_, ?_, C e * p, (natDegree_C_mul_le _ _).trans p1, by simp [p2], ?_⟩
    · simp only [cf, smul_eq_mul, MulMemClass.coe_mul]; rw [coeff_zero_mul', a0, mul_zero]
    · simp only [cf, smul_eq_mul, MulMemClass.coe_mul]; rw [coeff_one_mul', a0, a1]; ring
    · simp only [cf, smul_eq_mul, MulMemClass.coe_mul]
      rw [coeff_two_mul', a0, a1, p3, he, map_mul]; ring

/-- An ideal containing `𝔪³`. -/
noncomputable def J3 : Ideal (Rg k) where
  carrier := {f | cf 0 f = 0 ∧ cf 1 f = 0 ∧ cf 2 f = 0 ∧
    ∃ p : k[X], p.natDegree ≤ 9 ∧ p.coeff 8 = 0 ∧ cf 3 f = q p}
  zero_mem' := ⟨by simp [cf], by simp [cf], by simp [cf], 0, by simp, by simp, by simp [cf]⟩
  add_mem' := by
    rintro a b ⟨a0, a1, a2, p, p1, p2, p3⟩ ⟨b0, b1, b2, r, r1, r2, r3⟩
    simp only [cf] at *
    exact ⟨by simp only [cf, AddMemClass.coe_add, map_add, a0, b0, add_zero],
      by simp only [cf, AddMemClass.coe_add, map_add, a1, b1, add_zero],
      by simp only [cf, AddMemClass.coe_add, map_add, a2, b2, add_zero],
      p + r, (natDegree_add_le _ _).trans (max_le p1 r1), by simp [p2, r2],
      by simp only [cf, AddMemClass.coe_add, map_add, p3, r3]⟩
  smul_mem' := by
    rintro c a ⟨a0, a1, a2, p, p1, p2, p3⟩
    obtain ⟨⟨e, he⟩, -, -⟩ := c.2
    simp only [cf] at *
    refine ⟨?_, ?_, ?_, C e * p, (natDegree_C_mul_le _ _).trans p1, by simp [p2], ?_⟩
    · simp only [cf, smul_eq_mul, MulMemClass.coe_mul]; rw [coeff_zero_mul', a0, mul_zero]
    · simp only [cf, smul_eq_mul, MulMemClass.coe_mul]; rw [coeff_one_mul', a0, a1]; ring
    · simp only [cf, smul_eq_mul, MulMemClass.coe_mul]; rw [coeff_two_mul', a0, a1, a2]; ring
    · simp only [cf, smul_eq_mul, MulMemClass.coe_mul]
      rw [coeff_three_mul', a0, a1, a2, p3, he, map_mul]; ring

lemma m2_le : maximalIdeal (Rg k) ^ 2 ≤ J2 := by
  rw [pow_two, Ideal.mul_le]
  intro a ha b hb
  rw [mem_m] at ha hb
  obtain ⟨-, ⟨a1, a2, a3, h1⟩, -⟩ := a.2
  obtain ⟨-, ⟨b1, b2, b3, h2⟩, -⟩ := b.2
  simp only [cf] at ha hb
  refine ⟨?_, ?_, lin a1 a2 a3 * lin b1 b2 b3,
    natDegree_mul_le_of_le (lin_deg _ _ _) (lin_deg _ _ _), ?_, ?_⟩
  · simp only [cf, MulMemClass.coe_mul]; rw [coeff_zero_mul', ha, zero_mul]
  · simp only [cf, MulMemClass.coe_mul]; rw [coeff_one_mul', ha, hb]; ring
  · rw [lin_mul_coeff _ _ _ _ 2]; simp [lin_coeff]
  · simp only [cf, MulMemClass.coe_mul]; rw [coeff_two_mul', ha, hb, h1, h2, map_mul]; ring

lemma m3_le : maximalIdeal (Rg k) ^ 3 ≤ J3 := by
  rw [pow_succ', Ideal.mul_le]
  intro a ha b hb
  rw [mem_m] at ha
  obtain ⟨b0, b1, p, p1, p2, p3⟩ := m2_le hb
  obtain ⟨-, ⟨a1, a2, a3, h1⟩, -⟩ := a.2
  simp only [cf] at ha b0 b1 p3
  refine ⟨?_, ?_, ?_, lin a1 a2 a3 * p, natDegree_mul_le_of_le (lin_deg _ _ _) p1, ?_, ?_⟩
  · simp only [cf, MulMemClass.coe_mul]; rw [coeff_zero_mul', ha, zero_mul]
  · simp only [cf, MulMemClass.coe_mul]; rw [coeff_one_mul', ha, b0]; ring
  · simp only [cf, MulMemClass.coe_mul]; rw [coeff_two_mul', ha, b0, b1]; ring
  · rw [lin_mul_coeff _ _ _ _ 5, p2, coeff_eq_zero_of_natDegree_lt (n := 5 + 3) (by omega),
      coeff_eq_zero_of_natDegree_lt (n := 5 + 2) (by omega)]; ring
  · simp only [cf, MulMemClass.coe_mul]; rw [coeff_three_mul', ha, b0, b1, h1, p3, map_mul]; ring

/-- The element `a t` of `R`, for `a ∈ L`. -/
noncomputable def lt (a : K k) (ha : InL a) : Rg k :=
  ⟨PowerSeries.C a * PowerSeries.X, ⟨0, by simp⟩, by
    simpa [PowerSeries.coeff_C_mul, PowerSeries.coeff_X] using ha, by
    simpa [PowerSeries.coeff_C_mul, PowerSeries.coeff_X] using InE.zero⟩

lemma lt_m (a : K k) (ha : InL a) : lt a ha ∈ maximalIdeal (Rg k) := by
  rw [mem_m]; simp [cf, lt]

lemma L0 : InL (1 : K k) := ⟨1, 0, 0, by simp [lin]⟩
lemma L1 : InL (q X : K k) := ⟨0, 1, 0, by simp [lin]⟩
lemma L1' : InL (-q X : K k) := ⟨0, -1, 0, by simp [lin]⟩
lemma L3 : InL (q X ^ 3 : K k) := ⟨0, 0, 1, by simp [lin]⟩

/-- The algebraic heart: no parameter `x` has `𝔪³ ⊆ xR`. -/
lemma key (x1 x2 x3 : K k) (hx1 : InL x1)
    (H : ∀ l : K k, l = 1 ∨ l = q X ∨ l = q X ^ 9 → ∃ (c : k) (y1 y2 : K k), InL y1 ∧ InE y2 ∧
      x1 * q (C c) = 0 ∧ x1 * y1 + x2 * q (C c) = 0 ∧ x1 * y2 + x2 * y1 + x3 * q (C c) = l) :
    False := by
  have cancel : ∀ (c : k) (z : K k), c ≠ 0 → z * q (C c) = 0 → z = 0 := by
    intro c z hc h
    have hcc : q (C c) * q (C c⁻¹) = (1 : K k) := by
      rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc]; simp
    linear_combination q (C c⁻¹) * h - z * hcc
  obtain ⟨c, y1, y2, hy1, hy2, e1, e2, e3⟩ := H 1 (Or.inl rfl)
  obtain ⟨c', y1', y2', hy1', hy2', e1', e2', e3'⟩ := H _ (Or.inr (Or.inl rfl))
  obtain ⟨c'', y1'', y2'', hy1'', hy2'', e1'', e2'', e3''⟩ := H _ (Or.inr (Or.inr rfl))
  obtain ⟨α, β, γ, rfl⟩ := hx1
  by_cases hc : c = 0
  · subst hc
    simp only [C_0, map_zero, mul_zero, add_zero] at e1 e2 e3
    obtain ⟨a, b, d, rfl⟩ := hy1
    have hprod : lin α β γ * lin a b d = 0 := by
      refine emb ((natDegree_mul_le_of_le (lin_deg _ _ _) (lin_deg _ _ _)).trans (by norm_num))
        (by simp) ?_
      rw [map_mul, e2, map_zero]
    rcases mul_eq_zero.1 hprod with h0 | h0
    · -- `x₁ = 0`
      rw [h0] at e1'' e2'' e3'' e3
      simp only [map_zero, zero_mul, zero_add] at e2'' e3'' e3
      have hc'' : q (C c'') = (0 : K k) := by
        linear_combination q (lin a b d) * e2'' - q (C c'') * e3
      rw [hc'', mul_zero, add_zero] at e3''
      obtain ⟨a', b', d', rfl⟩ := hy1''
      have h1 : lin a' b' d' = lin a b d * X ^ 9 := by
        refine emb ((lin_deg _ _ _).trans (by norm_num))
          ((natDegree_mul_le_of_le (lin_deg _ _ _) (natDegree_X_pow_le 9)).trans (by norm_num)) ?_
        rw [map_mul, map_pow]
        linear_combination q (lin a b d) * e3'' - q (lin a' b' d') * e3
      have h2 : lin a b d = 0 := by
        have r0 := congrArg (fun p => Polynomial.coeff p (0 + 9)) h1
        have r1 := congrArg (fun p => Polynomial.coeff p (1 + 9)) h1
        have r3 := congrArg (fun p => Polynomial.coeff p (3 + 9)) h1
        simp only [coeff_mul_X_pow] at r0 r1 r3
        simp [lin_coeff] at r0 r1 r3
        subst r0 r1 r3
        simp [lin]
      rw [h2, map_zero, mul_zero] at e3
      exact zero_ne_one e3
    · -- `x₁` is a unit
      rw [h0, map_zero, mul_zero, add_zero] at e3
      have hc'' : q (C c'') = (0 : K k) := by
        linear_combination y2 * e1'' - q (C c'') * e3
      rw [hc'', mul_zero, add_zero] at e2'' e3''
      have hy : y1'' = 0 := by linear_combination y2 * e2'' - y1'' * e3
      rw [hy, mul_zero, add_zero] at e3''
      obtain ⟨p, p1, p2, p3⟩ := hy2
      obtain ⟨r, r1, r2, r3⟩ := hy2''
      have h1 : lin α β γ * p = dp := by
        refine emb ((natDegree_mul_le_of_le (lin_deg _ _ _) p1).trans (by norm_num))
          (dp_deg.trans (by norm_num)) ?_
        rw [map_mul]
        linear_combination q dp * e3 - q (lin α β γ) * p3
      have hdp : (dp : k[X]) ≠ 0 := by
        intro h
        have := congrArg (fun p => Polynomial.coeff p 0) h
        simp [dp, coeff_one, coeff_X_pow] at this
      have hne : lin α β γ ≠ 0 := fun h => hdp (by rw [← h1, h, zero_mul])
      have hpne : p ≠ 0 := fun h => hdp (by rw [← h1, h, mul_zero])
      have hpd : p.natDegree ≤ 4 := by
        have := natDegree_mul hne hpne
        rw [h1] at this
        have := dp_deg (k := k)
        omega
      have h2 : r = p * X ^ 9 := by
        refine emb (r1.trans (by norm_num))
          ((natDegree_mul_le_of_le hpd (natDegree_X_pow_le 9)).trans (by norm_num)) ?_
        rw [map_mul, map_pow]
        linear_combination (-1 : K k) * r3 + q X ^ 9 * p3 + q dp * y2 * e3'' - q dp * y2'' * e3
      have p2' : p.coeff 2 = 0 := by
        have := coeff_mul_X_pow p 9 2
        rw [← h2] at this
        rw [← this]; exact r2
      have p4' : p.coeff 4 = 0 := by
        have := coeff_mul_X_pow p 9 4
        rw [← h2] at this
        rw [← this]; exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hp : p = lin (p.coeff 0) (p.coeff 1) (p.coeff 3) := by
        ext n
        rw [lin_coeff]
        rcases n with _ | _ | _ | _ | _ | n
        · simp
        · simp
        · simpa using p2'
        · simp
        · simpa using p4'
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      generalize p.coeff 0 = a' at hp
      generalize p.coeff 1 = b' at hp
      generalize p.coeff 3 = d' at hp
      have h3 : C (α * a') + C (α * b' + β * a') * X ^ 1 + C (β * b') * X ^ 2
          + C (α * d' + γ * a') * X ^ 3 + C (β * d' + γ * b') * X ^ 4 + C (γ * d') * X ^ 6
          = (1 + X ^ 4 : k[X]) := by
        rw [hp] at h1
        unfold lin dp at h1
        rw [← h1]
        simp only [C_add, C_mul]; ring
      have r0 := congrArg (fun p => Polynomial.coeff p 0) h3
      have r1 := congrArg (fun p => Polynomial.coeff p 1) h3
      have r2 := congrArg (fun p => Polynomial.coeff p 2) h3
      have r4 := congrArg (fun p => Polynomial.coeff p 4) h3
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_one] at r0 r1 r2 r4
      norm_num at r0 r1 r2 r4
      have hα : α ≠ 0 := fun h => by simp [h] at r0
      have ha' : a' ≠ 0 := fun h => by simp [h] at r0
      rcases r2 with h | h
      · subst h
        have : b' = 0 := by simpa [hα] using r1
        simp [this] at r4
      · subst h
        have : β = 0 := by simpa [ha'] using r1
        simp [this] at r4
  · -- `y₀ ≠ 0`
    have h1 := cancel c _ hc e1
    rw [h1, zero_mul, zero_add] at e2
    have h2 := cancel c _ hc e2
    rw [h1, h2, zero_mul, zero_mul, zero_add, zero_add] at e3
    rw [h1, h2, zero_mul, zero_mul, zero_add, zero_add] at e3'
    have h3 : C c' = X * C c := by
      refine emb (by simp) ((natDegree_mul_le_of_le natDegree_X_le (natDegree_C _).le).trans
        (by norm_num)) ?_
      rw [map_mul]
      linear_combination q (C c) * e3' - q (C c') * e3
    have := congrArg (fun p => Polynomial.coeff p 1) h3
    simp [coeff_C] at this
    exact hc this

lemma not_m3_le (x : Rg k) (hx : x ∈ maximalIdeal (Rg k)) :
    ¬ maximalIdeal (Rg k) ^ 3 ≤ Ideal.span {x} := by
  intro h
  rw [mem_m] at hx
  simp only [cf] at hx
  refine key (cf 1 x) (cf 2 x) (cf 3 x) x.2.2.1 ?_
  have main : ∀ (a b c : K k) (ha : InL a) (hb : InL b) (hc : InL c),
      ∃ (e : k) (y1 y2 : K k), InL y1 ∧ InE y2 ∧
      cf 1 x * q (C e) = 0 ∧ cf 1 x * y1 + cf 2 x * q (C e) = 0 ∧
      cf 1 x * y2 + cf 2 x * y1 + cf 3 x * q (C e) = a * b * c := by
    intro a b c ha hb hc
    have hm : lt a ha * lt b hb * lt c hc ∈ maximalIdeal (Rg k) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (lt_m _ _) (lt_m _ _)) (lt_m _ _)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (h hm)
    have hy' : (x : PowerSeries (K k)) * (y : PowerSeries (K k))
        = PowerSeries.C (a * b * c) * PowerSeries.X ^ 3 := by
      have := congrArg (fun z : Rg k => (z : PowerSeries (K k))) hy
      simp only [MulMemClass.coe_mul, lt] at this
      rw [mul_comm, this, map_mul, map_mul]; ring
    obtain ⟨⟨e, he⟩, h1, h2⟩ := y.2
    have e1 := congrArg (PowerSeries.coeff 1) hy'
    have e2 := congrArg (PowerSeries.coeff 2) hy'
    have e3 := congrArg (PowerSeries.coeff 3) hy'
    rw [coeff_one_mul', hx, he, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      if_neg (by norm_num)] at e1
    rw [coeff_two_mul', hx, he, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      if_neg (by norm_num)] at e2
    rw [coeff_three_mul', hx, he, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      if_pos rfl] at e3
    refine ⟨e, _, _, h1, h2, ?_, ?_, ?_⟩
    · simp only [cf]; linear_combination e1
    · simp only [cf]; linear_combination e2
    · simp only [cf]; linear_combination e3
  rintro l (rfl | rfl | rfl)
  · simpa using main 1 1 1 L0 L0 L0
  · simpa using main 1 1 _ L0 L0 L1
  · have := main _ _ _ (L3 (k := k)) L3 L3
    rwa [show (q X ^ 3 * q X ^ 3 * q X ^ 3 : K k) = q X ^ 9 by ring] at this

variable (k)

/-- `M = coker φ`, `φ = t · [[1, -u], [u³, 1]]`, acting on `R²`. -/
noncomputable def phi : (Fin 2 → Rg k) →ₗ[Rg k] (Fin 2 → Rg k) :=
  Matrix.mulVecLin !![lt 1 L0, lt (-q X) L1'; lt (q X ^ 3) L3, lt 1 L0]

/-- The module `M = coker φ`. -/
abbrev Mod : Type := (Fin 2 → Rg k) ⧸ LinearMap.range (phi k)

variable {k}

lemma phi_zero (v : Fin 2 → Rg k) : phi k v 0 = lt 1 L0 * v 0 + lt (-q X) L1' * v 1 := by
  simp [phi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma phi_one (v : Fin 2 → Rg k) : phi k v 1 = lt (q X ^ 3) L3 * v 0 + lt 1 L0 * v 1 := by
  simp [phi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma d_eq : q (dp : k[X]) = 1 + q X ^ 4 := by simp [dp]

lemma phi_inj : Function.Injective (phi k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 := congrArg (fun z : Rg k => (z : PowerSeries (K k))) (phi_zero v)
  have h1 := congrArg (fun z : Rg k => (z : PowerSeries (K k))) (phi_one v)
  rw [hv] at h0 h1
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero, AddMemClass.coe_add, MulMemClass.coe_mul, lt,
    map_neg, map_one, map_pow] at h0 h1
  have hd : (1 + PowerSeries.C (q X) ^ 4) * PowerSeries.C di = (1 : PowerSeries (K k)) := by
    rw [← map_pow, ← map_one (PowerSeries.C (R := K k)), ← map_add, ← d_eq, ← map_mul, d_di]
  set w0 := (v 0 : PowerSeries (K k)) with hw0
  set w1 := (v 1 : PowerSeries (K k)) with hw1
  set U := PowerSeries.C (q X : K k)
  have h0' : w0 - U * w1 = 0 := by
    apply PowerSeries.X_mul_cancel
    linear_combination -h0
  have h1' : U ^ 3 * w0 + w1 = 0 := by
    apply PowerSeries.X_mul_cancel
    linear_combination -h1
  have hz1 : w1 = 0 := by
    linear_combination PowerSeries.C di * (h1' - U ^ 3 * h0') - w1 * hd
  have hz0 : w0 = 0 := by rw [hz1] at h0'; linear_combination h0'
  ext i : 1
  fin_cases i
  · exact Subtype.ext hz0
  · exact Subtype.ext hz1

/-- For `f ∈ 𝔪³` and `i ∈ {0, 1, 3}` the element `uⁱ f / (d t)` lies in `R`. -/
lemma exists_div {f : Rg k} (hf : f ∈ (J3 : Ideal (Rg k))) : ∃ s : PowerSeries (K k),
    (f : PowerSeries (K k)) = PowerSeries.C (1 + q X ^ 4) * PowerSeries.X * s ∧
    s ∈ Rg k ∧ PowerSeries.C (q X) * s ∈ Rg k ∧ PowerSeries.C (q X ^ 3) * s ∈ Rg k := by
  obtain ⟨f0, f1, f2, p, p1, p2, p3⟩ := hf
  simp only [cf] at f0 f1 f2 p3
  let s0 : PowerSeries (K k) :=
    PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (f : PowerSeries (K k))
  have hs0 : PowerSeries.X * s0 = (f : PowerSeries (K k)) := by
    ext n
    rcases n with _ | n
    · rw [f0]; simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have mem : ∀ i : ℕ, i ≤ 3 → (p * X ^ i).coeff 11 = 0 →
      PowerSeries.C (q X ^ i) * (PowerSeries.C di * s0) ∈ Rg k := by
    intro i hi hp
    refine ⟨⟨0, ?_⟩, ?_, ?_⟩
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, f1]; simp
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, f2]
      simpa using InL.zero
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, p3]
      refine ⟨p * X ^ i, (natDegree_mul_le_of_le p1 (natDegree_X_pow_le i)).trans (by omega),
        hp, ?_⟩
      rw [map_mul, map_pow]
      linear_combination q X ^ i * q p * d_di (k := k)
  refine ⟨PowerSeries.C di * s0, ?_, ?_, ?_, ?_⟩
  · have hd : PowerSeries.C (1 + q X ^ 4) * PowerSeries.C di = (1 : PowerSeries (K k)) := by
      rw [← map_mul, ← d_eq, d_di, map_one]
    rw [← hs0]
    linear_combination (-(PowerSeries.X * s0)) * hd
  · have := mem 0 (by norm_num) (coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le_of_le p1 (natDegree_X_pow_le 0)) (by norm_num)))
    simpa using this
  · have := mem 1 (by norm_num) (coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le_of_le p1 (natDegree_X_pow_le 1)) (by norm_num)))
    simpa using this
  · exact mem 3 le_rfl (by rw [coeff_mul_X_pow p 3 8]; exact p2)

lemma m3_smul : (maximalIdeal (Rg k) ^ 3) • (⊤ : Submodule (Rg k) (Mod k)) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  rintro f hf m -
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨s, hs, s0, s1, s3⟩ := exists_div (m3_le hf)
  rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨![⟨s, s0⟩ * v 0 + ⟨_, s1⟩ * v 1, -(⟨_, s3⟩ * v 0) + ⟨s, s0⟩ * v 1], ?_⟩
  ext i : 1
  fin_cases i
  · change phi k _ 0 = f * v 0
    rw [phi_zero]
    apply Subtype.ext
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, AddMemClass.coe_add,
      MulMemClass.coe_mul, NegMemClass.coe_neg, lt, map_neg, map_one, map_pow, hs, map_add]
    ring
  · change phi k _ 1 = f * v 1
    rw [phi_one]
    apply Subtype.ext
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, AddMemClass.coe_add,
      MulMemClass.coe_mul, NegMemClass.coe_neg, lt, map_neg, map_one, map_pow, hs, map_add]
    ring

instance : Nontrivial (Mod k) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro h
  have : (Pi.single 0 1 : Fin 2 → Rg k) ∈ LinearMap.range (phi k) := by rw [h]; trivial
  obtain ⟨v, hv⟩ := this
  have h0 := phi_zero v
  rw [hv, Pi.single_eq_same] at h0
  have h1 : (1 : Rg k) ∈ maximalIdeal (Rg k) := by
    rw [h0]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (lt_m _ _)) (Ideal.mul_mem_right _ _ (lt_m _ _))
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal (Rg k)).ne_top h1

lemma pd_ne_top : projectiveDimension (ModuleCat.of (Rg k) (Mod k)) ≠ ⊤ := by
  rw [projectiveDimension_ne_top_iff]
  refine ⟨1, ?_⟩
  have eq0 : (LinearMap.range (phi k)).mkQ.comp (phi k) = 0 := by
    ext v : 1
    simp
  let S := ModuleCat.shortComplexOfCompEqZero (phi k) (LinearMap.range (phi k)).mkQ eq0
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S ?_ phi_inj (Submodule.mkQ_surjective _)
    exact LinearMap.exact_iff.2 (Submodule.ker_mkQ _)
  have p1 : Projective S.X₁ := (IsProjective.iff_projective (Fin 2 → Rg k)).1 inferInstance
  have p2 : Projective S.X₂ := (IsProjective.iff_projective (Fin 2 → Rg k)).1 inferInstance
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

lemma finite_length : IsFiniteLength (Rg k) (Mod k) := by
  let I := maximalIdeal (Rg k) ^ 3
  have hI : I ≤ Module.annihilator (Rg k) (Mod k) := by
    intro f hf
    rw [Module.mem_annihilator]
    intro m
    have : f • m ∈ I • (⊤ : Submodule (Rg k) (Mod k)) := Submodule.smul_mem_smul hf trivial
    rwa [m3_smul, Submodule.mem_bot] at this
  have hne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal (Rg k)).ne_top
    (top_le_iff.1 (h ▸ Ideal.pow_le_self (by norm_num)))
  have : Nontrivial (Rg k ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  have : IsLocalRing (Rg k ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (Rg k ⧸ I) := by
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    refine ⟨3, ?_⟩
    have hm : maximalIdeal (Rg k ⧸ I) ≤ (maximalIdeal (Rg k)).map (Ideal.Quotient.mk I) := by
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Ideal.mem_map_of_mem _ ?_
      rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      exact fun h => hx (h.map _)
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    refine (Ideal.pow_right_mono hm 3).trans ?_
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  letI : Module (Rg k ⧸ I) (Mod k) :=
    Module.IsTorsionBySet.module (I := I) (fun m a => Module.mem_annihilator.1 (hI a.2) m)
  have : IsScalarTower (Rg k) (Rg k ⧸ I) (Mod k) := Module.IsTorsionBySet.isScalarTower _
  have : Module.Finite (Rg k ⧸ I) (Mod k) := Module.Finite.of_restrictScalars_finite (Rg k) _ _
  have : IsArtinian (Rg k ⧸ I) (Mod k) := inferInstance
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  refine ⟨inferInstance, ?_⟩
  exact (isArtinian_of_surjective_algebraMap (R := Rg k) (A := Rg k ⧸ I) (M := Mod k)
    Ideal.Quotient.mk_surjective).1 this

lemma dim_le : ringKrullDim (Rg k) ≤ 1 := by
  let t : Rg k := lt 1 L0
  have hrad : ∀ p : Ideal (Rg k), p.IsPrime → t ∈ p → maximalIdeal (Rg k) ≤ p := by
    intro p hp ht f hf
    rw [mem_m] at hf
    simp only [cf] at hf
    -- `f ^ 4 = t * (f ^ 4 / t)`
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.2
      (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hf)
    have hmem : PowerSeries.X ^ 3 * g ^ 4 ∈ Rg k := by
      have hc : ∀ n < 3, PowerSeries.coeff n (PowerSeries.X ^ 3 * g ^ 4) = 0 :=
        PowerSeries.X_pow_dvd_iff.1 (Dvd.intro _ rfl)
      exact ⟨⟨0, by rw [hc 0 (by norm_num)]; simp⟩, by rw [hc 1 (by norm_num)]; exact InL.zero,
        by rw [hc 2 (by norm_num)]; exact InE.zero⟩
    have h4 : f ^ 4 = t * ⟨_, hmem⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, t, lt, hg, map_one]
      ring
    exact hp.mem_of_pow_mem 4 (h4 ▸ Ideal.mul_mem_right _ _ ht)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have hmin : maximalIdeal (Rg k) ∈ (Ideal.span {t}).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, fun p hp _ => hrad p hp.1 ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem]; exact lt_m _ _
    · exact hp.2 (Ideal.mem_span_singleton_self t)
  have : (Ideal.span {t}).IsPrincipal := ⟨t, rfl⟩
  exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin

/-- Every system of parameters of `R` generates a principal ideal `xR` with `x ∈ 𝔪`. -/
lemma sop {d : ℕ} (x : Fin d → Rg k) (hx : IsSystemOfParameters (Rg k) x) :
    ∃ y ∈ maximalIdeal (Rg k), Ideal.span (Set.range x) = Ideal.span {y} := by
  obtain ⟨h1, h2⟩ := hx
  have hd : d ≤ 1 := by
    have := dim_le (k := k)
    rw [h1] at this
    exact_mod_cast this
  interval_cases d
  · refine ⟨0, zero_mem _, ?_⟩
    simp
  · refine ⟨x 0, ?_, ?_⟩
    · rw [← h2]
      exact Ideal.le_radical (Ideal.subset_span ⟨0, rfl⟩)
    · congr 1
      ext z
      simp [Fin.exists_fin_one, eq_comm]

theorem counterexample {d : ℕ} (x : Fin d → Rg k) (hx : IsSystemOfParameters (Rg k) x) :
    loewyLength (Rg k) (Mod k) < loewyLength (Rg k) (Rg k ⧸ Ideal.span (Set.range x)) := by
  have hM : loewyLength (Rg k) (Mod k) ≤ 3 := Nat.sInf_le m3_smul
  refine lt_of_le_of_lt hM ?_
  obtain ⟨y, hy, hxy⟩ := sop x hx
  have hiff : ∀ i, (maximalIdeal (Rg k) ^ i) •
      (⊤ : Submodule (Rg k) (Rg k ⧸ Ideal.span (Set.range x))) = ⊥ →
      maximalIdeal (Rg k) ^ i ≤ Ideal.span (Set.range x) := by
    intro i hi f hf
    have : f • (Ideal.Quotient.mk (Ideal.span (Set.range x)) 1) ∈ (maximalIdeal (Rg k) ^ i) •
      (⊤ : Submodule (Rg k) (Rg k ⧸ Ideal.span (Set.range x))) :=
        Submodule.smul_mem_smul hf trivial
    rw [hi, Submodule.mem_bot] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← this, Algebra.smul_def]
    simp
  have hne : {i : ℕ | (maximalIdeal (Rg k) ^ i) •
      (⊤ : Submodule (Rg k) (Rg k ⧸ Ideal.span (Set.range x))) = ⊥}.Nonempty := by
    obtain ⟨n, hn⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span (Set.range x))
      (IsNoetherian.noetherian _)
    rw [hx.2] at hn
    refine ⟨n, ?_⟩
    rw [Set.mem_setOf_eq, eq_bot_iff, Submodule.smul_le]
    rintro f hf m -
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [Submodule.mem_bot, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (hn hf)
  by_contra hlt
  have h3 := hiff _ (Nat.sInf_mem hne)
  refine not_m3_le y hy ?_
  rw [← hxy]
  exact (Ideal.pow_le_pow_right (not_lt.1 hlt)).trans h3

end Construction

/-- The Loewy Length Conjecture fails, already for a one-dimensional local ring with residue
field `ℂ`. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨d, x, hx, hle⟩ := h (Rg ℂ) (Mod ℂ) inferInstance finite_length pd_ne_top
  exact absurd hle (not_le.2 (counterexample x hx))

end Swarm
