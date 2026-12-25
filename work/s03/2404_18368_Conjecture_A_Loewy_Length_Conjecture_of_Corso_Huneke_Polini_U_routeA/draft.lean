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

lemma g_deg : (g k).natDegree = 16 := natDegree_X_pow_sub_C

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
  have h0 := congrArg (fun p => coeff p 0) h
  have h1 := congrArg (fun p => coeff p 1) h
  have h3 := congrArg (fun p => coeff p 3) h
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

open PowerSeries in
lemma coeff_one_mul' (f h : PowerSeries (K k)) : coeff 1 (f * h) =
    coeff 0 f * coeff 1 h + coeff 1 f * coeff 0 h := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

open PowerSeries in
lemma coeff_two_mul' (f h : PowerSeries (K k)) : coeff 2 (f * h) =
    coeff 0 f * coeff 2 h + coeff 1 f * coeff 1 h + coeff 2 f * coeff 0 h := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

open PowerSeries in
lemma coeff_three_mul' (f h : PowerSeries (K k)) : coeff 3 (f * h) =
    coeff 0 f * coeff 3 h + coeff 1 f * coeff 2 h + coeff 2 f * coeff 1 h
      + coeff 3 f * coeff 0 h := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

open PowerSeries in
lemma coeff_zero_mul' (f h : PowerSeries (K k)) : coeff 0 (f * h) = coeff 0 f * coeff 0 h := by
  simp

variable (k)

open PowerSeries in
/-- The ring `R = k + L t + E t² + t³ K⟦t⟧`, a subalgebra of `K⟦t⟧` over `k⟦t⟧`. -/
noncomputable def R : Subalgebra (PowerSeries k) (PowerSeries (K k)) where
  carrier := {f | (∃ c : k, coeff 0 f = q (C c)) ∧ InL (coeff 1 f) ∧ InE (coeff 2 f)}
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
    have h : ∀ n, coeff n (algebraMap (PowerSeries k) (PowerSeries (K k)) f)
        = q (C (coeff n f)) := by
      intro n
      change coeff n (PowerSeries.map (algebraMap k (K k)) f) = _
      rw [PowerSeries.coeff_map]; rfl
    refine ⟨⟨_, h 0⟩, ⟨coeff 1 f, 0, 0, by rw [h]; simp [lin]⟩, ?_⟩
    refine ⟨dp * C (coeff 2 f), ?_, ?_, by rw [h, map_mul]⟩
    · exact (natDegree_mul_le_of_le dp_deg (natDegree_C _).le).trans (by norm_num)
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le_of_le dp_deg (natDegree_C _).le) (by norm_num))

instance finiteK : Module.Finite k (K k) := (AdjoinRoot.powerBasis' (g_monic (k := k))).finite

open PowerSeries in
instance : Module.Finite (PowerSeries k) (PowerSeries (K k)) := by
  let b := Module.finBasis k (K k)
  let φ : (Fin (Module.finrank k (K k)) → PowerSeries k) →ₗ[PowerSeries k] PowerSeries (K k) :=
    Fintype.linearCombination (PowerSeries k) (fun i => PowerSeries.C (b i))
  refine Module.Finite.of_surjective φ ?_
  intro f
  refine ⟨fun i => PowerSeries.mk fun n => b.repr (coeff n f) i, ?_⟩
  ext n
  rw [Fintype.linearCombination_apply, map_sum]
  rw [← b.sum_repr (coeff n f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, PowerSeries.coeff_mul_C]
  change coeff n (PowerSeries.map (algebraMap k (K k)) _) * _ = _
  rw [PowerSeries.coeff_map, coeff_mk, Algebra.smul_def, b.sum_repr]

instance : IsNoetherianRing (R k) := by
  have : IsNoetherian (PowerSeries k) (PowerSeries (K k)) := inferInstance
  have h : IsNoetherian (PowerSeries k) (R k) :=
    isNoetherian_of_injective (R k).val.toLinearMap Subtype.val_injective
  exact isNoetherian_of_tower (PowerSeries k) h

end Construction
end Swarm
