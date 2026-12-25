import Mathlib

namespace Swarm
open PowerSeries

open scoped Pointwise

/-- The inclusion `ℤ^d → ℝ^d`. -/
def toReal {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ := fun i => (x i : ℝ)

/-- The lattice points of the dilate `k P`, for `k = 0, 1, 2, ...`. -/
def latticePoints {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) : Set (Fin d → ℤ) :=
  {x | toReal x ∈ (k : ℝ) • P}

/-- The character `χ_{kP}` of the permutation representation of a group of integral matrices on
the lattice points of `k P`: its value at `g` is the number of lattice points of `k P` fixed
by `g` (the trace of a permutation matrix is the number of fixed points). -/
noncomputable def permCharacter {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ)
    (g : GL (Fin d) ℤ) : ℤ :=
  (({x ∈ latticePoints P k | (g : Matrix (Fin d) (Fin d) ℤ).mulVec x = x}.ncard : ℕ) : ℤ)

/-- The equivariant `H^*`-series `φ_P[t]`, given by its character: for every `g`, the power series
`φ_P[t](g) = (∑_k χ_{kP}(g) t^k) * det(I - t ρ(g))`, where `ρ(g) = g` is the natural
representation. It is applied to `P` at height one and to its dilates `m P`; the lattice points
of `k (m P)` are those of `(k m) P`, at height `k m`, and the denominator is the same, because the
representation of `G` on the span of the lattice does not change under dilation. -/
noncomputable def hStarSeries {d : ℕ} (P : Set (Fin d → ℝ)) (g : GL (Fin d) ℤ) : ℤ⟦X⟧ :=
  (PowerSeries.mk fun k => permCharacter P k g) *
    ((Matrix.det (1 - (Polynomial.X : Polynomial ℤ) •
      (g : Matrix (Fin d) (Fin d) ℤ).map Polynomial.C) : Polynomial ℤ) : ℤ⟦X⟧)

/-- A power series of class functions on `G` is effective if every coefficient is the character
of a genuine finite-dimensional complex representation of `G`. -/
def IsEffective {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) (φ : GL (Fin d) ℤ → ℤ⟦X⟧) : Prop :=
  ∀ i : ℕ, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (r : Representation ℂ G W),
    ∀ g : G, LinearMap.trace ℂ W (r g) = ((coeff i (φ g) : ℤ) : ℂ)

/-- The setting of the paper: `G` acts on `ℤ^{n+1}` by integral matrices preserving the height
`ht : ℤ^{n+1} → ℤ` (a surjective linear map), and `P ⊆ ℝ^{n+1}` is a nonempty `G`-invariant
`n`-dimensional lattice polytope all of whose vertices are lattice points of height one. The
paper describes the height by its kernel `M₀`, a `G`-invariant sublattice of rank `n`, and a fixed
vector `α ∉ M₀ ⊗ ℝ`, and notes that the height is then `G`-invariant. -/
structure IsInvariantLatticePolytope {n : ℕ} (G : Subgroup (GL (Fin (n + 1)) ℤ))
    (ht : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ) (P : Set (Fin (n + 1) → ℝ)) : Prop where
  ht_surjective : Function.Surjective ht
  ht_invariant : ∀ g ∈ G, ∀ x, ht ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec x) = ht x
  nonempty : P.Nonempty
  isLatticePolytope : ∃ V : Finset (Fin (n + 1) → ℤ), (∀ v ∈ V, ht v = 1) ∧
    P = convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ)))
  dim_eq : Module.finrank ℝ (vectorSpan ℝ P) = n
  invariant : ∀ g ∈ G,
    ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).map (Int.cast : ℤ → ℝ)).mulVec '' P = P

/-- **Conjecture 8.7 (Effectiveness of dilates)** of O. Clarke, *The equivariant Ehrhart theory of
polytopes with order-two symmetries: Part II*, arXiv:2610.17988. Let `G` be a group of order two
acting on `ℤ^{n+1}` by integral matrices preserving the height, and let `P` be a `G`-invariant
`n`-dimensional lattice polytope at height one. If the equivariant `H^*`-series `φ_P` is
effective, then `φ_{mP}` is effective for each positive integer `m`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (G : Subgroup (GL (Fin (n + 1)) ℤ)), Nat.card G = 2 →
    ∀ (ht : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ) (P : Set (Fin (n + 1) → ℝ)),
      IsInvariantLatticePolytope G ht P → IsEffective G (hStarSeries P) →
        ∀ m : ℕ, 0 < m → IsEffective G (hStarSeries ((m : ℝ) • P))

/-! ### Part A: power series over `ℤ` -/

/-- `Dom F G` means `|F_i| ≤ G_i` for all coefficients. -/
def Dom (F G : ℤ⟦X⟧) : Prop := ∀ i, |coeff i F| ≤ coeff i G

/-- the `m`-section `∑ F_{mk} t^k` of a power series -/
noncomputable def sect (m : ℕ) (F : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun k => coeff (m * k) F

lemma Dom.mul {F G F' G' : ℤ⟦X⟧} (h : Dom F G) (h' : Dom F' G') : Dom (F * F') (G * G') := by
  intro i
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

lemma Dom.one : Dom 1 1 := by
  intro i
  rw [coeff_one]
  split_ifs <;> simp

lemma Dom.pow {F G : ℤ⟦X⟧} (h : Dom F G) (n : ℕ) : Dom (F ^ n) (G ^ n) := by
  induction n with
  | zero => simpa using Dom.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Dom.sect {F G : ℤ⟦X⟧} (h : Dom F G) (m : ℕ) : Dom (sect m F) (sect m G) := by
  intro i
  simpa [Swarm.sect] using h (m * i)

lemma sect_mul (m : ℕ) (hm : 0 < m) (c : ℤ) (F : ℤ⟦X⟧) :
    sect m ((1 + PowerSeries.C c * X ^ m) * F) = (1 + PowerSeries.C c * X) * sect m F := by
  ext k
  have e1 : (1 + PowerSeries.C c * X ^ m) * F = F + PowerSeries.C c * (X ^ m * F) := by ring
  have e2 : (1 + PowerSeries.C c * X) * sect m F
      = sect m F + PowerSeries.C c * (X ^ 1 * sect m F) := by ring
  rw [e2, sect, coeff_mk, e1, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
    coeff_X_pow_mul']
  cases k with
  | zero => simp [sect, hm.ne']
  | succ k =>
    have h1 : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
    have h2 : m * (k + 1) - m = m * k := by rw [Nat.mul_succ]; simp
    simp [sect, h1, h2]

lemma sect_mul_pow (m : ℕ) (hm : 0 < m) (c : ℤ) (n : ℕ) (F : ℤ⟦X⟧) :
    sect m ((1 + PowerSeries.C c * X ^ m) ^ n * F) = (1 + PowerSeries.C c * X) ^ n * sect m F := by
  induction n generalizing F with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, ih, sect_mul m hm, pow_succ, mul_assoc]

lemma sect_sub_pow (m : ℕ) (hm : 0 < m) (n : ℕ) (F : ℤ⟦X⟧) :
    sect m ((1 - X ^ m) ^ n * F) = (1 - X) ^ n * sect m F := by
  have := sect_mul_pow m hm (-1) n F
  simpa [sub_eq_add_neg] using this

lemma sect_add_pow (m : ℕ) (hm : 0 < m) (n : ℕ) (F : ℤ⟦X⟧) :
    sect m ((1 + X ^ m) ^ n * F) = (1 + X) ^ n * sect m F := by
  have := sect_mul_pow m hm 1 n F
  simpa using this

/-- `1 + t + ... + t^{m-1}` -/
noncomputable def geo (m : ℕ) : ℤ⟦X⟧ := ∑ i ∈ Finset.range m, X ^ i
/-- `1 - t + ... ± t^{m-1}` -/
noncomputable def alt (m : ℕ) : ℤ⟦X⟧ := ∑ i ∈ Finset.range m, (-X) ^ i

lemma geo_mul (m : ℕ) : geo m * (1 - X) = 1 - X ^ m := geom_sum_mul_neg _ _

lemma alt_mul (m : ℕ) (hm : Odd m) : alt m * (1 + X) = 1 + X ^ m := by
  have := geom_sum_mul_neg (-X : ℤ⟦X⟧) m
  rw [hm.neg_pow] at this
  simpa [alt] using this

lemma coeff_geo (m i : ℕ) : coeff i (geo m) = if i < m then 1 else 0 := by
  simp [geo, coeff_X_pow]

lemma coeff_alt (m i : ℕ) : coeff i (alt m) = if i < m then (-1) ^ i else 0 := by
  have : ∀ j : ℕ, ((-X : ℤ⟦X⟧)) ^ j = PowerSeries.C ((-1) ^ j) * X ^ j := by
    intro j; rw [neg_pow]; simp
  rw [alt, map_sum]
  simp only [this, coeff_C_mul, coeff_X_pow]
  simp

lemma dom_geo (m : ℕ) : Dom (geo m) (geo m) := by
  intro i; rw [coeff_geo]; split_ifs <;> simp

lemma dom_alt (m : ℕ) : Dom (alt m) (geo m) := by
  intro i; rw [coeff_geo, coeff_alt]; split_ifs <;> simp [abs_pow]

/-- odd dilates, in terms of power series -/
lemma odd_case (m p q : ℕ) (hm : Odd m) (A L : ℤ⟦X⟧)
    (h : Dom ((1 - X) ^ p * (1 + X) ^ q * L) ((1 - X) ^ (p + q) * A)) :
    Dom ((1 - X) ^ p * (1 + X) ^ q * sect m L) ((1 - X) ^ (p + q) * sect m A) := by
  have hm0 := hm.pos
  have e1 : (1 - X) ^ (p + q) * sect m A
      = sect m (geo m ^ (p + q) * ((1 - X) ^ (p + q) * A)) := by
    rw [← sect_sub_pow m hm0, ← mul_assoc, ← mul_pow, geo_mul]
  have e2 : (1 - X) ^ p * (1 + X) ^ q * sect m L
      = sect m ((geo m ^ p * alt m ^ q) * ((1 - X) ^ p * (1 + X) ^ q * L)) := by
    rw [mul_assoc, ← sect_add_pow m hm0, ← sect_sub_pow m hm0, ← geo_mul, ← alt_mul m hm]
    congr 1
    simp only [mul_pow]
    ring
  rw [e1, e2, pow_add (geo m)]
  exact ((((dom_geo m).pow p).mul ((dom_alt m).pow q)).mul h).sect m

/-- even dilates, in terms of power series; `hH` is nonnegativity of the numerator of the
Ehrhart series of the fixed polytope -/
lemma even_case (m p q : ℕ) (hm0 : 0 < m) (hm : Even m) (A L : ℤ⟦X⟧)
    (h : Dom ((1 - X) ^ p * (1 + X) ^ q * L) ((1 - X) ^ (p + q) * A))
    (hH : ∀ i, 0 ≤ coeff i ((1 - X ^ 2) ^ p * L)) :
    Dom ((1 - X) ^ p * (1 + X) ^ q * sect m L) ((1 - X) ^ (p + q) * sect m A) := by
  obtain ⟨r, hr⟩ := hm
  have hr0 : 0 < r := by omega
  set S' : ℤ⟦X⟧ := ∑ i ∈ Finset.range r, (X ^ 2) ^ i with hS'
  have hS1 : S' * (1 - X ^ 2) = 1 - X ^ m := by
    rw [hS', geom_sum_mul_neg, ← pow_mul]; congr 2; omega
  have hSS : S' * (1 + X) = geo m := by
    have h1 : (S' * (1 + X)) * (1 - X) = geo m * (1 - X) := by
      rw [geo_mul, ← hS1]; ring
    have hne : (1 - X : ℤ⟦X⟧) ≠ 0 := by
      intro h0
      have := congrArg (coeff 0) h0
      simp at this
    exact mul_right_cancel₀ hne h1
  have hS'n : Dom S' S' := by
    intro i
    have : 0 ≤ coeff i S' := by
      rw [hS', map_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [← pow_mul, coeff_X_pow]; split_ifs <;> simp
    rw [abs_of_nonneg this]
  have hHn : Dom ((1 - X ^ 2) ^ p * L) ((1 - X ^ 2) ^ p * L) := fun i => by
    rw [abs_of_nonneg (hH i)]
  have hB : Dom (1 + X ^ m) (geo m * (1 + X)) := by
    intro i
    rw [mul_add, mul_one, map_add, map_add, coeff_geo, coeff_one, coeff_X_pow]
    cases i with
    | zero =>
      have : (0:ℕ) ≠ m := by omega
      simp [this, hm0]
    | succ i =>
      rw [coeff_succ_mul_X, coeff_geo]
      split_ifs <;> first | contradiction | omega | simp
  have e1 : (1 - X) ^ (p + q) * sect m A
      = sect m (geo m ^ (p + q) * ((1 - X) ^ (p + q) * A)) := by
    rw [← sect_sub_pow m hm0, ← mul_assoc, ← mul_pow, geo_mul]
  have e2 : (1 - X) ^ p * (1 + X) ^ q * sect m L
      = sect m ((S' ^ p * ((1 - X ^ 2) ^ p * L)) * (1 + X ^ m) ^ q) := by
    rw [mul_assoc, ← sect_add_pow m hm0, ← sect_sub_pow m hm0, ← hS1]
    congr 1
    simp only [mul_pow]
    ring
  have e3 : (S' ^ p * ((1 - X ^ 2) ^ p * L)) * (geo m * (1 + X)) ^ q
      = geo m ^ (p + q) * ((1 - X) ^ p * (1 + X) ^ q * L) := by
    rw [pow_add, ← hSS, show (1 - X ^ 2 : ℤ⟦X⟧) = (1 - X) * (1 + X) by ring]
    simp only [mul_pow]
    ring
  have d1 := ((hS'n.pow p).mul hHn).mul (hB.pow q)
  rw [e3] at d1
  have d2 := ((dom_geo m).pow (p + q)).mul h
  have d3 : Dom ((S' ^ p * ((1 - X ^ 2) ^ p * L)) * (1 + X ^ m) ^ q)
      (geo m ^ (p + q) * ((1 - X) ^ (p + q) * A)) :=
    fun i => (d1 i).trans ((le_abs_self _).trans (d2 i))
  rw [e1, e2]
  exact d3.sect m

/-! ### Part B: nonnegativity of the numerator of the Ehrhart series (Stanley) -/

section Stanley
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- graded counting series of a set `Z` -/
noncomputable def gen (gr : E →ₗ[ℝ] ℝ) (Z : Set E) : ℤ⟦X⟧ :=
  PowerSeries.mk fun k => (({x ∈ Z | gr x = k}.ncard : ℕ) : ℤ)

lemma gen_peel (gr : E →ₗ[ℝ] ℝ) (Z : Set E) (u : E) (hu : gr u = 2)
    (hfin : ∀ k : ℕ, {x ∈ Z | gr x = k}.Finite) (h0 : ∀ x ∈ Z, 0 ≤ gr x)
    (hZ : ∀ x ∈ Z, x + u ∈ Z) :
    (1 - X ^ 2) * gen gr Z = gen gr {x ∈ Z | x - u ∉ Z} := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [gen, coeff_mk]
  by_cases hk : 2 ≤ k
  · rw [ite_eq_left hk]
    have hsplit : {x ∈ Z | gr x = k}
        = {x ∈ {x ∈ Z | x - u ∉ Z} | gr x = k} ∪
          (fun x => x + u) '' {x ∈ Z | gr x = ((k - 2 : ℕ) : ℝ)} := by
      ext x
      simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hg⟩
        by_cases hxu : x - u ∈ Z
        · right
          refine ⟨x - u, ⟨hxu, ?_⟩, by simp⟩
          rw [map_sub, hg, hu]; push_cast [hk]; ring
        · left; exact ⟨⟨hx, hxu⟩, hg⟩
      · rintro (⟨⟨hx, _⟩, hg⟩ | ⟨y, ⟨hy, hg⟩, rfl⟩)
        · exact ⟨hx, hg⟩
        · refine ⟨hZ y hy, ?_⟩
          rw [map_add, hg, hu]; push_cast [hk]; ring
    have hdis : Disjoint {x ∈ {x ∈ Z | x - u ∉ Z} | gr x = k}
          ((fun x => x + u) '' {x ∈ Z | gr x = ((k - 2 : ℕ) : ℝ)}) := by
      rw [Set.disjoint_left]
      rintro x hx ⟨y, hy, rfl⟩
      simp only [Set.mem_ofPred_eq] at hx hy
      apply hx.1.2
      simpa using hy.1
    have hf1 : {x ∈ {x ∈ Z | x - u ∉ Z} | gr x = k}.Finite :=
      (hfin k).subset (fun x hx => ⟨hx.1.1, hx.2⟩)
    rw [hsplit, Set.ncard_union_eq hdis hf1 ((hfin _).image _),
      Set.ncard_image_of_injective _ (add_left_injective u)]
    push_cast; ring
  · rw [ite_eq_right hk, sub_zero]
    congr 2
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hg⟩
      refine ⟨⟨hx, fun h => ?_⟩, hg⟩
      have := h0 _ h
      rw [map_sub, hg, hu] at this
      have hk' : (k : ℝ) < 2 := by exact_mod_cast not_le.mp hk
      linarith
    · rintro ⟨⟨hx, _⟩, hg⟩; exact ⟨hx, hg⟩

/-- the half-open condition on one coordinate -/
def HO (w t : ℝ) : Prop := 0 < t ∨ (t = 0 ∧ 0 < w)

lemma HO.nonneg {w t : ℝ} (h : HO w t) : 0 ≤ t := by
  rcases h with h | h
  · exact h.le
  · exact h.1.ge

lemma HO.add_one {w t : ℝ} (h : HO w t) : HO w (t + 1) := Or.inl (by linarith [h.nonneg])

/-- lattice points of the half-open simplicial cone of a basis -/
def HC (Λ : AddSubgroup E) {κ : Type*} (b : Module.Basis κ ℝ E) (w : E) : Set E :=
  {x | x ∈ Λ ∧ ∀ i, HO (b.repr w i) (b.repr x i)}

/-- points of the half-open cone with coordinates in `J` in the first cell -/
def ZJ (Λ : AddSubgroup E) {κ : Type*} (b : Module.Basis κ ℝ E) (w : E) (J : Finset κ) : Set E :=
  {x | x ∈ HC Λ b w ∧ ∀ j ∈ J, ¬ HO (b.repr w j) (b.repr x j - 1)}

lemma gen_HC (Λ : AddSubgroup E) {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ E) (w : E)
    (gr : E →ₗ[ℝ] ℝ) (hb : ∀ i, b i ∈ Λ) (hgr : ∀ i, gr (b i) = 2)
    (hfin : ∀ k : ℕ, {x ∈ HC Λ b w | gr x = k}.Finite) (J : Finset κ) :
    (1 - X ^ 2) ^ J.card * gen gr (HC Λ b w) = gen gr (ZJ Λ b w J) := by
  classical
  have hpos : ∀ x ∈ HC Λ b w, 0 ≤ gr x := by
    intro x hx
    rw [← b.sum_repr x, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_smul, hgr, smul_eq_mul]
    have := (hx.2 i).nonneg
    positivity
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1
    ext x; simp [ZJ]
  | insert j J hj ih =>
    have hfJ : ∀ k : ℕ, {x ∈ ZJ Λ b w J | gr x = k}.Finite := fun k =>
      (hfin k).subset fun x hx => ⟨hx.1.1, hx.2⟩
    rw [Finset.card_insert_of_notMem hj, pow_succ', mul_assoc, ih,
      gen_peel gr (ZJ Λ b w J) (b j) (hgr j) hfJ (fun x hx => hpos x hx.1)]
    · congr 1
      ext x
      simp only [ZJ, HC, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨⟨hx, hx1⟩, hx2⟩, hn⟩
        refine ⟨⟨hx, hx1⟩, fun hj1 => hn ⟨⟨Λ.sub_mem hx (hb j), fun i => ?_⟩, fun i hi => ?_⟩, hx2⟩
        · by_cases hij : j = i
          · subst hij; simpa using hj1
          · simpa [Finsupp.single_apply, hij] using hx1 i
        · have hij : j ≠ i := fun h => hj (h ▸ hi)
          simpa [Finsupp.single_apply, hij] using hx2 i hi
      · rintro ⟨⟨hx, hx1⟩, hj1, hx2⟩
        refine ⟨⟨⟨hx, hx1⟩, hx2⟩, fun h => hj1 ?_⟩
        simpa using h.1.2 j
    · rintro x ⟨⟨hx, hx1⟩, hx2⟩
      refine ⟨⟨Λ.add_mem hx (hb j), fun i => ?_⟩, fun i hi => ?_⟩
      · by_cases hij : j = i
        · subst hij; simpa using (hx1 j).add_one
        · simpa [Finsupp.single_apply, hij] using hx1 i
      · have hij : j ≠ i := fun h => hj (h ▸ hi)
        simpa [Finsupp.single_apply, hij] using hx2 i hi

/-- a finite union of proper subspaces misses a vector -/
lemma exists_avoid {V : Type*} [AddCommGroup V] [Module ℝ V] {τ : Type*} [Finite τ]
    (S : τ → Submodule ℝ V) (hS : ∀ i, S i ≠ ⊤) : ∃ x, ∀ i, x ∉ S i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := S)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hcon x))
  exact hS i hi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- index sets of bases among the vectors `u i` -/
def Bas (u : ι → E) : Type _ :=
  {s : Finset ι // LinearIndependent ℝ (fun i : s => u i) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range fun i : s => u i)}

noncomputable instance (u : ι → E) : Fintype (Bas u) := by
  classical exact inferInstanceAs (Fintype {s : Finset ι // _})

/-- the basis -/
noncomputable def Bas.b {u : ι → E} (s : Bas u) : Module.Basis s.1 ℝ E :=
  Module.Basis.mk s.2.1 s.2.2

lemma Bas.b_apply {u : ι → E} (s : Bas u) (i : s.1) : s.b i = u i := by simp [Bas.b]

/-- the linear functional with value `c i` on `u i`, `i ∈ s` -/
noncomputable def Bas.φ {u : ι → E} (s : Bas u) (c : ι → ℝ) : E →ₗ[ℝ] ℝ :=
  s.b.constr ℝ (fun i => c i)

lemma Bas.φ_apply {u : ι → E} (s : Bas u) (c : ι → ℝ) (i : ι) (hi : i ∈ s.1) :
    s.φ c (u i) = c i := by
  have := s.b.constr_basis ℝ (fun i : s.1 => c i) ⟨i, hi⟩
  rwa [s.b_apply] at this

lemma Bas.φ_eq {u : ι → E} (s : Bas u) (c : ι → ℝ) (y : E) :
    s.φ c y = ∑ i : s.1, s.b.repr y i * c i := by
  simp [Bas.φ, Module.Basis.constr_apply_fintype]

/-- dual feasibility -/
def Bas.D {u : ι → E} (s : Bas u) (c : ι → ℝ) : Prop := ∀ j ∉ s.1, s.φ c (u j) < c j

/-- open cone -/
def Bas.O {u : ι → E} (s : Bas u) (y : E) : Prop := ∀ i, 0 < s.b.repr y i

lemma cost_le {u : ι → E} {c : ι → ℝ} {y : E} (s s' : Bas u) (hD : s.D c) (hO : s'.O y) :
    s.φ c y ≤ s'.φ c y ∧ (s.φ c y = s'.φ c y → s'.1 ⊆ s.1) := by
  have e : s.φ c y = ∑ i : s'.1, s'.b.repr y i * s.φ c (u i) := by
    conv_lhs => rw [← s'.b.sum_repr y, map_sum]
    simp [s'.b_apply]
  have hle : ∀ i : ι, s.φ c (u i) ≤ c i := by
    intro i
    by_cases hi : i ∈ s.1
    · exact (s.φ_apply c i hi).le
    · exact (hD i hi).le
  have hle' : ∀ i ∈ (Finset.univ : Finset s'.1),
      s'.b.repr y i * s.φ c (u i) ≤ s'.b.repr y i * c i :=
    fun i _ => mul_le_mul_of_nonneg_left (hle i) (hO i).le
  rw [e, s'.φ_eq c y]
  refine ⟨Finset.sum_le_sum hle', fun h i hi => ?_⟩
  have := (Finset.sum_eq_sum_iff_of_le hle').1 h ⟨i, hi⟩ (Finset.mem_univ _)
  by_contra hn
  have h1 := hD i hn
  have h2 := hO ⟨i, hi⟩
  have := mul_left_cancel₀ h2.ne' this
  simp only at this
  linarith

lemma bas_unique {u : ι → E} {c : ι → ℝ} {y : E} (s s' : Bas u) (hD : s.D c) (hO : s.O y)
    (hD' : s'.D c) (hO' : s'.O y) : s = s' := by
  have h1 := cost_le s s' hD hO'
  have h2 := cost_le s' s hD' hO
  have h := le_antisymm h1.1 h2.1
  exact Subtype.ext (Finset.Subset.antisymm (h2.2 h.symm) (h1.2 h))

/-- `y` lies in no proper subspace spanned by some of the `u i` -/
def Gen (u : ι → E) (y : E) : Prop :=
  ∀ J : Finset ι, Submodule.span ℝ (u '' (J : Set ι)) ≠ ⊤ → y ∉ Submodule.span ℝ (u '' (J : Set ι))

lemma caratheodory {u : ι → E} (c : ι → ℝ) {y : E} (hy : Gen u y) (gr : E →ₗ[ℝ] ℝ)
    (hgr : ∀ i, gr (u i) = 2) (N : ℕ) : ∀ l : ι → ℝ, (∀ i, 0 ≤ l i) → ∑ i, l i • u i = y →
    (Finset.univ.filter fun i => l i ≠ 0).card ≤ N →
    ∃ s : Bas u, s.O y ∧ s.φ c y ≤ ∑ i, l i * c i := by
  induction N with
  | zero | succ N ih => ?_
  all_goals
    intro l hl hs hN
    set J := Finset.univ.filter fun i => l i ≠ 0 with hJ
    have hsJ : ∑ i ∈ J, l i • u i = y := by
      rw [← hs, hJ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : l i = 0 <;> simp [h]
    have hspan : Submodule.span ℝ (u '' (J : Set ι)) = ⊤ := by
      by_contra hne
      refine hy J hne ?_
      rw [← hsJ]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    by_cases hind : LinearIndependent ℝ (fun i : J => u i)
    · let s : Bas u := ⟨J, hind, by
        rw [← hspan]
        apply Submodule.span_mono
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩⟩
      have hrep : ∀ i : s.1, s.b.repr y i = l i := by
        intro i
        have : y = ∑ i : s.1, (l i) • s.b i := by
          rw [← hsJ, ← Finset.sum_coe_sort J]
          simp only [s.b_apply]
          rfl
        rw [this, s.b.repr_sum_self]
      refine ⟨s, fun i => ?_, ?_⟩
      · rw [hrep]
        have := (Finset.mem_filter.1 i.2).2
        exact lt_of_le_of_ne (hl i) (Ne.symm this)
      · rw [s.φ_eq]
        simp only [hrep]
        apply le_of_eq
        change ∑ i : J, l i * c i = _
        rw [Finset.sum_coe_sort J (fun i => l i * c i), hJ, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : l i = 0 <;> simp [h]
    · rw [Fintype.not_linearIndependent_iff] at hind
      obtain ⟨g, hg0, i0, hi0⟩ := hind
      have key : ∃ μ : ι → ℝ, (∀ i ∉ J, μ i = 0) ∧ ∑ i, μ i • u i = 0 ∧ (∃ i, μ i ≠ 0) ∧
          0 ≤ ∑ i, μ i * c i := by
        let μ : ι → ℝ := fun i => if h : i ∈ J then g ⟨i, h⟩ else 0
        have a1 : ∀ i ∉ J, μ i = 0 := fun i hi => by simp [μ, hi]
        have a2 : ∑ i, μ i • u i = 0 := by
          rw [← hg0, ← Finset.sum_subset (Finset.subset_univ J)
            (fun i _ hi => by rw [a1 i hi, zero_smul]), ← Finset.sum_coe_sort J]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [μ]
        have a3 : ∃ i, μ i ≠ 0 := ⟨i0, by simpa [μ] using hi0⟩
        rcases le_total 0 (∑ i, μ i * c i) with h | h
        · exact ⟨μ, a1, a2, a3, h⟩
        · refine ⟨-μ, fun i hi => by simp [a1 i hi], by simp [a2], ?_, by simpa using h⟩
          obtain ⟨i, hi⟩ := a3
          exact ⟨i, by simpa using hi⟩
      obtain ⟨μ, a1, a2, ⟨i1, hi1⟩, a4⟩ := key
      have hsum : ∑ i, μ i = 0 := by
        have := congrArg gr a2
        simp only [map_sum, map_smul, hgr, smul_eq_mul, map_zero, ← Finset.sum_mul] at this
        linarith
      have hpos : (Finset.univ.filter fun i => 0 < μ i).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
        have := (Finset.sum_eq_zero_iff_of_nonpos
          (fun i _ => not_lt.1 (hne (Finset.mem_univ i)))).1 hsum i1 (Finset.mem_univ _)
        exact hi1 this
      obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun i => l i / μ i) hpos
      have hk' : 0 < μ k := (Finset.mem_filter.1 hk).2
      set t := l k / μ k with ht
      have ht0 : 0 ≤ t := div_nonneg (hl k) hk'.le
      have hkJ : k ∈ J := by
        by_contra h; exact hk'.ne' (a1 k h)
      have hl' : ∀ i, 0 ≤ l i - t * μ i := by
        intro i
        by_cases hi : 0 < μ i
        · have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
          have := (le_div_iff₀ hi).1 this
          linarith
        · have := mul_nonneg ht0 (neg_nonneg.2 (not_lt.1 hi))
          linarith [hl i]
      have hlk : l k - t * μ k = 0 := by rw [ht]; field_simp; ring
      have hlt : (Finset.univ.filter fun i => l i - t * μ i ≠ 0).card < J.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun h => ?_⟩
        · by_contra hiJ
          have h1 : l i = 0 := by
            by_contra h; exact hiJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          exact (Finset.mem_filter.1 hi).2 (by simp [h1, a1 i hiJ])
        · rw [← h] at hkJ
          exact (Finset.mem_filter.1 hkJ).2 hlk
      first
      | omega
      | obtain ⟨s, hs1, hs2⟩ := ih (fun i => l i - t * μ i) hl' (by
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, a2, hs]
          simp) (by omega)
        refine ⟨s, hs1, hs2.trans ?_⟩
        have : ∑ i, (l i - t * μ i) * c i = ∑ i, l i * c i - t * ∑ i, μ i * c i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]
        have := mul_nonneg ht0 a4
        linarith

lemma sum_step {M : Type*} [AddCommGroup M] [Module ℝ M] (s : Finset ι) (r : s → ℝ) (δ : ℝ)
    (j : ι) (f : ι → M) :
    ∑ i, ((if h : i ∈ s then r ⟨i, h⟩ else 0) + if i = j then δ else 0) • f i
      = ∑ i : s, r i • f i + δ • f j := by
  simp only [add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => by simp [hi]), ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · simp

lemma bas_exists {u : ι → E} (c : ι → ℝ) (hc : ∀ s : Bas u, ∀ j ∉ s.1, s.φ c (u j) ≠ c j)
    {y : E} (hy : Gen u y) (gr : E →ₗ[ℝ] ℝ) (hgr : ∀ i, gr (u i) = 2)
    (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hs : ∑ i, l i • u i = y) :
    ∃ s : Bas u, s.O y ∧ s.D c := by
  classical
  obtain ⟨s0, h0, _⟩ := caratheodory c hy gr hgr _ l hl hs le_rfl
  obtain ⟨s, hsF, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun s : Bas u => s.O y)
    (fun s => s.φ c y) ⟨s0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  have hsO : s.O y := (Finset.mem_filter.1 hsF).2
  refine ⟨s, hsO, fun j hj => ?_⟩
  by_contra hlt
  have hgt : c j < s.φ c (u j) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm (hc s j hj))
  -- small step
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : s.1, 0 < s.b.repr y i - δ * s.b.repr (u j) i := by
    have h1 : ∀ i : s.1, ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < s.b.repr y i - δ * s.b.repr (u j) i := by
      intro i
      have hcont : Continuous fun δ : ℝ => s.b.repr y i - δ * s.b.repr (u j) i := by fun_prop
      have := (hcont.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa using hsO i))
      exact this.filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, h2, h3⟩ := ((Filter.eventually_all.2 h1).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  let l' : ι → ℝ := fun i => (if h : i ∈ s.1 then s.b.repr y ⟨i, h⟩ - δ * s.b.repr (u j) ⟨i, h⟩
    else 0) + if i = j then δ else 0
  have hsumE := sum_step s.1 (fun i => s.b.repr y i - δ * s.b.repr (u j) i) δ j u
  have hsumR := sum_step s.1 (fun i => s.b.repr y i - δ * s.b.repr (u j) i) δ j c
  obtain ⟨s', hs'O, hs'⟩ := caratheodory c hy gr hgr _ l' (fun i => by
      simp only [l']
      refine add_nonneg ?_ (by split_ifs <;> linarith)
      split_ifs with h
      · exact (hδ ⟨i, h⟩).le
      · exact le_rfl) (by
      rw [show (∑ i, l' i • u i) = _ from hsumE]
      have e1 := s.b.sum_repr y
      have e2 := s.b.sum_repr (u j)
      simp only [s.b_apply] at e1 e2
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, e1, e2]
      simp) le_rfl
  have hcost : ∑ i, l' i * c i = s.φ c y + δ * (c j - s.φ c (u j)) := by
    simp only [smul_eq_mul] at hsumR
    rw [show (∑ i, l' i * c i) = _ from hsumR, s.φ_eq c y, s.φ_eq c (u j)]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have h5 := hmin s' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'O⟩)
  have h6 : δ * (c j - s.φ c (u j)) < 0 := mul_neg_of_pos_of_neg hδ0 (by linarith)
  linarith

/-- the cone generated by the `u i` -/
def cone (u : ι → E) : Set E := {x | ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i • u i = x}

set_option maxHeartbeats 2000000 in
/-- **Stanley nonnegativity**: the numerator over `(1 - t^2)^dim` of the counting series of the
lattice points in a full-dimensional cone generated by lattice vectors of height two. -/
lemma stanley (Λ : AddSubgroup E) (u : ι → E) (gr : E →ₗ[ℝ] ℝ)
    (hu : ∀ i, u i ∈ Λ) (hgr : ∀ i, gr (u i) = 2)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (hfin : ∀ k : ℕ, {x ∈ {x | x ∈ Λ ∧ x ∈ cone u} | gr x = k}.Finite) (n : ℕ) :
    0 ≤ coeff n ((1 - X ^ 2) ^ (Module.finrank ℝ E) * gen gr {x | x ∈ Λ ∧ x ∈ cone u}) := by
  classical
  -- generic cost
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ s : Bas u, ∀ j ∉ s.1, s.φ c (u j) ≠ c j := by
    let S : {q : Bas u × ι // q.2 ∉ q.1.1} → Submodule ℝ (ι → ℝ) := fun q =>
      LinearMap.ker ((∑ i : q.1.1.1, (q.1.1.b.repr (u q.1.2) i) • LinearMap.proj (R := ℝ)
        (φ := fun _ : ι => ℝ) (i : ι)) - LinearMap.proj q.1.2)
    obtain ⟨c, hc⟩ := exists_avoid S (by
      rintro ⟨⟨s, j⟩, hj⟩ htop
      have : (Pi.single j 1 : ι → ℝ) ∈ S ⟨⟨s, j⟩, hj⟩ := by rw [htop]; trivial
      simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_eq_same] at this
      rw [Finset.sum_eq_zero] at this
      · norm_num at this
      · intro i _
        have : (i : ι) ≠ j := fun h => hj (h ▸ i.2)
        simp [Pi.single_apply, this])
    refine ⟨c, fun s j hj h => hc ⟨⟨s, j⟩, hj⟩ ?_⟩
    simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [← s.φ_eq c (u j), h, sub_self]
  -- generic direction in the cone
  obtain ⟨w, hw, a, ha, haw⟩ : ∃ w, Gen u w ∧ w ∈ cone u := by
    let T := {J : Finset ι // Submodule.span ℝ (u '' (J : Set ι)) ≠ ⊤}
    obtain ⟨w', hw'⟩ := exists_avoid (fun J : T => Submodule.span ℝ (u '' (J.1 : Set ι)))
      (fun J => J.2)
    have : w' ∈ Submodule.span ℝ (Set.range u) := by rw [hspan]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
    let z := ∑ i, u i
    have h1 : ∀ J : T, ∀ᶠ M : ℝ in Filter.atTop,
        w' + M • z ∉ Submodule.span ℝ (u '' (J.1 : Set ι)) := by
      intro J
      by_cases hz : z ∈ Submodule.span ℝ (u '' (J.1 : Set ι))
      · refine Filter.Eventually.of_forall fun M h => hw' J ?_
        have := Submodule.sub_mem _ h (Submodule.smul_mem _ M hz)
        simpa using this
      · by_cases hex : ∃ M0 : ℝ, w' + M0 • z ∈ Submodule.span ℝ (u '' (J.1 : Set ι))
        · obtain ⟨M0, hM0⟩ := hex
          filter_upwards [Filter.eventually_gt_atTop M0] with M hM h
          apply hz
          have h2 := Submodule.sub_mem _ h hM0
          have h3 : w' + M • z - (w' + M0 • z) = (M - M0) • z := by rw [sub_smul]; abel
          rw [h3] at h2
          exact (Submodule.smul_mem_iff _ (sub_pos.2 hM).ne').1 h2
        · push Not at hex
          exact Filter.Eventually.of_forall hex
    have h2 : ∀ i, ∀ᶠ M : ℝ in Filter.atTop, 0 ≤ a i + M := fun i => by
      filter_upwards [Filter.eventually_ge_atTop (-a i)] with M hM; linarith
    have : Finite T := inferInstanceAs (Finite {J : Finset ι // _})
    obtain ⟨M, hM1, hM2⟩ :=
      ((Filter.eventually_all.2 h1).and (Filter.eventually_all.2 h2)).exists
    refine ⟨w' + M • z, fun J hJ => hM1 ⟨J, hJ⟩, fun i => a i + M, hM2, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib, ha, z, Finset.smul_sum]
  -- half-open cones
  have hHO : ∀ (s : Bas u) x, (∀ i, HO (s.b.repr w i) (s.b.repr x i)) →
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), s.O (x + ε • w) := by
    intro s x hx
    refine Filter.eventually_all.2 fun i => ?_
    rcases hx i with h | ⟨h, h'⟩
    · have hcont : Continuous fun ε : ℝ => s.b.repr x i + ε * s.b.repr w i := by fun_prop
      have := (hcont.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa using h))
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε
      simpa using hε
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have := mul_pos (Set.mem_Ioi.1 hε) h'
      simpa [h] using this
  have hnHO : ∀ (s : Bas u) x, ¬ (∀ i, HO (s.b.repr w i) (s.b.repr x i)) →
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ¬ s.O (x + ε • w) := by
    intro s x hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    simp only [HO, not_or, not_and, not_lt] at hi
    rcases lt_or_eq_of_le hi.1 with h | h
    · have hcont : Continuous fun ε : ℝ => s.b.repr x i + ε * s.b.repr w i := by fun_prop
      have := (hcont.tendsto 0).eventually_lt_const (u := 0) (by simpa using h)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε hO
      have := hO i
      simp at this
      linarith
    · filter_upwards [self_mem_nhdsWithin] with ε hε hO
      have h1 := hO i
      have h2 := mul_nonneg (Set.mem_Ioi.1 hε).le (neg_nonneg.2 (hi.2 h))
      simp [h] at h1
      linarith
  have huniq : ∀ x ∈ cone u, ∃! s : Bas u, s.D c ∧ ∀ i, HO (s.b.repr w i) (s.b.repr x i) := by
    rintro x ⟨l, hl, hlx⟩
    have hg : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), Gen u (x + ε • w) := by
      refine Filter.eventually_all.2 fun J => ?_
      by_cases hJ : Submodule.span ℝ (u '' (J : Set ι)) = ⊤
      · exact Filter.Eventually.of_forall fun ε h => absurd hJ h
      have hwJ := hw J hJ
      by_cases hex : ∃ ε0 : ℝ, 0 < ε0 ∧ x + ε0 • w ∈ Submodule.span ℝ (u '' (J : Set ι))
      · obtain ⟨ε0, h0, hε0⟩ := hex
        filter_upwards [(eventually_ne_nhds h0.ne).filter_mono nhdsWithin_le_nhds] with ε hε _ h
        apply hwJ
        have h2 := Submodule.sub_mem _ h hε0
        have h3 : x + ε • w - (x + ε0 • w) = (ε - ε0) • w := by rw [sub_smul]; abel
        rw [h3] at h2
        exact (Submodule.smul_mem_iff _ (sub_ne_zero.2 hε)).1 h2
      · filter_upwards [self_mem_nhdsWithin] with ε hε _ h
        exact hex ⟨ε, hε, h⟩
    have hex : ∃ s : Bas u, s.D c ∧ ∀ i, HO (s.b.repr w i) (s.b.repr x i) := by
      by_contra hcon
      push Not at hcon
      have h1 : ∀ s : Bas u, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ¬ (s.O (x + ε • w) ∧ s.D c) := by
        intro s
        by_cases hD : s.D c
        · filter_upwards [hnHO s x (by simpa using hcon s hD)] with ε hε h
          exact hε h.1
        · exact Filter.Eventually.of_forall fun ε h => hD h.2
      obtain ⟨ε, ⟨h2, h3⟩, h4⟩ :=
        (((Filter.eventually_all.2 h1).and hg).and self_mem_nhdsWithin).exists
      have h4' : 0 < ε := h4
      obtain ⟨s, hs1, hs2⟩ := bas_exists c hc h3 gr hgr (fun i => l i + ε * a i)
        (fun i => add_nonneg (hl i) (mul_nonneg h4'.le (ha i))) (by
          simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hlx, haw])
      exact h2 s ⟨hs1, hs2⟩
    obtain ⟨s, hs⟩ := hex
    refine ⟨s, hs, fun s' hs' => ?_⟩
    obtain ⟨ε, h1, h2⟩ := ((hHO s x hs.2).and (hHO s' x hs'.2)).exists
    exact bas_unique s' s hs'.1 h2 hs.1 h1
  -- half-open cones lie in the cone
  have hsub : ∀ (s : Bas u) x, (∀ i, HO (s.b.repr w i) (s.b.repr x i)) → x ∈ cone u := by
    intro s x hx
    refine ⟨fun i => if h : i ∈ s.1 then s.b.repr x ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact (hx _).nonneg
      · exact le_rfl
    · rw [← Finset.sum_subset (Finset.subset_univ s.1)
        (fun i _ hi => by simp [hi]), ← Finset.sum_coe_sort s.1]
      conv_rhs => rw [← s.b.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [s.b_apply]
  have hfin' : ∀ (s : Bas u) (k : ℕ), {x ∈ HC Λ s.b w | gr x = k}.Finite := fun s k =>
    (hfin k).subset fun x hx => ⟨⟨hx.1.1, hsub s x hx.1.2⟩, hx.2⟩
  have hsum : gen gr {x | x ∈ Λ ∧ x ∈ cone u}
      = ∑ s ∈ Finset.univ.filter (fun s : Bas u => s.D c), gen gr (HC Λ s.b w) := by
    ext k
    rw [map_sum]
    simp only [gen, coeff_mk]
    rw [← Nat.cast_sum]
    congr 1
    rw [Set.ncard_eq_toFinset_card _ (hfin k)]
    have h1 : ∀ s : Bas u, {x ∈ HC Λ s.b w | gr x = k}.ncard = ((hfin k).toFinset.filter
        fun x => ∀ i, HO (s.b.repr w i) (s.b.repr x i)).card := by
      intro s
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [HC, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, hsub s x h2⟩, h3⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
    simp only [h1, Finset.card_filter]
    rw [Finset.sum_comm, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := huniq x ((Set.Finite.mem_toFinset _).1 hx).1.2
    rw [Finset.sum_eq_single s]
    · rw [ite_eq_left hs2]
    · intro s' hs' hne
      rw [ite_eq_right]
      intro h
      exact hne (hs3 s' ⟨(Finset.mem_filter.1 hs').2, h⟩)
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs1⟩) h
  rw [hsum, Finset.mul_sum, map_sum]
  refine Finset.sum_nonneg fun s _ => ?_
  have hcard : Module.finrank ℝ E = (Finset.univ : Finset s.1).card := by
    rw [Module.finrank_eq_card_basis s.b]; rfl
  rw [hcard, gen_HC Λ s.b w gr (fun i => by rw [s.b_apply]; exact hu _)
    (fun i => by rw [s.b_apply]; exact hgr _) (hfin' s)]
  simp [gen]
end Stanley

/-! ### Part C: involutions and representations of a group of order two -/

lemma charpolyRev_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℤ) :
    (Matrix.diagonal d).charpolyRev = ∏ i, (1 - Polynomial.X * Polynomial.C (d i)) := by
  rw [Matrix.charpolyRev, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- the reversed characteristic polynomial of an integral involution -/
lemma charpolyRev_invol {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hM : M * M = 1) :
    ∃ q, Module.finrank ℝ (LinearMap.ker ((M.map (Int.cast : ℤ → ℝ)).mulVecLin - 1)) + q = d ∧
      ((M.charpolyRev : Polynomial ℤ) : ℤ⟦X⟧) =
        (1 - X) ^ (Module.finrank ℝ (LinearMap.ker ((M.map (Int.cast : ℤ → ℝ)).mulVecLin - 1)))
          * (1 + X) ^ q := by
  set f : Module.End ℝ (Fin d → ℝ) := (M.map (Int.cast : ℤ → ℝ)).mulVecLin with hf
  have hff : ∀ x, f (f x) = x := by
    intro x
    have h1 : (M.map (Int.cast : ℤ → ℝ)) * (M.map (Int.cast : ℤ → ℝ)) = 1 := by
      have := congrArg (fun N : Matrix (Fin d) (Fin d) ℤ => N.map (Int.castRingHom ℝ)) hM
      simp only [Matrix.map_mul] at this
      simpa using this
    simp [hf, Matrix.mulVec_mulVec, h1]
  set Ep := LinearMap.ker (f - 1)
  set Em := LinearMap.ker (f + 1)
  have hp : ∀ x, x ∈ Ep ↔ f x = x := fun x => by simp [Ep, sub_eq_zero]
  have hm : ∀ x, x ∈ Em ↔ f x = -x := fun x => by simp [Em, add_eq_zero_iff_eq_neg]
  have hc : IsCompl Ep Em := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      rw [hp] at h1; rw [hm, h1] at h2
      exact self_eq_neg.1 h2
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨(1 / 2 : ℝ) • (x + f x), ?_, (1 / 2 : ℝ) • (x - f x), ?_, ?_⟩
      · rw [hp, map_smul, map_add, hff, add_comm]
      · rw [hm, map_smul, map_sub, hff, ← smul_neg, neg_sub]
      · rw [← smul_add]; module
  let e := Submodule.prodEquivOfIsCompl Ep Em hc
  have hconj : f = e.conj (LinearMap.prodMap (1 : Module.End ℝ Ep) (-1 : Module.End ℝ Em)) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    have e1 : ∀ (a : Ep) (b : Em), e (a, b) = (a : Fin d → ℝ) + b := fun a b => by
      simp [e]
    rw [LinearMap.prodMap_apply]
    simp only [e1, map_add, (hp _).1 a.2, (hm _).1 b.2]
    simp [e1]
  refine ⟨Module.finrank ℝ Em, ?_, ?_⟩
  · rw [Submodule.finrank_add_eq_of_isCompl hc]; simp
  let D : Fin (Module.finrank ℝ Ep) ⊕ Fin (Module.finrank ℝ Em) → ℤ :=
    Sum.elim (fun _ => 1) (fun _ => -1)
  have hneg : (-1 : Module.End ℝ Em).charpoly = (Polynomial.X + 1) ^ Module.finrank ℝ Em := by
    rw [← LinearMap.charpoly_toMatrix _ (Module.finBasis ℝ Em)]
    have : LinearMap.toMatrix (Module.finBasis ℝ Em) (Module.finBasis ℝ Em)
        (-1 : Module.End ℝ Em) = Matrix.diagonal fun _ => -1 := by
      rw [show (-1 : Module.End ℝ Em) = (-1 : ℝ) • LinearMap.id by ext; simp, map_smul,
        LinearMap.toMatrix_id]
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply, Matrix.diagonal_apply]
    rw [this, Matrix.charpoly_diagonal]
    simp
  have hch : M.charpoly = (Matrix.diagonal D).charpoly := by
    apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    rw [← Matrix.charpoly_map, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
    have h1 : (M.map (Int.castRingHom ℝ)).charpoly = f.charpoly := by
      rw [← LinearMap.charpoly_toMatrix f (Pi.basisFun ℝ (Fin d))]
      congr 1
      rw [hf]
      ext i j
      simp [LinearMap.toMatrix_apply]
    rw [h1, hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, LinearMap.charpoly_one,
      hneg]
    simp [D]
  rw [← Matrix.reverse_charpoly, hch, Matrix.reverse_charpoly, charpolyRev_diagonal,
    Fintype.prod_sum_type]
  simp [D]

section rep
variable {G : Type} [Group G]

lemma trace_bound {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : Module.End ℂ W) (hT : T * T = 1) (a b : ℤ)
    (ha : LinearMap.trace ℂ W 1 = a) (hb : LinearMap.trace ℂ W T = b) : |b| ≤ a := by
  set e : Module.End ℂ W := (1 / 2 : ℂ) • (1 + T) with he
  have hTT : ∀ x, T (T x) = x := fun x => by
    have := congrArg (fun S : Module.End ℂ W => S x) hT
    simpa using this
  have hee : ∀ x, e (e x) = e x := by
    intro x
    simp only [he, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, map_smul,
      map_add, hTT]
    module
  have hproj : LinearMap.IsProj (LinearMap.range e) e :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hee x⟩
  have h1 := hproj.trace
  rw [he, map_smul, map_add, ha, hb, ← he] at h1
  have h2 : Module.finrank ℂ (LinearMap.range e) ≤ Module.finrank ℂ W := Submodule.finrank_le _
  have h3 : (a : ℂ) = Module.finrank ℂ W := by rw [← ha, LinearMap.trace_one]
  have h4 : a = Module.finrank ℂ W := by exact_mod_cast h3
  have h5 : (a + b : ℂ) = 2 * Module.finrank ℂ (LinearMap.range e) := by
    rw [← h1, smul_eq_mul]; ring
  have h6 : a + b = 2 * Module.finrank ℂ (LinearMap.range e) := by exact_mod_cast h5
  rw [abs_le]
  constructor <;> omega

lemma exists_rep (σ : G) (hσ : σ ≠ 1) (hG : ∀ g : G, g = 1 ∨ g = σ) (h2 : σ * σ = 1)
    (a b : ℤ) (hab : |b| ≤ a) (hpar : (2 : ℤ) ∣ a - b) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (r : Representation ℂ G W),
      LinearMap.trace ℂ W (r 1) = a ∧ LinearMap.trace ℂ W (r σ) = b := by
  classical
  obtain ⟨c, hc⟩ := hpar
  obtain ⟨h3, h4⟩ := abs_le.1 hab
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - c by omega)
  let ε : G → ℂ := fun g => if g = 1 then 1 else -1
  have hε : ∀ g h, ε (g * h) = ε g * ε h := by
    intro g h
    rcases hG g with rfl | rfl <;> rcases hG h with rfl | rfl <;> simp [ε, hσ, h2]
  let r : Representation ℂ G (Fin l ⊕ Fin m → ℂ) :=
    { toFun := fun g => Matrix.toLin' (Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => ε g)))
      map_one' := by
        have : (Sum.elim (fun _ => 1) (fun _ => ε 1) : Fin l ⊕ Fin m → ℂ) = fun _ => 1 := by
          ext x; rcases x with x | x <;> simp [ε]
        rw [this, Matrix.diagonal_one, Matrix.toLin'_one]; rfl
      map_mul' := fun g h => by
        rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.diagonal_mul_diagonal]
        congr 2
        ext x; rcases x with x | x <;> simp [hε] }
  have htr : ∀ g, LinearMap.trace ℂ _ (r g) = l + m * ε g := by
    intro g
    change LinearMap.trace ℂ _ (Matrix.toLin' _) = _
    rw [Matrix.trace_toLin'_eq, Matrix.trace_diagonal]
    simp
  refine ⟨Fin l ⊕ Fin m → ℂ, inferInstance, inferInstance, inferInstance, r, ?_, ?_⟩
  · rw [htr]
    have : a = l + m := by omega
    rw [this]; simp [ε]
  · rw [htr]
    have : b = l - m := by omega
    rw [this]; simp [ε, hσ]; ring
end rep

/-! ### Part D: geometry of the polytope -/

section geometry
variable {n : ℕ}

lemma toReal_injective {d : ℕ} : Function.Injective (toReal (d := d)) := by
  intro x y h
  ext i
  have := congrFun h i
  simpa [toReal] using this

lemma toReal_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ) :
    toReal (M.mulVec x) = (M.map (Int.cast : ℤ → ℝ)).mulVec (toReal x) := by
  ext i
  simp [toReal, Matrix.mulVec, dotProduct]

/-- real extension of the height -/
noncomputable def htR {d : ℕ} (ht : (Fin d → ℤ) →ₗ[ℤ] ℤ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, ((ht fun j => if i = j then 1 else 0 : ℤ) : ℝ) • LinearMap.proj i

lemma htR_toReal {d : ℕ} (ht : (Fin d → ℤ) →ₗ[ℤ] ℤ) (x : Fin d → ℤ) :
    htR ht (toReal x) = ht x := by
  rw [LinearMap.pi_apply_eq_sum_univ ht x]
  simp [htR, toReal, mul_comm]

/-- `x ∈ kP` iff `x` lies in the cone over `P` at height `k` -/
lemma mem_smul_iff (ht : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ) (V : Finset (Fin (n + 1) → ℤ))
    (hV : ∀ v ∈ V, ht v = 1) (hne : V.Nonempty) (k : ℕ) (x : Fin (n + 1) → ℝ) :
    x ∈ (k : ℝ) • convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ))) ↔
      (∃ l : V → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i • toReal i.1 = x) ∧ htR ht x = k := by
  classical
  have hht : ∀ i : V, htR ht (toReal i.1) = 1 := fun i => by
    rw [htR_toReal, hV i.1 i.2]; simp
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← Finset.coe_image, Finset.mem_convexHull'] at hy
    obtain ⟨w, hw0, hw1, hwy⟩ := hy
    rw [Finset.sum_image (toReal_injective.injOn), ← Finset.sum_coe_sort V] at hw1 hwy
    have e : ∑ i : V, ((k : ℝ) * w (toReal i.1)) • toReal i.1 = (k : ℝ) • y := by
      rw [← hwy, Finset.smul_sum]; simp only [mul_smul]
    refine ⟨⟨fun i => (k : ℝ) * w (toReal i.1), fun i =>
      mul_nonneg (Nat.cast_nonneg k) (hw0 _ (Finset.mem_image_of_mem _ i.2)), e⟩, ?_⟩
    change htR ht ((k : ℝ) • y) = k
    rw [map_smul, ← hwy, map_sum]
    simp only [map_smul, hht, smul_eq_mul, mul_one]
    rw [hw1, mul_one]
  · rintro ⟨⟨l, hl, rfl⟩, hk⟩
    simp only [map_sum, map_smul, hht, smul_eq_mul, mul_one] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have h0 : ∀ i, l i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hl i)).1 (by simpa using hk) i
          (Finset.mem_univ _)
      obtain ⟨v, hv⟩ := hne
      refine ⟨toReal v, subset_convexHull ℝ _ ⟨v, hv, rfl⟩, ?_⟩
      simp [h0]
    · have hk' : (k : ℝ) ≠ 0 := by positivity
      refine ⟨∑ i, (l i / k) • toReal i.1, ?_, ?_⟩
      · refine mem_convexHull_of_exists_fintype (fun i : V => l i / k) (fun i => toReal i.1)
          (fun i => div_nonneg (hl i) (Nat.cast_nonneg k)) ?_ (fun i => ⟨i.1, i.2, rfl⟩) rfl
        rw [← Finset.sum_div, hk, div_self hk']
      · change (k : ℝ) • _ = _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hk']

lemma latticePoints_finite {d : ℕ} (V : Finset (Fin d → ℤ)) (k : ℕ) :
    (latticePoints (convexHull ℝ (toReal '' (V : Set (Fin d → ℤ)))) k).Finite := by
  have hb : Bornology.IsBounded
      ((k : ℝ) • convexHull ℝ (toReal '' (V : Set (Fin d → ℤ)))) := by
    refine Bornology.IsBounded.smul₀ ?_ _
    rw [isBounded_convexHull]
    exact (V.finite_toSet.image _).isBounded
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine (Set.finite_Icc (fun _ : Fin d => -⌈R⌉) (fun _ => ⌈R⌉)).subset fun x hx => ?_
  have h1 := hR _ hx
  have h2 : ∀ i, |(x i : ℝ)| ≤ R := fun i => (norm_le_pi_norm (toReal x) i).trans h1
  rw [Set.mem_Icc]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.1 (h2 i)).1
    have h3 : (-(⌈R⌉ : ℤ) : ℝ) ≤ x i := by linarith [Int.le_ceil R]
    exact_mod_cast h3
  · have := (abs_le.1 (h2 i)).2
    have h3 : (x i : ℝ) ≤ (⌈R⌉ : ℤ) := this.trans (Int.le_ceil R)
    exact_mod_cast h3

/-- the vertices span the whole space -/
lemma span_vertices (ht : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ) (V : Finset (Fin (n + 1) → ℤ))
    (hV : ∀ v ∈ V, ht v = 1) (hne : V.Nonempty)
    (hdim : Module.finrank ℝ (vectorSpan ℝ
      (convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ))))) = n) :
    Submodule.span ℝ (Set.range fun v : V => toReal v.1) = ⊤ := by
  set W := Submodule.span ℝ (Set.range fun v : V => toReal v.1) with hW
  have hmem : ∀ x ∈ convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ))),
      x ∈ W ∧ htR ht x = 1 := by
    intro x hx
    have := (mem_smul_iff ht V hV hne 1 x).1 (by simpa using hx)
    obtain ⟨⟨l, _, rfl⟩, h⟩ := this
    exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩), by simpa using h⟩
  have hle : vectorSpan ℝ (convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ))))
      ≤ W ⊓ LinearMap.ker (htR ht) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨W.sub_mem (hmem x hx).1 (hmem y hy).1, ?_⟩
    simp [(hmem x hx).2, (hmem y hy).2]
  obtain ⟨v, hv⟩ := hne
  have hvW : toReal v ∈ W := Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
  have hlt : W ⊓ LinearMap.ker (htR ht) < W := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    rw [← h] at hvW
    have h1 := hvW.2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, htR_toReal, hV v hv] at h1
    norm_num at h1
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hdim] at h1
  apply Submodule.eq_top_of_finrank_eq
  have h3 := Submodule.finrank_le W
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3 ⊢
  omega

/-- nonnegativity of the numerator of the Ehrhart series of the fixed polytope -/
lemma fixed_nonneg (ht : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ) (V : Finset (Fin (n + 1) → ℤ))
    (hV : ∀ v ∈ V, ht v = 1) (hne : V.Nonempty)
    (hspan : Submodule.span ℝ (Set.range fun v : V => toReal v.1) = ⊤)
    (g : GL (Fin (n + 1)) ℤ)
    (hg : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) * (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) = 1)
    (hht : ∀ x, ht ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec x) = ht x)
    (hinv : ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).map (Int.cast : ℤ → ℝ)).mulVec ''
      (convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ))))
        = convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ)))) (i : ℕ) :
    0 ≤ coeff i ((1 - X ^ 2) ^ (Module.finrank ℝ (LinearMap.ker
        (((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).map (Int.cast : ℤ → ℝ)).mulVecLin - 1))) *
      PowerSeries.mk fun k =>
        permCharacter (convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ)))) k g) := by
  classical
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) with hM
  set P := convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ))) with hP
  set s : Module.End ℝ (Fin (n + 1) → ℝ) := (M.map (Int.cast : ℤ → ℝ)).mulVecLin with hs
  have hsr : ∀ x, s (toReal x) = toReal (M.mulVec x) := fun x => by
    rw [toReal_mulVec]; rfl
  have hss : ∀ x : Fin (n + 1) → ℤ, M.mulVec (M.mulVec x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
  set E := LinearMap.ker (s - 1) with hE
  have hmemE : ∀ x, x ∈ E ↔ s x = x := fun x => by simp [hE, sub_eq_zero]
  let u : V → E := fun v => ⟨toReal v.1 + s (toReal v.1), by
    rw [hmemE, map_add, hsr, hsr, hss]; exact add_comm _ _⟩
  let Λ : AddSubgroup E :=
    { carrier := {x | ∃ z : Fin (n + 1) → ℤ, toReal z = x.1}
      zero_mem' := ⟨0, by ext; simp [toReal]⟩
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by rw [Submodule.coe_add, ← hx, ← hy]; ext; simp [toReal]⟩
      neg_mem' := by
        rintro a ⟨x, hx⟩
        exact ⟨-x, by rw [Submodule.coe_neg, ← hx]; ext; simp [toReal]⟩ }
  let gr : E →ₗ[ℝ] ℝ := (htR ht).comp E.subtype
  have hu : ∀ v, u v ∈ Λ := fun v => ⟨v.1 + M.mulVec v.1, by
    simp only [u, hsr]; ext; simp [toReal]⟩
  have hgr : ∀ v, gr (u v) = 2 := fun v => by
    simp only [gr, u, LinearMap.comp_apply, Submodule.subtype_apply, map_add, hsr, htR_toReal,
      hht, hV v.1 v.2]
    norm_num
  -- symmetrisation
  have hhalf : ∀ (l : V → ℝ) (x : E), ∑ v, l v • toReal v.1 = x.1 →
      ∑ v, (l v / 2) • u v = x := by
    intro l x hx
    apply Subtype.ext
    have h1 := (hmemE x.1).1 x.2
    rw [← hx, map_sum] at h1
    simp only [map_smul] at h1
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, u, smul_add, Finset.sum_add_distrib, div_eq_inv_mul, mul_smul,
      ← Finset.smul_sum]
    rw [h1, hx]
    module
  have hspanu : Submodule.span ℝ (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : x.1 ∈ Submodule.span ℝ (Set.range fun v : V => toReal v.1) := by rw [hspan]; trivial
    obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨_, hhalf l x hl⟩
  have hmap : ∀ v : V, ∃ a : V → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j • toReal j.1 = s (toReal v.1) := by
    intro v
    have h1 : s (toReal v.1) ∈ P := by
      rw [← hinv]
      exact ⟨toReal v.1, subset_convexHull ℝ _ ⟨v.1, v.2, rfl⟩, rfl⟩
    exact ((mem_smul_iff ht V hV hne 1 _).1 (by simpa using h1)).1
  choose a ha0 ha1 using hmap
  have hcone : ∀ (k : ℕ) (x : E), (x ∈ cone u ∧ gr x = k) ↔ x.1 ∈ (k : ℝ) • P := by
    intro k x
    rw [hP, mem_smul_iff ht V hV hne]
    refine and_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨l, hl, rfl⟩
      refine ⟨fun j => l j + ∑ v, l v * a v j, fun j => add_nonneg (hl j)
        (Finset.sum_nonneg fun v _ => mul_nonneg (hl v) (ha0 v j)), ?_⟩
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, u, smul_add, add_smul, Finset.sum_add_distrib, ← ha1,
        Finset.smul_sum, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
    · rintro ⟨l, hl, hx⟩
      exact ⟨fun v => l v / 2, fun v => div_nonneg (hl v) zero_le_two, hhalf l x hx⟩
  have himg : ∀ k : ℕ, Subtype.val '' {x ∈ {x | x ∈ Λ ∧ x ∈ cone u} | gr x = k}
      = toReal '' {x ∈ latticePoints P k | M.mulVec x = x} := by
    intro k
    ext y
    constructor
    · rintro ⟨x, ⟨⟨⟨z, hz⟩, hx⟩, hk⟩, rfl⟩
      refine ⟨z, ⟨?_, ?_⟩, hz⟩
      · change toReal z ∈ (k : ℝ) • P
        rw [hz]; exact (hcone k x).1 ⟨hx, hk⟩
      · apply toReal_injective
        rw [← hsr, hz]; exact (hmemE _).1 x.2
    · rintro ⟨z, ⟨hz, hf⟩, rfl⟩
      have hzE : toReal z ∈ E := by rw [hmemE, hsr, hf]
      have h1 := (hcone k ⟨toReal z, hzE⟩).2 hz
      exact ⟨⟨toReal z, hzE⟩, ⟨⟨⟨z, rfl⟩, h1.1⟩, h1.2⟩, rfl⟩
  have hfin : ∀ k : ℕ, {x ∈ {x | x ∈ Λ ∧ x ∈ cone u} | gr x = k}.Finite := by
    intro k
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    rw [himg]
    have hsub : {x ∈ latticePoints P k | M.mulVec x = x} ⊆ latticePoints P k := fun x hx => hx.1
    exact ((latticePoints_finite V k).subset hsub).image _
  have hgen : gen gr {x | x ∈ Λ ∧ x ∈ cone u} = PowerSeries.mk fun k => permCharacter P k g := by
    ext k
    simp only [gen, coeff_mk, permCharacter]
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
      Set.ncard_image_of_injective _ toReal_injective]
  rw [← hgen]
  exact stanley Λ u gr hu hgr hspanu hfin i

/-- the numbers of lattice points and of fixed lattice points have the same parity -/
lemma parity {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) (hfin : (latticePoints P k).Finite)
    (g : GL (Fin d) ℤ) (hg : (g : Matrix (Fin d) (Fin d) ℤ) * (g : Matrix (Fin d) (Fin d) ℤ) = 1)
    (hinv : ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).mulVec '' P = P) :
    ((permCharacter P k 1 : ℤ) : ZMod 2) = (permCharacter P k g : ℤ) := by
  classical
  set M : Matrix (Fin d) (Fin d) ℤ := (g : Matrix (Fin d) (Fin d) ℤ) with hM
  have : Fintype (latticePoints P k) := hfin.fintype
  have hst : ∀ x ∈ latticePoints P k, M.mulVec x ∈ latticePoints P k := by
    rintro x ⟨y, hy, hxy⟩
    change toReal _ ∈ (k : ℝ) • P
    rw [toReal_mulVec, ← hxy]
    refine ⟨(M.map (Int.cast : ℤ → ℝ)).mulVec y, ?_, ?_⟩
    · rw [← hinv]; exact ⟨y, hy, rfl⟩
    · change (k : ℝ) • _ = Matrix.mulVec _ ((k : ℝ) • y)
      rw [Matrix.mulVec_smul]
  let f : latticePoints P k → latticePoints P k := fun x => ⟨M.mulVec x.1, hst x.1 x.2⟩
  have hf : f^[2 ^ 1] = id := by
    funext x
    apply Subtype.ext
    simp [f, Matrix.mulVec_mulVec, hg]
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
  have h1 : permCharacter P k 1 = (Fintype.card (latticePoints P k) : ℕ) := by
    simp only [permCharacter, Units.val_one, Matrix.one_mulVec]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    congr 2
    ext x; simp
  have h2 : permCharacter P k g = (Fintype.card (Function.fixedPoints f) : ℕ) := by
    simp only [permCharacter]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 2
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hx', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, congrArg Subtype.val hy⟩
  rw [h1, h2]
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 h

lemma permCharacter_smul {d : ℕ} (P : Set (Fin d → ℝ)) (m k : ℕ) (g : GL (Fin d) ℤ) :
    permCharacter ((m : ℝ) • P) k g = permCharacter P (m * k) g := by
  have : latticePoints ((m : ℝ) • P) k = latticePoints P (m * k) := by
    ext x
    change toReal x ∈ (k : ℝ) • (m : ℝ) • P ↔ toReal x ∈ ((m * k : ℕ) : ℝ) • P
    rw [smul_smul, Nat.cast_mul, mul_comm (m : ℝ)]
  rw [permCharacter, permCharacter, this]
end geometry

/-- Conjecture 8.7 of arXiv:2610.17988 holds. -/
theorem solution : Statement := by
  classical
  intro n G hG ht P hP heff m hm
  obtain ⟨-, hht, hPne, ⟨V, hV, rfl⟩, hdim, hinv⟩ := hP
  have hne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hPne
  -- the involution
  obtain ⟨σ, hσ1, hσG⟩ : ∃ σ : G, σ ≠ 1 ∧ ∀ g : G, g = 1 ∨ g = σ := by
    obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.1 hG
    have hu : ∀ g : G, g = a ∨ g = b := fun g => by
      have : g ∈ ({a, b} : Set G) := by rw [huniv]; trivial
      simpa using this
    rcases hu 1 with h | h
    · exact ⟨b, fun hb => hab (h.symm.trans hb.symm), fun g => by rw [h]; exact hu g⟩
    · exact ⟨a, fun ha => hab (ha.trans h), fun g => by rw [h]; exact (hu g).symm⟩
  have hσ2 : σ * σ = 1 := by
    rcases hσG (σ * σ) with h | h
    · exact h
    · exact absurd (mul_eq_left.1 h) hσ1
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := ((σ : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    with hMdef
  have hMM : M * M = 1 := by
    have := congrArg (fun g : G => ((g : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) hσ2
    simpa using this
  set P := convexHull ℝ (toReal '' (V : Set (Fin (n + 1) → ℤ))) with hPdef
  obtain ⟨q, hpq, hrev⟩ := charpolyRev_invol M hMM
  set p := Module.finrank ℝ (LinearMap.ker ((M.map (Int.cast : ℤ → ℝ)).mulVecLin - 1)) with hp
  -- the two evaluations
  let A : ℤ⟦X⟧ := PowerSeries.mk fun k => permCharacter P k 1
  let L : ℤ⟦X⟧ := PowerSeries.mk fun k => permCharacter P k (σ : GL (Fin (n + 1)) ℤ)
  have hrev1 : (((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).charpolyRev : Polynomial ℤ) : ℤ⟦X⟧)
      = (1 - X) ^ (p + q) := by
    rw [← Matrix.diagonal_one, charpolyRev_diagonal, hpq]
    simp
  have hs1 : hStarSeries P 1 = (1 - X) ^ (p + q) * A := by
    rw [← hrev1, mul_comm]; rfl
  have hsσ : hStarSeries P (σ : GL (Fin (n + 1)) ℤ) = (1 - X) ^ p * (1 + X) ^ q * L := by
    rw [← hrev, mul_comm]; rfl
  have hA : (PowerSeries.mk fun k => permCharacter ((m : ℝ) • P) k 1) = sect m A := by
    ext k; simp [sect, A, permCharacter_smul]
  have hL : (PowerSeries.mk fun k => permCharacter ((m : ℝ) • P) k (σ : GL (Fin (n + 1)) ℤ))
      = sect m L := by
    ext k; simp [sect, L, permCharacter_smul]
  have hm1 : hStarSeries ((m : ℝ) • P) 1 = (1 - X) ^ (p + q) * sect m A := by
    rw [← hrev1, mul_comm, ← hA]; rfl
  have hmσ : hStarSeries ((m : ℝ) • P) (σ : GL (Fin (n + 1)) ℤ)
      = (1 - X) ^ p * (1 + X) ^ q * sect m L := by
    rw [← hrev, mul_comm, ← hL]; rfl
  -- effectiveness of `P` in terms of coefficients
  have hdom : Dom ((1 - X) ^ p * (1 + X) ^ q * L) ((1 - X) ^ (p + q) * A) := by
    intro i
    obtain ⟨W, _, _, _, r, hr⟩ := heff i
    have h1 := hr 1
    have h2 := hr σ
    rw [map_one] at h1
    rw [← hs1, ← hsσ]
    exact trace_bound (r σ) (by rw [← map_mul, hσ2, map_one]) _ _ h1 h2
  have hH : ∀ i, 0 ≤ coeff i ((1 - X ^ 2) ^ p * L) :=
    fixed_nonneg ht V hV hne (span_vertices ht V hV hne hdim) σ hMM (hht σ σ.2) (hinv σ σ.2)
  have hdomm : Dom ((1 - X) ^ p * (1 + X) ^ q * sect m L) ((1 - X) ^ (p + q) * sect m A) := by
    rcases Nat.even_or_odd m with h | h
    · exact even_case m p q hm h A L hdom hH
    · exact odd_case m p q h A L hdom
  -- parity
  have hpar : ∀ i, (2 : ℤ) ∣ coeff i ((1 - X) ^ (p + q) * sect m A)
      - coeff i ((1 - X) ^ p * (1 + X) ^ q * sect m L) := by
    let c := PowerSeries.map (Int.castRingHom (ZMod 2))
    have h1 : c (sect m A) = c (sect m L) := by
      ext k
      simp only [c, coeff_map, sect, A, L, coeff_mk]
      exact parity P (m * k) (latticePoints_finite V _) σ hMM (hinv σ σ.2)
    have h2 : c (1 - X) = c (1 + X) := by
      ext k
      simp only [c, coeff_map, map_sub, map_add]
      exact CharTwo.sub_eq_add _ _
    have h3 : c ((1 - X) ^ (p + q) * sect m A) = c ((1 - X) ^ p * (1 + X) ^ q * sect m L) := by
      simp only [map_mul, map_pow, h1, h2, pow_add]
    intro i
    have h4 := congrArg (coeff i) h3
    simp only [c, coeff_map] at h4
    have h5 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h4.symm
    simpa using h5
  intro i
  obtain ⟨W, i1, i2, i3, r, hr1, hr2⟩ := exists_rep σ hσ1 hσG hσ2 _ _ (hdomm i) (hpar i)
  refine ⟨W, i1, i2, i3, r, fun g => ?_⟩
  rcases hσG g with rfl | rfl
  · rw [hr1, ← hm1]; rfl
  · rw [hr2, ← hmσ]

end Swarm
