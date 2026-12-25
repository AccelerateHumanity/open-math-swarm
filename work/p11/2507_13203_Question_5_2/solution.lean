import Mathlib

namespace Swarm

open Monoid
open scoped commutatorElement

/-- The generator `a` in the free product `⟨a, z⟩ * H`. -/
def preA (H : Type) [Group H] : Coprod (FreeGroup (Fin 2)) H := Coprod.inl (FreeGroup.of 0)

/-- The generator `z` in the free product `⟨a, z⟩ * H`. -/
def preZ (H : Type) [Group H] : Coprod (FreeGroup (Fin 2)) H := Coprod.inl (FreeGroup.of 1)

/-- The defining relators of `G(H, I)`: `a² = z² = [a,z] = [h,z] = 1` for all `h ∈ H`,
`[a, h a h⁻¹] = z` if `h ∈ I`, and `[a, h a h⁻¹] = 1` if `h ∉ I`. -/
inductive Rel (H : Type) [Group H] (I : Set H) : Coprod (FreeGroup (Fin 2)) H → Prop
  | a_sq : Rel H I (preA H ^ 2)
  | z_sq : Rel H I (preZ H ^ 2)
  | a_z : Rel H I ⁅preA H, preZ H⁆
  | h_z (h : H) : Rel H I ⁅(Coprod.inr h : Coprod (FreeGroup (Fin 2)) H), preZ H⁆
  | mem (h : H) (hh : h ∈ I) :
      Rel H I (⁅preA H, Coprod.inr h * preA H * (Coprod.inr h)⁻¹⁆ * (preZ H)⁻¹)
  | not_mem (h : H) (hh : h ∉ I) :
      Rel H I ⁅preA H, Coprod.inr h * preA H * (Coprod.inr h)⁻¹⁆

/-- The group `G(H, I) = ⟨a, H, z | a² = z² = [a,z] = [h,z] = 1 (h ∈ H),
[a, h a h⁻¹] = z if h ∈ I and 1 if h ∉ I⟩` of arXiv:2507.13203. -/
abbrev G (H : Type) [Group H] (I : Set H) : Type :=
  Coprod (FreeGroup (Fin 2)) H ⧸ Subgroup.normalClosure {r | Rel H I r}

/-- The element `z` of `G(H, I)`. -/
def zG (H : Type) [Group H] (I : Set H) : G H I := QuotientGroup.mk (preZ H)

/-- `I` is a union of cosets of `K`. -/
def IsUnionOfCosets {H : Type} [Group H] (I : Set H) (K : Subgroup H) : Prop :=
  ∀ h : H, ∀ k ∈ K, (h ∈ I ↔ h * k ∈ I)

/-- Question 5.2 of C. Bodart, "On finite extensions of lamplighter groups", arXiv:2507.13203,
read as an assertion.  Let `H` be residually finite, `I ⊆ H` symmetric with `1 ∉ I`, a union of
cosets of a finite-index normal subgroup `K`, and `J` the image of `I` in `H/K`.  Then
`G(H/K, J)` is the smallest quotient of `G(H, I)` witnessing `z ≠ 1`: every finite quotient `Q`
of `G(H, I)` in which `z` survives has at least `|G(H/K, J)|` elements.

The paper leaves the choice of `K` open.  For `K` smaller than necessary the assertion
fails for a trivial reason, so we take the most favourable reading: `K` is the largest normal
finite-index subgroup of which `I` is a union of cosets.  (Refuting this refutes the version for
arbitrary `K` too.) -/
def Statement : Prop :=
  ∀ (H : Type) [Group H] [Group.ResiduallyFinite H] (I : Set H),
    (∀ h, h ∈ I ↔ h⁻¹ ∈ I) → (1 : H) ∉ I →
    ∀ (K : Subgroup H) [K.Normal] [K.FiniteIndex], IsUnionOfCosets I K →
    (∀ K' : Subgroup H, K'.Normal → K'.FiniteIndex → IsUnionOfCosets I K' → K' ≤ K) →
    ∀ (Q : Type) [Group Q] [Finite Q] (φ : G H I →* Q), Function.Surjective φ →
      φ (zG H I) ≠ 1 →
      Nat.card (G (H ⧸ K) ((QuotientGroup.mk : H → H ⧸ K) '' I)) ≤ Nat.card Q

section general
variable {H : Type} [Group H] {I : Set H}

def aG (H : Type) [Group H] (I : Set H) : G H I := QuotientGroup.mk (preA H)
def iG (H : Type) [Group H] (I : Set H) : H →* G H I :=
  (QuotientGroup.mk' _).comp Coprod.inr

lemma rel_one {r : Coprod (FreeGroup (Fin 2)) H} (h : Rel H I r) :
    (QuotientGroup.mk' (Subgroup.normalClosure {r | Rel H I r})) r = 1 :=
  (QuotientGroup.eq_one_iff r).2 (Subgroup.subset_normalClosure h)

lemma a_sq : aG H I * aG H I = 1 := by
  have := rel_one (Rel.a_sq (I := I)); rw [map_pow, pow_two] at this; exact this
lemma z_sq : zG H I * zG H I = 1 := by
  have := rel_one (Rel.z_sq (I := I)); rw [map_pow, pow_two] at this; exact this
lemma a_z : aG H I * zG H I = zG H I * aG H I := by
  have := rel_one (Rel.a_z (I := I))
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this; exact this
lemma h_z (h : H) : iG H I h * zG H I = zG H I * iG H I h := by
  have := rel_one (Rel.h_z (I := I) h)
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this; exact this
lemma r_mem (h : H) (hh : h ∈ I) :
    ⁅aG H I, iG H I h * aG H I * (iG H I h)⁻¹⁆ = zG H I := by
  have := rel_one (Rel.mem h hh)
  rw [map_mul, map_inv, mul_inv_eq_one, map_commutatorElement, map_mul, map_mul, map_inv] at this
  exact this
lemma r_not_mem (h : H) (hh : h ∉ I) :
    ⁅aG H I, iG H I h * aG H I * (iG H I h)⁻¹⁆ = 1 := by
  have := rel_one (Rel.not_mem h hh)
  rw [map_commutatorElement, map_mul, map_mul, map_inv] at this
  exact this

lemma gen (T : Subgroup (G H I)) (ha : aG H I ∈ T) (hz : zG H I ∈ T) (hh : ∀ h, iG H I h ∈ T) :
    T = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
  induction w using Coprod.induction_on with
  | inl m =>
    induction m using FreeGroup.induction_on with
    | one => rw [map_one, map_one]; exact T.one_mem
    | of i => fin_cases i
              · exact ha
              · exact hz
    | inv_of i h => rw [map_inv, map_inv]; exact T.inv_mem h
    | mul x y hx hy => rw [map_mul, map_mul]; exact T.mul_mem hx hy
  | inr n => exact hh n
  | mul x y hx hy => rw [map_mul]; exact T.mul_mem hx hy

/-- Universal property. -/
lemma exists_hom {P : Type} [Group P] (a z : P) (f : H →* P) (h1 : a * a = 1) (h2 : z * z = 1)
    (h3 : a * z = z * a) (h4 : ∀ h, f h * z = z * f h)
    (h5 : ∀ h ∈ I, ⁅a, f h * a * (f h)⁻¹⁆ = z) (h6 : ∀ h ∉ I, ⁅a, f h * a * (f h)⁻¹⁆ = 1) :
    ∃ F : G H I →* P, F (aG H I) = a ∧ F (zG H I) = z ∧ ∀ h, F (iG H I h) = f h := by
  let F0 : Coprod (FreeGroup (Fin 2)) H →* P := Coprod.lift (FreeGroup.lift ![a, z]) f
  have ea : F0 (preA H) = a := by simp [F0, preA]
  have ez : F0 (preZ H) = z := by simp [F0, preZ]
  have eh : ∀ h, F0 (Coprod.inr h) = f h := by intro h; simp [F0]
  have hk : Subgroup.normalClosure {r | Rel H I r} ≤ F0.ker := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    change F0 r = 1
    cases hr with
    | a_sq => rw [map_pow, ea, pow_two, h1]
    | z_sq => rw [map_pow, ez, pow_two, h2]
    | a_z => rw [map_commutatorElement, ea, ez, commutatorElement_eq_one_iff_mul_comm, h3]
    | h_z h => rw [map_commutatorElement, eh, ez, commutatorElement_eq_one_iff_mul_comm, h4]
    | mem h hh => rw [map_mul, map_inv, map_commutatorElement, map_mul, map_mul, map_inv, ea, eh,
        ez, h5 h hh, mul_inv_cancel]
    | not_mem h hh => rw [map_commutatorElement, map_mul, map_mul, map_inv, ea, eh, h6 h hh]
  exact ⟨QuotientGroup.lift _ F0 hk, ea, ez, eh⟩

lemma z_comm (x : G H I) : x * zG H I = zG H I * x := by
  have : Subgroup.centralizer {zG H I} = ⊤ := by
    apply gen
    · exact Subgroup.mem_centralizer_singleton_iff.2 a_z
    · exact Subgroup.mem_centralizer_singleton_iff.2 rfl
    · exact fun h => Subgroup.mem_centralizer_singleton_iff.2 (h_z h)
  have hx : x ∈ Subgroup.centralizer {zG H I} := this ▸ Subgroup.mem_top x
  exact Subgroup.mem_centralizer_singleton_iff.1 hx

lemma finite_zpowers {P : Type} [Group P] {z : P} (h : z * z = 1) :
    Finite (Subgroup.zpowers z) := by
  have : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by rw [pow_two, h]⟩
  exact Set.finite_coe_iff.2 this.finite_zpowers

lemma normal_zpowers {P : Type} [Group P] {z : P} (h : ∀ x, x * z = z * x) :
    (Subgroup.zpowers z).Normal := by
  constructor
  intro n hn g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
  have : Commute g (z ^ k) := Commute.zpow_right (h g) k
  rw [this.eq, mul_inv_cancel_right]; exact hn

/-- `G(L, J)` is finite when `L` is. -/
lemma finite_G [Finite H] : Finite (G H I) := by
  classical
  haveI := normal_zpowers (z_comm (H := H) (I := I))
  haveI := finite_zpowers (z_sq (H := H) (I := I))
  let π := QuotientGroup.mk' (Subgroup.zpowers (zG H I))
  have πz : π (zG H I) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  let b : H → G H I ⧸ Subgroup.zpowers (zG H I) :=
    fun h => π (iG H I h * aG H I * (iG H I h)⁻¹)
  have hconj : ∀ g h, π (iG H I g) * b h * (π (iG H I g))⁻¹ = b (g * h) := by
    intro g h
    simp only [b, map_mul, map_inv, mul_inv_rev, mul_assoc]
  have hb1 : ∀ h, b 1 * b h = b h * b 1 := by
    intro h
    rw [← commutatorElement_eq_one_iff_mul_comm]
    simp only [b, map_one, one_mul, inv_one, mul_one, ← map_commutatorElement]
    by_cases hh : h ∈ I
    · rw [r_mem h hh, πz]
    · rw [r_not_mem h hh, map_one]
  have hb : ∀ g h, b g * b h = b h * b g := by
    intro g h
    have := congrArg (fun x => π (iG H I g) * x * (π (iG H I g))⁻¹) (hb1 (g⁻¹ * h))
    rw [conj_mul.symm, conj_mul.symm, hconj, hconj, mul_one, mul_inv_cancel_left] at this
    exact this
  have hsq : ∀ h, b h * b h = 1 := by
    intro h
    simp only [b, ← map_mul]
    have : iG H I h * aG H I * (iG H I h)⁻¹ * (iG H I h * aG H I * (iG H I h)⁻¹) = 1 := by
      rw [conj_mul, a_sq]; simp
    rw [this, map_one]
  let A := Subgroup.closure (Set.range b)
  have hbA : ∀ h, b h ∈ A := fun h => Subgroup.subset_closure ⟨h, rfl⟩
  have hc : ∀ x ∈ Set.range b, ∀ y ∈ Set.range b, x * y = y * x := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩; exact hb g h
  have hcA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    have h1 : A ≤ Subgroup.centralizer (Set.range b) := by
      rw [Subgroup.closure_le]
      intro x hx
      exact Subgroup.mem_centralizer_iff.2 fun y hy => hc y hy x hx
    have h2 : A ≤ Subgroup.centralizer (A : Set _) := by
      rw [Subgroup.closure_le]
      intro x hx
      exact Subgroup.mem_centralizer_iff.2 fun y hy =>
        ((Subgroup.mem_centralizer_iff.1 (h1 hy)) x hx).symm
    intro x hx y hy
    exact (Subgroup.mem_centralizer_iff.1 (h2 hy)) x hx
  haveI : Finite A := by
    letI : CommGroup A := { (inferInstance : Group A) with
      mul_comm := fun x y => Subtype.ext (hcA x x.2 y y.2) }
    haveI : Group.FG A := (Group.fg_iff_subgroup_fg A).2
      ((Subgroup.fg_iff A).2 ⟨_, rfl, Set.finite_range b⟩)
    apply CommGroup.finite_of_fg_isMulTorsion
    have key : ∀ x ∈ A, x * x = 1 := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx => obtain ⟨h, rfl⟩ := hx; exact hsq h
      | one => simp
      | mul x y hx hy ex ey =>
        rw [mul_assoc, ← mul_assoc y, hcA y hy x hx, mul_assoc, ey, mul_one, ex]
      | inv x hx ex => rw [← mul_inv_rev, ex, inv_one]
    intro x
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, ?_⟩
    rw [pow_two]; exact Subtype.ext (key x x.2)
  have hcl : ∀ g, ∀ x ∈ A, π (iG H I g) * x * (π (iG H I g))⁻¹ ∈ A := by
    intro g x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => obtain ⟨h, rfl⟩ := hx; rw [hconj]; exact hbA _
    | one => simp [A.one_mem]
    | mul x y _ _ ex ey => rw [← conj_mul]; exact A.mul_mem ex ey
    | inv x _ ex => rw [← conj_inv]; exact A.inv_mem ex
  have πa : π (aG H I) = b 1 := by simp [b]
  haveI hN : A.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    have : (Subgroup.normalizer (A : Set _)).comap π = ⊤ := by
      apply gen
      · rw [Subgroup.mem_comap, πa]; exact Subgroup.le_normalizer (hbA 1)
      · rw [Subgroup.mem_comap, πz]; exact Subgroup.one_mem _
      · intro h
        rw [Subgroup.mem_comap, Subgroup.mem_normalizer_iff]
        intro x
        refine ⟨hcl h x, fun hx => ?_⟩
        have := hcl h⁻¹ _ hx
        rw [map_inv, map_inv] at this
        convert this using 1; group
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact (this ▸ Subgroup.mem_top y : y ∈ (Subgroup.normalizer (A : Set _)).comap π)
  let ρ := (QuotientGroup.mk' A).comp π
  have hs : Function.Surjective (ρ.comp (iG H I)) := by
    have : (ρ.comp (iG H I)).range.comap ρ = ⊤ := by
      apply gen
      · rw [Subgroup.mem_comap]
        have : ρ (aG H I) = 1 := by
          change QuotientGroup.mk' A (π (aG H I)) = 1
          rw [πa]; exact (QuotientGroup.eq_one_iff _).2 (hbA 1)
        rw [this]; exact Subgroup.one_mem _
      · rw [Subgroup.mem_comap]
        have : ρ (zG H I) = 1 := by
          change QuotientGroup.mk' A (π (zG H I)) = 1
          rw [πz, map_one]
        rw [this]; exact Subgroup.one_mem _
      · intro h; exact ⟨h, rfl⟩
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact (this ▸ Subgroup.mem_top w : w ∈ (ρ.comp (iG H I)).range.comap ρ)
  haveI := Finite.of_surjective _ hs
  haveI : Finite (G H I ⧸ Subgroup.zpowers (zG H I)) := Finite.of_subgroup_quotient A
  exact Finite.of_subgroup_quotient (Subgroup.zpowers (zG H I))

end general

/-- Product of five pairwise anticommuting involutions. -/
lemma five {P : Type} [Group P] (z : P) (e : Fin 5 → P) (hz : z * z = 1)
    (hc : ∀ x, x * z = z * x) (hs : ∀ i, e i * e i = 1)
    (ha : ∀ i j, i ≠ j → e i * e j = z * (e j * e i)) :
    (e 0 * e 1 * e 2 * e 3 * e 4) * (e 0 * e 1 * e 2 * e 3 * e 4) = 1 ∧
    (∀ i, e i * (e 0 * e 1 * e 2 * e 3 * e 4) = (e 0 * e 1 * e 2 * e 3 * e 4) * e i) ∧
    e 1 * e 2 * e 3 * e 4 * e 0 = e 0 * e 1 * e 2 * e 3 * e 4 := by
  have hz' : ∀ x, z * (z * x) = x := fun x => by rw [← mul_assoc, hz, one_mul]
  have hs' : ∀ i x, e i * (e i * x) = x := fun i x => by rw [← mul_assoc, hs, one_mul]
  have hc' : ∀ i, e i * z = z * e i := fun i => hc _
  have hc'' : ∀ i x, e i * (z * x) = z * (e i * x) := fun i x => by
    rw [← mul_assoc, hc, mul_assoc]
  have ha' : ∀ i j, i ≠ j → ∀ x, e i * (e j * x) = z * (e j * (e i * x)) := fun i j h x => by
    rw [← mul_assoc, ha i j h]; simp only [mul_assoc]
  have r10 := ha 1 0 (by decide)
  have r20 := ha 2 0 (by decide)
  have r30 := ha 3 0 (by decide)
  have r40 := ha 4 0 (by decide)
  have r21 := ha 2 1 (by decide)
  have r31 := ha 3 1 (by decide)
  have r41 := ha 4 1 (by decide)
  have r32 := ha 3 2 (by decide)
  have r42 := ha 4 2 (by decide)
  have r43 := ha 4 3 (by decide)
  have s10 := ha' 1 0 (by decide)
  have s20 := ha' 2 0 (by decide)
  have s30 := ha' 3 0 (by decide)
  have s40 := ha' 4 0 (by decide)
  have s21 := ha' 2 1 (by decide)
  have s31 := ha' 3 1 (by decide)
  have s41 := ha' 4 1 (by decide)
  have s32 := ha' 3 2 (by decide)
  have s42 := ha' 4 2 (by decide)
  have s43 := ha' 4 3 (by decide)
  refine ⟨?_, fun i => ?_, ?_⟩
  · simp only [mul_assoc, r10, r20, r30, r40, r21, r31, r41, r32, r42, r43, s10, s20, s30, s40,
      s21, s31, s41, s32, s42, s43, hz, hz', hs, hs', hc', hc'', mul_one]
  · fin_cases i <;>
    simp [mul_assoc, r10, r20, r30, r40, r21, r31, r41, r32, r42, r43, s10, s20, s30, s40,
      s21, s31, s41, s32, s42, s43, hz, hz', hs, hs', hc', hc'']
  · simp only [mul_assoc, r10, r20, r30, r40, r21, r31, r41, r32, r42, r43, s10, s20, s30, s40,
      s21, s31, s41, s32, s42, s43, hz, hz', hs, hs', hc', hc'']

/-- The matrix of `a` over `𝔽₃`. -/
def mA : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
/-- The matrix of the generator of the cyclic group of order five over `𝔽₃`. -/
def mT : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![2,0,2,0; 2,1,2,1; 1,2,2,1; 2,0,1,0]

lemma mA2 : mA * mA = 1 := by decide +kernel
lemma mT5 : mT * mT ^ 4 = 1 := by decide +kernel
lemma mT5' : mT ^ 4 * mT = 1 := by decide +kernel

def uA : (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ := ⟨mA, mA, mA2, mA2⟩
def uT : (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ := ⟨mT, mT ^ 4, mT5, mT5'⟩

lemma uT5 : uT ^ 5 = 1 := by apply Units.ext; decide +kernel
lemma uTA (i : ℕ) (h0 : i ≠ 0) (h : i < 5) : ⁅uA, uT ^ i * uA * (uT ^ i)⁻¹⁆ = -1 := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  have : (uT ^ i)⁻¹ = uT ^ (5 - i) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_cancel' h.le, uT5]
  rw [this]
  apply Units.ext
  interval_cases i
  · exact absurd rfl h0
  all_goals decide +kernel

/-- The infinite cyclic group. -/
abbrev Z := Multiplicative ℤ
/-- The subgroup `5ℤ`. -/
def K5 : Subgroup Z := Subgroup.zpowers (Multiplicative.ofAdd 5)
/-- The integers not divisible by `5`. -/
def I5 : Set Z := {h | ¬ (5 : ℤ) ∣ Multiplicative.toAdd h}

lemma mem_K5 (h : Z) : h ∈ K5 ↔ (5 : ℤ) ∣ Multiplicative.toAdd h := by
  rw [K5, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp [mul_comm]⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by apply Multiplicative.toAdd.injective; simp [hk, mul_comm]⟩

instance : K5.FiniteIndex := by
  constructor
  rw [K5, Subgroup.index_ne_zero_iff_finite]
  have : Function.Surjective (fun i : Fin 5 =>
      (QuotientGroup.mk (Multiplicative.ofAdd (i : ℤ)) : Z ⧸ K5)) := by
    intro x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨⟨(Multiplicative.toAdd h % 5).toNat, by omega⟩, ?_⟩
    rw [QuotientGroup.eq, mem_K5]
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    omega
  exact Finite.of_surjective _ this

lemma I5_cosets : IsUnionOfCosets I5 K5 := by
  intro h k hk
  rw [mem_K5] at hk
  simp only [I5, Set.mem_ofPred_eq, toAdd_mul]
  omega

/-- The image of `I5` in the quotient. -/
abbrev J5 : Set (Z ⧸ K5) := (QuotientGroup.mk : Z → Z ⧸ K5) '' I5

lemma mk_mem_J5 (h : Z) : (QuotientGroup.mk h : Z ⧸ K5) ∈ J5 ↔ h ∈ I5 := by
  constructor
  · rintro ⟨g, hg, e⟩
    have := (I5_cosets g _ (QuotientGroup.eq.1 e)).1 hg
    simpa using this
  · exact fun h' => ⟨h, h', rfl⟩

lemma one_not_mem : (1 : Z) ∉ I5 := by simp [I5]

/-- `z ≠ 1` in `G(ℤ/5, J)`. -/
lemma z_ne : zG (Z ⧸ K5) J5 ≠ 1 := by
  let f0 : Z →* (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ := zpowersHom _ uT
  have hf0 : ∀ h : Z, f0 h = uT ^ (Multiplicative.toAdd h) := fun h => rfl
  let f : Z ⧸ K5 →* (Matrix (Fin 4) (Fin 4) (ZMod 3))ˣ := QuotientGroup.lift K5 f0 (by
    intro h hh
    obtain ⟨k, hk⟩ := (mem_K5 h).1 hh
    rw [MonoidHom.mem_ker, hf0, hk, zpow_mul]
    have : uT ^ (5 : ℤ) = 1 := by exact_mod_cast uT5
    rw [this, one_zpow])
  have hf : ∀ h : Z, f (QuotientGroup.mk h) = uT ^ (Multiplicative.toAdd h % 5).toNat := by
    intro h
    change f0 h = _
    rw [hf0, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    conv_lhs => rw [← Int.emod_add_mul_ediv (Multiplicative.toAdd h) 5, zpow_add, zpow_mul]
    have : uT ^ (5 : ℤ) = 1 := by exact_mod_cast uT5
    rw [this, one_zpow, mul_one]
  have hA : uA * uA = 1 := Units.ext mA2
  obtain ⟨F, -, hF, -⟩ := exists_hom (I := J5) uA (-1) f hA (by simp) (by simp) (by simp)
    (by
      intro x hx
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      have hh : ¬ (5 : ℤ) ∣ Multiplicative.toAdd h := (mk_mem_J5 h).1 hx
      rw [hf]
      exact uTA _ (by omega) (by omega))
    (by
      intro x hx
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      have hh : ¬ ¬ (5 : ℤ) ∣ Multiplicative.toAdd h := fun h' => hx ((mk_mem_J5 h).2 h')
      have h0 : (Multiplicative.toAdd h % 5).toNat = 0 := by omega
      rw [hf, h0]; simp)
  intro h
  rw [h, map_one] at hF
  have h1 : (1 : Matrix (Fin 4) (Fin 4) (ZMod 3)) = -1 := congrArg Units.val hF
  have h2 := congrFun (congrFun h1 0) 0
  revert h2
  decide +kernel

/-- `G(ℤ/5, J)` has a central element `u` of order two different from `z`. -/
lemma exists_u : ∃ u : G (Z ⧸ K5) J5, u ≠ 1 ∧ u * u = 1 ∧ (∀ x, x * u = u * x) ∧
    zG (Z ⧸ K5) J5 ∉ Subgroup.zpowers u := by
  let c : Z → G (Z ⧸ K5) J5 := fun h => iG (Z ⧸ K5) J5 (QuotientGroup.mk h)
  have cmul : ∀ g h, c (g * h) = c g * c h := fun g h => by simp [c]
  let b : Z → G (Z ⧸ K5) J5 := fun h => c h * aG _ _ * (c h)⁻¹
  have hconj : ∀ g h, c g * b h * (c g)⁻¹ = b (g * h) := by
    intro g h; simp only [b, cmul, mul_inv_rev, mul_assoc]
  have hsq : ∀ h, b h * b h = 1 := by
    intro h; simp only [b]; rw [conj_mul, a_sq]; simp
  have hb1 : ∀ h ∈ I5, b 1 * b h = zG _ _ * (b h * b 1) := by
    intro h hh
    have := r_mem (I := J5) _ ((mk_mem_J5 h).2 hh)
    have e1 : b 1 = aG _ _ := by simp [b, c]
    rw [e1, ← mul_inv_eq_iff_eq_mul, mul_inv_rev, ← mul_assoc]
    exact this
  have hb : ∀ g h, g⁻¹ * h ∈ I5 → b g * b h = zG _ _ * (b h * b g) := by
    intro g h hh
    have e := hb1 _ hh
    have e2 : b g = c g * b 1 * (c g)⁻¹ := by rw [hconj, mul_one]
    have e3 : b h = c g * b (g⁻¹ * h) * (c g)⁻¹ := by rw [hconj, mul_inv_cancel_left]
    rw [e2, e3, conj_mul, e, conj_mul, ← mul_assoc (c g), z_comm (c g)]
    simp only [mul_assoc]
  have hper : ∀ g h, g⁻¹ * h ∈ K5 → b g = b h := by
    intro g h hh
    have : c g = c h := by simp only [c]; rw [QuotientGroup.eq.2 hh]
    simp only [b, this]
  let e : Fin 5 → G (Z ⧸ K5) J5 := fun i => b (Multiplicative.ofAdd (i : ℤ))
  obtain ⟨f1, f2, f3⟩ := five (zG (Z ⧸ K5) J5) e z_sq z_comm (fun i => hsq _) (by
    intro i j hij
    apply hb
    simp only [I5, Set.mem_ofPred_eq, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    omega)
  set u := e 0 * e 1 * e 2 * e 3 * e 4 with hu
  have ea : e 0 = aG _ _ := by simp [e, b, c]
  let t : Z := Multiplicative.ofAdd 1
  have s0 : c t * e 0 * (c t)⁻¹ = e 1 := by rw [hconj]; rfl
  have s1 : c t * e 1 * (c t)⁻¹ = e 2 := by rw [hconj]; rfl
  have s2 : c t * e 2 * (c t)⁻¹ = e 3 := by rw [hconj]; rfl
  have s3 : c t * e 3 * (c t)⁻¹ = e 4 := by rw [hconj]; rfl
  have s4 : c t * e 4 * (c t)⁻¹ = e 0 := by
    rw [hconj]; apply hper; rw [mem_K5]; simp [t]
  have htu : c t * u = u * c t := by
    rw [← mul_inv_eq_iff_eq_mul]
    have : c t * u * (c t)⁻¹ = (c t * e 0 * (c t)⁻¹) * (c t * e 1 * (c t)⁻¹) *
        (c t * e 2 * (c t)⁻¹) * (c t * e 3 * (c t)⁻¹) * (c t * e 4 * (c t)⁻¹) := by
      rw [hu]; group
    rw [this, s0, s1, s2, s3, s4]; exact f3
  have hcu : ∀ x, x * u = u * x := by
    have : Subgroup.centralizer {u} = ⊤ := by
      apply gen
      · rw [Subgroup.mem_centralizer_singleton_iff, ← ea]; exact f2 0
      · exact Subgroup.mem_centralizer_singleton_iff.2 (z_comm u).symm
      · intro x
        rw [Subgroup.mem_centralizer_singleton_iff]
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
        have hh : iG (Z ⧸ K5) J5 (QuotientGroup.mk h) = c t ^ (Multiplicative.toAdd h) := by
          simp only [c, ← map_zpow]
          congr 1
          rw [← QuotientGroup.mk_zpow]
          congr 1
          apply Multiplicative.toAdd.injective
          simp [t]
        rw [hh]
        exact (Commute.zpow_left htu _)
    intro x
    have hx : x ∈ Subgroup.centralizer {u} := this ▸ Subgroup.mem_top x
    exact Subgroup.mem_centralizer_singleton_iff.1 hx
  have hu1 : u ≠ 1 := by
    obtain ⟨F, Fa, -, Fh⟩ := exists_hom (I := J5) (P := ℤˣ) (-1) 1 1 (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    have Fb : ∀ h, F (b h) = -1 := by intro h; simp [b, c, Fa, Fh]
    intro h
    have := congrArg F h
    simp only [hu, map_mul, e, Fb, map_one] at this
    revert this; decide
  refine ⟨u, hu1, f1, hcu, ?_⟩
  intro hz
  obtain ⟨F, Fa, Fz, Fh⟩ := exists_hom (I := J5) (P := ℤˣ) (-1) 1 1 (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  have Fb : ∀ h, F (b h) = -1 := by intro h; simp [b, c, Fa, Fh]
  have Fu : F u = -1 := by simp only [hu, map_mul, e, Fb]; decide
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hz
  have h2 : u ^ (2 : ℤ) = 1 := by rw [zpow_two, f1]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [zpow_mul, h2, one_zpow] at hk; exact z_ne hk.symm
  · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hk
    rw [hk, Fz] at Fu
    revert Fu; decide

/-- The counterexample: `H = ℤ`, `I = {n : 5 ∤ n}`, `K = 5ℤ` (the exact period). -/
theorem counterexample :
    (∀ h, h ∈ I5 ↔ h⁻¹ ∈ I5) ∧ (1 : Z) ∉ I5 ∧ I5.Nonempty ∧ IsUnionOfCosets I5 K5 ∧
    (∀ K' : Subgroup Z, IsUnionOfCosets I5 K' → K' ≤ K5) ∧
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G Z I5 →* Q), Function.Surjective φ ∧
      φ (zG Z I5) ≠ 1 ∧
      Nat.card (G (Z ⧸ K5) J5) = 2 * Nat.card Q := by
  refine ⟨fun h => ?_, one_not_mem, ⟨Multiplicative.ofAdd 1, ?_⟩, I5_cosets, ?_, ?_⟩
  · simp only [I5, Set.mem_ofPred_eq, toAdd_inv]; omega
  · simp only [I5, Set.mem_ofPred_eq, toAdd_ofAdd]; omega
  · intro K' hK' k hk
    by_contra h
    rw [mem_K5] at h
    exact one_not_mem ((hK' 1 k hk).2 (by rw [one_mul]; exact h))
  obtain ⟨u, hu1, hu2, hcu, hzu⟩ := exists_u
  have hN := normal_zpowers hcu
  have hfin : Finite (G (Z ⧸ K5) J5) := finite_G
  obtain ⟨Φ, Φa, Φz, Φh⟩ := exists_hom (H := Z) (I := I5) (aG (Z ⧸ K5) J5) (zG (Z ⧸ K5) J5)
    ((iG (Z ⧸ K5) J5).comp (QuotientGroup.mk' K5)) a_sq z_sq a_z (fun h => h_z _)
    (fun h hh => r_mem _ ((mk_mem_J5 h).2 hh))
    (fun h hh => r_not_mem _ (fun h' => hh ((mk_mem_J5 h).1 h')))
  have hΦ : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top]
    apply gen
    · exact ⟨_, Φa⟩
    · exact ⟨_, Φz⟩
    · intro x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨_, Φh h⟩
  refine ⟨G (Z ⧸ K5) J5 ⧸ Subgroup.zpowers u, inferInstance, inferInstance,
    (QuotientGroup.mk' _).comp Φ, (QuotientGroup.mk'_surjective _).comp hΦ, ?_, ?_⟩
  · intro h
    rw [MonoidHom.comp_apply, Φz] at h
    exact hzu ((QuotientGroup.eq_one_iff _).1 h)
  · rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers u), Nat.card_zpowers,
      orderOf_eq_prime (by rw [pow_two, hu2]) hu1, mul_comm]

instance : Group.ResiduallyFinite Z := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  have hg0 : Multiplicative.toAdd g ≠ 0 := fun h => hg (Multiplicative.toAdd.injective h)
  let n : ℤ := 2 * Multiplicative.toAdd g
  refine ⟨(AddSubgroup.zmultiples n).toSubgroup, ?_, ?_⟩
  · constructor
    rw [AddSubgroup.index_toSubgroup, Int.index_zmultiples]
    simp only [n]; omega
  · intro h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (show Multiplicative.toAdd g ∈ _ from h)
    simp only [n, smul_eq_mul] at hk
    have h1 : (2 * k - 1) * Multiplicative.toAdd g = 0 := by linear_combination hk
    rcases mul_eq_zero.1 h1 with h2 | h2
    · omega
    · exact hg0 h2

theorem solution : ¬ Statement := by
  intro S
  obtain ⟨h1, h2, -, h3, h4, Q, _, _, φ, h5, h6, h7⟩ := counterexample
  have := S Z I5 h1 h2 K5 h3 (fun K' _ _ => h4 K') Q φ h5 h6
  have hpos : 0 < Nat.card Q := Nat.card_pos
  change Nat.card (G (Z ⧸ K5) J5) ≤ _ at this
  omega

end Swarm
