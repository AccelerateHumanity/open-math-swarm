import Mathlib

/-!
# A counterexample to Conjecture 4.1 of Chapelier-Laget and Fromentin (arXiv:2412.19593)

For a finite Weyl group `W` with positive roots `Φ⁺`, put
`L_{k,h}(w) = #{α ∈ Φ⁺ : w⁻¹(α) ∈ Φ⁻, ht(α) ≡ h (mod k)}` and
`B_{k,h}(q) = ∑_{w ∈ W} q^{L_{k,h}(w)}`.  The conjecture says that `B_{k,h}` is unimodal for all
`k ≥ 3`, `h ≥ 1` when `W ≠ W(F₄)`, and for all `k ≥ 4`, `h ≥ 1` when `W = W(F₄)`.

For `W = W(G₂)`, `k = 3`, `h = 2` one gets `B_{3,2}(q) = 5 + 2q + 5q²`, which is not unimodal.
-/

namespace Swarm

open Polynomial Module

section Definitions

variable {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N}

/-- The Weyl group of a finite root system is finite: it acts faithfully on the roots. -/
instance finite_weylGroup [Finite ι] (P : RootPairing ι ℝ M N) [P.IsRootSystem] :
    Finite P.weylGroup := by
  have hinj : Function.Injective P.weylGroupToPerm := by
    intro g g' h
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on_range (v := P.root) RootPairing.IsRootSystem.span_root_eq_top
    intro i
    have h1 := P.weylGroup_apply_root g i
    have h2 := P.weylGroup_apply_root g' i
    rw [h] at h1
    exact h1.trans h2.symm
  exact Finite.of_injective _ hinj

/-- The statistic `L_{k,h}(w)`: the number of positive roots `α` such that `w⁻¹(α)` is a negative
root and `ht(α) ≡ h (mod k)`.  Roots are given by their indices `i : ι`; the Weyl group acts on the
indices through `RootPairing.weylGroupToPerm`; heights are taken with respect to the base `b`, and
a root is positive (negative) when its height is positive (negative). -/
noncomputable def modLength (b : P.Base) (k : ℕ) (h : ℤ) (w : P.weylGroup) : ℕ :=
  Nat.card {i : ι // 0 < b.height i ∧ b.height (P.weylGroupToPerm w⁻¹ i) < 0 ∧
    b.height i ≡ h [ZMOD k]}

/-- The polynomial `B_{k,h}(q) = ∑_{w ∈ W} q^{L_{k,h}(w)}`. -/
noncomputable def modLengthPoly [Finite ι] [P.IsRootSystem] (b : P.Base) (k : ℕ) (h : ℤ) : ℕ[X] :=
  letI := Fintype.ofFinite P.weylGroup
  ∑ w : P.weylGroup, X ^ modLength b k h w

/-- The root system is of type `F₄`: after numbering the simple roots suitably, its Cartan matrix
is the Cartan matrix `F₄`. -/
def IsTypeF4 [P.IsCrystallographic] (b : P.Base) : Prop :=
  ∃ e : b.support ≃ Fin 4, ∀ i j, b.cartanMatrix i j = CartanMatrix.F₄ (e i) (e j)

end Definitions

/-- A polynomial is unimodal if for some `m` its coefficients satisfy `aₙ ≤ aₙ₊₁` for all `n < m`
and `aₙ₊₁ ≤ aₙ` for all `n ≥ m`. -/
def IsUnimodal (p : ℕ[X]) : Prop :=
  ∃ m : ℕ, (∀ n < m, p.coeff n ≤ p.coeff (n + 1)) ∧ ∀ n, m ≤ n → p.coeff (n + 1) ≤ p.coeff n

/-- Conjecture 4.1 of N. Chapelier-Laget and J. Fromentin, "A counterexample to a Brenti-Carnevale
conjecture", arXiv:2412.19593: for any finite Weyl group `W ≠ W(F₄)`, any `k ≥ 3` and any `h ≥ 1`,
the polynomial `B_{k,h}(q)` is unimodal; for `W = W(F₄)`, the polynomial `B_{k,h}(q)` is unimodal
for any `k ≥ 4` and any `h ≥ 1`.  A finite Weyl group with its simple system is given by a finite
reduced crystallographic root system `P` over `ℝ` with a base `b`. -/
def Statement : Prop :=
  ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base),
    (¬ IsTypeF4 b → ∀ k : ℕ, 3 ≤ k → ∀ h : ℤ, 1 ≤ h → IsUnimodal (modLengthPoly b k h)) ∧
    (IsTypeF4 b → ∀ k : ℕ, 4 ≤ k → ∀ h : ℤ, 1 ≤ h → IsUnimodal (modLengthPoly b k h))

/-! ### The root system `G₂`

The root with index `j : Fin 12` points in the direction `30·j` degrees; even indices are the short
roots.  The simple roots are `α = root 0` (short) and `β = root 5` (long).  Roots are written in the
basis `α, β`; a coroot `γ` is written as `(⟨α, γ⟩, ⟨β, γ⟩)`, so that the pairing is the dot
product. -/

/-- Coefficient of the short simple root `α`; it is also the first coordinate of the root. -/
def ra : Fin 12 → ℤ := ![1, 3, 2, 3, 1, 0, -1, -3, -2, -3, -1, 0]
/-- Coefficient of the long simple root `β`; it is also the second coordinate of the root. -/
def rb : Fin 12 → ℤ := ![0, 1, 1, 2, 1, 1, 0, -1, -1, -2, -1, -1]
/-- Pairing of the coroot with `α`. -/
def ca : Fin 12 → ℤ := ![2, 1, 1, 0, -1, -1, -2, -1, -1, 0, 1, 1]
/-- Pairing of the coroot with `β`. -/
def cb : Fin 12 → ℤ := ![-3, -1, 0, 1, 3, 2, 3, 1, 0, -1, -3, -2]

/-- The roots of `G₂`. -/
def g2root (i : Fin 12) : Fin 2 → ℝ := ![(ra i : ℝ), (rb i : ℝ)]
/-- The coroots of `G₂`. -/
def g2coroot (i : Fin 12) : Fin 2 → ℝ := ![(ca i : ℝ), (cb i : ℝ)]

lemma g2root_injective : Function.Injective g2root := by
  intro i j h
  have h0 : ra i = ra j := by simpa [g2root] using congrFun h 0
  have h1 : rb i = rb j := by simpa [g2root] using congrFun h 1
  clear h
  revert i j; decide

lemma g2coroot_injective : Function.Injective g2coroot := by
  intro i j h
  have h0 : ca i = ca j := by simpa [g2coroot] using congrFun h 0
  have h1 : cb i = cb j := by simpa [g2coroot] using congrFun h 1
  clear h
  revert i j; decide

/-- The reflection in root `i` maps the root at angle `30·j` to the one at angle
`180 + 60·i - 30·j`. -/
def g2refl (i : Fin 12) : Fin 12 ≃ Fin 12 where
  toFun j := 2 * i + 6 - j
  invFun j := 2 * i + 6 - j
  left_inv := by revert i; decide
  right_inv := by revert i; decide

/-- The dot product on `ℝ²`. -/
noncomputable def dot : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  (dotProductEquiv ℝ (Fin 2)).toLinearMap

lemma dot_apply (x y : Fin 2 → ℝ) : dot x y = x 0 * y 0 + x 1 * y 1 := by
  simp [dot, dotProduct, Fin.sum_univ_two]

instance : dot.IsPerfPair := by
  apply LinearMap.IsPerfPair.of_bijective
  exact (dotProductEquiv ℝ (Fin 2)).bijective

lemma dot_g2 (i j : Fin 12) :
    dot (g2root i) (g2coroot j) = ((ra i * ca j + rb i * cb j : ℤ) : ℝ) := by
  simp [dot_apply, g2root, g2coroot]

/-- The root system of type `G₂`. -/
noncomputable def G2 : RootPairing (Fin 12) ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toLinearMap := dot
  root := ⟨g2root, g2root_injective⟩
  coroot := ⟨g2coroot, g2coroot_injective⟩
  root_coroot_two i := by
    have : ra i * ca i + rb i * cb i = 2 := by revert i; decide
    change dot (g2root i) (g2coroot i) = 2
    rw [dot_g2, this]; norm_num
  reflectionPerm := g2refl
  reflectionPerm_root i j := by
    have h0 : ra j - (ra j * ca i + rb j * cb i) * ra i = ra (g2refl i j) := by
      revert i j; decide
    have h1 : rb j - (ra j * ca i + rb j * cb i) * rb i = rb (g2refl i j) := by
      revert i j; decide
    change g2root j - dot (g2root j) (g2coroot i) • g2root i = g2root (g2refl i j)
    rw [dot_g2]
    ext t
    fin_cases t
    · simp only [g2root]; rw [← h0]; simp
    · simp only [g2root]; rw [← h1]; simp
  reflectionPerm_coroot i j := by
    have h0 : ca j - (ra i * ca j + rb i * cb j) * ca i = ca (g2refl i j) := by
      revert i j; decide
    have h1 : cb j - (ra i * ca j + rb i * cb j) * cb i = cb (g2refl i j) := by
      revert i j; decide
    change g2coroot j - dot (g2root i) (g2coroot j) • g2coroot i = g2coroot (g2refl i j)
    rw [dot_g2]
    ext t
    fin_cases t
    · simp only [g2coroot]; rw [← h0]; simp
    · simp only [g2coroot]; rw [← h1]; simp

lemma G2_root (i : Fin 12) : G2.root i = g2root i := rfl
lemma G2_coroot (i : Fin 12) : G2.coroot i = g2coroot i := rfl

lemma root_eq (i : Fin 12) : G2.root i = ra i • G2.root 0 + rb i • G2.root 5 := by
  simp only [G2_root]
  ext t
  fin_cases t <;> simp [g2root, ra, rb]

/-- Coefficients of a coroot in the simple coroots. -/
def da : Fin 12 → ℤ := ![1, 1, 2, 1, 1, 0, -1, -1, -2, -1, -1, 0]
/-- Coefficients of a coroot in the simple coroots. -/
def db : Fin 12 → ℤ := ![0, 1, 3, 2, 3, 1, 0, -1, -3, -2, -3, -1]

lemma coroot_eq (i : Fin 12) : G2.coroot i = da i • G2.coroot 0 + db i • G2.coroot 5 := by
  have h0 : ca i = da i * ca 0 + db i * ca 5 := by revert i; decide
  have h1 : cb i = da i * cb 0 + db i * cb 5 := by revert i; decide
  simp only [G2_coroot]
  ext t
  fin_cases t
  · simp [g2coroot, h0]
  · simp [g2coroot, h1]

lemma linInd_root : LinearIndependent ℝ ![G2.root 0, G2.root 5] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [G2_root, g2root, ra, rb] at h0 h1
  exact ⟨h0, h1⟩

lemma linInd_coroot : LinearIndependent ℝ ![G2.coroot 0, G2.coroot 5] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [G2_coroot, g2coroot, ca, cb] at h0 h1
  constructor <;> linarith

lemma span_eq_top {v w : Fin 2 → ℝ} (h : LinearIndependent ℝ ![v, w]) (f : Fin 12 → Fin 2 → ℝ)
    (hv : v ∈ Set.range f) (hw : w ∈ Set.range f) : Submodule.span ℝ (Set.range f) = ⊤ := by
  have h1 := h.span_eq_top_of_card_eq_finrank (by simp)
  rw [eq_top_iff, ← h1]
  apply Submodule.span_mono
  rintro _ ⟨t, rfl⟩
  fin_cases t
  · exact hv
  · exact hw

instance : G2.IsRootSystem where
  span_root_eq_top := span_eq_top linInd_root _ ⟨0, rfl⟩ ⟨5, rfl⟩
  span_coroot_eq_top := span_eq_top linInd_coroot _ ⟨0, rfl⟩ ⟨5, rfl⟩

instance : G2.IsCrystallographic where
  exists_value i j := ⟨ra i * ca j + rb i * cb j, (dot_g2 i j).symm⟩

instance : G2.IsReduced where
  eq_or_eq_neg i j h := by
    by_contra hc
    apply h
    have hij : i ≠ j := fun e => hc (Or.inl (by rw [e]))
    have hij' : i ≠ j + 6 := by
      intro e
      apply hc
      right
      have h0 : ra (j + 6) = - ra j := by clear * -; revert j; decide
      have h1 : rb (j + 6) = - rb j := by clear * -; revert j; decide
      rw [e]
      ext t
      fin_cases t
      · simp [G2_root, g2root, h0]
      · simp [G2_root, g2root, h1]
    have hd : ra i * rb j - rb i * ra j ≠ 0 := by
      clear h hc; revert i j; decide
    have hd' : (ra i : ℝ) * rb j - rb i * ra j ≠ 0 := by exact_mod_cast hd
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp [G2_root, g2root] at h0 h1
    constructor
    · apply (mul_eq_zero.mp _).resolve_right hd'
      linear_combination (rb j : ℝ) * h0 - (ra j : ℝ) * h1
    · apply (mul_eq_zero.mp _).resolve_right hd'
      linear_combination (ra i : ℝ) * h1 - (rb i : ℝ) * h0

/-- `G₂` is irreducible, so the counterexample is not an artefact of allowing products. -/
instance : G2.IsIrreducible := by
  apply RootPairing.IsIrreducible.mk'
  intro q hq hne
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff q).mp hne
  -- a root pairing nontrivially with an element of `q` lies in `q`
  have key : ∀ i, ∀ x ∈ q, dot x (g2coroot i) ≠ 0 → G2.root i ∈ q := by
    intro i x hx hne
    have h1 : G2.reflection i x ∈ q := hq i hx
    have h2 : G2.reflection i x = x - dot x (g2coroot i) • G2.root i :=
      G2.reflection_apply i x
    have h3 : dot x (g2coroot i) • G2.root i ∈ q := by
      have := q.sub_mem hx h1
      rw [h2] at this
      simpa using this
    exact (q.smul_mem_iff hne).mp h3
  have h05 : dot (G2.root 0) (g2coroot 5) ≠ 0 := by
    rw [G2_root, dot_g2]; norm_num [ra, rb, ca, cb]
  have h50 : dot (G2.root 5) (g2coroot 0) ≠ 0 := by
    rw [G2_root, dot_g2]; norm_num [ra, rb, ca, cb]
  have hboth : G2.root 0 ∈ q ∧ G2.root 5 ∈ q := by
    by_cases h0 : dot v (g2coroot 0) = 0
    · by_cases h5 : dot v (g2coroot 5) = 0
      · exfalso
        apply hv0
        simp [dot_apply, g2coroot, ca, cb] at h0 h5
        ext t
        fin_cases t
        · change v 0 = 0; linarith
        · change v 1 = 0; linarith
      · have := key 5 v hv h5
        exact ⟨key 0 _ this h50, this⟩
    · have := key 0 v hv h0
      exact ⟨this, key 5 _ this h05⟩
  have h1 := linInd_root.span_eq_top_of_card_eq_finrank (by simp)
  rw [eq_top_iff, ← h1, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  fin_cases t
  · exact hboth.1
  · exact hboth.2

lemma mem_closure_aux {A : Type} [AddCommGroup A] (f : Fin 12 → A) (a b : Fin 12 → ℤ)
    (hf : ∀ i, f i = a i • f 0 + b i • f 5)
    (hab : ∀ i, (0 ≤ a i ∧ 0 ≤ b i) ∨ (0 ≤ - a i ∧ 0 ≤ - b i)) (i : Fin 12) :
    f i ∈ AddSubmonoid.closure (f '' (({0, 5} : Finset (Fin 12)) : Set (Fin 12))) ∨
    - f i ∈ AddSubmonoid.closure (f '' (({0, 5} : Finset (Fin 12)) : Set (Fin 12))) := by
  have m0 : f 0 ∈ AddSubmonoid.closure (f '' (({0, 5} : Finset (Fin 12)) : Set (Fin 12))) :=
    AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
  have m5 : f 5 ∈ AddSubmonoid.closure (f '' (({0, 5} : Finset (Fin 12)) : Set (Fin 12))) :=
    AddSubmonoid.subset_closure ⟨5, by simp, rfl⟩
  have key : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x • f 0 + y • f 5 ∈
      AddSubmonoid.closure (f '' (({0, 5} : Finset (Fin 12)) : Set (Fin 12))) := by
    intro x y hx hy
    lift x to ℕ using hx
    lift y to ℕ using hy
    rw [natCast_zsmul, natCast_zsmul]
    exact add_mem (nsmul_mem m0 x) (nsmul_mem m5 y)
  rcases hab i with h | h
  · left; rw [hf i]; exact key _ _ h.1 h.2
  · right
    have : - f i = (- a i) • f 0 + (- b i) • f 5 := by rw [hf i]; simp [neg_smul]; abel
    rw [this]; exact key _ _ h.1 h.2

lemma linIndepOn_aux (f : Fin 12 → Fin 2 → ℝ) (h : LinearIndependent ℝ ![f 0, f 5]) :
    LinearIndepOn ℝ f (({0, 5} : Finset (Fin 12)) : Set (Fin 12)) := by
  have : (({0, 5} : Finset (Fin 12)) : Set (Fin 12)) = {0, 5} := by simp
  rw [this, LinearIndepOn.pair_iff f (by decide)]
  exact LinearIndependent.pair_iff.mp h

/-- The base `{α, β}` of `G₂`. -/
noncomputable def G2base : G2.Base where
  support := {0, 5}
  linearIndepOn_root := linIndepOn_aux _ linInd_root
  linearIndepOn_coroot := linIndepOn_aux _ linInd_coroot
  root_mem_or_neg_mem := mem_closure_aux _ ra rb root_eq (by decide)
  coroot_mem_or_neg_mem := mem_closure_aux _ da db coroot_eq (by decide)

lemma height_eq (i : Fin 12) : G2base.height i = ra i + rb i := by
  have h := RootPairing.Base.height_eq_sum (b := G2base) (i := i)
    (f := fun j => if j = 0 then ra i else rb i) (by
      change G2.root i = ∑ j ∈ ({0, 5} : Finset (Fin 12)), _
      rw [Finset.sum_pair (by decide)]
      simpa using root_eq i)
  rw [h]
  change ∑ j ∈ ({0, 5} : Finset (Fin 12)), _ = _
  rw [Finset.sum_pair (by decide)]
  simp

lemma not_isTypeF4 : ¬ IsTypeF4 G2base := by
  rintro ⟨e, -⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_coe] at h
  have h2 : G2base.support.card = 2 := by
    change ({0, 5} : Finset (Fin 12)).card = 2
    decide
  rw [h2] at h
  simp at h

/-! ### The twelve elements of the Weyl group -/

/-- The elements of the Weyl group as permutations of the roots: the rotations `x ↦ 2a + x` and the
reflections `x ↦ 2a - x`. -/
def elt (q : Fin 6 × Bool) : Equiv.Perm (Fin 12) where
  toFun x := if q.2 then 2 * (Fin.castLE (by norm_num) q.1) + x
    else 2 * (Fin.castLE (by norm_num) q.1) - x
  invFun x := if q.2 then x - 2 * (Fin.castLE (by norm_num) q.1)
    else 2 * (Fin.castLE (by norm_num) q.1) - x
  left_inv := by revert q; decide
  right_inv := by revert q; decide

lemma elt_injective : Function.Injective elt := by
  have h : ∀ q q' : Fin 6 × Bool, elt q 0 = elt q' 0 → elt q 1 = elt q' 1 → q = q' := by decide
  intro q q' e
  exact h q q' (by rw [e]) (by rw [e])

lemma elt_mul (q q' : Fin 6 × Bool) : ∃ r, elt r = elt q * elt q' := by
  have h : ∀ q q' : Fin 6 × Bool, ∃ r, ∀ x, elt r x = elt q (elt q' x) := by decide +kernel
  obtain ⟨r, hr⟩ := h q q'
  exact ⟨r, Equiv.ext hr⟩

lemma elt_refl (i : Fin 12) : ∃ r, elt r = g2refl i := by
  have h : ∀ i : Fin 12, ∃ r, ∀ x, elt r x = g2refl i x := by decide +kernel
  obtain ⟨r, hr⟩ := h i
  exact ⟨r, Equiv.ext hr⟩

lemma elt_eq_prod (q : Fin 6 × Bool) :
    (∃ i, elt q = g2refl i) ∨ ∃ i j, elt q = g2refl i * g2refl j := by
  have h : ∀ q : Fin 6 × Bool, (∃ i, ∀ x, elt q x = g2refl i x) ∨
      ∃ i j, ∀ x, elt q x = g2refl i (g2refl j x) := by decide +kernel
  rcases h q with ⟨i, hi⟩ | ⟨i, j, hij⟩
  · exact Or.inl ⟨i, Equiv.ext hi⟩
  · exact Or.inr ⟨i, j, Equiv.ext hij⟩

lemma range_perm : Set.range G2.weylGroupToPerm = Set.range elt := by
  have h0 : Set.range G2.weylGroupToPerm =
      (Subgroup.closure (Set.range G2.reflectionPerm) : Set (Equiv.Perm (Fin 12))) := by
    rw [← RootPairing.range_weylGroupToPerm]; rfl
  rw [h0]
  apply Set.Subset.antisymm
  · intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact elt_refl i
    | one => exact ⟨(0, true), by ext x; revert x; decide⟩
    | mul x y _ _ hx hy =>
      obtain ⟨q, rfl⟩ := hx
      obtain ⟨q', rfl⟩ := hy
      exact elt_mul q q'
    | inv x _ hx =>
      obtain ⟨q, rfl⟩ := hx
      have h : ∀ q : Fin 6 × Bool, ∃ r, ∀ x, elt r x = (elt q).symm x := by decide +kernel
      obtain ⟨r, hr⟩ := h q
      exact ⟨r, Equiv.ext hr⟩
  · rintro _ ⟨q, rfl⟩
    have hr : ∀ i, g2refl i ∈ Subgroup.closure (Set.range G2.reflectionPerm) :=
      fun i => Subgroup.subset_closure ⟨i, rfl⟩
    rcases elt_eq_prod q with ⟨i, hi⟩ | ⟨i, j, hij⟩
    · rw [hi]; exact hr i
    · rw [hij]; exact mul_mem (hr i) (hr j)

lemma perm_injective : Function.Injective G2.weylGroupToPerm := by
  intro g g' h
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective G2
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on_range (v := G2.root) RootPairing.IsRootSystem.span_root_eq_top
  intro i
  have h1 := G2.weylGroup_apply_root g i
  have h2 := G2.weylGroup_apply_root g' i
  rw [h] at h1
  exact h1.trans h2.symm

/-- The Weyl group of `G₂` is in bijection with the twelve permutations `elt q`. -/
lemma exists_equiv : ∃ e : (Fin 6 × Bool) ≃ G2.weylGroup, ∀ q, G2.weylGroupToPerm (e q) = elt q := by
  have h : ∀ q, ∃ w, G2.weylGroupToPerm w = elt q := by
    intro q
    have : elt q ∈ Set.range G2.weylGroupToPerm := by rw [range_perm]; exact ⟨q, rfl⟩
    exact this
  choose f hf using h
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro q q' e
    apply elt_injective
    rw [← hf, ← hf, e]
  · intro w
    have : G2.weylGroupToPerm w ∈ Set.range elt := by rw [← range_perm]; exact ⟨w, rfl⟩
    obtain ⟨q, hq⟩ := this
    exact ⟨q, perm_injective ((hf q).trans hq)⟩

/-- The value of `L_{3,2}` on the inverse of the element with index `q`, in computable form. -/
def val (q : Fin 6 × Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin 12 => 0 < ra i + rb i ∧
    ra (elt q i) + rb (elt q i) < 0 ∧ (ra i + rb i) % 3 = 2).card

lemma modLength_eq (w : G2.weylGroup) (q : Fin 6 × Bool) (h : G2.weylGroupToPerm w⁻¹ = elt q) :
    modLength G2base 3 2 w = val q := by
  unfold modLength val
  rw [h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext i
  simp only [height_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- `B_{3,2}(q) = 5 + 2q + 5q²` for the Weyl group of type `G₂`. -/
theorem poly_G2 : modLengthPoly G2base 3 2 = 5 + 2 * X + 5 * X ^ 2 := by
  obtain ⟨e, he⟩ := exists_equiv
  unfold modLengthPoly
  let _ := Fintype.ofFinite G2.weylGroup
  have h1 : ∑ w : G2.weylGroup, (X : ℕ[X]) ^ modLength G2base 3 2 w =
      ∑ q : Fin 6 × Bool, (X : ℕ[X]) ^ val q := by
    symm
    apply Fintype.sum_equiv (e.trans (Equiv.inv _))
    intro q
    rw [modLength_eq _ q]
    simp [he]
  have h2 : ∀ q : Fin 6 × Bool, val q =
      if q.2 then (![0, 1, 2, 2, 1, 0] : Fin 6 → ℕ) q.1
      else (![2, 2, 0, 0, 0, 2] : Fin 6 → ℕ) q.1 := by decide +kernel
  refine h1.trans ?_
  simp only [h2, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_six]
  simp
  ring

/-- The polynomial `5 + 2q + 5q²` is not unimodal. -/
lemma not_unimodal : ¬ IsUnimodal (5 + 2 * X + 5 * X ^ 2) := by
  have c0 : (5 + 2 * X + 5 * X ^ 2 : ℕ[X]).coeff 0 = 5 := by
    simp [coeff_X, coeff_X_pow, coeff_ofNat_mul]
  have c1 : (5 + 2 * X + 5 * X ^ 2 : ℕ[X]).coeff 1 = 2 := by
    simp [coeff_X, coeff_X_pow, coeff_ofNat_mul]
  have c2 : (5 + 2 * X + 5 * X ^ 2 : ℕ[X]).coeff 2 = 5 := by
    simp [coeff_X, coeff_X_pow, coeff_ofNat_mul]
  rintro ⟨m, h1, h2⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := h2 1 (by norm_num)
    rw [c1, c2] at this
    omega
  · have := h1 0 hm
    rw [c0, c1] at this
    omega

/-- Conjecture 4.1 of arXiv:2412.19593 is false: it fails for the (irreducible) Weyl group of type
`G₂` with `k = 3` and `h = 2`. -/
theorem solution : ¬ Statement := by
  intro H
  have h := (H (Fin 12) (Fin 2 → ℝ) (Fin 2 → ℝ) G2 G2base).1 not_isTypeF4 3 le_rfl 2 (by norm_num)
  rw [poly_G2] at h
  exact not_unimodal h

end Swarm
