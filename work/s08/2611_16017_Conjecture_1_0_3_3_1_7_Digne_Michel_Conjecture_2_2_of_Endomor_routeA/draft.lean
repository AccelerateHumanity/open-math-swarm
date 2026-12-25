import Mathlib

namespace Swarm

open CoxeterSystem

variable {B : Type} (M : CoxeterMatrix B)

/-- The braid relations of a Coxeter matrix: the two alternating words of length `M i j`
in `i, j` agree (no relation if `M i j = 0`, i.e. infinity; trivial if `i = j`). -/
def braidRels : Set (FreeGroup B) :=
  {r | ∃ i j : B, M i j ≠ 0 ∧
    r = ((alternatingWord i j (M i j)).map FreeGroup.of).prod *
        (((alternatingWord j i (M i j)).map FreeGroup.of).prod)⁻¹}

/-- The Artin braid group of a Coxeter matrix. -/
abbrev Artin : Type := PresentedGroup (braidRels M)

/-- The canonical lift `W → Br_W`: the product in the Artin group of a reduced word of `w`
(independent of the reduced word by Matsumoto's theorem). -/
noncomputable def braidLift (w : M.Group) : Artin M :=
  ((M.toCoxeterSystem.exists_isReduced w).choose.map
    (fun i => (PresentedGroup.of i : Artin M))).prod

/-- A diagram automorphism; these are the automorphisms of `W` preserving `S`. -/
def IsDiagramAut (δ : Equiv.Perm B) : Prop := ∀ i j, M (δ i) (δ j) = M i j

/-- `θ` is the automorphism of `W` that permutes the simple reflections by `δ`. -/
def InducesW (δ : Equiv.Perm B) (θ : MulAut M.Group) : Prop :=
  ∀ i, θ (M.simple i) = M.simple (δ i)

/-- `θ` is the automorphism of `Br_W` that permutes the standard generators by `δ`. -/
def InducesBr (δ : Equiv.Perm B) (θ : MulAut (Artin M)) : Prop :=
  ∀ i, θ (PresentedGroup.of i) = PresentedGroup.of (δ i)

/-- The semidirect product `G ⋊ ⟨θ⟩`. -/
abbrev Ext {G : Type} [Group G] (θ : MulAut G) : Type :=
  G ⋊[(Subgroup.zpowers θ).subtype] (Subgroup.zpowers θ)

/-- The element `g θ` of `G ⋊ ⟨θ⟩`. -/
def tw {G : Type} [Group G] (θ : MulAut G) (g : G) : Ext θ :=
  ⟨g, ⟨θ, Subgroup.mem_zpowers θ⟩⟩

/-- `w0` is the longest element of `W`. -/
def IsLongest (w0 : M.Group) : Prop :=
  ∀ w, M.toCoxeterSystem.length w ≤ M.toCoxeterSystem.length w0

/-- `c δ` is a root of the full twist: `(𝐜 δ)^d = 𝐰₀² δ^d` in `Br_W ⋊ ⟨δ⟩`. -/
def IsRoot (θB : MulAut (Artin M)) (w0 : M.Group) (d : ℕ) (c : M.Group) : Prop :=
  tw θB (braidLift M c) ^ d = SemidirectProduct.inl (braidLift M w0 ^ 2) * tw θB 1 ^ d

/-- `c δ` is a good root: moreover `ℓ((cδ)^i) = i ℓ(cδ)` for `1 ≤ i ≤ ⌊d/2⌋`,
where `ℓ(x δ^j) = ℓ(x)`. -/
def IsGoodRoot (θW : MulAut M.Group) (θB : MulAut (Artin M)) (w0 : M.Group) (d : ℕ)
    (c : M.Group) : Prop :=
  IsRoot M θB w0 d c ∧ ∀ i, 1 ≤ i → i ≤ d / 2 →
    M.toCoxeterSystem.length (tw θW c ^ i).left = i * M.toCoxeterSystem.length c

/-- arXiv:2611.16017, Conjecture 1.0.3 = 3.1.7 (Digne-Michel): for a finite Weyl group `W`
(finite Coxeter group with all `m(s,t)`, `s ≠ t`, in `{2,3,4,6}`), a diagram automorphism `δ`
and `d ≥ 1`, any two good `d`-th roots of the full twist in `W δ` are conjugate under `Br_W`. -/
def Statement : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) [Finite M.Group],
    (∀ i j, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Set ℕ)) →
    ∀ (δ : Equiv.Perm B), IsDiagramAut M δ →
    ∀ (θW : MulAut M.Group) (θB : MulAut (Artin M)), InducesW M δ θW → InducesBr M δ θB →
    ∀ (w0 : M.Group), IsLongest M w0 → ∀ (d : ℕ), 1 ≤ d →
    ∀ c c' : M.Group, IsGoodRoot M θW θB w0 d c → IsGoodRoot M θW θB w0 d c' →
      ∃ g : Artin M,
        (SemidirectProduct.inl g : Ext θB) * tw θB (braidLift M c) *
          (SemidirectProduct.inl g)⁻¹ = tw θB (braidLift M c')

/-- Lemma 1, odd case: `y = b^{-p} Z` is a square root of `b σ⁻¹`. -/
theorem odd_sq {G : Type*} [Group G] (b Z σ : G) (p : ℕ) (hZ : ∀ g, Commute Z g)
    (h : b ^ (2 * p + 1) = Z ^ 2 * σ) : ((b ^ p)⁻¹ * Z) ^ 2 * σ = b := by
  rw [((hZ (b ^ p)⁻¹).symm).mul_pow, mul_assoc, ← h, inv_pow, ← pow_mul]
  rw [show 2 * p + 1 = p * 2 + 1 by ring, pow_succ, inv_mul_cancel_left]

/-- Lemma 1, odd case: `y^d = σ^{-p} Z`. -/
theorem odd_pow {G : Type*} [Group G] (b Z σ : G) (p : ℕ) (hZ : ∀ g, Commute Z g)
    (h : b ^ (2 * p + 1) = Z ^ 2 * σ) :
    ((b ^ p)⁻¹ * Z) ^ (2 * p + 1) = (σ ^ p)⁻¹ * Z := by
  have h1 : (b ^ p) ^ (2 * p + 1) = Z ^ (2 * p) * σ ^ p := by
    rw [← pow_mul, mul_comm, pow_mul, h, ((hZ σ).pow_left 2).mul_pow, ← pow_mul]
  rw [((hZ (b ^ p)⁻¹).symm).mul_pow, inv_pow, h1, pow_succ, mul_inv_rev]
  group

/-- Remaining: the geometric part (writeup.md, Sections 1 and 3-5). -/
theorem solution : Statement := by
  sorry

end Swarm
