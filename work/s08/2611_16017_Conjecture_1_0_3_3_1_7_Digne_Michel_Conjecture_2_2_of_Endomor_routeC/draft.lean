import Mathlib

namespace Swarm

open CoxeterMatrix CoxeterSystem

variable {B : Type} (M : CoxeterMatrix B)

/-- The Artin braid relators of `M`: for all `i, j` the alternating word `i j i ...` with `M i j`
letters equals the alternating word `j i j ...` with `M i j` letters (no condition if
`M i j = 0`, which encodes an infinite bond; it does not occur for finite `W`). -/
def artinRelators : Set (FreeGroup B) :=
  Set.range fun p : B × B =>
    ((alternatingWord p.1 p.2 (M p.1 p.2)).map FreeGroup.of).prod *
      (((alternatingWord p.2 p.1 (M p.1 p.2)).map FreeGroup.of).prod)⁻¹

/-- The Artin braid group `Br_W` of the Coxeter group with Coxeter matrix `M`. -/
abbrev Braid : Type := PresentedGroup (artinRelators M)

/-- The Coxeter system `(W, S)` of `M`. -/
abbrev cs : CoxeterSystem M M.Group := M.toCoxeterSystem

/-- Automorphisms of `W` preserving `S`, given by the permutation of `S` they induce. -/
def DiagramAut : Type := {p : Equiv.Perm B // ∀ i j, M (p i) (p j) = M i j}

variable {M}

/-- The inverse of a diagram automorphism. -/
def DiagramAut.symm (p : DiagramAut M) : DiagramAut M :=
  ⟨p.1.symm, fun i j => by simpa using (p.2 (p.1.symm i) (p.1.symm j)).symm⟩

lemma map_alternatingWord (p : B → B) (i j : B) (m : ℕ) :
    (alternatingWord i j m).map p = alternatingWord (p i) (p j) m := by
  induction m generalizing i j with
  | zero => rfl
  | succ n ih => simp [alternatingWord, ih, List.concat_eq_append]

/-- The endomorphism of `Br_W` induced by a diagram automorphism. -/
def braidHom (p : DiagramAut M) : Braid M →* Braid M :=
  PresentedGroup.toGroup (f := fun i => PresentedGroup.of (p.1 i)) (by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have h : ∀ l : List B, FreeGroup.lift (fun i => (PresentedGroup.of (p.1 i) : Braid M))
        (l.map FreeGroup.of).prod =
        PresentedGroup.mk (artinRelators M) (((l.map p.1).map FreeGroup.of).prod) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.prod_cons, map_mul, ih,
          FreeGroup.lift_apply_of]; rfl
    have h1 : PresentedGroup.mk (artinRelators M)
        (((alternatingWord (p.1 i) (p.1 j) (M (p.1 i) (p.1 j))).map FreeGroup.of).prod *
          (((alternatingWord (p.1 j) (p.1 i) (M (p.1 i) (p.1 j))).map FreeGroup.of).prod)⁻¹) = 1 :=
      PresentedGroup.one_of_mem ⟨(p.1 i, p.1 j), rfl⟩
    rw [map_mul, map_inv, h, h, map_alternatingWord, map_alternatingWord, ← map_inv, ← map_mul,
      ← p.2 i j]
    exact h1)

@[simp] lemma braidHom_of (p : DiagramAut M) (i : B) :
    braidHom p (PresentedGroup.of i) = PresentedGroup.of (p.1 i) := by
  simp [braidHom]

/-- The automorphism of `Br_W` induced by a diagram automorphism. -/
def braidAut (p : DiagramAut M) : MulAut (Braid M) :=
  MonoidHom.toMulEquiv (braidHom p) (braidHom p.symm)
    (PresentedGroup.ext fun i => by
      rw [MonoidHom.comp_apply, braidHom_of, braidHom_of]; simp [DiagramAut.symm])
    (PresentedGroup.ext fun i => by
      rw [MonoidHom.comp_apply, braidHom_of, braidHom_of]; simp [DiagramAut.symm])

/-- The endomorphism of `W` induced by a diagram automorphism. -/
def coxHom (p : DiagramAut M) : M.Group →* M.Group :=
  (cs M).lift ⟨fun i => (cs M).simple (p.1 i), fun i j => by
    rw [← p.2 i j]; exact (cs M).simple_mul_simple_pow _ _⟩

@[simp] lemma coxHom_simple (p : DiagramAut M) (i : B) :
    coxHom p ((cs M).simple i) = (cs M).simple (p.1 i) :=
  (cs M).lift_apply_simple _ i

/-- The automorphism of `W` induced by a diagram automorphism. -/
def coxAut (p : DiagramAut M) : MulAut M.Group :=
  MonoidHom.toMulEquiv (coxHom p) (coxHom p.symm)
    ((cs M).ext_simple fun i => by
      rw [MonoidHom.comp_apply, coxHom_simple, coxHom_simple]; simp [DiagramAut.symm])
    ((cs M).ext_simple fun i => by
      rw [MonoidHom.comp_apply, coxHom_simple, coxHom_simple]; simp [DiagramAut.symm])

/-- `W ⋊ ⟨δ⟩`. -/
abbrev CoxExt (p : DiagramAut M) : Type :=
  M.Group ⋊[(Subgroup.zpowers (coxAut p)).subtype] (Subgroup.zpowers (coxAut p))

/-- `Br_W ⋊ ⟨δ⟩`. -/
abbrev BraidExt (p : DiagramAut M) : Type :=
  Braid M ⋊[(Subgroup.zpowers (braidAut p)).subtype] (Subgroup.zpowers (braidAut p))

/-- The canonical lift of `w ∈ W` to `Br_W`: the product of the braid generators along a reduced
word of `w` (independent of the reduced word, by Matsumoto's theorem). -/
noncomputable def lift (w : M.Group) : Braid M :=
  (((cs M).exists_isReduced w).choose.map PresentedGroup.of).prod

/-- `c δ` as an element of `W ⋊ ⟨δ⟩`. -/
def coxElt (p : DiagramAut M) (c : M.Group) : CoxExt p :=
  SemidirectProduct.inl c * SemidirectProduct.inr ⟨coxAut p, Subgroup.mem_zpowers _⟩

/-- `δ` as an element of `Br_W ⋊ ⟨δ⟩`. -/
def braidDelta (p : DiagramAut M) : BraidExt p :=
  SemidirectProduct.inr ⟨braidAut p, Subgroup.mem_zpowers _⟩

/-- `𝐜 δ` as an element of `Br_W ⋊ ⟨δ⟩`, `𝐜` the canonical lift of `c`. -/
noncomputable def braidElt (p : DiagramAut M) (c : M.Group) : BraidExt p :=
  SemidirectProduct.inl (lift c) * braidDelta p

/-- `w₀` is the longest element of `W`. -/
def IsLongest (w₀ : M.Group) : Prop := ∀ v : M.Group, (cs M).length v ≤ (cs M).length w₀

/-- `c δ` is a `d`-th root of the full twist: `(𝐜 δ) ^ d = FT · δ ^ d` with `FT = 𝐰₀ ²`. -/
def IsRoot (p : DiagramAut M) (w₀ : M.Group) (d : ℕ) (c : M.Group) : Prop :=
  braidElt p c ^ d = SemidirectProduct.inl (lift w₀ ^ 2) * braidDelta p ^ d

/-- `c δ` is a good `d`-th root of the full twist: a root such that moreover
`ℓ((c δ) ^ i) = i ℓ(c δ)` for `1 ≤ i ≤ ⌊d / 2⌋`, where `ℓ(x δ ^ j) = ℓ(x)`. -/
def IsGoodRoot (p : DiagramAut M) (w₀ : M.Group) (d : ℕ) (c : M.Group) : Prop :=
  IsRoot p w₀ d c ∧ ∀ i : ℕ, 1 ≤ i → i ≤ d / 2 →
    (cs M).length (coxElt p c ^ i).left = i * (cs M).length (coxElt p c).left

/-- Digne--Michel, Conjecture 2.2 of "Endomorphisms of Deligne--Lusztig varieties", quoted as
Conjecture 1.0.3 = 3.1.7 of arXiv:2611.16017.  Let `(W, S)` be a finite Weyl group (a finite
Coxeter group all of whose bonds are 2, 3, 4 or 6), `δ` an automorphism of `W` preserving `S`, and
`d ≥ 1`.  Then any two good `d`-th roots `c δ`, `c' δ` of the full twist are conjugate under
`Br_W`: there is `g ∈ Br_W` with `g (𝐜 δ) g⁻¹ = 𝐜' δ`. -/
def Statement : Prop :=
  ∀ (B : Type) [Finite B] (M : CoxeterMatrix B), Finite M.Group →
    (∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) →
    ∀ (p : DiagramAut M) (w₀ : M.Group), IsLongest w₀ → ∀ d : ℕ, 1 ≤ d →
      ∀ c c' : M.Group, IsGoodRoot p w₀ d c → IsGoodRoot p w₀ d c' →
        ∃ g : Braid M, (SemidirectProduct.inl g : BraidExt p) * braidElt p c *
          (SemidirectProduct.inl g)⁻¹ = braidElt p c'

/-- Odd case of the reduction (writeup, Step 1): with `Z` central, `x ^ (2q+1) = Z ^ 2`,
the element `y = x ^ (-q) Z` is a square root of `x` and `y ^ (2q+1) = Z`. -/
theorem square_root {G : Type*} [Group G] (x Z : G) (q : ℕ) (hZ : ∀ g, Commute Z g)
    (h : x ^ (2 * q + 1) = Z ^ 2) :
    ((x ^ q)⁻¹ * Z) ^ 2 = x ∧ ((x ^ q)⁻¹ * Z) ^ (2 * q + 1) = Z := by
  have h1 : ((x ^ q)⁻¹ * Z) ^ 2 = x := by
    rw [((hZ (x ^ q)⁻¹).symm).mul_pow, ← h, inv_pow, ← pow_mul,
      show 2 * q + 1 = q * 2 + 1 by ring, pow_succ, inv_mul_cancel_left]
  refine ⟨h1, ?_⟩
  rw [pow_succ, pow_mul, h1, mul_inv_cancel_left]

/-- `a` has exactly one sign change per half period, just before `r`, being positive on
`r, ..., r + k - 1`. -/
def OneChange (k : ℕ) (a : ℤ → ℝ) : Prop := ∃ r : ℤ, ∀ j : ℕ, j < k → 0 < a (r + j)

/-- Variation diminishing (writeup, Lemma 2): for a `k`-antiperiodic sequence with one sign change
per half period, `a i + s a (i+1)`, `s ≥ 0`, again has this property if it has no zero. -/
theorem oneChange_add_shift (k : ℕ) (a : ℤ → ℝ) (ha : ∀ i, a (i + k) = -a i) (s : ℝ)
    (hs : 0 ≤ s) (h0 : ∀ i, a i + s * a (i + 1) ≠ 0) (h : OneChange k a) :
    OneChange k (fun i => a i + s * a (i + 1)) := by
  obtain ⟨r, hr⟩ := h
  have key : ∀ j : ℕ, j + 1 < k → 0 < a (r + j) + s * a (r + j + 1) := by
    intro j hj
    have h1 := hr j (by omega)
    have h2 := hr (j + 1) hj
    push_cast at h2
    rw [← add_assoc] at h2
    have := mul_nonneg hs h2.le
    linarith
  rcases lt_or_gt_of_ne (h0 (r - 1)) with hn | hp
  · refine ⟨r, fun j hj => ?_⟩
    by_cases hjk : j + 1 < k
    · exact key j hjk
    · have e : r + (j : ℤ) = (r - 1) + k := by omega
      have e' : r + (j : ℤ) + 1 = (r - 1 + 1) + k := by omega
      show 0 < a (r + j) + s * a (r + j + 1)
      rw [e', e, ha, ha]
      linarith
  · refine ⟨r - 1, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using hp
    · have := key j hj
      have e : r - 1 + ((j + 1 : ℕ) : ℤ) = r + j := by push_cast; ring
      show 0 < a (r - 1 + ((j + 1 : ℕ) : ℤ)) + s * a (r - 1 + ((j + 1 : ℕ) : ℤ) + 1)
      rw [e]; exact this

/-- DRAFT.  Remaining: Matsumoto's theorem, the reflection representation and its chambers, the
folding `W^τ`, wall crossing, and Springer's theorem for cosets (writeup, Steps 0-5). -/
theorem solution : Statement := by
  sorry

end Swarm
