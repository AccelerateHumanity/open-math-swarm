import Mathlib

namespace Swarm

open scoped TensorProduct

noncomputable section

/-- A tableau of shape `μ`: a bijective numbering of the cells of `μ` by `Fin n`. -/
abbrev Tableau (n : ℕ) (μ : YoungDiagram) := Fin n ≃ μ.cells

/-- The space of complex functions on words of length `n` in the letters `0, 1, 2, ...`.
The row tabloid of a tableau is the word recording the row index of each entry. -/
abbrev Words (n : ℕ) := (Fin n → ℕ) →₀ ℂ

/-- The place-permutation action of `S_n` on words, `g · e_a = e_(a ∘ g⁻¹)`. -/
def wordRep (n : ℕ) : Representation ℂ (Equiv.Perm (Fin n)) (Words n) where
  toFun g := Finsupp.lmapDomain ℂ ℂ (fun a : Fin n → ℕ => a ∘ (g⁻¹ : Equiv.Perm (Fin n)))
  map_one' := by
    ext a : 1
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  map_mul' g h := by
    ext a : 1
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Function.comp_assoc]

/-- The row tabloid of a tableau, as a word. -/
def tabloid {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) : Fin n → ℕ := fun i => (t i).1.1

open Classical in
/-- The polytabloid `e_t`: the signed sum of `h · {t}` over the column stabiliser of `t`. -/
def polytabloid {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) : Words n :=
  ∑ h : Equiv.Perm (Fin n), if (∀ i, (t (h i)).1.2 = (t i).1.2) then
    ((Equiv.Perm.sign h : ℤ) : ℂ) • wordRep n h (Finsupp.single (tabloid t) 1) else 0

/-- The Specht module `S^μ`: the span of all polytabloids of shape `μ`. It is the irreducible
complex representation of `S_n` whose character is `[μ]`. -/
def specht (n : ℕ) (μ : YoungDiagram) : Submodule ℂ (Words n) :=
  Submodule.span ℂ (Set.range fun t : Tableau n μ => polytabloid t)

/-- The staircase partition `ρ_k = (k, k-1, ..., 1)`: the cells `(i, j)` with `i + j < k`. -/
def staircase (k : ℕ) : YoungDiagram where
  cells := (Finset.range k ×ˢ Finset.range k).filter fun c => c.1 + c.2 < k
  isLowerSet := by
    intro a b hab ha
    have h1 : b.1 ≤ a.1 := hab.1
    have h2 : b.2 ≤ a.2 := hab.2
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at ha ⊢
    omega

/-- `[lam]` is a constituent of the `c`-eigenspace of the flip `x ⊗ y ↦ y ⊗ x` on
`S^μ ⊗ S^μ`: there is a nonzero `S_n`-equivariant linear map from `S^lam` to
`Words n ⊗ Words n` whose image lies in `S^μ ⊗ S^μ` and in that eigenspace. For `c = 1` the
eigenspace is the symmetric part `S²([μ])`, for `c = -1` the alternating part `A²([μ])`. -/
def IsConstituent (n : ℕ) (c : ℂ) (μ lam : YoungDiagram) : Prop :=
  ∃ f : Words n →ₗ[ℂ] Words n ⊗[ℂ] Words n,
    (∃ x ∈ specht n lam, f x ≠ 0) ∧
    (∀ x ∈ specht n lam,
      f x ∈ LinearMap.range (TensorProduct.map (specht n μ).subtype (specht n μ).subtype) ∧
      TensorProduct.comm ℂ (Words n) (Words n) (f x) = c • f x ∧
      ∀ g : Equiv.Perm (Fin n),
        f (wordRep n g x) = TensorProduct.map (wordRep n g) (wordRep n g) (f x))

/-- Bessenrodt--Bowman, arXiv:2202.03066, Conjecture 10.2 (refinement of the Saxl conjecture).
For `k ≥ 1` and `n = k(k+1)/2`: the symmetric part of `[ρ_k]²` contains every `[lam]`, `lam ⊢ n`,
except `[1^n]` when `k ≡ 2 mod 4`; the alternating part contains every `[lam]` except exactly
`[n]`, `[n-1,1]`, `[n-2,2]`, moreover `[1^n]` when `k ≢ 2 mod 4`, and `[2^3]` when `k = 3`. -/
def Statement : Prop :=
  ∀ k n : ℕ, 1 ≤ k → n = k * (k + 1) / 2 → ∀ lam : YoungDiagram, lam.card = n →
    (IsConstituent n 1 (staircase k) lam ↔
      ¬ (k % 4 = 2 ∧ lam.rowLens = List.replicate n 1)) ∧
    (IsConstituent n (-1) (staircase k) lam ↔
      ¬ (lam.rowLens = [n] ∨ lam.rowLens = [n - 1, 1] ∨ lam.rowLens = [n - 2, 2] ∨
        (k % 4 ≠ 2 ∧ lam.rowLens = List.replicate n 1) ∨
        (k = 3 ∧ lam.rowLens = [2, 2, 2])))

/- Draft: the full proof on paper is in writeup.md; it is not formalised here yet. -/
theorem solution : Statement := by
  sorry

end

end Swarm
