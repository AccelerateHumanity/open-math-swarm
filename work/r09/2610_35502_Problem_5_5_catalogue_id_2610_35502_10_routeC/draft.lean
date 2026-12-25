import Mathlib

/-!
DRAFT. Plan of the proof (see writeup.md, sections in brackets).
* `grid_antitone`, `favard_shift` : easy facts (0.1).
* `corollary2` : the quantitative one-level estimate, telescoped [Section 1]. Main analytic work.
* `single` : Fav (G_n K) -> 0 for one fixed K [Section 2]. This is Besicovitch's projection theorem
  for the product set `A ×ˢ A`, `A` null; it is not in Mathlib.
* `solution` : compactness in `(ℕ ∪ {∞})^ℕ`, minimal subsystem and Baire [Section 3].
-/

namespace Swarm

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The side length `(k_1 ⋯ k_n)^{-2}` of the squares of generation `n`
(`K j` is the paper's `k_{j+1}`). -/
noncomputable def side (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((K j : ℝ) ^ 2)⁻¹

/-- The lower left corners of the squares of generation `n`: in generation `n + 1` each corner `p`
is replaced by the points `p + side K n • (a / k, b / k)`, `0 ≤ a, b ≤ k - 1`, `k = K n`. -/
noncomputable def corners (K : ℕ → ℕ) : ℕ → Set (ℝ × ℝ)
  | 0 => {(0, 0)}
  | n + 1 => {q | ∃ p ∈ corners K n, ∃ a < K n, ∃ b < K n,
      q = (p.1 + side K n * ((a : ℝ) / K n), p.2 + side K n * ((b : ℝ) / K n))}

/-- The iterated grid `G_n(K)`: the union of the closed squares of side `side K n` whose lower left
corners are the points of `corners K n`. -/
noncomputable def grid (K : ℕ → ℕ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ p ∈ corners K n, Set.Icc p.1 (p.1 + side K n) ×ˢ Set.Icc p.2 (p.2 + side K n)

/-- Favard length: the average over the directions `θ ∈ [0, π]` of the length of the orthogonal
projection to the line spanned by `(cos θ, sin θ)`. -/
noncomputable def favard (E : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ θ in Set.Icc 0 Real.pi,
    volume ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' E)

/-- Problem 5.5 of the survey "Favard length and rectifiability" (arXiv:2610.35502), read as a
yes/no question and answered yes: there is a function `f` with `f n → 0` such that
`Fav (G_n(K)) ≤ f n` for every sequence `K` of integers `≥ 2` and every `n`. -/
def Statement : Prop :=
  ∃ f : ℕ → ℝ≥0∞, Tendsto f atTop (𝓝 0) ∧
    ∀ K : ℕ → ℕ, (∀ j, 2 ≤ K j) → ∀ n, favard (grid K n) ≤ f n

/-- Sides are nonnegative. -/
lemma side_nonneg (K : ℕ → ℕ) (n : ℕ) : 0 ≤ side K n :=
  Finset.prod_nonneg fun _ _ => by positivity

/-- The generations are nested. -/
lemma grid_succ_subset (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) :
    grid K (n + 1) ⊆ grid K n := by
  have hs := side_nonneg K n
  have hk : (2 : ℝ) ≤ K n := by exact_mod_cast hK n
  have hk0 : (0 : ℝ) < K n := by linarith
  have hside : side K (n + 1) = side K n * ((K n : ℝ) ^ 2)⁻¹ := by
    simp only [side, Finset.prod_range_succ]
  have key : ∀ a : ℕ, a < K n → ∀ x y : ℝ,
      x ∈ Set.Icc (y + side K n * ((a : ℝ) / K n))
        (y + side K n * ((a : ℝ) / K n) + side K (n + 1)) → x ∈ Set.Icc y (y + side K n) := by
    intro a ha x y hx
    have ha' : (a : ℝ) + 1 ≤ K n := by exact_mod_cast ha
    have h0 : (0 : ℝ) ≤ (a : ℝ) / K n := by positivity
    have h1 : (a : ℝ) / K n + ((K n : ℝ) ^ 2)⁻¹ ≤ 1 := by
      have h2 : ((K n : ℝ) ^ 2)⁻¹ ≤ 1 / K n := by
        rw [one_div]
        exact inv_anti₀ hk0 (by nlinarith)
      have h3 : (a : ℝ) / K n + 1 / K n ≤ 1 := by
        rw [← add_div, div_le_one hk0]; exact ha'
      linarith
    rw [hside] at hx
    have h4 := mul_nonneg hs h0
    have h5 := mul_le_mul_of_nonneg_left h1 hs
    exact ⟨by linarith [hx.1], by linarith [hx.2, mul_add (side K n) ((a : ℝ) / K n) ((K n : ℝ) ^ 2)⁻¹]⟩
  intro q hq
  simp only [grid, Set.mem_iUnion, Set.mem_prod] at hq ⊢
  obtain ⟨p', ⟨p, hp, a, ha, b, hb, rfl⟩, h1, h2⟩ := hq
  exact ⟨p, hp, key a ha _ _ h1, key b hb _ _ h2⟩

lemma favard_mono {E F : Set (ℝ × ℝ)} (h : E ⊆ F) : favard E ≤ favard F := by
  unfold favard
  gcongr

/-- (0.1), first half. -/
lemma favard_grid_antitone (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) :
    Antitone fun n => favard (grid K n) :=
  antitone_nat_of_succ_le fun n => favard_mono (grid_succ_subset K hK n)

/-- (0.1), second half: dropping the first entry does not decrease the Favard length. -/
lemma favard_shift (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) :
    favard (grid K (n + 1)) ≤ favard (grid (fun j => K (j + 1)) n) := by
  sorry

/-- Corollary 2 of the write-up (`K n` is the paper's `k_{n+1}`). -/
lemma corollary2 (c : ℝ) (hc : 0 < c) : ∃ R : ℕ, ∃ C : ℝ,
    ∀ K : ℕ → ℕ, (∀ j, 2 ≤ K j) → ∀ N, ENNReal.ofReal c ≤ favard (grid K N) →
      ∑ n ∈ (Finset.Ico 1 N).filter (fun n => R * n ≤ K n), (1 / (n : ℝ)) ≤ C := by
  sorry

/-- Lemma 3 of the write-up: one fixed sequence (Besicovitch's projection theorem). -/
lemma single (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) :
    Tendsto (fun n => favard (grid K n)) atTop (𝓝 0) := by
  sorry

theorem solution : Statement := by
  sorry

end Swarm
