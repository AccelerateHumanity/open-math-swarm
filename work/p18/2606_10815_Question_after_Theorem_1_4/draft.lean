import Mathlib

namespace Swarm

/-- `hdist A` is `d(A) = sup_{x ∈ conv A} inf_{y ∈ A} ‖x - y‖`, the Hausdorff distance from `A`
to its convex hull (Euclidean norm). -/
noncomputable def hdist {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x => Metric.infDist x A) '' convexHull ℝ A)

/-- `avg k A` is the Minkowski average `A(k) = (A + ... + A) / k` with `k` summands. -/
def avg {n : ℕ} (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ a : Fin k → EuclideanSpace ℝ (Fin n), (∀ i, a i ∈ A) ∧ x = (k : ℝ)⁻¹ • ∑ i, a i}

/-- P. van Hintum, arXiv:2606.10815, question after Theorem 1.4: for every `n ≥ 2` and every
non-empty compact `A ⊆ ℝⁿ`, `d(A(n)) ≤ (1 - 1/n) d(A)`. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty → IsCompact A →
    hdist (avg n A) ≤ (1 - 1 / (n : ℝ)) * hdist A

/-- Inequality (E) of the write-up: `(W,q)`, `(w,D)`, `(G,g)` on the unit circle, first quadrant. -/
lemma quarter_circle {W q w D G g : ℝ} (hW : 0 ≤ W) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hG : 0 ≤ G) (hg : 0 ≤ g) (hDq : D ≤ q) (h1 : W ^ 2 + q ^ 2 = 1) (h2 : w ^ 2 + D ^ 2 = 1)
    (h3 : G ^ 2 + g ^ 2 = 1) :
    (G - (w - W)) ^ 2 + (g - (q - D)) ^ 2 ≤ 1 := by
  have hq : 0 ≤ q := hD.trans hDq
  have hWw : W ≤ w := by nlinarith
  have hw1 : w ≤ 1 := by nlinarith
  have hq1 : q ≤ 1 := by nlinarith
  have hGg : 1 ≤ G + g := by nlinarith [mul_nonneg hG hg]
  have a1 : (1 - w) * (1 + W) ≤ q * D := by
    have e : (1 + w) * ((1 - w) * (1 + W)) ≤ (1 + w) * (q * D) := by
      have : D * (1 + W) ≤ q * (1 + w) := mul_le_mul hDq (by linarith) (by linarith) hq
      nlinarith [mul_le_mul_of_nonneg_left this hD]
    exact le_of_mul_le_mul_left e (by linarith)
  have a2 : (1 - q) * (1 + D) ≤ w * W := by
    have e : (1 + q) * ((1 - q) * (1 + D)) ≤ (1 + q) * (w * W) := by
      have : W * (1 + D) ≤ w * (1 + q) := mul_le_mul hWw (by linarith) (by linarith) hw
      nlinarith [mul_le_mul_of_nonneg_left this hW]
    exact le_of_mul_le_mul_left e (by linarith)
  have b1 : 1 - w * W - q * D ≤ w - W := by nlinarith
  have b2 : 1 - w * W - q * D ≤ q - D := by nlinarith
  have b0 : 0 ≤ 1 - w * W - q * D := by nlinarith [sq_nonneg (w - W), sq_nonneg (q - D)]
  have := mul_le_mul_of_nonneg_left b1 hG
  have := mul_le_mul_of_nonneg_left b2 hg
  have := mul_le_mul_of_nonneg_right hGg b0
  nlinarith

/-- Inequality (Q) of the write-up, used for `n = 3`. -/
lemma cubic_pos {j h : ℝ} (hj : 0 ≤ j) (hh : 0.368 ≤ h) :
    0 < j ^ 3 + h * j ^ 2 - j + 2 * h ^ 2 + h ^ 3 := by
  have h0 : 0 < j ^ 3 + 0.368 * j ^ 2 - j + 2 * 0.368 ^ 2 + 0.368 ^ 3 := by
    nlinarith [mul_nonneg hj (sq_nonneg (j - 0.4675)), sq_nonneg (j - 0.4675)]
  have h1 : (0.368:ℝ) ^ 2 ≤ h ^ 2 := by gcongr
  have h2 : (0.368:ℝ) ^ 3 ≤ h ^ 3 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg j)]

/-- Reduction to `n`-point sums: it is enough to bound each distance `dist(x, A(n))`. -/
lemma hdist_le_of_forall {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) {r : ℝ}
    (h : ∀ x ∈ convexHull ℝ A, Metric.infDist x A ≤ r) : hdist A ≤ r :=
  csSup_le ((hA.mono (subset_convexHull ℝ A)).image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem solution : Statement := by
  sorry

end Swarm
