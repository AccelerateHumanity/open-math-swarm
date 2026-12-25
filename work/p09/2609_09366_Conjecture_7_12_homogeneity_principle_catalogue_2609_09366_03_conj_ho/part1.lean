import Mathlib

open Filter Asymptotics Finset Topology

namespace Swarm

/-- Partial sums `A(n) = ∑_{k=1}^n a_k`. -/
def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, a k

/-- `a` solves the defining equation `∑_{k=1}^n a_k G(n,k) = r(n)` for every `n ≥ 1`. -/
def SolvesDefiningEq (G : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Icc 1 n, a k * G n k = r n

/-- The power forcing `r(n) = n^{-β}`. -/
noncomputable def powForcing (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-β)

/-- `β` is transparent for `G`: `A(n) = Ξ n^{-β} + o(n^{-β})` for a constant `Ξ`. -/
def Transparent (G : ℕ → ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ Ξ : ℝ, ∀ a : ℕ → ℝ, SolvesDefiningEq G (powForcing β) a →
    (fun n : ℕ => partialSum a n - Ξ * (n : ℝ) ^ (-β)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-β))

/-- The transparency threshold `τ(G) = sup {a ∈ ℝ : every β < a is transparent}`,
in `EReal` (so `-∞` when the set is empty, `+∞` when it is unbounded). -/
noncomputable def transparencyThreshold (G : ℕ → ℕ → ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ∀ β : ℝ, β < x → Transparent G β})

/-- `G` is a regular arithmetic function (RAF): `τ(G)` is finite and for every `β ≥ τ(G)` and
every `ε > 0`, `A(n) = O(n^{-τ(G)+ε})`. Its regularity index is then `α(G) = τ(G)`. -/
def IsRAF (G : ℕ → ℕ → ℝ) : Prop :=
  ∃ t : ℝ, transparencyThreshold G = (t : EReal) ∧
    ∀ β : ℝ, t ≤ β → ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℝ, SolvesDefiningEq G (powForcing β) a →
      (partialSum a) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-t + ε))

/-- The arithmetic Mellin transform of `G` (Definition 6.1),
`G*(z) = lim_n (-z/n) ∑_{k=1}^n G(n,k) (k/n)^{-z-1}`, exists and equals the constant `c`
for every `z` with `Re z < 0`. -/
def HasConstantTransform (G : ℕ → ℕ → ℝ) (c : ℂ) : Prop :=
  ∀ z : ℂ, z.re < 0 → Tendsto (fun n : ℕ => -z / (n : ℂ) *
    ∑ k ∈ Icc 1 n, (G n k : ℂ) * ((k : ℂ) / (n : ℂ)) ^ (-z - 1)) atTop (𝓝 c)

/-- Conjecture 7.12 (homogeneity principle) of arXiv:2609.09366 (B. Cloitre, Regular Arithmetic
Functions, Vol. I): let `G` be a RAF (real triangular kernel, `G(n,n) ≠ 0`) with constant
transform `G* ≡ c ≠ 0`. Let `a₁ = 1` and `∑_{k=1}^n a_k G(n,k) = 0` for `n ≥ 2`. If the
homogeneous partial sums satisfy `A₀(n) ~ C₀ n^{-γ}` with `γ > 0`, `C₀ ≠ 0`, then `α(G) = γ`. -/
def Statement : Prop :=
  ∀ G : ℕ → ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → G n n ≠ 0) → IsRAF G →
    (∃ c : ℂ, c ≠ 0 ∧ HasConstantTransform G c) →
    ∀ γ C₀ : ℝ, 0 < γ → C₀ ≠ 0 →
    ∀ a₀ : ℕ → ℝ, a₀ 1 = 1 → (∀ n : ℕ, 2 ≤ n → ∑ k ∈ Icc 1 n, a₀ k * G n k = 0) →
    (partialSum a₀) ~[atTop] (fun n : ℕ => C₀ * (n : ℝ) ^ (-γ)) →
    transparencyThreshold G = (γ : EReal)

/-- The counterexample kernel: `1` everywhere except `G(2,1) = 0`, and for `n ≥ 3`,
`G(n,1) = 1 - n^{-3}`, `G(n,2) = 1 - n^{-2}`. -/
noncomputable def Gc (n k : ℕ) : ℝ :=
  if k = 1 then (if n = 2 then 0 else if 3 ≤ n then 1 - ((n : ℝ) ^ 3)⁻¹ else 1)
  else if k = 2 ∧ 3 ≤ n then 1 - ((n : ℝ) ^ 2)⁻¹ else 1

lemma Gc_diag (n : ℕ) (hn : 1 ≤ n) : Gc n n ≠ 0 := by
  unfold Gc
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> simp
  · have h1 : n ≠ 1 := by omega
    have h2 : ¬ (n = 2 ∧ 3 ≤ n) := by omega
    simp [h1, h2]

lemma sum_Gc (a : ℕ → ℝ) (n : ℕ) (hn : 3 ≤ n) :
    ∑ k ∈ Icc 1 n, a k * Gc n k = partialSum a n - a 1 * ((n : ℝ) ^ 3)⁻¹
      - a 2 * ((n : ℝ) ^ 2)⁻¹ := by
  have hG : ∀ k ∈ Icc 1 n, a k * Gc n k = a k - (if k = 1 then a 1 * ((n : ℝ) ^ 3)⁻¹ else 0)
      - (if k = 2 then a 2 * ((n : ℝ) ^ 2)⁻¹ else 0) := by
    intro k _
    unfold Gc
    have hn2 : n ≠ 2 := by omega
    by_cases h1 : k = 1
    · subst h1; simp [hn2, hn]; ring
    · by_cases h2 : k = 2
      · subst h2; simp [hn]; ring
      · simp [h1, h2]
  rw [sum_congr rfl hG, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  have m1 : 1 ∈ Icc 1 n := by simp; omega
  have m2 : 2 ∈ Icc 1 n := by simp; omega
  simp [m1, m2, partialSum]

/-- Every solution has explicit partial sums for `n ≥ 3`. -/
lemma partialSum_of_solves (r a : ℕ → ℝ) (h : SolvesDefiningEq Gc r a) (n : ℕ) (hn : 3 ≤ n) :
    partialSum a n = r n + r 1 * ((n : ℝ) ^ 3)⁻¹ + r 2 * ((n : ℝ) ^ 2)⁻¹ := by
  have h1 := h 1 le_rfl
  have h2 := h 2 (by norm_num)
  have h3 := h n (by omega)
  have e1 : a 1 = r 1 := by simpa [Gc] using h1
  have e2 : a 2 = r 2 := by
    have : Icc 1 2 = {1, 2} := by decide
    rw [this, sum_pair (by norm_num)] at h2
    simpa [Gc] using h2
  rw [sum_Gc a n hn, e1, e2] at h3
  linarith

/-- The explicit partial sums of a solution. -/
noncomputable def Aform (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then r 1 else if n = 2 then r 1 + r 2 else
    r n + r 1 * ((n : ℝ) ^ 3)⁻¹ + r 2 * ((n : ℝ) ^ 2)⁻¹

/-- An explicit solution. -/
noncomputable def solOf (r : ℕ → ℝ) (k : ℕ) : ℝ := Aform r k - Aform r (k - 1)

lemma partialSum_solOf (r : ℕ → ℝ) (n : ℕ) : partialSum (solOf r) n = Aform r n := by
  induction n with
  | zero => simp [partialSum, Aform]
  | succ m ih =>
    unfold partialSum at *
    rw [sum_Icc_succ_top (by omega), ih]
    simp [solOf]

lemma solves_solOf (r : ℕ → ℝ) : SolvesDefiningEq Gc r (solOf r) := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · simp [Gc, solOf, Aform]
    · have : Icc 1 2 = {1, 2} := by decide
      rw [this, sum_pair (by norm_num)]
      simp [Gc, solOf, Aform]
  · rw [sum_Gc _ n h, partialSum_solOf]
    have e1 : solOf r 1 = r 1 := by simp [solOf, Aform]
    have e2 : solOf r 2 = r 2 := by simp [solOf, Aform]
    rw [e1, e2]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp [Aform, h0, h1, h2]

end Swarm
