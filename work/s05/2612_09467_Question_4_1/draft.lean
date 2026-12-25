import Mathlib

namespace Swarm

/-- The matrix `M(c) = [[c,1],[1,0]]` of a partial quotient `c`. -/
def Mq (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![c, 1; 1, 0]

/-- `M(c₁,…,cₙ) = M(c₁)⋯M(cₙ)`. -/
def Mlist : List ℤ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | c :: cs => Mq c * Mlist cs

/-- The truncation `[c₁,…,cₙ]` with the conventions `1/0 = ∞`, `1/∞ = 0`, `a + ∞ = ∞`,
evaluated as `M(c₁,…,cₙ)·∞ = p/q` (first column `(p,q)`); `none` stands for `∞`. -/
noncomputable def truncVal (cs : List ℤ) : Option ℝ :=
  if (Mlist cs) 1 0 = 0 then none else some (((Mlist cs) 0 0 : ℝ) / ((Mlist cs) 1 0 : ℝ))

/-- The infinite sequence `b₁,…,b_N, a₁,…,a_ℓ, a₁,…,a_ℓ, …` (indices from 0). -/
def picfSeq {N ℓ : ℕ} (b : Fin N → ℤ) (a : Fin ℓ → ℤ) (hℓ : 0 < ℓ) (k : ℕ) : ℤ :=
  if h : k < N then b ⟨k, h⟩ else a ⟨(k - N) % ℓ, Nat.mod_lt _ hℓ⟩

/-- The integer continued fraction `[s₀, s₁, …]` converges to the real number `x`:
its truncations `[s₀,…,s_{n-1}]` tend to `x` in `ℝ ∪ {∞}`, i.e. they are eventually finite
and tend to `x` in `ℝ`. -/
def CFConvergesTo (s : ℕ → ℤ) (x : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ᶠ n in Filter.atTop, truncVal ((List.range n).map s) = some (f n)) ∧
    Filter.Tendsto f Filter.atTop (nhds x)

/-- `√m` has an `(N,ℓ)`-type periodic integer continued fraction expansion. -/
def HasPICF (m N ℓ : ℕ) : Prop :=
  ∃ hℓ : 0 < ℓ, ∃ b : Fin N → ℤ, ∃ a : Fin ℓ → ℤ, CFConvergesTo (picfSeq b a hℓ) (Real.sqrt m)

/-- `√m` has a non-degenerate `(N,ℓ)`-type PICF expansion: `b₂⋯b_N a₁⋯a_ℓ ≠ 0`
(`b₁` may be `0`). -/
def HasNondegPICF (m N ℓ : ℕ) : Prop :=
  ∃ hℓ : 0 < ℓ, ∃ b : Fin N → ℤ, ∃ a : Fin ℓ → ℤ,
    (∀ i : Fin N, i.val ≠ 0 → b i ≠ 0) ∧ (∀ j, a j ≠ 0) ∧
    CFConvergesTo (picfSeq b a hℓ) (Real.sqrt m)

/-- Yoshizaki, arXiv:2612.09467, Question 4.1: for every positive non-square integer `m`
and all positive `N`, `ℓ`, if `√m` has an `(N,ℓ)`-type PICF expansion then it has a
non-degenerate `(1,ℓ)`-type PICF expansion. -/
def Statement : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare m → ∀ N ℓ : ℕ, 0 < N → 0 < ℓ →
    HasPICF m N ℓ → HasNondegPICF m 1 ℓ

/-- Removing a zero partial quotient: `M(a)M(0)M(b) = M(a+b)`. -/
theorem Mq_zero (a b : ℤ) : Mq a * Mq 0 * Mq b = Mq (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Lemma B (padding by two): for `(s,z) ∈ {(1,-2),(-1,2),(2,-1),(-2,1)}`,
`M(x+z)M(s)M(z)M(y+s) = -M(x)M(y)`. -/
theorem Mq_pad (x y s z : ℤ)
    (h : (s = 1 ∧ z = -2) ∨ (s = -1 ∧ z = 2) ∨ (s = 2 ∧ z = -1) ∨ (s = -2 ∧ z = 1)) :
    Mq (x + z) * Mq s * Mq z * Mq (y + s) = -(Mq x * Mq y) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Mq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Lemma B: one of the four choices keeps both new outer entries non-zero. -/
theorem pad_choice (x y : ℤ) : ∃ s z : ℤ,
    ((s = 1 ∧ z = -2) ∨ (s = -1 ∧ z = 2) ∨ (s = 2 ∧ z = -1) ∨ (s = -2 ∧ z = 1)) ∧
    x + z ≠ 0 ∧ y + s ≠ 0 := by
  by_cases h1 : x = 2
  · by_cases h2 : y = 1
    · exact ⟨2, -1, by simp, by omega, by omega⟩
    · exact ⟨-1, 2, by simp, by omega, by omega⟩
  · by_cases h2 : y = -1
    · by_cases h3 : x = -2
      · exact ⟨2, -1, by simp, by omega, by omega⟩
      · exact ⟨-1, 2, by simp, by omega, by omega⟩
    · exact ⟨1, -2, by simp, by omega, by omega⟩

theorem solution : Statement := by
  sorry

end Swarm
