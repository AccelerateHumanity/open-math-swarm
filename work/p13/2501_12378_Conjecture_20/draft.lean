import Mathlib

/-! DRAFT: formal statement only; the proof (see writeup.md) is not formalised yet. -/

namespace Swarm

open Matrix

/-- The sites `u` and `v` of the path `0 - 1 - ... - n` lie in the same connected component of the
spanning subgraph with edge set `S`; the edge `e : Fin n` joins the sites `e` and `e + 1`. -/
def Linked {n : ℕ} (S : Finset (Fin n)) (u v : Fin (n + 1)) : Prop :=
  ∀ e : Fin n, min u v ≤ e.castSucc → e.succ ≤ max u v → e ∈ S

/-- The standard basis of the Khovanov chain complex of the twisted unknot diagram `TU_n`.
The resolution with 1-smoothings at the crossings in `S` has as circles the connected components
of the path with edge set `S`. A basis vector is a resolution `S` and a label of every circle,
given as a function on the sites that is constant on circles: `true` is `X`, `false` is `1`. -/
def State (n : ℕ) : Type :=
  {p : Finset (Fin n) × (Fin (n + 1) → Bool) // ∀ u v, Linked p.1 u v → p.2 u = p.2 v}

noncomputable instance (n : ℕ) : Fintype (State n) := by
  classical
  unfold State
  infer_instance

/-- Homological degree: the number of 1-smoothings. -/
def homDeg {n : ℕ} (x : State n) : ℕ := x.1.1.card

/-- The first sites of the circles; there is one for every circle. -/
noncomputable def circles {n : ℕ} (x : State n) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun v => ∀ u, Linked x.1.1 u v → v ≤ u

/-- Quantum degree: (circles labelled `1`) - (circles labelled `X`) + (homological degree). -/
noncomputable def qDeg {n : ℕ} (x : State n) : ℤ :=
  (((circles x).filter fun v => x.1.2 v = false).card : ℤ)
    - (((circles x).filter fun v => x.1.2 v = true).card : ℤ) + (homDeg x : ℤ)

/-- `y` occurs in the image of `x` under the merge at the crossing `e`: the two circles that meet
at `e` are merged with the product `1*1 = 1`, `1*X = X*1 = X`, `X*X = 0`, and the labels of all
other circles are kept. -/
def Merge {n : ℕ} (e : Fin n) (x y : State n) : Prop :=
  e ∉ x.1.1 ∧ y.1.1 = insert e x.1.1 ∧
  ¬ (x.1.2 e.castSucc = true ∧ x.1.2 e.succ = true) ∧
  y.1.2 e.castSucc = (x.1.2 e.castSucc || x.1.2 e.succ) ∧
  ∀ v, ¬ Linked y.1.1 v e.castSucc → y.1.2 v = x.1.2 v

/-- The matrix of the Khovanov differential of `TU_n` in the standard basis, with the usual sign
`(-1)^(number of 1-smoothings before the crossing e)`. -/
noncomputable def diff (n : ℕ) : Matrix (State n) (State n) ℝ := by
  classical
  exact fun y x => ∑ e : Fin n,
    if Merge e x y then (-1 : ℝ) ^ (x.1.1.filter (· < e)).card else 0

/-- The Hodge Laplacian `d* d + d d*`; the standard basis is orthonormal. -/
noncomputable def laplacian (n : ℕ) : Matrix (State n) (State n) ℝ :=
  (diff n)ᵀ * diff n + diff n * (diff n)ᵀ

/-- Conjecture 20 of arXiv:2501.12378 (Schmidhuber, Reilly, Zanardi, Lloyd, Lauda,
"A quantum algorithm for Khovanov homology"): the smallest gap for `TU_n`, that is the smallest
nonzero eigenvalue of the Hodge Laplacian over all bidegrees, occurs in homological degree 0 and
q-degree `3 - n`: some nonzero eigenvector supported in that bidegree has an eigenvalue `μ > 0`
which is at most every nonzero eigenvalue of the Laplacian. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ μ : ℝ, 0 < μ ∧
    (∃ ψ : State n → ℝ, ψ ≠ 0 ∧ (∀ x, ψ x ≠ 0 → homDeg x = 0 ∧ qDeg x = 3 - (n : ℤ)) ∧
      laplacian n *ᵥ ψ = μ • ψ) ∧
    ∀ ν : ℝ, ν ≠ 0 → (∃ ψ : State n → ℝ, ψ ≠ 0 ∧ laplacian n *ᵥ ψ = ν • ψ) → μ ≤ ν

end Swarm
