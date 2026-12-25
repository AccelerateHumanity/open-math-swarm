
/-! ### The statement -/

/-- A partition of the index rectangle of a `d × d'` matrix into `r` rectangular blocks. Block `k` has size
`n k × m k` with `n k, m k ≥ 1`, and occupies the consecutive rows `row k, ..., row k + n k - 1` and the consecutive
columns `col k, ..., col k + m k - 1` (counted from `0`). Every position lies in exactly one block. -/
structure BlockPartition (d d' r : ℕ) where
  /-- first row of a block -/
  row : Fin r → ℕ
  /-- first column of a block -/
  col : Fin r → ℕ
  /-- number of rows of a block -/
  n : Fin r → ℕ
  /-- number of columns of a block -/
  m : Fin r → ℕ
  n_pos : ∀ k, 0 < n k
  m_pos : ∀ k, 0 < m k
  row_le : ∀ k, row k + n k ≤ d
  col_le : ∀ k, col k + m k ≤ d'
  tile : ∀ (i : Fin d) (j : Fin d'), ∃! k : Fin r,
    (row k ≤ i ∧ (i : ℕ) < row k + n k) ∧ (col k ≤ j ∧ (j : ℕ) < col k + m k)

/-- The block `A_k` of the matrix `A`, as a matrix of size `n k × m k`. -/
def BlockPartition.block {d d' r : ℕ} (B : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ) (k : Fin r) :
    Matrix (Fin (B.n k)) (Fin (B.m k)) ℂ :=
  Matrix.of fun i j => A ⟨B.row k + i, by have := B.row_le k; have := i.2; omega⟩
    ⟨B.col k + j, by have := B.col_le k; have := j.2; omega⟩

open scoped MatrixOrder in
/-- The absolute value `|X| = (X* X)^{1/2}` of a rectangular matrix. -/
noncomputable def absM {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  CFC.sqrt (Xᴴ * X)

/-- The singular values `μ_1(X) ≥ μ_2(X) ≥ ...` of a matrix, numbered from `1` as in the paper and equal to `0`
beyond the matrix size. (Mathlib numbers them from `0`.) -/
noncomputable def mu {n m : ℕ} (j : ℕ) (X : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  (Matrix.toEuclideanLin X).singularValues (j - 1)

/-- J.-C. Bourin, E.-Y. Lee, *A Journey into Matrix Analysis*, arXiv:2307.03064, Question 8.4.2: "For which
partitionings does Theorem 8.2.1 hold? For which partitionings does Corollary 8.2.2 hold?" (five blocks being named as
open). The statement answers: for every partitioning into rectangular blocks. That is, for every such partitioning of a
complex `d × d'` matrix `A` into blocks `A_k` of size `n_k × m_k`:
(Theorem 8.2.1) there are isometries `U_k` in `M_{d', m_k}` with `|A|^2 = ∑ k, U_k |A_k|^2 U_k*`;
(Corollary 8.2.2) for all nonnegative integers `j_1, ..., j_r`,
`μ_{j_1+...+j_r+1}(A)^2 ≤ ∑ k, μ_{j_k+1}(A_k)^2`. -/
def Statement : Prop :=
  ∀ (d d' r : ℕ) (B : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ),
    (∃ U : (k : Fin r) → Matrix (Fin d') (Fin (B.m k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
      absM A ^ 2 = ∑ k, U k * absM (B.block A k) ^ 2 * (U k)ᴴ) ∧
    (∀ j : Fin r → ℕ, mu ((∑ k, j k) + 1) A ^ 2 ≤ ∑ k, mu (j k + 1) (B.block A k) ^ 2)
