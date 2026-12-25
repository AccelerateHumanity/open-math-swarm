import Mathlib

open MvPolynomial

namespace Swarm

/-! ### Partitions, tableaux and Schur polynomials -/

/-- The `i`-th part (counted from `i = 0`, in weakly decreasing order, padded with zeros) of a
partition `ν` of `n`, i.e. the length of the `i`-th row of its Young diagram. -/
def part {n : ℕ} (ν : n.Partition) (i : ℕ) : ℕ := (YoungDiagram.ofPartition ν).rowLen i

/-- The Kostka number `K_{ν,μ}`: the number of semistandard Young tableaux of shape `ν` and
content `μ` (entries are counted from `0`, so the entry `k` occurs `μ_k` times). -/
noncomputable def kostka {n : ℕ} (ν μ : n.Partition) : ℕ :=
  Nat.card {T : SemistandardYoungTableau (YoungDiagram.ofPartition ν) //
    ∀ k, ((YoungDiagram.ofPartition ν).cells.filter (fun c => T c.1 c.2 = k)).card = part μ k}

/-- The Schur polynomial `s_ν = ∑_μ K_{ν,μ} m_μ` in `M` variables with coefficients in `R`
(equation (2.2) of the paper; `m_μ` is the monomial symmetric polynomial). -/
noncomputable def schur (M : ℕ) (R : Type*) [CommRing R] {n : ℕ} (ν : n.Partition) :
    MvPolynomial (Fin M) R :=
  ∑ μ : n.Partition, C (kostka ν μ : R) * msymm (Fin M) R μ

/-- The complete homogeneous symmetric polynomial `h_k`, with `h_k = 0` for `k < 0`. -/
noncomputable def hInt (M : ℕ) (R : Type*) [CommRing R] (k : ℤ) : MvPolynomial (Fin M) R :=
  if 0 ≤ k then hsymm (Fin M) R k.toNat else 0

/-! ### Irreducible characters of the symmetric group (Fulton-Harris, Theorem 4.3) -/

/-- The boxes `(row, column)` of the Young diagram of `ν` in reading order (row by row). -/
def boxes {n : ℕ} (ν : n.Partition) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range (part ν i)).map fun j => (i, j)

/-- The box which contains `k` in the canonical (row reading) tableau of shape `ν`. -/
def boxOf {n : ℕ} (ν : n.Partition) (k : Fin n) : ℕ × ℕ := (boxes ν).getD k (0, 0)

/-- The Young symmetrizer `c_ν = (∑_{p ∈ P} p) (∑_{q ∈ Q} sgn(q) q)`, where `P` and `Q` are the
row group and the column group of the canonical tableau of shape `ν`. -/
noncomputable def youngSymmetrizer {n : ℕ} (ν : n.Partition) :
    MonoidAlgebra ℝ (Equiv.Perm (Fin n)) :=
  (∑ p : Equiv.Perm (Fin n) with ∀ k, (boxOf ν (p k)).1 = (boxOf ν k).1,
    MonoidAlgebra.single p (1 : ℝ)) *
  (∑ q : Equiv.Perm (Fin n) with ∀ k, (boxOf ν (q k)).2 = (boxOf ν k).2,
    MonoidAlgebra.single q ((Equiv.Perm.sign q : ℤ) : ℝ))

/-- The Specht module: the left ideal `ℝ[S_n] c_ν`, the irreducible representation of `S_n`
associated with the partition `ν`. -/
noncomputable def specht {n : ℕ} (ν : n.Partition) :
    Submodule ℝ (MonoidAlgebra ℝ (Equiv.Perm (Fin n))) :=
  LinearMap.range (LinearMap.mulRight ℝ (youngSymmetrizer ν))

/-- The Specht module is stable under left multiplication. -/
theorem specht_stable {n : ℕ} (ν : n.Partition) (a : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) :
    ∀ x ∈ specht ν, LinearMap.mulLeft ℝ a x ∈ specht ν := by
  rintro _ ⟨y, rfl⟩
  exact ⟨a * y, by simp [mul_assoc]⟩

/-- The irreducible character `χ^ν` of `S_n`: the trace of `π` acting on the Specht module. -/
noncomputable def character {n : ℕ} (ν : n.Partition) (π : Equiv.Perm (Fin n)) : ℝ :=
  LinearMap.trace ℝ (specht ν)
    ((LinearMap.mulLeft ℝ (MonoidAlgebra.single π (1 : ℝ))).restrict (specht_stable ν _))

/-- The immanant `Imm_ν A = ∑_{π ∈ S_n} χ^ν(π) ∏_i a_{i,π(i)}`. -/
noncomputable def immanant {n : ℕ} {S : Type*} [CommRing S] [Algebra ℝ S] (ν : n.Partition)
    (A : Matrix (Fin n) (Fin n) S) : S :=
  ∑ π : Equiv.Perm (Fin n), algebraMap ℝ S (character ν π) * ∏ i, A i (π i)

/-! ### Skew shapes, border strips, Jacobi-Trudi matrices, E-polynomials -/

/-- The boxes of the skew diagram `λ/μ` with `n` rows (rows and columns are counted from `0`). -/
def skewCells {n : ℕ} (lam mu : Fin n → ℕ) : Set (ℕ × ℕ) :=
  {c | ∃ h : c.1 < n, mu ⟨c.1, h⟩ ≤ c.2 ∧ c.2 < lam ⟨c.1, h⟩}

/-- Two boxes are adjacent if they share an edge. -/
def BoxAdj (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨ (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

/-- `λ/μ` is a border strip of length `n`: a skew partition with `n ≥ 1` (nonempty) rows, whose
diagram is connected and contains no `2 × 2` square. -/
structure IsBorderStrip {n : ℕ} (lam mu : Fin n → ℕ) : Prop where
  pos : 0 < n
  lam_antitone : Antitone lam
  mu_antitone : Antitone mu
  mu_lt_lam : ∀ i, mu i < lam i
  connected : ∀ a ∈ skewCells lam mu, ∀ b ∈ skewCells lam mu,
    Relation.ReflTransGen (fun x y => BoxAdj x y ∧ y ∈ skewCells lam mu) a b
  no_square : ¬ ∃ i j, (i, j) ∈ skewCells lam mu ∧ (i, j + 1) ∈ skewCells lam mu ∧
    (i + 1, j) ∈ skewCells lam mu ∧ (i + 1, j + 1) ∈ skewCells lam mu

/-- The number of boxes of `λ/μ`. -/
def size {n : ℕ} (lam mu : Fin n → ℕ) : ℕ := ∑ i, (lam i - mu i)

/-- The Jacobi-Trudi matrix `H(λ,μ) = (h_{(λ_i - i) - (μ_j - j)})` in `M` variables. -/
noncomputable def jacobiTrudi (M : ℕ) (R : Type*) [CommRing R] {n : ℕ} (lam mu : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin M) R) :=
  Matrix.of fun i j => hInt M R (((lam i : ℤ) - (i : ℕ)) - ((mu j : ℤ) - (j : ℕ)))

/-- The Stanley-Stembridge function `F_{λ/μ}(x,y) = ∑_{ν ⊢ n} s_ν(y) Imm_ν H(λ,μ)(x)`, as a
polynomial in `x_1, …, x_M` whose coefficients are polynomials in `y_1, …, y_N`. -/
noncomputable def stanleyStembridgeF (M N : ℕ) {n : ℕ} (lam mu : Fin n → ℕ) :
    MvPolynomial (Fin M) (MvPolynomial (Fin N) ℝ) :=
  ∑ ν : n.Partition,
    C (schur N ℝ ν) * immanant ν (jacobiTrudi M (MvPolynomial (Fin N) ℝ) lam mu)

/-- `E` is the family of E-polynomials `E^θ_{λ/μ}(y_1, …, y_N)`, `θ ⊢ d = |λ/μ|`: `E^θ` is the
coefficient of `s_θ(x)` in `F_{λ/μ}(x,y)`, that is `F_{λ/μ}(x,y) = ∑_θ E^θ(y) s_θ(x)`
(equation (1.3)). We take `d` variables `x`, enough for the `s_θ(x)`, `θ ⊢ d`, to be linearly
independent, so that the family `E` is uniquely determined. -/
def IsEFamily (N : ℕ) {n : ℕ} (lam mu : Fin n → ℕ)
    (E : (size lam mu).Partition → MvPolynomial (Fin N) ℝ) : Prop :=
  stanleyStembridgeF (size lam mu) N lam mu =
    ∑ θ, C (E θ) * schur (size lam mu) (MvPolynomial (Fin N) ℝ) θ

/-! ### Lorentzian polynomials -/

/-- The normalization `N(∑ c_α x^α) = ∑ c_α x^α / α!`. -/
noncomputable def normalization {N : ℕ} (f : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  ∑ α ∈ f.support, monomial α (f.coeff α / ∏ i, ((α i).factorial : ℝ))

/-- M-convex subsets of `ℕ^N`. -/
def MConvex {N : ℕ} (J : Set (Fin N →₀ ℕ)) : Prop :=
  ∀ α ∈ J, ∀ β ∈ J, ∀ i, β i < α i →
    ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ J

/-- The iterated partial derivative `∂_{i_1} ⋯ ∂_{i_r} f`. -/
noncomputable def iterDeriv {N : ℕ} (s : List (Fin N)) (f : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  s.foldr (fun i g => pderiv i g) f

/-- The symmetric matrix `(∂_i ∂_j q)_{i,j}` (constant terms) of a quadratic form `q`. -/
noncomputable def hessian {N : ℕ} (q : MvPolynomial (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => constantCoeff (pderiv i (pderiv j q))

/-- The Hessian matrix is symmetric. -/
theorem hessian_isHermitian {N : ℕ} (q : MvPolynomial (Fin N) ℝ) : (hessian q).IsHermitian := by
  ext i j
  simp only [hessian, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  rw [pderiv_comm]

/-- Lorentzian polynomials (Brändén-Huh), as defined in Section 5 of the paper: homogeneous of
some degree `d`, nonnegative coefficients, M-convex support, and every quadratic form
`∂_{i_1} ⋯ ∂_{i_{d-2}} f` has at most one positive eigenvalue. -/
def IsLorentzian {N : ℕ} (f : MvPolynomial (Fin N) ℝ) : Prop :=
  ∃ d : ℕ, f.IsHomogeneous d ∧ (∀ α, 0 ≤ f.coeff α) ∧ MConvex {α | f.coeff α ≠ 0} ∧
    ∀ s : List (Fin N), s.length = d - 2 →
      (Finset.univ.filter
        (fun i => 0 < (hessian_isHermitian (iterDeriv s f)).eigenvalues i)).card ≤ 1

/-- Conjecture 5.3 of "Newton polytopes of immanants of some combinatorial matrices"
(arXiv:2604.06615): given a border strip `λ/μ` and a partition `θ` of the same size, the
polynomial `N(E^θ_{λ/μ})` is Lorentzian (in any finite number `N` of variables). -/
def Statement : Prop :=
  ∀ (n : ℕ) (lam mu : Fin n → ℕ), IsBorderStrip lam mu →
    ∀ (N : ℕ) (E : (size lam mu).Partition → MvPolynomial (Fin N) ℝ), IsEFamily N lam mu E →
      ∀ θ, IsLorentzian (normalization (E θ))

/-! ### Linear algebra: two positive eigenvalues -/

theorem two_pos_eig {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (u w : Fin N → ℝ)
    (hpos : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      0 < (a • u + b • w) ⬝ᵥ A.mulVec (a • u + b • w)) :
    ¬ (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card ≤ 1 := by
  intro hcard
  obtain ⟨a, b, hab, hv⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, 0 < hA.eigenvalues i →
      (hA.eigenvectorBasis i).ofLp ⬝ᵥ (a • u + b • w) = 0 := by
    by_cases h : ∃ i, 0 < hA.eigenvalues i
    · obtain ⟨i, hi⟩ := h
      have huniq : ∀ j, 0 < hA.eigenvalues j → j = i := fun j hj =>
        Finset.card_le_one.mp hcard j (by simp [hj]) i (by simp [hi])
      set e := (hA.eigenvectorBasis i).ofLp
      by_cases hu : e ⬝ᵥ u = 0
      · exact ⟨1, 0, by simp, fun j hj => by rw [huniq j hj]; simpa using hu⟩
      · refine ⟨-(e ⬝ᵥ w), e ⬝ᵥ u, Or.inr hu, fun j hj => ?_⟩
        rw [huniq j hj, dotProduct_add, dotProduct_smul, dotProduct_smul]
        simp only [smul_eq_mul]; ring
    · exact ⟨1, 0, by simp, fun i hi => absurd ⟨i, hi⟩ h⟩
  have h0 := hpos a b hab
  set v := a • u + b • w
  have hexp : v = ∑ i, ((hA.eigenvectorBasis i).ofLp ⬝ᵥ v) • (hA.eigenvectorBasis i).ofLp := by
    have := hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
    have h2 := congrArg WithLp.ofLp this
    rw [WithLp.ofLp_sum] at h2
    conv_lhs => rw [show v = (WithLp.toLp 2 v).ofLp from rfl, ← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WithLp.ofLp_smul, OrthonormalBasis.repr_apply_apply]
    congr 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hmul : A.mulVec v = ∑ i, ((hA.eigenvectorBasis i).ofLp ⬝ᵥ v) •
      (hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp) := by
    conv_lhs => rw [hexp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis]
  rw [hmul, dotProduct_sum] at h0
  refine absurd h0 (not_lt.mpr (Finset.sum_nonpos fun i _ => ?_))
  rw [dotProduct_smul, dotProduct_smul, dotProduct_comm v, smul_eq_mul, smul_eq_mul]
  by_cases hi : 0 < hA.eigenvalues i
  · rw [hv i hi]; simp
  · nlinarith [mul_self_nonneg ((hA.eigenvectorBasis i).ofLp ⬝ᵥ v), not_lt.mp hi]

end Swarm
