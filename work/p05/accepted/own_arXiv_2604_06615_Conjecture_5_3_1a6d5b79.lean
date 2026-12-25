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

/-! ### The characters of `S_5` that are needed -/

section Character

theorem trace_range {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : MonoidAlgebra ℝ G)
    (κ : ℝ) (hκ : κ ≠ 0) (hc : c * c = κ • c) (π : G)
    (hst : ∀ x ∈ LinearMap.range (LinearMap.mulRight ℝ c),
      LinearMap.mulLeft ℝ (MonoidAlgebra.single π (1 : ℝ)) x ∈
        LinearMap.range (LinearMap.mulRight ℝ c)) :
    LinearMap.trace ℝ (LinearMap.range (LinearMap.mulRight ℝ c))
      ((LinearMap.mulLeft ℝ (MonoidAlgebra.single π (1 : ℝ))).restrict hst) =
      κ⁻¹ * ∑ h : G, c.coeff (h⁻¹ * π⁻¹ * h) := by
  classical
  let b : Module.Basis G ℝ (MonoidAlgebra ℝ G) := ⟨MonoidAlgebra.coeffLinearEquiv ℝ⟩
  have hb : ∀ h, b h = MonoidAlgebra.single h 1 := fun h => rfl
  have hbr : ∀ x h, b.repr x h = x.coeff h := fun x h => rfl
  have : Module.Finite ℝ (MonoidAlgebra ℝ G) := Module.Finite.of_basis b
  set V := LinearMap.range (LinearMap.mulRight ℝ c) with hV
  let p : MonoidAlgebra ℝ G →ₗ[ℝ] V :=
    (κ⁻¹ • LinearMap.mulRight ℝ c).codRestrict V (fun x => V.smul_mem _ ⟨x, rfl⟩)
  set r := (LinearMap.mulLeft ℝ (MonoidAlgebra.single π (1 : ℝ))).restrict hst with hr
  have h1 : r = (r ∘ₗ p) ∘ₗ V.subtype := by
    ext ⟨x, y, rfl⟩
    simp only [hr, p, LinearMap.comp_apply, LinearMap.coe_restrict_apply, LinearMap.codRestrict_apply,
      Submodule.subtype_apply, LinearMap.smul_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, mul_assoc, hc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  rw [h1, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hbr, hb]
  simp only [hr, p, LinearMap.comp_apply, LinearMap.coe_restrict_apply, LinearMap.codRestrict_apply,
    Submodule.subtype_apply, LinearMap.smul_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, mul_smul_comm, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [← mul_assoc, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single_mul_apply]
  simp [mul_assoc]

abbrev S5 := Equiv.Perm (Fin 5)

/-- The coefficients of the Young symmetrizer, in a computable form. -/
def cfun (r l : Fin 5 → ℕ) (w : S5) : ℤ :=
  ∑ q : S5, if (∀ k, l (q k) = l k) ∧ (∀ k, r ((w * q⁻¹) k) = r k) then (Equiv.Perm.sign q : ℤ) else 0

noncomputable def rowSum (r : Fin 5 → ℕ) : MonoidAlgebra ℝ S5 :=
  ∑ p : S5 with ∀ k, r (p k) = r k, MonoidAlgebra.single p (1 : ℝ)
noncomputable def colSum (l : Fin 5 → ℕ) : MonoidAlgebra ℝ S5 :=
  ∑ q : S5 with ∀ k, l (q k) = l k, MonoidAlgebra.single q ((Equiv.Perm.sign q : ℤ) : ℝ)

theorem coeff_symm (r l : Fin 5 → ℕ) (w : S5) :
    (rowSum r * colSum l).coeff w = (cfun r l w : ℝ) := by
  have h1 : ∀ g : S5, (rowSum r).coeff g = if ∀ k, r (g k) = r k then 1 else 0 := by
    intro g
    rw [rowSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp
  rw [colSum, Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter,
    cfun, Int.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MonoidAlgebra.coeff_mul_single_apply, h1]
  by_cases h : ∀ k, l (q k) = l k <;> by_cases h' : ∀ k, r ((w * q⁻¹) k) = r k <;>
    simp only [h, h', implies_true, and_true, true_and, and_false, false_and, ite_true, ite_false, one_mul, zero_mul, mul_zero,
      Int.cast_zero, and_self]

theorem rowSum_inv (r : Fin 5 → ℕ) (p : S5) (hp : ∀ k, r (p k) = r k) :
    MonoidAlgebra.single p (1 : ℝ) * rowSum r = rowSum r := by
  rw [rowSum, Finset.mul_sum]
  refine Finset.sum_bij' (fun x _ => p * x) (fun x _ => p⁻¹ * x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro k; rw [Equiv.Perm.mul_apply, hp, hx]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro k; rw [Equiv.Perm.mul_apply, ← hp]; simpa using hx k
  · intro x _; simp
  · intro x _; simp
  · intro x _; rw [MonoidAlgebra.single_mul_single, one_mul]

theorem colSum_inv (l : Fin 5 → ℕ) (q : S5) (hq : ∀ k, l (q k) = l k) :
    colSum l * MonoidAlgebra.single q (1 : ℝ) = ((Equiv.Perm.sign q : ℤ) : ℝ) • colSum l := by
  rw [colSum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_bij' (fun x _ => x * q) (fun x _ => x * q⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro k; rw [Equiv.Perm.mul_apply, hx, hq]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro k; rw [Equiv.Perm.mul_apply, hx, ← hq]; simp
  · intro x _; simp
  · intro x _; simp
  · intro x _
    rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single, smul_eq_mul,
      Equiv.Perm.sign_mul]
    congr 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]

/-- Combinatorial condition of von Neumann's lemma. -/
def VN (r l : Fin 5 → ℕ) : Prop :=
  ∀ g : S5, (∃ q : S5, (∀ k, l (q k) = l k) ∧ (∀ k, r ((g * q⁻¹) k) = r k)) ∨
    ∃ i j : Fin 5, i ≠ j ∧ r i = r j ∧ l (g⁻¹ i) = l (g⁻¹ j)

instance (r l) : Decidable (VN r l) := by unfold VN; infer_instance

theorem symm_sq (r l : Fin 5 → ℕ) (hvn : VN r l) (h1 : cfun r l 1 = 1) (κ : ℤ)
    (hκ : ∑ u : S5, cfun r l u * cfun r l u⁻¹ = κ) :
    (rowSum r * colSum l) * (rowSum r * colSum l) = (κ : ℝ) • (rowSum r * colSum l) := by
  set c := rowSum r * colSum l with hc
  have swap_inv : ∀ (f : Fin 5 → ℕ) (i j : Fin 5), f i = f j → ∀ k, f (Equiv.swap i j k) = f k := by
    intro f i j h k
    by_cases hi : k = i
    · subst hi; rw [Equiv.swap_apply_left, h]
    by_cases hj : k = j
    · subst hj; rw [Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have key : ∀ x : MonoidAlgebra ℝ S5,
      (∀ p : S5, (∀ k, r (p k) = r k) → MonoidAlgebra.single p (1 : ℝ) * x = x) →
      (∀ q : S5, (∀ k, l (q k) = l k) →
        x * MonoidAlgebra.single q (1 : ℝ) = ((Equiv.Perm.sign q : ℤ) : ℝ) • x) →
      ∀ g, (∀ q : S5, (∀ k, l (q k) = l k) → (∀ k, r ((g * q⁻¹) k) = r k) →
        x.coeff g = ((Equiv.Perm.sign q : ℤ) : ℝ) * x.coeff 1) ∧
        ((∃ i j : Fin 5, i ≠ j ∧ r i = r j ∧ l (g⁻¹ i) = l (g⁻¹ j)) → x.coeff g = 0) := by
    intro x hp hq g
    have hp' : ∀ p : S5, (∀ k, r (p k) = r k) → ∀ g, x.coeff (p⁻¹ * g) = x.coeff g := by
      intro p h g
      conv_rhs => rw [← hp p h, MonoidAlgebra.coeff_single_mul_apply, one_mul]
    have hq' : ∀ q : S5, (∀ k, l (q k) = l k) → ∀ g,
        x.coeff (g * q⁻¹) = ((Equiv.Perm.sign q : ℤ) : ℝ) * x.coeff g := by
      intro q h g
      have := congrArg (fun y => y.coeff g) (hq q h)
      simpa [MonoidAlgebra.coeff_mul_single_apply] using this
    constructor
    · intro q h h'
      have e1 := hq' q h g
      have e2 := hp' _ h' (g * q⁻¹)
      rw [inv_mul_cancel] at e2
      rw [e2, e1, ← mul_assoc]
      rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]
    · rintro ⟨i, j, hij, hr, hl⟩
      have e1 := hp' _ (swap_inv r i j hr) g
      have e2 := hq' _ (swap_inv l _ _ hl) g
      have e3 : (Equiv.swap i j)⁻¹ * g = g * (Equiv.swap (g⁻¹ i) (g⁻¹ j))⁻¹ := by
        rw [Equiv.swap_inv, Equiv.swap_inv]
        have := Equiv.mul_swap_eq_swap_mul g (g⁻¹ i) (g⁻¹ j)
        simpa using this.symm
      have hne : g⁻¹ i ≠ g⁻¹ j := fun h => hij (g⁻¹.injective h)
      rw [e3, e2, Equiv.Perm.sign_swap hne] at e1
      simp at e1
      linarith
  have cp : ∀ p : S5, (∀ k, r (p k) = r k) → MonoidAlgebra.single p (1 : ℝ) * c = c := by
    intro p h; rw [hc, ← mul_assoc, rowSum_inv r p h]
  have cq : ∀ q : S5, (∀ k, l (q k) = l k) →
      c * MonoidAlgebra.single q (1 : ℝ) = ((Equiv.Perm.sign q : ℤ) : ℝ) • c := by
    intro q h; rw [hc, mul_assoc, colSum_inv l q h, mul_smul_comm]
  have k1 := key c cp cq
  have k2 := key (c * c) (fun p h => by rw [← mul_assoc, cp p h])
    (fun q h => by rw [mul_assoc, cq q h, mul_smul_comm])
  have c1 : c.coeff 1 = 1 := by rw [hc, coeff_symm, h1]; simp
  have cc1 : (c * c).coeff 1 = κ := by
    rw [← hκ, Int.cast_sum]
    have : c = ∑ u : S5, MonoidAlgebra.single u (c.coeff u) := by
      ext g
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    conv_lhs => rw [this, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← this, MonoidAlgebra.coeff_single_mul_apply, mul_one, hc, coeff_symm, coeff_symm]
    push_cast; rfl
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rcases hvn g with ⟨q, h, h'⟩ | h
  · rw [(k1 g).1 q h h', (k2 g).1 q h h', c1, cc1]; ring
  · rw [(k1 g).2 h, (k2 g).2 h, mul_zero]

/-- The permutations contributing to the coefficient of `x_1^5`. -/
def Hess (π : S5) : Prop := ∀ i : Fin 5, (i : ℕ) ≤ (π i : ℕ) + 1
instance : DecidablePred Hess := fun _ => by unfold Hess; infer_instance

theorem character_sum (ν : Nat.Partition 5) (r l : Fin 5 → ℕ)
    (hr : ∀ k, (boxOf ν k).1 = r k) (hl : ∀ k, (boxOf ν k).2 = l k)
    (hvn : VN r l) (h1 : cfun r l 1 = 1) (κ m : ℤ) (hκ0 : κ ≠ 0)
    (hκ : ∑ u : S5, cfun r l u * cfun r l u⁻¹ = κ)
    (hm : (∑ π : S5, if Hess π then ∑ h : S5, cfun r l (h⁻¹ * π⁻¹ * h) else 0) = κ * m) :
    (∑ π : S5, character ν π * if Hess π then 1 else 0) = m := by
  have hy : youngSymmetrizer ν = rowSum r * colSum l := by
    unfold youngSymmetrizer rowSum colSum
    simp only [hr, hl]
  have hκ' : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ0
  have hsq := symm_sq r l hvn h1 κ hκ
  rw [← hy] at hsq
  have hch : ∀ π, character ν π = (κ : ℝ)⁻¹ * ∑ h : S5, (cfun r l (h⁻¹ * π⁻¹ * h) : ℝ) := by
    intro π
    refine (trace_range (youngSymmetrizer ν) κ hκ' hsq π (specht_stable ν _)).trans ?_
    simp only [hy, coeff_symm]
  have hm' := congrArg (fun z : ℤ => (z : ℝ)) hm
  simp only [Int.cast_sum, Int.cast_mul] at hm'
  have : (∑ π : S5, character ν π * if Hess π then 1 else 0) = (κ : ℝ)⁻¹ * (κ * m) := by
    rw [← hm', Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [hch]
    split_ifs <;> simp
  rw [this, inv_mul_cancel_left₀ hκ']

/-- Partitions given by a sorted list. -/
theorem part_eq {n : ℕ} (ν : n.Partition) (L : List ℕ) (h : ν.parts = L)
    (hs : L.Pairwise (· ≥ ·)) (i : ℕ) : part ν i = L.getD i 0 := by
  have h1 : (YoungDiagram.ofPartition ν).rowLens = L := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, h, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hs
  unfold part
  rw [← h1]
  by_cases hi : i < (YoungDiagram.ofPartition ν).rowLens.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact (YoungDiagram.get_rowLens (h := hi)).symm
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen] at hi
    omega

theorem box_eq {n : ℕ} (ν : n.Partition) (L : List ℕ) (h : ν.parts = L)
    (hs : L.Pairwise (· ≥ ·)) (k : Fin n) : boxOf ν k =
      ((List.range n).flatMap fun i => (List.range (L.getD i 0)).map fun j => (i, j)).getD k (0, 0) := by
  unfold boxOf boxes
  simp only [part_eq ν L h hs]

set_option maxRecDepth 100000

/-- Faster evaluation of `cfun`, using an explicit list of the column group with signs. -/
def cfast (r : Fin 5 → ℕ) (Q : List (S5 × ℤ)) (w : S5) : ℤ :=
  (Q.map fun q => if ∀ k, r (w (q.1 k)) = r k then q.2 else 0).sum

theorem cfun_eq_cfast (r l : Fin 5 → ℕ) (Q : List (S5 × ℤ)) (hn : (Q.map Prod.fst).Nodup)
    (hs : ∀ x ∈ Q, (Equiv.Perm.sign x.1⁻¹ : ℤ) = x.2)
    (hQ : ∀ q : S5, (∀ k, l (q k) = l k) ↔ q⁻¹ ∈ Q.map Prod.fst) (w : S5) :
    cfun r l w = cfast r Q w := by
  have h1 : cfun r l w = ∑ q : S5, if q ∈ Q.map Prod.fst then
      (if ∀ k, r (w (q k)) = r k then (Equiv.Perm.sign q⁻¹ : ℤ) else 0) else 0 := by
    rw [← Equiv.sum_comp (Equiv.inv S5)]
    unfold cfun
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.inv_apply, hQ, inv_inv, Equiv.Perm.mul_apply]
    split_ifs <;> tauto
  rw [h1, ← Finset.sum_filter]
  have h2 : (Finset.univ.filter fun q : S5 => q ∈ Q.map Prod.fst) = (Q.map Prod.fst).toFinset := by
    ext; simp
  rw [h2, List.sum_toFinset _ hn, List.map_map]
  unfold cfast
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply, hs x hx]

theorem I5 (ν : Nat.Partition 5) (h : ν.parts = ([5] : List ℕ)) :
    (∑ π : S5, character ν π * if Hess π then 1 else 0) = 16 := by
  have hc := cfun_eq_cfast ![0,0,0,0,0] ![0,1,2,3,4]
    [(1, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have := character_sum ν ![0,0,0,0,0] ![0,1,2,3,4]
    (fun k => by rw [box_eq ν _ h (by decide)]; revert k; decide)
    (fun k => by rw [box_eq ν _ h (by decide)]; revert k; decide)
    (by decide +kernel) (by rw [hc]; decide +kernel) 120 16 (by decide)
    (by simp only [hc]; decide +kernel) (by simp only [hc]; decide +kernel)
  exact_mod_cast this

theorem I41 (ν : Nat.Partition 5) (h : ν.parts = ([4,1] : List ℕ)) :
    (∑ π : S5, character ν π * if Hess π then 1 else 0) = 12 := by
  have hc := cfun_eq_cfast ![0,0,0,0,1] ![0,1,2,3,0]
    [(1, 1), (Equiv.swap 0 4, -1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have := character_sum ν ![0,0,0,0,1] ![0,1,2,3,0]
    (fun k => by rw [box_eq ν _ h (by decide)]; revert k; decide)
    (fun k => by rw [box_eq ν _ h (by decide)]; revert k; decide)
    (by decide +kernel) (by rw [hc]; decide +kernel) 30 12 (by decide)
    (by simp only [hc]; decide +kernel) (by simp only [hc]; decide +kernel)
  exact_mod_cast this

theorem I32 (ν : Nat.Partition 5) (h : ν.parts = ([3,2] : List ℕ)) :
    (∑ π : S5, character ν π * if Hess π then 1 else 0) = 9 := by
  have hc := cfun_eq_cfast ![0,0,0,1,1] ![0,1,2,0,1]
    [(1, 1), (Equiv.swap 0 3, -1), (Equiv.swap 1 4, -1), (Equiv.swap 0 3 * Equiv.swap 1 4, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have := character_sum ν ![0,0,0,1,1] ![0,1,2,0,1]
    (fun k => by rw [box_eq ν _ h (by decide)]; revert k; decide)
    (fun k => by rw [box_eq ν _ h (by decide)]; revert k; decide)
    (by decide +kernel) (by rw [hc]; decide +kernel) 24 9 (by decide)
    (by simp only [hc]; decide +kernel) (by simp only [hc]; decide +kernel)
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
theorem I311 (ν : Nat.Partition 5) (h : ν.parts = ([3,1,1] : List ℕ)) :
    (∑ π : S5, character ν π * if Hess π then 1 else 0) = 1 := by
  have hc := cfun_eq_cfast ![0,0,0,1,2] ![0,1,2,0,0]
    [(1, 1), (Equiv.swap 0 3, -1), (Equiv.swap 0 4, -1), (Equiv.swap 3 4, -1),
     (Equiv.swap 0 3 * Equiv.swap 3 4, 1), (Equiv.swap 3 4 * Equiv.swap 0 3, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have := character_sum ν ![0,0,0,1,2] ![0,1,2,0,0]
    (fun k => by rw [box_eq ν _ h (by decide)]; revert k; decide)
    (fun k => by rw [box_eq ν _ h (by decide)]; revert k; decide)
    (by decide +kernel) (by rw [hc]; decide +kernel) 20 1 (by decide)
    (by simp only [hc]; decide +kernel) (by simp only [hc]; decide +kernel)
  exact_mod_cast this

end Character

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

/-! ### Kostka numbers -/

section Kostka

open YoungDiagram

theorem sum_part_lt {n : ℕ} (ν : n.Partition) (k : ℕ) :
    ((ofPartition ν).cells.filter (fun c => c.1 < k)).card = ∑ i ∈ Finset.range k, part ν i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range k)
    (by intro c hc; simpa using (Finset.mem_filter.mp hc).2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [part, rowLen_eq_card, row, Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  have := Finset.mem_range.mp hi
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem le_entry {ν : YoungDiagram} (T : SemistandardYoungTableau ν) (i j : ℕ) (h : (i, j) ∈ ν) :
    i ≤ T i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 := ih (ν.up_left_mem (Nat.le_succ i) le_rfl h)
    have h2 : T i j < T (i + 1) j := T.col_strict (Nat.lt_succ_self i) h
    omega

theorem kostka_dominance {n : ℕ} (ν μ : n.Partition) (h : kostka ν μ ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.range k, part μ i ≤ ∑ i ∈ Finset.range k, part ν i := by
  obtain ⟨⟨T, hT⟩⟩ := (Nat.card_ne_zero.mp h).1
  rw [← sum_part_lt ν k]
  have : ∑ i ∈ Finset.range k, part μ i =
      ((ofPartition ν).cells.filter (fun c => T c.1 c.2 < k)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c => T c.1 c.2) (t := Finset.range k)
      (by intro c hc; simpa using (Finset.mem_filter.mp hc).2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hT i, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun c _ => ?_
    have := Finset.mem_range.mp hi
    constructor
    · exact fun h => ⟨by omega, h⟩
    · exact fun h => h.2
  rw [this]
  refine Finset.card_le_card fun c hc => ?_
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, lt_of_le_of_lt (le_entry T c.1 c.2 hc.1) hc.2⟩

theorem part_eq_zero {n : ℕ} (μ : n.Partition) (k : ℕ) (hk : n ≤ k) : part μ k = 0 := by
  by_contra h
  have h1 : (k, 0) ∈ ofPartition μ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  have h2 : (Finset.range (k + 1)).image (fun i => (i, 0)) ⊆ (ofPartition μ).cells := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact (ofPartition μ).up_left_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) le_rfl h1
  have h3 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1), Finset.card_range] at h3
  have := card_ofPartition μ
  unfold YoungDiagram.card at this
  omega

theorem entry_lt {n : ℕ} (ν μ : n.Partition) (m : ℕ) (hm : ∀ k, m ≤ k → part μ k = 0)
    (T : SemistandardYoungTableau (ofPartition ν))
    (hT : ∀ k, ((ofPartition ν).cells.filter (fun c => T c.1 c.2 = k)).card = part μ k)
    (c : ℕ × ℕ) (hc : c ∈ (ofPartition ν).cells) : T c.1 c.2 < m := by
  by_contra h
  have h1 := hT (T c.1 c.2)
  rw [hm _ (not_lt.mp h), Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
  exact h1 hc rfl

theorem kostka_self {n : ℕ} (ν : n.Partition) : kostka ν ν ≠ 0 := by
  refine Nat.card_ne_zero.mpr ⟨⟨⟨SemistandardYoungTableau.highestWeight _, fun k => ?_⟩⟩, ?_⟩
  · rw [part, rowLen_eq_card, row]
    congr 1
    refine Finset.filter_congr fun c hc => ?_
    have hc' : (c.1, c.2) ∈ ofPartition ν := hc
    simp [hc']
  · refine Finite.of_injective
      (β := (ofPartition ν).cells → Fin n)
      (fun T c => ⟨T.1 c.1.1 c.1.2, entry_lt ν ν n (part_eq_zero ν) T.1 T.2 c.1 c.2⟩) ?_
    intro T T' h
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    by_cases hc : (i, j) ∈ ofPartition ν
    · have := congrFun h ⟨(i, j), hc⟩
      simpa using this
    · rw [T.1.zeros hc, T'.1.zeros hc]

theorem part_injective {n : ℕ} (ν μ : n.Partition) (h : ∀ i, part ν i = part μ i) : ν = μ := by
  have h1 : ofPartition ν = ofPartition μ := by
    ext ⟨i, j⟩
    rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
    have := h i
    unfold part at this
    rw [this]
  exact (equivPartition (n := n)).symm.injective (Subtype.ext h1)

theorem eq_of_dominance {n : ℕ} (ν μ : n.Partition)
    (h1 : ∀ k, ∑ i ∈ Finset.range k, part μ i ≤ ∑ i ∈ Finset.range k, part ν i)
    (h2 : ∀ k, ∑ i ∈ Finset.range k, part ν i ≤ ∑ i ∈ Finset.range k, part μ i) : ν = μ := by
  refine part_injective ν μ fun i => ?_
  have a := le_antisymm (h1 i) (h2 i)
  have b := le_antisymm (h1 (i + 1)) (h2 (i + 1))
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at b
  omega

theorem kostka_isUnit (n : ℕ) :
    IsUnit (Matrix.of fun θ μ : n.Partition => (kostka θ μ : ℝ)) := by
  classical
  rw [← Matrix.vecMul_injective_iff_isUnit]
  set K := Matrix.of fun θ μ : n.Partition => (kostka θ μ : ℝ)
  have : ∀ c : n.Partition → ℝ, Matrix.vecMul c K = 0 → c = 0 := by
    intro c hc
    by_contra hne
    let _ : PartialOrder n.Partition :=
      { le := fun a b => ∀ k, ∑ i ∈ Finset.range k, part a i ≤ ∑ i ∈ Finset.range k, part b i
        le_refl := fun a k => le_rfl
        le_trans := fun a b c h h' k => (h k).trans (h' k)
        le_antisymm := fun a b h h' => eq_of_dominance a b h' h }
    obtain ⟨θ, hθ⟩ : (Finset.univ.filter fun θ => c θ ≠ 0).Nonempty := by
      obtain ⟨θ, h⟩ := Function.ne_iff.mp hne
      exact ⟨θ, by simpa using h⟩
    obtain ⟨θ₀, h0⟩ := (Finset.univ.filter fun θ => c θ ≠ 0).exists_maximal ⟨θ, hθ⟩
    have h1 := congrFun hc θ₀
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single θ₀] at h1
    · have h2 : c θ₀ ≠ 0 := by simpa using h0.1
      have h3 := kostka_self θ₀
      simp only [K, Matrix.of_apply, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at h1
      tauto
    · intro θ' _ hne'
      by_contra h2
      have h3 : c θ' ≠ 0 := left_ne_zero_of_mul h2
      have h4 : kostka θ' θ₀ ≠ 0 := by
        have := right_ne_zero_of_mul h2
        simpa [K] using this
      have h5 : θ₀ ≤ θ' := kostka_dominance θ' θ₀ h4
      exact hne' (le_antisymm (h0.2 (by simpa using h3) h5) h5)
    · simp
  intro a b hab
  have h := this (a - b) (by
    rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr hab)
  exact sub_eq_zero.mp h

/-- Every vector is a combination of the rows of the Kostka matrix. -/
theorem kostka_solve {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] (f : n.Partition → R) :
    ∃ c : n.Partition → R, ∀ μ, ∑ θ, c θ * (kostka θ μ : R) = f μ := by
  classical
  obtain ⟨L, hL⟩ := (kostka_isUnit n).exists_left_inv
  refine ⟨fun θ => ∑ ρ, f ρ * algebraMap ℝ R (L ρ θ), fun μ => ?_⟩
  have h1 : ∀ ρ, ∑ θ, L ρ θ * (kostka θ μ : ℝ) = if ρ = μ then 1 else 0 := by
    intro ρ
    have := congrFun (congrFun hL ρ) μ
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  calc ∑ θ, (∑ ρ, f ρ * algebraMap ℝ R (L ρ θ)) * (kostka θ μ : R)
      = ∑ ρ, f ρ * algebraMap ℝ R (∑ θ, L ρ θ * (kostka θ μ : ℝ)) := by
        simp only [Finset.sum_mul, map_sum, map_mul, map_natCast, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = f μ := by
        simp only [h1]
        simp [apply_ite]

/-- Kostka numbers of explicit shapes, as the cardinality of an explicit finite set. -/
theorem kostka_count {n m : ℕ} (ν μ : n.Partition) (B : Fin n → ℕ × ℕ)
    (hB : Function.Injective B) (hBm : ∀ c, c ∈ (ofPartition ν).cells ↔ ∃ a, B a = c)
    (hm : ∀ k, m ≤ k → part μ k = 0) :
    kostka ν μ = (Finset.univ.filter fun f : Fin n → Fin m =>
      (∀ a b, (B a).1 = (B b).1 → (B a).2 < (B b).2 → f a ≤ f b) ∧
      (∀ a b, (B a).2 = (B b).2 → (B a).1 < (B b).1 → f a < f b) ∧
      ∀ k : Fin m, (Finset.univ.filter fun a => f a = k).card = part μ k).card := by
  classical
  have hcells : (ofPartition ν).cells = Finset.univ.map ⟨B, hB⟩ := by
    ext c; rw [hBm]; simp
  have hcnt : ∀ (P : ℕ × ℕ → Prop) [DecidablePred P],
      ((ofPartition ν).cells.filter P).card = (Finset.univ.filter fun a => P (B a)).card := by
    intro P _
    rw [hcells, Finset.filter_map, Finset.card_map]; rfl
  have hmem : ∀ a, ((B a).1, (B a).2) ∈ ofPartition ν := fun a => (hBm _).mpr ⟨a, rfl⟩
  rw [kostka, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun T => ⟨fun a => ⟨T.1 (B a).1 (B a).2,
    entry_lt ν μ m hm T.1 T.2 (B a) (hmem a)⟩, ?_, ?_, ?_⟩) ⟨?_, ?_⟩
  · intro a b h1 h2
    have := T.1.row_weak h2 (hmem b)
    rw [Fin.mk_le_mk]
    rwa [h1]
  · intro a b h1 h2
    have := T.1.col_strict h2 (hmem b)
    rw [Fin.mk_lt_mk]
    rwa [h1]
  · intro k
    rw [← T.2 k, hcnt]
    simp only [Fin.ext_iff]
  · intro T T' h
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    by_cases hc : (i, j) ∈ ofPartition ν
    · obtain ⟨a, ha⟩ := (hBm (i, j)).mp hc
      have := congrFun (congrArg Subtype.val h) a
      simp only [Fin.mk.injEq, ha] at this
      exact this
    · rw [T.1.zeros hc, T'.1.zeros hc]
  · rintro ⟨f, hf1, hf2, hf3⟩
    let e : ℕ → ℕ → ℕ := fun i j => if h : ∃ a, B a = (i, j) then f h.choose else 0
    have he : ∀ a, e (B a).1 (B a).2 = f a := by
      intro a
      have h : ∃ a', B a' = ((B a).1, (B a).2) := ⟨a, rfl⟩
      simp only [e, dite_eq_left h]
      rw [hB h.choose_spec]
    refine ⟨⟨⟨e, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro i j1 j2 hj hc
      obtain ⟨b, hb⟩ := (hBm _).mp hc
      obtain ⟨a, ha⟩ := (hBm _).mp ((ofPartition ν).up_left_mem le_rfl hj.le hc)
      have ea := he a; have eb := he b
      rw [ha] at ea; rw [hb] at eb
      rw [ea, eb]
      exact hf1 a b (by rw [ha, hb]) (by rw [ha, hb]; exact hj)
    · intro i1 i2 j hi hc
      obtain ⟨b, hb⟩ := (hBm _).mp hc
      obtain ⟨a, ha⟩ := (hBm _).mp ((ofPartition ν).up_left_mem hi.le le_rfl hc)
      have ea := he a; have eb := he b
      rw [ha] at ea; rw [hb] at eb
      rw [ea, eb]
      exact hf2 a b (by rw [ha, hb]) (by rw [ha, hb]; exact hi)
    · intro i j hc
      have : ¬ ∃ a, B a = (i, j) := fun h => hc ((hBm _).mpr h)
      simp only [e, dite_eq_right this]
    · intro k
      change ((ofPartition ν).cells.filter (fun c => e c.1 c.2 = k)).card = _
      rw [hcnt]
      simp only [he]
      by_cases hk : k < m
      · rw [← hf3 ⟨k, hk⟩]
        simp only [Fin.ext_iff]
      · rw [hm k (not_lt.mp hk), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _ h
        exact hk (h ▸ (f a).2)
    · refine Subtype.ext (funext fun a => Fin.ext ?_)
      exact he a

/-- The boxes of the shape with row lengths `L`. -/
def listBox (L : List ℕ) (k : ℕ) : ℕ × ℕ :=
  ((List.range 5).flatMap fun i => (List.range (L.getD i 0)).map fun j => (i, j)).getD k (0, 0)

theorem kostka_explicit (ν μ : Nat.Partition 5) (L L' : List ℕ) (h : ν.parts = L)
    (h' : μ.parts = L') (hs : L.Pairwise (· ≥ ·)) (hs' : L'.Pairwise (· ≥ ·))
    (hl : L'.length ≤ 3) (hl5 : L.length ≤ 5) (hL : ∀ x ∈ L, x ≤ 5)
    (hB : Function.Injective fun k : Fin 5 => listBox L k)
    (hB' : ∀ i < 5, ∀ j < 5, j < L.getD i 0 ↔ ∃ a : Fin 5, listBox L a = (i, j))
    (hB'' : ∀ a : Fin 5, (listBox L a).1 < 5 ∧ (listBox L a).2 < 5) (v : ℕ)
    (hv : (Finset.univ.filter fun f : Fin 5 → Fin 3 =>
      (∀ a b : Fin 5, (listBox L a).1 = (listBox L b).1 → (listBox L a).2 < (listBox L b).2 →
        f a ≤ f b) ∧
      (∀ a b : Fin 5, (listBox L a).2 = (listBox L b).2 → (listBox L a).1 < (listBox L b).1 →
        f a < f b) ∧
      ∀ k : Fin 3, (Finset.univ.filter fun a => f a = k).card = L'.getD k 0).card = v) :
    kostka ν μ = v := by
  rw [← hv, kostka_count (m := 3) ν μ (fun k => listBox L k) hB ?_ ?_]
  · simp only [part_eq μ L' h' hs']
  · rintro ⟨i, j⟩
    have h1 : (i, j) ∈ (ofPartition ν).cells ↔ j < L.getD i 0 := by
      rw [mem_cells, mem_iff_lt_rowLen, ← part_eq ν L h hs]; rfl
    rw [h1]
    constructor
    · intro hj
      have hi : i < L.length := by
        by_contra hi
        rw [List.getD_eq_default _ _ (not_lt.mp hi)] at hj
        omega
      have hx := hL _ (List.getElem_mem hi)
      rw [List.getD_eq_getElem _ _ hi] at hj
      exact (hB' i (by omega) j (by omega)).mp (by rwa [List.getD_eq_getElem _ _ hi])
    · rintro ⟨a, ha⟩
      have := hB'' a
      have ha' : listBox L a = (i, j) := ha
      rw [ha'] at this
      exact (hB' i this.1 j this.2).mpr ⟨a, ha⟩
  · intro k hk
    rw [part_eq μ L' h' hs', List.getD_eq_default _ _ (by omega)]


theorem K_5_5 (ν μ : Nat.Partition 5) (h : ν.parts = ([5] : List ℕ))
    (h' : μ.parts = ([5] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

theorem K_5_41 (ν μ : Nat.Partition 5) (h : ν.parts = ([5] : List ℕ))
    (h' : μ.parts = ([4, 1] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

theorem K_41_41 (ν μ : Nat.Partition 5) (h : ν.parts = ([4, 1] : List ℕ))
    (h' : μ.parts = ([4, 1] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

theorem K_5_32 (ν μ : Nat.Partition 5) (h : ν.parts = ([5] : List ℕ))
    (h' : μ.parts = ([3, 2] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

theorem K_41_32 (ν μ : Nat.Partition 5) (h : ν.parts = ([4, 1] : List ℕ))
    (h' : μ.parts = ([3, 2] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

theorem K_32_32 (ν μ : Nat.Partition 5) (h : ν.parts = ([3, 2] : List ℕ))
    (h' : μ.parts = ([3, 2] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

theorem K_5_311 (ν μ : Nat.Partition 5) (h : ν.parts = ([5] : List ℕ))
    (h' : μ.parts = ([3, 1, 1] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

theorem K_41_311 (ν μ : Nat.Partition 5) (h : ν.parts = ([4, 1] : List ℕ))
    (h' : μ.parts = ([3, 1, 1] : List ℕ)) : kostka ν μ = 2 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 2 (by decide +kernel)

theorem K_32_311 (ν μ : Nat.Partition 5) (h : ν.parts = ([3, 2] : List ℕ))
    (h' : μ.parts = ([3, 1, 1] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

theorem K_311_311 (ν μ : Nat.Partition 5) (h : ν.parts = ([3, 1, 1] : List ℕ))
    (h' : μ.parts = ([3, 1, 1] : List ℕ)) : kostka ν μ = 1 :=
  kostka_explicit ν μ _ _ h h' (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 (by decide +kernel)

end Kostka

/-! ### Coefficients of symmetric polynomials -/

section Symm

/-- The multiset of variables of a monomial of degree `n`. -/
def expSym {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) : Sym (Fin M) n :=
  ⟨Finsupp.toMultiset α, by rw [Finsupp.card_toMultiset, ← h]; rfl⟩

/-- The partition formed by the nonzero exponents of a monomial. -/
def typ {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) : n.Partition :=
  Nat.Partition.ofSym (expSym α h)

theorem prod_X_eq {M n : ℕ} (R : Type*) [CommRing R] (s : Sym (Fin M) n) :
    (s.1.map X).prod = (monomial (Multiset.toFinsupp s.1) 1 : MvPolynomial (Fin M) R) := by
  have key : ∀ s : Multiset (Fin M),
      (s.map X).prod = (monomial (Multiset.toFinsupp s) 1 : MvPolynomial (Fin M) R) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add,
        Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]
  exact key s.1

theorem toFinsupp_eq_iff {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) (s : Sym (Fin M) n) :
    Multiset.toFinsupp s.1 = α ↔ s = expSym α h := by
  constructor
  · intro hs
    refine Subtype.ext ?_
    change s.1 = Finsupp.toMultiset α
    rw [← hs, Multiset.toFinsupp_toMultiset]
  · rintro rfl
    exact Finsupp.toMultiset_toFinsupp α

theorem degree_toFinsupp {M n : ℕ} (s : Sym (Fin M) n) : (Multiset.toFinsupp s.1).degree = n := by
  have : (Multiset.toFinsupp s.1).degree = Multiset.card (Finsupp.toMultiset (Multiset.toFinsupp s.1)) := by
    rw [Finsupp.card_toMultiset]; rfl
  rw [this, Multiset.toFinsupp_toMultiset]
  exact s.2

theorem coeff_hsymm {M n : ℕ} (R : Type*) [CommRing R] (α : Fin M →₀ ℕ) (h : α.degree = n) :
    (hsymm (Fin M) R n).coeff α = 1 := by
  rw [hsymm, coeff_sum]
  simp only [prod_X_eq, coeff_monomial, toFinsupp_eq_iff α h]
  simp

theorem coeff_msymm {M n : ℕ} (R : Type*) [CommRing R] (α : Fin M →₀ ℕ) (h : α.degree = n)
    (μ : n.Partition) : (msymm (Fin M) R μ).coeff α = if typ α h = μ then 1 else 0 := by
  rw [msymm, coeff_sum]
  simp only [prod_X_eq, coeff_monomial, toFinsupp_eq_iff α h]
  split_ifs with hμ
  · rw [Finset.sum_eq_single ⟨expSym α h, hμ⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      exact fun hb' => hb (Subtype.ext hb')
    · simp
  · refine Finset.sum_eq_zero fun b _ => ite_eq_right ?_
    intro hb
    exact hμ (by rw [typ, ← hb]; exact b.2)

theorem hsymm_hom (M n : ℕ) (R : Type*) [CommRing R] : (hsymm (Fin M) R n).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  rw [prod_X_eq]
  exact isHomogeneous_monomial _ (degree_toFinsupp s)

theorem msymm_hom (M : ℕ) {n : ℕ} (R : Type*) [CommRing R] (μ : n.Partition) :
    (msymm (Fin M) R μ).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  rw [prod_X_eq]
  exact isHomogeneous_monomial _ (degree_toFinsupp s.1)

theorem coeff_schur {M n : ℕ} (R : Type*) [CommRing R] (α : Fin M →₀ ℕ) (h : α.degree = n)
    (ν : n.Partition) : (schur M R ν).coeff α = kostka ν (typ α h) := by
  rw [schur, coeff_sum]
  simp only [coeff_C_mul, coeff_msymm R α h]
  simp

theorem typ_count {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) (v : ℕ) (hv : v ≠ 0) :
    (typ α h).parts.count v = Fintype.card {i // α i = v} := by
  have h1 : (typ α h).parts = α.support.val.map α := by
    change (Finsupp.toMultiset α).dedup.map (fun a => (Finsupp.toMultiset α).count a) = _
    simp only [Finsupp.count_toMultiset]
    rw [← Finsupp.toFinset_toMultiset]; rfl
  rw [h1, Multiset.count_map, Fintype.card_subtype, ← Finset.filter_val, Finset.card_val]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2.symm
  · exact fun h => ⟨by omega, h.symm⟩

theorem typ_card {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) :
    Fintype.card {i // α i = 0} + Multiset.card (typ α h).parts = M := by
  have h1 : Multiset.card (typ α h).parts = α.support.card := by
    change Multiset.card ((Finsupp.toMultiset α).dedup.map _) = _
    rw [Multiset.card_map, ← Finsupp.toFinset_toMultiset]; rfl
  rw [h1, Fintype.card_subtype]
  have : α.support = Finset.univ.filter fun i => ¬ α i = 0 := by ext; simp
  rw [this, Finset.card_filter_add_card_filter_not]
  simp

theorem exists_perm {M n : ℕ} (α β : Fin M →₀ ℕ) (h : α.degree = n) (h' : β.degree = n)
    (ht : typ α h = typ β h') : ∃ e : Equiv.Perm (Fin M), β = α.mapDomain e := by
  have hf : ∀ v, Nonempty ({i // α i = v} ≃ {i // β i = v}) := by
    intro v
    rw [← Fintype.card_eq]
    by_cases hv : v = 0
    · subst hv
      have h1 := typ_card α h
      have h2 := typ_card β h'
      rw [ht] at h1
      omega
    · rw [← typ_count α h v hv, ← typ_count β h' v hv, ht]
  let e := Equiv.ofFiberEquiv fun v => (hf v).some
  refine ⟨e, ?_⟩
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  have h1 : α.mapDomain e (e j) = α j := Finsupp.mapDomain_apply_of_injective e.injective α j
  rw [h1]
  exact Equiv.ofFiberEquiv_map _ j

theorem symm_expand {M n : ℕ} {R : Type*} [CommRing R] (f : MvPolynomial (Fin M) R)
    (hs : f.IsSymmetric) (hh : f.IsHomogeneous n) :
    ∃ g : n.Partition → R, f = ∑ μ, C (g μ) * msymm (Fin M) R μ := by
  classical
  refine ⟨fun μ => if h : ∃ α : Fin M →₀ ℕ, ∃ h : α.degree = n, typ α h = μ then
    f.coeff h.choose else 0, ?_⟩
  ext α
  rw [coeff_sum]
  simp only [coeff_C_mul]
  by_cases h : α.degree = n
  · simp only [coeff_msymm R α h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    have hex : ∃ α' : Fin M →₀ ℕ, ∃ h' : α'.degree = n, typ α' h' = typ α h := ⟨α, h, rfl⟩
    rw [dite_eq_left hex]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    obtain ⟨e, he⟩ := exists_perm _ _ h1 h h2
    conv_lhs => rw [← hs e, he]
    exact coeff_rename_mapDomain e e.injective f _
  · rw [hh.coeff_eq_zero h]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(msymm_hom M R μ).coeff_eq_zero h, mul_zero]

theorem schur_expand {M n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] (f : MvPolynomial (Fin M) R)
    (hs : f.IsSymmetric) (hh : f.IsHomogeneous n) :
    ∃ c : n.Partition → R, f = ∑ θ, C (c θ) * schur M R θ := by
  obtain ⟨g, hg⟩ := symm_expand f hs hh
  obtain ⟨c, hc⟩ := kostka_solve g
  refine ⟨c, ?_⟩
  rw [hg]
  simp only [← hc, schur, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Evaluation at `(1,0,…,0)` reads off the coefficient of `x_1^k`. -/
theorem eval_one_zero {M n : ℕ} {R : Type*} [CommRing R] (f : MvPolynomial (Fin (M + 1)) R)
    (hh : f.IsHomogeneous n) :
    eval (Pi.single 0 1 : Fin (M + 1) → R) f = f.coeff (Finsupp.single 0 n) := by
  classical
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 n)]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    by_cases hi : i = 0
    · subst hi; simp
    · rw [Finsupp.single_eq_of_ne hi, pow_zero]
  · intro d hd hne
    have hdeg : d.degree = n := by
      by_contra h
      exact (mem_support_iff.mp hd) (hh.coeff_eq_zero h)
    obtain ⟨i, hi, hdi⟩ : ∃ i, i ≠ 0 ∧ d i ≠ 0 := by
      by_contra h
      push Not at h
      refine hne ?_
      ext i
      by_cases hi : i = 0
      · subst hi
        rw [Finsupp.degree_eq_sum, Finset.sum_eq_single 0 (fun b _ hb => h b hb) (by simp)] at hdeg
        simp [hdeg]
      · rw [h i hi, Finsupp.single_eq_of_ne hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rw [Pi.single_eq_of_ne hi, zero_pow hdi]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

theorem eval_hInt {M : ℕ} {R : Type*} [CommRing R] (k : ℤ) :
    eval (Pi.single 0 1 : Fin (M + 1) → R) (hInt (M + 1) R k) = if 0 ≤ k then 1 else 0 := by
  unfold hInt
  split_ifs
  · rw [eval_one_zero _ (hsymm_hom _ _ _), coeff_hsymm]
    simp
  · simp

end Symm

/-! ### The polynomial `E^{(5)}` of the column `(1^5)` -/

section Column

/-- The column shape `λ = (1,1,1,1,1)`. -/
def col1 : Fin 5 → ℕ := fun _ => 1
/-- The empty shape. -/
def col0 : Fin 5 → ℕ := fun _ => 0

theorem col_strip : IsBorderStrip col1 col0 where
  pos := by norm_num
  lam_antitone := fun _ _ _ => le_rfl
  mu_antitone := fun _ _ _ => le_rfl
  mu_lt_lam := fun _ => Nat.zero_lt_one
  connected := by
    have hmem : ∀ i, i < 5 → (i, 0) ∈ skewCells col1 col0 := fun i hi =>
      ⟨hi, Nat.zero_le _, Nat.zero_lt_one⟩
    have hup : ∀ i, i < 5 → Relation.ReflTransGen
        (fun x y => BoxAdj x y ∧ y ∈ skewCells col1 col0) (0, 0) (i, 0) := by
      intro i
      induction i with
      | zero => exact fun _ => Relation.ReflTransGen.refl
      | succ i ih =>
        intro hi
        exact Relation.ReflTransGen.tail (ih (by omega)) ⟨Or.inr ⟨rfl, Or.inl rfl⟩, hmem _ hi⟩
    have hdown : ∀ i, i < 5 → Relation.ReflTransGen
        (fun x y => BoxAdj x y ∧ y ∈ skewCells col1 col0) (i, 0) (0, 0) := by
      intro i
      induction i with
      | zero => exact fun _ => Relation.ReflTransGen.refl
      | succ i ih =>
        intro hi
        exact Relation.ReflTransGen.head (b := (i, 0)) ⟨Or.inr ⟨rfl, Or.inr rfl⟩, hmem i (by omega)⟩
          (ih (by omega))
    rintro ⟨i, j⟩ ⟨hi, _, hj⟩ ⟨i', j'⟩ ⟨hi', _, hj'⟩
    have e1 : j = 0 := Nat.lt_one_iff.mp hj
    have e2 : j' = 0 := Nat.lt_one_iff.mp hj'
    subst e1 e2
    exact (hdown i hi).trans (hup i' hi')
  no_square := by
    rintro ⟨i, j, _, ⟨_, _, h⟩, _⟩
    have : j + 1 < 1 := h
    omega

variable {N : ℕ}

theorem immanant_hom (ν : Nat.Partition 5) :
    (immanant ν (jacobiTrudi 5 (MvPolynomial (Fin N) ℝ) col1 col0)).IsHomogeneous 5 := by
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin N) ℝ), algebraMap_eq]
  refine IsHomogeneous.C_mul ?_ _
  by_cases h : ∀ i, (0 : ℤ) ≤ ((col1 i : ℤ) - (i : ℕ)) - ((col0 (π i) : ℤ) - (π i : ℕ))
  · have h2 : ∑ i, (((col1 i : ℤ) - (i : ℕ)) - ((col0 (π i) : ℤ) - (π i : ℕ))).toNat = 5 := by
      zify
      simp only [Int.toNat_of_nonneg (h _)]
      rw [Finset.sum_sub_distrib,
        Equiv.sum_comp π (fun j => ((col0 j : ℤ) - (j : ℕ))), ← Finset.sum_sub_distrib]
      decide
    have h3 := IsHomogeneous.prod Finset.univ
      (fun i => jacobiTrudi 5 (MvPolynomial (Fin N) ℝ) col1 col0 i (π i))
      (fun i => (((col1 i : ℤ) - (i : ℕ)) - ((col0 (π i) : ℤ) - (π i : ℕ))).toNat) (fun i _ => ?_)
    · rwa [h2] at h3
    rw [jacobiTrudi, Matrix.of_apply, hInt, ite_eq_left (h i)]
    exact hsymm_hom _ _ _
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · exact isHomogeneous_zero _ _ _
    · rw [jacobiTrudi, Matrix.of_apply, hInt, ite_eq_right (not_le.mpr hi)]

theorem F_hom : (stanleyStembridgeF 5 N col1 col0).IsHomogeneous 5 :=
  IsHomogeneous.sum _ _ _ fun ν _ => (immanant_hom ν).C_mul _

theorem F_symm : (stanleyStembridgeF 5 N col1 col0).IsSymmetric := by
  rw [← mem_symmetricSubalgebra]
  refine Subalgebra.sum_mem _ fun ν _ => Subalgebra.mul_mem _ (IsSymmetric.C _) ?_
  refine Subalgebra.sum_mem _ fun π _ => Subalgebra.mul_mem _ ?_ ?_
  · rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin N) ℝ), algebraMap_eq]
    exact IsSymmetric.C _
  · refine Subalgebra.prod_mem _ fun i _ => ?_
    rw [jacobiTrudi, Matrix.of_apply, hInt]
    split_ifs
    · exact hsymm_isSymmetric _ _ _
    · exact Subalgebra.zero_mem _

set_option maxHeartbeats 1600000 in
theorem F_eval : eval (Pi.single 0 1 : Fin 5 → MvPolynomial (Fin N) ℝ)
    (stanleyStembridgeF 5 N col1 col0) = ∑ ν : Nat.Partition 5,
      schur N ℝ ν * C (∑ π : S5, character ν π * if Hess π then 1 else 0) := by
  rw [stanleyStembridgeF, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_mul, eval_C, immanant, map_sum, map_sum]
  refine congrArg (fun z => schur N ℝ ν * z) ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_mul, map_prod, IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin N) ℝ), algebraMap_eq,
    algebraMap_eq, eval_C, C_mul]
  refine congrArg (fun z => C (character ν π) * z) ?_
  have h1 : ∀ i, eval (Pi.single 0 1 : Fin 5 → MvPolynomial (Fin N) ℝ)
      (jacobiTrudi 5 (MvPolynomial (Fin N) ℝ) col1 col0 i (π i)) =
      if (i : ℕ) ≤ (π i : ℕ) + 1 then 1 else 0 := by
    intro i
    rw [jacobiTrudi, Matrix.of_apply, eval_hInt (M := 4)]
    refine if_congr ?_ rfl rfl
    simp only [col1, col0]
    omega
  simp only [h1]
  by_cases h : Hess π
  · rw [ite_eq_left h, C_1]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h, C_0]
    unfold Hess at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.mpr hi))

/-- The partition `(5)`. -/
def p5 : Nat.Partition 5 := ⟨([5] : List ℕ), by decide, by decide⟩
/-- The partition `(4,1)`. -/
def p41 : Nat.Partition 5 := ⟨([4, 1] : List ℕ), by decide, by decide⟩
/-- The partition `(3,2)`. -/
def p32 : Nat.Partition 5 := ⟨([3, 2] : List ℕ), by decide, by decide⟩
/-- The partition `(3,1,1)`. -/
def p311 : Nat.Partition 5 := ⟨([3, 1, 1] : List ℕ), by decide, by decide⟩

theorem part_p5 (i) : part p5 i = [5].getD i 0 := part_eq _ _ rfl (by decide) i
theorem part_p41 (i) : part p41 i = [4, 1].getD i 0 := part_eq _ _ rfl (by decide) i
theorem part_p32 (i) : part p32 i = [3, 2].getD i 0 := part_eq _ _ rfl (by decide) i
theorem part_p311 (i) : part p311 i = [3, 1, 1].getD i 0 := part_eq _ _ rfl (by decide) i

theorem sum_part {n : ℕ} (ν : n.Partition) : ∑ i ∈ Finset.range n, part ν i = n := by
  rw [← sum_part_lt, Finset.filter_true_of_mem]
  · exact YoungDiagram.card_ofPartition ν
  · intro c hc
    by_contra h
    have h1 := part_eq_zero ν c.1 (not_lt.mp h)
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp (show (c.1, c.2) ∈ YoungDiagram.ofPartition ν from hc)
    unfold part at h1
    omega

theorem part_anti {n : ℕ} (ν : n.Partition) (i : ℕ) : part ν (i + 1) ≤ part ν i :=
  YoungDiagram.rowLen_anti _ _ _ (Nat.le_succ i)

/-- The partitions of `5` with largest part at least `3`. -/
theorem big_part (ν : Nat.Partition 5) (h : 3 ≤ part ν 0) :
    ν = p5 ∨ ν = p41 ∨ ν = p32 ∨ ν = p311 := by
  have hs := sum_part ν
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have a0 := part_anti ν 0
  have a1 := part_anti ν 1
  have a2 := part_anti ν 2
  have a3 := part_anti ν 3
  simp only [zero_add, Nat.reduceAdd] at *
  have key : ∀ ρ : Nat.Partition 5, part ν 0 = part ρ 0 → part ν 1 = part ρ 1 →
      part ν 2 = part ρ 2 → part ν 3 = part ρ 3 → part ν 4 = part ρ 4 → ν = ρ := by
    intro ρ h0 h1 h2 h3 h4
    refine part_injective ν ρ fun i => ?_
    rcases i with _ | _ | _ | _ | _ | i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · rw [part_eq_zero ν _ (by omega), part_eq_zero ρ _ (by omega)]
  have hc : (part ν 0 = 5 ∧ part ν 1 = 0 ∧ part ν 2 = 0 ∧ part ν 3 = 0 ∧ part ν 4 = 0) ∨
      (part ν 0 = 4 ∧ part ν 1 = 1 ∧ part ν 2 = 0 ∧ part ν 3 = 0 ∧ part ν 4 = 0) ∨
      (part ν 0 = 3 ∧ part ν 1 = 2 ∧ part ν 2 = 0 ∧ part ν 3 = 0 ∧ part ν 4 = 0) ∨
      (part ν 0 = 3 ∧ part ν 1 = 1 ∧ part ν 2 = 1 ∧ part ν 3 = 0 ∧ part ν 4 = 0) := by omega
  rcases hc with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h1, h2, h3, h4⟩
  · exact Or.inl (key _ (by simp [h0, part_p5]) (by simp [h1, part_p5]) (by simp [h2, part_p5])
      (by simp [h3, part_p5]) (by simp [h4, part_p5]))
  · exact Or.inr (Or.inl (key _ (by simp [h0, part_p41]) (by simp [h1, part_p41])
      (by simp [h2, part_p41]) (by simp [h3, part_p41]) (by simp [h4, part_p41])))
  · exact Or.inr (Or.inr (Or.inl (key _ (by simp [h0, part_p32]) (by simp [h1, part_p32])
      (by simp [h2, part_p32]) (by simp [h3, part_p32]) (by simp [h4, part_p32]))))
  · exact Or.inr (Or.inr (Or.inr (key _ (by simp [h0, part_p311]) (by simp [h1, part_p311])
      (by simp [h2, part_p311]) (by simp [h3, part_p311]) (by simp [h4, part_p311]))))

theorem dom0 (ν μ : Nat.Partition 5) (h : kostka ν μ ≠ 0) : part μ 0 ≤ part ν 0 := by
  simpa using kostka_dominance ν μ h 1
theorem dom1 (ν μ : Nat.Partition 5) (h : kostka ν μ ≠ 0) :
    part μ 0 + part μ 1 ≤ part ν 0 + part ν 1 := by
  simpa [Finset.sum_range_succ] using kostka_dominance ν μ h 2

theorem K0 (ν μ : Nat.Partition 5) (h : part ν 0 < part μ 0 ∨ part ν 0 + part ν 1 < part μ 0 + part μ 1) :
    kostka ν μ = 0 := by
  by_contra h'
  have := dom0 ν μ h'
  have := dom1 ν μ h'
  omega

/-- Sums over partitions of `5` weighted by Kostka numbers `K_{ν,μ}` with `μ_1 ≥ 3`. -/
theorem sum_big (f : Nat.Partition 5 → ℝ) (μ : Nat.Partition 5) (hμ : 3 ≤ part μ 0) :
    ∑ ν, (kostka ν μ : ℝ) * f ν = kostka p5 μ * f p5 + kostka p41 μ * f p41 +
      kostka p32 μ * f p32 + kostka p311 μ * f p311 := by
  have h1 : ∑ ν, (kostka ν μ : ℝ) * f ν =
      ∑ ν ∈ ({p5, p41, p32, p311} : Finset (Nat.Partition 5)), (kostka ν μ : ℝ) * f ν := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun ν _ hν => ?_).symm
    have : kostka ν μ = 0 := by
      by_contra h
      have := big_part ν (hμ.trans (dom0 ν μ h))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hν
      exact hν this
    rw [this]; simp
  rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The number `∑_π χ^ν(π)` over the permutations with `π(i) ≥ i - 1`. -/
noncomputable def Iν (ν : Nat.Partition 5) : ℝ := ∑ π : S5, character ν π * if Hess π then 1 else 0

theorem sum_p5 : ∑ ν, (kostka ν p5 : ℝ) * Iν ν = 16 := by
  rw [sum_big _ _ (by simp [part_p5]), K_5_5 p5 p5 rfl rfl, K0 p41 p5 (by simp [part_p5, part_p41]),
    K0 p32 p5 (by simp [part_p5, part_p32]), K0 p311 p5 (by simp [part_p5, part_p311]),
    Iν, I5 p5 rfl]
  norm_num

theorem sum_p41 : ∑ ν, (kostka ν p41 : ℝ) * Iν ν = 28 := by
  rw [sum_big _ _ (by simp [part_p41]), K_5_41 p5 p41 rfl rfl, K_41_41 p41 p41 rfl rfl,
    K0 p32 p41 (by simp [part_p41, part_p32]), K0 p311 p41 (by simp [part_p41, part_p311]),
    Iν, I5 p5 rfl, Iν, I41 p41 rfl]
  norm_num

theorem sum_p32 : ∑ ν, (kostka ν p32 : ℝ) * Iν ν = 37 := by
  rw [sum_big _ _ (by simp [part_p32]), K_5_32 p5 p32 rfl rfl, K_41_32 p41 p32 rfl rfl,
    K_32_32 p32 p32 rfl rfl, K0 p311 p32 (by simp [part_p32, part_p311]),
    Iν, I5 p5 rfl, Iν, I41 p41 rfl, Iν, I32 p32 rfl]
  norm_num

theorem sum_p311 : ∑ ν, (kostka ν p311 : ℝ) * Iν ν = 50 := by
  rw [sum_big _ _ (by simp [part_p311]), K_5_311 p5 p311 rfl rfl, K_41_311 p41 p311 rfl rfl,
    K_32_311 p32 p311 rfl rfl, K_311_311 p311 p311 rfl rfl,
    Iν, I5 p5 rfl, Iν, I41 p41 rfl, Iν, I32 p32 rfl, Iν, I311 p311 rfl]
  norm_num

set_option maxHeartbeats 1600000 in
/-- For any E-family of the column, `E^{(5)} = ∑_ν (∑_π χ^ν(π)) s_ν(y)`. -/
theorem E_p5 (E : Nat.Partition 5 → MvPolynomial (Fin N) ℝ)
    (hE : stanleyStembridgeF 5 N col1 col0 = ∑ θ, C (E θ) * schur 5 (MvPolynomial (Fin N) ℝ) θ) :
    E p5 = ∑ ν : Nat.Partition 5, schur N ℝ ν * C (Iν ν) := by
  have h1 := F_eval (N := N)
  rw [eval_one_zero (M := 4) _ F_hom, hE, coeff_sum] at h1
  have hd : (Finsupp.single (0 : Fin 5) 5).degree = 5 := Finsupp.degree_single _ _
  have ht : typ (Finsupp.single (0 : Fin 5) 5) hd = p5 := by
    ext1
    change (Finsupp.toMultiset (Finsupp.single (0 : Fin 5) 5)).dedup.map
      (fun a => (Finsupp.toMultiset (Finsupp.single (0 : Fin 5) 5)).count a) = _
    rw [Finsupp.toMultiset_single]
    decide
  simp only [coeff_C_mul, coeff_schur _ _ hd, ht] at h1
  rw [Finset.sum_eq_single p5, K_5_5 p5 p5 rfl rfl] at h1
  · rw [Nat.cast_one, mul_one] at h1
    exact h1
  · intro θ _ hne
    have : kostka θ p5 = 0 := by
      by_contra h
      have h2 := dom0 θ p5 h
      rw [part_p5] at h2
      have h3 : 5 ≤ part θ 0 := by simpa using h2
      rcases big_part θ (by omega) with rfl | rfl | rfl | rfl
      · exact hne rfl
      · rw [part_p41] at h3; simp at h3
      · rw [part_p32] at h3; simp at h3
      · rw [part_p311] at h3; simp at h3
    rw [this]; simp
  · simp

end Column

/-! ### The Hessian -/

section Final

theorem coeff_normalization {N : ℕ} (f : MvPolynomial (Fin N) ℝ) (α : Fin N →₀ ℕ) :
    (normalization f).coeff α = f.coeff α / ∏ i, ((α i).factorial : ℝ) := by
  rw [normalization, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_div]

/-- Derivatives of a normalized polynomial are normalizations of shifted polynomials. -/
theorem coeff_pderiv_shift {N : ℕ} (f g : MvPolynomial (Fin N) ℝ) (γ : Fin N →₀ ℕ)
    (h : ∀ α, g.coeff α = f.coeff (α + γ) / ∏ i, ((α i).factorial : ℝ)) (j : Fin N)
    (α : Fin N →₀ ℕ) : (pderiv j g).coeff α =
      f.coeff (α + (Finsupp.single j 1 + γ)) / ∏ i, ((α i).factorial : ℝ) := by
  rw [coeff_pderiv, h, add_assoc]
  have h1 : ∏ i, (((α + Finsupp.single j 1 : Fin N →₀ ℕ) i).factorial : ℝ) =
      (α j + 1) * ∏ i, ((α i).factorial : ℝ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => ((α i).factorial : ℝ)) (Finset.mem_univ j),
      ← mul_assoc]
    congr 1
    · simp [Nat.factorial_succ]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  have h2 : ∏ i, ((α i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (α i).factorial_ne_zero
  have h3 : (α j : ℝ) + 1 ≠ 0 := by positivity
  rw [h1]
  field_simp

theorem hessian_normalization {N : ℕ} (f : MvPolynomial (Fin N) ℝ) (a i j : Fin N) :
    hessian (iterDeriv [a, a, a] (normalization f)) i j =
      f.coeff (Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single a 3)) := by
  have h0 : ∀ α, (normalization f).coeff α = f.coeff (α + 0) / ∏ i, ((α i).factorial : ℝ) := by
    intro α; rw [add_zero, coeff_normalization]
  have h := coeff_pderiv_shift f _ _ (coeff_pderiv_shift f _ _ (coeff_pderiv_shift f _ _
    (coeff_pderiv_shift f _ _ (coeff_pderiv_shift f _ _ h0 a) a) a) j) i 0
  have h3 : (Finsupp.single a 3 : Fin N →₀ ℕ) =
      Finsupp.single a 1 + (Finsupp.single a 1 + (Finsupp.single a 1 + 0)) := by
    simp only [add_zero, ← Finsupp.single_add, Nat.reduceAdd]
  rw [h3, hessian, Matrix.of_apply, constantCoeff_eq]
  refine h.trans ?_
  simp

theorem typ_table : ∀ i j : Fin 15,
    (({i, j, 0, 0, 0} : Multiset (Fin 15)).dedup.map
      (({i, j, 0, 0, 0} : Multiset (Fin 15)).count)) =
    if i = 0 ∧ j = 0 then (([5] : List ℕ) : Multiset ℕ) else
    if i = 0 ∨ j = 0 then (([4, 1] : List ℕ) : Multiset ℕ) else
    if i = j then (([3, 2] : List ℕ) : Multiset ℕ) else (([3, 1, 1] : List ℕ) : Multiset ℕ) := by
  decide +kernel

theorem coeff_E (E : Nat.Partition 5 → MvPolynomial (Fin 15) ℝ)
    (hE : stanleyStembridgeF 5 15 col1 col0 =
      ∑ θ, C (E θ) * schur 5 (MvPolynomial (Fin 15) ℝ) θ) (i j : Fin 15) :
    (E p5).coeff (Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single 0 3)) =
      if i = 0 ∧ j = 0 then 16 else if i = 0 ∨ j = 0 then 28 else if i = j then 37 else 50 := by
  set α : Fin 15 →₀ ℕ := Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single 0 3) with hα
  have hd : α.degree = 5 := by
    simp only [hα, map_add, Finsupp.degree_single]
  have ht : (typ α hd).parts = ({i, j, 0, 0, 0} : Multiset (Fin 15)).dedup.map
      (({i, j, 0, 0, 0} : Multiset (Fin 15)).count) := by
    change (Finsupp.toMultiset α).dedup.map (fun a => (Finsupp.toMultiset α).count a) = _
    have : Finsupp.toMultiset α = ({i, j, 0, 0, 0} : Multiset (Fin 15)) := by
      simp only [hα, map_add, Finsupp.toMultiset_single]
      rfl
    rw [this]
  rw [typ_table i j] at ht
  have hc : (E p5).coeff α = ∑ ν, (kostka ν (typ α hd) : ℝ) * Iν ν := by
    rw [E_p5 E hE, coeff_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_comm, coeff_C_mul, coeff_schur _ _ hd, mul_comm]
  rw [hc]
  split_ifs at ht ⊢ with h1 h2 h3
  · rw [show typ α hd = p5 from Nat.Partition.ext ht, sum_p5]
  · rw [show typ α hd = p41 from Nat.Partition.ext ht, sum_p41]
  · rw [show typ α hd = p32 from Nat.Partition.ext ht, sum_p32]
  · rw [show typ α hd = p311 from Nat.Partition.ext ht, sum_p311]

theorem quad_form (A : Matrix (Fin 15) (Fin 15) ℝ)
    (hA : ∀ i j, A i j = if i = 0 ∧ j = 0 then 16 else if i = 0 ∨ j = 0 then 28 else
      if i = j then 37 else 50) (a b : ℝ) :
    (a • (fun i : Fin 15 => if i = 0 then (1 : ℝ) else 0) +
      b • (fun i : Fin 15 => if i = 0 then (0 : ℝ) else 1)) ⬝ᵥ
      A.mulVec (a • (fun i : Fin 15 => if i = 0 then (1 : ℝ) else 0) +
      b • (fun i : Fin 15 => if i = 0 then (0 : ℝ) else 1)) =
      16 * a ^ 2 + 784 * (a * b) + 9618 * b ^ 2 := by
  have hv : (a • (fun i : Fin 15 => if i = 0 then (1 : ℝ) else 0) +
      b • (fun i : Fin 15 => if i = 0 then (0 : ℝ) else 1)) =
      fun i => if i = 0 then a else b := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  have hne : ∀ i : Fin 14, i.succ ≠ 0 := Fin.succ_ne_zero
  have hrow0 : A.mulVec (fun i => if i = 0 then a else b) 0 = 16 * a + 392 * b := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [hA, hne, and_false, true_or, ite_true, ite_false, and_self]
    simp; ring
  have hrow : ∀ i : Fin 14, A.mulVec (fun i => if i = 0 then a else b) i.succ =
      28 * a + 687 * b := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [hA, hne, and_false, false_and, or_true, or_false, ite_true, ite_false,
      Fin.succ_inj]
    have : ∀ x : Fin 14, (if i = x then (37 : ℝ) else 50) * b =
        50 * b - (if i = x then 13 * b else 0) := by
      intro x; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp; ring
  rw [hv, dotProduct, Fin.sum_univ_succ]
  simp only [hrow0, hrow, hne, ite_true, ite_false]
  simp; ring

/-- An E-family exists for the column, so that the counterexample is not vacuous. -/
theorem exists_E : ∃ E : Nat.Partition 5 → MvPolynomial (Fin 15) ℝ,
    stanleyStembridgeF 5 15 col1 col0 = ∑ θ, C (E θ) * schur 5 (MvPolynomial (Fin 15) ℝ) θ :=
  schur_expand _ F_symm F_hom

theorem not_lorentzian (E : Nat.Partition 5 → MvPolynomial (Fin 15) ℝ)
    (hE : stanleyStembridgeF 5 15 col1 col0 =
      ∑ θ, C (E θ) * schur 5 (MvPolynomial (Fin 15) ℝ) θ) :
    ¬ IsLorentzian (normalization (E p5)) := by
  rintro ⟨d, hd, -, -, hs⟩
  have h5 : d = 5 := by
    have h1 := coeff_E E hE 0 0
    simp only [and_self, ite_true] at h1
    set α : Fin 15 →₀ ℕ := Finsupp.single 0 1 + (Finsupp.single 0 1 + Finsupp.single 0 3) with hα
    have h2 : (normalization (E p5)).coeff α ≠ 0 := by
      rw [coeff_normalization, h1]
      refine div_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      exact_mod_cast (α i).factorial_ne_zero
    have h3 : α.degree = 5 := by simp only [hα, map_add, Finsupp.degree_single]
    by_contra h
    exact h2 (hd.coeff_eq_zero (by rw [h3]; exact fun h' => h h'.symm))
  subst h5
  refine two_pos_eig _ (hessian_isHermitian _) (fun i => if i = 0 then (1 : ℝ) else 0)
    (fun i => if i = 0 then (0 : ℝ) else 1) (fun a b hab => ?_) (hs [0, 0, 0] rfl)
  rw [quad_form _ (fun i j => (hessian_normalization _ _ _ _).trans (coeff_E E hE i j))]
  have h : 16 * a ^ 2 + 784 * (a * b) + 9618 * b ^ 2 = 16 * (a + 49 / 2 * b) ^ 2 + 14 * b ^ 2 := by
    ring
  rw [h]
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by simpa using hab
    have := sq_pos_of_ne_zero ha
    simp only [mul_zero, add_zero]
    nlinarith
  · have := sq_pos_of_ne_zero hb
    positivity

end Final

/-- Conjecture 5.3 is false: for the column `λ = (1,1,1,1,1)`, `μ = ∅`, `θ = (5)` and `N = 15`
variables, the Hessian of `∂_1^3 N(E^θ)` has two positive eigenvalues. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨E, hE⟩ := exists_E
  exact not_lorentzian E hE (h 5 col1 col0 col_strip 15 E hE p5)

end Swarm
