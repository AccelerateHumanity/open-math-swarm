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
    simp only [h, h', implies_true, and_true, true_and, and_false, false_and, if_true, if_false, one_mul, zero_mul, mul_zero,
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

end Swarm
