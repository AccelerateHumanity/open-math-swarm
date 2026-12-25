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
      simp only [e, dif_pos h]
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
      simp only [e, dif_neg this]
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

end Swarm
