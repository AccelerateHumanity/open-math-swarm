import Mathlib

/-!
# Normalized immanants of Giambelli matrices need not be Lorentzian

Conjecture 5.4 of arXiv:2604.06615 (C. X. T. Zhang, *Newton polytopes of immanants of some
combinatorial matrices*) says that `N(Imm_ν G_λ)` is Lorentzian for every partition `λ` of rank `k`
and every partition `ν` of `k`. We disprove it: it fails for `λ = (3,3,3,3)`, `ν = (2,1)`, in every
number `n ≥ 4` of variables.

Write `f = Imm_ν G_λ`. After differentiating `N(f)` by `x₁⁴ x₂³ x₃² x₄` the quadratic form that
remains has, in `x₁, …, x₄`, the Hessian
`!![0,0,2,3; 0,0,3,6; 2,3,3,16; 3,6,16,16]`. On the span of `(12,-6,1,0)` and `(-6,4,0,1)` it is
positive definite, with Gram matrix `!![15,16; 16,28]`, so it has two positive eigenvalues.
-/

namespace Swarm

open MvPolynomial Finset

/-! ### Definitions -/

/-- The hook partition `(a | b) = (a+1, 1^b)` in Frobenius notation: the corner box, `a` boxes to the
right of it (the arm) and `b` boxes below it (the leg). Boxes are pairs `(row, column)` from `0`. -/
def hook (a b : ℕ) : YoungDiagram where
  cells := ((range (b + 1)) ×ˢ (range (a + 1))).filter fun c => c.1 = 0 ∨ c.2 = 0
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h hc
    have h1 : i' ≤ i := h.1
    have h2 : j' ≤ j := h.2
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hc ⊢
    omega

/-- A filling `T` of the boxes of `μ` with entries in `Fin n` is a semistandard Young tableau if its
entries increase weakly along rows and strictly down columns. -/
def IsSemistandard {n : ℕ} {μ : YoungDiagram} (T : μ.cells → Fin n) : Prop :=
  (∀ c d : μ.cells, c.1.1 = d.1.1 → c.1.2 < d.1.2 → T c ≤ T d) ∧
  (∀ c d : μ.cells, c.1.2 = d.1.2 → c.1.1 < d.1.1 → T c < T d)

open Classical in
/-- The Schur polynomial `s_μ(x_1, …, x_n)`: the sum over all semistandard Young tableaux of shape `μ`
with entries in `Fin n` of the products of the variables indexed by the entries. -/
noncomputable def schurPoly (n : ℕ) (μ : YoungDiagram) : MvPolynomial (Fin n) ℝ :=
  ∑ T : μ.cells → Fin n with IsSemistandard T, ∏ c, X (T c)

/-- `lam` has rank `k`: (counting from 1) the box `(k,k)` lies in `lam` and `(k+1,k+1)` does not. -/
def HasRank (lam : YoungDiagram) (k : ℕ) : Prop :=
  0 < k ∧ (k - 1, k - 1) ∈ lam ∧ (k, k) ∉ lam

/-- `α_i`, the number of boxes of `lam` to the right of the diagonal box `(i,i)`. -/
def arm (lam : YoungDiagram) (i : ℕ) : ℕ := lam.rowLen i - (i + 1)

/-- `β_i`, the number of boxes of `lam` below the diagonal box `(i,i)`. -/
def leg (lam : YoungDiagram) (i : ℕ) : ℕ := lam.colLen i - (i + 1)

/-- The Giambelli matrix `G_λ = (s_{(α_i | β_j)})_{i,j=1}^k` in the variables `x_1, …, x_n`. -/
noncomputable def giambelli (n : ℕ) (lam : YoungDiagram) (k : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℝ) :=
  Matrix.of fun i j => schurPoly n (hook (arm lam i) (leg lam j))

/-- The value `χ^ν(σ)` of the irreducible character of `S_k` indexed by the partition `ν` of `k`, given
by the Frobenius character formula: the coefficient of `∏ x_i^(ν_i + k - i)` (`i = 1, …, k`) in
`∏_{i<j} (x_i - x_j) * ∏_c p_{|c|}(x_1, …, x_k)`, where `c` runs over the cycles of `σ`, fixed points
included, and `p_m` is the power sum. -/
noncomputable def character {k : ℕ} (ν : YoungDiagram) (σ : Equiv.Perm (Fin k)) : ℤ :=
  ((∏ i : Fin k, ∏ j ∈ Ioi i, (X i - X j)) *
      (σ.partition.parts.map fun m => psum (Fin k) ℤ m).prod : MvPolynomial (Fin k) ℤ).coeff
    (Finsupp.equivFunOnFinite.symm fun i : Fin k => ν.rowLen i + (k - 1 - i))

/-- The immanant `Imm_ν A = ∑_{σ ∈ S_k} χ^ν(σ) ∏_i a_{i,σ(i)}`. -/
noncomputable def immanant {k : ℕ} {R : Type*} [CommRing R] (ν : YoungDiagram)
    (A : Matrix (Fin k) (Fin k) R) : R :=
  ∑ σ : Equiv.Perm (Fin k), (character ν σ : R) * ∏ i, A i (σ i)

/-- The normalization `N(∑ c_α x^α) = ∑ c_α x^α / α!`, where `α! = ∏ α_i!`. -/
noncomputable def normalization {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ e ∈ f.support, monomial e (f.coeff e / ∏ i, ((e i).factorial : ℝ))

/-- `J ⊆ ℕ^n` is M-convex: for `α, β ∈ J` and `i` with `α_i > β_i` there is `j` with `α_j < β_j` and
`α - e_i + e_j ∈ J`. -/
def MConvex {n : ℕ} (J : Set (Fin n →₀ ℕ)) : Prop :=
  ∀ α ∈ J, ∀ β ∈ J, ∀ i, β i < α i →
    ∃ j, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ J

/-- The iterated partial derivative `∂_{i_1} ⋯ ∂_{i_r} f` for `l = [i_1, …, i_r]`. -/
noncomputable def iterDeriv {n : ℕ} (l : List (Fin n)) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  l.foldr (fun i g => pderiv i g) f

/-- The symmetric matrix `(∂_i ∂_j q)_{i,j}` of a quadratic form `q` (its Hessian). -/
noncomputable def hessian {n : ℕ} (q : MvPolynomial (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => constantCoeff (pderiv i (pderiv j q))

/-- The quadratic form `q` has at most one positive eigenvalue, counted with multiplicity. -/
def AtMostOnePositiveEigenvalue {n : ℕ} (q : MvPolynomial (Fin n) ℝ) : Prop :=
  ((hessian q).charpoly.roots.filter fun t => 0 < t).card ≤ 1

/-- Lorentzian polynomials: `f` is homogeneous of some degree `d` with nonnegative coefficients, its
support is M-convex, and every partial derivative of `f` of order `d - 2` is a quadratic form with at
most one positive eigenvalue. -/
def IsLorentzian {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ d : ℕ, f.IsHomogeneous d ∧ (∀ e, 0 ≤ f.coeff e) ∧ MConvex {e | e ∈ f.support} ∧
    ∀ l : List (Fin n), l.length + 2 = d → AtMostOnePositiveEigenvalue (iterDeriv l f)

/-- **Conjecture 5.4 of arXiv:2604.06615.** Given a positive integer `k`, let `λ` be a partition of
rank `k`. Then for any partition `ν` of `k`, the polynomial `N(Imm_ν G_λ)` (in finitely many
variables `x_1, …, x_n`) is Lorentzian. -/
def Statement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ lam : YoungDiagram, HasRank lam k → ∀ ν : YoungDiagram, ν.card = k →
    ∀ n : ℕ, IsLorentzian (normalization (immanant ν (giambelli n lam k)))

/-! ### Two positive eigenvalues from a positive definite plane -/

lemma form_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, ∀ x : Fin n → ℝ,
      x ⬝ᵥ A.mulVec x = ∑ i, hA.eigenvalues i * (U.mulVec x i) ^ 2 := by
  refine ⟨star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), fun x => ?_⟩
  set V : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hV
  have h : A = V * Matrix.diagonal hA.eigenvalues * star V := by
    have := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using this
  have hs : star V = V.transpose := by
    ext i j; simp [Matrix.star_apply]
  conv_lhs => rw [h]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← hs]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma exists_nonpos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (h1 : (A.charpoly.roots.filter fun t => 0 < t).card ≤ 1) (v w : Fin n → ℝ) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (a • v + b • w) ⬝ᵥ A.mulVec (a • v + b • w) ≤ 0 := by
  obtain ⟨U, hU⟩ := form_eq hA
  have huniq : ∀ i j, 0 < hA.eigenvalues i → 0 < hA.eigenvalues j → i = j := by
    intro i j hi hj
    rw [hA.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map] at h1
    have h2 : (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card ≤ 1 := by
      simpa [Finset.card, Function.comp_def] using h1
    exact Finset.card_le_one.mp h2 i (by simp [hi]) j (by simp [hj])
  by_cases hp : ∃ i, 0 < hA.eigenvalues i
  · obtain ⟨p, hp⟩ := hp
    have key : ∀ a b : ℝ, a * U.mulVec v p + b * U.mulVec w p = 0 →
        (a • v + b • w) ⬝ᵥ A.mulVec (a • v + b • w) ≤ 0 := by
      intro a b hab
      rw [hU]
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : 0 < hA.eigenvalues i
      · obtain rfl := huniq i p hi hp
        have : U.mulVec (a • v + b • w) i = 0 := by
          simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using hab
        simp [this]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (sq_nonneg _)
    by_cases h0 : U.mulVec w p = 0 ∧ U.mulVec v p = 0
    · exact ⟨1, 0, by simp, key 1 0 (by simp [h0.2])⟩
    · refine ⟨U.mulVec w p, -U.mulVec v p, ?_, key _ _ (by ring)⟩
      by_contra hc
      push Not at hc
      exact h0 ⟨hc.1, by simpa using hc.2⟩
  · push Not at hp
    refine ⟨1, 0, by simp, ?_⟩
    rw [hU]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hp i) (sq_nonneg _)

/-- A symmetric matrix with principal block `B` on the indices `ι 0, …, ι 3` has at least two positive
eigenvalues. -/
lemma two_positive {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {ι : Fin 4 → Fin n} (hι : Function.Injective ι)
    (hB : ∀ i j, A (ι i) (ι j) =
      (!![0, 0, 2, 3; 0, 0, 3, 6; 2, 3, 3, 16; 3, 6, 16, 16] : Matrix (Fin 4) (Fin 4) ℝ) i j) :
    ¬ (A.charpoly.roots.filter fun t => 0 < t).card ≤ 1 := by
  intro h1
  let ext : (Fin 4 → ℝ) → Fin n → ℝ := fun u => Function.extend ι u 0
  have hq : ∀ x : Fin n → ℝ, (∀ i ∉ Set.range ι, x i = 0) →
      x ⬝ᵥ A.mulVec x = ∑ i, ∑ j, x (ι i) * (A (ι i) (ι j) * x (ι j)) := by
    intro x hx
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective ι hι _ _ (fun i hi => by simp [hx i hi]) fun i => ?_
    exact Fintype.sum_of_injective ι hι _ _ (fun j hj => by simp [hx j hj]) fun j => rfl
  have he : ∀ u i, ext u (ι i) = u i := fun u i => hι.extend_apply u 0 i
  have he0 : ∀ u, ∀ i ∉ Set.range ι, ext u i = 0 := fun u i hi => by
    simp only [ext]
    rw [Function.extend_apply' _ _ _ (by simpa using hi)]; rfl
  obtain ⟨a, b, hab, hle⟩ := exists_nonpos hA h1 (ext ![12, -6, 1, 0]) (ext ![-6, 4, 0, 1])
  rw [hq _ (fun i hi => by simp [he0 _ i hi])] at hle
  simp only [Pi.add_apply, Pi.smul_apply, he, hB, smul_eq_mul] at hle
  simp [Fin.sum_univ_four] at hle
  have h2 : 15 * a ^ 2 + 32 * a * b + 28 * b ^ 2 ≤ 0 := by nlinarith [hle]
  have hb : b = 0 := by nlinarith [sq_nonneg (15 * a + 16 * b), sq_nonneg b]
  subst hb
  have ha : a = 0 := by nlinarith [sq_nonneg a]
  simp [ha] at hab

/-! ### Coefficients of the derivatives of a normalization -/

lemma coeff_normalization {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (e : Fin n →₀ ℕ) :
    (normalization f).coeff e = f.coeff e / ∏ i, ((e i).factorial : ℝ) := by
  classical
  simp only [normalization, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq' f.support e]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_div]

lemma prod_factorial_succ {n : ℕ} (e : Fin n →₀ ℕ) (i : Fin n) :
    (∏ j, (((e + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℝ)) =
      ((e i : ℝ) + 1) * ∏ j, ((e j).factorial : ℝ) := by
  classical
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => ((e j).factorial : ℝ)) (mem_univ i)]
  have : ∀ j ∈ univ.erase i, (((e + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℝ) = (e j).factorial := by
    intro j hj
    simp [Finsupp.single_apply, (ne_of_mem_erase hj).symm]
  rw [Finset.prod_congr rfl this]
  simp [Nat.factorial_succ]
  ring

/-- `g = ∑ c(e + s) x^e / e!`. -/
def IsShift {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (s : Fin n →₀ ℕ) (g : MvPolynomial (Fin n) ℝ) :
    Prop := ∀ e, g.coeff e = f.coeff (e + s) / ∏ i, ((e i).factorial : ℝ)

lemma IsShift.pderiv {n : ℕ} {f g : MvPolynomial (Fin n) ℝ} {s : Fin n →₀ ℕ} (h : IsShift f s g)
    (i : Fin n) : IsShift f (Finsupp.single i 1 + s) (pderiv i g) := by
  intro e
  have hc : (MvPolynomial.pderiv i g).coeff e = g.coeff (e + Finsupp.single i 1) * ((e i : ℝ) + 1) := by
    simp [coeff_pderiv]
  have h0 : ((e i : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (∏ j, ((e j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  rw [hc, h, prod_factorial_succ, add_assoc]
  field_simp

lemma isShift_iterDeriv {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (l : List (Fin n)) :
    IsShift f (Multiset.toFinsupp (l : Multiset (Fin n))) (iterDeriv l (normalization f)) := by
  induction l with
  | nil => intro e; simp [iterDeriv, coeff_normalization]
  | cons i l ih =>
    have := ih.pderiv i
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
    exact this

lemma hessian_iterDeriv {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (l : List (Fin n)) (i j : Fin n) :
    hessian (iterDeriv l (normalization f)) i j =
      f.coeff (Multiset.toFinsupp ((i :: j :: l : List (Fin n)) : Multiset (Fin n))) := by
  have h := isShift_iterDeriv f (i :: j :: l) 0
  have h2 : hessian (iterDeriv l (normalization f)) i j =
      (iterDeriv (i :: j :: l) (normalization f)).coeff 0 := rfl
  rw [h2, h]
  simp

lemma hessian_isHermitian {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (l : List (Fin n)) :
    (hessian (iterDeriv l (normalization f))).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hessian_iterDeriv]
  congr 2
  exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _)

/-! ### Restriction to four variables -/

lemma coeff_killCompl {σ τ : Type*} {ι : σ → τ} (hι : Function.Injective ι)
    (p : MvPolynomial τ ℝ) (e : σ →₀ ℕ) :
    (killCompl hι p).coeff e = p.coeff (e.mapDomain ι) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial s c =>
    by_cases hs : ∃ t : σ →₀ ℕ, t.mapDomain ι = s
    · obtain ⟨t, rfl⟩ := hs
      rw [killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp [(Finsupp.mapDomain_injective hι).eq_iff]
    · have h1 : ¬ (↑s.support ⊆ Set.range ι) := fun h =>
        hs ⟨s.comapDomain ι hι.injOn, Finsupp.mapDomain_comapDomain ι hι s h⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hι c h1, coeff_monomial,
        ite_eq_right fun h => hs ⟨e, h.symm⟩]
      rfl

lemma killCompl_X_of_notMem {n : ℕ} {ι : Fin 4 → Fin n} (hι : Function.Injective ι) (i : Fin n)
    (hi : i ∉ Set.range ι) : killCompl hι (X i : MvPolynomial (Fin n) ℝ) = 0 := by
  have h : ¬ ∃ j, ι j = i := hi
  simp only [killCompl, aeval_X]
  exact dite_eq_right h

lemma killCompl_X {n : ℕ} {ι : Fin 4 → Fin n} (hι : Function.Injective ι) (i : Fin 4) :
    killCompl hι (X (ι i) : MvPolynomial (Fin n) ℝ) = X i := by
  have := killCompl_rename_app (R := ℝ) hι (X i)
  rwa [rename_X] at this

lemma killCompl_schurPoly {n : ℕ} {ι : Fin 4 → Fin n} (hι : StrictMono ι) (μ : YoungDiagram) :
    killCompl hι.injective (schurPoly n μ) = schurPoly 4 μ := by
  classical
  simp only [schurPoly, map_sum, map_prod]
  symm
  refine Finset.sum_of_injOn (fun T c => ι (T c)) ?_ ?_ ?_ ?_
  · intro T _ T' _ h
    funext c
    exact hι.injective (congrFun h c)
  · intro T hT
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hT ⊢
    exact ⟨fun c d h1 h2 => hι.monotone (hT.1 c d h1 h2), fun c d h1 h2 => hι (hT.2 c d h1 h2)⟩
  · intro T hT hT'
    simp only [mem_filter, mem_univ, true_and] at hT
    by_cases h : ∀ c, T c ∈ Set.range ι
    · choose S hS using h
      refine absurd ⟨S, ?_, funext hS⟩ hT'
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨fun c d h1 h2 => ?_, fun c d h1 h2 => ?_⟩
      · have := hT.1 c d h1 h2
        rw [← hS c, ← hS d] at this
        exact hι.le_iff_le.mp this
      · have := hT.2 c d h1 h2
        rw [← hS c, ← hS d] at this
        exact hι.lt_iff_lt.mp this
    · push Not at h
      obtain ⟨c, hc⟩ := h
      exact Finset.prod_eq_zero (mem_univ c) (killCompl_X_of_notMem _ _ hc)
  · intro T _
    exact Finset.prod_congr rfl fun c _ => (killCompl_X hι.injective _).symm

lemma killCompl_immanant {n k : ℕ} {ι : Fin 4 → Fin n} (hι : StrictMono ι) (ν lam : YoungDiagram) :
    killCompl hι.injective (immanant ν (giambelli n lam k)) = immanant ν (giambelli 4 lam k) := by
  simp [immanant, giambelli, killCompl_schurPoly hι]

/-! ### Polynomials as lists of words -/

/-- The monomial `x_{w_1} x_{w_2} ⋯` of a word, with an integer coefficient. -/
noncomputable def term {m : ℕ} (R : Type*) [CommRing R] (p : ℤ × List (Fin m)) :
    MvPolynomial (Fin m) R :=
  monomial (Multiset.toFinsupp (p.2 : Multiset (Fin m))) (p.1 : R)

/-- The polynomial given by a list of words with integer coefficients. -/
noncomputable def poly {m : ℕ} (R : Type*) [CommRing R] (L : List (ℤ × List (Fin m))) :
    MvPolynomial (Fin m) R :=
  (L.map (term R)).sum

/-- The product of two lists of words. -/
def mulL {m : ℕ} (L L' : List (ℤ × List (Fin m))) : List (ℤ × List (Fin m)) :=
  L.flatMap fun p => L'.map fun q => (p.1 * q.1, p.2 ++ q.2)

/-- The coefficient of the monomial of the word `w`. -/
def coeffL {m : ℕ} (w : List (Fin m)) (L : List (ℤ × List (Fin m))) : ℤ :=
  (L.map fun p => if ∀ i, p.2.count i = w.count i then p.1 else 0).sum

lemma term_mul {m : ℕ} (R : Type*) [CommRing R] (p q : ℤ × List (Fin m)) :
    term R (p.1 * q.1, p.2 ++ q.2) = term R p * term R q := by
  simp only [term, monomial_mul_monomial, ← Multiset.coe_add, map_add, Int.cast_mul]

lemma poly_mul {m : ℕ} (R : Type*) [CommRing R] (L L' : List (ℤ × List (Fin m))) :
    poly R (mulL L L') = poly R L * poly R L' := by
  induction L with
  | nil => simp [poly, mulL]
  | cons p L ih =>
    have h : poly R (L'.map fun q => (p.1 * q.1, p.2 ++ q.2)) = term R p * poly R L' := by
      simp only [poly, List.map_map, Function.comp_def, term_mul]
      rw [List.sum_map_mul_left]
    have h2 : mulL (p :: L) L' = (L'.map fun q => (p.1 * q.1, p.2 ++ q.2)) ++ mulL L L' := by
      simp [mulL]
    have h3 : poly R (p :: L) = term R p + poly R L := by simp [poly]
    rw [h2, h3, add_mul, ← h, ← ih]
    simp [poly]

lemma coeff_poly {m : ℕ} (R : Type*) [CommRing R] (w : List (Fin m)) (L : List (ℤ × List (Fin m))) :
    (poly R L).coeff (Multiset.toFinsupp (w : Multiset (Fin m))) = (coeffL w L : R) := by
  induction L with
  | nil => simp [poly, coeffL]
  | cons p L ih =>
    have h1 : poly R (p :: L) = term R p + poly R L := by simp [poly]
    have h2 : coeffL w (p :: L) = (if ∀ i, p.2.count i = w.count i then p.1 else 0) + coeffL w L := by
      simp [coeffL]
    rw [h1, h2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Int.cast_add, term, coeff_monomial]
    congr 1
    have : (Multiset.toFinsupp (p.2 : Multiset (Fin m)) = Multiset.toFinsupp (w : Multiset (Fin m))) ↔
        ∀ i, p.2.count i = w.count i := by
      rw [Multiset.toFinsupp.injective.eq_iff, Multiset.ext]
      simp
    by_cases h : ∀ i, p.2.count i = w.count i
    · rw [ite_eq_left (this.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]; simp

/-! ### Words of semistandard fillings of hooks -/

/-- All words of length `m` in the alphabet `Fin n`. -/
def seqs (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | m + 1 => (List.finRange n).flatMap fun i => (seqs n m).map (i :: ·)

/-- The word `w` of length `a + 1 + b`, read along the arm and then down the leg of the hook `(a | b)`,
is semistandard. -/
def okB (a b : ℕ) (w : List (Fin 4)) : Bool :=
  (List.range (a + 1 + b)).all fun i => (List.range (a + 1 + b)).all fun j =>
    !decide (i < j) ||
      ((!decide (j ≤ a) || decide (w.getD i 0 ≤ w.getD j 0)) &&
        (!(decide (i = 0) || decide (a < i)) || !decide (a < j) || decide (w.getD i 0 < w.getD j 0)))

lemma okB_iff (a b : ℕ) (w : List (Fin 4)) : okB a b w = true ↔
    ∀ i, i < a + 1 + b → ∀ j, j < a + 1 + b → i < j →
      (j ≤ a → w.getD i 0 ≤ w.getD j 0) ∧
      ((i = 0 ∨ a < i) → a < j → w.getD i 0 < w.getD j 0) := by
  simp only [okB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_false_iff]
  refine forall₂_congr fun i _ => forall₂_congr fun j _ => ?_
  tauto
