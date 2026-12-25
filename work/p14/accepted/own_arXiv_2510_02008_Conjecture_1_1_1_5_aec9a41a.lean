import Mathlib

/-!
Resolution of Conjecture 1.1 of R. Davis and N. Farnsworth, "A Note on Conjectures of Gullerud,
Johnson, and Mbirika" (arXiv:2510.02008), i.e. Conjectures 5.4 and 5.5 of E. Gullerud, R. Johnson
and aBa Mbirika (arXiv:2201.08490), and of the bound conjectured in Section 2 of the first paper.

Parts (1) and (2) are false, parts (3), (4), (5) and the bound `√5` are true.
Part (1) was refuted before (repository kolinhuang0427/open-math-results, `n = 8`), and part (2)
was refuted for all `n` by M. O. Oyengo (arXiv:2611.21142); the proofs below are independent.
-/

namespace Swarm

/-- `f_n(z) = det (A(P_n) - z I_n)`, the characteristic polynomial (in the paper's normalisation)
of the path graph on `n` vertices, evaluated at the complex number `z`. -/
noncomputable def pathDet (n : ℕ) (z : ℂ) : ℂ :=
  ((SimpleGraph.pathGraph n).adjMatrix ℂ - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det

/-- `R_n`: the set of complex roots of `f_n(z) = F_{n+1}`, with `F_0 = 0`, `F_1 = 1`. -/
def rootsR (n : ℕ) : Set ℂ := {z | pathDet n z = (Nat.fib (n + 1) : ℂ)}

/-- A subset of the plane `ℂ = ℝ²` is an ellipse if it is the zero set of a real quadratic equation
`A x² + B x y + C y² + D x + E y + F = 0` with `B² < 4 A C` and is not degenerate
(for `B² < 4 A C` the zero set is an ellipse, a single point or empty). Circles are allowed. -/
def IsEllipse (S : Set ℂ) : Prop :=
  ∃ A B C D E F : ℝ, B ^ 2 < 4 * A * C ∧ S.Infinite ∧
    S = {z : ℂ | A * z.re ^ 2 + B * z.re * z.im + C * z.im ^ 2 + D * z.re + E * z.im + F = 0}

/-- Part (1): for each `n`, the points in `R_n` lie on an ellipse. -/
def Part1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ S : Set ℂ, IsEllipse S ∧ rootsR n ⊆ S

/-- Part (2): the maximum real part of a point in `R_n` is unbounded as `n` increases. -/
def Part2 : Prop := ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ ∃ z ∈ rootsR n, M < z.re

/-- Part (3): for all `n`, the imaginary parts of points in `R_n` lie within `[-1, 1]`. -/
def Part3 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ z ∈ rootsR n, z.im ∈ Set.Icc (-1 : ℝ) 1

/-- Part (4): if `n` is even, then `R_n` contains exactly two distinct real roots. -/
def Part4 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → {x : ℝ | (x : ℂ) ∈ rootsR n}.ncard = 2

/-- Part (5): if `n` is odd, then `R_n` contains exactly one real root, which is negative. -/
def Part5 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ∃ x : ℝ, x < 0 ∧ {y : ℝ | (y : ℂ) ∈ rootsR n} = {x}

/-- The bound conjectured in Section 2 of arXiv:2510.02008: for all `n`, the real parts of points
in `R_n` lie within `[-√5, √5]`. -/
def RealPartBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ z ∈ rootsR n, z.re ∈ Set.Icc (-Real.sqrt 5) (Real.sqrt 5)

/-- The remaining assertion of Conjecture 5.5 of arXiv:2201.08490: the `n` roots are distinct
(so besides the two, respectively one, real roots there are `n - 2`, respectively `n - 1`,
distinct non-real ones). -/
def DistinctRoots : Prop := ∀ n : ℕ, 1 ≤ n → (rootsR n).ncard = n

/-- Complete resolution of Conjecture 1.1, parts (1)-(5), of arXiv:2510.02008 (Conjectures 5.4 and
5.5 of arXiv:2201.08490), and of the bound conjectured in Section 2 of arXiv:2510.02008:
parts (1) and (2) are false; parts (3), (4), (5), the bound `√5` on the real parts, and the
distinctness of the roots are true. -/
def Statement : Prop :=
  ¬ Part1 ∧ ¬ Part2 ∧ Part3 ∧ Part4 ∧ Part5 ∧ RealPartBound ∧ DistinctRoots

/-- The recurrence `f_0 = 1`, `f_1 = -z`, `f_{n+2} = -z f_{n+1} - f_n` in a commutative ring. -/
def pv {R : Type*} [CommRing R] (z : R) : ℕ → R
  | 0 => 1
  | 1 => -z
  | (n+2) => -z * pv z (n+1) - pv z n

open Classical in
lemma entry (n : ℕ) (z : ℂ) (i j : Fin n) :
   ((SimpleGraph.pathGraph n).adjMatrix ℂ - z • (1 : Matrix (Fin n) (Fin n) ℂ)) i j
    = if i.val = j.val then -z else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by
  simp only [Matrix.sub_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
    Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul]
  split_ifs <;> first | omega | simp

lemma pathDet_rec (n : ℕ) (z : ℂ) : pathDet (n+2) z = -z * pathDet (n+1) z - pathDet n z := by
  have h1 : ∀ (i j : Fin (n+1)), ((SimpleGraph.pathGraph (n+2)).adjMatrix ℂ - z • (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)) i.succ j.succ
     = ((SimpleGraph.pathGraph (n+1)).adjMatrix ℂ - z • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) i j := by
    intro i j; rw [entry, entry]; simp
  have h2 : ∀ (i j : Fin n), ((SimpleGraph.pathGraph (n+2)).adjMatrix ℂ - z • (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)) i.succ.succ j.succ.succ
     = ((SimpleGraph.pathGraph n).adjMatrix ℂ - z • (1 : Matrix (Fin n) (Fin n) ℂ)) i j := by
    intro i j; rw [entry, entry]; simp
  rw [pathDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · have e1 : ((SimpleGraph.pathGraph (n+2)).adjMatrix ℂ - z • (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)).submatrix Fin.succ (Fin.succAbove 0)
       = ((SimpleGraph.pathGraph (n+1)).adjMatrix ℂ - z • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) := by
      ext i j; rw [Matrix.submatrix_apply, Fin.succAbove_zero, h1]
    have e2 : (((SimpleGraph.pathGraph (n+2)).adjMatrix ℂ - z • (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det
       = pathDet n z := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
      · have e3 : (((SimpleGraph.pathGraph (n+2)).adjMatrix ℂ - z • (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ
           = ((SimpleGraph.pathGraph n).adjMatrix ℂ - z • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
          ext i j
          rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_succAbove_succ, Fin.succAbove_zero, h2]
        rw [e3, pathDet, Matrix.submatrix_apply, entry]
        simp
      · intro i _
        rw [Matrix.submatrix_apply, entry]
        simp
    rw [e1, e2, ← pathDet, entry, entry]
    simp
    ring
  · intro i _
    rw [entry]
    simp

lemma pathDet_eq (z : ℂ) : ∀ n, pathDet n z = pv z n
  | 0 => by simp [pathDet, pv]
  | 1 => by rw [pathDet, Matrix.det_fin_one, entry]; simp [pv]
  | (n+2) => by rw [pathDet_rec, pathDet_eq z (n+1), pathDet_eq z n, pv]
lemma mem_rootsR (n : ℕ) (z : ℂ) : z ∈ rootsR n ↔ pv z n = (Nat.fib (n + 1) : ℂ) := by
  rw [rootsR, Set.mem_ofPred_eq, pathDet_eq]

lemma pv_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (z : R) :
    ∀ n, g (pv z n) = pv (g z) n
  | 0 => by simp [pv]
  | 1 => by simp [pv]
  | (n+2) => by simp [pv, pv_map g z (n+1), pv_map g z n]

lemma pv_neg {R : Type*} [CommRing R] (z : R) : ∀ n, pv (-z) n = (-1) ^ n * pv z n
  | 0 => by simp [pv]
  | 1 => by simp [pv]
  | (n+2) => by rw [pv, pv, pv_neg z (n+1), pv_neg z n]; ring

lemma mem_real (n : ℕ) (x : ℝ) : (x : ℂ) ∈ rootsR n ↔ pv x n = (Nat.fib (n + 1) : ℝ) := by
  rw [mem_rootsR]
  have := pv_map Complex.ofRealHom x n
  simp only [Complex.ofRealHom_eq_coe] at this
  rw [← this]
  exact_mod_cast Iff.rfl

/-! ### The bound on `[-2, 2]` -/

lemma pv_cos (θ : ℝ) : ∀ n : ℕ, pv (2 * Real.cos θ) (n+2) - pv (2 * Real.cos θ) n
      = (-1) ^ n * (2 * Real.cos ((n+2) * θ))
  | 0 => by
    have : ((0:ℕ):ℝ) + 2 = 2 := by norm_num
    rw [this, Real.cos_two_mul]; simp [pv]; ring
  | 1 => by
    have : ((1:ℕ):ℝ) + 2 = 3 := by norm_num
    rw [this, Real.cos_three_mul]; simp [pv]; ring
  | (n+2) => by
    have h1 := pv_cos θ (n+1)
    have h0 := pv_cos θ n
    have e : pv (2 * Real.cos θ) (n+2+2) - pv (2 * Real.cos θ) (n+2)
       = -(2 * Real.cos θ) * (pv (2 * Real.cos θ) (n+1+2) - pv (2 * Real.cos θ) (n+1))
         - (pv (2 * Real.cos θ) (n+2) - pv (2 * Real.cos θ) n) := by
      simp only [pv]; ring
    rw [e, h1, h0]
    have a1 : ((n+2:ℕ):ℝ) + 2 = n + 4 := by push_cast; ring
    have a2 : (((n+1:ℕ):ℝ) + 2) * θ = (n + 3) * θ := by push_cast; ring
    have t : Real.cos ((n+4) * θ) + Real.cos ((n+2) * θ) = 2 * Real.cos ((n+3)*θ) * Real.cos θ := by
      have b1 : ((n:ℝ)+4)*θ = (n+3)*θ + θ := by ring
      have b2 : ((n:ℝ)+2)*θ = (n+3)*θ - θ := by ring
      rw [b1, b2, Real.cos_add, Real.cos_sub]; ring
    rw [a1, a2]
    linear_combination (-2 * (-1:ℝ)^n) * t

lemma pv_abs_le (x : ℝ) (hx : |x| ≤ 2) : ∀ n : ℕ, |pv x n| ≤ n + 1
  | 0 => by simp [pv]
  | 1 => by simp [pv]; linarith
  | (n+2) => by
    have ih := pv_abs_le x hx n
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    have hθ : 2 * Real.cos (Real.arccos (x/2)) = x := by
      rw [Real.cos_arccos (by linarith) (by linarith)]; ring
    have h := pv_cos (Real.arccos (x/2)) n
    rw [hθ] at h
    have h3 : |pv x (n+2) - pv x n| ≤ 2 := by
      rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_two]
      linarith [Real.abs_cos_le_one ((n+2) * Real.arccos (x/2))]
    have h4 : |pv x (n+2)| ≤ |pv x (n+2) - pv x n| + |pv x n| := by
      simpa using abs_add_le (pv x (n+2) - pv x n) (pv x n)
    push_cast
    linarith

/-! ### Growth outside `[-2, 2]`; `pv (-x) n` is `U_n(x/2)` -/

lemma pv_grow (x : ℝ) (hx : 2 ≤ x) : ∀ n : ℕ, 1 ≤ pv (-x) n ∧ pv (-x) n ≤ pv (-x) (n+1)
  | 0 => by simp [pv]; linarith
  | (n+1) => by
    obtain ⟨h1, h2⟩ := pv_grow x hx n
    refine ⟨by linarith, ?_⟩
    have e : pv (-x) (n+1+1) = x * pv (-x) (n+1) - pv (-x) n := by simp [pv]
    rw [e]; nlinarith

lemma pv_mono (x y : ℝ) (hx : 2 ≤ x) (hxy : x < y) : ∀ n : ℕ,
    0 ≤ pv (-y) n - pv (-x) n ∧ pv (-y) n - pv (-x) n ≤ pv (-y) (n+1) - pv (-x) (n+1) ∧
      0 < pv (-y) (n+1) - pv (-x) (n+1)
  | 0 => by simp [pv]; exact ⟨hxy.le, hxy⟩
  | (n+1) => by
    obtain ⟨h1, h2, h3⟩ := pv_mono x y hx hxy n
    have hg := (pv_grow x hx (n+1)).1
    have e : pv (-x) (n+1+1) = x * pv (-x) (n+1) - pv (-x) n := by simp [pv]
    have e' : pv (-y) (n+1+1) = y * pv (-y) (n+1) - pv (-y) n := by simp [pv]
    have k : pv (-y) (n+1) - pv (-x) (n+1) ≤ pv (-y) (n+1+1) - pv (-x) (n+1+1) := by
      rw [e, e']
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y - 2) h3.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ y - x) (by linarith : (0:ℝ) ≤ pv (-x) (n+1))]
    exact ⟨h3.le, k, by linarith⟩

lemma pv_three : ∀ n : ℕ, (Nat.fib (n+1) : ℝ) ≤ pv (-3 : ℝ) n
  | 0 => by simp [pv]
  | 1 => by simp [pv]
  | (n+2) => by
    have h1 := pv_three (n+1)
    have h0 := pv_three n
    have g := pv_grow 3 (by norm_num) n
    have e : pv (-3:ℝ) (n+2) = 3 * pv (-3:ℝ) (n+1) - pv (-3:ℝ) n := by simp [pv]
    have f : (Nat.fib (n+2+1) : ℝ) = Nat.fib (n+1) + Nat.fib (n+1+1) := by
      rw [show n+2+1 = (n+1)+2 by ring, Nat.fib_add_two]; push_cast; ring
    rw [e, f]; linarith [g.1, g.2]

lemma pv_continuous (n : ℕ) : Continuous (fun x : ℝ => pv (-x) n) := by
  have : ∀ n : ℕ, Continuous (fun x : ℝ => pv (-x) n) ∧ Continuous (fun x : ℝ => pv (-x) (n+1)) := by
    intro n
    induction n with
    | zero => exact ⟨by simp only [pv]; fun_prop, by simp only [pv]; fun_prop⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := ih.1
      have h2 := ih.2
      simp only [pv]
      fun_prop
  exact (this n).1

lemma fib_gt : ∀ n : ℕ, 5 ≤ n → n + 1 < Nat.fib (n+1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h2 : 1 ≤ Nat.fib n := Nat.fib_pos.mpr (by omega)
    have := Nat.fib_add_two (n := n)
    rw [show n+1+1 = n+2 by ring, this]; omega

lemma fib_ge (n : ℕ) (hn : 4 ≤ n) : n + 1 ≤ Nat.fib (n+1) := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h; decide
  · exact (fib_gt n h).le

lemma exists_big (n : ℕ) (hn : 4 ≤ n) : ∃ a : ℝ, 2 ≤ a ∧ pv (-a) n = (Nat.fib (n+1) : ℝ) := by
  have h := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 3) (pv_continuous n).continuousOn
  have h2 : pv (-2 : ℝ) n ≤ (Nat.fib (n+1) : ℝ) := by
    have h3 := pv_abs_le (-2) (by norm_num) n
    have h4 : ((n+1:ℕ):ℝ) ≤ (Nat.fib (n+1) : ℝ) := by exact_mod_cast fib_ge n hn
    push_cast at h4
    linarith [le_abs_self (pv (-2:ℝ) n)]
  obtain ⟨a, ha, hb⟩ := h ⟨h2, pv_three n⟩
  exact ⟨a, ha.1, hb⟩

lemma big_unique (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : pv (-a) n = pv (-b) n) : a = b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rcases lt_trichotomy a b with h1 | h1 | h1
  · have := (pv_mono a b ha h1 m).2.2; linarith
  · exact h1
  · have := (pv_mono b a hb h1 m).2.2; linarith

/-- For `n ≥ 5` all real roots are outside `[-2, 2]`. -/
lemma real_out (n : ℕ) (hn : 5 ≤ n) (x : ℝ) (h : pv x n = (Nat.fib (n+1) : ℝ)) : 2 < |x| := by
  by_contra hx
  have h1 := pv_abs_le x (not_lt.mp hx) n
  have h4 : ((n+1:ℕ):ℝ) < (Nat.fib (n+1) : ℝ) := by exact_mod_cast fib_gt n hn
  push_cast at h4
  rw [h] at h1
  linarith [le_abs_self (Nat.fib (n+1) : ℝ)]

lemma part4 : Part4 := by
  intro n hn he
  suffices H : ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, pv x n = (Nat.fib (n+1) : ℝ) ↔ x = a ∨ x = -a by
    obtain ⟨a, ha, h⟩ := H
    have : {x : ℝ | (x : ℂ) ∈ rootsR n} = {a, -a} := by
      ext x; rw [Set.mem_ofPred_eq, mem_real, h]; simp
    rw [this, Set.ncard_pair (by linarith)]
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl | rfl : n = 2 ∨ n = 4 := by
      obtain ⟨k, rfl⟩ := he; omega
    · refine ⟨√3, by positivity, fun x => ?_⟩
      have h3 : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
      rw [← sq_eq_sq_iff_eq_or_eq_neg, h3]
      have : (Nat.fib (2+1) : ℝ) = 2 := by norm_num [Nat.fib_add_two]
      rw [this]; simp only [pv]
      constructor <;> intro h <;> linarith
    · refine ⟨2, by norm_num, fun x => ?_⟩
      have : (Nat.fib (4+1) : ℝ) = 5 := by norm_num [Nat.fib_add_two]
      rw [← sq_eq_sq_iff_eq_or_eq_neg, this]; simp only [pv]
      constructor
      · intro h
        have h1 : (x^2-4)*(x^2+1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · nlinarith [sq_nonneg x]
      · intro h
        linear_combination (x^2+1) * h
  · obtain ⟨a, ha, hf⟩ := exists_big n (by omega)
    have hs : ∀ y : ℝ, pv (-y) n = pv y n := fun y => by rw [pv_neg, he.neg_one_pow, one_mul]
    refine ⟨a, by linarith, fun x => ⟨fun h => ?_, ?_⟩⟩
    · have ho := real_out n h5 x h
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at ho
        exact Or.inl (big_unique n hn x a ho.le ha (by rw [hs, h, hf]))
      · rw [abs_of_nonpos h0] at ho
        right
        have := big_unique n hn (-x) a ho.le ha (by rw [neg_neg, h, hf])
        linarith
    · rintro (rfl | rfl)
      · rw [← hs, hf]
      · exact hf

lemma part5 : Part5 := by
  intro n hn ho
  suffices H : ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, pv x n = (Nat.fib (n+1) : ℝ) ↔ x = -a by
    obtain ⟨a, ha, h⟩ := H
    refine ⟨-a, by linarith, ?_⟩
    ext x; rw [Set.mem_ofPred_eq, mem_real, h]; simp
  have hs : ∀ y : ℝ, pv (-y) n = - pv y n := fun y => by rw [pv_neg, ho.neg_one_pow]; ring
  have fpos : (1:ℝ) ≤ (Nat.fib (n+1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < n+1)
  -- a root in `(-∞, -2]` once we know that there is none in `[-2, 2]`
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl | rfl : n = 1 ∨ n = 3 := by
      obtain ⟨k, rfl⟩ := ho; omega
    · refine ⟨1, by norm_num, fun x => ?_⟩
      simp only [pv]; norm_num
      constructor <;> intro h <;> linarith
    · have f3 : (Nat.fib (3+1) : ℝ) = 3 := by norm_num [Nat.fib_add_two]
      have e : ∀ x : ℝ, pv x 3 = -x^3 + 2*x := fun x => by simp only [pv]; ring
      have hc : ContinuousOn (fun x : ℝ => pv (-x) 3) (Set.Icc 1 2) := (pv_continuous 3).continuousOn
      obtain ⟨a, ha, hf⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hc
        (show (3:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num [e])
      simp only [e] at hf
      refine ⟨a, by linarith [ha.1], fun x => ?_⟩
      rw [f3, e]
      constructor
      · intro h
        have h1 : (x + a) * (x^2 - x*a + a^2 - 2) = 0 := by linear_combination hf - h
        rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · exfalso
          have h3 : a^2*4 ≤ 11 := by nlinarith [sq_nonneg (2*x - a)]
          have h4 : a * (a^2 - 2) = 3 := by linear_combination hf
          have h5 : a^2 - 2 ≤ 3/4 := by linarith
          have h6 : a ≤ 7/4 := by nlinarith [ha.1]
          nlinarith [ha.1]
      · rintro rfl; linear_combination hf
  · obtain ⟨a, ha, hf⟩ := exists_big n (by omega)
    refine ⟨a, by linarith, fun x => ⟨fun h => ?_, ?_⟩⟩
    · have ho := real_out n h5 x h
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at ho
        have := (pv_grow x ho.le n).1
        rw [hs, h] at this
        linarith
      · rw [abs_of_nonpos h0] at ho
        have := big_unique n hn (-x) a ho.le ha (by rw [neg_neg, h, hf])
        linarith
    · rintro rfl; exact hf

/-! ### The substitution `z = w + 1/w` -/

lemma pv_w (w : ℂ) (hw : w ≠ 0) : ∀ n : ℕ,
    pv (w + w⁻¹) n * (w - w⁻¹) = (-1) ^ n * (w ^ (n+1) - (w ^ (n+1))⁻¹)
  | 0 => by simp [pv]
  | 1 => by simp only [pv]; field_simp; ring
  | (n+2) => by
    have h1 := pv_w w hw (n+1)
    have h0 := pv_w w hw n
    have e : pv (w + w⁻¹) (n+2) * (w - w⁻¹) = -(w + w⁻¹) * (pv (w + w⁻¹) (n+1) * (w - w⁻¹))
        - pv (w + w⁻¹) n * (w - w⁻¹) := by simp only [pv]; ring
    rw [e, h1, h0]
    field_simp
    ring

/-- Fibonacci polynomials: `gp t m` is the `m`-th one at `t`. -/
def gp (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n+2) => t * gp t (n+1) + gp t n

lemma gp_w (r : ℝ) (hr : r ≠ 0) : ∀ m : ℕ,
    gp (r - r⁻¹) m * (r + r⁻¹) = r ^ m - (-1) ^ m * (r ^ m)⁻¹
  | 0 => by simp [gp]
  | 1 => by simp [gp]
  | (m+2) => by
    have h1 := gp_w r hr (m+1)
    have h0 := gp_w r hr m
    have e : gp (r - r⁻¹) (m+2) * (r + r⁻¹) = (r - r⁻¹) * (gp (r - r⁻¹) (m+1) * (r + r⁻¹))
        + gp (r - r⁻¹) m * (r + r⁻¹) := by simp only [gp]; ring
    rw [e, h1, h0]
    field_simp
    ring

lemma gp_ge (t : ℝ) (ht : 1 ≤ t) : ∀ m : ℕ, (Nat.fib m : ℝ) ≤ gp t m
  | 0 => by simp [gp]
  | 1 => by simp [gp]
  | (m+2) => by
    have h1 := gp_ge t ht (m+1)
    have h0 := gp_ge t ht m
    have p : (0:ℝ) ≤ Nat.fib (m+1) := by positivity
    rw [Nat.fib_add_two]; push_cast; simp only [gp]
    nlinarith

lemma gp_gt (t : ℝ) (ht : 1 < t) (m : ℕ) : (Nat.fib (m+2) : ℝ) < gp t (m+2) := by
  have h1 := gp_ge t ht.le (m+1)
  have h0 := gp_ge t ht.le m
  have p : (0:ℝ) < Nat.fib (m+1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  rw [Nat.fib_add_two]; push_cast; simp only [gp]
  nlinarith

lemma normSq_sub_inv (a : ℂ) (ha : a ≠ 0) :
    ‖a - a⁻¹‖ ^ 2 = (‖a‖ + ‖a‖⁻¹) ^ 2 - 4 * (a.re / ‖a‖) ^ 2 := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hs : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
  field_simp
  have : a.im ^ 2 = ‖a‖ ^ 2 - a.re ^ 2 := by linarith
  ring_nf
  simp only [this]
  ring

lemma re_div_sq_le (a : ℂ) (ha : a ≠ 0) : (a.re / ‖a‖) ^ 2 ≤ 1 := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [div_pow, div_le_one (by positivity)]
  exact sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm a)

lemma cos_odd (θ : ℝ) : ∀ k : ℕ, |Real.cos ((2*k+1) * θ)| ≤ (2*k+1) * |Real.cos θ|
  | 0 => by simp
  | (k+1) => by
    have ih := cos_odd θ k
    have e : (2*((k+1:ℕ):ℝ)+1) * θ = (2*k+1)*θ + 2*θ := by push_cast; ring
    rw [e, Real.cos_add, Real.sin_two_mul]
    have h1 : |Real.cos ((2*k+1)*θ) * Real.cos (2*θ)| ≤ |Real.cos ((2*k+1)*θ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |Real.sin ((2*k+1)*θ) * (2 * Real.sin θ * Real.cos θ)| ≤ 2 * |Real.cos θ| := by
      have h3 : |Real.sin ((2*k+1)*θ) * Real.sin θ| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
      have h4 : Real.sin ((2*k+1)*θ) * (2 * Real.sin θ * Real.cos θ)
          = 2 * ((Real.sin ((2*k+1)*θ) * Real.sin θ) * Real.cos θ) := by ring
      rw [h4, abs_mul, abs_mul _ (Real.cos θ), abs_two]
      nlinarith [abs_nonneg (Real.cos θ)]
    have h5 := abs_sub (Real.cos ((2*k+1)*θ) * Real.cos (2*θ))
      (Real.sin ((2*k+1)*θ) * (2 * Real.sin θ * Real.cos θ))
    push_cast
    linarith

lemma re_pow_div (w : ℂ) (hw : w ≠ 0) (m : ℕ) :
    (w ^ m).re / ‖w ^ m‖ = Real.cos (m * w.arg) := by
  have hn : ‖w‖ ^ m ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
  have h : w ^ m = ((‖w‖ ^ m : ℝ) : ℂ) * Complex.exp ((m * w.arg : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  rw [norm_pow]
  conv_lhs => rw [h]
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  field_simp

/-- Every `z` is `w + 1/w` with `|w| ≥ 1`. -/
lemma exists_w (z : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ 1 ≤ ‖w‖ ∧ z = w + w⁻¹ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^2 - 4) (n := 2) (by norm_num)
  have h1 : ((z + s)/2) * ((z - s)/2) = 1 := by linear_combination (-1/4) * hs
  have h0 : (z + s)/2 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h0' : (z - s)/2 ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hi : ((z + s)/2)⁻¹ = (z - s)/2 := inv_eq_of_mul_eq_one_right h1
  have hi' : ((z - s)/2)⁻¹ = (z + s)/2 := by rw [← hi, inv_inv]
  have hn : ‖(z + s)/2‖ * ‖(z - s)/2‖ = 1 := by rw [← norm_mul, h1, norm_one]
  rcases le_total 1 ‖(z + s)/2‖ with h | h
  · exact ⟨_, h0, h, by rw [hi]; ring⟩
  · refine ⟨_, h0', ?_, by rw [hi']; ring⟩
    by_contra h2
    push Not at h2
    nlinarith [norm_nonneg ((z + s)/2), norm_nonneg ((z - s)/2)]

/-- Outside the ellipse `|w| = φ` (that is, `|w| - 1/|w| > 1`), `|f_n| > F_{n+1}`, for `n ≠ 2`. -/
lemma outside (n : ℕ) (hn : 1 ≤ n) (hn2 : n ≠ 2) (w : ℂ) (hw : w ≠ 0) (ht : 1 < ‖w‖ - ‖w‖⁻¹) :
    pv (w + w⁻¹) n ≠ (Nat.fib (n+1) : ℂ) := by
  intro hz
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwm : w ^ (n+1) ≠ 0 := pow_ne_zero _ hw
  have h := congrArg (fun u : ℂ => ‖u‖ ^ 2) (pv_w w hw n)
  simp only [hz] at h
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow,
    normSq_sub_inv w hw, normSq_sub_inv _ hwm, norm_natCast] at h
  have hG := gp_w ‖w‖ hr.ne' (n+1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hgt := gp_gt _ ht m
  have hF : (0:ℝ) < Nat.fib (m+2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hB : 0 < ‖w‖ + ‖w‖⁻¹ := by positivity
  set G := gp (‖w‖ - ‖w‖⁻¹) (m+2) with hGdef
  set F : ℝ := (Nat.fib (m+2) : ℝ) with hFdef
  set B := ‖w‖ + ‖w‖⁻¹ with hBdef
  have hFG : F * B < G * B := mul_lt_mul_of_pos_right hgt hB
  have hFG2 : (F * B)^2 < (G * B)^2 := by
    have : 0 < F * B := by positivity
    nlinarith
  have hp : ‖w‖ ^ (m+2) ≠ 0 := by positivity
  rcases Nat.even_or_odd (m+2) with he | ho
  · rw [he.neg_one_pow, one_mul] at hG
    have hc := re_div_sq_le _ hwm
    rw [norm_pow] at h hc
    have hq : (‖w‖ ^ (m+2) + (‖w‖ ^ (m+2))⁻¹)^2 = (G*B)^2 + 4 := by
      rw [hG]; field_simp; ring
    change F ^ 2 * (B ^ 2 - 4 * (w.re / ‖w‖) ^ 2) = _ at h
    change _ = (‖w‖ ^ (m+2) + (‖w‖ ^ (m+2))⁻¹)^2 - 4 * ((w^(m+2)).re / ‖w‖^(m+2))^2 at h
    change ((w^(m+2)).re / ‖w‖^(m+2))^2 ≤ 1 at hc
    rw [hq] at h
    nlinarith [mul_nonneg (sq_nonneg F) (sq_nonneg (w.re / ‖w‖))]
  · rw [ho.neg_one_pow] at hG
    have hm : 5 ≤ m + 2 := by
      obtain ⟨k, hk⟩ := ho; omega
    have hFm : ((m+2 : ℕ):ℝ) ≤ F := by
      have : m + 2 ≤ Nat.fib (m+2) := fib_ge (m+1) (by omega)
      rw [hFdef]; exact Nat.cast_le.mpr this
    have hc := re_pow_div w hw (m+2)
    have hc1 := re_pow_div w hw 1
    rw [pow_one] at hc1
    change F ^ 2 * (B ^ 2 - 4 * (w.re / ‖w‖) ^ 2) =
      (‖w^(m+2)‖ + ‖w^(m+2)‖⁻¹)^2 - 4 * ((w^(m+2)).re / ‖w^(m+2)‖)^2 at h
    rw [hc, hc1, norm_pow] at h
    have hq : ‖w‖ ^ (m+2) + (‖w‖ ^ (m+2))⁻¹ = G*B := by rw [hG]; ring
    rw [hq] at h
    have hcos : |Real.cos (((m+2:ℕ):ℝ) * w.arg)| ≤ F * |Real.cos (((1:ℕ):ℝ) * w.arg)| := by
      obtain ⟨k, hk⟩ := ho
      have h1 := cos_odd w.arg k
      have h2 : ((m+2:ℕ):ℝ) = 2*k+1 := by rw [hk]; push_cast; ring
      rw [h2] at hFm ⊢
      rw [Nat.cast_one, one_mul]
      exact h1.trans (mul_le_mul_of_nonneg_right hFm (abs_nonneg _))
    have hsq : Real.cos (((m+2:ℕ):ℝ) * w.arg)^2 ≤ F^2 * Real.cos (((1:ℕ):ℝ) * w.arg)^2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hcos 2
      rwa [mul_pow, sq_abs, sq_abs] at this
    nlinarith

/-- `z = w + 1/w` in coordinates. -/
lemma coords (w : ℂ) (hw : w ≠ 0) :
    (w + w⁻¹).re = (w.re / ‖w‖) * (‖w‖ + ‖w‖⁻¹) ∧
    (w + w⁻¹).im = (w.im / ‖w‖) * (‖w‖ - ‖w‖⁻¹) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [Complex.add_re, Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
  constructor <;> field_simp
  ring

lemma im_div_sq_le (a : ℂ) (ha : a ≠ 0) : (a.im / ‖a‖) ^ 2 ≤ 1 := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [div_pow, div_le_one (by positivity)]
  exact sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_im_le_norm a)

lemma contained (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : z ∈ rootsR n) : z.im ^ 2 ≤ 1 ∧ z.re ^ 2 ≤ 5 := by
  rw [mem_rootsR] at hz
  by_cases h2 : n = 2
  · subst h2
    have f : ((Nat.fib (2+1) : ℕ) : ℂ) = 2 := by norm_num [Nat.fib_add_two]
    rw [f] at hz
    simp only [pv] at hz
    have h1 := congrArg Complex.re hz
    have h3 := congrArg Complex.im hz
    simp at h1 h3
    have h4 : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h | h
    · rw [h] at h1; nlinarith [sq_nonneg z.im]
    · rw [h] at h1 ⊢; constructor <;> nlinarith
  · obtain ⟨w, hw, h1, rfl⟩ := exists_w z
    have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have ht : ‖w‖ - ‖w‖⁻¹ ≤ 1 := by
      by_contra h
      exact outside n hn h2 w hw (not_le.mp h) hz
    have ht0 : 0 ≤ ‖w‖ - ‖w‖⁻¹ := by
      have := inv_le_one_of_one_le₀ h1
      linarith
    obtain ⟨c1, c2⟩ := coords w hw
    have hB : (‖w‖ + ‖w‖⁻¹)^2 = (‖w‖ - ‖w‖⁻¹)^2 + 4 := by field_simp; ring
    have hts : (‖w‖ - ‖w‖⁻¹)^2 ≤ 1 := by nlinarith
    rw [c1, c2, mul_pow, mul_pow]
    constructor
    · exact mul_le_one₀ (im_div_sq_le w hw) (sq_nonneg _) hts
    · nlinarith [re_div_sq_le w hw, sq_nonneg (‖w‖ + ‖w‖⁻¹)]

lemma part3 : Part3 := fun n hn z hz =>
  abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (contained n hn z hz).1)

lemma realPartBound : RealPartBound := fun n hn z hz =>
  abs_le.mp (Real.abs_le_sqrt (contained n hn z hz).2)

lemma not_part2 : ¬ Part2 := by
  intro h
  obtain ⟨n, hn, z, hz, hM⟩ := h (Real.sqrt 5)
  exact absurd (realPartBound n hn z hz).2 (not_le.mpr hM)

/-! ### The roots are distinct -/

/-- The zeros of `f_n` are real and lie in `[-2, 2]`. -/
lemma zeros_real (n : ℕ) (z : ℂ) (hz : pv z n = 0) : z.im = 0 ∧ |z.re| ≤ 2 := by
  obtain ⟨w, hw, h1, rfl⟩ := exists_w z
  have h := pv_w w hw n
  rw [hz, zero_mul] at h
  have h2 : w ^ (n+1) = (w ^ (n+1))⁻¹ := by
    rcases mul_eq_zero.mp h.symm with h3 | h3
    · exact absurd h3 (pow_ne_zero _ (by norm_num))
    · exact sub_eq_zero.mp h3
  have h3 : ‖w‖ ^ (n+1) = 1 := by
    have h4 := congrArg norm h2
    rw [norm_inv, norm_pow] at h4
    have h5 : 1 ≤ ‖w‖ ^ (n+1) := one_le_pow₀ h1
    have h6 := inv_le_one_of_one_le₀ h5
    linarith
  have h4 : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h3
  obtain ⟨c1, c2⟩ := coords w hw
  rw [c1, c2, h4]
  have := Complex.abs_re_le_norm w
  rw [h4] at this
  constructor
  · norm_num
  · norm_num [abs_mul]; linarith

open Polynomial in
lemma pv_eval (n : ℕ) (z : ℂ) : (pv (X : ℂ[X]) n).eval z = pv z n := by
  have := pv_map (Polynomial.evalRingHom z) X n
  simpa using this

open Polynomial in
lemma pv_monic : ∀ n : ℕ, (pv (-X : ℂ[X]) n).Monic ∧ (pv (-X : ℂ[X]) n).natDegree = n
  | 0 => by simp [pv]
  | 1 => by simp [pv, monic_X]
  | (n+2) => by
    obtain ⟨m1, d1⟩ := pv_monic (n+1)
    obtain ⟨m0, d0⟩ := pv_monic n
    have e : pv (-X : ℂ[X]) (n+2) = X * pv (-X : ℂ[X]) (n+1) - pv (-X : ℂ[X]) n := by simp [pv]
    have m2 : (X * pv (-X : ℂ[X]) (n+1)).Monic := monic_X.mul m1
    have d2 : (X * pv (-X : ℂ[X]) (n+1)).natDegree = n+2 := by
      rw [monic_X.natDegree_mul m1, natDegree_X, d1]; ring
    have hlt : (pv (-X : ℂ[X]) n).natDegree < (X * pv (-X : ℂ[X]) (n+1)).natDegree := by
      rw [d0, d2]; omega
    rw [e]
    exact ⟨m2.sub_of_left (degree_lt_degree hlt), by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, d2]⟩

open Polynomial in
lemma pv_natDegree (n : ℕ) : (pv (X : ℂ[X]) n).natDegree = n := by
  have h := (pv_monic n).2
  rw [pv_neg] at h
  rcases neg_one_pow_eq_or ℂ[X] n with h1 | h1 <;> rw [h1] at h <;> simpa using h

open Polynomial in
lemma deriv_ne (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : pv z n = (Nat.fib (n+1) : ℂ)) :
    (derivative (pv (X : ℂ[X]) n)).eval z ≠ 0 := by
  intro hd
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · interval_cases n
    · simp [pv] at hd
    · have f : ((Nat.fib (2+1) : ℕ) : ℂ) = 2 := by norm_num [Nat.fib_add_two]
      rw [f] at hz
      simp [pv] at hd hz
      rw [hd] at hz; norm_num at hz
    · have f : ((Nat.fib (3+1) : ℕ) : ℂ) = 3 := by norm_num [Nat.fib_add_two]
      rw [f] at hz
      simp [pv] at hd hz
      have h0 : z = 9/4 := by linear_combination (3/4) * hz - (z/4) * hd
      rw [h0] at hz; norm_num at hz
    · have f : ((Nat.fib (4+1) : ℕ) : ℂ) = 5 := by norm_num [Nat.fib_add_two]
      rw [f] at hz
      simp [pv] at hd hz
      have h0 : z * (2*z^2 - 3) = 0 := by linear_combination (1/2) * hd
      rcases mul_eq_zero.mp h0 with h | h
      · rw [h] at hz; norm_num at hz
      · have : (25:ℂ) = 0 := by linear_combination (2*z^2-3) * h - 4*hz
        norm_num at this
  · have hdeg : 0 < (pv (X : ℂ[X]) n).degree := by
      rw [← natDegree_pos_iff_degree_pos, pv_natDegree]; omega
    have hd0 : derivative (pv (X : ℂ[X]) n) ≠ 0 := by
      intro h
      have := derivative_eq_zero.mp h
      rw [pv_natDegree] at this; omega
    have hmem : z ∈ (derivative (pv (X : ℂ[X]) n)).rootSet ℂ := by
      rw [mem_rootSet]; exact ⟨hd0, by simpa using hd⟩
    have hc := rootSet_derivative_subset_convexHull_rootSet hdeg hmem
    have hconv : Convex ℝ {u : ℂ | u.im = 0 ∧ |u.re| ≤ 2} := by
      intro u hu v hv a b ha hb hab
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      rw [abs_le] at hu2 hv2
      refine ⟨by simp [hu1, hv1], ?_⟩
      rw [abs_le]
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      constructor <;> nlinarith
    have hsub : (pv (X : ℂ[X]) n).rootSet ℂ ⊆ {u : ℂ | u.im = 0 ∧ |u.re| ≤ 2} := by
      intro u hu
      rw [mem_rootSet] at hu
      apply zeros_real n u
      rw [← pv_eval]; simpa using hu.2
    obtain ⟨h1, h2⟩ := convexHull_min hsub hconv hc
    have hx : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h1]
    have h3 : (z.re : ℂ) ∈ rootsR n := by rw [mem_rootsR, ← hx]; exact hz
    rw [mem_real] at h3
    exact absurd (real_out n h5 _ h3) (not_lt.mpr h2)

open Polynomial in
lemma distinctRoots : DistinctRoots := by
  intro n hn
  set Q : ℂ[X] := pv (X : ℂ[X]) n - C (Nat.fib (n+1) : ℂ) with hQ
  have hdeg : Q.natDegree = n := by rw [hQ, natDegree_sub_C, pv_natDegree]
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  have hnd : Q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra h
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hQ0).mp (not_le.mp h)
    rw [IsRoot.def, hQ, eval_sub, eval_C, pv_eval, sub_eq_zero] at h1
    rw [IsRoot.def, hQ, derivative_sub, derivative_C, sub_zero] at h2
    exact deriv_ne n hn z h1 h2
  have hset : rootsR n = (Q.roots.toFinset : Set ℂ) := by
    ext z
    rw [mem_rootsR, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, hQ,
      eval_sub, eval_C, pv_eval, sub_eq_zero]
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd,
    IsAlgClosed.card_roots_eq_natDegree, hdeg]

/-! ### Part (1) fails for `n = 8` -/

lemma pv8 (z : ℂ) : z ∈ rootsR 8 ↔
    (z^2 + 1) * ((z^2)^3 - 8 * (z^2)^2 + 23 * z^2 - 33) = 0 := by
  rw [mem_rootsR]
  have f : ((Nat.fib (8+1) : ℕ) : ℂ) = 34 := by norm_num [Nat.fib_add_two]
  rw [f]; simp only [pv]
  constructor <;> intro h <;> linear_combination h

lemma not_part1 : ¬ Part1 := by
  intro hall
  obtain ⟨S, ⟨A, B, C, D, E, F, hd, -, rfl⟩, hS⟩ := hall 8 (by norm_num)
  -- a real root `s` of the cubic, `4 < s < 5`
  have hc : ContinuousOn (fun s : ℝ => s^3 - 8*s^2 + 23*s - 33) (Set.Icc 4 5) := by fun_prop
  obtain ⟨s, hs, hP⟩ := intermediate_value_Icc (by norm_num : (4:ℝ) ≤ 5) hc
    (show (0:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  simp only at hP
  obtain ⟨hs4, hs5⟩ := hs
  have hP' : (s:ℂ)^3 - 8*s^2 + 23*s - 33 = 0 := by exact_mod_cast hP
  -- the real roots
  have ha : √s ^ 2 = s := Real.sq_sqrt (by linarith)
  have hap : 0 < √s := Real.sqrt_pos.mpr (by linarith)
  have ha' : ((√s : ℝ) : ℂ)^2 = s := by exact_mod_cast ha
  have r1 := hS ((pv8 ((√s : ℝ) : ℂ)).mpr (by rw [ha']; linear_combination (s+1:ℂ) * hP'))
  have r2 := hS ((pv8 (-((√s : ℝ) : ℂ))).mpr (by rw [neg_sq, ha']; linear_combination (s+1:ℂ) * hP'))
  have r3 := hS ((pv8 Complex.I).mpr (by simp))
  have r4 := hS ((pv8 (-Complex.I)).mpr (by simp))
  simp at r1 r2 r3 r4
  have hD : D = 0 := by
    have : D * √s = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  have hE : E = 0 := by linarith
  subst hD; subst hE
  rw [ha] at r1
  -- the non-real roots
  have hdisc : 0 < (s^2 - 8*s + 23) - ((8 - s)/2)^2 := by nlinarith [sq_nonneg (3*s - 8)]
  set d := √((s^2 - 8*s + 23) - ((8 - s)/2)^2) with hdd
  have hd2 : d^2 = (s^2 - 8*s + 23) - ((8 - s)/2)^2 := Real.sq_sqrt hdisc.le
  have hdp : 0 < d := Real.sqrt_pos.mpr hdisc
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (⟨(8 - s)/2, d⟩ : ℂ) (n := 2) (by norm_num)
  have l1 := congrArg Complex.re hl
  have l2 := congrArg Complex.im hl
  simp [pow_two] at l1 l2
  set x := l.re
  set y := l.im
  have hroot : ∀ x' y' : ℝ, x'*x' - y'*y' = (8-s)/2 → (2*x'*y')^2 = d^2 → (⟨x', y'⟩ : ℂ) ∈ rootsR 8 := by
    intro x' y' h1 h2
    rw [pv8]
    have e : (⟨x', y'⟩ : ℂ)^2 = ((8 - s)/2 : ℂ) + (2*x'*y' : ℝ) * Complex.I := by
      apply Complex.ext
      · simp [pow_two]
        have : ((8 - (s:ℂ))/2).re = (8-s)/2 := by
          rw [show (8 - (s:ℂ))/2 = (((8-s)/2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
        linarith
      · simp [pow_two]
        have : ((8 - (s:ℂ))/2).im = 0 := by
          rw [show (8 - (s:ℂ))/2 = (((8-s)/2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
        ring
    have h3 : ((2*x'*y' : ℝ) : ℂ)^2 = (s^2 - 8*s + 23) - ((8 - s)/2)^2 := by
      rw [hd2] at h2; exact_mod_cast h2
    set u : ℂ := ((2*x'*y' : ℝ) : ℂ)
    set Z : ℂ := (⟨x', y'⟩ : ℂ)^2
    have h4 : Z^2 - (8 - s) * Z + (s^2 - 8*s + 23) = 0 := by
      rw [e]; linear_combination u^2 * Complex.I_sq - h3
    linear_combination (Z+1) * (Z - s) * h4 + (Z+1) * hP'
  have hxy : (2*x*y)^2 = d^2 := by rw [show 2*x*y = d by linarith]
  have q1 := hS (hroot x y (by linarith) hxy)
  have q2 := hS (hroot (-x) y (by linarith) (by rw [← hxy]; ring))
  simp at q1 q2
  have hx0 : x * y ≠ 0 := by intro h; nlinarith
  have hB : B = 0 := by
    have : B * (x * y) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hx0
  subst hB
  have hC : C = A * s := by linarith
  have hF : F = -(A * s) := by linarith
  have hA : A ≠ 0 := by rintro rfl; norm_num at hd
  have key : x^2 + s*y^2 = s := by
    have : A * (x^2 + s*y^2 - s) = 0 := by rw [hC, hF] at q1; linear_combination q1
    have := (mul_eq_zero.mp this).resolve_left hA
    linarith
  -- elimination
  have hY : (1+s) * y^2 = 3*s/2 - 4 := by linear_combination key - l1
  have hq : (2*y^2 + 4 - s/2)^2 = s^2 - 8*s + 23 := by
    have h1 : x^2 = y^2 + 4 - s/2 := by linear_combination l1
    have h2 : 4*x^2*y^2 = (s^2 - 8*s + 23) - ((8 - s)/2)^2 := by rw [← hd2, ← hxy]; ring
    rw [h1] at h2
    linear_combination h2
  have hM : (1+s)*(2*y^2 + 4 - s/2) = (3*s-8) + (4 - s/2)*(1+s) := by linear_combination 2*hY
  have hh : -3*s^4 - 2*s^3 + 153*s^2 - 360*s - 28 = 0 := by
    have h1 : ((3*s-8) + (4 - s/2)*(1+s))^2 = (1+s)^2 * (s^2 - 8*s + 23) := by
      rw [← hM, mul_pow, hq]
    linear_combination 4*h1
  have : (18480089:ℝ) = 0 := by
    linear_combination (155403*s^3 + 790164*s^2 - 4449635*s - 871109) * hP
      + (51801*s^2 - 185554*s + 366661) * hh
  norm_num at this

/-- Conjecture 1.1 of arXiv:2510.02008 resolved: (1), (2) false; (3), (4), (5), the bound of
Section 2 and the distinctness of the roots true. -/
theorem solution : Statement :=
  ⟨not_part1, not_part2, part3, part4, part5, realPartBound, distinctRoots⟩

end Swarm
