import Mathlib

namespace Swarm

open Polynomial Matrix

/-! ### Part 1: unimodality -/

/-- Coefficient of a real polynomial, extended by zero to integer indices. -/
noncomputable def cz (P : ℝ[X]) (k : ℤ) : ℝ := if 0 ≤ k then P.coeff k.toNat else 0

lemma cz_nat (P : ℝ[X]) (n : ℕ) : cz P n = P.coeff n := by simp [cz]
lemma cz_neg (P : ℝ[X]) {k : ℤ} (h : k < 0) : cz P k = 0 := by simp [cz, h]
lemma cz_add (P Q : ℝ[X]) (k : ℤ) : cz (P + Q) k = cz P k + cz Q k := by
  unfold cz; split_ifs <;> simp
lemma cz_sub (P Q : ℝ[X]) (k : ℤ) : cz (P - Q) k = cz P k - cz Q k := by
  unfold cz; split_ifs <;> simp
lemma cz_C_mul (r : ℝ) (P : ℝ[X]) (k : ℤ) : cz (C r * P) k = r * cz P k := by
  unfold cz; split_ifs <;> simp
lemma cz_zero (k : ℤ) : cz 0 k = 0 := by simp [cz]
lemma cz_X_mul (P : ℝ[X]) (k : ℤ) : cz (X * P) k = cz P (k - 1) := by
  rcases lt_trichotomy k 0 with h | h | h
  · rw [cz_neg _ h, cz_neg _ (by omega)]
  · subst h; rw [cz_neg P (show (0 : ℤ) - 1 < 0 by norm_num)]; simp [cz]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨(k - 1).toNat, by omega⟩
    have : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [show (n : ℤ) + 1 - 1 = n by ring, this, cz_nat, cz_nat, coeff_X_mul]
lemma cz_X_pow_mul (P : ℝ[X]) (n : ℕ) (k : ℤ) : cz (X ^ n * P) k = cz P (k - n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, cz_X_mul, ih]; congr 1; push_cast; ring
lemma cz_one (k : ℤ) : cz 1 k = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with h | h | h
  · rw [cz_neg _ h, ite_eq_right (by omega)]
  · subst h; simp [cz]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    rw [cz_nat, ite_eq_right (by omega), coeff_one, ite_eq_right (by omega)]
lemma cz_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℤ) :
    cz (∑ i ∈ s, f i) k = ∑ i ∈ s, cz (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cz_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cz_add, ih]

/-- `P` is palindromic with respect to degree `N` (and supported in `[0,N]`). -/
def Sym (N : ℤ) (P : ℝ[X]) : Prop := ∀ k : ℤ, cz P (N - k) = cz P k

lemma Sym.zero_of_gt {N : ℤ} {P : ℝ[X]} (h : Sym N P) {k : ℤ} (hk : N < k) : cz P k = 0 := by
  rw [← h k, cz_neg _ (by omega)]

lemma Sym.natDegree_le {N : ℕ} {P : ℝ[X]} (h : Sym N P) : P.natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [← cz_nat]; exact h.zero_of_gt (by exact_mod_cast hn)

lemma cz_mul (a Q : ℝ[X]) (n : ℕ) (hQ : Q.natDegree < n) (k : ℤ) :
    cz (a * Q) k = ∑ j ∈ Finset.range n, cz Q j * cz a (k - j) := by
  conv_lhs => rw [as_sum_range' Q n hQ, Finset.mul_sum, cz_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← C_mul_X_pow_eq_monomial, show a * (C (Q.coeff j) * X ^ j) = C (Q.coeff j) * (X ^ j * a) by ring,
    cz_C_mul, cz_X_pow_mul, cz_nat]

/-- Palindromic and strictly increasing up to the middle. -/
structure Peaked (N : ℕ) (a : ℝ[X]) : Prop where
  sym : Sym N a
  lt : ∀ k : ℤ, 0 ≤ k → 2 * k ≤ N → cz a (k - 1) < cz a k

/-- Palindromic, weakly increasing up to the middle, positive constant term. -/
structure Weak (M : ℕ) (b : ℝ[X]) : Prop where
  sym : Sym M b
  le : ∀ k : ℤ, 2 * k ≤ M → cz b (k - 1) ≤ cz b k
  pos : 0 < cz b 0

lemma Peaked.weak {N : ℕ} {a : ℝ[X]} (h : Peaked N a) : Weak N a where
  sym := h.sym
  le := fun k hk => by
    rcases lt_or_ge k 0 with h0 | h0
    · rw [cz_neg _ h0, cz_neg _ (by omega)]
    · exact (h.lt k h0 hk).le
  pos := by
    have := h.lt 0 le_rfl (by omega)
    rwa [cz_neg _ (by omega)] at this

lemma Weak.mono_left {N : ℕ} {a : ℝ[X]} (h : Weak N a) (x : ℤ) (n : ℕ) (hy : 2 * (x + n) ≤ N) :
    cz a x ≤ cz a (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ih (by push_cast at hy; omega)).trans ?_
    have := h.le (x + (n + 1 : ℕ)) hy
    rwa [show x + ((n + 1 : ℕ) : ℤ) - 1 = x + n by push_cast; ring] at this

lemma Weak.mono_left' {N : ℕ} {a : ℝ[X]} (h : Weak N a) {x y : ℤ} (hxy : x ≤ y) (hy : 2 * y ≤ N) :
    cz a x ≤ cz a y := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = x + n := ⟨(y - x).toNat, by omega⟩
  exact h.mono_left x n hy

/-- The coefficient closer to the centre is the larger one. -/
lemma Weak.mono {N : ℕ} {a : ℝ[X]} (h : Weak N a) {x y : ℤ} (hxy : x ≤ y) (hs : x + y ≤ N) :
    cz a x ≤ cz a y := by
  rcases le_or_gt (2 * y) N with hy | hy
  · exact h.mono_left' hxy hy
  · rw [← h.sym y]; exact h.mono_left' (by omega) (by omega)

/-- A product of a peaked and a weakly unimodal palindromic polynomial is peaked. -/
lemma Peaked.mul {N M : ℕ} {a b : ℝ[X]} (ha : Peaked N a) (hb : Weak M b) (hMN : M ≤ N) :
    Peaked (N + M) (a * b) := by
  have hbd := hb.sym.natDegree_le
  constructor
  · intro k
    rw [cz_mul a b (M + 1) (by omega), cz_mul a b (M + 1) (by omega), ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ M := by simpa [Nat.lt_succ_iff] using hj
    have e : ((M + 1 - 1 - j : ℕ) : ℤ) = M - j := by omega
    rw [e, hb.sym j, ← ha.sym (k - j)]
    congr 2; push_cast; ring
  · intro k hk0 hk
    have hk' : 2 * k ≤ N + M := by exact_mod_cast hk
    set e : ℤ → ℝ := fun j => cz b j - cz b (j - 1) with he
    have hdeg : (b - X * b).natDegree < M + 2 := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
      have : (X * b).natDegree ≤ 1 + M := natDegree_mul_le.trans (by
        gcongr; exact natDegree_X_le)
      omega
    have h1 : cz (a * b) k - cz (a * b) (k - 1) =
        ∑ j ∈ Finset.range (M + 2), e j * cz a (k - j) := by
      rw [← cz_X_mul, ← cz_sub, show a * b - X * (a * b) = a * (b - X * b) by ring,
        cz_mul _ _ _ hdeg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cz_sub, cz_X_mul]
    have h2 : cz (a * b) k - cz (a * b) (k - 1) =
        ∑ j ∈ Finset.range (M + 2), - (e j * cz a (k - (M + 1 - j))) := by
      rw [h1, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ M + 1 := by have := Finset.mem_range.1 hj; omega
      have e1 : ((M + 2 - 1 - j : ℕ) : ℤ) = M + 1 - j := by omega
      rw [e1]
      have : e (M + 1 - j) = - e j := by
        simp only [he]
        rw [← hb.sym (M + 1 - j), ← hb.sym (M + 1 - j - 1)]
        rw [show (M : ℤ) - (M + 1 - j) = j - 1 by ring, show (M : ℤ) - (M + 1 - j - 1) = j by ring]
        ring
      rw [this]; ring
    have h3 : 2 * (cz (a * b) k - cz (a * b) (k - 1)) =
        ∑ j ∈ Finset.range (M + 2), e j * (cz a (k - j) - cz a (k - (M + 1 - j))) := by
      rw [two_mul]; nth_rw 1 [h1]; rw [h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 : 0 < ∑ j ∈ Finset.range (M + 2), e j * (cz a (k - j) - cz a (k - (M + 1 - j))) := by
      refine Finset.sum_pos' (fun j hj => ?_) ⟨0, by simp, ?_⟩
      · have hj' : j ≤ M + 1 := by have := Finset.mem_range.1 hj; omega
        rcases le_or_gt (2 * (j : ℤ)) (M + 1) with h | h
        · refine mul_nonneg ?_ ?_
          · simp only [he]
            exact sub_nonneg.2 (hb.mono (by omega) (by omega))
          · exact sub_nonneg.2 (ha.weak.mono (by omega) (by omega))
        · refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
          · simp only [he]
            rw [← hb.sym j, ← hb.sym (j - 1)]
            exact sub_nonpos.2 (hb.mono (by omega) (by omega))
          · exact sub_nonpos.2 (ha.weak.mono (by omega) (by omega))
      · have p1 : 0 < e 0 := by
          simp only [he]; rw [cz_neg b (show (0 : ℤ) - 1 < 0 by omega)]; simpa using hb.pos
        refine mul_pos (by simpa using p1) (sub_pos.2 ?_)
        simp only [Nat.cast_zero, sub_zero]
        rcases le_or_gt (2 * k) N with h | h
        · exact lt_of_le_of_lt (ha.weak.mono (y := k - 1) (by omega) (by omega)) (ha.lt k hk0 h)
        · rw [← ha.sym k]
          exact lt_of_le_of_lt (ha.weak.mono (y := N - k - 1) (by omega) (by omega))
            (ha.lt (N - k) (by omega) (by omega))
    linarith

/-- `A_q^{(c)}(y) = ∏_{ω^q=1, ω≠1} (y² + (c - ω - ω⁻¹) y + 1)`, given by its recurrence. -/
noncomputable def A (c : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | (n + 2) => (X ^ 2 + C c * X + 1) * A c (n + 1) - X ^ 2 * A c n + 2 * X ^ (n + 1)

lemma cz_A (c : ℝ) (n : ℕ) (k : ℤ) : cz (A c (n + 2)) k =
    cz (A c (n + 1)) (k - 2) + c * cz (A c (n + 1)) (k - 1) + cz (A c (n + 1)) k
      - cz (A c n) (k - 2) + 2 * (if k = n + 1 then 1 else 0) := by
  have : A c (n + 2) = X ^ 2 * A c (n + 1) + C c * (X * A c (n + 1)) + A c (n + 1)
      - X ^ 2 * A c n + C 2 * (X ^ (n + 1) * 1) := by
    rw [A]; simp only [map_ofNat]; ring
  rw [this, cz_add, cz_sub, cz_add, cz_add, cz_C_mul, cz_C_mul, cz_X_mul, cz_X_pow_mul, cz_X_pow_mul,
    cz_X_pow_mul, cz_one]
  congr 3
  simp only [eq_iff_iff]; push_cast; omega

lemma A_sym (c : ℝ) (n : ℕ) : Sym (2 * n) (A c (n + 1)) ∧ Sym (2 * n - 2) (A c n) := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩
    · simp only [A, cz_one]; congr 1; simp
    · simp [A, cz_zero]
  | succ n ih =>
    refine ⟨fun k => ?_, ?_⟩
    · have h1 := ih.1
      have h2 := ih.2
      rw [cz_A, cz_A]
      rw [← h1 (k - 2), ← h1 (k - 1), ← h1 k, ← h2 (k - 2)]
      push_cast
      rw [show (2 * ((n : ℤ) + 1) - k - 2) = 2 * n - k by ring,
        show (2 * ((n : ℤ) + 1) - k - 1) = 2 * n - (k - 1) by ring,
        show (2 * ((n : ℤ) + 1) - k) = 2 * n - (k - 2) by ring,
        show (2 * (n : ℤ) - 2 - (k - 2)) = 2 * n - k by ring]
      have : (2 * (n : ℤ) - (k - 2) = n + 1) = (k = n + 1) := by
        simp only [eq_iff_iff]; omega
      simp only [this]
      have h3 : cz (A c n) (2 * n - k) = cz (A c n) (k - 2) := by
        rw [← h2 (k - 2)]; congr 1; ring
      rw [h3]
      ring
    · have := ih.1
      push_cast
      rwa [show 2 * ((n : ℤ) + 1) - 2 = 2 * n by ring]

lemma sq_centre {N : ℕ} {w : ℝ[X]} (h : Sym N w) (h0 : cz w 0 ≠ 0) :
    cz (w * w) (N - 1) < cz (w * w) N := by
  have hs : ∀ i ≤ N, w.coeff (N - i) = w.coeff i := fun i hi => by
    have := h i
    rwa [show (N : ℤ) - i = ((N - i : ℕ) : ℤ) by omega, cz_nat, cz_nat] at this
  have h0' : 0 < w.coeff 0 ^ 2 := by
    have : w.coeff 0 ≠ 0 := by rw [← cz_nat]; exact_mod_cast h0
    positivity
  have e1 : cz (w * w) N = ∑ i ∈ Finset.range (N + 1), w.coeff i ^ 2 := by
    rw [cz_nat, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only
    rw [hs i (by have := Finset.mem_range.1 hi; omega)]; ring
  rw [e1]
  rcases N with _ | M
  · rw [cz_neg _ (by simp)]; simpa using h0'
  · have e2 : cz (w * w) ((M + 1 : ℕ) - 1) =
        ∑ i ∈ Finset.range (M + 1), w.coeff i * w.coeff (i + 1) := by
      rw [show ((M + 1 : ℕ) : ℤ) - 1 = (M : ℕ) by push_cast; ring, cz_nat, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      simp only
      rw [← hs (i + 1) (by omega)]; congr 2; omega
    rw [e2]
    have a1 := Finset.sum_range_succ (fun i => w.coeff i ^ 2) (M + 1)
    have a2 := Finset.sum_range_succ' (fun i => w.coeff i ^ 2) (M + 1)
    have a3 : 0 ≤ ∑ i ∈ Finset.range (M + 1), (w.coeff i - w.coeff (i + 1)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have a4 : ∑ i ∈ Finset.range (M + 1), (w.coeff i - w.coeff (i + 1)) ^ 2 =
        ∑ i ∈ Finset.range (M + 1), w.coeff i ^ 2 + ∑ i ∈ Finset.range (M + 1), w.coeff (i + 1) ^ 2
        - 2 * ∑ i ∈ Finset.range (M + 1), w.coeff i * w.coeff (i + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    nlinarith [sq_nonneg (w.coeff (M + 1))]

/-- Chebyshev-like sequence with `A_{2m+2} = (y²+(c+2)y+1) u_m²`. -/
noncomputable def u (c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X ^ 2 + C c * X + 1
  | (n + 2) => (X ^ 2 + C c * X + 1) * u c (n + 1) - X ^ 2 * u c n

lemma cz_u (c : ℝ) (n : ℕ) (k : ℤ) : cz (u c (n + 2)) k =
    cz (u c (n + 1)) (k - 2) + c * cz (u c (n + 1)) (k - 1) + cz (u c (n + 1)) k
      - cz (u c n) (k - 2) := by
  have : u c (n + 2) = X ^ 2 * u c (n + 1) + C c * (X * u c (n + 1)) + u c (n + 1)
      - X ^ 2 * u c n := by
    rw [u]; ring
  rw [this, cz_sub, cz_add, cz_add, cz_C_mul, cz_X_mul, cz_X_pow_mul, cz_X_pow_mul]
  rfl

lemma u_sym (c : ℝ) (n : ℕ) : (Sym (2 * n) (u c n) ∧ cz (u c n) 0 = 1) ∧
    (Sym (2 * n + 2) (u c (n + 1)) ∧ cz (u c (n + 1)) 0 = 1) := by
  induction n with
  | zero =>
    refine ⟨⟨fun k => ?_, ?_⟩, ⟨fun k => ?_, ?_⟩⟩
    · simp only [u, cz_one]; congr 1; simp
    · simp [u, cz_one]
    · have : u c (0 + 1) = X ^ 2 * 1 + C c * (X * 1) + 1 := by simp [u]
      rw [this]
      simp only [cz_add, cz_C_mul, cz_X_mul, cz_X_pow_mul, cz_one]
      have e1 : ((2 * ((0 : ℕ) : ℤ) + 2 - k - (2 : ℕ) = 0)) = (k = 0) := by
        simp only [eq_iff_iff]; push_cast; omega
      have e2 : ((2 * ((0 : ℕ) : ℤ) + 2 - k - 1 = 0)) = (k - 1 = 0) := by
        simp only [eq_iff_iff]; push_cast; omega
      have e3 : ((2 * ((0 : ℕ) : ℤ) + 2 - k = 0)) = (k - (2 : ℕ) = 0) := by
        simp only [eq_iff_iff]; push_cast; omega
      simp only [e1, e2, e3]; ring
    · have : u c (0 + 1) = X ^ 2 * 1 + C c * (X * 1) + 1 := by simp [u]
      rw [this]
      simp only [cz_add, cz_C_mul, cz_X_mul, cz_X_pow_mul, cz_one]
      norm_num
  | succ n ih =>
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := ih
    refine ⟨⟨?_, h2'⟩, ⟨fun k => ?_, ?_⟩⟩
    · push_cast; rwa [show 2 * ((n : ℤ) + 1) = 2 * n + 2 by ring]
    · rw [cz_u, cz_u, ← h2 (k - 2), ← h2 (k - 1), ← h2 k]
      have h3 : cz (u c n) (2 * n + 2 - k) = cz (u c n) (k - 2) := by
        rw [← h1 (k - 2)]; congr 1; ring
      push_cast
      rw [show (2 * ((n : ℤ) + 1) + 2 - k - 2) = 2 * n + 2 - k by ring,
        show (2 * ((n : ℤ) + 1) + 2 - k - 1) = 2 * n + 2 - (k - 1) by ring,
        show (2 * ((n : ℤ) + 1) + 2 - k) = 2 * n + 2 - (k - 2) by ring, h3]
      ring
    · rw [cz_u, h2', cz_neg _ (by norm_num), cz_neg _ (by norm_num), cz_neg _ (by norm_num)]; ring

lemma u_inv (c : ℝ) (m : ℕ) : u c (m + 1) ^ 2 + X ^ 2 * u c m ^ 2
    - (X ^ 2 + C c * X + 1) * u c (m + 1) * u c m = X ^ (2 * m + 2) := by
  induction m with
  | zero => simp only [u]; ring
  | succ n ih =>
    have : u c (n + 1 + 1) = (X ^ 2 + C c * X + 1) * u c (n + 1) - X ^ 2 * u c n := by rw [u]
    rw [this, show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, pow_add, ← ih]; ring

lemma A_sq (c : ℝ) (m : ℕ) :
    A c (2 * m + 2) = (X ^ 2 + C c * X + 1 + 2 * X) * u c m ^ 2 ∧
    A c (2 * m + 3) = (u c (m + 1) + X * u c m) ^ 2 := by
  induction m with
  | zero =>
    constructor
    · simp only [A, u]; ring
    · simp only [A, u]; ring
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hi := u_inv c n
    have h3 : A c (2 * (n + 1) + 2) =
        (X ^ 2 + C c * X + 1 + 2 * X) * u c (n + 1) ^ 2 := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, A, show 2 * n + 2 + 1 = 2 * n + 3 by ring,
        h2, h1]
      linear_combination (-2 * X) * hi
    refine ⟨h3, ?_⟩
    have : u c (n + 1 + 1) = (X ^ 2 + C c * X + 1) * u c (n + 1) - X ^ 2 * u c n := by rw [u]
    rw [show 2 * (n + 1) + 3 = (2 * n + 3) + 2 by ring, A,
      show 2 * n + 3 + 1 = 2 * (n + 1) + 2 by ring, h3, h2, this]
    linear_combination (-2 * X ^ 2) * hi

/-- The central coefficient of `A_q` is strictly larger than its neighbour. -/
lemma A_centre (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    cz (A c (n + 1)) (n - 1) < cz (A c (n + 1)) n := by
  rcases n with _ | n
  · simp [A, cz_one]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- index 2m+2
    obtain ⟨⟨h1, h1'⟩, -⟩ := u_sym c m
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, (A_sq c m).1]
    have hv : Sym ((2 * m + 1 : ℕ) : ℤ) (X * u c m + u c m) := fun k => by
      rw [cz_add, cz_add, cz_X_mul, cz_X_mul, ← h1 (k - 1), ← h1 k, add_comm]
      push_cast; congr 2 <;> ring
    have hv0 : cz (X * u c m + u c m) 0 ≠ 0 := by
      rw [cz_add, cz_X_mul, h1', cz_neg _ (by norm_num)]; norm_num
    have k1 := sq_centre hv hv0
    have h1n : Sym ((2 * m : ℕ) : ℤ) (u c m) := by push_cast; exact h1
    have k2 := sq_centre h1n (by rw [h1']; norm_num)
    have : (X ^ 2 + C c * X + 1 + 2 * X) * u c m ^ 2 =
      (X * u c m + u c m) * (X * u c m + u c m) + C c * (X * (u c m * u c m)) := by ring
    rw [this, cz_add, cz_add, cz_C_mul, cz_C_mul, cz_X_mul, cz_X_mul]
    have k3 := mul_le_mul_of_nonneg_left k2.le hc
    push_cast at k1 k3 ⊢
    rw [show (2 * (m : ℤ) + 1 - 1) = 2 * m by ring] at *
    linarith
  · obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := u_sym c m
    rw [show 2 * m + 1 + 1 + 1 = 2 * m + 3 by ring, (A_sq c m).2, sq]
    have hv : Sym ((2 * m + 1 + 1 : ℕ) : ℤ) (u c (m + 1) + X * u c m) := fun k => by
      rw [cz_add, cz_add, cz_X_mul, cz_X_mul, ← h1 (k - 1), ← h2 k]
      push_cast; congr 2; ring
    refine sq_centre hv ?_
    rw [cz_add, cz_X_mul, h2', cz_neg _ (by norm_num)]; norm_num

/-- The key monotonicity in `q` of the first differences. -/
lemma A_diff (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (∀ k : ℤ, k ≤ n → 0 ≤ cz (A c (n + 1)) k - cz (A c (n + 1)) (k - 1)) ∧
    (∀ k : ℤ, k ≤ n - 1 → cz (A c n) k - cz (A c n) (k - 1) ≤
      cz (A c (n + 1)) k - cz (A c (n + 1)) (k - 1)) := by
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [A, cz_one]
      rw [ite_eq_right (show ¬ k - 1 = 0 by push_cast at hk; omega)]; split_ifs <;> norm_num
    · push_cast at hk
      rw [cz_neg _ (by omega), cz_neg _ (by omega), cz_neg _ (by omega), cz_neg _ (by omega)]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have key : ∀ k : ℤ, k ≤ n → cz (A c (n + 1)) k - cz (A c (n + 1)) (k - 1) ≤
        cz (A c (n + 1 + 1)) k - cz (A c (n + 1 + 1)) (k - 1) := fun k hk => by
      have a1 := h1 (k - 1) (by omega)
      have a2 := h2 (k - 2) (by omega)
      rw [cz_A, cz_A, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [show k - 1 - 2 = k - 2 - 1 by ring]
      have a3 := mul_nonneg hc a1
      linarith
    refine ⟨fun k hk => ?_, fun k hk => key k (by push_cast at hk; omega)⟩
    rcases eq_or_lt_of_le hk with h | h
    · rw [h]; exact sub_nonneg.2 (A_centre c hc (n + 1)).le
    · have h' : k ≤ n := by push_cast at h; omega
      exact (h1 k h').trans (key k h')

lemma A_peaked (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : Peaked (2 * n) (A c (n + 1)) := by
  refine ⟨by push_cast; exact (A_sym c n).1, ?_⟩
  suffices h : ∀ (d j : ℕ), cz (A c (j + d + 1)) (j - 1) < cz (A c (j + d + 1)) j by
    intro k h0 hk
    push_cast at hk
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = j + d := ⟨n - j, by omega⟩
    exact h d j
  intro d j
  induction d with
  | zero => exact A_centre c hc j
  | succ d ih =>
    have := (A_diff c hc (j + d + 1)).2 j (by push_cast; omega)
    rw [show j + (d + 1) + 1 = j + d + 1 + 1 by ring]
    linarith

lemma prod_peaked (n : ℕ) (k : ℕ) (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) :
    Peaked (2 * n * (k + 1)) (∏ j ∈ Finset.range (k + 1), A (r j) (n + 1)) := by
  induction k with
  | zero => simpa using A_peaked (r 0) (hr 0) n
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have := ih.mul (A_peaked (r (k + 1)) (hr _) n).weak (Nat.le_mul_of_pos_right _ (by omega))
    rwa [show 2 * n * (k + 1 + 1) = 2 * n * (k + 1) + 2 * n by ring]

lemma cz_geom (n : ℕ) (k : ℤ) : cz (∑ i ∈ Finset.range n, (X : ℝ[X]) ^ i) k =
    if 0 ≤ k ∧ k < n then 1 else 0 := by
  rcases lt_or_ge k 0 with h | h
  · rw [cz_neg _ h, ite_eq_right (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
    rw [cz_nat, finsetSum_coeff]
    simp [coeff_X_pow]

lemma geom_weak (n : ℕ) : Weak n (∑ i ∈ Finset.range (n + 1), (X : ℝ[X]) ^ i) := by
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · rw [cz_geom, cz_geom]; congr 1; simp only [eq_iff_iff]; push_cast; omega
  · rw [cz_geom, cz_geom]
    push_cast
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  · rw [cz_geom, ite_eq_left (by constructor <;> push_cast <;> omega)]; norm_num

end Swarm
