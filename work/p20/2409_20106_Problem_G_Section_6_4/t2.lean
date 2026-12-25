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

/-! ### Part 2: products over roots of unity -/

lemma geom_prod {q : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ (q + 1)) :
    ∑ i ∈ Finset.range (q + 1), (X : ℂ[X]) ^ i = ∏ k ∈ Finset.range q, (X - C (ζ ^ (k + 1))) := by
  have h1 : (X : ℂ[X]) ^ (q + 1) - 1 = ∏ k ∈ Finset.range (q + 1), (X - C (ζ ^ k)) := by
    have h2 := X_pow_sub_C_eq_prod h (Nat.succ_pos q) (one_pow (q + 1))
    simpa using h2
  have h3 : (X - 1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
  refine mul_right_cancel₀ h3 ?_
  rw [geom_sum_mul, h1, Finset.prod_range_succ']
  simp

lemma geom_eval {q : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ (q + 1)) (x : ℂ) :
    ∑ i ∈ Finset.range (q + 1), x ^ i = ∏ k ∈ Finset.range q, (x - ζ ^ (k + 1)) := by
  have := congrArg (eval x) (geom_prod h)
  simpa [eval_finset_sum, eval_prod] using this

/-- homogeneous geometric sum by recurrence -/
def hs (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | (n + 1) => a * hs a b n + b ^ n

lemma hs_sub (a b : ℂ) (n : ℕ) : hs a b n * (a - b) = a ^ n - b ^ n := by
  induction n with
  | zero => simp [hs]
  | succ n ih => rw [hs]; linear_combination a * ih

lemma hs_hom (a b : ℂ) (n : ℕ) : hs (a * b) b (n + 1) = b ^ n * ∑ i ∈ Finset.range (n + 1), a ^ i := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    rw [hs, ih, Finset.sum_range_succ' _ (n + 1)]
    have : ∑ k ∈ Finset.range (n + 1), a ^ (k + 1) = a * ∑ k ∈ Finset.range (n + 1), a ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

lemma hs_prod {q : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ (q + 1)) (a b : ℂ) (hb : b ≠ 0) :
    hs a b (q + 1) = ∏ k ∈ Finset.range q, (a - ζ ^ (k + 1) * b) := by
  have h1 := hs_hom (a / b) b q
  rw [div_mul_cancel₀ a hb, geom_eval h] at h1
  rw [h1]
  have : b ^ q = ∏ _k ∈ Finset.range q, b := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  field_simp

lemma hs_rec (a b : ℂ) (n : ℕ) :
    hs a b (n + 2) = (a + b) * hs a b (n + 1) - a * b * hs a b n := by
  rw [hs, hs]; ring

lemma hs_inv (a b : ℂ) (n : ℕ) : hs a b (n + 1) ^ 2 - (a + b) * hs a b (n + 1) * hs a b n
    + a * b * hs a b n ^ 2 = (a * b) ^ n := by
  induction n with
  | zero => simp [hs]
  | succ n ih => rw [hs_rec, pow_succ, ← ih]; ring

lemma A_eval (c : ℝ) (a b y : ℂ) (h1 : a * b = y) (h2 : a ^ 2 + b ^ 2 = y ^ 2 + c * y + 1) (n : ℕ) :
    aeval y (A c n) = hs a b n ^ 2 ∧ aeval y (A c (n + 1)) = hs a b (n + 1) ^ 2 := by
  induction n with
  | zero => simp [A, hs]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [A, map_add, map_sub, map_mul, map_mul, ih.1, ih.2, hs_rec]
    have h3 := hs_inv a b n
    simp only [map_add, map_mul, map_pow, aeval_X, map_one, aeval_C, map_ofNat,
      Complex.coe_algebraMap]
    rw [← h2, ← h1]
    linear_combination (-2 * (a * b)) * h3

lemma A_prod (c : ℝ) {q : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ (q + 1)) (y : ℂ) (hy : y ≠ 0) :
    aeval y (A c (q + 1)) =
      ∏ k ∈ Finset.range q, (y ^ 2 + (c - ζ ^ (k + 1) - (ζ ^ (k + 1))⁻¹) * y + 1) := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ 2 + c * y + 1 + 2 * y) two_pos
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (σ ^ 2 - 4 * y) two_pos
  have e1 : (σ + d) / 2 * ((σ - d) / 2) = y := by linear_combination (-1 / 4 : ℂ) * hd
  have e2 : ((σ + d) / 2) ^ 2 + ((σ - d) / 2) ^ 2 = y ^ 2 + c * y + 1 := by
    linear_combination (1 / 2 : ℂ) * hd + hσ
  generalize (σ + d) / 2 = a at e1 e2
  generalize (σ - d) / 2 = b at e1 e2
  have hb : b ≠ 0 := by rintro rfl; exact hy (by simpa using e1.symm)
  rw [(A_eval c a b y e1 e2 q).2, sq]
  nth_rw 1 [hs_prod h a b hb]
  rw [hs_prod h.inv a b hb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hz : ζ ^ (k + 1) ≠ 0 := pow_ne_zero _ (h.ne_zero (by omega))
  rw [inv_pow]
  have : ζ ^ (k + 1) * (ζ ^ (k + 1))⁻¹ = 1 := mul_inv_cancel₀ hz
  rw [← e1] at e2 ⊢
  linear_combination e2 + b ^ 2 * this

/-! ### Part 3: the Chebyshev-type factorisation in `p` -/

/-- `pr 0 k` and `pr 1 k` are the Chebyshev-type polynomials of the even and odd strand number. -/
noncomputable def pr (e : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C e
  | (n + 2) => X * pr e (n + 1) - pr e n

lemma pr_cos (e θ : ℝ) (n : ℕ) :
    ((pr e n).eval (2 * Real.cos θ) * Real.sin θ = Real.sin ((n + 1) * θ) + e * Real.sin (n * θ)) ∧
    ((pr e (n + 1)).eval (2 * Real.cos θ) * Real.sin θ =
      Real.sin ((n + 2) * θ) + e * Real.sin ((n + 1) * θ)) := by
  induction n with
  | zero =>
    constructor
    · simp [pr]
    · simp only [pr, eval_add, eval_X, eval_C, Nat.cast_zero, zero_add, one_mul, Real.sin_two_mul]
      ring
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [ih.2]; push_cast; ring_nf
    · rw [pr, eval_sub, eval_mul, eval_X]
      have a1 : Real.sin ((n + 3) * θ) = 2 * Real.cos θ * Real.sin ((n + 2) * θ)
          - Real.sin ((n + 1) * θ) := by
        rw [show ((n : ℝ) + 3) * θ = (n + 2) * θ + θ by ring,
          show ((n : ℝ) + 1) * θ = (n + 2) * θ - θ by ring, Real.sin_add, Real.sin_sub]; ring
      have a2 : Real.sin ((n + 2) * θ) = 2 * Real.cos θ * Real.sin ((n + 1) * θ)
          - Real.sin (n * θ) := by
        rw [show ((n : ℝ) + 2) * θ = (n + 1) * θ + θ by ring,
          show ((n : ℝ)) * θ = (n + 1) * θ - θ by ring, Real.sin_add, Real.sin_sub]; ring
      push_cast
      rw [show (n : ℝ) + 1 + 2 = n + 3 by ring, show (n : ℝ) + 1 + 1 = n + 2 by ring]
      linear_combination 2 * Real.cos θ * ih.2 - ih.1 - a1 - e * a2

lemma pr_monic (e : ℝ) (n : ℕ) : ((pr e n).Monic ∧ (pr e n).natDegree = n) ∧
    ((pr e (n + 1)).Monic ∧ (pr e (n + 1)).natDegree = n + 1) := by
  induction n with
  | zero => exact ⟨⟨monic_one, natDegree_one⟩, ⟨monic_X_add_C e, natDegree_X_add_C e⟩⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨m1, d1⟩, ⟨m2, d2⟩⟩ := ih
    have m3 : (X * pr e (n + 1)).Monic := monic_X.mul m2
    have d3 : (X * pr e (n + 1)).natDegree = n + 1 + 1 := by
      rw [monic_X.natDegree_mul m2, d2, natDegree_X]; ring
    have hlt : (pr e n).degree < (X * pr e (n + 1)).degree := by
      apply degree_lt_degree; omega
    rw [pr]
    exact ⟨m3.sub_of_left hlt, by rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), d3]⟩

lemma pr_factor (e : ℝ) (he : e = 0 ∨ e = 1) (k : ℕ) : ∃ r : ℕ → ℝ, (∀ j, 0 ≤ r j) ∧
    pr e k = ∏ j ∈ Finset.range k, (X - C (r j - 2)) := by
  set θ : ℕ → ℝ := fun j => 2 * Real.pi * (j + 1) / (2 * k + 2 - e) with hθ
  have hpos : (0 : ℝ) < 2 * k + 2 - e := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rcases he with rfl | rfl <;> linarith
  have hrange : ∀ j < k, 0 < θ j ∧ θ j < Real.pi := fun j hj => by
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have := Real.pi_pos
    refine ⟨by simp only [hθ]; positivity, ?_⟩
    simp only [hθ]
    rw [div_lt_iff₀ hpos]
    have : e ≤ 1 := by rcases he with rfl | rfl <;> norm_num
    nlinarith
  refine ⟨fun j => 2 + 2 * Real.cos (θ j), fun j => by linarith [Real.neg_one_le_cos (θ j)], ?_⟩
  have hinj : Set.InjOn (fun j => 2 * Real.cos (θ j)) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    have hi' := hrange i (by simpa using hi)
    have hj' := hrange j (by simpa using hj)
    have h1 : θ i = θ j := Real.injOn_cos ⟨hi'.1.le, hi'.2.le⟩ ⟨hj'.1.le, hj'.2.le⟩
      (by simpa using hij)
    simp only [hθ] at h1
    rw [div_left_inj' hpos.ne'] at h1
    have h2 : (i : ℝ) + 1 = j + 1 := mul_left_cancel₀ (by positivity) h1
    exact_mod_cast add_right_cancel h2
  have hcard : ((Finset.range k).image fun j => 2 * Real.cos (θ j)).card = k := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hm : (∏ j ∈ Finset.range k, (X - C (2 + 2 * Real.cos (θ j) - 2))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hd : (∏ j ∈ Finset.range k, (X - C (2 + 2 * Real.cos (θ j) - 2))).natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]; simp
  obtain ⟨⟨m1, d1⟩, -⟩ := pr_monic e k
  refine eq_of_degree_sub_lt_of_eval_finset_eq
    ((Finset.range k).image fun j => 2 * Real.cos (θ j)) ?_ ?_
  · rw [hcard]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [pr]
    · have : (pr e k).degree = k := by rw [degree_eq_natDegree m1.ne_zero, d1]
      rw [← this]
      refine degree_sub_lt ?_ m1.ne_zero ?_
      · rw [this, degree_eq_natDegree hm.ne_zero, hd]
      · rw [m1.leadingCoeff, hm.leadingCoeff]
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hj' : j < k := by simpa using hj
    have hR : eval (2 * Real.cos (θ j)) (∏ j ∈ Finset.range k, (X - C (2 + 2 * Real.cos (θ j) - 2)))
        = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero hj (by simp)
    rw [hR]
    have hs : Real.sin (θ j) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (hrange j hj').1 (hrange j hj').2).ne'
    have h1 := (pr_cos e (θ j) k).1
    have h2 : (2 * k + 2 - e) * θ j = 2 * Real.pi * (j + 1) := by
      simp only [hθ]; field_simp
    have h3 : Real.sin ((k + 1) * θ j) + e * Real.sin (k * θ j) = 0 := by
      rcases he with rfl | rfl
      · have : (k + 1) * θ j = ((j + 1 : ℕ) : ℝ) * Real.pi := by push_cast; linarith
        rw [this, Real.sin_nat_mul_pi]; ring
      · have : (k + 1) * θ j = ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) - k * θ j := by
          push_cast; linarith
        rw [this, Real.sin_nat_mul_two_pi_sub]; ring
    rw [h3] at h1
    exact (mul_eq_zero.1 h1).resolve_right hs

end Swarm
