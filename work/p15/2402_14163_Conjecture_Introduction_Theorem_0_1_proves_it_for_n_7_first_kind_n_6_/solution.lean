import Mathlib

open Polynomial

namespace Swarm

universe u

/-- A (nontrivial, `ℕ₀`-valued) **Dumas valuation of the first kind** on an integral domain `R`
(B. Širola, arXiv:2402.14163, Definition 1.2 with `Γ = ℕ₀`, and Remark 1.3(1)):
a map `ω : R → ℕ₀ ∪ {-∞}` with (D0) `ω x ≥ 0` for `x ≠ 0`, (D1) `ω (x*y) = ω x + ω y`,
(D2-1) `ω x = -∞ ↔ x = 0`, (D3-1) `ω (x+y) ≤ max (ω x) (ω y)` with equality if `ω x ≠ ω y`;
nontrivial means `ω x₀ ≠ 0` for some `x₀ ≠ 0`. Here `ℕ₀ ∪ {-∞}` is `WithBot ℕ`. -/
structure IsDumasValuationFirstKind {R : Type u} [CommRing R] (w : R → WithBot ℕ) : Prop where
  nonneg : ∀ x, x ≠ 0 → 0 ≤ w x
  map_mul : ∀ x y, w (x * y) = w x + w y
  eq_bot_iff : ∀ x, w x = ⊥ ↔ x = 0
  map_add_le : ∀ x y, w (x + y) ≤ max (w x) (w y)
  map_add_eq : ∀ x y, w x ≠ w y → w (x + y) = max (w x) (w y)
  nontrivial : ∃ x, x ≠ 0 ∧ w x ≠ 0

/-- A (nontrivial, `ℕ₀`-valued) **Dumas valuation of the second kind** on an integral domain `R`
(B. Širola, arXiv:2402.14163, Definition 1.2 with `Γ = ℕ₀`, and Remark 1.3(1)):
a map `ω : R → ℕ₀ ∪ {+∞}` with (D0) `ω x ≥ 0` for `x ≠ 0`, (D1) `ω (x*y) = ω x + ω y`,
(D2-2) `ω x = +∞ ↔ x = 0`, (D3-2) `ω (x+y) ≥ min (ω x) (ω y)` with equality if `ω x ≠ ω y`;
nontrivial means `ω x₀ ≠ 0` for some `x₀ ≠ 0`. Here `ℕ₀ ∪ {+∞}` is `ℕ∞ = WithTop ℕ`. -/
structure IsDumasValuationSecondKind {R : Type u} [CommRing R] (w : R → ℕ∞) : Prop where
  nonneg : ∀ x, x ≠ 0 → 0 ≤ w x
  map_mul : ∀ x y, w (x * y) = w x + w y
  eq_top_iff : ∀ x, w x = ⊤ ↔ x = 0
  map_add_ge : ∀ x y, min (w x) (w y) ≤ w (x + y)
  map_add_eq : ∀ x y, w x ≠ w y → w (x + y) = min (w x) (w y)
  nontrivial : ∃ x, x ≠ 0 ∧ w x ≠ 0

/-- The polynomial `f = φ n * X^n + ... + φ 1 * X + φ 0`. -/
noncomputable def dumasPoly {R : Type u} [CommRing R] (n : ℕ) (φ : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), C (φ i) * X ^ i

/-- **Širola's Conjecture** (arXiv:2402.14163, Introduction; proved there for `n ≤ 7` in the
first kind and `n ≤ 6` in the second kind, Theorem 0.1).
Let `R` be an integral domain, `n > 1`, `φ 0, …, φ n ∈ R`, and `ω` a Dumas valuation on `R` with
(A) `ω (φ n) = 0`, `ω (φ 0) ∈ ℕ` (positive) and `gcd (n, ω (φ 0)) = 1`, and either
(B1) `ω` is of the first kind and `n ω(φ j) ≤ (n - j) ω(φ 0)` for `j = 1, …, n-1`, or
(B2) `ω` is of the second kind and `n ω(φ j) ≥ (n - j) ω(φ 0)` for `j = 1, …, n-1`.
Then `f = φ n X^n + ⋯ + φ 1 X + φ 0` is not a product `g * h` of `g, h ∈ R[X]` of degree `≥ 1`. -/
def Statement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) (φ : ℕ → R), 1 < n →
    (∀ w : R → WithBot ℕ, IsDumasValuationFirstKind w →
      (w (φ n) = 0 ∧ ∃ m : ℕ, 0 < m ∧ w (φ 0) = (m : WithBot ℕ) ∧ Nat.gcd n m = 1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
        (n : WithBot ℕ) * w (φ j) ≤ ((n - j : ℕ) : WithBot ℕ) * w (φ 0)) →
      ¬ ∃ g h : R[X], 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ dumasPoly n φ = g * h) ∧
    (∀ w : R → ℕ∞, IsDumasValuationSecondKind w →
      (w (φ n) = 0 ∧ ∃ m : ℕ, 0 < m ∧ w (φ 0) = (m : ℕ∞) ∧ Nat.gcd n m = 1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
        ((n - j : ℕ) : ℕ∞) * w (φ 0) ≤ (n : ℕ∞) * w (φ j)) →
      ¬ ∃ g h : R[X], 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ dumasPoly n φ = g * h)

section Core

variable {R : Type u} [CommRing R] [IsDomain R]

/-- The weight `u(P_i) + c*i` of the `i`-th coefficient of `P`. -/
noncomputable def wt (u : AddValuation R (WithTop ℤ)) (c : ℤ) (P : R[X]) (i : ℕ) : WithTop ℤ :=
  u (P.coeff i) + ((c * (i : ℤ) : ℤ) : WithTop ℤ)

lemma shift_le (S : WithTop ℤ) (a b : ℤ) :
    (a : WithTop ℤ) ≤ S + (b : WithTop ℤ) ↔ ((a - b : ℤ) : WithTop ℤ) ≤ S := by
  induction S using WithTop.recTopCoe with
  | top => simp
  | coe s => norm_cast; omega

lemma shift_lt (S : WithTop ℤ) (a b : ℤ) :
    (a : WithTop ℤ) < S + (b : WithTop ℤ) ↔ ((a - b : ℤ) : WithTop ℤ) < S := by
  induction S using WithTop.recTopCoe with
  | top => simp only [WithTop.top_add]; exact iff_of_true (WithTop.coe_lt_top _) (WithTop.coe_lt_top _)
  | coe s => norm_cast; omega

lemma shift_eq (S : WithTop ℤ) (a b : ℤ) :
    S + (b : WithTop ℤ) = (a : WithTop ℤ) ↔ S = ((a - b : ℤ) : WithTop ℤ) := by
  induction S using WithTop.recTopCoe with
  | top => simp only [WithTop.top_add]; exact iff_of_false WithTop.top_ne_coe WithTop.top_ne_coe
  | coe s => norm_cast; omega

lemma add_lt_add_aux (A B : WithTop ℤ) (a b : ℤ) (hA : (a : WithTop ℤ) < A)
    (hB : (b : WithTop ℤ) ≤ B) : ((a + b : ℤ) : WithTop ℤ) < A + B := by
  induction A using WithTop.recTopCoe with
  | top => induction B using WithTop.recTopCoe with
    | top => simp
    | coe y => simp
  | coe x => induction B using WithTop.recTopCoe with
    | top => simp
    | coe y => norm_cast at *; omega

lemma add_le_add_aux (A B : WithTop ℤ) (a b : ℤ) (hA : (a : WithTop ℤ) ≤ A)
    (hB : (b : WithTop ℤ) ≤ B) : ((a + b : ℤ) : WithTop ℤ) ≤ A + B := by
  push_cast; exact add_le_add hA hB

lemma term_wt (u : AddValuation R (WithTop ℤ)) (c : ℤ) (g h : R[X]) (x : ℕ × ℕ) :
    u (g.coeff x.1 * h.coeff x.2) + ((c * ((x.1 + x.2 : ℕ) : ℤ) : ℤ) : WithTop ℤ)
      = wt u c g x.1 + wt u c h x.2 := by
  unfold wt
  rw [AddValuation.map_mul]
  have : c * ((x.1 + x.2 : ℕ) : ℤ) = c * (x.1 : ℤ) + c * (x.2 : ℤ) := by push_cast; ring
  rw [this, WithTop.coe_add]
  abel

lemma wt_mul (u : AddValuation R (WithTop ℤ)) (c : ℤ) (g h : R[X]) (k : ℕ) :
    wt u c (g * h) k = u (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, g.coeff x.1 * h.coeff x.2)
      + ((c * (k : ℤ) : ℤ) : WithTop ℤ) := by
  unfold wt; rw [coeff_mul]

/-- lower bound for all coefficients of a product -/
lemma wt_mul_ge (u : AddValuation R (WithTop ℤ)) (c : ℤ) (g h : R[X]) (Mg Mh : ℤ)
    (hg : ∀ i, (Mg : WithTop ℤ) ≤ wt u c g i) (hh : ∀ i, (Mh : WithTop ℤ) ≤ wt u c h i)
    (k : ℕ) : ((Mg + Mh : ℤ) : WithTop ℤ) ≤ wt u c (g * h) k := by
  rw [wt_mul, shift_le]
  apply AddValuation.map_le_sum
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← shift_le, ← hx, term_wt]
  exact add_le_add_aux _ _ _ _ (hg _) (hh _)

/-- strict lower bound for coefficients of a product below the lowest minimal index -/
lemma wt_mul_gt_low (u : AddValuation R (WithTop ℤ)) (c : ℤ) (g h : R[X]) (Mg Mh : ℤ)
    (i0 j0 : ℕ)
    (hg : ∀ i, (Mg : WithTop ℤ) ≤ wt u c g i) (hh : ∀ i, (Mh : WithTop ℤ) ≤ wt u c h i)
    (hg' : ∀ i < i0, (Mg : WithTop ℤ) < wt u c g i)
    (hh' : ∀ i < j0, (Mh : WithTop ℤ) < wt u c h i)
    (k : ℕ) (hk : k < i0 + j0) : ((Mg + Mh : ℤ) : WithTop ℤ) < wt u c (g * h) k := by
  rw [wt_mul, shift_lt]
  apply AddValuation.map_lt_sum _ (WithTop.coe_ne_top)
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← shift_lt, ← hx, term_wt]
  by_cases h1 : x.1 < i0
  · exact add_lt_add_aux _ _ _ _ (hg' _ h1) (hh _)
  · have h2 : x.2 < j0 := by omega
    rw [add_comm Mg Mh, add_comm (wt u c g x.1)]
    exact add_lt_add_aux _ _ _ _ (hh' _ h2) (hg _)

/-- strict lower bound for coefficients of a product above the highest minimal index -/
lemma wt_mul_gt_high (u : AddValuation R (WithTop ℤ)) (c : ℤ) (g h : R[X]) (Mg Mh : ℤ)
    (i1 j1 : ℕ)
    (hg : ∀ i, (Mg : WithTop ℤ) ≤ wt u c g i) (hh : ∀ i, (Mh : WithTop ℤ) ≤ wt u c h i)
    (hg' : ∀ i, i1 < i → (Mg : WithTop ℤ) < wt u c g i)
    (hh' : ∀ i, j1 < i → (Mh : WithTop ℤ) < wt u c h i)
    (k : ℕ) (hk : i1 + j1 < k) : ((Mg + Mh : ℤ) : WithTop ℤ) < wt u c (g * h) k := by
  rw [wt_mul, shift_lt]
  apply AddValuation.map_lt_sum _ (WithTop.coe_ne_top)
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← shift_lt, ← hx, term_wt]
  by_cases h1 : i1 < x.1
  · exact add_lt_add_aux _ _ _ _ (hg' _ h1) (hh _)
  · have h2 : j1 < x.2 := by omega
    rw [add_comm Mg Mh, add_comm (wt u c g x.1)]
    exact add_lt_add_aux _ _ _ _ (hh' _ h2) (hg _)

/-- the weight at the sum of two extremal minimal indices is exactly the sum. -/
lemma wt_mul_eq (u : AddValuation R (WithTop ℤ)) (c : ℤ) (g h : R[X]) (Mg Mh : ℤ)
    (i0 j0 : ℕ) (hgi : wt u c g i0 = Mg) (hhj : wt u c h j0 = Mh)
    (hstrict : ∀ x : ℕ × ℕ, x.1 + x.2 = i0 + j0 → x ≠ (i0, j0) →
      ((Mg + Mh : ℤ) : WithTop ℤ) < wt u c g x.1 + wt u c h x.2) :
    wt u c (g * h) (i0 + j0) = ((Mg + Mh : ℤ) : WithTop ℤ) := by
  rw [wt_mul, shift_eq]
  have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0) := by simp
  rw [← Finset.add_sum_erase _ _ hmem]
  have hterm : u (g.coeff (i0, j0).1 * h.coeff (i0, j0).2)
      = ((Mg + Mh - c * ((i0 + j0 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← shift_eq]
    have := term_wt u c g h (i0, j0)
    simp only at this ⊢
    rw [this, hgi, hhj]; push_cast; rfl
  rw [AddValuation.map_add_eq_of_lt_left, hterm]
  rw [hterm]
  apply AddValuation.map_lt_sum _ (WithTop.coe_ne_top)
  intro x hx
  rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← shift_lt, ← hx.2, term_wt]
  exact hstrict x hx.2 hx.1


lemma wt_eq_top_of_coeff (u : AddValuation R (WithTop ℤ)) (c : ℤ) (P : R[X]) (j : ℕ)
    (h : P.coeff j = 0) : wt u c P j = ⊤ := by
  simp [wt, h, AddValuation.map_zero]

lemma exists_extremal (u : AddValuation R (WithTop ℤ)) (htop : ∀ x, u x = ⊤ → x = 0) (c : ℤ)
    (P : R[X]) (hP : P ≠ 0) : ∃ M : ℤ, ∃ i0 i1 : ℕ, i1 ≤ P.natDegree ∧
      wt u c P i0 = M ∧ wt u c P i1 = M ∧ (∀ i, (M : WithTop ℤ) ≤ wt u c P i) ∧
      (∀ i < i0, (M : WithTop ℤ) < wt u c P i) ∧
      (∀ i, i1 < i → (M : WithTop ℤ) < wt u c P i) := by
  classical
  obtain ⟨i, hi, hmin⟩ :=
    P.support.exists_min_image (wt u c P) (Polynomial.nonempty_support_iff.mpr hP)
  have hfin : wt u c P i ≠ ⊤ := by
    unfold wt
    rw [WithTop.add_ne_top]
    refine ⟨fun h => (Polynomial.mem_support_iff.mp hi) (htop _ h), WithTop.coe_ne_top⟩
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hall : ∀ j, (M : WithTop ℤ) ≤ wt u c P j := by
    intro j
    by_cases hj : j ∈ P.support
    · rw [hM]; exact hmin j hj
    · rw [wt_eq_top_of_coeff u c P j (Polynomial.notMem_support_iff.mp hj)]; exact le_top
  have hex : ∃ j, wt u c P j = M := ⟨i, hM.symm⟩
  have hi_le : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  refine ⟨M, Nat.find hex, Nat.findGreatest (fun j => wt u c P j = M) P.natDegree,
    Nat.findGreatest_le _, Nat.find_spec hex, Nat.findGreatest_spec (P := fun j => wt u c P j = M) hi_le hM.symm, hall, ?_, ?_⟩
  · intro j hj
    exact lt_of_le_of_ne (hall j) (fun h => Nat.find_min hex hj h.symm)
  · intro j hj
    by_cases hjd : j ≤ P.natDegree
    · exact lt_of_le_of_ne (hall j) (fun h => Nat.findGreatest_is_greatest hj hjd h.symm)
    · rw [wt_eq_top_of_coeff u c P j
        (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))]
      exact WithTop.coe_lt_top _

theorem core (u : AddValuation R (WithTop ℤ)) (htop : ∀ x, u x = ⊤ → x = 0) (n : ℕ) (c : ℤ)
    (hcop : IsCoprime (n : ℤ) c)
    (hdiv : ∀ x : R, x ≠ 0 → ∃ k : ℤ, u x = (((n : ℤ) * k : ℤ) : WithTop ℤ))
    (f : R[X]) (hfdeg : f.natDegree = n)
    (hf0 : wt u c f 0 = (((n : ℤ) * c : ℤ) : WithTop ℤ))
    (hfn : wt u c f n = (((n : ℤ) * c : ℤ) : WithTop ℤ))
    (hfall : ∀ j, (((n : ℤ) * c : ℤ) : WithTop ℤ) ≤ wt u c f j) :
    ¬ ∃ g h : R[X], 1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ f = g * h := by
  rintro ⟨g, h, hg1, hh1, rfl⟩
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg1
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  have hdeg : g.natDegree + h.natDegree = n := by rw [← hfdeg, natDegree_mul hg0 hh0]
  obtain ⟨Mg, i0, i1, hi1, hgi0, hgi1, hgall, hglow, hghigh⟩ := exists_extremal u htop c g hg0
  obtain ⟨Mh, j0, j1, hj1, hhj0, hhj1, hhall, hhlow, hhhigh⟩ := exists_extremal u htop c h hh0
  have heq0 : wt u c (g * h) (i0 + j0) = ((Mg + Mh : ℤ) : WithTop ℤ) := by
    apply wt_mul_eq u c g h Mg Mh i0 j0 hgi0 hhj0
    intro x hx hne
    by_cases h1 : x.1 < i0
    · exact add_lt_add_aux _ _ _ _ (hglow _ h1) (hhall _)
    · have h2 : x.2 < j0 := by
        by_contra h2
        apply hne
        ext <;> simp <;> omega
      rw [add_comm Mg Mh, add_comm (wt u c g x.1)]
      exact add_lt_add_aux _ _ _ _ (hhlow _ h2) (hgall _)
  have hM : Mg + Mh = (n : ℤ) * c := by
    have h1 := hfall (i0 + j0)
    rw [heq0] at h1
    have h2 := wt_mul_ge u c g h Mg Mh hgall hhall 0
    rw [hf0] at h2
    norm_cast at h1 h2
    omega
  have hi0 : i0 = 0 := by
    by_contra hne
    have := wt_mul_gt_low u c g h Mg Mh i0 j0 hgall hhall hglow hhlow 0 (by omega)
    rw [hf0, hM] at this
    exact lt_irrefl _ this
  have hi1' : i1 = g.natDegree := by
    by_contra hne
    have := wt_mul_gt_high u c g h Mg Mh i1 j1 hgall hhall hghigh hhhigh n (by omega)
    rw [hfn, hM] at this
    exact lt_irrefl _ this
  subst hi0
  rw [hi1'] at hgi1
  have hc0 : g.coeff 0 ≠ 0 := by
    intro h0; rw [wt_eq_top_of_coeff u c g 0 h0] at hgi0; exact WithTop.top_ne_coe hgi0
  have hcs : g.coeff g.natDegree ≠ 0 := by
    intro h0; rw [wt_eq_top_of_coeff u c g _ h0] at hgi1; exact WithTop.top_ne_coe hgi1
  obtain ⟨k0, hk0⟩ := hdiv _ hc0
  obtain ⟨k1, hk1⟩ := hdiv _ hcs
  unfold wt at hgi0 hgi1
  rw [hk0] at hgi0
  rw [hk1] at hgi1
  norm_cast at hgi0 hgi1
  have hd : (n : ℤ) ∣ c * (g.natDegree : ℤ) := ⟨k0 - k1, by push_cast at hgi0 hgi1; linarith⟩
  have hd2 : (n : ℤ) ∣ (g.natDegree : ℤ) := hcop.dvd_of_dvd_mul_left hd
  have hd3 : n ∣ g.natDegree := by exact_mod_cast hd2
  have := Nat.le_of_dvd (by omega) hd3
  omega

end Core

section Wrap

variable {R : Type u} [CommRing R] [IsDomain R]

lemma dumasPoly_coeff (n : ℕ) (φ : ℕ → R) (i : ℕ) :
    (dumasPoly n φ).coeff i = if i ≤ n then φ i else 0 := by
  classical
  unfold dumasPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_iff]

lemma dumasPoly_natDegree (n : ℕ) (φ : ℕ → R) (h : φ n ≠ 0) :
    (dumasPoly n φ).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [dumasPoly_coeff, if_neg (by omega)]
  · rw [dumasPoly_coeff, if_pos le_rfl]; exact h

/-! ### Second kind -/

/-- `a ↦ n * a` from `ℕ∞` to `WithTop ℤ`. -/
noncomputable def F2 (n : ℕ) (a : ℕ∞) : WithTop ℤ :=
  if a = ⊤ then ⊤ else (((n : ℤ) * (a.toNat : ℤ) : ℤ) : WithTop ℤ)

lemma F2_top (n : ℕ) : F2 n ⊤ = ⊤ := by simp [F2]

lemma F2_coe (n k : ℕ) : F2 n (k : ℕ∞) = (((n : ℤ) * (k : ℤ) : ℤ) : WithTop ℤ) := by
  simp [F2]

lemma F2_add (n : ℕ) (a b : ℕ∞) : F2 n (a + b) = F2 n a + F2 n b := by
  induction a using ENat.recTopCoe with
  | top => simp [F2_top]
  | coe k =>
    induction b using ENat.recTopCoe with
    | top => simp [F2_top]
    | coe l =>
      rw [← Nat.cast_add, F2_coe, F2_coe, F2_coe]
      norm_cast; push_cast; ring

lemma F2_mono (n : ℕ) {a b : ℕ∞} (h : a ≤ b) : F2 n a ≤ F2 n b := by
  induction b using ENat.recTopCoe with
  | top => simp [F2_top]
  | coe l =>
    induction a using ENat.recTopCoe with
    | top => simp at h
    | coe k =>
      rw [F2_coe, F2_coe]
      have : k ≤ l := by exact_mod_cast h
      norm_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by positivity)

lemma second_one {w : R → ℕ∞} (hw : IsDumasValuationSecondKind w) : w 1 = 0 := by
  have h1 : w 1 = w 1 + w 1 := by rw [← hw.map_mul, one_mul]
  have hne : w 1 ≠ ⊤ := fun h => one_ne_zero ((hw.eq_top_iff 1).mp h)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hk] at h1 ⊢
  have : k = k + k := by exact_mod_cast h1
  have : k = 0 := by omega
  simp [this]

/-- The additive valuation `n * ω` attached to a Dumas valuation of the second kind. -/
noncomputable def uSecond {w : R → ℕ∞} (hw : IsDumasValuationSecondKind w) (n : ℕ) :
    AddValuation R (WithTop ℤ) :=
  AddValuation.of (fun x => F2 n (w x))
    (by rw [(hw.eq_top_iff 0).mpr rfl, F2_top])
    (by rw [second_one hw, ← Nat.cast_zero, F2_coe]; simp)
    (by
      intro x y
      rcases min_le_iff.mp (hw.map_add_ge x y) with h | h
      · exact min_le_of_left_le (F2_mono n h)
      · exact min_le_of_right_le (F2_mono n h))
    (by intro x y; rw [hw.map_mul, F2_add])

/-! ### First kind -/

/-- `a ↦ -n * a` from `WithBot ℕ` to `WithTop ℤ`, sending `⊥` to `⊤`. -/
noncomputable def F1 (n : ℕ) (a : WithBot ℕ) : WithTop ℤ :=
  if a = ⊥ then ⊤ else ((-((n : ℤ) * ((WithBot.unbotD (0 : ℕ) a : ℕ) : ℤ)) : ℤ) : WithTop ℤ)

lemma F1_bot (n : ℕ) : F1 n ⊥ = ⊤ := by simp [F1]

lemma F1_coe (n k : ℕ) : F1 n (WithBot.some k) = ((-((n : ℤ) * (k : ℤ)) : ℤ) : WithTop ℤ) := by
  simp [F1]

lemma F1_add (n : ℕ) (a b : WithBot ℕ) : F1 n (a + b) = F1 n a + F1 n b := by
  induction a using WithBot.recBotCoe with
  | bot => simp [F1_bot]
  | coe k =>
    induction b using WithBot.recBotCoe with
    | bot => simp [F1_bot]
    | coe l =>
      rw [← WithBot.coe_add, F1_coe, F1_coe, F1_coe]
      norm_cast; push_cast; ring

lemma F1_anti (n : ℕ) {a b : WithBot ℕ} (h : a ≤ b) : F1 n b ≤ F1 n a := by
  induction a using WithBot.recBotCoe with
  | bot => simp [F1_bot]
  | coe k =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe l =>
      rw [F1_coe, F1_coe]
      have : k ≤ l := by exact_mod_cast h
      norm_cast
      have : (n : ℤ) * k ≤ n * l :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by positivity)
      omega

lemma first_one {w : R → WithBot ℕ} (hw : IsDumasValuationFirstKind w) : w 1 = 0 := by
  have h1 : w 1 = w 1 + w 1 := by rw [← hw.map_mul, one_mul]
  have hne : w 1 ≠ ⊥ := fun h => one_ne_zero ((hw.eq_bot_iff 1).mp h)
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← hk] at h1 ⊢
  have : k = k + k := by exact_mod_cast h1
  have : k = 0 := by omega
  simp [this]

/-- The additive valuation `-n * ω` attached to a Dumas valuation of the first kind. -/
noncomputable def uFirst {w : R → WithBot ℕ} (hw : IsDumasValuationFirstKind w) (n : ℕ) :
    AddValuation R (WithTop ℤ) :=
  AddValuation.of (fun x => F1 n (w x))
    (by rw [(hw.eq_bot_iff 0).mpr rfl, F1_bot])
    (by rw [first_one hw, ← WithBot.coe_zero, F1_coe]; simp)
    (by
      intro x y
      rcases le_max_iff.mp (hw.map_add_le x y) with h | h
      · exact min_le_of_left_le (F1_anti n h)
      · exact min_le_of_right_le (F1_anti n h))
    (by intro x y; rw [hw.map_mul, F1_add])

end Wrap

theorem solution : Statement := by
  intro R _ _ n φ hn
  constructor
  · rintro w hw ⟨hφn, m, hm, hφ0, hgcd⟩ hB
    have hφn0 : φ n ≠ 0 := by
      intro h; rw [h, (hw.eq_bot_iff 0).mpr rfl] at hφn; exact WithBot.bot_ne_zero hφn
    have hu : ∀ x, uFirst hw n x = F1 n (w x) := fun x => rfl
    have hfin : ∀ x, x ≠ 0 → ∃ k : ℕ, w x = WithBot.some k := fun x hx =>
      (WithBot.ne_bot_iff_exists.mp ((hw.eq_bot_iff x).not.mpr hx)).imp fun _ h => h.symm
    have h0 : wt (uFirst hw n) (-(m : ℤ)) (dumasPoly n φ) 0
        = (((n : ℤ) * (-(m : ℤ)) : ℤ) : WithTop ℤ) := by
      unfold wt
      rw [dumasPoly_coeff, if_pos (Nat.zero_le _), hu, hφ0, Nat.cast_withBot, F1_coe,
        ← WithTop.coe_add]
      congr 1; push_cast; ring
    have hnn : wt (uFirst hw n) (-(m : ℤ)) (dumasPoly n φ) n
        = (((n : ℤ) * (-(m : ℤ)) : ℤ) : WithTop ℤ) := by
      unfold wt
      rw [dumasPoly_coeff, if_pos le_rfl, hu, hφn, ← WithBot.coe_zero, F1_coe,
        ← WithTop.coe_add]
      congr 1; push_cast; ring
    apply core (uFirst hw n) ?_ n (-(m : ℤ)) ?_ ?_ (dumasPoly n φ)
      (dumasPoly_natDegree n φ hφn0) h0 hnn ?_
    · intro x hx
      by_contra hne
      obtain ⟨k, hk⟩ := hfin x hne
      rw [hu, hk, F1_coe] at hx
      exact WithTop.coe_ne_top hx
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_neg, Int.gcd_natCast_natCast]; exact hgcd
    · intro x hx
      obtain ⟨k, hk⟩ := hfin x hx
      refine ⟨-(k : ℤ), ?_⟩
      rw [hu, hk, F1_coe]; congr 1; ring
    · intro j
      by_cases hj : j ≤ n
      · rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0; exact le_of_eq h0.symm
        rcases eq_or_lt_of_le hj with hjn | hjn
        · subst hjn; exact le_of_eq hnn.symm
        have hBj := hB j hj0 (by omega)
        unfold wt
        rw [dumasPoly_coeff, if_pos hj, hu]
        by_cases hb : w (φ j) = ⊥
        · rw [hb, F1_bot, WithTop.top_add]; exact le_top
        obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hb
        rw [← hk] at hBj ⊢
        rw [hφ0, Nat.cast_withBot, Nat.cast_withBot, Nat.cast_withBot, ← WithBot.coe_mul,
          ← WithBot.coe_mul, WithBot.coe_le_coe] at hBj
        rw [F1_coe, ← WithTop.coe_add, WithTop.coe_le_coe]
        have hz : ((n * k : ℕ) : ℤ) ≤ (((n - j) * m : ℕ) : ℤ) := by exact_mod_cast hBj
        push_cast [Nat.cast_sub hj] at hz
        nlinarith
      · rw [wt_eq_top_of_coeff _ _ _ _ (by rw [dumasPoly_coeff, if_neg hj])]; exact le_top
  · rintro w hw ⟨hφn, m, hm, hφ0, hgcd⟩ hB
    have hφn0 : φ n ≠ 0 := by
      intro h; rw [h, (hw.eq_top_iff 0).mpr rfl] at hφn; exact ENat.top_ne_zero hφn
    have hu : ∀ x, uSecond hw n x = F2 n (w x) := fun x => rfl
    have hfin : ∀ x, x ≠ 0 → ∃ k : ℕ, w x = (k : ℕ∞) := fun x hx =>
      (ENat.ne_top_iff_exists.mp ((hw.eq_top_iff x).not.mpr hx)).imp fun _ h => h.symm
    have h0 : wt (uSecond hw n) (m : ℤ) (dumasPoly n φ) 0
        = (((n : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) := by
      unfold wt
      rw [dumasPoly_coeff, if_pos (Nat.zero_le _), hu, hφ0, F2_coe, ← WithTop.coe_add]
      congr 1
    have hnn : wt (uSecond hw n) (m : ℤ) (dumasPoly n φ) n
        = (((n : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) := by
      unfold wt
      rw [dumasPoly_coeff, if_pos le_rfl, hu, hφn, ← Nat.cast_zero, F2_coe, ← WithTop.coe_add]
      congr 1; push_cast; ring
    apply core (uSecond hw n) ?_ n (m : ℤ) ?_ ?_ (dumasPoly n φ)
      (dumasPoly_natDegree n φ hφn0) h0 hnn ?_
    · intro x hx
      by_contra hne
      obtain ⟨k, hk⟩ := hfin x hne
      rw [hu, hk, F2_coe] at hx
      exact WithTop.coe_ne_top hx
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact hgcd
    · intro x hx
      obtain ⟨k, hk⟩ := hfin x hx
      exact ⟨k, by rw [hu, hk, F2_coe]⟩
    · intro j
      by_cases hj : j ≤ n
      · rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0; exact le_of_eq h0.symm
        rcases eq_or_lt_of_le hj with hjn | hjn
        · subst hjn; exact le_of_eq hnn.symm
        have hBj := hB j hj0 (by omega)
        unfold wt
        rw [dumasPoly_coeff, if_pos hj, hu]
        by_cases hb : w (φ j) = ⊤
        · rw [hb, F2_top, WithTop.top_add]; exact le_top
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hb
        rw [← hk] at hBj ⊢
        rw [hφ0] at hBj
        rw [F2_coe, ← WithTop.coe_add, WithTop.coe_le_coe]
        have hz : (((n - j) * m : ℕ) : ℤ) ≤ ((n * k : ℕ) : ℤ) := by exact_mod_cast hBj
        push_cast [Nat.cast_sub hj] at hz
        nlinarith
      · rw [wt_eq_top_of_coeff _ _ _ _ (by rw [dumasPoly_coeff, if_neg hj])]; exact le_top

end Swarm
