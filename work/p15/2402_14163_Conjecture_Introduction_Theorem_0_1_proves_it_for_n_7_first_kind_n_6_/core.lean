import Mathlib

open Polynomial

namespace Swarm

universe u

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

end Swarm
