import Mathlib
namespace Swarm
open MvPolynomial Finset

noncomputable section

/-- `θ_i = a X_i ∂_i + v_i`. -/
def th {n : ℕ} (a : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  a • (LinearMap.mulLeft ℂ (X i : MvPolynomial (Fin n) ℂ)).comp (pderiv i).toLinearMap
    + v i • LinearMap.id

lemma th_apply {n : ℕ} (a : ℂ) (v : Fin n → ℂ) (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    th a v i p = C a * (X i * pderiv i p) + C (v i) * p := by
  simp [th, MvPolynomial.smul_eq_C_mul]

/-- `D_k = ∑ θ_i X_i^k`. -/
def DD {n : ℕ} (a : ℂ) (v : Fin n → ℂ) (k : ℕ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  ∑ i, (th a v i).comp (LinearMap.mulLeft ℂ (X i ^ k))

lemma DD_apply {n : ℕ} (a : ℂ) (v : Fin n → ℂ) (k : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    DD a v k p = ∑ i, th a v i (X i ^ k * p) := by
  simp [DD]

/-- degree `d` part of the image. -/
def II {n : ℕ} (a : ℂ) (v : Fin n → ℂ) (d : ℕ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  Submodule.span ℂ {p | ∃ j e h, 1 ≤ j ∧ IsHomogeneous h e ∧ e + j = d ∧ p = DD a v j h}

/-- coefficients of `[n]_q!`. -/
def cnt : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n + 1, d => ∑ k ∈ range (n + 1), if k ≤ d then cnt n (d - k) else 0

/-- the nonresonance condition. -/
def Good {n : ℕ} (a : ℂ) (v : Fin n → ℂ) : Prop :=
  ∀ J : Finset (Fin n), J.Nonempty → ∀ s : ℕ, a * s + ∑ i ∈ J, v i = 0 → s < J.card

/-- product of the first `k` variables. -/
def zT (n k : ℕ) : MvPolynomial (Fin n) ℂ := ∏ i ∈ univ.filter (fun i : Fin n => i.val < k), X i

lemma zT_succ {n : ℕ} (k : Fin n) : zT n (k + 1) = X k * zT n k := by
  unfold zT
  rw [← Finset.prod_insert (by simp)]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

lemma zT_zero (n : ℕ) : zT n 0 = 1 := by simp [zT]

lemma X_pderiv_zT {n : ℕ} (k : ℕ) (i : Fin n) :
    X i * pderiv i (zT n k) = if i.val < k then zT n k else 0 := by
  induction k with
  | zero => simp [zT_zero]
  | succ k ih =>
    by_cases hk : k < n
    · have := zT_succ (⟨k, hk⟩ : Fin n)
      simp only at this
      rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      by_cases hik : i = ⟨k, hk⟩
      · subst hik
        simp only [pderiv_X_self, mul_one, lt_add_iff_pos_right, zero_lt_one, ite_true]
        have h0 : X ⟨k, hk⟩ * pderiv ⟨k, hk⟩ (zT n k) = 0 := by rw [ih]; simp
        linear_combination (X ⟨k, hk⟩) * h0
      · have h1 : i.val ≠ k := fun h => hik (Fin.ext h)
        rw [pderiv_X_of_ne (Ne.symm hik)]
        have : (i.val < k + 1) ↔ i.val < k := by omega
        simp only [this]
        split_ifs at ih ⊢ <;> linear_combination (X ⟨k, hk⟩) * ih
    · have : zT n (k + 1) = zT n k := by
        unfold zT; congr 1; ext i; have := i.2; simp; omega
      rw [this, ih]
      have := i.2
      have h1 : i.val < k := by omega
      have h2 : i.val < k + 1 := by omega
      simp [h1, h2]

lemma zT_hom (n k : ℕ) (hk : k ≤ n) : IsHomogeneous (zT n k) k := by
  induction k with
  | zero => rw [zT_zero]; exact isHomogeneous_one _ _
  | succ k ih =>
    have := zT_succ (⟨k, hk⟩ : Fin n)
    simp only at this
    rw [this, add_comm]
    exact (isHomogeneous_X _ _).mul (ih (by omega))

lemma X_dvd_pow_pderiv {n : ℕ} (k : Fin n) (j : ℕ) (w : MvPolynomial (Fin n) ℂ)
    (hw : X k * pderiv k w = 0) (a : ℂ) (v : Fin n → ℂ) :
    th a v k (X k ^ j * w) = C (a * j + v k) * (X k ^ j * w) := by
  rw [th_apply, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, C_add, C_mul, map_natCast]
  rcases j with _ | j
  · simp only [pow_zero, one_mul]; push_cast
    linear_combination (C a) * hw
  · simp only [Nat.add_sub_cancel]
    linear_combination (C a * X k ^ (j+1)) * hw

/-- the shifted parameter after removal of variable `k`. -/
def vs {n : ℕ} (a : ℂ) (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : Fin n → ℂ :=
  fun l => v (k.succAbove l) + if (k.succAbove l).val < k.val then a else 0

lemma Good.vs {n : ℕ} {a : ℂ} {v : Fin (n + 1) → ℂ} (h : Good a v) (k : Fin (n + 1)) :
    Good a (vs a v k) := by
  intro J hJ s hs
  have := h (J.map k.succAboveEmb) (hJ.map) (s + (J.filter (fun l => (k.succAbove l).val < k.val)).card) ?_
  · rw [card_map] at this; omega
  · rw [sum_map, ← hs]
    simp only [Swarm.vs, sum_add_distrib, Finset.sum_ite, sum_const_zero, sum_const, nsmul_eq_mul]
    push_cast
    have : ∀ x, k.succAboveEmb x = k.succAbove x := fun _ => rfl
    simp only [this]
    ring

lemma th_rename {n : ℕ} (a : ℂ) (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (l : Fin n)
    (q : MvPolynomial (Fin n) ℂ) :
    th a v (k.succAbove l) (zT (n+1) k * rename k.succAbove q)
      = zT (n+1) k * rename k.succAbove (th a (vs a v k) l q) := by
  rw [th_apply, th_apply, Derivation.leibniz, pderiv_rename Fin.succAbove_right_injective]
  have h := X_pderiv_zT k.val (k.succAbove l)
  simp only [smul_eq_mul, map_add, map_mul, rename_C, rename_X, vs]
  split_ifs at h ⊢
  · linear_combination (C a * rename k.succAbove q) * h
  · simp only [map_zero, add_zero]
    linear_combination (C a * rename k.succAbove q) * h

lemma DD_rename {n : ℕ} (a : ℂ) (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (j : ℕ)
    (h : MvPolynomial (Fin n) ℂ) :
    DD a v (j + 1) (zT (n+1) k * rename k.succAbove h)
      = zT (n+1) k * rename k.succAbove (DD a (vs a v k) (j + 1) h)
        + zT (n+1) (k + 1) * (C (a * (j + 1 : ℕ) + v k) * (X k ^ j * rename k.succAbove h)) := by
  rw [DD_apply, Fin.sum_univ_succAbove _ k, DD_apply, map_sum, Finset.mul_sum, add_comm (th a v k _)]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← th_rename]
    congr 1
    simp only [map_mul, map_pow, rename_X]; ring
  · rw [X_dvd_pow_pderiv, zT_succ]
    · ring
    · have h1 := X_pderiv_zT k.val k
      rw [Derivation.leibniz]
      have h2 : pderiv k (rename k.succAbove h) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars
        intro hk
        have := vars_rename k.succAbove h hk
        simp at this
      rw [h2]
      simp only [lt_irrefl, ite_false] at h1
      simp only [smul_eq_mul, mul_zero, zero_add]
      linear_combination (rename k.succAbove h) * h1

lemma DD_zero {n : ℕ} (a : ℂ) (v : Fin n → ℂ) (d : ℕ) (g : MvPolynomial (Fin n) ℂ)
    (hg : IsHomogeneous g d) : DD a v 0 g = C (a * d + ∑ i, v i) * g := by
  rw [DD_apply]
  simp only [pow_zero, one_mul, th_apply, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hg.sum_X_mul_pderiv]
  simp only [nsmul_eq_mul, C_add, C_mul, map_sum, map_natCast]
  ring

lemma mem_II {n : ℕ} (a : ℂ) (v : Fin n → ℂ) {j e d : ℕ} {h : MvPolynomial (Fin n) ℂ}
    (hj : 1 ≤ j) (hh : IsHomogeneous h e) (hd : e + j = d) : DD a v j h ∈ II a v d :=
  Submodule.subset_span ⟨j, e, h, hj, hh, hd, rfl⟩

lemma esymm_hom (n k : ℕ) : IsHomogeneous (esymm (Fin n) ℂ k) k := by
  unfold esymm
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have := IsHomogeneous.prod t (fun i => (X i : MvPolynomial (Fin n) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X _ i)
  simpa [(mem_powersetCard.1 ht).2] using this

lemma key {n : ℕ} (hn : 0 < n) (a : ℂ) (v : Fin n → ℂ) (h : Good a v) (e d : ℕ) (hd : e + n = d)
    (g : MvPolynomial (Fin n) ℂ) (hg : IsHomogeneous g e) : zT n n * g ∈ II a v d := by
  have hz : zT n n = esymm (Fin n) ℂ n := by
    unfold zT esymm
    have : powersetCard n (univ : Finset (Fin n)) = {univ} := by
      have h := powersetCard_self (univ : Finset (Fin n))
      rwa [Finset.card_fin] at h
    rw [this]; simp
  by_cases hw : a * d + ∑ i, v i = 0
  · have := h univ ⟨⟨0, hn⟩, mem_univ _⟩ d hw
    simp at this; omega
  have hzg : IsHomogeneous (esymm (Fin n) ℂ n * g) d := by
    rw [← hd, add_comm]; exact (esymm_hom n n).mul hg
  have hrel : ∀ i : Fin n, ∑ j ∈ range (n + 1),
      (-1 : MvPolynomial (Fin n) ℂ) ^ (n - j) * (esymm (Fin n) ℂ j * X i ^ (n - j)) = 0 := by
    intro i
    have h1 := congrArg (Polynomial.eval (-X i)) (prod_C_add_X_eq_sum_esymm ℂ (Fin n))
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (mem_univ i) (by simp), Polynomial.eval_sum',
      Fintype.card_fin] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [neg_pow (X i)]; ring
  have hsum : ∑ j ∈ range (n + 1), (-1 : ℂ) ^ (n - j) • DD a v (n - j) (esymm (Fin n) ℂ j * g) = 0 := by
    simp only [DD_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [← map_smul]
    rw [← map_sum]
    convert map_zero (th a v i)
    have := congrArg (· * g) (hrel i)
    simp only [zero_mul, Finset.sum_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul]; simp only [map_pow, map_neg, map_one]; ring
  rw [Finset.sum_range_succ, show DD a v (n - n) = DD a v 0 by rw [Nat.sub_self], DD_zero a v d _ hzg] at hsum
  have h2 : (-1 : ℂ) ^ (n - n) • (C (a * d + ∑ i, v i) * (esymm (Fin n) ℂ n * g)) ∈ II a v d := by
    rw [eq_neg_of_add_eq_zero_right hsum]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
    have hj' := mem_range.1 hj
    exact mem_II a v (by omega) ((esymm_hom n j).mul hg) (by omega)
  rw [← smul_eq_C_mul, smul_smul] at h2
  rw [hz]
  exact (Submodule.smul_mem_iff _ (mul_ne_zero (pow_ne_zero _ (by norm_num)) hw)).1 h2

theorem upper : ∀ (n : ℕ) (a : ℂ) (v : Fin n → ℂ), Good a v → ∀ d, ∃ V : Submodule ℂ (MvPolynomial (Fin n) ℂ),
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ cnt n d ∧ homogeneousSubmodule (Fin n) ℂ d ≤ V ⊔ II a v d
  | 0, a, v, _, d => by
    by_cases hd : d = 0
    · refine ⟨Submodule.span ℂ {1}, inferInstance, ?_, ?_⟩
      · simpa [cnt, hd] using finrank_span_le_card (R := ℂ) ({1} : Set (MvPolynomial (Fin 0) ℂ))
      · intro p _
        refine Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨p.coeff 0, ?_⟩)
        rw [smul_eq_C_mul, mul_one]; exact (eq_C_of_isEmpty p).symm
    · refine ⟨⊥, inferInstance, by simp, ?_⟩
      intro p hp
      by_contra hne
      have hp0 : p ≠ 0 := fun h => hne (h ▸ Submodule.zero_mem _)
      exact hd (((mem_homogeneousSubmodule _ _).1 hp).inj_right (isHomogeneous_of_isEmpty (f := p)) hp0)
  | n + 1, a, v, hv, d => by
    have claim : ∀ r m : ℕ, m + r = n + 1 → ∃ V : Submodule ℂ (MvPolynomial (Fin (n+1)) ℂ),
        FiniteDimensional ℂ V ∧
        Module.finrank ℂ V ≤ ∑ k ∈ Ico m (n + 1), (if k ≤ d then cnt n (d - k) else 0) ∧
        ∀ e g, e + m = d → IsHomogeneous g e → zT (n+1) m * g ∈ V ⊔ II a v d := by
      intro r
      induction r with
      | zero =>
        intro m hm
        obtain rfl : m = n + 1 := by omega
        exact ⟨⊥, inferInstance, by simp, fun e g he hg => Submodule.mem_sup_right
          (key (Nat.succ_pos n) a v hv e d he g hg)⟩
      | succ r ih =>
        intro m hm
        obtain ⟨V, hVf, hVr, hV⟩ := ih (m + 1) (by omega)
        by_cases hmd : m ≤ d
        swap
        · refine ⟨V, hVf, hVr.trans ?_, fun e g he => by omega⟩
          exact Finset.sum_le_sum_of_subset (Ico_subset_Ico_left (by omega))
        let k : Fin (n + 1) := ⟨m, by omega⟩
        obtain ⟨U, hUf, hUr, hU⟩ := upper n a (vs a v k) (hv.vs k) (d - m)
        let φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin (n+1)) ℂ :=
          (LinearMap.mulLeft ℂ (zT (n+1) m)).comp (rename k.succAbove).toLinearMap
        have hφ : ∀ q, φ q = zT (n+1) m * rename k.succAbove q := fun q => rfl
        refine ⟨U.map φ ⊔ V, inferInstance, ?_, ?_⟩
        · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < n + 1), ite_eq_left hmd]
          exact add_le_add ((Submodule.finrank_map_le _ _).trans hUr) hVr
        · have step1 : ∀ q, IsHomogeneous q (d - m) → φ q ∈ U.map φ ⊔ V ⊔ II a v d := by
            intro q hq
            obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hU ((mem_homogeneousSubmodule _ _).2 hq))
            rw [map_add]
            refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
              (Submodule.mem_map_of_mem hu))) ?_
            suffices h : II a (vs a v k) (d - m) ≤ (U.map φ ⊔ V ⊔ II a v d).comap φ from h hw
            refine Submodule.span_le.2 ?_
            rintro _ ⟨j, e, h, hj, hh, he, rfl⟩
            obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [SetLike.mem_coe, Submodule.mem_comap]
            have hD := DD_rename a v k j h
            rw [hφ]
            have : zT (n+1) m = zT (n+1) k := rfl
            rw [this, eq_sub_of_add_eq hD.symm]
            have hre : IsHomogeneous (rename k.succAbove h) e := hh.rename_isHomogeneous
            refine Submodule.sub_mem _ (Submodule.mem_sup_right (mem_II a v hj
              ((zT_hom (n+1) m (by omega)).mul hre) (by omega))) ?_
            refine (sup_le_sup_right (le_sup_right : V ≤ U.map φ ⊔ V) (II a v d)) (hV (e + j) _ (by omega) ?_)
            have := (isHomogeneous_C (Fin (n+1)) (a * (j + 1 : ℕ) + v k)).mul
              ((isHomogeneous_X_pow (R := ℂ) k j).mul hre)
            rwa [zero_add, add_comm j e] at this
          intro e g he hg
          have hge : ∀ s ∈ g.support, s.degree = e := by
            intro s hs
            by_contra hne
            exact (mem_support_iff.1 hs) (hg.coeff_eq_zero hne)
          rw [← support_sum_monomial_coeff g, Finset.mul_sum]
          refine Submodule.sum_mem _ fun s hs => ?_
          have hsd := hge s hs
          generalize g.coeff s = c
          by_cases hsk : s k = 0
          · let s' : Fin n →₀ ℕ := s.comapDomain k.succAbove Fin.succAbove_right_injective.injOn
            have hs' : s'.mapDomain k.succAbove = s := by
              refine Finsupp.mapDomain_comapDomain _ Fin.succAbove_right_injective _ ?_
              intro i hi
              have : i ≠ k := by rintro rfl; exact (Finsupp.mem_support_iff.1 hi) hsk
              exact Fin.exists_succAbove_eq this
            have hm1 : monomial s c = rename k.succAbove (monomial s' c) := by
              rw [rename_monomial, hs']
            have := step1 (monomial s' c) ?_
            · rwa [hφ, ← hm1] at this
            · rw [← IsHomogeneous.rename_isHomogeneous_iff (f := k.succAbove) Fin.succAbove_right_injective, ← hm1]
              exact isHomogeneous_monomial _ (by omega)
          · have hle : Finsupp.single k 1 ≤ s := by
              rw [Finsupp.single_le_iff]; omega
            have hm1 : monomial s c = X k * monomial (s - Finsupp.single k 1) c := by
              rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
            have hdeg : (s - Finsupp.single k 1).degree + 1 = e := by
              rw [← hsd]
              conv_rhs => rw [← tsub_add_cancel_of_le hle]
              simp
            rw [hm1, ← mul_assoc, mul_comm _ (X k)]
            have h3 := hV (s - Finsupp.single k 1).degree _ (by omega) (isHomogeneous_monomial c rfl)
            have h4 : zT (n+1) (m+1) = X k * zT (n+1) m := zT_succ k
            rw [h4] at h3
            exact (sup_le_sup_right (le_sup_right : V ≤ U.map φ ⊔ V) (II a v d)) h3
    obtain ⟨V, h1, h2, h3⟩ := claim (n + 1) 0 (by omega)
    refine ⟨V, h1, ?_, fun g hg => ?_⟩
    · rw [cnt, Finset.range_eq_Ico]; exact h2
    · have := h3 d g (by omega) ((mem_homogeneousSubmodule _ _).1 hg)
      rwa [zT_zero, one_mul] at this
end
end Swarm
