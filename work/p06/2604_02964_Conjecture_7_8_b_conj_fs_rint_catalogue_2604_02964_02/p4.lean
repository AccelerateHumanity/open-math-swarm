
/-! ### From the automaton to `Lev_n` -/

/-- The conditions describing the pairs `(c, I)` coming from `Lev_{k+1}`. -/
structure FI (k : ℕ) (c : Perm ℕ) (I : Finset ℕ) : Prop where
  bool : IsBoolean (k + 1) c
  sub : ∀ i ∈ I, i < k
  edge : ∀ i ∈ I, c i < c (i + 1)
  con : ∀ e ≤ k, e ∉ I → c (prv I e) ≤ c e

/-- The accepting states. -/
def acc : Lab → Bool
  | .s0 | .s1 | .d0 | .e0 => true
  | _ => false

lemma acc_iff {k} {x : Conf} (hx : x ∈ confs k) : acc x.l = true ↔ FI k x.c x.I := by
  obtain ⟨h1, h2, -⟩ := sound x hx
  have hc := bool_mem h1.bool
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := facts (I := x.I) hc
  have key : acc x.l = true ↔ (fst x.I k < k → x.c (k - 1) < x.c k) ∧ x.c (prv x.I k) ≤ x.c k := by
    unfold St at h2
    cases hl : x.l <;> rw [hl] at h2 <;> simp only [Corr, acc] at h2 ⊢ <;> simp <;> omega
  rw [key]
  constructor
  · rintro ⟨k1, k2⟩
    refine ⟨h1.bool, h1.sub, fun i hi => ?_, fun e he heI => ?_⟩
    · have := h1.sub i hi
      rcases Nat.lt_or_ge (i + 1) k with h | h
      · exact h1.edge i hi h
      · obtain rfl : k = i + 1 := by omega
        apply k1
        rw [fst, ite_eq_left hi]; have := fst_le x.I i; omega
    · rcases Nat.lt_or_ge e k with h | h
      · exact h1.con e h heI
      · obtain rfl : e = k := by omega
        exact k2
  · intro h
    refine ⟨fun hf => ?_, h.con k le_rfl fun hk => by have := h.sub k hk; omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    apply h.edge
    by_contra hi
    have := fst_succ (i := i) hi
    omega

lemma mono_block {c : Perm ℕ} {I} (h : ∀ i ∈ I, c i < c (i + 1)) {e t} (h1 : fst I e ≤ t)
    (h2 : t ≤ e) : c (fst I e) ≤ c t := by
  induction t, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have := ih (by omega)
    have := h t (mem_of_fst ht (by omega))
    omega

/-- The permutation attached to a configuration. -/
noncomputable def phi (c : Perm ℕ) (I : Finset ℕ) : Perm ℕ := (c * w0 I)⁻¹

lemma phi_desc {k c I} (h : FI k c I) : invDesc (k + 1) (phi c I) = I := by
  ext i
  simp only [invDesc, phi, inv_inv, Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel,
    Perm.mul_apply]
  have hrev := w0_rev I
  constructor
  · rintro ⟨hik, hlt⟩
    by_contra hi
    obtain ⟨e, h1, h2, h3⟩ := exists_end I (i + 1)
    have hf := fst_succ hi
    have r1 := rev_eq hrev hi (fst_le I i) le_rfl
    have r2 := rev_eq hrev h2 (t := i + 1) (by omega) h1
    have hek : e ≤ k := by
      by_contra hek
      have := lt_fst (I := I) (fun hk => by have := h.sub k hk; omega) (show k < e by omega)
      omega
    have hcon := h.con e hek h2
    have hp : prv I e = fst I i := by rw [prv, h3, hf, Nat.add_sub_cancel]
    rw [show w0 I i = fst I i by omega, show w0 I (i + 1) = e by omega] at hlt
    rw [hp] at hcon
    omega
  · intro hi
    refine ⟨h.sub i hi, ?_⟩
    obtain ⟨e, h1, h2, h3⟩ := exists_end I i
    have hie : i ≠ e := by rintro rfl; exact h2 hi
    have := fst_le I i
    have r1 := rev_eq hrev h2 (t := i) (by omega) h1
    have r2 := rev_eq hrev h2 (t := i + 1) (by omega) (by omega)
    have ht : w0 I (i + 1) ∈ I := mem_of_fst (I := I) (e := e) (by omega) (by omega)
    have := h.edge _ ht
    rwa [show w0 I (i + 1) + 1 = w0 I i by omega] at this

lemma w0_Sn {k I} (h : ∀ i ∈ I, i < k) : w0 I ∈ Sn (k + 1) :=
  parabolic_Sn (fun i hi => by have := h i hi; omega) (w0_longest I).1

lemma phi_mem {k c I} (h : FI k c I) : phi c I ∈ Lev (k + 1) := by
  refine ⟨Sn_inv (Sn_mul (bool_mem h.bool) (w0_Sn h.sub)), w0 I, ?_, ?_⟩
  · rw [phi_desc h]; exact w0_longest I
  · have : w0 I * phi c I = c⁻¹ := by simp [phi]
    rw [this]; exact bool_inv h.bool

lemma phi_surj {k w} (h : w ∈ Lev (k + 1)) : ∃ c I, FI k c I ∧ phi c I = w := by
  obtain ⟨hw, g, hg, hb⟩ := h
  set I := invDesc (k + 1) w with hI
  obtain rfl : g = w0 I := rev_unique (longest_rev hg) (w0_rev I)
  have hrev := w0_rev I
  have hsub : ∀ i ∈ I, i < k := fun i hi => by
    have := (Finset.mem_filter.1 hi).1; simpa using this
  have hiff : ∀ i < k, (i ∈ I ↔ w⁻¹ (i + 1) < w⁻¹ i) := fun i hi => by
    rw [hI, invDesc, Finset.mem_filter]; simp [hi]
  have hc : ∀ i, (w0 I * w)⁻¹ (w0 I i) = w⁻¹ i := fun i => by simp
  have hedge : ∀ t ∈ I, (w0 I * w)⁻¹ t < (w0 I * w)⁻¹ (t + 1) := by
    intro t ht
    obtain ⟨e, h1, h2, h3⟩ := exists_end I t
    have hte : t ≠ e := by rintro rfl; exact h2 ht
    have := fst_le I t
    have r1 := rev_eq hrev h2 (t := fst I e + e - t - 1) (by omega) (by omega)
    have r2 := rev_eq hrev h2 (t := fst I e + e - t - 1 + 1) (by omega) (by omega)
    have hi : fst I e + e - t - 1 ∈ I := mem_of_fst (I := I) (e := e) (by omega) (by omega)
    have h4 := (hiff _ (hsub _ hi)).1 hi
    rw [← hc, ← hc] at h4
    rwa [show w0 I (fst I e + e - t - 1 + 1) = t by omega,
      show w0 I (fst I e + e - t - 1) = t + 1 by omega] at h4
  refine ⟨(w0 I * w)⁻¹, I, ⟨bool_inv hb, hsub, hedge, ?_⟩, ?_⟩
  · intro e he heI
    rcases Nat.eq_zero_or_pos (fst I e) with h0 | h0
    · have h1 := mono_block hedge (I := I) (e := e) (t := e) (fst_le I e) le_rfl
      have : prv I e = fst I e := by rw [prv, h0]; rfl
      rwa [this]
    · obtain ⟨i, hi⟩ : ∃ i, fst I e = i + 1 := ⟨fst I e - 1, by omega⟩
      have h1 := fst_fst I e
      rw [hi] at h1
      have hiI := not_mem_of_fst h1
      have := fst_le I e
      have r1 := rev_eq hrev hiI (fst_le I i) le_rfl
      have r2 := rev_eq hrev heI (t := i + 1) (by omega) (by omega)
      have h4 : ¬ w⁻¹ (i + 1) < w⁻¹ i := fun h => hiI ((hiff i (by omega)).2 h)
      rw [← hc, ← hc, show w0 I i = fst I i by omega, show w0 I (i + 1) = e by omega] at h4
      have hp : prv I e = fst I i := by rw [prv, hi, Nat.add_sub_cancel]
      rw [hp]; omega
  · simp [phi]

lemma phi_inj {k c I c' I'} (h : FI k c I) (h' : FI k c' I') (he : phi c I = phi c' I') :
    c = c' ∧ I = I' := by
  have hI : I = I' := by rw [← phi_desc h, he, phi_desc h']
  subst hI
  refine ⟨?_, rfl⟩
  simpa [phi] using he

lemma lam_bound {k c I} (h : FI k c I) : k + 1 ≤ Lam 0 (phi c I) + (Rs k c I).ncard := by
  set w := phi c I with hw
  have hrev := w0_rev I
  have hwS : w ∈ Sn (k + 1) := (phi_mem h).1
  have hx : ∀ v, w (c (w0 I v)) = v := fun v => by simp [hw, phi]
  have hx' : ∀ j, c (w0 I (w j)) = j := fun j => by
    apply w.injective; rw [hx]
  set A := {j : ℕ | 0 ≤ j ∧ ∃ j' < j, w j < w j'} with hA
  set B := {j : ℕ | j ≤ k ∧ ∀ j' < j, w j' < w j} with hB
  have hAk : A ⊆ Set.Iic k := by
    rintro j ⟨-, j', h1, h2⟩
    by_contra hj
    simp only [Set.mem_Iic, not_le] at hj
    rw [hwS j (by omega)] at h2
    by_cases h3 : j' < k + 1
    · have := Sn_lt hwS h3; omega
    · rw [hwS j' (by omega)] at h2; omega
  have hAf : A.Finite := (Set.finite_Iic k).subset hAk
  have hBf : B.Finite := (Set.finite_Iic k).subset fun _ h => h.1
  have hcov : Set.Iic k ⊆ A ∪ B := by
    intro j hj
    by_cases hj' : ∃ j' < j, w j < w j'
    · exact Or.inl ⟨Nat.zero_le _, hj'⟩
    · refine Or.inr ⟨hj, fun j' h1 => ?_⟩
      have : w j' ≠ w j := fun h => by have := w.injective h; omega
      by_contra h2
      exact hj' ⟨j', h1, by omega⟩
  have hcard : (Set.Iic k).ncard = k + 1 := by
    rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
  have h1 := Set.ncard_le_ncard hcov (hAf.union hBf)
  have h2 := Set.ncard_union_le A B
  have hend : ∀ j ∈ B, w j ∉ I := by
    intro j hj hm
    have h4 := hrev.2 _ hm
    obtain ⟨e, h5, h6, h7⟩ := exists_end I (w j)
    have hne : w j ≠ e := by rintro h; rw [h] at hm; exact h6 hm
    have := fst_le I (w j)
    have r1 := rev_eq hrev h6 (t := w j) (by omega) h5
    have r2 := rev_eq hrev h6 (t := w j + 1) (by omega) (by omega)
    have h8 := h.edge _ (mem_of_fst (I := I) (e := e) (t := w0 I (w j + 1)) (by omega) (by omega))
    rw [show w0 I (w j + 1) + 1 = w0 I (w j) by omega, hx'] at h8
    have h9 := hj.2 _ h8
    rw [hx] at h9; omega
  have h3 : B.ncard ≤ (Rs k c I).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun j => fst I (w j)) ?_ ?_ (Rs_finite k c I)
    · intro j hj
      have hv := hend j hj
      have hvk := Sn_lt hwS (show j < k + 1 by have := hj.1; omega)
      have hf := fst_le I (w j)
      have r1 := rev_eq hrev hv hf le_rfl
      refine ⟨by omega, fst_fst _ _, fun u' hu' => ?_⟩
      have hcf : c (fst I (w j)) = j := by
        rw [show fst I (w j) = w0 I (w j) by omega, hx']
      have hne : c (fst I (w j)) ≠ c u' := fun h => by have := c.injective h; omega
      obtain ⟨v', rfl⟩ : ∃ v', w0 I v' = u' := ⟨(w0 I)⁻¹ u', by simp⟩
      rcases Nat.lt_or_ge (w j) v' with hvv | hvv
      · by_contra hcon
        have := hj.2 (c (w0 I v')) (by omega)
        rw [hx] at this; omega
      · have hfv := hrev.1 v'
        by_cases hsame : fst I (w j) ≤ v'
        · have h5 := fst_of hsame hvv
          have h6 : w0 I v' ≤ w j := by
            by_contra h7
            have := lt_fst hv (show w j < w0 I v' by omega)
            omega
          have := mono_block h.edge (I := I) hu'.le h6
          omega
        · exfalso
          have hpos : fst I (w j) - 1 ∉ I := by
            apply not_mem_of_fst
            rw [show fst I (w j) - 1 + 1 = fst I (w j) by omega, fst_fst]
          have := lt_fst hpos (show fst I (w j) - 1 < w0 I v' by omega)
          have := fst_le I v'
          omega
    · intro j hj j' hj' he
      simp only at he
      apply w.injective
      have a := hend j hj
      have b := hend j' hj'
      have := fst_le I (w j)
      have := fst_le I (w j')
      rcases lt_trichotomy (w j) (w j') with h | h | h
      · have := lt_fst a h; omega
      · exact h
      · have := lt_fst b h; omega
  have : Lam 0 w = A.ncard := rfl
  omega

/-! ### Conclusion -/

lemma list_sum_acc (L : List Conf) (a : ℤ) :
    ((L.filter fun x => acc x.l).map fun x => a - x.r).sum =
      a * (cn L .s0 + cn L .s1 + cn L .d0 + cn L .e0) -
        (rn L .s0 + rn L .s1 + rn L .d0 + rn L .e0) ∧
    ((L.filter fun x => acc x.l).length : ℤ) = cn L .s0 + cn L .s1 + cn L .d0 + cn L .e0 := by
  induction L with
  | nil => simp [cn, rn]
  | cons x L ih =>
    obtain ⟨l, c, I, r⟩ := x
    simp only [cn_cons, rn_cons, List.filter_cons]
    obtain ⟨h1, h2⟩ := ih
    have a1 : acc .s0 = true := rfl
    have a2 : acc .s1 = true := rfl
    have a3 : acc .d0 = true := rfl
    have a4 : acc .e0 = true := rfl
    have a5 : acc .vm = false := rfl
    have a6 : acc .vp = false := rfl
    have a7 : acc .d2 = false := rfl
    have a8 : acc .d1 = false := rfl
    have a9 : acc .e2 = false := rfl
    cases l <;> simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, ite_true, Bool.false_eq_true,
      ite_false, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      h1, h2, reduceCtorEq] <;> constructor <;> ring

lemma s0_pos (k : ℕ) : 1 ≤ N k .s0 := by
  induction k with
  | zero => have := v0; omega
  | succ k ih =>
    have h1 := (N1 k).1
    have p : ∀ t, 0 ≤ N k t := fun t => by unfold N; exact cn_nonneg _ _
    have := p .s1; have := p .d0; have := p .e0
    omega

/-- `Lev_{k+1}` is nonempty, and the total number of non-records over it is large. -/
lemma lev_count (k : ℕ) (hk : 11 ≤ k) : ∃ S : Finset (Perm ℕ), (S : Set (Perm ℕ)) = Lev (k + 1) ∧
    0 < S.card ∧ ((12501 : ℤ) * k - 380000) * S.card ≤ 20000 * ∑ w ∈ S, (Lam 0 w : ℤ) := by
  classical
  set L := (confs k).filter fun x => acc x.l with hL
  have hmem : ∀ x ∈ L, x ∈ confs k ∧ FI k x.c x.I := by
    intro x hx
    have := List.mem_filter.1 hx
    exact ⟨this.1, (acc_iff this.1).1 this.2⟩
  have hnd : (L.map fun x => phi x.c x.I).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ((confs_nodup k).filter _)
    intro x y hx hy hxy he
    exact hxy (phi_inj (hmem x hx).2 (hmem y hy).2 he)
  obtain ⟨hs, hlen⟩ := list_sum_acc (confs k) (k + 1)
  rw [← hL] at hs hlen
  have hcard : ((L.map fun x => phi x.c x.I).toFinset.card : ℤ) =
      cn (confs k) .s0 + cn (confs k) .s1 + cn (confs k) .d0 + cn (confs k) .e0 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  have hN : ∀ t, cn (confs k) t = N k t := fun t => by unfold N; rfl
  have hR : ∀ t, rn (confs k) t = R k t := fun t => by unfold R; rfl
  have p : ∀ t, 0 ≤ N k t := fun t => by rw [← hN]; exact cn_nonneg _ _
  refine ⟨(L.map fun x => phi x.c x.I).toFinset, ?_, ?_, ?_⟩
  · ext w
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact phi_mem (hmem x hx).2
    · intro hw
      obtain ⟨c, I, hF, rfl⟩ := phi_surj hw
      have hG : GI k c I := ⟨hF.bool, hF.sub, fun i hi _ => hF.edge i hi,
        fun e he h => hF.con e he.le h⟩
      obtain ⟨x, hx, rfl, rfl⟩ := complete c I hG
      exact ⟨x, List.mem_filter.2 ⟨hx, (acc_iff hx).2 hF⟩, rfl⟩
  · have := s0_pos k
    have := p .s1; have := p .d0; have := p .e0
    simp only [hN] at hcard
    omega
  · have hsum : ((k : ℤ) + 1) * (cn (confs k) .s0 + cn (confs k) .s1 + cn (confs k) .d0
        + cn (confs k) .e0) - (rn (confs k) .s0 + rn (confs k) .s1 + rn (confs k) .d0
        + rn (confs k) .e0) ≤ ∑ w ∈ (L.map fun x => phi x.c x.I).toFinset, (Lam 0 w : ℤ) := by
      rw [List.sum_toFinset _ hnd, List.map_map, ← hs]
      apply List.sum_le_sum
      intro x hx
      have h1 := lam_bound (hmem x hx).2
      have h2 := (sound x (hmem x hx).1).2.2
      simp only [Function.comp]
      omega
    rw [hcard]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 11 := ⟨k - 11, by omega⟩
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := pot m
    simp only [hN, hR, Pot] at *
    have := p .s0; have := p .s1; have := p .d0; have := p .e0
    push_cast at *
    linarith

lemma FS_ge (u v : Perm ℕ) : Lam 0 u + Lam 0 v ≤ FS u v := by
  have := Finset.le_sup (f := fun i => Lam i u + Lam i v + i)
    (Finset.mem_range.2 (show 0 < 1 + max (FS1 u) (FS1 v) by omega))
  simpa [FS] using this

/-- The mean of the forward stability grows at least like `1.2501 n`. -/
lemma mean_ge (k : ℕ) (hk : 11 ≤ k) : (1.2501 : ℝ) * k - 38 ≤ meanFS (k + 1) := by
  obtain ⟨S, hS, hpos, hle⟩ := lev_count k hk
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hle' : ((12501 : ℝ) * k - 380000) * S.card ≤ 20000 * ∑ w ∈ S, (Lam 0 w : ℝ) := by
    exact_mod_cast hle
  rw [meanFS, ← hS, ← Finset.coe_product, finsum_mem_coe_finset, Set.ncard_coe_finset,
    le_div_iff₀ (by positivity), Finset.sum_product]
  have h1 : ∑ u ∈ S, ∑ v ∈ S, ((Lam 0 u : ℝ) + Lam 0 v) ≤ ∑ u ∈ S, ∑ v ∈ S, (FS u v : ℝ) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    exact_mod_cast FS_ge u v
  refine le_trans ?_ h1
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_right hle' hc.le]

/-- Conjecture 7.8 (b) is false. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hC
  obtain ⟨m, hm⟩ := exists_nat_gt (10000 * (C + 40))
  have h1 := hn0 (max n0 (max m 11) + 1) (by omega)
  have h2 := mean_ge (max n0 (max m 11)) (by omega)
  have h3 : (m : ℝ) ≤ ((max n0 (max m 11) : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left m 11).trans (le_max_right _ _)
  simp only [norm_one, mul_one, Real.norm_eq_abs] at h1
  have h4 := (le_abs_self _).trans h1
  rw [Nat.cast_add_one] at h4
  linarith
