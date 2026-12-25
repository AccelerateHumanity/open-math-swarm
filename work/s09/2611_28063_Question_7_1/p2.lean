/-! ### Counting overlaps -/

theorem lower_set {N : ℕ} (D : Finset (Fin N)) (h : ∀ x ∈ D, ∀ y, y < x → y ∈ D) (x : Fin N) :
    x ∈ D ↔ (x : ℕ) < D.card := by
  constructor
  · intro hx
    have : Finset.Iic x ⊆ D := by
      intro y hy
      rcases (Finset.mem_Iic.1 hy).lt_or_eq with h1 | h1
      · exact h x hx y h1
      · rwa [h1]
    have := card_le_card this
    rw [Fin.card_Iic] at this; omega
  · intro hx
    by_contra hn
    have : D ⊆ Finset.Iio x := by
      intro y hy
      rw [Finset.mem_Iio]
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with h1 | h1
      · exact hn (h y hy x h1)
      · exact hn (h1 ▸ hy)
    have := card_le_card this
    rw [Fin.card_Iio] at this; omega

theorem lower_iff {N : ℕ} (τ : Perm (Fin N)) (D : Finset (Fin N))
    (h : ∀ x ∈ D, ∀ y, τ y < τ x → y ∈ D) (x : Fin N) : x ∈ D ↔ (τ x : ℕ) < D.card := by
  have := lower_set (D.map τ.toEmbedding) (by
    intro x hx y hy
    rw [Finset.mem_map_equiv] at hx ⊢
    exact h _ hx _ (by simpa using hy)) (τ x)
  rw [card_map] at this
  rw [← this, Finset.mem_map_equiv]; simp

theorem rank_eq {k : ℕ} (U : Perm (Fin k)) {c : ℕ} (hc : c < k) :
    ((range k).filter fun i => ext U i < ext U c).card = ext U c := by
  have h1 : ((range k).filter fun i => ext U i < ext U c).image (ext U) = range (ext U c) := by
    ext y
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨_, h⟩, rfl⟩; exact h
    · intro hy
      have hyk : y < k := lt_trans hy (ext_bound U hc)
      refine ⟨U.symm ⟨y, hyk⟩, ⟨(U.symm _).2, ?_⟩, ?_⟩ <;> rw [ext_lt U (U.symm _).2] <;> simp [hy]
  rw [← card_range (ext U c), ← h1, card_image_of_injOn]
  intro i hi j hj h
  simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hi hj
  exact ext_inj U hi.1 hj.1 h

section overlap
variable {k : ℕ}

theorem occ_ext {U : Perm (Fin k)} {v : ℕ → ℕ} {e : ℕ} (h : occ U v e) {i j : ℕ} (hi : i < k)
    (hj : j < k) : v (e + i) < v (e + j) ↔ ext U i < ext U j := by
  rw [ext_lt U hi, ext_lt U hj, Fin.val_fin_lt]; exact h ⟨i, hi⟩ ⟨j, hj⟩

theorem occ_of_ext {U : Perm (Fin k)} {v : ℕ → ℕ} {e : ℕ}
    (h : ∀ i j, i < k → j < k → (v (e + i) < v (e + j) ↔ ext U i < ext U j)) : occ U v e := by
  intro s t
  have := h s t s.2 t.2
  rwa [ext_lt U s.2, ext_lt U t.2, Fin.val_fin_lt] at this

/-- Probability of `U` at `0` and `V` at `d` in `k+d` observations. -/
noncomputable def pu (U V : Perm (Fin k)) (d : ℕ) : ℚ :=
  ex (k + d) (fun v => ind (occ U v 0) * ind (occ V v d))

open Classical in
/-- The orderings with `U` at `0` and `V` at `d`. -/
noncomputable def cset (U V : Perm (Fin k)) (d : ℕ) : Finset (Perm (Fin (k + d))) :=
  univ.filter fun σ => occ U (ext σ) 0 ∧ occ V (ext σ) d

theorem pu_eq (U V : Perm (Fin k)) (d : ℕ) :
    pu U V d = ((cset U V d).card : ℚ) / (k + d).factorial := by
  unfold pu ex cset
  congr 1
  rw [card_filter]; push_cast
  refine sum_congr rfl fun σ _ => ?_
  rw [← ind_and]; unfold ind; congr

/-- the exclusive positions -/
def ps (k d i : ℕ) : ℕ := if i < d then i else k + (i - d)

theorem exists_phi {d : ℕ} (hd : d < k) (σ : Perm (Fin (k + d))) :
    ∃ τ : Perm (Fin (d + d)), ∀ i j, i < d + d → j < d + d →
      (ext σ (ps k d i) < ext σ (ps k d j) ↔ ext τ i < ext τ j) := by
  refine exists_std (fun i => ext σ (ps k d i)) fun i j hi hj h => ?_
  have h1 : ∀ i < d + d, ps k d i < k + d := by intro i hi; unfold ps; split_ifs <;> omega
  have := ext_inj σ (h1 i hi) (h1 j hj) h
  unfold ps at this
  split_ifs at this <;> omega

/-- the relative order of the exclusive entries -/
noncomputable def phi {d : ℕ} (hd : d < k) (σ : Perm (Fin (k + d))) : Perm (Fin (d + d)) :=
  (exists_phi hd σ).choose

theorem phi_spec {d : ℕ} (hd : d < k) (σ : Perm (Fin (k + d))) {i j : ℕ} (hi : i < d + d)
    (hj : j < d + d) : ext σ (ps k d i) < ext σ (ps k d j) ↔ ext (phi hd σ) i < ext (phi hd σ) j :=
  (exists_phi hd σ).choose_spec i j hi hj

theorem mem_cset {U V : Perm (Fin k)} {d : ℕ} {σ : Perm (Fin (k + d))} :
    σ ∈ cset U V d ↔ occ U (ext σ) 0 ∧ occ V (ext σ) d := by simp [cset]

theorem phi_inj {U V : Perm (Fin k)} {d : ℕ} (hd : d < k) :
    Set.InjOn (phi hd) (cset U V d : Set (Perm (Fin (k + d)))) := by
  intro σ hσ σ' hσ' h
  rw [mem_coe, mem_cset] at hσ hσ'
  have cross : ∀ i j, i < d → k ≤ j → j < k + d →
      ((ext σ i < ext σ j ↔ ext σ' i < ext σ' j) ∧ (ext σ j < ext σ i ↔ ext σ' j < ext σ' i)) := by
    intro i j hi hj hj'
    have e1 : ps k d i = i := by simp [ps, hi]
    have e2 : ps k d (d + (j - k)) = j := by
      unfold ps; rw [ite_eq_right (by omega)]; omega
    have a := phi_spec hd σ (i := i) (j := d + (j - k)) (by omega) (by omega)
    have b := phi_spec hd σ' (i := i) (j := d + (j - k)) (by omega) (by omega)
    have a' := phi_spec hd σ (i := d + (j - k)) (j := i) (by omega) (by omega)
    have b' := phi_spec hd σ' (i := d + (j - k)) (j := i) (by omega) (by omega)
    rw [e1, e2] at a b a' b'
    rw [h] at a a'
    exact ⟨a.trans b.symm, a'.trans b'.symm⟩
  apply perm_eq_of_ext
  intro i j hi hj
  by_cases h1 : i < k ∧ j < k
  · have a := occ_ext hσ.1 h1.1 h1.2
    have b := occ_ext hσ'.1 h1.1 h1.2
    rw [zero_add, zero_add] at a b
    exact a.trans b.symm
  by_cases h2 : d ≤ i ∧ d ≤ j
  · have a := occ_ext hσ.2 (i := i - d) (j := j - d) (by omega) (by omega)
    have b := occ_ext hσ'.2 (i := i - d) (j := j - d) (by omega) (by omega)
    rw [show d + (i - d) = i by omega, show d + (j - d) = j by omega] at a b
    exact a.trans b.symm
  by_cases h3 : i < d
  · exact (cross i j h3 (by omega) hj).1
  · exact (cross j i (by omega) (by omega) hi).2

theorem half_bound (U V : Perm (Fin k)) {d : ℕ} (hd : d < k) :
    (cset U V d).card ≤ (d + d).choose d ∧
    ((∃ c, d ≤ c ∧ c < k ∧ ext U c ≠ ext V (c - d)) →
      2 * (cset U V d).card ≤ (d + d).choose d) := by
  classical
  obtain ⟨p1, hp1⟩ := exists_std (m := d) (ext U) fun i j hi hj h =>
    ext_inj U (by omega) (by omega) h
  obtain ⟨p2, hp2⟩ := exists_std (m := d) (fun i => ext V (k - d + i)) fun i j hi hj h => by
    have := ext_inj V (i := k - d + i) (j := k - d + j) (by omega) (by omega) h; omega
  let Q : Finset (Perm (Fin (d + d))) := univ.filter fun τ => occ p1 (ext τ) 0 ∧ occ p2 (ext τ) d
  have hQ : Q.card = (d + d).choose d := by
    have e1 : ex (d + d) (fun v => ind (occ p1 v 0) * ind (occ p2 v d)) =
        1 / d.factorial * (1 / d.factorial) := by
      nth_rewrite 1 [← ex_occ p1]
      rw [← ex_occ p2, ← ex_block (n := d + d) le_rfl (dep_occ p1 (by omega)) (dep_occ p2 (by omega))]
      refine ex_congr _ fun σ => ?_
      rw [ind_congr (occ_shift p2 _ _ _)]; simp
    have e2 : ex (d + d) (fun v => ind (occ p1 v 0) * ind (occ p2 v d)) =
        (Q.card : ℚ) / (d + d).factorial := by
      unfold ex
      congr 1
      rw [card_filter]; push_cast
      refine sum_congr rfl fun σ _ => ?_
      rw [← ind_and]; unfold ind; congr
    have e3 := Nat.add_choose_mul_factorial_mul_factorial d d
    have : ((d + d).choose d : ℚ) * d.factorial * d.factorial = (d + d).factorial := by
      exact_mod_cast e3
    rw [e2] at e1
    have a1 : (d.factorial : ℚ) ≠ 0 := by positivity
    have a2 : ((d + d).factorial : ℚ) ≠ 0 := by positivity
    field_simp at e1
    have : (Q.card : ℚ) = (d + d).choose d := by
      apply mul_right_cancel₀ (pow_ne_zero 2 a1)
      rw [e1, ← this]; ring
    exact_mod_cast this
  have ps1 : ∀ i < d, ps k d i = i := by intro i hi; simp [ps, hi]
  have ps2 : ∀ i, ps k d (d + i) = k + i := by intro i; simp [ps]
  have memQ : ∀ σ ∈ cset U V d, phi hd σ ∈ Q := by
    intro σ hσ
    rw [mem_cset] at hσ
    simp only [Q, mem_filter, mem_univ, true_and]
    constructor
    · apply occ_of_ext; intro i j hi hj
      rw [zero_add, zero_add, ← phi_spec hd σ (by omega) (by omega), ps1 i hi, ps1 j hj, ← hp1 i j hi hj]
      simpa using occ_ext hσ.1 (i := i) (j := j) (by omega) (by omega)
    · apply occ_of_ext; intro i j hi hj
      rw [← phi_spec hd σ (by omega) (by omega), ps2, ps2, ← hp2 i j hi hj]
      have := occ_ext hσ.2 (i := k - d + i) (j := k - d + j) (by omega) (by omega)
      rwa [show d + (k - d + i) = k + i by omega, show d + (k - d + j) = k + j by omega] at this
  refine ⟨?_, ?_⟩
  · rw [← hQ]
    exact card_le_card_of_injOn _ memQ (phi_inj hd)
  rintro ⟨c, hc1, hc2, hc3⟩
  -- the involution exchanging the two blocks
  let kf : Fin (d + d) → Fin (d + d) := fun i =>
    if h : (i : ℕ) < d then ⟨d + p2.symm (p1 ⟨i, h⟩), by omega⟩
    else ⟨p1.symm (p2 ⟨i - d, by omega⟩), by omega⟩
  have hkf : Function.Involutive kf := by
    intro i
    by_cases h : (i : ℕ) < d
    · apply Fin.ext; simp [kf, h]
    · apply Fin.ext; simp [kf, h]; omega
  let κ : Perm (Fin (d + d)) := hkf.toPerm
  have κ1 : ∀ i (hi : i < d), ext κ i = d + p2.symm (p1 ⟨i, hi⟩) := by
    intro i hi
    rw [ext_lt _ (by omega : i < d + d)]
    simp [κ, kf, hi]
  have κ2 : ∀ i (hi : i < d), ext κ (d + i) = p1.symm (p2 ⟨i, hi⟩) := by
    intro i hi
    rw [ext_lt _ (by omega : d + i < d + d)]
    simp [κ, kf]
  have hmul : ∀ (τ : Perm (Fin (d + d))) i, i < d + d → ext (τ * κ) i = ext τ (ext κ i) := by
    intro τ i hi
    rw [ext_lt _ hi, ext_lt κ hi, ext_lt τ (κ _).2]; rfl
  have memQ2 : ∀ σ ∈ cset U V d, phi hd σ * κ ∈ Q := by
    intro σ hσ
    have := memQ σ hσ
    simp only [Q, mem_filter, mem_univ, true_and] at this ⊢
    constructor
    · apply occ_of_ext; intro i j hi hj
      rw [zero_add, zero_add, hmul _ _ (by omega), hmul _ _ (by omega), κ1 i hi, κ1 j hj,
        occ_ext this.2 (p2.symm _).2 (p2.symm _).2, ext_lt p2 (p2.symm _).2,
        ext_lt p2 (p2.symm _).2, ext_lt p1 hi, ext_lt p1 hj]
      simp
    · apply occ_of_ext; intro i j hi hj
      have h1 := occ_ext this.1 (p1.symm (p2 ⟨i, hi⟩)).2 (p1.symm (p2 ⟨j, hj⟩)).2
      rw [zero_add, zero_add] at h1
      rw [hmul _ _ (by omega), hmul _ _ (by omega), κ2 i hi, κ2 j hj, h1,
        ext_lt p1 (p1.symm _).2, ext_lt p1 (p1.symm _).2, ext_lt p2 hi, ext_lt p2 hj]
      simp
  have disj : ∀ σ ∈ cset U V d, ∀ σ' ∈ cset U V d, phi hd σ' ≠ phi hd σ * κ := by
    intro σ hσ σ' hσ' heq
    rw [mem_cset] at hσ hσ'
    let L : Finset (Fin (d + d)) := univ.filter fun p => ext σ (ps k d p) < ext σ c
    have side1 : ∀ s : Perm (Fin (k + d)), occ U (ext s) 0 → ∀ i < d,
        (ext s (ps k d i) < ext s c ↔ ext U i < ext U c) := by
      intro s hs i hi
      rw [ps1 i hi]
      simpa using occ_ext hs (i := i) (j := c) (by omega) (by omega)
    have side2 : ∀ s : Perm (Fin (k + d)), occ V (ext s) d → ∀ i < d,
        (ext s (ps k d (d + i)) < ext s c ↔ ext V (k - d + i) < ext V (c - d)) := by
      intro s hs i hi
      rw [ps2]
      have := occ_ext hs (i := k - d + i) (j := c - d) (by omega) (by omega)
      rwa [show d + (k - d + i) = k + i by omega, show d + (c - d) = c by omega] at this
    have L' : ∀ p : Fin (d + d), p ∈ L ↔ ext σ' (ps k d p) < ext σ' c := by
      intro p
      simp only [L, mem_filter, mem_univ, true_and]
      by_cases hp : (p : ℕ) < d
      · rw [side1 σ hσ.1 p hp, side1 σ' hσ'.1 p hp]
      · have e : (p : ℕ) = d + (p - d) := by omega
        rw [e, side2 σ hσ.2 _ (by omega), side2 σ' hσ'.2 _ (by omega)]
    have l1 : ∀ p, p ∈ L ↔ (phi hd σ p : ℕ) < L.card := lower_iff _ L (by
      intro x hx y hy
      simp only [L, mem_filter, mem_univ, true_and] at hx ⊢
      refine lt_trans ?_ hx
      rw [phi_spec hd σ y.2 x.2, ext_lt _ y.2, ext_lt _ x.2]; exact hy)
    have l2 : ∀ p, p ∈ L ↔ (phi hd σ' p : ℕ) < L.card := lower_iff _ L (by
      intro x hx y hy
      rw [L'] at hx ⊢
      refine lt_trans ?_ hx
      rw [phi_spec hd σ' y.2 x.2, ext_lt _ y.2, ext_lt _ x.2]; exact hy)
    have l3 : ∀ p, p ∈ L ↔ κ p ∈ L := by
      intro p; rw [l2, l1, heq]; rfl
    have cardeq : ((range d).filter fun i => ext U i < ext U c).card =
        ((range d).filter fun i => ext V (k - d + i) < ext V (c - d)).card := by
      refine card_bij (fun i hi => (p2.symm (p1 ⟨i, by
        rw [mem_filter, mem_range] at hi; exact hi.1⟩) : ℕ)) ?_ ?_ ?_
      · intro i hi
        rw [mem_filter, mem_range] at hi ⊢
        refine ⟨(p2.symm _).2, ?_⟩
        rw [← side2 σ hσ.2 _ (p2.symm _).2]
        have a : (⟨i, by omega⟩ : Fin (d + d)) ∈ L := by
          simp only [L, mem_filter, mem_univ, true_and]
          rw [side1 σ hσ.1 i hi.1]; exact hi.2
        rw [l3] at a
        simp only [L, mem_filter, mem_univ, true_and] at a
        have b := κ1 i hi.1
        rw [ext_lt _ (by omega : i < d + d)] at b
        rwa [b] at a
      · intro i hi j hj h
        have := p1.injective (p2.symm.injective (Fin.ext h))
        simpa using this
      · intro j hj
        rw [mem_filter, mem_range] at hj
        have a : (⟨d + j, by omega⟩ : Fin (d + d)) ∈ L := by
          simp only [L, mem_filter, mem_univ, true_and]
          rw [side2 σ hσ.2 j hj.1]; exact hj.2
        rw [l3] at a
        simp only [L, mem_filter, mem_univ, true_and] at a
        have b := κ2 j hj.1
        rw [ext_lt _ (by omega : d + j < d + d)] at b
        rw [b, side1 σ hσ.1 _ (p1.symm _).2] at a
        refine ⟨p1.symm (p2 ⟨j, hj.1⟩), ?_, ?_⟩
        · rw [mem_filter, mem_range]; exact ⟨(p1.symm _).2, a⟩
        · simp
    have r1 := rank_eq U hc2
    have r2 := rank_eq V (c := c - d) (by omega)
    have s1 : ((range k).filter fun i => ext U i < ext U c).card =
        ((range d).filter fun i => ext U i < ext U c).card +
        ((range (k - d)).filter fun i => ext V i < ext V (c - d)).card := by
      conv_lhs => rw [show k = d + (k - d) by omega]
      simp only [card_filter]
      rw [sum_range_add]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have a := occ_ext hσ.1 (i := d + i) (j := c) (by omega) (by omega)
      have b := occ_ext hσ.2 (i := i) (j := c - d) (by omega) (by omega)
      rw [show d + (c - d) = c by omega] at b
      rw [zero_add, zero_add] at a
      simp only [← a, ← b]
    have s2 : ((range k).filter fun i => ext V i < ext V (c - d)).card =
        ((range (k - d)).filter fun i => ext V i < ext V (c - d)).card +
        ((range d).filter fun i => ext V (k - d + i) < ext V (c - d)).card := by
      conv_lhs => rw [show k = (k - d) + d by omega]
      simp only [card_filter]
      rw [sum_range_add]
    apply hc3
    omega
  have hu : ((cset U V d).image (phi hd) ∪ (cset U V d).image fun σ => phi hd σ * κ) ⊆ Q := by
    intro τ hτ
    rcases mem_union.1 hτ with h | h <;> obtain ⟨σ, h1, rfl⟩ := mem_image.1 h
    exacts [memQ σ h1, memQ2 σ h1]
  have := card_le_card hu
  rw [card_union_of_disjoint, card_image_of_injOn (phi_inj hd), card_image_of_injOn, hQ] at this
  · omega
  · intro a ha b hb h
    exact phi_inj hd ha hb (mul_right_cancel h)
  · rw [disjoint_left]
    intro τ h1 h2
    obtain ⟨σ', a1, rfl⟩ := mem_image.1 h1
    obtain ⟨σ, a2, h3⟩ := mem_image.1 h2
    exact disj σ a2 σ' a1 h3.symm

end overlap
