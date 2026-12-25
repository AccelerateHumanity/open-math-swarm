import Mathlib

namespace Swarm

open SimpleGraph

/-- A finite graph on `N` vertices is *prime* if there is a bijection `f` from its vertex set
onto `{1, ..., N}` (a prime labeling) under which adjacent vertices receive coprime labels. -/
def HasPrimeLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℕ, Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧
    ∀ u v : V, G.Adj u v → Nat.Coprime (f u) (f v)

/-- The all-sizes statement for cylinders and tori suggested by Section 8 ("Other graphs") of
"Every planar grid graph admits a prime labeling" (arXiv:2612.12601): every cylinder
`P_m □ C_{2n}` with `m, n ≥ 1` and every torus `C_{2m} □ C_{2n}` with `m, n ≥ 2` has a prime
labeling. (`cycleGraph 2` is a single edge.) -/
def Statement : Prop :=
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → HasPrimeLabeling (pathGraph m □ cycleGraph (2 * n))) ∧
  (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → HasPrimeLabeling (cycleGraph (2 * m) □ cycleGraph (2 * n)))

/-- The torus `C_4 □ C_4`, which is also the hypercube `Q_4`. -/
abbrev T44 : SimpleGraph (Fin 4 × Fin 4) := cycleGraph 4 □ cycleGraph 4

instance : DecidableRel T44.Adj := fun x y => by
  rw [boxProd_adj]; infer_instance

/-- Two distinct vertices of one colour class have at most two common non-neighbours in the
other class. -/
lemma few_common (q r : Fin 4 × Fin 4) (hqr : q ≠ r)
    (hc : (q.1.val + q.2.val) % 2 = (r.1.val + r.2.val) % 2) :
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 =>
      (p.1.val + p.2.val) % 2 ≠ (q.1.val + q.2.val) % 2 ∧ ¬ T44.Adj p q ∧ ¬ T44.Adj p r)).card
      ≤ 2 := by
  revert q r; decide +kernel

/-- Eight pairs whose sums are at most one and add up to eight all have sum one. -/
lemma eight_pairs (a b c d e f g h : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1) (hh : h ≤ 1)
    (hs : a + b + c + d + e + f + g + h = 8) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1 := by
  omega

/-- If a `0/1`-valued function on `C_4 □ C_4` has sum eight and sum at most one on every edge,
then its sum on every edge is one. -/
lemma alternating (x : Fin 4 → Fin 4 → ℕ) (hsum : ∑ i, ∑ j, x i j = 8)
    (h : ∀ i j, x i j + x i (j + 1) ≤ 1) (h' : ∀ i j, x i j + x (i + 1) j ≤ 1) :
    (∀ i j, x i j + x i (j + 1) = 1) ∧ (∀ i j, x i j + x (i + 1) j = 1) := by
  simp only [Fin.sum_univ_four] at hsum
  have r0 := eight_pairs _ _ _ _ _ _ _ _ (h 0 0) (h 0 2) (h 1 0) (h 1 2) (h 2 0) (h 2 2)
    (h 3 0) (h 3 2) (by simp only [Fin.isValue, Fin.reduceAdd, zero_add]; linarith)
  have r1 := eight_pairs _ _ _ _ _ _ _ _ (h 0 1) (h 0 3) (h 1 1) (h 1 3) (h 2 1) (h 2 3)
    (h 3 1) (h 3 3) (by simp only [Fin.isValue, Fin.reduceAdd]; linarith)
  have s0 := eight_pairs _ _ _ _ _ _ _ _ (h' 0 0) (h' 2 0) (h' 0 1) (h' 2 1) (h' 0 2) (h' 2 2)
    (h' 0 3) (h' 2 3) (by simp only [Fin.isValue, Fin.reduceAdd, zero_add]; linarith)
  have s1 := eight_pairs _ _ _ _ _ _ _ _ (h' 1 0) (h' 3 0) (h' 1 1) (h' 3 1) (h' 1 2) (h' 3 2)
    (h' 1 3) (h' 3 3) (by simp only [Fin.isValue, Fin.reduceAdd]; linarith)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := r0
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := r1
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := s0
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := s1
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> assumption
  · intro i j; fin_cases i <;> fin_cases j <;> assumption

/-- `C_4 □ C_4` has no prime labeling. -/
theorem torus_four_four_not_prime : ¬ HasPrimeLabeling T44 := by
  rintro ⟨f, hf, hadj⟩
  have hcard : Fintype.card (Fin 4 × Fin 4) = 16 := by simp
  rw [hcard] at hf
  have hinj : Function.Injective f := fun a b h => hf.injOn (Set.mem_univ _) (Set.mem_univ _) h
  have himg : Finset.univ.image f = Finset.Icc 1 16 := by
    ext k
    have := Set.ext_iff.mp hf.image_eq k
    simpa using this
  -- eight labels are even
  have hsum : ∑ v, (f v + 1) % 2 = 8 := by
    rw [← Finset.sum_image (s := Finset.univ) (g := f) (f := fun k => (k + 1) % 2)
      (fun a _ b _ h => hinj h), himg]
    decide
  -- no edge has two even labels
  have hedge : ∀ u v, T44.Adj u v → (f u + 1) % 2 + (f v + 1) % 2 ≤ 1 := by
    intro u v huv
    by_contra hcon
    have h1 : 2 ∣ f u := by omega
    have h2 : 2 ∣ f v := by omega
    have := Nat.dvd_gcd h1 h2
    rw [hadj u v huv] at this
    omega
  -- hence the parity of the labels alternates
  have hpar : ∀ v : Fin 4 × Fin 4,
      (f v + (v.1.val + v.2.val)) % 2 = f (0, 0) % 2 := by
    rw [Fintype.sum_prod_type] at hsum
    obtain ⟨k, k'⟩ := alternating (fun i j => (f (i, j) + 1) % 2) hsum
      (fun i j => hedge _ _ (by revert i j; decide +kernel))
      (fun i j => hedge _ _ (by revert i j; decide +kernel))
    -- moving to the next vertex changes the parity of the label
    have hrow : ∀ i : Fin 4, ∀ n : ℕ, ∀ hn : n < 4,
        (f (i, ⟨n, hn⟩) + n) % 2 = f (i, 0) % 2 := by
      intro i n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := k i ⟨n, by omega⟩
        have h3 : (⟨n, by omega⟩ : Fin 4) + 1 = ⟨n + 1, hn⟩ := by
          ext; simp [Fin.val_add]; omega
        rw [h3] at h2
        omega
    have hcol : ∀ n : ℕ, ∀ hn : n < 4, (f (⟨n, hn⟩, 0) + n) % 2 = f (0, 0) % 2 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := k' ⟨n, by omega⟩ 0
        have h3 : (⟨n, by omega⟩ : Fin 4) + 1 = ⟨n + 1, hn⟩ := by
          ext; simp [Fin.val_add]; omega
        rw [h3] at h2
        omega
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have h1 := hrow ⟨i, hi⟩ j hj
    have h2 := hcol i hi
    dsimp only
    omega
  have hsurj : ∀ k, 1 ≤ k → k ≤ 16 → ∃ v, f v = k := by
    intro k h1 h2
    have : k ∈ Finset.univ.image f := by rw [himg]; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    simpa using this
  obtain ⟨p3, h3⟩ := hsurj 3 (by omega) (by omega)
  obtain ⟨p9, h9⟩ := hsurj 9 (by omega) (by omega)
  obtain ⟨p15, h15⟩ := hsurj 15 (by omega) (by omega)
  obtain ⟨q6, h6⟩ := hsurj 6 (by omega) (by omega)
  obtain ⟨q12, h12⟩ := hsurj 12 (by omega) (by omega)
  have hq : q6 ≠ q12 := by rintro rfl; omega
  have e6 := hpar q6
  have e12 := hpar q12
  have hfew := few_common q6 q12 hq (by omega)
  have key : ∀ p, (f p = 3 ∨ f p = 9 ∨ f p = 15) → p ∈ Finset.univ.filter
      (fun p : Fin 4 × Fin 4 => (p.1.val + p.2.val) % 2 ≠ (q6.1.val + q6.2.val) % 2 ∧
        ¬ T44.Adj p q6 ∧ ¬ T44.Adj p q12) := by
    intro p hp
    rw [Finset.mem_filter]
    have ep := hpar p
    refine ⟨Finset.mem_univ _, by omega, fun h => ?_, fun h => ?_⟩
    · have := hadj _ _ h
      rw [h6] at this
      rcases hp with hp | hp | hp <;> rw [hp] at this <;> revert this <;> decide
    · have := hadj _ _ h
      rw [h12] at this
      rcases hp with hp | hp | hp <;> rw [hp] at this <;> revert this <;> decide
  have h39 : p3 ≠ p9 := by rintro rfl; omega
  have h315 : p3 ≠ p15 := by rintro rfl; omega
  have h915 : p9 ≠ p15 := by rintro rfl; omega
  have h3le := Finset.card_le_card (Finset.insert_subset (key p3 (by simp [h3]))
    (Finset.insert_subset (key p9 (by simp [h9]))
      (Finset.singleton_subset_iff.mpr (key p15 (by simp [h15])))))
  rw [Finset.card_eq_three.mpr ⟨p3, p9, p15, h39, h315, h915, rfl⟩] at h3le
  exact absurd (h3le.trans hfew) (by norm_num)

/-- The statement fails for the torus `C_4 □ C_4`. -/
theorem solution : ¬ Statement := fun h =>
  torus_four_four_not_prime (h.2 2 2 le_rfl le_rfl)

end Swarm
