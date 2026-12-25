import Mathlib

namespace Swarm

open Finset

/-- The hypersimplex `Δ(k,n) = {x ∈ [0,1]^n : ∑ x_i = k}`. -/
def hypersimplex (k n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = k}

/-- The 0/1-vector `e_I = ∑_{i ∈ I} e_i`. -/
def vert {n : ℕ} (I : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ I then 1 else 0

/-- The maximal minor `p_I(V)` of a `k × n` matrix, for a `k`-subset `I` of the columns
(columns taken in increasing order). -/
noncomputable def maxMinor {k n : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) (I : Finset (Fin n))
    (h : I.card = k) : ℝ :=
  (V.submatrix id (I.orderEmbOfFin h)).det

/-- `B` is the set of bases of a positroid of rank `k` on `{1 < ... < n}`: there is a real `k × n`
matrix of rank `k`, all of whose maximal minors are nonnegative, and `B` is the (nonempty) set of
`k`-subsets whose maximal minor is nonzero. -/
def IsPositroid (k : ℕ) {n : ℕ} (B : Set (Finset (Fin n))) : Prop :=
  B.Nonempty ∧ ∃ V : Matrix (Fin k) (Fin n) ℝ,
    (∀ I (h : I.card = k), 0 ≤ maxMinor V I h) ∧
    ∀ I, I ∈ B ↔ ∃ h : I.card = k, maxMinor V I h ≠ 0

/-- The matroid polytope: the convex hull of the vectors `e_I`, `I` a basis. -/
def matroidPolytope {n : ℕ} (B : Set (Finset (Fin n))) : Set (Fin n → ℝ) :=
  convexHull ℝ (vert '' B)

/-- `S` is (the collection of maximal cells of) a polytopal subdivision of `Δ(k,n)`:
every cell is a nonempty polytope whose vertices are vertices of `Δ(k,n)`; the cells cover
`Δ(k,n)`; the intersection of two cells is a (possibly empty) face of both; and no cell is
contained in another one. (All faces of a polytope are exposed.) -/
structure IsSubdivision (k n : ℕ) (S : Set (Set (Fin n → ℝ))) : Prop where
  vertices : ∀ P ∈ S, P.Nonempty ∧
    ∃ T : Set (Finset (Fin n)), (∀ I ∈ T, I.card = k) ∧ P = convexHull ℝ (vert '' T)
  cover : ⋃₀ S = hypersimplex k n
  inter : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q)
  maximal : ∀ P ∈ S, ∀ Q ∈ S, P ⊆ Q → P = Q

/-- A subdivision is positroidal if all its cells are matroid polytopes of positroids. -/
def IsPositroidal (k n : ℕ) (S : Set (Set (Fin n → ℝ))) : Prop :=
  ∀ P ∈ S, ∃ B : Set (Finset (Fin n)), IsPositroid k B ∧ P = matroidPolytope B

/-- The split positroidal subdivisions of `Δ(k,n)`: the positroidal subdivisions with exactly two
maximal cells. -/
def splitPositroidal (k n : ℕ) : Set (Set (Set (Fin n → ℝ))) :=
  {S | IsSubdivision k n S ∧ IsPositroidal k n S ∧ S.ncard = 2}

/-- Conjecture 5.8 (second sentence) of J.-R. Li and A. K. Tewari, "From dual canonical bases to
positroidal subdivisions", arXiv:2506.19443: for `k ≥ 2` (and `n > k`) the number of split
positroidal subdivisions of the hypersimplex `Δ(k,n)` is `(k-1)/2 * n * (n-k-1)`. (For `n = k` the
hypersimplex is a point and the printed formula is negative, so that case is not meant. As in
Definition 2.3 of the paper, regularity is not assumed.) -/
def Statement : Prop :=
  ∀ k n : ℕ, 2 ≤ k → k < n →
    (splitPositroidal k n).Finite ∧
    ((splitPositroidal k n).ncard : ℚ) = ((k : ℚ) - 1) / 2 * n * ((n : ℚ) - k - 1)

/-! ### Linear functionals on hulls -/

variable {n : ℕ}

/-- the coordinate sum over `A` -/
def sumOn (A : Finset (Fin n)) (x : Fin n → ℝ) : ℝ := ∑ i ∈ A, x i

lemma sumOn_vert (A I : Finset (Fin n)) : sumOn A (vert I) = ((I ∩ A).card : ℝ) := by
  simp [sumOn, vert, Finset.sum_ite_mem, Finset.inter_comm]

lemma sumOn_comb (A : Finset (Fin n)) (x y : Fin n → ℝ) (a b : ℝ) :
    sumOn A (a • x + b • y) = a * sumOn A x + b * sumOn A y := by
  simp [sumOn, Finset.sum_add_distrib, Finset.mul_sum]

/-- a function respecting convex combinations -/
def Aff (m : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, ∀ a b : ℝ, a + b = 1 → m (a • x + b • y) = a * m x + b * m y

lemma face_hull {m : (Fin n → ℝ) → ℝ} (hm : Aff m) {S : Set (Fin n → ℝ)} {M : ℝ}
    (hS : ∀ s ∈ S, m s ≤ M) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ S) :
    m x ≤ M ∧ (m x = M → x ∈ convexHull ℝ {s ∈ S | m s = M}) := by
  let C : Set (Fin n → ℝ) := {x | m x ≤ M ∧ (m x = M → x ∈ convexHull ℝ {s ∈ S | m s = M})}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using hy
    rcases hb.eq_or_lt with rfl | hb'
    · have : a = 1 := by linarith
      subst this; simpa using hx
    have e := hm x y a b hab
    have h1 := mul_le_mul_of_nonneg_left hx.1 ha
    have h2 := mul_le_mul_of_nonneg_left hy.1 hb
    have h3 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    refine ⟨by rw [e]; linarith, fun h => ?_⟩
    rw [e] at h
    have hxM : m x = M := by
      apply mul_left_cancel₀ ha'.ne'; linarith
    have hyM : m y = M := by
      apply mul_left_cancel₀ hb'.ne'; linarith
    exact convex_convexHull ℝ _ (hx.2 hxM) (hy.2 hyM) ha hb hab
  have : S ⊆ C := fun s hs => ⟨hS s hs, fun h => subset_convexHull ℝ _ ⟨hs, h⟩⟩
  exact convexHull_min this hC hx

lemma aff_sumOn (A : Finset (Fin n)) : Aff (sumOn A) := fun x y a b _ => sumOn_comb A x y a b

lemma aff_neg_sumOn (A : Finset (Fin n)) : Aff (fun x => - sumOn A x) := fun x y a b _ => by
  simp only [sumOn_comb]; ring

lemma vert_mem_hull {k : ℕ} {T : Set (Finset (Fin n))} (hT : ∀ I ∈ T, I.card = k)
    {I : Finset (Fin n)} (hI : I.card = k) (h : vert I ∈ convexHull ℝ (vert '' T)) : I ∈ T := by
  have := (face_hull (aff_sumOn I) (M := k) (S := vert '' T) ?_ h).2 ?_
  · obtain ⟨_, ⟨⟨J, hJ, rfl⟩, h2⟩⟩ := convexHull_nonempty_iff.1 ⟨_, this⟩
    rw [sumOn_vert] at h2
    have h2 : (J ∩ I).card = k := by exact_mod_cast h2
    have e1 : J ∩ I = J := eq_of_subset_of_card_le inter_subset_left (by rw [h2, hT J hJ])
    have e2 : J ∩ I = I := eq_of_subset_of_card_le inter_subset_right (by rw [h2, hI])
    rw [← e2, e1]; exact hJ
  · rintro _ ⟨J, hJ, rfl⟩
    rw [sumOn_vert]
    exact_mod_cast (card_le_card inter_subset_left).trans (hT J hJ).le
  · rw [sumOn_vert]; simp [hI]

/-! ### The combinatorial classification of splits -/

/-- weight sum of a `Finset` -/
lemma sum_swap (a : Fin n → ℝ) {I : Finset (Fin n)} {i j : Fin n} (hi : i ∈ I) (hj : j ∉ I) :
    ∑ x ∈ insert j (I.erase i), a x = ∑ x ∈ I, a x - a i + a j := by
  rw [sum_insert (by simp [hj]), ← Finset.add_sum_erase I a hi]; ring

lemma card_swap {I : Finset (Fin n)} {i j : Fin n} (hi : i ∈ I) (hj : j ∉ I) :
    (insert j (I.erase i)).card = I.card := by
  rw [card_insert_of_notMem (by simp [hj]), card_erase_of_mem hi]
  have := card_pos.2 ⟨i, hi⟩; omega

set_option maxHeartbeats 2000000 in
lemma classify {k : ℕ} (a : Fin n → ℝ) (c : ℝ)
    (hedge : ∀ I : Finset (Fin n), I.card = k → ∀ i ∈ I, ∀ j ∉ I, 0 < ∑ x ∈ I, a x - c →
      0 ≤ ∑ x ∈ I, a x - c - a i + a j)
    (hpos : ∃ I : Finset (Fin n), I.card = k ∧ 0 < ∑ x ∈ I, a x - c)
    (hneg : ∃ I : Finset (Fin n), I.card = k ∧ ∑ x ∈ I, a x - c < 0) :
    ∃ (A : Finset (Fin n)) (μ : ℕ) (p : ℝ), 0 < p ∧ 1 ≤ μ ∧ μ + 1 ≤ k ∧ μ + 1 ≤ A.card ∧
      k - μ + 1 ≤ Aᶜ.card ∧
      ∀ I : Finset (Fin n), I.card = k → ∑ x ∈ I, a x - c = p * ((I ∩ A).card - μ) := by
  classical
  let g : Finset (Fin n) → ℝ := fun I => ∑ x ∈ I, a x - c
  have gs : ∀ {I : Finset (Fin n)} {i j : Fin n}, i ∈ I → j ∉ I →
      g (insert j (I.erase i)) = g I - a i + a j := by
    intro I i j hi hj; simp only [g, sum_swap a hi hj]; ring
  have hedge' : ∀ I : Finset (Fin n), I.card = k → ∀ i ∈ I, ∀ j ∉ I, 0 < g I →
      0 ≤ g I - a i + a j := hedge
  -- a closest pair of opposite signs
  have hex : ∃ d, ∃ I J : Finset (Fin n), I.card = k ∧ J.card = k ∧ 0 < g I ∧ g J < 0 ∧
      (I \ J).card = d := by
    obtain ⟨I, h1, h2⟩ := hpos
    obtain ⟨J, h3, h4⟩ := hneg
    exact ⟨_, I, J, h1, h3, h2, h4, rfl⟩
  obtain ⟨I, J, hI, hJ, gI, gJ, hd⟩ := Nat.find_spec hex
  have hmin : ∀ I' J' : Finset (Fin n), I'.card = k → J'.card = k → 0 < g I' → g J' < 0 →
      (I \ J).card ≤ (I' \ J').card := by
    intro I' J' h1 h2 h3 h4
    rw [hd]; exact Nat.find_min' hex ⟨I', J', h1, h2, h3, h4, rfl⟩
  have hcard : (I \ J).card = (J \ I).card := by
    have h1 := card_sdiff_add_card_inter I J
    have h2 := card_sdiff_add_card_inter J I
    rw [inter_comm] at h2; omega
  -- every swap towards J gives zero
  have hsw : ∀ i ∈ I \ J, ∀ j ∈ J \ I, g I - a i + a j = 0 := by
    intro i hi j hj
    rw [mem_sdiff] at hi hj
    refine le_antisymm ?_ (hedge' I hI i hi.1 j hj.2 gI)
    by_contra hc
    push Not at hc
    rw [← gs hi.1 hj.2] at hc
    have := hmin _ J (by rw [card_swap hi.1 hj.2, hI]) hJ hc gJ
    have hlt : (insert j (I.erase i) \ J).card < (I \ J).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨i, by simp [hi], by simp [hi]; rintro rfl; exact hj.2 hi.1⟩
      · intro x; simp only [mem_sdiff, mem_insert, mem_erase]
        rintro ⟨rfl | h, h'⟩
        · exact absurd hj.1 h'
        · exact ⟨h.2, h'⟩
    omega
  have hsw' : ∀ i ∈ I \ J, ∀ j ∈ J \ I, g J - a j + a i = 0 := by
    intro i hi j hj
    rw [mem_sdiff] at hi hj
    have hJ' : (insert i (J.erase j)).card = k := by rw [card_swap hj.1 hi.2, hJ]
    have hne : i ≠ j := by rintro rfl; exact hj.2 hi.1
    refine le_antisymm ?_ ?_
    · by_contra hc
      push Not at hc
      rw [← gs hj.1 hi.2] at hc
      have := hedge' _ hJ' i (by simp) j (by simp [hne.symm]) hc
      rw [gs hj.1 hi.2] at this
      linarith
    by_contra hc
    push Not at hc
    rw [← gs hj.1 hi.2] at hc
    have := hmin I _ hI hJ' gI hc
    have hlt : (I \ insert i (J.erase j)).card < (I \ J).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨i, by simp [hi], by simp⟩
      · intro x; simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun h => h3 (by rintro rfl; exact hj.2 h1) h⟩
    omega
  -- the distance is two
  have hdiff : g I - g J = ∑ x ∈ I \ J, a x - ∑ x ∈ J \ I, a x := by
    simp only [g]
    have h1 : ∑ x ∈ I ∩ J, a x + ∑ x ∈ I \ J, a x = ∑ x ∈ I, a x := by
      rw [← sum_union (disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2)]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have h2 : ∑ x ∈ I ∩ J, a x + ∑ x ∈ J \ I, a x = ∑ x ∈ J, a x := by
      rw [← sum_union (disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).1)]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    linarith
  have hne : (I \ J).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    have h' : J \ I = ∅ := by rw [← card_eq_zero, ← hcard, h, card_empty]
    rw [h, h'] at hdiff; simp at hdiff; linarith
  have hne' : (J \ I).Nonempty := by rw [← card_pos, ← hcard, card_pos]; exact hne
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj⟩ := hne'
  have e1 : ∀ x ∈ I \ J, a x = a i := fun x hx => by
    have := hsw x hx j hj; have := hsw i hi j hj; linarith
  have e2 : ∀ x ∈ J \ I, a x = a j := fun x hx => by
    have := hsw i hi x hx; have := hsw i hi j hj; linarith
  have p1 := hsw i hi j hj
  have p2 := hsw' i hi j hj
  have htwo : (I \ J).card = 2 := by
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_const, sum_const, ← hcard, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_sub] at hdiff
    have h3 : ((I \ J).card - 2 : ℝ) * (a i - a j) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · have : ((I \ J).card : ℝ) = 2 := by linarith
      exact_mod_cast this
    · linarith
  obtain ⟨i', hi', hii⟩ := exists_mem_ne (by omega : 1 < (I \ J).card) i
  obtain ⟨j', hj', hjj⟩ := exists_mem_ne (by omega : 1 < (J \ I).card) j
  have hIJ : I \ J = {i, i'} := (eq_of_subset_of_card_le (by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [htwo, card_pair hii.symm])).symm
  have hJI : J \ I = {j, j'} := (eq_of_subset_of_card_le (by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [← hcard, htwo, card_pair hjj.symm])).symm
  have ai' := e1 i' hi'
  have aj' := e2 j' hj'
  rw [mem_sdiff] at hi hj hi' hj'
  have nij : i ≠ j := by rintro rfl; exact hj.2 hi.1
  have nij' : i ≠ j' := by rintro rfl; exact hj'.2 hi.1
  have ni'j : i' ≠ j := by rintro rfl; exact hj.2 hi'.1
  have ni'j' : i' ≠ j' := by rintro rfl; exact hj'.2 hi'.1
  have mI : ∀ x, x ∈ I ↔ x ∈ I ∩ J ∨ x = i ∨ x = i' := by
    intro x
    have := Finset.ext_iff.1 hIJ x
    simp only [mem_sdiff, mem_insert, mem_singleton] at this
    simp only [mem_inter]; tauto
  have mJ : ∀ x, x ∈ J ↔ x ∈ I ∩ J ∨ x = j ∨ x = j' := by
    intro x
    have := Finset.ext_iff.1 hJI x
    simp only [mem_sdiff, mem_insert, mem_singleton] at this
    simp only [mem_inter]; tauto
  -- only two values
  have htv : ∀ x, a x = a i ∨ a x = a j := by
    intro x
    by_cases hxI : x ∈ I
    · by_cases hxJ : x ∈ J
      · by_contra hc
        push Not at hc
        have l1 := hedge' I hI x hxI j hj.2 gI
        have l2 : a j ≤ a x := by
          by_contra h; push Not at h
          have h5 : 0 < g (insert i (J.erase x)) := by rw [gs hxJ hi.2]; linarith
          have := hedge' _ (by rw [card_swap hxJ hi.2, hJ]) i (by simp) x
            (by simp; rintro rfl; exact hi.2 hxJ) h5
          rw [gs hxJ hi.2] at this; linarith
        have l3 : a j < a x := lt_of_le_of_ne l2 (Ne.symm hc.2)
        have l4 : a x < a i := lt_of_le_of_ne (by linarith) hc.1
        have h5 : 0 < g (insert j (I.erase x)) := by rw [gs hxI hj.2]; linarith
        have nxi' : i' ≠ x := by rintro rfl; exact hi'.2 hxJ
        have := hedge' _ (by rw [card_swap hxI hj.2, hI]) i' (by simp [nxi', hi'])
            j' (by simp [hjj, hj']) h5
        rw [gs hxI hj.2] at this
        linarith
      · left; exact e1 x (by simp [hxI, hxJ])
    · by_cases hxJ : x ∈ J
      · right; exact e2 x (by simp [hxI, hxJ])
      · by_contra hc
        push Not at hc
        have l1 := hedge' I hI i hi.1 x hxI gI
        have l2 : a x ≤ a i := by
          by_contra h; push Not at h
          have h5 : 0 < g (insert x (J.erase j)) := by rw [gs hj.1 hxJ]; linarith
          have := hedge' _ (by rw [card_swap hj.1 hxJ, hJ]) x (by simp) j
            (by simp; rintro rfl; exact hxJ hj.1) h5
          rw [gs hj.1 hxJ] at this; linarith
        have l3 : a j < a x := lt_of_le_of_ne (by linarith) (Ne.symm hc.2)
        have l4 : a x < a i := lt_of_le_of_ne l2 hc.1
        have h5 : 0 < g (insert x (I.erase i)) := by rw [gs hi.1 hxI]; linarith
        have := hedge' _ (by rw [card_swap hi.1 hxI, hI]) i' (by simp [hii, hi'])
            j (by simp [hj]; rintro rfl; exact hxJ hj.1) h5
        rw [gs hi.1 hxI] at this
        linarith
  have hp : 0 < a i - a j := by linarith
  let A : Finset (Fin n) := univ.filter (fun x => a x = a i)
  have hval : ∀ L : Finset (Fin n), L.card = k →
      g L = (a i - a j) * (L ∩ A).card + k * a j - c := by
    intro L hL
    have h1 : ∀ x ∈ L, a x = a j + (if x ∈ A then (a i - a j) else 0) := by
      intro x _
      rcases htv x with h | h
      · simp [A, h]
      · have : ¬ a j = a i := by linarith
        simp [A, h, this]
    simp only [g]
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, hL, sum_ite_mem, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hjA : j ∉ A := by simp [A]; linarith
  have hj'A : j' ∉ A := by simp [A]; linarith
  have hiA : i ∈ A := by simp [A]
  have hi'A : i' ∈ A := by simp [A, ai']
  set μ := (I ∩ J ∩ A).card + 1 with hμ
  have hIA : (I ∩ A).card = μ + 1 := by
    have : I ∩ A = insert i (insert i' (I ∩ J ∩ A)) := by
      ext x
      rw [mem_inter, mI]
      simp only [mem_insert, mem_inter]
      constructor
      · tauto
      · rintro (rfl | rfl | h) <;> tauto
    rw [this, card_insert_of_notMem, card_insert_of_notMem]
    · intro h; exact hi'.2 (mem_inter.1 (mem_inter.1 h).1).2
    · intro h
      rcases mem_insert.1 h with h | h
      · exact hii h.symm
      · exact hi.2 (mem_inter.1 (mem_inter.1 h).1).2
  have hIc : (I ∩ J).card + 2 = k := by
    rw [← hI, ← card_sdiff_add_card_inter I J, htwo]; ring
  have hle : (I ∩ J ∩ A).card ≤ (I ∩ J).card := card_le_card inter_subset_left
  refine ⟨A, μ, a i - a j, hp, by omega, by omega, ?_, ?_, ?_⟩
  · rw [← hIA]; exact card_le_card inter_subset_right
  · have h1 : (insert j (insert j' ((I ∩ J) \ A))) ⊆ Aᶜ := by
      intro x; simp only [mem_insert, mem_sdiff, mem_compl]
      rintro (rfl | rfl | h)
      · exact hjA
      · exact hj'A
      · exact h.2
    have h2 := card_le_card h1
    rw [card_insert_of_notMem, card_insert_of_notMem] at h2
    · have := card_sdiff_add_card_inter (I ∩ J) A; omega
    · intro h; exact hj'.2 (mem_inter.1 (mem_sdiff.1 h).1).1
    · intro h
      rcases mem_insert.1 h with h | h
      · exact hjj h.symm
      · exact hj.2 (mem_inter.1 (mem_sdiff.1 h).1).1
  · intro L hL
    change g L = _
    have h1 := hval I hI
    rw [hval L hL]
    rw [hIA] at h1
    push_cast at h1
    linarith

/-! ### Signs of maximal minors and the three-term Plücker relation -/

/-- the minor of the columns `f 0, f 1, ...` in this order -/
noncomputable def colDet {k : ℕ} (V : Matrix (Fin k) (Fin n) ℝ) (f : Fin k → Fin n) : ℝ :=
  (V.submatrix id f).det

/-- the matrix of powers of the column indices -/
def powMat (k n : ℕ) : Matrix (Fin k) (Fin n) ℝ := fun r c => ((c : ℕ) : ℝ) ^ (r : ℕ)

lemma colDet_powMat {k : ℕ} (f : Fin k → Fin n) :
    colDet (powMat k n) f = ∏ i, ∏ j ∈ Ioi i, (((f j : ℕ) : ℝ) - ((f i : ℕ) : ℝ)) := by
  rw [← Matrix.det_vandermonde, ← Matrix.det_transpose]
  rfl

lemma colDet_sort {k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (h : (univ.image f).card = k) :
    ∃ s : ℝ, s * s = 1 ∧ ∀ V : Matrix (Fin k) (Fin n) ℝ,
      colDet V f = s * maxMinor V (univ.image f) h := by
  classical
  let I := univ.image f
  let σ₀ : Fin k → Fin k := fun c => (I.orderIsoOfFin h).symm ⟨f c, by simp [I]⟩
  have hσ : Function.Injective σ₀ := by
    intro a b hab
    have := (I.orderIsoOfFin h).symm.injective hab
    exact hf (by simpa using this)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.1 hσ)
  have hfσ : ∀ c, I.orderEmbOfFin h (σ c) = f c := by
    intro c
    change ((I.orderIsoOfFin h) ((I.orderIsoOfFin h).symm ⟨f c, _⟩) : Fin n) = f c
    simp
  refine ⟨((Equiv.Perm.sign σ : ℤˣ) : ℤ), ?_, fun V => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  · have := Matrix.det_permute' σ (V.submatrix id (I.orderEmbOfFin h))
    unfold maxMinor colDet
    rw [← this]
    congr 1
    ext r c
    simp [hfσ]

lemma maxMinor_powMat_pos {k : ℕ} (I : Finset (Fin n)) (h : I.card = k) :
    0 < maxMinor (powMat k n) I h := by
  have := colDet_powMat (k := k) (I.orderEmbOfFin h)
  unfold colDet at this
  unfold maxMinor
  rw [this]
  refine prod_pos fun i _ => prod_pos fun j hj => ?_
  have : I.orderEmbOfFin h i < I.orderEmbOfFin h j := (I.orderEmbOfFin h).strictMono (mem_Ioi.1 hj)
  have : ((I.orderEmbOfFin h i : ℕ) : ℝ) < ((I.orderEmbOfFin h j : ℕ) : ℝ) := by exact_mod_cast this
  linarith

lemma colDet_sign {k : ℕ} {V : Matrix (Fin k) (Fin n) ℝ}
    (hV : ∀ I (h : I.card = k), 0 ≤ maxMinor V I h) (f : Fin k → Fin n)
    (hf : Function.Injective f) (h : (univ.image f).card = k) :
    0 ≤ colDet V f * colDet (powMat k n) f ∧
      (colDet V f = 0 ↔ maxMinor V (univ.image f) h = 0) := by
  obtain ⟨s, hs, hc⟩ := colDet_sort f hf h
  rw [hc V, hc (powMat k n)]
  constructor
  · have := mul_nonneg (hV _ h) (maxMinor_powMat_pos _ h).le
    calc (0:ℝ) ≤ _ := this
      _ = (s * s) * (maxMinor V (univ.image f) h * maxMinor (powMat k n) (univ.image f) h) := by
        rw [hs, one_mul]
      _ = _ := by ring
  · have : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [this]

/-- the determinant with columns `u, v, s₀, s₁, ...` -/
noncomputable def D {m : ℕ} (s : Fin m → Fin (m + 2) → ℝ) (u v : Fin (m + 2) → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun (r c : Fin (m + 2)) =>
    (Fin.cons u (Fin.cons v s : Fin (m + 1) → Fin (m + 2) → ℝ) :
      Fin (m + 2) → Fin (m + 2) → ℝ) c r)

lemma plucker {m : ℕ} (s : Fin m → Fin (m + 2) → ℝ) (x y z w : Fin (m + 2) → ℝ) :
    D s x z * D s y w = D s x y * D s z w + D s y z * D s x w := by
  -- work with rows
  let R : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ) → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    fun u v => Matrix.of (Fin.cons u (Fin.cons v s : Fin (m + 1) → Fin (m + 2) → ℝ) :
      Fin (m + 2) → Fin (m + 2) → ℝ)
  have hD : ∀ u v, D s u v = (R u v).det := by
    intro u v; rw [← Matrix.det_transpose]; rfl
  have up0 : ∀ u v t, (R u v).updateRow 0 t = R t v := by
    intro u v t; ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [R]
    · rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]; simp [R]
  have up1 : ∀ u v t, (R u v).updateRow 1 t = R u t := by
    intro u v t; ext i j
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · rw [Matrix.updateRow_ne (by simp)]; simp [R]
    · change (R u v).updateRow 1 t 1 j = _
      rw [Matrix.updateRow_self]; rfl
    · rw [Matrix.updateRow_ne (by
        intro h; have := congrArg Fin.val h; simp at this)]; simp [R]
  have hc : ∀ i, Matrix.cramer (R x y).transpose z i = ((R x y).updateRow i z).det := by
    intro i; rw [Matrix.cramer_transpose_apply]
  -- Cramer's rule
  have key : (R x y).det • z = D s z y • x + D s x z • y +
      ∑ t : Fin m, ((R x y).updateRow t.succ.succ z).det • s t := by
    have h := Matrix.mulVec_cramer (R x y).transpose z
    rw [Matrix.det_transpose] at h
    rw [← h]
    ext r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hc, Matrix.transpose_apply]
    have e0 : (R x y).updateRow 0 z = R z y := up0 _ _ _
    have e1 : (R x y).updateRow (Fin.succ 0) z = R x z := up1 _ _ _
    rw [e0, e1, ← hD, ← hD]
    simp [R, Finset.sum_apply]
    ring_nf
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have lin : ∀ v : Fin (m + 2) → ℝ, D s v w =
      (Matrix.detRowAlternating (R := ℝ) (n := Fin (m + 2))).toMultilinearMap.toLinearMap
        (R x w) 0 v := by
    intro v; rw [hD, ← up0 x w v]; rfl
  have hs0 : ∀ t, D s (s t) w = 0 := by
    intro t; rw [hD]
    refine Matrix.det_zero_of_row_eq (i := 0) (j := t.succ.succ) (Fin.succ_ne_zero _).symm ?_
    ext j; simp [R]
  have h2 := congrArg ((Matrix.detRowAlternating (R := ℝ)
    (n := Fin (m + 2))).toMultilinearMap.toLinearMap (R x w) 0) key
  rw [map_add, map_add, map_sum, map_smul, map_smul, map_smul, sum_eq_zero (fun t _ => by
    rw [map_smul, ← lin, hs0, smul_zero])] at h2
  simp only [← lin, smul_eq_mul, add_zero] at h2
  rw [← hD] at h2
  have hsym : D s z y = - D s y z := by
    rw [hD, hD]
    have := Matrix.det_permute (Equiv.swap (0 : Fin (m + 2)) 1) (R y z)
    rw [Equiv.Perm.sign_swap (by simp)] at this
    have e : (R y z).submatrix (Equiv.swap (0 : Fin (m + 2)) 1) id = R z y := by
      ext i j
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · rw [Matrix.submatrix_apply, Equiv.swap_apply_left]; rfl
      · change (R y z) (Equiv.swap (0 : Fin (m + 2)) 1 1) j = _
        rw [Equiv.swap_apply_right]; rfl
      · rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (by intro h; have := congrArg Fin.val h; simp at this)]
        simp [R]
    rw [e] at this
    simpa using this
  rw [hsym] at h2
  linarith

lemma crossing {k : ℕ} {B : Set (Finset (Fin n))} (hB : IsPositroid k B) {x y z w : Fin n}
    (hxy : x < y) (hyz : y < z) (hzw : z < w) {S : Finset (Fin n)} (hS : S.card + 2 = k)
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S) (hw : w ∉ S)
    (h1 : insert x (insert y S) ∈ B) (h2 : insert z (insert w S) ∈ B) :
    insert y (insert w S) ∈ B := by
  classical
  obtain ⟨-, V, hV, hBV⟩ := hB
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨S.card, hS.symm⟩
  have hSm : S.card = m := by omega
  let s : Fin m → Fin n := S.orderEmbOfFin hSm
  have hs : Function.Injective s := (S.orderEmbOfFin hSm).injective
  have hsS : ∀ t, s t ∈ S := fun t => orderEmbOfFin_mem S hSm t
  let F : Fin n → Fin n → Fin (m + 2) → Fin n := fun u v => Fin.cons u (Fin.cons v s)
  have hFim : ∀ u v, univ.image (F u v) = insert u (insert v S) := by
    intro u v
    ext t
    simp only [F, mem_image, mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
      mem_insert]
    have : (∃ i, s i = t) ↔ t ∈ S := by
      rw [← Set.mem_range, range_orderEmbOfFin]; rfl
    rw [this]; tauto
  have hFinj : ∀ u v, u ≠ v → u ∉ S → v ∉ S → Function.Injective (F u v) := by
    intro u v huv hu hv
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, hs⟩⟩
    · rintro ⟨t, ht⟩
      revert ht
      refine Fin.cases ?_ (fun t => ?_) t
      · intro h; exact huv h.symm
      · intro h; simp at h; exact hu (h ▸ hsS t)
    · rintro ⟨t, ht⟩; exact hv (ht ▸ hsS t)
  have hcard : ∀ u v, u ≠ v → u ∉ S → v ∉ S → (insert u (insert v S)).card = m + 2 := by
    intro u v huv hu hv
    rw [card_insert_of_notMem (by simp [huv, hu]), card_insert_of_notMem hv, hSm]
  let vs : Fin m → Fin (m + 2) → ℝ := fun t r => V r (s t)
  let cl : Fin n → Fin (m + 2) → ℝ := fun c r => V r c
  have hcol : ∀ u v, colDet V (F u v) = D vs (cl u) (cl v) := by
    intro u v; unfold colDet D; congr 1; ext r c
    refine Fin.cases ?_ (fun c => Fin.cases ?_ (fun c => ?_) c) c <;> simp [F, vs, cl]
  let q : Fin n → ℝ := fun u => ∏ t, (((s t : ℕ) : ℝ) - ((u : ℕ) : ℝ))
  let W : ℝ := ∏ i, ∏ j ∈ Ioi i, (((s j : ℕ) : ℝ) - ((s i : ℕ) : ℝ))
  have hpow : ∀ u v, colDet (powMat (m + 2) n) (F u v) =
      (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * (q u * q v * W) := by
    intro u v
    rw [colDet_powMat, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, Fin.prod_univ_succ, F, Fin.cons_zero,
      Fin.cons_succ, q, W]
    ring
  let G : Fin n → Fin n → ℝ := fun u v => D vs (cl u) (cl v) * (q u * q v * W)
  have hG : ∀ u v, u < v → u ∉ S → v ∉ S → 0 ≤ G u v ∧
      (insert u (insert v S) ∈ B ↔ D vs (cl u) (cl v) ≠ 0) := by
    intro u v huv hu hv
    have hc := hcard u v huv.ne hu hv
    have hc' : (univ.image (F u v)).card = m + 2 := by rw [hFim]; exact hc
    obtain ⟨p1, p2⟩ := colDet_sign hV (F u v) (hFinj u v huv.ne hu hv) hc'
    have hlt : (0:ℝ) < ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ) := by
      have : ((u : ℕ) : ℝ) < ((v : ℕ) : ℝ) := by exact_mod_cast huv
      linarith
    rw [hpow, hcol] at p1
    constructor
    · refine nonneg_of_mul_nonneg_right (a := ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) ?_ hlt
      calc (0:ℝ) ≤ _ := p1
        _ = _ := by simp only [G]; ring
    · rw [← hFim, hBV, ← hcol, Ne, p2]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hc', h⟩⟩
  have hq : ∀ u, u ∉ S → q u ≠ 0 := by
    intro u hu
    refine prod_ne_zero_iff.2 fun t _ => ?_
    rw [sub_ne_zero]
    intro h
    have h : (s t : ℕ) = u := by exact_mod_cast h
    exact hu (Fin.ext h ▸ hsS t)
  have hW : W ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => ?_
    rw [sub_ne_zero]
    intro h
    have h : (s j : ℕ) = s i := by exact_mod_cast h
    exact (mem_Ioi.1 hj).ne (hs (Fin.ext h)).symm
  have hpl : G x z * G y w = G x y * G z w + G y z * G x w := by
    have := plucker vs (cl x) (cl y) (cl z) (cl w)
    simp only [G]
    linear_combination (q x * q y * q z * q w * W * W) * this
  have hxz := hxy.trans hyz
  have hyw := hyz.trans hzw
  rw [(hG y w hyw hy hw).2]
  intro h0
  have g0 : G y w = 0 := by simp only [G]; rw [h0, zero_mul]
  have n1 := (hG x y hxy hx hy).2.1 h1
  have n2 := (hG z w hzw hz hw).2.1 h2
  have g1 : G x y ≠ 0 := mul_ne_zero n1 (mul_ne_zero (mul_ne_zero (hq x hx) (hq y hy)) hW)
  have g2 : G z w ≠ 0 := mul_ne_zero n2 (mul_ne_zero (mul_ne_zero (hq z hz) (hq w hw)) hW)
  have p1 := mul_pos (lt_of_le_of_ne (hG x y hxy hx hy).1 g1.symm)
    (lt_of_le_of_ne (hG z w hzw hz hw).1 g2.symm)
  have p2 := mul_nonneg (hG y z hyz hy hz).1 (hG x w (hxz.trans hzw) hx hw).1
  rw [g0, mul_zero] at hpl
  linarith

/-! ### Interval rank conditions give positroids -/

section Construct

variable {k : ℕ}

/-- truncated power matrix -/
def Mt (T : Finset (Fin k)) (y : Fin k → ℝ) (m M : ℕ) (δ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r c => if c ∈ T then (if (r : ℕ) < M then (δ ^ 2 * y c) ^ (r : ℕ) else 0)
    else (if m ≤ (r : ℕ) then y c ^ (r : ℕ) else 0)

/-- its rescaled version -/
def Nt (T : Finset (Fin k)) (y : Fin k → ℝ) (m M : ℕ) (δ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r c => if c ∈ T then
      (if (r : ℕ) < T.card then y c ^ (r : ℕ) else
        (if (r : ℕ) < M then δ ^ (2 * ((r : ℕ) - T.card) + 1) * y c ^ (r : ℕ) else 0))
    else (if (r : ℕ) < T.card then
        (if m ≤ (r : ℕ) then δ ^ (2 * (T.card - r - 1) + 1) * y c ^ (r : ℕ) else 0)
      else y c ^ (r : ℕ))

lemma scale (T : Finset (Fin k)) (y : Fin k → ℝ) {m M : ℕ} (h1 : m ≤ T.card) (h2 : T.card ≤ M)
    (δ : ℝ) :
    (∏ r : Fin k, (if (r : ℕ) < T.card then δ ^ (2 * (r : ℕ) + 1) else δ ^ (2 * T.card))) *
      (Nt T y m M δ).det =
    (∏ c : Fin k, (if c ∈ T then δ else δ ^ (2 * T.card))) * (Mt T y m M δ).det := by
  rw [← Matrix.det_mul_column, ← Matrix.det_mul_row]
  congr 1
  ext r c
  simp only [Matrix.of_apply, Nt, Mt]
  by_cases hc : c ∈ T
  · by_cases hr : (r : ℕ) < T.card
    · have : (r : ℕ) < M := by omega
      simp only [hc, hr, this, ite_true]; ring
    · by_cases hM : (r : ℕ) < M
      · obtain ⟨d, hd⟩ : ∃ d, (r : ℕ) = T.card + d := ⟨r - T.card, by omega⟩
        simp only [hc, hr, hM, ite_true, ite_false]
        rw [hd, Nat.add_sub_cancel_left]; ring
      · simp [hc, hr, hM]
  · by_cases hr : (r : ℕ) < T.card
    · by_cases hm : m ≤ (r : ℕ)
      · obtain ⟨d, hd⟩ : ∃ d, T.card = (r : ℕ) + d + 1 := ⟨T.card - r - 1, by omega⟩
        simp only [hc, hr, hm, ite_true, ite_false]
        have : T.card - (r : ℕ) - 1 = d := by omega
        rw [this, hd]; ring
      · simp [hc, hr, hm]
    · have : m ≤ (r : ℕ) := by omega
      simp only [hc, hr, this, ite_true, ite_false]

lemma Nt_zero (T : Finset (Fin k)) (y : Fin k → ℝ) (m M : ℕ) :
    Nt T y m M 0 = Nt T y 0 k 0 := by
  ext r c
  simp [Nt]

lemma Nt_zero_det (T : Finset (Fin k)) (y : Fin k → ℝ) (m M : ℕ)
    (hy : Function.Injective y) (hy0 : ∀ c, y c ≠ 0) : (Nt T y m M 0).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv
  have hcol : ∀ c, ∑ r : Fin k, v r * Nt T y m M 0 r c = 0 := fun c => congrFun hv0 c
  let j := T.card
  have hjk : j ≤ k := by simpa using card_le_univ T
  let P : Polynomial ℝ := ∑ r : Fin k, if (r : ℕ) < j then Polynomial.C (v r) * Polynomial.X ^ (r : ℕ) else 0
  let Q : Polynomial ℝ := ∑ r : Fin k, if (r : ℕ) < j then 0 else Polynomial.C (v r) * Polynomial.X ^ ((r : ℕ) - j)
  have hPdeg : ∀ N, j ≤ N → P.coeff N = 0 := by
    intro N hN
    simp only [P, Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun r _ => ?_
    split_ifs with h
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · simp
  have hQdeg : ∀ N, k - j ≤ N → Q.coeff N = 0 := by
    intro N hN
    simp only [Q, Polynomial.finsetSum_coeff]
    refine sum_eq_zero fun r _ => ?_
    have := r.2
    split_ifs with h
    · simp
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hP : P = 0 := by
    by_contra hne
    have hd : P.natDegree < (T.image y).card := by
      rw [card_image_of_injective _ hy]
      by_contra hc
      exact hne (Polynomial.leadingCoeff_eq_zero.1 (hPdeg _ (not_lt.1 hc)))
    refine hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (T.image y) ?_ hd)
    intro z hz
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
    rw [← hcol c]
    simp only [P, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : (r : ℕ) < j
    · have h' : (r : ℕ) < T.card := h
      simp [Nt, hc, h, h']
    · have h' : ¬ (r : ℕ) < T.card := h
      simp [Nt, hc, h, h']
  have hQ : Q = 0 := by
    by_contra hne
    have hd : Q.natDegree < (Tᶜ.image y).card := by
      rw [card_image_of_injective _ hy, card_compl, Fintype.card_fin]
      by_contra hc
      exact hne (Polynomial.leadingCoeff_eq_zero.1 (hQdeg _ (not_lt.1 hc)))
    refine hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q (Tᶜ.image y) ?_ hd)
    intro z hz
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
    have hc := mem_compl.1 hc
    apply mul_left_cancel₀ (pow_ne_zero j (hy0 c))
    rw [mul_zero, ← hcol c]
    simp only [Q, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : (r : ℕ) < j
    · have h' : (r : ℕ) < T.card := h
      simp [Nt, hc, h, h']
    · have h' : ¬ (r : ℕ) < T.card := h
      obtain ⟨d, hd⟩ : ∃ d, (r : ℕ) = j + d := ⟨r - j, by omega⟩
      simp only [Nt, Matrix.of_apply, hc, h, h', ite_false, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hd, Nat.add_sub_cancel_left]; ring
  funext r
  by_cases h : (r : ℕ) < j
  · have : P.coeff r = v r := by
      simp only [P, Polynomial.finsetSum_coeff]
      rw [sum_eq_single r]
      · simp [h]
      · intro b _ hb
        split_ifs
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hb (Fin.ext h.symm))]
        · simp
      · simp
    rw [← this, hP]; simp
  · have : Q.coeff (r - j) = v r := by
      simp only [Q, Polynomial.finsetSum_coeff]
      rw [sum_eq_single r]
      · simp [h]
      · intro b _ hb
        split_ifs with h'
        · simp
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h2 => hb (Fin.ext (by omega)))]
      · simp
    rw [← this, hQ]; simp

lemma Nt_cont (T : Finset (Fin k)) (y : Fin k → ℝ) (m M : ℕ) :
    Continuous fun δ => (Nt T y m M δ).det := by
  refine Continuous.matrix_det (continuous_matrix fun r c => ?_)
  simp only [Nt, Matrix.of_apply]
  split_ifs <;> fun_prop

lemma Mt_pos (T : Finset (Fin k)) (y : Fin k → ℝ) {m M : ℕ} (h1 : m ≤ T.card) (h2 : T.card ≤ M)
    (hy : Function.Injective y) (hy0 : ∀ c, y c ≠ 0)
    (hmono : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → StrictMono fun c => if c ∈ T then δ ^ 2 * y c else y c) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (Mt T y m M δ).det := by
  have scpos : ∀ {δ : ℝ}, 0 < δ →
      0 < (∏ r : Fin k, (if (r : ℕ) < T.card then δ ^ (2 * (r : ℕ) + 1) else δ ^ (2 * T.card))) ∧
      0 < (∏ c : Fin k, (if c ∈ T then δ else δ ^ (2 * T.card))) := by
    intro δ hδ
    constructor <;> refine prod_pos fun r _ => ?_ <;> split_ifs <;> positivity
  have hTk : T.card ≤ k := by simpa using card_le_univ T
  have full : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < (Nt T y 0 k δ).det := by
    intro δ h0 hd
    have hM : 0 < (Mt T y 0 k δ).det := by
      have : Mt T y 0 k δ =
          (Matrix.vandermonde fun c => if c ∈ T then δ ^ 2 * y c else y c).transpose := by
        ext r c
        simp only [Mt, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
        split_ifs <;> first | rfl | (exfalso; have := r.2; omega)
      rw [this, Matrix.det_transpose, Matrix.det_vandermonde]
      exact prod_pos fun i _ => prod_pos fun j hj => sub_pos.2 (hmono δ h0 hd (mem_Ioi.1 hj))
    have hs := scale T y (Nat.zero_le _) hTk δ
    have := mul_pos (scpos h0).2 hM
    rw [← hs] at this
    exact pos_of_mul_pos_right this (scpos h0).1.le
  have hL0 : 0 ≤ (Nt T y 0 k 0).det := by
    have ht : Filter.Tendsto (fun δ => (Nt T y 0 k δ).det) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (Nt T y 0 k 0).det) := ((Nt_cont T y 0 k).tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
    exact (full δ hδ.1 hδ.2).le
  have hL : 0 < (Nt T y m M 0).det := by
    rw [Nt_zero]
    exact lt_of_le_of_ne hL0 (Nt_zero_det T y 0 k hy hy0).symm
  have ht : Filter.Tendsto (fun δ => (Nt T y m M δ).det) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (Nt T y m M 0).det) := ((Nt_cont T y m M).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (lt_mem_nhds hL), self_mem_nhdsWithin] with δ h hδ
  have := mul_pos (scpos hδ).1 h
  rw [scale T y h1 h2] at this
  exact pos_of_mul_pos_right this (scpos hδ).2.le

lemma Mt_zero (T : Finset (Fin k)) (y : Fin k → ℝ) {m M : ℕ} (hM : M ≤ k) (hm : m ≤ k)
    (h : T.card < m ∨ M < T.card) (δ : ℝ) : (Mt T y m M δ).det = 0 := by
  classical
  rw [Matrix.det_apply]
  refine sum_eq_zero fun σ _ => ?_
  suffices h : ∃ c, Mt T y m M δ (σ c) c = 0 by
    obtain ⟨c, hc⟩ := h
    have h0 : ∏ i, Mt T y m M δ (σ i) i = 0 := prod_eq_zero (mem_univ c) hc
    exact (congrArg _ h0).trans (smul_zero _)
  by_contra hc
  push Not at hc
  rcases h with h | h
  · have h1 : Tᶜ.image σ ⊆ univ.filter (fun r : Fin k => ¬ (r : ℕ) < m) := by
      intro r hr
      obtain ⟨c, hcT, rfl⟩ := mem_image.1 hr
      have h2 := hc c
      simp only [mem_filter, mem_univ, true_and, not_lt]
      by_contra h3
      exact h2 (by simp [Mt, mem_compl.1 hcT, h3])
    have h2 := card_le_card h1
    rw [card_image_of_injective _ σ.injective, card_compl, Fintype.card_fin] at h2
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun r => (r : ℕ) < m)
    rw [card_univ, Fintype.card_fin] at h3
    have h4 : (univ.filter (fun r : Fin k => (r : ℕ) < m)).card = m := by
      rw [Fin.card_filter_val_lt]; omega
    omega
  · have h1 : T.image σ ⊆ univ.filter (fun r : Fin k => (r : ℕ) < M) := by
      intro r hr
      obtain ⟨c, hcT, rfl⟩ := mem_image.1 hr
      have h2 := hc c
      simp only [mem_filter, mem_univ, true_and]
      by_contra h3
      exact h2 (by simp [Mt, hcT, h3])
    have h2 := card_le_card h1
    rw [card_image_of_injective _ σ.injective] at h2
    have h4 : (univ.filter (fun r : Fin k => (r : ℕ) < M)).card = M := by
      rw [Fin.card_filter_val_lt]; omega
    omega

end Construct

/-- the interval `[a, b)` of columns -/
def ivl (n a b : ℕ) : Finset (Fin n) := univ.filter (fun i => a ≤ (i : ℕ) ∧ (i : ℕ) < b)

lemma construct {k : ℕ} (a b m M : ℕ) (hm : m ≤ k) (hM : M ≤ k)
    (hne : {I : Finset (Fin n) | I.card = k ∧ m ≤ (I ∩ ivl n a b).card ∧
      (I ∩ ivl n a b).card ≤ M}.Nonempty) :
    IsPositroid k {I : Finset (Fin n) | I.card = k ∧ m ≤ (I ∩ ivl n a b).card ∧
      (I ∩ ivl n a b).card ≤ M} := by
  classical
  refine ⟨hne, ?_⟩
  let A := ivl n a b
  let x : Fin n → ℝ := fun i => ((i : ℕ) : ℝ) - a + 1 / 2
  have hxm : StrictMono x := by
    intro i j hij
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    simp only [x]; linarith
  have hx0 : ∀ i, x i ≠ 0 := by
    intro i h
    simp only [x] at h
    have h : (2 * (i : ℕ) + 1 : ℝ) = 2 * a := by linarith
    have h : 2 * (i : ℕ) + 1 = 2 * a := by exact_mod_cast h
    omega
  let V : ℝ → Matrix (Fin k) (Fin n) ℝ := fun δ => Matrix.of fun r i =>
    if i ∈ A then (if (r : ℕ) < M then (δ ^ 2 * x i) ^ (r : ℕ) else 0)
    else (if m ≤ (r : ℕ) then x i ^ (r : ℕ) else 0)
  have hpt : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → StrictMono fun i => if i ∈ A then δ ^ 2 * x i else x i := by
    intro δ h0 h1 i j hij
    have hd : δ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    have hd0 : 0 < δ ^ 2 := by positivity
    have hlt := hxm hij
    have hij' : (i : ℕ) < j := hij
    have pos : ∀ i, i ∈ A → 0 < x i := by
      intro i hi
      have : a ≤ (i : ℕ) := by simp [A, ivl] at hi; exact hi.1
      have : (a : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
      simp only [x]; linarith
    simp only
    split_ifs with hi hj hj
    · exact mul_lt_mul_of_pos_left hlt hd0
    · have := mul_le_mul_of_nonneg_right hd (pos i hi).le
      linarith
    · have hi' : (i : ℕ) + 1 ≤ a := by simp [A, ivl] at hi hj; omega
      have hi' : ((i : ℕ) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hi'
      have h2 : x i < 0 := by simp only [x]; linarith
      exact h2.trans (mul_pos hd0 (pos j hj))
    · exact hlt
  let T : (I : Finset (Fin n)) → I.card = k → Finset (Fin k) := fun I h =>
    univ.filter fun c => I.orderEmbOfFin h c ∈ A
  have hT : ∀ I h, (T I h).card = (I ∩ A).card := by
    intro I h
    rw [← card_map (I.orderEmbOfFin h).toEmbedding]
    congr 1
    ext i
    have h1 : i ∈ I ↔ ∃ c, I.orderEmbOfFin h c = i := by
      have := range_orderEmbOfFin I h
      rw [← mem_coe, ← this]; rfl
    simp only [T, mem_map, mem_filter, mem_univ, true_and, mem_inter, h1]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
    · rintro ⟨⟨c, rfl⟩, hc⟩; exact ⟨c, hc, rfl⟩
  have hminor : ∀ δ I h, maxMinor (V δ) I h =
      (Mt (T I h) (fun c => x (I.orderEmbOfFin h c)) m M δ).det := by
    intro δ I h
    unfold maxMinor
    congr 1
    ext r c
    simp [V, Mt, T]
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ I : Finset (Fin n), ∀ h : I.card = k,
      m ≤ (I ∩ A).card → (I ∩ A).card ≤ M → 0 < maxMinor (V δ) I h := by
    rw [Filter.eventually_all]
    intro I
    by_cases h : I.card = k ∧ m ≤ (I ∩ A).card ∧ (I ∩ A).card ≤ M
    · obtain ⟨h, h1, h2⟩ := h
      have := Mt_pos (T I h) (fun c => x (I.orderEmbOfFin h c)) (m := m) (M := M)
        (by rw [hT]; exact h1) (by rw [hT]; exact h2)
        (hxm.injective.comp (I.orderEmbOfFin h).injective) (fun c => hx0 _) (by
          intro δ h0 h1 c d hcd
          have := hpt δ h0 h1 ((I.orderEmbOfFin h).strictMono hcd)
          simpa [T] using this)
      filter_upwards [this] with δ hδ _ _ _
      rw [hminor]; exact hδ
    · exact Filter.Eventually.of_forall fun δ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  obtain ⟨δ, hδ⟩ := hev.exists
  have hz : ∀ I (h : I.card = k), ¬ (m ≤ (I ∩ A).card ∧ (I ∩ A).card ≤ M) →
      maxMinor (V δ) I h = 0 := by
    intro I h hc
    rw [hminor]
    exact Mt_zero _ _ hM hm (by rw [hT]; omega) δ
  refine ⟨V δ, ?_, ?_⟩
  · intro I h
    by_cases hc : m ≤ (I ∩ A).card ∧ (I ∩ A).card ≤ M
    · exact (hδ I h hc.1 hc.2).le
    · exact (hz I h hc).ge
  · intro I
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, (hδ I h h1 h2).ne'⟩
    · rintro ⟨h, h0⟩
      refine ⟨h, ?_⟩
      by_contra hc
      exact h0 (hz I h hc)

/-! ### Integrality of the two halves -/

lemma one_frac {s : Finset (Fin n)} {x : Fin n → ℝ} {i : Fin n} (hi : i ∈ s)
    (hs : ∀ j ∈ s, j ≠ i → x j = 0 ∨ x j = 1) {N : ℕ} (hN : ∑ j ∈ s, x j = N)
    (h0 : 0 < x i) (h1 : x i < 1) : False := by
  classical
  have h2 : ∃ K : ℕ, ∑ j ∈ s.erase i, x j = K := by
    refine ⟨∑ j ∈ s.erase i, if x j = 1 then 1 else 0, ?_⟩
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [mem_erase] at hj
    rcases hs j hj.2 hj.1 with h | h <;> simp [h]
  obtain ⟨K, hK⟩ := h2
  rw [← add_sum_erase s x hi, hK] at hN
  have h3 : (K : ℝ) < N := by linarith
  have h4 : (N : ℝ) < K + 1 := by linarith
  have h3 : K < N := by exact_mod_cast h3
  have h4 : N < K + 1 := by exact_mod_cast h4
  omega

lemma halves {k : ℕ} (A : Finset (Fin n)) (μ : ℕ) {x : Fin n → ℝ} (hx : x ∈ hypersimplex k n)
    (hA : sumOn A x ≤ μ) :
    x ∈ convexHull ℝ (vert '' {I : Finset (Fin n) | I.card = k ∧ (I ∩ A).card ≤ μ}) := by
  classical
  let K : Set (Fin n → ℝ) := {x | x ∈ hypersimplex k n ∧ sumOn A x ≤ μ}
  have cs : ∀ A : Finset (Fin n), Continuous (sumOn A) := fun A => by
    unfold sumOn; fun_prop
  have hKcl : IsClosed K := by
    have : K = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i} ∩ {x | x i ≤ 1}) ∩ {x | sumOn univ x = k} ∩
        {x | sumOn A x ≤ μ} := by
      ext x; simp [K, hypersimplex, sumOn]
    rw [this]
    refine ((isClosed_iInter fun i => ?_).inter ?_).inter ?_
    · exact (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
    · exact isClosed_eq (cs _) continuous_const
    · exact isClosed_le (cs _) continuous_const
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hKcl ?_
    intro x hx
    exact ⟨fun i => (hx.1.1 i).1, fun i => (hx.1.1 i).2⟩
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    have e1 := sumOn_comb univ x y a b
    have e2 := sumOn_comb A x y a b
    have e3 : sumOn univ x = k := hx.1.2
    have e4 : sumOn univ y = k := hy.1.2
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · have h1 := hx.1.1 i
      have h2 := hy.1.1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · have := mul_nonneg ha h1.1; have := mul_nonneg hb h2.1; linarith
      · have := mul_le_mul_of_nonneg_left h1.2 ha
        have := mul_le_mul_of_nonneg_left h2.2 hb; linarith
    · change sumOn univ _ = _
      rw [e1, e3, e4, ← add_mul, hab, one_mul]
    · rw [e2]
      have := mul_le_mul_of_nonneg_left hx.2 ha
      have := mul_le_mul_of_nonneg_left hy.2 hb
      have h3 : a * μ + b * μ = (μ : ℝ) := by rw [← add_mul, hab, one_mul]
      linarith
  have hext : K.extremePoints ℝ ⊆ vert '' {I : Finset (Fin n) | I.card = k ∧ (I ∩ A).card ≤ μ} := by
    intro x hx
    rw [mem_extremePoints] at hx
    obtain ⟨hxK, hxe⟩ := hx
    have hb := hxK.1.1
    have hsum : ∑ i ∈ univ, x i = (k : ℝ) := hxK.1.2
    -- perturbation
    have pert : ∀ i j, i ≠ j → 0 < x i → x i < 1 → 0 < x j → x j < 1 →
        ((i ∈ A ↔ j ∈ A) ∨ sumOn A x < μ) → False := by
      intro i j hij hi0 hi1 hj0 hj1 hc
      let d : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
      have hdi : d i = 1 := by simp [d, hij]
      have hdj : d j = -1 := by simp [d, hij.symm]
      have hdl : ∀ l, l ≠ i → l ≠ j → d l = 0 := by intro l h1 h2; simp [d, h1, h2]
      have hds : sumOn univ d = 0 := by simp [sumOn, d, sum_sub_distrib]
      have hdA : sumOn A d = (if i ∈ A then 1 else 0) - (if j ∈ A then 1 else 0) := by
        simp [sumOn, d, sum_sub_distrib]
      have hdA1 : |sumOn A d| ≤ 1 := by
        rw [hdA]; split_ifs <;> norm_num
      obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ x i ∧ t ≤ 1 - x i ∧ t ≤ x j ∧ t ≤ 1 - x j ∧
          t * sumOn A d ≤ μ - sumOn A x ∧ -(t * sumOn A d) ≤ μ - sumOn A x := by
        rcases hc with hc | hc
        · have : sumOn A d = 0 := by rw [hdA]; simp [hc]
          refine ⟨min (min (x i) (1 - x i)) (min (x j) (1 - x j)), ?_, ?_⟩
          · refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith
          · rw [this]
            have := hxK.2
            refine ⟨?_, ?_, ?_, ?_, by linarith, by linarith⟩
            · exact (min_le_left _ _).trans (min_le_left _ _)
            · exact (min_le_left _ _).trans (min_le_right _ _)
            · exact (min_le_right _ _).trans (min_le_left _ _)
            · exact (min_le_right _ _).trans (min_le_right _ _)
        · refine ⟨min (min (min (x i) (1 - x i)) (min (x j) (1 - x j))) (μ - sumOn A x), ?_, ?_⟩
          · refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) ?_ <;> linarith
          · set t := min (min (min (x i) (1 - x i)) (min (x j) (1 - x j))) (μ - sumOn A x)
            have ht0 : 0 < t := by
              refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) ?_ <;> linarith
            have h5 : t ≤ μ - sumOn A x := min_le_right _ _
            have h6 := abs_le.1 hdA1
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
            · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
            · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
            · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
            · nlinarith
            · nlinarith
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
      have mem : ∀ s : ℝ, (s = t ∨ s = -t) → (1 : ℝ) • x + s • d ∈ K := by
        intro s hs
        refine ⟨⟨fun l => ?_, ?_⟩, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
          by_cases h1 : l = i
          · subst h1; rw [hdi]; rcases hs with rfl | rfl <;> constructor <;> linarith
          · by_cases h2 : l = j
            · subst h2; rw [hdj]; rcases hs with rfl | rfl <;> constructor <;> linarith
            · rw [hdl l h1 h2, mul_zero, add_zero]; exact hb l
        · change sumOn univ _ = _
          rw [sumOn_comb, hds]
          change 1 * ∑ i, x i + _ = _
          rw [hsum]; ring
        · rw [sumOn_comb]
          rcases hs with rfl | rfl <;> linarith
      have := (hxe _ (mem t (Or.inl rfl)) _ (mem (-t) (Or.inr rfl))
        ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
          ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩).1
      have := congrFun this i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, hdi] at this
      linarith
    have h01 : ∀ i, x i = 0 ∨ x i = 1 := by
      by_contra hc
      push Not at hc
      obtain ⟨i, hi0, hi1⟩ := hc
      have fr : ∀ i, x i ≠ 0 → x i ≠ 1 → 0 < x i ∧ x i < 1 := fun i h0 h1 =>
        ⟨lt_of_le_of_ne (hb i).1 h0.symm, lt_of_le_of_ne (hb i).2 h1⟩
      have hi := fr i hi0 hi1
      have : ∃ j, j ≠ i ∧ x j ≠ 0 ∧ x j ≠ 1 := by
        by_contra hc
        push Not at hc
        refine one_frac (mem_univ i) (fun j _ hj => ?_) hsum hi.1 hi.2
        by_cases h : x j = 0
        · exact Or.inl h
        · exact Or.inr (hc j hj h)
      obtain ⟨j, hji, hj0, hj1⟩ := this
      have hj := fr j hj0 hj1
      have hAeq : sumOn A x = μ := by
        by_contra h
        exact pert i j hji.symm hi.1 hi.2 hj.1 hj.2 (Or.inr (lt_of_le_of_ne hxK.2 h))
      -- one of the two is the only fractional coordinate in `A`
      have fin : ∀ i, i ∈ A → 0 < x i → x i < 1 → False := by
        intro i hiA h0 h1
        refine one_frac hiA (fun l hl hli => ?_) hAeq h0 h1
        by_contra hc
        push Not at hc
        have hl' := fr l hc.1 hc.2
        exact pert i l hli.symm h0 h1 hl'.1 hl'.2 (Or.inl (by simp [hiA, hl]))
      by_cases hiA : i ∈ A
      · exact fin i hiA hi.1 hi.2
      · by_cases hjA : j ∈ A
        · exact fin j hjA hj.1 hj.2
        · exact pert i j hji.symm hi.1 hi.2 hj.1 hj.2 (Or.inl (by simp [hiA, hjA]))
    let I : Finset (Fin n) := univ.filter fun i => x i = 1
    have hxI : vert I = x := by
      ext i
      rcases h01 i with h | h <;> simp [vert, I, h]
    refine ⟨I, ⟨?_, ?_⟩, hxI⟩
    · have := sumOn_vert univ I
      rw [hxI, inter_univ] at this
      have h2 : ((I.card : ℕ) : ℝ) = k := by rw [← this]; exact hsum
      exact_mod_cast h2
    · have h2 := hxK.2
      rw [← hxI, sumOn_vert] at h2
      exact_mod_cast h2
  have hfin : (vert '' {I : Finset (Fin n) | I.card = k ∧ (I ∩ A).card ≤ μ}).Finite :=
    (Set.toFinite _).image _
  have h1 : closure (convexHull ℝ (K.extremePoints ℝ)) = K :=
    closure_convexHull_extremePoints hKc hKconv
  have h2 : closure (convexHull ℝ (K.extremePoints ℝ)) ⊆
      convexHull ℝ (vert '' {I : Finset (Fin n) | I.card = k ∧ (I ∩ A).card ≤ μ}) :=
    closure_minimal (convexHull_mono hext) (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  apply h2
  rw [h1]
  exact ⟨hx, hA⟩

/-! ### The two cells of a split -/

/-- `k`-subsets meeting `A` in at most `μ` elements -/
def bLe (k : ℕ) (A : Finset (Fin n)) (μ : ℕ) : Set (Finset (Fin n)) :=
  {I | I.card = k ∧ (I ∩ A).card ≤ μ}

/-- `k`-subsets meeting `A` in at least `μ` elements -/
def bGe (k : ℕ) (A : Finset (Fin n)) (μ : ℕ) : Set (Finset (Fin n)) :=
  {I | I.card = k ∧ μ ≤ (I ∩ A).card}

/-- the cell `x(A) ≤ μ` -/
def cLe (k : ℕ) (A : Finset (Fin n)) (μ : ℕ) : Set (Fin n → ℝ) := matroidPolytope (bLe k A μ)

/-- the cell `x(A) ≥ μ` -/
def cGe (k : ℕ) (A : Finset (Fin n)) (μ : ℕ) : Set (Fin n → ℝ) := matroidPolytope (bGe k A μ)

lemma card_inter_compl (I A : Finset (Fin n)) : (I ∩ Aᶜ).card + (I ∩ A).card = I.card := by
  rw [← sdiff_eq_inter_compl]; exact card_sdiff_add_card_inter I A

lemma bLe_compl {k μ : ℕ} (hμ : μ ≤ k) (A : Finset (Fin n)) : bLe k Aᶜ (k - μ) = bGe k A μ := by
  ext I
  have := card_inter_compl I A
  simp only [bLe, bGe, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega

lemma bGe_compl {k μ : ℕ} (hμ : μ ≤ k) (A : Finset (Fin n)) : bGe k Aᶜ (k - μ) = bLe k A μ := by
  ext I
  have := card_inter_compl I A
  simp only [bLe, bGe, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega

lemma hull_sub {k : ℕ} {T : Set (Finset (Fin n))} (hT : ∀ I ∈ T, I.card = k) :
    convexHull ℝ (vert '' T) ⊆ hypersimplex k n := by
  intro x hx
  refine ⟨fun i => ⟨?_, ?_⟩, le_antisymm ?_ ?_⟩
  · have := (face_hull (aff_neg_sumOn {i}) (M := 0) (S := vert '' T) ?_ hx).1
    · simp [sumOn] at this; exact this
    · rintro _ ⟨I, hI, rfl⟩
      rw [sumOn_vert]; simp
  · have := (face_hull (aff_sumOn {i}) (M := 1) (S := vert '' T) ?_ hx).1
    · simpa [sumOn] using this
    · rintro _ ⟨I, hI, rfl⟩
      rw [sumOn_vert]
      exact_mod_cast (card_le_card inter_subset_right).trans (by simp)
  · refine (face_hull (aff_sumOn univ) (M := k) (S := vert '' T) ?_ hx).1
    rintro _ ⟨I, hI, rfl⟩
    rw [sumOn_vert, inter_univ, hT I hI]
  · have := (face_hull (aff_neg_sumOn univ) (M := -(k : ℝ)) (S := vert '' T) ?_ hx).1
    · exact neg_le_neg_iff.1 this
    · rintro _ ⟨I, hI, rfl⟩
      rw [sumOn_vert, inter_univ, hT I hI]

lemma vert_mem {k : ℕ} {I : Finset (Fin n)} (hI : I.card = k) : vert I ∈ hypersimplex k n :=
  hull_sub (T := {I}) (by simpa using hI) (subset_convexHull ℝ _ ⟨I, rfl, rfl⟩)

lemma mem_cLe {k : ℕ} {A : Finset (Fin n)} {μ : ℕ} {x : Fin n → ℝ} :
    x ∈ cLe k A μ ↔ x ∈ hypersimplex k n ∧ sumOn A x ≤ μ := by
  constructor
  · intro hx
    refine ⟨hull_sub (T := bLe k A μ) (fun I hI => hI.1) hx, (face_hull (aff_sumOn A) (S := vert '' bLe k A μ) ?_ hx).1⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [sumOn_vert]; exact_mod_cast hI.2
  · rintro ⟨h1, h2⟩; exact halves A μ h1 h2

lemma mem_cGe {k : ℕ} {A : Finset (Fin n)} {μ : ℕ} (hμ : μ ≤ k) {x : Fin n → ℝ} :
    x ∈ cGe k A μ ↔ x ∈ hypersimplex k n ∧ (μ : ℝ) ≤ sumOn A x := by
  unfold cGe
  rw [← bLe_compl hμ]
  change x ∈ cLe k Aᶜ (k - μ) ↔ _
  rw [mem_cLe]
  refine and_congr_right fun hx => ?_
  have h1 : sumOn Aᶜ x + sumOn A x = k := by
    rw [← hx.2]; exact sum_compl_add_sum A x
  rw [Nat.cast_sub hμ]
  constructor <;> intro <;> linarith

lemma vert_cLe {k : ℕ} {A I : Finset (Fin n)} {μ : ℕ} (hI : I.card = k) :
    vert I ∈ cLe k A μ ↔ (I ∩ A).card ≤ μ := by
  rw [mem_cLe, sumOn_vert, Nat.cast_le]; exact and_iff_right (vert_mem hI)

lemma vert_cGe {k : ℕ} {A I : Finset (Fin n)} {μ : ℕ} (hμ : μ ≤ k) (hI : I.card = k) :
    vert I ∈ cGe k A μ ↔ μ ≤ (I ∩ A).card := by
  rw [mem_cGe hμ, sumOn_vert, Nat.cast_le]; exact and_iff_right (vert_mem hI)

/-- the nondegeneracy condition of a split hyperplane -/
def Good (k : ℕ) (A : Finset (Fin n)) (μ : ℕ) : Prop :=
  1 ≤ μ ∧ μ + 1 ≤ k ∧ μ + 1 ≤ A.card ∧ k - μ + 1 ≤ Aᶜ.card

lemma level {k ν : ℕ} {A : Finset (Fin n)} (hν : ν + 1 ≤ k) (h1 : ν + 1 ≤ A.card)
    (h2 : k - ν ≤ Aᶜ.card) {i j : Fin n} (hi : i ∈ A) (hj : j ∉ A) :
    ∃ I J : Finset (Fin n), I.card = k ∧ J.card = k ∧ (I ∩ A).card = ν ∧ (J ∩ A).card = ν + 1 ∧
      i ∉ I ∧ j ∈ I ∧ i ∈ J ∧ j ∉ J := by
  classical
  have hjc : j ∈ Aᶜ := mem_compl.2 hj
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := A.erase i) (n := ν)
    (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq (s := Aᶜ.erase j) (n := k - ν - 1)
    (by rw [card_erase_of_mem hjc]; omega)
  have hSA : ∀ x ∈ S, x ∈ A ∧ x ≠ i := fun x hx => by
    have := hS hx; rw [mem_erase] at this; exact ⟨this.2, this.1⟩
  have hRA : ∀ x ∈ R, x ∉ A ∧ x ≠ j := fun x hx => by
    have := hR hx; rw [mem_erase, mem_compl] at this; exact ⟨this.2, this.1⟩
  have hdis : Disjoint S R := disjoint_left.2 fun x h1 h2 => (hRA x h2).1 (hSA x h1).1
  have hc : (S ∪ R).card = k - 1 := by rw [card_union_of_disjoint hdis]; omega
  have hiU : i ∉ S ∪ R := by
    rw [mem_union]; rintro (h | h)
    · exact (hSA i h).2 rfl
    · exact (hRA i h).1 hi
  have hjU : j ∉ S ∪ R := by
    rw [mem_union]; rintro (h | h)
    · exact hj (hSA j h).1
    · exact (hRA j h).2 rfl
  have hij : i ≠ j := by rintro rfl; exact hj hi
  have e1 : insert j (S ∪ R) ∩ A = S := by
    ext x; simp only [mem_inter, mem_insert, mem_union]
    constructor
    · rintro ⟨rfl | h | h, h'⟩
      · exact absurd h' hj
      · exact h
      · exact absurd h' (hRA x h).1
    · intro h; exact ⟨Or.inr (Or.inl h), (hSA x h).1⟩
  have e2 : insert i (S ∪ R) ∩ A = insert i S := by
    ext x; simp only [mem_inter, mem_insert, mem_union]
    constructor
    · rintro ⟨rfl | h | h, h'⟩
      · exact Or.inl rfl
      · exact Or.inr h
      · exact absurd h' (hRA x h).1
    · rintro (rfl | h)
      · exact ⟨Or.inl rfl, hi⟩
      · exact ⟨Or.inr (Or.inl h), (hSA x h).1⟩
  have hiS : i ∉ S := fun h => (hSA i h).2 rfl
  refine ⟨insert j (S ∪ R), insert i (S ∪ R), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hjU]; omega
  · rw [card_insert_of_notMem hiU]; omega
  · rw [e1, hSc]
  · rw [e2, card_insert_of_notMem hiS, hSc]
  · rw [mem_insert]; rintro (h | h)
    · exact hij h
    · exact hiU h
  · exact mem_insert_self _ _
  · exact mem_insert_self _ _
  · rw [mem_insert]; rintro (h | h)
    · exact hij h.symm
    · exact hjU h

lemma good_nonempty {k μ : ℕ} {A : Finset (Fin n)} (h : Good k A μ) :
    (∃ i, i ∈ A) ∧ ∃ j, j ∉ A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < A.card)
  obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < Aᶜ.card)
  exact ⟨⟨i, hi⟩, j, mem_compl.1 hj⟩

lemma good_levels {k μ : ℕ} {A : Finset (Fin n)} (h : Good k A μ) :
    ∃ I J L : Finset (Fin n), I.card = k ∧ J.card = k ∧ L.card = k ∧
      (I ∩ A).card < μ ∧ (J ∩ A).card = μ ∧ μ < (L ∩ A).card := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := good_nonempty h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨J, L, a1, a2, a3, a4, -⟩ := level (ν := μ) h2 h3 (by omega) hi hj
  obtain ⟨I, _, b1, _, b3, -⟩ := level (k := k) (ν := μ - 1) (A := A) (by omega) (by omega)
    (by omega) hi hj
  exact ⟨I, J, L, b1, a1, a2, by omega, a3, by omega⟩

/-- the functional `x(A)` -/
noncomputable def sumL (A : Finset (Fin n)) : StrongDual ℝ (Fin n → ℝ) :=
  ∑ i ∈ A, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

lemma sumL_apply (A : Finset (Fin n)) (x : Fin n → ℝ) : sumL A x = sumOn A x := by
  simp [sumL, sumOn]

lemma split_of_good {k μ a b : ℕ} (h : Good k (ivl n a b) μ) :
    ({cLe k (ivl n a b) μ, cGe k (ivl n a b) μ} : Set (Set (Fin n → ℝ))) ∈
      splitPositroidal k n := by
  set A := ivl n a b with hA
  obtain ⟨I, J, L, hI, hJ, hL, lI, lJ, lL⟩ := good_levels h
  have hμ : μ ≤ k := by have := h.2.1; omega
  have n1 : ¬ cLe k A μ ⊆ cGe k A μ := fun hs => by
    have := (vert_cGe hμ hI).1 (hs ((vert_cLe hI).2 lI.le)); omega
  have n2 : ¬ cGe k A μ ⊆ cLe k A μ := fun hs => by
    have := (vert_cLe hL).1 (hs ((vert_cGe hμ hL).2 lL.le)); omega
  have hne : cLe k A μ ≠ cGe k A μ := fun h => n1 h.le
  have jl : vert J ∈ cLe k A μ := (vert_cLe hJ).2 lJ.le
  have jg : vert J ∈ cGe k A μ := (vert_cGe hμ hJ).2 lJ.ge
  have sJ : sumOn A (vert J) = μ := by rw [sumOn_vert, lJ]
  have x1 : IsExposed ℝ (cLe k A μ) (cLe k A μ ∩ cGe k A μ) := by
    intro _
    refine ⟨sumL A, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sumL_apply]
    refine and_congr_right fun hx => ⟨fun hg y hy => ?_, fun hy => ?_⟩
    · exact (mem_cLe.1 hy).2.trans ((mem_cGe hμ).1 hg).2
    · exact (mem_cGe hμ).2 ⟨(mem_cLe.1 hx).1, sJ ▸ hy _ jl⟩
  have x2 : IsExposed ℝ (cGe k A μ) (cLe k A μ ∩ cGe k A μ) := by
    intro _
    refine ⟨-sumL A, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, neg_apply, sumL_apply,
      neg_le_neg_iff]
    rw [and_comm]
    refine and_congr_right fun hx => ⟨fun hg y hy => ?_, fun hy => ?_⟩
    · exact (mem_cLe.1 hg).2.trans ((mem_cGe hμ).1 hy).2
    · exact mem_cLe.2 ⟨((mem_cGe hμ).1 hx).1, sJ ▸ hy _ jg⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, Set.ncard_pair hne⟩
  · rintro P (rfl | rfl)
    · exact ⟨⟨_, jl⟩, bLe k A μ, fun I hI => hI.1, rfl⟩
    · exact ⟨⟨_, jg⟩, bGe k A μ, fun I hI => hI.1, rfl⟩
  · rw [Set.sUnion_pair]
    ext x
    rw [Set.mem_union, mem_cLe, mem_cGe hμ, ← and_or_left]
    exact and_iff_left (le_total _ _)
  · rintro P (rfl | rfl) Q (rfl | rfl) hPQ
    · exact absurd rfl hPQ
    · exact ⟨x1, x2⟩
    · rw [Set.inter_comm]; exact ⟨x2, x1⟩
    · exact absurd rfl hPQ
  · rintro P (rfl | rfl) Q (rfl | rfl) hPQ
    · rfl
    · exact absurd hPQ n1
    · exact absurd hPQ n2
    · rfl
  · rintro P (rfl | rfl)
    · refine ⟨_, ?_, rfl⟩
      have e : bLe k A μ = {I : Finset (Fin n) | I.card = k ∧ 0 ≤ (I ∩ ivl n a b).card ∧
          (I ∩ ivl n a b).card ≤ μ} := by ext I; simp [bLe, hA]
      rw [e]
      exact construct a b 0 μ (Nat.zero_le _) hμ (e ▸ ⟨J, hJ, lJ.le⟩)
    · refine ⟨_, ?_, rfl⟩
      have e : bGe k A μ = {I : Finset (Fin n) | I.card = k ∧ μ ≤ (I ∩ ivl n a b).card ∧
          (I ∩ ivl n a b).card ≤ k} := by
        ext I
        simp only [bGe, hA, Set.mem_ofPred_eq]
        refine and_congr_right fun h => (and_iff_left ?_).symm
        rw [← h]; exact card_le_card inter_subset_left
      rw [e]
      exact construct a b μ k hμ le_rfl (e ▸ ⟨J, hJ, lJ.ge⟩)

/-! ### Every split comes from a hyperplane `x(A) = μ` -/

lemma vert_eq_sum (I : Finset (Fin n)) : vert I = ∑ i ∈ I, Pi.single i (1 : ℝ) := by
  ext j; simp [vert, Finset.sum_apply, Pi.single_apply]

lemma no_cross {k : ℕ} {T : Set (Finset (Fin n))} (hT : ∀ I ∈ T, I.card = k)
    {I : Finset (Fin n)} (hI : I.card = k) {i j : Fin n} (hi : i ∈ I) (hj : j ∉ I)
    {z : Fin n → ℝ} (hz : z ∈ convexHull ℝ (vert '' T))
    (hzs : z ∈ segment ℝ (vert I) (vert (insert j (I.erase i))))
    (hne : z ≠ vert (insert j (I.erase i))) : vert I ∈ convexHull ℝ (vert '' T) := by
  classical
  set J := insert j (I.erase i) with hJ
  have hJc : J.card = k := by rw [hJ, card_swap hi hj, hI]
  have hIJ : (I ∩ J).card = k - 1 := by
    have : I ∩ J = I.erase i := by
      ext x; simp only [hJ, mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨h1, rfl | h⟩
        · exact absurd h1 hj
        · exact h
      · intro h; exact ⟨h.2, Or.inr h⟩
    rw [this, card_erase_of_mem hi, hI]
  have hk : 1 ≤ k := by rw [← hI]; exact card_pos.2 ⟨i, hi⟩
  let m : (Fin n → ℝ) → ℝ := fun x => sumOn I x + sumOn J x
  have hm : Aff m := fun x y a b _ => by simp only [m, sumOn_comb]; ring
  have full : ∀ L K : Finset (Fin n), L.card = k → K.card = k → k ≤ (L ∩ K).card → L = K := by
    intro L K h1 h2 h3
    have e1 : L ∩ K = L := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : L ∩ K = K := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [← e1, e2]
  have mv : ∀ L, m (vert L) = (((L ∩ I).card + (L ∩ J).card : ℕ) : ℝ) := by
    intro L; simp only [m, sumOn_vert]; push_cast; rfl
  have IJne : I ≠ J := by
    intro h; apply hj; rw [h, hJ]; exact mem_insert_self _ _
  have bound : ∀ L, L.card = k → (L ∩ I).card + (L ∩ J).card ≤ 2 * k - 1 ∧
      ((L ∩ I).card + (L ∩ J).card = 2 * k - 1 → L = I ∨ L = J) := by
    intro L hL
    have a1 : (L ∩ I).card ≤ k := hL ▸ card_le_card inter_subset_left
    have a2 : (L ∩ J).card ≤ k := hL ▸ card_le_card inter_subset_left
    constructor
    · by_contra hc
      exact IJne ((full L I hL hI (by omega)).symm.trans (full L J hL hJc (by omega)))
    · intro h
      by_cases h1 : k ≤ (L ∩ I).card
      · exact Or.inl (full L I hL hI h1)
      · exact Or.inr (full L J hL hJc (by omega))
  have mI : m (vert I) = ((2 * k - 1 : ℕ) : ℝ) := by
    rw [mv, inter_self, hI, hIJ]; congr 1; omega
  have mJ : m (vert J) = ((2 * k - 1 : ℕ) : ℝ) := by
    rw [mv, inter_self, inter_comm J I, hJc, hIJ]; congr 1; omega
  have mz : m z = ((2 * k - 1 : ℕ) : ℝ) := by
    obtain ⟨a, b, _, _, hab, rfl⟩ := hzs
    rw [hm _ _ a b hab, mI, mJ, ← add_mul, hab, one_mul]
  have hf := (face_hull hm (M := ((2 * k - 1 : ℕ) : ℝ)) (S := vert '' T) (by
    rintro _ ⟨L, hL, rfl⟩
    rw [mv]; exact_mod_cast (bound L (hT L hL)).1) hz).2 mz
  by_contra hc
  have hIT : I ∉ T := fun h => hc (subset_convexHull ℝ _ ⟨I, h, rfl⟩)
  have hsub : {s ∈ vert '' T | m s = ((2 * k - 1 : ℕ) : ℝ)} ⊆ {vert J} := by
    rintro _ ⟨⟨L, hL, rfl⟩, h⟩
    rw [mv] at h
    rcases (bound L (hT L hL)).2 (by exact_mod_cast h) with rfl | rfl
    · exact absurd hL hIT
    · rfl
  have := convexHull_mono hsub hf
  rw [convexHull_singleton] at this
  exact hne this

lemma split_form {k : ℕ} {S : Set (Set (Fin n → ℝ))} (hS : IsSubdivision k n S)
    (h2 : S.ncard = 2) :
    ∃ (A : Finset (Fin n)) (μ : ℕ), Good k A μ ∧ S = {cLe k A μ, cGe k A μ} := by
  classical
  obtain ⟨P, Q, hPQ, rfl⟩ := Set.ncard_eq_two.1 h2
  have hPm : P ∈ ({P, Q} : Set (Set (Fin n → ℝ))) := by simp
  have hQm : Q ∈ ({P, Q} : Set (Set (Fin n → ℝ))) := by simp
  obtain ⟨-, T1, hT1, hP⟩ := hS.vertices P hPm
  obtain ⟨-, T2, hT2, hQ⟩ := hS.vertices Q hQm
  have hcov : P ∪ Q = hypersimplex k n := by rw [← hS.cover, Set.sUnion_pair]
  have hPQ' : ¬ P ⊆ Q := fun h => hPQ (hS.maximal P hPm Q hQm h)
  have hQP' : ¬ Q ⊆ P := fun h => hPQ (hS.maximal Q hQm P hPm h).symm
  have cP : IsClosed P := by
    rw [hP]; exact (((Set.toFinite T1).image vert).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have cQ : IsClosed Q := by
    rw [hQ]; exact (((Set.toFinite T2).image vert).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hyC : Convex ℝ (hypersimplex k n) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hx.1 i
      have h2 := hy.1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · have := mul_nonneg ha h1.1; have := mul_nonneg hb h2.1; linarith
      · have := mul_le_mul_of_nonneg_left h1.2 ha
        have := mul_le_mul_of_nonneg_left h2.2 hb; linarith
    · have e1 := sumOn_comb univ x y a b
      have e3 : sumOn univ x = k := hx.2
      have e4 : sumOn univ y = k := hy.2
      change sumOn univ _ = _
      rw [e1, e3, e4, ← add_mul, hab, one_mul]
  -- a segment from `P` to `Q` meets `P ∩ Q`
  have seg : ∀ x ∈ P, ∀ y ∈ Q, ∃ z ∈ segment ℝ x y, z ∈ P ∧ z ∈ Q := by
    intro x hx y hy
    have hs : segment ℝ x y ⊆ P ∪ Q := by
      rw [hcov]
      exact hyC.segment_subset (hcov ▸ Or.inl hx) (hcov ▸ Or.inr hy)
    obtain ⟨z, hz, h1, h2⟩ := isPreconnected_closed_iff.1 (convex_segment x y).isPreconnected
      P Q cP cQ hs ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, hy⟩
    exact ⟨z, hz, h1, h2⟩
  obtain ⟨p, hpP, hpQ⟩ := Set.not_subset.1 hPQ'
  obtain ⟨q, hqQ, hqP⟩ := Set.not_subset.1 hQP'
  obtain ⟨z0, -, hz0P, hz0Q⟩ := seg p hpP q hqQ
  obtain ⟨l, hl⟩ := (hS.inter P hPm Q hQm hPQ).1 ⟨z0, hz0P, hz0Q⟩
  set c := l z0 with hc
  have hz0 : ∀ y ∈ P, l y ≤ c := by
    have : z0 ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ ⟨hz0P, hz0Q⟩
    exact this.2
  have l0 : ∀ x ∈ P, x ∈ Q → l x = c := by
    intro x h1 h2
    have : x ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ ⟨h1, h2⟩
    exact le_antisymm (hz0 x h1) (this.2 _ hz0P)
  have l1 : ∀ x ∈ P, x ∉ Q → l x < c := by
    intro x h1 h2
    refine lt_of_le_of_ne (hz0 x h1) fun h => h2 ?_
    have : x ∈ P ∩ Q := by rw [hl]; exact ⟨h1, fun y hy => h ▸ hz0 y hy⟩
    exact this.2
  have l2 : ∀ y ∈ Q, y ∉ P → c < l y := by
    intro y h1 h2
    obtain ⟨z, hz, hzP, hzQ⟩ := seg p hpP y h1
    have e := l0 z hzP hzQ
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    have ha0 : a ≠ 0 := by
      rintro rfl
      have : b = 1 := by linarith
      subst this; apply h2; simpa using hzP
    have ha' : 0 < a := lt_of_le_of_ne ha ha0.symm
    by_contra h
    push Not at h
    have h3 := mul_lt_mul_of_pos_left (l1 p hpP hpQ) ha'
    have h4 := mul_le_mul_of_nonneg_left h hb
    have h5 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  let a : Fin n → ℝ := fun i => l (Pi.single i 1)
  have hla : ∀ I : Finset (Fin n), l (vert I) = ∑ i ∈ I, a i := by
    intro I; rw [vert_eq_sum, map_sum]
  have hmem : ∀ I : Finset (Fin n), I.card = k → vert I ∈ P ∨ vert I ∈ Q := by
    intro I hI
    have := vert_mem hI
    rw [← hcov] at this; exact this
  have iP : ∀ I : Finset (Fin n), I.card = k → (vert I ∈ P ↔ ∑ i ∈ I, a i - c ≤ 0) := by
    intro I hI
    rw [← hla]
    constructor
    · intro h; have := hz0 _ h; linarith
    · intro h; by_contra h'
      have := l2 _ ((hmem I hI).resolve_left h') h'; linarith
  have iQ : ∀ I : Finset (Fin n), I.card = k → (vert I ∈ Q ↔ 0 ≤ ∑ i ∈ I, a i - c) := by
    intro I hI
    rw [← hla]
    constructor
    · intro h
      by_cases h' : vert I ∈ P
      · rw [l0 _ h' h, sub_self]
      · have := l2 _ h h'; linarith
    · intro h; by_contra h'
      have := l1 _ ((hmem I hI).resolve_right h') h'; linarith
  obtain ⟨A, μ, r, hr, g1, g2, g3, g4, hg⟩ := classify (k := k) a c (by
      intro I hI i hi j hj h
      by_contra hneg
      push Not at hneg
      have hJ : (insert j (I.erase i)).card = k := by rw [card_swap hi hj, hI]
      have hsw := sum_swap a hi hj
      have hJP : vert (insert j (I.erase i)) ∈ P := (iP _ hJ).2 (by rw [hsw]; linarith)
      have hJQ : vert (insert j (I.erase i)) ∉ Q := fun h => by
        have := (iQ _ hJ).1 h; rw [hsw] at this; linarith
      have hIQ : vert I ∈ Q := (iQ I hI).2 h.le
      have hIP : vert I ∉ P := fun h' => by have := (iP I hI).1 h'; linarith
      obtain ⟨z, hz, hzP, hzQ⟩ := seg _ hJP _ hIQ
      rw [segment_symm] at hz
      apply hIP
      rw [hP] at hzP ⊢
      exact no_cross hT1 hI hi hj hzP hz (by rintro rfl; exact hJQ hzQ)) (by
      by_contra hno
      push Not at hno
      apply hQP'
      rw [hQ]
      refine convexHull_min ?_ (hP ▸ convex_convexHull ℝ _)
      rintro _ ⟨I, hI, rfl⟩
      exact (iP I (hT2 I hI)).2 (hno I (hT2 I hI))) (by
      by_contra hno
      push Not at hno
      apply hPQ'
      rw [hP]
      refine convexHull_min ?_ (hQ ▸ convex_convexHull ℝ _)
      rintro _ ⟨I, hI, rfl⟩
      exact (iQ I (hT1 I hI)).2 (hno I (hT1 I hI)))
  have e1 : P = cLe k A μ := by
    apply Set.Subset.antisymm
    · conv_lhs => rw [hP]
      refine convexHull_mono (Set.image_mono fun I hI => ⟨hT1 I hI, ?_⟩)
      have h := (iP I (hT1 I hI)).1 (hP ▸ subset_convexHull ℝ _ ⟨I, hI, rfl⟩)
      rw [hg I (hT1 I hI)] at h
      have : ((I ∩ A).card : ℝ) ≤ μ := by
        by_contra hc; push Not at hc
        have := mul_pos hr (sub_pos.2 hc); linarith
      exact_mod_cast this
    · refine convexHull_min ?_ (hP ▸ convex_convexHull ℝ _)
      rintro _ ⟨I, ⟨hI, hIA⟩, rfl⟩
      rw [iP I hI, hg I hI]
      have : ((I ∩ A).card : ℝ) ≤ μ := by exact_mod_cast hIA
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)
  have e2 : Q = cGe k A μ := by
    apply Set.Subset.antisymm
    · conv_lhs => rw [hQ]
      refine convexHull_mono (Set.image_mono fun I hI => ⟨hT2 I hI, ?_⟩)
      have h := (iQ I (hT2 I hI)).1 (hQ ▸ subset_convexHull ℝ _ ⟨I, hI, rfl⟩)
      rw [hg I (hT2 I hI)] at h
      have : (μ : ℝ) ≤ (I ∩ A).card := by
        by_contra hc; push Not at hc
        have := mul_pos hr (sub_pos.2 hc); linarith
      exact_mod_cast this
    · refine convexHull_min ?_ (hQ ▸ convex_convexHull ℝ _)
      rintro _ ⟨I, ⟨hI, hIA⟩, rfl⟩
      rw [iQ I hI, hg I hI]
      have : (μ : ℝ) ≤ (I ∩ A).card := by exact_mod_cast hIA
      exact mul_nonneg hr.le (by linarith)
  exact ⟨A, μ, ⟨g1, g2, g3, g4⟩, by rw [e1, e2]⟩

/-! ### Positroidal splits come from intervals -/

lemma interval_of_positroid {k μ : ℕ} {A : Finset (Fin n)} (hg : Good k A μ)
    (hB : IsPositroid k (bLe k A μ)) (o : Fin n) (ho : (o : ℕ) = 0) (hoA : o ∉ A) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ A = ivl n a b := by
  classical
  have hAne : A.Nonempty := (good_nonempty hg).1
  obtain ⟨h1, h2, h3, h4⟩ := hg
  set y := A.min' hAne with hy
  set w := A.max' hAne with hw
  have hyA : y ∈ A := min'_mem _ _
  have hwA : w ∈ A := max'_mem _ _
  have hoy : o < y := by
    have hne : o ≠ y := by intro h; rw [h] at hoA; exact hoA hyA
    have : (o : ℕ) ≠ y := fun h => hne (Fin.ext h)
    exact Fin.lt_def.2 (by omega)
  have hyw : y ≤ w := min'_le _ _ hwA
  refine ⟨y, w + 1, by have := Fin.lt_def.1 hoy; omega, by have := Fin.le_def.1 hyw; omega,
    by omega, ?_⟩
  ext z
  simp only [ivl, mem_filter, mem_univ, true_and]
  constructor
  · intro hz
    have a1 := Fin.le_def.1 (min'_le A z hz)
    have a2 := Fin.le_def.1 (le_max' A z hz)
    exact ⟨a1, by omega⟩
  rintro ⟨hz1, hz2⟩
  by_contra hz
  have zy : y ≠ z := by rintro h; exact hz (h ▸ hyA)
  have zw : z ≠ w := by rintro h; exact hz (h ▸ hwA)
  have hyz : y < z := by
    have : (y : ℕ) ≠ z := fun h => zy (Fin.ext h)
    exact Fin.lt_def.2 (by omega)
  have hzw : z < w := by
    have : (z : ℕ) ≠ w := fun h => zw (Fin.ext h)
    exact Fin.lt_def.2 (by omega)
  have hoz := hoy.trans hyz
  have hyw' := hyz.trans hzw
  have hoc : o ∈ Aᶜ := mem_compl.2 hoA
  have hzc : z ∈ Aᶜ := mem_compl.2 hz
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := (A.erase y).erase w) (n := μ - 1) (by
    rw [card_erase_of_mem (mem_erase.2 ⟨hyw'.ne', hwA⟩), card_erase_of_mem hyA]; omega)
  obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq (s := (Aᶜ.erase o).erase z) (n := k - μ - 1) (by
    rw [card_erase_of_mem (mem_erase.2 ⟨hoz.ne', hzc⟩), card_erase_of_mem hoc]; omega)
  have hSA : ∀ x ∈ S, x ≠ w ∧ x ≠ y ∧ x ∈ A := fun x hx => by
    have := hS hx; rw [mem_erase, mem_erase] at this; exact this
  have hRA : ∀ x ∈ R, x ≠ z ∧ x ≠ o ∧ x ∉ A := fun x hx => by
    have := hR hx; rw [mem_erase, mem_erase, mem_compl] at this; exact this
  have hdis : Disjoint S R := disjoint_left.2 fun x h1 h2 => (hRA x h2).2.2 (hSA x h1).2.2
  have hc : (S ∪ R).card + 2 = k := by rw [card_union_of_disjoint hdis]; omega
  have ho' : o ∉ S ∪ R := by
    rw [mem_union]; rintro (h | h)
    · exact hoA (hSA _ h).2.2
    · exact (hRA _ h).2.1 rfl
  have hz' : z ∉ S ∪ R := by
    rw [mem_union]; rintro (h | h)
    · exact hz (hSA _ h).2.2
    · exact (hRA _ h).1 rfl
  have hy' : y ∉ S ∪ R := by
    rw [mem_union]; rintro (h | h)
    · exact (hSA _ h).2.1 rfl
    · exact (hRA _ h).2.2 hyA
  have hw' : w ∉ S ∪ R := by
    rw [mem_union]; rintro (h | h)
    · exact (hSA _ h).1 rfl
    · exact (hRA _ h).2.2 hwA
  have hUA : (S ∪ R) ∩ A = S := by
    ext x; simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h' (hRA x h).2.2
    · intro h; exact ⟨Or.inl h, (hSA x h).2.2⟩
  have hyS : y ∉ S := fun h => hy' (mem_union_left _ h)
  have hwS : w ∉ S := fun h => hw' (mem_union_left _ h)
  have crd : ∀ u v, u ≠ v → u ∉ S ∪ R → v ∉ S ∪ R → (insert u (insert v (S ∪ R))).card = k := by
    intro u v huv hu hv
    rw [card_insert_of_notMem (by rw [mem_insert]; rintro (h | h); exacts [huv h, hu h]),
      card_insert_of_notMem hv]; omega
  have := crossing hB hoy hyz hzw hc ho' hy' hz' hw' (by
      refine ⟨crd _ _ hoy.ne ho' hy', ?_⟩
      rw [insert_inter_of_notMem hoA, insert_inter_of_mem hyA, hUA,
        card_insert_of_notMem hyS]; omega) (by
      refine ⟨crd _ _ hzw.ne hz' hw', ?_⟩
      rw [insert_inter_of_notMem hz, insert_inter_of_mem hwA, hUA,
        card_insert_of_notMem hwS]; omega)
  have h5 := this.2
  rw [insert_inter_of_mem hyA, insert_inter_of_mem hwA, hUA, card_insert_of_notMem (by
    rw [mem_insert]; rintro (h | h); exacts [hyw'.ne h, hyS h]), card_insert_of_notMem hwS] at h5
  omega

lemma bases_of_polytope {k : ℕ} {B T : Set (Finset (Fin n))} (hB : ∀ I ∈ B, I.card = k)
    (hT : ∀ I ∈ T, I.card = k) (h : matroidPolytope B = matroidPolytope T) : B = T := by
  ext I
  constructor
  · intro hI
    refine vert_mem_hull hT (hB I hI) ?_
    change _ ∈ matroidPolytope T
    rw [← h]; exact subset_convexHull ℝ _ ⟨I, hI, rfl⟩
  · intro hI
    refine vert_mem_hull hB (hT I hI) ?_
    change _ ∈ matroidPolytope B
    rw [h]; exact subset_convexHull ℝ _ ⟨I, hI, rfl⟩

lemma positroidal_form {k : ℕ} (hn : 0 < n) {S : Set (Set (Fin n → ℝ))}
    (hS : S ∈ splitPositroidal k n) :
    ∃ a b μ : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ Good k (ivl n a b) μ ∧
      S = {cLe k (ivl n a b) μ, cGe k (ivl n a b) μ} := by
  obtain ⟨h1, h2, h3⟩ := hS
  obtain ⟨A, μ, hg, rfl⟩ := split_form h1 h3
  let o : Fin n := ⟨0, hn⟩
  -- we may assume that `0` is not in `A`
  obtain ⟨A, μ, hg, hoA, hS⟩ : ∃ (A' : Finset (Fin n)) (μ' : ℕ), Good k A' μ' ∧ o ∉ A' ∧
      ({cLe k A μ, cGe k A μ} : Set (Set (Fin n → ℝ))) = {cLe k A' μ', cGe k A' μ'} := by
    by_cases ho : o ∈ A
    · obtain ⟨g1, g2, g3, g4⟩ := hg
      refine ⟨Aᶜ, k - μ, ⟨by omega, by omega, g4, ?_⟩, by simpa using ho, ?_⟩
      · rw [compl_compl]; omega
      · unfold cLe cGe
        rw [bLe_compl (by omega), bGe_compl (by omega), Set.pair_comm]
    · exact ⟨A, μ, hg, ho, rfl⟩
  rw [hS] at h2 ⊢
  obtain ⟨B, hB, hBe⟩ := h2 (cLe k A μ) (by simp)
  have hBc : ∀ I ∈ B, I.card = k := by
    obtain ⟨-, V, -, hV⟩ := hB
    intro I hI; exact ((hV I).1 hI).1
  have e : B = bLe k A μ := bases_of_polytope hBc (fun I hI => hI.1) hBe.symm
  rw [e] at hB
  obtain ⟨a, b, ha, hab, hb, rfl⟩ := interval_of_positroid hg hB o rfl hoA
  exact ⟨a, b, μ, ha, hab, hb, hg, rfl⟩

/-! ### Counting -/

lemma card_ivl {a b : ℕ} (hb : b ≤ n) : (ivl n a b).card = b - a := by
  rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [ivl, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩

lemma cells_inj {k : ℕ} {A A' : Finset (Fin n)} {μ μ' : ℕ} (hg : Good k A μ) (hg' : Good k A' μ')
    {o : Fin n} (ho : o ∉ A) (ho' : o ∉ A')
    (h : ({cLe k A μ, cGe k A μ} : Set (Set (Fin n → ℝ))) = {cLe k A' μ', cGe k A' μ'}) :
    A ⊆ A' ∧ μ = μ' := by
  have hμ : μ ≤ k := by have := hg.2.1; omega
  have hμ' : μ' ≤ k := by have := hg'.2.1; omega
  have key : ∀ i ∈ A, ∃ I J : Finset (Fin n), I.card = k ∧ J.card = k ∧ (I ∩ A).card = μ ∧
      (J ∩ A).card = μ + 1 ∧ J = insert i (I.erase o) ∧ i ∉ I ∧ o ∈ I := by
    intro i hi
    obtain ⟨I, J, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      level (ν := μ) hg.2.1 hg.2.2.1 (by have := hg.2.2.2; omega) hi ho
    refine ⟨I, insert i (I.erase o), h1, by rw [card_swap h6 h5, h1], h3, ?_, rfl, h5, h6⟩
    have : insert i (I.erase o) ∩ A = insert i (I ∩ A) := by
      ext x; simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h.2, h'⟩
      · rintro (rfl | ⟨h, h'⟩)
        · exact ⟨Or.inl rfl, hi⟩
        · exact ⟨Or.inr ⟨by rintro rfl; exact ho h', h⟩, h'⟩
    rw [this, card_insert_of_notMem (fun h => h5 (mem_inter.1 h).1), h3]
  -- intersections with `A'` under the swap
  have sw : ∀ (I : Finset (Fin n)) (i : Fin n), i ∉ I →
      (insert i (I.erase o) ∩ A').card = (I ∩ A').card + if i ∈ A' then 1 else 0 := by
    intro I i hi
    have : I.erase o ∩ A' = I ∩ A' := by
      ext x; simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rintro rfl; exact ho' h.2, h.1⟩, h.2⟩⟩
    split_ifs with h
    · rw [insert_inter_of_mem h, this, card_insert_of_notMem (fun h => hi (mem_inter.1 h).1)]
    · rw [insert_inter_of_notMem h, this, add_zero]
  obtain ⟨⟨i0, hi0⟩, -⟩ := good_nonempty hg
  rcases Set.pair_eq_pair_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have lv : ∀ I : Finset (Fin n), I.card = k →
        (((I ∩ A).card ≤ μ ↔ (I ∩ A').card ≤ μ') ∧ (μ ≤ (I ∩ A).card ↔ μ' ≤ (I ∩ A').card)) := by
      intro I hI
      rw [← vert_cLe hI, ← vert_cLe hI, ← vert_cGe hμ hI, ← vert_cGe hμ' hI, e1, e2]
      exact ⟨Iff.rfl, Iff.rfl⟩
    have hsub : A ⊆ A' := by
      intro i hi
      obtain ⟨I, J, h1, h2, h3, h4, rfl, h6, h7⟩ := key i hi
      have a1 := lv I h1
      have a2 := lv _ h2
      rw [sw I i h6] at a2
      by_contra hc
      rw [ite_eq_right hc] at a2
      omega
    refine ⟨hsub, ?_⟩
    -- compare the levels at a set `I` inside
    have hsub' : A' ⊆ A := by
      intro i hi
      by_contra hc
      obtain ⟨I, J, h1, h2, h3, h4, rfl, h6, h7⟩ : ∃ I J : Finset (Fin n), I.card = k ∧
          J.card = k ∧ (I ∩ A').card = μ' ∧ (J ∩ A').card = μ' + 1 ∧ J = insert i (I.erase o) ∧
          i ∉ I ∧ o ∈ I := by
        obtain ⟨I, J, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          level (ν := μ') hg'.2.1 hg'.2.2.1 (by have := hg'.2.2.2; omega) hi ho'
        refine ⟨I, _, h1, by rw [card_swap h6 h5, h1], h3, ?_, rfl, h5, h6⟩
        rw [sw I i h5, ite_eq_left hi, h3]
      have a1 := lv I h1
      have a2 := lv _ h2
      have : insert i (I.erase o) ∩ A = I ∩ A := by
        rw [insert_inter_of_notMem hc]
        ext x; simp only [mem_inter, mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rintro rfl; exact ho h.2, h.1⟩, h.2⟩⟩
      rw [this] at a2
      omega
    have hAA : A = A' := Subset.antisymm hsub hsub'
    obtain ⟨I, J, h1, h2, h3, -⟩ := key i0 hi0
    have a1 := lv I h1
    rw [← hAA] at a1
    omega
  · exfalso
    have lv : ∀ I : Finset (Fin n), I.card = k →
        (((I ∩ A).card ≤ μ ↔ μ' ≤ (I ∩ A').card) ∧ (μ ≤ (I ∩ A).card ↔ (I ∩ A').card ≤ μ')) := by
      intro I hI
      rw [← vert_cLe hI, ← vert_cLe hI, ← vert_cGe hμ hI, ← vert_cGe hμ' hI, e1, e2]
      exact ⟨Iff.rfl, Iff.rfl⟩
    obtain ⟨I, J, h1, h2, h3, h4, rfl, h6, h7⟩ := key i0 hi0
    have a1 := lv I h1
    have a2 := lv _ h2
    rw [sw I i0 h6] at a2
    split_ifs at a2 <;> omega

/-- the index set `(μ, u, a)`: the split `x_a + ... + x_{a+μ+u-1} = μ` -/
def idx (k n : ℕ) : Finset (Σ _ : ℕ × ℕ, ℕ) :=
  (Icc 1 (k - 1) ×ˢ Icc 1 (n - k - 1)).sigma fun p => Icc 1 (n - p.1 - p.2)

/-- the split attached to an index -/
def spl (k n : ℕ) (t : Σ _ : ℕ × ℕ, ℕ) : Set (Set (Fin n → ℝ)) :=
  {cLe k (ivl n t.2 (t.2 + (t.1.1 + t.1.2))) t.1.1, cGe k (ivl n t.2 (t.2 + (t.1.1 + t.1.2))) t.1.1}

lemma mem_idx {k n : ℕ} {t : Σ _ : ℕ × ℕ, ℕ} : t ∈ idx k n ↔
    (1 ≤ t.1.1 ∧ t.1.1 ≤ k - 1) ∧ (1 ≤ t.1.2 ∧ t.1.2 ≤ n - k - 1) ∧
      1 ≤ t.2 ∧ t.2 ≤ n - t.1.1 - t.1.2 := by
  simp only [idx, mem_sigma, mem_product, mem_Icc, and_assoc]

lemma good_idx {k n : ℕ} (hk : 2 ≤ k) {t : Σ _ : ℕ × ℕ, ℕ} (ht : t ∈ idx k n) :
    Good k (ivl n t.2 (t.2 + (t.1.1 + t.1.2))) t.1.1 := by
  rw [mem_idx] at ht
  have h := card_ivl (n := n) (a := t.2) (b := t.2 + (t.1.1 + t.1.2)) (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [card_compl, Fintype.card_fin, h]; omega

lemma split_eq_image {k n : ℕ} (hk : 2 ≤ k) (hn : k < n) :
    splitPositroidal k n = spl k n '' (idx k n : Set _) := by
  ext S
  constructor
  · intro hS
    obtain ⟨a, b, μ, ha, hab, hb, hg, rfl⟩ := positroidal_form (by omega) hS
    obtain ⟨g1, g2, g3, g4⟩ := hg
    rw [card_compl, Fintype.card_fin] at g4
    rw [card_ivl hb] at g3 g4
    refine ⟨⟨(μ, b - a - μ), a⟩, ?_, ?_⟩
    · rw [mem_coe, mem_idx]; dsimp only; omega
    · have : a + (μ + (b - a - μ)) = b := by omega
      simp only [spl, this]
  · rintro ⟨t, ht, rfl⟩
    exact split_of_good (good_idx hk ht)

lemma spl_inj {k n : ℕ} (hk : 2 ≤ k) (hn : k < n) : Set.InjOn (spl k n) (idx k n : Set _) := by
  intro t ht t' ht' h
  have g := good_idx hk ht
  have g' := good_idx hk ht'
  rw [mem_coe, mem_idx] at ht ht'
  let o : Fin n := ⟨0, by omega⟩
  have ho : o ∉ ivl n t.2 (t.2 + (t.1.1 + t.1.2)) := by simp [ivl, o]; omega
  have ho' : o ∉ ivl n t'.2 (t'.2 + (t'.1.1 + t'.1.2)) := by simp [ivl, o]; omega
  obtain ⟨h1, h2⟩ := cells_inj g g' ho ho' h
  obtain ⟨h3, -⟩ := cells_inj g' g ho' ho h.symm
  have he := Subset.antisymm h1 h3
  have c1 := card_ivl (n := n) (a := t.2) (b := t.2 + (t.1.1 + t.1.2)) (by omega)
  have c2 := card_ivl (n := n) (a := t'.2) (b := t'.2 + (t'.1.1 + t'.1.2)) (by omega)
  rw [he, c2] at c1
  have m1 : (⟨t.2, by omega⟩ : Fin n) ∈ ivl n t.2 (t.2 + (t.1.1 + t.1.2)) := by
    simp [ivl]; omega
  have m2 : (⟨t'.2, by omega⟩ : Fin n) ∈ ivl n t'.2 (t'.2 + (t'.1.1 + t'.1.2)) := by
    simp [ivl]; omega
  rw [he] at m1
  rw [← he] at m2
  simp only [ivl, mem_filter, mem_univ, true_and] at m1 m2
  obtain ⟨⟨μ, u⟩, a⟩ := t
  obtain ⟨⟨μ', u'⟩, a'⟩ := t'
  dsimp only at *
  have e1 : a = a' := by omega
  have e2 : u = u' := by omega
  subst h2 e1 e2
  rfl

lemma sum_lin (C : ℚ) (d : ℕ) : ∑ u ∈ Icc 1 d, (C - u) = C * d - d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

lemma card_idx {k n : ℕ} (hk : 2 ≤ k) (hn : k < n) :
    ((idx k n).card : ℚ) = ((k : ℚ) - 1) / 2 * n * ((n : ℚ) - k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d + 1 := ⟨n - k - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : j + 1 + d + 1 - (j + 1) - 1 = d := by omega
  rw [idx, card_sigma, sum_product, e1, Nat.add_sub_cancel]
  push_cast
  have h1 : ∀ μ ∈ Icc 1 j, ∑ u ∈ Icc 1 d, ((#(Icc 1 (j + 1 + d + 1 - μ - u)) : ℕ) : ℚ) =
      (((j : ℚ) + d + 2) * d - d * (d + 1) / 2) - μ * d := by
    intro μ hμ
    rw [mem_Icc] at hμ
    rw [show (((j : ℚ) + d + 2) * d - d * (d + 1) / 2) - μ * d =
      ((j : ℚ) + d + 2 - μ) * d - d * (d + 1) / 2 by ring, ← sum_lin]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Icc] at hu
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, Nat.card_Icc, ← sum_mul]
  have h2 := sum_lin 0 j
  simp only [zero_sub, sum_neg_distrib, zero_mul] at h2
  have h3 : ∑ i ∈ Icc 1 j, (i : ℚ) = j * (j + 1) / 2 := by linarith
  rw [h3, nsmul_eq_mul, Nat.add_sub_cancel]
  ring

theorem solution : Statement := by
  intro k n hk hn
  rw [split_eq_image hk hn]
  refine ⟨(idx k n).finite_toSet.image _, ?_⟩
  rw [(spl_inj hk hn).ncard_image, Set.ncard_coe_finset, card_idx hk hn]

end Swarm
