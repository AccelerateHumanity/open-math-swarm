import Mathlib

namespace Swarm

open MeasureTheory Module
open scoped ENNReal Pointwise Nat

/-- The `f`-vector `F̃_j = (C(n,0), ..., C(n,j), 0, ..., 0)` of the `(j-1)`-skeleton of the full
simplex on `n` vertices, as a point of `ℝ^{n+1}` with coordinates `x_0, ..., x_n`. -/
noncomputable def skel (n j : ℕ) : Fin (n + 1) → ℝ :=
  fun k => if (k : ℕ) ≤ j then (n.choose k : ℝ) else 0

/-- The Kozlov simplex `Koz(n)`: the convex hull of `F̃_1, ..., F̃_n` (Definition 1 of the paper with
leg vector `c_k = C(n,k)`). -/
noncomputable def Koz (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  convexHull ℝ {x | ∃ j, 1 ≤ j ∧ j ≤ n ∧ x = skel n j}

/-- The shift by `d` in the degree coordinates: prepend `d` zeros (and pad with zeros at the end so
that the result lives in the Euclidean space `ℝ^{N+1}` with coordinates `x_0, ..., x_N`). -/
noncomputable def shift (n d N : ℕ) (x : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 fun k => if h : d ≤ (k : ℕ) ∧ (k : ℕ) - d < n + 1 then x ⟨k - d, h.2⟩ else 0

/-- The rank-two Kozlov polytope `Koz(n;0,d) = shift_0 Koz(n) + shift_d Koz(n)`, a Minkowski sum in
`ℝ^{N+1}` with `N = n + d`. -/
noncomputable def Koz2 (n d : ℕ) : Set (EuclideanSpace ℝ (Fin (n + d + 1))) :=
  shift n 0 (n + d) '' Koz n + shift n d (n + d) '' Koz n

/-- The normalised volume `NV(P) = D! · vol(P)`, where `D` is the dimension of (the affine hull of)
`P` and `vol` is the `D`-dimensional Euclidean volume, i.e. the Hausdorff measure `μHE[D]` normalised
to agree with Lebesgue measure on `D`-dimensional Euclidean spaces. This is formula (25) of the
paper. (The affine hull of `Koz(n;0,d)` is parallel to a coordinate subspace, so its lattice has
covolume one and no further normalisation is needed.) -/
noncomputable def NV {N : ℕ} (P : Set (EuclideanSpace ℝ (Fin N))) : ℝ≥0∞ :=
  ((finrank ℝ (vectorSpan ℝ P))! : ℝ≥0∞) * μHE[finrank ℝ (vectorSpan ℝ P)] P

/-- Conjecture 21 of J. Snellman, "Hilbert functions over the exterior algebra and f-vectors in
higher rank III: Lattice points of the Kozlov polytope" (arXiv:2611.26110): for every `n ≥ 1`, the
normalised volume `NV(Koz(n;0,d))` is weakly increasing in `d ≥ 0`. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → Monotone fun d : ℕ => NV (Koz2 n d)

/-! ### The binomial inequality -/

/-- The term of the volume formula belonging to the cell `j = i + 1`. -/
def term (n e j : ℕ) : ℕ :=
  (n - 1 + e).choose (e + j) * (∏ i ∈ Finset.range (e + j), n.choose (i + 2)) *
    ∏ i ∈ Finset.range (n - 1 - j), n.choose (j + 2 + i)

/-- The volume formula of Corollary 16. -/
def F (n e : ℕ) : ℕ := ∑ j ∈ Finset.range (n - e), term n e j

lemma le_choose (n : ℕ) : ∀ e, 1 ≤ e → e + 1 ≤ n → n ≤ n.choose e := by
  induction n with
  | zero => intro e _ h; omega
  | succ n ih =>
    intro e h1 h2
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Nat.choose_succ_succ]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · have h3 := ih e he (by omega)
      have h4 : 0 < n.choose (e + 1) := Nat.choose_pos (by omega)
      rw [Nat.succ_eq_add_one]
      omega

lemma prod_shift_le (n e : ℕ) (he : e + 2 ≤ n) :
    ∏ i ∈ Finset.range e, n.choose i ≤ ∏ i ∈ Finset.range e, n.choose (i + 2) := by
  have h1 : (∏ i ∈ Finset.range e, n.choose (i + 2)) * n.choose 1 * n.choose 0 =
      (∏ i ∈ Finset.range e, n.choose i) * n.choose e * n.choose (e + 1) := by
    rw [← Finset.prod_range_succ, ← Finset.prod_range_succ, Finset.prod_range_succ' _ (e + 1),
      Finset.prod_range_succ' _ e]
  simp only [Nat.choose_one_right, Nat.choose_zero_right, mul_one] at h1
  have h2 : n ≤ n.choose e * n.choose (e + 1) := by
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · simp
    · have := le_choose n e h0 (by omega)
      have h4 : 0 < n.choose (e + 1) := Nat.choose_pos (by omega)
      nlinarith
  have h3 : 0 < n := by omega
  refine Nat.le_of_mul_le_mul_right ?_ h3
  rw [h1, mul_assoc]
  exact Nat.mul_le_mul_left _ h2

lemma term_last_le (n e : ℕ) (he : e + 2 ≤ n) : term n e (n - 1 - e) ≤ term n e 0 := by
  unfold term
  have e1 : e + (n - 1 - e) = n - 1 := by omega
  have e2 : n - 1 - (n - 1 - e) = e := by omega
  have h1 : ∏ i ∈ Finset.range e, n.choose (n - 1 - e + 2 + i) =
      ∏ i ∈ Finset.range e, n.choose i := by
    rw [← Finset.prod_range_reflect (fun i => n.choose i) e]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [← Nat.choose_symm (by omega : e - 1 - i ≤ n)]
    congr 1; omega
  have h2 : (n - 1 + e).choose (n - 1) = (n - 1 + e).choose e := Nat.choose_symm_add
  rw [e1, e2, h1, h2]
  simp only [add_zero, Nat.sub_zero, zero_add]
  have h3 : ∏ i ∈ Finset.range (n - 1), n.choose (2 + i) =
      ∏ i ∈ Finset.range (n - 1), n.choose (i + 2) :=
    Finset.prod_congr rfl fun i _ => by rw [add_comm]
  rw [h3, mul_assoc, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (prod_shift_le n e he)

lemma term_succ (n e j q : ℕ) (hj : e + j + 2 ≤ n)
    (hq : q * (n - 1 + e).choose (e + j) ≤ (n + e).choose (e + j + 1)) :
    q * term n e j ≤ term n (e + 1) j := by
  unfold term
  have e1 : n - 1 + (e + 1) = n + e := by omega
  have e2 : e + 1 + j = e + j + 1 := by omega
  rw [e1, e2, Finset.prod_range_succ, ← mul_assoc, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have h : 0 < n.choose (e + j + 2) := Nat.choose_pos (by omega)
  calc _ ≤ (n + e).choose (e + j + 1) * ∏ i ∈ Finset.range (e + j), n.choose (i + 2) :=
        Nat.mul_le_mul_right _ hq
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ h

lemma F_succ (n e : ℕ) (he : e + 2 ≤ n) : F n e ≤ F n (e + 1) := by
  unfold F
  obtain ⟨m, hm⟩ : ∃ m, n - e = m + 2 := ⟨n - e - 2, by omega⟩
  have hm' : n - (e + 1) = m + 1 := by omega
  rw [hm, hm', Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ' _ m]
  have h1 : ∑ k ∈ Finset.range m, term n e (k + 1) ≤
      ∑ k ∈ Finset.range m, term n (e + 1) (k + 1) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have := Finset.mem_range.1 hk
    have h := term_succ n e (k + 1) 1 (by omega) (by
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      rw [one_mul, show p + 1 + e = (p + 1 - 1 + e) + 1 by omega, Nat.choose_succ_succ]
      omega)
    simpa using h
  have h2 : 2 * term n e 0 ≤ term n (e + 1) 0 := by
    refine term_succ n e 0 2 (by omega) ?_
    have h := Nat.add_one_mul_choose_eq (n - 1 + e) e
    rw [show n - 1 + e + 1 = n + e by omega] at h
    simp only [add_zero]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos e)
    rw [Nat.succ_eq_add_one, ← h]
    nlinarith [Nat.zero_le ((n - 1 + e).choose e)]
  have h3 := term_last_le n e he
  rw [show n - 1 - e = m + 1 by omega] at h3
  omega

lemma F_mono (n : ℕ) (hn : 1 ≤ n) : Monotone fun d => F n (min d (n - 1)) := by
  refine monotone_nat_of_le_succ fun d => ?_
  by_cases h : d + 2 ≤ n
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    exact F_succ n d h
  · rw [min_eq_right (by omega), min_eq_right (by omega)]

/-- Log-concavity of binomial coefficients. -/
lemma choose_logconcave (n m k : ℕ) (h : m ≤ k) :
    (n.choose m : ℝ) * n.choose (k + 1) ≤ n.choose (m + 1) * n.choose k := by
  by_cases hk : k ≤ n
  · have h1 : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n : ℝ) - k) := by
      have := Nat.choose_succ_right_eq n k
      have h2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk
      rw [← h2]; exact_mod_cast this
    have h2 : (n.choose (m + 1) : ℝ) * (m + 1) = n.choose m * ((n : ℝ) - m) := by
      have := Nat.choose_succ_right_eq n m
      have h2 : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub (h.trans hk)
      rw [← h2]; exact_mod_cast this
    have hk0 : (0 : ℝ) < (k + 1) * (m + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hk0
    have e1 : (n.choose m : ℝ) * n.choose (k + 1) * ((k + 1) * (m + 1)) =
        n.choose m * n.choose k * (((n : ℝ) - k) * (m + 1)) := by
      linear_combination (n.choose m : ℝ) * (m + 1) * h1
    have e2 : (n.choose (m + 1) : ℝ) * n.choose k * ((k + 1) * (m + 1)) =
        n.choose m * n.choose k * (((n : ℝ) - m) * (k + 1)) := by
      linear_combination (n.choose k : ℝ) * (k + 1) * h2
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 : (m : ℝ) ≤ k := by exact_mod_cast h
    have a2 : (k : ℝ) ≤ n := by exact_mod_cast hk
    have a3 : (0 : ℝ) ≤ m := by positivity
    nlinarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp only [Nat.cast_zero, mul_zero]; positivity

/-! ### Description of the polytopes by decreasing sequences -/

/-- Decreasing nonnegative sequences starting with `1, 1`. -/
def Sq (μ : ℕ → ℝ) : Prop := μ 0 = 1 ∧ μ 1 = 1 ∧ Antitone μ ∧ ∀ k, 0 ≤ μ k

lemma tele (μ : ℕ → ℝ) (k m : ℕ) :
    ∑ i ∈ Finset.range m, (μ (i + 1) - μ (i + 2)) * (if k ≤ i + 1 then (1 : ℝ) else 0) =
      if k ≤ m then μ (max k 1) - μ (m + 1) else 0 := by
  induction m with
  | zero =>
    by_cases h : k ≤ 0
    · have : k = 0 := by omega
      subst this; simp
    · simp [h]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : k ≤ m
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    · by_cases h' : k ≤ m + 1
      · have : k = m + 1 := by omega
        subst this
        rw [ite_eq_right h, ite_eq_left le_rfl, ite_eq_left le_rfl, max_eq_left (by omega)]; ring
      · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h']; ring

lemma mem_Koz (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) :
    x ∈ Koz n ↔ ∃ μ, Sq μ ∧ ∀ k : Fin (n + 1), x k = n.choose k * μ k := by
  constructor
  · intro hx
    have hc : Convex ℝ {x : Fin (n + 1) → ℝ | ∃ μ, Sq μ ∧ ∀ k : Fin (n + 1),
        x k = n.choose k * μ k} := by
      rintro x ⟨μ, ⟨a0, a1, a2, a3⟩, hμ⟩ y ⟨ν, ⟨b0, b1, b2, b3⟩, hν⟩ a b ha hb hab
      refine ⟨fun k => a * μ k + b * ν k, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [a0, b0, hab]
      · simp [a1, b1, hab]
      · intro i j hij
        have := a2 hij; have := b2 hij
        dsimp only
        gcongr
      · intro k; have := a3 k; have := b3 k; dsimp only; positivity
      · intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hμ, hν]; ring
    refine convexHull_min ?_ hc hx
    rintro _ ⟨j, h1, h2, rfl⟩
    refine ⟨fun k => if k ≤ j then 1 else 0, ⟨by simp, by simp [h1], ?_, ?_⟩, ?_⟩
    · intro a b hab
      dsimp only
      split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
    · intro k; dsimp only; split_ifs <;> norm_num
    · intro k; simp [skel]
  · rintro ⟨μ, ⟨a0, a1, a2, a3⟩, hμ⟩
    set μ' : ℕ → ℝ := fun k => if k ≤ n then μ k else 0 with hμ'
    have hanti : ∀ i, μ' (i + 1) ≤ μ' i := by
      intro i
      simp only [hμ']
      split_ifs
      · exact a2 (by omega)
      · omega
      · exact a3 _
      · exact le_rfl
    have hx : x = ∑ i ∈ Finset.range n, (μ' (i + 1) - μ' (i + 2)) • skel n (i + 1) := by
      funext k
      have hk : (k : ℕ) ≤ n := by omega
      have h := tele μ' k n
      rw [ite_eq_left hk] at h
      have h0 : μ' (n + 1) = 0 := by simp [hμ']
      have h1 : μ' (max (k : ℕ) 1) = μ k := by
        rcases Nat.eq_zero_or_pos (k : ℕ) with h2 | h2
        · rw [h2]; simp [hμ', hn, a0, a1]
        · rw [max_eq_left h2]; simp [hμ', hk]
      rw [h0, h1, sub_zero] at h
      rw [hμ, ← h, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, skel]
      split_ifs <;> ring
    rw [hx]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => sub_nonneg.2 (hanti (i + 1))) ?_ ?_
    · have h := tele μ' 0 n
      simp only [Nat.zero_le, ite_true, mul_one] at h
      rw [h]; simp [hμ', hn, a1]
    · intro i hi
      have := Finset.mem_range.1 hi
      exact subset_convexHull ℝ _ ⟨i + 1, by omega, by omega, rfl⟩

/-- The coordinates of `shift_0 p + shift_d q` in terms of the sequences of `p` and `q`. -/
noncomputable def val (n d : ℕ) (μ ν : ℕ → ℝ) (k : ℕ) : ℝ :=
  n.choose k * μ k + if d ≤ k then n.choose (k - d) * ν (k - d) else 0

lemma mem_Koz2 (n d : ℕ) (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin (n + d + 1))) :
    z ∈ Koz2 n d ↔ ∃ μ ν, Sq μ ∧ Sq ν ∧ ∀ k : Fin (n + d + 1), z k = val n d μ ν k := by
  have key : ∀ (p q : Fin (n + 1) → ℝ) (μ ν : ℕ → ℝ), (∀ k : Fin (n + 1), p k = n.choose k * μ k) →
      (∀ k : Fin (n + 1), q k = n.choose k * ν k) → ∀ k : Fin (n + d + 1),
      (shift n 0 (n + d) p + shift n d (n + d) q) k = val n d μ ν k := by
    intro p q μ ν hp hq k
    have hk := k.2
    simp only [shift, val, PiLp.add_apply, hp, hq]
    congr 1
    · by_cases h : (k : ℕ) < n + 1
      · simp [h]
      · simp [h, Nat.choose_eq_zero_of_lt (by omega : n < (k : ℕ))]
    · by_cases h : d ≤ (k : ℕ)
      · rw [dite_eq_left ⟨h, by omega⟩, ite_eq_left h]
      · rw [dite_eq_right (by tauto), ite_eq_right h]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨μ, h1, h2⟩ := (mem_Koz n hn p).1 hp
    obtain ⟨ν, h3, h4⟩ := (mem_Koz n hn q).1 hq
    exact ⟨μ, ν, h1, h3, key p q μ ν h2 h4⟩
  · rintro ⟨μ, ν, h1, h3, h⟩
    refine ⟨_, ⟨fun k => n.choose k * μ k, (mem_Koz n hn _).2 ⟨μ, h1, fun _ => rfl⟩, rfl⟩, _,
      ⟨fun k => n.choose k * ν k, (mem_Koz n hn _).2 ⟨ν, h3, fun _ => rfl⟩, rfl⟩, ?_⟩
    ext k
    rw [h k]
    exact key _ _ μ ν (fun _ => rfl) (fun _ => rfl) k

/-- Water filling: every point of the polytope lies in a cell of the staircase tiling. -/
lemma cover (n d : ℕ) (hd : d + 1 ≤ n) (μ ν : ℕ → ℝ) (hμ : Sq μ) (hν : Sq ν) :
    ∃ j, j < n - d ∧ ∃ μ' ν', Sq μ' ∧ Sq ν' ∧ (∀ k, val n d μ ν k = val n d μ' ν' k) ∧
      (∀ k, d + j + 1 < k → μ' k = 0) ∧ ∀ k, k ≤ j + 1 → ν' k = 1 := by
  obtain ⟨a0, a1, a2, a3⟩ := hμ
  obtain ⟨b0, b1, b2, b3⟩ := hν
  have cpos : ∀ k, k ≤ n → (0 : ℝ) < n.choose k := fun k hk => by exact_mod_cast Nat.choose_pos hk
  have b4 : ∀ k, ν k ≤ 1 := fun k => b0 ▸ b2 (Nat.zero_le k)
  set Q : ℕ → ℝ := fun k => val n d μ ν k - if d ≤ k then (n.choose (k - d) : ℝ) else 0 with hQ
  set R : ℕ → ℝ := fun k => Q k / n.choose k with hR
  set W : ℕ → ℝ := fun k => val n d μ ν (k + d) / n.choose k with hW
  have Q1 : Q (d + 1) = n.choose (d + 1) * μ (d + 1) := by
    simp [hQ, val, b1]
  -- the last degree in which something is left for the first summand
  set t := Nat.findGreatest (fun k => 0 < Q k ∨ k = d + 1) n with ht
  have t1 : d + 1 ≤ t := Nat.le_findGreatest hd (Or.inr rfl)
  have t2 : t ≤ n := Nat.findGreatest_le n
  have t3 : 0 ≤ Q t := by
    have h : 0 < Q t ∨ t = d + 1 :=
      Nat.findGreatest_spec (P := fun k => 0 < Q k ∨ k = d + 1) hd (Or.inr rfl)
    rcases h with h | h
    · exact h.le
    · rw [h, Q1]; exact mul_nonneg (by positivity) (a3 _)
  have t4 : ∀ k, t < k → Q k ≤ 0 := by
    intro k hk
    by_cases hkn : k ≤ n
    · have := Nat.findGreatest_is_greatest (P := fun k => 0 < Q k ∨ k = d + 1) hk hkn
      push Not at this
      exact this.1
    · simp only [hQ, val]
      rw [Nat.choose_eq_zero_of_lt (by omega : n < k), ite_eq_left (by omega), ite_eq_left (by omega)]
      have := b4 (k - d)
      have h2 : (0 : ℝ) ≤ n.choose (k - d) := by positivity
      simp only [Nat.cast_zero, zero_mul, zero_add]
      nlinarith
  have Rform : ∀ k, k ≤ n → R k = μ k -
      if d ≤ k then (n.choose (k - d) : ℝ) / n.choose k * (1 - ν (k - d)) else 0 := by
    intro k hk
    have := (cpos k hk).ne'
    simp only [hR, hQ, val]
    split_ifs
    · field_simp; ring
    · field_simp; ring
  have Rstep : ∀ k, k + 1 ≤ n → R (k + 1) ≤ R k := by
    intro k hk
    rw [Rform k (by omega), Rform (k + 1) hk]
    have h1 := a2 (Nat.le_succ k)
    by_cases h : d ≤ k
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      have e : k + 1 - d = (k - d) + 1 := by omega
      rw [e]
      have h2 := choose_logconcave n (k - d) k (by omega)
      have h3 : (n.choose (k - d) : ℝ) / n.choose k ≤ n.choose (k - d + 1) / n.choose (k + 1) := by
        rw [div_le_div_iff₀ (cpos k (by omega)) (cpos (k + 1) hk)]
        exact h2
      have h4 := b2 (Nat.le_succ (k - d))
      have h5 := b4 (k - d)
      have h6 : (n.choose (k - d) : ℝ) / n.choose k * (1 - ν (k - d)) ≤
          n.choose (k - d + 1) / n.choose (k + 1) * (1 - ν (k - d + 1)) :=
        mul_le_mul h3 (by simp only [Nat.succ_eq_add_one] at h4; linarith) (by linarith)
          (by positivity)
      simp only [Nat.succ_eq_add_one] at h1
      linarith
    · rw [ite_eq_right h]
      by_cases h' : d ≤ k + 1
      · have e : k + 1 - d = 0 := by omega
        rw [ite_eq_left h', e, b0]
        simpa using h1
      · rw [ite_eq_right h']
        simpa using h1
  have Ranti : ∀ i j, i ≤ j → j ≤ n → R j ≤ R i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (Rstep j hj).trans (ih (by omega))
  have Wform : ∀ k, k ≤ n → W k = ν k + (n.choose (k + d) : ℝ) / n.choose k * μ (k + d) := by
    intro k hk
    have := (cpos k hk).ne'
    simp only [hW, val]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel]
    field_simp; ring
  have Wstep : ∀ k, k + 1 ≤ n → W (k + 1) ≤ W k := by
    intro k hk
    rw [Wform k (by omega), Wform (k + 1) hk]
    have h1 := b2 (Nat.le_succ k)
    have h2 := choose_logconcave n k (k + d) (by omega)
    have h3 : (n.choose (k + 1 + d) : ℝ) / n.choose (k + 1) ≤ n.choose (k + d) / n.choose k := by
      rw [div_le_div_iff₀ (cpos (k + 1) hk) (cpos k (by omega)),
        show k + 1 + d = k + d + 1 by omega]
      linarith
    have h4 := mul_le_mul h3 (a2 (by omega : k + d ≤ k + 1 + d)) (a3 _) (by positivity)
    simp only [Nat.succ_eq_add_one] at h1
    linarith
  have Wanti : ∀ i j, i ≤ j → j ≤ n → W j ≤ W i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (Wstep j hj).trans (ih (by omega))
  have Wnn : ∀ k, k ≤ n → 0 ≤ W k := by
    intro k hk
    rw [Wform k hk]
    have := b3 k; have := a3 (k + d); positivity
  have Wle : ∀ k, k ≤ n → t < k + d → W k ≤ 1 := by
    intro k hk h
    have h1 := t4 _ h
    simp only [hQ] at h1
    rw [ite_eq_left (by omega), Nat.add_sub_cancel] at h1
    simp only [hW]
    rw [div_le_one (cpos k hk)]
    linarith
  have Rnn : ∀ k, k ≤ t → 0 ≤ R k := fun k hk =>
    (div_nonneg t3 (by positivity)).trans (Ranti k t hk t2)
  refine ⟨t - d - 1, by omega, fun k => if k ≤ t then R k else 0,
    fun k => if k + d ≤ t then 1 else if k ≤ n then W k else 0,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only
    rw [ite_eq_left (by omega), Rform 0 (by omega)]
    simp [a0, b0]
  · dsimp only
    rw [ite_eq_left (by omega), Rform 1 (by omega), a1]
    by_cases h : d ≤ 1
    · rw [ite_eq_left h]
      have : ν (1 - d) = 1 := by
        rcases (by omega : 1 - d = 0 ∨ 1 - d = 1) with h | h <;> rw [h] <;> assumption
      rw [this]; simp
    · rw [ite_eq_right h]; simp
  · intro i j hij
    dsimp only
    by_cases hj : j ≤ t
    · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]; exact Ranti i j hij (hj.trans t2)
    · rw [ite_eq_right hj]
      split_ifs with hi
      · exact Rnn i hi
      · exact le_rfl
  · intro k; dsimp only
    split_ifs with h
    · exact Rnn k h
    · exact le_rfl
  · dsimp only; rw [ite_eq_left (by omega)]
  · dsimp only; rw [ite_eq_left (by omega)]
  · intro i j hij
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first
      | exact le_rfl
      | omega
      | exact Wle j (by assumption) (by omega)
      | exact Wanti i j hij (by assumption)
      | exact zero_le_one
      | exact Wnn i (by assumption)
  · intro k; dsimp only
    split_ifs with h1 h2
    · exact zero_le_one
    · exact Wnn k h2
    · exact le_rfl
  · intro k
    by_cases hk : k ≤ t
    · have hc := (cpos k (hk.trans t2)).ne'
      have e : val n d μ ν k = Q k + if d ≤ k then (n.choose (k - d) : ℝ) else 0 := by
        simp only [hQ]; ring
      rw [e]
      simp only [val]
      rw [ite_eq_left hk]
      congr 1
      · simp only [hR]; field_simp
      · by_cases h : d ≤ k
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega), mul_one]
        · rw [ite_eq_right h, ite_eq_right h]
    · have e : val n d μ ν k = n.choose (k - d) * if k - d ≤ n then W (k - d) else 0 := by
        by_cases h : k - d ≤ n
        · have hc := (cpos (k - d) h).ne'
          rw [ite_eq_left h]
          simp only [hW]
          rw [show k - d + d = k by omega]
          field_simp
        · rw [ite_eq_right h]
          simp [val, Nat.choose_eq_zero_of_lt (by omega : n < k),
            Nat.choose_eq_zero_of_lt (by omega : n < k - d)]
      rw [e]
      conv_rhs => simp only [val]
      rw [ite_eq_right hk, ite_eq_left (by omega : d ≤ k), ite_eq_right (by omega : ¬ k - d + d ≤ t), mul_zero, zero_add]
  · intro k hk; dsimp only; rw [ite_eq_right (by omega)]
  · intro k hk; dsimp only; rw [ite_eq_left (by omega)]

/-! ### Volumes of order simplices and of the cells -/

/-- The order simplex `{t ≥ y_0 ≥ ... ≥ y_{a-1} ≥ 0}`. -/
def OS (a : ℕ) (t : ℝ) : Set (Fin a → ℝ) := {y | Antitone y ∧ ∀ i, 0 ≤ y i ∧ y i ≤ t}

lemma OS_closed (a : ℕ) (t : ℝ) : IsClosed (OS a t) := by
  have : OS a t = (⋂ i, ⋂ j, ⋂ _ : i ≤ j, {y : Fin a → ℝ | y j ≤ y i}) ∩
      ⋂ i, ({y : Fin a → ℝ | 0 ≤ y i} ∩ {y | y i ≤ t}) := by
    ext y; simp [OS, Antitone, Set.mem_iInter]
  rw [this]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  · exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_le (continuous_apply _) continuous_const)

lemma OS_succ (a : ℕ) (t : ℝ) (x : ℝ) (z : Fin a → ℝ) :
    (Fin.cons x z : Fin (a + 1) → ℝ) ∈ OS (a + 1) t ↔ x ∈ Set.Icc 0 t ∧ z ∈ OS a x := by
  constructor
  · rintro ⟨h1, h2⟩
    have h0 := h2 0
    refine ⟨by simpa using h0, fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
    · simpa using h1 (Fin.succ_le_succ_iff.2 hij)
    · simpa using (h2 i.succ).1
    · simpa using h1 (Fin.zero_le i.succ)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro _; exact le_rfl
      · intro _; simpa using (h4 j).2
      · intro h; exact absurd h (by simp)
      · intro h; simpa using h3 (Fin.succ_le_succ_iff.1 h)
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ⟨h1, h2⟩
      · simpa using ⟨(h4 i).1, (h4 i).2.trans h2⟩

lemma volume_OS (a : ℕ) : ∀ t : ℝ, 0 ≤ t → volume (OS a t) = ENNReal.ofReal (t ^ a / a !) := by
  induction a with
  | zero =>
    intro t _
    have : OS 0 t = Set.univ := by
      ext y; simp [OS, Subsingleton.antitone]
    rw [this, volume_pi, Measure.pi_of_empty]; simp
  | succ a ih =>
    intro t ht
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (a + 1) => ℝ) 0).symm
    rw [← h.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_apply]
    swap
    · exact (MeasurableEquiv.measurable _) (OS_closed _ _).measurableSet
    have h2 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (a + 1) => ℝ) 0).symm ⁻¹' OS (a + 1) t)) =
        (Set.Icc 0 t).indicator (fun x => ENNReal.ofReal (x ^ a / a !)) x := by
      intro x
      have h3 : Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (a + 1) => ℝ) 0).symm ⁻¹' OS (a + 1) t) =
          {z | x ∈ Set.Icc 0 t ∧ z ∈ OS a x} := by
        ext z
        change _ ↔ (x ∈ Set.Icc 0 t ∧ z ∈ OS a x)
        rw [← OS_succ]
        simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rw [h3]
      by_cases hx : x ∈ Set.Icc 0 t
      · rw [Set.indicator_of_mem hx, ← ih x hx.1]
        congr 1; ext z; simp [hx.1, hx.2]
      · rw [Set.indicator_of_notMem hx]
        simp [hx]
    simp_rw [h2]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      have : (a ! : ℝ) ≠ 0 := by positivity
      field_simp
      simp
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have := hx.1
      simp only [Pi.zero_apply]; positivity

lemma volume_scale (a : ℕ) (l s : Fin a → ℝ) (hl : ∀ i, 0 < l i) (S : Set (Fin a → ℝ)) :
    volume {x : Fin a → ℝ | (fun i => (x i - s i) / l i) ∈ S} =
      ENNReal.ofReal (∏ i, l i) * volume S := by
  classical
  have hp : 0 < ∏ i, (l i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.2 (hl i)
  have h1 : {x : Fin a → ℝ | (fun i => (x i - s i) / l i) ∈ S} =
      (fun x => x + -s) ⁻¹' ((Matrix.toLin' (Matrix.diagonal fun i => (l i)⁻¹)) ⁻¹' S) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    congr! 1
    funext i
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    ring
  have hd : LinearMap.det (Matrix.toLin' (Matrix.diagonal fun i => (l i)⁻¹)) = ∏ i, (l i)⁻¹ := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  rw [h1, measure_preimage_add_right, Measure.addHaar_preimage_linearMap _ (by rw [hd]; exact hp.ne'),
    hd, abs_of_pos (inv_pos.2 hp), Finset.prod_inv_distrib, inv_inv]

lemma volume_cell (a b : ℕ) (l s : Fin a → ℝ) (l' : Fin b → ℝ) (hl : ∀ i, 0 < l i)
    (hl' : ∀ i, 0 < l' i) :
    volume {x : Fin (a + b) → ℝ | (fun i => (x (Fin.castAdd b i) - s i) / l i) ∈ OS a 1 ∧
      (fun i => (x (Fin.natAdd a i)) / l' i) ∈ OS b 1} =
      ENNReal.ofReal ((∏ i, l i) * (∏ i, l' i) / (a ! * b !)) := by
  have h1 := volume_preserving_arrowCongr' (finSumFinEquiv (m := a) (n := b)).symm
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)
  have h := h2.comp h1
  have e : {x : Fin (a + b) → ℝ | (fun i => (x (Fin.castAdd b i) - s i) / l i) ∈ OS a 1 ∧
      (fun i => (x (Fin.natAdd a i)) / l' i) ∈ OS b 1} =
      (fun x => (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))
        (MeasurableEquiv.arrowCongr' (finSumFinEquiv (m := a) (n := b)).symm
          (MeasurableEquiv.refl ℝ) x)) ⁻¹'
      ({x | (fun i => (x i - s i) / l i) ∈ OS a 1} ×ˢ
        {x | (fun i => (x i - (0 : Fin b → ℝ) i) / l' i) ∈ OS b 1}) := by
    ext x
    simp [MeasurableEquiv.arrowCongr', MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      Equiv.arrowCongr', Equiv.arrowCongr]
  have m1 : MeasurableSet {x : Fin a → ℝ | (fun i => (x i - s i) / l i) ∈ OS a 1} :=
    ((OS_closed a 1).preimage (by fun_prop)).measurableSet
  have m2 : MeasurableSet {x : Fin b → ℝ | (fun i => (x i - (0 : Fin b → ℝ) i) / l' i) ∈ OS b 1} :=
    ((OS_closed b 1).preimage (by fun_prop)).measurableSet
  rw [e]
  refine (h.measure_preimage (m1.prod m2).nullMeasurableSet).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_scale a l s hl, volume_scale b l' 0 hl',
    volume_OS a 1 zero_le_one, volume_OS b 1 zero_le_one]
  have p1 : 0 < ∏ i, l i := Finset.prod_pos fun i _ => hl i
  have p2 : 0 < ∏ i, l' i := Finset.prod_pos fun i _ => hl' i
  rw [← ENNReal.ofReal_mul p1.le, ← ENNReal.ofReal_mul p2.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [one_pow]
  have : (a ! : ℝ) ≠ 0 := by positivity
  have : (b ! : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### The normalised volume of an isometric copy -/

lemma NV_image {D N : ℕ} (L : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (S : Set (EuclideanSpace ℝ (Fin D))) (hS : volume S ≠ 0) :
    NV ((fun y => L y + b) '' S) = (D ! : ℝ≥0∞) * volume S := by
  have h1 : affineSpan ℝ S = ⊤ := by
    by_contra h
    exact hS (measure_mono_null (subset_affineSpan ℝ S) (Measure.addHaar_affineSubspace _ _ h))
  have h2 : vectorSpan ℝ S = ⊤ := by
    rw [← direction_affineSpan, h1, AffineSubspace.direction_top]
  let f : EuclideanSpace ℝ (Fin D) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N) :=
    L.toLinearMap.toAffineMap + AffineMap.const ℝ _ b
  have hf : (fun y => L y + b) = f := by funext y; simp [f]
  have h3 : vectorSpan ℝ (f '' S) = LinearMap.range L.toLinearMap := by
    rw [← AffineMap.map_vectorSpan, h2, Submodule.map_top]
    congr 1
    simp [f]
  have h4 : finrank ℝ (vectorSpan ℝ (f '' S)) = D := by
    rw [h3, LinearMap.finrank_range_of_inj L.injective]; simp
  have hi : Isometry f := by
    rw [← hf]
    exact (IsometryEquiv.addRight b).isometry.comp L.isometry
  rw [hf, NV, h4, hi.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-! ### The staircase tiling and the volume formula -/

/-- The nonconstant degrees of `Koz(n;0,d)`, enumerated increasingly. -/
def g (n d i : ℕ) : ℕ := if i < n - 1 then i + 2 else i + 2 + (d - min d (n - 1))

lemma g_strictMono (n d : ℕ) : StrictMono (g n d) := by
  intro i j h
  simp only [g]
  split_ifs <;> omega

/-- The cell number `j` of the staircase tiling (cell `j + 1` in the paper), in the nonconstant
coordinates. -/
def cell (n d j : ℕ) : Set (Fin (n - 1 + min d (n - 1)) → ℝ) :=
  {x | ∃ μ ν, Sq μ ∧ Sq ν ∧ (∀ i, x i = val n d μ ν (g n d i)) ∧
    (∀ k, min d (n - 1) + j + 1 < k → μ k = 0) ∧ ∀ k, k ≤ j + 1 → ν k = 1}

/-- The polytope in the nonconstant coordinates. -/
def body (n d : ℕ) : Set (Fin (n - 1 + min d (n - 1)) → ℝ) :=
  {x | ∃ μ ν, Sq μ ∧ Sq ν ∧ ∀ i, x i = val n d μ ν (g n d i)}

lemma body_eq (n d : ℕ) (hn : 1 ≤ n) :
    body n d = ⋃ j ∈ Finset.range (n - min d (n - 1)), cell n d j := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨μ, ν, hμ, hν, hx⟩
    by_cases hd : d + 1 ≤ n
    · have e : min d (n - 1) = d := by omega
      obtain ⟨j, hj, μ', ν', h1, h2, h3, h4, h5⟩ := cover n d hd μ ν hμ hν
      exact ⟨j, by rw [e]; exact hj, μ', ν', h1, h2, fun i => by rw [hx i, h3], by rw [e]; exact h4,
        h5⟩
    · have e : min d (n - 1) = n - 1 := by omega
      obtain ⟨a0, a1, a2, a3⟩ := hμ
      refine ⟨0, by omega, fun k => if k ≤ n then μ k else 0, ν, ⟨by simp [a0], by simp [a1, hn],
        ?_, ?_⟩, hν, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only
        split_ifs
        · exact a2 hij
        · omega
        · exact a3 i
        · exact le_rfl
      · intro k; dsimp only
        split_ifs
        · exact a3 k
        · exact le_rfl
      · intro i
        rw [hx i]
        simp only [val]
        congr 1
        split_ifs with h
        · rfl
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · intro k hk; dsimp only; rw [ite_eq_right (by omega)]
      · intro k hk
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact hν.1
        · exact hν.2.1
  · rintro ⟨j, _, μ, ν, h1, h2, h3, _⟩
    exact ⟨μ, ν, h1, h2, h3⟩

/-- Extending a point of the order simplex to a decreasing sequence. -/
lemma extend_OS (a m : ℕ) (y : Fin a → ℝ) (hy : y ∈ OS a 1) :
    ∃ μ, Sq μ ∧ (∀ k, k ≤ m + 1 → μ k = 1) ∧ (∀ i : Fin a, μ (m + 2 + i) = y i) ∧
      ∀ k, m + 1 + a < k → μ k = 0 := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨fun k => if k ≤ m + 1 then 1 else if h : k - (m + 2) < a then y ⟨k - (m + 2), h⟩ else 0,
    ⟨by simp, by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le_one
      | (exfalso; omega)
      | exact (h2 _).2
      | exact (h2 _).1
      | exact h1 (by simp only [Fin.mk_le_mk]; omega)
  · intro k
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact (h2 _).1
    · exact le_rfl
  · intro k hk; dsimp only; rw [ite_eq_left hk]
  · intro i
    dsimp only
    rw [ite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
    ext; simp
  · intro k hk; dsimp only; rw [ite_eq_right (by omega), dite_eq_right (by omega)]

/-- The constant contributed by the second summand to a degree in which it is full. -/
noncomputable def fullPart (n d k : ℕ) : ℝ := if d ≤ k then (n.choose (k - d) : ℝ) else 0

lemma volume_cell' (n d j a b : ℕ) (hj : j < n - min d (n - 1)) (ha : a = min d (n - 1) + j)
    (hb : b = n - 1 - j) (hab : a + b = n - 1 + min d (n - 1)) :
    volume (cell n d j) = ENNReal.ofReal ((∏ i : Fin a, (n.choose (i + 2) : ℝ)) *
      (∏ i : Fin b, (n.choose (j + 2 + i) : ℝ)) / (a ! * b !)) ∧
    MeasurableSet (cell n d j) := by
  have hl : ∀ i : Fin a, (0 : ℝ) < n.choose (i + 2) := fun i => by
    exact_mod_cast Nat.choose_pos (by omega)
  have hl' : ∀ i : Fin b, (0 : ℝ) < n.choose (j + 2 + i) := fun i => by
    exact_mod_cast Nat.choose_pos (by omega)
  have ga : ∀ i : Fin a, g n d i = i + 2 := by
    intro i
    have := i.2
    simp only [g]; split_ifs <;> omega
  have gb : ∀ i : Fin b, g n d (a + i) = d + (j + 2 + i) := by
    intro i
    have := i.2
    simp only [g]; split_ifs <;> omega
  have va : ∀ μ ν : ℕ → ℝ, (∀ k, k ≤ j + 1 → ν k = 1) → ∀ i : Fin a,
      val n d μ ν (i + 2) = n.choose (i + 2) * μ (i + 2) + fullPart n d (i + 2) := by
    intro μ ν h i
    simp only [val, fullPart]
    split_ifs
    · rw [h _ (by omega), mul_one]
    · rfl
  have vb : ∀ μ ν : ℕ → ℝ, (∀ k, min d (n - 1) + j + 1 < k → μ k = 0) → ∀ i : Fin b,
      val n d μ ν (d + (j + 2 + i)) = n.choose (j + 2 + i) * ν (j + 2 + i) := by
    intro μ ν h i
    simp only [val]
    rw [h _ (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]; simp
  have key : cell n d j = (fun (x : Fin (n - 1 + min d (n - 1)) → ℝ) (i : Fin (a + b)) =>
      x (Fin.cast hab i)) ⁻¹' {x : Fin (a + b) → ℝ |
        (fun i : Fin a => (x (Fin.castAdd b i) - fullPart n d (i + 2)) / n.choose (i + 2)) ∈ OS a 1 ∧
        (fun i : Fin b => (x (Fin.natAdd a i)) / n.choose (j + 2 + i)) ∈ OS b 1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨μ, ν, ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, hx, h1, h2⟩
      constructor
      · have e : (fun i : Fin a => (x (Fin.cast hab (Fin.castAdd b i)) - fullPart n d (i + 2)) /
            n.choose (i + 2)) = fun i : Fin a => μ (i + 2) := by
          funext i
          have := (hl i).ne'
          rw [hx]
          simp only [Fin.val_cast, Fin.val_castAdd]
          rw [ga, va μ ν h2]
          field_simp; ring
        rw [e]
        exact ⟨fun i i' h => a2 (by have : (i : ℕ) ≤ i' := h
                                    omega), fun i => ⟨a3 _, a0 ▸ a2 (Nat.zero_le _)⟩⟩
      · have e : (fun i : Fin b => (x (Fin.cast hab (Fin.natAdd a i))) /
            n.choose (j + 2 + i)) = fun i : Fin b => ν (j + 2 + i) := by
          funext i
          have := (hl' i).ne'
          rw [hx]
          simp only [Fin.val_cast, Fin.val_natAdd]
          rw [gb, vb μ ν h1]
          field_simp
        rw [e]
        exact ⟨fun i i' h => b2 (by have : (i : ℕ) ≤ i' := h
                                    omega), fun i => ⟨b3 _, b0 ▸ b2 (Nat.zero_le _)⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨μ, m1, m2, m3, m4⟩ := extend_OS a 0 _ h1
      obtain ⟨ν, n1, n2, n3, n4⟩ := extend_OS b j _ h2
      have m4' : ∀ k, min d (n - 1) + j + 1 < k → μ k = 0 := fun k hk => m4 k (by omega)
      refine ⟨μ, ν, m1, n1, fun i => ?_, m4', n2⟩
      obtain ⟨i', rfl⟩ : ∃ i' : Fin (a + b), i = Fin.cast hab i' := ⟨Fin.cast hab.symm i, by simp⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i'
      · have := (hl i).ne'
        have h3 := m3 i
        rw [show 0 + 2 + (i : ℕ) = i + 2 by omega] at h3
        simp only [Fin.val_cast, Fin.val_castAdd]
        rw [ga, va μ ν n2, h3]
        field_simp; ring
      · have := (hl' i).ne'
        have h3 := n3 i
        simp only [Fin.val_cast, Fin.val_natAdd]
        rw [gb, vb μ ν m4', h3]
        field_simp
  have mp : MeasurePreserving (fun (x : Fin (n - 1 + min d (n - 1)) → ℝ) (i : Fin (a + b)) =>
      x (Fin.cast hab i)) := by
    clear key va vb ga gb hl hl' hj
    generalize n - 1 + min d (n - 1) = D at hab
    subst hab
    exact MeasurePreserving.id _
  have ms : MeasurableSet {x : Fin (a + b) → ℝ |
        (fun i : Fin a => (x (Fin.castAdd b i) - fullPart n d (i + 2)) / n.choose (i + 2)) ∈ OS a 1 ∧
        (fun i : Fin b => (x (Fin.natAdd a i)) / n.choose (j + 2 + i)) ∈ OS b 1} :=
    (((OS_closed a 1).preimage (by fun_prop)).inter
      ((OS_closed b 1).preimage (by fun_prop))).measurableSet
  rw [key]
  refine ⟨?_, mp.measurable ms⟩
  rw [mp.measure_preimage ms.nullMeasurableSet]
  exact volume_cell a b (fun i => (n.choose (i + 2) : ℝ)) (fun i => fullPart n d (i + 2))
    (fun i => (n.choose (j + 2 + i) : ℝ)) hl hl'

lemma cell_disjoint (n d j j' : ℕ) (hj : j < j') (hj' : j' < n - min d (n - 1)) :
    volume (cell n d j ∩ cell n d j') = 0 := by
  have e : min d (n - 1) = d := by omega
  have hi : d + j < n - 1 + min d (n - 1) := by omega
  refine measure_mono_null (t := {x | x ⟨d + j, hi⟩ = n.choose (j + 2)}) ?_
    (Measure.pi_hyperplane (fun _ => volume) _ _)
  rintro x ⟨⟨μ, ν, hμ, hν, hx, h1, h2⟩, ⟨μ', ν', hμ', hν', hx', h1', h2'⟩⟩
  have hg : g n d (d + j) = d + (j + 2) := by
    simp only [g]; split_ifs <;> omega
  have a := hx ⟨d + j, hi⟩
  have b := hx' ⟨d + j, hi⟩
  simp only [hg, val] at a b
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left] at a b
  rw [h1 _ (by omega), mul_zero, zero_add] at a
  rw [h2' _ (by omega), mul_one] at b
  have c1 : ν (j + 2) ≤ 1 := hν.1 ▸ hν.2.2.1 (Nat.zero_le _)
  have c2 := hμ'.2.2.2 (d + (j + 2))
  have c3 : (0 : ℝ) ≤ n.choose (j + 2) := by positivity
  have c4 : (0 : ℝ) ≤ n.choose (d + (j + 2)) := by positivity
  have c5 := mul_nonneg c4 c2
  have c6 := mul_le_mul_of_nonneg_left c1 c3
  show x _ = _
  linarith

lemma volume_body (n d : ℕ) (hn : 1 ≤ n) :
    ((n - 1 + min d (n - 1))! : ℝ≥0∞) * volume (body n d) = (F n (min d (n - 1)) : ℕ) := by
  rw [body_eq n d hn, measure_biUnion_finset₀, Finset.mul_sum, F, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    obtain ⟨a, ha⟩ : ∃ a, a = min d (n - 1) + j := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = n - 1 - j := ⟨_, rfl⟩
    have hab : a + b = n - 1 + min d (n - 1) := by omega
    rw [(volume_cell' n d j a b hj ha hb hab).1, term, ← hab, ← ha, ← hb,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h := Nat.add_choose_mul_factorial_mul_factorial a b
    rw [← Nat.choose_symm_add] at h
    have h' : ((a + b).choose a : ℝ) * a ! * b ! = (a + b)! := by exact_mod_cast h
    rw [← h']
    push_cast
    rw [Finset.prod_range, Finset.prod_range]
    have : (a ! : ℝ) ≠ 0 := by positivity
    have : (b ! : ℝ) ≠ 0 := by positivity
    field_simp
  · intro j hj j' hj' hne
    have hj := Finset.mem_range.1 hj
    have hj' := Finset.mem_range.1 hj'
    rcases lt_or_gt_of_ne hne with h | h
    · exact cell_disjoint n d j j' h hj'
    · show volume _ = 0
      rw [Set.inter_comm]
      exact cell_disjoint n d j' j h hj
  · intro j hj
    have hj := Finset.mem_range.1 hj
    exact (volume_cell' n d j _ _ hj rfl rfl (by omega)).2.nullMeasurableSet

lemma F_pos (n d : ℕ) (hn : 1 ≤ n) : 0 < F n (min d (n - 1)) := by
  refine Finset.sum_pos (fun j hj => ?_) ⟨0, Finset.mem_range.2 (by omega)⟩
  have := Finset.mem_range.1 hj
  refine Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) ?_) ?_
  · exact Finset.prod_pos fun i hi => Nat.choose_pos (by have := Finset.mem_range.1 hi; omega)
  · exact Finset.prod_pos fun i hi => Nat.choose_pos (by have := Finset.mem_range.1 hi; omega)

/-- The coordinate embedding of the nonconstant degrees. -/
noncomputable def emb (D N : ℕ) (f : Fin D → Fin N) (hf : Function.Injective f) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun y := WithLp.toLp 2 (Function.extend f (WithLp.ofLp y) 0)
  map_add' x y := by
    ext k
    by_cases h : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := h
      simp [hf.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' c x := by
    ext k
    by_cases h : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := h
      simp [hf.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    symm
    refine Finset.sum_of_injOn f hf.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
    · intro k _ hk
      have h : ¬ ∃ i, f i = k := by
        rintro ⟨i, rfl⟩; exact hk ⟨i, by simp, rfl⟩
      simp [Function.extend_apply' _ _ _ h]
    · intro i _
      simp [hf.extend_apply]

/-- The volume formula for `Koz(n;0,d)`: Corollary 16 for `d ≤ n - 1`, Proposition 20 for
`d ≥ n - 1`. -/
theorem NV_Koz2 (n d : ℕ) (hn : 1 ≤ n) : NV (Koz2 n d) = (F n (min d (n - 1)) : ℕ) := by
  have hg : ∀ i : Fin (n - 1 + min d (n - 1)), g n d i < n + d + 1 := by
    intro i
    have := i.2
    simp only [g]; split_ifs <;> omega
  let f : Fin (n - 1 + min d (n - 1)) → Fin (n + d + 1) := fun i => ⟨g n d i, hg i⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext ((g_strictMono n d).injective (by simpa [f] using h))
  let S : Set (EuclideanSpace ℝ (Fin (n - 1 + min d (n - 1)))) := WithLp.ofLp ⁻¹' body n d
  have mbody : MeasurableSet (body n d) := by
    rw [body_eq n d hn]
    exact Finset.measurableSet_biUnion _ fun j hj =>
      (volume_cell' n d j _ _ (Finset.mem_range.1 hj) rfl rfl
        (by have := Finset.mem_range.1 hj; omega)).2
  have hS : volume S = volume (body n d) :=
    (PiLp.volume_preserving_ofLp _).measure_preimage mbody.nullMeasurableSet
  let c : EuclideanSpace ℝ (Fin (n + d + 1)) := WithLp.toLp 2 fun k =>
    if ∃ i, f i = k then 0 else val n d (fun _ => 1) (fun _ => 1) k
  -- the coordinates outside the range of `f` are constant
  have hconst : ∀ k : Fin (n + d + 1), (¬ ∃ i, f i = k) → ∀ μ ν, Sq μ → Sq ν →
      val n d μ ν k = val n d (fun _ => 1) (fun _ => 1) k := by
    intro k hk μ ν hμ hν
    have hk2 := k.2
    have h1 : (k : ℕ) ≤ 1 ∨ (n < (k : ℕ) ∧ (k : ℕ) < d + 2) := by
      by_contra hcon
      apply hk
      by_cases h : (k : ℕ) ≤ n
      · refine ⟨⟨k - 2, by omega⟩, Fin.ext ?_⟩
        simp only [f, g]; split_ifs <;> omega
      · refine ⟨⟨k - 2 - (d - min d (n - 1)), by omega⟩, Fin.ext ?_⟩
        simp only [f, g]; split_ifs <;> omega
    have small : ∀ η, Sq η → ∀ m, m ≤ 1 → η m = 1 := by
      intro η hη m hm
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact hη.1
      · exact hη.2.1
    simp only [val]
    congr 1
    · rcases h1 with h | h
      · rw [small μ hμ _ h]
      · rw [Nat.choose_eq_zero_of_lt h.1]; simp
    · split_ifs
      · rw [small ν hν _ (by omega)]
      · rfl
  have himg : Koz2 n d = (fun y => emb _ _ f hf y + c) '' S := by
    ext z
    rw [mem_Koz2 n d hn]
    constructor
    · rintro ⟨μ, ν, hμ, hν, hz⟩
      refine ⟨WithLp.toLp 2 fun i => z (f i), ⟨μ, ν, hμ, hν, fun i => hz (f i)⟩, ?_⟩
      ext k
      by_cases h : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := h
        simp [emb, c, hf.extend_apply]
      · simp only [emb, c, PiLp.add_apply]
        show Function.extend f _ 0 k + ite _ _ _ = _
        rw [Function.extend_apply' _ _ _ h, ite_eq_right h, hz k, hconst k h μ ν hμ hν]
        simp
    · rintro ⟨y, ⟨μ, ν, hμ, hν, hy⟩, rfl⟩
      refine ⟨μ, ν, hμ, hν, fun k => ?_⟩
      by_cases h : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := h
        have := hy i
        simp only [emb, c, PiLp.add_apply]
        show Function.extend f _ 0 (f i) + ite _ _ _ = _
        rw [hf.extend_apply, ite_eq_left ⟨i, rfl⟩, add_zero]
        exact hy i
      · simp only [emb, c, PiLp.add_apply]
        show Function.extend f _ 0 k + ite _ _ _ = _
        rw [Function.extend_apply' _ _ _ h, ite_eq_right h, hconst k h μ ν hμ hν]
        simp
  have hvol := volume_body n d hn
  have hne : volume S ≠ 0 := by
    rw [hS]
    intro h
    rw [h, mul_zero] at hvol
    exact (F_pos n d hn).ne (by exact_mod_cast hvol)
  rw [himg, NV_image _ _ _ hne, hS, hvol]

/-- Conjecture 21: monotonicity follows from the volume formula and the binomial inequality. -/
theorem solution : Statement := by
  intro n hn d d' h
  simp only [NV_Koz2 n _ hn]
  exact_mod_cast F_mono n hn h

end Swarm
