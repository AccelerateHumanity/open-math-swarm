import Mathlib

namespace Swarm

open Filter Finset

/-- The set of consecutive sums `a_u + ... + a_v`, `u ≤ v`, of the elements
`a_1 < ... < a_k` of the finite set `A`, listed in increasing order. -/
def consecutiveSums (A : Finset ℕ) : Finset ℕ :=
  ((univ : Finset (Fin A.card × Fin A.card)).filter (fun q => q.1 ≤ q.2)).image
    (fun q => ∑ i ∈ Finset.Icc q.1 q.2, A.orderEmbOfFin rfl i)

open Classical in
/-- The probability that a `p`-random subset of `{1, ..., n}` (each element is kept
independently with probability `p`) has the property `E`. -/
noncomputable def randomSubsetProb (p : ℝ) (n : ℕ) (E : Finset ℕ → Prop) : ℝ :=
  ∑ A ∈ (Finset.Icc 1 n).powerset.filter E, p ^ A.card * (1 - p) ^ (n - A.card)

/-- Beker, arXiv:2311.10087, Question 3.2 (affirmative answer): for every `p ∈ (0,1)` there is
`c > 0` such that a `p`-random subset `A` of `{1, ..., n}` has at least `c n^2` distinct
consecutive sums with probability tending to `1` as `n → ∞`. -/
def Statement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => randomSubsetProb p n
      (fun A => c * (n : ℝ) ^ 2 ≤ ((consecutiveSums A).card : ℝ))) atTop (nhds 1)

/-- Partial sum of the elements of `A` that are at most `x`. -/
def P (A : Finset ℕ) (x : ℕ) : ℕ := ∑ a ∈ A.filter (· ≤ x), a


/-- Expectation of `f S` for a `p`-random subset `S` of `V`. -/
noncomputable def ex (p : ℝ) (V : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ V.powerset, p ^ S.card * (1 - p) ^ (V.card - S.card) * f S

lemma ex_empty (p : ℝ) (f : Finset ℕ → ℝ) : ex p ∅ f = f ∅ := by
  simp [ex]

lemma ex_insert (p : ℝ) {V : Finset ℕ} {x : ℕ} (hx : x ∉ V) (f : Finset ℕ → ℝ) :
    ex p (insert x V) f = (1 - p) * ex p V f + p * ex p V (fun S => f (insert x S)) := by
  unfold ex
  rw [Finset.sum_powerset_insert hx, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have h1 := Finset.card_le_card (Finset.mem_powerset.1 hS)
    rw [Finset.card_insert_of_notMem hx, Nat.succ_sub h1, pow_succ]
    ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have h2 : x ∉ S := fun h => hx (Finset.mem_powerset.1 hS h)
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem h2, Nat.add_sub_add_right,
      pow_succ]
    ring

lemma ex_congr (p : ℝ) {V : Finset ℕ} {f g : Finset ℕ → ℝ} (h : ∀ S ⊆ V, f S = g S) :
    ex p V f = ex p V g := by
  unfold ex
  exact Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.1 hS)]

lemma ex_mono {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {V : Finset ℕ} {f g : Finset ℕ → ℝ}
    (h : ∀ S ⊆ V, f S ≤ g S) : ex p V f ≤ ex p V g := by
  unfold ex
  refine Finset.sum_le_sum fun S hS => ?_
  have : 0 < 1 - p := by linarith
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.1 hS)) (by positivity)

lemma ex_const (p : ℝ) (V : Finset ℕ) (c : ℝ) : ex p V (fun _ => c) = c := by
  induction V using Finset.induction_on with
  | empty => simp [ex]
  | insert x V hx ih => rw [ex_insert p hx, ih]; ring

lemma ex_add (p : ℝ) (V : Finset ℕ) (f g : Finset ℕ → ℝ) :
    ex p V (fun S => f S + g S) = ex p V f + ex p V g := by
  unfold ex
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

lemma ex_mul (p : ℝ) (V : Finset ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    ex p V (fun S => c * f S) = c * ex p V f := by
  unfold ex
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

lemma ex_sub (p : ℝ) (V : Finset ℕ) (f g : Finset ℕ → ℝ) :
    ex p V (fun S => f S - g S) = ex p V f - ex p V g := by
  unfold ex
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

lemma ex_sum (p : ℝ) (V : Finset ℕ) {ι : Type*} (I : Finset ι) (f : ι → Finset ℕ → ℝ) :
    ex p V (fun S => ∑ i ∈ I, f i S) = ∑ i ∈ I, ex p V (f i) := by
  unfold ex
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]

lemma ex_union (p : ℝ) {V W : Finset ℕ} (h : Disjoint V W) (f : Finset ℕ → ℝ) :
    ex p (V ∪ W) f = ex p V (fun S => ex p W (fun T => f (S ∪ T))) := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [ex_empty]
  | insert x V hx ih =>
    rw [Finset.disjoint_insert_left] at h
    have hx' : x ∉ V ∪ W := by simp [hx, h.1]
    rw [Finset.insert_union, ex_insert p hx', ex_insert p hx, ih h.2, ih h.2]
    simp only [Finset.insert_union]

lemma ex_split (p : ℝ) {V W : Finset ℕ} (h : W ⊆ V) (f : Finset ℕ → ℝ) :
    ex p V f = ex p (V \ W) (fun S => ex p W (fun T => f (S ∪ T))) := by
  rw [← ex_union p Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

lemma ex_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {V : Finset ℕ} {f : Finset ℕ → ℝ}
    (h : ∀ S ⊆ V, 0 ≤ f S) : 0 ≤ ex p V f := by
  have := ex_mono h0 h1 (f := fun _ => 0) (g := f) h
  rwa [ex_const] at this

lemma ex_le {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {V : Finset ℕ} {f : Finset ℕ → ℝ} {c : ℝ}
    (h : ∀ S ⊆ V, f S ≤ c) : ex p V f ≤ c := by
  have := ex_mono h0 h1 (f := f) (g := fun _ => c) h
  rwa [ex_const] at this

/-- Two disjoint equally large sets `U`, `U'` are the outcome with the same probability. -/
lemma ex_pair {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {U U' : Finset ℕ} {r : ℕ}
    (hd : Disjoint U U') (hU : U.card = r) (hU' : U'.card = r) (hr : 1 ≤ r)
    {g : Finset ℕ → ℝ} {K V : ℝ} (hg : ∀ S ⊆ U ∪ U', g S ≤ K) (hV : g U + g U' ≤ 2 * V) :
    ex p (U ∪ U') g ≤ 2 * (p * (1 - p)) ^ r * V + (1 - 2 * (p * (1 - p)) ^ r) * K := by
  have hc : (U ∪ U').card = r + r := by rw [Finset.card_union_of_disjoint hd, hU, hU']
  have hq : 0 < 1 - p := by linarith
  have key : (p * (1 - p)) ^ r * (K - g U) + (p * (1 - p)) ^ r * (K - g U')
      ≤ ex p (U ∪ U') (fun S => K - g S) := by
    have hne : U ≠ U' := by
      rintro rfl
      rw [disjoint_self] at hd
      simp [hd] at hU
      omega
    unfold ex
    have hs : ({U, U'} : Finset (Finset ℕ)) ⊆ (U ∪ U').powerset := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact Finset.mem_powerset.2 Finset.subset_union_left
      · exact Finset.mem_powerset.2 Finset.subset_union_right
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hs ?_)
    · rw [Finset.sum_pair hne, hc, hU, hU', Nat.add_sub_cancel, mul_pow]
    · intro S hS _
      have := hg S (Finset.mem_powerset.1 hS)
      have : 0 ≤ K - g S := by linarith
      positivity
  rw [ex_sub, ex_const] at key
  have h3 : 0 < (p * (1 - p)) ^ r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hV h3.le]

/-- For every `d ≤ D`, `V` contains a pair at distance `d` avoiding any `N` given points. -/
def Rich (D : ℕ) (V : Finset ℕ) (N : ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ D → ∀ W : Finset ℕ, W.card ≤ N →
    ∃ x, x ∈ V ∧ x ∉ W ∧ x + d ∈ V ∧ x + d ∉ W

lemma Rich.mono {D N N' : ℕ} {V : Finset ℕ} (h : Rich D V N) (hN : N' ≤ N) : Rich D V N' :=
  fun d h1 h2 W hW => h d h1 h2 W (hW.trans hN)

lemma Rich.sdiff {D N N' : ℕ} {V G : Finset ℕ} (h : Rich D V N) (hN : N' + G.card ≤ N) :
    Rich D (V \ G) N' := by
  intro d h1 h2 W hW
  obtain ⟨x, a, b, c, e⟩ := h d h1 h2 (W ∪ G) ((Finset.card_union_le _ _).trans (by omega))
  simp only [Finset.mem_union, not_or] at b e
  exact ⟨x, by simp [a, b.2], b.1, by simp [c, e.2], e.1⟩

lemma Rich.gadget {D N : ℕ} {V : Finset ℕ} (h : Rich D V N) {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ D)
    (r : ℕ) (hr : 2 * r ≤ N) : ∃ U U' : Finset ℕ, U ⊆ V ∧ U' ⊆ V ∧ Disjoint U U' ∧
      U.card = r ∧ U'.card = r ∧ ∑ a ∈ U', a = ∑ a ∈ U, a + r * d := by
  induction r with
  | zero => exact ⟨∅, ∅, by simp⟩
  | succ r ih =>
    obtain ⟨U, U', a, b, c, e, f, g⟩ := ih (by omega)
    obtain ⟨x, k1, k2, k3, k4⟩ := h d h1 h2 (U ∪ U') ((Finset.card_union_le _ _).trans (by omega))
    simp only [Finset.mem_union, not_or] at k2 k4
    refine ⟨insert x U, insert (x + d) U', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset k1 a
    · exact Finset.insert_subset k3 b
    · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨?_, k4.1, c⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨by omega, k2.2⟩
    · rw [Finset.card_insert_of_notMem k2.1, e]
    · rw [Finset.card_insert_of_notMem k4.2, f]
    · rw [Finset.sum_insert k2.1, Finset.sum_insert k4.2, g]; ring

lemma rich_Ioc {D a l N : ℕ} (h1 : 2 * D ≤ l) (h2 : 4 * N < l) :
    Rich D (Finset.Ioc a (a + l)) N := by
  intro d hd1 hd2 W hW
  by_contra hcon
  push Not at hcon
  have hsub : Finset.Ioc a (a + (l - d)) ⊆ W ∪ W.image (fun x => x - d) := by
    intro x hx
    simp only [Finset.mem_Ioc] at hx
    by_cases hxW : x ∈ W
    · exact Finset.mem_union_left _ hxW
    · have := hcon x (by simp; omega) hxW (by simp; omega)
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨x + d, this, by simp⟩)
  have := Finset.card_le_card hsub
  have h3 := Finset.card_union_le W (W.image (fun x => x - d))
  have h4 : (W.image (fun x => x - d)).card ≤ W.card := Finset.card_image_le
  simp at this
  omega

/-- Smoothing by swaps: the sum of a random subset of a rich set is spread uniformly at scale
`2^k`, up to an exponentially small error. -/
lemma smooth {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {D R M : ℕ} {B : ℝ} (hB : 0 ≤ B) (k : ℕ)
    (hk : ∀ j < k, ∃ r d, r * d = 2 ^ j ∧ 1 ≤ r ∧ r ≤ R ∧ 1 ≤ d ∧ d ≤ D) :
    ∀ (V : Finset ℕ), Rich D V (2 * R * M * k) → ∀ (C : ℝ) (h : ℕ → ℝ), (∀ s, 0 ≤ h s) →
      (∀ s, h s ≤ B) → (∀ c, ∑ i ∈ Finset.range (2 ^ k), h (c + i) ≤ 2 ^ k * C) → ∀ b,
      ex p V (fun S => h (b + ∑ a ∈ S, a)) ≤ C + k * ((1 - 2 * (p * (1 - p)) ^ R) ^ M * B) := by
  have hq : 0 < 1 - p := by linarith
  have hpq : 0 < p * (1 - p) := by positivity
  have hpq4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  induction k with
  | zero =>
    intro V _ C h _ _ hC b
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine ex_le h0 h1 fun S _ => ?_
    simpa using hC (b + ∑ a ∈ S, a)
  | succ k ih =>
    obtain ⟨r, d, hrd, hr1, hrR, hd1, hdD⟩ := hk k (by omega)
    have ih' := ih (fun j hj => hk j (by omega))
    set η : ℝ := 1 - 2 * (p * (1 - p)) ^ R with hη
    have hRp : 0 < (p * (1 - p)) ^ R := by positivity
    have hR1 : 1 ≤ R := by omega
    have hη0 : 0 ≤ η := by
      have : (p * (1 - p)) ^ R ≤ (p * (1 - p)) ^ 1 :=
        pow_le_pow_of_le_one hpq.le (by linarith) hR1
      rw [pow_one] at this
      linarith
    have hqr : (p * (1 - p)) ^ R ≤ (p * (1 - p)) ^ r :=
      pow_le_pow_of_le_one hpq.le (by linarith) hrR
    have hqr4 : (p * (1 - p)) ^ r ≤ 1 / 4 := by
      have : (p * (1 - p)) ^ r ≤ (p * (1 - p)) ^ 1 :=
        pow_le_pow_of_le_one hpq.le (by linarith) hr1
      rw [pow_one] at this
      linarith
    intro V hV C h hh hhB hC
    have hC0 : 0 ≤ C := by
      have := (Finset.sum_nonneg fun i _ => hh (0 + i)).trans (hC 0)
      exact nonneg_of_mul_nonneg_right this (by positivity)
    set e : ℝ := k * (η ^ M * B) with he
    have he0 : 0 ≤ e := by positivity
    have inner : ∀ (M' : ℕ) (V : Finset ℕ), Rich D V (2 * R * M * k + 2 * R * M') → ∀ b,
        ex p V (fun S => h (b + ∑ a ∈ S, a)) ≤ C + e + η ^ M' * B := by
      intro M'
      induction M' with
      | zero =>
        intro V _ b
        refine ex_le h0 h1 fun S _ => ?_
        have := hhB (b + ∑ a ∈ S, a)
        simp only [pow_zero, one_mul]
        linarith
      | succ M' ihM =>
        intro V hV b
        obtain ⟨U, U', a1, a2, a3, a4, a5, a6⟩ := hV.gadget hd1 hdD r
          (by nlinarith [Nat.le_mul_of_pos_right (2 * R) (Nat.succ_pos M'), hrR,
            Nat.zero_le (2 * R * M * k)])
        have hcard : (U ∪ U').card = 2 * r := by
          rw [Finset.card_union_of_disjoint a3, a4, a5]; ring
        have hsd : Rich D (V \ (U ∪ U')) (2 * R * M * k + 2 * R * M') :=
          hV.sdiff (by rw [hcard]; nlinarith)
        have hGV : U ∪ U' ⊆ V := Finset.union_subset a1 a2
        have hsplit : ex p V (fun S => h (b + ∑ a ∈ S, a)) = ex p (U ∪ U') (fun S =>
            ex p (V \ (U ∪ U')) (fun T => h ((b + ∑ a ∈ S, a) + ∑ a ∈ T, a))) := by
          conv_lhs => rw [← Finset.union_sdiff_of_subset hGV]
          rw [ex_union p Finset.disjoint_sdiff]
          refine ex_congr p fun S hS => ex_congr p fun T hT => ?_
          rw [Finset.sum_union (Finset.disjoint_of_subset_left hS
            (Finset.disjoint_of_subset_right hT Finset.disjoint_sdiff)), add_assoc]
        rw [hsplit]
        have hK0 : 0 ≤ η ^ M' * B := by positivity
        have hpair := ex_pair h0 h1 a3 a4 a5 hr1
          (g := fun S => ex p (V \ (U ∪ U')) (fun T => h ((b + ∑ a ∈ S, a) + ∑ a ∈ T, a)))
          (K := C + e + η ^ M' * B) (V := C + e) (fun S _ => ihM _ hsd _) (by
            have := ih' (V \ (U ∪ U')) (hsd.mono (by omega)) C
              (fun s => (h s + h (s + 2 ^ k)) / 2) (fun s => by
                have := hh s; have := hh (s + 2 ^ k); positivity)
              (fun s => by have := hhB s; have := hhB (s + 2 ^ k); linarith)
              (fun c => by
                have h5 := hC c
                rw [pow_succ, mul_two, Finset.sum_range_add] at h5
                rw [← Finset.sum_div, Finset.sum_add_distrib]
                have h6 : ∑ x ∈ Finset.range (2 ^ k), h (c + (2 ^ k + x))
                    = ∑ x ∈ Finset.range (2 ^ k), h (c + x + 2 ^ k) :=
                  Finset.sum_congr rfl fun x _ => by congr 1; ring
                rw [h6] at h5
                rw [pow_succ] at h5
                linarith) (b + ∑ a ∈ U, a)
            have h7 : ex p (V \ (U ∪ U')) (fun S => (h (b + ∑ a ∈ U, a + ∑ a ∈ S, a)
                  + h (b + ∑ a ∈ U, a + ∑ a ∈ S, a + 2 ^ k)) / 2)
                = (1 / 2) * (ex p (V \ (U ∪ U')) (fun T => h ((b + ∑ a ∈ U, a) + ∑ a ∈ T, a))
                  + ex p (V \ (U ∪ U')) (fun T => h ((b + ∑ a ∈ U', a) + ∑ a ∈ T, a))) := by
              rw [← ex_add, ← ex_mul]
              refine ex_congr p fun S _ => ?_
              have : b + ∑ a ∈ U, a + ∑ a ∈ S, a + 2 ^ k = b + ∑ a ∈ U', a + ∑ a ∈ S, a := by
                rw [a6, hrd]; ring
              rw [this]; ring
            rw [h7] at this
            linarith)
        refine hpair.trans ?_
        have : (1 - 2 * (p * (1 - p)) ^ r) * (η ^ M' * B) ≤ η * (η ^ M' * B) :=
          mul_le_mul_of_nonneg_right (by linarith) hK0
        rw [pow_succ]
        nlinarith
    intro b
    refine (inner M V (hV.mono (by ring_nf; omega)) b).trans ?_
    rw [he]
    push_cast
    linarith


/-- Sum of the elements of `A` in `(u, v]`. -/
def seg (A : Finset ℕ) (u v : ℕ) : ℕ := ∑ a ∈ A.filter (fun a => u < a ∧ a ≤ v), a

/-- Pairs `u < u'` in `A` with `seg A u u' = s`. -/
def rho (A : Finset ℕ) (s : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun z => z.1 < z.2 ∧ seg A z.1 z.2 = s)).card

lemma seg_add (A : Finset ℕ) {u v w : ℕ} (h1 : u ≤ v) (h2 : v ≤ w) :
    seg A u w = seg A u v + seg A v w := by
  unfold seg
  rw [← Finset.sum_union]
  · congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h, h3, h4⟩
      by_cases hh : a ≤ v
      · exact Or.inl ⟨h, h3, hh⟩
      · exact Or.inr ⟨h, by omega, h4⟩
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩)
      · exact ⟨h, h3, by omega⟩
      · exact ⟨h, by omega, h4⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter] at ha hb
    omega


lemma seg_pos {A : Finset ℕ} {u v : ℕ} (hv : v ∈ A) (huv : u < v) : 0 < seg A u v := by
  have : v ≤ seg A u v :=
    Finset.single_le_sum (f := fun a => a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨hv, huv, le_rfl⟩)
  omega

/-- Number of elements of `A` in `(u, v]`. -/
def cnt (A : Finset ℕ) (u v : ℕ) : ℕ := (A.filter (fun a => u < a ∧ a ≤ v)).card

lemma cnt_add (A : Finset ℕ) {u v w : ℕ} (h1 : u ≤ v) (h2 : v ≤ w) :
    cnt A u w = cnt A u v + cnt A v w := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h, h3, h4⟩
      by_cases hh : a ≤ v
      · exact Or.inl ⟨h, h3, hh⟩
      · exact Or.inr ⟨h, by omega, h4⟩
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩)
      · exact ⟨h, h3, by omega⟩
      · exact ⟨h, by omega, h4⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter] at ha hb
    omega

lemma cnt_pos {A : Finset ℕ} {u v : ℕ} (hv : v ∈ A) (h : u < v) : 0 < cnt A u v :=
  Finset.card_pos.2 ⟨v, by simp [hv, h]⟩

lemma cnt_le (A : Finset ℕ) (u v : ℕ) : cnt A u v ≤ v - u := by
  have : A.filter (fun a => u < a ∧ a ≤ v) ⊆ Finset.Ioc u v := by
    intro a; simp
  simpa [cnt] using Finset.card_le_card this

lemma seg_le (A : Finset ℕ) (u v : ℕ) : seg A u v ≤ cnt A u v * v := by
  unfold seg cnt
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun a ha => (Finset.mem_filter.1 ha).2.2

lemma le_seg (A : Finset ℕ) (u v : ℕ) : cnt A u v * (u + 1) ≤ seg A u v := by
  unfold seg cnt
  rw [← smul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun a ha => (Finset.mem_filter.1 ha).2.1

/-- Shifting a block of `d` consecutive elements to the right increases its sum by at least `d`. -/
lemma seg_shift {A : Finset ℕ} {u u' v v' d : ℕ} (hv : v ∈ A)
    (huv : u < v) (h2 : v < v') (hd : cnt A u u' = d) (hd' : cnt A v v' = d) :
    u' < v' ∧ seg A u u' + d ≤ seg A v v' := by
  have hlt : u' < v' := by
    by_contra hc
    push Not at hc
    have e1 := cnt_add A huv.le (h2.le.trans hc)
    have e2 := cnt_add A h2.le hc
    have := cnt_pos hv huv
    omega
  refine ⟨hlt, ?_⟩
  rcases le_or_gt v u' with h | h
  · have c1 := cnt_add A huv.le h
    have c2 := cnt_add A h hlt.le
    have s1 := seg_add A huv.le h
    have s2 := seg_add A h hlt.le
    have b1 := seg_le A u v
    have b2 := le_seg A u' v'
    have b3 := cnt_le A v u'
    have b4 := cnt_pos hv huv
    set e := cnt A u v with he
    set f := cnt A v u' with hf
    have he' : cnt A u' v' = e := by omega
    rw [he'] at b2
    have hd2 : d = e + f := by omega
    have : e * v + e + e * f ≤ e * (u' + 1) := by
      have : v + 1 + f ≤ u' + 1 := by omega
      nlinarith [Nat.mul_le_mul_left e this]
    have : f ≤ e * f := Nat.le_mul_of_pos_left _ b4
    omega
  · have b1 := seg_le A u u'
    have b2 := le_seg A v v'
    rw [hd] at b1
    rw [hd'] at b2
    have : d * u' + d ≤ d * (v + 1) := by nlinarith
    omega

/-- Pairs in `A` with sum in the window `[c, c + w)` and at most `t`. -/
def win (A : Finset ℕ) (c w t : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun z => z.1 < z.2 ∧ c ≤ seg A z.1 z.2 ∧ seg A z.1 z.2 < c + w ∧
    seg A z.1 z.2 ≤ t)

lemma win_fiber (A : Finset ℕ) (c w t d : ℕ) (hd : 0 < d) :
    ((win A c w t).filter (fun z => cnt A z.1 z.2 = d)).card ≤ w / d + 1 := by
  have : ((win A c w t).filter (fun z => cnt A z.1 z.2 = d)).card ≤
      (Finset.range (w / d + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun z => (seg A z.1 z.2 - c) / d) ?_ ?_
    · intro z hz
      simp only [win, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
        Finset.mem_product] at hz
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · rintro ⟨u, u'⟩ hz ⟨v, v'⟩ hz' heq
      simp only [win, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
        Finset.mem_product] at hz hz' heq
      obtain ⟨⟨⟨a1, a2⟩, a3, a4, a5, a6⟩, a7⟩ := hz
      obtain ⟨⟨⟨b1, b2⟩, b3, b4, b5, b6⟩, b7⟩ := hz'
      have aux : ∀ x y : ℕ, c ≤ x → x + d ≤ y → (x - c) / d ≠ (y - c) / d := by
        intro x y hx hxy h
        have : (x - c + d) / d ≤ (y - c) / d := Nat.div_le_div_right (by omega)
        rw [Nat.add_div_right _ hd] at this
        omega
      rcases lt_trichotomy u v with h | h | h
      · exact absurd heq (aux _ _ a4 (seg_shift b1 h b3 a7 b7).2)
      · subst h
        rcases lt_trichotomy u' v' with h | h | h
        · have := cnt_add A a3.le h.le
          have := cnt_pos b2 h
          omega
        · rw [h]
        · have := cnt_add A b3.le h.le
          have := cnt_pos a2 h
          omega
      · exact absurd heq.symm (aux _ _ b4 (seg_shift a1 h a3 b7 a7).2)
  simpa using this

/-- Window bound: at most `8 T + 3 w` pairs have their sum in `[c, c+w)` and at most `T n`. -/
lemma win_card {n : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, n < 8 * a ∧ 4 * a ≤ n) (c w T : ℕ)
    (hw : 8 * w ≤ n) (hw1 : 1 ≤ w) : (win A c w (T * n)).card ≤ 8 * T + 3 * w := by
  have hn : 0 < n := by omega
  -- smallest relevant number of elements
  set a := max 1 ((4 * c + n - 1) / n) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have hmaps : ∀ z ∈ win A c w (T * n), cnt A z.1 z.2 ∈ Finset.Icc a (min (2 * a + 1) (8 * T)) := by
    rintro ⟨u, u'⟩ hz
    simp only [win, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6⟩ := hz
    have p1 := cnt_pos a2 a3
    have p2 : 4 * seg A u u' ≤ cnt A u u' * n := by
      have := seg_le A u u'
      have := (hA _ a2).2
      nlinarith [Nat.mul_le_mul_left (cnt A u u') this]
    have p3 : cnt A u u' * n < 8 * seg A u u' := by
      have := le_seg A u u'
      have := (hA _ a1).1
      nlinarith [Nat.mul_lt_mul_of_pos_left this p1]
    simp only [Finset.mem_Icc, le_min_iff]
    set d := cnt A u u' with hd
    refine ⟨?_, ?_, ?_⟩
    · refine max_le p1 ?_
      rw [Nat.div_le_iff_le_mul_add_pred hn]
      have := mul_comm n d
      omega
    · have h4 : 4 * c ≤ a * n := by
        have h5 : (4 * c + n - 1) / n ≤ a := le_max_right _ _
        rw [Nat.div_le_iff_le_mul_add_pred hn] at h5
        have := mul_comm n a
        omega
      by_contra hcon
      push Not at hcon
      have : (2 * a + 1 + 1) * n ≤ d * n := Nat.mul_le_mul_right n hcon
      nlinarith
    · by_contra hcon
      push Not at hcon
      have : (8 * T + 1) * n ≤ d * n := Nat.mul_le_mul_right n hcon
      nlinarith
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have step : ∀ d ∈ Finset.Icc a (min (2 * a + 1) (8 * T)),
      ((win A c w (T * n)).filter (fun z => cnt A z.1 z.2 = d)).card ≤ w / a + 1 := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have := win_fiber A c w (T * n) d (by omega)
    have : w / d ≤ w / a := Nat.div_le_div_left hd.1 (by omega)
    omega
  refine (Finset.sum_le_card_nsmul _ _ _ step).trans ?_
  rw [smul_eq_mul, Nat.card_Icc]
  set N := min (2 * a + 1) (8 * T) + 1 - a with hN
  have n1 : N ≤ a + 2 := by omega
  have n2 : N ≤ 8 * T := by omega
  have n3 : a * (w / a) ≤ w := Nat.mul_div_le w a
  have n4 : w / a ≤ a * (w / a) := Nat.le_mul_of_pos_left _ ha1
  nlinarith [Nat.mul_le_mul_right (w / a) n1]

/-- Truncated `rho`. -/
def rhoT (A : Finset ℕ) (t s : ℕ) : ℕ := if s ≤ t then rho A s else 0

lemma sum_rhoT (A : Finset ℕ) (t c w : ℕ) :
    ∑ i ∈ Finset.range w, rhoT A t (c + i) = (win A c w t).card := by
  have hm : ∀ z ∈ win A c w t, seg A z.1 z.2 - c ∈ Finset.range w := by
    intro z hz
    simp only [win, Finset.mem_filter] at hz
    simp only [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  unfold rhoT rho
  split_ifs with h
  · congr 1
    ext z
    simp only [win, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, by omega, by omega, by omega⟩, by omega⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
      exact ⟨h1, h2, by omega⟩
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz
    simp only [win, Finset.mem_filter] at hz
    omega

lemma rho_le {n : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, n < 8 * a ∧ 4 * a ≤ n) (hn : 8 ≤ n)
    (s T : ℕ) : rhoT A (T * n) s ≤ 8 * T + 3 := by
  have h1 := sum_rhoT A (T * n) s 1
  have h2 := win_card hA s 1 T (by omega) le_rfl
  simp at h1
  omega

lemma prob_mono {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (n : ℕ) {E E' : Finset ℕ → Prop}
    (h : ∀ A ⊆ Finset.Icc 1 n, E A → E' A) :
    randomSubsetProb p n E ≤ randomSubsetProb p n E' := by
  classical
  unfold randomSubsetProb
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨hA.1, h A hA.1 hA.2⟩
  · intro A _ _
    have : 0 < 1 - p := by linarith
    positivity

lemma prob_le_one {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (n : ℕ) (E : Finset ℕ → Prop) :
    randomSubsetProb p n E ≤ 1 := by
  classical
  refine (prob_mono h0 h1 n (E' := fun _ => True) (fun _ _ _ => trivial)).trans ?_
  unfold randomSubsetProb
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.Icc 1 n)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  simp [h]

/-- For `u < v` in `A`, `P v - P u` is a consecutive sum. -/
lemma sub_mem_consecutiveSums {A : Finset ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
    P A v - P A u ∈ consecutiveSums A := by
  classical
  let e := A.orderIsoOfFin rfl
  have he : ∀ i, ((e i : A) : ℕ) = A.orderEmbOfFin rfl i := fun i => by simp [e]
  let i := e.symm ⟨u, hu⟩
  let j := e.symm ⟨v, hv⟩
  have hi : A.orderEmbOfFin rfl i = u := by rw [← he]; simp [i]
  have hj : A.orderEmbOfFin rfl j = v := by rw [← he]; simp [j]
  have hij : i < j := by
    rw [← (A.orderEmbOfFin rfl).lt_iff_lt, hi, hj]; exact huv
  have hlt : i.1 + 1 < A.card := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.2
  unfold consecutiveSums
  refine Finset.mem_image.2 ⟨(⟨i.1 + 1, hlt⟩, j), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.succ_le_of_lt hij
  · have hsplit : P A v = P A u + ∑ a ∈ A.filter (fun a => u < a ∧ a ≤ v), a := by
      unfold P
      rw [← Finset.sum_union]
      · congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h, h'⟩
          by_cases hh : a ≤ u
          · exact Or.inl ⟨h, hh⟩
          · exact Or.inr ⟨h, by omega, h'⟩
        · rintro (⟨h, h'⟩ | ⟨h, h', h''⟩)
          · exact ⟨h, by omega⟩
          · exact ⟨h, h''⟩
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_filter] at ha hb
        omega
    rw [hsplit, Nat.add_sub_cancel_left]
    refine Finset.sum_bij (fun k _ => A.orderEmbOfFin rfl k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine Finset.mem_filter.2 ⟨A.orderEmbOfFin_mem rfl k, ?_, ?_⟩
      · rw [← hi]; exact (A.orderEmbOfFin rfl).lt_iff_lt.2 (Nat.lt_of_succ_le hk.1)
      · rw [← hj]; exact (A.orderEmbOfFin rfl).le_iff_le.2 hk.2
    · intro k _ k' _ h
      exact (A.orderEmbOfFin rfl).injective h
    · intro a ha
      simp only [Finset.mem_filter] at ha
      let k := e.symm ⟨a, ha.1⟩
      have hk : A.orderEmbOfFin rfl k = a := by rw [← he]; simp [k]
      refine ⟨k, ?_, hk⟩
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have : i < k := by rw [← (A.orderEmbOfFin rfl).lt_iff_lt, hi, hk]; exact ha.2.1
        exact Nat.succ_le_of_lt this
      · rw [← (A.orderEmbOfFin rfl).le_iff_le, hk, hj]; exact ha.2.2
    · intro k _; rfl


lemma seg_mem_consecutiveSums {A : Finset ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
    seg A u v ∈ consecutiveSums A := by
  have h : ∀ x, P A x = seg A 0 x + ∑ a ∈ A.filter (fun a => a = 0), a := by
    intro x
    have : ∑ a ∈ A.filter (fun a => a = 0), a = 0 :=
      Finset.sum_eq_zero fun a ha => (Finset.mem_filter.1 ha).2
    rw [this, add_zero]
    unfold P seg
    symm
    refine Finset.sum_subset ?_ ?_
    · intro a
      simp only [Finset.mem_filter]
      exact fun h => ⟨h.1, h.2.2⟩
    · intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      by_contra hne
      exact hb ⟨ha.1, by omega, ha.2⟩
  have h2 := sub_mem_consecutiveSums hu hv huv
  rw [h, h, seg_add A (Nat.zero_le u) huv.le] at h2
  convert h2 using 1
  omega

/-- Counting new sums at each right endpoint. -/
lemma det {A L I : Finset ℕ} (hL : L ⊆ A) (hI : I ⊆ A) (hLI : ∀ u ∈ L, ∀ v ∈ I, u < v)
    (hseg : ∀ u ∈ L, ∀ u' ∈ L, seg A u u' = seg L u u') :
    I.card * L.card ≤ (consecutiveSums A).card +
      ∑ m ∈ I, min L.card (∑ v ∈ I.filter (· < m), rho L (seg A v m)) := by
  classical
  let S : ℕ → Finset ℕ := fun m => L.image (fun u => seg A u m)
  let D : ℕ → Finset ℕ := fun m => S m \ (I.filter (· < m)).biUnion S
  have hScard : ∀ m ∈ I, (S m).card = L.card := by
    intro m hm
    refine Finset.card_image_of_injOn ?_
    intro u hu u' hu' h
    simp only at h
    have hu := Finset.mem_coe.1 hu
    have hu' := Finset.mem_coe.1 hu'
    rcases lt_trichotomy u u' with h1 | h1 | h1
    · have := seg_add A h1.le (hLI _ hu' _ hm).le
      have := seg_pos (hL hu') h1
      omega
    · exact h1
    · have := seg_add A h1.le (hLI _ hu _ hm).le
      have := seg_pos (hL hu) h1
      omega
  have hinter : ∀ m ∈ I, ∀ v ∈ I, v < m → (S m ∩ S v).card ≤ rho L (seg A v m) := by
    intro m hm v hv hvm
    have hsub : S m ∩ S v ⊆ ((L ×ˢ L).filter
        (fun z => z.1 < z.2 ∧ seg L z.1 z.2 = seg A v m)).image (fun z => seg A z.2 m) := by
      intro s hs
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hs
      obtain ⟨u, hu, hus⟩ := Finset.mem_image.1 h1
      obtain ⟨u', hu', hus'⟩ := Finset.mem_image.1 h2
      have e1 := seg_add A (hLI _ hu' _ hv).le hvm.le
      have e0 := seg_pos (hI hm) hvm
      have hlt : u' < u := by
        by_contra hc
        push Not at hc
        have e2 := seg_add A hc (hLI _ hu' _ hm).le
        omega
      have e2 := seg_add A hlt.le (hLI _ hu _ hm).le
      refine Finset.mem_image.2 ⟨(u', u), ?_, hus⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hu', hu⟩, hlt, ?_⟩
      rw [← hseg _ hu' _ hu]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hD : ∀ m ∈ I, L.card ≤ (D m).card
      + min L.card (∑ v ∈ I.filter (· < m), rho L (seg A v m)) := by
    intro m hm
    have h1 : (S m).card ≤ (D m).card + ∑ v ∈ I.filter (· < m), rho L (seg A v m) := by
      have h2 : S m ⊆ D m ∪ (I.filter (· < m)).biUnion (fun v => S m ∩ S v) := by
        intro s hs
        by_cases h : s ∈ (I.filter (· < m)).biUnion S
        · refine Finset.mem_union_right _ ?_
          obtain ⟨v, hv, hsv⟩ := Finset.mem_biUnion.1 h
          exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_inter.2 ⟨hs, hsv⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hs, h⟩)
      refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans ?_)
      refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
      refine Finset.sum_le_sum fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      exact hinter m hm v hv1 hv2
    rw [hScard m hm] at h1
    omega
  have hdisj : ∑ m ∈ I, (D m).card ≤ (consecutiveSums A).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun s hs => ?_
      obtain ⟨m, hm, hsm⟩ := Finset.mem_biUnion.1 hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hsm).1
      exact seg_mem_consecutiveSums (hL hu) (hI hm) (hLI _ hu _ hm)
    · have aux : ∀ m ∈ I, ∀ m' ∈ I, m < m' → Disjoint (D m) (D m') := by
        intro m hm m' _ hlt
        rw [Finset.disjoint_left]
        intro s hs hs'
        exact (Finset.mem_sdiff.1 hs').2 (Finset.mem_biUnion.2
          ⟨m, Finset.mem_filter.2 ⟨hm, hlt⟩, (Finset.mem_sdiff.1 hs).1⟩)
      intro m hm m' hm' hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact aux m hm m' hm' h
      · exact (aux m' hm' m hm h).symm
  calc I.card * L.card = ∑ m ∈ I, L.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ m ∈ I, ((D m).card + min L.card (∑ v ∈ I.filter (· < m), rho L (seg A v m))) :=
        Finset.sum_le_sum hD
    _ ≤ _ := by rw [Finset.sum_add_distrib]; omega

lemma card_le_of_sub_Ioc {L : Finset ℕ} {x0 y : ℕ} (hL : L ⊆ Finset.Ioc x0 (x0 + y)) :
    L.card ≤ y := by
  have := Finset.card_le_card hL
  simpa using this

lemma fiber_le_card (L : Finset ℕ) (c w t d : ℕ) :
    ((win L c w t).filter (fun z => cnt L z.1 z.2 = d)).card ≤ L.card := by
  refine Finset.card_le_card_of_injOn (fun z => z.1) ?_ ?_
  · intro z hz
    simp only [win, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
      Finset.mem_product] at hz
    exact hz.1.1.1
  · rintro ⟨u, u'⟩ hz ⟨v, v'⟩ hz' heq
    simp only [win, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq,
      Finset.mem_product] at hz hz' heq
    subst heq
    obtain ⟨⟨⟨a1, a2⟩, a3, a4, a5, a6⟩, a7⟩ := hz
    obtain ⟨⟨⟨b1, b2⟩, b3, b4, b5, b6⟩, b7⟩ := hz'
    rcases lt_trichotomy u' v' with h | h | h
    · have := cnt_add L a3.le h.le
      have := cnt_pos b2 h
      omega
    · rw [h]
    · have := cnt_add L b3.le h.le
      have := cnt_pos a2 h
      omega

lemma win_card_core {L : Finset ℕ} {x0 y : ℕ} (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (hx0 : 1 ≤ x0)
    (c w t : ℕ) (hc : 1 ≤ c) :
    ((win L c w t).card : ℝ) ≤ ((c:ℝ) * y / (x0:ℝ) ^ 2 + w / x0 + 1) *
      min ((w:ℝ) * (x0 + y) / c + 1) y := by
  classical
  have hx0r : (0:ℝ) < x0 := by exact_mod_cast hx0
  have hcr : (0:ℝ) < c := by exact_mod_cast hc
  have hxy : (0:ℝ) < (x0:ℝ) + y := by positivity
  set α : ℝ := (c:ℝ) / (x0 + y) with hα
  set β : ℝ := ((c:ℝ) + w) / x0 with hβ
  have hmaps : ∀ z ∈ win L c w t, cnt L z.1 z.2 ∈ Finset.Ico ⌈α⌉₊ ⌈β⌉₊ := by
    rintro ⟨u, u'⟩ hz
    simp only [win, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6⟩ := hz
    have h1 := le_seg L u u'
    have h2 := seg_le L u u'
    have hu := Finset.mem_Ioc.1 (hL a1)
    have hu' := Finset.mem_Ioc.1 (hL a2)
    have e1 : c ≤ cnt L u u' * (x0 + y) := by
      have := Nat.mul_le_mul_left (cnt L u u') hu'.2
      omega
    have e2 : cnt L u u' * x0 < c + w := by
      have := Nat.mul_le_mul_left (cnt L u u') (show x0 ≤ u + 1 by omega)
      omega
    simp only [Finset.mem_Ico]
    constructor
    · rw [Nat.ceil_le, hα, div_le_iff₀ hxy]
      exact_mod_cast e1
    · rw [Nat.lt_ceil, hβ, lt_div_iff₀ hx0r]
      exact_mod_cast e2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  have hfib : ∀ d ∈ Finset.Ico ⌈α⌉₊ ⌈β⌉₊,
      (((win L c w t).filter (fun z => cnt L z.1 z.2 = d)).card : ℝ)
        ≤ min ((w:ℝ) * (x0 + y) / c + 1) y := by
    intro d hd
    rw [Finset.mem_Ico, Nat.ceil_le] at hd
    have hdpos : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd.1
    have hd0 : 0 < d := by exact_mod_cast hdpos
    refine le_min ?_ ?_
    · have h1 := win_fiber L c w t d hd0
      have h2 : (((win L c w t).filter (fun z => cnt L z.1 z.2 = d)).card : ℝ)
          ≤ ((w / d : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have h3 : ((w / d : ℕ) : ℝ) ≤ (w:ℝ) / d := Nat.cast_div_le
      have h4 : (w:ℝ) / d ≤ (w:ℝ) * (x0 + y) / c := by
        rw [div_le_div_iff₀ hdpos hcr]
        have : (c:ℝ) ≤ d * (x0 + y) := by
          rw [hα, div_le_iff₀ hxy] at hd
          linarith [hd.1]
        have hw : (0:ℝ) ≤ w := by positivity
        nlinarith
      linarith
    · have := (fiber_le_card L c w t d).trans (card_le_of_sub_Ioc hL)
      exact_mod_cast this
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  have hm : 0 ≤ min ((w:ℝ) * (x0 + y) / c + 1) y := le_min (by positivity) (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ hm
  have hab : (((⌈β⌉₊ - ⌈α⌉₊ : ℕ)) : ℝ) ≤ β + 1 - α := by
    rcases le_total ⌈α⌉₊ ⌈β⌉₊ with h | h
    · rw [Nat.cast_sub h]
      have := Nat.ceil_lt_add_one (show 0 ≤ β by positivity)
      have := Nat.le_ceil α
      linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have : α ≤ β := by
        rw [hα, hβ, div_le_div_iff₀ hxy hx0r]
        have : (0:ℝ) ≤ w := by positivity
        have : (0:ℝ) ≤ y := by positivity
        nlinarith
      linarith
  refine hab.trans ?_
  have : (c:ℝ) / x0 - c / (x0 + y) ≤ c * y / (x0:ℝ) ^ 2 := by
    rw [div_sub_div _ _ hx0r.ne' hxy.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0:ℝ) ≤ y := by positivity
    have : (0:ℝ) ≤ c := by positivity
    nlinarith [mul_nonneg (mul_nonneg this ‹(0:ℝ) ≤ y›) (sq_nonneg (y:ℝ)),
      mul_nonneg (mul_nonneg this ‹(0:ℝ) ≤ y›) hx0r.le]
  rw [hβ, hα, add_div]
  linarith

lemma win_empty_of_lt {L : Finset ℕ} {c w t : ℕ} (h : t < c) : win L c w t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  simp only [win, Finset.mem_filter] at hz
  omega

lemma win_sub_one (L : Finset ℕ) (w t : ℕ) : win L 0 w t ⊆ win L 1 w t := by
  intro z hz
  simp only [win, Finset.mem_filter, Finset.mem_product] at hz ⊢
  obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6⟩ := hz
  have := seg_pos a2 a3
  exact ⟨⟨a1, a2⟩, a3, by omega, by omega, a6⟩

/-- Window bound used for far pairs. -/
lemma win_card_far {L : Finset ℕ} {x0 y : ℕ} (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (hx0 : 1 ≤ x0)
    (c w t : ℕ) :
    ((win L c w t).card : ℝ) ≤ (w:ℝ) * y * (x0 + y) / (x0:ℝ) ^ 2 + t * y / (x0:ℝ) ^ 2
      + ((w:ℝ) / x0 + 1) * y := by
  have hx0r : (0:ℝ) < x0 := by exact_mod_cast hx0
  have key : ∀ c, 1 ≤ c → ((win L c w t).card : ℝ) ≤ (w:ℝ) * y * (x0 + y) / (x0:ℝ) ^ 2
      + t * y / (x0:ℝ) ^ 2 + ((w:ℝ) / x0 + 1) * y := by
    intro c hc
    rcases lt_or_ge t c with h | h
    · rw [win_empty_of_lt h]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    have hcr : (0:ℝ) < c := by exact_mod_cast hc
    refine (win_card_core hL hx0 c w t hc).trans ?_
    have h1 := min_le_left ((w:ℝ) * (x0 + y) / c + 1) y
    have h2 := min_le_right ((w:ℝ) * (x0 + y) / c + 1) y
    have hm : 0 ≤ min ((w:ℝ) * (x0 + y) / c + 1) y := le_min (by positivity) (by positivity)
    have e1 : (c:ℝ) * y / (x0:ℝ) ^ 2 * ((w:ℝ) * (x0 + y) / c + 1)
        = (w:ℝ) * y * (x0 + y) / (x0:ℝ) ^ 2 + c * y / (x0:ℝ) ^ 2 := by
      field_simp
    have e2 : (c:ℝ) * y / (x0:ℝ) ^ 2 ≤ t * y / (x0:ℝ) ^ 2 := by
      have : (c:ℝ) ≤ t := by exact_mod_cast h
      gcongr
    have e3 : 0 ≤ (c:ℝ) * y / (x0:ℝ) ^ 2 := by positivity
    have e4 : 0 ≤ (w:ℝ) / x0 + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 e3, mul_le_mul_of_nonneg_left h2 e4]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have : ((win L 0 w t).card : ℝ) ≤ (win L 1 w t).card := by
      exact_mod_cast Finset.card_le_card (win_sub_one L w t)
    exact this.trans (key 1 le_rfl)
  · exact key c hc

/-- Window bound used for near pairs (narrow windows). -/
lemma win_card_near {L : Finset ℕ} {x0 y : ℕ} (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (hx0 : 1 ≤ x0)
    (c w t : ℕ) (hw : 2 * w ≤ x0) :
    ((win L c w t).card : ℝ) ≤ (w:ℝ) * y * (x0 + y) / (x0:ℝ) ^ 2 + t * y / (x0:ℝ) ^ 2
      + ((w:ℝ) / x0 + 1) * (2 * w * (x0 + y) / x0 + 1) := by
  have hx0r : (0:ℝ) < x0 := by exact_mod_cast hx0
  rcases (win L c w t).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have hz' := hz
  simp only [win, Finset.mem_filter, Finset.mem_product] at hz'
  obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6⟩ := hz'
  have hct : c ≤ t := by omega
  have hb : x0 < c + w := by
    have h1 := le_seg L z.1 z.2
    have h2 := cnt_pos a2 a3
    have hu := Finset.mem_Ioc.1 (hL a1)
    have := Nat.mul_le_mul_right (z.1 + 1) h2
    omega
  have hc : 1 ≤ c := by omega
  have hcr : (0:ℝ) < c := by exact_mod_cast hc
  refine (win_card_core hL hx0 c w t hc).trans ?_
  have hF : (w:ℝ) * (x0 + y) / c + 1 ≤ 2 * w * (x0 + y) / x0 + 1 := by
    have : (x0:ℝ) ≤ 2 * c := by
      have : x0 ≤ 2 * c := by omega
      exact_mod_cast this
    have : (0:ℝ) ≤ w := by positivity
    have : (0:ℝ) ≤ (x0:ℝ) + y := by positivity
    rw [add_le_add_iff_right, div_le_div_iff₀ hcr hx0r]
    nlinarith [mul_nonneg ‹(0:ℝ) ≤ w› ‹(0:ℝ) ≤ (x0:ℝ) + y›]
  have h1 := min_le_left ((w:ℝ) * (x0 + y) / c + 1) y
  have e1 : (c:ℝ) * y / (x0:ℝ) ^ 2 * ((w:ℝ) * (x0 + y) / c + 1)
      = (w:ℝ) * y * (x0 + y) / (x0:ℝ) ^ 2 + c * y / (x0:ℝ) ^ 2 := by
    field_simp
  have e2 : (c:ℝ) * y / (x0:ℝ) ^ 2 ≤ t * y / (x0:ℝ) ^ 2 := by
    have : (c:ℝ) ≤ t := by exact_mod_cast hct
    gcongr
  have e3 : 0 ≤ (c:ℝ) * y / (x0:ℝ) ^ 2 := by positivity
  have e4 : 0 ≤ (w:ℝ) / x0 + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 e3, mul_le_mul_of_nonneg_left (h1.trans hF) e4]

lemma rho_le_card (L : Finset ℕ) (s : ℕ) : rho L s ≤ L.card := by
  unfold rho
  refine Finset.card_le_card_of_injOn (fun z => z.1) ?_ ?_
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hz
    exact hz.1.1
  · rintro ⟨u, u'⟩ hz ⟨v, v'⟩ hz' heq
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hz hz' heq
    subst heq
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hz'
    rcases lt_trichotomy u' v' with h | h | h
    · have := seg_add L a3.le h.le
      have := seg_pos b2 h
      omega
    · rw [h]
    · have := seg_add L b3.le h.le
      have := seg_pos a2 h
      omega

lemma rhoT_le (L : Finset ℕ) (t s : ℕ) : rhoT L t s ≤ rho L s := by
  unfold rhoT; split_ifs <;> omega

lemma rho_eq_zero {L : Finset ℕ} {x0 y : ℕ} (hL : L ⊆ Finset.Ioc x0 (x0 + y)) {s : ℕ}
    (hs : y * (x0 + y) < s) : rho L s = 0 := by
  unfold rho
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, u'⟩ hz ⟨h1, h2⟩
  simp only [Finset.mem_product] at hz
  have e1 := seg_le L u u'
  have e2 := cnt_le L u u'
  have e3 : cnt L u u' ≤ y := by
    have : L.filter (fun a => u < a ∧ a ≤ u') ⊆ L := Finset.filter_subset _ _
    exact (Finset.card_le_card this).trans (card_le_of_sub_Ioc hL)
  have e4 := (Finset.mem_Ioc.1 (hL hz.2)).2
  have := Nat.mul_le_mul e3 e4
  have := Nat.mul_le_mul_left (cnt L u u') e4
  simp only at h2
  omega

lemma rho_eq_rhoT {L : Finset ℕ} {x0 y : ℕ} (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (s : ℕ) :
    rho L s = rhoT L (y * (x0 + y)) s := by
  unfold rhoT
  split_ifs with h
  · rfl
  · exact rho_eq_zero hL (by omega)

lemma hk_pow (ρ δ : ℕ) : ∀ j < ρ + δ, ∃ r d, r * d = 2 ^ j ∧ 1 ≤ r ∧ r ≤ 2 ^ ρ ∧ 1 ≤ d ∧
    d ≤ 2 ^ δ := by
  intro j hj
  refine ⟨2 ^ (j - min j δ), 2 ^ (min j δ), ?_, Nat.one_le_two_pow,
    Nat.pow_le_pow_right (by norm_num) (by omega), Nat.one_le_two_pow,
    Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)⟩
  rw [← pow_add]
  congr 1
  omega

lemma smooth_rho {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {L : Finset ℕ} {x0 y : ℕ}
    (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (ρ δ M : ℕ) (V : Finset ℕ)
    (hV : Rich (2 ^ δ) V (2 * 2 ^ ρ * M * (ρ + δ))) (t b : ℕ) (Cw : ℝ)
    (hCw : ∀ c, ((win L c (2 ^ (ρ + δ)) t).card : ℝ) ≤ Cw) :
    ex p V (fun S => (rhoT L t (b + ∑ a ∈ S, a) : ℝ)) ≤ Cw / 2 ^ (ρ + δ)
      + (ρ + δ : ℕ) * ((1 - 2 * (p * (1 - p)) ^ (2 ^ ρ)) ^ M * y) := by
  have := smooth h0 h1 (D := 2 ^ δ) (R := 2 ^ ρ) (M := M) (B := y) (by positivity) (ρ + δ)
    (hk_pow ρ δ) V hV (Cw / 2 ^ (ρ + δ)) (fun s => (rhoT L t s : ℝ)) (fun s => by positivity)
    (fun s => by
      have := (rhoT_le L t s).trans ((rho_le_card L s).trans (card_le_of_sub_Ioc hL))
      exact_mod_cast this)
    (fun c => by
      have e := sum_rhoT L t c (2 ^ (ρ + δ))
      have e' : ∑ i ∈ Finset.range (2 ^ (ρ + δ)), (rhoT L t (c + i) : ℝ)
          = ((win L c (2 ^ (ρ + δ)) t).card : ℝ) := by exact_mod_cast e
      rw [e', mul_div_cancel₀ _ (by positivity)]
      exact hCw c) b
  simpa using this

lemma seg_congr {A B : Finset ℕ} {u v : ℕ} (h : ∀ a, u < a → a ≤ v → (a ∈ A ↔ a ∈ B)) :
    seg A u v = seg B u v := by
  unfold seg
  congr 1
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h a h2 h3).1 h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h a h2 h3).2 h1, h2, h3⟩

lemma seg_all {S : Finset ℕ} {u v : ℕ} (h : S ⊆ Finset.Ioc u v) : seg S u v = ∑ a ∈ S, a := by
  unfold seg
  congr 1
  ext a
  simp only [Finset.mem_filter]
  constructor
  · exact fun h' => h'.1
  · intro h'
    have := Finset.mem_Ioc.1 (h h')
    exact ⟨h', this⟩

/-- Splitting a sum over right endpoints `v < m` into far and near ones. -/
lemma decomp (g : ℕ → ℝ) (hg : ∀ s, 0 ≤ g s) (P : ℕ → Prop) [DecidablePred P]
    {T S : Finset ℕ} {m ℓ lo : ℕ} (hℓ : ℓ ≤ m)
    (hT : ∀ a ∈ T, ¬ (m - ℓ < a ∧ a ≤ m)) (hS : S ⊆ Finset.Ioc (m - ℓ) m)
    (hP : ∀ v, P v → lo < v) :
    ∑ v ∈ (T ∪ S).filter (fun v => P v ∧ v < m), g (seg (T ∪ S) v m)
      ≤ ∑ v ∈ T.filter (fun v => lo < v ∧ v ≤ m - ℓ), g (seg T v (m - ℓ) + ∑ a ∈ S, a)
        + ∑ x ∈ Finset.Ioo (m - ℓ) m, g (seg S x m) := by
  classical
  have hdisj : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact hT a ha (Finset.mem_Ioc.1 (hS hb))
  rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  refine add_le_add ?_ ?_
  · refine (le_of_eq (Finset.sum_congr rfl fun v hv => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _)
    · obtain ⟨hvT, hPv, hvm⟩ := Finset.mem_filter.1 hv
      have hv' : v ≤ m - ℓ := by
        by_contra hc
        exact hT v hvT ⟨by omega, hvm.le⟩
      show g (seg (T ∪ S) v m) = g (seg T v (m - ℓ) + ∑ a ∈ S, a)
      congr 1
      rw [seg_add (T ∪ S) hv' (Nat.sub_le m ℓ)]
      congr 1
      · refine seg_congr fun a h1 h2 => ?_
        simp only [Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact h
          · have := Finset.mem_Ioc.1 (hS h); omega
        · exact Or.inl
      · rw [← seg_all hS]
        refine seg_congr fun a h1 h2 => ?_
        simp only [Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact absurd ⟨h1, h2⟩ (hT a h)
          · exact h
        · exact Or.inr
    · intro v hv
      obtain ⟨hvT, hPv, hvm⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_filter.2 ⟨hvT, hP v hPv, ?_⟩
      by_contra hc
      exact hT v hvT ⟨by omega, hvm.le⟩
  · refine (le_of_eq (Finset.sum_congr rfl fun v hv => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _)
    · obtain ⟨hvS, hPv, hvm⟩ := Finset.mem_filter.1 hv
      have := Finset.mem_Ioc.1 (hS hvS)
      show g (seg (T ∪ S) v m) = g (seg S v m)
      congr 1
      refine seg_congr fun a h1 h2 => ?_
      simp only [Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact absurd ⟨by omega, h2⟩ (hT a h)
        · exact h
      · exact Or.inr
    · intro v hv
      obtain ⟨hvS, hPv, hvm⟩ := Finset.mem_filter.1 hv
      have := Finset.mem_Ioc.1 (hS hvS)
      exact Finset.mem_Ioo.2 ⟨this.1, hvm⟩

/-- Near terms only see the randomness to the right of the left endpoint. -/
lemma near_split (p : ℝ) (g : ℕ → ℝ) {W : Finset ℕ} {x m : ℕ} (hW : Finset.Ioc x m ⊆ W) :
    ex p W (fun S => g (seg S x m)) = ex p (Finset.Ioc x m) (fun S => g (∑ a ∈ S, a)) := by
  rw [ex_split p hW]
  have : ∀ S ⊆ W \ Finset.Ioc x m, ex p (Finset.Ioc x m) (fun T => g (seg (S ∪ T) x m))
      = ex p (Finset.Ioc x m) (fun S => g (∑ a ∈ S, a)) := by
    intro S hS
    refine ex_congr p fun T hT => ?_
    congr 1
    rw [← seg_all hT]
    refine seg_congr fun a h1 h2 => ?_
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · have := hS h
        simp only [Finset.mem_sdiff, Finset.mem_Ioc] at this
        exact absurd ⟨h1, h2⟩ this.2
      · exact h
    · exact Or.inr
  rw [ex_congr p this, ex_const]

/-- Few left endpoints far from `e` have a small segment sum up to `e`. -/
lemma far_count (T : Finset ℕ) (lo e t : ℕ) :
    (T.filter (fun v => lo < v ∧ v ≤ e ∧ seg T v e ≤ t)).card ≤ t / (lo + 1) + 1 := by
  have : (T.filter (fun v => lo < v ∧ v ≤ e ∧ seg T v e ≤ t)).card
      ≤ (Finset.range (t / (lo + 1) + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v => cnt T v e) ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv
      simp only [Finset.coe_range, Set.mem_Iio]
      have h1 := le_seg T v e
      have h2 : cnt T v e * (lo + 1) ≤ t := by
        have := Nat.mul_le_mul_left (cnt T v e) (show lo + 1 ≤ v + 1 by omega)
        omega
      have := (Nat.le_div_iff_mul_le (by omega)).2 h2
      omega
    · intro v hv v' hv' heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv hv' heq
      rcases lt_trichotomy v v' with h | h | h
      · have := cnt_add T h.le hv'.2.2.1
        have := cnt_pos hv'.1 h
        omega
      · exact h
      · have := cnt_add T h.le hv.2.2.1
        have := cnt_pos hv.1 h
        omega
  simpa using this

lemma sum_le_mul_of_sub_Ioc {S : Finset ℕ} {x m : ℕ} (h : S ⊆ Finset.Ioc x m) :
    ∑ a ∈ S, a ≤ (m - x) * m := by
  have h1 : ∑ a ∈ S, a ≤ S.card * m := by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun a ha => (Finset.mem_Ioc.1 (h ha)).2
  have h2 : S.card ≤ m - x := by
    have := Finset.card_le_card h
    simpa using this
  exact h1.trans (Nat.mul_le_mul_right m h2)

lemma ex_card (p : ℝ) (V : Finset ℕ) :
    ex p V (fun S => (S.card : ℝ)) = p * V.card := by
  induction V using Finset.induction_on with
  | empty => simp [ex_empty]
  | insert x V hx ih =>
    rw [ex_insert p hx, ih, Finset.card_insert_of_notMem hx]
    have : ex p V (fun S => ((insert x S).card : ℝ)) = ex p V (fun S => (S.card : ℝ) + 1) :=
      ex_congr p fun S hS => by
        rw [Finset.card_insert_of_notMem fun h => hx (hS h)]; push_cast; ring
    rw [this, ex_add, ex_const, ih]
    push_cast; ring

lemma ex_card_var (p : ℝ) (V : Finset ℕ) :
    ex p V (fun S => ((S.card : ℝ) - p * V.card) ^ 2) = p * (1 - p) * V.card := by
  induction V using Finset.induction_on with
  | empty => simp [ex_empty]
  | insert x V hx ih =>
    rw [ex_insert p hx, Finset.card_insert_of_notMem hx]
    have e0 : ex p V (fun S => (S.card : ℝ) - p * V.card) = 0 := by
      rw [ex_sub, ex_card, ex_const, sub_self]
    have e1 : ex p V (fun S => ((S.card : ℝ) - p * ((V.card + 1 : ℕ) : ℝ)) ^ 2)
        = p * (1 - p) * V.card + p ^ 2 := by
      have : ex p V (fun S => ((S.card : ℝ) - p * ((V.card + 1 : ℕ) : ℝ)) ^ 2) = ex p V (fun S =>
          ((S.card : ℝ) - p * V.card) ^ 2 + (-2 * p) * ((S.card : ℝ) - p * V.card) + p ^ 2) :=
        ex_congr p fun S _ => by push_cast; ring
      rw [this, ex_add, ex_add, ex_mul, ih, e0, ex_const]; ring
    have e2 : ex p V (fun S => (((insert x S).card : ℝ) - p * ((V.card + 1 : ℕ) : ℝ)) ^ 2)
        = p * (1 - p) * V.card + (1 - p) ^ 2 := by
      have : ex p V (fun S => (((insert x S).card : ℝ) - p * ((V.card + 1 : ℕ) : ℝ)) ^ 2)
          = ex p V (fun S => ((S.card : ℝ) - p * V.card) ^ 2
            + (2 * (1 - p)) * ((S.card : ℝ) - p * V.card) + (1 - p) ^ 2) :=
        ex_congr p fun S hS => by
          rw [Finset.card_insert_of_notMem fun h => hx (hS h)]; push_cast; ring
      rw [this, ex_add, ex_add, ex_mul, ih, e0, ex_const]; ring
    rw [e1, e2]
    push_cast; ring

/-- Second moment of the number of chosen elements in a subset `J`. -/
lemma ex_inter_var {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {V J : Finset ℕ} (hJ : J ⊆ V) :
    ex p V (fun S => (((S ∩ J).card : ℝ) - p * J.card) ^ 2) ≤ J.card := by
  rw [ex_split p hJ]
  refine ex_le h0 h1 fun S hS => ?_
  have : ex p J (fun T => ((((S ∪ T) ∩ J).card : ℝ) - p * J.card) ^ 2)
      = ex p J (fun T => ((T.card : ℝ) - p * J.card) ^ 2) := by
    refine ex_congr p fun T hT => ?_
    have : (S ∪ T) ∩ J = T := by
      ext a
      have h2 := @hS a
      have h3 := @hT a
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at *
      tauto
    rw [this]
  rw [this, ex_card_var]
  have : p * (1 - p) ≤ 1 := by nlinarith
  have h4 : (0 : ℝ) ≤ J.card := by positivity
  nlinarith

/-- Concentration for a sum of bounded functions with short-range dependence and bounded
conditional means. -/
lemma conc {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (I : Finset ℕ) (L : ℕ) (hL1 : 1 ≤ L) {c μ : ℝ}
    (f : ℕ → Finset ℕ → ℝ) (hf0 : ∀ m S, 0 ≤ f m S) (hfc : ∀ m S, f m S ≤ c)
    (hdep : ∀ m S, f m S = f m (S.filter (· ≤ m)))
    (hmean : ∀ m ∈ I, ∀ T ⊆ I \ I.filter (fun x => m < x + L ∧ x ≤ m),
      ex p (I.filter (fun x => m < x + L ∧ x ≤ m)) (fun S => f m (T ∪ S)) ≤ μ) :
    ∃ Z : Finset ℕ → ℝ, (∀ S ⊆ I, ∑ m ∈ I, f m S ≤ I.card * μ + Z S) ∧
      ex p I (fun S => Z S ^ 2) ≤ I.card * (2 * L * c ^ 2) := by
  classical
  set V : ℕ → Finset ℕ := fun m => I.filter (fun x => m < x + L ∧ x ≤ m) with hV
  have hVI : ∀ m, V m ⊆ I := fun m => Finset.filter_subset _ _
  let g : ℕ → Finset ℕ → ℝ := fun m S => ex p (V m) (fun T => f m (S \ V m ∪ T))
  have hg0 : ∀ m S, 0 ≤ g m S := fun m S => ex_nonneg h0 h1 fun _ _ => hf0 _ _
  have hgc : ∀ m S, g m S ≤ c := fun m S => ex_le h0 h1 fun _ _ => hfc _ _
  have hgdep : ∀ m S, g m S = g m (S.filter (· ≤ m)) := by
    intro m S
    refine ex_congr p fun T _ => ?_
    rw [hdep m (S \ V m ∪ T), hdep m (S.filter (· ≤ m) \ V m ∪ T)]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  let Y : ℕ → Finset ℕ → ℝ := fun m S => f m S - g m S
  have hYc : ∀ m S, |Y m S| ≤ c := by
    intro m S
    rw [abs_le]
    have := hf0 m S; have := hfc m S; have := hg0 m S; have := hgc m S
    constructor <;> simp only [Y] <;> linarith
  have hYdep : ∀ m S, Y m S = Y m (S.filter (· ≤ m)) := by
    intro m S
    simp only [Y]
    rw [← hdep, ← hgdep]
  have horth : ∀ m m', m + L ≤ m' → ex p I (fun S => Y m S * Y m' S) = 0 := by
    intro m m' hmm
    rw [ex_split p (hVI m')]
    have : ∀ T ⊆ I \ V m', ex p (V m') (fun S => Y m (T ∪ S) * Y m' (T ∪ S)) = 0 := by
      intro T hT
      have e1 : ex p (V m') (fun S => Y m (T ∪ S) * Y m' (T ∪ S))
          = ex p (V m') (fun S => Y m T *
            (f m' (T ∪ S) - ex p (V m') (fun S' => f m' (T ∪ S')))) := by
        refine ex_congr p fun S hS => ?_
        have e2 : Y m (T ∪ S) = Y m T := by
          rw [hYdep m (T ∪ S), hYdep m T]
          congr 1
          ext a
          have := @hS a
          simp only [Finset.mem_filter, Finset.mem_union, hV] at *
          constructor
          · rintro ⟨h | h, h'⟩
            · exact ⟨h, h'⟩
            · have := (this h).2; omega
          · tauto
        have e3 : (T ∪ S) \ V m' = T := by
          ext a
          have h2 := @hS a
          have h3 := @hT a
          simp only [Finset.mem_sdiff, Finset.mem_union] at *
          tauto
        rw [e2]
        simp only [Y, g]
        rw [e3]
      rw [e1, ex_mul, ex_sub, ex_const, sub_self, mul_zero]
    rw [ex_congr p this, ex_const]
  refine ⟨fun S => ∑ m ∈ I, Y m S, ?_, ?_⟩
  · intro S hS
    have : ∑ m ∈ I, g m S ≤ I.card * μ := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
      exact hmean m hm _ (Finset.sdiff_subset_sdiff hS le_rfl)
    simp only [Y, Finset.sum_sub_distrib]
    linarith
  · have e1 : ex p I (fun S => (∑ m ∈ I, Y m S) ^ 2)
        = ∑ m ∈ I, ∑ m' ∈ I, ex p I (fun S => Y m S * Y m' S) := by
      rw [← ex_congr p (f := fun S => ∑ m ∈ I, ∑ m' ∈ I, Y m S * Y m' S), ex_sum]
      · exact Finset.sum_congr rfl fun m _ => ex_sum _ _ _ _
      · intro S _
        rw [sq, Finset.sum_mul_sum]
    rw [e1, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun m _ => ?_
    have e2 : ∀ m' ∈ I, ex p I (fun S => Y m S * Y m' S)
        ≤ if m' ∈ Finset.Ioo (m - L) (m + L) ∪ {m - L} then c ^ 2 else 0 := by
      intro m' _
      split_ifs with h
      · refine ex_le h0 h1 fun S _ => ?_
        have a1 := hYc m S
        have a2 := hYc m' S
        calc Y m S * Y m' S ≤ |Y m S * Y m' S| := le_abs_self _
          _ = |Y m S| * |Y m' S| := abs_mul _ _
          _ ≤ c * c := mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
          _ = c ^ 2 := by ring
      · simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_singleton, not_or, not_and,
          not_lt] at h
        rcases le_or_gt (m + L) m' with h' | h'
        · exact (horth m m' h').le
        · have : m' + L ≤ m := by
            by_contra hc
            exact absurd (h.1 (by omega)) (by omega)
          simp only [mul_comm (Y m _)]
          exact (horth m' m this).le
    refine (Finset.sum_le_sum e2).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
    have e3 : (I.filter (fun x => x ∈ Finset.Ioo (m - L) (m + L) ∪ {m - L})).card ≤ 2 * L := by
      have : I.filter (fun x => x ∈ Finset.Ioo (m - L) (m + L) ∪ {m - L})
          ⊆ Finset.Ioo (m - L) (m + L) ∪ {m - L} := fun a ha => (Finset.mem_filter.1 ha).2
      refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Nat.card_Ioo, Finset.card_singleton]
      omega
    exact_mod_cast e3

lemma meanAbs {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {L T : Finset ℕ} {x0 y m ℓ lo : ℕ}
    (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (hℓ : ℓ ≤ m) (hT : ∀ a ∈ T, ¬ (m - ℓ < a ∧ a ≤ m))
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ v, P v → lo < v) (Bf : ℝ) (hBf0 : 0 ≤ Bf)
    (hBf : ∀ b, ex p (Finset.Ioc (m - ℓ) m) (fun S => (rho L (b + ∑ a ∈ S, a) : ℝ)) ≤ Bf)
    (Nb : ℕ → ℝ)
    (hNb : ∀ x ∈ Finset.Ioo (m - ℓ) m, ex p (Finset.Ioc x m) (fun S => (rho L (∑ a ∈ S, a) : ℝ))
      ≤ Nb x) :
    ex p (Finset.Ioc (m - ℓ) m) (fun S =>
      ∑ v ∈ (T ∪ S).filter (fun v => P v ∧ v < m), (rho L (seg (T ∪ S) v m) : ℝ))
      ≤ ((y * (x0 + y) / (lo + 1) + 1 : ℕ) : ℝ) * Bf + ∑ x ∈ Finset.Ioo (m - ℓ) m, Nb x := by
  classical
  refine (ex_mono h0 h1 fun S hS => decomp (fun s => (rho L s : ℝ)) (fun s => by positivity) P
    hℓ hT hS hP).trans ?_
  rw [ex_add, ex_sum, ex_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun x hx => ?_)
  · rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => seg T v (m - ℓ) ≤ y * (x0 + y))]
    have hz : ∑ v ∈ (T.filter (fun v => lo < v ∧ v ≤ m - ℓ)).filter
        (fun v => ¬ seg T v (m - ℓ) ≤ y * (x0 + y)),
        ex p (Finset.Ioc (m - ℓ) m) (fun S => (rho L (seg T v (m - ℓ) + ∑ a ∈ S, a) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv' := (Finset.mem_filter.1 hv).2
      rw [ex_congr p (g := fun _ => 0) fun S _ => by
        rw [rho_eq_zero hL (by omega)]; simp, ex_const]
    rw [hz, add_zero]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => hBf _).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hBf0
    have := far_count T lo (m - ℓ) (y * (x0 + y))
    rw [Finset.filter_filter] at *
    have e : (T.filter (fun v => (lo < v ∧ v ≤ m - ℓ) ∧ seg T v (m - ℓ) ≤ y * (x0 + y)))
        = T.filter (fun v => lo < v ∧ v ≤ m - ℓ ∧ seg T v (m - ℓ) ≤ y * (x0 + y)) := by
      congr 1; ext v; simp [and_assoc]
    rw [e]
    exact_mod_cast this
  · have hx' := Finset.mem_Ioo.1 hx
    rw [near_split p (fun s => (rho L s : ℝ)) (W := Finset.Ioc (m - ℓ) m)
      (fun a ha => by simp only [Finset.mem_Ioc] at ha ⊢; omega)]
    exact hNb x hx

lemma farBound {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {L : Finset ℕ} {x0 y : ℕ}
    (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (hx0 : 1 ≤ x0) (ρ δ M ℓ m : ℕ) (hℓm : ℓ ≤ m)
    (hℓ1 : 2 * 2 ^ δ ≤ ℓ) (hℓ2 : 4 * (2 * 2 ^ ρ * M * (ρ + δ)) < ℓ) (b : ℕ) :
    ex p (Finset.Ioc (m - ℓ) m) (fun S => (rho L (b + ∑ a ∈ S, a) : ℝ))
      ≤ (y:ℝ) * (x0 + y) / (x0:ℝ) ^ 2 + (y:ℝ) * (x0 + y) * y / ((x0:ℝ) ^ 2 * 2 ^ (ρ + δ))
        + (1 / (x0:ℝ) + 1 / 2 ^ (ρ + δ)) * y
        + (ρ + δ : ℕ) * ((1 - 2 * (p * (1 - p)) ^ (2 ^ ρ)) ^ M * y) := by
  have hx0r : (0:ℝ) < x0 := by exact_mod_cast hx0
  rw [ex_congr p (g := fun S => (rhoT L (y * (x0 + y)) (b + ∑ a ∈ S, a) : ℝ))
    fun S _ => by rw [rho_eq_rhoT hL]]
  have hR : Rich (2 ^ δ) (Finset.Ioc (m - ℓ) m) (2 * 2 ^ ρ * M * (ρ + δ)) := by
    have := rich_Ioc (a := m - ℓ) hℓ1 hℓ2
    rwa [Nat.sub_add_cancel hℓm] at this
  refine (smooth_rho h0 h1 hL ρ δ M _ hR (y * (x0 + y)) b _
    (fun c => win_card_far hL hx0 c (2 ^ (ρ + δ)) (y * (x0 + y)))).trans (le_of_eq ?_)
  congr 1
  push_cast
  field_simp

lemma nearSm {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {L : Finset ℕ} {x0 y : ℕ}
    (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (hx0 : 1 ≤ x0) (ρ δ M x m : ℕ) (hxm : x ≤ m)
    (hj1 : 2 * 2 ^ δ ≤ m - x) (hj2 : 4 * (2 * 2 ^ ρ * M * (ρ + δ)) < m - x)
    (hw : 2 * 2 ^ (ρ + δ) ≤ x0) :
    ex p (Finset.Ioc x m) (fun S => (rho L (∑ a ∈ S, a) : ℝ))
      ≤ (y:ℝ) * (x0 + y) / (x0:ℝ) ^ 2 + (((m - x) * m : ℕ) : ℝ) * y / ((x0:ℝ) ^ 2 * 2 ^ (ρ + δ))
        + (1 / (x0:ℝ) + 1 / 2 ^ (ρ + δ)) * (2 * 2 ^ (ρ + δ) * (x0 + y) / x0 + 1)
        + (ρ + δ : ℕ) * ((1 - 2 * (p * (1 - p)) ^ (2 ^ ρ)) ^ M * y) := by
  have hx0r : (0:ℝ) < x0 := by exact_mod_cast hx0
  rw [ex_congr p (g := fun S => (rhoT L ((m - x) * m) (0 + ∑ a ∈ S, a) : ℝ))
    fun S hS => by
      rw [zero_add]
      unfold rhoT
      rw [if_pos (sum_le_mul_of_sub_Ioc hS)]]
  have hR : Rich (2 ^ δ) (Finset.Ioc x m) (2 * 2 ^ ρ * M * (ρ + δ)) := by
    have := rich_Ioc (a := x) hj1 hj2
    rwa [Nat.add_sub_cancel' hxm] at this
  refine (smooth_rho h0 h1 hL ρ δ M _ hR ((m - x) * m) 0 _
    (fun c => win_card_near hL hx0 c (2 ^ (ρ + δ)) ((m - x) * m) hw)).trans (le_of_eq ?_)
  congr 1
  push_cast
  field_simp

lemma nearDet {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {L : Finset ℕ} {x0 y : ℕ}
    (hL : L ⊆ Finset.Ioc x0 (x0 + y)) (hx0 : 2 ≤ x0) (x m : ℕ) :
    ex p (Finset.Ioc x m) (fun S => (rho L (∑ a ∈ S, a) : ℝ))
      ≤ (y:ℝ) * (x0 + y) / (x0:ℝ) ^ 2 + (((m - x) * m : ℕ) : ℝ) * y / (x0:ℝ) ^ 2
        + (1 / (x0:ℝ) + 1) * (2 * (x0 + y) / x0 + 1) := by
  refine ex_le h0 h1 fun S hS => ?_
  have e1 : rho L (∑ a ∈ S, a) = (win L (∑ a ∈ S, a) 1 ((m - x) * m)).card := by
    rw [← sum_rhoT]
    simp only [Finset.range_one, Finset.sum_singleton, add_zero]
    unfold rhoT
    rw [if_pos (sum_le_mul_of_sub_Ioc hS)]
  rw [e1]
  refine (win_card_near hL (by omega) _ 1 ((m - x) * m) (by omega)).trans (le_of_eq ?_)
  push_cast
  ring

lemma numF {n X Y E wF : ℝ} (hn : 0 < n) (hX1 : n / 9 ≤ X) (hX2 : X ≤ n / 8) (hY0 : 0 ≤ Y)
    (hY : Y ≤ n / E) (hE : 8 ≤ E) (hw : n ≤ wF) :
    Y * (X + Y) / X ^ 2 + Y * (X + Y) * Y / (X ^ 2 * wF) + (1 / X + 1 / wF) * Y ≤ 51 / E := by
  have hE0 : 0 < E := by linarith
  have hX0 : 0 < X := by linarith [div_pos hn (show (0:ℝ) < 9 by norm_num)]
  have hw0 : 0 < wF := by linarith
  have hYE : Y * E ≤ n := by rwa [le_div_iff₀ hE0] at hY
  have hXY : X + Y ≤ n / 4 := by
    have : n / E ≤ n / 8 := div_le_div_of_nonneg_left hn.le (by norm_num) hE
    linarith
  have t1 : Y * (X + Y) / X ^ 2 ≤ 81 / (4 * E) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Y * (X + Y) * (4 * E) ≤ n * n := by
      have := mul_le_mul_of_nonneg_right hXY (by positivity : (0:ℝ) ≤ 4 * Y * E)
      nlinarith
    have h2 : n * n ≤ 81 * X ^ 2 := by nlinarith
    linarith
  have t2 : Y * (X + Y) * Y / (X ^ 2 * wF) ≤ 81 / (32 * E) := by
    have e : Y * (X + Y) * Y / (X ^ 2 * wF) = (Y * (X + Y) / X ^ 2) * (Y / wF) := by
      field_simp
    rw [e]
    have h3 : Y / wF ≤ 1 / 8 := by
      rw [div_le_iff₀ hw0]
      have : n / E ≤ n / 8 := div_le_div_of_nonneg_left hn.le (by norm_num) hE
      linarith
    calc Y * (X + Y) / X ^ 2 * (Y / wF) ≤ 81 / (4 * E) * (1 / 8) :=
          mul_le_mul t1 h3 (by positivity) (by positivity)
      _ = 81 / (32 * E) := by ring
  have t3 : Y / X ≤ 9 / E := by
    rw [div_le_div_iff₀ hX0 hE0]; nlinarith
  have t4 : Y / wF ≤ 1 / E := by
    rw [div_le_div_iff₀ hw0 hE0]; nlinarith
  have e : (1 / X + 1 / wF) * Y = Y / X + Y / wF := by ring
  rw [e]
  have : 81 / (4 * E) + 81 / (32 * E) + 9 / E + 1 / E ≤ 51 / E := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hE0]
    nlinarith [sq_nonneg E, pow_pos hE0 3, pow_pos hE0 4]
  linarith

lemma numN {n X Y E w t : ℝ} (hn : 0 < n) (hX1 : n / 9 ≤ X) (hY0 : 0 ≤ Y) (hY : Y ≤ n / E)
    (hYX : Y ≤ X) (hE : 10368 ≤ E) (hw1 : 1 ≤ w) (hw2 : 2 * w ≤ X) (ht : t ≤ 128 * w * n) :
    Y * (X + Y) / X ^ 2 + t * Y / (X ^ 2 * w) + (1 / X + 1 / w) * (2 * w * (X + Y) / X + 1)
      ≤ 12 := by
  have hE0 : 0 < E := by linarith
  have hX0 : 0 < X := by linarith
  have hw0 : 0 < w := by linarith
  have hYE : Y * E ≤ n := by rwa [le_div_iff₀ hE0] at hY
  have t1 : Y * (X + Y) / X ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have t2 : t * Y / (X ^ 2 * w) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : t * Y ≤ 128 * w * n * Y := mul_le_mul_of_nonneg_right ht hY0
    have h2 : 128 * n * Y * E ≤ 128 * n * n := by nlinarith
    have h3 : n * n ≤ 81 * X ^ 2 := by nlinarith
    have h4 : 128 * n * Y * 10368 ≤ 128 * n * Y * E := by
      have : 0 ≤ 128 * n * Y := by positivity
      nlinarith
    nlinarith
  have t3 : (1 / X + 1 / w) * (2 * w * (X + Y) / X + 1) ≤ 9 := by
    have e : (1 / X + 1 / w) * (2 * w * (X + Y) / X + 1)
        = 2 * w * (X + Y) / X ^ 2 + 1 / X + 2 * (X + Y) / X + 1 / w := by
      field_simp
      ring
    rw [e]
    have a1 : 2 * w * (X + Y) / X ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have a2 : 1 / X ≤ 1 := by
      rw [div_le_iff₀ hX0]; nlinarith
    have a3 : 2 * (X + Y) / X ≤ 4 := by
      rw [div_le_iff₀ hX0]; nlinarith
    have a4 : 1 / w ≤ 1 := by
      rw [div_le_iff₀ hw0]; nlinarith
    linarith
  linarith

lemma numD {n X Y E t j : ℝ} (hn : 0 < n) (hX1 : n / 9 ≤ X) (hX0 : 1 ≤ X) (hY0 : 0 ≤ Y)
    (hY : Y ≤ n / E) (hYX : Y ≤ X) (hE : 81 ≤ E) (ht : t ≤ j * n) (hj : 0 ≤ j) :
    Y * (X + Y) / X ^ 2 + t * Y / X ^ 2 + (1 / X + 1) * (2 * (X + Y) / X + 1) ≤ j + 12 := by
  have hE0 : 0 < E := by linarith
  have hXp : 0 < X := by linarith
  have hYE : Y * E ≤ n := by rwa [le_div_iff₀ hE0] at hY
  have t1 : Y * (X + Y) / X ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have t2 : t * Y / X ^ 2 ≤ j := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : t * Y ≤ j * n * Y := mul_le_mul_of_nonneg_right ht hY0
    have h3 : n * n ≤ 81 * X ^ 2 := by nlinarith
    have h4 : j * n * Y * 81 ≤ j * n * Y * E := by
      have : 0 ≤ j * n * Y := by positivity
      nlinarith
    have h5 : j * n * Y * E ≤ j * n * n := by
      have : 0 ≤ j * n := by positivity
      nlinarith
    nlinarith
  have t3 : (1 / X + 1) * (2 * (X + Y) / X + 1) ≤ 10 := by
    have a2 : 1 / X ≤ 1 := by
      rw [div_le_iff₀ hXp]; nlinarith
    have a3 : 2 * (X + Y) / X ≤ 4 := by
      rw [div_le_iff₀ hXp]; nlinarith
    have : 0 ≤ 1 / X := by positivity
    have : 0 ≤ 2 * (X + Y) / X := by positivity
    nlinarith
  linarith

lemma prob_eq_ex (p : ℝ) (n : ℕ) (E : Finset ℕ → Prop) [DecidablePred E] :
    randomSubsetProb p n E = ex p (Finset.Icc 1 n) (fun S => if E S then 1 else 0) := by
  classical
  unfold randomSubsetProb ex
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Nat.card_Icc, Nat.add_sub_cancel, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- The function counted at right endpoint `m`. -/
noncomputable def fF (n x0 y m : ℕ) (S : Finset ℕ) : ℝ :=
  if m ∈ S ∧ n / 2 < m ∧ m ≤ n then
    ((min (S ∩ Finset.Ioc x0 (x0 + y)).card
      (∑ v ∈ (S ∩ Finset.Ioc (n / 2) n).filter (· < m),
        rho (S ∩ Finset.Ioc x0 (x0 + y)) (seg S v m)) : ℕ) : ℝ)
  else 0

lemma fF_nonneg (n x0 y m : ℕ) (S : Finset ℕ) : 0 ≤ fF n x0 y m S := by
  unfold fF; split_ifs <;> positivity

lemma fF_le (n x0 y m : ℕ) (S : Finset ℕ) : fF n x0 y m S ≤ y := by
  unfold fF
  split_ifs
  · have h := card_le_of_sub_Ioc (Finset.inter_subset_right
      (s₁ := S) (s₂ := Finset.Ioc x0 (x0 + y)))
    exact_mod_cast (min_le_left _ _).trans h
  · positivity

lemma fF_dep {n x0 y : ℕ} (hxy : x0 + y ≤ n / 2) (m : ℕ) (S : Finset ℕ) :
    fF n x0 y m S = fF n x0 y m (S.filter (· ≤ m)) := by
  unfold fF
  by_cases hm : n / 2 < m ∧ m ≤ n
  · have e1 : S.filter (· ≤ m) ∩ Finset.Ioc x0 (x0 + y) = S ∩ Finset.Ioc x0 (x0 + y) := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    have e2 : (S.filter (· ≤ m) ∩ Finset.Ioc (n / 2) n).filter (· < m)
        = (S ∩ Finset.Ioc (n / 2) n).filter (· < m) := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h2⟩, h3⟩
    have e3 : ∀ v, seg (S.filter (· ≤ m)) v m = seg S v m := fun v =>
      seg_congr fun a _ h2 => by simp [h2]
    simp only [e1, e2, e3, Finset.mem_filter, le_refl, and_true]
  · simp only [hm, and_false, if_false]

lemma sum_fF {n x0 y : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    ∑ m ∈ Finset.Icc 1 n, fF n x0 y m S = ∑ m ∈ S ∩ Finset.Ioc (n / 2) n,
      ((min (S ∩ Finset.Ioc x0 (x0 + y)).card
      (∑ v ∈ (S ∩ Finset.Ioc (n / 2) n).filter (· < m),
        rho (S ∩ Finset.Ioc x0 (x0 + y)) (seg S v m)) : ℕ) : ℝ) := by
  unfold fF
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_inter, Finset.mem_Ioc]
  constructor
  · rintro ⟨_, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have := Finset.mem_Icc.1 (hS h1)
    exact ⟨this, h1, h2, h3⟩

lemma hmean_f {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {n x0 y ℓ m : ℕ} (hxy : x0 + y + ℓ ≤ n / 2)
    (hm1 : n / 2 < m) (hm2 : m ≤ n) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 n \ (Finset.Icc 1 n).filter (fun x => m < x + ℓ ∧ x ≤ m))
    (Bf : ℝ) (hBf0 : 0 ≤ Bf)
    (hBf : ∀ L ⊆ Finset.Ioc x0 (x0 + y), ∀ b,
      ex p (Finset.Ioc (m - ℓ) m) (fun S => (rho L (b + ∑ a ∈ S, a) : ℝ)) ≤ Bf)
    (Nb : ℕ → ℝ)
    (hNb : ∀ L ⊆ Finset.Ioc x0 (x0 + y), ∀ x ∈ Finset.Ioo (m - ℓ) m,
      ex p (Finset.Ioc x m) (fun S => (rho L (∑ a ∈ S, a) : ℝ)) ≤ Nb x) :
    ex p ((Finset.Icc 1 n).filter (fun x => m < x + ℓ ∧ x ≤ m)) (fun S => fF n x0 y m (T ∪ S))
      ≤ ((y * (x0 + y) / (n / 2 + 1) + 1 : ℕ) : ℝ) * Bf
        + ∑ x ∈ Finset.Ioo (m - ℓ) m, Nb x := by
  classical
  have hV : (Finset.Icc 1 n).filter (fun x => m < x + ℓ ∧ x ≤ m) = Finset.Ioc (m - ℓ) m := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hTa : ∀ a ∈ T, ¬ (m - ℓ < a ∧ a ≤ m) := by
    intro a ha h
    have := hT ha
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at this
    exact this.2 ⟨this.1, by omega, h.2⟩
  rw [hV]
  have hLT : T ∩ Finset.Ioc x0 (x0 + y) ⊆ Finset.Ioc x0 (x0 + y) := Finset.inter_subset_right
  refine (ex_mono h0 h1 fun S hS => ?_).trans (meanAbs h0 h1 hLT (by omega) hTa
    (fun v => n / 2 < v ∧ v ≤ n) (lo := n / 2) (fun v h => h.1) Bf hBf0 (hBf _ hLT) Nb
    (hNb _ hLT))
  unfold fF
  split_ifs with hc
  · have e1 : (T ∪ S) ∩ Finset.Ioc x0 (x0 + y) = T ∩ Finset.Ioc x0 (x0 + y) := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact ⟨h, h'⟩
        · have := Finset.mem_Ioc.1 (hS h); omega
      · rintro ⟨h, h'⟩; exact ⟨Or.inl h, h'⟩
    have e2 : ((T ∪ S) ∩ Finset.Ioc (n / 2) n).filter (· < m)
        = (T ∪ S).filter (fun v => (n / 2 < v ∧ v ≤ n) ∧ v < m) := by
      ext a; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_Ioc]; tauto
    rw [e1, e2]
    have := min_le_right (T ∩ Finset.Ioc x0 (x0 + y)).card
      (∑ v ∈ (T ∪ S).filter (fun v => (n / 2 < v ∧ v ≤ n) ∧ v < m),
        rho (T ∩ Finset.Ioc x0 (x0 + y)) (seg (T ∪ S) v m))
    have h' : ((min (T ∩ Finset.Ioc x0 (x0 + y)).card
      (∑ v ∈ (T ∪ S).filter (fun v => (n / 2 < v ∧ v ≤ n) ∧ v < m),
        rho (T ∩ Finset.Ioc x0 (x0 + y)) (seg (T ∪ S) v m)) : ℕ) : ℝ)
        ≤ ((∑ v ∈ (T ∪ S).filter (fun v => (n / 2 < v ∧ v ≤ n) ∧ v < m),
        rho (T ∩ Finset.Ioc x0 (x0 + y)) (seg (T ∪ S) v m) : ℕ) : ℝ) := by exact_mod_cast this
    refine h'.trans (le_of_eq ?_)
    push_cast
    rfl
  · exact Finset.sum_nonneg fun _ _ => by positivity

lemma mu_le {p E y ℓ j0 e n : ℝ} (hE0 : 0 < E) (hE : 6528 ≤ p ^ 2 * E) (hy : 0 ≤ y)
    (he0 : 0 ≤ e) (hyl : y + ℓ ≤ 2 * n) (he : 2 * n * e ≤ p ^ 2 * y / 256)
    (hj : j0 * (j0 + 12) ≤ p ^ 2 * y / 256) (hl : 12 * ℓ ≤ p ^ 2 * y / 256) :
    y * (51 / E + e) + j0 * (j0 + 12) + ℓ * (12 + e) ≤ p ^ 2 * y / 32 := by
  have h1 : y * (51 / E) ≤ p ^ 2 * y / 128 := by
    rw [mul_div_assoc', div_le_div_iff₀ hE0 (by norm_num)]
    nlinarith
  have h2 : (y + ℓ) * e ≤ 2 * n * e := mul_le_mul_of_nonneg_right hyl he0
  nlinarith

lemma eventually_poly (A : ℝ) : ∀ᶠ τ : ℕ in atTop, A * ((τ:ℝ) + 1) ^ 6 ≤ 2 ^ τ := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 6 (one_lt_two : (1:ℝ) < 2)
  have h' := h.comp (tendsto_add_atTop_nat 1)
  have hA : (0:ℝ) < 1 / (2 * (|A| + 1)) := by positivity
  filter_upwards [(tendsto_order.1 h').2 _ hA] with τ hτ
  simp only [Function.comp, Nat.cast_add, Nat.cast_one] at hτ
  rw [div_lt_iff₀ (by positivity)] at hτ
  have e : (2:ℝ) ^ (τ + 1) = 2 * 2 ^ τ := by ring
  rw [e] at hτ
  have h1 : A * ((τ:ℝ) + 1) ^ 6 ≤ |A| * ((τ:ℝ) + 1) ^ 6 :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  have h2 : |A| * ((τ:ℝ) + 1) ^ 6 ≤ (|A| + 1) * ((τ:ℝ) + 1) ^ 6 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : (|A| + 1) * ((τ:ℝ) + 1) ^ 6 ≤ 2 ^ τ := by
    have := mul_lt_mul_of_pos_left hτ (show (0:ℝ) < |A| + 1 by positivity)
    have e2 : (|A| + 1) * (1 / (2 * (|A| + 1)) * (2 * 2 ^ τ)) = (2:ℝ) ^ τ := by
      field_simp
    linarith
  linarith

lemma eventually_eta {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) : ∀ᶠ τ : ℕ in atTop, η ^ τ ≤ 1 / 4 := by
  have := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  filter_upwards [(tendsto_order.1 this).2 (1 / 4) (by norm_num)] with τ hτ
  exact hτ.le

lemma main_good {n x0 y : ℕ} {μ tZ Z : ℝ} (hxy : x0 + y ≤ n / 2) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n)
    (hZ : ∑ m ∈ Finset.Icc 1 n, fF n x0 y m S ≤ n * μ + Z) (hZt : Z ≤ tZ) :
    ((S ∩ Finset.Ioc (n / 2) n).card : ℝ) * (S ∩ Finset.Ioc x0 (x0 + y)).card
      ≤ (consecutiveSums S).card + n * μ + tZ := by
  have hd := det (A := S) (L := S ∩ Finset.Ioc x0 (x0 + y)) (I := S ∩ Finset.Ioc (n / 2) n)
    Finset.inter_subset_left Finset.inter_subset_left
    (fun u hu v hv => by
      have := Finset.mem_Ioc.1 (Finset.mem_inter.1 hu).2
      have := Finset.mem_Ioc.1 (Finset.mem_inter.1 hv).2
      omega)
    (fun u hu u' hu' => by
      have h1 := Finset.mem_Ioc.1 (Finset.mem_inter.1 hu).2
      have h2 := Finset.mem_Ioc.1 (Finset.mem_inter.1 hu').2
      refine seg_congr fun a ha1 ha2 => ?_
      simp only [Finset.mem_inter, Finset.mem_Ioc]
      constructor
      · intro h; exact ⟨h, by omega, by omega⟩
      · exact fun h => h.1)
  have hd' : ((S ∩ Finset.Ioc (n / 2) n).card : ℝ) * (S ∩ Finset.Ioc x0 (x0 + y)).card
      ≤ (consecutiveSums S).card + ∑ m ∈ Finset.Icc 1 n, fF n x0 y m S := by
    rw [sum_fF hS]
    exact_mod_cast hd
  linarith

lemma prob_three {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (U J J' : Finset ℕ) (hJ : J ⊆ U)
    (hJ' : J' ⊆ U) (Z : Finset ℕ → ℝ) (tZ : ℝ) (htZ : 0 < tZ) (hJ1 : 1 ≤ J.card)
    (hJ'1 : 1 ≤ J'.card) (Q : Finset ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ S ⊆ U, p * J.card / 2 ≤ (S ∩ J).card → p * J'.card / 2 ≤ (S ∩ J').card →
      Z S ≤ tZ → Q S) :
    1 - (4 / (p ^ 2 * J.card) + 4 / (p ^ 2 * J'.card) + ex p U (fun S => Z S ^ 2) / tZ ^ 2)
      ≤ ex p U (fun S => if Q S then 1 else 0) := by
  have hJr : (1:ℝ) ≤ J.card := by exact_mod_cast hJ1
  have hJr' : (1:ℝ) ≤ J'.card := by exact_mod_cast hJ'1
  set K1 : ℝ := (p * J.card / 2) ^ 2 with hK1
  set K2 : ℝ := (p * J'.card / 2) ^ 2 with hK2
  have hK1p : 0 < K1 := by positivity
  have hK2p : 0 < K2 := by positivity
  let r1 : Finset ℕ → ℝ := fun S => (1 / K1) * (((S ∩ J).card : ℝ) - p * J.card) ^ 2
  let r2 : Finset ℕ → ℝ := fun S => (1 / K2) * (((S ∩ J').card : ℝ) - p * J'.card) ^ 2
  let r3 : Finset ℕ → ℝ := fun S => (1 / tZ ^ 2) * Z S ^ 2
  have key : ∀ S ⊆ U, 1 - ((r1 S + r2 S) + r3 S) ≤ (if Q S then 1 else 0) := by
    intro S hS
    have a1 : 0 ≤ r1 S := by positivity
    have a2 : 0 ≤ r2 S := by positivity
    have a3 : 0 ≤ r3 S := by positivity
    split_ifs with hq
    · linarith
    · by_cases c1 : p * J.card / 2 ≤ (S ∩ J).card
      · by_cases c2 : p * J'.card / 2 ≤ (S ∩ J').card
        · by_cases c3 : Z S ≤ tZ
          · exact absurd (hQ S hS c1 c2 c3) hq
          · push Not at c3
            have : 1 ≤ r3 S := by
              simp only [r3]
              rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
              nlinarith
            linarith
        · push Not at c2
          have : 1 ≤ r2 S := by
            simp only [r2]
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK2p, one_mul, hK2]
            have : 0 < p * J'.card / 2 := by positivity
            nlinarith
          linarith
      · push Not at c1
        have : 1 ≤ r1 S := by
          simp only [r1]
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK1p, one_mul, hK1]
          have : 0 < p * J.card / 2 := by positivity
          nlinarith
        linarith
  have hm := ex_mono h0 h1 key
  rw [ex_sub, ex_const, ex_add, ex_add] at hm
  have b1 : ex p U r1 ≤ 4 / (p ^ 2 * J.card) := by
    simp only [r1]
    rw [ex_mul]
    have := ex_inter_var h0 h1 hJ
    calc 1 / K1 * ex p U (fun S => (((S ∩ J).card : ℝ) - p * J.card) ^ 2)
        ≤ 1 / K1 * J.card := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 / (p ^ 2 * J.card) := by
        rw [hK1]; field_simp; ring
  have b2 : ex p U r2 ≤ 4 / (p ^ 2 * J'.card) := by
    simp only [r2]
    rw [ex_mul]
    have := ex_inter_var h0 h1 hJ'
    calc 1 / K2 * ex p U (fun S => (((S ∩ J').card : ℝ) - p * J'.card) ^ 2)
        ≤ 1 / K2 * J'.card := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 / (p ^ 2 * J'.card) := by
        rw [hK2]; field_simp; ring
  have b3 : ex p U r3 = ex p U (fun S => Z S ^ 2) / tZ ^ 2 := by
    simp only [r3]
    rw [ex_mul]; ring
  linarith

set_option maxHeartbeats 1000000 in
theorem main_bound (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : ∃ c : ℝ, 0 < c ∧ ∀ δ' : ℝ, 0 < δ' →
    ∀ᶠ n : ℕ in atTop, 1 - δ' ≤ randomSubsetProb p n
      (fun A => c * (n : ℝ) ^ 2 ≤ ((consecutiveSums A).card : ℝ)) := by
  classical
  have hp2 : 0 < p ^ 2 := by positivity
  have hp21 : p ^ 2 ≤ 1 := by nlinarith
  set E : ℕ := ⌈20000 / p ^ 2⌉₊ with hEdef
  have hEr : 20000 / p ^ 2 ≤ (E:ℝ) := Nat.le_ceil _
  have hEp : 20000 ≤ p ^ 2 * E := by
    rw [div_le_iff₀ hp2] at hEr; linarith
  have hE1 : (20000:ℝ) ≤ E := by nlinarith
  have hE0 : (0:ℝ) < E := by linarith
  have hEn : 20000 ≤ E := by exact_mod_cast hE1
  refine ⟨p ^ 2 / (32 * E), by positivity, ?_⟩
  intro δ' hδ'
  obtain ⟨ρ0, hρ0⟩ := pow_unbounded_of_one_lt (24576 * E / p ^ 2 + 24576 / (p ^ 4 * δ'))
    (one_lt_two : (1:ℝ) < 2)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = ρ0 + 6 := ⟨_, rfl⟩
  have hR : 24576 * E / p ^ 2 + 24576 / (p ^ 4 * δ') < (2:ℝ) ^ ρ := by
    calc _ < (2:ℝ) ^ ρ0 := hρ0
      _ ≤ 2 ^ ρ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hR1 : 24576 * E / p ^ 2 ≤ (2:ℝ) ^ ρ := by
    have : 0 ≤ 24576 / (p ^ 4 * δ') := by positivity
    linarith
  have hR2 : 24576 / (p ^ 4 * δ') ≤ (2:ℝ) ^ ρ := by
    have : 0 ≤ 24576 * E / p ^ 2 := by positivity
    linarith
  set η : ℝ := 1 - 2 * (p * (1 - p)) ^ (2 ^ ρ) with hηdef
  have hpq0 : 0 < p * (1 - p) := by nlinarith
  have hpq1 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hpow : (p * (1 - p)) ^ (2 ^ ρ) ≤ 1 / 4 :=
    (pow_le_of_le_one hpq0.le (by linarith) (by positivity)).trans hpq1
  have hη0 : 0 ≤ η := by linarith
  have hη1 : η < 1 := by
    have : 0 < (p * (1 - p)) ^ (2 ^ ρ) := by positivity
    linarith
  set A1 : ℝ := 8 * 4 ^ ρ + 1 with hA1
  set A2 : ℝ := 13 * 81 * 4 ^ ρ * 512 * E / p ^ 2 with hA2
  set A3 : ℝ := 1024 / p ^ 2 with hA3
  set A4 : ℝ := 72 + 4 * E + 24 * (1 + E) / (p ^ 2 * δ') with hA4
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  have hA30 : 0 ≤ A3 := by positivity
  have hA40 : 0 ≤ A4 := by positivity
  obtain ⟨τ0, hτ0⟩ := eventually_atTop.1 ((eventually_poly (A1 + A2 + A3 + A4)).and
    ((eventually_eta hη0 hη1).and (eventually_ge_atTop (ρ + 6))))
  filter_upwards [eventually_ge_atTop (2 ^ τ0)] with n hn
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := τ0); omega
  set τ := Nat.log 2 n with hτdef
  have hττ0 : τ0 ≤ τ := Nat.le_log_of_pow_le one_lt_two hn
  obtain ⟨hA, hητ, hρτ⟩ := hτ0 τ hττ0
  have h2τ : 2 ^ τ ≤ n := Nat.pow_log_le_self 2 hn0
  have hn2 : n < 2 ^ (τ + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h2τr : (2:ℝ) ^ τ ≤ n := by exact_mod_cast h2τ
  have hn2r : (n:ℝ) < 2 ^ (τ + 1) := by exact_mod_cast hn2
  have hτ6 : (1:ℝ) ≤ ((τ:ℝ) + 1) ^ 6 := one_le_pow₀ (by linarith [(Nat.cast_nonneg τ : (0:ℝ) ≤ τ)])
  have hAi : ∀ B : ℝ, B ≤ A1 + A2 + A3 + A4 → B * ((τ:ℝ) + 1) ^ 6 ≤ 2 ^ τ := fun B hB =>
    (mul_le_mul_of_nonneg_right hB (by positivity)).trans hA
  -- size of n
  have hnA4 : A4 ≤ (n:ℝ) := by
    have := hAi A4 (by linarith)
    nlinarith
  have hnr : (72:ℝ) + 4 * E ≤ n := by
    have : 0 ≤ 24 * (1 + (E:ℝ)) / (p ^ 2 * δ') := by positivity
    linarith
  have hnE : 4 * E ≤ n := by exact_mod_cast (show ((4 * E : ℕ) : ℝ) ≤ n by push_cast; linarith)
  have hn72 : 72 ≤ n := by exact_mod_cast (show ((72 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  have hnpos : (0:ℝ) < n := by positivity
  -- parameters
  set x0 : ℕ := n / 8 with hx0def
  set y : ℕ := n / E with hydef
  set ℓ : ℕ := 2 ^ (τ + 2 - ρ) with hℓdef
  set δF : ℕ := τ + 1 - ρ with hδFdef
  set M : ℕ := τ ^ 2 with hMdef
  set j0 : ℕ := 8 * 2 ^ ρ * M * (τ + 1) + 1 with hj0def
  set e : ℝ := ((τ + 1 : ℕ) : ℝ) * (η ^ M * y) with hedef
  set μ : ℝ := y * (51 / E + e) + j0 * (j0 + 12) + ℓ * (12 + e) with hμdef
  have hEpos : 0 < E := by omega
  have hℓR : ℓ * 2 ^ ρ = 2 ^ (τ + 2) := by
    rw [hℓdef, ← pow_add]; congr 1; omega
  have hℓ16 : ℓ ≤ n / 16 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : ℓ ≤ 2 ^ (τ - 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (τ - 4) * 16 = 2 ^ τ := by
      rw [show (16:ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    omega
  have hyE : y ≤ n / 8 := Nat.div_le_div_left (by omega) (by norm_num)
  have hxyℓ : x0 + y + ℓ ≤ n / 2 := by omega
  have hy2 : 2 ≤ y := by rw [hydef, Nat.le_div_iff_mul_le hEpos]; omega
  have hx0 : 2 ≤ x0 := by omega
  have hX1 : (n:ℝ) / 9 ≤ x0 := by
    have : n ≤ 8 * x0 + 7 := by omega
    have : (n:ℝ) ≤ 8 * x0 + 7 := by exact_mod_cast this
    linarith
  have hX2 : (x0:ℝ) ≤ n / 8 := Nat.cast_div_le
  have hY : (y:ℝ) ≤ n / E := Nat.cast_div_le
  have hYlow : (n:ℝ) / (2 * E) ≤ y := by
    have h := Nat.lt_mul_div_succ n hEpos
    have h' : (n:ℝ) < E * (y + 1) := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hYX : (y:ℝ) ≤ x0 := by exact_mod_cast hyE
  have hY0 : (0:ℝ) ≤ y := by positivity
  have he0 : 0 ≤ e := by
    have := pow_nonneg hη0 M
    positivity
  have hj0 : (1:ℝ) ≤ j0 := by
    have : 1 ≤ j0 := by omega
    exact_mod_cast this
  -- the Rich condition for far pairs
  have hRichN : 8 * (2 ^ ρ * 2 ^ ρ) * (τ ^ 2 * (τ + 1)) < 2 ^ τ := by
    have h1' := hAi A1 (by linarith)
    have h2' : ((τ:ℝ) ^ 2 * (τ + 1)) ≤ ((τ:ℝ) + 1) ^ 6 := by
      have a : (τ:ℝ) ^ 2 ≤ ((τ:ℝ) + 1) ^ 2 := by
        have : (0:ℝ) ≤ τ := by positivity
        nlinarith
      calc (τ:ℝ) ^ 2 * (τ + 1) ≤ ((τ:ℝ) + 1) ^ 2 * (τ + 1) :=
            mul_le_mul_of_nonneg_right a (by positivity)
        _ = ((τ:ℝ) + 1) ^ 3 := by ring
        _ ≤ ((τ:ℝ) + 1) ^ 6 := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg τ : (0:ℝ) ≤ τ)])
            (by norm_num)
    have h3' : (8 * ((2:ℝ) ^ ρ * 2 ^ ρ)) * ((τ:ℝ) ^ 2 * (τ + 1)) < (2:ℝ) ^ τ := by
      have e4 : (4:ℝ) ^ ρ = 2 ^ ρ * 2 ^ ρ := by
        rw [← mul_pow]; norm_num
      rw [hA1, e4] at h1'
      nlinarith [mul_le_mul_of_nonneg_left h2' (show (0:ℝ) ≤ 8 * ((2:ℝ) ^ ρ * 2 ^ ρ) by
        positivity)]
    exact_mod_cast h3'
  have hRichF : 4 * (2 * 2 ^ ρ * M * (ρ + δF)) < ℓ := by
    have e1 : ρ + δF = τ + 1 := by omega
    rw [e1]
    have : 4 * (2 * 2 ^ ρ * M * (τ + 1)) * 2 ^ ρ < ℓ * 2 ^ ρ := by
      rw [hℓR]
      have e5 : 2 ^ (τ + 2) = 2 ^ τ * 4 := by rw [pow_add]; norm_num
      rw [e5]
      have : 4 * (2 * 2 ^ ρ * M * (τ + 1)) * 2 ^ ρ = 8 * (2 ^ ρ * 2 ^ ρ) * (τ ^ 2 * (τ + 1)) := by
        rw [hMdef]; ring
      rw [this]
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  sorry

end Swarm
