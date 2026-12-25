/-- one block of digits around the scale `ν ^ 2` -/
structure Blk (F T0 L : Finset ℕ) (k l ν : ℕ) : Prop where
  hk : 2 ≤ k
  hl : 0 < l
  h1 : ∀ A ∈ F, A % (k * l ^ 2) ∈ L
  h2 : ∀ A ∈ F, A / (k ^ 2 * l ^ 2) ∈ T0
  h3 : L.card ≤ l
  h4 : ∀ a ∈ L, a < l ^ 2
  h5 : l ≤ ν
  h6 : ν ≤ k * l

/-- genericity of a direction -/
def Gen (k l ν : ℕ) (η c s : ℝ) : Prop :=
  ∀ a b α β : ℤ, |a| < k → |b| < k → |α| ≤ 2 * ν ^ 2 → |β| ≤ 2 * ν ^ 2 →
    ¬ (k * l ^ 2 * a + α = 0 ∧ k * l ^ 2 * b + β = 0) →
    η < |((k * l ^ 2 * a + α : ℤ) : ℝ) * c + ((k * l ^ 2 * b + β : ℤ) : ℝ) * s|

lemma dig {F T0 L : Finset ℕ} {k l ν : ℕ} (h : Blk F T0 L k l ν) {A B : ℕ} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : A / (k ^ 2 * l ^ 2) = B / (k ^ 2 * l ^ 2)) :
    ∃ a α : ℤ, |a| < k ∧ |α| ≤ ν ^ 2 ∧ (A : ℤ) - B = k * l ^ 2 * a + α := by
  have hk := h.hk
  have hl := h.hl
  have hl2 : 0 < l ^ 2 := by positivity
  have hw : 0 < k * l ^ 2 := by positivity
  have e : k ^ 2 * l ^ 2 = (k * l ^ 2) * k := by ring
  rw [e, ← Nat.div_div_eq_div_mul A, ← Nat.div_div_eq_div_mul B] at hAB
  have a1 := Nat.div_add_mod A (k * l ^ 2)
  have b1 := Nat.div_add_mod B (k * l ^ 2)
  have a2 := h.h4 _ (h.h1 A hA)
  have b2 := h.h4 _ (h.h1 B hB)
  have a3 := Nat.div_add_mod (A / (k * l ^ 2)) k
  have b3 := Nat.div_add_mod (B / (k * l ^ 2)) k
  have a4 := Nat.mod_lt (A / (k * l ^ 2)) (by omega : 0 < k)
  have b4 := Nat.mod_lt (B / (k * l ^ 2)) (by omega : 0 < k)
  rw [hAB] at a3
  have hν : l ^ 2 ≤ ν ^ 2 := Nat.pow_le_pow_left h.h5 2
  refine ⟨(A / (k * l ^ 2) : ℕ) - (B / (k * l ^ 2) : ℕ), (A % (k * l ^ 2) : ℕ) - (B % (k * l ^ 2) : ℕ), ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> omega
  · rw [abs_le]
    have : ((l ^ 2 : ℕ) : ℤ) ≤ ((ν ^ 2 : ℕ) : ℤ) := by exact_mod_cast hν
    push_cast at this
    have a5 : (0 : ℤ) ≤ ((A % (k * l ^ 2) : ℕ) : ℤ) := Int.natCast_nonneg _
    have b5 : (0 : ℤ) ≤ ((B % (k * l ^ 2) : ℕ) : ℤ) := Int.natCast_nonneg _
    zify at a2 b2
    push_cast at a5 b5
    constructor <;> push_cast <;> omega
  · zify at a1 b1
    push_cast
    linear_combination -a1 + b1

/-- the value of a point -/
noncomputable def vl (c s : ℝ) (p : ℕ × ℕ) : ℝ := c * p.1 + s * p.2

/-- the ancestor of a point -/
def cls (k l : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / (k ^ 2 * l ^ 2), p.2 / (k ^ 2 * l ^ 2))

lemma same {F T0 L : Finset ℕ} {k l ν : ℕ} (h : Blk F T0 L k l ν) {η c s : ℝ} (hg : Gen k l ν η c s)
    {p q : ℕ × ℕ} (hp : p ∈ F ×ˢ F) (hq : q ∈ F ×ˢ F) (hpq : cls k l p = cls k l q)
    (m n : ℤ) (hm : |m| ≤ ν ^ 2) (hn : |n| ≤ ν ^ 2)
    (hv : |vl c s p - vl c s q - (m * c + n * s)| ≤ η) :
    (p.1 : ℤ) - q.1 = m ∧ (p.2 : ℤ) - q.2 = n := by
  simp only [cls, Prod.mk.injEq] at hpq
  rw [Finset.mem_product] at hp hq
  obtain ⟨a, α, ha, hα, e1⟩ := dig h hp.1 hq.1 hpq.1
  obtain ⟨b, β, hb, hβ, e2⟩ := dig h hp.2 hq.2 hpq.2
  by_contra hh
  have := hg a b (α - m) (β - n) ha hb ((abs_sub _ _).trans (by linarith))
    ((abs_sub _ _).trans (by linarith)) (by
      rintro ⟨h1, h2⟩; exact hh ⟨by linarith, by linarith⟩)
  refine absurd hv (not_le.2 (lt_of_lt_of_eq this ?_))
  congr 1
  have e1' : ((k * l ^ 2 * a + (α - m) : ℤ) : ℝ) = (p.1 : ℝ) - q.1 - m := by
    rw [show (k * l ^ 2 * a + (α - m) : ℤ) = (p.1 : ℤ) - q.1 - m by rw [e1]; ring]; push_cast; ring
  have e2' : ((k * l ^ 2 * b + (β - n) : ℤ) : ℝ) = (p.2 : ℝ) - q.2 - n := by
    rw [show (k * l ^ 2 * b + (β - n) : ℤ) = (p.2 : ℤ) - q.2 - n by rw [e2]; ring]; push_cast; ring
  rw [e1', e2']; unfold vl; ring

/-- sparseness of the digit sets -/
lemma sparse {F T0 L : Finset ℕ} {k l ν : ℕ} (h : Blk F T0 L k l ν) (U : Finset ℕ) (hU : U ⊆ F)
    (hd : ∀ A ∈ U, ∀ B ∈ U, A ≤ B + ν ^ 2) : U.card ≤ 3 * ν := by
  have hk := h.hk
  have hl := h.hl
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  have hw : 0 < k * l ^ 2 := by positivity
  set w := k * l ^ 2 with hwd
  set m := U.min' hne / w with hm
  have hmem := U.min'_mem hne
  have hsub : U.image (fun A => (A / w, A % w)) ⊆ Finset.Icc m (m + 2 * ν ^ 2 / w) ×ˢ L := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨Nat.div_le_div_right (U.min'_le A hA), ?_⟩,
      h.h1 A (hU hA)⟩
    have a1 := Nat.div_add_mod A w
    have b1 := Nat.div_add_mod (U.min' hne) w
    have b2 := h.h4 _ (h.h1 _ (hU hmem))
    rw [← hwd] at b2
    rw [← hm] at b1
    have hν : l ^ 2 ≤ ν ^ 2 := Nat.pow_le_pow_left h.h5 2
    have hh := hd A hA _ hmem
    have : A / w - m ≤ 2 * ν ^ 2 / w := by
      rw [Nat.le_div_iff_mul_le hw, Nat.sub_mul]
      rw [Nat.mul_comm (A / w), Nat.mul_comm m]
      omega
    simp only
    omega
  have hinj : (U.image (fun A => (A / w, A % w))).card = U.card := by
    refine Finset.card_image_of_injective _ fun A B hAB => ?_
    simp only [Prod.mk.injEq] at hAB
    rw [← Nat.div_add_mod A w, ← Nat.div_add_mod B w, hAB.1, hAB.2]
  have h1 := Finset.card_le_card hsub
  rw [hinj, Finset.card_product, Nat.card_Icc] at h1
  have h2 : (2 * ν ^ 2 / w) * l ≤ 2 * ν := by
    have h3 := Nat.div_mul_le_self (2 * ν ^ 2) w
    have h6 := h.h6
    set t := 2 * ν ^ 2 / w
    have hν : 0 < ν := lt_of_lt_of_le hl h.h5
    have : ν * (t * l) ≤ ν * (2 * ν) := by
      calc ν * (t * l) ≤ (k * l) * (t * l) := by gcongr
        _ = t * w := by rw [hwd]; ring
        _ ≤ _ := h3
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hν
  have h5 := h.h5
  calc U.card ≤ _ := h1
    _ ≤ (2 * ν ^ 2 / w + 1) * l := by
      have hh : ∀ t, m + t + 1 - m ≤ t + 1 := fun t => by omega
      exact Nat.mul_le_mul (hh _) h.h3
    _ ≤ 3 * ν := by rw [add_mul]; omega

/-- monotone chains: the number of elements is at most the sum of the number of coordinates -/
lemma chain_card (n n' : ℕ → ℕ) (hn : Monotone n) (hn' : Monotone n') (D : Finset ℕ)
    (hD : ∀ i ∈ D, n i + n' i = i) : D.card ≤ (D.image n).card + (D.image n').card := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ih := ih fun i hi => hD i (Finset.mem_insert_of_mem hi)
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert, Finset.image_insert]
    have m1 := Finset.card_le_card (Finset.subset_insert (n a) (s.image n))
    have m2 := Finset.card_le_card (Finset.subset_insert (n' a) (s.image n'))
    by_cases h1 : n a ∈ s.image n
    · by_cases h2 : n' a ∈ s.image n'
      · exfalso
        obtain ⟨i, hi, e1⟩ := Finset.mem_image.1 h1
        obtain ⟨j, hj, e2⟩ := Finset.mem_image.1 h2
        have q1 := hD a (Finset.mem_insert_self _ _)
        have q2 := hD i (Finset.mem_insert_of_mem hi)
        have q3 := hD j (Finset.mem_insert_of_mem hj)
        have q4 := hs i hi
        have q5 := hs j hj
        rcases le_total i j with hij | hij
        · have := hn hij; have := hn q5.le; omega
        · have := hn' hij; have := hn' q4.le; omega
      · rw [Finset.card_insert_of_notMem h2]; omega
    · rw [Finset.card_insert_of_notMem h1]; omega

/-- tent function -/
noncomputable def tent (δ x : ℝ) : ℝ := pp (x + δ) - 2 * pp x + pp (x - δ)

lemma tent_nonneg (δ x : ℝ) (hδ : 0 ≤ δ) : 0 ≤ tent δ x := by
  unfold tent pp
  rcases max_cases (x + δ) 0 with h1 | h1 <;> rcases max_cases x 0 with h2 | h2 <;>
  rcases max_cases (x - δ) 0 with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma tent_zero (δ : ℝ) (hδ : 0 ≤ δ) : tent δ 0 = δ := by
  simp [tent, pp, hδ]

lemma tent_far (δ x : ℝ) (hδ : 0 ≤ δ) (hx : 0 < tent δ x) : |x| ≤ δ := by
  by_contra h
  rw [not_le] at h
  revert hx
  unfold tent pp
  rcases lt_abs.1 h with h | h
  · rw [max_eq_left, max_eq_left, max_eq_left] <;> intros <;> linarith
  · rw [max_eq_right, max_eq_right, max_eq_right] <;> intros <;> linarith

/-- second difference -/
noncomputable def T2 (c s δ : ℝ) (F : Finset ℕ) (y : ℝ) : ℝ :=
  G c s F (y + δ) - 2 * G c s F y + G c s F (y - δ)

lemma T2_eq (c s δ : ℝ) (F : Finset ℕ) (y : ℝ) : T2 c s δ F y = ∑ p ∈ F ×ˢ F,
    (tent δ (y - vl c s p) - tent δ (y - vl c s p - c) - tent δ (y - vl c s p - s)
      + tent δ (y - vl c s p - c - s)) := by
  unfold T2 G
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold P tent vl
  have : ∀ a b : ℝ, a = b → pp a = pp b := fun _ _ h => by rw [h]
  ring_nf

lemma T2_pos {c s δ : ℝ} (hδ : 0 ≤ δ) {F : Finset ℕ} {y : ℝ} (h : 0 < T2 c s δ F y) :
    ∃ p ∈ F ×ˢ F, ∃ e : Bool, |y - vl c s p - (if e then c + s else 0)| ≤ δ := by
  by_contra hh
  push Not at hh
  refine absurd h (not_lt.2 ?_)
  rw [T2_eq]
  refine Finset.sum_nonpos fun p hp => ?_
  have h1 : tent δ (y - vl c s p) ≤ 0 := by
    by_contra h2
    have := tent_far δ _ hδ (not_le.1 h2)
    have h3 := hh p hp false
    simp at h3; linarith
  have h2 : tent δ (y - vl c s p - c - s) ≤ 0 := by
    by_contra h2
    have := tent_far δ _ hδ (not_le.1 h2)
    have h3 := hh p hp true
    simp only [ite_true] at h3
    rw [show y - vl c s p - (c + s) = y - vl c s p - c - s by ring] at h3; linarith
  linarith [tent_nonneg δ (y - vl c s p - c) hδ, tent_nonneg δ (y - vl c s p - s) hδ]

lemma T2_low {c s δ : ℝ} (hδ : 0 ≤ δ) {F : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ F ×ˢ F)
    (h : T2 c s δ F (vl c s p) < δ) :
    ∃ q ∈ F ×ˢ F, ∃ e : Bool, |vl c s p - vl c s q - (if e then c else s)| ≤ δ := by
  by_contra hh
  push Not at hh
  refine absurd h (not_lt.2 ?_)
  rw [T2_eq]
  have h0 : ∀ q ∈ F ×ˢ F, tent δ (vl c s p - vl c s q) ≤ (tent δ (vl c s p - vl c s q)
      - tent δ (vl c s p - vl c s q - c) - tent δ (vl c s p - vl c s q - s)
      + tent δ (vl c s p - vl c s q - c - s)) := by
    intro q hq
    have h1 : tent δ (vl c s p - vl c s q - c) ≤ 0 := by
      by_contra h2
      have := tent_far δ _ hδ (not_le.1 h2)
      have h3 := hh q hq true
      simp at h3; linarith
    have h2 : tent δ (vl c s p - vl c s q - s) ≤ 0 := by
      by_contra h2
      have := tent_far δ _ hδ (not_le.1 h2)
      have h3 := hh q hq false
      simp at h3; linarith
    linarith [tent_nonneg δ (vl c s p - vl c s q - c - s) hδ]
  refine le_trans ?_ (Finset.sum_le_sum h0)
  have := Finset.single_le_sum (f := fun q => tent δ (vl c s p - vl c s q))
    (fun q _ => tent_nonneg δ _ hδ) hp
  simp only [sub_self] at this
  rwa [tent_zero δ hδ] at this
