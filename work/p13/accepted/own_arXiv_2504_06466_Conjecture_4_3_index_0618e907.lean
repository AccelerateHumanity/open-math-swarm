import Mathlib

namespace Swarm

open Finset

/-- A Fubini ranking of length `n`: a tuple `w ∈ [n]^n` recording a valid ranking of `n` competitors
with ties allowed, i.e. the rank of competitor `i` is one more than the number of competitors ranked
strictly better. -/
def IsFubini {n : ℕ} (w : Fin n → ℕ) : Prop :=
  (∀ i, w i ∈ Finset.Icc 1 n) ∧ ∀ i, w i = 1 + (univ.filter fun j => w j < w i).card

/-- Position `i` is the first position of a run of (strict) ascents of `w`: there is no
preceding position `j = i - 1` with `w j < w i`. -/
def IsRunStart {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : Prop :=
  ∀ j : Fin n, j.1 + 1 = i.1 → ¬ w j < w i

/-- `w` is flattened: the leading terms of its runs of ascents are strictly increasing
from left to right. -/
def IsFlattened {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, i < j → IsRunStart w i → IsRunStart w j → w i < w j

/-- `s n` is the number of flattened Fubini rankings of length `n` with runs of ascents. -/
noncomputable def s (n : ℕ) : ℕ :=
  Set.ncard {w : Fin n → ℕ | IsFubini w ∧ IsFlattened w}

/-- The coefficient of `x^m` in `∏_{i=1}^{n} (1 + x (1+x)^i)`. -/
noncomputable def prodCoeff (n m : ℕ) : ℝ :=
  PowerSeries.coeff m
    (∏ i ∈ Finset.Icc 1 n, (1 + PowerSeries.X * (1 + PowerSeries.X) ^ i) : PowerSeries ℝ)

/-- **arXiv:2504.06466, Conjecture 4.3, word for word.**
`∑_{n≥0} s_n x^n = ∑_{n≥0} 2^{-(n+1)} ∏_{i=1}^{n} (1 + x (1+x)^i)`, i.e. for every `m` the real series
of the coefficients of `x^m` on the right converges to `s_m`. With this indexing the
identity is false (`printed_false` below), because of an index shift by one: the right side
is `1 + x + 3x^2 + 9x^3 + ⋯`, whereas `s_0, s_1, s_2, s_3, s_4 = 1, 1, 1, 3, 9`. -/
def PrintedStatement : Prop :=
  ∀ m : ℕ, HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * prodCoeff n m) (s m : ℝ)

/-- **arXiv:2504.06466, Conjecture 4.3, with its index shift corrected.**
Let `s_n` be the number of flattened Fubini rankings of length `n` with runs of ascents. Then
`∑_{n≥0} s_{n+1} x^n = ∑_{n≥0} 2^{-(n+1)} ∏_{i=1}^{n} (1 + x (1+x)^i)`:
for every `m` the real series of the coefficients of `x^m` on the right converges to `s_{m+1}`.
The paper prints `s_n x^n` on the left, which contradicts its own Table 2 (`s_2 = 1`, but the
coefficient of `x^2` on the right is `3 = s_3`); see `PrintedStatement` and `printed_false`. -/
def Statement : Prop :=
  ∀ m : ℕ, HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * prodCoeff n m) (s (m + 1) : ℝ)

/-! ### Words as lists -/

/-- `Gp p w`: in the word `p :: w`, every letter of `w` is larger than its predecessor or
smaller than everything after it. -/
def Gp : ℕ → List ℕ → Prop
  | _, [] => True
  | a, b :: r => (a < b ∨ ∀ x ∈ r, b < x) ∧ Gp b r

lemma split_last (a : ℕ) : ∀ (w : List ℕ) (p : ℕ), a ≤ p → (∀ x ∈ w, a ≤ x) → a ∈ w → Gp p w →
    ∃ v v', w = v ++ a :: v' ∧ (p :: v).Pairwise (· < ·) ∧ (∀ x ∈ v', a < x) ∧ Gp a v' := by
  intro w
  induction w with
  | nil => intro p _ _ h; simp at h
  | cons b r ih =>
    intro p hp hw ha hG
    obtain ⟨h1, h2⟩ := hG
    have hb : a ≤ b := hw b (by simp)
    rcases hb.eq_or_lt with rfl | hb
    · refine ⟨[], r, rfl, by simp, ?_, h2⟩
      rcases h1 with h1 | h1
      · omega
      · exact h1
    · have har : a ∈ r := by
        rcases List.mem_cons.1 ha with h | h
        · omega
        · exact h
      have hpb : p < b := by
        rcases h1 with h1 | h1
        · exact h1
        · have := h1 a har; omega
      obtain ⟨v, v', e, hv, hv', hG'⟩ := ih b hb.le (fun x hx => hw x (by simp [hx])) har h2
      refine ⟨b :: v, v', by simp [e], ?_, hv', hG'⟩
      rw [List.pairwise_cons]
      refine ⟨?_, hv⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hpb
      · exact hpb.trans ((List.pairwise_cons.1 hv).1 x hx)

lemma Gp_glue (a : ℕ) (v' : List ℕ) (hv' : ∀ x ∈ v', a < x) (hG : Gp a v') :
    ∀ (v : List ℕ) (p : ℕ), (p :: v).Pairwise (· < ·) → Gp p (v ++ a :: v') := by
  intro v
  induction v with
  | nil => intro p _; exact ⟨Or.inr hv', hG⟩
  | cons b r ih =>
    intro p hp
    rw [List.pairwise_cons] at hp
    exact ⟨Or.inl (hp.1 b (by simp)), ih b hp.2⟩

/-- Put together an optional first `a`, an increasing word, the last `a`, and a tail. -/
def glue (a : ℕ) (t : Bool × Finset ℕ × List ℕ) : List ℕ :=
  (if t.1 then [a] else []) ++ (t.2.1.sort (· ≤ ·) ++ a :: t.2.2)

/-- The good words over the letters `a, a+1, …, a+n-1`. -/
def W : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | a, n + 1 => W (a + 1) n ∪
      ((univ : Finset Bool) ×ˢ (Finset.Ioo a (a + n + 1)).powerset ×ˢ W (a + 1) n).image (glue a)

lemma mem_W (n : ℕ) : ∀ (a p : ℕ) (w : List ℕ), p < a →
    (w ∈ W a n ↔ (∀ x ∈ w, a ≤ x ∧ x < a + n) ∧ Gp p w) := by
  induction n with
  | zero =>
    intro a p w hp
    simp only [W, mem_singleton]
    constructor
    · rintro rfl; simp [Gp]
    · rintro ⟨h, -⟩
      cases w with
      | nil => rfl
      | cons b r => have := h b (by simp); omega
  | succ n ih =>
    intro a p w hp
    simp only [W, mem_union, mem_image, mem_product, mem_univ, true_and, mem_powerset, Prod.exists]
    constructor
    · rintro (h | ⟨e, S, v', ⟨hS, hv'⟩, rfl⟩)
      · obtain ⟨h1, h2⟩ := (ih (a + 1) p w (by omega)).1 h
        exact ⟨fun x hx => by have := h1 x hx; omega, h2⟩
      · obtain ⟨h1, h2⟩ := (ih (a + 1) a v' (by omega)).1 hv'
        have hS' : ∀ x ∈ S, a < x ∧ x < a + n + 1 := fun x hx => by simpa using hS hx
        have hsort : (S.sort (· ≤ ·)).Pairwise (· < ·) := S.sortedLT_sort.pairwise
        have hg : ∀ q ≤ a, Gp q (S.sort (· ≤ ·) ++ a :: v') := by
          intro q hq
          refine Gp_glue a v' (fun x hx => by have := h1 x hx; omega) h2 _ _ ?_
          rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, hsort⟩
          have := hS' x (by simpa using hx)
          omega
        constructor
        · intro x hx
          simp only [glue, List.mem_append, List.mem_cons, Finset.mem_sort] at hx
          rcases hx with hx | hx | hx | hx
          · split_ifs at hx <;> simp at hx; omega
          · have := hS' x hx; omega
          · omega
          · have := h1 x hx; omega
        · cases e
          · simpa [glue] using hg p hp.le
          · simp only [glue, ite_true, List.singleton_append]
            exact ⟨Or.inl hp, hg a le_rfl⟩
    · rintro ⟨h1, h2⟩
      by_cases ha : a ∈ w
      · right
        have key : ∃ (e : Bool) (v v' : List ℕ), w = (if e then [a] else []) ++ (v ++ a :: v') ∧
            v.Pairwise (· < ·) ∧ (∀ x ∈ v, a < x) ∧ (∀ x ∈ v', a < x) ∧ Gp a v' := by
          cases w with
          | nil => simp at ha
          | cons b r =>
            obtain ⟨-, h3⟩ := h2
            have hb := h1 b (by simp)
            by_cases har : a ∈ r
            · obtain ⟨v, v', e, hv, hv', hG⟩ := split_last a r b hb.1
                (fun x hx => (h1 x (by simp [hx])).1) har h3
              rcases hb.1.eq_or_lt with rfl | hb'
              · exact ⟨true, v, v', by simp [e], (List.pairwise_cons.1 hv).2,
                  (List.pairwise_cons.1 hv).1, hv', hG⟩
              · refine ⟨false, b :: v, v', by simp [e], hv, ?_, hv', hG⟩
                intro x hx
                rcases List.mem_cons.1 hx with rfl | hx
                · exact hb'
                · exact hb'.trans ((List.pairwise_cons.1 hv).1 x hx)
            · have : a = b := by
                rcases List.mem_cons.1 ha with h | h
                · exact h
                · exact absurd h har
              subst this
              refine ⟨false, [], r, by simp, by simp, by simp, ?_, h3⟩
              intro x hx
              have := h1 x (by simp [hx])
              rcases this.1.eq_or_lt with rfl | h
              · exact absurd hx har
              · exact h
        obtain ⟨e, v, v', rfl, hv, hav, hav', hG⟩ := key
        refine ⟨e, v.toFinset, v', ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          have hx' : x ∈ v := by simpa using hx
          have := h1 x (by simp [hx'])
          have := hav x hx'
          simp; omega
        · refine (ih (a + 1) a v' (by omega)).2 ⟨fun x hx => ?_, hG⟩
          have := h1 x (by simp [hx])
          have := hav' x hx
          omega
        · have : v.toFinset.sort (· ≤ ·) = v :=
            (List.toFinset_sort (· ≤ ·) (hv.imp (fun h => ne_of_lt h))).2 (hv.imp le_of_lt)
          simp [glue, this]
      · left
        refine (ih (a + 1) p w (by omega)).2 ⟨fun x hx => ?_, h2⟩
        have := h1 x hx
        have : x ≠ a := fun h => ha (h ▸ hx)
        omega

lemma glue_inj (a n : ℕ) : Set.InjOn (glue a)
    (((univ : Finset Bool) ×ˢ (Finset.Ioo a (a + n + 1)).powerset ×ˢ W (a + 1) n :
      Finset (Bool × Finset ℕ × List ℕ)) : Set (Bool × Finset ℕ × List ℕ)) := by
  rintro ⟨e, S, v⟩ h ⟨e', S', v'⟩ h' heq
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_univ, true_and] at h h'
  have hS : a ∉ S.sort (· ≤ ·) := fun hh => by
    have := h.1 (by simpa using hh); simp at this
  have hS' : a ∉ S'.sort (· ≤ ·) := fun hh => by
    have := h'.1 (by simpa using hh); simp at this
  have hv : a ∉ v := fun hh => by
    have := ((mem_W n (a + 1) a v (by omega)).1 h.2).1 a hh; omega
  have hv' : a ∉ v' := fun hh => by
    have := ((mem_W n (a + 1) a v' (by omega)).1 h'.2).1 a hh; omega
  have hee : e = e' := by
    have := congrArg (List.count a) heq
    simp only [glue, List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hS,
      List.count_eq_zero_of_not_mem hS', List.count_eq_zero_of_not_mem hv,
      List.count_eq_zero_of_not_mem hv'] at this
    cases e <;> cases e' <;> simp at this ⊢
  subst hee
  have h2 := List.append_cancel_left heq
  have h3 := (List.append_cons_inj_of_notMem hS hv).1 h2
  have : S = S' := by
    have := congrArg List.toFinset h3.1
    simpa using this
  simp [this, h3.2.2]

lemma gf_W (n : ℕ) : ∀ a : ℕ, (∑ w ∈ W a n, (PowerSeries.X : PowerSeries ℝ) ^ w.length) =
    ∏ i ∈ Finset.Icc 1 n, (1 + PowerSeries.X * (1 + PowerSeries.X) ^ i) := by
  induction n with
  | zero => intro a; simp [W]
  | succ n ih =>
    intro a
    rw [W, sum_union, sum_image (glue_inj a n), sum_product]
    · simp only [sum_product]
      have : ∀ (e : Bool) (S : Finset ℕ) (v : List ℕ),
          (PowerSeries.X : PowerSeries ℝ) ^ (glue a (e, S, v)).length =
          (if e then PowerSeries.X else 1) * PowerSeries.X * PowerSeries.X ^ S.card *
            PowerSeries.X ^ v.length := by
        intro e S v
        cases e <;> simp [glue] <;> ring
      simp only [this, ← mul_sum, ih, ← sum_mul]
      have hp : ∑ S ∈ (Finset.Ioo a (a + n + 1)).powerset, (PowerSeries.X : PowerSeries ℝ) ^ S.card
          = (1 + PowerSeries.X) ^ n := by
        have := Finset.sum_pow_mul_eq_add_pow (PowerSeries.X : PowerSeries ℝ) 1
          (Finset.Ioo a (a + n + 1))
        simp only [one_pow, mul_one, Nat.card_Ioo] at this
        rw [this, add_comm]
        congr 1; omega
      rw [Finset.prod_Icc_succ_top (by omega)]
      simp only [Fintype.sum_bool, hp]
      simp
      ring
    · rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [mem_image] at hw'
      obtain ⟨⟨e, S, v⟩, -, rfl⟩ := hw'
      have := ((mem_W n (a + 1) a _ (by omega)).1 hw).1 a (by simp [glue])
      omega

lemma prodCoeff_eq (n m : ℕ) :
    prodCoeff n m = (((W 1 n).filter fun w => w.length = m).card : ℝ) := by
  rw [prodCoeff, ← gf_W n 1, map_sum, card_filter]
  push_cast
  refine sum_congr rfl fun w _ => ?_
  rw [PowerSeries.coeff_X_pow]
  simp [eq_comm]

/-! ### Words as functions -/

/-- Function version of goodness. -/
def Q {m : ℕ} (u : Fin m → ℕ) : Prop :=
  ∀ i j k : Fin m, i.1 + 1 = j.1 → j < k → u i < u j ∨ u j < u k

lemma Gp_ofFn (m : ℕ) : ∀ (u : Fin m → ℕ) (a : ℕ), Gp a (List.ofFn u) ↔
    (∀ j k : Fin m, j.1 = 0 → j < k → a < u j ∨ u j < u k) ∧ Q u := by
  induction m with
  | zero => intro u a; simp [Gp, Q]
  | succ m ih =>
    intro u a
    rw [List.ofFn_succ, Gp, ih]
    constructor
    · rintro ⟨h1, h2, h3⟩
      constructor
      · intro j k hj hk
        have hj' : j = 0 := Fin.ext hj
        subst hj'
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · right
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt hk)
          exact h1 _ (List.mem_ofFn.2 ⟨k', rfl⟩)
      · intro i j k hij hjk
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp at hij)
        obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 (show k ≠ 0 by rintro rfl; simp at hjk)
        have hjk' : j' < k' := Fin.succ_lt_succ_iff.1 hjk
        cases i using Fin.cases with
        | zero => exact h2 j' k' (by simpa using hij.symm) hjk'
        | succ i => exact h3 i j' k' (by simpa using hij) hjk'
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · by_cases h : a < u 0
        · exact Or.inl h
        · right
          intro x hx
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
          exact (h1 0 k.succ rfl (Fin.succ_pos k)).resolve_left h
      · intro j k hj hk
        exact h2 0 j.succ k.succ (by simp [hj]) (Fin.succ_lt_succ_iff.2 hk)
      · intro i j k hij hjk
        exact h2 i.succ j.succ k.succ (by simp [hij]) (Fin.succ_lt_succ_iff.2 hjk)

open Classical in
lemma card_words (n m : ℕ) : ((W 1 n).filter fun w => w.length = m).card =
    ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 n).filter Q).card := by
  symm
  refine card_bij (fun u _ => List.ofFn u) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hu
    refine mem_filter.2 ⟨(mem_W n 1 0 _ (by omega)).2 ⟨?_, ?_⟩, by simp⟩
    · intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      have := hu.1 k; omega
    · exact (Gp_ofFn m u 0).2 ⟨fun j k _ _ => Or.inl (hu.1 j).1, hu.2⟩
  · intro u _ v _ h
    exact List.ofFn_injective h
  · intro w hw
    obtain ⟨h1, rfl⟩ := mem_filter.1 hw
    obtain ⟨h2, h3⟩ := (mem_W n 1 0 _ (by omega)).1 h1
    refine ⟨fun i => w.get i, ?_, List.ofFn_get w⟩
    simp only [mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ?_, ?_⟩
    · have := h2 (w.get i) (List.get_mem w i); omega
    · have h4 : Gp 0 (List.ofFn fun i => w.get i) := by rw [List.ofFn_get]; exact h3
      exact ((Gp_ofFn _ _ 0).1 h4).2

/-! ### Standardisation -/

/-- The Fubini ranking with the same relative order as `u`. -/
def std {m : ℕ} (u : Fin m → ℕ) : Fin m → ℕ :=
  fun i => 1 + (univ.filter fun j => u j < u i).card

lemma std_lt {m : ℕ} (u : Fin m → ℕ) (i j : Fin m) : std u i < std u j ↔ u i < u j := by
  have mono : ∀ i j, u i ≤ u j → std u i ≤ std u j := fun i j h =>
    Nat.add_le_add_left (card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega) 1
  constructor
  · intro h
    by_contra h'
    have := mono j i (by omega)
    omega
  · intro h
    refine Nat.add_lt_add_left (card_lt_card ?_) 1
    rw [Finset.ssubset_iff_of_subset (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega)]
    exact ⟨i, by simp [h], by simp⟩

lemma std_congr {m : ℕ} {u v : Fin m → ℕ} (h : ∀ i j, u i < u j ↔ v i < v j) : std u = std v := by
  funext i; simp only [std, h]

lemma Q_congr {m : ℕ} {u v : Fin m → ℕ} (h : ∀ i j, u i < u j ↔ v i < v j) : Q u ↔ Q v := by
  simp only [Q, h]

lemma std_mem {m : ℕ} (u : Fin m → ℕ) (i : Fin m) : std u i ∈ Finset.Icc 1 m := by
  have : (univ.filter fun j => u j < u i).card < (univ : Finset (Fin m)).card :=
    card_lt_card (by
      rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
      exact ⟨i, mem_univ _, by simp⟩)
  simp only [card_univ, Fintype.card_fin] at this
  simp only [std, Finset.mem_Icc]; omega

lemma isFubini_iff {m : ℕ} (u : Fin m → ℕ) : IsFubini u ↔ std u = u := by
  constructor
  · intro h; funext i; exact (h.2 i).symm
  · intro h
    refine ⟨fun i => ?_, fun i => (congrFun h i).symm⟩
    have := std_mem u i
    rwa [h] at this

lemma std_std {m : ℕ} (u : Fin m → ℕ) : std (std u) = std u := std_congr (std_lt u)

lemma eq_iff_of_lt_iff {m : ℕ} {u v : Fin m → ℕ} (h : ∀ i j, u i < u j ↔ v i < v j) (i j : Fin m) :
    u i = u j ↔ v i = v j := by
  have := h i j; have := h j i; omega

lemma fibre_card {m : ℕ} (n : ℕ) (r : Fin m → ℕ) (hr : std r = r) :
    ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 n).filter fun u => std u = r).card =
      n.choose (univ.image r).card := by
  have hcard : (Finset.powersetCard (univ.image r).card (Finset.Icc 1 n)).card =
      n.choose (univ.image r).card := by simp
  rw [← hcard]
  have ord : ∀ u : Fin m → ℕ, std u = r → ∀ i j, u i < u j ↔ r i < r j := by
    rintro u rfl i j; exact (std_lt u i j).symm
  refine card_bij (fun u _ => univ.image u) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, Fintype.mem_piFinset] at hu
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact hu.1 i
    · have : univ.image r = (univ.image u).image fun v => 1 + (univ.filter fun j => u j < v).card := by
        rw [image_image, ← hu.2]; rfl
      rw [this]
      refine (card_image_of_injOn ?_).symm
      intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      have h1 := std_lt u i j
      have h2 := std_lt u j i
      have : std u i = std u j := hxy
      omega
  · intro u hu v hv huv
    simp only [mem_filter] at hu hv
    have huv : univ.image u = univ.image v := huv
    have o : ∀ i j, u i < u j ↔ v i < v j := fun i j =>
      (ord u hu.2 i j).trans (ord v hv.2 i j).symm
    -- compare by strong induction on the value
    have key : ∀ N i, u i = N → u i = v i := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro i hi
        obtain ⟨j, -, hj⟩ := mem_image.1 (huv ▸ mem_image_of_mem u (mem_univ i) :
          u i ∈ univ.image v)
        obtain ⟨k, -, hk⟩ := mem_image.1 (huv ▸ mem_image_of_mem v (mem_univ i) :
          v i ∈ univ.image u)
        rcases lt_trichotomy (u i) (v i) with h | h | h
        · -- v j = u i < v i so u j < u i, so u j = v j = u i
          have h1 : u j < u i := (o j i).2 (by omega)
          have := ih (u j) (by omega) j rfl
          omega
        · exact h
        · have h1 : u k < u i := by omega
          have h2 := ih (u k) (by omega) k rfl
          have := (o k i).1 h1
          omega
    exact funext fun i => key _ i rfl
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    let φ := ((univ.image r).orderIsoOfFin rfl).symm.trans (S.orderIsoOfFin hS.2)
    let u : Fin m → ℕ := fun i => (φ ⟨r i, mem_image_of_mem r (mem_univ i)⟩ : ℕ)
    have ou : ∀ i j, u i < u j ↔ r i < r j := by
      intro i j
      change (φ _ : ℕ) < (φ _ : ℕ) ↔ _
      rw [Subtype.coe_lt_coe, φ.lt_iff_lt]
      exact Iff.rfl
    refine ⟨u, ?_, ?_⟩
    · simp only [mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i => hS.1 (φ _).2, (std_congr ou).trans hr⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        exact (φ _).2
      · intro hx
        obtain ⟨i, -, hi⟩ := mem_image.1 (φ.symm ⟨x, hx⟩).2
        refine mem_image.2 ⟨i, mem_univ _, ?_⟩
        have : (⟨r i, mem_image_of_mem r (mem_univ i)⟩ : univ.image r) = φ.symm ⟨x, hx⟩ :=
          Subtype.ext hi
        change (φ _ : ℕ) = x
        rw [this, OrderIso.apply_symm_apply]

open Classical in
/-- Good Fubini rankings of length `m`. -/
noncomputable def R (m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.Icc 1 m).filter fun r => std r = r ∧ Q r

lemma mem_R {m : ℕ} (r : Fin m → ℕ) : r ∈ R m ↔ std r = r ∧ Q r := by
  simp only [R, mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  intro h i
  have := std_mem r i
  rwa [h.1] at this

lemma prodCoeff_eq_sum (n m : ℕ) :
    prodCoeff n m = ∑ r ∈ R m, (n.choose (univ.image r).card : ℝ) := by
  classical
  rw [prodCoeff_eq, card_words, card_eq_sum_card_fiberwise (f := std) (t := R m)]
  · push_cast
    refine sum_congr rfl fun r hr => ?_
    rw [mem_R] at hr
    rw [← fibre_card n r hr.1, filter_filter]
    congr 2
    ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_, h3⟩
      have := hr.2
      rw [← h3] at this
      exact (Q_congr (std_lt u)).1 this
  · intro u hu
    have hu := (mem_filter.1 (mem_coe.1 hu)).2
    exact mem_coe.2 ((mem_R _).2 ⟨std_std u, (Q_congr (std_lt u)).2 hu⟩)

lemma hasSum_choose_half (k : ℕ) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * (n.choose k : ℝ)) 1 := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k (r := 1 / 2) (by norm_num)
  have h2 := h.mul_left ((1 / 2 : ℝ) ^ (k + 1))
  have e : (1 / 2 : ℝ) ^ (k + 1) * (1 / (1 - 1 / 2) ^ (k + 1)) = 1 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_one_div, div_self (by positivity)]
  rw [e] at h2
  rw [← hasSum_nat_add_iff' k]
  have z : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) * (i.choose k : ℝ) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  rw [z, sub_zero]
  have e2 : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + k + 1) * ((n + k).choose k : ℝ)) =
      fun n : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (((n + k).choose k : ℝ) * (1 / 2) ^ n) := by
    funext n; ring
  rw [e2]
  exact h2

lemma hasSum_R (m : ℕ) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * prodCoeff n m) ((R m).card : ℝ) := by
  have h : HasSum (fun n : ℕ => ∑ r ∈ R m, (1 / 2 : ℝ) ^ (n + 1) *
      (n.choose (univ.image r).card : ℝ)) (∑ _r ∈ R m, (1 : ℝ)) := by
    apply hasSum_sum
    intro r _
    exact hasSum_choose_half (univ.image r).card
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  have e : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * prodCoeff n m) =
      fun n : ℕ => ∑ r ∈ R m, (1 / 2 : ℝ) ^ (n + 1) * (n.choose (univ.image r).card : ℝ) := by
    funext n
    rw [prodCoeff_eq_sum, mul_sum]
  rw [e]
  exact h

/-! ### Removing the leading 1 -/

lemma flattened_iff {m : ℕ} (w : Fin (m + 1) → ℕ) :
    IsFlattened w ↔ (∀ i : Fin m, w 0 < w i.succ) ∧ Q (fun i : Fin m => w i.succ) := by
  have h0 : IsRunStart w 0 := fun j hj => by simp at hj
  constructor
  · intro h
    have key : ∀ i : Fin (m + 1), IsRunStart w i → ∀ N, ∀ j : Fin (m + 1), j.1 = N → i < j →
        w i < w j := by
      intro i hi N
      induction N with
      | zero => intro j hj hij; have := Fin.lt_def.1 hij; omega
      | succ N ih =>
        intro j hj hij
        by_cases hs : IsRunStart w j
        · exact h i j hij hi hs
        · simp only [IsRunStart, not_forall, not_not] at hs
          obtain ⟨k, hk, hkj⟩ := hs
          have hij' := Fin.lt_def.1 hij
          rcases Nat.lt_or_ge i.1 k.1 with h1 | h1
          · exact (ih k (by omega) (Fin.lt_def.2 h1)).trans hkj
          · have : i = k := Fin.ext (by omega)
            rw [this]; exact hkj
    refine ⟨fun i => key 0 h0 _ _ rfl (Fin.succ_pos i), ?_⟩
    intro i j k hij hjk
    by_cases hl : w i.succ < w j.succ
    · exact Or.inl hl
    · right
      refine key j.succ ?_ _ _ rfl (Fin.succ_lt_succ_iff.2 hjk)
      intro l hle
      have : l = i.succ := Fin.ext (by simp at hle ⊢; omega)
      rw [this]; exact hl
  · rintro ⟨h1, h2⟩ i j hij hi _
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp at hij)
    cases i using Fin.cases with
    | zero => exact h1 j'
    | succ i =>
      have hij' : i < j' := Fin.succ_lt_succ_iff.1 hij
      by_cases hi0 : i.1 = 0
      · exact absurd (h1 i) (hi 0 (by simp [hi0]))
      · have hlt := i.2
        refine (h2 ⟨i.1 - 1, by omega⟩ i j' (by simp; omega) hij').resolve_left ?_
        exact hi (Fin.succ ⟨i.1 - 1, by omega⟩) (by simp; omega)

lemma s_succ (m : ℕ) : s (m + 1) = (R m).card := by
  rw [s, ← Set.ncard_coe_finset]
  symm
  have hstd : ∀ (r : Fin m → ℕ), std (Fin.cons 1 (fun i => r i + 1) : Fin (m + 1) → ℕ) 0 = 1 ∨
      ∃ i, r i = 0 := by
    intro r
    by_cases h : ∃ i, r i = 0
    · exact Or.inr h
    · left
      simp [std, Fin.forall_fin_succ, filter_eq_empty_iff]
  have hstd' : ∀ (r : Fin m → ℕ) (i : Fin m), 1 ≤ r i →
      std (Fin.cons 1 (fun i => r i + 1) : Fin (m + 1) → ℕ) i.succ = std r i + 1 := by
    intro r i hi
    simp only [std, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Nat.add_lt_add_iff_right]
    rw [ite_eq_left (by omega)]; ring
  refine Set.ncard_congr (fun r _ => (Fin.cons 1 (fun i => r i + 1) : Fin (m + 1) → ℕ)) ?_ ?_ ?_
  · intro r hr
    obtain ⟨h1, h2⟩ := (mem_R r).1 hr
    have pos : ∀ i, 1 ≤ r i := fun i => by
      have := std_mem r i; rw [h1] at this; exact (Finset.mem_Icc.1 this).1
    refine ⟨(isFubini_iff _).2 ?_, (flattened_iff _).2 ⟨fun i => ?_, ?_⟩⟩
    · funext i
      cases i using Fin.cases with
      | zero =>
        rcases hstd r with h | ⟨i, hi⟩
        · exact h
        · have := pos i; omega
      | succ i => rw [hstd' r i (pos i), h1]; simp
    · have := pos i; simp; omega
    · refine (Q_congr ?_).1 h2
      intro i j; simp
  · intro r r' _ _ h
    funext i
    have := congrFun h i.succ
    simpa using this
  · rintro w ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := (flattened_iff w).1 h2
    have h5 := (isFubini_iff w).1 h1
    have w0 : w 0 = 1 := by
      rw [← congrFun h5 0]
      have : (univ.filter fun j => w j < w 0) = ∅ := by
        rw [filter_eq_empty_iff]
        intro j _
        cases j using Fin.cases with
        | zero => simp
        | succ j => have := h3 j; omega
      simp only [std, this, card_empty]
    have he : (Fin.cons 1 (fun i : Fin m => (w i.succ - 1) + 1) : Fin (m + 1) → ℕ) = w := by
      funext i
      cases i using Fin.cases with
      | zero => simp [w0]
      | succ i => have := h3 i; simp; omega
    have pos : ∀ i : Fin m, 1 ≤ w i.succ - 1 := fun i => by have := h3 i; omega
    refine ⟨fun i => w i.succ - 1, ?_, he⟩
    refine mem_coe.2 ((mem_R _).2 ⟨?_, ?_⟩)
    · funext i
      have := hstd' (fun i => w i.succ - 1) i (pos i)
      rw [he, h5] at this
      omega
    · refine (Q_congr ?_).1 h4
      intro i j
      have := pos i; have := pos j
      omega

/-- The corrected conjecture holds. -/
theorem corrected : Statement := by
  intro m
  rw [s_succ]
  exact hasSum_R m

/-- The conjecture with the indexing printed in the paper fails, at the coefficient of `x^2`. -/
theorem printed_false : ¬ PrintedStatement := by
  intro h
  have h1 : (s 2 : ℝ) = s 3 := (h 2).unique (corrected 2)
  have h2 : s 2 = s 3 := by exact_mod_cast h1
  rw [s_succ 1, s_succ 2] at h2
  have a1 : (R 1).card ≤ 1 := by
    refine card_le_one.2 fun u hu v hv => ?_
    have e1 := ((mem_R u).1 hu).1
    have e2 := ((mem_R v).1 hv).1
    rw [← e1, ← e2]
    funext i
    have e : ∀ j : Fin 1, j = i := fun j => Subsingleton.elim _ _
    simp [std, e]
  have a2 : 1 < (R 2).card := by
    refine one_lt_card.2 ⟨![1, 1], ?_, ![1, 2], ?_, ?_⟩
    · refine (mem_R _).2 ⟨by decide, ?_⟩
      intro i j k h1 h2
      have := Fin.lt_def.1 h2; have := k.2; omega
    · refine (mem_R _).2 ⟨by decide, ?_⟩
      intro i j k h1 h2
      have := Fin.lt_def.1 h2; have := k.2; omega
    · decide
  omega

/-- arXiv:2504.06466, Conjecture 4.3, with the index shift of the printed formula corrected. -/
theorem solution : Statement := corrected

end Swarm
