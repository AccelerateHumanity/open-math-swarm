import Mathlib

namespace Swarm

open Finset

/-- The parking rule with meter `t` on a street with `n` spots (the spots `1, …, n` are represented by
`Fin n` in order, the cars `1, …, m` by `Fin m` in order of arrival).
`Parks t a p` says that, for the preference list `a`, every car `i` succeeds in parking and that it parks in
spot `p i`: when car `i` arrives, exactly the cars `j` with `i - t ≤ j < i` are still parked, and
`p i` is the first spot `≥ a i` which is not occupied by one of them. -/
def Parks {m n : ℕ} (t : ℕ) (a p : Fin m → Fin n) : Prop :=
  ∀ i : Fin m, a i ≤ p i ∧
    (∀ j : Fin m, j < i → (i : ℕ) ≤ (j : ℕ) + t → p j ≠ p i) ∧
    ∀ s : Fin n, a i ≤ s → s < p i → ∃ j : Fin m, j < i ∧ (i : ℕ) ≤ (j : ℕ) + t ∧ p j = s

/-- `a` is a `t`-metered `(m, n)`-parking function: all cars are able to park. -/
def IsMeteredParkingFunction {m n : ℕ} (t : ℕ) (a : Fin m → Fin n) : Prop :=
  ∃ p : Fin m → Fin n, Parks t a p

/-- The outcome of a preference list is unique. -/
theorem Parks.unique {m n t : ℕ} {a p q : Fin m → Fin n} (hp : Parks t a p) (hq : Parks t a q) :
    p = q := by
  have key : ∀ N : ℕ, ∀ i : Fin m, (i : ℕ) = N → p i = q i := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro i hi
      have ih' : ∀ j : Fin m, j < i → p j = q j := fun j hj => ih j (by rw [← hi]; exact hj) j rfl
      rcases lt_trichotomy (p i) (q i) with h | h | h
      · obtain ⟨j, hj, hjt, e⟩ := (hq i).2.2 (p i) (hp i).1 h
        exact absurd ((ih' j hj).trans e) ((hp i).2.1 j hj hjt)
      · exact h
      · obtain ⟨j, hj, hjt, e⟩ := (hp i).2.2 (q i) (hq i).1 h
        exact absurd ((ih' j hj).symm.trans e) ((hq i).2.1 j hj hjt)
  exact funext fun i => key i i rfl

open Classical in
/-- `luckyCount t m k n` is `a_k(n)`: the number of `t`-metered `(m, n)`-parking functions for which exactly
`k` cars are lucky, i.e. park in their preferred spot. -/
noncomputable def luckyCount (t m k n : ℕ) : ℕ :=
  #{a : Fin m → Fin n | ∃ p : Fin m → Fin n, Parks t a p ∧ #{i : Fin m | p i = a i} = k}

/-- Question 6.5 of S. Daugherty, P. E. Harris, I. Klein, M. McClinton, *Metered Parking Functions*
(arXiv:2406.12941), the claim in the affirmative: for all `t ≥ 1`, `m ≥ 2` and `1 ≤ k ≤ m - 1`,
the sequence `a_k(n)`, `n ≥ m - 1`, of numbers of `t`-metered `(m, n)`-parking functions with exactly `k`
lucky cars is given by a polynomial in `n` of degree `k`. -/
def Statement : Prop :=
  ∀ t m k : ℕ, 1 ≤ t → 2 ≤ m → 1 ≤ k → k ≤ m - 1 →
    ∃ P : Polynomial ℚ, P.natDegree = k ∧
      ∀ n : ℕ, m - 1 ≤ n → (luckyCount t m k n : ℚ) = P.eval (n : ℚ)

/-! ### Finite sets of spots up to moving their runs -/

/-- `U` and `V` have the same runs up to translation of each run and order of the runs. -/
def Rel (U V : Finset ℕ) : Prop :=
  ∃ σ τ : ℕ → ℕ, (∀ u ∈ U, σ u ∈ V ∧ τ (σ u) = u) ∧ (∀ v ∈ V, τ v ∈ U ∧ σ (τ v) = v) ∧
    (∀ u ∈ U, u + 1 ∈ U → σ (u + 1) = σ u + 1) ∧ (∀ v ∈ V, v + 1 ∈ V → τ (v + 1) = τ v + 1)

theorem Rel.symm {U V : Finset ℕ} (h : Rel U V) : Rel V U := by
  obtain ⟨σ, τ, h1, h2, h3, h4⟩ := h
  exact ⟨τ, σ, h2, h1, h4, h3⟩

/-- The left end points of the runs of `U`. -/
def starts (U : Finset ℕ) : Finset ℕ := U.filter fun u => ∀ v ∈ U, u ≠ v + 1

theorem Rel.starts_le {U V : Finset ℕ} (h : Rel U V) : #(starts U) ≤ #(starts V) := by
  obtain ⟨σ, τ, h1, h2, h3, h4⟩ := h
  apply card_le_card_of_injOn σ
  · intro u hu
    simp only [starts, coe_filter, Set.mem_ofPred_eq] at hu ⊢
    refine ⟨(h1 u hu.1).1, fun v hv e => hu.2 (τ v) (h2 v hv).1 ?_⟩
    rw [← h4 v hv (e ▸ (h1 u hu.1).1), ← e, (h1 u hu.1).2]
  · intro u hu v hv e
    simp only [starts, coe_filter, Set.mem_ofPred_eq] at hu hv
    rw [← (h1 u hu.1).2, ← (h1 v hv.1).2, e]

/-- A run of length `l`, a gap, and then a copy of `U`. -/
def glue (l : ℕ) (U : Finset ℕ) : Finset ℕ := range l ∪ U.image (· + (l + 1))

theorem mem_glue {l : ℕ} {U : Finset ℕ} {x : ℕ} :
    x ∈ glue l U ↔ x < l ∨ (l + 1 ≤ x ∧ x - (l + 1) ∈ U) := by
  simp only [glue, mem_union, mem_range, mem_image]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by simpa using hu⟩
  · rintro (h | ⟨h, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, hu, by omega⟩

theorem card_glue (l : ℕ) (U : Finset ℕ) : #(glue l U) = l + #U := by
  rw [glue, card_union_of_disjoint, card_range, card_image_of_injective _ (add_left_injective _)]
  rw [disjoint_left]
  intro x hx hy
  simp only [mem_range, mem_image] at hx hy
  obtain ⟨u, -, rfl⟩ := hy
  omega

theorem card_starts_glue {l : ℕ} (hl : 1 ≤ l) (U : Finset ℕ) :
    #(starts (glue l U)) = #(starts U) + 1 := by
  have : starts (glue l U) = insert 0 ((starts U).image (· + (l + 1))) := by
    ext x
    simp only [starts, mem_filter, mem_insert, mem_image, mem_glue]
    constructor
    · rintro ⟨h | ⟨h, hu⟩, h'⟩
      · left
        by_contra h0
        exact h' (x - 1) (Or.inl (by omega)) (by omega)
      · right
        refine ⟨x - (l + 1), ⟨hu, fun v hv e => ?_⟩, by omega⟩
        exact h' (v + (l + 1)) (Or.inr ⟨by omega, by simpa using hv⟩) (by omega)
    · rintro (rfl | ⟨u, ⟨hu, h'⟩, rfl⟩)
      · exact ⟨Or.inl (by omega), fun v _ => by omega⟩
      · refine ⟨Or.inr ⟨by omega, by simpa using hu⟩, fun v hv e => ?_⟩
        rcases hv with hv | ⟨hv, hvU⟩
        · omega
        · exact h' _ hvU (by omega)
  rw [this, card_insert_of_notMem, card_image_of_injective _ (add_left_injective _)]
  simp

theorem Rel.glue {U V : Finset ℕ} (h : Rel U V) (l : ℕ) : Rel (glue l U) (glue l V) := by
  obtain ⟨σ, τ, h1, h2, h3, h4⟩ := h
  have aux : ∀ (U V : Finset ℕ) (σ τ : ℕ → ℕ), (∀ u ∈ U, σ u ∈ V ∧ τ (σ u) = u) →
      ∀ u ∈ Swarm.glue l U, (if u < l then u else σ (u - (l + 1)) + (l + 1)) ∈ Swarm.glue l V ∧
        (if (if u < l then u else σ (u - (l + 1)) + (l + 1)) < l then
            (if u < l then u else σ (u - (l + 1)) + (l + 1))
          else τ ((if u < l then u else σ (u - (l + 1)) + (l + 1)) - (l + 1)) + (l + 1)) = u := by
    intro U V σ τ h1 u hu
    rw [mem_glue] at hu
    rcases hu with hu | ⟨hu, hU⟩
    · simp [hu, mem_glue]
    · have hn : ¬ u < l := by omega
      have hn' : ¬ σ (u - (l + 1)) + (l + 1) < l := by omega
      simp only [hn, ite_false, hn', mem_glue]
      refine ⟨Or.inr ⟨by omega, by simpa using (h1 _ hU).1⟩, ?_⟩
      rw [Nat.add_sub_cancel, (h1 _ hU).2]
      omega
  have aux2 : ∀ (U : Finset ℕ) (σ : ℕ → ℕ), (∀ u ∈ U, u + 1 ∈ U → σ (u + 1) = σ u + 1) →
      ∀ u ∈ Swarm.glue l U, u + 1 ∈ Swarm.glue l U →
        (if u + 1 < l then u + 1 else σ (u + 1 - (l + 1)) + (l + 1)) =
        (if u < l then u else σ (u - (l + 1)) + (l + 1)) + 1 := by
    intro U σ h3 u hu hu'
    rw [mem_glue] at hu hu'
    rcases hu' with hu' | ⟨hu', hU'⟩
    · rw [ite_eq_left hu', ite_eq_left (by omega)]
    · rcases hu with hu | ⟨hu, hU⟩
      · omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have e : u + 1 - (l + 1) = u - (l + 1) + 1 := by omega
        rw [e] at hU' ⊢
        rw [h3 _ hU hU']
        omega
  exact ⟨fun u => if u < l then u else σ (u - (l + 1)) + (l + 1),
    fun u => if u < l then u else τ (u - (l + 1)) + (l + 1),
    aux U V σ τ h1, aux V U τ σ h2, aux2 U σ h3, aux2 V τ h4⟩

/-- A set whose last run is `[j, N)` is equivalent to the corresponding glued set. -/
theorem rel_glue {j N : ℕ} (hj : j ≤ N) {U : Finset ℕ} (hU : U ⊆ range (j - 1)) :
    Rel (U ∪ Ico j N) (glue (N - j) U) := by
  have hU' : ∀ u ∈ U, u + 1 < j := fun u hu => by have := mem_range.1 (hU hu); omega
  refine ⟨fun u => if u < j then u + (N - j + 1) else u - j,
    fun v => if v < N - j then v + j else v - (N - j + 1), ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_union, mem_Ico] at hu
    rcases hu with hu | hu
    · have := hU' u hu
      have h1 : u < j := by omega
      have h2 : ¬ u + (N - j + 1) < N - j := by omega
      simp only [h1, ite_true, h2, ite_false, mem_glue]
      exact ⟨Or.inr ⟨by omega, by simpa using hu⟩, by omega⟩
    · have h1 : ¬ u < j := by omega
      have h2 : u - j < N - j := by omega
      simp only [h1, ite_true, h2, ite_false, mem_glue]
      exact ⟨Or.inl trivial, by omega⟩
  · intro v hv
    rw [mem_glue] at hv
    rcases hv with hv | ⟨hv, hvU⟩
    · have h2 : ¬ v + j < j := by omega
      simp only [hv, ite_true, h2, ite_false, mem_union, mem_Ico]
      exact ⟨Or.inr (by omega), by omega⟩
    · have := hU' _ hvU
      have h1 : ¬ v < N - j := by omega
      have h2 : v - (N - j + 1) < j := by omega
      simp only [h1, ite_false, h2, ite_true, mem_union]
      exact ⟨Or.inl hvU, by omega⟩
  · intro u hu hu'
    rw [mem_union, mem_Ico] at hu hu'
    dsimp only
    rcases hu with hu | hu
    · have := hU' u hu
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · intro v hv hv'
    rw [mem_glue] at hv hv'
    dsimp only
    rcases hv with hv | ⟨hv, hvU⟩
    · rcases hv' with hv' | ⟨hv', -⟩
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
      · omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- Every nonempty finite set has a last run. -/
theorem exists_last_run {U : Finset ℕ} (hU : U.Nonempty) :
    ∃ j N : ℕ, j < N ∧ ∃ V ⊆ range (j - 1), U = V ∪ Ico j N := by
  classical
  have hex : ∃ j, Ico j (U.max' hU + 1) ⊆ U :=
    ⟨U.max' hU, fun x hx => by
      rw [mem_Ico] at hx
      have : x = U.max' hU := by omega
      rw [this]; exact U.max'_mem hU⟩
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ U.max' hU := Nat.find_min' hex (fun x hx => by
      rw [mem_Ico] at hx
      have : x = U.max' hU := by omega
      rw [this]; exact U.max'_mem hU)
  have hmin : ∀ i, i + 1 = Nat.find hex → i ∉ U := by
    intro i hi hiU
    refine Nat.find_min hex (m := i) (by omega) fun x hx => ?_
    rw [mem_Ico] at hx
    rcases Nat.eq_or_lt_of_le hx.1 with h | h
    · exact h ▸ hiU
    · exact hs (mem_Ico.2 ⟨by omega, hx.2⟩)
  generalize Nat.find hex = j at *
  refine ⟨j, U.max' hU + 1, by omega, U.filter (· < j), ?_, ?_⟩
  · intro x hx
    rw [mem_filter] at hx
    rw [mem_range]
    by_contra h
    exact hmin x (by omega) hx.1
  · ext x
    rw [mem_union, mem_filter, mem_Ico]
    constructor
    · intro hx
      have := U.le_max' x hx
      by_cases h : x < j
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (by omega)
    · rintro (h | h)
      · exact h.1
      · exact hs (mem_Ico.2 h)

/-! ### The counting lemma -/

/-- Sum over the subsets of a street with `N - 1` spots. -/
def total (w : Finset ℕ → ℕ) (N : ℕ) : ℕ := ∑ U ∈ (range (N - 1)).powerset, w U

theorem total_split (w : Finset ℕ → ℕ) (N' : ℕ) : ∀ N ≤ N',
    ∑ U ∈ (range N).powerset, w (U ∪ Ico N N') =
      ∑ j ∈ range (N + 1), ∑ U ∈ (range (j - 1)).powerset, w (U ∪ Ico j N') := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hN
    rw [sum_range_succ, ← ih (by omega), range_add_one, sum_powerset_insert (by simp), add_comm]
    congr 1
    refine sum_congr rfl fun U _ => ?_
    congr 1
    ext x
    simp only [mem_union, mem_insert, mem_Ico]
    constructor
    · rintro ((h | h) | h)
      · right; omega
      · exact Or.inl h
      · right; omega
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · by_cases e : x = N
        · exact Or.inl (Or.inl e)
        · right; omega

theorem total_succ {w : Finset ℕ → ℕ} (hw : ∀ U V, Rel U V → w U = w V) (N : ℕ) :
    total w (N + 1) = total w N + ∑ i ∈ range N, total (fun U => w (glue (i + 1) U)) (N - 1 - i) := by
  have h := total_split w N N le_rfl
  simp only [Ico_self, union_empty] at h
  rw [total, Nat.add_sub_cancel, h, sum_range_succ, add_comm]
  congr 1
  · simp [total]
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    refine sum_congr rfl fun U hU => ?_
    rw [hw _ _ (rel_glue (by omega) (mem_powerset.1 hU))]
    congr 2
    omega

theorem newton (r : ℕ) : ∀ (M : ℕ) (w : Finset ℕ → ℕ), (∀ U V, Rel U V → w U = w V) →
    (∀ U, w U ≠ 0 → #U ≤ M ∧ #(starts U) ≤ r) →
    ∃ c : ℕ → ℕ, (∀ x, total w (M + x) = ∑ j ∈ range (r + 1), c j * x.choose j) ∧
      ((∃ U, w U ≠ 0 ∧ #(starts U) = r) → c r ≠ 0) := by
  induction r with
  | zero =>
    intro M w hw hs
    have h0 : ∀ U, #(starts U) = 0 → U = ∅ := by
      intro U hU
      by_contra hne
      have hne' := nonempty_iff_ne_empty.2 hne
      rw [card_eq_zero] at hU
      have : U.min' hne' ∈ starts U := by
        rw [starts, mem_filter]
        refine ⟨U.min'_mem hne', fun v hv e => ?_⟩
        have := U.min'_le v hv
        omega
      rw [hU] at this
      simp at this
    refine ⟨fun _ => w ∅, fun x => ?_, ?_⟩
    · rw [total, sum_eq_single ∅]
      · simp
      · intro U _ hU
        by_contra h
        exact hU (h0 U (Nat.le_zero.1 (hs U h).2))
      · simp
    · rintro ⟨U, hU, hU'⟩
      rwa [h0 U hU'] at hU
  | succ r ih =>
    intro M w hw hs
    have H : ∀ i : ℕ, ∃ c : ℕ → ℕ, i < M →
        (∀ x, total (fun U => w (glue (i + 1) U)) (M - 1 - i + x) =
          ∑ j ∈ range (r + 1), c j * x.choose j) ∧
        ((∃ U, w (glue (i + 1) U) ≠ 0 ∧ #(starts U) = r) → c r ≠ 0) := by
      intro i
      by_cases hi : i < M
      · obtain ⟨c, hc⟩ := ih (M - 1 - i) (fun U => w (glue (i + 1) U))
          (fun U V h => hw _ _ (h.glue _)) (fun U hU => by
            have := hs _ hU
            rw [card_glue, card_starts_glue (by omega)] at this
            omega)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose c hc using H
    have hstep : ∀ x, total w (M + (x + 1)) = total w (M + x) +
        ∑ j ∈ range (r + 1), (∑ i ∈ range M, c i j) * x.choose j := by
      intro x
      rw [← add_assoc, total_succ hw]
      congr 1
      have hsub : range M ⊆ range (M + x) := range_subset_range.2 (by omega)
      rw [← sum_subset hsub]
      · simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [← (hc i hi).1 x]
        congr 1
        omega
      · intro i _ hi
        rw [mem_range] at hi
        refine sum_eq_zero fun U _ => ?_
        by_contra h
        have := (hs _ h).1
        rw [card_glue] at this
        omega
    refine ⟨fun j => Nat.casesOn j (total w M) fun j => ∑ i ∈ range M, c i j, ?_, ?_⟩
    · intro x
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, mul_one]
      induction x with
      | zero => simp
      | succ x ihx =>
        rw [hstep, ihx]
        simp_rw [Nat.choose_succ_succ, mul_add]
        rw [sum_add_distrib]
        ring
    · rintro ⟨U, hU, hUr⟩
      have hne : U.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        simp [starts] at hUr
      obtain ⟨j, N, hjN, V, hV, rfl⟩ := exists_last_run hne
      have hrel := rel_glue hjN.le hV
      obtain ⟨i, hi⟩ : ∃ i, N - j = i + 1 := ⟨N - j - 1, by omega⟩
      rw [hi] at hrel
      rw [hw _ _ hrel] at hU
      have h1 : #(starts (glue (i + 1) V)) = r + 1 :=
        (le_antisymm hrel.starts_le hrel.symm.starts_le).symm.trans hUr
      rw [card_starts_glue (by omega)] at h1
      have hiM : i < M := by
        have := (hs _ hU).1
        rw [card_glue] at this
        omega
      have hci := (hc i hiM).2 ⟨V, hU, by omega⟩
      have := single_le_sum (f := fun i => c i r) (fun _ _ => Nat.zero_le _) (mem_range.2 hiM)
      simp only at this ⊢
      omega

/-! ### Parking on the half line -/

/-- The parking rule on the half line `ℕ`. -/
def ParksN {m : ℕ} (t : ℕ) (a p : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, a i ≤ p i ∧
    (∀ j : Fin m, j < i → (i : ℕ) ≤ (j : ℕ) + t → p j ≠ p i) ∧
    ∀ s : ℕ, a i ≤ s → s < p i → ∃ j : Fin m, j < i ∧ (i : ℕ) ≤ (j : ℕ) + t ∧ p j = s

theorem ParksN.mem {m t : ℕ} {a p : Fin m → ℕ} (h : ParksN t a p) (i : Fin m) {s : ℕ}
    (h1 : a i ≤ s) (h2 : s ≤ p i) : s ∈ univ.image p := by
  rcases Nat.eq_or_lt_of_le h2 with e | e
  · exact mem_image.2 ⟨i, mem_univ _, e.symm⟩
  · obtain ⟨j, -, -, hj⟩ := (h i).2.2 s h1 e
    exact mem_image.2 ⟨j, mem_univ _, hj⟩

open Classical in
/-- Number of preference lists with `k` lucky cars for which `U` is the set of all spots ever used. -/
noncomputable def wt (t m k : ℕ) (U : Finset ℕ) : ℕ :=
  #{q ∈ Fintype.piFinset (fun _ : Fin m => U) ×ˢ Fintype.piFinset (fun _ : Fin m => U) |
    ParksN t q.1 q.2 ∧ #{i : Fin m | q.2 i = q.1 i} = k ∧ univ.image q.2 = U}

theorem wt_le {t m k : ℕ} {U V : Finset ℕ} (h : Rel U V) : wt t m k U ≤ wt t m k V := by
  classical
  obtain ⟨σ, τ, h1, h2, h3, h4⟩ := h
  have inj : ∀ u ∈ U, ∀ v ∈ U, σ u = σ v → u = v := fun u hu v hv e => by
    rw [← (h1 u hu).2, ← (h1 v hv).2, e]
  refine card_le_card_of_injOn (fun q => (σ ∘ q.1, σ ∘ q.2)) ?_ ?_
  · rintro ⟨a, p⟩ hq
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨⟨ha, hp⟩, hP, hk, hU⟩ := hq
    refine ⟨⟨fun i => (h1 _ (ha i)).1, fun i => (h1 _ (hp i)).1⟩, ?_, ?_, ?_⟩
    · intro i
      have walk : ∀ d, a i + d ≤ p i → σ (a i + d) = σ (a i) + d := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          intro hd
          have e1 : a i + d ∈ U := hU ▸ hP.mem i (by omega) (by omega)
          have e2 : a i + d + 1 ∈ U := hU ▸ hP.mem i (by omega) (by omega)
          rw [← add_assoc, h3 _ e1 e2, ih (by omega), add_assoc]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hP i).1
      have hd' : σ (p i) = σ (a i) + d := by rw [hd]; exact walk d (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [Function.comp]; omega
      · intro j hj hjt e
        exact (hP i).2.1 j hj hjt (inj _ (hp j) _ (hp i) e)
      · intro s hs1 hs2
        simp only [Function.comp] at hs1 hs2 ⊢
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hs1
        obtain ⟨j, hj, hjt, hjs⟩ := (hP i).2.2 (a i + e) (by omega) (by omega)
        exact ⟨j, hj, hjt, by rw [hjs, walk e (by omega), he]⟩
    · rw [← hk]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, Function.comp]
      exact ⟨fun e => inj _ (hp i) _ (ha i) e, fun e => by rw [e]⟩
    · ext v
      simp only [mem_image, mem_univ, true_and, Function.comp]
      constructor
      · rintro ⟨i, rfl⟩
        exact (h1 _ (hp i)).1
      · intro hv
        have := (h2 v hv).1
        rw [← hU, mem_image] at this
        obtain ⟨i, -, hi⟩ := this
        exact ⟨i, by rw [hi, (h2 v hv).2]⟩
  · rintro ⟨a, p⟩ hq ⟨a', p'⟩ hq' e
    simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hq hq'
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨funext fun i => inj _ (hq.1.1 i) _ (hq'.1.1 i) (congrFun e.1 i),
      funext fun i => inj _ (hq.1.2 i) _ (hq'.1.2 i) (congrFun e.2 i)⟩

theorem wt_support {t m k : ℕ} {U : Finset ℕ} (h : wt t m k U ≠ 0) :
    #U ≤ m ∧ #(starts U) ≤ k := by
  classical
  obtain ⟨⟨a, p⟩, hq⟩ := card_ne_zero.1 h
  simp only [mem_filter, mem_product, Fintype.mem_piFinset] at hq
  obtain ⟨-, hP, hk, hU⟩ := hq
  constructor
  · rw [← hU]
    exact card_image_le.trans (by simp)
  · rw [← hk]
    refine (card_le_card (t := (univ.filter fun i => p i = a i).image p) ?_).trans card_image_le
    intro u hu
    rw [starts, mem_filter] at hu
    have hu1 := hu.1
    rw [← hU, mem_image] at hu1
    obtain ⟨i, -, hi⟩ := hu1
    refine mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_⟩, hi⟩
    by_contra hne
    have hlt := lt_of_le_of_ne (hP i).1 (Ne.symm hne)
    exact hu.2 (p i - 1) (hU ▸ hP.mem i (by omega) (by omega)) (by omega)

theorem ParksN.unique {m t : ℕ} {a p q : Fin m → ℕ} (hp : ParksN t a p) (hq : ParksN t a q) :
    p = q := by
  have key : ∀ N : ℕ, ∀ i : Fin m, (i : ℕ) = N → p i = q i := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro i hi
      have ih' : ∀ j : Fin m, j < i → p j = q j := fun j hj => ih j (by rw [← hi]; exact hj) j rfl
      rcases lt_trichotomy (p i) (q i) with h | h | h
      · obtain ⟨j, hj, hjt, e⟩ := (hq i).2.2 (p i) (hp i).1 h
        exact absurd ((ih' j hj).trans e) ((hp i).2.1 j hj hjt)
      · exact h
      · obtain ⟨j, hj, hjt, e⟩ := (hp i).2.2 (q i) (hq i).1 h
        exact absurd ((ih' j hj).symm.trans e) ((hq i).2.1 j hj hjt)
  exact funext fun i => key i i rfl

theorem parks_iff {m n t : ℕ} (a p : Fin m → Fin n) :
    Parks t a p ↔ ParksN t (fun i => (a i : ℕ)) (fun i => (p i : ℕ)) := by
  refine forall_congr' fun i => and_congr Iff.rfl (and_congr ?_ ?_)
  · simp only [ne_eq, Fin.ext_iff]
  · constructor
    · intro h s h1 h2
      obtain ⟨j, hj, hjt, e⟩ := h ⟨s, h2.trans (p i).2⟩ h1 h2
      exact ⟨j, hj, hjt, congrArg Fin.val e⟩
    · intro h s h1 h2
      obtain ⟨j, hj, hjt, e⟩ := h s h1 h2
      exact ⟨j, hj, hjt, Fin.ext e⟩

theorem luckyCount_eq (t m k n : ℕ) : luckyCount t m k n = total (wt t m k) (n + 1) := by
  classical
  set S : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
    {q ∈ Fintype.piFinset (fun _ : Fin m => range n) ×ˢ Fintype.piFinset (fun _ : Fin m => range n) |
      ParksN t q.1 q.2 ∧ #{i : Fin m | q.2 i = q.1 i} = k} with hS
  have h1 : #S = luckyCount t m k n := by
    refine card_bij (fun q hq => fun i => ⟨q.1 i, ?_⟩) ?_ ?_ ?_
    · simp only [hS, mem_filter, mem_product, Fintype.mem_piFinset, mem_range] at hq
      exact hq.1.1 i
    · rintro ⟨a, p⟩ hq
      simp only [hS, mem_filter, mem_product, Fintype.mem_piFinset, mem_range] at hq
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun i => ⟨p i, hq.1.2 i⟩, (parks_iff _ _).2 hq.2.1, ?_⟩
      refine Eq.trans ?_ hq.2.2
      simp only [Fin.mk.injEq]
    · rintro ⟨a, p⟩ hq ⟨a', p'⟩ hq' e
      simp only [hS, mem_filter, mem_product, Fintype.mem_piFinset, mem_range] at hq hq'
      have e' : a = a' := funext fun i => by simpa using congrFun e i
      subst e'
      rw [hq.2.1.unique hq'.2.1]
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      obtain ⟨p, hp, hk⟩ := ha
      refine ⟨(fun i => (a i : ℕ), fun i => (p i : ℕ)), ?_, rfl⟩
      simp only [hS, mem_filter, mem_product, Fintype.mem_piFinset, mem_range]
      refine ⟨⟨fun i => (a i).2, fun i => (p i).2⟩, (parks_iff _ _).1 hp, ?_⟩
      rw [← hk]
      simp only [Fin.ext_iff]
  rw [← h1, total, Nat.add_sub_cancel,
    card_eq_sum_card_fiberwise (f := fun q => univ.image q.2) (t := (range n).powerset)]
  · refine sum_congr rfl fun U hU => ?_
    rw [mem_powerset] at hU
    rw [wt]
    congr 1
    ext ⟨a, p⟩
    simp only [hS, mem_filter, mem_product, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨-, hP, hk⟩, e⟩
      refine ⟨⟨fun i => e ▸ hP.mem i le_rfl (hP i).1, fun i => e ▸ hP.mem i (hP i).1 le_rfl⟩, hP, hk, e⟩
    · rintro ⟨⟨ha, hp⟩, hP, hk, e⟩
      exact ⟨⟨⟨fun i => hU (ha i), fun i => hU (hp i)⟩, hP, hk⟩, e⟩
  · rintro ⟨a, p⟩ hq
    simp only [hS, coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hq
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact hq.1.2 i

/-- There is a configuration with `k` lucky cars and `k` runs. -/
theorem exists_config {t m k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ U, wt t m k U ≠ 0 ∧ #(starts U) = k := by
  classical
  -- car `i < k` parks at `(m+1) i`; the later cars follow car `k - 1` one by one
  let f : ℕ → ℕ := fun i => if i < k then (m + 1) * i else (m + 1) * (k - 1) + (i - (k - 1))
  have f1 : ∀ i, i < k → f i = (m + 1) * i := fun i h => ite_eq_left h
  have f2 : ∀ i, k ≤ i → f i = (m + 1) * (k - 1) + (i - (k - 1)) := fun i h => ite_eq_right (by omega)
  have fmono : ∀ i j, i < j → f i < f j := by
    intro i j hij
    by_cases hj : j < k
    · rw [f1 i (by omega), f1 j hj]
      exact Nat.mul_lt_mul_of_pos_left hij (by omega)
    · rw [f2 j (by omega)]
      by_cases hi : i < k
      · rw [f1 i hi]
        have : (m + 1) * i ≤ (m + 1) * (k - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · rw [f2 i (by omega)]
        omega
  have fsucc : ∀ i, k ≤ i → f i = f (i - 1) + 1 := by
    intro i hi
    rw [f2 i hi]
    by_cases h : i - 1 < k
    · have : i = k := by omega
      subst this
      rw [f1 _ h]; omega
    · rw [f2 _ (by omega)]; omega
  let p : Fin m → ℕ := fun i => f i
  let a : Fin m → ℕ := fun i => if (i : ℕ) < k then f i else f (i - 1)
  have hP : ParksN t a p := by
    intro i
    refine ⟨?_, fun j hj _ => (fmono j i hj).ne, ?_⟩
    · simp only [a, p]
      split_ifs with h
      · exact le_rfl
      · exact (fmono _ _ (by omega)).le
    · intro s h1 h2
      simp only [a, p] at h1 h2
      split_ifs at h1 with h
      · omega
      · have := fsucc i (by omega)
        refine ⟨⟨i - 1, by omega⟩, ?_, ?_, ?_⟩
        · rw [Fin.lt_def]; simp only; omega
        · simp only; omega
        · simp only [p]; omega
  have hL : (univ.filter fun i : Fin m => p i = a i) = univ.filter fun i : Fin m => (i : ℕ) < k := by
    ext i
    simp only [mem_filter, mem_univ, true_and, a, p]
    constructor
    · intro h
      by_contra h'
      rw [ite_eq_right h'] at h
      have := fsucc i (by omega)
      omega
    · intro h
      rw [ite_eq_left h]
  have hLc : #(univ.filter fun i : Fin m => (i : ℕ) < k) = k := by
    have : (univ.filter fun i : Fin m => (i : ℕ) < k) = univ.image (Fin.castLE hkm) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        exact ⟨⟨i, h⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.2
    rw [this, card_image_of_injective _ (Fin.castLE_injective hkm)]
    simp
  have hne : wt t m k (univ.image p) ≠ 0 := by
    apply card_ne_zero.2
    refine ⟨(a, p), ?_⟩
    simp only [mem_filter, mem_product, Fintype.mem_piFinset]
    exact ⟨⟨fun i => hP.mem i le_rfl (hP i).1, fun i => hP.mem i (hP i).1 le_rfl⟩, hP,
      by rw [hL, hLc], trivial⟩
  refine ⟨_, hne, le_antisymm (wt_support hne).2 ?_⟩
  have hsub : (range k).image f ⊆ starts (univ.image p) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hi
    rw [starts, mem_filter]
    refine ⟨mem_image.2 ⟨⟨i, by omega⟩, mem_univ _, rfl⟩, ?_⟩
    intro v hv e
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    simp only [p] at e
    have hji : (j : ℕ) < i := by
      by_contra h
      rcases Nat.eq_or_lt_of_le (not_lt.1 h) with h | h
      · rw [← h] at e; omega
      · have := fmono _ _ h; omega
    rw [f1 i hi, f1 j (by omega)] at e
    have h3 : (m + 1) * ((j : ℕ) + 1) ≤ (m + 1) * i := Nat.mul_le_mul_left _ hji
    rw [mul_add] at h3
    omega
  have hinj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · have := fmono _ _ h; omega
    · exact h
    · have := fmono _ _ h; omega
  calc k = #((range k).image f) := by rw [card_image_of_injective _ hinj, card_range]
    _ ≤ _ := card_le_card hsub

/-! ### Conclusion -/

open Polynomial in
/-- The polynomial `C(X + 1 - m, j)`. -/
noncomputable def binom (m j : ℕ) : ℚ[X] :=
  C ((j.factorial : ℚ)⁻¹) * (descPochhammer ℚ j).comp (X + C (1 - (m : ℚ)))

open Polynomial in
theorem binom_natDegree (m j : ℕ) : (binom m j).natDegree = j := by
  rw [binom, natDegree_C_mul (inv_ne_zero (by positivity)), natDegree_comp, natDegree_X_add_C,
    mul_one, descPochhammer_natDegree]

open Polynomial in
theorem binom_eval (m j x n : ℕ) (h : n + 1 = m + x) :
    (binom m j).eval (n : ℚ) = (x.choose j : ℚ) := by
  have e : (n : ℚ) + (1 - m) = (x : ℚ) := by
    have : (n : ℚ) + 1 = m + x := by exact_mod_cast h
    linarith
  rw [binom, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C, e,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

open Polynomial in
theorem solution : Statement := by
  intro t m k ht hm hk hkm
  obtain ⟨c, hc, hck⟩ := newton k m (wt t m k)
    (fun U V h => le_antisymm (wt_le h) (wt_le h.symm)) (fun U h => wt_support h)
  have hck := hck (exists_config ht hk (by omega))
  refine ⟨∑ j ∈ range (k + 1), C (c j : ℚ) * binom m j, ?_, ?_⟩
  · rw [sum_range_succ]
    have hdeg : (C (c k : ℚ) * binom m k).natDegree = k := by
      rw [natDegree_C_mul (by exact_mod_cast hck), binom_natDegree]
    have hlt : (∑ j ∈ range k, C (c j : ℚ) * binom m j).natDegree < k := by
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := k - 1) _ _ fun j hj => ?_) (by omega)
      rw [mem_range] at hj
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [binom_natDegree]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hdeg]; exact hlt), hdeg]
  · intro n hn
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show m ≤ n + 1 by omega)
    rw [luckyCount_eq, hx, hc, Polynomial.eval_finsetSum]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, binom_eval m j x n hx]

end Swarm
