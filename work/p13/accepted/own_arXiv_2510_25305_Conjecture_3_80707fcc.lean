import Mathlib

namespace Swarm

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-- `F` is the edge set of a uniform `ℓ`-regular hypergraph on `[n]` (the class `U_{n,ℓ}` of the
paper): a nonempty set of `ℓ`-subsets of `[n]` such that all elements of `[n]` lie in the same
number of members of `F`. -/
structure IsUniformRegular (n ℓ : ℕ) (F : Finset (Finset (Fin n))) : Prop where
  nonempty : F.Nonempty
  card_edge : ∀ S ∈ F, #S = ℓ
  regular : ∃ d : ℕ, ∀ v : Fin n, #{S ∈ F | v ∈ S} = d

/-- The law of an infinite sequence of independent draws, each uniform on the edge set `F`. -/
noncomputable def drawMeasure {n : ℕ} (F : Finset (Finset (Fin n))) :
    Measure (ℕ → Finset (Fin n)) :=
  Measure.infinitePi fun _ => uniformOn (F : Set (Finset (Fin n)))

/-- The coverage time: the least `t` such that the first `t` drawn sets `ω 0, …, ω (t-1)`
cover `[n]` (and `∞` if this never happens). -/
noncomputable def coverTime {n : ℕ} (ω : ℕ → Finset (Fin n)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ∀ v : Fin n, ∃ i < t, v ∈ ω i), (t : ℕ∞)

/-- The expected coverage time `E[T_H]` of the hypergraph with edge set `F`. -/
noncomputable def expectedCoverTime {n : ℕ} (F : Finset (Finset (Fin n))) : ℝ≥0∞ :=
  ∫⁻ ω, ((coverTime ω : ℕ∞) : ℝ≥0∞) ∂(drawMeasure F)

/-- Conjecture 3 of Y. Grunbaum and E. Yaakobi, "General Coverage Models: Structure, Monotonicity,
and Shotgun Sequencing" (arXiv:2510.25305): for every uniform `ℓ`-regular hypergraph `H` on `[n]`,
`⌊n/ℓ⌋ * H_{⌊n/ℓ⌋} ≤ E[T_H]`, where `H_m = 1 + 1/2 + ⋯ + 1/m`. -/
def Statement : Prop :=
  ∀ (n ℓ : ℕ), 1 ≤ ℓ → ∀ F : Finset (Finset (Fin n)), IsUniformRegular n ℓ F →
    ENNReal.ofReal (((n / ℓ : ℕ) : ℝ) * ((harmonic (n / ℓ) : ℚ) : ℝ)) ≤ expectedCoverTime F

/-! ### Counting comparison -/

section Counting

variable {X Y ι : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [DecidableEq ι]

omit [Fintype X] [Fintype Y] in
lemma exists_map (A g : Finset X) (B h : Finset Y) (hg : g ⊆ A) (hh : h ⊆ B)
    (hAB : #A = #B) (hgh : #g = #h) :
    ∃ f : X → Y, Set.InjOn f A ∧ (∀ x ∈ A, f x ∈ B) ∧ ∀ y ∈ h, ∃ x ∈ g, f x = y := by
  classical
  have e1 : g ≃ h := Finset.equivOfCardEq hgh
  have e2 : (A \ g : Finset X) ≃ (B \ h : Finset Y) := Finset.equivOfCardEq (by
    rw [card_sdiff_of_subset hg, card_sdiff_of_subset hh, hAB, hgh])
  · obtain ⟨y0⟩ := ‹Nonempty Y›
    let f : X → Y := fun x => if hx : x ∈ g then (e1 ⟨x, hx⟩ : Y) else
      if hx' : x ∈ A \ g then (e2 ⟨x, hx'⟩ : Y) else y0
    have f1 : ∀ x (hx : x ∈ g), f x = e1 ⟨x, hx⟩ := fun x hx => by simp only [f, dite_eq_left hx]
    have f2 : ∀ x (hx : x ∈ A \ g), f x = e2 ⟨x, hx⟩ := fun x hx => by
      have : x ∉ g := (mem_sdiff.1 hx).2
      simp only [f, dite_eq_right this, dite_eq_left hx]
    have m1 : ∀ x (hx : x ∈ g), f x ∈ h := fun x hx => by rw [f1 x hx]; exact (e1 _).2
    have m2 : ∀ x (hx : x ∈ A \ g), f x ∈ B \ h := fun x hx => by rw [f2 x hx]; exact (e2 _).2
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxg : x ∈ g <;> by_cases hyg : y ∈ g
      · rw [f1 x hxg, f1 y hyg] at hxy
        simpa using e1.injective (Subtype.ext hxy)
      · have := m1 x hxg
        have h2 := m2 y (mem_sdiff.2 ⟨hy, hyg⟩)
        rw [hxy] at this
        exact absurd this (mem_sdiff.1 h2).2
      · have := m1 y hyg
        have h2 := m2 x (mem_sdiff.2 ⟨hx, hxg⟩)
        rw [← hxy] at this
        exact absurd this (mem_sdiff.1 h2).2
      · rw [f2 x (mem_sdiff.2 ⟨hx, hxg⟩), f2 y (mem_sdiff.2 ⟨hy, hyg⟩)] at hxy
        simpa using e2.injective (Subtype.ext hxy)
    · intro x hx
      by_cases hxg : x ∈ g
      · exact hh (m1 x hxg)
      · exact (mem_sdiff.1 (m2 x (mem_sdiff.2 ⟨hx, hxg⟩))).1
    · intro y hy
      refine ⟨e1.symm ⟨y, hy⟩, (e1.symm ⟨y, hy⟩).2, ?_⟩
      rw [f1 _ (e1.symm ⟨y, hy⟩).2]
      simp

/-- The counting comparison. `Cov` is a property of sequences of tickets such that, as long as fewer
than `m` tickets `g` are known to occur, there is a set of at most `M` further tickets one of which
must occur. -/
lemma comparison (k m M : ℕ) (Cov : (Fin k → X) → Prop) [DecidablePred Cov]
    (hE : ∀ g : Finset X, #g < m → ∃ E : Finset X, #E ≤ M ∧ Disjoint E g ∧
      ∀ z, Cov z → ∃ i, z i ∈ E)
    (C : ι → Finset Y) (hC : ∀ c, M ≤ #(C c)) (hCd : ∀ c c', c ≠ c' → Disjoint (C c) (C c')) :
    ∀ (cs : Finset ι) (A g : Finset X) (B h : Finset Y), g ⊆ A → h ⊆ B → #A = #B → #g = #h →
      #g + #cs = m → (∀ c ∈ cs, C c ⊆ B ∧ Disjoint (C c) h) →
      #{z : Fin k → X | (∀ i, z i ∈ A) ∧ (∀ x ∈ g, ∃ i, z i = x) ∧ Cov z} ≤
      #{w : Fin k → Y | (∀ i, w i ∈ B) ∧ (∀ y ∈ h, ∃ i, w i = y) ∧ ∀ c ∈ cs, ∃ i, w i ∈ C c} := by
  intro cs
  induction cs using Finset.induction_on with
  | empty =>
    intro A g B h hg hh hAB hgh _ _
    obtain ⟨f, f1, f2, f3⟩ := exists_map A g B h hg hh hAB hgh
    refine card_le_card_of_injOn (fun z i => f (z i)) ?_ ?_
    · intro z hz
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      refine ⟨fun i => f2 _ (hz.1 i), fun y hy => ?_, by simp⟩
      obtain ⟨x, hx, rfl⟩ := f3 y hy
      obtain ⟨i, rfl⟩ := hz.2.1 x hx
      exact ⟨i, rfl⟩
    · intro z hz z' hz' hzz
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hz'
      funext i
      exact f1 (hz.1 i) (hz'.1 i) (congrFun hzz i)
  | insert c cs hc ih =>
    intro A g B h hg hh hAB hgh hm hB
    rw [card_insert_of_notMem hc] at hm
    -- inner induction on the set of candidate tickets
    have inner : ∀ (E : Finset X) (D : Finset Y) (A : Finset X) (B : Finset Y), g ⊆ A → h ⊆ B →
        #A = #B → #E ≤ #D → D ⊆ C c → E ⊆ A → D ⊆ B → Disjoint E g → Disjoint D h →
        (∀ c' ∈ cs, C c' ⊆ B ∧ Disjoint (C c') h) →
        #{z : Fin k → X | (∀ i, z i ∈ A) ∧ (∀ x ∈ g, ∃ i, z i = x) ∧ Cov z ∧ ∃ i, z i ∈ E} ≤
        #{w : Fin k → Y | (∀ i, w i ∈ B) ∧ (∀ y ∈ h, ∃ i, w i = y) ∧
          (∀ c' ∈ cs, ∃ i, w i ∈ C c') ∧ ∃ i, w i ∈ D} := by
      intro E
      induction E using Finset.induction_on with
      | empty => intro D A B _ _ _ _ _ _ _ _ _ _; simp
      | insert t E ht ihE =>
        intro D A B hgA hhB hAB hED hDC hEA hDB hEg hDh hcs
        rw [card_insert_of_notMem ht] at hED
        obtain ⟨y, hy⟩ : D.Nonempty := card_pos.1 (by omega)
        have htA : t ∈ A := hEA (mem_insert_self _ _)
        have htg : t ∉ g := disjoint_left.1 hEg (mem_insert_self _ _)
        have hyB : y ∈ B := hDB hy
        have hyh : y ∉ h := disjoint_left.1 hDh hy
        have hycs : ∀ c' ∈ cs, y ∉ C c' := fun c' hc' hy' =>
          disjoint_left.1 (hCd c c' (fun e => hc (e ▸ hc'))) (hDC hy) hy'
        have h1 := ih A (insert t g) B (insert y h) (insert_subset htA hgA)
          (insert_subset hyB hhB) hAB
          (by rw [card_insert_of_notMem htg, card_insert_of_notMem hyh, hgh])
          (by rw [card_insert_of_notMem htg]; omega)
          (fun c' hc' => ⟨(hcs c' hc').1, disjoint_insert_right.2 ⟨hycs c' hc', (hcs c' hc').2⟩⟩)
        have h2 := ihE (D.erase y) (A.erase t) (B.erase y) (subset_erase.2 ⟨hgA, htg⟩)
          (subset_erase.2 ⟨hhB, hyh⟩)
          (by rw [card_erase_of_mem htA, card_erase_of_mem hyB, hAB])
          (by rw [card_erase_of_mem hy]; omega)
          ((erase_subset _ _).trans hDC)
          (subset_erase.2 ⟨(subset_insert _ _).trans hEA, ht⟩)
          (erase_subset_erase _ hDB)
          (hEg.mono_left (subset_insert _ _)) (hDh.mono_left (erase_subset _ _))
          (fun c' hc' => ⟨subset_erase.2 ⟨(hcs c' hc').1, hycs c' hc'⟩, (hcs c' hc').2⟩)
        refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
        · refine le_trans (card_le_card ?_) (card_union_le _ _)
          intro z hz
          simp only [mem_filter, mem_univ, true_and, mem_union] at hz ⊢
          obtain ⟨z1, z2, z3, i, hi⟩ := hz
          by_cases hzt : ∃ i, z i = t
          · left
            refine ⟨z1, ?_, z3⟩
            intro x hx
            rcases mem_insert.1 hx with rfl | hx
            · exact hzt
            · exact z2 x hx
          · right
            push Not at hzt
            refine ⟨fun i => mem_erase.2 ⟨hzt i, z1 i⟩, z2, z3, i, ?_⟩
            exact (mem_insert.1 hi).resolve_left (hzt i)
        · rw [← card_union_of_disjoint]
          · apply card_le_card
            intro w hw
            simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
            rcases hw with ⟨w1, w2, w3⟩ | ⟨w1, w2, w3, i, hi⟩
            · obtain ⟨i, hi⟩ := w2 y (mem_insert_self _ _)
              exact ⟨w1, fun y' hy' => w2 y' (mem_insert_of_mem hy'), w3, i, hi ▸ hy⟩
            · exact ⟨fun i => mem_of_mem_erase (w1 i), w2, w3, i, mem_of_mem_erase hi⟩
          · rw [disjoint_left]
            intro w hw hw'
            simp only [mem_filter, mem_univ, true_and] at hw hw'
            obtain ⟨i, hi⟩ := hw.2.1 y (mem_insert_self _ _)
            exact (mem_erase.1 (hw'.1 i)).1 hi
    obtain ⟨E, hEM, hEg, hEC⟩ := hE g (by omega)
    have hcB := hB c (mem_insert_self _ _)
    have := inner (E ∩ A) (C c) A B hg hh hAB
      ((card_le_card inter_subset_left).trans (hEM.trans (hC c))) subset_rfl inter_subset_right
      hcB.1 (hEg.mono_left inter_subset_left) hcB.2 (fun c' hc' => hB c' (mem_insert_of_mem hc'))
    refine le_trans (card_le_card ?_) (this.trans (card_le_card ?_))
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      obtain ⟨i, hi⟩ := hEC z hz.2.2
      exact ⟨hz.1, hz.2.1, hz.2.2, i, mem_inter.2 ⟨hi, hz.1 i⟩⟩
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      refine ⟨hw.1, hw.2.1, fun c' hc' => ?_⟩
      rcases mem_insert.1 hc' with rfl | hc'
      · exact hw.2.2.2
      · exact hw.2.2.1 c' hc'

end Counting

/-! ### The classical coupon collector -/

/-- Number of `w ∈ [m]^k` hitting `s` specified values. -/
def hits (m : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => m * hits m k 0
  | k + 1, s + 1 => (s + 1) * hits m k s + (m - (s + 1)) * hits m k (s + 1)

lemma card_hits_le (m k : ℕ) (S : Finset (Fin m)) :
    #{w : Fin k → Fin m | ∀ c ∈ S, ∃ i, w i = c} ≤ hits m k #S := by
  induction k generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp [hits]
    · have : #{w : Fin 0 → Fin m | ∀ c ∈ S, ∃ i, w i = c} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w _ h
        obtain ⟨i, _⟩ := h c hc
        exact i.elim0
      omega
  | succ k ih =>
    have h1 : #{w : Fin (k + 1) → Fin m | ∀ c ∈ S, ∃ i, w i = c} ≤
        ∑ c : Fin m, #{w : Fin k → Fin m | ∀ c' ∈ S.erase c, ∃ i, w i = c'} := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun w => ⟨w 0, fun i => w i.succ⟩) ?_ ?_
      · intro w hw
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_sigma, Set.mem_sigma_iff,
          coe_univ, Set.mem_univ] at hw ⊢
        intro c' hc'
        obtain ⟨i, hi⟩ := hw c' (mem_of_mem_erase hc')
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact absurd hi.symm (ne_of_mem_erase hc')
        · exact ⟨j, hi⟩
      · intro w _ w' _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact h.1
        · exact congrFun h.2 j
    refine h1.trans ((sum_le_sum fun c _ => ih (S.erase c)).trans ?_)
    rw [← sum_add_sum_compl S]
    have e1 : ∑ c ∈ S, hits m k #(S.erase c) = #S * hits m k (#S - 1) := by
      rw [sum_congr rfl (fun c hc => by rw [card_erase_of_mem hc]), sum_const, smul_eq_mul]
    have e2 : ∑ c ∈ Sᶜ, hits m k #(S.erase c) = (m - #S) * hits m k #S := by
      rw [sum_congr rfl (fun c hc => by rw [erase_eq_of_notMem (mem_compl.1 hc)]), sum_const,
        smul_eq_mul, card_compl, Fintype.card_fin]
    rw [e1, e2]
    rcases h : #S with _ | s
    · simp [hits]
    · simp [hits]

/-- Probability that `k` classical draws miss one of `s` specified coupons out of `m`. -/
noncomputable def miss (m k s : ℕ) : ℝ := 1 - (hits m k s : ℝ) / (m : ℝ) ^ k

lemma miss_zero_right {m : ℕ} (hm : 0 < m) (k : ℕ) : miss m k 0 = 0 := by
  have : hits m k 0 = m ^ k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [hits, ih, pow_succ, mul_comm]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [miss, this]
  push_cast
  rw [div_self (pow_ne_zero _ hm'), sub_self]

lemma miss_succ {m s : ℕ} (hs : s + 1 ≤ m) (k : ℕ) :
    miss m (k + 1) (s + 1) =
      ((s + 1 : ℝ) / m) * miss m k s + (1 - (s + 1 : ℝ) / m) * miss m k (s + 1) := by
  have hm' : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  simp only [miss, hits]
  push_cast [Nat.cast_sub hs]
  field_simp
  ring

lemma miss_nonneg {m : ℕ} (hm : 0 < m) (k : ℕ) : ∀ s ≤ m, 0 ≤ miss m k s := by
  induction k with
  | zero =>
    intro s _
    rcases s with _ | s <;> simp [miss, hits]
  | succ k ih =>
    intro s hs
    rcases s with _ | s
    · rw [miss_zero_right hm]
    · rw [miss_succ hs]
      have h1 := ih s (by omega)
      have h2 := ih (s + 1) hs
      have hm' : (0 : ℝ) < m := by positivity
      have h3 : (s + 1 : ℝ) / m ≤ 1 := by
        rw [div_le_one hm']
        exact_mod_cast hs
      have h4 : (0 : ℝ) ≤ 1 - (s + 1 : ℝ) / m := by linarith
      positivity

lemma harmonic_le_tsum {m : ℕ} (hm : 0 < m) : ∀ s ≤ m,
    ENNReal.ofReal ((m : ℝ) * ((harmonic s : ℚ) : ℝ)) ≤
      ∑' k, ENNReal.ofReal (miss m k s) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have ih := ih (by omega)
    set E0 := ∑' k, ENNReal.ofReal (miss m k s) with hE0
    set E1 := ∑' k, ENNReal.ofReal (miss m k (s + 1)) with hE1
    have hm' : (0 : ℝ) < m := by positivity
    set p : ℝ := (s + 1 : ℝ) / m with hp
    have hp0 : 0 < p := by positivity
    have hp1 : 0 ≤ 1 - p := by
      have : p ≤ 1 := by
        rw [hp, div_le_one hm']
        exact_mod_cast hs
      linarith
    have key : E1 = 1 + (ENNReal.ofReal p * E0 + ENNReal.ofReal (1 - p) * E1) := by
      conv_lhs => rw [hE1, tsum_eq_zero_add' CompleteLattice.summable]
      congr 1
      · simp [miss, hits]
      · rw [hE0, hE1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        refine tsum_congr fun k => ?_
        have a0 := miss_nonneg hm k s (by omega)
        have a1 := miss_nonneg hm k (s + 1) hs
        rw [miss_succ hs, ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul hp1,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    by_cases hT : E1 = ⊤
    · rw [hT]; exact le_top
    have hT0 : E0 ≠ ⊤ := by
      intro h0
      apply hT
      rw [key, h0, ENNReal.mul_top (by simpa using hp0)]
      simp
    have key' : E1.toReal = 1 + (p * E0.toReal + (1 - p) * E1.toReal) := by
      have := congrArg ENNReal.toReal key
      rwa [ENNReal.toReal_add (by simp) (by finiteness), ENNReal.toReal_add (by finiteness)
        (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le,
        ENNReal.toReal_ofReal hp1, ENNReal.toReal_one] at this
    have ih' : (m : ℝ) * ((harmonic s : ℚ) : ℝ) ≤ E0.toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hT0).1 ih
    rw [ENNReal.ofReal_le_iff_le_toReal hT]
    have e : E1.toReal = E0.toReal + 1 / p := by
      field_simp
      linarith
    have e2 : 1 / p = m * ((s : ℝ) + 1)⁻¹ := by
      rw [hp]; field_simp
    rw [e, e2, harmonic_succ]
    push_cast
    rw [mul_add]
    linarith

/-! ### The tail bound for regular hypergraphs -/

lemma cover_count {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {F : Finset (Finset (Fin n))}
    (hF : IsUniformRegular n ℓ F) (hm : 0 < n / ℓ) (k : ℕ) :
    #{z : Fin k → Finset (Fin n) | (∀ i, z i ∈ F) ∧ ∀ v, ∃ i, v ∈ z i} * (n / ℓ) ^ k ≤
      hits (n / ℓ) k (n / ℓ) * #F ^ k := by
  obtain ⟨d, hd⟩ := hF.regular
  set m := n / ℓ with hmdef
  have hmn : m * ℓ ≤ n := Nat.div_mul_le_self n ℓ
  have hN : 0 < #F := card_pos.2 hF.nonempty
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero #F := ⟨hN.ne'⟩
  -- double counting
  have hdc : n * d = #F * ℓ := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Fin n)))
      (t := F) (fun v S => v ∈ S)
    simp only [bipartiteAbove, bipartiteBelow] at h
    rw [sum_congr rfl (fun v _ => hd v)] at h
    have h' : ∑ S ∈ F, #{v : Fin n | v ∈ S} = ∑ S ∈ F, ℓ :=
      sum_congr rfl (fun S hS => by rw [filter_univ_mem, hF.card_edge S hS])
    rw [h'] at h
    simpa using h
  have hdm : d * m ≤ #F := by
    have : (d * m) * ℓ ≤ #F * ℓ := by
      rw [← hdc]
      calc d * m * ℓ = d * (m * ℓ) := by ring
        _ ≤ d * n := Nat.mul_le_mul_left _ hmn
        _ = n * d := by ring
    exact Nat.le_of_mul_le_mul_right this hℓ
  have main := comparison (X := Finset (Fin n) × Fin m) (Y := Fin m × Fin #F) (ι := Fin m)
    k m #F (fun z => (∀ i, (z i).1 ∈ F) ∧ ∀ v, ∃ i, v ∈ (z i).1) (by
      intro g hg
      have hU : #(g.biUnion fun x => if x.1 ∈ F then x.1 else ∅) ≤ #g * ℓ := by
        refine card_biUnion_le_card_mul _ _ _ fun x _ => ?_
        split_ifs with h
        · exact (hF.card_edge _ h).le
        · simp
      have hlt : #(g.biUnion fun x => if x.1 ∈ F then x.1 else ∅) < #(univ : Finset (Fin n)) := by
        rw [card_univ, Fintype.card_fin]
        exact hU.trans_lt ((Nat.mul_lt_mul_of_pos_right hg hℓ).trans_le hmn)
      obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨{S ∈ F | v ∈ S} ×ˢ univ, ?_, ?_, ?_⟩
      · rw [card_product, hd v, card_univ, Fintype.card_fin]; exact hdm
      · rw [disjoint_left]
        intro x hx hxg
        rw [mem_product, mem_filter] at hx
        exact hv (mem_biUnion.2 ⟨x, hxg, by rw [ite_eq_left hx.1.1]; exact hx.1.2⟩)
      · rintro z ⟨hz1, hz2⟩
        obtain ⟨i, hi⟩ := hz2 v
        exact ⟨i, mem_product.2 ⟨mem_filter.2 ⟨hz1 i, hi⟩, mem_univ _⟩⟩)
    (fun c => {c} ×ˢ univ) (fun c => by simp)
    (fun c c' hcc => by
      rw [disjoint_left]
      intro x hx hx'
      simp only [mem_product, mem_singleton, mem_univ, and_true] at hx hx'
      exact hcc (hx.symm.trans hx'))
    univ (F ×ˢ univ) ∅ univ ∅ (empty_subset _) (empty_subset _)
    (by simp [mul_comm]) rfl (by simp) (fun c _ => ⟨subset_univ _, disjoint_empty_right _⟩)
  have h1 : #{z : Fin k → Finset (Fin n) | (∀ i, z i ∈ F) ∧ ∀ v, ∃ i, v ∈ z i} * m ^ k ≤
      #{z : Fin k → Finset (Fin n) × Fin m | (∀ i, z i ∈ F ×ˢ (univ : Finset (Fin m))) ∧
        (∀ x ∈ (∅ : Finset (Finset (Fin n) × Fin m)), ∃ i, z i = x) ∧
        ((∀ i, (z i).1 ∈ F) ∧ ∀ v, ∃ i, v ∈ (z i).1)} := by
    have : m ^ k = #(univ : Finset (Fin k → Fin m)) := by simp
    rw [this, ← card_product]
    refine card_le_card_of_injOn (fun p i => (p.1 i, p.2 i)) ?_ ?_
    · intro p hp
      simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_product, and_true]
      exact ⟨hp.1.1, by simp, hp.1.1, hp.1.2⟩
    · intro p _ q _ h
      have h' := fun i => Prod.ext_iff.1 (congrFun h i)
      exact Prod.ext (funext fun i => (h' i).1) (funext fun i => (h' i).2)
  have h2 : #{w : Fin k → Fin m × Fin #F | (∀ i, w i ∈ (univ : Finset (Fin m × Fin #F))) ∧
        (∀ y ∈ (∅ : Finset (Fin m × Fin #F)), ∃ i, w i = y) ∧
        ∀ c ∈ (univ : Finset (Fin m)), ∃ i, w i ∈ ({c} ×ˢ univ : Finset (Fin m × Fin #F))} ≤
      #{w : Fin k → Fin m | ∀ c ∈ (univ : Finset (Fin m)), ∃ i, w i = c} * #F ^ k := by
    have : #F ^ k = #(univ : Finset (Fin k → Fin #F)) := by simp
    rw [this, ← card_product]
    refine card_le_card_of_injOn (fun w => (fun i => (w i).1, fun i => (w i).2)) ?_ ?_
    · intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_product, mem_singleton,
        and_true] at hw
      simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        coe_univ, Set.mem_univ, and_true]
      exact hw.2.2
    · intro w _ w' _ h
      rw [Prod.ext_iff] at h
      funext i
      exact Prod.ext (congrFun h.1 i) (congrFun h.2 i)
  have h3 := card_hits_le m k univ
  rw [card_univ, Fintype.card_fin] at h3
  refine h1.trans (main.trans (le_trans (le_of_eq ?_) (h2.trans (Nat.mul_le_mul_right _ h3))))
  congr!

/-! ### From counting to the product measure -/

/-- Sanity check: for a nonempty edge set the draws form a genuine probability space. -/
lemma isProbabilityMeasure_drawMeasure {n : ℕ} {F : Finset (Finset (Fin n))} (hF : F.Nonempty) :
    IsProbabilityMeasure (drawMeasure F) := by
  have : IsProbabilityMeasure (uniformOn (F : Set (Finset (Fin n)))) :=
    isProbabilityMeasure_uniformOn F.finite_toSet (by simpa using hF)
  unfold drawMeasure
  infer_instance

/-- The event that the first `k` draws cover `[n]`. -/
def covered (n k : ℕ) : Set (ℕ → Finset (Fin n)) := {ω | ∀ v : Fin n, ∃ i < k, v ∈ ω i}

lemma measurableSet_covered (n k : ℕ) : MeasurableSet (covered n k) := by
  have : covered n k = ⋂ v : Fin n, ⋃ i : ℕ, ⋃ _ : i < k, (fun ω => ω i) ⁻¹' {S | v ∈ S} := by
    ext ω; simp [covered]
  rw [this]
  exact MeasurableSet.iInter fun v => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    measurable_pi_apply i (Set.toFinite _).measurableSet

lemma measure_covered_le {n : ℕ} {F : Finset (Finset (Fin n))} (hF : F.Nonempty) (k : ℕ) :
    drawMeasure F (covered n k) ≤
      #{z : Fin k → Finset (Fin n) | (∀ i, z i ∈ F) ∧ ∀ v, ∃ i, v ∈ z i} *
        ((#F : ℝ≥0∞)⁻¹) ^ k := by
  classical
  have : IsProbabilityMeasure (uniformOn (F : Set (Finset (Fin n)))) :=
    isProbabilityMeasure_uniformOn F.finite_toSet (by simpa using hF)
  let t : (Fin k → Finset (Fin n)) → ℕ → Set (Finset (Fin n)) :=
    fun z i => if h : i < k then {z ⟨i, h⟩} else Set.univ
  have hsub : covered n k ⊆
      ⋃ z ∈ ({z | ∀ v, ∃ i, v ∈ z i} : Finset (Fin k → Finset (Fin n))),
        Set.pi (Finset.range k : Set ℕ) (t z) := by
    intro ω hω
    simp only [Set.mem_iUnion]
    refine ⟨fun i => ω i, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, fun v => ?_⟩
      obtain ⟨i, hi, hv⟩ := hω v
      exact ⟨⟨i, hi⟩, hv⟩
    · intro i hi
      have hi' : i < k := by simpa using hi
      simp [t, hi']
  have hsingle : ∀ S : Finset (Fin n), uniformOn (F : Set (Finset (Fin n))) {S} =
      if S ∈ F then (#F : ℝ≥0∞)⁻¹ else 0 := by
    intro S
    have := uniformOn_apply_finset (s := F) (t := {S})
    rw [coe_singleton] at this
    rw [this]
    split_ifs with h
    · rw [inter_singleton_of_mem h]; simp
    · rw [inter_singleton_of_notMem h]; simp
  have hcyl : ∀ z : Fin k → Finset (Fin n),
      drawMeasure F (Set.pi (Finset.range k : Set ℕ) (t z)) =
        if ∀ i, z i ∈ F then ((#F : ℝ≥0∞)⁻¹) ^ k else 0 := by
    intro z
    rw [drawMeasure, Measure.infinitePi_pi _ (fun i _ => (Set.toFinite _).measurableSet),
      Finset.prod_range]
    have : ∀ i : Fin k, uniformOn (F : Set (Finset (Fin n))) (t z i) =
        if z i ∈ F then (#F : ℝ≥0∞)⁻¹ else 0 := by
      intro i
      rw [← hsingle]
      simp [t]
    rw [prod_congr rfl (fun i _ => this i)]
    split_ifs with h
    · rw [prod_congr rfl (fun i _ => ite_eq_left (h i))]; simp
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [sum_congr rfl (fun z _ => hcyl z), ← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
  simp only [and_comm, le_refl]

lemma tail_bound {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {F : Finset (Finset (Fin n))}
    (hF : IsUniformRegular n ℓ F) (hm : 0 < n / ℓ) (k : ℕ) :
    ENNReal.ofReal (miss (n / ℓ) k (n / ℓ)) ≤ drawMeasure F (covered n k)ᶜ := by
  have : IsProbabilityMeasure (uniformOn (F : Set (Finset (Fin n)))) :=
    isProbabilityMeasure_uniformOn F.finite_toSet (by simpa using hF.nonempty)
  have : IsProbabilityMeasure (drawMeasure F) := by unfold drawMeasure; infer_instance
  rw [prob_compl_eq_one_sub (measurableSet_covered n k), miss,
    ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  refine tsub_le_tsub_left ((measure_covered_le hF.nonempty k).trans ?_) 1
  have hc := cover_count hℓ hF hm k
  have hN : (0 : ℝ) < #F := by exact_mod_cast card_pos.2 hF.nonempty
  have hm' : (0 : ℝ) < (n / ℓ : ℕ) := by exact_mod_cast hm
  have e : ((#F : ℝ≥0∞)⁻¹) ^ k = ENNReal.ofReal (((#F : ℝ)⁻¹) ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]
  rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hc

lemma tsum_le_coverTime {n : ℕ} (ω : ℕ → Finset (Fin n)) :
    ∑' k, (covered n k)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ ((coverTime ω : ℕ∞) : ℝ≥0∞) := by
  classical
  by_cases h : ∃ t, ω ∈ covered n t
  · have h1 : ((Nat.find h : ℕ) : ℕ∞) ≤ coverTime ω :=
      le_iInf₂ fun t ht => by exact_mod_cast Nat.find_min' h ht
    have h2 : ∀ k ∉ Finset.range (Nat.find h),
        (covered n k)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      apply Set.indicator_of_notMem
      rw [Set.notMem_compl_iff]
      intro v
      obtain ⟨i, hi, hv⟩ := Nat.find_spec h v
      exact ⟨i, hi.trans_le hk, hv⟩
    rw [tsum_eq_sum h2]
    calc ∑ k ∈ Finset.range (Nat.find h), (covered n k)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω
        ≤ ∑ k ∈ Finset.range (Nat.find h), (1 : ℝ≥0∞) :=
          sum_le_sum fun k _ => Set.indicator_le_self' (fun _ _ => zero_le_one) ω
      _ = (((Nat.find h : ℕ) : ℕ∞) : ℝ≥0∞) := by simp
      _ ≤ _ := by exact_mod_cast h1
  · have : coverTime ω = ⊤ := by
      rw [coverTime, iInf₂_eq_top]
      intro t ht
      exact absurd ⟨t, ht⟩ h
    rw [this]
    simp

theorem solution : Statement := by
  intro n ℓ hℓ F hF
  rcases Nat.eq_zero_or_pos (n / ℓ) with hm | hm
  · simp [hm]
  calc _ ≤ ∑' k, ENNReal.ofReal (miss (n / ℓ) k (n / ℓ)) := harmonic_le_tsum hm _ le_rfl
    _ ≤ ∑' k, drawMeasure F (covered n k)ᶜ := tsum_le_tsum (tail_bound hℓ hF hm)
    _ = ∑' k, ∫⁻ ω, (covered n k)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(drawMeasure F) := by
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator (measurableSet_covered n k).compl]
        simp
    _ = ∫⁻ ω, ∑' k, (covered n k)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(drawMeasure F) := by
        rw [lintegral_tsum]
        intro k
        exact (measurable_const.indicator (measurableSet_covered n k).compl).aemeasurable
    _ ≤ expectedCoverTime F := lintegral_mono tsum_le_coverTime

end Swarm
