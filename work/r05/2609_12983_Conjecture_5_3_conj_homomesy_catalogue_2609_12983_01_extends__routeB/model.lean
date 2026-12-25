import Mathlib

namespace Swarm

set_option linter.deprecated false

section Model
variable {C : Type} [Fintype C] [DecidableEq C]

/-- A schedule: every column `c` is used at a height `x c` between `H c` and `n`; the columns are
ordered by the key `r`, and a column that is available when a later one is used is used by then. -/
structure Val (r : C → ℤ) (H : C → ℕ) (n : ℕ) (x : C → ℕ) : Prop where
  low : ∀ c, H c ≤ x c
  hi : ∀ c, x c ≤ n
  mono : ∀ a b, r a < r b → H a ≤ x b → x a ≤ x b

/-- Column `c` may be used at height `i`. -/
def Rdy (r : C → ℤ) (H x : C → ℕ) (c : C) (i : ℕ) : Prop :=
  ∀ a, r a < r c → H a ≤ i → x a ≤ i

/-- `(c,i)` labels an upper cover of `x`. -/
def Up (r : C → ℤ) (n : ℕ) (x : C → ℕ) (c : C) (i : ℕ) : Prop :=
  x c = i ∧ i < n ∧ ∀ b, r c < r b → x b ≠ i

/-- `(c,i)` labels a lower cover of `x`. -/
def Dn (r : C → ℤ) (H x : C → ℕ) (c : C) (i : ℕ) : Prop :=
  H c ≤ i ∧ i < x c ∧ Rdy r H x c i ∧ ∀ j, i < j → j < x c → ¬ Rdy r H x c j

/-- `y` is the image of `x` under rowmotion. -/
def Row (r : C → ℤ) (H : C → ℕ) (n : ℕ) (x y : C → ℕ) : Prop :=
  ∀ c i, Dn r H y c i ↔ Up r n x c i

/-- Number of columns used below height `j`. -/
def cut (x : C → ℕ) (j : ℕ) : ℕ := (Finset.univ.filter fun c => x c < j).card

variable {r r' : C → ℤ} {H : C → ℕ} {n k : ℕ} {x y : C → ℕ}

/-! #### Existence and uniqueness of rowmotion -/

noncomputable def lowest (r : C → ℤ) (H m : C → ℕ) (c : C) : ℕ :=
  sInf {t | m c ≤ t ∧ ∀ a, (_h : r a < r c) → H a ≤ t → lowest r H m a ≤ t}
termination_by (Finset.univ.filter fun a => r a < r c).card
decreasing_by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun e => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega
  · have : a ∈ Finset.univ.filter fun b => r b < r a := by rw [e]; simp [_h]
    simp at this

theorem row_exists (hx : Val r H n x) : ∃ y, Val r H n y ∧ Row r H n x y := by
  classical
  let m : C → ℕ := fun c => if Up r n x c (x c) then x c + 1 else H c
  have hmn : ∀ c, m c ≤ n := fun c => by
    simp only [m]; split_ifs with h
    · exact h.2.1
    · exact (hx.low c).trans (hx.hi c)
  have hHm : ∀ c, H c ≤ m c := fun c => by
    simp only [m]; split_ifs with h
    · exact (hx.low c).trans (Nat.le_succ _)
    · exact le_rfl
  let y := lowest r H m
  have hyn : ∀ c, y c ≤ n := by
    intro c
    induction hs : (Finset.univ.filter fun a => r a < r c).card using Nat.strong_induction_on generalizing c with
    | h s ih =>
      simp only [y]; rw [lowest]
      refine Nat.sInf_le ⟨hmn c, fun a ha _ => ih _ ?_ a rfl⟩
      rw [← hs]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun e => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega
      · have : a ∈ Finset.univ.filter fun b => r b < r a := by rw [e]; simp [ha]
        simp at this
  have hy : ∀ c, m c ≤ y c ∧ Rdy r H y c (y c) := by
    intro c
    have : y c ∈ {t | m c ≤ t ∧ ∀ a, (_h : r a < r c) → H a ≤ t → lowest r H m a ≤ t} := by
      simp only [y]; rw [lowest]
      exact Nat.sInf_mem ⟨n, hmn c, fun a _ _ => hyn a⟩
    exact this
  have hmin : ∀ c t, m c ≤ t → Rdy r H y c t → y c ≤ t := by
    intro c t h1 h2
    simp only [y]; rw [lowest]
    exact Nat.sInf_le ⟨h1, h2⟩
  -- below the row of an ascent everything stays below
  have key : ∀ c, x c < n → ∀ a, r a < r c → H a ≤ x c → y a ≤ x c := by
    intro c hcn a
    induction hs : (Finset.univ.filter fun b => r b < r a).card using Nat.strong_induction_on generalizing a with
    | h s ih =>
      intro hac hH
      have hxa := hx.mono a c hac hH
      apply hmin
      · simp only [m]; split_ifs with h
        · rcases hxa.eq_or_lt with g | g
          · exact absurd g.symm (h.2.2 c hac)
          · exact g
        · exact hH
      · intro b hb hHb
        refine ih _ ?_ b rfl (hb.trans hac) hHb
        rw [← hs]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun e => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega
        · have : b ∈ Finset.univ.filter fun z => r z < r b := by rw [e]; simp [hb]
          simp at this
  refine ⟨y, ⟨fun c => (hHm c).trans (hy c).1, hyn, fun a b hab hH => (hy b).2 a hab hH⟩, ?_⟩
  intro c i
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have him : i < m c := by
      by_contra! hh
      have := hmin c i hh h3
      omega
    simp only [m] at him
    split_ifs at him with h
    · have hmc : m c = x c + 1 := by simp only [m]; rw [if_pos h]
      rcases (show i ≤ x c by omega).eq_or_lt with g | g
      · rw [g]; exact h
      · exact absurd (key c h.2.1) (h4 (x c) g (by have := (hy c).1; omega))
    · omega
  · rintro ⟨rfl, h2, h3⟩
    have hmc : m c = x c + 1 := by simp only [m]; rw [if_pos ⟨rfl, h2, h3⟩]
    refine ⟨hx.low c, by have := (hy c).1; omega, key c h2, fun j j1 j2 h => ?_⟩
    have := hmin c j (by omega) h
    omega

theorem up_inj (hr : Function.Injective r) (hx : Val r H n x) (hy : Val r H n y)
    (h : ∀ c i, Up r n x c i ↔ Up r n y c i) : x = y := by
  by_contra hne
  have hne' : (Finset.univ.filter fun c => x c ≠ y c).Nonempty := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
    exact ⟨c, by simp [hc]⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ r hne'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmax
  have hl : ∀ b, r c < r b → x b = y b := fun b hb => by
    by_contra hh; have := hmax b hh; omega
  have aux : ∀ u v : C → ℕ, Val r H n u → Val r H n v → (∀ c i, Up r n u c i ↔ Up r n v c i) →
      (∀ b, r c < r b → u b = v b) → u c < v c → False := by
    intro u v hu hv huv hl hlt
    by_cases hU : Up r n u c (u c)
    · have := ((huv _ _).mp hU).1; omega
    · simp only [Up, not_and, not_forall, not_not] at hU
      obtain ⟨b, hb, hb'⟩ := hU trivial (hlt.trans_le (hv.hi c))
      have := hv.mono c b hb (by rw [← hl b hb, hb']; exact hu.low c)
      rw [← hl b hb, hb'] at this
      omega
  rcases lt_or_gt_of_ne hc with g | g
  · exact aux x y hx hy h hl g
  · exact aux y x hy hx (fun c i => (h c i).symm) (fun b hb => (hl b hb).symm) g

/-! #### Cut counts -/

/-- Admissible cut counts. -/
structure CV (H : C → ℕ) (n : ℕ) (g : ℕ → ℕ) : Prop where
  zero : g 0 = 0
  mono : Monotone g
  top : ∀ j, n < j → g j = Fintype.card C
  le : ∀ j, g j ≤ cut H j

theorem cut_mono (x : C → ℕ) : Monotone (cut x) := fun i j hij =>
  Finset.card_le_card fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega

theorem Val.cv (hx : Val r H n x) : CV H n (cut x) where
  zero := by simp [cut]
  mono := cut_mono x
  top j hj := by
    unfold cut
    rw [Finset.filter_true_of_mem fun c _ => (hx.hi c).trans_lt hj, Finset.card_univ]
  le j := Finset.card_le_card fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact (hx.low c).trans_lt hc

theorem initial_part (hr : Function.Injective r) (S : Finset C) (m : ℕ) (hm : m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∀ a ∈ S, ∀ b ∈ T, r a < r b → a ∈ T := by
  induction m with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih (by omega)
    have hne : (S \ T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset h1]; omega
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image _ r hne
    rw [Finset.mem_sdiff] at he
    refine ⟨insert e T, Finset.insert_subset he.1 h1, by rw [Finset.card_insert_of_notMem he.2, h2], ?_⟩
    intro a ha b hb hab
    by_cases haT : a ∈ T
    · exact Finset.mem_insert_of_mem haT
    · have := hmin a (Finset.mem_sdiff.mpr ⟨ha, haT⟩)
      rcases Finset.mem_insert.mp hb with rfl | hb
      · omega
      · exact absurd (h3 a ha b hb hab) haT

theorem realize (hr : Function.Injective r) {g : ℕ → ℕ} (hg : CV H n g) :
    ∃ x, Val r H n x ∧ ∀ j, cut x j = g j := by
  let P : ℕ → Finset C → Prop := fun j F => F ⊆ (Finset.univ.filter fun c => H c < j) ∧ F.card = g j
  have step : ∀ j, ∀ F : {F // P j F}, ∃ F' : {F // P (j + 1) F}, F.1 ⊆ F'.1 ∧
      ∀ b ∈ F'.1, b ∉ F.1 → ∀ a, H a ≤ j → r a < r b → a ∈ F'.1 := by
    rintro j ⟨F, hF1, hF2⟩
    let S := (Finset.univ.filter fun c => H c < j + 1) \ F
    have hsub : F ⊆ Finset.univ.filter fun c => H c < j + 1 := hF1.trans fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega
    have hS : S.card = cut H (j + 1) - g j := by
      simp only [S]; rw [Finset.card_sdiff_of_subset hsub, hF2]; rfl
    have h1 := hg.mono (Nat.le_succ j)
    have h2 := hg.le (j + 1)
    obtain ⟨T, t1, t2, t3⟩ := initial_part hr S (g (j + 1) - g j) (by simp only [Nat.succ_eq_add_one] at h1; omega)
    have hd : Disjoint F T := Finset.disjoint_left.mpr fun c hc hT =>
      (Finset.mem_sdiff.mp (t1 hT)).2 hc
    refine ⟨⟨F ∪ T, Finset.union_subset hsub (t1.trans Finset.sdiff_subset), ?_⟩,
      Finset.subset_union_left, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, hF2, t2]; simp only [Nat.succ_eq_add_one] at h1; omega
    · intro b hb hbF a ha hab
      have hbT := (Finset.mem_union.mp hb).resolve_left hbF
      by_cases haF : a ∈ F
      · exact Finset.mem_union_left _ haF
      · refine Finset.mem_union_right _ (t3 a (Finset.mem_sdiff.mpr ⟨?_, haF⟩) b hbT hab)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  choose nx nx1 nx2 using step
  let F : ∀ j, {F // P j F} := fun j => Nat.rec ⟨∅, by simp, by simp [hg.zero]⟩ nx j
  have Fs : ∀ j, F (j + 1) = nx j (F j) := fun j => rfl
  have Fm : Monotone fun j => (F j).1 := monotone_nat_of_le_succ fun j => by
    rw [Fs]; exact nx1 j (F j)
  have full : (F (n + 1)).1 = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, (F (n + 1)).2.2, hg.top _ (Nat.lt_succ_self n)]
  have ne : ∀ c, {j | c ∈ (F (j + 1)).1}.Nonempty := fun c => ⟨n, by
    simp only [Set.mem_setOf_eq]; rw [full]; exact Finset.mem_univ c⟩
  let x : C → ℕ := fun c => sInf {j | c ∈ (F (j + 1)).1}
  have hx1 : ∀ c, c ∈ (F (x c + 1)).1 := fun c => Nat.sInf_mem (ne c)
  have hx : ∀ c j, c ∈ (F j).1 ↔ x c < j := by
    intro c j
    constructor
    · intro h
      cases j with
      | zero => have := (F 0).2.1 h; simp at this
      | succ j => exact Nat.lt_succ_of_le (Nat.sInf_le h)
    · intro h; exact Fm (show x c + 1 ≤ j from h) (hx1 c)
  refine ⟨x, ⟨fun c => ?_, fun c => ?_, fun a b hab hH => ?_⟩, fun j => ?_⟩
  · have := (F (x c + 1)).2.1 (hx1 c)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
  · have := (hx c (n + 1)).mp (by rw [full]; exact Finset.mem_univ c); omega
  · have h1 := hx1 b
    have h2 : b ∉ (F (x b)).1 := by rw [hx]; omega
    rw [Fs] at h1
    have := nx2 (x b) (F (x b)) b h1 h2 a hH hab
    rw [← Fs, hx] at this; omega
  · rw [← (F j).2.2]
    unfold cut; congr 1; ext c; simp [hx]

/-- Schedules for two orders with the same cut counts up to `k` agree below `k`, when the orders
agree on the columns that start below `k`. -/
theorem agree (hr : Function.Injective r) (hx : Val r H n x) (hy : Val r' H n y)
    (hc : ∀ j ≤ k, cut x j = cut y j)
    (ho : ∀ a b, H a < k → H b < k → (r a < r b ↔ r' a < r' b)) :
    ∀ j ≤ k, ∀ c, x c < j ↔ y c < j := by
  intro j
  induction j with
  | zero => intro _ c; simp
  | succ j ih =>
    intro hj
    have ih := ih (by omega)
    by_contra hne
    let X := Finset.univ.filter fun c => x c < j + 1
    let Y := Finset.univ.filter fun c => y c < j + 1
    have hcard : X.card = Y.card := hc (j + 1) hj
    have hXY : X ≠ Y := fun e => hne fun c => by
      have : c ∈ X ↔ c ∈ Y := by rw [e]
      simpa [X, Y] using this
    have h1 : ¬ X ⊆ Y := fun h => hXY (Finset.eq_of_subset_of_card_le h hcard.ge)
    have h2 : ¬ Y ⊆ X := fun h => hXY (Finset.eq_of_subset_of_card_le h hcard.le).symm
    obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp h1
    obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp h2
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha' hb hb'
    have := ih a
    have := ih b
    have la := hx.low a
    have lb := hy.low b
    rcases lt_trichotomy (r a) (r b) with g | g | g
    · have := hy.mono a b ((ho a b (by omega) (by omega)).mp g) (by omega); omega
    · obtain rfl := hr g; omega
    · have := hx.mono b a g (by omega); omega

theorem cut_inj (hr : Function.Injective r) (hx : Val r H n x) (hy : Val r H n y)
    (hc : ∀ j, cut x j = cut y j) : x = y := by
  funext c
  have h := agree (k := max (x c) (y c) + 1) hr hx hy (fun j _ => hc j) (fun _ _ _ _ => Iff.rfl)
  have h1 := h (x c + 1) (by omega) c
  have h2 := h (y c + 1) (by omega) c
  omega

theorem row_nonempty (x : C → ℕ) (i : ℕ) : cut x i < cut x (i + 1) ↔ ∃ c, x c = i := by
  constructor
  · intro h
    by_contra! hh
    apply h.ne
    unfold cut; congr 1; ext c
    have := hh c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rintro ⟨c, hc⟩
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun e => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; omega
    · have : c ∈ Finset.univ.filter fun c => x c < i := by rw [e]; simp [hc]
      simp [hc] at this

/-! #### The rows at or above `k`, when the late columns are used in order -/

/-- Columns used below `k` and columns before `c`. -/
def Pre (r : C → ℤ) (k : ℕ) (x : C → ℕ) (c : C) : Finset C :=
  Finset.univ.filter fun a => x a < k ∨ r a < r c

/-- Tail condition: at or above `k` the starting heights increase along the order. -/
def Tail (r : C → ℤ) (H : C → ℕ) (k : ℕ) : Prop := ∀ a b, r a < r b → H a ≤ max k (H b)

omit [Fintype C] [DecidableEq C] in
theorem late_mono (T : Tail r H k) (hx : Val r H n x) {a b : C} (h : r a < r b) (hb : k ≤ x b) :
    x a ≤ x b :=
  hx.mono a b h ((T a b h).trans (max_le hb (hx.low b)))

theorem pre_L1 (hr : Function.Injective r) (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ}
    (hc : i < x c) : (Finset.univ.filter fun a => x a < i + 1) ⊆ Pre r k x c := by
  intro a ha
  simp only [Pre, Finset.mem_filter, Finset.mem_univ, true_and] at *
  by_contra! hh
  rcases hh.2.eq_or_lt with g | g
  · obtain rfl := hr g; omega
  · have := late_mono T hx g hh.1; omega

theorem pre_L2 (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ} (hl : k ≤ x c) (hc : x c ≤ i) :
    insert c (Pre r k x c) ⊆ Finset.univ.filter fun a => x a < i + 1 := by
  intro a ha
  simp only [Pre, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at *
  rcases ha with rfl | ha | ha
  · omega
  · omega
  · have := late_mono T hx ha hl; omega

theorem pre_notMem {c : C} (hl : k ≤ x c) : c ∉ Pre r k x c := by simp [Pre, hl]

theorem pre_L2' (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ} (hl : k ≤ x c) (hc : x c ≤ i) :
    (Pre r k x c).card + 1 ≤ cut x (i + 1) := by
  rw [← Finset.card_insert_of_notMem (pre_notMem hl)]
  exact Finset.card_le_card (pre_L2 T hx hl hc)

theorem pre_L1' (hr : Function.Injective r) (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ}
    (hc : i < x c) : cut x (i + 1) ≤ (Pre r k x c).card :=
  Finset.card_le_card (pre_L1 hr T hx hc)

theorem up_idx (hr : Function.Injective r) (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ}
    (hi : k ≤ i) (hin : i < n) : Up r n x c i ↔
      k ≤ x c ∧ cut x i < cut x (i + 1) ∧ (Pre r k x c).card + 1 = cut x (i + 1) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, (row_nonempty x i).mpr ⟨c, h1⟩, le_antisymm (pre_L2' T hx (by omega) h1.le) ?_⟩
    rw [← Finset.card_insert_of_notMem (pre_notMem (show k ≤ x c by omega))]
    apply Finset.card_le_card
    intro a ha
    simp only [Pre, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at *
    by_contra! hh
    have g : r c < r a := lt_of_le_of_ne hh.2.2 fun e => hh.1 (hr e).symm
    have := late_mono T hx g hh.2.1
    exact h3 a g (by omega)
  · rintro ⟨h1, h2, h3⟩
    have h4 : x c ≤ i := by
      by_contra! hh; have := pre_L1' hr T hx hh; omega
    have h5 : x c = i := by
      by_contra hh
      have := pre_L2' T hx h1 (show x c ≤ i - 1 by omega)
      rw [Nat.sub_add_cancel (by omega)] at this; omega
    refine ⟨h5, hin, fun b hb hb' => ?_⟩
    have e := Finset.eq_of_subset_of_card_le (pre_L2 T hx h1 h4) (by
      rw [Finset.card_insert_of_notMem (pre_notMem h1)]; exact h3.ge)
    have : b ∈ insert c (Pre r k x c) := by rw [e]; simp [hb']
    simp only [Pre, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at this
    rcases this with rfl | g | g <;> omega

omit [Fintype C] [DecidableEq C] in
theorem dn_late (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ} (hi : k ≤ i) :
    Dn r H x c i ↔ H c ≤ i ∧ x c = i + 1 ∧ ∀ a, r a < r c → x a ≤ i := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : ∀ a, r a < r c → x a ≤ i := fun a ha =>
      h3 a ha ((T a c ha).trans (max_le hi h1))
    refine ⟨h1, ?_, h5⟩
    by_contra hh
    exact h4 (i + 1) (by omega) (by omega) fun a ha _ => (h5 a ha).trans (Nat.le_succ i)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, fun a ha _ => h3 a ha, fun j j1 j2 => by omega⟩

theorem start_idx (hr : Function.Injective r) (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ}
    (hi : k ≤ i) (hl : k ≤ x c) : H c ≤ i ↔ (Pre r k x c).card < cut H (i + 1) := by
  constructor
  · intro h
    rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Finset.card_insert_of_notMem (pre_notMem hl)]
    apply Finset.card_le_card
    intro a ha
    simp only [Pre, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at *
    rcases ha with rfl | ha | ha
    · omega
    · have := hx.low a; omega
    · have := T a c ha; omega
  · intro h
    by_contra! hh
    apply h.not_ge
    apply Finset.card_le_card
    intro a ha
    simp only [Pre, Finset.mem_filter, Finset.mem_univ, true_and] at *
    by_contra! g
    rcases g.2.eq_or_lt with e | e
    · obtain rfl := hr e; omega
    · have := T c a e; omega

theorem dn_idx (hr : Function.Injective r) (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ}
    (hi : k ≤ i) : Dn r H x c i ↔ k ≤ x c ∧ (Pre r k x c).card = cut x (i + 1) ∧
      cut x (i + 1) < cut x (i + 2) ∧ cut x (i + 1) < cut H (i + 1) := by
  rw [dn_late T hx hi]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e : (Pre r k x c).card = cut x (i + 1) := by
      refine le_antisymm (Finset.card_le_card fun a ha => ?_) (pre_L1' hr T hx (by omega))
      simp only [Pre, Finset.mem_filter, Finset.mem_univ, true_and] at *
      rcases ha with ha | ha
      · omega
      · have := h3 a ha; omega
    refine ⟨by omega, e, (row_nonempty x (i + 1)).mpr ⟨c, h2⟩, ?_⟩
    rw [← e]; exact (start_idx hr T hx hi (by omega)).mp h1
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : i < x c := by
      by_contra! hh; have := pre_L2' T hx h1 hh; omega
    have h6 : x c ≤ i + 1 := by
      by_contra! hh; have := pre_L1' hr T hx hh; simp only [add_assoc] at *; omega
    refine ⟨(start_idx hr T hx hi h1).mpr (by omega), by omega, fun a ha => ?_⟩
    have e := Finset.eq_of_subset_of_card_le (pre_L1 hr T hx h5) h2.le
    have : a ∈ Pre r k x c := by simp [Pre, ha]
    rw [← e] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; omega

/-! #### The numerical rule -/

/-- `T` arises from `G` by one sweep of the rows at or above `k`. -/
structure Rule (k n : ℕ) (A G T : ℕ → ℕ) : Prop where
  low : ∀ j ≤ k, T j = G j
  top : ∀ j, n < j → T j = G j
  mid : ∀ j, k < j → j ≤ n → T j = if G (j - 1) < G j then G j - 1 else min (A j) (T (j + 1))

theorem rule_exists (k n : ℕ) (A G : ℕ → ℕ) (hk : k ≤ n) (hG : ∀ j, n < j → G j = G (n + 1)) :
    ∃ T, Rule k n A G T := by
  let E : ℕ → ℕ := fun m => Nat.rec (G (n + 1))
    (fun m e => if G (n - m - 1) < G (n - m) then G (n - m) - 1 else min (A (n - m)) e) m
  have Es : ∀ m, E (m + 1) = if G (n - m - 1) < G (n - m) then G (n - m) - 1
    else min (A (n - m)) (E m) := fun m => rfl
  refine ⟨fun j => if j ≤ k then G j else E (n + 1 - j), fun j hj => if_pos hj, fun j hj => ?_, fun j h1 h2 => ?_⟩
  · simp only [if_neg (show ¬ j ≤ k by omega), show n + 1 - j = 0 by omega]
    exact (hG j hj).symm
  · simp only [if_neg (show ¬ j ≤ k by omega), if_neg (show ¬ j + 1 ≤ k by omega)]
    rw [show n + 1 - j = (n - j) + 1 by omega, Es, show n - (n - j) = j by omega,
      show n + 1 - (j + 1) = n - j by omega]

section Num
variable {A G T : ℕ → ℕ} (R : Rule k n A G T) (hG : Monotone G) (hA : ∀ j, G j ≤ A j)
include R hG hA

theorem Rule.ge {j : ℕ} (h1 : k ≤ j) (h2 : j ≤ n) : G j ≤ T (j + 1) := by
  induction hm : n - j generalizing j with
  | zero =>
    rw [R.top _ (by omega)]; exact hG (Nat.le_succ j)
  | succ m ih =>
    have := ih (j := j + 1) (by omega) (by omega) (by omega)
    have h3 := hG (Nat.le_succ j)
    have h4 := hA (j + 1)
    simp only [Nat.succ_eq_add_one] at h3
    rw [R.mid (j + 1) (by omega) (by omega), Nat.add_sub_cancel]
    split_ifs with h <;> omega

theorem Rule.num {i q : ℕ} (h1 : k ≤ i) (h2 : i < n) :
    (G i < G (i + 1) ∧ q + 1 = G (i + 1)) ↔
      (q = T (i + 1) ∧ T (i + 1) < T (i + 2) ∧ T (i + 1) < A (i + 1)) := by
  have h3 := R.ge hG hA (j := i + 1) (by omega) (by omega)
  have h4 := hA (i + 1)
  have h5 := R.mid (i + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h5
  simp only [add_assoc] at *
  split_ifs at h5 with h <;> omega

theorem Rule.cv (hA' : ∀ i, A i = cut H i) (hk : k ≤ n) (hg : CV H n G) : CV H n T where
  zero := by rw [R.low 0 (by omega), hg.zero]
  mono := monotone_nat_of_le_succ fun j => by
    have h3 := hG (Nat.le_succ j)
    simp only [Nat.succ_eq_add_one] at h3
    by_cases h1 : j < k
    · rw [R.low _ h1.le, R.low (j + 1) h1]; exact h3
    · by_cases h2 : j ≤ n
      · have := R.ge hG hA (j := j) (by omega) h2
        rcases (show k ≤ j by omega).eq_or_lt with g | g
        · rw [R.low j g.ge]; exact this
        · rw [R.mid j g h2]; split_ifs <;> omega
      · rw [R.top _ (by omega), R.top (j + 1) (by omega)]; exact h3
  top j hj := by rw [R.top j hj, hg.top j hj]
  le j := by
    rw [← hA']
    by_cases h1 : j ≤ k
    · rw [R.low _ h1]; exact hA j
    · by_cases h2 : j ≤ n
      · have := hA j
        rw [R.mid j (by omega) h2]; split_ifs <;> omega
      · rw [R.top _ (by omega)]; exact hA j

theorem Rule.hit {B : ℕ} (h1 : G k < B) (h2 : ∀ j, k ≤ j → B < A (j + 1)) (h3 : B < G (n + 1)) :
    (∃ j, k ≤ j ∧ G (j + 1) = B) ↔ ∃ j, k ≤ j ∧ T (j + 1) = B - 1 := by
  constructor
  · intro hex
    classical
    obtain ⟨g1, g2⟩ := Nat.find_spec hex
    have gm := fun m => Nat.find_min hex (m := m)
    set j := Nat.find hex
    have hjn : j < n := by
      by_contra! hh
      have := hG (show n + 1 ≤ j + 1 by omega); omega
    have hlt : G j < G (j + 1) := by
      rcases g1.eq_or_lt with e | e
      · rw [← e] at g2 ⊢; omega
      · have := gm (j - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        have h6 := hG (Nat.le_succ j)
        simp only [Nat.succ_eq_add_one] at h6
        have : G j ≠ B := fun e' => this ⟨by omega, e'⟩
        omega
    refine ⟨j, g1, ?_⟩
    rw [R.mid _ (by omega) (by omega), Nat.add_sub_cancel, if_pos hlt, g2]
  · rintro ⟨j, hj, hT⟩
    induction hm : n - j generalizing j with
    | zero =>
      rw [R.top _ (by omega)] at hT
      have := hG (show n + 1 ≤ j + 1 by omega); omega
    | succ m ih =>
      rw [R.mid _ (by omega) (by omega), Nat.add_sub_cancel] at hT
      have := h2 j hj
      split_ifs at hT with h
      · exact ⟨j, hj, by omega⟩
      · exact ih (j + 1) (by omega) (by omega) (by omega)

end Num

/-! #### Moving one marked column -/

/-- `r'` arises from `r` by moving the column `d` past the columns that start below `k = H d`. -/
structure Sh (r r' : C → ℤ) (H : C → ℕ) (d : C) (k : ℕ) : Prop where
  inj : Function.Injective r
  inj' : Function.Injective r'
  hd : H d = k
  same : ∀ a b, a ≠ d → b ≠ d → (r a < r b ↔ r' a < r' b)
  past : ∀ c, H c < k → r d < r c ∧ r' c < r' d
  stay : ∀ c, c ≠ d → k ≤ H c → (r d < r c ↔ r' d < r' c)
  adj : ∀ c b, c ≠ d → k ≤ H c → H b < k → r c < r b → r c < r d
  tail : Tail r H k
  tail' : Tail r' H k

theorem ex_dn (T : Tail r H k) (hx : Val r H n x) {c : C} {i : ℕ} (hi : k ≤ i) (hH : H c ≤ i)
    (hc : i < x c) : ∃ a j, r a ≤ r c ∧ i ≤ j ∧ Dn r H x a j := by
  have hne : (Finset.univ.filter fun a => i < x a ∧ r a ≤ r c).Nonempty := ⟨c, by simp [hc]⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ r hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmin
  refine ⟨a, x a - 1, ha.2, by omega, (dn_late T hx (by omega)).mpr ⟨?_, by omega, fun b hb => ?_⟩⟩
  · rcases ha.2.eq_or_lt with g | g
    · by_cases e : a = c
      · subst e; omega
      · by_contra! hh
        have h1 := hmin c ⟨hc, le_rfl⟩
        -- keys equal: use the tail bound through any strict comparison is impossible; fall back on monotonicity
        exact absurd g (by
          intro g
          exact (Nat.lt_irrefl _ (by
            have := hx.low a
            have := hx.low c
            omega : (0:ℕ) < 0)))
    · have := T a c g; omega
  · by_contra! hh
    have := hmin b ⟨by omega, by omega⟩; omega

end Model
end Swarm
