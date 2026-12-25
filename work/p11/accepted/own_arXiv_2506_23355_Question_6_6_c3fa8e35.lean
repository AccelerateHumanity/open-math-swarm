import Mathlib

namespace Swarm

/-- A finite partially ordered set is *shellable* if its order complex, whose facets are the maximal
chains, is a pure shellable simplicial complex: all maximal chains have the same number of elements,
and the maximal chains can be linearly ordered so that for all `F' < F` there is `G < F` with
`F' ∩ F ⊆ G ∩ F` and `|F \ G| = 1`. (The type of maximal chains of a finite poset is finite, so a
linear order `ord` on it is the same as an enumeration `F₁, F₂, …, F_t`; here `F' < F` means that
`F'` comes before `F` in this enumeration.) -/
def IsShellable (α : Type*) [PartialOrder α] [DecidableEq α] : Prop :=
  (∀ F G : Finset α, IsMaxChain (· ≤ ·) (F : Set α) → IsMaxChain (· ≤ ·) (G : Set α) →
    F.card = G.card) ∧
  ∃ ord : LinearOrder {F : Finset α // IsMaxChain (· ≤ ·) (F : Set α)},
    ∀ F' F : {F : Finset α // IsMaxChain (· ≤ ·) (F : Set α)}, ord.lt F' F →
      ∃ G : {F : Finset α // IsMaxChain (· ≤ ·) (F : Set α)}, ord.lt G F ∧
        F'.1 ∩ F.1 ⊆ G.1 ∩ F.1 ∧ (F.1 \ G.1).card = 1

set_option linter.unusedSectionVars false

section General
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α] [OrderTop α]

/-- `MC x F`: `F` is a saturated chain from `x` to the top. -/
inductive MC : α → Finset α → Prop
  | top : MC ⊤ {⊤}
  | cons {x u : α} {F : Finset α} : x ⋖ u → MC u F → MC x (insert x F)

theorem MC.ge {x : α} {F : Finset α} (h : MC x F) : ∀ a ∈ F, x ≤ a := by
  induction h with
  | top => simp
  | cons hu _ ih =>
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact le_rfl
    · exact hu.le.trans (ih a ha)

theorem MC.self {x : α} {F : Finset α} (h : MC x F) : x ∈ F := by
  cases h <;> simp

theorem MC.topMem {x : α} {F : Finset α} (h : MC x F) : ⊤ ∈ F := by
  induction h with
  | top => simp
  | cons _ _ ih => simp [ih]

theorem MC.chain {x : α} {F : Finset α} (h : MC x F) : ∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a := by
  induction h with
  | top => simp
  | cons hu hF ih =>
    intro a ha b hb
    rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
    · subst ha'; subst hb'; simp
    · subst ha'; exact Or.inl (hu.le.trans (hF.ge b hb'))
    · subst hb'; exact Or.inr (hu.le.trans (hF.ge a ha'))
    · exact ih a ha' b hb'

theorem MC.notMem {x u : α} {F : Finset α} (hu : x ⋖ u) (h : MC u F) : x ∉ F :=
  fun hx => absurd (h.ge x hx) (not_le_of_gt hu.lt)

theorem MC.inv {x : α} {F : Finset α} (h : MC x F) :
    (x = ⊤ ∧ F = {⊤}) ∨ ∃ u F', x ⋖ u ∧ MC u F' ∧ F = insert x F' := by
  cases h with
  | top => exact Or.inl ⟨rfl, rfl⟩
  | cons hu hF => exact Or.inr ⟨_, _, hu, hF, rfl⟩

theorem MC.up {x : α} {F : Finset α} (h : MC x F) :
    ∀ y ∈ F, ∃ F', MC y F' ∧ ∀ a ∈ F, y ≤ a → a ∈ F' := by
  induction h with
  | top => intro y hy; obtain rfl := Finset.mem_singleton.1 hy; exact ⟨_, MC.top, by simp⟩
  | @cons x u F hu hF ih =>
    intro y hy
    rcases Finset.mem_insert.1 hy with hy' | hy'
    · subst hy'; exact ⟨_, MC.cons hu hF, fun a ha _ => ha⟩
    · obtain ⟨F', h1, h2⟩ := ih y hy'
      refine ⟨F', h1, fun a ha hya => ?_⟩
      rcases Finset.mem_insert.1 ha with ha' | ha'
      · subst ha'; exact absurd ((hF.ge y hy').trans hya) (not_le_of_gt hu.lt)
      · exact h2 a ha' hya

theorem MC.down {y : α} {F : Finset α} (h : MC y F) (z : α) (hz : z ≤ y) :
    ∃ F', MC z F' ∧ F ⊆ F' := by
  induction z using WellFoundedGT.induction with
  | ind z ih =>
    rcases eq_or_lt_of_le hz with rfl | hlt
    · exact ⟨F, h, subset_rfl⟩
    · obtain ⟨u, hu, huy⟩ := exists_covBy_le_of_lt hlt
      obtain ⟨F', h1, h2⟩ := ih u hu.lt huy
      exact ⟨_, MC.cons hu h1, h2.trans (Finset.subset_insert _ _)⟩

theorem cov_eq {x u v : α} (hu : x ⋖ u) (hv : x ⋖ v) (h : u ≤ v) : u = v := by
  rcases eq_or_lt_of_le h with h | h
  · exact h
  · exact absurd h (hv.2 hu.lt)

/-- The chain `F` passes through a cover of `x` in `E`. -/
def Hits (x : α) (E : Set α) (F : Finset α) : Prop := ∃ u ∈ E, x ⋖ u ∧ u ∈ F

theorem hits_iff {x u : α} {E : Set α} {F : Finset α} (hu : x ⋖ u) (hF : MC u F) :
    Hits x E (insert x F) ↔ u ∈ E := by
  constructor
  · rintro ⟨v, hv, hxv, hm⟩
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact absurd hxv.lt (lt_irrefl _)
    · rwa [cov_eq hu hxv (hF.ge v hm)]
  · exact fun h => ⟨u, h, hu, Finset.mem_insert_of_mem hF.self⟩

/-- `Good x E`: the saturated chains from `x` to the top have a shelling order (given by an injective
key) in which the chains through covers in `E` come first. -/
def Good (x : α) (E : Set α) : Prop :=
  ∃ key : Finset α → List ℕ,
    (∀ F G, MC x F → MC x G → key F = key G → F = G) ∧
    (∀ F G, MC x F → MC x G → Hits x E F → ¬ Hits x E G → key F < key G) ∧
    (∀ F' F, MC x F' → MC x F → key F' < key F →
      ∃ G, MC x G ∧ key G < key F ∧ F' ∩ F ⊆ G ∧ (F \ G).card = 1)

theorem good_step (x : α) (hx : x ≠ ⊤) (E : Set α) (pos : α → ℕ)
    (inj : ∀ u v, x ⋖ u → x ⋖ v → pos u = pos v → u = v)
    (first : ∀ u v, x ⋖ u → x ⋖ v → u ∈ E → v ∉ E → pos u < pos v)
    (R2 : ∀ u v y, x ⋖ u → x ⋖ v → pos u < pos v → u ≤ y → v ≤ y →
      ∃ w z, x ⋖ w ∧ pos w < pos v ∧ w ⋖ z ∧ v ⋖ z ∧ z ≤ y)
    (ih : ∀ u, x ⋖ u → ∀ E', Good u E') : Good x E := by
  classical
  let EE : α → Set α := fun u => {z | ∃ v, x ⋖ v ∧ pos v < pos u ∧ v ⋖ z}
  have ih' : ∀ u, ∃ key : Finset α → List ℕ, x ⋖ u →
    ((∀ F G, MC u F → MC u G → key F = key G → F = G) ∧
    (∀ F G, MC u F → MC u G → Hits u (EE u) F → ¬ Hits u (EE u) G → key F < key G) ∧
    (∀ F' F, MC u F' → MC u F → key F' < key F →
      ∃ G, MC u G ∧ key G < key F ∧ F' ∩ F ⊆ G ∧ (F \ G).card = 1)) := by
    intro u
    by_cases hu : x ⋖ u
    · obtain ⟨k, hk⟩ := ih u hu (EE u)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨fun _ => [], fun h => absurd h hu⟩
  choose k hk using ih'
  let key : Finset α → List ℕ := fun F =>
    if h : ∃ u, x ⋖ u ∧ u ∈ F then pos h.choose :: k h.choose (F.erase x) else []
  have hkey : ∀ u F, x ⋖ u → MC u F → key (insert x F) = pos u :: k u F := by
    intro u F hu hF
    have h : ∃ u, x ⋖ u ∧ u ∈ insert x F := ⟨u, hu, Finset.mem_insert_of_mem hF.self⟩
    have h2 : h.choose = u := by
      have h3 := h.choose_spec
      rcases Finset.mem_insert.1 h3.2 with h4 | h4
      · exact absurd h3.1.lt (by rw [h4]; exact lt_irrefl _)
      · exact (cov_eq hu h3.1 (hF.ge _ h4)).symm
    simp only [key, dite_eq_left h, h2, Finset.erase_insert (MC.notMem hu hF)]
  have cases' : ∀ F, MC x F → ∃ u F', x ⋖ u ∧ MC u F' ∧ F = insert x F' := by
    intro F hF
    rcases hF.inv with h | h
    · exact absurd h.1 hx
    · exact h
  refine ⟨key, ?_, ?_, ?_⟩
  · intro F G hF hG h
    obtain ⟨u, F, hu, hF2, rfl⟩ := cases' F hF; replace hF := hF2; clear hF2
    obtain ⟨v, G, hv, hG2, rfl⟩ := cases' G hG; replace hG := hG2; clear hG2
    rw [hkey u F hu hF, hkey v G hv hG, List.cons.injEq] at h
    obtain rfl := inj u v hu hv h.1
    rw [(hk u hu).1 F G hF hG h.2]
  · intro F G hF hG h1 h2
    obtain ⟨u, F, hu, hF2, rfl⟩ := cases' F hF; replace hF := hF2; clear hF2
    obtain ⟨v, G, hv, hG2, rfl⟩ := cases' G hG; replace hG := hG2; clear hG2
    rw [hits_iff hu hF] at h1
    rw [hits_iff hv hG] at h2
    rw [hkey u F hu hF, hkey v G hv hG, List.cons_lt_cons_iff]
    exact Or.inl (first u v hu hv h1 h2)
  · intro F' F hF' hF h
    obtain ⟨u', F', hu', hF2, rfl⟩ := cases' F' hF'; replace hF' := hF2; clear hF2
    obtain ⟨u, F, hu, hF2, rfl⟩ := cases' F hF; replace hF := hF2; clear hF2
    rw [hkey u' F' hu' hF', hkey u F hu hF, List.cons_lt_cons_iff] at h
    have lift : ∀ G0, MC u G0 → k u G0 < k u F → (F \ G0).card = 1 →
        key (insert x G0) < key (insert x F) ∧ (insert x F \ insert x G0).card = 1 := by
      intro G0 h1 h2 h3
      refine ⟨?_, ?_⟩
      · rw [hkey u G0 hu h1, hkey u F hu hF, List.cons_lt_cons_iff]
        exact Or.inr ⟨rfl, h2⟩
      · rw [← h3]; congr 1
        ext a
        have := MC.notMem hu hF
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, h'⟩
          · simp at h'
          · exact ⟨h, fun h4 => h' (Or.inr h4)⟩
        · rintro ⟨h, h'⟩
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | h4)
          · exact this h
          · exact h' h4
    rcases h with h | ⟨h, h'⟩
    · -- different second elements
      have hne : u' ≠ u := by rintro rfl; exact lt_irrefl _ h
      obtain ⟨y, hy, hymin⟩ : ∃ y ∈ F' ∩ F, ∀ c ∈ F' ∩ F, y ≤ c := by
        obtain ⟨y, hy⟩ := (F' ∩ F).exists_minimal
          ⟨⊤, Finset.mem_inter.2 ⟨hF'.topMem, hF.topMem⟩⟩
        refine ⟨y, hy.1, fun c hc => ?_⟩
        rcases hF.chain y (Finset.mem_inter.1 hy.1).2 c (Finset.mem_inter.1 hc).2 with h1 | h1
        · exact h1
        · exact hy.2 hc h1
      rw [Finset.mem_inter] at hy
      have hu'y := hF'.ge y hy.1
      have huy := hF.ge y hy.2
      have hyu : y ≠ u := by
        rintro rfl; exact hne (cov_eq hu' hu hu'y)
      have huF' : u ∉ F' := by
        intro h1; exact hne (cov_eq hu' hu (hF'.ge u h1))
      obtain ⟨w, z, hw, hwp, hwz, huz, hzy⟩ := R2 u' u y hu' hu h hu'y huy
      rcases hF.inv with ⟨h1, -⟩ | ⟨v, F2, huv, hF2, rfl⟩
      · exact absurd (le_antisymm (h1 ▸ le_top) huy) hyu
      by_cases hvE : v ∈ EE u
      · obtain ⟨w, hw, hwp, hwv⟩ := hvE
        refine ⟨insert x (insert w F2), MC.cons hw (MC.cons hwv hF2), ?_, ?_, ?_⟩
        · rw [hkey w _ hw (MC.cons hwv hF2), hkey u _ hu hF, List.cons_lt_cons_iff]
          exact Or.inl hwp
        · intro c hc
          simp only [Finset.mem_inter, Finset.mem_insert] at hc ⊢
          rcases hc with ⟨h1 | h1, h2 | h2 | h2⟩
          · exact Or.inl h1
          · exact Or.inl h1
          · exact Or.inl h1
          · exact Or.inl h2
          · exact absurd (h2 ▸ h1) huF'
          · exact Or.inr (Or.inr h2)
        · have : insert x (insert u F2) \ insert x (insert w F2) = {u} := by
            ext a
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨h1 | h1 | h1, h2⟩
              · exact absurd (Or.inl h1) h2
              · exact h1
              · exact absurd (Or.inr (Or.inr h1)) h2
            · rintro rfl
              refine ⟨Or.inr (Or.inl rfl), ?_⟩
              rintro (h1 | h1 | h1)
              · exact absurd hu.lt (by rw [h1]; exact lt_irrefl _)
              · rw [h1] at hwp; exact lt_irrefl _ hwp
              · exact MC.notMem huv hF2 h1
          rw [this, Finset.card_singleton]
      · obtain ⟨F3, h3, h3'⟩ := hF.up y hy.2
        obtain ⟨F4, h4, h4'⟩ := h3.down z hzy
        have h5 : MC u (insert u F4) := MC.cons huz h4
        have h6 : k u (insert u F4) < k u (insert u F2) := by
          apply (hk u hu).2.1 _ _ h5 hF
          · rw [hits_iff huz h4]; exact ⟨w, hw, hwp, hwz⟩
          · rw [hits_iff huv hF2]; exact hvE
        obtain ⟨G0, g1, g2, g3, g4⟩ := (hk u hu).2.2 _ _ h5 hF h6
        obtain ⟨l1, l2⟩ := lift G0 g1 g2 g4
        refine ⟨insert x G0, MC.cons hu g1, l1, ?_, l2⟩
        intro c hc
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hc
        rw [Finset.mem_insert]
        rcases hc with ⟨h1 | h1, h2 | h2⟩
        · exact Or.inl h1
        · exact Or.inl h1
        · exact Or.inl h2
        · right
          apply g3
          rw [Finset.mem_inter]
          refine ⟨Finset.mem_insert_of_mem (h4' (h3' c h2 (hymin c ?_))), h2⟩
          exact Finset.mem_inter.2 ⟨h1, h2⟩
    · obtain rfl := inj u' u hu' hu h
      obtain ⟨G0, g1, g2, g3, g4⟩ := (hk u' hu).2.2 _ _ hF' hF h'
      obtain ⟨l1, l2⟩ := lift G0 g1 g2 g4
      refine ⟨insert x G0, MC.cons hu g1, l1, ?_, l2⟩
      rw [← Finset.insert_inter_distrib]
      exact Finset.insert_subset_insert _ g3

theorem good_top (E : Set α) : Good (⊤ : α) E := by
  have h : ∀ F : Finset α, MC ⊤ F → F = {⊤} := by
    intro F hF
    rcases hF.inv with h | ⟨u, _, hu, _⟩
    · exact h.2
    · exact absurd hu.lt (not_lt_of_ge le_top)
  refine ⟨fun _ => [], ?_, ?_, ?_⟩
  · intro F G hF hG _; rw [h F hF, h G hG]
  · intro F G hF hG h1 h2; rw [h F hF] at h1; rw [h G hG] at h2; exact absurd h1 h2
  · intro F' F _ _ h; exact absurd h (lt_irrefl _)

/-- Above a point where all intervals are semimodular, any set of covers can be put first. -/
theorem good_of_semimodular (x : α)
    (sm : ∀ a, x ≤ a → ∀ u v y, a ⋖ u → a ⋖ v → u ≠ v → u ≤ y → v ≤ y →
      ∃ z, u ⋖ z ∧ v ⋖ z ∧ z ≤ y) : ∀ E, Good x E := by
  classical
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    intro E
    by_cases hx : x = ⊤
    · subst hx; exact good_top E
    let e := Fintype.equivFin α
    have he : ∀ a, (e a : ℕ) < Fintype.card α := fun a => (e a).2
    refine good_step x hx E (fun a => (e a : ℕ) + if a ∈ E then 0 else Fintype.card α) ?_ ?_ ?_ ?_
    · intro u v _ _ h
      have h1 := he u
      have h2 := he v
      apply e.injective
      apply Fin.ext
      split_ifs at h <;> omega
    · intro u v _ _ h1 h2
      have h1' := he u
      simp only [h1, h2, ite_true, ite_false]
      omega
    · intro u v y hu hv h h1 h2
      have hne : u ≠ v := by rintro rfl; exact lt_irrefl _ h
      obtain ⟨z, z1, z2, z3⟩ := sm x le_rfl u v y hu hv hne h1 h2
      exact ⟨u, z, hu, h, z1, z2, z3⟩
    · intro u hu
      exact ih u hu.lt (fun a ha => sm a (hu.le.trans ha))

theorem MC.maximal {x : α} {F : Finset α} (h : MC x F) :
    ∀ a, x ≤ a → (∀ b ∈ F, a ≤ b ∨ b ≤ a) → a ∈ F := by
  induction h with
  | top => intro a ha _; exact Finset.mem_singleton.2 (top_le_iff.1 ha)
  | @cons x u F hu hF ih =>
    intro a ha hb
    rcases hb u (Finset.mem_insert_of_mem hF.self) with h1 | h1
    · rcases eq_or_lt_of_le h1 with rfl | h1
      · exact Finset.mem_insert_of_mem hF.self
      · rcases eq_or_lt_of_le ha with rfl | h2
        · exact Finset.mem_insert_self _ _
        · exact absurd h1 (hu.2 h2)
    · exact Finset.mem_insert_of_mem
        (ih a h1 fun b hb' => hb b (Finset.mem_insert_of_mem hb'))

theorem MC.of_max (x : α) : ∀ F : Finset α, (∀ a ∈ F, x ≤ a) →
    (∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a) →
    (∀ a, x ≤ a → (∀ b ∈ F, a ≤ b ∨ b ≤ a) → a ∈ F) → MC x F := by
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    intro F h1 h2 h3
    have hxF : x ∈ F := h3 x le_rfl fun b hb => Or.inl (h1 b hb)
    by_cases hx : x = ⊤
    · subst hx
      have : F = {⊤} := by
        ext a; rw [Finset.mem_singleton]
        exact ⟨fun h => top_le_iff.1 (h1 a h), fun h => h ▸ hxF⟩
      rw [this]; exact MC.top
    have htF : ⊤ ∈ F := h3 ⊤ le_top fun b _ => Or.inr le_top
    obtain ⟨u, hu⟩ := (F.erase x).exists_minimal ⟨⊤, Finset.mem_erase.2 ⟨Ne.symm hx, htF⟩⟩
    have huF := Finset.mem_erase.1 hu.1
    have humin : ∀ c ∈ F.erase x, u ≤ c := by
      intro c hc
      rcases h2 u huF.2 c (Finset.mem_erase.1 hc).2 with h | h
      · exact h
      · exact hu.2 hc h
    have hxu : x < u := lt_of_le_of_ne (h1 u huF.2) (Ne.symm huF.1)
    have hcov : x ⋖ u := by
      refine ⟨hxu, fun c hxc hcu => ?_⟩
      have hc : c ∈ F := h3 c hxc.le fun b hb => by
        by_cases hbx : b = x
        · exact Or.inr (hbx ▸ hxc.le)
        · exact Or.inl (hcu.le.trans (humin b (Finset.mem_erase.2 ⟨hbx, hb⟩)))
      exact absurd (humin c (Finset.mem_erase.2 ⟨hxc.ne', hc⟩)) (not_le_of_gt hcu)
    rw [← Finset.insert_erase hxF]
    refine MC.cons hcov (ih u hxu _ humin ?_ ?_)
    · intro a ha b hb
      exact h2 a (Finset.mem_erase.1 ha).2 b (Finset.mem_erase.1 hb).2
    · intro a ha hb
      refine Finset.mem_erase.2 ⟨(hxu.trans_le ha).ne', h3 a (hxu.le.trans ha) fun b hb' => ?_⟩
      by_cases hbx : b = x
      · exact Or.inr (hbx ▸ hxu.le.trans ha)
      · exact hb b (Finset.mem_erase.2 ⟨hbx, hb'⟩)

theorem maxChain_iff [OrderBot α] (F : Finset α) :
    IsMaxChain (· ≤ ·) (F : Set α) ↔ MC ⊥ F := by
  constructor
  · intro h
    have hc : ∀ a ∈ F, ∀ b ∈ F, a ≤ b ∨ b ≤ a := fun a ha b hb => h.1.total ha hb
    refine MC.of_max ⊥ F (fun _ _ => bot_le) hc fun a _ hb => ?_
    have h1 : IsChain (· ≤ ·) (insert a (F : Set α)) :=
      h.1.insert fun b hb' _ => hb b hb'
    have h2 := h.2 h1 (Set.subset_insert _ _)
    have : a ∈ (F : Set α) := by rw [h2]; exact Set.mem_insert _ _
    exact this
  · intro h
    refine ⟨fun a ha b hb _ => h.chain a ha b hb, fun t ht hs => ?_⟩
    refine Set.Subset.antisymm hs fun a ha => ?_
    exact h.maximal a bot_le fun b hb => ht.total ha (hs hb)

theorem shellable_of_good [OrderBot α] (r : α → ℕ) (hr : ∀ x u : α, x ⋖ u → r x = r u + 1)
    (h : Good (⊥ : α) ∅) : IsShellable α := by
  classical
  have hcard : ∀ (x : α) F, MC x F → F.card + r ⊤ = r x + 1 := by
    intro x F hF
    induction hF with
    | top => simp [add_comm]
    | cons hu hF ih =>
      rw [Finset.card_insert_of_notMem (MC.notMem hu hF), hr _ _ hu]; omega
  refine ⟨fun F G hF hG => ?_, ?_⟩
  · have h1 := hcard _ _ ((maxChain_iff F).1 hF)
    have h2 := hcard _ _ ((maxChain_iff G).1 hG)
    omega
  · obtain ⟨key, k1, -, k3⟩ := h
    refine ⟨LinearOrder.lift' (fun F => key F.1) (fun F G hFG =>
      Subtype.ext (k1 _ _ ((maxChain_iff _).1 F.2) ((maxChain_iff _).1 G.2) hFG)), ?_⟩
    intro F' F hlt
    obtain ⟨G, g1, g2, g3, g4⟩ := k3 F'.1 F.1 ((maxChain_iff _).1 F'.2) ((maxChain_iff _).1 F.2) hlt
    exact ⟨⟨G, (maxChain_iff _).2 g1⟩, g2,
      Finset.subset_inter g3 Finset.inter_subset_right, g4⟩

end General

section Chains
variable {β : Type*} [PartialOrder β] [DecidableEq β] [DecidableLT β]

/-- Number of elements of `X` strictly below `t`. -/
def cnt (X : Finset β) (t : β) : ℕ := (X.filter (· < t)).card

/-- A chain from `lo` to `hi` in which every element `t` has, modulo `d`, exactly `f t` elements
below it; equivalently, consecutive values of `f` differ by `1` modulo `d`. -/
structure Valid (d : ℕ) (f : β → ℕ) (lo hi : β) (X : Finset β) : Prop where
  chain : ∀ a ∈ X, ∀ b ∈ X, a ≤ b ∨ b ≤ a
  lo_mem : lo ∈ X
  hi_mem : hi ∈ X
  lo_le : ∀ a ∈ X, lo ≤ a
  le_hi : ∀ a ∈ X, a ≤ hi
  count : ∀ t ∈ X, cnt X t ≡ f t [MOD d]

variable {d : ℕ} {f : β → ℕ} {lo hi : β}

theorem Valid.tri {X : Finset β} (h : Valid d f lo hi X) {a b : β} (ha : a ∈ X) (hb : b ∈ X) :
    a < b ∨ a = b ∨ b < a := by
  rcases h.chain a ha b hb with h | h
  · rcases eq_or_lt_of_le h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · rcases eq_or_lt_of_le h with h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)

/-- `Q` is convex in `X`. -/
def Conv (X Q : Finset β) : Prop := ∀ q ∈ Q, ∀ q' ∈ Q, ∀ x ∈ X, q < x → x < q' → x ∈ Q

theorem grow {X Y : Finset β} (hX : Valid d f lo hi X) (hY : Valid d f lo hi Y) (hYX : Y ⊆ X) :
    ∀ k (Q : Finset β), Q ⊆ X \ Y → Q.Nonempty → Conv X Q → Q.card + k = d →
      ∃ S, Q ⊆ S ∧ S ⊆ X \ Y ∧ Conv X S ∧ S.card = d := by
  intro k
  induction k with
  | zero => intro Q h1 _ h3 h4; exact ⟨Q, subset_rfl, h1, h3, h4⟩
  | succ k ih =>
    intro Q h1 h2 h3 h4
    have hQX : ∀ q ∈ Q, q ∈ X := fun q hq => (Finset.mem_sdiff.1 (h1 hq)).1
    have hQY : ∀ q ∈ Q, q ∉ Y := fun q hq => (Finset.mem_sdiff.1 (h1 hq)).2
    -- trichotomy for elements of `X` outside `Q`
    have side : ∀ x ∈ X, x ∉ Q → (∀ q ∈ Q, q < x) ∨ (∀ q ∈ Q, x < q) := by
      intro x hx hxQ
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨q, hq, hq'⟩, ⟨r, hr, hr'⟩⟩ := hcon
      have h5 : x < q := by
        rcases hX.tri hx (hQX q hq) with h | h | h
        · exact h
        · exact absurd (h ▸ hq) hxQ
        · exact absurd h hq'
      have h6 : r < x := by
        rcases hX.tri hx (hQX r hr) with h | h | h
        · exact absurd h hr'
        · exact absurd (h ▸ hr) hxQ
        · exact h
      exact hxQ (h3 r hr q hq x hx h6 h5)
    have step : ∀ c ∈ X, c ∉ Q → c ∉ Y → Conv X (insert c Q) →
        ∃ S, Q ⊆ S ∧ S ⊆ X \ Y ∧ Conv X S ∧ S.card = d := by
      intro c hc hcQ hcY hconv
      obtain ⟨S, s1, s2, s3, s4⟩ := ih (insert c Q)
        (Finset.insert_subset (Finset.mem_sdiff.2 ⟨hc, hcY⟩) h1) (Finset.insert_nonempty _ _) hconv
        (by rw [Finset.card_insert_of_notMem hcQ]; omega)
      exact ⟨S, (Finset.subset_insert _ _).trans s1, s2, s3, s4⟩
    obtain ⟨q0, hq0⟩ := h2
    -- the next element above
    obtain ⟨a, ha⟩ := (X.filter fun x => ∀ q ∈ Q, q < x).exists_minimal ⟨hi, by
      rw [Finset.mem_filter]
      refine ⟨hX.hi_mem, fun q hq => lt_of_le_of_ne (hX.le_hi q (hQX q hq)) ?_⟩
      rintro rfl; exact hQY _ hq hY.hi_mem⟩
    obtain ⟨haX, haQ⟩ := Finset.mem_filter.1 ha.1
    have hamin : ∀ x ∈ X, (∀ q ∈ Q, q < x) → a ≤ x := by
      intro x hx hxq
      rcases hX.chain a haX x hx with h | h
      · exact h
      · exact ha.2 (Finset.mem_filter.2 ⟨hx, hxq⟩) h
    have haQ' : a ∉ Q := fun h => lt_irrefl _ (haQ a h)
    by_cases haY : a ∈ Y
    swap
    · refine step a haX haQ' haY ?_
      intro q hq q' hq' x hx hqx hxq'
      by_contra hcon
      rw [Finset.mem_insert, not_or] at hcon
      have hqQ : q ∈ Q := by
        rcases Finset.mem_insert.1 hq with rfl | h
        · rcases Finset.mem_insert.1 hq' with rfl | h'
          · exact absurd (hqx.trans hxq') (lt_irrefl _)
          · exact absurd (hqx.trans hxq') (lt_asymm (haQ q' h'))
        · exact h
      rcases side x hx hcon.2 with h | h
      · have h5 := hamin x hx h
        rcases Finset.mem_insert.1 hq' with rfl | h'
        · exact absurd hxq' (not_lt_of_ge h5)
        · exact lt_asymm (h q' h') hxq'
      · exact lt_asymm (h q hqQ) hqx
    -- the next element below
    obtain ⟨b, hb⟩ := (X.filter fun x => ∀ q ∈ Q, x < q).exists_maximal ⟨lo, by
      rw [Finset.mem_filter]
      refine ⟨hX.lo_mem, fun q hq => lt_of_le_of_ne (hX.lo_le q (hQX q hq)) ?_⟩
      rintro rfl; exact hQY _ hq hY.lo_mem⟩
    obtain ⟨hbX, hbQ⟩ := Finset.mem_filter.1 hb.1
    have hbmax : ∀ x ∈ X, (∀ q ∈ Q, x < q) → x ≤ b := by
      intro x hx hxq
      rcases hX.chain x hx b hbX with h | h
      · exact h
      · exact hb.2 (Finset.mem_filter.2 ⟨hx, hxq⟩) h
    have hbQ' : b ∉ Q := fun h => lt_irrefl _ (hbQ b h)
    by_cases hbY : b ∈ Y
    swap
    · refine step b hbX hbQ' hbY ?_
      intro q hq q' hq' x hx hqx hxq'
      by_contra hcon
      rw [Finset.mem_insert, not_or] at hcon
      have hqQ : q' ∈ Q := by
        rcases Finset.mem_insert.1 hq' with rfl | h
        · rcases Finset.mem_insert.1 hq with rfl | h'
          · exact absurd (hqx.trans hxq') (lt_irrefl _)
          · exact absurd (hqx.trans hxq') (lt_asymm (hbQ q h'))
        · exact h
      rcases side x hx hcon.2 with h | h
      · exact lt_asymm (h q' hqQ) hxq'
      · have h5 := hbmax x hx h
        rcases Finset.mem_insert.1 hq with rfl | h'
        · exact absurd hqx (not_lt_of_ge h5)
        · exact lt_asymm (h q h') hqx
    -- both neighbours in `Y`: contradiction by counting
    exfalso
    have hba : b < a := (hbQ q0 hq0).trans (haQ q0 hq0)
    have mid : ∀ x ∈ X, x < a → x ∉ Q → x ≠ b → x < b := by
      intro x hx hxa hxQ hxb
      rcases side x hx hxQ with h | h
      · exact absurd hxa (not_lt_of_ge (hamin x hx h))
      · exact lt_of_le_of_ne (hbmax x hx h) hxb
    have cX : cnt X a = cnt X b + 1 + Q.card := by
      have : X.filter (· < a) = (insert b (X.filter (· < b))) ∪ Q := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hxa⟩
          by_cases hxQ : x ∈ Q
          · exact Or.inr hxQ
          · by_cases hxb : x = b
            · exact Or.inl (Or.inl hxb)
            · exact Or.inl (Or.inr ⟨hx, mid x hx hxa hxQ hxb⟩)
        · rintro ((rfl | ⟨hx, hxb⟩) | hx)
          · exact ⟨hbX, hba⟩
          · exact ⟨hx, hxb.trans hba⟩
          · exact ⟨hQX x hx, haQ x hx⟩
      rw [cnt, this, Finset.card_union_of_disjoint, Finset.card_insert_of_notMem]
      · rfl
      · simp
      · rw [Finset.disjoint_left]
        intro x hx hxQ
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hbQ' hxQ
        · exact lt_asymm (Finset.mem_filter.1 hx).2 (hbQ x hxQ)
    have cY : cnt Y a = cnt Y b + 1 := by
      have : Y.filter (· < a) = insert b (Y.filter (· < b)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hxa⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · exact Or.inr ⟨hx, mid x (hYX hx) hxa (fun h => hQY x h hx) hxb⟩
        · rintro (rfl | ⟨hx, hxb⟩)
          · exact ⟨hbY, hba⟩
          · exact ⟨hx, hxb.trans hba⟩
      rw [cnt, this, Finset.card_insert_of_notMem]
      · rfl
      · simp
    have e1 : cnt X b + 1 + Q.card ≡ cnt X b + 1 + 0 [MOD d] := by
      rw [← cX]
      refine (hX.count a haX).trans ((hY.count a haY).symm.trans ?_)
      rw [cY]
      exact ((hY.count b hbY).trans (hX.count b hbX).symm).add_right 1
    have e2 := Nat.ModEq.add_left_cancel' _ e1
    have e3 := (Nat.modEq_zero_iff_dvd.1 e2)
    have e4 := Nat.le_of_dvd (Finset.card_pos.2 ⟨q0, hq0⟩) e3
    omega

theorem cnt_sdiff {X S : Finset β} (hS : S ⊆ X) (t : β) :
    cnt X t = cnt (X \ S) t + (S.filter (· < t)).card := by
  rw [cnt, cnt, ← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : x ∈ S
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl ⟨⟨h1, h⟩, h2⟩
    · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨hS h1, h2⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1).2 (Finset.mem_filter.1 hx').1

theorem window {X Y : Finset β} (hX : Valid d f lo hi X) (hY : Valid d f lo hi Y) (hYX : Y ⊆ X)
    (Q : Finset β) (h1 : Q ⊆ X \ Y) (h2 : Q.Nonempty) (h3 : Conv X Q) (h4 : Q.card ≤ d) :
    ∃ U, Valid d f lo hi U ∧ Y ⊆ U ∧ U ⊆ X ∧ U.card + d = X.card ∧ Disjoint U Q := by
  obtain ⟨S, s1, s2, s3, s4⟩ := grow hX hY hYX (d - Q.card) Q h1 h2 h3 (by omega)
  have hSX : S ⊆ X := fun s hs => (Finset.mem_sdiff.1 (s2 hs)).1
  have hYU : Y ⊆ X \ S := fun y hy =>
    Finset.mem_sdiff.2 ⟨hYX hy, fun h => (Finset.mem_sdiff.1 (s2 h)).2 hy⟩
  have hUX : X \ S ⊆ X := Finset.sdiff_subset
  refine ⟨X \ S, ⟨?_, hYU hY.lo_mem, hYU hY.hi_mem, ?_, ?_, ?_⟩, hYU, hUX, ?_, ?_⟩
  · exact fun a ha b hb => hX.chain a (hUX ha) b (hUX hb)
  · exact fun a ha => hX.lo_le a (hUX ha)
  · exact fun a ha => hX.le_hi a (hUX ha)
  · intro t ht
    obtain ⟨htX, htS⟩ := Finset.mem_sdiff.1 ht
    refine Nat.ModEq.trans ?_ (hX.count t htX)
    rw [cnt_sdiff hSX t]
    by_cases hh : ∃ s ∈ S, s < t
    · obtain ⟨s, hs, hst⟩ := hh
      have : S.filter (· < t) = S := by
        rw [Finset.filter_eq_self]
        intro s' hs'
        rcases hX.tri (hSX hs') htX with h | h | h
        · exact h
        · exact absurd (h ▸ hs') htS
        · exact absurd (s3 s hs s' hs' t htX hst h) htS
      rw [this, s4]
      simp [Nat.ModEq]
    · have : S.filter (· < t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun s hs hst => hh ⟨s, hs, hst⟩
      rw [this]; simp [Nat.ModEq]
  · rw [← s4]; exact Finset.card_sdiff_add_card_eq_card hSX
  · rw [Finset.disjoint_left]
    exact fun a ha hq => (Finset.mem_sdiff.1 ha).2 (s1 hq)

theorem Valid.card {X : Finset β} (h : Valid d f lo hi X) : X.card ≡ f hi + 1 [MOD d] := by
  have : X.card = cnt X hi + 1 := by
    have h2 : X.filter (· < hi) = X.erase hi := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun hx => ⟨hx.2.ne, hx.1⟩, fun hx => ⟨hx.2, lt_of_le_of_ne (h.le_hi x hx.2) hx.1⟩⟩
    rw [cnt, h2, Finset.card_erase_add_one h.hi_mem]
  rw [this]
  exact (h.count hi h.hi_mem).add_right 1

theorem Valid.gap {X U : Finset β} (hX : Valid d f lo hi X) (hU : Valid d f lo hi U)
    (h : U ⊆ X) (hne : U ≠ X) : U.card + d ≤ X.card := by
  have h1 : U.card < X.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩)
  have h2 : U.card ≡ X.card [MOD d] := hU.card.trans hX.card.symm
  have h3 := (Nat.modEq_iff_dvd' h1.le).1 h2
  have h4 := Nat.le_of_dvd (by omega) h3
  omega

theorem semimod {X U V Y : Finset β} (hX : Valid d f lo hi X) (hU : Valid d f lo hi U)
    (hV : Valid d f lo hi V) (hY : Valid d f lo hi Y) (hUX : U ⊆ X) (hVX : V ⊆ X)
    (cU : U.card + d = X.card) (cV : V.card + d = X.card) (hne : U ≠ V) (hYU : Y ⊆ U)
    (hYV : Y ⊆ V) :
    ∃ Z, Valid d f lo hi Z ∧ Y ⊆ Z ∧ Z ⊆ U ∧ Z ⊆ V ∧ Z.card + d = U.card := by
  have hcV : (X \ V).card = d := by
    have := Finset.card_sdiff_add_card_eq_card hVX; omega
  have w1 : U \ V ⊆ U \ Y := Finset.sdiff_subset_sdiff subset_rfl hYV
  have w2 : (U \ V).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
    intro h
    exact hne (Finset.eq_of_subset_of_card_le h (by omega))
  have w3 : Conv U (U \ V) := by
    intro q hq q' hq' x hx h1 h2
    rw [Finset.mem_sdiff] at hq hq' ⊢
    refine ⟨hx, fun hxV => ?_⟩
    have e1 := cnt_sdiff (S := X \ V) (X := X) Finset.sdiff_subset x
    rw [Finset.sdiff_sdiff_eq_self hVX] at e1
    have e2 : cnt V x + ((X \ V).filter (· < x)).card ≡ cnt V x + 0 [MOD d] := by
      rw [← e1]; exact (hX.count x (hUX hx)).trans (hV.count x hxV).symm
    have e3 := Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ e2)
    have e4 := Nat.le_of_dvd (Finset.card_pos.2
      ⟨q, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hUX hq.1, hq.2⟩, h1⟩⟩) e3
    have e5 : ((X \ V).filter (· < x)).card < (X \ V).card := by
      apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      exact ⟨q', Finset.mem_sdiff.2 ⟨hUX hq'.1, hq'.2⟩, lt_asymm h2⟩
    omega
  have w4 : (U \ V).card ≤ d := by
    rw [← hcV]; exact Finset.card_le_card (Finset.sdiff_subset_sdiff hUX subset_rfl)
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := window hU hY hYU (U \ V) w1 w2 w3 w4
  refine ⟨Z, z1, z2, z3, fun a ha => ?_, z4⟩
  by_contra h
  exact Finset.disjoint_left.1 z5 ha (Finset.mem_sdiff.2 ⟨z3 ha, h⟩)

/-- Chains parametrised by an initial segment of `ℕ`. -/
theorem valid_image (N : ℕ) (g : ℕ → β) (hg : ∀ i j, i < j → j ≤ N → g i < g j)
    (hf : ∀ i ≤ N, i ≡ f (g i) [MOD d]) :
    Valid d f (g 0) (g N) ((Finset.range (N + 1)).image g) ∧
      ((Finset.range (N + 1)).image g).card = N + 1 ∧
      ∀ i ≤ N, cnt ((Finset.range (N + 1)).image g) (g i) = i := by
  have hle : ∀ i j, i ≤ j → j ≤ N → g i ≤ g j := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (hg i j h hj).le
  have hinj : Set.InjOn g (Finset.range (N + 1) : Set ℕ) := by
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (hg i j h1 (by omega)).ne
    · exact h1
    · exact absurd h.symm (hg j i h1 (by omega)).ne
  have hc : ∀ i ≤ N, cnt ((Finset.range (N + 1)).image g) (g i) = i := by
    intro i hi
    have : ((Finset.range (N + 1)).image g).filter (· < g i) = (Finset.range i).image g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, h⟩
        refine ⟨j, ?_, rfl⟩
        by_contra hcon
        exact absurd h (not_lt_of_ge (hle i j (by omega) (by omega)))
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, by omega, rfl⟩, hg j i hj hi⟩
    rw [cnt, this, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hinj (by simp; omega) (by simp; omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hc⟩
  · simp only [Finset.mem_image, Finset.mem_range]
    rintro a ⟨i, hi, rfl⟩ b ⟨j, hj, rfl⟩
    rcases le_total i j with h | h
    · exact Or.inl (hle i j h (by omega))
    · exact Or.inr (hle j i h (by omega))
  · exact Finset.mem_image_of_mem _ (by simp)
  · exact Finset.mem_image_of_mem _ (by simp)
  · simp only [Finset.mem_image, Finset.mem_range]
    rintro a ⟨i, hi, rfl⟩; exact hle 0 i (by omega) (by omega)
  · simp only [Finset.mem_image, Finset.mem_range]
    rintro a ⟨i, hi, rfl⟩; exact hle i N (by omega) le_rfl
  · simp only [Finset.mem_image, Finset.mem_range]
    rintro a ⟨i, hi, rfl⟩; rw [hc i (by omega)]; exact hf i (by omega)
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

end Chains

section Lists
variable {n : ℕ}

/-- The union of a list of finite sets. -/
def unionList (L : List (Finset (Fin n))) : Finset (Fin n) := L.foldr (· ∪ ·) ∅

/-- An ordered set partition `(B₁, …, B_k)` of `{1, …, n}` (modelled by `Fin n`) into nonempty
blocks all of whose sizes are congruent to `1` modulo `d`. -/
@[ext]
structure OSP (n d : ℕ) where
  /-- The blocks, in order. -/
  blocks : List (Finset (Fin n))
  nonempty : ∀ B ∈ blocks, B.Nonempty
  disjoint : blocks.Pairwise Disjoint
  cover : ∀ a : Fin n, ∃ B ∈ blocks, a ∈ B
  card_mod : ∀ B ∈ blocks, B.card ≡ 1 [MOD d]
  deriving DecidableEq

/-- The refinement order: `ω ≤ ω'` if `ω'` is obtained from `ω` by merging runs of consecutive
blocks, i.e. the list of blocks of `ω` can be cut into consecutive groups whose unions are, in
order, the blocks of `ω'`. (The groups are automatically nonempty, as the blocks of `ω'` are.) -/
instance (n d : ℕ) : LE (OSP n d) where
  le ω ω' := ∃ groups : List (List (Finset (Fin n))),
    groups.flatten = ω.blocks ∧ groups.map unionList = ω'.blocks

theorem mem_unionList {L : List (Finset (Fin n))} {a : Fin n} :
    a ∈ unionList L ↔ ∃ B ∈ L, a ∈ B := by
  induction L with
  | nil => simp [unionList]
  | cons B L ih =>
    have : unionList (B :: L) = B ∪ unionList L := rfl
    rw [this, Finset.mem_union, ih]; simp

@[simp] theorem unionList_nil : unionList ([] : List (Finset (Fin n))) = ∅ := rfl

theorem unionList_cons (B : Finset (Fin n)) (L) : unionList (B :: L) = B ∪ unionList L := rfl

theorem unionList_append (L M : List (Finset (Fin n))) :
    unionList (L ++ M) = unionList L ∪ unionList M := by
  ext a; simp only [mem_unionList, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨B, h | h, hB⟩
    · exact Or.inl ⟨B, h, hB⟩
    · exact Or.inr ⟨B, h, hB⟩
  · rintro (⟨B, h, hB⟩ | ⟨B, h, hB⟩)
    · exact ⟨B, Or.inl h, hB⟩
    · exact ⟨B, Or.inr h, hB⟩

theorem unionList_flatten (LL : List (List (Finset (Fin n)))) :
    unionList LL.flatten = unionList (LL.map unionList) := by
  induction LL with
  | nil => rfl
  | cons G LL ih => rw [List.flatten_cons, unionList_append, ih, List.map_cons, unionList_cons]

/-- The set of unions of initial segments. -/
def pre (L : List (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.range (L.length + 1)).image fun k => unionList (L.take k)

theorem mem_pre {L : List (Finset (Fin n))} {I : Finset (Fin n)} :
    I ∈ pre L ↔ ∃ M, M <+: L ∧ unionList M = I := by
  simp only [pre, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩; exact ⟨_, List.take_prefix k L, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M.length, by have := hM.length_le; omega, ?_⟩
    rw [← List.prefix_iff_eq_take.1 hM]

/-- Nonempty, pairwise disjoint blocks. -/
def Nice (L : List (Finset (Fin n))) : Prop := (∀ B ∈ L, B.Nonempty) ∧ L.Pairwise Disjoint

theorem Nice.append {L M : List (Finset (Fin n))} (h : Nice (L ++ M)) :
    Nice L ∧ Nice M ∧ Disjoint (unionList L) (unionList M) := by
  obtain ⟨h1, h2⟩ := h
  rw [List.pairwise_append] at h2
  refine ⟨⟨fun B hB => h1 B (by simp [hB]), h2.1⟩, ⟨fun B hB => h1 B (by simp [hB]), h2.2.1⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨B, hB, haB⟩ := mem_unionList.1 ha
  obtain ⟨C, hC, haC⟩ := mem_unionList.1 hb
  exact Finset.disjoint_left.1 (h2.2.2 B hB C hC) haB haC

theorem union_cancel {A B C : Finset (Fin n)} (h1 : Disjoint A B) (h2 : Disjoint A C)
    (h : A ∪ B = A ∪ C) : B = C := by
  rw [Finset.disjoint_left] at h1 h2
  ext a
  have := Finset.ext_iff.1 h a
  simp only [Finset.mem_union] at this
  constructor
  · intro ha
    rcases this.1 (Or.inr ha) with h3 | h3
    · exact absurd ha (h1 h3)
    · exact h3
  · intro ha
    rcases this.2 (Or.inr ha) with h3 | h3
    · exact absurd ha (h2 h3)
    · exact h3

theorem groups_of_pre : ∀ (L' L : List (Finset (Fin n))), Nice L' → Nice L →
    unionList L = unionList L' → pre L' ⊆ pre L →
    ∃ LL : List (List (Finset (Fin n))), LL.flatten = L ∧ LL.map unionList = L' := by
  intro L'
  induction L' with
  | nil =>
    intro L _ hL hU _
    refine ⟨[], ?_, rfl⟩
    cases L with
    | nil => rfl
    | cons B L =>
      obtain ⟨a, ha⟩ := hL.1 B (by simp)
      have : a ∈ unionList (B :: L) := mem_unionList.2 ⟨B, by simp, ha⟩
      rw [hU] at this; simp at this
  | cons B T ih =>
    intro L hL' hL hU hpre
    have hL'' : Nice ([B] ++ T) := hL'
    obtain ⟨-, hT, hBT⟩ := hL''.append
    have hB1 : unionList [B] = B := by simp [unionList]
    rw [hB1] at hBT
    obtain ⟨M, hM, hMB⟩ := mem_pre.1 (hpre (mem_pre.2 ⟨[B], ⟨T, rfl⟩, hB1⟩))
    obtain ⟨N, rfl⟩ := hM
    obtain ⟨-, hN, hMN⟩ := hL.append
    rw [hMB] at hMN
    have hUN : unionList N = unionList T := by
      apply union_cancel hMN hBT
      rw [← unionList_cons B T, ← hU, unionList_append, hMB]
    have hsub : ∀ {K : List (Finset (Fin n))}, K <+: T → unionList K ⊆ unionList T := by
      rintro K ⟨K', rfl⟩; rw [unionList_append]; exact Finset.subset_union_left
    obtain ⟨LL, h1, h2⟩ := ih N hT hN hUN (by
      intro I hI
      obtain ⟨M', hM', rfl⟩ := mem_pre.1 hI
      have hd : Disjoint B (unionList M') := Finset.disjoint_of_subset_right (hsub hM') hBT
      obtain ⟨K, hK, hK'⟩ := mem_pre.1 (hpre (mem_pre.2
        ⟨B :: M', List.cons_prefix_cons.2 ⟨rfl, hM'⟩, rfl⟩))
      rw [unionList_cons] at hK'
      rcases List.prefix_or_prefix_of_prefix hK (List.prefix_append M N) with h | h
      · obtain ⟨K', rfl⟩ := h
        have h3 : unionList M' ⊆ B := by
          have h4 : unionList M' ⊆ unionList K := by rw [hK']; exact Finset.subset_union_right
          refine h4.trans ?_
          rw [← hMB, unionList_append]; exact Finset.subset_union_left
        have h5 : unionList M' = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          exact fun a ha => Finset.disjoint_left.1 hd (h3 ha) ha
        rw [h5]; exact mem_pre.2 ⟨[], List.nil_prefix, rfl⟩
      · obtain ⟨K', rfl⟩ := h
        have hK2 : K' <+: N := (List.prefix_append_right_inj M).1 hK
        refine mem_pre.2 ⟨K', hK2, ?_⟩
        rw [unionList_append, hMB] at hK'
        refine union_cancel ?_ hd hK'
        refine Finset.disjoint_of_subset_right ?_ hMN
        obtain ⟨K'', rfl⟩ := hK2
        rw [unionList_append]; exact Finset.subset_union_left)
    exact ⟨M :: LL, by rw [List.flatten_cons, h1], by rw [List.map_cons, h2, hMB]⟩

theorem pre_of_groups (LL : List (List (Finset (Fin n)))) :
    pre (LL.map unionList) ⊆ pre LL.flatten := by
  intro I hI
  simp only [pre, Finset.mem_image, Finset.mem_range] at hI
  obtain ⟨k, _, rfl⟩ := hI
  refine mem_pre.2 ⟨(LL.take k).flatten, ?_, ?_⟩
  · refine ⟨(LL.drop k).flatten, ?_⟩
    rw [← List.flatten_append, List.take_append_drop]
  · rw [unionList_flatten, List.map_take]

theorem Nice.take {L : List (Finset (Fin n))} (h : Nice L) (k : ℕ) : Nice (L.take k) := by
  rw [← List.take_append_drop k L] at h; exact h.append.1

theorem take_lt {L : List (Finset (Fin n))} (h : Nice L) (i j : ℕ) (hij : i < j)
    (hj : j ≤ L.length) : unionList (L.take i) < unionList (L.take j) := by
  have h2 : Nice (L.take j) := h.take j
  have h1 : L.take j = L.take i ++ (L.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (L.take j)]
    rw [List.take_take, min_eq_left hij.le]
  have h3 : ((L.take j).drop i) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨B, R, hBR⟩ := List.exists_cons_of_ne_nil h3
  rw [hBR] at h1
  rw [h1] at h2 ⊢
  obtain ⟨-, h4, h5⟩ := h2.append
  obtain ⟨a, ha⟩ := h4.1 B (by simp)
  have ha' : a ∈ unionList (B :: R) := mem_unionList.2 ⟨B, by simp, ha⟩
  rw [Finset.ssubset_iff_of_subset
    (by rw [unionList_append]; exact Finset.subset_union_left)]
  refine ⟨a, by rw [unionList_append]; exact Finset.mem_union_right _ ha', fun h6 => ?_⟩
  exact Finset.disjoint_left.1 h5 h6 ha'

theorem card_union_mod {d : ℕ} : ∀ (L : List (Finset (Fin n))), Nice L →
    (∀ B ∈ L, B.card ≡ 1 [MOD d]) → L.length ≡ (unionList L).card [MOD d] := by
  intro L
  induction L with
  | nil => intro _ _; exact Nat.ModEq.refl _
  | cons B L ih =>
    intro h1 h2
    have h1' : Nice ([B] ++ L) := h1
    obtain ⟨-, h3, h4⟩ := h1'.append
    have hB1 : unionList [B] = B := by simp [unionList]
    rw [hB1] at h4
    rw [unionList_cons, Finset.card_union_of_disjoint h4, List.length_cons, add_comm]
    exact (h2 B (by simp)).symm.add (ih h3 fun C hC => h2 C (by simp [hC]))

theorem list_of_chain : ∀ (k : ℕ) (X : Finset (Finset (Fin n))) (T : Finset (Fin n)),
    X.card = k + 1 → (∀ a ∈ X, ∀ b ∈ X, a ≤ b ∨ b ≤ a) → ∅ ∈ X → T ∈ X → (∀ a ∈ X, a ≤ T) →
    ∃ L : List (Finset (Fin n)), Nice L ∧ unionList L = T ∧ pre L = X := by
  intro k
  induction k with
  | zero =>
    intro X T hc _ h0 hT _
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    obtain rfl := Finset.mem_singleton.1 h0
    obtain rfl := Finset.mem_singleton.1 hT
    exact ⟨[], ⟨by simp, List.Pairwise.nil⟩, rfl, by simp [pre]⟩
  | succ k ih =>
    intro X T hc hch h0 hT hle
    have hT0 : T ≠ ∅ := by
      rintro rfl
      have : X ⊆ {∅} := fun a ha => by
        rw [Finset.mem_singleton]; exact Finset.subset_empty.1 (hle a ha)
      have := Finset.card_le_card this
      rw [hc, Finset.card_singleton] at this; omega
    have h0' : ∅ ∈ X.erase T := Finset.mem_erase.2 ⟨hT0.symm, h0⟩
    obtain ⟨T', hT'⟩ := (X.erase T).exists_maximal ⟨∅, h0'⟩
    have hT'X := Finset.mem_erase.1 hT'.1
    have hmax : ∀ a ∈ X.erase T, a ≤ T' := by
      intro a ha
      rcases hch a (Finset.mem_erase.1 ha).2 T' hT'X.2 with h | h
      · exact h
      · exact hT'.2 ha h
    obtain ⟨L, h1, h2, h3⟩ := ih (X.erase T) T' (by rw [Finset.card_erase_of_mem hT, hc]; rfl)
      (fun a ha b hb => hch a (Finset.mem_erase.1 ha).2 b (Finset.mem_erase.1 hb).2)
      h0' hT'.1 hmax
    have hsub : T' ⊆ T := hle T' hT'X.2
    have hU : unionList (L ++ [T \ T']) = T := by
      rw [unionList_append, h2]
      simp only [unionList, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      exact Finset.union_sdiff_of_subset hsub
    refine ⟨L ++ [T \ T'], ⟨?_, ?_⟩, hU, ?_⟩
    · intro B hB
      rcases List.mem_append.1 hB with hB | hB
      · exact h1.1 B hB
      · rw [List.mem_singleton.1 hB, Finset.nonempty_iff_ne_empty, Ne,
          Finset.sdiff_eq_empty_iff_subset]
        exact fun h => hT'X.1 (Finset.Subset.antisymm hsub h)
    · rw [List.pairwise_append]
      refine ⟨h1.2, List.pairwise_singleton _ _, fun B hB C hC => ?_⟩
      rw [List.mem_singleton.1 hC, Finset.disjoint_left]
      intro a ha h
      exact (Finset.mem_sdiff.1 h).2 (h2 ▸ mem_unionList.2 ⟨B, hB, ha⟩)
    · have h4 : pre (L ++ [T \ T']) = insert T (pre L) := by
        have h5 : (L ++ [T \ T']).length + 1 = (L.length + 1) + 1 := by simp
        rw [pre, h5, Finset.range_add_one, Finset.image_insert]
        congr 1
        · rw [List.take_of_length_le (by simp), hU]
        · apply Finset.image_congr
          intro i hi
          simp only [Finset.coe_range, Set.mem_Iio] at hi
          simp only []
          rw [List.take_append_of_le_length (by omega)]
      rw [h4, h3, Finset.insert_erase hT]

end Lists

section OSPOrder
variable {n d : ℕ}

theorem OSP.nice (x : OSP n d) : Nice x.blocks := ⟨x.nonempty, x.disjoint⟩

theorem OSP.union_eq (x : OSP n d) : unionList x.blocks = Finset.univ := by
  ext a; simp only [Finset.mem_univ, iff_true]; exact mem_unionList.2 (x.cover a)

theorem OSP.le_iff {x y : OSP n d} : x ≤ y ↔ pre y.blocks ⊆ pre x.blocks := by
  constructor
  · rintro ⟨LL, h1, h2⟩; rw [← h1, ← h2]; exact pre_of_groups LL
  · exact fun h => groups_of_pre _ _ y.nice x.nice (by rw [x.union_eq, y.union_eq]) h

theorem pre_aux {L : List (Finset (Fin n))} (hL : Nice L)
    (hm : ∀ i ≤ L.length, i ≡ (unionList (L.take i)).card [MOD d]) :
    Valid d Finset.card ∅ (unionList L) (pre L) ∧ (pre L).card = L.length + 1 ∧
      ∀ i ≤ L.length, cnt (pre L) (unionList (L.take i)) = i := by
  have h := valid_image (d := d) (f := Finset.card) L.length (fun k => unionList (L.take k))
    (fun i j hij hj => take_lt hL i j hij hj) hm
  simpa [pre] using h

theorem OSP.valid (x : OSP n d) :
    Valid d Finset.card ∅ Finset.univ (pre x.blocks) := by
  have := (pre_aux (d := d) x.nice (fun i hi => ?_)).1
  · rwa [x.union_eq] at this
  · have h := card_union_mod (d := d) (x.blocks.take i) (x.nice.take i)
      (fun B hB => x.card_mod B (List.mem_of_mem_take hB))
    rwa [List.length_take, min_eq_left hi] at h

theorem pre_card {L : List (Finset (Fin n))} (hL : Nice L) : (pre L).card = L.length + 1 :=
  (pre_aux (d := 1) hL (fun _ _ => Nat.modEq_one)).2.1

theorem flatten_eq_map : ∀ LL : List (List (Finset (Fin n))), (∀ G ∈ LL, G ≠ []) →
    LL.length ≤ LL.flatten.length ∧
      (LL.flatten.length ≤ LL.length → LL.flatten = LL.map unionList) := by
  intro LL
  induction LL with
  | nil => simp
  | cons G LL ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun G hG => h G (by simp [hG])
    have hG := List.length_pos_iff.2 (h G (by simp))
    rw [List.flatten_cons, List.length_append, List.length_cons]
    refine ⟨by omega, fun h3 => ?_⟩
    obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 (show G.length = 1 by omega)
    rw [h2 (by rw [List.length_singleton] at h3; omega)]
    simp [unionList]

theorem OSP.pre_inj {x y : OSP n d} (h : pre x.blocks = pre y.blocks) : x = y := by
  obtain ⟨LL, h1, h2⟩ := OSP.le_iff.2 h.symm.subset
  have hl : x.blocks.length = y.blocks.length := by
    have h3 := pre_card x.nice
    have h4 := pre_card y.nice
    rw [h] at h3; omega
  have h5 := (flatten_eq_map LL (fun G hG => by
    rintro rfl
    obtain ⟨a, ha⟩ := y.nonempty (unionList []) (h2 ▸ List.mem_map_of_mem hG)
    simp at ha)).2 (by rw [h1, hl, ← h2, List.length_map])
  exact OSP.ext (by rw [← h1, ← h2, h5])

/-- Refinement is a partial order. -/
instance (n d : ℕ) : PartialOrder (OSP n d) where
  le_refl _ := OSP.le_iff.2 subset_rfl
  le_trans _ _ _ h1 h2 := OSP.le_iff.2 ((OSP.le_iff.1 h2).trans (OSP.le_iff.1 h1))
  le_antisymm _ _ h1 h2 :=
    OSP.pre_inj (Finset.Subset.antisymm (OSP.le_iff.1 h2) (OSP.le_iff.1 h1))

/-- **Question 6.6** of B. E. Sagan and S. Sundaram, *Ordered set partition posets*,
arXiv:2506.23355, answered affirmatively. Let `d ≥ 1` and let `n ≥ 1` with `n ≡ 1 (mod d)`. The poset
of ordered set partitions of `{1, …, n}` with all block sizes congruent to `1` modulo `d`, ordered by
refinement and with a new minimal element `⊥` adjoined (this is `WithBot (OSP n d)`), is
shellable. -/
def Statement : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → n ≡ 1 [MOD d] → IsShellable (WithBot (OSP n d))

theorem exists_of_valid {X : Finset (Finset (Fin n))}
    (hX : Valid d Finset.card ∅ Finset.univ X) : ∃ x : OSP n d, pre x.blocks = X := by
  obtain ⟨L, h1, h2, h3⟩ := list_of_chain (X.card - 1) X Finset.univ
    (by have := Finset.card_pos.2 ⟨_, hX.lo_mem⟩; omega) hX.chain hX.lo_mem hX.hi_mem hX.le_hi
  have hc := (pre_aux (d := 1) h1 (fun _ _ => Nat.modEq_one)).2.2
  have hm : ∀ i ≤ L.length, i ≡ (unionList (L.take i)).card [MOD d] := by
    intro i hi
    have h4 := hX.count (unionList (L.take i)) (by
      rw [← h3]; exact mem_pre.2 ⟨_, List.take_prefix i L, rfl⟩)
    rwa [← h3, hc i hi] at h4
  refine ⟨⟨L, h1.1, h1.2, fun a => mem_unionList.1 (h2 ▸ Finset.mem_univ a), fun B hB => ?_⟩, h3⟩
  obtain ⟨M, N, rfl⟩ := List.append_of_mem hB
  have e1 := hm M.length (by simp)
  have e2 := hm (M.length + 1) (by simp)
  have t1 : (M ++ B :: N).take M.length = M := by simp
  have t2 : (M ++ B :: N).take (M.length + 1) = M ++ [B] := by
    rw [List.take_append]; simp
  rw [t1] at e1
  rw [t2, unionList_append] at e2
  have h5 : Nice ((M ++ [B]) ++ N) := by simpa using h1
  have h6 := h5.append.1.append.2.2
  rw [Finset.card_union_of_disjoint h6] at e2
  have hB1 : unionList [B] = B := by simp [unionList]
  rw [hB1] at e2
  exact (Nat.ModEq.add_left_cancel e1 e2).symm

noncomputable instance (n d : ℕ) : Fintype (OSP n d) :=
  Fintype.ofInjective (fun x : OSP n d => pre x.blocks) fun _ _ h => OSP.pre_inj h

theorem conv_single {β : Type*} [PartialOrder β] (X : Finset β) (p : β) : Conv X {p} := by
  intro q hq q' hq' x _ h1 h2
  rw [Finset.mem_singleton] at hq hq'
  subst hq; subst hq'
  exact absurd (h1.trans h2) (lt_irrefl _)

theorem OSP.exists_step (hd : 1 ≤ d) {x y : OSP n d} (h : x < y) (p : Finset (Fin n))
    (hp : p ∈ pre x.blocks) (hp' : p ∉ pre y.blocks) :
    ∃ u : OSP n d, u ≤ y ∧ x ≤ u ∧ (pre u.blocks).card + d = (pre x.blocks).card ∧
      p ∉ pre u.blocks := by
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := window x.valid y.valid (OSP.le_iff.1 h.le) {p}
    (Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨hp, hp'⟩)) (Finset.singleton_nonempty _)
    (conv_single _ _) (by rw [Finset.card_singleton]; exact hd)
  obtain ⟨u, rfl⟩ := exists_of_valid u1
  exact ⟨u, OSP.le_iff.2 u2, OSP.le_iff.2 u3, u4, Finset.disjoint_singleton_right.1 u5⟩

theorem OSP.covBy_of_card (hd : 1 ≤ d) {x u : OSP n d} (h : x ≤ u)
    (hc : (pre u.blocks).card + d = (pre x.blocks).card) : x ⋖ u := by
  refine ⟨lt_of_le_of_ne h (by rintro rfl; omega), fun c h1 h2 => ?_⟩
  have g1 := x.valid.gap c.valid (OSP.le_iff.1 h1.le) fun h => h1.ne (OSP.pre_inj h).symm
  have g2 := c.valid.gap u.valid (OSP.le_iff.1 h2.le) fun h => h2.ne (OSP.pre_inj h).symm
  omega

theorem OSP.covBy_card (hd : 1 ≤ d) {x u : OSP n d} (h : x ⋖ u) :
    (pre u.blocks).card + d = (pre x.blocks).card := by
  obtain ⟨p, hp, hp'⟩ : ∃ p ∈ pre x.blocks, p ∉ pre u.blocks := by
    by_contra hcon
    push Not at hcon
    exact absurd (OSP.le_iff.2 hcon) (not_le_of_gt h.lt)
  obtain ⟨v, v1, v2, v3, _⟩ := OSP.exists_step hd h.lt p hp hp'
  have hv := OSP.covBy_of_card hd v2 v3
  rcases eq_or_lt_of_le v1 with rfl | h1
  · exact v3
  · exact absurd h1 (h.2 hv.lt)

theorem OSP.semimodular (hd : 1 ≤ d) {x u v y : OSP n d} (hu : x ⋖ u) (hv : x ⋖ v) (hne : u ≠ v)
    (h1 : u ≤ y) (h2 : v ≤ y) : ∃ z, u ⋖ z ∧ v ⋖ z ∧ z ≤ y := by
  have cu := OSP.covBy_card hd hu
  have cv := OSP.covBy_card hd hv
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := semimod x.valid u.valid v.valid y.valid
    (OSP.le_iff.1 hu.le) (OSP.le_iff.1 hv.le) cu cv (fun h => hne (OSP.pre_inj h))
    (OSP.le_iff.1 h1) (OSP.le_iff.1 h2)
  obtain ⟨z, rfl⟩ := exists_of_valid z1
  exact ⟨z, OSP.covBy_of_card hd (OSP.le_iff.2 z3) z5,
    OSP.covBy_of_card hd (OSP.le_iff.2 z4) (by omega), OSP.le_iff.2 z2⟩

/-! ### Atoms are permutations -/

/-- The set of the first `c` values of `σ`. -/
def P (σ : Equiv.Perm (Fin n)) (c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => (σ.symm a : ℕ) < c

theorem mem_P {σ : Equiv.Perm (Fin n)} {c : ℕ} {a : Fin n} : a ∈ P σ c ↔ (σ.symm a : ℕ) < c := by
  simp [P]

theorem P_card (σ : Equiv.Perm (Fin n)) (c : ℕ) (hc : c ≤ n) : (P σ c).card = c := by
  have : P σ c = (Finset.univ.filter fun i : Fin n => (i : ℕ) < c).map σ.toEmbedding := by
    ext a
    simp only [mem_P, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [this, Finset.card_map, Fin.card_filter_val_lt, min_eq_right hc]

/-- The full flag of a permutation. -/
def full (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.range (n + 1)).image (P σ)

theorem mem_full {σ : Equiv.Perm (Fin n)} {I : Finset (Fin n)} :
    I ∈ full σ ↔ ∃ c ≤ n, P σ c = I := by
  simp [full]

theorem mem_full' {σ : Equiv.Perm (Fin n)} {I : Finset (Fin n)} (h : I ∈ full σ) :
    P σ I.card = I := by
  obtain ⟨c, hc, rfl⟩ := mem_full.1 h
  rw [P_card σ c hc]

theorem full_valid (σ : Equiv.Perm (Fin n)) :
    Valid d Finset.card ∅ Finset.univ (full σ) ∧ (full σ).card = n + 1 := by
  have h := valid_image (d := d) (f := Finset.card) n (P σ) (fun i j hij hj => by
    refine lt_of_le_of_ne (fun a ha => mem_P.2 ((mem_P.1 ha).trans hij)) fun h => ?_
    have := congrArg Finset.card h
    rw [P_card σ i (by omega), P_card σ j hj] at this; omega)
    (fun i hi => by rw [P_card σ i hi])
  have h0 : P σ 0 = ∅ := by ext a; simp [mem_P]
  have h1 : P σ n = Finset.univ := by ext a; simp [mem_P]
  rw [h0, h1] at h
  exact ⟨h.1, h.2.1⟩

theorem full_inj {σ τ : Equiv.Perm (Fin n)} (h : full σ = full τ) : σ = τ := by
  have h1 : ∀ c ≤ n, P σ c = P τ c := by
    intro c hc
    have h2 : P σ c ∈ full τ := h ▸ mem_full.2 ⟨c, hc, rfl⟩
    have h3 := mem_full' h2
    rw [P_card σ c hc] at h3; exact h3.symm
  have h2 : σ.symm = τ.symm := by
    ext a
    have e1 := Finset.ext_iff.1 (h1 (σ.symm a + 1) (σ.symm a).2) a
    have e2 := Finset.ext_iff.1 (h1 (τ.symm a + 1) (τ.symm a).2) a
    simp only [mem_P] at e1 e2
    omega
  have := congrArg Equiv.symm h2
  simpa using this

theorem lower_eq (T : Finset (Fin n)) (h : ∀ i ∈ T, ∀ j, j ≤ i → j ∈ T) (i : Fin n) :
    i ∈ T ↔ (i : ℕ) < T.card := by
  constructor
  · intro hi
    have : Finset.Iic i ⊆ T := fun j hj => h i hi j (Finset.mem_Iic.1 hj)
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this; omega
  · intro hi
    by_contra hcon
    have : T ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_Iio]
      by_contra h2
      exact hcon (h j hj i (not_lt.1 h2))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this; omega

theorem exists_full {X : Finset (Finset (Fin n))}
    (hX : ∀ a ∈ X, ∀ b ∈ X, a ≤ b ∨ b ≤ a) : ∃ σ : Equiv.Perm (Fin n), X ⊆ full σ := by
  let idx : Fin n → ℕ := fun a => (X.filter fun A => a ∉ A).card
  have hidx : ∀ A ∈ X, ∀ a ∈ A, ∀ b, b ∉ A → idx a < idx b := by
    intro A hA a ha b hb
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨A, Finset.mem_filter.2 ⟨hA, hb⟩, fun h => (Finset.mem_filter.1 h).2 ha⟩
    · intro B hB
      obtain ⟨hBX, haB⟩ := Finset.mem_filter.1 hB
      refine Finset.mem_filter.2 ⟨hBX, fun hbB => ?_⟩
      rcases hX A hA B hBX with h | h
      · exact haB (h ha)
      · exact hb (h hbB)
  let σ : Equiv.Perm (Fin n) := Tuple.sort idx
  have hσ : Monotone (idx ∘ σ) := Tuple.monotone_sort idx
  refine ⟨σ, fun A hA => ?_⟩
  have hl := lower_eq (A.map σ.symm.toEmbedding) (by
    intro i hi j hj
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hi ⊢
    by_contra hcon
    exact absurd (hσ hj) (not_le_of_gt (hidx A hA _ hi _ hcon)))
  refine mem_full.2 ⟨A.card, by simpa using Finset.card_le_univ A, ?_⟩
  ext a
  have := hl (σ.symm a)
  rw [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply, Finset.card_map] at this
  rw [mem_P, this]

theorem OSP.min_iff (x : OSP n d) : IsMin x ↔ ∃ σ, pre x.blocks = full σ := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_full x.valid.chain
    obtain ⟨a, ha⟩ := exists_of_valid (d := d) (full_valid σ).1
    refine ⟨σ, Finset.Subset.antisymm hσ ?_⟩
    rw [← ha]
    exact OSP.le_iff.1 (h (OSP.le_iff.2 (ha ▸ hσ)))
  · rintro ⟨σ, hσ⟩ y hy
    have h1 := OSP.le_iff.1 hy
    obtain ⟨τ, hτ⟩ := exists_full y.valid.chain
    refine OSP.le_iff.2 (Finset.eq_of_subset_of_card_le h1 ?_).symm.subset
    rw [hσ, (full_valid (d := d) σ).2, ← (full_valid (d := d) τ).2]
    exact Finset.card_le_card hτ

/-- Lexicographic comparison of permutations. -/
def LexLt (σ τ : Equiv.Perm (Fin n)) : Prop := ∃ s, (∀ t < s, σ t = τ t) ∧ σ s < τ s

/-- The key step: if `σ` comes before `τ` lexicographically and both lie below `y`, then `τ` has a
descent inside a block of `y`. -/
theorem lex_step (hd : 1 ≤ d) {σ τ : Equiv.Perm (Fin n)} (h : LexLt σ τ) {b y : OSP n d}
    (hb : pre b.blocks = full τ) (hby : b ≤ y) (hy : pre y.blocks ⊆ full σ) :
    ∃ (ρ : Equiv.Perm (Fin n)) (z : OSP n d), LexLt ρ τ ∧ pre z.blocks ⊆ full ρ ∧ b ⋖ z ∧ z ≤ y := by
  obtain ⟨s, hs, hst⟩ := h
  let q := τ.symm (σ s)
  have hτq : τ q = σ s := τ.apply_symm_apply _
  have hsq : s < q := by
    by_contra hcon
    rcases eq_or_lt_of_le (not_lt.1 hcon) with h | h
    · rw [h] at hτq; rw [hτq] at hst; exact lt_irrefl _ hst
    · have := hs q h
      rw [hτq] at this
      exact h.ne (σ.injective this)
  -- a descent of `τ` between positions `s` and `q`
  obtain ⟨u, hsu, huq, hdesc⟩ : ∃ u : ℕ, (s : ℕ) ≤ u ∧ ∃ huq : u + 1 ≤ (q : ℕ),
      τ ⟨u + 1, by omega⟩ < τ ⟨u, by omega⟩ := by
    by_contra hcon
    push Not at hcon
    have hmono : ∀ k (hk : (s : ℕ) + k ≤ q), τ s ≤ τ ⟨s + k, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro hk; exact (ih (by omega)).trans (hcon (s + k) (by omega) (by omega))
    have h1 := hmono (q - s) (by have : (s : ℕ) < q := hsq; omega)
    have h2 : (⟨s + (q - s), by have : (s : ℕ) < q := hsq; omega⟩ : Fin n) = q := by
      apply Fin.ext; have : (s : ℕ) < q := hsq; simp only []; omega
    rw [h2, hτq] at h1
    exact absurd hst (not_lt_of_ge h1)
  have hun : u + 1 < n := lt_of_le_of_lt huq q.2
  let i : Fin n := ⟨u, by omega⟩
  let j : Fin n := ⟨u + 1, hun⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  let ρ : Equiv.Perm (Fin n) := (Equiv.swap i j).trans τ
  have hP : ∀ c, c ≠ u + 1 → P ρ c = P τ c := by
    intro c hc
    ext a
    rw [mem_P, mem_P]
    have h1 : ρ.symm a = Equiv.swap i j (τ.symm a) := by
      simp [ρ]
    rw [h1]
    by_cases h2 : τ.symm a = i
    · rw [h2, Equiv.swap_apply_left]; simp only [i, j]; omega
    · by_cases h3 : τ.symm a = j
      · rw [h3, Equiv.swap_apply_right]; simp only [i, j]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h3]
  have hlex : LexLt ρ τ := by
    refine ⟨i, fun t ht => ?_, ?_⟩
    · have h1 : t ≠ i := ht.ne
      have h2 : t ≠ j := by
        rintro rfl
        have : u + 1 < u := ht
        omega
      simp [ρ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · simpa [ρ] using hdesc
  have hp : P τ (u + 1) ∈ pre b.blocks := hb ▸ mem_full.2 ⟨u + 1, hun.le, rfl⟩
  have hp' : P τ (u + 1) ∉ pre y.blocks := by
    intro h1
    have h2 := mem_full' (hy h1)
    rw [P_card τ _ hun.le] at h2
    have h3 : σ s ∈ P σ (u + 1) := by rw [mem_P, σ.symm_apply_apply]; omega
    rw [h2, mem_P] at h3
    have h4 : (q : ℕ) < u + 1 := h3
    omega
  have hlt : b < y := lt_of_le_of_ne hby (by rintro rfl; exact hp' hp)
  obtain ⟨z, z1, z2, z3, z4⟩ := OSP.exists_step hd hlt _ hp hp'
  refine ⟨ρ, z, hlex, fun I hI => ?_, OSP.covBy_of_card hd z2 z3, z1⟩
  obtain ⟨c, hc, rfl⟩ := mem_full.1 (hb ▸ OSP.le_iff.1 z2 hI)
  refine mem_full.2 ⟨c, hc, hP c ?_⟩
  rintro rfl; exact z4 hI

/-- The position of a permutation in the lexicographic order. -/
noncomputable def lexRank (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical exact (Finset.univ.filter fun ρ => LexLt ρ σ).card

theorem LexLt.trans {a b c : Equiv.Perm (Fin n)} (h1 : LexLt a b) (h2 : LexLt b c) :
    LexLt a c := by
  obtain ⟨s, hs, hs'⟩ := h1
  obtain ⟨t, ht, ht'⟩ := h2
  rcases lt_trichotomy s t with h | rfl | h
  · exact ⟨s, fun i hi => (hs i hi).trans (ht i (hi.trans h)), ht s h ▸ hs'⟩
  · exact ⟨s, fun i hi => (hs i hi).trans (ht i hi), hs'.trans ht'⟩
  · exact ⟨t, fun i hi => (hs i (hi.trans h)).trans (ht i hi), (hs t h).symm ▸ ht'⟩

theorem LexLt.irrefl (a : Equiv.Perm (Fin n)) : ¬ LexLt a a := by
  rintro ⟨s, _, h⟩; exact lt_irrefl _ h

theorem LexLt.tri (a b : Equiv.Perm (Fin n)) : LexLt a b ∨ a = b ∨ LexLt b a := by
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  have hne : (Finset.univ.filter fun i => a i ≠ b i).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    exact h (Equiv.ext fun i => not_not.1 (hcon (Finset.mem_univ i)))
  obtain ⟨s, hs⟩ := Finset.exists_minimal hne
  have h1 : ∀ t < s, a t = b t := by
    intro t ht
    by_contra hcon
    exact absurd (hs.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩) ht.le) (not_le_of_gt ht)
  rcases lt_or_gt_of_ne (Finset.mem_filter.1 hs.1).2 with h2 | h2
  · exact Or.inl ⟨s, h1, h2⟩
  · exact Or.inr (Or.inr ⟨s, fun t ht => (h1 t ht).symm, h2⟩)

theorem lexRank_lt {a b : Equiv.Perm (Fin n)} (h : LexLt a b) : lexRank a < lexRank b := by
  classical
  unfold lexRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simpa using h, by simpa using LexLt.irrefl a⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.trans h

theorem lexRank_inj {a b : Equiv.Perm (Fin n)} (h : lexRank a = lexRank b) : a = b := by
  rcases LexLt.tri a b with h1 | h1 | h1
  · exact absurd h (lexRank_lt h1).ne
  · exact h1
  · exact absurd h.symm (lexRank_lt h1).ne

theorem lt_of_lexRank {a b : Equiv.Perm (Fin n)} (h : lexRank a < lexRank b) : LexLt a b := by
  rcases LexLt.tri a b with h1 | h1 | h1
  · exact h1
  · exact absurd h (by rw [h1]; exact lt_irrefl _)
  · exact absurd h (lt_asymm (lexRank_lt h1))

end OSPOrder

/-- The one-block partition is the maximum. -/
theorem exists_top {n d : ℕ} (hn : 1 ≤ n) (h : n ≡ 1 [MOD d]) : ∃ t : OSP n d, ∀ x, x ≤ t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨⟨[Finset.univ], ?_, List.pairwise_singleton _ _, ?_, ?_⟩, fun x => ?_⟩
  · intro B hB; rw [List.mem_singleton.1 hB]; exact Finset.univ_nonempty
  · exact fun a => ⟨Finset.univ, by simp, Finset.mem_univ a⟩
  · intro B hB; rw [List.mem_singleton.1 hB]; simpa using h
  · exact ⟨[x.blocks], by simp, by simp [x.union_eq]⟩

theorem solution : Statement := by
  classical
  intro d n hd hn hmod
  obtain ⟨t, ht⟩ := exists_top hn hmod
  let _ : OrderTop (OSP n d) := { top := t, le_top := ht }
  -- the permutation of an atom
  have hperm : ∀ a : WithBot (OSP n d), ∃ σ : Equiv.Perm (Fin n), ∀ x : OSP n d,
      a = (x : WithBot (OSP n d)) → IsMin x → pre x.blocks = full σ := by
    intro a
    induction a using WithBot.recBotCoe with
    | bot => exact ⟨1, fun x hx => absurd hx.symm (WithBot.coe_ne_bot)⟩
    | coe a =>
      by_cases h : IsMin a
      · obtain ⟨σ, hσ⟩ := a.min_iff.1 h
        exact ⟨σ, fun x hx _ => by rw [← WithBot.coe_injective hx]; exact hσ⟩
      · exact ⟨1, fun x hx hx' => absurd (by rw [WithBot.coe_injective hx]; exact hx') h⟩
  choose perm hperm using hperm
  have hcov : ∀ u : WithBot (OSP n d), ⊥ ⋖ u → ∃ x : OSP n d, u = x ∧ IsMin x := by
    intro u hu
    induction u using WithBot.recBotCoe with
    | bot => exact absurd hu.lt (lt_irrefl _)
    | coe a => exact ⟨a, rfl, WithBot.bot_covBy_coe.1 hu⟩
  have hsm : ∀ x : OSP n d, ∀ E, Good (x : WithBot (OSP n d)) E := by
    intro x
    apply good_of_semimodular
    intro a hxa u v y hu hv hne h1 h2
    have lift : ∀ b : WithBot (OSP n d), (x : WithBot (OSP n d)) ≤ b → ∃ c : OSP n d, b = c := by
      intro b hb
      induction b using WithBot.recBotCoe with
      | bot => exact absurd hb (by simp)
      | coe c => exact ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := lift a hxa
    obtain ⟨u, rfl⟩ := lift u (hxa.trans hu.le)
    obtain ⟨v, rfl⟩ := lift v (hxa.trans hv.le)
    obtain ⟨y, rfl⟩ := lift y (hxa.trans (hu.le.trans h1))
    rw [WithBot.coe_covBy_coe] at hu hv
    obtain ⟨z, z1, z2, z3⟩ := OSP.semimodular hd hu hv (fun h => hne (by rw [h]))
      (WithBot.coe_le_coe.1 h1) (WithBot.coe_le_coe.1 h2)
    exact ⟨z, WithBot.coe_covBy_coe.2 z1, WithBot.coe_covBy_coe.2 z2, WithBot.coe_le_coe.2 z3⟩
  have hgood : Good (⊥ : WithBot (OSP n d)) ∅ := by
    refine good_step ⊥ bot_ne_top ∅ (fun a => lexRank (perm a)) ?_ ?_ ?_ ?_
    · intro u v hu hv h
      obtain ⟨a, rfl, ha⟩ := hcov u hu
      obtain ⟨b, rfl, hb⟩ := hcov v hv
      have h1 := lexRank_inj h
      have h2 := hperm a a rfl ha
      have h3 := hperm b b rfl hb
      rw [h1, ← h3] at h2
      rw [OSP.pre_inj h2]
    · intro u v _ _ h; exact absurd h (Set.notMem_empty u)
    · intro u v y hu hv h h1 h2
      obtain ⟨a, rfl, ha⟩ := hcov u hu
      obtain ⟨b, rfl, hb⟩ := hcov v hv
      induction y using WithBot.recBotCoe with
      | bot => exact absurd h1 (by simp)
      | coe y =>
        have pa := hperm a a rfl ha
        have pb := hperm b b rfl hb
        obtain ⟨ρ, z, r1, r2, r3, r4⟩ := lex_step hd (lt_of_lexRank h) pb (WithBot.coe_le_coe.1 h2)
          (pa ▸ OSP.le_iff.1 (WithBot.coe_le_coe.1 h1))
        obtain ⟨w, hw⟩ := exists_of_valid (d := d) (full_valid ρ).1
        have hwm : IsMin w := w.min_iff.2 ⟨ρ, hw⟩
        have pw := hperm w w rfl hwm
        have hρ : perm (w : WithBot (OSP n d)) = ρ := full_inj (by rw [← pw, hw])
        refine ⟨w, z, WithBot.bot_covBy_coe.2 hwm, ?_, ?_, WithBot.coe_covBy_coe.2 r3,
          WithBot.coe_le_coe.2 r4⟩
        · show lexRank (perm (w : WithBot (OSP n d))) < _
          rw [hρ]; exact lexRank_lt r1
        · rw [WithBot.coe_covBy_coe]
          refine OSP.covBy_of_card hd (OSP.le_iff.2 (hw ▸ r2)) ?_
          rw [OSP.covBy_card hd r3, pb, hw, (full_valid (d := d) _).2, (full_valid (d := d) _).2]
    · intro u hu E'
      obtain ⟨a, rfl, -⟩ := hcov u hu
      exact hsm a E'
  refine shellable_of_good (fun a => WithBot.recBotCoe ((n + 1) / d + 1)
    (fun x : OSP n d => (pre x.blocks).card / d) a) ?_ hgood
  intro x u h
  induction u using WithBot.recBotCoe with
  | bot => exact absurd h.lt (by simp)
  | coe u =>
    induction x using WithBot.recBotCoe with
    | bot =>
      obtain ⟨σ, hσ⟩ := u.min_iff.1 (WithBot.bot_covBy_coe.1 h)
      show (n + 1) / d + 1 = (pre u.blocks).card / d + 1
      rw [hσ, (full_valid (d := d) σ).2]
    | coe x =>
      show (pre x.blocks).card / d = (pre u.blocks).card / d + 1
      rw [← OSP.covBy_card hd (WithBot.coe_covBy_coe.1 h), Nat.add_div_right _ hd]

end Swarm
