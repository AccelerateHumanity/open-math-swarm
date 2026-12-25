
/-! ### Clusters -/

theorem center_iff_map {M L : Type} (e : M → L) (c : Cell M) :
    IsCenter (c.map e) ↔ IsCenter c := by
  have h : ∀ a : Layer M, a.map e = .center ↔ a = .center := by
    intro a; cases a <;> simp [Layer.map]
  simp only [IsCenter, Cell.map, Point.map, h]

theorem sc_step {L : Type} (i : Axis) (a : Layer L) (c : Cell L) :
    SameCluster c (quarterTurn i a c) := Relation.ReflTransGen.single ⟨i, a, rfl⟩

theorem sc_trans {L : Type} {c d e : Cell L} (h1 : SameCluster c d) (h2 : SameCluster d e) :
    SameCluster c e := Relation.ReflTransGen.trans h1 h2

theorem sc_step_symm {L : Type} (i : Axis) (a : Layer L) (c : Cell L) :
    SameCluster (quarterTurn i a c) c := by
  have h : c = quarterTurn i a (quarterTurn i a (quarterTurn i a (quarterTurn i a c))) := by
    have h1 : (quarterTurn i a)⁻¹ = quarterTurn i a ^ 3 := turn_inv _ _
    have h2 : quarterTurn i a ^ 3 * quarterTurn i a = 1 := by rw [← h1]; simp
    have h3 := congrArg (fun σ : Equiv.Perm (Cell L) => σ c) h2
    simpa [pow_succ] using h3.symm
  conv_rhs => rw [h]
  exact sc_trans (sc_step i a _) (sc_trans (sc_step i a _) (sc_step i a _))

theorem sc_symm {L : Type} {c d : Cell L} (h : SameCluster c d) : SameCluster d c := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    exact sc_trans (sc_step_symm i a _) ih

theorem sc_center {L : Type} {c d : Cell L} (h : SameCluster c d) : IsCenter c → IsCenter d := by
  induction h with
  | refl => exact id
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    intro hc
    have := ih hc
    rename_i b _
    by_cases h : b.coord i ∈ ({a} : Set (Layer L))
    · rw [quarterTurn, turn_apply_mem h]
      have hn : ∀ x : Layer L, x.neg = .center ↔ x = .center := by
        intro x; cases x <;> simp [Layer.neg]
      cases i <;> simp only [IsCenter, Cell.rot, Point.rot, hn] at this ⊢ <;> tauto
    · rwa [quarterTurn, turn_apply_not_mem h]

theorem sc_map {M L : Type} (e : M → L) {c d : Cell M} (h : SameCluster c d) :
    SameCluster (c.map e) (d.map e) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    rename_i b _
    refine sc_trans ih ?_
    by_cases h : b.coord i = a
    · have h2 : (quarterTurn i a b).map e = quarterTurn i (a.map e) (b.map e) := by
        rw [quarterTurn, turn_apply_mem (by simpa using h), Cell.map_rot, quarterTurn,
          turn_apply_mem (by simp [Cell.coord_map, h])]
      rw [h2]; exact sc_step _ _ _
    · rw [quarterTurn, turn_apply_not_mem (by simpa using h)]
      exact Relation.ReflTransGen.refl

theorem sc_of_map {M L : Type} {e : M → L} {c : Cell M} {d : Cell L}
    (h : SameCluster (c.map e) d) : ∃ d', d = d'.map e ∧ SameCluster c d' := by
  induction h with
  | refl => exact ⟨c, rfl, Relation.ReflTransGen.refl⟩
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    obtain ⟨b, rfl, hb⟩ := ih
    by_cases h : (b.map e).coord i = a
    · refine ⟨quarterTurn i (b.coord i) b, ?_, sc_trans hb (sc_step _ _ _)⟩
      rw [quarterTurn, turn_apply_mem (by simpa using h), quarterTurn,
        turn_apply_mem (by simp), Cell.map_rot]
    · refine ⟨b, ?_, hb⟩
      rw [quarterTurn, turn_apply_not_mem (by simpa using h)]

/-- Colour counts in clusters are preserved by restriction. -/
theorem count_pull {M L : Type} {e : M → L} (he : Function.Injective e) (f : Config L)
    (c : Cell M) (γ : Color) :
    {d | SameCluster c d ∧ pull e f d = some γ}.ncard =
      {d | SameCluster (c.map e) d ∧ f d = some γ}.ncard := by
  rw [← Set.ncard_image_of_injective _ (Cell.map_injective he)]
  congr 1
  ext d
  constructor
  · rintro ⟨d', ⟨h1, h2⟩, rfl⟩; exact ⟨sc_map e h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨d', rfl, h3⟩ := sc_of_map h1
    exact ⟨d', ⟨h3, h2⟩, rfl⟩

theorem sc_lab_one {c d : Cell (Fin 1)} (h : SameCluster c d) : lab d.1 = lab c.1 := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    rename_i b _
    rw [← ih, quarterTurn_val (i, a) b, lab_st_one _ _ b.2]

theorem sc_lab_two {c d : Cell (Fin 2)} (h : SameCluster c d) : lab d.1 = lab c.1 := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨i, a, rfl⟩ := h
    rename_i b _
    rw [← ih, quarterTurn_val (i, a) b, lab_st_two _ _ b.2]

theorem sc_wp {M : Type} (w : List (Axis × Layer M)) (c : Cell M) : SameCluster c (wp w c) := by
  induction w generalizing c with
  | nil => exact Relation.ReflTransGen.refl
  | cons l w ih => exact sc_trans (sc_step l.1 l.2 c) (ih _)

theorem sc_of_lab_two {c d : Cell (Fin 2)} (hc : ¬ IsCenter c) (hd : ¬ IsCenter d)
    (h : lab d.1 = lab c.1) : SameCluster c d := by
  obtain ⟨h1, w, -, hw⟩ := reach_words c.1 c.2 hc
  obtain ⟨-, w', -, hw'⟩ := reach_words d.1 d.2 hd
  rw [h] at hw'
  have e1 : wp w ⟨_, h1⟩ = c := Subtype.ext (by rw [wp_val]; exact hw)
  have e2 : wp w' ⟨_, h1⟩ = d := Subtype.ext (by rw [wp_val]; exact hw')
  exact sc_trans (sc_symm (e1 ▸ sc_wp w _)) (e2 ▸ sc_wp w' _)

theorem solved_count_two (c : Cell (Fin 2)) (hc : ¬ IsCenter c) (γ : Color) :
    {d | SameCluster c d ∧ solved (Fin 2) d = some γ}.ncard = 4 := by
  classical
  rw [← solved_count c.1 c.2 hc γ, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
    solved, Option.some.injEq]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, rfl⟩; exact ⟨d.2, sc_lab_two h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨p, h1⟩, ⟨?_, h3⟩, rfl⟩
    by_cases hd : IsCenter (⟨p, h1⟩ : Cell (Fin 2))
    · -- a center cell has another label
      exfalso
      have h4 := center_lab_two p h1 hd
      have h5 := noncenter_lab_two c.1 c.2 hc
      omega
    · exact sc_of_lab_two hc hd h2

/-! ### Colourings with equal counts differ by three-cycles -/

theorem act_count {M : Type} (σ : Equiv.Perm (Cell M)) (hσ : ∀ d, SameCluster d (σ d))
    (f : Config M) (x : Cell M) (γ : Color) :
    {d | SameCluster x d ∧ act σ f d = some γ}.ncard =
      {d | SameCluster x d ∧ f d = some γ}.ncard := by
  rw [← Set.ncard_image_of_injective {d | SameCluster x d ∧ f d = some γ} σ.injective]
  congr 1
  ext d
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨σ⁻¹ d, ⟨sc_trans h1 (sc_symm ?_), h2⟩, by simp⟩
    simpa using hσ (σ⁻¹ d)
  · rintro ⟨d', ⟨h1, h2⟩, rfl⟩
    exact ⟨sc_trans h1 (hσ d'), by simpa [act] using h2⟩

theorem balance {M : Type} [Finite (Cell M)] (R : Subgroup (Equiv.Perm (Cell M)))
    (mov : Cell M → Prop)
    (hcyc : ∀ x y z, mov x → SameCluster x y → SameCluster x z → x ≠ y → y ≠ z → x ≠ z →
      cyc3 x y z ∈ R)
    (hmov : ∀ x y, SameCluster x y → mov x → mov y)
    (g : Config M) (hg : IsLegal g)
    (hgc : ∀ x, mov x → ∀ γ, {d | SameCluster x d ∧ g d = some γ}.ncard = 4) :
    ∀ (n : ℕ) (f : Config M), {x | f x ≠ g x}.ncard ≤ n → IsLegal f →
      (∀ x, mov x → ∀ γ, {d | SameCluster x d ∧ f d = some γ}.ncard = 4) →
      (∀ x, ¬ mov x → f x = g x) → ∃ σ ∈ R, g = act σ f := by
  classical
  intro n
  induction n with
  | zero =>
    intro f hf _ _ _
    refine ⟨1, R.one_mem, ?_⟩
    have h1 : {x | f x ≠ g x} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hf)
    funext x
    rw [act_one]
    by_contra h
    have : x ∈ {x | f x ≠ g x} := fun h2 => h h2.symm
    rw [h1] at this; exact this
  | succ n ih =>
    intro f hf hfl hfc hag
    by_cases hall : ∀ x, f x = g x
    · exact ⟨1, R.one_mem, by funext x; rw [act_one, hall]⟩
    push Not at hall
    obtain ⟨p, hp⟩ := hall
    have hpm : mov p := by by_contra h; exact hp (hag p h)
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (hg p)
    obtain ⟨δ, hδ⟩ := Option.ne_none_iff_exists'.1 (hfl p)
    have hγδ : γ ≠ δ := fun h => hp (by rw [hγ, hδ, h])
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ : ∃ q ∈ {d | SameCluster p d ∧ f d = some γ},
        q ∉ {d | SameCluster p d ∧ g d = some γ} := by
      by_contra hcon
      push Not at hcon
      have hsub : {d | SameCluster p d ∧ f d = some γ} ⊆ {d | SameCluster p d ∧ g d = some γ} :=
        hcon
      have heq := Set.eq_of_subset_of_ncard_le hsub
        (by rw [hfc p hpm, hgc p hpm]) (Set.toFinite _)
      have : p ∈ {d | SameCluster p d ∧ f d = some γ} := by
        rw [heq]; exact ⟨Relation.ReflTransGen.refl, hγ⟩
      exact hγδ (by simpa [hδ] using this.2.symm)
    have hq3 : g q ≠ some γ := fun h => hq3 ⟨hq1, h⟩
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ : ∃ r ∈ {d | SameCluster p d ∧ f d = some δ}, r ≠ p := by
      apply Set.exists_ne_of_one_lt_ncard
      rw [hfc p hpm]; norm_num
    have hpq : p ≠ q := by rintro rfl; exact hq3 hγ
    have hrq : r ≠ q := by
      rintro rfl; rw [hq2] at hr2; exact hγδ (by simpa using hr2)
    have hσ : cyc3 p q r ∈ R := hcyc p q r hpm hq1 hr1 hpq hrq.symm hr3.symm
    set τ := cyc3 p q r with hτ
    have hτa : ∀ a, τ a = if a = p then q else if a = q then r else if a = r then p else a := by
      intro a
      have := cyc3_apply hpq hrq.symm hr3.symm a
      convert this
    have hτsc : ∀ d, SameCluster d (τ d) := by
      intro d
      rw [hτa]
      split_ifs with h1 h2 h3
      · subst h1; exact hq1
      · subst h2; exact sc_trans (sc_symm hq1) hr1
      · subst h3; exact sc_symm hr1
      · exact Relation.ReflTransGen.refl
    have hval : ∀ a, act τ⁻¹ f a = f (τ a) := fun a => by simp [act]
    have hinvsc : ∀ d, SameCluster d (τ⁻¹ d) := fun d => by
      have := hτsc (τ⁻¹ d)
      rw [show τ (τ⁻¹ d) = d by simp] at this
      exact sc_symm this
    have k1 : {x | act τ⁻¹ f x ≠ g x}.ncard ≤ n := by
      have hss : {x | act τ⁻¹ f x ≠ g x} ⊂ {x | f x ≠ g x} := by
        rw [Set.ssubset_iff_of_subset]
        · refine ⟨p, hp, ?_⟩
          simp only [Set.mem_ofPred_eq, not_not]
          rw [hval, hτa, ite_eq_left rfl, hq2, hγ]
        · intro x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [hval, hτa] at hx
          by_cases h1 : x = p
          · rw [h1]; exact hp
          by_cases h2 : x = q
          · rw [h2, hq2]; exact hq3.symm
          by_cases h3 : x = r
          · rw [h3, hr2, ← hδ]
            simpa only [h1, h2, h3, hr3, hrq, ite_true, ite_false] using hx
          · simpa only [h1, h2, h3, ite_false] using hx
      have := Set.ncard_lt_ncard hss (Set.toFinite _)
      omega
    have k2 : IsLegal (act τ⁻¹ f) := fun c => by rw [hval]; exact hfl _
    have k3 : ∀ x, mov x → ∀ γ,
        {d | SameCluster x d ∧ act τ⁻¹ f d = some γ}.ncard = 4 := by
      intro x hx γ'; rw [act_count _ hinvsc]; exact hfc x hx γ'
    have k4 : ∀ x, ¬ mov x → act τ⁻¹ f x = g x := by
      intro x hx
      have h1 : x ≠ p := fun h => hx (h ▸ hpm)
      have h2 : x ≠ q := fun h => hx (h ▸ hmov _ _ hq1 hpm)
      have h3 : x ≠ r := fun h => hx (h ▸ hmov _ _ hr1 hpm)
      rw [hval, hτa]; simp only [h1, h2, h3, ite_false]; exact hag x hx
    obtain ⟨σ, hσR, hσ2⟩ := ih (act τ⁻¹ f) k1 k2 k3 k4
    exact ⟨σ * τ⁻¹, R.mul_mem hσR (R.inv_mem hσ), by rw [act_mul]; exact hσ2⟩

instance {M : Type} [Finite M] : Finite (Layer M) := by
  classical
  cases nonempty_fintype M
  infer_instance

instance {M : Type} [Finite M] : Finite (Cell M) := by
  classical
  cases nonempty_fintype M
  infer_instance
