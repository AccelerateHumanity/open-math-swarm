import Mathlib

namespace Swarm

/-- `e(v, S)`: the number of neighbours of `v` lying in `S`. -/
noncomputable def e {V : Type} (G : SimpleGraph V) (v : V) (S : Set V) : ℕ :=
  (G.neighborSet v ∩ S).ncard

/-- The degree of `v`, as the cardinality of its neighbourhood. -/
noncomputable def deg {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- A vertex coloring with nonempty classes, up to permutation of the colors, is a partition of `V`,
i.e. a `Setoid V`; its coloring classes are `r.classes`. With `k` the number of classes, it is
Fair and Tolerant (FAT) if there is `α ∈ [0,1]` (with `α = 0` if `k = 1`) such that, for
`β = 1 - (k-1) α`, each vertex `v` has exactly `α deg v` neighbours in each class not containing `v`,
and exactly `β deg v` neighbours in its own class (Definition 2.1 of arXiv:2510.18494). -/
def IsFAT {V : Type} (G : SimpleGraph V) (r : Setoid V) : Prop :=
  ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ (r.classes.ncard = 1 → α = 0) ∧
    ∀ v : V, ∀ C ∈ r.classes,
      (v ∉ C → (e G v C : ℝ) = α * deg G v) ∧
      (v ∈ C → (e G v C : ℝ) = (1 - ((r.classes.ncard : ℝ) - 1) * α) * deg G v)

/-- A FAT coloring is irreducible if no other FAT coloring is finer than it. In Mathlib's order
on `Setoid V`, `s ≤ r` means that `s` refines `r`, i.e. each class of `r` is a union of classes
of `s`; so irreducible means minimal among the FAT colorings (Definitions 5.2 and 5.4). -/
def IsIrreducibleFAT {V : Type} (G : SimpleGraph V) (r : Setoid V) : Prop :=
  Minimal (IsFAT G) r

/-- Question 8 of L. Beers and R. Mulas, "Fair and Tolerant (FAT) Graph Colorings",
arXiv:2510.18494, answered positively: for every positive integer `b` there is a (finite, simple)
graph admitting exactly `b` irreducible FAT colorings. As throughout that paper, the graph is
required to be connected and to have at least two vertices. -/
def Statement : Prop :=
  ∀ b : ℕ, 0 < b → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.Connected ∧ 2 ≤ Fintype.card V ∧ {r : Setoid V | IsIrreducibleFAT G r}.ncard = b

/-! ### General lemmas -/

lemma e_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (p : V → Prop) [DecidablePred p] :
    e G v {w | p w} = ∑ w, if G.Adj v w ∧ p w then 1 else 0 := by
  rw [← Finset.card_filter, e, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

lemma deg_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg G v = ∑ w, if G.Adj v w then 1 else 0 := by
  rw [← Finset.card_filter, deg, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

lemma ncard_classes_ker {V K : Type} [Fintype K] (f : V → K) (hf : Function.Surjective f) :
    (Setoid.ker f).classes.ncard = Fintype.card K := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Setoid.quotientEquivClasses _).symm.trans
    (Setoid.quotientKerEquivOfSurjective f hf))

lemma isFAT_ker {V K : Type} [Fintype V] [Fintype K] [DecidableEq K] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → K) (hf : Function.Surjective f) (hK : Fintype.card K ≠ 1)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (h : ∀ v x, ((∑ w, if G.Adj v w ∧ f w = x then 1 else 0 : ℕ) : ℝ) =
      (if f v = x then 1 - ((Fintype.card K : ℝ) - 1) * α else α) *
        ((∑ w, if G.Adj v w then 1 else 0 : ℕ) : ℝ)) :
    IsFAT G (Setoid.ker f) := by
  refine ⟨α, h0, h1, fun h => absurd (by rwa [ncard_classes_ker f hf] at h) hK, ?_⟩
  rintro v C ⟨y, rfl⟩
  have hs : {x | (Setoid.ker f) x y} = {x | f x = f y} := by
    ext x; simp [Setoid.ker_def]
  rw [ncard_classes_ker f hf, hs, e_eq, deg_eq, h v (f y)]
  constructor
  · intro hv
    have : f v ≠ f y := hv
    rw [ite_eq_right this]
  · intro hv
    have : f v = f y := hv
    rw [ite_eq_left this]

/-- What we use about a FAT coloring with at least two classes. -/
lemma fat_facts {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hdeg : ∀ v, 0 < deg G v) (r : Setoid V) (hr : IsFAT G r) (hne : r ≠ ⊤) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
      ∀ v w, (¬ r v w → (e G v {x | r x w} : ℝ) = α * deg G v) ∧
        (r v w → (e G v {x | r x w} : ℝ) = β * deg G v) := by
  obtain ⟨α, h0, h1, -, h⟩ := hr
  have key : ∀ v w, (¬ r v w → (e G v {x | r x w} : ℝ) = α * deg G v) ∧
        (r v w → (e G v {x | r x w} : ℝ) =
          (1 - ((r.classes.ncard : ℝ) - 1) * α) * deg G v) :=
    fun v w => h v _ ⟨w, rfl⟩
  have hex : ∃ a b, ¬ r a b := by
    by_contra hcon
    push Not at hcon
    exact hne (by ext a b; simpa using hcon a b)
  obtain ⟨a, b, hab⟩ := hex
  have hk : 2 ≤ r.classes.ncard := by
    have hsub : ({{x | r x a}, {x | r x b}} : Set (Set V)) ⊆ r.classes := by
      rintro C (rfl | rfl)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
    have hneq : ({x | r x a} : Set V) ≠ {x | r x b} := by
      intro hh
      have : a ∈ ({x | r x b} : Set V) := hh ▸ (r.refl' a)
      exact hab this
    calc 2 = ({{x | r x a}, {x | r x b}} : Set (Set V)).ncard := (Set.ncard_pair hneq).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hk' : (2 : ℝ) ≤ r.classes.ncard := by exact_mod_cast hk
  refine ⟨α, _, ?_, ?_, ?_, key⟩
  · rcases h0.lt_or_eq with h0 | h0
    · exact h0
    exfalso
    subst h0
    have hadj : ∀ v w, G.Adj v w → r v w := by
      intro v w hvw
      by_contra hn
      have h2 := (key v w).1 hn
      have h3 : e G v {x | r x w} = 0 := by
        have : (e G v {x | r x w} : ℝ) = 0 := by rw [h2]; ring
        exact_mod_cast this
      rw [e, Set.ncard_eq_zero (Set.toFinite _)] at h3
      have : w ∈ G.neighborSet v ∩ {x | r x w} := ⟨hvw, r.refl' w⟩
      rw [h3] at this
      exact this
    obtain ⟨p⟩ := hG.preconnected a b
    apply hab
    clear hab
    induction p with
    | nil => exact r.refl' _
    | cons hh _ ih => exact r.trans' (hadj _ _ hh) ih
  · have h2 := (key a a).2 (r.refl' a)
    have h3 : (0 : ℝ) < deg G a := by exact_mod_cast hdeg a
    have h4 : (0 : ℝ) ≤ e G a {x | r x a} := by positivity
    rw [h2] at h4
    exact nonneg_of_mul_nonneg_left h4 h3
  · nlinarith

/-- Consequences at a vertex `v` of degree two with neighbours `a`, `b`. -/
lemma deg_two {V : Type} (G : SimpleGraph V) (r : Setoid V) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (key : ∀ v w, (¬ r v w → (e G v {x | r x w} : ℝ) = α * deg G v) ∧
        (r v w → (e G v {x | r x w} : ℝ) = β * deg G v))
    {v a b : V} (hab : a ≠ b) (hN : G.neighborSet v = {a, b}) :
    (r a b → α = 1 ∧ β = 0 ∧ ¬ r v a) ∧ (¬ r a b → α = 1 / 2) ∧
    (∀ w, ¬ r v w → r a w ∨ r b w) ∧ (¬ r v a → ¬ r v b → β = 0) ∧
    (β = 0 → ¬ r v a ∧ ¬ r v b) := by
  classical
  have hd : deg G v = 2 := by rw [deg, hN, Set.ncard_pair hab]
  have he : ∀ w, e G v {x | r x w} = (if r a w then 1 else 0) + (if r b w then 1 else 0) := by
    intro w
    rw [e, hN]
    by_cases h1 : r a w <;> by_cases h2 : r b w
    · have : ({a, b} ∩ {x | r x w} : Set V) = {a, b} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl) <;> simp_all
      rw [this, Set.ncard_pair hab]; simp [h1, h2]
    · have : ({a, b} ∩ {x | r x w} : Set V) = {a} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · exact absurd h h2
        · rintro rfl; exact ⟨Or.inl rfl, h1⟩
      rw [this, Set.ncard_singleton]; simp [h1, h2]
    · have : ({a, b} ∩ {x | r x w} : Set V) = {b} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · exact absurd h h1
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h2⟩
      rw [this, Set.ncard_singleton]; simp [h1, h2]
    · have : ({a, b} ∩ {x | r x w} : Set V) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, h⟩
        · exact h1 h
        · exact h2 h
      rw [this, Set.ncard_empty]; simp [h1, h2]
  have k1 : ∀ w, ¬ r v w →
      (if r a w then (1:ℝ) else 0) + (if r b w then 1 else 0) = α * 2 := by
    intro w hw
    have := (key v w).1 hw
    rw [he, hd] at this
    push_cast at this
    exact this
  have k2 : ∀ w, r v w →
      (if r a w then (1:ℝ) else 0) + (if r b w then 1 else 0) = β * 2 := by
    intro w hw
    have := (key v w).2 hw
    rw [he, hd] at this
    push_cast at this
    exact this
  have ra : r a a := r.refl' a
  have rb : r b b := r.refl' b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : r b a := r.symm' h
    by_cases hv : r v a
    · have := k2 a hv
      rw [ite_eq_left ra, ite_eq_left h'] at this
      exfalso; linarith
    · have := k1 a hv
      rw [ite_eq_left ra, ite_eq_left h'] at this
      exact ⟨by linarith, by linarith, hv⟩
  · intro h
    have h' : ¬ r b a := fun h2 => h (r.symm' h2)
    by_cases hv : r v a
    · have hv' : ¬ r v b := fun h2 => h (r.trans' (r.symm' hv) h2)
      have := k1 b hv'
      rw [ite_eq_right h, ite_eq_left rb] at this
      linarith
    · have := k1 a hv
      rw [ite_eq_left ra, ite_eq_right h'] at this
      linarith
  · intro w hw
    by_contra hcon
    push Not at hcon
    have := k1 w hw
    rw [ite_eq_right hcon.1, ite_eq_right hcon.2] at this
    linarith
  · intro h1 h2
    have := k2 v (r.refl' v)
    rw [ite_eq_right (fun h => h1 (r.symm' h)), ite_eq_right (fun h => h2 (r.symm' h))] at this
    linarith
  · intro hb
    have := k2 v (r.refl' v)
    rw [hb] at this
    constructor
    · intro h
      rw [ite_eq_left (r.symm' h)] at this
      split_ifs at this <;> linarith
    · intro h
      rw [ite_eq_left (r.symm' h)] at this
      split_ifs at this <;> linarith

/-! ### `b = 1`: the complete graph on two vertices -/

lemma case_one : {r : Setoid (Fin 2) | IsIrreducibleFAT (⊤ : SimpleGraph (Fin 2)) r}.ncard = 1 := by
  have hbot : IsFAT (⊤ : SimpleGraph (Fin 2)) ⊥ := by
    rw [← Setoid.ker_eq_bot_iff.2 (Function.injective_id (α := Fin 2))]
    refine isFAT_ker _ id Function.surjective_id (by simp) 1 (by norm_num) (by norm_num) ?_
    intro v x
    have h1 : (∑ w, if (⊤ : SimpleGraph (Fin 2)).Adj v w ∧ id w = x then 1 else 0 : ℕ) =
        if id v = x then 0 else 1 := by revert v x; decide
    have h2 : (∑ w, if (⊤ : SimpleGraph (Fin 2)).Adj v w then 1 else 0 : ℕ) = 1 := by
      clear h1; revert v; decide
    rw [h1, h2]
    split_ifs <;> norm_num
  rw [Set.ncard_eq_one]
  refine ⟨⊥, ?_⟩
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    exact le_bot_iff.1 (h.2 hbot bot_le)
  · rintro rfl
    exact ⟨hbot, fun s _ _ => bot_le⟩

/-! ### `b = 2`: the cycle of length six -/

/-- The 6-cycle on `ZMod 6`. -/
def C6 : SimpleGraph (ZMod 6) where
  Adj a b := b = a + 1 ∨ b = a - 1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel C6.Adj := fun a b => inferInstanceAs (Decidable (b = a + 1 ∨ b = a - 1))

/-- Residue mod 2. -/
def f2 : ZMod 6 → Fin 2 := fun x => ⟨x.val % 2, Nat.mod_lt _ (by norm_num)⟩
/-- Residue mod 3. -/
def f3 : ZMod 6 → Fin 3 := fun x => ⟨x.val % 3, Nat.mod_lt _ (by norm_num)⟩

lemma C6_nb (v : ZMod 6) : C6.neighborSet v = {v + 1, v - 1} := by
  ext w; simp [C6]

lemma C6_conn : C6.Connected := by
  have h : ∀ n : ℕ, C6.Reachable 0 (n : ZMod 6) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      left; push_cast; rfl
  have h' : ∀ v : ZMod 6, C6.Reachable 0 v := fun v => by
    have := h v.val
    rwa [ZMod.natCast_zmod_val] at this
  exact ⟨fun a b => (h' a).symm.trans (h' b)⟩

lemma fat_f2 : IsFAT C6 (Setoid.ker f2) := by
  refine isFAT_ker _ f2 (by decide) (by simp) 1 (by norm_num) (by norm_num) ?_
  intro v x
  have h1 : (∑ w, if C6.Adj v w ∧ f2 w = x then 1 else 0 : ℕ) = if f2 v = x then 0 else 2 := by
    revert v x; decide
  have h2 : (∑ w, if C6.Adj v w then 1 else 0 : ℕ) = 2 := by clear h1; revert v; decide
  rw [h1, h2]
  split_ifs <;> norm_num

lemma fat_f3 : IsFAT C6 (Setoid.ker f3) := by
  refine isFAT_ker _ f3 (by decide) (by simp) (1/2) (by norm_num) (by norm_num) ?_
  intro v x
  have h1 : (∑ w, if C6.Adj v w ∧ f3 w = x then 1 else 0 : ℕ) = if f3 v = x then 0 else 1 := by
    revert v x; decide
  have h2 : (∑ w, if C6.Adj v w then 1 else 0 : ℕ) = 2 := by clear h1; revert v; decide
  rw [h1, h2]
  split_ifs <;> norm_num

lemma C6_class (r : Setoid (ZMod 6)) (hr : IsFAT C6 r) (hne : r ≠ ⊤) :
    Setoid.ker f2 ≤ r ∨ Setoid.ker f3 ≤ r := by
  have hpm : ∀ v : ZMod 6, v + 1 ≠ v - 1 := by decide
  obtain ⟨α, β, h0, hb, hab, key⟩ := fat_facts C6 C6_conn
    (fun v => by rw [deg, C6_nb, Set.ncard_pair (hpm v)]; norm_num) r hr hne
  have D := fun v => deg_two C6 r h0 hb hab key (hpm v) (C6_nb v)
  have S : ∀ {x y}, r x y → r y x := fun h => r.symm' h
  have T : ∀ {x y z}, r x y → r y z → r x z := fun h h' => r.trans' h h'
  by_cases hA : ∃ v, r (v + 1) (v - 1)
  · left
    obtain ⟨v, hv⟩ := hA
    have hα := ((D v).1 hv).1
    have hall : ∀ v, r (v + 1) (v - 1) := by
      intro v
      by_contra hn
      have := (D v).2.1 hn
      linarith
    have h2 : ∀ v, r (v + 2) v := by
      intro v
      have := hall (v + 1)
      rwa [show v + 1 + 1 = v + 2 by ring, show v + 1 - 1 = v by ring] at this
    have h4 : ∀ v, r (v + 4) v := by
      intro v
      have := T (h2 (v + 2)) (h2 v)
      rwa [show v + 2 + 2 = v + 4 by ring] at this
    intro x y hxy
    have hxy' : f2 x = f2 y := hxy
    have : x = y ∨ x = y + 2 ∨ x = y + 4 := by
      clear hxy; revert x y; decide
    rcases this with rfl | rfl | rfl
    · exact r.refl' _
    · exact h2 _
    · exact h4 _
  · right
    push Not at hA
    have hA2 : ∀ v, ¬ r (v + 2) v := by
      intro v
      have := hA (v + 1)
      rwa [show v + 1 + 1 = v + 2 by ring, show v + 1 - 1 = v by ring] at this
    -- if `v` and `v+3` differ, then `v+1`, being unrelated to `v+3`, ... forces a contradiction
    have h3 : ∀ v, r (v + 3) v := by
      intro v
      by_contra hn
      -- neighbours of `v+3` are `v+4`, `v+2`; one of them is related to `v`
      have a1 := (D (v + 3)).2.2.1 v hn
      rw [show v + 3 + 1 = v + 4 by ring, show v + 3 - 1 = v + 2 by ring] at a1
      rcases a1 with a1 | a1
      · have := hA2 (v + 4)
        rw [show v + 4 + 2 = v by
          have : (6 : ZMod 6) = 0 := by decide
          linear_combination this] at this
        exact this (S a1)
      · exact hA2 v a1
    intro x y hxy
    have hxy' : f3 x = f3 y := hxy
    have : x = y ∨ x = y + 3 := by
      clear hxy; revert x y; decide
    rcases this with rfl | rfl
    · exact r.refl' _
    · exact h3 _

lemma case_two : {r : Setoid (ZMod 6) | IsIrreducibleFAT C6 r}.ncard = 2 := by
  have n2 : Setoid.ker f2 ≠ ⊤ := by
    intro h
    have : (Setoid.ker f2) 0 1 := by rw [h]; trivial
    exact absurd (show f2 0 = f2 1 from this) (by decide)
  have n3 : Setoid.ker f3 ≠ ⊤ := by
    intro h
    have : (Setoid.ker f3) 0 1 := by rw [h]; trivial
    exact absurd (show f3 0 = f3 1 from this) (by decide)
  have n23 : ¬ Setoid.ker f2 ≤ Setoid.ker f3 := by
    intro h
    exact absurd (show f3 0 = f3 2 from h (show f2 0 = f2 2 by decide)) (by decide)
  have n32 : ¬ Setoid.ker f3 ≤ Setoid.ker f2 := by
    intro h
    exact absurd (show f2 0 = f2 3 from h (show f3 0 = f3 3 by decide)) (by decide)
  rw [Set.ncard_eq_two]
  refine ⟨Setoid.ker f2, Setoid.ker f3, fun h => n23 h.le, ?_⟩
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hne : r ≠ ⊤ := by
      rintro rfl
      exact n2 (top_le_iff.1 (h.2 fat_f2 le_top))
    rcases C6_class r h.1 hne with h1 | h1
    · left; exact le_antisymm (h.2 fat_f2 h1) h1
    · right; exact le_antisymm (h.2 fat_f3 h1) h1
  · rintro (rfl | rfl)
    · refine ⟨fat_f2, fun s hs hle => ?_⟩
      have hne : s ≠ ⊤ := by rintro rfl; exact n2 (top_le_iff.1 hle)
      rcases C6_class s hs hne with h1 | h1
      · exact h1
      · exact absurd (h1.trans hle) n32
    · refine ⟨fat_f3, fun s hs hle => ?_⟩
      have hne : s ≠ ⊤ := by rintro rfl; exact n3 (top_le_iff.1 hle)
      rcases C6_class s hs hne with h1 | h1
      · exact absurd (h1.trans hle) n23
      · exact h1

/-! ### `b = n + 2 ≥ 3` -/

/-- Vertices of the graph `G n`: two hubs `c`, `d`, vertices `y i` (`i < n+2`), and for each `j < n`
four vertices `u j, v j, p j, q j`. -/
inductive W (n : ℕ) : Type
  | c : W n
  | d : W n
  | y : Fin (n + 2) → W n
  | u : Fin n → W n
  | v : Fin n → W n
  | p : Fin n → W n
  | q : Fin n → W n
  deriving DecidableEq

open W

/-- `W n` as a sum type. -/
def eqv (n : ℕ) : (Unit ⊕ Unit ⊕ Fin (n + 2) ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n) ≃ W n where
  toFun
    | .inl _ => c
    | .inr (.inl _) => d
    | .inr (.inr (.inl i)) => y i
    | .inr (.inr (.inr (.inl j))) => u j
    | .inr (.inr (.inr (.inr (.inl j)))) => v j
    | .inr (.inr (.inr (.inr (.inr (.inl j))))) => p j
    | .inr (.inr (.inr (.inr (.inr (.inr j))))) => q j
  invFun
    | c => .inl ()
    | d => .inr (.inl ())
    | y i => .inr (.inr (.inl i))
    | u j => .inr (.inr (.inr (.inl j)))
    | v j => .inr (.inr (.inr (.inr (.inl j))))
    | p j => .inr (.inr (.inr (.inr (.inr (.inl j)))))
    | q j => .inr (.inr (.inr (.inr (.inr (.inr j)))))
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl

instance (n : ℕ) : Fintype (W n) := Fintype.ofEquiv _ (eqv n)

lemma sum_W {n : ℕ} (f : W n → ℕ) :
    ∑ w, f w = f c + f d + ∑ i, f (y i) + ∑ j, f (u j) + ∑ j, f (v j)
      + ∑ j, f (p j) + ∑ j, f (q j) := by
  rw [← (eqv n).sum_comp]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [eqv, Equiv.coe_fn_mk]
  ring

/-- Boolean adjacency: `y i ~ c, d`; paths `c - u j - v j - d`; triangles `c, p j, q j`. -/
def adj {n : ℕ} : W n → W n → Bool
  | c, y _ => true
  | y _, c => true
  | d, y _ => true
  | y _, d => true
  | c, u _ => true
  | u _, c => true
  | u i, v j => i = j
  | v i, u j => i = j
  | v _, d => true
  | d, v _ => true
  | c, p _ => true
  | p _, c => true
  | c, q _ => true
  | q _, c => true
  | p i, q j => i = j
  | q i, p j => i = j
  | _, _ => false

/-- The graph with exactly `n + 2` irreducible FAT colorings (`n ≥ 1`). -/
def G (n : ℕ) : SimpleGraph (W n) where
  Adj a b := adj a b = true
  symm := ⟨by rintro (_ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _) <;> simp [adj, eq_comm]⟩
  loopless := ⟨by rintro (_ | _ | _ | _ | _ | _ | _) <;> simp [adj]⟩

instance (n : ℕ) : DecidableRel (G n).Adj := fun a b => inferInstanceAs (Decidable (adj a b = true))

lemma G_adj {n : ℕ} (a b : W n) : (G n).Adj a b ↔ adj a b = true := Iff.rfl

lemma G_conn (n : ℕ) : (G n).Connected := by
  have h : ∀ w : W n, (G n).Reachable c w := by
    have hy : (G n).Reachable c (y 0) := SimpleGraph.Adj.reachable (by simp [G_adj, adj])
    have hd : (G n).Reachable c d :=
      hy.trans (SimpleGraph.Adj.reachable (by simp [G_adj, adj]))
    rintro (_ | _ | i | j | j | j | j)
    · exact SimpleGraph.Reachable.refl _
    · exact hd
    · exact SimpleGraph.Adj.reachable (by simp [G_adj, adj])
    · exact SimpleGraph.Adj.reachable (by simp [G_adj, adj])
    · exact hd.trans (SimpleGraph.Adj.reachable (by simp [G_adj, adj]))
    · exact SimpleGraph.Adj.reachable (by simp [G_adj, adj])
    · exact SimpleGraph.Adj.reachable (by simp [G_adj, adj])
  have : Nonempty (W n) := ⟨c⟩
  exact ⟨fun a b => (h a).symm.trans (h b)⟩

/-- The `i`-th coloring: `c`, the `u j` and all `y k` with `k ≠ i` against the rest. -/
def col {n : ℕ} (i : Fin (n + 2)) : W n → Bool
  | c => true
  | d => false
  | y k => k ≠ i
  | u _ => true
  | v _ => false
  | p _ => false
  | q _ => false

lemma sum_ne {n : ℕ} (i : Fin (n + 2)) : (∑ k, if k = i then 0 else 1 : ℕ) = n + 1 := by
  have h : (∑ k : Fin (n+2), ((if k = i then 0 else 1) + (if k = i then 1 else 0)) : ℕ) = n + 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun k _ => by split_ifs <;> rfl)]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i] at h
  simp only [Finset.mem_univ, ite_true] at h
  omega

lemma fat_col {n : ℕ} (i : Fin (n + 2)) : IsFAT (G n) (Setoid.ker (col i)) := by
  refine isFAT_ker _ (col i) ?_ (by simp) (1/2) (by norm_num) (by norm_num) ?_
  · rintro (_ | _)
    · exact ⟨d, rfl⟩
    · exact ⟨c, rfl⟩
  intro a x
  have h : 2 * (∑ w, if (G n).Adj a w ∧ col i w = x then 1 else 0 : ℕ) =
      ∑ w, if (G n).Adj a w then 1 else 0 := by
    have h1 := sum_ne i
    have h2 : (∑ k : Fin (n+2), if k = i then 1 else 0 : ℕ) = 1 := by simp
    rw [sum_W, sum_W]
    rcases a with _ | _ | k | j | j | j | j <;> cases x <;>
      simp [G_adj, adj, col, h1, h2] <;> omega
  have h' : 2 * ((∑ w, if (G n).Adj a w ∧ col i w = x then 1 else 0 : ℕ) : ℝ) =
      ((∑ w, if (G n).Adj a w then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast h
  rw [← h', Fintype.card_bool]
  split_ifs <;> push_cast <;> ring

lemma nb_y {n : ℕ} (i) : (G n).neighborSet (y i) = {c, d} := by
  ext w; cases w <;> simp [G_adj, adj]
lemma nb_u {n : ℕ} (j) : (G n).neighborSet (u j) = {c, v j} := by
  ext w; cases w <;> simp [G_adj, adj, eq_comm]
lemma nb_v {n : ℕ} (j) : (G n).neighborSet (v j) = {u j, d} := by
  ext w; cases w <;> simp [G_adj, adj, eq_comm]
lemma nb_p {n : ℕ} (j) : (G n).neighborSet (p j) = {c, q j} := by
  ext w; cases w <;> simp [G_adj, adj, eq_comm]
lemma nb_q {n : ℕ} (j) : (G n).neighborSet (q j) = {c, p j} := by
  ext w; cases w <;> simp [G_adj, adj, eq_comm]

lemma deg_d (n : ℕ) : deg (G n) d = 2 * n + 2 := by
  rw [deg_eq, sum_W]
  simp [G_adj, adj]
  omega

lemma G_deg_pos {n : ℕ} (a : W n) : 0 < deg (G n) a := by
  rw [deg_eq, sum_W]
  rcases a with _ | _ | k | j | j | j | j <;> simp [G_adj, adj]

lemma G_class {n : ℕ} (hn : 1 ≤ n) (r : Setoid (W n)) (hr : IsFAT (G n) r) (hne : r ≠ ⊤) :
    ∃ i, r = Setoid.ker (col i) := by
  classical
  obtain ⟨α, β, h0, hb, hab, key⟩ := fat_facts (G n) (G_conn n) G_deg_pos r hr hne
  have S : ∀ {x y}, r x y → r y x := fun h => r.symm' h
  have T : ∀ {x y z}, r x y → r y z → r x z := fun h h' => r.trans' h h'
  have Dy := fun i => deg_two (G n) r h0 hb hab key (by simp) (nb_y i)
  have Du := fun j => deg_two (G n) r h0 hb hab key (by simp) (nb_u j)
  have Dv := fun j => deg_two (G n) r h0 hb hab key (by simp) (nb_v j)
  have Dp := fun j => deg_two (G n) r h0 hb hab key (by simp) (nb_p j)
  have Dq := fun j => deg_two (G n) r h0 hb hab key (by simp) (nb_q j)
  -- the triangle excludes `α = 1`
  have hα : α = 1 / 2 := by
    let j : Fin n := ⟨0, hn⟩
    refine (Dp j).2.1 (fun h => ?_)
    have hβ := ((Dp j).1 h).2.1
    exact ((Dq j).2.2.2.2 hβ).1 (S h)
  have hα1 : α ≠ 1 := by rw [hα]; norm_num
  have hcd : ¬ r c d := fun h => hα1 ((Dy 0).1 h).1
  have hcv : ∀ j, ¬ r c (v j) := fun j h => hα1 ((Du j).1 h).1
  have hud : ∀ j, ¬ r (u j) d := fun j h => hα1 ((Dv j).1 h).1
  have hcq : ∀ j, ¬ r c (q j) := fun j h => hα1 ((Dp j).1 h).1
  have hcp : ∀ j, ¬ r c (p j) := fun j h => hα1 ((Dq j).1 h).1
  -- the hub `d` excludes three classes
  have hy0 : r (y 0) c ∨ r (y 0) d := by
    by_contra hcon
    push Not at hcon
    have hβ := (Dy 0).2.2.2.1 hcon.1 hcon.2
    have hyy : ∀ i, r (y i) (y 0) := by
      intro i
      by_contra hi
      have h1 := (Dy 0).2.2.2.2 hβ
      rcases (Dy i).2.2.1 _ hi with h | h
      · exact h1.1 (S h)
      · exact h1.2 (S h)
    have h1 := (key d (y 0)).1 (fun h => hcon.2 (S h))
    rw [deg_d, hα] at h1
    have h2 : n + 2 ≤ e (G n) d {x | r x (y 0)} := by
      rw [e_eq, sum_W]
      have : (∑ i, if (G n).Adj d (y i) ∧ r (y i) (y 0) then 1 else 0 : ℕ) = n + 2 := by
        simp [G_adj, adj, hyy]
      omega
    have h3 : ((n + 2 : ℕ) : ℝ) ≤ e (G n) d {x | r x (y 0)} := by exact_mod_cast h2
    rw [h1] at h3
    push_cast at h3
    linarith
  have two : ∀ w, r c w ∨ r d w := by
    intro w
    by_cases h : r (y 0) w
    · rcases hy0 with h1 | h1
      · exact Or.inl (T (S h1) h)
      · exact Or.inr (T (S h1) h)
    · exact (Dy 0).2.2.1 w h
  have hdc : (∑ i, if r (y i) c then 1 else 0 : ℕ) = n + 1 := by
    have h1 := (key d c).1 (fun h => hcd (S h))
    rw [deg_d, hα, e_eq, sum_W] at h1
    have hvc : ∀ j, ¬ r (v j) c := fun j h => hcv j (S h)
    simp only [G_adj, adj, hvc] at h1
    simp only [Bool.false_eq_true, false_and, and_false, ite_false, true_and,
      Finset.sum_const_zero, add_zero, zero_add] at h1
    have : ((∑ i, if r (y i) c then 1 else 0 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      rw [h1]; push_cast; ring
    exact_mod_cast this
  -- exactly one `y i` is not in the class of `c`
  have hone : (Finset.univ.filter (fun i => ¬ r (y i) c)).card = 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n+2))))
      (fun i => r (y i) c)
    rw [Finset.card_filter (fun i => r (y i) c), hdc] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hone
  have hi' : ∀ k, ¬ r (y k) c ↔ k = i := by
    intro k
    have : k ∈ Finset.univ.filter (fun i => ¬ r (y i) c) ↔ k ∈ ({i} : Finset _) := by rw [hi]
    simpa using this
  have hcol : ∀ w, r c w ↔ col i w = true := by
    rintro (_ | _ | k | j | j | j | j)
    · simp only [col, iff_true]; exact r.refl' _
    · simp only [col, Bool.false_eq_true, iff_false]; exact hcd
    · have h2 : r c (y k) ↔ r (y k) c := ⟨S, S⟩
      have h1 := hi' k
      simp only [col, decide_eq_true_eq, ne_eq]
      rw [h2]
      tauto
    · simp only [col, iff_true]
      exact (two _).resolve_right (fun h => hud j (S h))
    · simp only [col, Bool.false_eq_true, iff_false]; exact hcv j
    · simp only [col, Bool.false_eq_true, iff_false]; exact hcp j
    · simp only [col, Bool.false_eq_true, iff_false]; exact hcq j
  refine ⟨i, ?_⟩
  ext a b
  rw [Setoid.ker_def]
  constructor
  · intro h
    rw [Bool.eq_iff_iff, ← hcol, ← hcol]
    exact ⟨fun h1 => T h1 h, fun h1 => T h1 (S h)⟩
  · intro h
    rw [Bool.eq_iff_iff, ← hcol, ← hcol] at h
    rcases two a with ha | ha
    · exact T (S ha) (h.1 ha)
    · rcases two b with hb' | hb'
      · exact T (S (h.2 hb')) hb'
      · exact T (S ha) hb'

lemma col_ne_top {n : ℕ} (i : Fin (n + 2)) : Setoid.ker (col i) ≠ ⊤ := by
  intro h
  have : (Setoid.ker (col i)) c d := by rw [h]; trivial
  exact absurd (show col i c = col i d from this) (by simp [col])

lemma col_le {n : ℕ} {i k : Fin (n + 2)} (h : Setoid.ker (col i) ≤ Setoid.ker (col k)) :
    i = k := by
  by_contra hne
  have h1 : (Setoid.ker (col i)) c (y k) := by
    rw [Setoid.ker_def]; simp [col, Ne.symm hne]
  have h2 := h h1
  rw [Setoid.ker_def] at h2
  simp [col] at h2

lemma case_big {n : ℕ} (hn : 1 ≤ n) :
    {r : Setoid (W n) | IsIrreducibleFAT (G n) r}.ncard = n + 2 := by
  have hset : {r : Setoid (W n) | IsIrreducibleFAT (G n) r} =
      Set.range (fun i : Fin (n + 2) => Setoid.ker (col (n := n) i)) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro h
      have hne : r ≠ ⊤ := by
        rintro rfl
        exact col_ne_top 0 (top_le_iff.1 (h.2 (fat_col 0) le_top))
      obtain ⟨i, hi⟩ := G_class hn r h.1 hne
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨fat_col i, fun s hs hle => ?_⟩
      have hne : s ≠ ⊤ := by rintro rfl; exact col_ne_top i (top_le_iff.1 hle)
      obtain ⟨k, rfl⟩ := G_class hn s hs hne
      rw [col_le hle]
  have hinj : Function.Injective (fun i : Fin (n + 2) => Setoid.ker (col (n := n) i)) :=
    fun i k h => col_le (le_of_eq h)
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  simp

theorem solution : Statement := by
  intro b hb
  rcases b with _ | _ | _ | n
  · omega
  · exact ⟨Fin 2, inferInstance, ⊤, SimpleGraph.connected_top, by simp, case_one⟩
  · exact ⟨ZMod 6, inferInstance, C6, C6_conn, by simp [ZMod.card], case_two⟩
  · refine ⟨W (n + 1), inferInstance, G (n + 1), G_conn _, ?_, case_big (by omega)⟩
    have : Nontrivial (W (n + 1)) := ⟨c, d, by simp⟩
    exact Fintype.one_lt_card

end Swarm
