import FormalConjectures.ErdosProblems.«1172»

/-!
# Erdős problem 1172, part 1, from the Erdős–Rado theorem

We prove `(2 ^ κ)⁺ → (κ⁺)²₂` by the partition-tree argument and deduce part 1.
-/

namespace Swarm

open Cardinal Ordinal Set

universe u

section ErdosRado

variable {X I : Type u} [Inhabited X] [LinearOrder I] [WellFoundedLT I] (c : X → X → Prop)

/-- An element realising a prescribed type, if there is one. -/
noncomputable def pick (S : Set (X × Prop)) : X :=
  open Classical in
  if h : ∃ z, ∀ a ∈ S, z ≠ a.1 ∧ (c a.1 z ↔ a.2) then h.choose else default

lemma pick_spec {S : Set (X × Prop)} (h : ∃ z, ∀ a ∈ S, z ≠ a.1 ∧ (c a.1 z ↔ a.2)) :
    ∀ a ∈ S, pick c S ≠ a.1 ∧ (c a.1 (pick c S) ↔ a.2) := by
  unfold pick
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The branch of the Erdős–Rado partition tree leading to `y`. -/
noncomputable def br (y : X) : I → X :=
  wellFounded_lt.fix (r := ((· < ·) : I → I → Prop)) (fun ξ ih =>
    pick c {a | ∃ (η : I) (h : η < ξ), a = (ih η h, c (ih η h) y)})

lemma br_eq (y : X) (ξ : I) :
    br c y ξ = pick c {a | ∃ (η : I) (_ : η < ξ), a = (br c y η, c (br c y η) y)} := by
  unfold br
  rw [WellFounded.fix_eq]

lemma br_congr {y y' : X} {ξ : I} (h : ∀ η < ξ, (c (br c y η) y ↔ c (br c y' η) y')) :
    ∀ ζ ≤ ξ, br c y ζ = br c y' ζ := by
  intro ζ
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    intro hζ
    rw [br_eq, br_eq c y']
    congr 1
    ext a
    refine exists_congr fun η => exists_congr fun hη => ?_
    have h1 := ih η hη (hη.le.trans hζ)
    have h2 := propext (h η (hη.trans_le hζ))
    rw [h2, h1]

lemma br_spec {y : X} (hy : ∀ ξ : I, br c y ξ ≠ y) {η ξ : I} (h : η < ξ) :
    br c y ξ ≠ br c y η ∧ (c (br c y η) (br c y ξ) ↔ c (br c y η) y) := by
  have := pick_spec c (S := {a | ∃ (η : I) (_ : η < ξ), a = (br c y η, c (br c y η) y)})
    ⟨y, by rintro _ ⟨η, _, rfl⟩; exact ⟨(hy η).symm, Iff.rfl⟩⟩ _ ⟨η, h, rfl⟩
  rw [← br_eq] at this
  exact this

lemma exists_not_hit (hX : #(Σ ξ : I, (Iio ξ → Prop)) < #X) :
    ∃ y : X, ∀ ξ : I, br c y ξ ≠ y := by
  by_contra! H
  choose f hf using H
  refine hX.not_ge (mk_le_of_injective
    (f := fun y => (⟨f y, fun η => c (br c y η.1) y⟩ : Σ ξ : I, (Iio ξ → Prop))) ?_)
  intro y y' h
  have key : ∀ (ξ ξ' : I) (g : I → Prop) (g' : I → Prop),
      ((⟨ξ, fun η => g η.1⟩ : Σ ξ : I, (Iio ξ → Prop)) = ⟨ξ', fun η => g' η.1⟩) →
      ξ = ξ' ∧ ∀ η < ξ, (g η ↔ g' η) := by
    intro ξ ξ' g g' h
    obtain rfl : ξ = ξ' := congrArg Sigma.fst h
    refine ⟨rfl, fun η hη => ?_⟩
    have := eq_of_heq (Sigma.mk.inj h).2
    exact iff_of_eq (congrFun this ⟨η, hη⟩)
  obtain ⟨h1, h2⟩ := key _ _ (fun η => c (br c y η) y) (fun η => c (br c y' η) y') h
  rw [← hf y, ← hf y', ← h1]
  exact br_congr c h2 _ le_rfl

end ErdosRado

/-- **Erdős–Rado**, two colours: `(2 ^ κ)⁺ → (κ⁺)²₂`. -/
theorem erdos_rado_two {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hX : 2 ^ κ < #X)
    (red blue : SimpleGraph X) (hrb : IsCompl red blue) :
    ∃ S : Set X, Order.succ κ ≤ #S ∧ (red.IsClique S ∨ blue.IsClique S) := by
  have hne : Nonempty X := mk_ne_zero_iff.1 (ne_of_gt (lt_of_le_of_lt zero_le hX))
  let _ : Inhabited X := ⟨hne.some⟩
  let I := (Order.succ κ).ord.ToType
  have hI : #I = Order.succ κ := by simp [I]
  have hsm : ∀ ξ : I, #(Iio ξ) ≤ κ := fun ξ => by
    have := mk_Iio_lt ξ (by rw [hI]; simp [I])
    rw [hI] at this
    exact Order.lt_succ_iff.1 this
  have hcard : #(Σ ξ : I, (Iio ξ → Prop)) < #X := by
    refine lt_of_le_of_lt ?_ hX
    rw [mk_sigma]
    calc _ ≤ Cardinal.sum (fun _ : I => (2 : Cardinal.{u}) ^ κ) := by
            refine sum_le_sum _ _ fun ξ => ?_
            rw [mk_arrow, mk_Prop, Cardinal.lift_ofNat, Cardinal.lift_uzero]
            exact power_le_power_left two_ne_zero (hsm ξ)
      _ = Order.succ κ * 2 ^ κ := by rw [sum_const', hI]
      _ ≤ 2 ^ κ * 2 ^ κ := mul_le_mul_left (Order.succ_le_of_lt (cantor κ)) _
      _ = 2 ^ κ := mul_eq_self (hκ.trans (cantor κ).le)
  obtain ⟨y, hy⟩ := exists_not_hit (I := I) red.Adj hcard
  set p : I → X := br red.Adj y
  have hp : ∀ {η ξ : I}, η < ξ → p ξ ≠ p η ∧ (red.Adj (p η) (p ξ) ↔ red.Adj (p η) y) :=
    fun h => br_spec red.Adj hy h
  have hinj : Function.Injective p := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab.symm (hp h).1
    · exact h
    · exact absurd hab (hp h).1
  let R : Set I := {η | red.Adj (p η) y}
  have hor : Order.succ κ ≤ #R ∨ Order.succ κ ≤ #(Rᶜ : Set I) := by
    by_contra! H
    have h1 := add_lt_of_lt (hκ.trans (Order.le_succ κ)) H.1 H.2
    rw [mk_sum_compl, hI] at h1
    exact h1.false
  have hblue : ∀ {a b : X}, a ≠ b → ¬ red.Adj a b → blue.Adj a b := by
    intro a b hab hn
    have : (red ⊔ blue).Adj a b := by rw [hrb.sup_eq_top]; simpa using hab
    exact ((SimpleGraph.sup_adj red blue a b).mp this).resolve_left hn
  rcases hor with h | h
  · refine ⟨p '' R, by rwa [mk_image_eq hinj], Or.inl ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rcases lt_trichotomy a b with h | h | h
    · exact (hp h).2.2 ha
    · exact absurd (congrArg p h) hab
    · exact ((hp h).2.2 hb).symm
  · refine ⟨p '' Rᶜ, by rwa [mk_image_eq hinj], Or.inr ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rcases lt_trichotomy a b with h | h | h
    · exact hblue hab fun h' => ha ((hp h).2.1 h')
    · exact absurd (congrArg p h) hab
    · exact (hblue hab.symm fun h' => hb ((hp h).2.1 h')).symm

/-- A set of ordinals of cardinality `≥ c` contains a subset of any type `≤ c.ord`. -/
lemma exists_subset_type {α : Ordinal.{u}} {S : Set α.ToType} {c : Cardinal.{u}}
    (hS : c ≤ #S) {β : Ordinal.{u}} (hβ : β ≤ c.ord) :
    ∃ s ⊆ S, typeLT s = β := by
  have h1 : typeLT β.ToType ≤ typeLT S := by
    rw [type_toType]
    refine hβ.trans (ord_le.2 ?_)
    rwa [card_type]
  obtain ⟨f⟩ := type_le_iff'.1 h1
  refine ⟨range fun b => (f b : α.ToType), ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact (f b).2
  · conv_rhs => rw [← type_toType β]
    symm
    refine type_eq.2 ⟨⟨Equiv.ofInjective _ (Subtype.val_injective.comp f.injective), ?_⟩⟩
    intro a b
    exact f.map_rel_iff

theorem solution.{u_1} : type_of% @Erdos1172.erdos_1172.part1.{u_1} := by
  intro hG red blue hrb
  have h11 : (1 : Ordinal.{0}) + 1 = 2 := one_add_one_eq_two
  have h11' : (1 : Ordinal.{u_1}) + 1 = 2 := one_add_one_eq_two
  have h20 : (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2 := by
    rw [hG 1, Order.succ_eq_add_one, h11]
  have h2 : (2 : Cardinal.{u_1}) ^ ℵ_ 1 = ℵ_ 2 := by
    simpa using congrArg Cardinal.lift.{u_1, 0} h20
  have h12 : Order.succ (ℵ_ (1 : Ordinal.{u_1})) = ℵ_ 2 := by
    rw [succ_aleph, h11']
  obtain ⟨S, hS, hc⟩ := erdos_rado_two (X := (ω_ 3).ToType) (κ := ℵ_ 1) (aleph0_le_aleph 1)
    (by rw [h2, mk_toType, card_omega]; exact aleph_lt_aleph.2 (by exact_mod_cast (by norm_num : (2:ℕ) < 3))) red blue hrb
  rw [h12] at hS
  rcases hc with hc | hc
  · obtain ⟨s, hs, ht⟩ := exists_subset_type hS (β := ω_ 2) (by rw [ord_aleph])
    exact Or.inl ⟨s, hc.subset hs, ht⟩
  · obtain ⟨s, hs, ht⟩ := exists_subset_type hS (β := ω_ 1 + 2) (by
      rw [ord_aleph]
      have h : ω_ 1 < ω_ 2 := omega_lt_omega.2 (by exact_mod_cast (by norm_num : (1:ℕ) < 2))
      exact ((isPrincipal_add_omega 2) h (lt_of_lt_of_le (ofNat_lt_omega0 2) (omega0_le_omega 2))).le)
    exact Or.inr ⟨s, hc.subset hs, ht⟩

end Swarm
