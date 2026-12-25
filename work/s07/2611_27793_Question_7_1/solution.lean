import Mathlib

namespace Swarm

/-- A family `F` of graphs on `Fin n` is `H`-intersecting if for every two members `G₁, G₂`
the intersection `G₁ ∩ G₂` contains a (not necessarily induced) copy of `H`. -/
def IsHIntersecting {V : Type} (H : SimpleGraph V) {n : ℕ}
    (F : Finset (SimpleGraph (Fin n))) : Prop :=
  ∀ G₁ ∈ F, ∀ G₂ ∈ F, H.IsContained (G₁ ⊓ G₂)

/-- The density `|F| / 2^(n choose 2)` of a family of graphs on `Fin n`. -/
noncomputable def density {n : ℕ} (F : Finset (SimpleGraph (Fin n))) : ℝ :=
  (F.card : ℝ) / 2 ^ (n.choose 2)

/-- `d` is the maximum density of an `H`-intersecting family of graphs on `Fin n`. -/
def IsMaxDensity {V : Type} (H : SimpleGraph V) (n : ℕ) (d : ℝ) : Prop :=
  IsGreatest {x : ℝ | ∃ F : Finset (SimpleGraph (Fin n)), IsHIntersecting H F ∧ x = density F} d

/-- A graph is vertex-transitive if its automorphism group acts transitively on the vertices. -/
def IsVertexTransitive {V : Type} (H : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : H ≃g H, φ u = v

/-- Question 7.1 of arXiv:2611.27793 (Fang, Huang), read as a conjecture: for a connected finite
graph `H`, the maximum density of an `H`-intersecting family of graphs on `[n]` is precisely
`2^(-e(H))` for every `n ≥ |V(H)|`, if and only if `H` is vertex-transitive. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    ((∀ n : ℕ, Fintype.card V ≤ n → IsMaxDensity H n ((2 : ℝ) ^ (-(H.edgeSet.ncard : ℤ)))) ↔
      IsVertexTransitive H)

/-- Adjacent (or equal) positions in the ladder: same column, or same row and
consecutive columns. -/
def Lad (p q : ℕ × Bool) : Prop :=
  p.1 = q.1 ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

lemma Lad.symm {p q : ℕ × Bool} (h : Lad p q) : Lad q p := by
  unfold Lad at *
  rcases h with h | ⟨h, h' | h'⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨h.symm, Or.inr h'⟩
  · exact Or.inr ⟨h.symm, Or.inl h'⟩

/-- `f` restricts to a fixed-point-free involution (a perfect matching) of `S`. -/
def PM {α : Type} (S : Finset α) (f : α → α) : Prop :=
  ∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x

/-- The union of two perfect matchings `f, g` of a set of size `2m` embeds in the `2 × m` ladder,
with a prescribed edge of `g` as the last rung. -/
lemma ladder {α : Type} [DecidableEq α] (m : ℕ) :
    ∀ (S : Finset α) (f g : α → α), S.card = 2 * m → PM S f → PM S g → ∀ y ∈ S,
      ∃ p : α → ℕ × Bool, Set.InjOn p S ∧ (∀ x ∈ S, (p x).1 < m) ∧
        (∀ x ∈ S, Lad (p x) (p (f x))) ∧ (∀ x ∈ S, Lad (p x) (p (g x))) ∧
        (p y).1 + 1 = m ∧ (p (g y)).1 + 1 = m := by
  induction m with
  | zero =>
    intro S f g hc _ _ y hy
    have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa using hc)
    rw [hS] at hy
    simp at hy
  | succ m ih =>
    intro S f g hc hf hg y hy
    obtain ⟨hz, hzy, hgz⟩ := hg y hy
    set z := g y with hzdef
    set S' := (S.erase y).erase z with hS'
    have hmem : ∀ x, x ∈ S' ↔ x ≠ z ∧ x ≠ y ∧ x ∈ S := by
      intro x; simp [hS', Finset.mem_erase]
    have hc' : S'.card = 2 * m := by
      rw [hS', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzy, hz⟩),
        Finset.card_erase_of_mem hy, hc]
      omega
    have hg' : PM S' g := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := (hmem x).1 hx
      obtain ⟨g1, g2, g3⟩ := hg x h3
      refine ⟨(hmem _).2 ⟨fun h => h2 ?_, fun h => h1 ?_, g1⟩, g2, g3⟩
      · rw [← g3, h, hgz]
      · rw [← g3, h]
    -- extending a placement of `S'` by a last column holding `y` and `z`
    have key : ∀ (p : α → ℕ × Bool) (r : Bool), Set.InjOn p S' → (∀ x ∈ S', (p x).1 < m) →
        (∀ x ∈ S', Lad (p x) (p (g x))) →
        (∀ x ∈ S', f x ∈ S' → Lad (p x) (p (f x))) →
        (f y ∈ S' → p (f y) = (m - 1, r)) → (f z ∈ S' → p (f z) = (m - 1, !r)) →
        ∃ p : α → ℕ × Bool, Set.InjOn p S ∧ (∀ x ∈ S, (p x).1 < m + 1) ∧
        (∀ x ∈ S, Lad (p x) (p (f x))) ∧ (∀ x ∈ S, Lad (p x) (p (g x))) ∧
        (p y).1 + 1 = m + 1 ∧ (p z).1 + 1 = m + 1 := by
      intro p r hinj hlt hpg hpf hfy hfz
      let q : α → ℕ × Bool := fun x => if x = y then (m, r) else if x = z then (m, !r) else p x
      have qy : q y = (m, r) := by simp [q]
      have qz : q z = (m, !r) := by simp [q, hzy]
      have qo : ∀ x ∈ S', q x = p x := by
        intro x hx
        obtain ⟨h1, h2, _⟩ := (hmem x).1 hx
        simp [q, h1, h2]
      have cases3 : ∀ x ∈ S, x = y ∨ x = z ∨ x ∈ S' := by
        intro x hx
        by_cases h1 : x = y
        · exact Or.inl h1
        by_cases h2 : x = z
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ((hmem x).2 ⟨h2, h1, hx⟩))
      have hfyL : Lad (q y) (q (f y)) := by
        rcases cases3 _ (hf y hy).1 with h | h | h
        · exact absurd h (hf y hy).2.1
        · rw [h, qy, qz]; exact Or.inl rfl
        · have := hlt _ h
          rw [qo _ h, hfy h, qy]
          exact Or.inr ⟨rfl, Or.inr (by simp only; omega)⟩
      have hfzL : Lad (q z) (q (f z)) := by
        rcases cases3 _ (hf z hz).1 with h | h | h
        · rw [h, qy, qz]; exact Or.inl rfl
        · exact absurd h (hf z hz).2.1
        · have := hlt _ h
          rw [qo _ h, hfz h, qz]
          exact Or.inr ⟨rfl, Or.inr (by simp only; omega)⟩
      refine ⟨q, ?_, ?_, ?_, ?_, by rw [qy], by rw [qz]⟩
      · intro a ha b hb hab
        rcases cases3 a ha with h | h | h <;> rcases cases3 b hb with h' | h' | h'
        · rw [h, h']
        · rw [h, h', qy, qz] at hab; simp at hab
        · have := hlt _ h'
          rw [h, qy, qo _ h'] at hab; rw [← hab] at this; simp at this
        · rw [h, h', qy, qz] at hab; simp at hab
        · rw [h, h']
        · have := hlt _ h'
          rw [h, qz, qo _ h'] at hab; rw [← hab] at this; simp at this
        · have := hlt _ h
          rw [h', qy, qo _ h] at hab; rw [hab] at this; simp at this
        · have := hlt _ h
          rw [h', qz, qo _ h] at hab; rw [hab] at this; simp at this
        · rw [qo _ h, qo _ h'] at hab
          exact hinj h h' hab
      · intro x hx
        rcases cases3 x hx with h | h | h
        · rw [h, qy]; simp
        · rw [h, qz]; simp
        · rw [qo _ h]; exact Nat.lt_succ_of_lt (hlt _ h)
      · intro x hx
        rcases cases3 x hx with h | h | h
        · rw [h]; exact hfyL
        · rw [h]; exact hfzL
        · rcases cases3 _ (hf x hx).1 with h' | h' | h'
          · have : x = f y := by rw [← h', (hf x hx).2.2]
            rw [h', this]; exact hfyL.symm
          · have : x = f z := by rw [← h', (hf x hx).2.2]
            rw [h', this]; exact hfzL.symm
          · rw [qo _ h, qo _ h']; exact hpf x h h'
      · intro x hx
        rcases cases3 x hx with h | h | h
        · rw [h, ← hzdef, qy, qz]; exact Or.inl rfl
        · rw [h, hgz, qy, qz]; exact Or.inl rfl
        · rw [qo _ h, qo _ (hg' x h).1]; exact hpg x h
    by_cases hfyz : f y = z
    · have hfzy : f z = y := by rw [← hfyz, (hf y hy).2.2]
      have hf' : PM S' f := by
        intro x hx
        obtain ⟨h1, h2, h3⟩ := (hmem x).1 hx
        obtain ⟨g1, g2, g3⟩ := hf x h3
        refine ⟨(hmem _).2 ⟨fun h => h2 ?_, fun h => h1 ?_, g1⟩, g2, g3⟩
        · rw [← g3, h, hfzy]
        · rw [← g3, h, hfyz]
      have n1 : f y ∉ S' := by rw [hfyz, hmem]; tauto
      have n2 : f z ∉ S' := by rw [hfzy, hmem]; tauto
      rcases S'.eq_empty_or_nonempty with he | ⟨w, hw⟩
      · refine key (fun _ => (0, false)) true ?_ ?_ ?_ ?_ (fun h => absurd h n1)
          (fun h => absurd h n2) <;> simp [he]
      · obtain ⟨p, h1, h2, h3, h4, -, -⟩ := ih S' f g hc' hf' hg' w hw
        exact key p true h1 h2 h4 (fun x hx _ => h3 x hx) (fun h => absurd h n1)
          (fun h => absurd h n2)
    · obtain ⟨a1, a2, a3⟩ := hf y hy
      obtain ⟨b1, b2, b3⟩ := hf z hz
      set a := f y with ha
      set b := f z with hb
      have hbny : b ≠ y := fun h => hfyz (by rw [ha, ← h, b3])
      have hab : a ≠ b := fun h => hzy (by rw [← b3, ← h, a3])
      have haS : a ∈ S' := (hmem a).2 ⟨hfyz, a2, a1⟩
      have hbS : b ∈ S' := (hmem b).2 ⟨b2, hbny, b1⟩
      let f' : α → α := fun x => if x = a then b else if x = b then a else f x
      have fa : f' a = b := by simp [f']
      have fb : f' b = a := by simp [f', hab.symm]
      have fo : ∀ x, x ≠ a → x ≠ b → f' x = f x := by
        intro x h1 h2; simp [f', h1, h2]
      have hf' : PM S' f' := by
        intro x hx
        by_cases h1 : x = a
        · subst h1; rw [fa, fb]; exact ⟨hbS, hab.symm, rfl⟩
        by_cases h2 : x = b
        · rw [h2, fb, fa]; exact ⟨haS, hab, rfl⟩
        obtain ⟨x1, x2, x3⟩ := (hmem x).1 hx
        obtain ⟨g1, g2, g3⟩ := hf x x3
        have e1 : f x ≠ a := fun h => x2 (by rw [← g3, h, a3])
        have e2 : f x ≠ b := fun h => x1 (by rw [← g3, h, b3])
        rw [fo x h1 h2, fo _ e1 e2]
        refine ⟨(hmem _).2 ⟨fun h => h2 ?_, fun h => h1 ?_, g1⟩, g2, g3⟩
        · rw [← g3, h]
        · rw [← g3, h]
      obtain ⟨p, h1, h2, h3, h4, h5, h6⟩ := ih S' g f' hc' hg' hf' a haS
      rw [fa] at h6
      have hne : (p a).2 ≠ (p b).2 := fun h =>
        hab (h1 haS hbS (Prod.ext (by omega) h))
      refine key p (p a).2 h1 h2 h3 ?_ (fun _ => Prod.ext (by simp only; omega) rfl)
        (fun _ => Prod.ext (by simp only; omega) ?_)
      · intro x hx hfx
        have e1 : x ≠ a := by
          rintro rfl; rw [a3, hmem] at hfx; tauto
        have e2 : x ≠ b := by
          intro h; rw [h, b3, hmem] at hfx; tauto
        have := h4 x hx
        rwa [fo x e1 e2] at this
      · revert hne; cases (p a).2 <;> cases (p b).2 <;> simp

/-- Every involution of a set of even size extends to a fixed-point-free one. -/
lemma extend {α : Type} [DecidableEq α] [Fintype α] (hα : Even (Fintype.card α)) (k : ℕ) :
    ∀ f : Equiv.Perm α, f * f = 1 → (Finset.univ.filter fun x => f x = x).card = k →
      ∃ g : Equiv.Perm α, g * g = 1 ∧ (∀ x, g x ≠ x) ∧ ∀ x, f x ≠ x → g x = f x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hf hk
    have hff : ∀ x, f (f x) = x := fun x => by
      have := congrArg (fun e : Equiv.Perm α => e x) hf
      simpa using this
    by_cases h0 : ∀ x, f x ≠ x
    · exact ⟨f, hf, h0, fun _ _ => rfl⟩
    push Not at h0
    obtain ⟨a, ha⟩ := h0
    have hpar : Even (Finset.univ.filter fun x => f x = x).card := by
      have hit : (⇑f)^[2 ^ 1] = id := by
        funext x
        simp [hff]
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h1 := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hit
      have h2 : Fintype.card (Function.fixedPoints ⇑f) =
          (Finset.univ.filter fun x => f x = x).card := by
        rw [← Set.toFinset_card]
        congr 1
        ext x
        simp [Function.mem_fixedPoints, Function.IsFixedPt]
      rw [h2] at h1
      rw [Nat.even_iff] at hα ⊢
      exact h1.symm.trans hα
    have hain : a ∈ Finset.univ.filter fun x => f x = x := by simp [ha]
    have h1lt : 1 < (Finset.univ.filter fun x => f x = x).card := by
      have := Finset.card_pos.2 ⟨a, hain⟩
      obtain ⟨c, hc⟩ := hpar
      omega
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne h1lt a
    have hb' : f b = b := by simpa using hb
    let f₁ := f * Equiv.swap a b
    have e1 : f₁ a = b := by simp [f₁, hb']
    have e2 : f₁ b = a := by simp [f₁, ha]
    have e3 : ∀ x, x ≠ a → x ≠ b → f₁ x = f x := by
      intro x h1 h2; simp [f₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hf₁ : f₁ * f₁ = 1 := by
      ext x
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases h1 : x = a
      · rw [h1, e1, e2]
      by_cases h2 : x = b
      · rw [h2, e2, e1]
      have h3 : f x ≠ a := fun h => h1 (by rw [← hff x, h, ha])
      have h4 : f x ≠ b := fun h => h2 (by rw [← hff x, h, hb'])
      rw [e3 x h1 h2, e3 _ h3 h4, hff]
    have hlt : (Finset.univ.filter fun x => f₁ x = x).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨a, hain, by simp [e1, hba]⟩
      intro x hx
      have hx' : f₁ x = x := by simpa using hx
      by_cases h1 : x = a
      · rw [h1]; exact hain
      by_cases h2 : x = b
      · rw [h2]; exact hb
      rw [e3 x h1 h2] at hx'
      simpa using hx'
    obtain ⟨g, g1, g2, g3⟩ := ih _ hlt f₁ hf₁ rfl
    refine ⟨g, g1, g2, fun x hx => ?_⟩
    have h1 : x ≠ a := fun h => hx (h ▸ ha)
    have h2 : x ≠ b := fun h => hx (h ▸ hb')
    rw [g3 x (by rwa [e3 x h1 h2]), e3 x h1 h2]

/-- The complement of the prism `C₇ × K₂`: `u, v` are adjacent iff `u - v` is not
`(0,0), (±1,0), (0,1)`. -/
def H₀ : SimpleGraph (ZMod 7 × ZMod 2) where
  Adj u v := u - v ≠ (0, 0) ∧ u - v ≠ (1, 0) ∧ u - v ≠ (-1, 0) ∧ u - v ≠ (0, 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel H₀.Adj := fun u v => by unfold H₀; infer_instance

lemma H₀_connected : H₀.Connected := by
  have : Nonempty (ZMod 7 × ZMod 2) := ⟨0⟩
  refine ⟨fun u v => ?_⟩
  have h : ∀ u v : ZMod 7 × ZMod 2, ∃ w, H₀.Adj u w ∧ H₀.Adj w v := by decide +kernel
  obtain ⟨w, h1, h2⟩ := h u v
  exact h1.reachable.trans h2.reachable

lemma H₀_transitive : IsVertexTransitive H₀ := by
  intro u v
  refine ⟨⟨Equiv.addRight (v - u), ?_⟩, by simp⟩
  intro a b
  change H₀.Adj (a + (v - u)) (b + (v - u)) ↔ H₀.Adj a b
  unfold H₀
  simp only [add_sub_add_right_eq_sub]

lemma H₀_edges : H₀.edgeSet.ncard = 70 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h := H₀.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, H₀.degree v = 140 := by decide +kernel
  omega

/-- The graph whose complement is the matching given by an involution `f`. -/
def coMatching (f : Equiv.Perm (Fin 14)) : SimpleGraph (Fin 14) where
  Adj x y := x ≠ y ∧ f x ≠ y ∧ f y ≠ x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma perm_invol {f : Equiv.Perm (Fin 14)} (hf : f * f = 1) (x : Fin 14) : f (f x) = x := by
  have := congrArg (fun e : Equiv.Perm (Fin 14) => e x) hf
  simpa using this

lemma coMatching_inj {f g : Equiv.Perm (Fin 14)} (hf : f * f = 1) (hg : g * g = 1)
    (h : coMatching f = coMatching g) : f = g := by
  have key : ∀ x y, x ≠ y → (f x = y ↔ g x = y) := by
    intro x y hxy
    have h1 : (coMatching f).Adj x y ↔ (coMatching g).Adj x y := by rw [h]
    have h2 : f y = x ↔ f x = y :=
      ⟨fun e => by rw [← e, perm_invol hf], fun e => by rw [← e, perm_invol hf]⟩
    have h3 : g y = x ↔ g x = y :=
      ⟨fun e => by rw [← e, perm_invol hg], fun e => by rw [← e, perm_invol hg]⟩
    simp only [coMatching, ne_eq, h2, h3] at h1
    tauto
  ext1 x
  by_cases hx : f x = x
  · by_contra hne
    have : g x ≠ x := fun e => hne (hx.trans e.symm)
    exact this (((key x (g x) this.symm).2 rfl).symm.trans hx)
  · exact ((key x (f x) (Ne.symm hx)).1 rfl).symm

lemma contained {f g : Equiv.Perm (Fin 14)} (hf : f * f = 1) (hg : g * g = 1) :
    H₀.IsContained (coMatching f ⊓ coMatching g) := by
  obtain ⟨f', f1, f2, f3⟩ := extend (by decide) _ f hf rfl
  obtain ⟨g', g1, g2, g3⟩ := extend (by decide) _ g hg rfl
  obtain ⟨p, p1, p2, p3, p4, -, -⟩ := ladder 7 (Finset.univ : Finset (Fin 14)) f' g' (by simp)
    (fun x _ => ⟨Finset.mem_univ _, f2 x, perm_invol f1 x⟩)
    (fun x _ => ⟨Finset.mem_univ _, g2 x, perm_invol g1 x⟩) 0 (Finset.mem_univ _)
  let c : ℕ × Bool → ZMod 7 × ZMod 2 := fun t => ((t.1 : ZMod 7), if t.2 then 1 else 0)
  have cinj : ∀ s t : ℕ × Bool, s.1 < 7 → t.1 < 7 → c s = c t → s = t := by
    rintro ⟨a, r⟩ ⟨b, s⟩ ha hb h
    simp only [c, Prod.mk.injEq] at h
    have h1 := (ZMod.natCast_eq_natCast_iff' a b 7).1 h.1
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    refine Prod.ext h1 ?_
    have h2 := h.2
    cases r <;> cases s <;> simp_all
  have clad : ∀ s t : ℕ × Bool, Lad s t → ¬ H₀.Adj (c s) (c t) := by
    rintro ⟨a, r⟩ ⟨b, s⟩ h ⟨k1, k2, k3, k4⟩
    simp only [c, Prod.mk_sub_mk, ne_eq, Prod.mk.injEq] at k1 k2 k3 k4
    rcases h with h | ⟨h, h' | h'⟩ <;> simp only at h
    · subst h
      revert k1 k4
      cases r <;> cases s <;> simp
    · simp only at h'; subst h; subst h'
      exact k3 ⟨by push_cast; ring, by simp⟩
    · simp only at h'; subst h; subst h'
      exact k2 ⟨by push_cast; ring, by simp⟩
  let P : Fin 14 → ZMod 7 × ZMod 2 := fun x => c (p x)
  have Pinj : Function.Injective P := fun x y h =>
    p1 (Finset.mem_coe.2 (Finset.mem_univ x)) (Finset.mem_coe.2 (Finset.mem_univ y))
      (cinj _ _ (p2 x (Finset.mem_univ _)) (p2 y (Finset.mem_univ _)) h)
  have Pbij : Function.Bijective P :=
    (Fintype.bijective_iff_injective_and_card P).2 ⟨Pinj, by simp [ZMod.card]⟩
  let e := Equiv.ofBijective P Pbij
  have hP : ∀ x, P (e.symm x) = x := fun x => e.apply_symm_apply x
  have main : ∀ u v, H₀.Adj u v → e.symm u ≠ e.symm v ∧
      f (e.symm u) ≠ e.symm v ∧ g (e.symm u) ≠ e.symm v := by
    intro u v huv
    have hne : e.symm u ≠ e.symm v := fun h => huv.ne (e.symm.injective h)
    refine ⟨hne, fun h => ?_, fun h => ?_⟩
    · have h1 := p3 (e.symm u) (Finset.mem_univ _)
      rw [f3 _ (by rw [h]; exact hne.symm), h] at h1
      have := clad _ _ h1
      change ¬ H₀.Adj (P (e.symm u)) (P (e.symm v)) at this
      rw [hP, hP] at this
      exact this huv
    · have h1 := p4 (e.symm u) (Finset.mem_univ _)
      rw [g3 _ (by rw [h]; exact hne.symm), h] at h1
      have := clad _ _ h1
      change ¬ H₀.Adj (P (e.symm u)) (P (e.symm v)) at this
      rw [hP, hP] at this
      exact this huv
  refine ⟨⟨⟨e.symm, ?_⟩, e.symm.injective⟩⟩
  intro u v huv
  obtain ⟨a1, a2, a3⟩ := main u v huv
  obtain ⟨-, b2, b3⟩ := main v u huv.symm
  exact ⟨⟨a1, a2, b2⟩, ⟨a1, a3, b3⟩⟩

/-- There are more than `2^21` involutions of a 14-element set. -/
lemma many : 2 ^ 21 < (Finset.univ.filter fun f : Equiv.Perm (Fin 14) => f * f = 1).card := by
  let A : ℕ → Finset (Equiv.Perm (Fin 14)) := fun k =>
    Finset.univ.filter fun f => f.cycleType = Multiset.replicate k 2
  have hA : ∀ k, 1 ≤ k → 2 * k ≤ 14 →
      (A k).card = Nat.factorial 14 / (Nat.factorial (14 - 2 * k) * 2 ^ k * Nat.factorial k) := by
    intro k hk hk2
    have h := Equiv.Perm.card_of_cycleType (Fin 14) (Multiset.replicate k 2)
    rw [if_pos ⟨by simp; omega, fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩] at h
    have hf : (Multiset.replicate k 2).toFinset = {2} := by
      rw [Multiset.toFinset_replicate, if_neg (by omega)]
    rw [hf] at h
    simp only [Finset.prod_singleton, Multiset.count_replicate_self, Multiset.sum_replicate,
      Multiset.prod_replicate, Fintype.card_fin, smul_eq_mul] at h
    rw [mul_comm k 2] at h
    convert h using 2
  have hdisj : ((Finset.Icc 4 7 : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun f h1 h2 => hij ?_
    have h3 : f.cycleType = Multiset.replicate i 2 := by simpa [A] using h1
    have h4 : f.cycleType = Multiset.replicate j 2 := by simpa [A] using h2
    simpa using congrArg Multiset.card (h3.symm.trans h4)
  have hsub : (Finset.Icc 4 7).biUnion A ⊆
      Finset.univ.filter fun f : Equiv.Perm (Fin 14) => f * f = 1 := by
    intro f hf
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 hf
    have h3 : f.cycleType = Multiset.replicate k 2 := by simpa [A] using hk
    have h4 : f ^ 2 = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, h3, Multiset.lcm_dvd]
      intro b hb
      rw [Multiset.eq_of_mem_replicate hb]
    simpa [pow_two] using h4
  refine lt_of_lt_of_le ?_ (Finset.card_le_card hsub)
  rw [Finset.card_biUnion hdisj]
  have hs : (Finset.Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} := by decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hA 4 (by norm_num) (by norm_num), hA 5 (by norm_num) (by norm_num),
    hA 6 (by norm_num) (by norm_num), hA 7 (by norm_num) (by norm_num)]
  norm_num [Nat.factorial]

theorem solution : ¬ Statement := by
  classical
  intro h
  have h1 := (h (ZMod 7 × ZMod 2) H₀ H₀_connected).2 H₀_transitive 14 (by simp [ZMod.card])
  let F := (Finset.univ.filter fun f : Equiv.Perm (Fin 14) => f * f = 1).image coMatching
  have hF : IsHIntersecting H₀ F := by
    intro G₁ h₁ G₂ h₂
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h₂
    exact contained (by simpa using hf) (by simpa using hg)
  have hcard : 2 ^ 21 < F.card := by
    rw [Finset.card_image_of_injOn]
    · exact many
    · intro f hf g hg hfg
      exact coMatching_inj (by simpa using hf) (by simpa using hg) hfg
  have h2 := h1.2 ⟨F, hF, rfl⟩
  rw [H₀_edges, density] at h2
  have h3 : ((2 : ℝ) ^ 21) < F.card := by exact_mod_cast hcard
  have h4 : Nat.choose 14 2 = 91 := by decide
  rw [h4, div_le_iff₀ (by positivity)] at h2
  have h5 : (2 : ℝ) ^ (-((70 : ℕ) : ℤ)) * 2 ^ 91 = 2 ^ 21 := by
    rw [zpow_neg, zpow_natCast]
    norm_num
  rw [h5] at h2
  exact absurd h2 (not_le.2 h3)

end Swarm
