import Mathlib

namespace Swarm

open Cardinal

universe u

/-- The product `AB` is direct (written `A · B` in the paper): every element of `AB` has a unique
representation `ab` with `a ∈ A` and `b ∈ B`. -/
def IsDirectProduct {G : Type u} [Group G] (A B : Set G) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a * b = a' * b' → a = a' ∧ b = b'

/-- `B` is a right subfactor of `G` related to `A`: an inclusion-maximal subset of `G` such that
the product `AB` is direct. -/
def IsRightSubfactor {G : Type u} [Group G] (A B : Set G) : Prop :=
  Maximal (fun B : Set G => IsDirectProduct A B) B

/-- The right lower index `|G : A|⁻`: the infimum of the cardinalities of the right subfactors of
`G` related to `A`. -/
noncomputable def rightLowerIndex {G : Type u} [Group G] (A : Set G) : Cardinal.{u} :=
  sInf {κ | ∃ B : Set G, IsRightSubfactor A B ∧ #B = κ}

/-- The right upper index `|G : A|⁺`: the supremum of the cardinalities of the right subfactors of
`G` related to `A`. (The set is bounded above by `#G`, so this is a genuine supremum.) -/
noncomputable def rightUpperIndex {G : Type u} [Group G] (A : Set G) : Cardinal.{u} :=
  sSup {κ | ∃ B : Set G, IsRightSubfactor A B ∧ #B = κ}

/-- `G` has a subset `A` with `|G : A|⁻ = 2` and `|G : A|⁺ = α`. -/
def HasSubsetWithIndices (G : Type u) [Group G] (α : Cardinal.{u}) : Prop :=
  ∃ A : Set G, rightLowerIndex A = 2 ∧ rightUpperIndex A = α

/-- Hooshmand, "Subindices and subfactors of infinite groups and numbers", arXiv:2604.08724,
Section 1.4, item (e2): for every infinite cardinal `α` there exist an abelian and also a
non-abelian group `G` with a subset `A` such that `|G : A|⁻ = 2` and `|G : A|⁺ = α`. Moreover, if
`α` is finite (necessarily `α ≥ 2`, as `|G : A|⁻ ≤ |G : A|⁺`), there are both finite and infinite
such groups, abelian as well as non-abelian. -/
def Statement : Prop :=
  (∀ α : Cardinal.{u}, ℵ₀ ≤ α →
    (∃ (G : Type u) (_ : Group G), (∀ a b : G, a * b = b * a) ∧ HasSubsetWithIndices G α) ∧
    (∃ (G : Type u) (_ : Group G), (¬ ∀ a b : G, a * b = b * a) ∧ HasSubsetWithIndices G α)) ∧
  (∀ n : ℕ, 2 ≤ n →
    (∃ (G : Type) (_ : Group G), Finite G ∧ (∀ a b : G, a * b = b * a) ∧
      HasSubsetWithIndices G n) ∧
    (∃ (G : Type) (_ : Group G), Infinite G ∧ (∀ a b : G, a * b = b * a) ∧
      HasSubsetWithIndices G n) ∧
    (∃ (G : Type) (_ : Group G), Finite G ∧ (¬ ∀ a b : G, a * b = b * a) ∧
      HasSubsetWithIndices G n) ∧
    (∃ (G : Type) (_ : Group G), Infinite G ∧ (¬ ∀ a b : G, a * b = b * a) ∧
      HasSubsetWithIndices G n))

/-! ### The groups -/

/-- Triples over `F` with the product `(x,y,z)(x',y',z') = (x+x', y+y', z+z'+l*x*y')`: the
additive group `F³` for `l = 0`, the Heisenberg group for `l = 1`. -/
@[ext] structure H (F : Type u) (l : F) where
  /-- first coordinate -/
  x : F
  /-- second coordinate -/
  y : F
  /-- third (central) coordinate -/
  z : F

variable {F : Type u} [Field F] {l : F}

instance : Mul (H F l) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + l * a.x * b.y⟩⟩
instance : One (H F l) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (H F l) := ⟨fun a => ⟨-a.x, -a.y, -a.z + l * a.x * a.y⟩⟩

@[simp] lemma mul_x (a b : H F l) : (a * b).x = a.x + b.x := rfl
@[simp] lemma mul_y (a b : H F l) : (a * b).y = a.y + b.y := rfl
@[simp] lemma mul_z (a b : H F l) : (a * b).z = a.z + b.z + l * a.x * b.y := rfl
@[simp] lemma one_x : (1 : H F l).x = 0 := rfl
@[simp] lemma one_y : (1 : H F l).y = 0 := rfl
@[simp] lemma one_z : (1 : H F l).z = 0 := rfl
@[simp] lemma inv_x (a : H F l) : (a⁻¹).x = -a.x := rfl
@[simp] lemma inv_y (a : H F l) : (a⁻¹).y = -a.y := rfl
@[simp] lemma inv_z (a : H F l) : (a⁻¹).z = -a.z + l * a.x * a.y := rfl

instance : Group (H F l) :=
  Group.ofLeftAxioms
    (by intro a b c; ext <;> simp <;> ring)
    (by intro a; ext <;> simp)
    (by intro a; ext <;> simp)

/-- `H F l` is `F × F × F` as a set. -/
def equivProd : H F l ≃ F × F × F where
  toFun a := (a.x, a.y, a.z)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The subset -/

/-- The subset `A`: a paraboloid and, over some points, a second point. -/
def setA (l : F) (C : Set F) : Set (H F l) :=
  {g | ∃ t : F, (t = 0 ∨ (t = g.x ∧ t ∉ C)) ∧ g.z = g.x ^ 2 + g.y ^ 2 + t}

/-- `g` is a left quotient of two elements of `A` iff it is not in `0 × 0 × C`. -/
lemma key (h2 : (2 : F) ≠ 0) {C : Set F} (h0 : (0 : F) ∉ C) (hs : ∀ c ∈ C, -c ∈ C) (g : H F l) :
    (∃ a ∈ setA l C, a * g ∈ setA l C) ↔ ¬ (g.x = 0 ∧ g.y = 0 ∧ g.z ∈ C) := by
  constructor
  · rintro ⟨a, ⟨t, ht, hz⟩, ⟨t', ht', hz'⟩⟩ ⟨hx, hy, hc⟩
    simp only [mul_x, mul_y, mul_z, hx, hy, add_zero, mul_zero] at ht' hz'
    have e : g.z = t' - t := by linear_combination hz' - hz
    rcases ht with rfl | ⟨rfl, h⟩ <;> rcases ht' with rfl | ⟨rfl, h'⟩
    · exact h0 (by simpa [e] using hc)
    · exact h' (by simpa [e] using hc)
    · exact h (by simpa [e] using hs _ hc)
    · exact h0 (by simpa [e] using hc)
  · intro h
    by_cases hy : g.y = 0
    · by_cases hx : g.x = 0
      · have hz : g.z ∉ C := fun hz => h ⟨hx, hy, hz⟩
        refine ⟨⟨g.z, 0, g.z ^ 2⟩, ⟨0, Or.inl rfl, by simp⟩, ⟨g.z, Or.inr ⟨by simp [hx], hz⟩, ?_⟩⟩
        simp [hx, hy]
      · refine ⟨⟨(g.z - g.x ^ 2) / (2 * g.x), 0, ((g.z - g.x ^ 2) / (2 * g.x)) ^ 2⟩,
          ⟨0, Or.inl rfl, by simp⟩, ⟨0, Or.inl rfl, ?_⟩⟩
        simp only [mul_x, mul_y, mul_z, hy]
        field_simp
        ring
    · refine ⟨⟨0, (g.z - g.x ^ 2 - g.y ^ 2) / (2 * g.y),
          ((g.z - g.x ^ 2 - g.y ^ 2) / (2 * g.y)) ^ 2⟩,
          ⟨0, Or.inl rfl, by simp⟩, ⟨0, Or.inl rfl, ?_⟩⟩
      simp only [mul_x, mul_y, mul_z]
      field_simp
      ring

/-- Adjacency: `b` and `b'` differ by a central element with coordinate in `C`. -/
def E (C : Set F) (b b' : H F l) : Prop := b.x = b'.x ∧ b.y = b'.y ∧ b.z - b'.z ∈ C

lemma direct_iff (h2 : (2 : F) ≠ 0) {C : Set F} (h0 : (0 : F) ∉ C) (hs : ∀ c ∈ C, -c ∈ C)
    (B : Set (H F l)) : IsDirectProduct (setA l C) B ↔ B.Pairwise (E C) := by
  have hE : ∀ b b' : H F l, E C b b' ↔
      ((b * b'⁻¹).x = 0 ∧ (b * b'⁻¹).y = 0 ∧ (b * b'⁻¹).z ∈ C) := by
    intro b b'
    simp only [E, mul_x, mul_y, mul_z, inv_x, inv_y, inv_z]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by simp [h1], by simp [h2], ?_⟩
      convert h3 using 1
      rw [h1]; ring
    · rintro ⟨h1, h2, h3⟩
      have h1' : b.x = b'.x := by linear_combination h1
      refine ⟨h1', by linear_combination h2, ?_⟩
      convert h3 using 1
      rw [h1']; ring
  constructor
  · intro h b hb b' hb' hne
    by_contra hn
    rw [hE, ← key h2 h0 hs] at hn
    obtain ⟨a, ha, ha'⟩ := hn
    exact hne (h _ ha _ ha' b hb b' hb' (by group)).2
  · intro h a ha a' ha' b hb b' hb' e
    by_cases hbb : b = b'
    · subst hbb
      exact ⟨mul_right_cancel e, rfl⟩
    · exfalso
      refine (key h2 h0 hs (b * b'⁻¹)).1 ⟨a, ha, ?_⟩ ((hE b b').1 (h hb hb' hbb))
      rw [← mul_assoc, e]
      simpa using ha'

/-! ### Indices from the graph on `F` with connection set `C` -/

/-- What is needed of the connection set `C`. -/
structure Good (C : Set F) (α : Cardinal.{u}) : Prop where
  two : (2 : F) ≠ 0
  zero : (0 : F) ∉ C
  symm : ∀ c ∈ C, -c ∈ C
  bound : ∀ T : Set F, T.Pairwise (fun s t => s - t ∈ C) → #T ≤ α
  big : ∃ T : Set F, T.Pairwise (fun s t => s - t ∈ C) ∧ α ≤ #T
  small : ∃ b ∈ C, ∀ x ∈ C, x - b ∉ C

lemma main {C : Set F} {α : Cardinal.{u}} (h : Good C α) (l : F) :
    HasSubsetWithIndices (H F l) α := by
  have hd := direct_iff (l := l) h.two h.zero h.symm
  have hsub : ∀ B : Set (H F l), IsRightSubfactor (setA l C) B ↔
      Maximal (fun B : Set (H F l) => B.Pairwise (E C)) B := by
    intro B
    unfold IsRightSubfactor
    simp only [hd]
  have hsym : ∀ b b' : H F l, E C b b' → E C b' b := by
    rintro b b' ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h2.symm, by simpa using h.symm _ h3⟩
  obtain ⟨c, hc, hcs⟩ := h.small
  have hc0 : c ≠ 0 := fun e => h.zero (e ▸ hc)
  -- upper bound
  have hub : ∀ B : Set (H F l), B.Pairwise (E C) → #B ≤ α := by
    intro B hB
    have hinj : Set.InjOn (fun b : H F l => b.z) B := by
      intro b hb b' hb' e
      by_contra hne
      have := (hB hb hb' hne).2.2
      have e' : b.z = b'.z := e
      rw [e', sub_self] at this
      exact h.zero this
    rw [← Cardinal.mk_image_eq_of_injOn _ _ hinj]
    apply h.bound
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ hne
    exact (hB hb hb' (fun e => hne (by rw [e]))).2.2
  -- lower bound
  have hlb : ∀ B : Set (H F l), Maximal (fun B : Set (H F l) => B.Pairwise (E C)) B →
      2 ≤ #B := by
    intro B hB
    have hne : B.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      have := hB.2 (y := {1}) (Set.pairwise_singleton _ _) (by simp [hn])
      have h1 := this (Set.mem_singleton _)
      simp [hn] at h1
    obtain ⟨b, hb⟩ := hne
    rw [Cardinal.two_le_iff]
    by_contra hcon
    push Not at hcon
    have hBb : B = {b} := by
      ext x
      constructor
      · intro hx
        exact congrArg Subtype.val (hcon ⟨x, hx⟩ ⟨b, hb⟩)
      · rintro rfl
        exact hb
    let b' : H F l := ⟨b.x, b.y, b.z + c⟩
    have hE : E C b' b := ⟨rfl, rfl, by simpa [b'] using hc⟩
    have := hB.2 (y := {b, b'})
      ((Set.pairwise_pair).2 fun _ => ⟨hsym _ _ hE, hE⟩) (by simp [hBb])
    have h1 : b' ∈ B := this (by simp)
    rw [hBb, Set.mem_singleton_iff] at h1
    have h2 := congrArg H.z h1
    simp [b', hc0] at h2
  -- a maximal set with two elements
  have hpair : ∃ B : Set (H F l), Maximal (fun B : Set (H F l) => B.Pairwise (E C)) B ∧
      #B = 2 := by
    let p : H F l := ⟨0, 0, 0⟩
    let q : H F l := ⟨0, 0, c⟩
    have hE : E C q p := ⟨rfl, rfl, by simpa [p, q] using hc⟩
    have hpq : p ≠ q := fun e => hc0 (congrArg H.z e).symm
    refine ⟨{p, q}, ⟨(Set.pairwise_pair).2 fun _ => ⟨hsym _ _ hE, hE⟩, ?_⟩, ?_⟩
    · intro B hB hle r hr
      by_contra hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
      have h1 := (hB hr (hle (by simp : p ∈ ({p, q} : Set _))) hn.1).2.2
      have h2 := (hB hr (hle (by simp : q ∈ ({p, q} : Set _))) hn.2).2.2
      exact hcs r.z (by simpa [p] using h1) (by simpa [q] using h2)
    · rw [Cardinal.mk_insert (by simpa using hpq), Cardinal.mk_singleton]
      exact one_add_one_eq_two
  -- a maximal set with at least α elements
  have hbig : ∃ B : Set (H F l), Maximal (fun B : Set (H F l) => B.Pairwise (E C)) B ∧
      #B = α := by
    obtain ⟨T, hT, hα⟩ := h.big
    let f : F → H F l := fun t => ⟨0, 0, t⟩
    have hf : Function.Injective f := fun s t e => congrArg H.z e
    obtain ⟨M, hM, hmax⟩ := zorn_subset_nonempty {B : Set (H F l) | B.Pairwise (E C)}
      (fun c hc hch _ => ⟨⋃₀ c, (Set.pairwise_sUnion hch.directedOn).2 hc,
        fun s hs => Set.subset_sUnion_of_mem hs⟩) (f '' T) (by
          rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
          exact ⟨rfl, rfl, hT hs ht (fun e => hne (by rw [e]))⟩)
    refine ⟨M, hmax, le_antisymm (hub M hmax.1) ?_⟩
    calc α ≤ #T := hα
      _ = #(f '' T) := (Cardinal.mk_image_eq hf).symm
      _ ≤ #M := Cardinal.mk_le_mk_of_subset hM
  refine ⟨setA l C, ?_, ?_⟩
  · unfold rightLowerIndex
    simp only [hsub]
    apply le_antisymm
    · exact csInf_le' hpair
    · obtain ⟨B, hB⟩ := hpair
      refine le_csInf ⟨2, B, hB⟩ ?_
      rintro _ ⟨B, hB, rfl⟩
      exact hlb B hB
  · unfold rightUpperIndex
    simp only [hsub]
    have hle : ∀ κ ∈ {κ | ∃ B : Set (H F l),
        Maximal (fun B : Set (H F l) => B.Pairwise (E C)) B ∧ #B = κ}, κ ≤ α := by
      rintro _ ⟨B, hB, rfl⟩
      exact hub B hB.1
    apply le_antisymm
    · obtain ⟨B, hB⟩ := hbig
      exact csSup_le ⟨α, B, hB⟩ hle
    · exact le_csSup ⟨α, hle⟩ hbig

lemma comm_zero (a b : H F 0) : a * b = b * a := by
  ext <;> simp [add_comm]

lemma not_comm_one : ¬ ∀ a b : H F 1, a * b = b * a := by
  intro h
  have := congrArg H.z (h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩)
  simp at this

/-! ### The connection sets -/

/-- Finite case: `±1, …, ±(n-1), ±2n`. -/
lemma good_nat {n : ℕ} (hn : 2 ≤ n) (hF : ∀ k : ℤ, (k : F) = 0 → |k| ≤ 6 * n → k = 0) :
    Good {c : F | ∃ k : ℤ, ((k ≠ 0 ∧ |k| < n) ∨ |k| = 2 * n) ∧ c = k} (n : Cardinal.{u}) where
  two := by
    intro h
    have := hF 2 (by exact_mod_cast h) (by rw [abs_of_pos] <;> omega)
    omega
  zero := by
    rintro ⟨k, hk, h⟩
    have := hF k h.symm (by omega)
    subst this
    simp at hk
    omega
  symm := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨-k, by simpa using hk, by simp⟩
  small := by
    refine ⟨((2 * n : ℤ) : F), ⟨2 * n, Or.inr (by rw [abs_of_pos]; omega), rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩ ⟨m, hm, e⟩
    have := hF (k - 2 * n - m) (by push_cast at e ⊢; linear_combination e) (by
      simp only [abs_le, abs_lt, abs_eq (by omega : (0 : ℤ) ≤ 2 * n)] at *
      omega)
    simp only [abs_lt, abs_eq (by omega : (0 : ℤ) ≤ 2 * n)] at *
    omega
  big := by
    refine ⟨Set.range (fun i : ULift.{u} (Fin n) => ((i.down : ℕ) : F)), ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      have hij : (i.down : ℕ) ≠ j.down := fun e => hne (by simp only [e])
      have hi := i.down.2
      have hj := j.down.2
      exact ⟨(i.down : ℕ) - (j.down : ℕ), Or.inl ⟨by omega, by rw [abs_lt]; omega⟩, by simp⟩
    · rw [Cardinal.mk_range_eq]
      · simp
      · intro i j e
        have hi := i.down.2
        have hj := j.down.2
        have := hF ((i.down : ℕ) - (j.down : ℕ)) (by
          push_cast
          exact sub_eq_zero.2 e) (by rw [abs_le]; omega)
        apply ULift.ext
        apply Fin.ext
        omega
  bound := by
    intro T hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
    · simp
    by_cases hcase : ∃ s ∈ T, ∃ t ∈ T, s - t = ((2 * n : ℤ) : F)
    · obtain ⟨s, hs, t, ht, hst⟩ := hcase
      have hsub : T ⊆ {s, t} := by
        intro r hr
        by_contra hcon
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcon
        obtain ⟨k, hk, h1⟩ := hT hr ht hcon.2
        obtain ⟨m, hm, h2⟩ := hT hr hs hcon.1
        have := hF (k - 2 * n - m) (by
          push_cast at hst ⊢
          linear_combination h2 - h1 + hst) (by
          simp only [abs_le, abs_lt, abs_eq (by omega : (0 : ℤ) ≤ 2 * n)] at *
          omega)
        simp only [abs_lt, abs_eq (by omega : (0 : ℤ) ≤ 2 * n)] at *
        omega
      calc #T ≤ #({s, t} : Set F) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #({t} : Set F) + 1 := Cardinal.mk_insert_le
        _ = ((2 : ℕ) : Cardinal) := by rw [Cardinal.mk_singleton]; norm_num
        _ ≤ n := by exact_mod_cast hn
    · push Not at hcase
      have hdiff : ∀ s ∈ T, ∀ t ∈ T, ∃ k : ℤ, |k| < n ∧ s - t = k := by
        intro s hs t ht
        by_cases hst : s = t
        · exact ⟨0, by simp; omega, by simp [hst]⟩
        · obtain ⟨k, hk, e⟩ := hT hs ht hst
          rcases hk with hk | hk
          · exact ⟨k, hk.2, e⟩
          · exfalso
            rw [abs_eq (by omega)] at hk
            rcases hk with rfl | rfl
            · exact hcase s hs t ht e
            · refine hcase t ht s hs ?_
              push_cast at e ⊢
              linear_combination -e
      choose k hk he using fun s : T => hdiff s.1 s.2 t₀ h₀
      have hinj : Function.Injective (fun s : T => (ULift.up (k s : ZMod n) : ULift.{u} (ZMod n))) := by
        intro s t e
        have e1 : ((k s : ℤ) : ZMod n) = (k t : ℤ) := congrArg ULift.down e
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e1
        obtain ⟨m, hm, hm'⟩ := hdiff t.1 t.2 s.1 s.2
        have hs := hk s
        have ht := hk t
        have e2 := hF (k t - k s - m) (by
          push_cast
          linear_combination hm' + he s - he t) (by
          simp only [abs_le, abs_lt] at *
          omega)
        have e3 : k t - k s = 0 := Int.eq_zero_of_abs_lt_dvd e1 (by
          have : k t - k s = m := by omega
          rw [this]; exact hm)
        apply Subtype.ext
        have e4 : k t = k s := by omega
        have := he t
        rw [e4, ← he s] at this
        linear_combination -this
      have : NeZero n := ⟨by omega⟩
      calc #T ≤ #(ULift.{u} (ZMod n)) := Cardinal.mk_le_of_injective hinj
        _ = n := by simp [ZMod.card]

/-- Infinite case: the field of rational functions in `α` variables over `ℚ`. -/
lemma good_infinite (α : Cardinal.{u}) (hα : ℵ₀ ≤ α) :
    ∃ (F : Type u) (_ : Field F) (C : Set F), Good C α := by
  induction α using Cardinal.inductionOn with
  | _ ι =>
  have hne0 : Nonempty ι := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact (Cardinal.aleph0_pos.trans_le hα).ne'
  let R := MvPolynomial ι ℚ
  have hR : #R = #ι := by
    rw [MvPolynomial.cardinalMk_eq_max_lift]
    simp [hα]
  have hK : #(FractionRing R) = #ι := (Localization.cardinalMk le_rfl).trans hR
  let K := FractionRing R
  let i : R →+* K := algebraMap R K
  have hi : Function.Injective i := IsFractionRing.injective R K
  let e : R →+* ℚ := MvPolynomial.constantCoeff
  have hne : ∀ p : R, e p ≠ 0 → i p ≠ 0 := by
    intro p hp h
    rw [← map_zero i] at h
    exact hp (by rw [hi h, map_zero])
  refine ⟨K, inferInstance, {c | ∃ p : R, ((p ≠ 0 ∧ e p = 0) ∨ p = 1 ∨ p = -1) ∧ c = i p}, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hne 2 (by rw [map_ofNat]; norm_num)
    rwa [map_ofNat] at this
  · rintro ⟨p, hp, h⟩
    have h0 : p = 0 := hi (by rw [← h, map_zero])
    subst h0
    rcases hp with h | h | h
    · exact h.1 rfl
    · exact zero_ne_one h
    · exact one_ne_zero (neg_eq_zero.1 h.symm)
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨-p, ?_, by rw [map_neg]⟩
    rcases hp with h | h | h
    · exact Or.inl ⟨neg_ne_zero.2 h.1, by rw [map_neg, h.2, neg_zero]⟩
    · exact Or.inr (Or.inr (by rw [h]))
    · exact Or.inr (Or.inl (by rw [h, neg_neg]))
  · intro T _
    exact (Cardinal.mk_set_le T).trans hK.le
  · refine ⟨Set.range (fun j : ι => i (MvPolynomial.X j)), ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hjk
      refine ⟨MvPolynomial.X j - MvPolynomial.X k, Or.inl ⟨?_, ?_⟩, by rw [map_sub]⟩
      · intro h
        exact hjk (by simp only [sub_eq_zero.1 h])
      · change MvPolynomial.constantCoeff (MvPolynomial.X j - MvPolynomial.X k) = 0
        rw [map_sub, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X, sub_zero]
    · have hX : Function.Injective (fun j : ι => i (MvPolynomial.X j)) :=
        fun j k h => MvPolynomial.X_injective (hi h)
      exact (Cardinal.mk_range_eq _ hX).ge
  · refine ⟨i 1, ⟨1, Or.inr (Or.inl rfl), rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    rw [← map_sub] at h
    have h' : p - 1 = q := hi h
    subst h'
    have key : e (p - 1) = e p - 1 := by rw [map_sub, map_one]
    rcases hp with hp | rfl | rfl
    · rcases hq with hq | hq | hq
      · rw [key, hp.2] at hq
        norm_num at hq
      · have := congrArg e hq
        rw [key, hp.2, map_one] at this
        norm_num at this
      · exact hp.1 (by linear_combination hq)
    · rcases hq with hq | hq | hq
      · exact hq.1 (sub_self _)
      · have := congrArg e hq
        simp at this
      · have := congrArg e hq
        simp at this
    · rcases hq with hq | hq | hq
      · rw [key, map_neg, map_one] at hq
        norm_num at hq
      · have := congrArg e hq
        rw [key, map_neg, map_one] at this
        norm_num at this
      · have := congrArg e hq
        rw [key, map_neg, map_one] at this
        norm_num at this

theorem solution : Statement.{u} := by
  constructor
  · intro α hα
    obtain ⟨F, _, C, hC⟩ := good_infinite α hα
    exact ⟨⟨H F 0, inferInstance, comm_zero, main hC 0⟩,
      ⟨H F 1, inferInstance, not_comm_one, main hC 1⟩⟩
  · intro n hn
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (6 * n + 1)
    have : Fact p.Prime := ⟨hprime⟩
    have hfin := good_nat (F := ZMod p) hn (by
      intro k hk hle
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
      exact Int.eq_zero_of_abs_lt_dvd hk (by omega))
    have hinf := good_nat (F := ℚ) hn (by
      intro k hk _
      exact_mod_cast hk)
    have f1 : ∀ l : ZMod p, Finite (H (ZMod p) l) := fun l => Finite.of_equiv _ equivProd.symm
    have f2 : ∀ l : ℚ, Infinite (H ℚ l) := fun l =>
      Infinite.of_injective (fun q : ℚ => (⟨0, 0, q⟩ : H ℚ l)) fun a b e => congrArg H.z e
    exact ⟨⟨H (ZMod p) 0, inferInstance, f1 0, comm_zero, main hfin 0⟩,
      ⟨H ℚ 0, inferInstance, f2 0, comm_zero, main hinf 0⟩,
      ⟨H (ZMod p) 1, inferInstance, f1 1, not_comm_one, main hfin 1⟩,
      ⟨H ℚ 1, inferInstance, f2 1, not_comm_one, main hinf 1⟩⟩

end Swarm
