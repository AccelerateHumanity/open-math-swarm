import Mathlib

namespace Swarm

/-- `(S, v)` is an arborescent poset with consistent anti-linearization (Definition 2.1 of
arXiv:2502.21184): `v : S → [1m]` is injective, order-reversing, and
`v s < v t < v r`, `s ≻ r` imply `t ≻ r`. -/
structure IsArborescent {S : Type} [PartialOrder S] {m : ℕ} (v : S → Fin m) : Prop where
  injective : Function.Injective v
  reversing : ∀ s t : S, t < s → v s < v t
  consistent : ∀ s t r : S, v s < v t → v t < v r → r < s → r < t

/-- A composition `d` is `S`-dominant (Definition 2.3): it vanishes outside `v(S)`, and
`d (v s) ≥ d (v t)` whenever `s ≻ t`. -/
def IsDominant {S : Type} [PartialOrder S] {m : ℕ} (v : S → Fin m) (d : Fin m → ℕ) : Prop :=
  (∀ l, l ∉ Set.range v → d l = 0) ∧ ∀ s t : S, t < s → d (v t) ≤ d (v s)

/-- `d` is a rearrangement of the partition `lam` padded by zeros: the multiset of nonzero
entries of `d` is the multiset of parts of `lam` (Notation 2.7). -/
def IsRearrangement {m n : ℕ} (lam : n.Partition) (d : Fin m → ℕ) : Prop :=
  (Finset.univ.val.map d).filter (fun x => x ≠ 0) = lam.parts

/-- The set `D_S(lam)` of `S`-dominant compositions whose nonzero entries are the parts of
`lam` (Notation 2.7). -/
def DS {S : Type} [PartialOrder S] {m n : ℕ} (v : S → Fin m) (lam : n.Partition) : Type :=
  {d : Fin m → ℕ // IsRearrangement lam d ∧ IsDominant v d}

/-- An elementary step up in the Bruhat order on compositions: two entries `a i > a j` in
positions `i < j` are exchanged. -/
def BruhatStep {m : ℕ} (a b : Fin m → ℕ) : Prop :=
  ∃ i j : Fin m, i < j ∧ a j < a i ∧ b = a ∘ Equiv.swap i j

/-- The (strong) Bruhat order on compositions, i.e. on each orbit `S_m lam`: the reflexive
transitive closure of the elementary steps. The minimum of an orbit is the decreasing
rearrangement. -/
def BruhatLE {m : ℕ} (a b : Fin m → ℕ) : Prop := Relation.ReflTransGen BruhatStep a b

/-- The order on `D_S(lam)`, induced from the Bruhat order on `S_m lam`. -/
def DS.le {S : Type} [PartialOrder S] {m n : ℕ} {v : S → Fin m} {lam : n.Partition}
    (a b : DS v lam) : Prop := BruhatLE a.1 b.1

/-- Shellability, in the general (non-pure) sense of Björner and Wachs, of the order complex of a
finite poset `P` with order relation `r`. The facets of the order complex are the maximal chains.
They can be listed as `F_0, F_1, ...` without repetition so that for each `j > 0` the complex
`⟨F_j⟩ ∩ (⟨F_0⟩ ∪ ... ∪ ⟨F_{j-1}⟩)` is pure of dimension `dim F_j - 1`, i.e. each of its maximal
faces has exactly one vertex less than `F_j`. -/
def Shellable {P : Type} (r : P → P → Prop) : Prop :=
  ∃ L : List (Finset P), L.Nodup ∧ (∀ F : Finset P, F ∈ L ↔ IsMaxChain r (F : Set P)) ∧
    ∀ j : Fin L.length, 0 < j.val →
      ∀ G : Finset P, Maximal (fun G => G ⊆ L.get j ∧ ∃ i : Fin L.length, i < j ∧ G ⊆ L.get i) G →
        G.card + 1 = (L.get j).card

/-- Conjecture 2.41 of A. Khoroshkin and I. Makedonskyi, "Bubble sort and Howe duality for
staircase matrices", arXiv:2502.21184: for every arborescent poset `S` with consistent
anti-linearization `v` and every partition `lam` with repeating elements, the poset `D_S(lam)`
is shellable (shellability is taken in the general, non-pure sense, since the poset need not be
graded). -/
def Statement : Prop :=
  ∀ (S : Type) [Finite S] [PartialOrder S] (m : ℕ) (v : S → Fin m), IsArborescent v →
    ∀ (n : ℕ) (lam : n.Partition), ¬ lam.parts.Nodup →
      Shellable (DS.le : DS v lam → DS v lam → Prop)

/-! ### General facts -/

/-- number of entries at least `c` among the positions `≤ n` -/
def cnt {m : ℕ} (a : Fin m → ℕ) (n : Fin m) (c : ℕ) : ℕ :=
  (Finset.univ.filter (fun k => k ≤ n ∧ c ≤ a k)).card

lemma cnt_step {m : ℕ} {a b : Fin m → ℕ} (h : BruhatStep a b) (n : Fin m) (c : ℕ) :
    cnt b n c ≤ cnt a n c := by
  obtain ⟨i, j, hij, hlt, rfl⟩ := h
  unfold cnt
  by_cases hj : j ≤ n
  · apply Finset.card_le_card_of_injOn (Equiv.swap i j)
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Function.comp] at hk ⊢
      refine ⟨?_, hk.2⟩
      rw [Equiv.swap_apply_def]
      split_ifs
      · exact hj
      · exact hij.le.trans hj
      · exact hk.1
    · exact (Equiv.swap i j).injective.injOn
  · apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hkj : k ≠ j := fun e => hj (e ▸ hk.1)
    have h2 := hk.2
    rw [Equiv.swap_apply_def] at h2
    split_ifs at h2 with h3
    · subst h3; omega
    · exact h2

lemma cnt_le {m : ℕ} {a b : Fin m → ℕ} (h : BruhatLE a b) (n : Fin m) (c : ℕ) :
    cnt b n c ≤ cnt a n c := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (cnt_step h n c).trans ih

/-- A facet that is the only facet containing any of its codimension one faces must come first in
every shelling; so there cannot be two of them. -/
lemma not_shellable_of_two {P : Type} (r : P → P → Prop) (F F' : Finset P) (hne : F ≠ F')
    (hF : IsMaxChain r (F : Set P)) (hF' : IsMaxChain r (F' : Set P))
    (h : ∀ H K : Finset P, H ⊆ F → H.card + 1 = F.card → IsMaxChain r (K : Set P) → H ⊆ K → K = F)
    (h' : ∀ H K : Finset P, H ⊆ F' → H.card + 1 = F'.card → IsMaxChain r (K : Set P) → H ⊆ K →
      K = F') : ¬ Shellable r := by
  classical
  rintro ⟨L, hnd, hmem, hsh⟩
  have first : ∀ E : Finset P, IsMaxChain r (E : Set P) →
      (∀ H K : Finset P, H ⊆ E → H.card + 1 = E.card → IsMaxChain r (K : Set P) → H ⊆ K → K = E) →
      ∀ j : Fin L.length, L.get j = E → j.val = 0 := by
    intro E _ hE j hj
    by_contra h0
    have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
    have hfin : {G : Finset P | G ⊆ L.get j ∧ ∃ i : Fin L.length, i < j ∧ G ⊆ L.get i}.Finite :=
      (L.get j).powerset.finite_toSet.subset (fun G hG => by
        simpa using hG.1)
    have hempty : (∅ : Finset P) ∈
        {G : Finset P | G ⊆ L.get j ∧ ∃ i : Fin L.length, i < j ∧ G ⊆ L.get i} :=
      ⟨Finset.empty_subset _, ⟨0, by omega⟩, hpos, Finset.empty_subset _⟩
    obtain ⟨H, _, hH⟩ := hfin.exists_le_maximal hempty
    have hc := hsh j hpos H hH
    obtain ⟨h1, i, hij, h2⟩ := hH.prop
    have hK := hE H (L.get i) (hj ▸ h1) (hj ▸ hc) ((hmem _).1 (List.get_mem L i)) h2
    have := hnd.injective_get (hK.trans hj.symm)
    exact absurd this (ne_of_lt hij)
  obtain ⟨i, hi⟩ := List.get_of_mem ((hmem F).2 hF)
  obtain ⟨j, hj⟩ := List.get_of_mem ((hmem F').2 hF')
  have e1 := first F hF h i hi
  have e2 := first F' hF' h' j hj
  have : i = j := Fin.ext (e1.trans e2.symm)
  exact hne (by rw [← hi, ← hj, this])

/-! ### The counterexample -/

/-- The poset `{s_0, ..., s_4}` whose only relations are `s_1 ≻ s_2 ≻ s_3`. -/
structure Pt where
  /-- the position of the point -/
  pos : Fin 5

/-- the order of `Pt`, on positions -/
def ptLE (a b : Fin 5) : Prop := a = b ∨ (0 < b ∧ b < a ∧ a < 4)

instance : DecidableRel ptLE := fun a b => by unfold ptLE; infer_instance

lemma ptLE_trans : ∀ a b c, ptLE a b → ptLE b c → ptLE a c := by decide
lemma ptLE_antisymm : ∀ a b, ptLE a b → ptLE b a → a = b := by decide

instance : PartialOrder Pt where
  le a b := ptLE a.pos b.pos
  le_refl a := Or.inl rfl
  le_trans a b c := ptLE_trans _ _ _
  le_antisymm a b h h' := by
    cases a; cases b; exact congrArg Pt.mk (ptLE_antisymm _ _ h h')

instance : Finite Pt := Finite.of_injective Pt.pos (fun a b h => by cases a; cases b; simp_all)

lemma pt_lt (a b : Pt) : a < b ↔ (0 < b.pos ∧ b.pos < a.pos ∧ a.pos < 4) := by
  have key : ∀ x y : Fin 5, (ptLE x y ∧ ¬ ptLE y x) ↔ (0 < y ∧ y < x ∧ x < 4) := by decide
  rw [lt_iff_le_not_ge]
  exact key a.pos b.pos

lemma arb : IsArborescent Pt.pos where
  injective := fun a b h => by cases a; cases b; simp_all
  reversing := fun s t h => ((pt_lt _ _).1 h).2.1
  consistent := fun s t r h1 h2 h => by
    rw [pt_lt] at h ⊢
    exact ⟨h.1.trans h1, h2, h.2.2⟩

/-- the partition `(3,3,2,1,1)` of `10` -/
def lam : Nat.Partition 10 where
  parts := {3, 3, 2, 1, 1}
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by decide

/-- the eight elements of `D_S(3,3,2,1,1)` -/
def elt : Fin 8 → Fin 5 → ℕ :=
  ![![3,3,2,1,1], ![3,3,1,1,2], ![3,2,1,1,3], ![2,3,3,1,1], ![2,3,1,1,3], ![1,3,3,2,1],
    ![1,3,3,1,2], ![1,3,2,1,3]]

lemma dom_iff (d : Fin 5 → ℕ) : IsDominant Pt.pos d ↔ (d 2 ≤ d 1 ∧ d 3 ≤ d 2) := by
  constructor
  · intro h
    exact ⟨h.2 ⟨1⟩ ⟨2⟩ ((pt_lt _ _).2 (by decide)), h.2 ⟨2⟩ ⟨3⟩ ((pt_lt _ _).2 (by decide))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun l hl => absurd ⟨⟨l⟩, rfl⟩ hl, ?_⟩
    rintro ⟨s⟩ ⟨t⟩ h
    rw [pt_lt] at h
    fin_cases s <;> fin_cases t <;> simp at h ⊢ <;> omega

lemma elt_mem (i : Fin 8) : IsRearrangement lam (elt i) ∧ IsDominant Pt.pos (elt i) := by
  rw [dom_iff]
  unfold IsRearrangement
  revert i
  decide +kernel

/-- the eight elements, as elements of `D_S` -/
def e (i : Fin 8) : DS Pt.pos lam := ⟨elt i, elt_mem i⟩

lemma enum : ∀ a b c d f : Fin 4,
    (Finset.univ.val.map (![a.val, b.val, c.val, d.val, f.val] : Fin 5 → ℕ)).filter
      (fun x => x ≠ 0) = ({3, 3, 2, 1, 1} : Multiset ℕ) → c.val ≤ b.val → d.val ≤ c.val →
    ∃ i, elt i = ![a.val, b.val, c.val, d.val, f.val] := by
  decide +kernel

lemma e_surj : Function.Surjective e := by
  rintro ⟨d, hr, hd⟩
  have hb : ∀ i, d i < 4 := by
    intro i
    by_cases h0 : d i = 0
    · omega
    · have : d i ∈ (Finset.univ.val.map d).filter (fun x => x ≠ 0) :=
        Multiset.mem_filter.2 ⟨Multiset.mem_map_of_mem d (Finset.mem_univ i), h0⟩
      rw [hr] at this
      simp [lam] at this
      omega
  have hv : d = ![d 0, d 1, d 2, d 3, d 4] := by
    funext i; fin_cases i <;> rfl
  rw [dom_iff] at hd
  obtain ⟨i, hi⟩ := enum ⟨d 0, hb 0⟩ ⟨d 1, hb 1⟩ ⟨d 2, hb 2⟩ ⟨d 3, hb 3⟩ ⟨d 4, hb 4⟩
    (by have := hr; unfold IsRearrangement at this; rw [hv] at this; exact this) hd.1 hd.2
  exact ⟨i, Subtype.ext (hi.trans hv.symm)⟩

lemma e_inj : Function.Injective e := by
  intro i j h
  have h' : elt i = elt j := congrArg Subtype.val h
  revert i j
  have : ∀ i j, elt i = elt j → i = j := by decide +kernel
  intro i j _ h'
  exact this i j h'

/-- numerical test implied by comparability -/
def T (i j : Fin 8) : Prop := ∀ n : Fin 5, ∀ c : Fin 4, cnt (elt j) n c ≤ cnt (elt i) n c

instance : DecidableRel T := fun i j => by unfold T; infer_instance

lemma T_of_le {i j : Fin 8} (h : DS.le (e i) (e j)) : T i j := fun n c => cnt_le h n c

/-- the two long maximal chains -/
def F1 : Finset (Fin 8) := {0, 1, 2, 4, 7}
/-- the two long maximal chains -/
def F2 : Finset (Fin 8) := {0, 3, 5, 6, 7}

lemma step (i j : Fin 8) (p q : Fin 5) (h : p < q ∧ elt i q < elt i p ∧
    ∀ k, elt j k = elt i (Equiv.swap p q k)) : DS.le (e i) (e j) :=
  Relation.ReflTransGen.single ⟨p, q, h.1, h.2.1, funext h.2.2⟩

lemma le_trans' {a b c : DS Pt.pos lam} (h : DS.le a b) (h' : DS.le b c) : DS.le a c :=
  Relation.ReflTransGen.trans h h'

lemma chain1 : ∀ i ∈ F1, ∀ j ∈ F1, i < j → DS.le (e i) (e j) := by
  have a1 : DS.le (e 0) (e 1) := step 0 1 2 4 (by decide +kernel)
  have a2 : DS.le (e 1) (e 2) := step 1 2 1 4 (by decide +kernel)
  have a3 : DS.le (e 2) (e 4) := step 2 4 0 1 (by decide +kernel)
  have a4 : DS.le (e 4) (e 7) := step 4 7 0 2 (by decide +kernel)
  have b1 := le_trans' a1 a2
  have b2 := le_trans' a2 a3
  have b3 := le_trans' a3 a4
  have c1 := le_trans' b1 a3
  have c2 := le_trans' b2 a4
  have d1 := le_trans' c1 a4
  intro i hi j hj hij
  simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | assumption | exact absurd hij (by decide)

lemma chain2 : ∀ i ∈ F2, ∀ j ∈ F2, i < j → DS.le (e i) (e j) := by
  have a1 : DS.le (e 0) (e 3) := step 0 3 0 2 (by decide +kernel)
  have a2 : DS.le (e 3) (e 5) := step 3 5 0 3 (by decide +kernel)
  have a3 : DS.le (e 5) (e 6) := step 5 6 3 4 (by decide +kernel)
  have a4 : DS.le (e 6) (e 7) := step 6 7 2 4 (by decide +kernel)
  have b1 := le_trans' a1 a2
  have b2 := le_trans' a2 a3
  have b3 := le_trans' a3 a4
  have c1 := le_trans' b1 a3
  have c2 := le_trans' b2 a4
  have d1 := le_trans' c1 a4
  intro i hi j hj hij
  simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | assumption | exact absurd hij (by decide)

lemma key1 : ∀ g x : Fin 8, (∀ h ∈ F1, h ≠ g → T h x ∨ T x h) → x ∈ F1 := by decide +kernel
lemma key2 : ∀ g x : Fin 8, (∀ h ∈ F2, h ≠ g → T h x ∨ T x h) → x ∈ F2 := by decide +kernel

/-- the image of a set of indices -/
def im (F : Finset (Fin 8)) : Finset (DS Pt.pos lam) := F.map ⟨e, e_inj⟩

lemma mem_im {F : Finset (Fin 8)} {i : Fin 8} : e i ∈ im F ↔ i ∈ F := by
  unfold im
  exact Finset.mem_map' ⟨e, e_inj⟩

lemma im_chain (F : Finset (Fin 8)) (hc : ∀ i ∈ F, ∀ j ∈ F, i < j → DS.le (e i) (e j)) :
    IsChain DS.le (im F : Set (DS Pt.pos lam)) := by
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := e_surj x
  obtain ⟨j, rfl⟩ := e_surj y
  rw [Finset.mem_coe, mem_im] at hx hy
  rcases lt_trichotomy i j with h | h | h
  · exact Or.inl (hc i hx j hy h)
  · exact absurd (congrArg e h) hxy
  · exact Or.inr (hc j hy i hx h)

/-- A chain containing all but at most one element of `im F` lies in `im F`. -/
lemma sub_im (F : Finset (Fin 8))
    (hk : ∀ g x : Fin 8, (∀ h ∈ F, h ≠ g → T h x ∨ T x h) → x ∈ F) (g : Fin 8)
    (K : Set (DS Pt.pos lam)) (hK : IsChain DS.le K) (hg : ∀ h ∈ F, h ≠ g → e h ∈ K) :
    K ⊆ (im F : Set (DS Pt.pos lam)) := by
  intro x hx
  obtain ⟨i, rfl⟩ := e_surj x
  rw [Finset.mem_coe, mem_im]
  apply hk g
  intro h hh hne
  by_cases hi : h = i
  · subst hi; exact Or.inl (fun _ _ => le_rfl)
  · rcases hK (hg h hh hne) hx (fun he => hi (e_inj he)) with h1 | h1
    · exact Or.inl (T_of_le h1)
    · exact Or.inr (T_of_le h1)

lemma im_max (F : Finset (Fin 8)) (hc : ∀ i ∈ F, ∀ j ∈ F, i < j → DS.le (e i) (e j))
    (hk : ∀ g x : Fin 8, (∀ h ∈ F, h ≠ g → T h x ∨ T x h) → x ∈ F) :
    IsMaxChain DS.le (im F : Set (DS Pt.pos lam)) :=
  ⟨im_chain F hc, fun K hK hs => hs.antisymm
    (sub_im F hk 0 K hK (fun _ hh _ => hs (Finset.mem_coe.2 (mem_im.2 hh))))⟩

lemma im_only (F : Finset (Fin 8)) (hc : ∀ i ∈ F, ∀ j ∈ F, i < j → DS.le (e i) (e j))
    (hk : ∀ g x : Fin 8, (∀ h ∈ F, h ≠ g → T h x ∨ T x h) → x ∈ F)
    (H K : Finset (DS Pt.pos lam)) (hH : H ⊆ im F) (hcard : H.card + 1 = (im F).card)
    (hK : IsMaxChain DS.le (K : Set (DS Pt.pos lam))) (hHK : H ⊆ K) : K = im F := by
  classical
  have h1 : (im F \ H).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hH
    omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
  obtain ⟨g, rfl⟩ := e_surj y
  have hs := sub_im F hk g K hK.1 (by
    intro h hh hne
    apply hHK
    by_contra hn
    have : e h ∈ im F \ H := Finset.mem_sdiff.2 ⟨mem_im.2 hh, hn⟩
    rw [hy, Finset.mem_singleton] at this
    exact hne (e_inj this))
  exact Finset.coe_injective (hK.2 (im_chain F hc) hs)

/-- Conjecture 2.41 is false: `D_S(3,3,2,1,1)` is not shellable for `S = {s_0,...,s_4}` with
`s_1 ≻ s_2 ≻ s_3`. -/
theorem solution : ¬ Statement := by
  intro hS
  have h := hS Pt 5 Pt.pos arb 10 lam (by decide)
  refine not_shellable_of_two _ (im F1) (im F2) ?_ (im_max F1 chain1 key1) (im_max F2 chain2 key2)
    (im_only F1 chain1 key1) (im_only F2 chain2 key2) h
  intro he
  have : e 1 ∈ im F2 := he ▸ mem_im.2 (by decide)
  exact absurd (mem_im.1 this) (by decide)

end Swarm
