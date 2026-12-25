import Mathlib

namespace Swarm

open Finset Filter Topology

/-- A rooted labeled forest on `[n]` (labels are represented by `Fin n`, i.e. shifted by one):
every vertex has a parent or is a root (`none`), and no vertex is a proper ancestor of itself.
The children of a vertex are not ordered. Vertices are identified with their labels. -/
@[ext] structure RootedForest (n : ℕ) where
  /-- the parent of a vertex, `none` for roots -/
  parent : Fin n → Option (Fin n)
  /-- there are no cycles -/
  acyclic : ∀ v, ¬ Relation.TransGen (fun u w => parent w = some u) v v

/-- `F.Ancestor u v`: the vertex `u` is a proper ancestor of `v`. -/
def RootedForest.Ancestor {n : ℕ} (F : RootedForest n) (u v : Fin n) : Prop :=
  Relation.TransGen (fun u w => F.parent w = some u) u v

/-- A pattern: a permutation of `[k]` for some `k`. -/
abbrev Pattern : Type := Σ k : ℕ, Equiv.Perm (Fin k)

/-- `F` contains the pattern `p = π(1)...π(k)`: there are vertices `v_1, ..., v_k` such that `v_i` is
a proper ancestor of `v_{i+1}` and whose labels are in the same relative order as `π`. -/
def RootedForest.Contains {n : ℕ} (F : RootedForest n) (p : Pattern) : Prop :=
  ∃ v : Fin p.1 → Fin n,
    (∀ i j : Fin p.1, (i : ℕ) + 1 = j → F.Ancestor (v i) (v j)) ∧
    (∀ i j : Fin p.1, v i < v j ↔ p.2 i < p.2 j)

/-- `f_n(S)`: the number of rooted labeled forests on `[n]` that contain no pattern of `S`. -/
noncomputable def numForests (n : ℕ) (S : Finset Pattern) : ℕ :=
  Nat.card {F : RootedForest n // ∀ p ∈ S, ¬ F.Contains p}

/-- `L` is the forest Stanley-Wilf limit of `S`: `f_n(S)^(1/n) / n` tends to `L`. -/
def IsForestLimit (S : Finset Pattern) (L : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (numForests n S : ℝ) ^ (1 / (n : ℝ)) / (n : ℝ)) atTop (𝓝 L)

/-- The pattern begins with its smallest element. -/
def BeginsWithMin (p : Pattern) : Prop := ∃ i : Fin p.1, (i : ℕ) = 0 ∧ ∀ j, p.2 i ≤ p.2 j

/-- The pattern begins with its largest element. -/
def BeginsWithMax (p : Pattern) : Prop := ∃ i : Fin p.1, (i : ℕ) = 0 ∧ ∀ j, p.2 j ≤ p.2 i

/-- `S` is covered: it contains a pattern beginning with its smallest element and a pattern
beginning with its largest element. -/
def Covered (S : Finset Pattern) : Prop :=
  (∃ p ∈ S, BeginsWithMin p) ∧ (∃ p ∈ S, BeginsWithMax p)

/-- The reduction of a pattern `π(1)...π(k)`: the pattern of length `k - 1` in the same relative
order as `π(2)...π(k)` (see `reduction_spec`). -/
def reduction : Pattern → Pattern
  | ⟨0, π⟩ => ⟨0, π⟩
  | ⟨k + 1, π⟩ => ⟨k, (finSuccAboveEquiv (0 : Fin (k + 1))).trans
      ((π.subtypeEquiv (fun a => by simp)).trans (finSuccAboveEquiv (π 0)).symm)⟩

/-- The reduction is in the same relative order as `π(2)...π(k)`. -/
theorem reduction_spec (k : ℕ) (π : Equiv.Perm (Fin (k + 1))) :
    ∃ ρ : Equiv.Perm (Fin k), reduction ⟨k + 1, π⟩ = ⟨k, ρ⟩ ∧
      ∀ i j, ρ i < ρ j ↔ π i.succ < π j.succ := by
  refine ⟨_, rfl, fun i j => ?_⟩
  have key : ∀ i : Fin k, (π 0).succAbove (((finSuccAboveEquiv (0 : Fin (k + 1))).trans
      ((π.subtypeEquiv (fun a => by simp)).trans (finSuccAboveEquiv (π 0)).symm)) i) = π i.succ := by
    intro i
    have h := (finSuccAboveEquiv (π 0)).apply_symm_apply
      ((π.subtypeEquiv (p := fun x => x ≠ 0) (q := fun x => x ≠ π 0) (fun a => by simp))
        (finSuccAboveEquiv (0 : Fin (k + 1)) i))
    refine (congrArg Subtype.val h).trans ?_
    change π ((0 : Fin (k + 1)).succAbove i) = π i.succ
    rw [Fin.succAbove_zero]
  rw [← key i, ← key j]
  exact ((Fin.strictMono_succAbove (π 0)).lt_iff_lt).symm

/-- Conjecture 4.6 of M. Ren, "Stanley-Wilf Limits for Patterns in Rooted Labeled Forests"
(arXiv:2310.02499): if `S = {π_1, ..., π_m}` is a covered set of patterns and `S_i` is obtained from
`S` by replacing `π_i` by its reduction, then `L_S = max_i L_{S_i}`, where `L_S` is the limit of
`f_n(S)^(1/n)/n`. (As in the paper, the pattern `1` is excluded.) -/
def Statement : Prop :=
  ∀ S : Finset Pattern, (∀ p ∈ S, 2 ≤ p.1) → Covered S →
    ∃ (L : ℝ) (M : Pattern → ℝ), IsForestLimit S L ∧
      (∀ p ∈ S, IsForestLimit (insert (reduction p) (S.erase p)) (M p)) ∧
      IsGreatest (M '' (S : Set Pattern)) L

/-! ### Parent functions -/

/-- Proper ancestors with respect to a parent function. -/
def Anc {n : ℕ} (p : Fin n → Option (Fin n)) (u v : Fin n) : Prop :=
  Relation.TransGen (fun u w => p w = some u) u v

lemma anc_sub {n : ℕ} {p : Fin n → Option (Fin n)} (A : Fin n → Fin n → Prop)
    (h : ∀ v u, p v = some u → A v u ∧ ∀ a, A u a → A v a) {a v : Fin n} (hav : Anc p a v) :
    A v a := by
  induction hav with
  | single h1 => exact (h _ _ h1).1
  | tail _ h2 ih => exact (h _ _ h2).2 _ ih

lemma anc_step {n : ℕ} {p : Fin n → Option (Fin n)} {u v : Fin n} (h : p v = some u) :
    Anc p u v := Relation.TransGen.single h

lemma anc_step' {n : ℕ} {p : Fin n → Option (Fin n)} {a u v : Fin n} (h : p v = some u)
    (h' : Anc p a u) : Anc p a v := Relation.TransGen.tail h' h

/-- acyclic, and no label lies strictly between the labels of two ancestors -/
def Nice {n : ℕ} (p : Fin n → Option (Fin n)) : Prop :=
  (∀ v, ¬ Anc p v v) ∧ ∀ v a b, Anc p a v → Anc p b v → a < v → ¬ v < b

open Classical in
/-- leaves whose label exceeds the labels of all ancestors -/
noncomputable def gl {n : ℕ} (p : Fin n → Option (Fin n)) : Finset (Fin n) :=
  univ.filter (fun w => (∀ i, p i ≠ some w) ∧ ∀ a, Anc p a w → a < w)

lemma mem_gl {n : ℕ} {p : Fin n → Option (Fin n)} {w : Fin n} :
    w ∈ gl p ↔ (∀ i, p i ≠ some w) ∧ ∀ a, Anc p a w → a < w := by simp [gl]

/-- insert a new minimum as a leaf below `v` (or as an isolated root) -/
def insL {n : ℕ} (p : Fin n → Option (Fin n)) (v : Option (Fin n)) :
    Fin (n + 1) → Option (Fin (n + 1)) :=
  Fin.cons (v.map Fin.succ) (fun i => (p i).map Fin.succ)

/-- insert a new minimum directly above `w` -/
def insW {n : ℕ} (p : Fin n → Option (Fin n)) (w : Fin n) :
    Fin (n + 1) → Option (Fin (n + 1)) :=
  Fin.cons ((p w).map Fin.succ) (fun i => if i = w then some 0 else (p i).map Fin.succ)

lemma insL_anc {n : ℕ} {p : Fin n → Option (Fin n)} {v : Option (Fin n)} {a x : Fin (n + 1)}
    (h : Anc (insL p v) a x) :
    a ≠ 0 ∧ ∀ i, x = Fin.succ i → ∃ b, a = Fin.succ b ∧ Anc p b i := by
  refine anc_sub (fun x a => a ≠ 0 ∧ ∀ i, x = Fin.succ i → ∃ b, a = Fin.succ b ∧ Anc p b i) ?_ h
  intro x u hu
  induction x using Fin.cases with
  | zero =>
    simp only [insL, Fin.cons_zero, Option.map_eq_some_iff] at hu
    obtain ⟨b, -, rfl⟩ := hu
    refine ⟨⟨Fin.succ_ne_zero b, fun i hi => absurd hi.symm (Fin.succ_ne_zero i)⟩, ?_⟩
    exact fun a ha => ⟨ha.1, fun i hi => absurd hi.symm (Fin.succ_ne_zero i)⟩
  | succ j =>
    simp only [insL, Fin.cons_succ, Option.map_eq_some_iff] at hu
    obtain ⟨b, hb, rfl⟩ := hu
    refine ⟨⟨Fin.succ_ne_zero b, fun i hi => ?_⟩, fun a ha => ⟨ha.1, fun i hi => ?_⟩⟩
    · obtain rfl := Fin.succ_injective _ hi
      exact ⟨b, rfl, anc_step hb⟩
    · obtain rfl := Fin.succ_injective _ hi
      obtain ⟨c, rfl, hc⟩ := ha.2 b rfl
      exact ⟨c, rfl, anc_step' hb hc⟩

lemma insW_anc {n : ℕ} {p : Fin n → Option (Fin n)} {w : Fin n} (hw : ∀ i, p i ≠ some w)
    {a x : Fin (n + 1)} (h : Anc (insW p w) a x) :
    (x = 0 → ∃ b, a = Fin.succ b ∧ Anc p b w) ∧
    ∀ i, x = Fin.succ i → (i = w ∧ a = 0) ∨ ∃ b, a = Fin.succ b ∧ Anc p b i := by
  refine anc_sub (fun x a => (x = 0 → ∃ b, a = Fin.succ b ∧ Anc p b w) ∧
    ∀ i, x = Fin.succ i → (i = w ∧ a = 0) ∨ ∃ b, a = Fin.succ b ∧ Anc p b i) ?_ h
  intro x u hu
  induction x using Fin.cases with
  | zero =>
    simp only [insW, Fin.cons_zero, Option.map_eq_some_iff] at hu
    obtain ⟨b, hb, rfl⟩ := hu
    refine ⟨⟨fun _ => ⟨b, rfl, anc_step hb⟩, fun i hi => absurd hi.symm (Fin.succ_ne_zero i)⟩, ?_⟩
    refine fun a ha => ⟨fun _ => ?_, fun i hi => absurd hi.symm (Fin.succ_ne_zero i)⟩
    rcases ha.2 b rfl with ⟨h1, -⟩ | ⟨c, rfl, hc⟩
    · exact absurd (h1 ▸ hb) (hw w)
    · exact ⟨c, rfl, anc_step' hb hc⟩
  | succ j =>
    simp only [insW, Fin.cons_succ] at hu
    split_ifs at hu with hj
    · subst hj
      obtain rfl : (0 : Fin (n + 1)) = u := by simpa using hu
      refine ⟨⟨fun h => absurd h (Fin.succ_ne_zero j), fun i hi => ?_⟩, fun a ha =>
        ⟨fun h => absurd h (Fin.succ_ne_zero j), fun i hi => ?_⟩⟩
      · exact Or.inl ⟨(Fin.succ_injective _ hi).symm, rfl⟩
      · obtain rfl := Fin.succ_injective _ hi
        exact Or.inr (ha.1 rfl)
    · simp only [Option.map_eq_some_iff] at hu
      obtain ⟨b, hb, rfl⟩ := hu
      refine ⟨⟨fun h => absurd h (Fin.succ_ne_zero j), fun i hi => ?_⟩, fun a ha =>
        ⟨fun h => absurd h (Fin.succ_ne_zero j), fun i hi => ?_⟩⟩
      · obtain rfl := Fin.succ_injective _ hi
        exact Or.inr ⟨b, rfl, anc_step hb⟩
      · obtain rfl := Fin.succ_injective _ hi
        rcases ha.2 b rfl with ⟨h1, -⟩ | ⟨c, rfl, hc⟩
        · exact absurd (h1 ▸ hb) (hw j)
        · exact Or.inr ⟨c, rfl, anc_step' hb hc⟩

lemma insL_nice {n : ℕ} {p : Fin n → Option (Fin n)} (hp : Nice p) (v : Option (Fin n)) :
    Nice (insL p v) := by
  constructor
  · intro x hx
    have h := insL_anc hx
    induction x using Fin.cases with
    | zero => exact h.1 rfl
    | succ i =>
      obtain ⟨b, hb, hb'⟩ := h.2 i rfl
      obtain rfl := Fin.succ_injective _ hb
      exact hp.1 _ hb'
  · intro x a b ha hb hax hxb
    induction x using Fin.cases with
    | zero => exact absurd hax (Fin.not_lt_zero a)
    | succ i =>
      obtain ⟨a, rfl, ha'⟩ := (insL_anc ha).2 i rfl
      obtain ⟨b, rfl, hb'⟩ := (insL_anc hb).2 i rfl
      exact hp.2 i a b ha' hb' (Fin.succ_lt_succ_iff.1 hax) (Fin.succ_lt_succ_iff.1 hxb)

lemma insW_nice {n : ℕ} {p : Fin n → Option (Fin n)} (hp : Nice p) {w : Fin n} (hw : w ∈ gl p) :
    Nice (insW p w) := by
  rw [mem_gl] at hw
  constructor
  · intro x hx
    have h := insW_anc hw.1 hx
    induction x using Fin.cases with
    | zero =>
      obtain ⟨b, hb, -⟩ := h.1 rfl
      exact Fin.succ_ne_zero b hb.symm
    | succ i =>
      rcases h.2 i rfl with ⟨-, h0⟩ | ⟨b, hb, hb'⟩
      · exact Fin.succ_ne_zero i h0
      · obtain rfl := Fin.succ_injective _ hb
        exact hp.1 _ hb'
  · intro x a b ha hb hax hxb
    induction x using Fin.cases with
    | zero => exact absurd hax (Fin.not_lt_zero a)
    | succ i =>
      rcases (insW_anc hw.1 hb).2 i rfl with ⟨-, rfl⟩ | ⟨b, rfl, hb'⟩
      · exact absurd hxb (Fin.not_lt_zero _)
      · rcases (insW_anc hw.1 ha).2 i rfl with ⟨rfl, -⟩ | ⟨a, rfl, ha'⟩
        · exact absurd (Fin.succ_lt_succ_iff.1 hxb) (not_lt.2 (hw.2 b hb').le)
        · exact hp.2 i a b ha' hb' (Fin.succ_lt_succ_iff.1 hax) (Fin.succ_lt_succ_iff.1 hxb)

lemma insL_gl {n : ℕ} (p : Fin n → Option (Fin n)) (v : Option (Fin n)) :
    (gl p).card - 1 ≤ (gl (insL p v)).card := by
  have hsub : ((gl p).filter (fun w => v ≠ some w)).map (Fin.succEmb n) ⊆ gl (insL p v) := by
    intro x hx
    simp only [Finset.mem_map, mem_filter, Fin.coe_succEmb] at hx
    obtain ⟨w, ⟨hw, hv⟩, rfl⟩ := hx
    rw [mem_gl] at hw ⊢
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · induction i using Fin.cases with
      | zero =>
        simp only [insL, Fin.cons_zero, Option.map_eq_some_iff] at hi
        obtain ⟨b, hb, hb'⟩ := hi
        exact hv (by rw [hb, Fin.succ_injective _ hb'])
      | succ j =>
        simp only [insL, Fin.cons_succ, Option.map_eq_some_iff] at hi
        obtain ⟨b, hb, hb'⟩ := hi
        exact hw.1 j (by rw [hb, Fin.succ_injective _ hb'])
    · obtain ⟨b, rfl, hb⟩ := (insL_anc ha).2 w rfl
      exact Fin.succ_lt_succ_iff.2 (hw.2 b hb)
  have h1 := card_le_card hsub
  rw [card_map] at h1
  refine le_trans ?_ h1
  cases v with
  | none => simp
  | some u =>
    have : (gl p).erase u ⊆ (gl p).filter (fun w => some u ≠ some w) := by
      intro w hw
      rw [mem_erase] at hw
      exact mem_filter.2 ⟨hw.2, fun h => hw.1 (Option.some_injective _ h).symm⟩
    exact le_trans (pred_card_le_card_erase) (card_le_card this)

lemma insW_gl {n : ℕ} (p : Fin n → Option (Fin n)) {w0 : Fin n} (hw0 : w0 ∈ gl p) :
    (gl p).card ≤ (gl (insW p w0)).card := by
  rw [mem_gl] at hw0
  rw [← card_map (Fin.succEmb n)]
  refine card_le_card ?_
  intro x hx
  simp only [Finset.mem_map, Fin.coe_succEmb] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [mem_gl] at hw ⊢
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      simp only [insW, Fin.cons_zero, Option.map_eq_some_iff] at hi
      obtain ⟨b, hb, hb'⟩ := hi
      exact hw.1 w0 (by rw [hb, Fin.succ_injective _ hb'])
    | succ j =>
      simp only [insW, Fin.cons_succ] at hi
      split_ifs at hi with hj
      · exact Fin.succ_ne_zero w (Option.some_injective _ hi).symm
      · simp only [Option.map_eq_some_iff] at hi
        obtain ⟨b, hb, hb'⟩ := hi
        exact hw.1 j (by rw [hb, Fin.succ_injective _ hb'])
  · rcases (insW_anc hw0.1 ha).2 w rfl with ⟨-, rfl⟩ | ⟨b, rfl, hb⟩
    · exact Fin.succ_pos w
    · exact Fin.succ_lt_succ_iff.2 (hw.2 b hb)

/-- predecessor, `none` at zero -/
def pr {n : ℕ} (u : Fin (n + 1)) : Option (Fin n) := Fin.cases none some u

/-- delete the minimum, attaching its children to its parent -/
def del {n : ℕ} (q : Fin (n + 1) → Option (Fin (n + 1))) (i : Fin n) : Option (Fin n) :=
  if q i.succ = some 0 then (q 0).bind pr else (q i.succ).bind pr

lemma bind_pr {n : ℕ} (o : Option (Fin n)) : (o.map Fin.succ).bind pr = o := by
  cases o <;> simp [pr]

lemma map_succ_ne {n : ℕ} (o : Option (Fin n)) : o.map Fin.succ ≠ some 0 := by
  cases o <;> simp [Fin.succ_ne_zero]

lemma del_insL {n : ℕ} (p : Fin n → Option (Fin n)) (v : Option (Fin n)) : del (insL p v) = p := by
  funext i
  simp [del, insL, map_succ_ne, bind_pr]

lemma del_insW {n : ℕ} (p : Fin n → Option (Fin n)) (w : Fin n) : del (insW p w) = p := by
  funext i
  by_cases h : i = w
  · subst h; simp [del, insW, bind_pr]
  · simp [del, insW, map_succ_ne, bind_pr, h]

open Classical in
/-- nice parent functions with at least `a` good leaves -/
noncomputable def NN (n a : ℕ) : Finset (Fin n → Option (Fin n)) :=
  univ.filter (fun p => Nice p ∧ a ≤ (gl p).card)

lemma mem_NN {n a : ℕ} {p : Fin n → Option (Fin n)} :
    p ∈ NN n a ↔ Nice p ∧ a ≤ (gl p).card := by simp [NN]

open Classical in
lemma NN_step (n a : ℕ) : (n + 1 + (a + 1)) * (NN n (a + 1)).card ≤ (NN (n + 1) a).card := by
  have hmaps : ∀ p ∈ NN n (a + 1),
      n + 1 + (a + 1) ≤ ((NN (n + 1) a).filter (fun q => del q = p)).card := by
    intro p hp
    rw [mem_NN] at hp
    have hd : Disjoint (univ.image (insL p)) ((gl p).image (insW p)) := by
      rw [disjoint_left]
      intro q h1 h2
      simp only [mem_image, mem_univ, true_and] at h1 h2
      obtain ⟨v, rfl⟩ := h1
      obtain ⟨w, -, hw⟩ := h2
      have := congrFun hw w.succ
      simp only [insL, insW, Fin.cons_succ, if_true] at this
      exact map_succ_ne _ this.symm
    have hsub : univ.image (insL p) ∪ (gl p).image (insW p) ⊆
        (NN (n + 1) a).filter (fun q => del q = p) := by
      intro q hq
      simp only [mem_union, mem_image, mem_univ, true_and] at hq
      rw [mem_filter, mem_NN]
      rcases hq with ⟨v, rfl⟩ | ⟨w, hw, rfl⟩
      · exact ⟨⟨insL_nice hp.1 v, by have := insL_gl p v; omega⟩, del_insL p v⟩
      · exact ⟨⟨insW_nice hp.1 hw, by have := insW_gl p hw; omega⟩, del_insW p w⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_union_of_disjoint hd, card_image_of_injective, card_image_of_injective]
    · simp only [card_univ, Fintype.card_option, Fintype.card_fin]
      omega
    · intro w w' h
      by_contra hne
      have := congrFun h w.succ
      simp only [insW, Fin.cons_succ, if_true, if_neg hne] at this
      exact map_succ_ne _ this.symm
    · intro v v' h
      have := congrFun h 0
      simp only [insL, Fin.cons_zero] at this
      exact Option.map_injective (Fin.succ_injective n) this
  have h1 : ∑ p ∈ NN n (a + 1), ((NN (n + 1) a).filter (fun q => del q = p)).card
      ≤ (NN (n + 1) a).card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun p _ => filter_subset _ _)
    · intro p _ p' _ hne
      rw [Function.onFun, disjoint_left]
      intro q hq hq'
      exact hne ((mem_filter.1 hq).2.symm.trans (mem_filter.1 hq').2)
  refine le_trans ?_ h1
  rw [mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ hmaps

lemma NN_iter (n a i : ℕ) (hi : i ≤ a) :
    (n + 1 + a) ^ i * (NN n a).card ≤ (NN (n + i) (a - i)).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := NN_step (n + i) (a - (i + 1))
    rw [show a - (i + 1) + 1 = a - i by omega, show n + i + 1 + (a - i) = n + 1 + a by omega] at h2
    calc _ = (n + 1 + a) * ((n + 1 + a) ^ i * (NN n a).card) := by ring
      _ ≤ (n + 1 + a) * (NN (n + i) (a - i)).card := Nat.mul_le_mul_left _ h1
      _ ≤ _ := h2

/-! ### Increasing forests -/

/-- possible parents of `i` in an increasing forest -/
def tt {n : ℕ} (i : Fin n) : Finset (Option (Fin n)) := insertNone (Iio i)

lemma card_tt {n : ℕ} (i : Fin n) : (tt i).card = i + 1 := by simp [tt]

/-- parent functions of increasing forests -/
def Inc (n : ℕ) : Finset (Fin n → Option (Fin n)) := Fintype.piFinset tt

lemma mem_Inc {n : ℕ} {p : Fin n → Option (Fin n)} :
    p ∈ Inc n ↔ ∀ i u, p i = some u → u < i := by
  simp [Inc, tt, Fintype.mem_piFinset, mem_insertNone]

lemma card_Inc (n : ℕ) : (Inc n).card = n.factorial := by
  rw [Inc, Fintype.card_piFinset]
  simp only [card_tt]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) n, prod_range_add_one_eq_factorial]

lemma inc_anc {n : ℕ} {p : Fin n → Option (Fin n)} (hp : p ∈ Inc n) {a v : Fin n}
    (h : Anc p a v) : a < v := by
  rw [mem_Inc] at hp
  exact anc_sub (fun v a => a < v) (fun v u hu => ⟨hp v u hu, fun a ha => ha.trans (hp v u hu)⟩) h

lemma inc_nice {n : ℕ} {p : Fin n → Option (Fin n)} (hp : p ∈ Inc n) : Nice p :=
  ⟨fun v hv => lt_irrefl v (inc_anc hp hv), fun _ _ _ _ hb _ hvb =>
    lt_asymm hvb (inc_anc hp hb)⟩

lemma prod_aux (j n : ℕ) (hj : j < n) :
    (∏ i ∈ range n, (if j < i then i else i + 1)) * n = n.factorial * (j + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prod_range_succ]
    rcases Nat.lt_or_ge j n with h | h
    · rw [if_pos h, ih h, Nat.factorial_succ]; ring
    · obtain rfl : j = n := by omega
      rw [if_neg (lt_irrefl _), ← prod_range_add_one_eq_factorial, prod_range_succ]
      congr 2
      refine prod_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [if_neg (by omega)]

lemma card_leaf {n : ℕ} (j : Fin n) :
    ((Inc n).filter (fun p => j ∈ gl p)).card * n = n.factorial * (j + 1) := by
  rw [← prod_aux j n j.2]
  congr 1
  have : (Inc n).filter (fun p => j ∈ gl p) =
      Fintype.piFinset (fun i : Fin n => (tt i).erase (some j)) := by
    ext p
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_erase]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨(mem_gl.1 h2).1 i, Fintype.mem_piFinset.1 h1 i⟩
    · intro h
      have h1 : p ∈ Inc n := Fintype.mem_piFinset.2 fun i => (h i).2
      exact ⟨h1, mem_gl.2 ⟨fun i => (h i).1, fun a ha => inc_anc h1 ha⟩⟩
  rw [this, Fintype.card_piFinset,
    ← Fin.prod_univ_eq_prod_range (fun i => if (j : ℕ) < i then i else i + 1) n]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : j < i
  · rw [card_erase_of_mem (by simp [tt, h]), card_tt, if_pos (by exact_mod_cast h)]; rfl
  · rw [erase_eq_of_notMem (by simpa [tt] using h), card_tt, if_neg (by exact_mod_cast h)]

lemma sum_leaves (n : ℕ) (hn : 0 < n) :
    2 * ∑ p ∈ Inc n, (gl p).card = n.factorial * (n + 1) := by
  have h1 : ∑ p ∈ Inc n, (gl p).card = ∑ j : Fin n, ((Inc n).filter (fun p => j ∈ gl p)).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Inc n) (t := (univ : Finset (Fin n))) (fun p j => j ∈ gl p)
    simpa [bipartiteAbove, bipartiteBelow] using this
  have h2 : (∑ p ∈ Inc n, (gl p).card) * n = n.factorial * ∑ j ∈ range n, (j + 1) := by
    rw [h1, sum_mul, mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => n.factorial * (j + 1)) n]
    exact sum_congr rfl fun j _ => card_leaf j
  have h3 : (∑ j ∈ range n, (j + 1)) * 2 = n * (n + 1) := by
    have := Finset.sum_range_id_mul_two (n + 1)
    rw [sum_range_succ'] at this
    simpa [mul_comm] using this
  refine Nat.eq_of_mul_eq_mul_right hn ?_
  calc _ = 2 * ((∑ p ∈ Inc n, (gl p).card) * n) := by ring
    _ = n.factorial * ((∑ j ∈ range n, (j + 1)) * 2) := by rw [h2]; ring
    _ = _ := by rw [h3]; ring

lemma NN_base (n a : ℕ) (ha : 4 * a ≤ n) : n.factorial ≤ 4 * (NN n a).card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : a = 0 := by omega
    have : (fun i => i.elim0 : Fin 0 → Option (Fin 0)) ∈ NN 0 0 :=
      mem_NN.2 ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, Nat.zero_le _⟩
    have := card_pos.2 ⟨_, this⟩
    simp; omega
  have h1 := sum_leaves n hn
  have h2 : ∑ p ∈ Inc n, (gl p).card ≤ n * (NN n a).card + a * n.factorial := by
    calc ∑ p ∈ Inc n, (gl p).card
        ≤ ∑ p ∈ Inc n, ((if a ≤ (gl p).card then n else 0) + a) := by
          refine sum_le_sum fun p _ => ?_
          have : (gl p).card ≤ n := by simpa using card_le_univ (gl p)
          split_ifs <;> omega
      _ = n * ((Inc n).filter (fun p => a ≤ (gl p).card)).card + a * n.factorial := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_Inc, smul_eq_mul,
            smul_eq_mul]; ring
      _ ≤ _ := by
          gcongr
          intro p hp
          rw [mem_filter] at hp
          exact mem_NN.2 ⟨inc_nice hp.1, hp.2⟩
  have h3 : 4 * (a * n.factorial) ≤ n * n.factorial := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ha
  refine Nat.le_of_mul_le_mul_left ?_ hn
  nlinarith [Nat.factorial_pos n]

lemma NN_lower (m r : ℕ) (hr : r < 9) :
    11 ^ m * (9 * m + r).factorial ≤ 4 * 10 ^ m * (NN (9 * m + r) 0).card := by
  have h1 := NN_base (8 * m + r) (2 * m) (by omega)
  have h2 := NN_iter (8 * m + r) (2 * m) m (by omega)
  have h2' : (NN (8 * m + r + m) (2 * m - m)).card ≤ (NN (9 * m + r) 0).card := by
    rw [show 8 * m + r + m = 9 * m + r by ring]
    refine card_le_card fun p hp => ?_
    rw [mem_NN] at hp ⊢
    exact ⟨hp.1, Nat.zero_le _⟩
  have h3 : (9 * m + r).factorial ≤ (8 * m + r).factorial * (9 * m + r) ^ m := by
    have h := Nat.factorial_mul_ascFactorial (8 * m + r) m
    rw [show 9 * m + r = 8 * m + r + m by ring, ← h]
    exact Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
  have h4 : 11 ^ m * (9 * m + r) ^ m ≤ 10 ^ m * (8 * m + r + 1 + 2 * m) ^ m := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) m
  calc 11 ^ m * (9 * m + r).factorial
      ≤ 11 ^ m * ((8 * m + r).factorial * (9 * m + r) ^ m) := Nat.mul_le_mul_left _ h3
    _ = (8 * m + r).factorial * (11 ^ m * (9 * m + r) ^ m) := by ring
    _ ≤ (4 * (NN (8 * m + r) (2 * m)).card) * (10 ^ m * (8 * m + r + 1 + 2 * m) ^ m) :=
        Nat.mul_le_mul h1 h4
    _ = 4 * 10 ^ m * ((8 * m + r + 1 + 2 * m) ^ m * (NN (8 * m + r) (2 * m)).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (h2.trans h2')

/-! ### The counterexample -/

/-- the pattern 132 -/
def p132 : Pattern := ⟨3, ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩⟩
/-- the pattern 312 -/
def p312 : Pattern := ⟨3, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩⟩

lemma ne_pat : p132 ≠ p312 := by decide

lemma red132 : reduction p132 = ⟨2, Equiv.swap 0 1⟩ := by
  obtain ⟨ρ, h1, h2⟩ := reduction_spec 2 p132.2
  refine h1.trans (congrArg (Sigma.mk 2) ?_)
  clear h1
  revert h2
  revert ρ
  decide
lemma red312 : reduction p312 = ⟨2, 1⟩ := by
  obtain ⟨ρ, h1, h2⟩ := reduction_spec 2 p312.2
  refine h1.trans (congrArg (Sigma.mk 2) ?_)
  clear h1
  revert h2
  revert ρ
  decide

instance (n : ℕ) : Finite (RootedForest n) :=
  Finite.of_injective RootedForest.parent fun _ _ h => RootedForest.ext h

lemma lower (n : ℕ) : (NN n 0).card ≤ numForests n {p132, p312} := by
  rw [numForests, ← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun p => ⟨⟨p.1, (mem_NN.1 p.2).1.1⟩, ?_⟩) ?_
  · have hn := (mem_NN.1 p.2).1
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · rintro ⟨v, h1, h2⟩
      have a01 := h1 (0 : Fin 3) (1 : Fin 3) rfl
      have a12 := h1 (1 : Fin 3) (2 : Fin 3) rfl
      exact hn.2 _ _ _ (a01.trans a12) a12 ((h2 (0 : Fin 3) (2 : Fin 3)).2 (by decide))
        ((h2 (2 : Fin 3) (1 : Fin 3)).2 (by decide))
    · rintro ⟨v, h1, h2⟩
      have a01 := h1 (0 : Fin 3) (1 : Fin 3) rfl
      have a12 := h1 (1 : Fin 3) (2 : Fin 3) rfl
      exact hn.2 _ _ _ a12 (a01.trans a12) ((h2 (1 : Fin 3) (2 : Fin 3)).2 (by decide))
        ((h2 (2 : Fin 3) (0 : Fin 3)).2 (by decide))
  · intro p q h
    have := congrArg (fun F => F.1.parent) h
    exact Subtype.ext this

lemma upper21 (n : ℕ) (S : Finset Pattern) (hS : (⟨2, Equiv.swap 0 1⟩ : Pattern) ∈ S) :
    numForests n S ≤ n.factorial := by
  rw [← card_Inc, ← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun F => ⟨F.1.parent, ?_⟩) ?_
  · rw [mem_Inc]
    intro i u hu
    by_contra hlt
    rcases (not_lt.1 hlt).eq_or_lt with rfl | hlt
    · exact F.1.acyclic i (Relation.TransGen.single hu)
    · refine F.2 _ hS ⟨![u, i], ?_, ?_⟩
      · intro a b hab
        change Fin 2 at a b
        fin_cases a <;> fin_cases b <;> simp at hab ⊢
        exact Relation.TransGen.single hu
      · intro a b
        change Fin 2 at a b
        fin_cases a <;> fin_cases b <;> simp [hlt, hlt.le]
  · intro F G h
    exact Subtype.ext (RootedForest.ext (congrArg Subtype.val h))

lemma upper12 (n : ℕ) (S : Finset Pattern) (hS : (⟨2, 1⟩ : Pattern) ∈ S) :
    numForests n S ≤ n.factorial := by
  rw [← card_Inc, ← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun F => ⟨fun i => (F.1.parent (Fin.rev i)).map Fin.rev, ?_⟩) ?_
  · rw [mem_Inc]
    intro i u hu
    simp only [Option.map_eq_some_iff] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    by_contra hlt
    have hle : u ≤ Fin.rev i := by
      rw [← Fin.rev_le_rev, Fin.rev_rev]; exact not_lt.1 hlt
    rcases hle.eq_or_lt with rfl | hlt
    · exact F.1.acyclic _ (Relation.TransGen.single hu)
    · refine F.2 _ hS ⟨![u, Fin.rev i], ?_, ?_⟩
      · intro a b hab
        change Fin 2 at a b
        fin_cases a <;> fin_cases b <;> simp at hab ⊢
        exact Relation.TransGen.single hu
      · intro a b
        change Fin 2 at a b
        fin_cases a <;> fin_cases b <;> simp [hlt, hlt.le]
  · intro F G h
    refine Subtype.ext (RootedForest.ext (funext fun i => ?_))
    have := congrFun (congrArg Subtype.val h) (Fin.rev i)
    simp only [Fin.rev_rev] at this
    exact Option.map_injective Fin.rev_injective this

/-- Quantitative form: up to the factor `1/8`, there are at least `(11/10)^(n/9) n!` forests
avoiding `{132, 312}`. -/
theorem main_lower (n : ℕ) :
    (1 / 8 : ℝ) * ((11 / 10 : ℝ) ^ (1 / 9 : ℝ)) ^ n * n.factorial
      ≤ numForests n {p132, p312} := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 9 ∧ n = 9 * m + r := ⟨n / 9, n % 9, by omega, by omega⟩
  have h1 : (11 : ℝ) ^ m * (9 * m + r).factorial
      ≤ 4 * 10 ^ m * numForests (9 * m + r) {p132, p312} := by
    exact_mod_cast (NN_lower m r hr).trans (Nat.mul_le_mul_left _ (lower _))
  set c : ℝ := (11 / 10 : ℝ) ^ (1 / 9 : ℝ) with hc
  have hc9 : c ^ 9 = 11 / 10 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc1 : 1 ≤ c := Real.one_le_rpow (by norm_num) (by norm_num)
  have hcr : c ^ r ≤ 2 := by
    calc c ^ r ≤ c ^ 9 := pow_le_pow_right₀ hc1 hr.le
      _ ≤ 2 := by rw [hc9]; norm_num
  have h2 : (11 / 10 : ℝ) ^ m * (9 * m + r).factorial
      ≤ 4 * numForests (9 * m + r) {p132, p312} := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hpos : (0 : ℝ) ≤ (11 / 10 : ℝ) ^ m * (9 * m + r).factorial := by positivity
  rw [pow_add, pow_mul, hc9]
  nlinarith [mul_le_mul_of_nonneg_left hcr hpos]

/-- Both reduced sets are avoided by at most `n!` forests. -/
theorem upper_reduced (n : ℕ) (q : Pattern) (hq : q ∈ ({p132, p312} : Finset Pattern)) :
    numForests n (insert (reduction q) (({p132, p312} : Finset Pattern).erase q)) ≤ n.factorial := by
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact upper21 n _ (by rw [red132]; exact mem_insert_self _ _)
  · exact upper12 n _ (by rw [red312]; exact mem_insert_self _ _)

/-- The failure does not depend on the existence of the limit `L_S`: for every `n` and both `i`,
`f_n(S) ≥ (1/8) c^n f_n(S_i)` with the constant `c = (11/10)^(1/9) > 1`. -/
theorem exponential_gap (n : ℕ) (q : Pattern) (hq : q ∈ ({p132, p312} : Finset Pattern)) :
    (1 / 8 : ℝ) * ((11 / 10 : ℝ) ^ (1 / 9 : ℝ)) ^ n *
      numForests n (insert (reduction q) (({p132, p312} : Finset Pattern).erase q))
      ≤ numForests n {p132, p312} :=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast upper_reduced n q hq) (by positivity)).trans
    (main_lower n)

/-- Conjecture 4.6 fails for `S = {132, 312}`. -/
theorem solution : ¬ Statement := by
  intro hSt
  obtain ⟨L, M, hL, hM, hmax⟩ := hSt {p132, p312}
    (by intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> decide)
    ⟨⟨p132, by simp, (0 : Fin 3), rfl, by decide⟩, ⟨p312, by simp, (0 : Fin 3), rfl, by decide⟩⟩
  obtain ⟨q, hq, hqL⟩ := hmax.1
  have hMq := hM q hq
  rw [hqL] at hMq
  have hup := fun n => upper_reduced n q hq
  set c : ℝ := (11 / 10 : ℝ) ^ (1 / 9 : ℝ) with hc
  have hc1 : 1 < c := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h8 : Tendsto (fun n : ℕ => (1 / 8 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have := (Real.continuousAt_const_rpow (a := (1 / 8 : ℝ)) (b := 0) (by norm_num)).tendsto.comp hinv
    simpa [Function.comp_def] using this
  -- the n-th root of the lower bound
  have hroot : ∀ n : ℕ, 0 < n → (1 / 8 : ℝ) ^ (1 / (n : ℝ)) * c *
      ((n.factorial : ℝ) ^ (1 / (n : ℝ)) / n) ≤
      (numForests n {p132, p312} : ℝ) ^ (1 / (n : ℝ)) / n := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h := Real.rpow_le_rpow (by positivity) (main_lower n) (z := 1 / (n : ℝ)) (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hn',
      Real.rpow_one] at h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (by positivity)
  -- c * L ≤ L
  have hle : 1 * c * L ≤ L := by
    refine le_of_tendsto_of_tendsto ((h8.mul_const c).mul hMq) hL ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine le_trans ?_ (hroot n hn)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hup n) (by positivity)
  -- L is positive
  have hge : 1 * c * Real.exp (-1) ≤ L := by
    refine le_of_tendsto_of_tendsto ((h8.mul_const c).mul_const _) hL ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine le_trans ?_ (hroot n hn)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hn' : (0 : ℝ) < n := by positivity
    have h1 := Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
    have h2 : (n * Real.exp (-1)) ^ n ≤ (n.factorial : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at h1
      rw [mul_pow, ← Real.exp_nat_mul, mul_neg_one, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      linarith
    have h3 := Real.rpow_le_rpow (by positivity) h2 (z := 1 / (n : ℝ)) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hn'.ne',
      Real.rpow_one] at h3
    rw [le_div_iff₀ hn']
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hge
  nlinarith

end Swarm
