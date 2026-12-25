import Mathlib

namespace Swarm

open Finset

/-- The join `G ∨ H` of two graphs: disjoint copies of `G` and `H` together with all edges between
the vertices of `G` and the vertices of `H`. -/
def join {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ completeBipartiteGraph V W

/-- `P(G, m)`: the number of proper `m`-colourings of `G`. -/
noncomputable def numColorings {V : Type*} (G : SimpleGraph V) (m : ℕ) : ℕ :=
  Nat.card (G.Coloring (Fin m))

/-- `P(G, L)`: the number of proper `L`-colourings of `G`, i.e. proper colourings `f` with
`f v ∈ L v` for every vertex `v`. Colours are natural numbers. -/
noncomputable def numListColorings {V : Type*} (G : SimpleGraph V) (L : V → Finset ℕ) : ℕ :=
  Nat.card {f : V → ℕ // (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v}

/-- The list colour function `P_ℓ(G, m)`: the minimum of `P(G, L)` over all `m`-assignments `L`,
i.e. all assignments of lists of exactly `m` colours to the vertices. -/
noncomputable def listColorFunction {V : Type*} (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ L : V → Finset ℕ, (∀ v, (L v).card = m) ∧ numListColorings G L = n}

/-- `G` is enumeratively chromatic-choosable if `P_ℓ(G, m) = P(G, m)` for every `m ∈ {1, 2, …}`. -/
def EnumerativelyChromaticChoosable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ m : ℕ, 1 ≤ m → listColorFunction G m = numColorings G m

/-- Conjecture of Allred and Mudrock (arXiv:2505.05662, Conjecture 6; arXiv:2611.28340,
Conjecture 2): for any (finite, nonempty, simple) graph `G` there is a `p ∈ {1, 2, …}` such that
`K_p ∨ G` is enumeratively chromatic-choosable. -/
def Statement : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
    ∃ p : ℕ, 1 ≤ p ∧ EnumerativelyChromaticChoosable (join (⊤ : SimpleGraph (Fin p)) G)

/-- `f` is a proper colouring of `G`. -/
def Pr {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop := ∀ u v, G.Adj u v → f u ≠ f v

open Classical in
/-- The finset of proper `L`-colourings. -/
noncomputable def cols {V : Type*} [Fintype V] (G : SimpleGraph V) (L : V → Finset ℕ) :
    Finset (V → ℕ) := (Fintype.piFinset L).filter (Pr G)

lemma mem_cols {V : Type*} [Fintype V] {G : SimpleGraph V} {L : V → Finset ℕ} {f : V → ℕ} :
    f ∈ cols G L ↔ (∀ v, f v ∈ L v) ∧ Pr G f := by
  classical
  simp [cols, Fintype.mem_piFinset]

/-- Number of proper `L`-colourings. -/
noncomputable def cnt {V : Type*} [Fintype V] (G : SimpleGraph V) (L : V → Finset ℕ) : ℕ :=
  (cols G L).card

/-- Number of proper colourings from `m` colours. -/
noncomputable def chr {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) : ℕ :=
  cnt G (fun _ => range m)

lemma numList_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (L : V → Finset ℕ) :
    numListColorings G L = cnt G L := by
  unfold numListColorings cnt
  rw [← Nat.card_eq_finsetCard (cols G L)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun f => by
    rw [mem_cols]; rfl))

lemma cnt_const {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset ℕ) :
    cnt G (fun _ => A) = Nat.card (G.Coloring (Fin A.card)) := by
  rw [← numList_eq]
  unfold numListColorings
  let e := A.equivFin
  refine Nat.card_congr ⟨fun f => SimpleGraph.Coloring.mk (fun v => e ⟨f.1 v, f.2.1 v⟩) ?_,
    fun c => ⟨fun v => (e.symm (c v)).1, fun v => (e.symm (c v)).2, ?_⟩, ?_, ?_⟩
  · intro u v h h'
    have := e.injective h'
    exact f.2.2 u v h (by simpa using this)
  · intro u v h h'
    exact c.valid h (e.symm.injective (Subtype.ext h'))
  · intro f
    ext v
    change ((e.symm (e ⟨f.1 v, f.2.1 v⟩)).1 : ℕ) = f.1 v
    simp
  · intro c
    ext v
    change ((e ⟨(e.symm (c v)).1, (e.symm (c v)).2⟩) : ℕ) = (c v : ℕ)
    simp

lemma cnt_const_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset ℕ) :
    cnt G (fun _ => A) = chr G A.card := by
  rw [chr, cnt_const, cnt_const, card_range]

lemma numColorings_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    numColorings G m = chr G m := by
  rw [chr, cnt_const, card_range, numColorings]

/-- `P(G,L) ≥ r · P(G,m)` for all `m`-assignments `L`. -/
def Bd {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) (r : ℝ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = m) → r * chr G m ≤ cnt G L

lemma Bd.mono {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} {r s : ℝ} (h : Bd G m r)
    (hs : s ≤ r) : Bd G m s := fun L hL =>
  (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans (h L hL)

lemma lcf_of_Bd {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} (h : Bd G m 1) :
    listColorFunction G m = numColorings G m := by
  rw [numColorings_eq]
  unfold listColorFunction
  apply le_antisymm
  · exact Nat.sInf_le ⟨fun _ => range m, fun _ => card_range m, numList_eq _ _⟩
  · refine le_csInf ⟨_, fun _ => range m, fun _ => card_range m, rfl⟩ ?_
    rintro n ⟨L, hL, rfl⟩
    have := h L hL
    rw [one_mul] at this
    rw [numList_eq]
    exact_mod_cast this

lemma cnt_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (L : W → Finset ℕ) : cnt G (fun v => L (e v)) = cnt H L := by
  rw [← numList_eq, ← numList_eq]
  unfold numListColorings
  refine Nat.card_congr ⟨fun f => ⟨fun w => f.1 (e.symm w), fun w => by
      simpa using f.2.1 (e.symm w), fun u v h => f.2.2 _ _ (e.symm.map_rel_iff.2 h)⟩,
    fun f => ⟨fun v => f.1 (e v), fun v => f.2.1 _, fun u v h => f.2.2 _ _ (e.map_rel_iff.2 h)⟩,
    ?_, ?_⟩
  · intro f; ext v; simp
  · intro f; ext v; simp

lemma chr_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m : ℕ) : chr G m = chr H m := cnt_iso e (fun _ => range m)

lemma Bd_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} {r : ℝ} (h : Bd G m r) : Bd H m r := by
  intro L hL
  have := h (fun v => L (e v)) (fun v => hL _)
  rwa [cnt_iso, chr_iso e] at this

/-! ### Adding a dominating vertex -/

/-- `K_1 ∨ G`. -/
def cone {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · trivial
    · trivial
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl _ h⟩

lemma cnt_cone {V : Type*} [Fintype V] (G : SimpleGraph V) (L : Option V → Finset ℕ) :
    cnt (cone G) L = ∑ c ∈ L none, cnt G (fun v => (L (some v)).erase c) := by
  unfold cnt
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun f _ => ⟨f none, fun v => f (some v)⟩)
    (fun x _ => fun o => o.elim x.1 x.2) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_cols] at hf
    simp only [mem_sigma, mem_cols, mem_erase]
    exact ⟨hf.1 _, fun v => ⟨hf.2 (some v) none trivial, hf.1 _⟩, fun u v h => hf.2 _ _ h⟩
  · rintro ⟨c, g⟩ hx
    simp only [mem_sigma, mem_cols, mem_erase] at hx
    rw [mem_cols]
    refine ⟨?_, ?_⟩
    · rintro (_ | v)
      · exact hx.1
      · exact (hx.2.1 v).2
    · rintro (_ | u) (_ | v) h
      · exact h.elim
      · exact (hx.2.1 v).1.symm
      · exact (hx.2.1 u).1
      · exact hx.2.2 u v h
  · intro f _
    funext o
    cases o <;> rfl
  · rintro ⟨c, g⟩ _
    rfl

lemma chr_cone {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    chr (cone G) (m + 1) = (m + 1) * chr G m := by
  rw [chr, cnt_cone]
  rw [Finset.sum_congr rfl (g := fun _ => chr G m)]
  · simp
  · intro c hc
    rw [cnt_const_eq, card_erase_of_mem hc, card_range]; rfl

lemma chr_cone_zero {V : Type*} [Fintype V] (G : SimpleGraph V) : chr (cone G) 0 = 0 := by
  rw [chr, cnt_cone]; simp

/-! ### Larger lists -/

lemma avg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : V → Finset ℕ) (v : V)
    (m : ℕ) (hv : (L v).card = m + 1) :
    ∑ x ∈ L v, cnt G (Function.update L v ((L v).erase x)) = m * cnt G L := by
  have h1 : ∀ x ∈ L v, cnt G (Function.update L v ((L v).erase x)) =
      ∑ f ∈ cols G L, if f v ≠ x then 1 else 0 := by
    intro x _
    rw [← card_filter]
    unfold cnt
    congr 1
    ext f
    rw [mem_filter, mem_cols, mem_cols]
    constructor
    · rintro ⟨h, h'⟩
      have hh := h v
      rw [Function.update_self, mem_erase] at hh
      refine ⟨⟨fun w => ?_, h'⟩, hh.1⟩
      by_cases hw : w = v
      · subst hw; exact hh.2
      · simpa [hw] using h w
    · rintro ⟨⟨h, h'⟩, hx⟩
      refine ⟨fun w => ?_, h'⟩
      by_cases hw : w = v
      · subst hw; simpa using ⟨hx, h w⟩
      · simpa [hw] using h w
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ f ∈ cols G L, (∑ x ∈ L v, if f v ≠ x then 1 else 0) = m := by
    intro f hf
    rw [← card_filter, filter_ne, card_erase_of_mem ((mem_cols.1 hf).1 v), hv]; rfl
  rw [sum_congr rfl h2]
  simp [cnt, mul_comm]

lemma big_lists {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m)
    (b : ℝ) (hb : ∀ L : V → Finset ℕ, (∀ v, (L v).card = m) → b ≤ cnt G L) (S : Finset V) :
    ∀ L : V → Finset ℕ, (∀ v, (L v).card = if v ∈ S then m + 1 else m) →
      b * (1 + 1 / (m : ℝ)) ^ S.card ≤ cnt G L := by
  induction S using Finset.induction_on with
  | empty => intro L hL; simpa using hb L (by simpa using hL)
  | insert a S ha ih =>
    intro L hL
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hva : (L a).card = m + 1 := by simpa using hL a
    have h1 := avg G L a m hva
    have h2 : ∀ x ∈ L a, b * (1 + 1 / (m : ℝ)) ^ S.card ≤
        (cnt G (Function.update L a ((L a).erase x)) : ℝ) := by
      intro x hx
      apply ih
      intro v
      by_cases hv : v = a
      · subst hv
        simp [ha, card_erase_of_mem hx, hva]
      · simpa [hv] using hL v
    have h3 := Finset.sum_le_sum h2
    rw [← Nat.cast_sum, h1, sum_const, hva, nsmul_eq_mul] at h3
    rw [card_insert_of_notMem ha, pow_succ]
    push_cast at h3
    have : b * ((1 + 1 / (m : ℝ)) ^ S.card * (1 + 1 / (m : ℝ))) =
        ((m + 1 : ℝ) * (b * (1 + 1 / (m : ℝ)) ^ S.card)) / m := by
      field_simp
    rw [this, div_le_iff₀ hm']
    linarith

/-! ### Lists that differ little from a common list -/

/-- By symmetry of the colours in `A`, each colour of `A` is equally likely at `w`. -/
lemma sym_count {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset ℕ) (T : V → Finset ℕ)
    (hT : ∀ w, T w = A ∨ Disjoint (T w) A) (w : V) (hw : T w = A) (a : ℕ) (ha : a ∈ A) :
    A.card * ((cols G T).filter (fun f => f w = a)).card = cnt G T := by
  have key : ∀ x ∈ A, ((cols G T).filter (fun f => f w = x)).card =
      ((cols G T).filter (fun f => f w = a)).card := by
    intro x hx
    have maps : ∀ f ∈ cols G T, (fun v => Equiv.swap x a (f v)) ∈ cols G T := by
      intro f hf
      rw [mem_cols] at hf ⊢
      refine ⟨fun v => ?_, fun u v h h' => hf.2 u v h ((Equiv.swap x a).injective h')⟩
      have h1 := hf.1 v
      rcases hT v with h | h
      · rw [h] at h1 ⊢
        simp only [Equiv.swap_apply_def]
        split_ifs <;> assumption
      · have hx' : f v ≠ x := fun e => (Finset.disjoint_left.1 h) (e ▸ h1) hx
        have ha' : f v ≠ a := fun e => (Finset.disjoint_left.1 h) (e ▸ h1) ha
        simpa only [Equiv.swap_apply_of_ne_of_ne hx' ha'] using h1
    refine Finset.card_bij' (fun f _ => fun v => Equiv.swap x a (f v))
      (fun f _ => fun v => Equiv.swap x a (f v)) ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_filter] at hf ⊢
      exact ⟨maps f hf.1, by simp [hf.2]⟩
    · intro f hf
      rw [mem_filter] at hf ⊢
      exact ⟨maps f hf.1, by simp [hf.2]⟩
    · intro f _; funext v; simp
    · intro f _; funext v; simp
  have h1 : cnt G T = ∑ x ∈ A, ((cols G T).filter (fun f => f w = x)).card := by
    unfold cnt
    exact Finset.card_eq_sum_card_fiberwise (fun f hf => by
      have := (mem_cols.1 hf).1 w
      rw [hw] at this
      exact this)
  rw [h1, sum_congr rfl key, sum_const, smul_eq_mul]

/-- Union bound: forbidding `D` (vertex, colour) pairs loses at most a fraction `D / |A|`. -/
lemma loss {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset ℕ) (T X : V → Finset ℕ)
    (hT : ∀ w, T w = A ∨ Disjoint (T w) A) (hX : ∀ w, X w ⊆ A) (hX' : ∀ w, T w = A ∨ X w = ∅) :
    A.card * cnt G T ≤ A.card * cnt G (fun w => T w \ X w) + (∑ w, (X w).card) * cnt G T := by
  classical
  have hsub : cols G T ⊆ cols G (fun w => T w \ X w) ∪
      univ.biUnion (fun w => (X w).biUnion (fun a => (cols G T).filter (fun f => f w = a))) := by
    intro f hf
    rw [mem_union, mem_cols]
    by_cases h : ∀ w, f w ∉ X w
    · left
      exact ⟨fun w => mem_sdiff.2 ⟨(mem_cols.1 hf).1 w, h w⟩, (mem_cols.1 hf).2⟩
    · right
      push Not at h
      obtain ⟨w, hw⟩ := h
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨w, f w, hw, hf, rfl⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : A.card * (univ.biUnion (fun w => (X w).biUnion
      (fun a => (cols G T).filter (fun f => f w = a)))).card ≤ (∑ w, (X w).card) * cnt G T := by
    calc _ ≤ A.card * ∑ w, ∑ a ∈ X w, ((cols G T).filter (fun f => f w = a)).card := by
          apply Nat.mul_le_mul_left
          refine card_biUnion_le.trans (sum_le_sum fun w _ => card_biUnion_le)
      _ = ∑ w, ∑ a ∈ X w, A.card * ((cols G T).filter (fun f => f w = a)).card := by
          rw [mul_sum]; simp_rw [mul_sum]
      _ = ∑ w, ∑ a ∈ X w, cnt G T := by
          refine sum_congr rfl fun w _ => sum_congr rfl fun a ha => ?_
          rcases hX' w with h | h
          · exact sym_count G A T hT w h a (hX w ha)
          · simp [h] at ha
      _ = _ := by simp [sum_mul]
  have h3 : A.card * cnt G T ≤ A.card * (cnt G (fun w => T w \ X w) + _) :=
    Nat.mul_le_mul_left _ h1
  rw [mul_add] at h3
  exact h3.trans (Nat.add_le_add_left h2 _)

/-- If `v` has a clique of size at least `|A| - k` in its neighbourhood, then recolouring `v` with a
new colour `b` is at most `k`-to-one on proper colourings from `A`. -/
lemma recolour {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset ℕ) (k b : ℕ)
    (hb : b ∉ A) (v : V) (S : Finset V) (hS : ∀ s ∈ S, G.Adj v s)
    (hS' : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → G.Adj s t) (hk : A.card ≤ S.card + k) :
    cnt G (fun _ => A) ≤ k * cnt G (Function.update (fun _ => A) v {b}) := by
  unfold cnt
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun f : V → ℕ => (Function.update f v b : V → ℕ)) ?_ k ?_
  · intro f hf
    rw [mem_cols] at hf
    rw [mem_cols]
    have hne : ∀ w, f w ≠ b := fun w e => hb (e ▸ hf.1 w)
    refine ⟨fun w => ?_, fun u w h => ?_⟩
    · by_cases hw : w = v
      · subst hw; simp
      · simpa [hw] using hf.1 w
    · by_cases hu : u = v
      · subst hu
        have : w ≠ u := (G.ne_of_adj h).symm
        simpa [this] using (hne w).symm
      · by_cases hw : w = v
        · subst hw; simpa [hu] using hne u
        · simpa [hu, hw] using hf.2 u w h
  · intro g hg
    have hvS : ∀ s ∈ S, s ≠ v := fun s hs => (G.ne_of_adj (hS s hs)).symm
    by_cases hE : ((cols G fun _ => A).filter (fun f => Function.update f v b = g)) = ∅
    · rw [hE]; simp
    obtain ⟨f0, hf0⟩ := Finset.nonempty_iff_ne_empty.2 hE
    rw [mem_filter, mem_cols] at hf0
    have hval : ∀ f : V → ℕ, Function.update f v b = g → ∀ w, w ≠ v → f w = g w := by
      intro f h w hw
      rw [← h]; simp [hw]
    have himg : (S.image g).card = S.card := by
      apply card_image_of_injOn
      intro s hs t ht hst
      by_contra hne
      apply hf0.1.2 s t (hS' s hs t ht hne)
      rw [hval f0 hf0.2 s (hvS s hs), hval f0 hf0.2 t (hvS t ht)]
      exact hst
    have hsubA : S.image g ⊆ A := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      rw [← hval f0 hf0.2 s (hvS s hs)]
      exact hf0.1.1 s
    have hc : (A \ S.image g).card ≤ k := by
      rw [card_sdiff_of_subset hsubA, himg]; omega
    refine le_trans (Finset.card_le_card_of_injOn (fun f => f v) ?_ ?_) hc
    · intro f hf
      rw [mem_coe, mem_filter, mem_cols] at hf
      rw [mem_coe, mem_sdiff]
      refine ⟨hf.1.1 v, fun h => ?_⟩
      obtain ⟨s, hs, h⟩ := mem_image.1 h
      apply hf.1.2 v s (hS s hs)
      rw [hval f hf.2 s (hvS s hs)]
      exact h.symm
    · intro f hf f' hf' h
      rw [mem_coe, mem_filter] at hf hf'
      funext w
      by_cases hw : w = v
      · subst hw; exact h
      · rw [hval f hf.2 w hw, hval f' hf'.2 w hw]

lemma near {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hA : 1 ≤ A.card)
    (hcl : ∀ v, ∃ S : Finset V, (∀ s ∈ S, G.Adj v s) ∧ (∀ s ∈ S, ∀ t ∈ S, s ≠ t → G.Adj s t) ∧
      A.card ≤ S.card + k)
    (L : V → Finset ℕ) (hL : ∀ v, (L v).card = A.card)
    (hD : (k + 1) * ∑ v, (A \ L v).card ≤ A.card) :
    cnt G (fun _ => A) ≤ cnt G L := by
  by_cases h0 : ∀ v, L v = A
  · have : L = fun _ => A := funext h0
    rw [this]
  push Not at h0
  obtain ⟨v, hv⟩ := h0
  have hbex : ∃ b ∈ L v, b ∉ A := by
    by_contra h
    push Not at h
    exact hv (eq_of_subset_of_card_le h (hL v).ge)
  obtain ⟨b, hbL, hbA⟩ := hbex
  obtain ⟨S, h1, h2, h3⟩ := hcl v
  have hrec := recolour G A k b hbA v S h1 h2 h3
  set T : V → Finset ℕ := Function.update (fun _ => A) v {b} with hTdef
  have hTv : T v = {b} := by simp [hTdef]
  have hTw : ∀ w, w ≠ v → T w = A := fun w hw => by simp [hTdef, hw]
  set X : V → Finset ℕ := Function.update (fun w => A \ L w) v ∅ with hXdef
  have hXv : X v = ∅ := by simp [hXdef]
  have hXw : ∀ w, w ≠ v → X w = A \ L w := fun w hw => by simp [hXdef, hw]
  set D := ∑ v, (A \ L v).card with hDdef
  have l1 : A.card * cnt G (fun _ => A) ≤ A.card * cnt G (fun w => A \ (A \ L w)) +
      D * cnt G (fun _ => A) := loss G A (fun _ => A) (fun w => A \ L w) (fun _ => Or.inl rfl)
    (fun _ => sdiff_subset) (fun _ => Or.inl rfl)
  have l2 := loss G A T X
    (fun w => by
      by_cases hw : w = v
      · right; rw [hw, hTv]; simpa using hbA
      · left; exact hTw w hw)
    (fun w => by
      by_cases hw : w = v
      · rw [hw, hXv]; simp
      · rw [hXw w hw]; exact sdiff_subset)
    (fun w => by
      by_cases hw : w = v
      · right; rw [hw, hXv]
      · left; exact hTw w hw)
  have hXD : ∑ w, (X w).card ≤ D := by
    apply sum_le_sum
    intro w _
    by_cases hw : w = v
    · rw [hw, hXv]; simp
    · rw [hXw w hw]
  have hun : cnt G (fun w => A \ (A \ L w)) + cnt G (fun w => T w \ X w) ≤ cnt G L := by
    unfold cnt
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro f hf
      rw [mem_union, mem_cols, mem_cols] at hf
      rw [mem_cols]
      rcases hf with hf | hf
      · refine ⟨fun w => ?_, hf.2⟩
        have := hf.1 w
        simp only [mem_sdiff, not_and, not_not] at this
        exact this.2 this.1
      · refine ⟨fun w => ?_, hf.2⟩
        have := hf.1 w
        by_cases hw : w = v
        · subst hw
          rw [hTv, hXv] at this
          simp only [sdiff_empty, mem_singleton] at this
          rw [this]; exact hbL
        · rw [hTw w hw, hXw w hw] at this
          simp only [mem_sdiff, not_and, not_not] at this
          exact this.2 this.1
    · rw [Finset.disjoint_left]
      intro f hf hf'
      rw [mem_cols] at hf hf'
      have h1 := hf.1 v
      have h2 := hf'.1 v
      rw [hTv, hXv] at h2
      simp only [sdiff_empty, mem_singleton] at h2
      rw [h2] at h1
      exact hbA (mem_sdiff.1 h1).1
  -- arithmetic
  set P := cnt G (fun _ => A)
  set R := cnt G T
  set P' := cnt G (fun w => A \ (A \ L w))
  set R' := cnt G (fun w => T w \ X w)
  set N := A.card
  have l2' : N * R ≤ N * R' + D * R := l2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hXD) _)
  have hDN : D ≤ N := by nlinarith
  have hfin : k * N * P ≤ k * N * cnt G L := by
    clear l2 hXD hDdef hcl hL h3
    zify at *
    have e1 : (N - D) * P ≤ (N : ℤ) * P' := by linarith
    have e2 : (N - D) * R ≤ (N : ℤ) * R' := by linarith
    have e3 : (N - D) * (P : ℤ) ≤ (N - D) * (k * R) :=
      mul_le_mul_of_nonneg_left hrec (by linarith)
    have e4 : (k : ℤ) * N * (P' + R') ≤ k * N * cnt G L :=
      mul_le_mul_of_nonneg_left hun (by positivity)
    have e5 : (k : ℤ) * ((N - D) * P) ≤ k * (N * P') := mul_le_mul_of_nonneg_left e1 (by positivity)
    have e6 : (k : ℤ) * ((N - D) * R) ≤ k * (N * R') := mul_le_mul_of_nonneg_left e2 (by positivity)
    have e7 : ((k + 1) * D : ℤ) * P ≤ N * P := mul_le_mul_of_nonneg_right hD (by positivity)
    linarith
  exact Nat.le_of_mul_le_mul_left hfin (by positivity)

/-! ### The recursion -/

lemma step {V : Type*} [Fintype V] (G : SimpleGraph V) (M k : ℕ) (hM : 1 ≤ M)
    (hk : 1 ≤ k) (r : ℝ) (hr : 0 ≤ r) (h : Bd G M r)
    (hcl : ∀ v, ∃ S : Finset (Option V), (∀ s ∈ S, (cone G).Adj v s) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (cone G).Adj s t) ∧ M + 1 ≤ S.card + k) :
    Bd (cone G) (M + 1) (min 1 (r * (1 + 1 / ((k + 1) * M)))) := by
  classical
  intro L hL
  set A := L none with hAdef
  have hAc : A.card = M + 1 := hL none
  set D := ∑ v, (A \ L v).card with hD
  have hchr : chr (cone G) (M + 1) = cnt (cone G) (fun _ => A) := by rw [cnt_const_eq, hAc]
  by_cases hc : (k + 1) * D ≤ A.card
  · have := near (cone G) A k hk (by omega) (by rw [hAc]; exact hcl) L
      (fun v => by rw [hL, hAc]) hc
    calc _ ≤ (1 : ℝ) * chr (cone G) (M + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [one_mul, hchr]; exact_mod_cast this
  · push Not at hc
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hb : 0 ≤ r * chr G M := mul_nonneg hr (Nat.cast_nonneg _)
    have hterm : ∀ c ∈ A, r * chr G M * (1 + ((univ.filter (fun v => c ∉ L (some v))).card : ℝ) / M)
        ≤ (cnt G (fun v => (L (some v)).erase c) : ℝ) := by
      intro c _
      have := big_lists G M hM (r * chr G M) (fun L hL => h L hL)
        (univ.filter (fun v => c ∉ L (some v))) (fun v => (L (some v)).erase c) (by
          intro v
          by_cases hcv : c ∈ L (some v)
          · simp [hcv, card_erase_of_mem, hL]
          · simp [hcv, hL])
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hb) this
      have hB := one_add_mul_le_pow (a := 1 / (M : ℝ))
        (by have : 0 ≤ 1 / (M : ℝ) := by positivity
            linarith) (univ.filter (fun v => c ∉ L (some v))).card
      refine le_trans (le_of_eq ?_) hB
      ring
    have hsum := sum_le_sum hterm
    have hDsum : ∑ c ∈ A, (univ.filter (fun v => c ∉ L (some v))).card = D := by
      rw [hD, Fintype.sum_option]
      rw [← hAdef, Finset.sdiff_self, Finset.card_empty, zero_add]
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter]
      congr 1
      ext c
      simp
    rw [cnt_cone]
    push_cast
    refine le_trans ?_ hsum
    rw [← mul_sum, sum_add_distrib, ← sum_div, ← Nat.cast_sum, hDsum, chr_cone]
    simp only [sum_const, hAc, nsmul_eq_mul, mul_one]
    have hDr : (M + 1 : ℝ) ≤ (k + 1) * D := by
      rw [hAc] at hc; exact_mod_cast hc.le
    have h5 : (M + 1 : ℝ) * (1 / ((k + 1) * M)) ≤ D / M := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hM']
      nlinarith
    calc min 1 (r * (1 + 1 / ((k + 1) * M))) * ((((M + 1) * chr G M : ℕ)) : ℝ)
        ≤ (r * (1 + 1 / ((k + 1) * M))) * ((((M + 1) * chr G M : ℕ)) : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ = r * chr G M * ((M + 1) + (M + 1) * (1 / ((k + 1) * M))) := by push_cast; ring
      _ ≤ r * chr G M * (((M + 1 : ℕ) : ℝ) + D / M) := by
          apply mul_le_mul_of_nonneg_left _ hb
          push_cast; linarith

/-! ### The graphs `K_p ∨ G` -/

section joinlemmas
variable {V : Type*}

/-- `K_p ∨ G`. -/
abbrev KJ (p : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin p ⊕ V) :=
  join (⊤ : SimpleGraph (Fin p)) G

lemma kj_ll (p : ℕ) (G : SimpleGraph V) (i j : Fin p) :
    (KJ p G).Adj (.inl i) (.inl j) ↔ i ≠ j := by simp [KJ, join]
lemma kj_lr (p : ℕ) (G : SimpleGraph V) (i : Fin p) (v : V) :
    (KJ p G).Adj (.inl i) (.inr v) := by simp [KJ, join]
lemma kj_rl (p : ℕ) (G : SimpleGraph V) (i : Fin p) (v : V) :
    (KJ p G).Adj (.inr v) (.inl i) := by simp [KJ, join]
lemma kj_rr (p : ℕ) (G : SimpleGraph V) (u v : V) :
    (KJ p G).Adj (.inr u) (.inr v) ↔ G.Adj u v := by simp [KJ, join]

/-- `K_1 ∨ (K_p ∨ G) ≅ K_{p+1} ∨ G`. -/
def coneIso (p : ℕ) (G : SimpleGraph V) : cone (KJ p G) ≃g KJ (p + 1) G where
  toFun
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr v) => .inr v
  invFun
    | .inl i => Fin.cases none (fun j => some (.inl j)) i
    | .inr v => some (.inr v)
  left_inv := by rintro (_ | i | v) <;> simp
  right_inv := by
    rintro (i | v)
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · simp
  map_rel_iff' := by
    rintro (_ | i | v) (_ | j | w)
    · exact ⟨fun h => ((kj_ll _ _ _ _).1 h rfl).elim, fun h => h.elim⟩
    · exact ⟨fun _ => trivial, fun _ => (kj_ll _ _ _ _).2 (Fin.succ_ne_zero _).symm⟩
    · exact ⟨fun _ => trivial, fun _ => kj_lr _ _ _ _⟩
    · exact ⟨fun _ => trivial, fun _ => (kj_ll _ _ _ _).2 (Fin.succ_ne_zero _)⟩
    · exact ((kj_ll _ _ _ _).trans (Fin.succ_injective _).ne_iff).trans (kj_ll _ _ _ _).symm
    · exact ⟨fun _ => kj_lr _ _ _ _, fun _ => kj_lr _ _ _ _⟩
    · exact ⟨fun _ => trivial, fun _ => kj_rl _ _ _ _⟩
    · exact ⟨fun _ => kj_rl _ _ _ _, fun _ => kj_rl _ _ _ _⟩
    · exact (kj_rr _ _ _ _).trans (kj_rr _ _ _ _).symm

/-- `K_0 ∨ G ≅ G`. -/
def zeroIso (G : SimpleGraph V) : G ≃g KJ 0 G where
  toEquiv := (Equiv.emptySum (Fin 0) V).symm
  map_rel_iff' := by intro a b; exact kj_rr _ _ _ _

lemma cliques [Nonempty V] (p : ℕ) (G : SimpleGraph V) (v : Option (Fin p ⊕ V)) :
    ∃ S : Finset (Option (Fin p ⊕ V)), (∀ s ∈ S, (cone (KJ p G)).Adj v s) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (cone (KJ p G)).Adj s t) ∧ p + 1 ≤ S.card := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  -- the clique of all dominating vertices together with one vertex of `G`
  have big : ∀ w : V, ∃ T : Finset (Option (Fin p ⊕ V)), some (.inr w) ∈ T ∧ T.card = p + 2 ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → (cone (KJ p G)).Adj s t) ∧
      (∀ s, (∀ u, s ≠ some (.inr u)) → s ∈ T) := by
    intro w
    let g : Option (Option (Fin p)) → Option (Fin p ⊕ V)
      | none => none
      | some none => some (.inr w)
      | some (some i) => some (.inl i)
    have hg : Function.Injective g := by
      rintro (_ | _ | i) (_ | _ | j) h <;> simp_all [g]
    refine ⟨univ.image g, mem_image.2 ⟨some none, mem_univ _, rfl⟩, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ hg]; simp
    · intro s hs t ht hst
      obtain ⟨x, -, rfl⟩ := mem_image.1 hs
      obtain ⟨y, -, rfl⟩ := mem_image.1 ht
      have hxy : x ≠ y := fun h => hst (h ▸ rfl)
      rcases x with (_ | _ | i) <;> rcases y with (_ | _ | j)
      · exact (hxy rfl).elim
      · trivial
      · trivial
      · trivial
      · exact (hxy rfl).elim
      · exact kj_rl _ _ _ _
      · trivial
      · exact kj_lr _ _ _ _
      · exact (kj_ll _ _ _ _).2 (fun h => hxy (h ▸ rfl))
    · rintro (_ | i | u) h
      · exact mem_image.2 ⟨none, mem_univ _, rfl⟩
      · exact mem_image.2 ⟨some (some i), mem_univ _, rfl⟩
      · exact (h u rfl).elim
  have fin : ∀ w : V, (∃ T : Finset (Option (Fin p ⊕ V)), v ∈ T ∧ T.card = p + 2 ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → (cone (KJ p G)).Adj s t)) → _ := fun w ⟨T, h1, h2, h3⟩ =>
    (⟨T.erase v, fun s hs => h3 v h1 s (mem_of_mem_erase hs) (ne_of_mem_erase hs).symm,
      fun s hs t ht => h3 s (mem_of_mem_erase hs) t (mem_of_mem_erase ht), by
        rw [card_erase_of_mem h1, h2]; omega⟩ :
      ∃ S : Finset (Option (Fin p ⊕ V)), (∀ s ∈ S, (cone (KJ p G)).Adj v s) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → (cone (KJ p G)).Adj s t) ∧ p + 1 ≤ S.card)
  by_cases hv : ∃ u, v = some (.inr u)
  · obtain ⟨u, rfl⟩ := hv
    obtain ⟨T, a, b, c, -⟩ := big u
    exact fin u ⟨T, a, b, c⟩
  · push Not at hv
    obtain ⟨T, a, b, c, d⟩ := big v0
    exact fin v0 ⟨T, d v hv, b, c⟩

variable [Fintype V]

lemma chr_succ (p m : ℕ) (G : SimpleGraph V) :
    chr (KJ (p + 1) G) (m + 1) = (m + 1) * chr (KJ p G) m := by
  rw [← chr_iso (coneIso p G), chr_cone]

lemma chr_zero_of_lt (G : SimpleGraph V) (p : ℕ) : ∀ m, m < p → chr (KJ p G) m = 0 := by
  induction p with
  | zero => intro m h; omega
  | succ p ih =>
    intro m h
    cases m with
    | zero => rw [← chr_iso (coneIso p G), chr_cone_zero]
    | succ m => rw [chr_succ, ih m (by omega), mul_zero]

lemma chr_zero_add (G : SimpleGraph V) (k : ℕ) (h : chr G k = 0) (p : ℕ) :
    chr (KJ p G) (p + k) = 0 := by
  induction p with
  | zero => rw [zero_add, ← chr_iso (zeroIso G), h]
  | succ p ih => rw [show p + 1 + k = p + k + 1 by omega, chr_succ, ih, mul_zero]

lemma chr_nil [Nonempty V] (G : SimpleGraph V) : chr G 0 = 0 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  unfold chr cnt
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro f hf
  have := (mem_cols.1 hf).1 v
  simp at this

lemma Bd_of_chr {W : Type*} [Fintype W] {H : SimpleGraph W} {m : ℕ} (h : chr H m = 0) (r : ℝ) :
    Bd H m r := by
  intro L _
  rw [h]; simp

lemma step_KJ [Nonempty V] (G : SimpleGraph V) (p k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 ≤ r)
    (h : Bd (KJ p G) (p + k) r) :
    Bd (KJ (p + 1) G) (p + 1 + k) (min 1 (r * (1 + 1 / ((k + 1) * (p + k))))) := by
  have := step (KJ p G) (p + k) k (by omega) hk r hr h (fun v => by
    obtain ⟨S, h1, h2, h3⟩ := cliques p G v
    exact ⟨S, h1, h2, by omega⟩)
  rw [show p + 1 + k = p + k + 1 by omega]
  have h' := Bd_iso (coneIso p G) this
  push_cast at h'
  exact h'

lemma iter [Nonempty V] (G : SimpleGraph V) (p k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 ≤ r)
    (h : Bd (KJ p G) (p + k) r) (j : ℕ) :
    Bd (KJ (p + j) G) (p + j + k)
      (min 1 (r * (1 + ∑ i ∈ range j, 1 / (((k : ℝ) + 1) * (p + i + k))))) := by
  induction j with
  | zero => exact h.mono (by simp)
  | succ j ih =>
    have hS : 0 ≤ ∑ i ∈ range j, 1 / (((k : ℝ) + 1) * (p + i + k)) :=
      sum_nonneg fun i _ => by positivity
    set S := ∑ i ∈ range j, 1 / (((k : ℝ) + 1) * (p + i + k))
    have h0 : 0 ≤ min 1 (r * (1 + S)) := le_min zero_le_one (by positivity)
    have := step_KJ G (p + j) k hk _ h0 ih
    refine Bd.mono this ?_
    rw [sum_range_succ]
    push_cast
    set x := 1 / (((k : ℝ) + 1) * (p + j + k))
    have hx : 0 ≤ x := by positivity
    refine le_min (min_le_left _ _) ?_
    rcases le_total 1 (r * (1 + S)) with h1 | h1
    · rw [min_eq_left h1]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h1]
      refine (min_le_right _ _).trans ?_
      have : 0 ≤ r * (S * x) := by positivity
      nlinarith

lemma Bd_up [Nonempty V] (G : SimpleGraph V) (p q k : ℕ) (hk : 1 ≤ k) (hpq : p ≤ q)
    (h : Bd (KJ p G) (p + k) 1) : Bd (KJ q G) (q + k) 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hpq
  refine (iter G p k hk 1 zero_le_one h j).mono ?_
  refine le_min le_rfl ?_
  have : 0 ≤ ∑ i ∈ range j, 1 / (((k : ℝ) + 1) * (p + i + k)) :=
    sum_nonneg fun i _ => by positivity
  linarith

lemma eventually_one [Nonempty V] (G : SimpleGraph V) (p k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : 0 < r)
    (h : Bd (KJ p G) (p + k) r) : ∃ q, Bd (KJ q G) (q + k) 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpk : (0 : ℝ) < p + k := by positivity
  set c : ℝ := 1 / ((k + 1) * (p + k)) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨j, hj⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (1 / (r * c))).exists
  refine ⟨p + j, (iter G p k hk r hr.le h j).mono (le_min le_rfl ?_)⟩
  have h1 : c * ∑ i ∈ range j, 1 / ((i : ℝ) + 1) ≤
      ∑ i ∈ range j, 1 / (((k : ℝ) + 1) * (p + i + k)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hc, one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h2 : (p + i + k : ℝ) ≤ (p + k) * (i + 1) := by
      have : (1 : ℝ) ≤ p + k := by have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
                                   linarith
      nlinarith
    calc ((k : ℝ) + 1) * (p + i + k) ≤ (k + 1) * ((p + k) * (i + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h3 : 1 ≤ r * (c * ∑ i ∈ range j, 1 / ((i : ℝ) + 1)) := by
    rw [div_le_iff₀ (by positivity)] at hj
    linarith
  have h4 := mul_le_mul_of_nonneg_left h1 hr.le
  linarith

end joinlemmas

/-! ### Choosability of `K_p ∨ G` for large `p` -/

/-- A graph is colourable from lists if it is so whenever the lists have a small union. -/
lemma small_union {W : Type*} [Fintype W] (H : SimpleGraph W) (N : ℕ)
    (h : ∀ L : W → Finset ℕ, (∀ v, (L v).card = N) →
      (univ.biUnion L).card < Fintype.card W → ∃ f : W → ℕ, (∀ v, f v ∈ L v) ∧ Pr H f)
    (L : W → Finset ℕ) (hL : ∀ v, (L v).card = N) : ∃ f : W → ℕ, (∀ v, f v ∈ L v) ∧ Pr H f := by
  classical
  by_cases hall : ∀ S : Finset W, S.card ≤ (S.biUnion L).card
  · obtain ⟨f, hf, hf'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).1 hall
    exact ⟨f, hf', fun u v huv e => H.ne_of_adj huv (hf e)⟩
  push Not at hall
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image
    (univ.filter (fun S : Finset W => (S.biUnion L).card < S.card)) Finset.card
    (by obtain ⟨S, hS⟩ := hall; exact ⟨S, by simpa using hS⟩)
  simp only [mem_filter, mem_univ, true_and] at hX hmax
  have hXne : X.Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨x0, hx0⟩ := hXne
  let L' : W → Finset ℕ := fun v => if v ∈ X then L v else L x0
  have hL'sub : univ.biUnion L' ⊆ X.biUnion L := by
    intro c hc
    obtain ⟨v, -, hv⟩ := mem_biUnion.1 hc
    by_cases hvX : v ∈ X
    · exact mem_biUnion.2 ⟨v, hvX, by simpa [L', hvX] using hv⟩
    · exact mem_biUnion.2 ⟨x0, hx0, by simpa [L', hvX] using hv⟩
  obtain ⟨f, hf, hfp⟩ := h L' (fun v => by by_cases hv : v ∈ X <;> simp [L', hv, hL])
    (lt_of_le_of_lt (card_le_card hL'sub) (lt_of_lt_of_le hX (card_le_univ X)))
  have hall2 : ∀ S : Finset {v // v ∉ X}, S.card ≤
      (S.biUnion (fun v => L v.1 \ X.biUnion L)).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
    · simp
    set S' : Finset W := S.map (Function.Embedding.subtype _) with hS'
    have hdisj : Disjoint X S' := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨s, -, rfl⟩ := mem_map.1 hv'
      exact s.2 hv
    have hcard : (X ∪ S').card = X.card + S.card := by
      rw [card_union_of_disjoint hdisj, hS', card_map]
    have hnot : (X ∪ S').card ≤ ((X ∪ S').biUnion L).card := by
      by_contra hlt
      have := hmax _ (not_le.1 hlt)
      have : 0 < S.card := card_pos.2 ⟨s0, hs0⟩
      omega
    have hsub : (X ∪ S').biUnion L ⊆ X.biUnion L ∪
        S.biUnion (fun v => L v.1 \ X.biUnion L) := by
      intro c hc
      by_cases hcX : c ∈ X.biUnion L
      · exact mem_union_left _ hcX
      · obtain ⟨v, hv, hcv⟩ := mem_biUnion.1 hc
        rcases mem_union.1 hv with hv | hv
        · exact (hcX (mem_biUnion.2 ⟨v, hv, hcv⟩)).elim
        · obtain ⟨s, hs, rfl⟩ := mem_map.1 hv
          exact mem_union_right _ (mem_biUnion.2 ⟨s, hs, mem_sdiff.2 ⟨hcv, hcX⟩⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  obtain ⟨g, hg, hg'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall2
  have hfX : ∀ v ∈ X, f v ∈ X.biUnion L := fun v hv =>
    mem_biUnion.2 ⟨v, hv, by simpa [L', hv] using hf v⟩
  refine ⟨fun v => if hv : v ∈ X then f v else g ⟨v, hv⟩, fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : v ∈ X
    · simpa [L', hv] using hf v
    · simpa [hv] using (mem_sdiff.1 (hg' ⟨v, hv⟩)).1
  · by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · simpa [hu, hv] using hfp u v huv
    · simp only [hu, hv, dite_true, dite_false]
      exact fun e => (mem_sdiff.1 (hg' ⟨v, hv⟩)).2 (e ▸ hfX u hu)
    · simp only [hu, hv, dite_true, dite_false]
      exact fun e => (mem_sdiff.1 (hg' ⟨u, hu⟩)).2 (e ▸ hfX v hv)
    · simp only [hu, hv, dite_false]
      intro e
      have := hg e
      exact H.ne_of_adj huv (congrArg Subtype.val this)

lemma choosable {V : Type*} [Fintype V] (G : SimpleGraph V) (k p : ℕ) (hG : chr G k ≠ 0)
    (hp : Fintype.card V * Fintype.card V ≤ p) (L : Fin p ⊕ V → Finset ℕ)
    (hL : ∀ v, (L v).card = p + k) : ∃ f, (∀ v, f v ∈ L v) ∧ Pr (KJ p G) f := by
  classical
  refine small_union (KJ p G) (p + k) ?_ L hL
  clear hL L
  intro L hL hU
  set U := univ.biUnion L with hUdef
  set n := Fintype.card V with hn
  have hsubU : ∀ v, L v ⊆ U := fun v c hc => mem_biUnion.2 ⟨v, mem_univ _, hc⟩
  have hUc : U.card < p + n := by simpa [Fintype.card_sum] using hU
  -- common colours of the vertices of `G`
  set C := U \ univ.biUnion (fun v : V => U \ L (.inr v)) with hC
  have hCL : ∀ v : V, C ⊆ L (.inr v) := by
    intro v c hc
    rw [hC, mem_sdiff] at hc
    by_contra h
    exact hc.2 (mem_biUnion.2 ⟨v, mem_univ _, mem_sdiff.2 ⟨hc.1, h⟩⟩)
  by_cases hn0 : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hn0
    have hall : ∀ S : Finset (Fin p), S.card ≤ (S.biUnion (fun i => L (.inl i))).card := by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · simp
      have h1 : S.card ≤ p := by simpa using card_le_univ S
      have h2 := card_le_card (subset_biUnion_of_mem (fun i => L (.inl i)) hs)
      rw [hL] at h2
      omega
    obtain ⟨g, hg, hg'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    refine ⟨Sum.elim g (fun _ => 0), ?_, ?_⟩
    · rintro (i | v)
      · exact hg' i
      · exact isEmptyElim v
    · rintro (i | v) (j | w) h
      · exact fun e => (kj_ll _ _ _ _).1 h (hg e)
      · exact isEmptyElim w
      · exact isEmptyElim v
      · exact isEmptyElim v
  have hCk : k ≤ C.card := by
    have h1 : (univ.biUnion (fun v : V => U \ L (.inr v))).card ≤ n * (U.card - (p + k)) := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl (fun v _ => by rw [card_sdiff_of_subset (hsubU _), hL])]
      simp [hn]
    have h2 : U.card - (univ.biUnion (fun v : V => U \ L (.inr v))).card ≤ C.card :=
      le_card_sdiff _ _
    have hne : p + k ≤ U.card := by
      have : Nonempty V := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hn0)
      obtain ⟨v⟩ := ‹Nonempty V›
      rw [← hL (.inr v)]
      exact card_le_card (hsubU _)
    have h3 : n * (U.card - (p + k)) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨T, hTC, hTk⟩ := exists_subset_card_eq hCk
  have hTchr : cnt G (fun _ => T) ≠ 0 := by rw [cnt_const_eq, hTk]; exact hG
  obtain ⟨c, hc⟩ := card_pos.1 (Nat.pos_of_ne_zero hTchr)
  rw [mem_cols] at hc
  have hall : ∀ S : Finset (Fin p), S.card ≤ (S.biUnion (fun i => L (.inl i) \ T)).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · simp
    have h1 : S.card ≤ p := by simpa using card_le_univ S
    have h2 := card_le_card (subset_biUnion_of_mem (fun i => L (.inl i) \ T) hs)
    have h3 : (L (.inl s)).card - T.card ≤ (L (.inl s) \ T).card := le_card_sdiff _ _
    rw [hL, hTk] at h3
    omega
  obtain ⟨g, hg, hg'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine ⟨Sum.elim g c, ?_, ?_⟩
  · rintro (i | v)
    · exact (mem_sdiff.1 (hg' i)).1
    · exact hCL v (hTC (hc.1 v))
  · rintro (i | v) (j | w) h
    · exact fun e => (kj_ll _ _ _ _).1 h (hg e)
    · exact fun e => (mem_sdiff.1 (hg' i)).2 ((show g i = c w from e) ▸ hc.1 w)
    · exact fun e => (mem_sdiff.1 (hg' j)).2 ((show c v = g j from e) ▸ hc.1 v)
    · exact hc.2 v w ((kj_rr _ _ _ _).1 h)

/-- For each fixed `k ≥ 1`, some `K_q ∨ G` is good with `q + k` colours. -/
lemma fixed_k {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    ∃ q, Bd (KJ q G) (q + k) 1 := by
  by_cases hG : chr G k = 0
  · exact ⟨0, Bd_of_chr (chr_zero_add G k hG 0) 1⟩
  set p := Fintype.card V * Fintype.card V with hp
  set c := chr (KJ p G) (p + k) with hc
  have hr : (0 : ℝ) < 1 / (c + 1) := by positivity
  refine eventually_one G p k hk _ hr ?_
  intro L hL
  obtain ⟨f, hf, hf'⟩ := choosable G k p hG le_rfl L hL
  have h1 : 1 ≤ cnt (KJ p G) L := card_pos.2 ⟨f, mem_cols.2 ⟨hf, hf'⟩⟩
  have h1' : (1 : ℝ) ≤ cnt (KJ p G) L := by exact_mod_cast h1
  refine le_trans ?_ h1'
  rw [← hc, one_div_mul_eq_div, div_le_one (by positivity)]
  linarith

/-! ### Many colours -/

section bonferroni
variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Assignments that are monochromatic on `e`. -/
noncomputable def bad (L : V → Finset ℕ) (e : Sym2 V) : Finset (V → ℕ) :=
  (Fintype.piFinset L).filter (fun f => (e.map f).IsDiag)

lemma mem_bad {L : V → Finset ℕ} {a b : V} {f : V → ℕ} :
    f ∈ bad L s(a, b) ↔ (∀ v, f v ∈ L v) ∧ f a = f b := by
  simp [bad, Fintype.mem_piFinset]

lemma pi_card (L : V → Finset ℕ) (k : ℕ) (hL : ∀ v, (L v).card = k) :
    (Fintype.piFinset L).card = k ^ Fintype.card V := by
  rw [Fintype.card_piFinset]; simp [hL]

lemma bad_le (L : V → Finset ℕ) (k : ℕ) (hL : ∀ v, (L v).card = k) (e : Sym2 V)
    (he : ¬ e.IsDiag) : k * (bad L e).card ≤ k ^ Fintype.card V := by
  induction e using Sym2.ind with
  | _ a b =>
  have hab : b ≠ a := fun h => he (by simp [h])
  rw [← pi_card L k hL, ← hL a, ← card_product]
  refine card_le_card_of_injOn (fun x => Function.update x.2 a x.1) ?_ ?_
  · rintro ⟨x, f⟩ h
    rw [mem_coe, mem_product, mem_bad] at h
    rw [mem_coe, Fintype.mem_piFinset]
    intro v
    by_cases hv : v = a
    · subst hv; simpa using h.1
    · simpa [hv] using h.2.1 v
  · rintro ⟨x, f⟩ h ⟨y, g⟩ h' hxy
    rw [mem_coe, mem_product, mem_bad] at h h'
    simp only at h h' hxy
    have hv : ∀ v, v ≠ a → f v = g v := fun v hv => by
      have := congrFun hxy v
      simpa [hv] using this
    have hx : x = y := by simpa using congrFun hxy a
    have : f = g := by
      funext v
      by_cases hva : v = a
      · subst hva; rw [h.2.2, h'.2.2]; exact hv b hab
      · exact hv v hva
    rw [hx, this]

lemma bad_ge (A : Finset ℕ) (e : Sym2 V) (he : ¬ e.IsDiag) :
    A.card ^ Fintype.card V ≤ A.card * (bad (fun _ => A) e).card := by
  induction e using Sym2.ind with
  | _ a b =>
  have hab : b ≠ a := fun h => he (by simp [h])
  rw [← pi_card (fun _ : V => A) A.card (fun _ => rfl), ← card_product]
  refine card_le_card_of_injOn (fun g => (g a, Function.update g a (g b))) ?_ ?_
  · intro g hg
    rw [mem_coe, Fintype.mem_piFinset] at hg
    rw [mem_coe, mem_product, mem_bad]
    refine ⟨hg a, fun v => ?_, ?_⟩
    · by_cases hv : v = a
      · subst hv; simpa using hg b
      · simpa [hv] using hg v
    · simp [hab]
  · intro g _ g' _ h
    simp only [Prod.mk.injEq] at h
    funext v
    by_cases hv : v = a
    · subst hv; exact h.1
    · simpa [hv] using congrFun h.2 v

lemma pair_le (A : Finset ℕ) (e e' : Sym2 V) (he : ¬ e.IsDiag) (he' : ¬ e'.IsDiag) (hne : e ≠ e') :
    A.card * A.card * (bad (fun _ => A) e ∩ bad (fun _ => A) e').card ≤
      A.card ^ Fintype.card V := by
  have key : ∃ a b, e = s(a, b) ∧ a ∉ e' := by
    induction e using Sym2.ind with
    | _ a b =>
    have hab : a ≠ b := fun h => he (by simp [h])
    by_cases ha : a ∈ e'
    · by_cases hb : b ∈ e'
      · exact (hne ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩).symm).elim
      · exact ⟨b, a, Sym2.eq_swap, hb⟩
    · exact ⟨a, b, rfl, ha⟩
  obtain ⟨a, b, rfl, ha⟩ := key
  have hab : b ≠ a := fun h => he (by simp [h])
  induction e' using Sym2.ind with
  | _ c d =>
  have hcd : d ≠ c := fun h => he' (by simp [h])
  rw [Sym2.mem_iff, not_or] at ha
  obtain ⟨hac, had⟩ := ha
  rw [← pi_card (fun _ : V => A) A.card (fun _ => rfl), ← card_product, ← card_product]
  refine card_le_card_of_injOn
    (fun x => Function.update (Function.update x.2 a x.1.1) c x.1.2) ?_ ?_
  · rintro ⟨⟨x, y⟩, f⟩ h
    rw [mem_coe, mem_product, mem_product, mem_inter, mem_bad, mem_bad] at h
    rw [mem_coe, Fintype.mem_piFinset]
    intro v
    by_cases hv : v = c
    · subst hv; simpa using h.1.2
    · by_cases hv' : v = a
      · subst hv'; simpa [hv] using h.1.1
      · simpa [hv, hv'] using h.2.1.1 v
  · rintro ⟨⟨x, y⟩, f⟩ h ⟨⟨x', y'⟩, g⟩ h' hxy
    rw [mem_coe, mem_product, mem_product, mem_inter, mem_bad, mem_bad] at h h'
    simp only at h h' hxy
    have hv : ∀ v, v ≠ a → v ≠ c → f v = g v := fun v hv hv' => by
      simpa [hv, hv'] using congrFun hxy v
    have hy : y = y' := by simpa using congrFun hxy c
    have hx : x = x' := by simpa [hac] using congrFun hxy a
    have hc : f c = g c := by
      rw [h.2.2.2, h'.2.2.2]; exact hv d (Ne.symm had) hcd
    have hv2 : ∀ v, v ≠ a → f v = g v := fun v hva => by
      by_cases hvc : v = c
      · rw [hvc, hc]
      · exact hv v hva hvc
    have : f = g := by
      funext v
      by_cases hva : v = a
      · rw [hva, h.2.1.2, h'.2.1.2]; exact hv2 b hab
      · exact hv2 v hva
    rw [hx, hy, this]

lemma not_diag {G : SimpleGraph V} {E : Finset (Sym2 V)} (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet)
    {e : Sym2 V} (he : e ∈ E) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet ((hE e).1 he)

/-- First Bonferroni inequality, for all lists. -/
lemma bonf1 (G : SimpleGraph V) (E : Finset (Sym2 V)) (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet)
    (L : V → Finset ℕ) (k : ℕ) (hL : ∀ v, (L v).card = k) :
    k * k ^ Fintype.card V ≤ k * cnt G L + E.card * k ^ Fintype.card V := by
  have hsub : Fintype.piFinset L ⊆ cols G L ∪ E.biUnion (bad L) := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    by_cases h : Pr G f
    · exact mem_union_left _ (mem_cols.2 ⟨hf, h⟩)
    · unfold Pr at h
      push Not at h
      obtain ⟨u, v, huv, h⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨s(u, v), (hE _).2 huv, mem_bad.2 ⟨hf, h⟩⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [pi_card L k hL] at h1
  have h2 : k * (E.biUnion (bad L)).card ≤ E.card * k ^ Fintype.card V := by
    calc _ ≤ k * ∑ e ∈ E, (bad L e).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ e ∈ E, k * (bad L e).card := mul_sum _ _ _
      _ ≤ ∑ e ∈ E, k ^ Fintype.card V := sum_le_sum fun e he => bad_le L k hL e (not_diag hE he)
      _ = _ := by simp
  have h3 := Nat.mul_le_mul_left k h1
  rw [mul_add] at h3
  exact h3.trans (Nat.add_le_add_left h2 _)

/-- Second Bonferroni inequality, for constant lists. -/
lemma bonf2 (G : SimpleGraph V) (E : Finset (Sym2 V)) (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet)
    (k : ℕ) :
    k * k * chr G k + E.card * (k * k ^ Fintype.card V) ≤
      k * k * k ^ Fintype.card V + E.card * (E.card * k ^ Fintype.card V) := by
  set A := range k with hA
  have hAk : A.card = k := card_range k
  set B : Sym2 V → Finset (V → ℕ) := bad (fun _ => A) with hB
  set F : Sym2 V → Finset (V → ℕ) := fun e => B e \ (E.erase e).biUnion (fun e' => B e ∩ B e')
    with hF
  have hdisj : (E : Set (Sym2 V)).PairwiseDisjoint F := by
    intro e he e' he' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf hf'
    rw [hF, mem_sdiff] at hf hf'
    exact hf.2 (mem_biUnion.2 ⟨e', mem_erase.2 ⟨hne.symm, he'⟩, mem_inter.2 ⟨hf.1, hf'.1⟩⟩)
  have hdisj2 : Disjoint (cols G (fun _ => A)) (E.biUnion F) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hf'
    have hfe := (mem_sdiff.1 hfe).1
    induction e using Sym2.ind with
    | _ a b => exact (mem_cols.1 hf).2 a b ((hE _).1 he) (mem_bad.1 hfe).2
  have h1 : chr G k + ∑ e ∈ E, (F e).card ≤ k ^ Fintype.card V := by
    rw [← card_biUnion hdisj, ← pi_card (fun _ : V => A) k (fun _ => hAk)]
    unfold chr cnt
    rw [← card_union_of_disjoint hdisj2]
    apply card_le_card
    intro f hf
    rw [Fintype.mem_piFinset]
    rcases mem_union.1 hf with hf | hf
    · exact (mem_cols.1 hf).1
    · obtain ⟨e, -, hfe⟩ := mem_biUnion.1 hf
      have hfe := (mem_sdiff.1 hfe).1
      induction e using Sym2.ind with
      | _ a b => exact (mem_bad.1 hfe).1
  have h2 : ∀ e ∈ E, k * k ^ Fintype.card V ≤ k * k * (F e).card +
      E.card * k ^ Fintype.card V := by
    intro e he
    have a1 := bad_ge A e (not_diag hE he)
    rw [hAk] at a1
    have a2 : (B e).card ≤ (F e).card + ((E.erase e).biUnion (fun e' => B e ∩ B e')).card := by
      have := card_le_card_sdiff_add_card (t := (E.erase e).biUnion (fun e' => B e ∩ B e'))
        (s := B e)
      exact this
    have a3 : k * k * ((E.erase e).biUnion (fun e' => B e ∩ B e')).card ≤
        E.card * k ^ Fintype.card V := by
      calc _ ≤ k * k * ∑ e' ∈ E.erase e, (B e ∩ B e').card :=
            Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ e' ∈ E.erase e, k * k * (B e ∩ B e').card := mul_sum _ _ _
        _ ≤ ∑ e' ∈ E.erase e, k ^ Fintype.card V := by
            refine sum_le_sum fun e' he' => ?_
            have := pair_le A e e' (not_diag hE he) (not_diag hE (mem_of_mem_erase he'))
              (ne_of_mem_erase he').symm
            rwa [hAk] at this
        _ = (E.erase e).card * k ^ Fintype.card V := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
    calc k * k ^ Fintype.card V ≤ k * (k * (B e).card) := Nat.mul_le_mul_left _ a1
      _ = k * k * (B e).card := by ring
      _ ≤ k * k * ((F e).card + ((E.erase e).biUnion (fun e' => B e ∩ B e')).card) :=
          Nat.mul_le_mul_left _ a2
      _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left a3 _
  have h3 := sum_le_sum h2
  rw [sum_const, sum_add_distrib, sum_const, ← mul_sum, smul_eq_mul, smul_eq_mul] at h3
  have h4 := Nat.mul_le_mul_left (k * k) h1
  rw [mul_add] at h4
  omega

end bonferroni

lemma large_Bd {V : Type*} [Fintype V] (G : SimpleGraph V) : ∃ C : ℕ, ∀ k : ℕ, C + 1 ≤ k →
    Bd G k (1 - C / (k : ℝ) ^ 2) := by
  classical
  let E : Finset (Sym2 V) := G.edgeFinset
  have hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet := fun e => SimpleGraph.mem_edgeFinset
  set ε := E.card
  refine ⟨2 * ε ^ 2 + 2 * ε, fun k hk L hL => ?_⟩
  have b1 := bonf1 G E hE L k hL
  have b1' := bonf1 G E hE (fun _ => range k) k (fun _ => card_range k)
  have b2 := bonf2 G E hE k
  rw [show cnt G (fun _ => range k) = chr G k from rfl] at b1'
  set X := k ^ Fintype.card V
  have hkpos : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hk2 : (2 * ε : ℝ) ≤ k := by
    have : 2 * ε ≤ k := by omega
    exact_mod_cast this
  have c1 : (k : ℝ) * X ≤ k * cnt G L + ε * X := by exact_mod_cast b1
  have c1' : (k : ℝ) * X ≤ k * chr G k + ε * X := by exact_mod_cast b1'
  have c2 : (k : ℝ) * k * chr G k + ε * (k * X) ≤ k * k * X + ε * (ε * X) := by exact_mod_cast b2
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hε : (0 : ℝ) ≤ ε := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ chr G k := Nat.cast_nonneg _
  have d1 : (X : ℝ) ≤ 2 * chr G k := by
    have : (k : ℝ) * X ≤ k * (2 * chr G k) := by nlinarith
    exact le_of_mul_le_mul_left this hkpos
  have d2 : (k : ℝ) * k * chr G k ≤ k * k * cnt G L + ε * ε * X := by
    have := mul_le_mul_of_nonneg_left c1 hkpos.le
    nlinarith
  have d3 : (ε : ℝ) * ε * X ≤ ε * ε * (2 * chr G k) :=
    mul_le_mul_of_nonneg_left d1 (by positivity)
  have hk2' : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have : (1 - ((2 * ε ^ 2 + 2 * ε : ℕ) : ℝ) / (k : ℝ) ^ 2) * chr G k =
      ((k : ℝ) ^ 2 * chr G k - (2 * ε ^ 2 + 2 * ε) * chr G k) / (k : ℝ) ^ 2 := by
    push_cast
    field_simp
  rw [this, div_le_iff₀ hk2']
  have : 0 ≤ (ε : ℝ) * chr G k := by positivity
  nlinarith

/-- One `p` works for all large `k` at once. -/
lemma large_k {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ p K : ℕ, ∀ k, K ≤ k → Bd (KJ p G) (p + k) 1 := by
  obtain ⟨C, hC⟩ := large_Bd G
  refine ⟨8 * C, 8 * C + 1, fun k hk => ?_⟩
  have h0 := Bd_iso (zeroIso G) (hC k (by omega))
  have hk1 : (8 * C + 1 : ℝ) ≤ k := by exact_mod_cast hk
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hkpos : (0 : ℝ) < k := by linarith
  have hx : (C : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hx0 : 0 ≤ (C : ℝ) / (k : ℝ) ^ 2 := by positivity
  have h1 := iter G 0 k (by omega) (1 - C / (k : ℝ) ^ 2) (by linarith) (by simpa using h0) (8 * C)
  rw [zero_add] at h1
  refine h1.mono (le_min le_rfl ?_)
  have h2 : 2 * ((C : ℝ) / (k : ℝ) ^ 2) ≤
      ∑ i ∈ range (8 * C), 1 / (((k : ℝ) + 1) * ((0 : ℕ) + i + k)) := by
    have : ∀ i ∈ range (8 * C), 1 / (4 * (k : ℝ) ^ 2) ≤
        1 / (((k : ℝ) + 1) * ((0 : ℕ) + i + k)) := by
      intro i hi
      have hi' : (i : ℝ) ≤ 8 * C := by exact_mod_cast (mem_range.1 hi).le
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      calc ((k : ℝ) + 1) * (0 + i + k) ≤ (2 * k) * (2 * k) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    have := sum_le_sum this
    rw [sum_const, card_range, nsmul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    push_cast
    field_simp
    ring
  set x := (C : ℝ) / (k : ℝ) ^ 2
  calc (1 : ℝ) ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem solution : Statement := by
  intro V _ _ G
  have := Fintype.ofFinite V
  obtain ⟨p1, K, h1⟩ := large_k G
  have h2 : ∀ k : ℕ, ∃ q, 1 ≤ k → Bd (KJ q G) (q + k) 1 := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨q, hq⟩ := fixed_k G k hk
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose q hq using h2
  set p := p1 + ∑ k ∈ range K, q k + 1 with hp
  refine ⟨p, by omega, fun m _ => lcf_of_Bd ?_⟩
  change Bd (KJ p G) m 1
  rcases lt_or_ge m p with hm | hm
  · exact Bd_of_chr (chr_zero_of_lt G p m hm) 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Bd_of_chr (chr_zero_add G 0 (chr_nil G) p) 1
  rcases lt_or_ge k K with hkK | hkK
  · refine Bd_up G (q k) p k hk ?_ (hq k hk)
    have := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_range.2 hkK)
    omega
  · exact Bd_up G p1 p k hk (by omega) (h1 k hkK)

end Swarm
