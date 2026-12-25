import Mathlib

namespace Swarm

open Finset

/-- `G` has a connected partition of type `l`: a partition of the vertex set into blocks that induce
connected subgraphs, the sizes of the blocks being the parts of the integer partition `l`. -/
def HasConnectedPartition {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (l : (Fintype.card V).Partition) : Prop :=
  ∃ P : Finpartition (univ : Finset V),
    (∀ B ∈ P.parts, (G.induce (B : Set V)).Connected) ∧ P.parts.val.map Finset.card = l.parts

/-- CPET: `G` has a connected partition of every type. -/
def IsCPET {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ l : (Fintype.card V).Partition, HasConnectedPartition G l

/-- Problem 4.8 of E. Y. H. Li, "A quantitative way to e-positivity of trees" (arXiv:2503.09484),
as an assertion: every tree that has maximum degree `4` and a connected partition of every type
(CPET) has an odd number of vertices. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → IsCPET T → T.maxDegree = 4 → Odd (Fintype.card V)

/-- The first question of Problem 4.6 of the same paper, as an assertion: every CPET tree with
maximum degree `4` has a vertex of degree `4` that is adjacent to at least two leaves. -/
def TwoLeavesStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → IsCPET T → T.maxDegree = 4 →
      ∃ v, T.degree v = 4 ∧ 2 ≤ (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card

/-! ### The tree

The spider with legs of length `16, 12, 2, 1`. The vertex `12` is the centre, `0, ..., 11` is the
leg of length `12`, `13` is a leaf, `14, 15` and `16, ..., 31` are the other two legs. -/

/-- The parent of a vertex, the tree being rooted at `0`. -/
def par (v : ℕ) : ℕ := if v = 14 ∨ v = 16 then 12 else v - 1

lemma par_lt {v : ℕ} (h : v ≠ 0) : par v < v := by unfold par; split_ifs <;> omega

/-- The tree on `32` vertices. -/
def T : SimpleGraph (Fin 32) := SimpleGraph.fromRel fun u v => par u = v

instance : DecidableRel T.Adj := fun u v => by unfold T; simp only [SimpleGraph.fromRel_adj]; infer_instance

lemma adj_par {u v : Fin 32} (h : u.1 ≠ 0) (hv : par u = v) : T.Adj u v := by
  rw [T, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl hv⟩
  have := par_lt h
  rw [hv, e] at this; exact lt_irrefl _ this

lemma T_connected : T.Connected := by
  have h : ∀ n (hn : n < 32), T.Reachable ⟨n, hn⟩ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h0 : n = 0
      · subst h0; exact SimpleGraph.Reachable.refl _
      · have hp := par_lt h0
        exact (adj_par (u := ⟨n, hn⟩) (v := ⟨par n, hp.trans hn⟩) h0 rfl).reachable.trans (ih _ hp _)
  exact ⟨fun u v => (h u.1 u.2).trans (h v.1 v.2).symm⟩

lemma T_isTree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨T_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have h := T.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, T.degree v = 62 := by decide +kernel
  rw [Fintype.card_fin]; omega

lemma T_maxDegree : T.maxDegree = 4 := by
  apply le_antisymm
  · exact T.maxDegree_le_of_forall_degree_le 4 (by decide +kernel)
  · have h : T.degree 12 = 4 := by decide +kernel
    exact h ▸ T.degree_le_maxDegree 12

/-! ### Connected partitions from sets of cut edges

Bit `v` of `c` says that the edge from `v` to its parent is cut. -/

/-- The top vertex of the component of `v` after cutting (`f` is fuel). -/
def top (c : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | f + 1, v => if v = 0 ∨ c.testBit v = true then v else top c f (par v)

lemma top_le (c f v : ℕ) : top c f v ≤ v := by
  induction f generalizing v with
  | zero => exact le_rfl
  | succ f ih =>
    rw [top]; split_ifs with h
    · exact le_rfl
    · exact (ih _).trans (par_lt (by tauto)).le

lemma top_fuel (c : ℕ) : ∀ f v, v ≤ f → top c (f + 1) v = top c f v := by
  intro f
  induction f with
  | zero => intro v hv; obtain rfl : v = 0 := by omega
            simp [top]
  | succ f ih =>
    intro v hv
    change (if v = 0 ∨ c.testBit v = true then v else top c (f + 1) (par v)) =
      (if v = 0 ∨ c.testBit v = true then v else top c f (par v))
    split_ifs with h
    · rfl
    · have := par_lt (v := v) (by tauto)
      exact ih _ (by omega)

/-- The component map on the vertices of the tree. -/
def comp (c : ℕ) (v : Fin 32) : Fin 32 := ⟨top c 32 v, (top_le _ _ _).trans_lt v.2⟩

lemma comp_step (c : ℕ) (v : Fin 32) : comp c v = v ∨
    ∃ w : Fin 32, w < v ∧ T.Adj v w ∧ comp c w = comp c v := by
  by_cases h : v.1 = 0 ∨ c.testBit v = true
  · left; apply Fin.ext; change top c 32 v = v; rw [top, ite_eq_left h]
  · right
    have h0 : v.1 ≠ 0 := by tauto
    have hp := par_lt h0
    refine ⟨⟨par v, hp.trans v.2⟩, hp, adj_par h0 rfl, ?_⟩
    apply Fin.ext
    change top c 32 (par v) = top c 32 v
    conv_rhs => rw [top, ite_eq_right h]
    exact top_fuel c 31 _ (by omega)

/-- The component with top vertex `r`. -/
def block (c : ℕ) (r : Fin 32) : Finset (Fin 32) := univ.filter fun v => comp c v = r

lemma comp_idem (c : ℕ) (v : Fin 32) : comp c (comp c v) = comp c v := by
  obtain ⟨n, hn⟩ := v
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases comp_step c ⟨n, hn⟩ with h | ⟨w, hw, -, hc⟩
    · rw [h, h]
    · rw [← hc]; exact ih w.1 hw w.2

lemma block_connected (c : ℕ) (r : Fin 32) (hr : comp c r = r) :
    (T.induce (block c r : Set (Fin 32))).Connected := by
  have hmem : ∀ v, v ∈ (block c r : Set (Fin 32)) ↔ comp c v = r := by simp [block]
  have h : ∀ n (hn : n < 32) (hv : (⟨n, hn⟩ : Fin 32) ∈ (block c r : Set (Fin 32))),
      (T.induce (block c r : Set (Fin 32))).Reachable ⟨⟨n, hn⟩, hv⟩ ⟨r, (hmem r).2 hr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hv
      have hv' := (hmem _).1 hv
      rcases comp_step c ⟨n, hn⟩ with h | ⟨w, hw, ha, hc⟩
      · have : (⟨n, hn⟩ : Fin 32) = r := h.symm.trans hv'
        subst this; exact SimpleGraph.Reachable.refl _
      · have hwm : w ∈ (block c r : Set (Fin 32)) := (hmem w).2 (hc.trans hv')
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih w.1 hw w.2 hwm)
        exact ha
  have : Nonempty (block c r : Set (Fin 32)) := ⟨⟨r, (hmem r).2 hr⟩⟩
  exact ⟨fun u v => (h u.1.1 u.1.2 u.2).trans (h v.1.1 v.1.2 v.2).symm⟩

/-- The top vertices. -/
def tops (c : ℕ) : Finset (Fin 32) := univ.filter fun r => comp c r = r

/-- The connected partition obtained by cutting the edges in `c`. -/
def cutPartition (c : ℕ) : Finpartition (univ : Finset (Fin 32)) where
  parts := (tops c).image (block c)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [coe_image, Set.mem_image] at hA hB
    obtain ⟨r, -, rfl⟩ := hA
    obtain ⟨s, -, rfl⟩ := hB
    change Disjoint (block c r) (block c s)
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [block, mem_filter, mem_univ, true_and] at h1 h2
    exact hAB (by rw [← h1, ← h2])
  sup_parts := by
    ext v
    simp only [mem_sup, mem_image, mem_univ, iff_true]
    exact ⟨block c (comp c v), ⟨comp c v, by simp [tops, comp_idem], rfl⟩, by simp [block]⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, not_exists, not_and]
    intro r hr h
    have : r ∈ block c r := by simpa [block, tops] using hr
    rw [h] at this; exact absurd this (notMem_empty r)

lemma block_inj (c : ℕ) : Set.InjOn (block c) (tops c) := by
  intro r hr s hs h
  have hr' : comp c r = r := by simpa [tops] using hr
  have : r ∈ block c s := by rw [← h]; simp [block, hr']
  simp only [block, mem_filter, mem_univ, true_and] at this
  exact hr'.symm.trans this

/-- Insertion into a nonincreasing list. -/
def ins (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if b ≤ a then a :: b :: l else b :: ins a l

/-- Insertion sort, nonincreasing. -/
def srt : List ℕ → List ℕ
  | [] => []
  | a :: l => ins a (srt l)

lemma ins_perm (a : ℕ) (l : List ℕ) : (ins a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    rw [ins]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap _ _ _)

lemma srt_perm (l : List ℕ) : (srt l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (ins_perm _ _).trans (ih.cons a)

/-- The type of the partition obtained by cutting the edges in `c`, as a nonincreasing list. -/
def typeOf (c : ℕ) : List ℕ :=
  let t := (List.range 32).map (top c 32)
  srt (((List.range 32).filter fun r => top c 32 r == r).map fun r => t.count r)

lemma cutPartition_type (c : ℕ) :
    (cutPartition c).parts.val.map Finset.card = (typeOf c : Multiset ℕ) := by
  have h1 : (cutPartition c).parts.val = (tops c).val.map (block c) :=
    Finset.image_val_of_injOn (block_inj c)
  have hr : List.range 32 = (List.finRange 32).map Fin.val := by simp
  have h2 : (tops c).val = (((List.finRange 32).filter fun r => comp c r = r : List (Fin 32)) :
      Multiset (Fin 32)) := rfl
  rw [h1, h2, Multiset.map_map, Multiset.map_coe, Multiset.coe_eq_coe]
  refine List.Perm.trans (List.Perm.of_eq ?_) (srt_perm _).symm
  rw [hr, List.filter_map, List.map_map]
  have h3 : (List.finRange 32).filter ((fun r => top c 32 r == r) ∘ Fin.val) =
      (List.finRange 32).filter fun r => comp c r = r := by
    apply List.filter_congr
    intro r _
    rw [Bool.eq_iff_iff]
    simp [comp, Fin.ext_iff]
  rw [h3]
  apply List.map_congr_left
  intro r _
  have h4 : (block c r).card = ((List.finRange 32).filter fun v => comp c v = r).length := rfl
  simp only [Function.comp]
  rw [h4, List.map_map, List.count, List.countP_map, List.countP_eq_length_filter]
  congr 1

/-- The partitions of `n` with parts at most `m`, as nonincreasing lists (first argument: fuel). -/
def allParts : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | f + 1, n + 1, m =>
    (List.range (min (n + 1) m)).flatMap fun i => (allParts f (n - i) (i + 1)).map ((i + 1) :: ·)

lemma mem_allParts : ∀ (l : List ℕ) (f m : ℕ), l.sum ≤ f → (∀ x ∈ l, 0 < x ∧ x ≤ m) →
    l.Pairwise (· ≥ ·) → l ∈ allParts f l.sum m := by
  intro l
  induction l with
  | nil => intro f m _ _ _; cases f <;> simp [allParts]
  | cons a l ih =>
    intro f m hf hm hs
    obtain ⟨ha, ham⟩ := hm a (by simp)
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    rw [List.sum_cons] at hf ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [List.pairwise_cons] at hs
    rw [show i + 1 + l.sum = (i + l.sum) + 1 by omega, allParts, List.mem_flatMap]
    refine ⟨i, by rw [List.mem_range]; omega, ?_⟩
    rw [List.mem_map]
    refine ⟨l, ?_, rfl⟩
    rw [show i + l.sum - i = l.sum by omega]
    exact ih f (i + 1) (by omega) (fun x hx => ⟨(hm x (by simp [hx])).1, hs.1 x hx⟩) hs.2

/-- The first `k` digits of `N` in base `2 ^ 32`. -/
def digits32 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, N => N % 4294967296 :: digits32 k (N / 4294967296)

/-- Every nonincreasing list that starts with `pre`, followed by positive parts at most `m` with
sum `n`, is the type of the partition obtained from some set of cut edges. -/
def Good (pre : List ℕ) (n m : ℕ) : Prop :=
  ∀ l : List ℕ, l.sum = n → (∀ x ∈ l, 0 < x ∧ x ≤ m) → l.Pairwise (· ≥ ·) →
    ∃ c, typeOf c = pre ++ l

/-- A finite check of `Good`: the digits of `code` are sets of cut edges, one for each list, in the
order of `allParts`. -/
lemma good_of_check {pre : List ℕ} {n m k code : ℕ}
    (h : ((allParts n n m).map (pre ++ ·) == (digits32 k code).map typeOf) = true) :
    Good pre n m := by
  intro l hs hm hp
  have h1 : pre ++ l ∈ (allParts n n m).map (pre ++ ·) := by
    refine List.mem_map_of_mem ?_
    have := mem_allParts l n m hs.le hm hp
    rwa [hs] at this
  rw [eq_of_beq h, List.mem_map] at h1
  obtain ⟨c, -, hc⟩ := h1
  exact ⟨c, hc⟩

/-- Either no part equals `m + 1`, or the first one does. -/
lemma good_split {pre : List ℕ} {n m : ℕ} (h1 : Good pre (n + (m + 1)) m)
    (h2 : Good (pre ++ [m + 1]) n (m + 1)) : Good pre (n + (m + 1)) (m + 1) := by
  intro l hs hm hp
  rcases l with _ | ⟨a, l⟩
  · simp at hs
  · obtain ⟨ha, ham⟩ := hm a (by simp)
    rw [List.pairwise_cons] at hp
    rw [List.sum_cons] at hs
    by_cases hA : a = m + 1
    · subst hA
      obtain ⟨c, hc⟩ := h2 l (by omega) (fun x hx => hm x (by simp [hx])) hp.2
      exact ⟨c, by simpa using hc⟩
    · refine h1 (a :: l) (by rw [List.sum_cons]; omega) (fun x hx => ?_) (List.pairwise_cons.2 hp)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨ha, by omega⟩
      · exact ⟨(hm x (by simp [hx])).1, (hp.1 x hx).trans (by omega)⟩

/-- Parts of a list with sum `n` are at most `n`, so the bound may be enlarged. -/
lemma Good.mono {pre : List ℕ} {n m : ℕ} (h : Good pre n n) (_ : n ≤ m) : Good pre n m := by
  intro l hs hm hp
  exact h l hs (fun x hx => ⟨(hm x hx).1, hs ▸ List.le_sum_of_mem hx⟩) hp

set_option maxRecDepth 100000 in
lemma good_le_3 : Good [] 32 3 :=
  good_of_check (k := 102) (code :=
    0x24925248249332482492524a2492524e2493324e24925254249252562492525e2492527e2493327e249252aa249252ae249252be249252fe249253fe249333fe24925554249255562492555e2492557e249255fe249257fe249367fe2493e7fe24954aaa24954aae24954abe24954afe24954bfe249567fe249767fe249f67fe249fe7fe24aa555424aa555624aa555e24aa557e24aa55fe24aa57fe24ab67fe24af67fe24bf67fe24ff67fe24ffe7fe25554aaa25554aae25554abe25554afe25554bfe255567fe255767fe255f67fe257f67fe25ff67fe27ff67fe27ffe7fe2aaa55542aaa55562aaa555e2aaa557e2aaa55fe2aaa57fe2aab67fe2aaf67fe2abf67fe2aff67fe2bff67fe2fff67fe3fff67fe3fffe7fe55554aaa55554aae55554abe55554afe55554bfe555567fe555767fe555f67fe557f67fe55ff67fe57ff67fe5fff67fe7fff67feffff67feffffe7fe55555554555555565555555e5555557e555555fe555557fe55556ffe55576ffe555f6ffe557f6ffe55ff6ffe57ff6ffe5fff6ffe7fff6ffeffff6ffeffffeffefffffffe)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_4_le_3 : Good [4] 28 3 :=
  good_of_check (k := 80) (code :=
    0x2493124824924924249249262493124e2492492a2492492e2492493e2493127e24924954249249562492495e2492497e249249fe249313fe24924aaa24924aae24924abe24924afe24924bfe249363fe2493e3fe24954554249545562495455e2495457e249545fe249563fe249763fe249f63fe249fe3fe24aa4aaa24aa4aae24aa4abe24aa4afe24aa4bfe24ab63fe24af63fe24bf63fe24ff63fe24ffe3fe25554554255545562555455e2555457e255545fe255563fe255763fe255f63fe257f63fe25ff63fe27ff63fe27ffe3fe2aaa4aaa2aaa4aae2aaa4abe2aaa4afe2aaa4bfe2aab63fe2aaf63fe2abf63fe2aff63fe2bff63fe2fff63fe3fff63fe3fffe3fe55554554555545565555455e5555457e555545fe555563fe555763fe555f63fe557f63fe55ff63fe57ff63fe5fff63fe7fff63feffff63feffffe3fe)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_4_4_le_3 : Good [4, 4] 24 3 :=
  good_of_check (k := 61) (code :=
    0x124912481249124a1249124e12491254124912561249125e1249127e124912aa124912ae124912be124912fe124913fe12494554124945561249455e1249457e124945fe124963fe1249e3fe124a4aaa124a4aae124a4abe124a4afe124a4bfe124b63fe124f63fe124fe3fe12554554125545561255455e1255457e125545fe125563fe125763fe125f63fe127f63fe127fe3fe12aa4aaa12aa4aae12aa4abe12aa4afe12aa4bfe12ab63fe12af63fe12bf63fe12ff63fe13ff63fe13ffe3fe15554554155545561555455e1555457e155545fe155563fe155763fe155f63fe157f63fe15ff63fe17ff63fe1fff63fe1fffe3fe)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_4_4_4_le_4 : Good [4, 4, 4] 20 4 :=
  good_of_check (k := 108) (code :=
    0x111111101111111211111114111111161111111e11111124111111261111112a1111112e1111113e11111154111111561111115e1111117e111111fe111112481111124a1111124e11111254111112561111125e1111127e111112aa111112ae111112be111112fe111113fe11114554111145561111455e1111457e111145fe111163fe1111e3fe1249111212491114124911161249111e1112492a1112492e1112493e1113127e11124954111249561112495e1112497e111249fe111313fe11124aaa11124aae11124abe11124afe11124bfe111363fe1113e3fe11154554111545561115455e1115457e111545fe111563fe111763fe111f63fe111fe3fe12491124124911261249112a1249112e1249113e12491154124911561249115e1249117e124911fe112512aa112512ae112512be112512fe112513fe112713fe11254554112545561125455e1125457e112545fe112563fe112763fe1127e3fe112a4aaa112a4aae112a4abe112a4afe112a4bfe112b63fe112f63fe113f63fe113fe3fe11554554115545561155455e1155457e115545fe115563fe115763fe115f63fe117f63fe11ff63fe11ffe3fe)
    (by decide +kernel)

lemma good_4_4_le_4 : Good [4, 4] 24 4 :=
  good_split (n := 20) (m := 3) good_4_4_le_3 good_4_4_4_le_4

lemma good_4_le_4 : Good [4] 28 4 :=
  good_split (n := 24) (m := 3) good_4_le_3 good_4_4_le_4

lemma good_le_4 : Good [] 32 4 :=
  good_split (n := 28) (m := 3) good_le_3 good_4_le_4

set_option maxRecDepth 100000 in
lemma good_5_le_3 : Good [5] 27 3 :=
  good_of_check (k := 75) (code :=
    0x249212482492124a2492124e24921254249212562492125e2492127e249212aa249212ae249212be249212fe249213fe24924554249245562492455e2492457e249245fe249361fe2493e1fe249542aa249542ae249542be249542fe249561fe249761fe249f61fe249fe1fe24aa455424aa455624aa455e24aa457e24aa45fe24ab61fe24af61fe24bf61fe24ff61fe24ffe1fe255542aa255542ae255542be255542fe255561fe255761fe255f61fe257f61fe25ff61fe27ff61fe27ffe1fe2aaa45542aaa45562aaa455e2aaa457e2aaa45fe2aab61fe2aaf61fe2abf61fe2aff61fe2bff61fe2fff61fe3fff61fe3fffe1fe555542aa555542ae555542be555542fe555561fe555761fe555f61fe557f61fe55ff61fe57ff61fe5fff61fe7fff61feffff61feffffe1fe)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_5_4_le_4 : Good [5, 4] 23 4 :=
  good_of_check (k := 150) (code :=
    0x111108881111088a1111088e1111089211110894111108961111089e111108aa111108ae111108be111108fe11110924111109261111092a1111092e1111093e11110954111109561111095e1111097e111109fe111142aa111142ae111142be111142fe111161fe1111e1fe111212481112124a1112124e11121254111212561112125e1112127e111212aa111212ae111212be111212fe111213fe11124554111245561112455e1112457e111245fe111361fe1113e1fe111542aa111542ae111542be111542fe111561fe111761fe111f61fe111fe1fe1249089212490894124908961249089e124908aa124908ae124908be124908fe11250954112509561125095e1125097e112509fe112613fe112542aa112542ae112542be112542fe112561fe112761fe1127e1fe112a4554112a4556112a455e112a457e112a45fe112b61fe112f61fe113f61fe113fe1fe115542aa115542ae115542be115542fe115561fe115761fe115f61fe117f61fe11ff61fe11ffe1fe12490924124909261249092a1249092e1249093e12490954124909561249095e1249097e124909fe124942aa124942ae124942be124942fe124961fe1249e1fe124a4554124a4556124a455e124a457e124a45fe124b61fe124f61fe124fe1fe125542aa125542ae125542be125542fe125561fe125761fe125f61fe127f61fe127fe1fe12aa455412aa455612aa455e12aa457e12aa45fe12ab61fe12af61fe12bf61fe12ff61fe13ff61fe13ffe1fe155542aa155542ae155542be155542fe155561fe155761fe155f61fe157f61fe15ff61fe17ff61fe1fff61fe1fffe1fe)
    (by decide +kernel)

lemma good_5_le_4 : Good [5] 27 4 :=
  good_split (n := 23) (m := 3) good_5_le_3 good_5_4_le_4

set_option maxRecDepth 100000 in
lemma good_5_5_le_4 : Good [5, 5] 22 4 :=
  good_of_check (k := 136) (code :=
    0x1111084411110846111108481111084a1111084e11110854111108561111085e1111087e0889089208890894088908960889089e088908aa088908ae088908be088908fe088a1154088a1156088a115e088a117e088a11fe088e11fe08890924088909260889092a0889092e0889093e08890954088909560889095e0889097e088909fe088942aa088942ae088942be088942fe088961fe0889e1fe088a4554088a4556088a455e088a457e088a45fe088b61fe088f61fe088fe1fe089212480892124a0892124e08921254089212560892125e0892127e089212aa089212ae089212be089212fe089213fe08924554089245560892455e0892457e089245fe089361fe0893e1fe089542aa089542ae089542be089542fe089561fe089761fe089f61fe089fe1fe08aa455408aa455608aa455e08aa457e08aa45fe08ab61fe08af61fe08bf61fe08ff61fe08ffe1fe2492109224921094249210962492109e249210aa249210ae249210be249210fe09250954092509560925095e0925097e092509fe092613fe092542aa092542ae092542be092542fe092561fe092761fe0927e1fe092a4554092a4556092a455e092a457e092a45fe092b61fe092f61fe093f61fe093fe1fe095542aa095542ae095542be095542fe095561fe095761fe095f61fe097f61fe09ff61fe09ffe1fe0aaa45540aaa45560aaa455e0aaa457e0aaa45fe0aab61fe0aaf61fe0abf61fe0aff61fe0bff61fe0fff61fe0fffe1fe)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_5_5_5_le_5 : Good [5, 5, 5] 17 5 :=
  good_of_check (k := 119) (code :=
    0x842108408421086084210880842108a0842108e0842109208421094084210960842109e084210aa084210ae084210be084210fe084211100842111208421114084211160842111e08421124084211260842112a0842112e0842113e08421154084211560842115e0842117e084211fe084212480842124a0842124e08421254084212560842125e0842127e084212aa084212ae084212be084212fe084213fe08424554084245560842455e0842457e084245fe084361fe0843e1fe1111084208890844088908460845088a0845088e0846111e088908480889084a0889084e08890854088908560889085e0889087e084508aa084508ae084508be084508fe084611fe0849089208490894084908960849089e084908aa084908ae084908be084908fe08450954084509560845095e0845097e084509fe084613fe084542aa084542ae084542be084542fe084561fe084761fe0847e1fe08490924084909260849092a0849092e0849093e08490954084909560849095e0849097e084909fe084942aa084942ae084942be084942fe084961fe0849e1fe084a4554084a4556084a455e084a457e084a45fe084b61fe084f61fe084fe1fe085542aa085542ae085542be085542fe085561fe085761fe085f61fe087f61fe087fe1fe)
    (by decide +kernel)

lemma good_5_5_le_5 : Good [5, 5] 22 5 :=
  good_split (n := 17) (m := 4) good_5_5_le_4 good_5_5_5_le_5

lemma good_5_le_5 : Good [5] 27 5 :=
  good_split (n := 22) (m := 4) good_5_le_4 good_5_5_le_5

lemma good_le_5 : Good [] 32 5 :=
  good_split (n := 27) (m := 4) good_le_4 good_5_le_5

set_option maxRecDepth 100000 in
lemma good_6_le_3 : Good [6] 26 3 :=
  good_of_check (k := 70) (code :=
    0x24920924249209262492092a2492092e2492093e24920954249209562492095e2492097e249209fe249242aa249242ae249242be249242fe249360fe2493e0fe24954154249541562495415e2495417e249560fe249760fe249f60fe249fe0fe24aa42aa24aa42ae24aa42be24aa42fe24ab60fe24af60fe24bf60fe24ff60fe24ffe0fe25554154255541562555415e2555417e255560fe255760fe255f60fe257f60fe25ff60fe27ff60fe27ffe0fe2aaa42aa2aaa42ae2aaa42be2aaa42fe2aab60fe2aaf60fe2abf60fe2aff60fe2bff60fe2fff60fe3fff60fe3fffe0fe55554154555541565555415e5555417e555560fe555760fe555f60fe557f60fe55ff60fe57ff60fe5fff60fe7fff60feffff60feffffe0fe)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_6_4_le_4 : Good [6, 4] 22 4 :=
  good_of_check (k := 136) (code :=
    0x1111044411110446111104481111044a1111044e11110454111104561111045e1111047e1111049211110494111104961111049e111104aa111104ae111104be111104fe11114154111141561111415e1111417e111160fe1111e0fe11120924111209261112092a1112092e1112093e11120954111209561112095e1112097e111209fe111242aa111242ae111242be111242fe111360fe1113e0fe11154154111541561115415e1115417e111560fe111760fe111f60fe111fe0fe112412481124124a1124124e11241254112412561124125e1124127e112412aa112412ae112412be112412fe112413fe11254154112541561125415e1125417e112560fe112760fe1127e0fe112a42aa112a42ae112a42be112a42fe112b60fe112f60fe113f60fe113fe0fe11554154115541561155415e1155417e115560fe115760fe115f60fe117f60fe11ff60fe11ffe0fe1249049212490494124904961249049e124904aa124904ae124904be124904fe12494154124941561249415e1249417e124960fe1249e0fe124a42aa124a42ae124a42be124a42fe124b60fe124f60fe124fe0fe12554154125541561255415e1255417e125560fe125760fe125f60fe127f60fe127fe0fe12aa42aa12aa42ae12aa42be12aa42fe12ab60fe12af60fe12bf60fe12ff60fe13ff60fe13ffe0fe15554154155541561555415e1555417e155560fe155760fe155f60fe157f60fe15ff60fe17ff60fe1fff60fe1fffe0fe)
    (by decide +kernel)

lemma good_6_le_4 : Good [6] 26 4 :=
  good_split (n := 22) (m := 3) good_6_le_3 good_6_4_le_4

set_option maxRecDepth 100000 in
lemma good_6_5_le_4 : Good [6, 5] 21 4 :=
  good_of_check (k := 120) (code :=
    0x1111042211110424111104261111042a1111042e1111043e088904480889044a0889044e08890454088904560889045e0889047e088a08aa088a08ae088a08be088a08fe088c11fe0889049208890494088904960889049e088904aa088904ae088904be088904fe08894154088941560889415e0889417e088960fe0889e0fe088a42aa088a42ae088a42be088a42fe088b60fe088f60fe088fe0fe08920924089209260892092a0892092e0892093e08920954089209560892095e0892097e089209fe089242aa089242ae089242be089242fe089360fe0893e0fe08954154089541560895415e0895417e089560fe089760fe089f60fe089fe0fe08aa42aa08aa42ae08aa42be08aa42fe08ab60fe08af60fe08bf60fe08ff60fe08ffe0fe092412480924124a0924124e09241254092412560924125e0924127e092412aa092412ae092412be092412fe092413fe09254154092541560925415e0925417e092560fe092760fe0927e0fe092a42aa092a42ae092a42be092a42fe092b60fe092f60fe093f60fe093fe0fe09554154095541560955415e0955417e095560fe095760fe095f60fe097f60fe09ff60fe09ffe0fe0aaa42aa0aaa42ae0aaa42be0aaa42fe0aab60fe0aaf60fe0abf60fe0aff60fe0bff60fe0fff60fe0fffe0fe)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_6_5_5_le_5 : Good [6, 5, 5] 16 5 :=
  good_of_check (k := 101) (code :=
    0x84208420842084408420846084208480842084a0842084e08420854084208560842085e0842087e084208880842088a0842088e0842089208420894084208960842089e084208aa084208ae084208be084208fe08420924084209260842092a0842092e0842093e08420954084209560842095e0842097e084209fe084242aa084242ae084242be084242fe084360fe0843e0fe084411100844111208441114084411160844111e08441124084411260844112a0844112e0844113e08441154084411560844115e0844117e084411fe084412480844124a0844124e08441254084412560844125e0844127e084412aa084412ae084412be084412fe084413fe08454154084541560845415e0845417e084560fe084760fe0847e0fe0849049208490494084904960849049e084904aa084904ae084904be084904fe08494154084941560849415e0849417e084960fe0849e0fe084a42aa084a42ae084a42be084a42fe084b60fe084f60fe084fe0fe08554154085541560855415e0855417e085560fe085760fe085f60fe087f60fe087fe0fe)
    (by decide +kernel)

lemma good_6_5_le_5 : Good [6, 5] 21 5 :=
  good_split (n := 16) (m := 4) good_6_5_le_4 good_6_5_5_le_5

lemma good_6_le_5 : Good [6] 26 5 :=
  good_split (n := 21) (m := 4) good_6_le_4 good_6_5_le_5

set_option maxRecDepth 100000 in
lemma good_6_6_le_4 : Good [6, 6] 20 4 :=
  good_of_check (k := 108) (code :=
    0x44411100444111204441114044411160444111e04441124044411260444112a0444112e0444113e04441154044411560444115e0444117e044411fe044412480444124a0444124e04441254044412560444125e0444127e044412aa044412ae044412be044412fe044413fe04454154044541560445415e0445417e044560fe044760fe0447e0fe0449049204490494044904960449049e044904aa044904ae044904be044904fe04494154044941560449415e0449417e044960fe0449e0fe044a42aa044a42ae044a42be044a42fe044b60fe044f60fe044fe0fe04554154045541560455415e0455417e045560fe045760fe045f60fe047f60fe047fe0fe04920924049209260492092a0492092e0492093e04920954049209560492095e0492097e049209fe049242aa049242ae049242be049242fe049360fe0493e0fe04954154049541560495415e0495417e049560fe049760fe049f60fe049fe0fe04aa42aa04aa42ae04aa42be04aa42fe04ab60fe04af60fe04bf60fe04ff60fe04ffe0fe05554154055541560555415e0555417e055560fe055760fe055f60fe057f60fe05ff60fe07ff60fe07ffe0fe)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_6_6_5_le_5 : Good [6, 6, 5] 15 5 :=
  good_of_check (k := 84) (code :=
    0x42104200421042204210424042104260421042a0421042e0421043e0421044404210446042104480421044a0421044e04210454042104560421045e0421047e0421049204210494042104960421049e042104aa042104ae042104be042104fe04214154042141560421415e0421417e042160fe0421e0fe042208880422088a0422088e0422089204220894042208960422089e042208aa042208ae042208be042208fe04220924042209260422092a0422092e0422093e04220954042209560422095e0422097e042209fe042242aa042242ae042242be042242fe042360fe0423e0fe042412480424124a0424124e04241254042412560424125e0424127e042412aa042412ae042412be042412fe042413fe04254154042541560425415e0425417e042560fe042760fe0427e0fe042a42aa042a42ae042a42be042a42fe042b60fe042f60fe043f60fe043fe0fe)
    (by decide +kernel)

lemma good_6_6_le_5 : Good [6, 6] 20 5 :=
  good_split (n := 15) (m := 4) good_6_6_le_4 good_6_6_5_le_5

set_option maxRecDepth 100000 in
lemma good_6_6_6_le_6 : Good [6, 6, 6] 14 6 :=
  good_of_check (k := 90) (code :=
    0x4141040041c10400412082004141042041c1042041104100411041204110414041104160411041e04120824041208260412082a0412082e0412083e04141054041410560414105e0414107e041c107e042104100421041204210414042104160421041e0411042204110424041104260411042a0411042e0411043e041208480412084a0412084e04120854041208560412085e0412087e041410aa041410ae041410be041410fe041c10fe0411044404110446041104480411044a0411044e04110454041104560411045e0411047e0411049204110494041104960411049e041104aa041104ae041104be041104fe04114154041141560411415e0411417e041160fe0411e0fe04120924041209260412092a0412092e0412093e04120954041209560412095e0412097e041209fe041242aa041242ae041242be041242fe041360fe0413e0fe04154154041541560415415e0415417e041560fe041760fe041f60fe041fe0fe)
    (by decide +kernel)

lemma good_6_6_le_6 : Good [6, 6] 20 6 :=
  good_split (n := 14) (m := 5) good_6_6_le_5 good_6_6_6_le_6

lemma good_6_le_6 : Good [6] 26 6 :=
  good_split (n := 20) (m := 5) good_6_le_5 good_6_6_le_6

lemma good_le_6 : Good [] 32 6 :=
  good_split (n := 26) (m := 5) good_le_5 good_6_le_6

set_option maxRecDepth 100000 in
lemma good_7_le_3 : Good [7] 25 3 :=
  good_of_check (k := 65) (code :=
    0x2492049224920494249204962492049e249204aa249204ae249204be249204fe24924154249241562492415e2492417e2493607e2493e07e249540aa249540ae249540be2495607e2497607e249f607e249fe07e24aa415424aa415624aa415e24aa417e24ab607e24af607e24bf607e24ff607e24ffe07e255540aa255540ae255540be2555607e2557607e255f607e257f607e25ff607e27ff607e27ffe07e2aaa41542aaa41562aaa415e2aaa417e2aab607e2aaf607e2abf607e2aff607e2bff607e2fff607e3fff607e3fffe07e555540aa555540ae555540be5555607e5557607e555f607e557f607e55ff607e57ff607e5fff607e7fff607effff607effffe07e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_7_4_le_4 : Good [7, 4] 21 4 :=
  good_of_check (k := 120) (code :=
    0x1111022211110224111102261111022a1111022e1111023e111102481111024a1111024e11110254111102561111025e1111027e111140aa111140ae111140be1111607e1111e07e1112049211120494111204961112049e111204aa111204ae111204be111204fe11124154111241561112415e1112417e1113607e1113e07e111540aa111540ae111540be1115607e1117607e111f607e111fe07e11240924112409261124092a1124092e1124093e11240954112409561124095e1124097e112409fe112540aa112540ae112540be1125607e1127607e1127e07e112a4154112a4156112a415e112a417e112b607e112f607e113f607e113fe07e115540aa115540ae115540be1155607e1157607e115f607e117f607e11ff607e11ffe07e124902481249024a1249024e12490254124902561249025e1249027e124940aa124940ae124940be1249607e1249e07e124a4154124a4156124a415e124a417e124b607e124f607e124fe07e125540aa125540ae125540be1255607e1257607e125f607e127f607e127fe07e12aa415412aa415612aa415e12aa417e12ab607e12af607e12bf607e12ff607e13ff607e13ffe07e155540aa155540ae155540be1555607e1557607e155f607e157f607e15ff607e17ff607e1fff607e1fffe07e)
    (by decide +kernel)

lemma good_7_le_4 : Good [7] 25 4 :=
  good_split (n := 21) (m := 3) good_7_le_3 good_7_4_le_4

set_option maxRecDepth 100000 in
lemma good_7_5_le_4 : Good [7, 5] 20 4 :=
  good_of_check (k := 108) (code :=
    0x88811100888111208881114088811160888111e08881124088811260888112a0888112e0888113e08881154088811560888115e0888117e088811fe088902480889024a0889024e08890254088902560889025e0889027e088940aa088940ae088940be0889607e0889e07e088a4154088a4156088a415e088a417e088b607e088f607e088fe07e0892049208920494089204960892049e089204aa089204ae089204be089204fe08924154089241560892415e0892417e0893607e0893e07e089540aa089540ae089540be0895607e0897607e089f607e089fe07e08aa415408aa415608aa415e08aa417e08ab607e08af607e08bf607e08ff607e08ffe07e09240924092409260924092a0924092e0924093e09240954092409560924095e0924097e092409fe092540aa092540ae092540be0925607e0927607e0927e07e092a4154092a4156092a415e092a417e092b607e092f607e093f607e093fe07e095540aa095540ae095540be0955607e0957607e095f607e097f607e09ff607e09ffe07e0aaa41540aaa41560aaa415e0aaa417e0aab607e0aaf607e0abf607e0aff607e0bff607e0fff607e0fffe07e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_7_5_5_le_5 : Good [7, 5, 5] 15 5 :=
  good_of_check (k := 84) (code :=
    0x84204200842042208420424084204260842042a0842042e0842043e0842044408420446084204480842044a0842044e08420454084204560842045e0842047e0842049208420494084204960842049e084204aa084204ae084204be084204fe08424154084241560842415e0842417e0843607e0843e07e084408880844088a0844088e0844089208440894084408960844089e084408aa084408ae084408be084408fe08440924084409260844092a0844092e0844093e08440954084409560844095e0844097e084409fe084540aa084540ae084540be0845607e0847607e0847e07e084902480849024a0849024e08490254084902560849025e0849027e084940aa084940ae084940be0849607e0849e07e084a4154084a4156084a415e084a417e084b607e084f607e084fe07e085540aa085540ae085540be0855607e0857607e085f607e087f607e087fe07e)
    (by decide +kernel)

lemma good_7_5_le_5 : Good [7, 5] 20 5 :=
  good_split (n := 15) (m := 4) good_7_5_le_4 good_7_5_5_le_5

lemma good_7_le_5 : Good [7] 25 5 :=
  good_split (n := 20) (m := 4) good_7_le_4 good_7_5_le_5

set_option maxRecDepth 100000 in
lemma good_7_6_le_4 : Good [7, 6] 19 4 :=
  good_of_check (k := 94) (code :=
    0x44408880444088a0444088e0444089204440894044408960444089e044408aa044408ae044408be044408fe04440924044409260444092a0444092e0444093e04440954044409560444095e0444097e044409fe044540aa044540ae044540be0445607e0447607e0447e07e044902480449024a0449024e04490254044902560449025e0449027e044940aa044940ae044940be0449607e0449e07e044a4154044a4156044a415e044a417e044b607e044f607e044fe07e045540aa045540ae045540be0455607e0457607e045f607e047f607e047fe07e0492049204920494049204960492049e049204aa049204ae049204be049204fe04924154049241560492415e0492417e0493607e0493e07e049540aa049540ae049540be0495607e0497607e049f607e049fe07e04aa415404aa415604aa415e04aa417e04ab607e04af607e04bf607e04ff607e04ffe07e055540aa055540ae055540be0555607e0557607e055f607e057f607e05ff607e07ff607e07ffe07e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_7_6_5_le_5 : Good [7, 6, 5] 14 5 :=
  good_of_check (k := 70) (code :=
    0x42102100421021204210214042102160421021e0421022204210224042102260421022a0421022e0421023e042102480421024a0421024e04210254042102560421025e0421027e042140aa042140ae042140be0421607e0421e07e0422044404220446042204480422044a0422044e04220454042204560422045e0422047e0422049204220494042204960422049e042204aa042204ae042204be042204fe04224154042241560422415e0422417e0423607e0423e07e04240924042409260424092a0424092e0424093e04240954042409560424095e0424097e042409fe042540aa042540ae042540be0425607e0427607e0427e07e042a4154042a4156042a415e042a417e042b607e042f607e043f607e043fe07e)
    (by decide +kernel)

lemma good_7_6_le_5 : Good [7, 6] 19 5 :=
  good_split (n := 14) (m := 4) good_7_6_le_4 good_7_6_5_le_5

set_option maxRecDepth 100000 in
lemma good_7_6_6_le_6 : Good [7, 6, 6] 13 6 :=
  good_of_check (k := 71) (code :=
    0x41810400414082004181042041102080411020a0411020e0412041204120414041204160412041e0414082a0414082e0414083e0418107e042102080421020a0421020e041102100411021204110214041102160411021e04120424041204260412042a0412042e0412043e04140854041408560414085e0414087e041810fe0411022204110224041102260411022a0411022e0411023e041102480411024a0411024e04110254041102560411025e0411027e041140aa041140ae041140be0411607e0411e07e0412049204120494041204960412049e041204aa041204ae041204be041204fe04124154041241560412415e0412417e0413607e0413e07e041540aa041540ae041540be0415607e0417607e041f607e041fe07e)
    (by decide +kernel)

lemma good_7_6_le_6 : Good [7, 6] 19 6 :=
  good_split (n := 13) (m := 5) good_7_6_le_5 good_7_6_6_le_6

lemma good_7_le_6 : Good [7] 25 6 :=
  good_split (n := 19) (m := 5) good_7_le_5 good_7_6_le_6

set_option maxRecDepth 100000 in
lemma good_7_7_le_5 : Good [7, 7] 18 5 :=
  good_of_check (k := 141) (code :=
    0x84204080842040a0842040e021102100211021202110214021102160211021e02120424021204260212042a0212042e0212043e02140854021408560214085e0214087e021810fe0211022202110224021102260211022a0211022e0211023e021102480211024a0211024e02110254021102560211025e0211027e021140aa021140ae021140be0211607e0211e07e0212049202120494021204960212049e021204aa021204ae021204be021204fe02124154021241560212415e0212417e0213607e0213e07e021540aa021540ae021540be0215607e0217607e021f607e021fe07e0222044402220446022204480222044a0222044e02220454022204560222045e0222047e0222049202220494022204960222049e022204aa022204ae022204be022204fe02224154022241560222415e0222417e0223607e0223e07e02240924022409260224092a0224092e0224093e02240954022409560224095e0224097e022409fe022540aa022540ae022540be0225607e0227607e0227e07e022a4154022a4156022a415e022a417e022b607e022f607e023f607e023fe07e024902480249024a0249024e02490254024902560249025e0249027e024940aa024940ae024940be0249607e0249e07e024a4154024a4156024a415e024a417e024b607e024f607e024fe07e025540aa025540ae025540be0255607e0257607e025f607e027f607e027fe07e02aa415402aa415602aa415e02aa417e02ab607e02af607e02bf607e02ff607e03ff607e03ffe07e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_7_7_6_le_6 : Good [7, 7, 6] 12 6 :=
  good_of_check (k := 58) (code :=
    0x2081040020810420208104402081046020810480208104a0208104e02081054020810560208105e0208107e0208108402081086020810880208108a0208108e0208109202081094020810960208109e020810aa020810ae020810be020810fe020811100208111202081114020811160208111e02081124020811260208112a0208112e0208113e02081154020811560208115e0208117e020811fe020902480209024a0209024e02090254020902560209025e0209027e020940aa020940ae020940be0209607e0209e07e020a4154020a4156020a415e020a417e020b607e020f607e020fe07e)
    (by decide +kernel)

lemma good_7_7_le_6 : Good [7, 7] 18 6 :=
  good_split (n := 12) (m := 5) good_7_7_le_5 good_7_7_6_le_6

set_option maxRecDepth 100000 in
lemma good_7_7_7_le_7 : Good [7, 7, 7] 11 7 :=
  good_of_check (k := 49) (code :=
    0x20408100204081202040814020408160204081e020408200204082202040824020408260204082a0204082e0204083e020408420204084402040846020408480204084a0204084e02040854020408560204085e0204087e020408880204088a0204088e0204089202040894020408960204089e020408aa020408ae020408be020408fe02040924020409260204092a0204092e0204093e02040954020409560204095e0204097e020409fe020540aa020540ae020540be0205607e0207607e0207e07e)
    (by decide +kernel)

lemma good_7_7_le_7 : Good [7, 7] 18 7 :=
  good_split (n := 11) (m := 6) good_7_7_le_6 good_7_7_7_le_7

lemma good_7_le_7 : Good [7] 25 7 :=
  good_split (n := 18) (m := 6) good_7_le_6 good_7_7_le_7

lemma good_le_7 : Good [] 32 7 :=
  good_split (n := 25) (m := 6) good_le_6 good_7_le_7

set_option maxRecDepth 100000 in
lemma good_8_le_3 : Good [8] 24 3 :=
  good_of_check (k := 61) (code :=
    0x249202482492024a2492024e24920254249202562492025e2492027e249240aa249240ae249240be2493603e2493e03e24954054249540562495405e2495603e2497603e249f603e249fe03e24aa40aa24aa40ae24aa40be24ab603e24af603e24bf603e24ff603e24ffe03e25554054255540562555405e2555603e2557603e255f603e257f603e25ff603e27ff603e27ffe03e2aaa40aa2aaa40ae2aaa40be2aab603e2aaf603e2abf603e2aff603e2bff603e2fff603e3fff603e3fffe03e55554054555540565555405e5555603e5557603e555f603e557f603e55ff603e57ff603e5fff603e7fff603effff603effffe03e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_8_4_le_4 : Good [8, 4] 20 4 :=
  good_of_check (k := 108) (code :=
    0x111101101111011211110114111101161111011e11110124111101261111012a1111012e1111013e11114054111140561111405e1111603e1111e03e111202481112024a1112024e11120254111202561112025e1112027e111240aa111240ae111240be1113603e1113e03e11154054111540561115405e1115603e1117603e111f603e111fe03e1124049211240494112404961124049e112404aa112404ae112404be112404fe11254054112540561125405e1125603e1127603e1127e03e112a40aa112a40ae112a40be112b603e112f603e113f603e113fe03e11554054115540561155405e1155603e1157603e115f603e117f603e11ff603e11ffe03e12490124124901261249012a1249012e1249013e12494054124940561249405e1249603e1249e03e124a40aa124a40ae124a40be124b603e124f603e124fe03e12554054125540561255405e1255603e1257603e125f603e127f603e127fe03e12aa40aa12aa40ae12aa40be12ab603e12af603e12bf603e12ff603e13ff603e13ffe03e15554054155540561555405e1555603e1557603e155f603e157f603e15ff603e17ff603e1fff603e1fffe03e)
    (by decide +kernel)

lemma good_8_le_4 : Good [8] 24 4 :=
  good_split (n := 20) (m := 3) good_8_le_3 good_8_4_le_4

set_option maxRecDepth 100000 in
lemma good_8_5_le_4 : Good [8, 5] 19 4 :=
  good_of_check (k := 94) (code :=
    0x88808880888088a0888088e0888089208880894088808960888089e088808aa088808ae088808be088808fe08890124088901260889012a0889012e0889013e08894054088940560889405e0889603e0889e03e088a40aa088a40ae088a40be088b603e088f603e088fe03e089202480892024a0892024e08920254089202560892025e0892027e089240aa089240ae089240be0893603e0893e03e08954054089540560895405e0895603e0897603e089f603e089fe03e08aa40aa08aa40ae08aa40be08ab603e08af603e08bf603e08ff603e08ffe03e0924049209240494092404960924049e092404aa092404ae092404be092404fe09254054092540560925405e0925603e0927603e0927e03e092a40aa092a40ae092a40be092b603e092f603e093f603e093fe03e09554054095540560955405e0955603e0957603e095f603e097f603e09ff603e09ffe03e0aaa40aa0aaa40ae0aaa40be0aab603e0aaf603e0abf603e0aff603e0bff603e0fff603e0fffe03e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_8_5_5_le_5 : Good [8, 5, 5] 14 5 :=
  good_of_check (k := 70) (code :=
    0x84202100842021208420214084202160842021e0842022208420224084202260842022a0842022e0842023e084202480842024a0842024e08420254084202560842025e0842027e084240aa084240ae084240be0843603e0843e03e0844044408440446084404480844044a0844044e08440454084404560844045e0844047e0844049208440494084404960844049e084404aa084404ae084404be084404fe08454054084540560845405e0845603e0847603e0847e03e08490124084901260849012a0849012e0849013e08494054084940560849405e0849603e0849e03e084a40aa084a40ae084a40be084b603e084f603e084fe03e08554054085540560855405e0855603e0857603e085f603e087f603e087fe03e)
    (by decide +kernel)

lemma good_8_5_le_5 : Good [8, 5] 19 5 :=
  good_split (n := 14) (m := 4) good_8_5_le_4 good_8_5_5_le_5

lemma good_8_le_5 : Good [8] 24 5 :=
  good_split (n := 19) (m := 4) good_8_le_4 good_8_5_le_5

set_option maxRecDepth 100000 in
lemma good_8_6_le_5 : Good [8, 6] 18 5 :=
  good_of_check (k := 141) (code :=
    0x42101080421010a0421010e042101100421011204210114042101160421011e04210124042101260421012a0421012e0421013e04214054042140560421405e0421603e0421e03e0422022204220224042202260422022a0422022e0422023e042202480422024a0422024e04220254042202560422025e0422027e042240aa042240ae042240be0423603e0423e03e0424049204240494042404960424049e042404aa042404ae042404be042404fe04254054042540560425405e0425603e0427603e0427e03e042a40aa042a40ae042a40be042b603e042f603e043f603e043fe03e0444044404440446044404480444044a0444044e04440454044404560444045e0444047e0444049204440494044404960444049e044404aa044404ae044404be044404fe04454054044540560445405e0445603e0447603e0447e03e04490124044901260449012a0449012e0449013e04494054044940560449405e0449603e0449e03e044a40aa044a40ae044a40be044b603e044f603e044fe03e04554054045540560455405e0455603e0457603e045f603e047f603e047fe03e049202480492024a0492024e04920254049202560492025e0492027e049240aa049240ae049240be0493603e0493e03e04954054049540560495405e0495603e0497603e049f603e049fe03e04aa40aa04aa40ae04aa40be04ab603e04af603e04bf603e04ff603e04ffe03e05554054055540560555405e0555603e0557603e055f603e057f603e05ff603e07ff603e07ffe03e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_8_6_6_le_6 : Good [8, 6, 6] 12 6 :=
  good_of_check (k := 58) (code :=
    0x4101040041010420410104404101046041010480410104a0410104e04101054041010560410105e0410107e0410108404101086041010880410108a0410108e0410109204101094041010960410109e041010aa041010ae041010be041010fe041101100411011204110114041101160411011e04110124041101260411012a0411012e0411013e04114054041140560411405e0411603e0411e03e041202480412024a0412024e04120254041202560412025e0412027e041240aa041240ae041240be0413603e0413e03e04154054041540560415405e0415603e0417603e041f603e041fe03e)
    (by decide +kernel)

lemma good_8_6_le_6 : Good [8, 6] 18 6 :=
  good_split (n := 12) (m := 5) good_8_6_le_5 good_8_6_6_le_6

lemma good_8_le_6 : Good [8] 24 6 :=
  good_split (n := 18) (m := 5) good_8_le_5 good_8_6_le_6

set_option maxRecDepth 100000 in
lemma good_8_7_le_5 : Good [8, 7] 17 5 :=
  good_of_check (k := 119) (code :=
    0x210108402101086021010880210108a0210108e0210109202101094021010960210109e021010aa021010ae021010be021010fe021101100211011202110114021101160211011e02110124021101260211012a0211012e0211013e02114054021140560211405e0211603e0211e03e021202480212024a0212024e02120254021202560212025e0212027e021240aa021240ae021240be0213603e0213e03e02154054021540560215405e0215603e0217603e021f603e021fe03e0222022202220224022202260222022a0222022e0222023e022202480222024a0222024e02220254022202560222025e0222027e022240aa022240ae022240be0223603e0223e03e0224049202240494022404960224049e022404aa022404ae022404be022404fe02254054022540560225405e0225603e0227603e0227e03e022a40aa022a40ae022a40be022b603e022f603e023f603e023fe03e02490124024901260249012a0249012e0249013e02494054024940560249405e0249603e0249e03e024a40aa024a40ae024a40be024b603e024f603e024fe03e02554054025540560255405e0255603e0257603e025f603e027f603e027fe03e02aa40aa02aa40ae02aa40be02ab603e02af603e02bf603e02ff603e03ff603e03ffe03e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_8_7_6_le_6 : Good [8, 7, 6] 11 6 :=
  good_of_check (k := 44) (code :=
    0x20808200208082202080824020808260208082a0208082e0208083e020808420208084402080846020808480208084a0208084e02080854020808560208085e0208087e020808880208088a0208088e0208089202080894020808960208089e020808aa020808ae020808be020808fe02090124020901260209012a0209012e0209013e02094054020940560209405e0209603e0209e03e020a40aa020a40ae020a40be020b603e020f603e020fe03e)
    (by decide +kernel)

lemma good_8_7_le_6 : Good [8, 7] 17 6 :=
  good_split (n := 11) (m := 5) good_8_7_le_5 good_8_7_6_le_6

set_option maxRecDepth 100000 in
lemma good_8_7_7_le_7 : Good [8, 7, 7] 10 7 :=
  good_of_check (k := 38) (code :=
    0x20404080204040a0204040e020404100204041202040414020404160204041e020404200204042202040424020404260204042a0204042e0204043e0204044402040446020404480204044a0204044e02040454020404560204045e0204047e0204049202040494020404960204049e020404aa020404ae020404be020404fe02054054020540560205405e0205603e0207603e0207e03e)
    (by decide +kernel)

lemma good_8_7_le_7 : Good [8, 7] 17 7 :=
  good_split (n := 10) (m := 6) good_8_7_le_6 good_8_7_7_le_7

lemma good_8_le_7 : Good [8] 24 7 :=
  good_split (n := 17) (m := 6) good_8_le_6 good_8_7_le_7

set_option maxRecDepth 100000 in
lemma good_8_8_le_6 : Good [8, 8] 16 6 :=
  good_of_check (k := 136) (code :=
    0x10404100104041201040414010404160104041e010404200104042201040424010404260104042a0104042e0104043e0104044401040446010404480104044a0104044e01040454010404560104045e0104047e0104049201040494010404960104049e010404aa010404ae010404be010404fe01054054010540560105405e0105603e0107603e0107e03e010808420108084401080846010808480108084a0108084e01080854010808560108085e0108087e010808880108088a0108088e0108089201080894010808960108089e010808aa010808ae010808be010808fe01090124010901260109012a0109012e0109013e01094054010940560109405e0109603e0109e03e010a40aa010a40ae010a40be010b603e010f603e010fe03e011101100111011201110114011101160111011e01110124011101260111012a0111012e0111013e01114054011140560111405e0111603e0111e03e011202480112024a0112024e01120254011202560112025e0112027e011240aa011240ae011240be0113603e0113e03e01154054011540560115405e0115603e0117603e011f603e011fe03e0124049201240494012404960124049e012404aa012404ae012404be012404fe01254054012540560125405e0125603e0127603e0127e03e012a40aa012a40ae012a40be012b603e012f603e013f603e013fe03e01554054015540560155405e0155603e0157603e015f603e017f603e01ff603e01ffe03e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_8_8_7_le_7 : Good [8, 8, 7] 9 7 :=
  good_of_check (k := 28) (code :=
    0x102020401020206010202080102020a0102020e010202100102021201020214010202160102021e0102022201020224010202260102022a0102022e0102023e010202480102024a0102024e01020254010202560102025e0102027e010240aa010240ae010240be0103603e0103e03e)
    (by decide +kernel)

lemma good_8_8_le_7 : Good [8, 8] 16 7 :=
  good_split (n := 9) (m := 6) good_8_8_le_6 good_8_8_7_le_7

set_option maxRecDepth 100000 in
lemma good_8_8_8_le_8 : Good [8, 8, 8] 8 8 :=
  good_of_check (k := 22) (code :=
    0x1010100010101020101010401010106010101080101010a0101010e010101100101011201010114010101160101011e01010124010101260101012a0101012e0101013e01014054010140560101405e0101603e0101e03e)
    (by decide +kernel)

lemma good_8_8_le_8 : Good [8, 8] 16 8 :=
  good_split (n := 8) (m := 7) good_8_8_le_7 good_8_8_8_le_8

lemma good_8_le_8 : Good [8] 24 8 :=
  good_split (n := 16) (m := 7) good_8_le_7 good_8_8_le_8

lemma good_le_8 : Good [] 32 8 :=
  good_split (n := 24) (m := 7) good_le_7 good_8_le_8

set_option maxRecDepth 100000 in
lemma good_9_le_4 : Good [9] 23 4 :=
  good_of_check (k := 150) (code :=
    0x111100881111008a1111008e1111009211110094111100961111009e1111402a1111402e1111601e1111e01e11120124111201261112012a1112012e1112013e11124054111240561112405e1113601e1113e01e1115402a1115402e1115601e1117601e111f601e111fe01e112402481124024a1124024e11240254112402561124025e1124027e1125402a1125402e1125601e1127601e1127e01e112a4054112a4056112a405e112b601e112f601e113f601e113fe01e1155402a1155402e1155601e1157601e115f601e117f601e11ff601e11ffe01e1249009212490094124900961249009e1249402a1249402e1249601e1249e01e124a4054124a4056124a405e124b601e124f601e124fe01e1255402a1255402e1255601e1257601e125f601e127f601e127fe01e12aa405412aa405612aa405e12ab601e12af601e12bf601e12ff601e13ff601e13ffe01e1555402a1555402e1555601e1557601e155f601e157f601e15ff601e17ff601e1fff601e1fffe01e24920124249201262492012a2492012e2492013e24924054249240562492405e2493601e2493e01e2495402a2495402e2495601e2497601e249f601e249fe01e24aa405424aa405624aa405e24ab601e24af601e24bf601e24ff601e24ffe01e2555402a2555402e2555601e2557601e255f601e257f601e25ff601e27ff601e27ffe01e2aaa40542aaa40562aaa405e2aab601e2aaf601e2abf601e2aff601e2bff601e2fff601e3fff601e3fffe01e5555402a5555402e5555601e5557601e555f601e557f601e55ff601e57ff601e5fff601e7fff601effff601effffe01e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_9_5_le_5 : Good [9, 5] 18 5 :=
  good_of_check (k := 141) (code :=
    0x84201080842010a0842010e084201100842011208420114084201160842011e08420124084201260842012a0842012e0842013e08424054084240560842405e0843601e0843e01e0844022208440224084402260844022a0844022e0844023e084402480844024a0844024e08440254084402560844025e0844027e0845402a0845402e0845601e0847601e0847e01e0849009208490094084900960849009e0849402a0849402e0849601e0849e01e084a4054084a4056084a405e084b601e084f601e084fe01e0855402a0855402e0855601e0857601e085f601e087f601e087fe01e0888044408880446088804480888044a0888044e08880454088804560888045e0888047e0889009208890094088900960889009e0889402a0889402e0889601e0889e01e088a4054088a4056088a405e088b601e088f601e088fe01e08920124089201260892012a0892012e0892013e08924054089240560892405e0893601e0893e01e0895402a0895402e0895601e0897601e089f601e089fe01e08aa405408aa405608aa405e08ab601e08af601e08bf601e08ff601e08ffe01e092402480924024a0924024e09240254092402560924025e0924027e0925402a0925402e0925601e0927601e0927e01e092a4054092a4056092a405e092b601e092f601e093f601e093fe01e0955402a0955402e0955601e0957601e095f601e097f601e09ff601e09ffe01e0aaa40540aaa40560aaa405e0aab601e0aaf601e0abf601e0aff601e0bff601e0fff601e0fffe01e)
    (by decide +kernel)

lemma good_9_le_5 : Good [9] 23 5 :=
  good_split (n := 18) (m := 4) good_9_le_4 good_9_5_le_5

set_option maxRecDepth 100000 in
lemma good_9_6_le_5 : Good [9, 6] 17 5 :=
  good_of_check (k := 119) (code :=
    0x421008404210086042100880421008a0421008e0421009204210094042100960421009e0421402a0421402e0421601e0421e01e042201100422011204220114042201160422011e04220124042201260422012a0422012e0422013e04224054042240560422405e0423601e0423e01e042402480424024a0424024e04240254042402560424025e0424027e0425402a0425402e0425601e0427601e0427e01e042a4054042a4056042a405e042b601e042f601e043f601e043fe01e0444022204440224044402260444022a0444022e0444023e044402480444024a0444024e04440254044402560444025e0444027e0445402a0445402e0445601e0447601e0447e01e0449009204490094044900960449009e0449402a0449402e0449601e0449e01e044a4054044a4056044a405e044b601e044f601e044fe01e0455402a0455402e0455601e0457601e045f601e047f601e047fe01e04920124049201260492012a0492012e0492013e04924054049240560492405e0493601e0493e01e0495402a0495402e0495601e0497601e049f601e049fe01e04aa405404aa405604aa405e04ab601e04af601e04bf601e04ff601e04ffe01e0555402a0555402e0555601e0557601e055f601e057f601e05ff601e07ff601e07ffe01e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_9_6_6_le_6 : Good [9, 6, 6] 11 6 :=
  good_of_check (k := 44) (code :=
    0x41008200410082204100824041008260410082a0410082e0410083e041008420410084404100846041008480410084a0410084e04100854041008560410085e0410087e041100880411008a0411008e0411009204110094041100960411009e0411402a0411402e0411601e0411e01e04120124041201260412012a0412012e0412013e04124054041240560412405e0413601e0413e01e0415402a0415402e0415601e0417601e041f601e041fe01e)
    (by decide +kernel)

lemma good_9_6_le_6 : Good [9, 6] 17 6 :=
  good_split (n := 11) (m := 5) good_9_6_le_5 good_9_6_6_le_6

lemma good_9_le_6 : Good [9] 23 6 :=
  good_split (n := 17) (m := 5) good_9_le_5 good_9_6_le_6

set_option maxRecDepth 100000 in
lemma good_9_7_le_6 : Good [9, 7] 16 6 :=
  good_of_check (k := 136) (code :=
    0x20804100208041202080414020804160208041e020804200208042202080424020804260208042a0208042e0208043e0208044402080446020804480208044a0208044e02080454020804560208045e0208047e0209009202090094020900960209009e0209402a0209402e0209601e0209e01e020a4054020a4056020a405e020b601e020f601e020fe01e021008420210084402100846021008480210084a0210084e02100854021008560210085e0210087e021100880211008a0211008e0211009202110094021100960211009e0211402a0211402e0211601e0211e01e02120124021201260212012a0212012e0212013e02124054021240560212405e0213601e0213e01e0215402a0215402e0215601e0217601e021f601e021fe01e022201100222011202220114022201160222011e02220124022201260222012a0222012e0222013e02224054022240560222405e0223601e0223e01e022402480224024a0224024e02240254022402560224025e0224027e0225402a0225402e0225601e0227601e0227e01e022a4054022a4056022a405e022b601e022f601e023f601e023fe01e0249009202490094024900960249009e0249402a0249402e0249601e0249e01e024a4054024a4056024a405e024b601e024f601e024fe01e0255402a0255402e0255601e0257601e025f601e027f601e027fe01e02aa405402aa405602aa405e02ab601e02af601e02bf601e02ff601e03ff601e03ffe01e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_9_7_7_le_7 : Good [9, 7, 7] 9 7 :=
  good_of_check (k := 28) (code :=
    0x204020402040206020402080204020a0204020e020402100204021202040214020402160204021e0204022202040224020402260204022a0204022e0204023e020402480204024a0204024e02040254020402560204025e0204027e0205402a0205402e0205601e0207601e0207e01e)
    (by decide +kernel)

lemma good_9_7_le_7 : Good [9, 7] 16 7 :=
  good_split (n := 9) (m := 6) good_9_7_le_6 good_9_7_7_le_7

lemma good_9_le_7 : Good [9] 23 7 :=
  good_split (n := 16) (m := 6) good_9_le_6 good_9_7_le_7

set_option maxRecDepth 100000 in
lemma good_9_8_le_8 : Good [9, 8] 15 8 :=
  good_of_check (k := 146) (code :=
    0x1010080010100820101008401010086010100880101008a0101008e0101009201010094010100960101009e0101402a0101402e0101601e0101e01e010201020102010401020106010201080102010a0102010e010201100102011201020114010201160102011e01020124010201260102012a0102012e0102013e01024054010240560102405e0103601e0103e01e010402080104020a0104020e010402100104021201040214010402160104021e0104022201040224010402260104022a0104022e0104023e010402480104024a0104024e01040254010402560104025e0104027e0105402a0105402e0105601e0107601e0107e01e010804200108042201080424010804260108042a0108042e0108043e0108044401080446010804480108044a0108044e01080454010804560108045e0108047e0109009201090094010900960109009e0109402a0109402e0109601e0109e01e010a4054010a4056010a405e010b601e010f601e010fe01e011100880111008a0111008e0111009201110094011100960111009e0111402a0111402e0111601e0111e01e01120124011201260112012a0112012e0112013e01124054011240560112405e0113601e0113e01e0115402a0115402e0115601e0117601e011f601e011fe01e012402480124024a0124024e01240254012402560124025e0124027e0125402a0125402e0125601e0127601e0127e01e012a4054012a4056012a405e012b601e012f601e013f601e013fe01e0155402a0155402e0155601e0157601e015f601e017f601e01ff601e01ffe01e)
    (by decide +kernel)

lemma good_9_le_8 : Good [9] 23 8 :=
  good_split (n := 15) (m := 7) good_9_le_7 good_9_8_le_8

set_option maxRecDepth 100000 in
lemma good_9_9_le_9 : Good [9, 9] 14 9 :=
  good_of_check (k := 123) (code :=
    0x84020000880402009008040090080600a0100a00a0100e00e0100e00820100008402020088040400880406009008080090080a0090080e00a0101400a0101600a0101e00e0101e00810080008100820081008400810086008100880081008a0081008e0081009200810094008100960081009e0081402a0081402e0081601e0081e01e0082010400820106008201080082010a0082010e008201100082011200820114008201160082011e00820124008201260082012a0082012e0082013e00824054008240560082405e0083601e0083e01e008402100084021200840214008402160084021e0084022200840224008402260084022a0084022e0084023e008402480084024a0084024e00840254008402560084025e0084027e0085402a0085402e0085601e0087601e0087e01e0088044400880446008804480088044a0088044e00880454008804560088045e0088047e0089009200890094008900960089009e0089402a0089402e0089601e0089e01e008a4054008a4056008a405e008b601e008f601e008fe01e00920124009201260092012a0092012e0092013e00924054009240560092405e0093601e0093e01e0095402a0095402e0095601e0097601e009f601e009fe01e00aa405400aa405600aa405e00ab601e00af601e00bf601e00ff601e00ffe01e)
    (by decide +kernel)

lemma good_9_le_9 : Good [9] 23 9 :=
  good_split (n := 14) (m := 8) good_9_le_8 good_9_9_le_9

lemma good_le_9 : Good [] 32 9 :=
  good_split (n := 23) (m := 8) good_le_8 good_9_le_9

set_option maxRecDepth 100000 in
lemma good_10_le_4 : Good [10] 22 4 :=
  good_of_check (k := 136) (code :=
    0x1111004411110046111100481111004a1111004e11114014111140161111600e1111e00e1112009211120094111200961112009e1112402a1112402e1113600e1113e00e11154014111540161115600e1117600e111f600e111fe00e11240124112401261124012a1124012e1124013e11254014112540161125600e1127600e1127e00e112a402a112a402e112b600e112f600e113f600e113fe00e11554014115540161155600e1157600e115f600e117f600e11ff600e11ffe00e124900481249004a1249004e12494014124940161249600e1249e00e124a402a124a402e124b600e124f600e124fe00e12554014125540161255600e1257600e125f600e127f600e127fe00e12aa402a12aa402e12ab600e12af600e12bf600e12ff600e13ff600e13ffe00e15554014155540161555600e1557600e155f600e157f600e15ff600e17ff600e1fff600e1fffe00e2492009224920094249200962492009e2492402a2492402e2493600e2493e00e24954014249540162495600e2497600e249f600e249fe00e24aa402a24aa402e24ab600e24af600e24bf600e24ff600e24ffe00e25554014255540162555600e2557600e255f600e257f600e25ff600e27ff600e27ffe00e2aaa402a2aaa402e2aab600e2aaf600e2abf600e2aff600e2bff600e2fff600e3fff600e3fffe00e55554014555540165555600e5557600e555f600e557f600e55ff600e57ff600e5fff600e7fff600effff600effffe00e)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_10_5_le_5 : Good [10, 5] 17 5 :=
  good_of_check (k := 119) (code :=
    0x842008408420086084200880842008a0842008e0842009208420094084200960842009e0842402a0842402e0843600e0843e00e084401100844011208440114084401160844011e08440124084401260844012a0844012e0844013e08454014084540160845600e0847600e0847e00e084900480849004a0849004e08494014084940160849600e0849e00e084a402a084a402e084b600e084f600e084fe00e08554014085540160855600e0857600e085f600e087f600e087fe00e0888022208880224088802260888022a0888022e0888023e088900480889004a0889004e08894014088940160889600e0889e00e088a402a088a402e088b600e088f600e088fe00e0892009208920094089200960892009e0892402a0892402e0893600e0893e00e08954014089540160895600e0897600e089f600e089fe00e08aa402a08aa402e08ab600e08af600e08bf600e08ff600e08ffe00e09240124092401260924012a0924012e0924013e09254014092540160925600e0927600e0927e00e092a402a092a402e092b600e092f600e093f600e093fe00e09554014095540160955600e0957600e095f600e097f600e09ff600e09ffe00e0aaa402a0aaa402e0aab600e0aaf600e0abf600e0aff600e0bff600e0fff600e0fffe00e)
    (by decide +kernel)

lemma good_10_le_5 : Good [10] 22 5 :=
  good_split (n := 17) (m := 4) good_10_le_4 good_10_5_le_5

set_option maxRecDepth 100000 in
lemma good_10_6_le_6 : Good [10, 6] 16 6 :=
  good_of_check (k := 136) (code :=
    0x41004100410041204100414041004160410041e041004200410042204100424041004260410042a0410042e0410043e0411004404110046041100480411004a0411004e04114014041140160411600e0411e00e0412009204120094041200960412009e0412402a0412402e0413600e0413e00e04154014041540160415600e0417600e041f600e041fe00e042100420421004404210046042100480421004a0421004e04214014042140160421600e0421e00e042200880422008a0422008e0422009204220094042200960422009e0422402a0422402e0423600e0423e00e04240124042401260424012a0424012e0424013e04254014042540160425600e0427600e0427e00e042a402a042a402e042b600e042f600e043f600e043fe00e044401100444011204440114044401160444011e04440124044401260444012a0444012e0444013e04454014044540160445600e0447600e0447e00e044900480449004a0449004e04494014044940160449600e0449e00e044a402a044a402e044b600e044f600e044fe00e04554014045540160455600e0457600e045f600e047f600e047fe00e0492009204920094049200960492009e0492402a0492402e0493600e0493e00e04954014049540160495600e0497600e049f600e049fe00e04aa402a04aa402e04ab600e04af600e04bf600e04ff600e04ffe00e05554014055540160555600e0557600e055f600e057f600e05ff600e07ff600e07ffe00e)
    (by decide +kernel)

lemma good_10_le_6 : Good [10] 22 6 :=
  good_split (n := 16) (m := 5) good_10_le_5 good_10_6_le_6

set_option maxRecDepth 100000 in
lemma good_10_7_le_7 : Good [10, 7] 15 7 :=
  good_of_check (k := 131) (code :=
    0x20401020204010402040106020401080204010a0204010e020401100204011202040114020401160204011e02040124020401260204012a0204012e0204013e02054014020540160205600e0207600e0207e00e020802080208020a0208020e020802100208021202080214020802160208021e0208022202080224020802260208022a0208022e0208023e020900480209004a0209004e02094014020940160209600e0209e00e020a402a020a402e020b600e020f600e020fe00e021004200210042202100424021004260210042a0210042e0210043e0211004402110046021100480211004a0211004e02114014021140160211600e0211e00e0212009202120094021200960212009e0212402a0212402e0213600e0213e00e02154014021540160215600e0217600e021f600e021fe00e022200880222008a0222008e0222009202220094022200960222009e0222402a0222402e0223600e0223e00e02240124022401260224012a0224012e0224013e02254014022540160225600e0227600e0227e00e022a402a022a402e022b600e022f600e023f600e023fe00e024900480249004a0249004e02494014024940160249600e0249e00e024a402a024a402e024b600e024f600e024fe00e02554014025540160255600e0257600e025f600e027f600e027fe00e02aa402a02aa402e02ab600e02af600e02bf600e02ff600e03ff600e03ffe00e)
    (by decide +kernel)

lemma good_10_le_7 : Good [10] 22 7 :=
  good_split (n := 15) (m := 6) good_10_le_6 good_10_7_le_7

set_option maxRecDepth 100000 in
lemma good_10_8_le_8 : Good [10, 8] 14 8 :=
  good_of_check (k := 116) (code :=
    0x1010040010100420101004401010046010100480101004a0101004e01014014010140160101600e0101e00e01020080010200820102008401020086010200880102008a0102008e0102009201020094010200960102009e0102402a0102402e0103600e0103e00e0104010401040106010401080104010a0104010e010401100104011201040114010401160104011e01040124010401260104012a0104012e0104013e01054014010540160105600e0107600e0107e00e010802100108021201080214010802160108021e0108022201080224010802260108022a0108022e0108023e010900480109004a0109004e01094014010940160109600e0109e00e010a402a010a402e010b600e010f600e010fe00e0111004401110046011100480111004a0111004e01114014011140160111600e0111e00e0112009201120094011200960112009e0112402a0112402e0113600e0113e00e01154014011540160115600e0117600e011f600e011fe00e01240124012401260124012a0124012e0124013e01254014012540160125600e0127600e0127e00e012a402a012a402e012b600e012f600e013f600e013fe00e01554014015540160155600e0157600e015f600e017f600e01ff600e01ffe00e)
    (by decide +kernel)

lemma good_10_le_8 : Good [10] 22 8 :=
  good_split (n := 14) (m := 7) good_10_le_7 good_10_8_le_8

set_option maxRecDepth 100000 in
lemma good_10_9_le_9 : Good [10, 9] 13 9 :=
  good_of_check (k := 94) (code :=
    0x8802000090040200a0080400a0080600c0100e0084010000880202009004040090040600a0080a00a0080e00c0101e00810040008100420081004400810046008100480081004a0081004e00814014008140160081600e0081e00e008200820082008400820086008200880082008a0082008e0082009200820094008200960082009e0082402a0082402e0083600e0083e00e008401080084010a0084010e008401100084011200840114008401160084011e00840124008401260084012a0084012e0084013e00854014008540160085600e0087600e0087e00e0088022200880224008802260088022a0088022e0088023e008900480089004a0089004e00894014008940160089600e0089e00e008a402a008a402e008b600e008f600e008fe00e0092009200920094009200960092009e0092402a0092402e0093600e0093e00e00954014009540160095600e0097600e009f600e009fe00e00aa402a00aa402e00ab600e00af600e00bf600e00ff600e00ffe00e)
    (by decide +kernel)

lemma good_10_le_9 : Good [10] 22 9 :=
  good_split (n := 13) (m := 8) good_10_le_8 good_10_9_le_9

set_option maxRecDepth 100000 in
lemma good_10_10_le_10 : Good [10, 10] 12 10 :=
  good_of_check (k := 75) (code :=
    0x40100400401006004010080040100a0040100e004010100040101200401014004010160040101e004010200040102200401024004010260040102a0040102e0040103e00410040004100420041004400410046004100480041004a0041004e00414014004140160041600e0041e00e0042008400420086004200880042008a0042008e0042009200420094004200960042009e0042402a0042402e0043600e0043e00e004401100044011200440114004401160044011e00440124004401260044012a0044012e0044013e00454014004540160045600e0047600e0047e00e004900480049004a0049004e00494014004940160049600e0049e00e004a402a004a402e004b600e004f600e004fe00e00554014005540160055600e0057600e005f600e007f600e007fe00e)
    (by decide +kernel)

lemma good_10_le_10 : Good [10] 22 10 :=
  good_split (n := 12) (m := 9) good_10_le_9 good_10_10_le_10

lemma good_le_10 : Good [] 32 10 :=
  good_split (n := 22) (m := 9) good_le_9 good_10_le_10

set_option maxRecDepth 100000 in
lemma good_11_le_4 : Good [11] 21 4 :=
  good_of_check (k := 120) (code :=
    0x1111002211110024111100261111400a111160061111e006111200481112004a1112004e1112401411124016111360061113e0061115400a1115600611176006111f6006111fe0061124009211240094112400961124009e1125400a11256006112760061127e006112a4014112a4016112b6006112f6006113f6006113fe0061155400a1155600611576006115f6006117f600611ff600611ffe00612490024124900261249400a124960061249e006124a4014124a4016124b6006124f6006124fe0061255400a1255600612576006125f6006127f6006127fe00612aa401412aa401612ab600612af600612bf600612ff600613ff600613ffe0061555400a1555600615576006155f6006157f600615ff600617ff60061fff60061fffe006249200482492004a2492004e2492401424924016249360062493e0062495400a2495600624976006249f6006249fe00624aa401424aa401624ab600624af600624bf600624ff600624ffe0062555400a2555600625576006255f6006257f600625ff600627ff600627ffe0062aaa40142aaa40162aab60062aaf60062abf60062aff60062bff60062fff60063fff60063fffe0065555400a5555600655576006555f6006557f600655ff600657ff60065fff60067fff6006ffff6006ffffe006)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_11_5_le_5 : Good [11, 5] 16 5 :=
  good_of_check (k := 101) (code :=
    0x84200420842004408420046084200480842004a0842004e0842401408424016084360060843e006084400880844008a0844008e0844009208440094084400960844009e0845400a08456006084760060847e00608490024084900260849400a084960060849e006084a4014084a4016084b6006084f6006084fe0060855400a0855600608576006085f6006087f6006087fe006088801100888011208880114088801160888011e08890024088900260889400a088960060889e006088a4014088a4016088b6006088f6006088fe006089200480892004a0892004e0892401408924016089360060893e0060895400a0895600608976006089f6006089fe00608aa401408aa401608ab600608af600608bf600608ff600608ffe0060924009209240094092400960924009e0925400a09256006092760060927e006092a4014092a4016092b6006092f6006093f6006093fe0060955400a0955600609576006095f6006097f600609ff600609ffe0060aaa40140aaa40160aab60060aaf60060abf60060aff60060bff60060fff60060fffe006)
    (by decide +kernel)

lemma good_11_le_5 : Good [11] 21 5 :=
  good_split (n := 16) (m := 4) good_11_le_4 good_11_5_le_5

set_option maxRecDepth 100000 in
lemma good_11_6_le_6 : Good [11, 6] 15 6 :=
  good_of_check (k := 110) (code :=
    0x41002080410020a0410020e041002100410021204100214041002160410021e0411002204110024041100260411400a041160060411e006041200480412004a0412004e0412401404124016041360060413e0060415400a0415600604176006041f6006041fe006042100200421002204210024042100260421400a042160060421e0060422004404220046042200480422004a0422004e0422401404224016042360060423e0060424009204240094042400960424009e0425400a04256006042760060427e006042a4014042a4016042b6006042f6006043f6006043fe006044400880444008a0444008e0444009204440094044400960444009e0445400a04456006044760060447e00604490024044900260449400a044960060449e006044a4014044a4016044b6006044f6006044fe0060455400a0455600604576006045f6006047f6006047fe006049200480492004a0492004e0492401404924016049360060493e0060495400a0495600604976006049f6006049fe00604aa401404aa401604ab600604af600604bf600604ff600604ffe0060555400a0555600605576006055f6006057f600605ff600607ff600607ffe006)
    (by decide +kernel)

lemma good_11_le_6 : Good [11] 21 6 :=
  good_split (n := 15) (m := 5) good_11_le_5 good_11_6_le_6

set_option maxRecDepth 100000 in
lemma good_11_7_le_7 : Good [11, 7] 14 7 :=
  good_of_check (k := 105) (code :=
    0x2040080020400820204008402040086020400880204008a0204008e0204009202040094020400960204009e0205400a02056006020760060207e0060208010402080106020801080208010a0208010e020801100208011202080114020801160208011e02090024020900260209400a020960060209e006020a4014020a4016020b6006020f6006020fe006021002100210021202100214021002160210021e0211002202110024021100260211400a021160060211e006021200480212004a0212004e0212401402124016021360060213e0060215400a0215600602176006021f6006021fe0060222004402220046022200480222004a0222004e0222401402224016022360060223e0060224009202240094022400960224009e0225400a02256006022760060227e006022a4014022a4016022b6006022f6006023f6006023fe00602490024024900260249400a024960060249e006024a4014024a4016024b6006024f6006024fe0060255400a0255600602576006025f6006027f6006027fe00602aa401402aa401602ab600602af600602bf600602ff600603ff600603ffe006)
    (by decide +kernel)

lemma good_11_le_7 : Good [11] 21 7 :=
  good_split (n := 14) (m := 6) good_11_le_6 good_11_7_le_7

set_option maxRecDepth 100000 in
lemma good_11_8_le_8 : Good [11, 8] 13 8 :=
  good_of_check (k := 89) (code :=
    0x10100200101002201010024010100260101400a010160060101e00601020040010200420102004401020046010200480102004a0102004e0102401401024016010360060103e006010400820104008401040086010400880104008a0104008e0104009201040094010400960104009e0105400a01056006010760060107e006010801080108010a0108010e010801100108011201080114010801160108011e01090024010900260109400a010960060109e006010a4014010a4016010b6006010f6006010fe0060111002201110024011100260111400a011160060111e006011200480112004a0112004e0112401401124016011360060113e0060115400a0115600601176006011f6006011fe0060124009201240094012400960124009e0125400a01256006012760060127e006012a4014012a4016012b6006012f6006013f6006013fe0060155400a0155600601576006015f6006017f600601ff600601ffe006)
    (by decide +kernel)

lemma good_11_le_8 : Good [11] 21 8 :=
  good_split (n := 13) (m := 7) good_11_le_7 good_11_8_le_8

set_option maxRecDepth 100000 in
lemma good_11_9_le_9 : Good [11, 9] 12 9 :=
  good_of_check (k := 73) (code :=
    0x8010080080100a0080100e008010100080101200801014008010160080101e008100200081002200810024008100260081400a008160060081e00600820040008200420082004400820046008200480082004a0082004e0082401400824016008360060083e0060084008400840086008400880084008a0084008e0084009200840094008400960084009e0085400a00856006008760060087e006008801100088011200880114008801160088011e00890024008900260089400a008960060089e006008a4014008a4016008b6006008f6006008fe006009200480092004a0092004e0092401400924016009360060093e0060095400a0095600600976006009f6006009fe00600aa401400aa401600ab600600af600600bf600600ff600600ffe006)
    (by decide +kernel)

lemma good_11_le_9 : Good [11] 21 9 :=
  good_split (n := 12) (m := 8) good_11_le_8 good_11_9_le_9

set_option maxRecDepth 100000 in
lemma good_11_10_le_10 : Good [11, 10] 11 10 :=
  good_of_check (k := 55) (code :=
    0x4008020040080400400806004008080040080a0040080e004008100040081200400814004008160040081e004100200041002200410024004100260041400a004160060041e006004200420042004400420046004200480042004a0042004e0042401400424016004360060043e006004400880044008a0044008e0044009200440094004400960044009e0045400a00456006004760060047e00600490024004900260049400a004960060049e006004a4014004a4016004b6006004f6006004fe0060055400a0055600600576006005f6006007f6006007fe006)
    (by decide +kernel)

lemma good_11_le_10 : Good [11] 21 10 :=
  good_split (n := 11) (m := 9) good_11_le_9 good_11_10_le_10

set_option maxRecDepth 100000 in
lemma good_11_11_le_10 : Good [11, 11] 10 10 :=
  good_of_check (k := 42) (code :=
    0x200400002004020020040400200406002004080020040a0020040e002004100020041200200414002004160020041e002100200021002200210024002100260021400a002160060021e0060022004400220046002200480022004a0022004e0022401400224016002360060023e0060024009200240094002400960024009e0025400a00256006002760060027e006002a4014002a4016002b6006002f6006003f6006003fe006)
    (by decide +kernel)

lemma good_11_le_11 : Good [11] 21 11 :=
  good_split (n := 10) (m := 10) good_11_le_10 (good_11_11_le_10.mono (by norm_num))

lemma good_le_11 : Good [] 32 11 :=
  good_split (n := 21) (m := 10) good_le_10 good_11_le_11

set_option maxRecDepth 100000 in
lemma good_12_le_4 : Good [12] 20 4 :=
  good_of_check (k := 108) (code :=
    0x111100101111001211114004111160021111e00211120024111200261112400a111360021113e002111540041115600211176002111f6002111fe002112400481124004a1124004e1125400411256002112760021127e002112a400a112b6002112f6002113f6002113fe002115540041155600211576002115f6002117f600211ff600211ffe0021249001212494004124960021249e002124a400a124b6002124f6002124fe002125540041255600212576002125f6002127f6002127fe00212aa400a12ab600212af600212bf600212ff600213ff600213ffe002155540041555600215576002155f6002157f600215ff600217ff60021fff60021fffe00224920024249200262492400a249360022493e002249540042495600224976002249f6002249fe00224aa400a24ab600224af600224bf600224ff600224ffe002255540042555600225576002255f6002257f600225ff600227ff600227ffe0022aaa400a2aab60022aaf60022abf60022aff60022bff60022fff60023fff60023fffe002555540045555600255576002555f6002557f600255ff600257ff60025fff60027fff6002ffff6002ffffe002)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_12_5_le_5 : Good [12, 5] 15 5 :=
  good_of_check (k := 84) (code :=
    0x84200200842002208420024084200260842400a084360020843e0020844004408440046084400480844004a0844004e0845400408456002084760020847e0020849001208494004084960020849e002084a400a084b6002084f6002084fe002085540040855600208576002085f6002087f6002087fe002088800880888008a0888008e0889001208894004088960020889e002088a400a088b6002088f6002088fe00208920024089200260892400a089360020893e002089540040895600208976002089f6002089fe00208aa400a08ab600208af600208bf600208ff600208ffe002092400480924004a0924004e0925400409256002092760020927e002092a400a092b6002092f6002093f6002093fe002095540040955600209576002095f6002097f600209ff600209ffe0020aaa400a0aab60020aaf60020abf60020aff60020bff60020fff60020fffe002)
    (by decide +kernel)

lemma good_12_le_5 : Good [12] 20 5 :=
  good_split (n := 15) (m := 4) good_12_le_4 good_12_5_le_5

set_option maxRecDepth 100000 in
lemma good_12_6_le_6 : Good [12, 6] 14 6 :=
  good_of_check (k := 90) (code :=
    0x410010404100106041001080410010a0410010e041100100411001204114004041160020411e00204120024041200260412400a041360020413e002041540040415600204176002041f6002041fe002042100100421001204214004042160020421e0020422002204220024042200260422400a042360020423e002042400480424004a0424004e0425400404256002042760020427e002042a400a042b6002042f6002043f6002043fe0020444004404440046044400480444004a0444004e0445400404456002044760020447e0020449001204494004044960020449e002044a400a044b6002044f6002044fe002045540040455600204576002045f6002047f6002047fe00204920024049200260492400a049360020493e002049540040495600204976002049f6002049fe00204aa400a04ab600204af600204bf600204ff600204ffe002055540040555600205576002055f6002057f600205ff600207ff600207ffe002)
    (by decide +kernel)

lemma good_12_le_6 : Good [12] 20 6 :=
  good_split (n := 14) (m := 5) good_12_le_5 good_12_6_le_6

set_option maxRecDepth 100000 in
lemma good_12_7_le_7 : Good [12, 7] 13 7 :=
  good_of_check (k := 82) (code :=
    0x2040040020400420204004402040046020400480204004a0204004e0205400402056002020760020207e002020800820208008402080086020800880208008a0208008e0209001202094004020960020209e002020a400a020b6002020f6002020fe002021001080210010a0210010e021100100211001202114004021160020211e00202120024021200260212400a021360020213e002021540040215600202176002021f6002021fe0020222002202220024022200260222400a022360020223e002022400480224004a0224004e0225400402256002022760020227e002022a400a022b6002022f6002023f6002023fe0020249001202494004024960020249e002024a400a024b6002024f6002024fe002025540040255600202576002025f6002027f6002027fe00202aa400a02ab600202af600202bf600202ff600203ff600203ffe002)
    (by decide +kernel)

lemma good_12_le_7 : Good [12] 20 7 :=
  good_split (n := 13) (m := 6) good_12_le_6 good_12_7_le_7

set_option maxRecDepth 100000 in
lemma good_12_8_le_8 : Good [12, 8] 12 8 :=
  good_of_check (k := 70) (code :=
    0x10100100101001201014004010160020101e002010200200102002201020024010200260102400a010360020103e00201040040010400420104004401040046010400480104004a0104004e0105400401056002010760020107e0020108008401080086010800880108008a0108008e0109001201094004010960020109e002010a400a010b6002010f6002010fe002011100100111001201114004011160020111e00201120024011200260112400a011360020113e002011540040115600201176002011f6002011fe002012400480124004a0124004e0125400401256002012760020127e002012a400a012b6002012f6002013f6002013fe002015540040155600201576002015f6002017f600201ff600201ffe002)
    (by decide +kernel)

lemma good_12_le_8 : Good [12] 20 8 :=
  good_split (n := 12) (m := 7) good_12_le_7 good_12_8_le_8

set_option maxRecDepth 100000 in
lemma good_12_9_le_9 : Good [12, 9] 11 9 :=
  good_of_check (k := 54) (code :=
    0x80080400800806008008080080080a0080080e008100100081001200814004008160020081e002008200200082002200820024008200260082400a008360020083e002008400420084004400840046008400480084004a0084004e0085400400856002008760020087e002008800880088008a0088008e0089001200894004008960020089e002008a400a008b6002008f6002008fe00200920024009200260092400a009360020093e002009540040095600200976002009f6002009fe00200aa400a00ab600200af600200bf600200ff600200ffe002)
    (by decide +kernel)

lemma good_12_le_9 : Good [12] 20 9 :=
  good_split (n := 11) (m := 8) good_12_le_8 good_12_9_le_9

set_option maxRecDepth 100000 in
lemma good_12_10_le_10 : Good [12, 10] 10 10 :=
  good_of_check (k := 42) (code :=
    0x400400004004020040040400400406004004080040040a0040040e004100100041001200414004004160020041e002004200200042002200420024004200260042400a004360020043e0020044004400440046004400480044004a0044004e0045400400456002004760020047e0020049001200494004004960020049e002004a400a004b6002004f6002004fe002005540040055600200576002005f6002007f6002007fe002)
    (by decide +kernel)

lemma good_12_le_10 : Good [12] 20 10 :=
  good_split (n := 10) (m := 9) good_12_le_9 good_12_10_le_10

set_option maxRecDepth 100000 in
lemma good_12_11_le_9 : Good [12, 11] 9 9 :=
  good_of_check (k := 30) (code :=
    0x200200002002020020020400200206002002080020020a0020020e002100100021001200214004002160020021e0020022002200220024002200260022400a002360020023e002002400480024004a0024004e0025400400256002002760020027e002002a400a002b6002002f6002003f6002003fe002)
    (by decide +kernel)

lemma good_12_le_11 : Good [12] 20 11 :=
  good_split (n := 9) (m := 10) good_12_le_10 (good_12_11_le_9.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_12_12_le_8 : Good [12, 12] 8 8 :=
  good_of_check (k := 22) (code :=
    0x100100001001020010010400100106001001080010010a0010010e001100100011001200114004001160020011e00200120024001200260012400a001360020013e002001540040015600200176002001f6002001fe002)
    (by decide +kernel)

lemma good_12_le_12 : Good [12] 20 12 :=
  good_split (n := 8) (m := 11) good_12_le_11 (good_12_12_le_8.mono (by norm_num))

lemma good_le_12 : Good [] 32 12 :=
  good_split (n := 20) (m := 11) good_le_11 good_12_le_12

set_option maxRecDepth 100000 in
lemma good_13_le_4 : Good [13] 19 4 :=
  good_of_check (k := 94) (code :=
    0x11110008111160001111e0001112001211124004111360001113e0001115600011176000111f6000111fe000112400241124002611256000112760001127e000112a4004112b6000112f6000113f6000113fe0001155600011576000115f6000117f600011ff600011ffe00012490008124960001249e000124a4004124b6000124f6000124fe0001255600012576000125f6000127f6000127fe00012aa400412ab600012af600012bf600012ff600013ff600013ffe0001555600015576000155f6000157f600015ff600017ff60001fff60001fffe0002492001224924004249360002493e0002495600024976000249f6000249fe00024aa400424ab600024af600024bf600024ff600024ffe0002555600025576000255f6000257f600025ff600027ff600027ffe0002aaa40042aab60002aaf60002abf60002aff60002bff60002fff60003fff60003fffe0005555600055576000555f6000557f600055ff600057ff60005fff60007fff6000ffff6000ffffe000)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_13_5_le_5 : Good [13, 5] 14 5 :=
  good_of_check (k := 70) (code :=
    0x84200100842001208424004084360000843e00008440022084400240844002608456000084760000847e00008490008084960000849e000084a4004084b6000084f6000084fe0000855600008576000085f6000087f6000087fe000088800440888004608890008088960000889e000088a4004088b6000088f6000088fe0000892001208924004089360000893e0000895600008976000089f6000089fe00008aa400408ab600008af600008bf600008ff600008ffe000092400240924002609256000092760000927e000092a4004092b6000092f6000093f6000093fe0000955600009576000095f6000097f600009ff600009ffe0000aaa40040aab60000aaf60000abf60000aff60000bff60000fff60000fffe000)
    (by decide +kernel)

lemma good_13_le_5 : Good [13] 19 5 :=
  good_split (n := 14) (m := 4) good_13_le_4 good_13_5_le_5

set_option maxRecDepth 100000 in
lemma good_13_6_le_6 : Good [13, 6] 13 6 :=
  good_of_check (k := 71) (code :=
    0x4100082041000840410008604110008041160000411e0000412001204124004041360000413e0000415600004176000041f6000041fe00004210008042160000421e000042200100422001204224004042360000423e000042400240424002604256000042760000427e000042a4004042b6000042f6000043f6000043fe00004440022044400240444002604456000044760000447e00004490008044960000449e000044a4004044b6000044f6000044fe0000455600004576000045f6000047f6000047fe0000492001204924004049360000493e0000495600004976000049f6000049fe00004aa400404ab600004af600004bf600004ff600004ffe0000555600005576000055f6000057f600005ff600007ff600007ffe000)
    (by decide +kernel)

lemma good_13_le_6 : Good [13] 19 6 :=
  good_split (n := 13) (m := 5) good_13_le_5 good_13_6_le_6

set_option maxRecDepth 100000 in
lemma good_13_7_le_7 : Good [13, 7] 12 7 :=
  good_of_check (k := 65) (code :=
    0x204002002040022020400240204002602056000020760000207e0000208004002080042020800440208004602090008020960000209e000020a4004020b6000020f6000020fe000021000840210008602110008021160000211e0000212001202124004021360000213e0000215600002176000021f6000021fe000022200100222001202224004022360000223e000022400240224002602256000022760000227e000022a4004022b6000022f6000023f6000023fe00002490008024960000249e000024a4004024b6000024f6000024fe0000255600002576000025f6000027f6000027fe00002aa400402ab600002af600002bf600002ff600003ff600003ffe000)
    (by decide +kernel)

lemma good_13_le_7 : Good [13] 19 7 :=
  good_split (n := 12) (m := 6) good_13_le_6 good_13_7_le_7

set_option maxRecDepth 100000 in
lemma good_13_8_le_8 : Good [13, 8] 11 8 :=
  good_of_check (k := 52) (code :=
    0x1010008010160000101e000010200100102001201024004010360000103e0000104002001040022010400240104002601056000010760000107e00001080042010800440108004601090008010960000109e000010a4004010b6000010f6000010fe00001110008011160000111e0000112001201124004011360000113e0000115600001176000011f6000011fe000012400240124002601256000012760000127e000012a4004012b6000012f6000013f6000013fe0000155600001576000015f6000017f600001ff600001ffe000)
    (by decide +kernel)

lemma good_13_le_8 : Good [13] 19 8 :=
  good_split (n := 11) (m := 7) good_13_le_7 good_13_8_le_8

set_option maxRecDepth 100000 in
lemma good_13_9_le_9 : Good [13, 9] 10 9 :=
  good_of_check (k := 41) (code :=
    0x800402008004040080040600810008008160000081e000008200100082001200824004008360000083e0000084002000840022008400240084002600856000008760000087e000008800440088004600890008008960000089e000008a4004008b6000008f6000008fe0000092001200924004009360000093e0000095600000976000009f6000009fe00000aa400400ab600000af600000bf600000ff600000ffe000)
    (by decide +kernel)

lemma good_13_le_9 : Good [13] 19 9 :=
  good_split (n := 10) (m := 8) good_13_le_8 good_13_9_le_9

set_option maxRecDepth 100000 in
lemma good_13_10_le_9 : Good [13, 10] 9 9 :=
  good_of_check (k := 30) (code :=
    0x40020000400202004002040040020600410008004160000041e000004200100042001200424004004360000043e00000440022004400240044002600456000004760000047e00000490008004960000049e000004a4004004b6000004f6000004fe0000055600000576000005f6000007f6000007fe000)
    (by decide +kernel)

lemma good_13_le_10 : Good [13] 19 10 :=
  good_split (n := 9) (m := 9) good_13_le_9 (good_13_10_le_9.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_13_11_le_8 : Good [13, 11] 8 8 :=
  good_of_check (k := 22) (code :=
    0x20010000200102002001040020010600210008002160000021e000002200100022001200224004002360000023e000002400240024002600256000002760000027e000002a4004002b6000002f6000003f6000003fe000)
    (by decide +kernel)

lemma good_13_le_11 : Good [13] 19 11 :=
  good_split (n := 8) (m := 10) good_13_le_10 (good_13_11_le_8.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_13_12_le_7 : Good [13, 12] 7 7 :=
  good_of_check (k := 15) (code :=
    0x10008000100082001000840010008600110008001160000011e0000012001200124004001360000013e0000015600000176000001f6000001fe000)
    (by decide +kernel)

lemma good_13_le_12 : Good [13] 19 12 :=
  good_split (n := 7) (m := 11) good_13_le_11 (good_13_12_le_7.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_13_13_le_6 : Good [13, 13] 6 6 :=
  good_of_check (k := 11) (code :=
    0x8004000080042000800440008004600090008000960000009e000000a4004000b6000000f6000000fe000)
    (by decide +kernel)

lemma good_13_le_13 : Good [13] 19 13 :=
  good_split (n := 6) (m := 12) good_13_le_12 (good_13_13_le_6.mono (by norm_num))

lemma good_le_13 : Good [] 32 13 :=
  good_split (n := 19) (m := 12) good_le_12 good_13_le_13

set_option maxRecDepth 100000 in
lemma good_14_le_5 : Good [14] 18 5 :=
  good_of_check (k := 141) (code :=
    0x8420008084340000843a000084400100844001208454000084740000847a000084940000849a000084b4000084f4000084fa0000855400008574000085f4000087f4000087fa00008880022088940000889a000088b4000088f4000088fa00008920008089340000893a0000895400008974000089f4000089fa00008ab400008af400008bf400008ff400008ffa0000924001209254000092740000927a000092b4000092f4000093f4000093fa0000955400009574000095f4000097f400009ff400009ffa0000aab40000aaf40000abf40000aff40000bff40000fff40000fffa000111140001111a00011120008111340001113a0001115400011174000111f4000111fa0001124001211254000112740001127a000112b4000112f4000113f4000113fa0001155400011574000115f4000117f400011ff400011ffa000124940001249a000124b4000124f4000124fa0001255400012574000125f4000127f4000127fa00012ab400012af400012bf400012ff400013ff400013ffa0001555400015574000155f4000157f400015ff400017ff40001fff40001fffa00024920008249340002493a0002495400024974000249f4000249fa00024ab400024af400024bf400024ff400024ffa0002555400025574000255f4000257f400025ff400027ff400027ffa0002aab40002aaf40002abf40002aff40002bff40002fff40003fff40003fffa0005555400055574000555f4000557f400055ff400057ff40005fff40007fff4000fffe6000fffee000)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_14_6_le_6 : Good [14, 6] 12 6 :=
  good_of_check (k := 58) (code :=
    0x410004004100042041140000411a00004120008041340000413a0000415400004174000041f4000041fa000042140000421a00004220008042340000423a0000424001204254000042740000427a000042b4000042f4000043f4000043fa000044400100444001204454000044740000447a000044940000449a000044b4000044f4000044fa0000455400004574000045f4000047f4000047fa00004920008049340000493a0000495400004974000049f4000049fa00004ab400004af400004bf400004ff400004ffa0000555400005574000055f4000057f400005ff400007ff400007ffa000)
    (by decide +kernel)

lemma good_14_le_6 : Good [14] 18 6 :=
  good_split (n := 12) (m := 5) good_14_le_5 good_14_6_le_6

set_option maxRecDepth 100000 in
lemma good_14_7_le_7 : Good [14, 7] 11 7 :=
  good_of_check (k := 49) (code :=
    0x20400100204001202054000020740000207a0000208002002080022020940000209a000020b4000020f4000020fa00002100042021140000211a00002120008021340000213a0000215400002174000021f4000021fa00002220008022340000223a0000224001202254000022740000227a000022b4000022f4000023f4000023fa000024940000249a000024b4000024f4000024fa0000255400002574000025f4000027f4000027fa00002ab400002af400002bf400002ff400003ff400003ffa000)
    (by decide +kernel)

lemma good_14_le_7 : Good [14] 18 7 :=
  good_split (n := 11) (m := 6) good_14_le_6 good_14_7_le_7

set_option maxRecDepth 100000 in
lemma good_14_8_le_8 : Good [14, 8] 10 8 :=
  good_of_check (k := 40) (code :=
    0x10140000101a00001020008010340000103a000010400100104001201054000010740000107a0000108002001080022010940000109a000010b4000010f4000010fa000011140000111a00001120008011340000113a0000115400001174000011f4000011fa0000124001201254000012740000127a000012b4000012f4000013f4000013fa0000155400001574000015f4000017f400001ff400001ffa000)
    (by decide +kernel)

lemma good_14_le_8 : Good [14] 18 8 :=
  good_split (n := 10) (m := 7) good_14_le_7 good_14_8_le_8

set_option maxRecDepth 100000 in
lemma good_14_9_le_9 : Good [14, 9] 9 9 :=
  good_of_check (k := 30) (code :=
    0x80020000800202008140000081a00000820008008340000083a000008400100084001200854000008740000087a00000880022008940000089a000008b4000008f4000008fa00000920008009340000093a0000095400000974000009f4000009fa00000ab400000af400000bf400000ff400000ffa000)
    (by decide +kernel)

lemma good_14_le_9 : Good [14] 18 9 :=
  good_split (n := 9) (m := 8) good_14_le_8 good_14_9_le_9

set_option maxRecDepth 100000 in
lemma good_14_10_le_8 : Good [14, 10] 8 8 :=
  good_of_check (k := 22) (code :=
    0x40010000400102004140000041a00000420008004340000043a000004400100044001200454000004740000047a000004940000049a000004b4000004f4000004fa0000055400000574000005f4000007f4000007fa000)
    (by decide +kernel)

lemma good_14_le_10 : Good [14] 18 10 :=
  good_split (n := 8) (m := 9) good_14_le_9 (good_14_10_le_8.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_14_11_le_7 : Good [14, 11] 7 7 :=
  good_of_check (k := 15) (code :=
    0x20008000200082002140000021a00000220008002340000023a0000024001200254000002740000027a000002b4000002f4000003f4000003fa000)
    (by decide +kernel)

lemma good_14_le_11 : Good [14] 18 11 :=
  good_split (n := 7) (m := 10) good_14_le_10 (good_14_11_le_7.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_14_12_le_6 : Good [14, 12] 6 6 :=
  good_of_check (k := 11) (code :=
    0x10004000100042001140000011a00000120008001340000013a0000015400000174000001f4000001fa000)
    (by decide +kernel)

lemma good_14_le_12 : Good [14] 18 12 :=
  good_split (n := 6) (m := 11) good_14_le_11 (good_14_12_le_6.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_14_13_le_5 : Good [14, 13] 5 5 :=
  good_of_check (k := 7) (code :=
    0x8002000080022000940000009a000000b4000000f4000000fa000)
    (by decide +kernel)

lemma good_14_le_13 : Good [14] 18 13 :=
  good_split (n := 5) (m := 12) good_14_le_12 (good_14_13_le_5.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_14_14_le_4 : Good [14, 14] 4 4 :=
  good_of_check (k := 5) (code :=
    0x400100004001200054000000740000007a000)
    (by decide +kernel)

lemma good_14_le_14 : Good [14] 18 14 :=
  good_split (n := 4) (m := 13) good_14_le_13 (good_14_14_le_4.mono (by norm_num))

lemma good_le_14 : Good [] 32 14 :=
  good_split (n := 18) (m := 13) good_le_13 good_14_le_14

set_option maxRecDepth 100000 in
lemma good_15_le_5 : Good [15] 17 5 :=
  good_of_check (k := 119) (code :=
    0x84240000843200008440008084640000847200008492000084a4000084e4000084f200008564000085e4000087e4000087f20000888001008892000088a4000088e4000088f2000089240000893200008964000089e4000089f200008aa400008ae400008be400008fe400008ff2000092400080926400009272000092a4000092e4000093e4000093f200009564000095e4000097e400009fe400009ff20000aaa40000aae40000abe40000afe40000bfe40000ffe40000fff200011112000111240001113200011164000111e4000111f2000112400081126400011272000112a4000112e4000113e4000113f200011564000115e4000117e400011fe400011ff200012492000124a4000124e4000124f200012564000125e4000127e4000127f200012aa400012ae400012be400012fe400013fe400013ff200015564000155e4000157e400015fe400017fe40001ffe40001fff2000249240002493200024964000249e4000249f200024aa400024ae400024be400024fe400024ff200025564000255e4000257e400025fe400027fe400027ff20002aaa40002aae40002abe40002afe40002bfe40002ffe40003ffe40003fff200055564000555e4000557e400055fe400057fe40005ffe40007ffe4000fffc6000fffce000)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_15_6_le_6 : Good [15, 6] 11 6 :=
  good_of_check (k := 44) (code :=
    0x410002004112000041240000413200004164000041e4000041f2000042120000422400004232000042400080426400004272000042a4000042e4000043e4000043f200004440008044640000447200004492000044a4000044e4000044f200004564000045e4000047e4000047f2000049240000493200004964000049e4000049f200004aa400004ae400004be400004fe400004ff200005564000055e4000057e400005fe400007fe400007ff2000)
    (by decide +kernel)

lemma good_15_le_6 : Good [15] 17 6 :=
  good_split (n := 11) (m := 5) good_15_le_5 good_15_6_le_6

set_option maxRecDepth 100000 in
lemma good_15_7_le_7 : Good [15, 7] 10 7 :=
  good_of_check (k := 38) (code :=
    0x204000802064000020720000208001002092000020a4000020e4000020f20000210002002112000021240000213200002164000021e4000021f20000222400002232000022400080226400002272000022a4000022e4000023e4000023f200002492000024a4000024e4000024f200002564000025e4000027e4000027f200002aa400002ae400002be400002fe400003fe400003ff2000)
    (by decide +kernel)

lemma good_15_le_7 : Good [15] 17 7 :=
  good_split (n := 10) (m := 6) good_15_le_6 good_15_7_le_7

set_option maxRecDepth 100000 in
lemma good_15_8_le_8 : Good [15, 8] 9 8 :=
  good_of_check (k := 29) (code :=
    0x101200001024000010320000104000801064000010720000108001001092000010a4000010e4000010f200001112000011240000113200001164000011e4000011f2000012400080126400001272000012a4000012e4000013e4000013f200001564000015e4000017e400001fe400001ff2000)
    (by decide +kernel)

lemma good_15_le_8 : Good [15] 17 8 :=
  good_split (n := 9) (m := 7) good_15_le_7 good_15_8_le_8

set_option maxRecDepth 100000 in
lemma good_15_9_le_8 : Good [15, 9] 8 8 :=
  good_of_check (k := 22) (code :=
    0x8001000081200000824000008320000084000800864000008720000088001000892000008a4000008e4000008f2000009240000093200000964000009e4000009f200000aa400000ae400000be400000fe400000ff2000)
    (by decide +kernel)

lemma good_15_le_9 : Good [15] 17 9 :=
  good_split (n := 8) (m := 8) good_15_le_8 (good_15_9_le_8.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_15_10_le_7 : Good [15, 10] 7 7 :=
  good_of_check (k := 15) (code :=
    0x40008000412000004240000043200000440008004640000047200000492000004a4000004e4000004f200000564000005e4000007e4000007f2000)
    (by decide +kernel)

lemma good_15_le_10 : Good [15] 17 10 :=
  good_split (n := 7) (m := 9) good_15_le_9 (good_15_10_le_7.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_15_11_le_6 : Good [15, 11] 6 6 :=
  good_of_check (k := 11) (code :=
    0x200040002120000022400000232000002400080026400000272000002a4000002e4000003e4000003f2000)
    (by decide +kernel)

lemma good_15_le_11 : Good [15] 17 11 :=
  good_split (n := 6) (m := 10) good_15_le_10 (good_15_11_le_6.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_15_12_le_5 : Good [15, 12] 5 5 :=
  good_of_check (k := 7) (code :=
    0x10002000112000001240000013200000164000001e4000001f2000)
    (by decide +kernel)

lemma good_15_le_12 : Good [15] 17 12 :=
  good_split (n := 5) (m := 11) good_15_le_11 (good_15_12_le_5.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_15_13_le_4 : Good [15, 13] 4 4 :=
  good_of_check (k := 5) (code :=
    0x8001000092000000a4000000e4000000f2000)
    (by decide +kernel)

lemma good_15_le_13 : Good [15] 17 13 :=
  good_split (n := 4) (m := 12) good_15_le_12 (good_15_13_le_4.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_15_14_le_3 : Good [15, 14] 3 3 :=
  good_of_check (k := 3) (code :=
    0x400080006400000072000)
    (by decide +kernel)

lemma good_15_le_14 : Good [15] 17 14 :=
  good_split (n := 3) (m := 13) good_15_le_13 (good_15_14_le_3.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_15_15_le_2 : Good [15, 15] 2 2 :=
  good_of_check (k := 2) (code :=
    0x2400000032000)
    (by decide +kernel)

lemma good_15_le_15 : Good [15] 17 15 :=
  good_split (n := 2) (m := 14) good_15_le_14 (good_15_15_le_2.mono (by norm_num))

lemma good_le_15 : Good [] 32 15 :=
  good_split (n := 17) (m := 14) good_le_14 good_15_le_15

set_option maxRecDepth 100000 in
lemma good_16_le_6 : Good [16] 16 6 :=
  good_of_check (k := 136) (code :=
    0x4110000041300000415000004170000041f000004210000042300000425000004270000042b0000042f0000043f0000044500000447000004490000044b0000044f00000455000004570000045f0000047f0000049300000495000004970000049f000004ab000004af000004bf000004ff00000555000005570000055f0000057f000005ff000007ff000008430000084500000847000008490000084b0000084f00000855000008570000085f0000087f000008890000088b0000088f0000089300000895000008970000089f000008ab000008af000008bf000008ff00000925000009270000092b0000092f0000093f00000955000009570000095f0000097f000009ff00000aab00000aaf00000abf00000aff00000bff00000fff000011110000111300001115000011170000111f00001125000011270000112b0000112f0000113f00001155000011570000115f0000117f000011ff000012490000124b0000124f00001255000012570000125f0000127f000012ab000012af000012bf000012ff000013ff00001555000015570000155f0000157f000015ff000017ff00001fff0000249300002495000024970000249f000024ab000024af000024bf000024ff00002555000025570000255f0000257f000025ff000027ff00002aab00002aaf00002abf00002aff00002bff00002fff00003fff000055544000555c4000557c400055fc400057fc40005ffc40007ffc4000fff86000fff8e000)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_16_7_le_7 : Good [16, 7] 9 7 :=
  good_of_check (k := 28) (code :=
    0x20500000207000002090000020b0000020f000002110000021300000215000002170000021f0000022300000225000002270000022b0000022f0000023f000002490000024b0000024f00000255000002570000025f0000027f000002ab000002af000002bf000002ff000003ff0000)
    (by decide +kernel)

lemma good_16_le_7 : Good [16] 16 7 :=
  good_split (n := 9) (m := 6) good_16_le_6 good_16_7_le_7

set_option maxRecDepth 100000 in
lemma good_16_8_le_8 : Good [16, 8] 8 8 :=
  good_of_check (k := 22) (code :=
    0x101000001030000010500000107000001090000010b0000010f000001110000011300000115000001170000011f00000125000001270000012b0000012f0000013f00000155000001570000015f0000017f000001ff0000)
    (by decide +kernel)

lemma good_16_le_8 : Good [16] 16 8 :=
  good_split (n := 8) (m := 7) good_16_le_7 good_16_8_le_8

set_option maxRecDepth 100000 in
lemma good_16_9_le_7 : Good [16, 9] 7 7 :=
  good_of_check (k := 15) (code :=
    0x81000000830000008500000087000000890000008b0000008f0000009300000095000000970000009f000000ab000000af000000bf000000ff0000)
    (by decide +kernel)

lemma good_16_le_9 : Good [16] 16 9 :=
  good_split (n := 7) (m := 8) good_16_le_8 (good_16_9_le_7.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_16_10_le_6 : Good [16, 10] 6 6 :=
  good_of_check (k := 11) (code :=
    0x41000000430000004500000047000000490000004b0000004f00000055000000570000005f0000007f0000)
    (by decide +kernel)

lemma good_16_le_10 : Good [16] 16 10 :=
  good_split (n := 6) (m := 9) good_16_le_9 (good_16_10_le_6.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_16_11_le_5 : Good [16, 11] 5 5 :=
  good_of_check (k := 7) (code :=
    0x210000002300000025000000270000002b0000002f0000003f0000)
    (by decide +kernel)

lemma good_16_le_11 : Good [16] 16 11 :=
  good_split (n := 5) (m := 10) good_16_le_10 (good_16_11_le_5.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_16_12_le_4 : Good [16, 12] 4 4 :=
  good_of_check (k := 5) (code :=
    0x110000001300000015000000170000001f0000)
    (by decide +kernel)

lemma good_16_le_12 : Good [16] 16 12 :=
  good_split (n := 4) (m := 11) good_16_le_11 (good_16_12_le_4.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_16_13_le_3 : Good [16, 13] 3 3 :=
  good_of_check (k := 3) (code :=
    0x90000000b0000000f0000)
    (by decide +kernel)

lemma good_16_le_13 : Good [16] 16 13 :=
  good_split (n := 3) (m := 12) good_16_le_12 (good_16_13_le_3.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_16_14_le_2 : Good [16, 14] 2 2 :=
  good_of_check (k := 2) (code :=
    0x5000000070000)
    (by decide +kernel)

lemma good_16_le_14 : Good [16] 16 14 :=
  good_split (n := 2) (m := 13) good_16_le_13 (good_16_14_le_2.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_16_15_le_1 : Good [16, 15] 1 1 :=
  good_of_check (k := 1) (code :=
    0x30000)
    (by decide +kernel)

lemma good_16_le_15 : Good [16] 16 15 :=
  good_split (n := 1) (m := 14) good_16_le_14 (good_16_15_le_1.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_16_16_le_0 : Good [16, 16] 0 0 :=
  good_of_check (k := 1) (code :=
    0x10000)
    (by decide +kernel)

lemma good_16_le_16 : Good [16] 16 16 :=
  good_split (n := 0) (m := 15) good_16_le_15 (good_16_16_le_0.mono (by norm_num))

lemma good_le_16 : Good [] 32 16 :=
  good_split (n := 16) (m := 15) good_le_15 good_16_le_16

set_option maxRecDepth 100000 in
lemma good_17_le_8 : Good [17] 15 8 :=
  good_of_check (k := 146) (code :=
    0x102000001060000010a0000010e00000112000001160000011e000001260000012a0000012e0000013e000001560000015e0000017e000001fe000002060000020a0000020e00000212000002160000021e00000222000002260000022a0000022e0000023e0000024a0000024e000002560000025e0000027e000002aa000002ae000002be000002fe000003fe00000412000004160000041e00000422000004260000042a0000042e0000043e000004460000044a0000044e000004560000045e0000047e00000492000004960000049e000004aa000004ae000004be000004fe000005560000055e0000057e000005fe000007fe00000842000008460000084a0000084e000008560000085e0000087e0000088a0000088e00000892000008960000089e000008aa000008ae000008be000008fe000009260000092a0000092e0000093e000009560000095e0000097e000009fe00000aaa00000aae00000abe00000afe00000bfe00000ffe00001112000011160000111e000011260000112a0000112e0000113e000011560000115e0000117e000011fe0000124a0000124e000012560000125e0000127e000012aa000012ae000012be000012fe000013fe000015560000155e0000157e000015fe000017fe00001ffe00002492000024960000249e000024aa000024ae000024be000024fe000025560000255e0000257e000025fe000027fe00002aaa00002aae00002abe00002afe00002bfe00002ffe00003ffe0000555840005578400055f8400057f840005ff840007ff84000fff06000fff0e000)
    (by decide +kernel)

set_option maxRecDepth 100000 in
lemma good_17_9_le_6 : Good [17, 9] 6 6 :=
  good_of_check (k := 11) (code :=
    0x82000000860000008a0000008e00000092000000960000009e000000aa000000ae000000be000000fe0000)
    (by decide +kernel)

lemma good_17_le_9 : Good [17] 15 9 :=
  good_split (n := 6) (m := 8) good_17_le_8 (good_17_9_le_6.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_17_10_le_5 : Good [17, 10] 5 5 :=
  good_of_check (k := 7) (code :=
    0x42000000460000004a0000004e000000560000005e0000007e0000)
    (by decide +kernel)

lemma good_17_le_10 : Good [17] 15 10 :=
  good_split (n := 5) (m := 9) good_17_le_9 (good_17_10_le_5.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_17_11_le_4 : Good [17, 11] 4 4 :=
  good_of_check (k := 5) (code :=
    0x22000000260000002a0000002e0000003e0000)
    (by decide +kernel)

lemma good_17_le_11 : Good [17] 15 11 :=
  good_split (n := 4) (m := 10) good_17_le_10 (good_17_11_le_4.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_17_12_le_3 : Good [17, 12] 3 3 :=
  good_of_check (k := 3) (code :=
    0x12000000160000001e0000)
    (by decide +kernel)

lemma good_17_le_12 : Good [17] 15 12 :=
  good_split (n := 3) (m := 11) good_17_le_11 (good_17_12_le_3.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_17_13_le_2 : Good [17, 13] 2 2 :=
  good_of_check (k := 2) (code :=
    0xa0000000e0000)
    (by decide +kernel)

lemma good_17_le_13 : Good [17] 15 13 :=
  good_split (n := 2) (m := 12) good_17_le_12 (good_17_13_le_2.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_17_14_le_1 : Good [17, 14] 1 1 :=
  good_of_check (k := 1) (code :=
    0x60000)
    (by decide +kernel)

lemma good_17_le_14 : Good [17] 15 14 :=
  good_split (n := 1) (m := 13) good_17_le_13 (good_17_14_le_1.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_17_15_le_0 : Good [17, 15] 0 0 :=
  good_of_check (k := 1) (code :=
    0x20000)
    (by decide +kernel)

lemma good_17_le_15 : Good [17] 15 15 :=
  good_split (n := 0) (m := 14) good_17_le_14 (good_17_15_le_0.mono (by norm_num))

lemma good_le_17 : Good [] 32 17 :=
  good_split (n := 15) (m := 16) good_le_16 (good_17_le_15.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_18_le_14 : Good [18] 14 14 :=
  good_of_check (k := 135) (code :=
    0x40000000c000000140000001c000000240000002c0000003c000000440000004c000000540000005c0000007c000000840000008c000000940000009c000000ac000000bc000000fc000001040000010c000001140000011c000001240000012c0000013c000001540000015c0000017c000001fc000002040000020c000002140000021c000002240000022c0000023c0000024c000002540000025c0000027c000002ac000002bc000002fc000003fc000004140000041c000004240000042c0000043c000004440000044c000004540000045c0000047c000004940000049c000004ac000004bc000004fc000005540000055c0000057c000005fc000007fc000008440000084c000008540000085c0000087c0000088c000008940000089c000008ac000008bc000008fc000009240000092c0000093c000009540000095c0000097c000009fc00000aac00000abc00000afc00000bfc00000ffc000011140000111c000011240000112c0000113c000011540000115c0000117c000011fc0000124c000012540000125c0000127c000012ac000012bc000012fc000013fc000015540000155c0000157c000015fc000017fc00001ffc000024940000249c000024ac000024bc000024fc000025540000255c0000257c000025fc000027fc00002aac00002abc00002afc00002bfc00002ffc00003ffc0000555040005570400055f0400057f040005ff040007ff04000ffe06000ffe0e000)
    (by decide +kernel)

lemma good_le_18 : Good [] 32 18 :=
  good_split (n := 14) (m := 17) good_le_17 (good_18_le_14.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_19_le_13 : Good [19] 13 13 :=
  good_of_check (k := 101) (code :=
    0x80000001800000028000000380000004800000058000000780000008800000098000000a8000000b8000000f8000001080000011800000128000001380000015800000178000001f800000208000002180000022800000238000002480000025800000278000002a8000002b8000002f8000003f800000418000004280000043800000448000004580000047800000498000004a8000004b8000004f80000055800000578000005f8000007f80000084800000858000008780000088800000898000008a8000008b8000008f800000928000009380000095800000978000009f800000aa800000ab800000af800000bf800000ff80000111800001128000011380000115800001178000011f8000012480000125800001278000012a8000012b8000012f8000013f80000155800001578000015f8000017f800001ff800002498000024a8000024b8000024f80000255800002578000025f8000027f800002aa800002ab800002af800002bf800002ff800003ff800005560400055e0400057e040005fe040007fe04000ffc06000ffc0e000)
    (by decide +kernel)

lemma good_le_19 : Good [] 32 19 :=
  good_split (n := 13) (m := 18) good_le_18 (good_19_le_13.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_20_le_12 : Good [20] 12 12 :=
  good_of_check (k := 77) (code :=
    0x1000000030000000500000007000000090000000b0000000f000000110000001300000015000000170000001f000000210000002300000025000000270000002b0000002f0000003f00000041000000430000004500000047000000490000004b0000004f00000055000000570000005f0000007f0000008500000087000000890000008b0000008f0000009300000095000000970000009f000000ab000000af000000bf000000ff000001110000011300000115000001170000011f00000125000001270000012b0000012f0000013f00000155000001570000015f0000017f000001ff000002490000024b0000024f00000255000002570000025f0000027f000002ab000002af000002bf000002ff000003ff000005540400055c0400057c040005fc040007fc04000ff806000ff80e000)
    (by decide +kernel)

lemma good_le_20 : Good [] 32 20 :=
  good_split (n := 12) (m := 19) good_le_19 (good_20_le_12.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_21_le_11 : Good [21] 11 11 :=
  good_of_check (k := 56) (code :=
    0x2000000060000000a0000000e00000012000000160000001e00000022000000260000002a0000002e0000003e00000042000000460000004a0000004e000000560000005e0000007e000000860000008a0000008e00000092000000960000009e000000aa000000ae000000be000000fe00000112000001160000011e000001260000012a0000012e0000013e000001560000015e0000017e000001fe0000024a0000024e000002560000025e0000027e000002aa000002ae000002be000002fe000003fe0000055804000578040005f8040007f804000ff006000ff00e000)
    (by decide +kernel)

lemma good_le_21 : Good [] 32 21 :=
  good_split (n := 11) (m := 20) good_le_20 (good_21_le_11.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_22_le_10 : Good [22] 10 10 :=
  good_of_check (k := 42) (code :=
    0x40000000c000000140000001c000000240000002c0000003c000000440000004c000000540000005c0000007c000000840000008c000000940000009c000000ac000000bc000000fc000001140000011c000001240000012c0000013c000001540000015c0000017c000001fc0000024c000002540000025c0000027c000002ac000002bc000002fc000003fc0000055004000570040005f0040007f004000fe006000fe00e000)
    (by decide +kernel)

lemma good_le_22 : Good [] 32 22 :=
  good_split (n := 10) (m := 21) good_le_21 (good_22_le_10.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_23_le_9 : Good [23] 9 9 :=
  good_of_check (k := 30) (code :=
    0x80000001800000028000000380000004800000058000000780000008800000098000000a8000000b8000000f80000011800000128000001380000015800000178000001f8000002480000025800000278000002a8000002b8000002f8000003f800000560040005e0040007e004000fc006000fc00e000)
    (by decide +kernel)

lemma good_le_23 : Good [] 32 23 :=
  good_split (n := 9) (m := 22) good_le_22 (good_23_le_9.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_24_le_8 : Good [24] 8 8 :=
  good_of_check (k := 22) (code :=
    0x1000000030000000500000007000000090000000b0000000f000000110000001300000015000000170000001f00000025000000270000002b0000002f0000003f000000540040005c0040007c004000f8006000f800e000)
    (by decide +kernel)

lemma good_le_24 : Good [] 32 24 :=
  good_split (n := 8) (m := 23) good_le_23 (good_24_le_8.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_25_le_7 : Good [25] 7 7 :=
  good_of_check (k := 15) (code :=
    0x2000000060000000a0000000e00000012000000160000001e000000260000002a0000002e0000003e0000005800400078004000f0006000f000e000)
    (by decide +kernel)

lemma good_le_25 : Good [] 32 25 :=
  good_split (n := 7) (m := 24) good_le_24 (good_25_le_7.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_26_le_6 : Good [26] 6 6 :=
  good_of_check (k := 11) (code :=
    0x40000000c000000140000001c000000240000002c0000003c0000005000400070004000e0006000e000e000)
    (by decide +kernel)

lemma good_le_26 : Good [] 32 26 :=
  good_split (n := 6) (m := 25) good_le_25 (good_26_le_6.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_27_le_5 : Good [27] 5 5 :=
  good_of_check (k := 7) (code :=
    0x800000018000000280000003800000060004000c0006000c000e000)
    (by decide +kernel)

lemma good_le_27 : Good [] 32 27 :=
  good_split (n := 5) (m := 26) good_le_26 (good_27_le_5.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_28_le_4 : Good [28] 4 4 :=
  good_of_check (k := 5) (code :=
    0x100000003000000040004000800060008000e000)
    (by decide +kernel)

lemma good_le_28 : Good [] 32 28 :=
  good_split (n := 4) (m := 27) good_le_27 (good_28_le_4.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_29_le_3 : Good [29] 3 3 :=
  good_of_check (k := 3) (code :=
    0x20000000000060000000e000)
    (by decide +kernel)

lemma good_le_29 : Good [] 32 29 :=
  good_split (n := 3) (m := 28) good_le_28 (good_29_le_3.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_30_le_2 : Good [30] 2 2 :=
  good_of_check (k := 2) (code :=
    0x40000000a000)
    (by decide +kernel)

lemma good_le_30 : Good [] 32 30 :=
  good_split (n := 2) (m := 29) good_le_29 (good_30_le_2.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_31_le_1 : Good [31] 1 1 :=
  good_of_check (k := 1) (code :=
    0x2000)
    (by decide +kernel)

lemma good_le_31 : Good [] 32 31 :=
  good_split (n := 1) (m := 30) good_le_30 (good_31_le_1.mono (by norm_num))

set_option maxRecDepth 100000 in
lemma good_32_le_0 : Good [32] 0 0 :=
  good_of_check (k := 1) (code :=
    0x0)
    (by decide +kernel)

lemma good_le_32 : Good [] 32 32 :=
  good_split (n := 0) (m := 31) good_le_31 (good_32_le_0.mono (by norm_num))

lemma T_CPET : IsCPET T := by
  intro l
  have hl : l.parts.sum = 32 := l.parts_sum.trans (Fintype.card_fin 32)
  have hsum : (l.parts.sort (· ≥ ·)).sum = 32 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq]; exact hl
  obtain ⟨c, hc⟩ := good_le_32 (l.parts.sort (· ≥ ·)) hsum (fun x hx => by
    rw [Multiset.mem_sort] at hx
    exact ⟨l.parts_pos hx, hl ▸ Multiset.le_sum_of_mem hx⟩) (Multiset.pairwise_sort _ _)
  refine ⟨cutPartition c, ?_, ?_⟩
  · intro B hB
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hB
    exact block_connected c r (by simpa [tops] using hr)
  · rw [cutPartition_type, hc, List.nil_append, Multiset.sort_eq]

/-- The first question of Problem 4.6 also has a negative answer: the only vertex of degree `4` of `T`
is `12`, and `13` is its only neighbour that is a leaf. -/
theorem not_twoLeavesStatement : ¬ TwoLeavesStatement := by
  intro h
  obtain ⟨v, hv, h2⟩ := h (Fin 32) T T_isTree T_CPET T_maxDegree
  have key : ∀ v : Fin 32, T.degree v = 4 →
      (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card = 1 := by decide +kernel
  have h1 := key v hv
  have h3 : (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card = 1 := by convert h1
  omega

/-- The answer to Problem 4.8 is negative: `T` is a CPET tree with maximum degree `4` and `32`
vertices. -/
theorem solution : ¬ Statement := by
  intro h
  have := h (Fin 32) T T_isTree T_CPET T_maxDegree
  rw [Fintype.card_fin] at this
  exact absurd this (by decide)

end Swarm
