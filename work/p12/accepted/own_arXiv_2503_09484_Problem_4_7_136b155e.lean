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

/-- A spider is a tree with exactly one vertex of degree at least `3`. -/
def IsSpider {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsTree ∧ ∃! v, 3 ≤ G.degree v

/-- Problem 4.7 of E. Y. H. Li, "A quantitative way to e-positivity of trees" (arXiv:2503.09484),
as an assertion: every tree that is not a spider, has maximum degree `4` and has a connected
partition of every type (CPET) has a prime number of vertices. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → IsCPET T → T.maxDegree = 4 → ¬ IsSpider T → (Fintype.card V).Prime

/-! ### The tree

Vertices `0, ..., 12` form a path, `13` and `14` are leaves at `12`, `15` is adjacent to `12`,
`16` is a leaf at `15`, and `15, 17, 18, ..., 24` is a path. -/

/-- The parent of a vertex, the tree being rooted at `0`. -/
def par (v : ℕ) : ℕ :=
  if v = 14 ∨ v = 15 then 12 else if v = 16 ∨ v = 17 then 15 else v - 1

lemma par_lt {v : ℕ} (h : v ≠ 0) : par v < v := by unfold par; split_ifs <;> omega

/-- The tree on `25` vertices. -/
def T : SimpleGraph (Fin 25) := SimpleGraph.fromRel fun u v => par u = v

instance : DecidableRel T.Adj := fun u v => by unfold T; simp only [SimpleGraph.fromRel_adj]; infer_instance

lemma adj_par {u v : Fin 25} (h : u.1 ≠ 0) (hv : par u = v) : T.Adj u v := by
  rw [T, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, Or.inl hv⟩
  have := par_lt h
  rw [hv, e] at this; exact lt_irrefl _ this

lemma T_connected : T.Connected := by
  have h : ∀ n (hn : n < 25), T.Reachable ⟨n, hn⟩ 0 := by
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
  have h2 : ∑ v, T.degree v = 48 := by decide +kernel
  rw [Fintype.card_fin]; omega

lemma T_maxDegree : T.maxDegree = 4 := by
  apply le_antisymm
  · exact T.maxDegree_le_of_forall_degree_le 4 (by decide +kernel)
  · have h : T.degree 12 = 4 := by decide +kernel
    exact h ▸ T.degree_le_maxDegree 12

lemma T_not_spider : ¬ IsSpider T := by
  rintro ⟨-, v, -, h⟩
  have h1 := h 12 (by decide +kernel)
  have h2 := h 15 (by decide +kernel)
  exact absurd (h1.trans h2.symm) (by decide)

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
def comp (c : ℕ) (v : Fin 25) : Fin 25 := ⟨top c 25 v, (top_le _ _ _).trans_lt v.2⟩

lemma comp_step (c : ℕ) (v : Fin 25) : comp c v = v ∨
    ∃ w : Fin 25, w < v ∧ T.Adj v w ∧ comp c w = comp c v := by
  by_cases h : v.1 = 0 ∨ c.testBit v = true
  · left; apply Fin.ext; change top c 25 v = v; rw [top, ite_eq_left h]
  · right
    have h0 : v.1 ≠ 0 := by tauto
    have hp := par_lt h0
    refine ⟨⟨par v, hp.trans v.2⟩, hp, adj_par h0 rfl, ?_⟩
    apply Fin.ext
    change top c 25 (par v) = top c 25 v
    conv_rhs => rw [top, ite_eq_right h]
    exact top_fuel c 24 _ (by omega)

/-- The component with top vertex `r`. -/
def block (c : ℕ) (r : Fin 25) : Finset (Fin 25) := univ.filter fun v => comp c v = r

lemma comp_idem (c : ℕ) (v : Fin 25) : comp c (comp c v) = comp c v := by
  obtain ⟨n, hn⟩ := v
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases comp_step c ⟨n, hn⟩ with h | ⟨w, hw, -, hc⟩
    · rw [h, h]
    · rw [← hc]; exact ih w.1 hw w.2

lemma block_connected (c : ℕ) (r : Fin 25) (hr : comp c r = r) :
    (T.induce (block c r : Set (Fin 25))).Connected := by
  have hmem : ∀ v, v ∈ (block c r : Set (Fin 25)) ↔ comp c v = r := by simp [block]
  have h : ∀ n (hn : n < 25) (hv : (⟨n, hn⟩ : Fin 25) ∈ (block c r : Set (Fin 25))),
      (T.induce (block c r : Set (Fin 25))).Reachable ⟨⟨n, hn⟩, hv⟩ ⟨r, (hmem r).2 hr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hv
      have hv' := (hmem _).1 hv
      rcases comp_step c ⟨n, hn⟩ with h | ⟨w, hw, ha, hc⟩
      · have : (⟨n, hn⟩ : Fin 25) = r := h.symm.trans hv'
        subst this; exact SimpleGraph.Reachable.refl _
      · have hwm : w ∈ (block c r : Set (Fin 25)) := (hmem w).2 (hc.trans hv')
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih w.1 hw w.2 hwm)
        exact ha
  have : Nonempty (block c r : Set (Fin 25)) := ⟨⟨r, (hmem r).2 hr⟩⟩
  exact ⟨fun u v => (h u.1.1 u.1.2 u.2).trans (h v.1.1 v.1.2 v.2).symm⟩

/-- The top vertices. -/
def tops (c : ℕ) : Finset (Fin 25) := univ.filter fun r => comp c r = r

/-- The connected partition obtained by cutting the edges in `c`. -/
def cutPartition (c : ℕ) : Finpartition (univ : Finset (Fin 25)) where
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
  let t := (List.range 25).map (top c 25)
  srt (((List.range 25).filter fun r => top c 25 r == r).map fun r => t.count r)

lemma cutPartition_type (c : ℕ) :
    (cutPartition c).parts.val.map Finset.card = (typeOf c : Multiset ℕ) := by
  have h1 : (cutPartition c).parts.val = (tops c).val.map (block c) :=
    Finset.image_val_of_injOn (block_inj c)
  have hr : List.range 25 = (List.finRange 25).map Fin.val := by simp
  have h2 : (tops c).val = (((List.finRange 25).filter fun r => comp c r = r : List (Fin 25)) :
      Multiset (Fin 25)) := rfl
  rw [h1, h2, Multiset.map_map, Multiset.map_coe, Multiset.coe_eq_coe]
  refine List.Perm.trans (List.Perm.of_eq ?_) (srt_perm _).symm
  rw [hr, List.filter_map, List.map_map]
  have h3 : (List.finRange 25).filter ((fun r => top c 25 r == r) ∘ Fin.val) =
      (List.finRange 25).filter fun r => comp c r = r := by
    apply List.filter_congr
    intro r _
    rw [Bool.eq_iff_iff]
    simp [comp, Fin.ext_iff]
  rw [h3]
  apply List.map_congr_left
  intro r _
  have h4 : (block c r).card = ((List.finRange 25).filter fun v => comp c v = r).length := rfl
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

set_option maxRecDepth 100000 in
/-- One set of cut edges for each of the `1958` partitions of `25`, in the order of `allParts`. -/
def certs : List ℕ := [
  33554430, 16777214, 12582910, 11534334, 11272190, 11206654, 11190270, 11188222, 11187710,
  11187582, 11187550, 11187542, 11187540, 8388606, 6291454, 5767166, 5636094, 5619710, 5617662,
  5617150, 5617022, 5616990, 5616982, 5616980, 11179348, 5242878, 4980734, 4915198, 4898814,
  4896766, 4896254, 4896126, 4896094, 4896086, 4896084, 4849662, 4833278, 4831230, 4830718,
  4830590, 4830558, 4830550, 4830548, 4887892, 4825086, 4823038, 4822526, 4822398, 4822366,
  4822358, 4822356, 4822014, 4821758, 4821694, 4821678, 4821674, 4887124, 4821630, 4821598,
  4821590, 4821588, 4821582, 4821578, 4887112, 4821576, 4194302, 3145726, 2883582, 2818046,
  2801662, 2799614, 2799102, 2798974, 2798942, 2798934, 2798932, 2621438, 2490366, 2473982,
  2471934, 2471422, 2471294, 2471262, 2471254, 2471252, 2790740, 2424830, 2408446, 2406398,
  2405886, 2405758, 2405726, 2405718, 2405716, 2400254, 2398206, 2397694, 2397566, 2397534,
  2397526, 2397524, 2397182, 2396926, 2396862, 2396846, 2396842, 2396798, 2396766, 2396758,
  2396756, 2396750, 2396746, 2396744, 2359294, 2293758, 2277374, 2275326, 2274814, 2274686,
  2274654, 2274646, 2274644, 2260990, 2258942, 2258430, 2258302, 2258270, 2258262, 2258260,
  2266452, 2257918, 2257662, 2257598, 2257582, 2257578, 2265770, 2257534, 2257502, 2257494,
  2257492, 2265684, 2257486, 2257482, 2265674, 2257480, 2265672, 2244606, 2242558, 2242046,
  2241918, 2241886, 2241878, 2241876, 2241534, 2241278, 2241214, 2241198, 2241194, 2263380,
  2241150, 2241118, 2241110, 2241108, 2241102, 2241098, 2263332, 2241096, 2241022, 2240894,
  2240862, 2240854, 2240852, 2240830, 2240814, 2240810, 2263188, 2240806, 2240804, 2394248,
  2240798, 2240790, 2240788, 2240786, 2263176, 2240784, 2097150, 1572862, 1441790, 1425406,
  1423358, 1422846, 1422718, 1422686, 1422678, 1422676, 11146580, 1310718, 1245182, 1228798,
  1226750, 1226238, 1226110, 1226078, 1226070, 1226068, 1212414, 1210366, 1209854, 1209726,
  1209694, 1209686, 1209684, 1217876, 1209342, 1209086, 1209022, 1209006, 1209002, 1217194,
  1208958, 1208926, 1208918, 1208916, 1217108, 1208910, 1208906, 1217098, 1208904, 1217096,
  1179646, 1163262, 1161214, 1160702, 1160574, 1160542, 1160534, 1160532, 2757972, 1155070,
  1153022, 1152510, 1152382, 1152350, 1152342, 1152340, 1151998, 1151742, 1151678, 1151662,
  1151658, 1214804, 1151614, 1151582, 1151574, 1151572, 1151566, 1151562, 1214756, 1151560,
  1150974, 1149950, 1149694, 1149630, 1149614, 1149610, 2233684, 1149438, 1149310, 1149278,
  1149270, 1149268, 1149246, 1149230, 1149226, 1214612, 1149222, 1149220, 2232904, 1149182,
  1149118, 1149102, 1149098, 2232660, 1149086, 1149078, 1149076, 1149074, 1214600, 1149070,
  1149066, 2232596, 1149064, 2232592, 1114110, 1097726, 1095678, 1095166, 1095038, 1095006,
  1094998, 1094996, 1089534, 1087486, 1086974, 1086846, 1086814, 1086806, 1086804, 1086462,
  1086206, 1086142, 1086126, 1086122, 1086078, 1086046, 1086038, 1086036, 1086030, 1086026,
  1086024, 1085438, 1084414, 1084158, 1084094, 1084078, 1084074, 1083902, 1083774, 1083742,
  1083734, 1083732, 1083710, 1083694, 1083690, 1083686, 1083684, 1083646, 1083582, 1083566,
  1083562, 1083550, 1083542, 1083540, 1083538, 1083534, 1083530, 1083528, 1083390, 1082878,
  1082750, 1082718, 1082710, 1082708, 1082622, 1082558, 1082542, 1082538, 1082526, 1082518,
  1082516, 1082514, 1082494, 1082462, 1082454, 1082452, 1082446, 1082442, 1082440, 1082438,
  1082436, 1082430, 1082414, 1082410, 1082406, 1082404, 1082402, 1082400, 1048574, 786430, 720894,
  704510, 702462, 701950, 701822, 701790, 701782, 701780, 655358, 638974, 636926, 636414, 636286,
  636254, 636246, 636244, 693588, 630782, 628734, 628222, 628094, 628062, 628054, 628052, 627710,
  627454, 627390, 627374, 627370, 692820, 627326, 627294, 627286, 627284, 627278, 627274, 692808,
  627272, 589822, 573438, 571390, 570878, 570750, 570718, 570710, 570708, 565246, 563198, 562686,
  562558, 562526, 562518, 562516, 562174, 561918, 561854, 561838, 561834, 561790, 561758, 561750,
  561748, 561742, 561738, 561736, 561150, 560126, 559870, 559806, 559790, 559786, 559614, 559486,
  559454, 559446, 559444, 559422, 559406, 559402, 559398, 559396, 559358, 559294, 559278, 559274,
  559262, 559254, 559252, 559250, 559246, 559242, 559240, 557054, 555006, 554494, 554366, 554334,
  554326, 554324, 660820, 553982, 553726, 553662, 553646, 553642, 623956, 553598, 553566, 553558,
  553556, 660052, 553550, 553546, 623764, 553544, 660040, 553470, 553342, 553310, 553302, 553300,
  558420, 553278, 553262, 553258, 558250, 553254, 553252, 558228, 558226, 553246, 553238, 553236,
  558164, 553234, 558154, 558152, 553232, 558148, 553214, 553150, 553134, 553130, 659626, 553118,
  553110, 553108, 659604, 553106, 623652, 1081928, 553102, 553098, 558122, 553096, 558116, 558114,
  553094, 553092, 659588, 623648, 558112, 540670, 538622, 538110, 537982, 537950, 537942, 537940,
  537598, 537342, 537278, 537262, 537258, 657748, 537214, 537182, 537174, 537172, 537166, 537162,
  657700, 537160, 537086, 536958, 536926, 536918, 536916, 536894, 536878, 536874, 557652, 536870,
  536868, 557640, 536862, 536854, 536852, 536850, 557604, 536848, 536830, 536766, 536750, 536746,
  657492, 536734, 536726, 536724, 536722, 657480, 536718, 536714, 557588, 536712, 557584, 536710,
  536708, 1081864, 536702, 536670, 536662, 536660, 536654, 536650, 657444, 536648, 536646, 536644,
  557576, 536642, 657440, 536640, 524286, 393214, 376830, 374782, 374270, 374142, 374110, 374102,
  374100, 11015508, 327678, 311294, 309246, 308734, 308606, 308574, 308566, 308564, 303102,
  301054, 300542, 300414, 300382, 300374, 300372, 300030, 299774, 299710, 299694, 299690, 299646,
  299614, 299606, 299604, 299598, 299594, 299592, 294910, 292862, 292350, 292222, 292190, 292182,
  292180, 2626900, 291838, 291582, 291518, 291502, 291498, 297642, 291454, 291422, 291414, 291412,
  297300, 291406, 291402, 297258, 291400, 297252, 291326, 291198, 291166, 291158, 291156, 2229588,
  291134, 291118, 291114, 297130, 291110, 291108, 297108, 297106, 291102, 291094, 291092, 2229332,
  291090, 297098, 297096, 291088, 2229316, 278526, 276478, 275966, 275838, 275806, 275798, 275796,
  275454, 275198, 275134, 275118, 275114, 296276, 275070, 275038, 275030, 275028, 275022, 275018,
  296084, 275016, 274942, 274814, 274782, 274774, 274772, 274750, 274734, 274730, 296020, 274726,
  274724, 296008, 274718, 274710, 274708, 274706, 296004, 274704, 274686, 274622, 274606, 274602,
  1081684, 274590, 274582, 274580, 274578, 295972, 274574, 274570, 1081620, 274568, 1081616,
  274566, 274564, 295968, 270334, 268286, 267774, 267646, 267614, 267606, 267604, 267262, 267006,
  266942, 266926, 266922, 266878, 266846, 266838, 266836, 266830, 266826, 266824, 266750, 266622,
  266590, 266582, 266580, 266558, 266542, 266538, 266534, 266532, 266526, 266518, 266516, 266514,
  266512, 266494, 266430, 266414, 266410, 266398, 266390, 266388, 266386, 266382, 266378, 266376,
  266374, 266372, 266366, 266334, 266326, 266324, 266318, 266314, 266312, 266310, 266308, 266306,
  266304, 266238, 265214, 264958, 264894, 264878, 264874, 264702, 264574, 264542, 264534, 264532,
  264510, 264494, 264490, 264486, 264484, 264446, 264382, 264366, 264362, 264350, 264342, 264340,
  264338, 264334, 264330, 264328, 264318, 264286, 264278, 264276, 264270, 264266, 264264, 264262,
  264260, 264258, 264254, 264238, 264234, 264230, 264228, 264226, 264224, 264222, 264214, 264212,
  264210, 264208, 262142, 196606, 180222, 178174, 177662, 177534, 177502, 177494, 177492, 163838,
  161790, 161278, 161150, 161118, 161110, 161108, 169300, 160766, 160510, 160446, 160430, 160426,
  168618, 160382, 160350, 160342, 160340, 168532, 160334, 160330, 168522, 160328, 168520, 147454,
  145406, 144894, 144766, 144734, 144726, 144724, 144382, 144126, 144062, 144046, 144042, 166228,
  143998, 143966, 143958, 143956, 143950, 143946, 166180, 143944, 143870, 143742, 143710, 143702,
  143700, 143678, 143662, 143658, 166036, 143654, 143652, 2228808, 143646, 143638, 143636, 143634,
  166024, 143632, 139262, 137214, 136702, 136574, 136542, 136534, 136532, 136190, 135934, 135870,
  135854, 135850, 135806, 135774, 135766, 135764, 135758, 135754, 135752, 135678, 135550, 135518,
  135510, 135508, 135486, 135470, 135466, 135462, 135460, 135454, 135446, 135444, 135442, 135440,
  135422, 135358, 135342, 135338, 135326, 135318, 135316, 135314, 135310, 135306, 135304, 135302,
  135300, 135166, 134142, 133886, 133822, 133806, 133802, 133630, 133502, 133470, 133462, 133460,
  133438, 133422, 133418, 133414, 133412, 133374, 133310, 133294, 133290, 133278, 133270, 133268,
  133266, 133262, 133258, 133256, 133246, 133214, 133206, 133204, 133198, 133194, 133192, 133190,
  133188, 133186, 133182, 133166, 133162, 133158, 133156, 133154, 133152, 133118, 132606, 132478,
  132446, 132438, 132436, 132350, 132286, 132270, 132266, 132254, 132246, 132244, 132242, 132222,
  132190, 132182, 132180, 132174, 132170, 132168, 132166, 132164, 132158, 132142, 132138, 132134,
  132132, 132130, 132128, 132126, 132118, 132116, 132114, 132112, 132110, 132106, 132104, 132094,
  131838, 131774, 131758, 131754, 131710, 131678, 131670, 131668, 131662, 131658, 131656, 131646,
  131630, 131626, 131622, 131620, 131618, 131614, 131606, 131604, 131602, 131600, 131598, 131594,
  131592, 131590, 131588, 131586, 131070, 114686, 112638, 112126, 111998, 111966, 111958, 111956,
  10491220, 106494, 104446, 103934, 103806, 103774, 103766, 103764, 103422, 103166, 103102,
  103086, 103082, 4719956, 103038, 103006, 102998, 102996, 102990, 102986, 4719764, 102984,
  102398, 101374, 101118, 101054, 101038, 101034, 2102612, 100862, 100734, 100702, 100694, 100692,
  100670, 100654, 100650, 2101844, 100646, 100644, 2101832, 100606, 100542, 100526, 100522,
  2101588, 100510, 100502, 100500, 100498, 2101540, 100494, 100490, 2101524, 100488, 2101520,
  100350, 99838, 99710, 99678, 99670, 99668, 99582, 99518, 99502, 99498, 1050964, 99486, 99478,
  99476, 99474, 1050916, 99454, 99422, 99414, 99412, 99406, 99402, 1050772, 99400, 99398, 99396,
  1050760, 99390, 99374, 99370, 1050708, 99366, 99364, 1050696, 99362, 1050692, 99360, 99326,
  99070, 99006, 98990, 98986, 525652, 98942, 98910, 98902, 98900, 98894, 98890, 525460, 98888,
  98878, 98862, 98858, 525396, 98854, 98852, 525384, 98850, 525380, 98846, 98838, 98836, 98834,
  525348, 98832, 525344, 98830, 98826, 525332, 98824, 525328, 98814, 98686, 98654, 98646, 98644,
  98622, 98606, 98602, 262740, 98598, 98596, 262728, 98590, 98582, 98580, 98578, 262692, 98576,
  98574, 98570, 262676, 98568, 262672, 98566, 98564, 262664, 98562, 262660, 98558, 98494, 98478,
  98474, 131412, 98462, 98454, 98452, 98450, 131364, 98446, 98442, 131348, 98440, 131344, 98438,
  98436, 131336, 98434, 131332, 98432, 131328, 98430, 98398, 98390, 98388, 98382, 98378, 5244932,
  98376, 98374, 98372, 2101256, 98370, 1050628, 98368, 262656, 65534, 49150, 47102, 46590, 46462,
  46430, 46422, 46420, 40958, 38910, 38398, 38270, 38238, 38230, 38228, 37886, 37630, 37566,
  37550, 37546, 37502, 37470, 37462, 37460, 37454, 37450, 37448, 36862, 35838, 35582, 35518,
  35502, 35498, 35326, 35198, 35166, 35158, 35156, 35134, 35118, 35114, 35110, 35108, 35070,
  35006, 34990, 34986, 34974, 34966, 34964, 34962, 34958, 34954, 34952, 34814, 34302, 34174,
  34142, 34134, 34132, 34046, 33982, 33966, 33962, 33950, 33942, 33940, 33938, 33918, 33886,
  33878, 33876, 33870, 33866, 33864, 33862, 33860, 33854, 33838, 33834, 33830, 33828, 33826,
  33824, 33790, 33534, 33470, 33454, 33450, 33406, 33374, 33366, 33364, 33358, 33354, 33352,
  33342, 33326, 33322, 33318, 33316, 33314, 33310, 33302, 33300, 33298, 33296, 33294, 33290,
  33288, 33278, 33150, 33118, 33110, 33108, 33086, 33070, 33066, 33062, 33060, 33054, 33046,
  33044, 33042, 33040, 33038, 33034, 33032, 33030, 33028, 33026, 33022, 32958, 32942, 32938,
  32926, 32918, 32916, 32914, 32910, 32906, 32904, 32902, 32900, 32898, 32896, 32894, 32862,
  32854, 32852, 32846, 32842, 32840, 32838, 32836, 32834, 32832, 32830, 32814, 32810, 32806,
  32804, 32802, 32800, 32766, 30718, 30206, 30078, 30046, 30038, 30036, 8394068, 29694, 29438,
  29374, 29358, 29354, 4197034, 29310, 29278, 29270, 29268, 4196692, 29262, 29258, 4196650, 29256,
  4196644, 29182, 29054, 29022, 29014, 29012, 2098516, 28990, 28974, 28970, 2098346, 28966, 28964,
  2098324, 2098322, 28958, 28950, 28948, 2098260, 28946, 2098250, 2098248, 28944, 2098244, 28926,
  28862, 28846, 28842, 1049258, 28830, 28822, 28820, 1049172, 28818, 1049162, 1049160, 28814,
  28810, 1049130, 28808, 1049124, 1049122, 28806, 28804, 1049108, 1049106, 1049104, 28798, 28766,
  28758, 28756, 524628, 28750, 28746, 524586, 28744, 524580, 28742, 28740, 524564, 524562, 524560,
  28738, 524554, 524552, 28736, 524548, 28734, 28718, 28714, 262314, 28710, 28708, 262292, 262290,
  28706, 262282, 262280, 28704, 262276, 262274, 262272, 28702, 28694, 28692, 131156, 28690,
  131146, 131144, 28688, 131140, 131138, 131136, 28686, 28682, 98324, 28680, 4196356, 98320,
  1049088, 28678, 28676, 32788, 32786, 32784, 28674, 8392706, 4196352, 16382, 14334, 13822, 13694,
  13662, 13654, 13652, 13310, 13054, 12990, 12974, 12970, 4195668, 12926, 12894, 12886, 12884,
  12878, 12874, 4195476, 12872, 12798, 12670, 12638, 12630, 12628, 12606, 12590, 12586, 2097748,
  12582, 12580, 2097736, 12574, 12566, 12564, 12562, 2097700, 12560, 12542, 12478, 12462, 12458,
  1048916, 12446, 12438, 12436, 12434, 1048868, 12430, 12426, 1048852, 12424, 1048848, 12422,
  12420, 1048840, 12414, 12382, 12374, 12372, 12366, 12362, 524436, 12360, 12358, 12356, 524424,
  12354, 524420, 12352, 12350, 12334, 12330, 262228, 12326, 12324, 262216, 12322, 262212, 12320,
  262208, 12318, 12310, 12308, 12306, 131108, 12304, 131104, 12302, 12298, 8390660, 12296,
  2097664, 12294, 12292, 32776, 12290, 8390656, 12288, 8190, 6142, 5630, 5502, 5470, 5462, 5460,
  5118, 4862, 4798, 4782, 4778, 4734, 4702, 4694, 4692, 4686, 4682, 4680, 4606, 4478, 4446, 4438,
  4436, 4414, 4398, 4394, 4390, 4388, 4382, 4374, 4372, 4370, 4368, 4350, 4286, 4270, 4266, 4254,
  4246, 4244, 4242, 4238, 4234, 4232, 4230, 4228, 4222, 4190, 4182, 4180, 4174, 4170, 4168, 4166,
  4164, 4162, 4160, 4158, 4142, 4138, 4134, 4132, 4130, 4128, 4126, 4118, 4116, 4114, 4112, 4110,
  4106, 4104, 4102, 4100, 4098, 4096, 4094, 3070, 2814, 2750, 2734, 2730, 2558, 2430, 2398, 2390,
  2388, 2366, 2350, 2346, 2342, 2340, 2302, 2238, 2222, 2218, 2206, 2198, 2196, 2194, 2190, 2186,
  2184, 2174, 2142, 2134, 2132, 2126, 2122, 2120, 2118, 2116, 2114, 2110, 2094, 2090, 2086, 2084,
  2082, 2080, 2078, 2070, 2068, 2066, 2064, 2062, 2058, 2056, 2054, 2052, 2050, 2048, 2046, 1534,
  1406, 1374, 1366, 1364, 1278, 1214, 1198, 1194, 1182, 1174, 1172, 1170, 1150, 1118, 1110, 1108,
  1102, 1098, 1096, 1094, 1092, 1086, 1070, 1066, 1062, 1060, 1058, 1056, 1054, 1046, 1044, 1042,
  1040, 1038, 1034, 1032, 1030, 1028, 1026, 1024, 1022, 766, 702, 686, 682, 638, 606, 598, 596,
  590, 586, 584, 574, 558, 554, 550, 548, 546, 542, 534, 532, 530, 528, 526, 522, 520, 518, 516,
  514, 512, 510, 382, 350, 342, 340, 318, 302, 298, 294, 292, 286, 278, 276, 274, 272, 270, 266,
  264, 262, 260, 258, 256, 254, 190, 174, 170, 158, 150, 148, 146, 142, 138, 136, 134, 132, 130,
  128, 126, 94, 86, 84, 78, 74, 72, 70, 68, 66, 64, 62, 46, 42, 38, 36, 34, 32, 30, 22, 20, 18,
  16, 14, 10, 8, 6, 4, 2, 0]

set_option maxRecDepth 100000 in
lemma certs_ok : (allParts 25 25 25 == certs.map typeOf) = true := by decide +kernel

lemma T_CPET : IsCPET T := by
  intro l
  have hl : l.parts.sum = 25 := l.parts_sum.trans (Fintype.card_fin 25)
  have hsum : (l.parts.sort (· ≥ ·)).sum = 25 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq]; exact hl
  have hmem : l.parts.sort (· ≥ ·) ∈ allParts 25 25 25 := by
    have := mem_allParts (l.parts.sort (· ≥ ·)) 25 25 hsum.le (fun x hx => by
      rw [Multiset.mem_sort] at hx
      exact ⟨l.parts_pos hx, hl ▸ Multiset.le_sum_of_mem hx⟩) (Multiset.pairwise_sort _ _)
    rwa [hsum] at this
  rw [eq_of_beq certs_ok, List.mem_map] at hmem
  obtain ⟨c, -, hc⟩ := hmem
  refine ⟨cutPartition c, ?_, ?_⟩
  · intro B hB
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hB
    exact block_connected c r (by simpa [tops] using hr)
  · rw [cutPartition_type, hc, Multiset.sort_eq]

/-- The answer to Problem 4.7 is negative: `T` is a non-spider CPET tree with maximum degree `4`
and `25 = 5 ^ 2` vertices. -/
theorem solution : ¬ Statement := by
  intro h
  have := h (Fin 25) T T_isTree T_CPET T_maxDegree T_not_spider
  rw [Fintype.card_fin] at this
  exact absurd this (by norm_num)

end Swarm
