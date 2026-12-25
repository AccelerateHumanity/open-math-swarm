import Mathlib

namespace Swarm

open Finset Filter Topology Asymptotics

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

/-- A rooted tree is a rooted forest with exactly one component, i.e. with exactly one root. -/
def RootedForest.IsTree {n : ℕ} (F : RootedForest n) : Prop := ∃! v, F.parent v = none

/-- A pattern: a permutation `π` of `[k]` for some `k`; `π i` is the entry in position `i`. -/
abbrev Pattern : Type := Σ k : ℕ, Equiv.Perm (Fin k)

/-- `F` contains the pattern `p = π(1)...π(k)`: there are vertices `v_1, ..., v_k` such that `v_i` is
a proper ancestor of `v_{i+1}` and whose labels are in the same relative order as `π`. -/
def RootedForest.Contains {n : ℕ} (F : RootedForest n) (p : Pattern) : Prop :=
  ∃ v : Fin p.1 → Fin n,
    (∀ i j : Fin p.1, (i : ℕ) + 1 = j → F.Ancestor (v i) (v j)) ∧
    (∀ i j : Fin p.1, v i < v j ↔ p.2 i < p.2 j)

/-- `f_n(S)`: the number of rooted labeled forests on `[n]` that contain no pattern of `S`. -/
noncomputable def numForests (n : ℕ) (S : Set Pattern) : ℕ :=
  Nat.card {F : RootedForest n // ∀ p ∈ S, ¬ F.Contains p}

/-- `t_n(S)`: the number of rooted labeled trees on `[n]` that contain no pattern of `S`. -/
noncomputable def numTrees (n : ℕ) (S : Set Pattern) : ℕ :=
  Nat.card {F : RootedForest n // F.IsTree ∧ ∀ p ∈ S, ¬ F.Contains p}

/-- The pattern begins with its smallest element. -/
def BeginsWithMin (p : Pattern) : Prop := ∃ i : Fin p.1, (i : ℕ) = 0 ∧ ∀ j, p.2 i ≤ p.2 j

/-- The pattern begins with its largest element. -/
def BeginsWithMax (p : Pattern) : Prop := ∃ i : Fin p.1, (i : ℕ) = 0 ∧ ∀ j, p.2 j ≤ p.2 i

/-- `S` is covered: it contains a pattern beginning with its smallest element and a pattern
beginning with its largest element. Otherwise it is uncovered. -/
def Covered (S : Set Pattern) : Prop :=
  (∃ p ∈ S, BeginsWithMin p) ∧ (∃ p ∈ S, BeginsWithMax p)

/-- Conjecture 4.5 of M. Ren, "Stanley-Wilf Limits for Patterns in Rooted Labeled Forests"
(arXiv:2310.02499): a set `S` of patterns is uncovered if and only if `f_n(S) = O(t_{n+1}(S))`.
(As in the paper, the pattern `1` is excluded.) -/
def Statement : Prop :=
  ∀ S : Set Pattern, (∀ p ∈ S, 2 ≤ p.1) →
    (¬ Covered S ↔
      (fun n : ℕ => (numForests n S : ℝ)) =O[atTop] (fun n : ℕ => (numTrees (n + 1) S : ℝ)))

/-- The pattern `p` contains the pattern `q`: some subsequence of `p` is in the same relative order
as `q`. -/
def PatternContains (p q : Pattern) : Prop :=
  ∃ g : Fin q.1 → Fin p.1, StrictMono g ∧ ∀ i j, p.2 (g i) < p.2 (g j) ↔ q.2 i < q.2 j

/-- `S` has no redundant pattern: no pattern of `S` contains another pattern of `S`. -/
def Irredundant (S : Set Pattern) : Prop := ∀ p ∈ S, ∀ q ∈ S, PatternContains p q → p = q

/-- The counterexample `{132, 213, 231, 312, 321}`: all patterns of length 3 except `123`. -/
def S0 : Set Pattern := {p | ∃ π : Equiv.Perm (Fin 3), π ≠ 1 ∧ p = ⟨3, π⟩}

/-! ### Counting parent functions on a set of labels -/

section count
variable {N : ℕ}

/-- `v` is a descendant of `u`, or equal to it -/
def Desc (p : Fin N → Option (Fin N)) (u v : Fin N) : Prop :=
  Relation.ReflTransGen (fun a b => p b = some a) u v

/-- parent functions on `s` in which a vertex below a larger parent is a leaf attached to a root -/
def Good (s : Finset (Fin N)) (p : Fin N → Option (Fin N)) : Prop :=
  (∀ v, v ∉ s → p v = none) ∧ ∀ v u, p v = some u → u ∈ s ∧ v ≠ u ∧
    (v < u → p u = none ∧ ∀ w, p w ≠ some v)

/-- tree-like parent functions on `C` with root `u` -/
def Tr (C : Finset (Fin N)) (u : Fin N) (p : Fin N → Option (Fin N)) : Prop :=
  (∀ v, v ∉ C → p v = none) ∧ p u = none ∧ (∀ v ∈ C, v < u → p v = some u) ∧
    ∀ v ∈ C, u < v → ∃ w ∈ C, u ≤ w ∧ w < v ∧ p v = some w

open Classical in
noncomputable def GF (s : Finset (Fin N)) : Finset (Fin N → Option (Fin N)) := univ.filter (Good s)

open Classical in
noncomputable def TF (C : Finset (Fin N)) : Finset (Fin N → Option (Fin N)) :=
  univ.filter (fun p => ∃ u ∈ C, Tr C u p)

lemma prod_rank (B : Finset (Fin N)) :
    ∏ v ∈ B, ((B.filter (· < v)).card + 1) = (B.card)! := by
  induction B using Finset.induction_on_max with
  | h0 => simp
  | step a B hlt ih =>
    have ha : a ∉ B := fun h => lt_irrefl _ (hlt a h)
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.factorial_succ]
    congr 1
    · congr 2
      ext w
      simp only [mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left (ne_of_lt h.2), fun h => ⟨Or.inr h, hlt w h⟩⟩
    · rw [← ih]
      refine prod_congr rfl fun v hv => ?_
      congr 2
      ext w
      simp only [mem_filter, mem_insert]
      refine ⟨fun h => ⟨h.1.resolve_left ?_, h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
      rintro rfl
      exact lt_asymm h.2 (hlt v hv)

lemma sum_rank (C : Finset (Fin N)) :
    ∑ u ∈ C, ((C.filter (u < ·)).card)! = ∑ j ∈ range C.card, j ! := by
  induction C using Finset.induction_on_min with
  | h0 => simp
  | step a B hlt ih =>
    have ha : a ∉ B := fun h => lt_irrefl _ (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, add_comm, ← ih]
    congr 1
    · refine sum_congr rfl fun v hv => ?_
      congr 2
      ext w
      simp only [mem_filter, mem_insert]
      refine ⟨fun h => ⟨h.1.resolve_left ?_, h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
      rintro rfl
      exact lt_asymm h.2 (hlt v hv)
    · congr 2
      ext w
      simp only [mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left (ne_of_gt h.2), fun h => ⟨Or.inr h, hlt w h⟩⟩

open Classical in
lemma card_Tr (C : Finset (Fin N)) (u : Fin N) :
    (univ.filter (Tr C u)).card ≤ ((C.filter (u < ·)).card)! := by
  set B := C.filter (u < ·) with hB
  let o : Fin N → Finset (Option (Fin N)) := fun v =>
    if v ∈ B then (insert u (B.filter (· < v))).image some
    else if v ∈ C ∧ v < u then {some u} else {none}
  have h1 : univ.filter (Tr C u) ⊆ Fintype.piFinset o := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 hp).2
    rw [Fintype.mem_piFinset]
    intro v
    simp only [o]
    split_ifs with a b
    · obtain ⟨hvC, huv⟩ := mem_filter.1 a
      obtain ⟨w, hw, huw, hwv, e⟩ := h4 v hvC huv
      rw [e]
      refine mem_image_of_mem _ ?_
      rcases huw.eq_or_lt with h | h
      · simp [h]
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_filter.2 ⟨hw, h⟩, hwv⟩)
    · simp [h3 v b.1 b.2]
    · rw [mem_singleton]
      by_cases hv : v ∈ C
      · have : v = u := by
          refine le_antisymm (not_lt.1 fun h => a (mem_filter.2 ⟨hv, h⟩)) (not_lt.1 fun h => b ⟨hv, h⟩)
        rw [this, h2]
      · exact h1 v hv
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset, ← prod_rank B]
  have : ∀ v, (o v).card = if v ∈ B then ((B.filter (· < v)).card + 1) else 1 := by
    intro v
    simp only [o]
    split_ifs
    · rw [card_image_of_injective _ (Option.some_injective _), card_insert_of_notMem]
      simp [hB]
    · simp
    · simp
  simp only [this]
  rw [prod_ite_mem, univ_inter]

lemma card_TF (C : Finset (Fin N)) : (TF C).card ≤ ∑ j ∈ range C.card, j ! := by
  classical
  rw [← sum_rank]
  refine le_trans (card_le_card (t := C.biUnion fun u => univ.filter (Tr C u)) ?_)
    (card_biUnion_le.trans (sum_le_sum fun u _ => card_Tr C u))
  intro p hp
  obtain ⟨u, hu, h⟩ := (mem_filter.1 hp).2
  exact mem_biUnion.2 ⟨u, hu, by simp [h]⟩

lemma exists_root {s : Finset (Fin N)} {p : Fin N → Option (Fin N)} (hp : Good s p) (x : Fin N)
    (hx : x ∈ s) : ∃ u ∈ s, p u = none ∧ Desc p u x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases h : p x with _ | y
    · exact ⟨x, hx, h, Relation.ReflTransGen.refl⟩
    · obtain ⟨hy, hne, hlow⟩ := hp.2 x y h
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨y, hy, (hlow hl).1, Relation.ReflTransGen.single h⟩
      · obtain ⟨u, hu, h1, h2⟩ := ih y hl hy
        exact ⟨u, hu, h1, h2.tail h⟩

open Classical in
lemma decompose {s : Finset (Fin N)} {p : Fin N → Option (Fin N)} (hp : Good s p) (x : Fin N)
    (hx : x ∈ s) : ∃ C ⊆ s, x ∈ C ∧ (fun v => if v ∈ C then p v else none) ∈ TF C ∧
      (fun v => if v ∈ s \ C then p v else none) ∈ GF (s \ C) := by
  obtain ⟨u, hu, hroot, hdesc⟩ := exists_root hp x hx
  have mem : ∀ v, v ∈ s.filter (Desc p u) ↔ v ∈ s ∧ Desc p u v := fun v => mem_filter
  have par : ∀ v w, Desc p u v → p v = some w → Desc p u w := by
    intro v w hv hw
    rcases Relation.ReflTransGen.cases_tail hv with h | ⟨w', h1, h2⟩
    · rw [h, hroot] at hw; cases hw
    · have : w' = w := Option.some.inj (h2.symm.trans hw)
      exact this ▸ h1
  have rt : ∀ v, Desc p u v → p v = none → v = u := by
    intro v hv h0
    rcases Relation.ReflTransGen.cases_tail hv with h | ⟨w', _, h2⟩
    · exact h
    · have h2' : p v = some w' := h2
      rw [h0] at h2'; cases h2'
  have low : ∀ v, Desc p u v → v < u → p v = some u := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro hv hvu
      rcases h : p v with _ | w
      · exact absurd (rt v hv h) hvu.ne
      · obtain ⟨_, hne, hl⟩ := hp.2 v w h
        have hw := par v w hv h
        rcases lt_or_gt_of_ne hne with h1 | h1
        · rw [rt w hw (hl h1).1]
        · have h2 := ih w h1 hw (h1.trans hvu)
          exact absurd h (((hp.2 w u h2).2.2 (h1.trans hvu)).2 v)
  refine ⟨s.filter (Desc p u), filter_subset _ _, (mem x).2 ⟨hx, hdesc⟩, ?_, ?_⟩
  · have huC : u ∈ s.filter (Desc p u) := (mem u).2 ⟨hu, Relation.ReflTransGen.refl⟩
    refine mem_filter.2 ⟨mem_univ _, u, huC, fun v hv => if_neg hv, ?_, ?_, ?_⟩
    · simp only [if_pos huC, hroot]
    · intro v hv hvu
      simp only [if_pos hv]
      exact low v ((mem v).1 hv).2 hvu
    · intro v hv huv
      simp only [if_pos hv]
      have hv' := ((mem v).1 hv).2
      rcases h : p v with _ | w
      · exact absurd (rt v hv' h) huv.ne'
      · obtain ⟨hws, hne, hl⟩ := hp.2 v w h
        have hw := par v w hv' h
        have hwv : w < v := by
          rcases lt_or_gt_of_ne hne with h1 | h1
          · have := rt w hw (hl h1).1
            exact absurd (this ▸ h1) (lt_asymm huv)
          · exact h1
        refine ⟨w, (mem w).2 ⟨hws, hw⟩, not_lt.1 fun h1 => ?_, hwv, rfl⟩
        exact ((hp.2 w u (low w hw h1)).2.2 h1).2 v h
  · refine mem_filter.2 ⟨mem_univ _, fun v hv => if_neg hv, ?_⟩
    intro v w h
    by_cases hv : v ∈ s \ s.filter (Desc p u)
    · simp only [if_pos hv] at h
      obtain ⟨hws, hne, hl⟩ := hp.2 v w h
      obtain ⟨hvs, hvC⟩ := mem_sdiff.1 hv
      refine ⟨mem_sdiff.2 ⟨hws, fun hc => hvC ((mem v).2 ⟨hvs, ((mem w).1 hc).2.tail h⟩)⟩, hne,
        fun h1 => ⟨?_, ?_⟩⟩
      · simp only [(hl h1).1, ite_self]
      · intro y
        by_cases hy : y ∈ s \ s.filter (Desc p u)
        · simp only [if_pos hy]; exact (hl h1).2 y
        · simp only [if_neg hy]; simp
    · simp only [if_neg hv] at h; cases h

lemma card_GF_le (s : Finset (Fin N)) (x : Fin N) (hx : x ∈ s) :
    (GF s).card ≤ ∑ D ∈ (s.erase x).powerset,
      (∑ j ∈ range (D.card + 1), j !) * (GF (s \ insert x D)).card := by
  classical
  let G : Finset (Fin N) → Finset (Fin N → Option (Fin N)) := fun C =>
    (TF C ×ˢ GF (s \ C)).image (fun q v => if v ∈ C then q.1 v else q.2 v)
  have h1 : GF s ⊆ (s.erase x).powerset.biUnion fun D => G (insert x D) := by
    intro p hp
    have hp' : Good s p := (mem_filter.1 hp).2
    obtain ⟨C, hC, hxC, ht, hf⟩ := decompose hp' x hx
    refine mem_biUnion.2 ⟨C.erase x, mem_powerset.2 (erase_subset_erase x hC), ?_⟩
    rw [insert_erase hxC]
    refine mem_image.2 ⟨(_, _), mem_product.2 ⟨ht, hf⟩, ?_⟩
    funext v
    by_cases hv : v ∈ C
    · simp [hv]
    · by_cases hs : v ∈ s
      · simp [hv, hs]
      · simp [hv, hs, hp'.1 v hs]
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun D hD => ?_))
  refine card_image_le.trans ?_
  rw [card_product]
  refine Nat.mul_le_mul_right _ ((card_TF _).trans ?_)
  rw [card_insert_of_notMem]
  intro h
  exact absurd (mem_powerset.1 hD h) (by simp)

end count

/-! ### The recursion -/

/-- `(0! + ... + (k-1)!) / k!` -/
noncomputable def eps (k : ℕ) : ℝ := (∑ j ∈ range k, (j ! : ℝ)) / k !

lemma eps_nonneg (k : ℕ) : 0 ≤ eps k := by unfold eps; positivity

lemma eps_succ (k : ℕ) : eps (k + 1) = (eps k + 1) / (k + 1) := by
  unfold eps
  rw [sum_range_succ, Nat.factorial_succ]
  have : (k ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma eps_le (k : ℕ) : eps k ≤ 3 / (k + 1) := by
  induction k with
  | zero => simp [eps]
  | succ k ih =>
    rcases k with _ | _ | k
    · simp [eps]; norm_num
    · rw [eps_succ, eps_succ]; simp [eps]; norm_num
    · rw [eps_succ]
      push_cast at ih ⊢
      have hk : (0 : ℝ) ≤ k := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : eps (k + 1 + 1) * (k + 1 + 1 + 1) ≤ 3 := by
        rwa [le_div_iff₀ (by positivity)] at ih
      have h3 : eps (k + 1 + 1) ≤ 1 := by
        refine ih.trans ?_
        rw [div_le_one (by positivity)]; linarith
      nlinarith

/-- coefficients of `exp (∑ eps k x^(k+1)/(k+1))` -/
noncomputable def e : ℕ → ℝ
  | 0 => 1
  | m + 1 => (∑ k : Fin (m + 1), eps k * e (m - k)) / (m + 1)
decreasing_by omega

lemma e_succ (m : ℕ) : (m + 1 : ℝ) * e (m + 1) = ∑ k ∈ range (m + 1), eps k * e (m - k) := by
  rw [e, Finset.sum_range (fun k => eps k * e (m - k))]
  field_simp

lemma e_zero : e 0 = 1 := by rw [e]

lemma e_nonneg (m : ℕ) : 0 ≤ e m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [e_zero]
    · rw [e]
      refine div_nonneg (sum_nonneg fun k _ => mul_nonneg (eps_nonneg _) (ih _ (by omega)))
        (by positivity)

/-- partial sums of `e` -/
noncomputable def b (m : ℕ) : ℝ := ∑ j ∈ range (m + 1), e j

lemma b_succ (m : ℕ) : b (m + 1) = b m + e (m + 1) := by unfold b; rw [sum_range_succ]

lemma b_nonneg (m : ℕ) : 0 ≤ b m := sum_nonneg fun _ _ => e_nonneg _

lemma b_rec (m : ℕ) :
    (m + 1 : ℝ) * b (m + 1) = ∑ k ∈ range (m + 1), (eps k + 1) * b (m - k) := by
  induction m with
  | zero => simp [b, sum_range_succ, e_zero]; have := e_succ 0; simp [e_zero] at this; simp [this, add_comm]
  | succ m ih =>
    have h1 : ∑ k ∈ range (m + 1 + 1), (eps k + 1) * b (m + 1 - k)
        = ∑ k ∈ range (m + 1 + 1), (eps k + 1) * e (m + 1 - k)
          + ∑ k ∈ range (m + 1), (eps k + 1) * b (m - k) := by
      rw [sum_range_succ, sum_range_succ (fun k => (eps k + 1) * e (m + 1 - k)), add_right_comm,
        ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have : m + 1 - k = (m - k) + 1 := by have := mem_range.1 hk; omega
        rw [this, b_succ]; ring
      · simp [b]
    have h2 : ∑ k ∈ range (m + 1 + 1), (eps k + 1) * e (m + 1 - k)
        = ((m + 1 : ℕ) + 1 : ℝ) * e (m + 1 + 1) + b (m + 1) := by
      rw [e_succ]
      simp only [add_mul, one_mul, sum_add_distrib]
      congr 1
      unfold b
      exact sum_range_reflect e (m + 1 + 1)
    rw [h1, h2, ← ih, b_succ (m + 1)]
    push_cast
    ring

lemma sum_inv_sq (M : ℕ) : ∑ k ∈ range M, eps k / (k + 1) ≤ 6 := by
  have h : ∀ M : ℕ, ∑ k ∈ range M, eps k / (k + 1) ≤ 6 - 3 / (M + 1 : ℝ) := by
    intro M
    induction M with
    | zero => simp; norm_num
    | succ M ih =>
      rw [sum_range_succ]
      rcases M with _ | M
      · simp [eps]; norm_num
      · have h1 : eps (M + 1) / ((M + 1 : ℕ) + 1 : ℝ) ≤
            3 / ((M + 1 : ℕ) + 1 : ℝ) - 3 / ((M + 1 + 1 : ℕ) + 1 : ℝ) + 0 := by
          sorry
        linarith
  have := h M
  have h0 : (0 : ℝ) ≤ 3 / (M + 1 : ℝ) := by positivity
  linarith

end Swarm
