import Mathlib

namespace Swarm

open Finset Filter Topology Asymptotics
open scoped Nat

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
  | empty => simp
  | insert a B hlt ih =>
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
  | empty => simp
  | insert a B hlt ih =>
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

lemma decompose {s : Finset (Fin N)} {p : Fin N → Option (Fin N)} (hp : Good s p) (x : Fin N)
    (hx : x ∈ s) : ∃ C ⊆ s, x ∈ C ∧ (fun v => if v ∈ C then p v else none) ∈ TF C ∧
      (fun v => if v ∈ s \ C then p v else none) ∈ GF (s \ C) := by
  classical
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
    refine mem_filter.2 ⟨mem_univ _, u, huC, fun v hv => ite_eq_right hv, ?_, ?_, ?_⟩
    · simp only [ite_eq_left huC, hroot]
    · intro v hv hvu
      simp only [ite_eq_left hv]
      exact low v ((mem v).1 hv).2 hvu
    · intro v hv huv
      simp only [ite_eq_left hv]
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
  · refine mem_filter.2 ⟨mem_univ _, fun v hv => ite_eq_right hv, ?_⟩
    intro v w h
    by_cases hv : v ∈ s \ s.filter (Desc p u)
    · simp only [ite_eq_left hv] at h
      obtain ⟨hws, hne, hl⟩ := hp.2 v w h
      obtain ⟨hvs, hvC⟩ := mem_sdiff.1 hv
      refine ⟨mem_sdiff.2 ⟨hws, fun hc => hvC ((mem v).2 ⟨hvs, ((mem w).1 hc).2.tail h⟩)⟩, hne,
        fun h1 => ⟨?_, ?_⟩⟩
      · simp only [(hl h1).1, ite_self]
      · intro y
        by_cases hy : y ∈ s \ s.filter (Desc p u)
        · simp only [ite_eq_left hy]; exact (hl h1).2 y
        · simp only [ite_eq_right hy]; simp
    · simp only [ite_eq_right hv] at h; cases h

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
    change (if v ∈ C then (if v ∈ C then p v else none) else
      (if v ∈ s \ C then p v else none)) = p v
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact (hp'.1 v fun hs => h2 (mem_sdiff.2 ⟨hs, h1⟩)).symm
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
  have h : ∀ M : ℕ, ∑ k ∈ range (M + 1), eps k / (k + 1) ≤ 6 - 3 / (M + 1 : ℝ) := by
    intro M
    induction M with
    | zero => simp [eps]; norm_num
    | succ M ih =>
      rw [sum_range_succ]
      have h1 : eps (M + 1) / ((M + 1 : ℕ) + 1 : ℝ) ≤
          3 / (M + 1 : ℝ) - 3 / ((M + 1 : ℕ) + 1 : ℝ) := by
        have h2 := eps_le (M + 1)
        refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
        push_cast
        rw [div_div, div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hk : (0 : ℝ) ≤ M := by positivity
        nlinarith [mul_nonneg hk hk]
      linarith
  rcases M with _ | M
  · simp
  · have h0 : (0 : ℝ) ≤ 3 / (M + 1 : ℝ) := by positivity
    linarith [h M]

lemma b_le (M : ℕ) : b M ≤ Real.exp 6 := by
  let P : ℝ → ℝ := fun x => ∑ j ∈ range (M + 1), e j * x ^ j
  let Q : ℝ → ℝ := fun x => ∑ k ∈ range M, eps k / (k + 1) * x ^ (k + 1)
  let P' : ℝ → ℝ := fun x => ∑ m ∈ range M, ((m + 1 : ℝ) * e (m + 1)) * x ^ m
  let Q' : ℝ → ℝ := fun x => ∑ k ∈ range M, eps k * x ^ k
  have hP : ∀ x, HasDerivAt P (P' x) x := by
    intro x
    have h1 : P = fun x => (∑ m ∈ range M, e (m + 1) * x ^ (m + 1)) + 1 := by
      funext y
      simp only [P]
      rw [sum_range_succ']; simp [e_zero]
    rw [h1]
    refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun m _ => ?_)
    have := (hasDerivAt_pow (m + 1) x).const_mul (e (m + 1))
    refine this.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hQ : ∀ x, HasDerivAt Q (Q' x) x := by
    intro x
    refine HasDerivAt.fun_sum fun m _ => ?_
    have := (hasDerivAt_pow (m + 1) x).const_mul (eps m / (m + 1))
    refine this.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have hle : ∀ x, 0 ≤ x → P' x ≤ Q' x * P x := by
    intro x hx
    have h1 : P' x = ∑ q ∈ (range M).sigma (fun m => range (m + 1)),
        (eps q.2 * x ^ q.2) * (e (q.1 - q.2) * x ^ (q.1 - q.2)) := by
      rw [sum_sigma]
      refine sum_congr rfl fun m _ => ?_
      rw [e_succ, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have : m = k + (m - k) := by have := mem_range.1 hk; omega
      conv_lhs => rw [this, pow_add]
      simp only [Nat.add_sub_cancel_left]
      ring
    have h2 : Q' x * P x = ∑ q ∈ range M ×ˢ range (M + 1),
        (eps q.1 * x ^ q.1) * (e q.2 * x ^ q.2) := by
      rw [sum_mul_sum, sum_product]
    rw [h1, h2]
    have hinj : Set.InjOn (fun q : (_ : ℕ) × ℕ => (q.2, q.1 - q.2))
        ((range M).sigma (fun m => range (m + 1)) : Finset _) := by
      rintro ⟨a, c⟩ h1 ⟨a', c'⟩ h2 h3
      simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio, Prod.mk.injEq] at h1 h2 h3
      obtain ⟨rfl, h4⟩ := h3
      have : a = a' := by omega
      subst this
      rfl
    rw [← sum_image (f := fun q : ℕ × ℕ => (eps q.1 * x ^ q.1) * (e q.2 * x ^ q.2)) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => ?_
    · intro q hq
      obtain ⟨⟨a, c⟩, h1, rfl⟩ := mem_image.1 hq
      simp only [mem_sigma, mem_range, mem_product] at h1 ⊢
      omega
    · have := eps_nonneg q.1
      have := e_nonneg q.2
      positivity
  have hanti : AntitoneOn (fun x => P x * Real.exp (-Q x)) (Set.Icc 0 1) := by
    have hd : ∀ x, HasDerivAt (fun x => P x * Real.exp (-Q x))
        (P' x * Real.exp (-Q x) + P x * (Real.exp (-Q x) * -Q' x)) x :=
      fun x => (hP x).mul ((hQ x).neg.exp)
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have := hle x hx.1.le
    have h3 := Real.exp_pos (-Q x)
    nlinarith
  have h := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have hP0 : P 0 = 1 := by
    simp only [P]; rw [sum_range_succ']; simp [e_zero]
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hP1 : P 1 = b M := by simp [P, b]
  have hQ1 : Q 1 ≤ 6 := by simpa [Q] using sum_inv_sq M
  simp only [hP0, hQ0, hP1, neg_zero, Real.exp_zero, mul_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
  exact h.trans (Real.exp_le_exp.2 hQ1)

lemma card_GF_bound {N : ℕ} (n : ℕ) : ∀ s : Finset (Fin N), s.card = n →
    ((GF s).card : ℝ) ≤ n ! * b n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    rcases n with _ | m
    · have : (GF s).card ≤ 1 := by
        refine card_le_one.2 fun p hp q hq => ?_
        have hp : Good s p := (mem_filter.1 hp).2
        have hq : Good s q := (mem_filter.1 hq).2
        rw [card_eq_zero.1 hs] at hp hq
        funext v
        rw [hp.1 v (notMem_empty v), hq.1 v (notMem_empty v)]
      have h2 : ((GF s).card : ℝ) ≤ 1 := by exact_mod_cast this
      simpa [b, e_zero] using h2
    · obtain ⟨x, hx⟩ : s.Nonempty := card_pos.1 (by omega)
      have hc : (s.erase x).card = m := by rw [card_erase_of_mem hx, hs]; rfl
      have h1 : ((GF s).card : ℝ) ≤ ∑ D ∈ (s.erase x).powerset,
          (∑ j ∈ range (D.card + 1), (j ! : ℝ)) * ((m - D.card)! * b (m - D.card)) := by
        refine le_trans (by exact_mod_cast card_GF_le s x hx) (?_ : ((∑ D ∈ (s.erase x).powerset,
          (∑ j ∈ range (D.card + 1), j !) * (GF (s \ insert x D)).card : ℕ) : ℝ) ≤ _)
        push_cast
        refine sum_le_sum fun D hD => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hD := mem_powerset.1 hD
        have hxD : x ∉ D := fun h => absurd (hD h) (by simp)
        have hsub : insert x D ⊆ s := insert_subset hx (hD.trans (erase_subset _ _))
        have hcard : (s \ insert x D).card = m - D.card := by
          rw [card_sdiff_of_subset hsub, card_insert_of_notMem hxD, hs]; omega
        exact ih _ (by omega) _ hcard
      refine h1.trans (le_of_eq ?_)
      rw [sum_powerset_apply_card (fun d => (∑ j ∈ range (d + 1), (j ! : ℝ)) *
        ((m - d)! * b (m - d))), hc]
      have h2 : (((m + 1)! : ℕ) : ℝ) * b (m + 1) = m ! * ((m + 1 : ℝ) * b (m + 1)) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [h2, b_rec, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk : k ≤ m := by have := mem_range.1 hk; omega
      have h3 : (∑ j ∈ range (k + 1), (j ! : ℝ)) = k ! * (eps k + 1) := by
        rw [sum_range_succ, eps]; field_simp
      have h4 : (m.choose k : ℝ) * k ! * (m - k)! = m ! := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      rw [h3, ← h4, nsmul_eq_mul]
      ring

/-! ### The class of `S0` -/

lemma contains_of {n : ℕ} (F : RootedForest n) (π : Equiv.Perm (Fin 3)) {u v w : Fin n}
    (h1 : F.Ancestor u v) (h2 : F.Ancestor v w)
    (h : ∀ i j : Fin 3, ![u, v, w] i < ![u, v, w] j ↔ π i < π j) : F.Contains ⟨3, π⟩ := by
  refine ⟨![u, v, w], ?_, h⟩
  intro i j hij
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> assumption

lemma avoid_chain {n : ℕ} (F : RootedForest n) (hF : ∀ p ∈ S0, ¬ F.Contains p) {u v w : Fin n}
    (h1 : F.Ancestor u v) (h2 : F.Ancestor v w) : u < v ∧ v < w := by
  have a1 : u ≠ v := by rintro rfl; exact F.acyclic _ h1
  have a2 : v ≠ w := by rintro rfl; exact F.acyclic _ h2
  have a3 : u ≠ w := by rintro rfl; exact F.acyclic _ (h1.trans h2)
  by_contra hc
  have key : ∃ π : Equiv.Perm (Fin 3), π ≠ 1 ∧
      ∀ i j : Fin 3, ![u, v, w] i < ![u, v, w] j ↔ π i < π j := by
    rcases lt_or_gt_of_ne a1 with b1 | b1 <;> rcases lt_or_gt_of_ne a2 with b2 | b2 <;>
      rcases lt_or_gt_of_ne a3 with b3 | b3
    · exact absurd ⟨b1, b2⟩ hc
    · exact absurd ⟨b1, b2⟩ hc
    · refine ⟨Equiv.swap 1 2, by decide, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] <;> omega
    · refine ⟨finRotate 3, by decide, ?_⟩
      intro i j
      have e0 : finRotate 3 0 = 1 := by decide
      have e1 : finRotate 3 1 = 2 := by decide
      have e2 : finRotate 3 2 = 0 := by decide
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2] <;> simp <;> omega
    · refine ⟨Equiv.swap 0 1, by decide, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] <;> omega
    · refine ⟨(finRotate 3)⁻¹, by decide, ?_⟩
      intro i j
      have e0 : (finRotate 3)⁻¹ 0 = 2 := by decide
      have e1 : (finRotate 3)⁻¹ 1 = 0 := by decide
      have e2 : (finRotate 3)⁻¹ 2 = 1 := by decide
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2] <;> simp <;> omega
    · omega
    · refine ⟨Equiv.swap 0 2, by decide, ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] <;> omega
  obtain ⟨π, h, h'⟩ := key
  exact hF _ ⟨π, h, rfl⟩ (contains_of F π h1 h2 h')

lemma parent_inj {n : ℕ} : Function.Injective (RootedForest.parent (n := n)) :=
  fun _ _ h => RootedForest.ext h

instance {n : ℕ} : Finite (RootedForest n) := Finite.of_injective _ parent_inj

lemma numForests_le (n : ℕ) : (numForests n S0 : ℝ) ≤ Real.exp 6 * n ! := by
  have h1 : numForests n S0 ≤ (GF (univ : Finset (Fin n))).card := by
    classical
    rw [numForests, ← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun F => ⟨F.1.parent, ?_⟩) ?_
    · obtain ⟨F, hF⟩ := F
      refine mem_filter.2 ⟨mem_univ _, fun v hv => absurd (mem_univ v) hv, fun v u h => ?_⟩
      have huv : F.Ancestor u v := Relation.TransGen.single h
      refine ⟨mem_univ _, ?_, fun hlt => ⟨?_, fun w hw => ?_⟩⟩
      · rintro rfl
        exact F.acyclic _ huv
      · rcases h' : F.parent u with _ | w
        · rfl
        · exact absurd (avoid_chain F hF (Relation.TransGen.single h') huv).2 (lt_asymm hlt)
      · exact absurd (avoid_chain F hF huv (Relation.TransGen.single hw)).1 (lt_asymm hlt)
    · intro F G h
      exact Subtype.ext (parent_inj (congrArg Subtype.val h))
  have h2 := card_GF_bound n (univ : Finset (Fin n)) (by simp)
  have h3 := b_le n
  have h4 : (0 : ℝ) < n ! := by positivity
  calc (numForests n S0 : ℝ) ≤ (GF (univ : Finset (Fin n))).card := by exact_mod_cast h1
    _ ≤ n ! * b n := h2
    _ ≤ n ! * Real.exp 6 := by gcongr
    _ = _ := mul_comm _ _

/-- the increasing tree in which the parent of `i + 1` is `c i ≤ i` -/
def incParent {n : ℕ} (c : ∀ i : Fin n, Fin ((i : ℕ) + 1)) : Fin (n + 1) → Option (Fin (n + 1)) :=
  Fin.cons none (fun i => some ⟨c i, by have := (c i).2; have := i.2; omega⟩)

lemma incParent_lt {n : ℕ} (c : ∀ i : Fin n, Fin ((i : ℕ) + 1)) {u v : Fin (n + 1)}
    (h : incParent c v = some u) : u < v := by
  induction v using Fin.cases with
  | zero => simp [incParent] at h
  | succ i =>
    simp only [incParent, Fin.cons_succ, Option.some.injEq] at h
    rw [← h, Fin.lt_def]
    exact (c i).2

lemma inc_anc {n : ℕ} (c : ∀ i : Fin n, Fin ((i : ℕ) + 1)) {u v : Fin (n + 1)}
    (h : Relation.TransGen (fun u w => incParent c w = some u) u v) : u < v := by
  induction h with
  | single h => exact incParent_lt c h
  | tail _ h ih => exact ih.trans (incParent_lt c h)

/-- the increasing tree as a rooted forest -/
def incTree {n : ℕ} (c : ∀ i : Fin n, Fin ((i : ℕ) + 1)) : RootedForest (n + 1) :=
  ⟨incParent c, fun _ h => lt_irrefl _ (inc_anc c h)⟩

lemma incTree_isTree {n : ℕ} (c : ∀ i : Fin n, Fin ((i : ℕ) + 1)) : (incTree c).IsTree := by
  refine ⟨0, by simp [incTree, incParent], ?_⟩
  intro v hv
  induction v using Fin.cases with
  | zero => rfl
  | succ i => simp [incTree, incParent] at hv

lemma incTree_avoids {n : ℕ} (c : ∀ i : Fin n, Fin ((i : ℕ) + 1)) :
    ∀ p ∈ S0, ¬ (incTree c).Contains p := by
  rintro _ ⟨π, hπ, rfl⟩ ⟨v, h1, h2⟩
  have a1 : π 0 < π 1 := (h2 0 1).1 (inc_anc c (h1 0 1 rfl))
  have a2 : π 1 < π 2 := (h2 1 2).1 (inc_anc c (h1 1 2 rfl))
  apply hπ
  clear h1 h2 hπ v
  revert a1 a2
  revert π
  decide

lemma le_numTrees (n : ℕ) : n ! ≤ numTrees (n + 1) S0 := by
  have h1 : Nat.card (∀ i : Fin n, Fin ((i : ℕ) + 1)) = n ! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun i => i + 1), prod_range_add_one_eq_factorial]
  rw [← h1, numTrees]
  refine Nat.card_le_card_of_injective
    (fun c => ⟨incTree c, incTree_isTree c, incTree_avoids c⟩) ?_
  intro c d h
  have h' : incParent c = incParent d :=
    congrArg RootedForest.parent (congrArg Subtype.val h)
  funext i
  have := congrFun h' i.succ
  simp only [incParent, Fin.cons_succ, Option.some.injEq, Fin.mk.injEq] at this
  exact Fin.ext this

/-- `f_n(S0) ≤ e^6 t_{n+1}(S0)` for every `n`. -/
theorem forests_le_trees (n : ℕ) :
    (numForests n S0 : ℝ) ≤ Real.exp 6 * numTrees (n + 1) S0 := by
  refine (numForests_le n).trans ?_
  have : (n ! : ℝ) ≤ numTrees (n + 1) S0 := by exact_mod_cast le_numTrees n
  gcongr

lemma S0_covered : Covered S0 := by
  refine ⟨⟨⟨3, Equiv.swap 1 2⟩, ⟨_, by decide, rfl⟩, (0 : Fin 3), rfl, ?_⟩,
    ⟨⟨3, Equiv.swap 0 2⟩, ⟨_, by decide, rfl⟩, (0 : Fin 3), rfl, ?_⟩⟩
  · change ∀ j : Fin 3, Equiv.swap (1 : Fin 3) 2 0 ≤ Equiv.swap (1 : Fin 3) 2 j
    decide
  · change ∀ j : Fin 3, Equiv.swap (0 : Fin 3) 2 j ≤ Equiv.swap (0 : Fin 3) 2 0
    decide

lemma S0_irredundant : Irredundant S0 := by
  rintro _ ⟨π, _, rfl⟩ _ ⟨σ, _, rfl⟩ ⟨g, hg, h⟩
  have hid : g = id := by
    change Fin 3 → Fin 3 at g
    have h1 : g 0 < g 1 := hg (by decide : (0 : Fin 3) < 1)
    have h2 : g 1 < g 2 := hg (by decide : (1 : Fin 3) < 2)
    clear h hg
    funext i
    change g i = i
    fin_cases i <;> simp <;> omega
  subst hid
  have : π = σ := by
    change ∀ i j : Fin 3, π i < π j ↔ σ i < σ j at h
    revert h
    revert π σ
    decide
  rw [this]

/-- The counterexample has no redundant pattern: `S0` is a finite covered set of patterns of
length 3, none of which contains another, and `f_n(S0) = O(t_{n+1}(S0))`. -/
theorem irredundant_counterexample :
    S0.Finite ∧ (∀ p ∈ S0, p.1 = 3) ∧ Irredundant S0 ∧ Covered S0 ∧
      (fun n : ℕ => (numForests n S0 : ℝ)) =O[atTop] (fun n : ℕ => (numTrees (n + 1) S0 : ℝ)) := by
  refine ⟨?_, ?_, S0_irredundant, S0_covered, ?_⟩
  · refine (Set.finite_range (fun π : Equiv.Perm (Fin 3) => (⟨3, π⟩ : Pattern))).subset ?_
    rintro _ ⟨π, _, rfl⟩
    exact ⟨π, rfl⟩
  · rintro _ ⟨π, _, rfl⟩; rfl
  · refine IsBigO.of_bound (Real.exp 6) (Eventually.of_forall fun n => ?_)
    rw [Real.norm_natCast, Real.norm_natCast]
    exact forests_le_trees n

theorem solution : ¬ Statement := by
  intro h
  obtain ⟨_, h3, _, hc, hO⟩ := irredundant_counterexample
  exact (h S0 (fun p hp => by rw [h3 p hp]; norm_num)).2 hO hc

end Swarm
