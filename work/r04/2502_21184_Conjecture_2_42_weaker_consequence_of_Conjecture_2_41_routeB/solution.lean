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

/-! ### The Bruhat order is a partial order -/

/-- a weight that strictly decreases along Bruhat steps -/
def wt {m : ℕ} (a : Fin m → ℕ) : ℕ := ∑ k : Fin m, (m - k.val) * a k

lemma wt_step {m : ℕ} {a b : Fin m → ℕ} (h : BruhatStep a b) : wt b < wt a := by
  obtain ⟨i, j, hij, hlt, rfl⟩ := h
  unfold wt
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.ne', Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k : Fin m => (m - k.val) * a k) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k : Fin m => (m - k.val) * a k) hj,
    ← Finset.add_sum_erase Finset.univ
      (fun k : Fin m => (m - k.val) * (a ∘ Equiv.swap i j) k) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k : Fin m => (m - k.val) * (a ∘ Equiv.swap i j) k) hj]
  have hr : ∑ k ∈ (Finset.univ.erase i).erase j, (m - k.val) * (a ∘ Equiv.swap i j) k
      = ∑ k ∈ (Finset.univ.erase i).erase j, (m - k.val) * a k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne hk.2 hk.1]
  rw [hr]
  simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
  obtain ⟨p, hp⟩ : ∃ p, m - i.val = (m - j.val) + (p + 1) :=
    ⟨j.val - i.val - 1, by have := j.isLt; have : i.val < j.val := hij; omega⟩
  obtain ⟨q, hq⟩ : ∃ q, a i = a j + (q + 1) := ⟨a i - a j - 1, by omega⟩
  rw [hp, hq]
  nlinarith [Nat.zero_le (p * q)]

lemma wt_le {m : ℕ} {a b : Fin m → ℕ} (h : BruhatLE a b) :
    wt b ≤ wt a ∧ (wt b = wt a → a = b) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | tail _ h ih =>
    have := wt_step h
    exact ⟨by omega, fun e => by omega⟩

/-- The order on `D_S(lam)`, induced from the Bruhat order on `S_m lam`. -/
instance {S : Type} [PartialOrder S] {m n : ℕ} (v : S → Fin m) (lam : n.Partition) :
    PartialOrder (DS v lam) where
  le a b := BruhatLE a.1 b.1
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ h h' := Relation.ReflTransGen.trans h h'
  le_antisymm a b h h' := Subtype.ext ((wt_le h).2 (le_antisymm (wt_le h).1 (wt_le h').1))

/-- `D_S(lam)` is finite. -/
instance {S : Type} [PartialOrder S] {m n : ℕ} (v : S → Fin m) (lam : n.Partition) :
    Finite (DS v lam) := by
  have hb : ∀ (d : DS v lam) (i : Fin m), d.1 i < n + 1 := by
    intro d i
    by_cases h0 : d.1 i = 0
    · omega
    · have h1 : d.1 i ∈ (Finset.univ.val.map d.1).filter (fun x => x ≠ 0) :=
        Multiset.mem_filter.2 ⟨Multiset.mem_map_of_mem d.1 (Finset.mem_univ i), h0⟩
      have h2 : (Finset.univ.val.map d.1).filter (fun x => x ≠ 0) = lam.parts := d.2.1
      rw [h2] at h1
      have := Multiset.le_sum_of_mem h1
      rw [lam.parts_sum] at this
      omega
  apply Finite.of_injective (fun (d : DS v lam) (i : Fin m) => (⟨d.1 i, hb d i⟩ : Fin (n + 1)))
  intro d e h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

open Classical in
/-- A finite poset is locally finite, so that its Möbius function is defined. -/
noncomputable instance {S : Type} [PartialOrder S] {m n : ℕ} (v : S → Fin m) (lam : n.Partition) :
    LocallyFiniteOrder (DS v lam) :=
  letI := Fintype.ofFinite (DS v lam)
  Fintype.toLocallyFiniteOrder

open Classical in
/-- Conjecture 2.42 of A. Khoroshkin and I. Makedonskyi, "Bubble sort and Howe duality for
staircase matrices", arXiv:2502.21184: for every arborescent poset `S` with consistent
anti-linearization `v` and every partition `lam`, the Möbius function of the poset `D_S(lam)`
takes values in `{-1, 0, 1}`. -/
def Statement : Prop :=
  ∀ (S : Type) [Finite S] [PartialOrder S] (m : ℕ) (v : S → Fin m), IsArborescent v →
    ∀ (n : ℕ) (lam : n.Partition) (a b : DS v lam),
      IncidenceAlgebra.mu ℤ a b ∈ ({-1, 0, 1} : Set ℤ)

/-! ### The prefix criterion for the Bruhat order -/

/-- number of entries at least `c` among the first `n` positions -/
def cnt {m : ℕ} (a : Fin m → ℕ) (n c : ℕ) : ℕ :=
  ∑ k : Fin m, if k.val < n ∧ c ≤ a k then 1 else 0

/-- effect of one exchange on the counts -/
lemma cnt_swap {m : ℕ} (x : Fin m → ℕ) (i j : Fin m) (hij : i < j) (hlt : x j < x i) (n c : ℕ) :
    cnt (x ∘ Equiv.swap i j) n c +
      (if i.val < n ∧ n ≤ j.val ∧ x j < c ∧ c ≤ x i then 1 else 0) = cnt x n c := by
  have hij' : i.val < j.val := hij
  by_cases h1 : n ≤ i.val
  · rw [ite_eq_right (by omega), add_zero]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val < n
    · have a1 : k ≠ i := fun e => by subst e; omega
      have a2 : k ≠ j := fun e => by subst e; omega
      simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne a1 a2]
    · simp [hk]
  by_cases h2 : j.val < n
  · rw [ite_eq_right (by omega), add_zero]
    unfold cnt
    rw [← Equiv.sum_comp (Equiv.swap i j) (fun k : Fin m => if k.val < n ∧ c ≤ x k then 1 else 0)]
    apply Finset.sum_congr rfl
    intro k _
    have : ((Equiv.swap i j k).val < n) ↔ k.val < n := by
      rw [Equiv.swap_apply_def]
      split_ifs with e1 e2
      · subst e1; omega
      · subst e2; omega
      · rfl
    simp only [Function.comp, this]
  · have e : (if i.val < n ∧ n ≤ j.val ∧ x j < c ∧ c ≤ x i then 1 else 0)
        = ∑ k : Fin m, if k = i then (if x j < c ∧ c ≤ x i then 1 else 0) else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ite_true]
      congr 1
      apply propext
      constructor
      · intro h; exact h.2.2
      · intro h; exact ⟨by omega, by omega, h⟩
    rw [e]
    unfold cnt
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val < n
    · by_cases a1 : k = i
      · subst a1
        simp only [Function.comp, Equiv.swap_apply_left, hk, true_and, ite_true]
        split_ifs <;> omega
      · have a2 : k ≠ j := fun e => by subst e; omega
        simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne a1 a2, ite_eq_right a1, add_zero]
    · have a1 : k ≠ i := fun e => by subst e; omega
      simp [hk, a1]

lemma cnt_le {m : ℕ} {a b : Fin m → ℕ} (h : BruhatLE a b) (n c : ℕ) : cnt b n c ≤ cnt a n c := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨i, j, hij, hlt, rfl⟩ := h
    have := cnt_swap _ i j hij hlt n c
    omega

/-- number of entries equal to `u` -/
def mult {m : ℕ} (a : Fin m → ℕ) (u : ℕ) : ℕ := ∑ k : Fin m, if a k = u then 1 else 0

lemma mult_eq {m : ℕ} {a b : Fin m → ℕ}
    (h : Finset.univ.val.map a = Finset.univ.val.map b) (u : ℕ) : mult a u = mult b u := by
  have := congrArg (fun s : Multiset ℕ => (s.map (fun w => if w = u then 1 else 0)).sum) h
  simp only [Multiset.map_map] at this
  exact this

lemma exists_step {m : ℕ} {x y : Fin m → ℕ} (hm : ∀ u, mult x u = mult y u)
    (hc : ∀ n c, cnt y n c ≤ cnt x n c) (hne : x ≠ y) :
    ∃ i j : Fin m, i < j ∧ x j < x i ∧ ∀ n c, cnt y n c ≤ cnt (x ∘ Equiv.swap i j) n c := by
  obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin m)) {i | x i ≠ y i}
    (Function.ne_iff.1 hne)
  have heq : ∀ k, k < i → x k = y k := fun k hk => by
    by_contra h; exact hmin k h hk
  have hi' : x i ≠ y i := hi
  have hlt : y i < x i := by
    by_contra hle
    have hle : x i < y i := by omega
    have := hc (i.val + 1) (y i)
    have h2 : cnt x (i.val + 1) (y i) < cnt y (i.val + 1) (y i) := by
      apply Finset.sum_lt_sum
      · intro k _
        rcases lt_trichotomy k i with h | h | h
        · rw [heq k h]
        · subst h; rw [ite_eq_right (by omega)]; exact Nat.zero_le _
        · have : i.val < k.val := h
          rw [ite_eq_right (by omega)]; exact Nat.zero_le _
      · exact ⟨i, Finset.mem_univ _, by rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, le_rfl⟩]; omega⟩
    omega
  have hex : ∃ k, i < k ∧ y i ≤ x k ∧ x k < x i := by
    by_contra hno
    push Not at hno
    have h2 : mult x (y i) < mult y (y i) := by
      apply Finset.sum_lt_sum
      · intro k _
        rcases lt_trichotomy k i with h | h | h
        · rw [heq k h]
        · subst h; rw [ite_eq_right hi']; exact Nat.zero_le _
        · rw [ite_eq_right (fun e => by have := hno k h e.ge; omega)]; exact Nat.zero_le _
      · exact ⟨i, Finset.mem_univ _, by rw [ite_eq_right hi', ite_eq_left rfl]; omega⟩
    have := hm (y i)
    omega
  obtain ⟨j, ⟨hij, hj1, hj2⟩, hjmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin m))
    {k | i < k ∧ y i ≤ x k ∧ x k < x i} hex
  refine ⟨i, j, hij, hj2, fun n t => ?_⟩
  have hs := cnt_swap x i j hij hj2 n t
  by_cases hcond : i.val < n ∧ n ≤ j.val ∧ x j < t ∧ t ≤ x i
  · rw [ite_eq_left hcond] at hs
    obtain ⟨c1, c2, c3, c4⟩ := hcond
    have key : cnt y n t + cnt x n (y i) + (∑ k : Fin m, if k = i then 1 else 0)
        ≤ cnt x n t + cnt y n (y i) := by
      unfold cnt
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      rcases lt_trichotomy k i with h | h | h
      · rw [heq k h, ite_eq_right h.ne]; omega
      · subst h
        rw [ite_eq_right (by omega), ite_eq_left ⟨c1, by omega⟩, ite_eq_left rfl, ite_eq_left ⟨c1, c4⟩,
          ite_eq_left ⟨c1, le_rfl⟩]
      · rw [ite_eq_right h.ne']
        by_cases hk : k.val < n
        · have hkj : k < j := by change k.val < j.val; omega
          have h3 : ¬ (i < k ∧ y i ≤ x k ∧ x k < x i) := fun h' => hjmin k h' hkj
          have h4 : y i ≤ x k → x i ≤ x k := fun h' => by
            by_contra h5; exact h3 ⟨h, h', by omega⟩
          simp only [hk, true_and]
          split_ifs <;> omega
        · simp [hk]
    have h1 : (∑ k : Fin m, if k = i then 1 else 0) = 1 := by simp
    rw [h1] at key
    have := hc n (y i)
    omega
  · rw [ite_eq_right hcond] at hs
    have := hc n t
    omega

lemma le_of_cnt {m : ℕ} {y : Fin m → ℕ} : ∀ (w : ℕ) (x : Fin m → ℕ), wt x = w →
    (∀ u, mult x u = mult y u) → (∀ n c, cnt y n c ≤ cnt x n c) → BruhatLE x y := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro x hw hm hc
    by_cases hne : x = y
    · subst hne; exact Relation.ReflTransGen.refl
    · obtain ⟨i, j, hij, hlt, h⟩ := exists_step hm hc hne
      have hst : BruhatStep x (x ∘ Equiv.swap i j) := ⟨i, j, hij, hlt, rfl⟩
      refine Relation.ReflTransGen.head hst (ih _ (hw ▸ wt_step hst) _ rfl ?_ h)
      intro u
      rw [← hm u]
      exact Equiv.sum_comp (Equiv.swap i j) (fun k : Fin m => if x k = u then 1 else 0)

/-! ### A certificate for values of the Möbius function -/

open Classical in
lemma mu_eq_of_cert {P : Type} [PartialOrder P] [LocallyFiniteOrder P] [Finite P] (a b : P)
    (g : P → ℤ)
    (h : ∀ z, a ≤ z → z ≤ b → ∑ x ∈ Finset.Icc a z, g x = if a = z then 1 else 0) :
    ∀ z, a ≤ z → z ≤ b → IncidenceAlgebra.mu ℤ a z = g z := by
  intro z
  haveI : WellFoundedLT P := Finite.to_wellFoundedLT
  induction z using WellFoundedLT.induction with
  | _ z ih =>
    intro haz hzb
    have h1 := h z haz hzb
    have h2 := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) a z
    rw [← Finset.Ico_insert_right haz, Finset.sum_insert Finset.right_notMem_Ico] at h1 h2
    have h3 : ∑ x ∈ Finset.Ico a z, IncidenceAlgebra.mu ℤ a x = ∑ x ∈ Finset.Ico a z, g x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_Ico] at hx
      exact ih x hx.2 hx.1 (hx.2.le.trans hzb)
    rw [h3] at h2
    linarith

/-! ### The counterexample -/

/-- The poset `{s_0, ..., s_8}` whose only relations are `s_1 ≻ s_2`, `s_3 ≻ s_4`, `s_6 ≻ s_7`. -/
structure Pt where
  /-- the position of the point -/
  pos : Fin 9

/-- the strict relations of `Pt`, on positions: `a ≺ b` -/
def ptLT (a b : Fin 9) : Prop := (a = 2 ∧ b = 1) ∨ (a = 4 ∧ b = 3) ∨ (a = 7 ∧ b = 6)

instance : DecidableRel ptLT := fun a b => by unfold ptLT; infer_instance

/-- the order of `Pt`, on positions -/
def ptLE (a b : Fin 9) : Prop := a = b ∨ ptLT a b

instance : DecidableRel ptLE := fun a b => by unfold ptLE; infer_instance

lemma ptLE_trans : ∀ a b c, ptLE a b → ptLE b c → ptLE a c := by decide +kernel
lemma ptLE_antisymm : ∀ a b, ptLE a b → ptLE b a → a = b := by decide +kernel

instance : PartialOrder Pt where
  le a b := ptLE a.pos b.pos
  le_refl a := Or.inl rfl
  le_trans a b c := ptLE_trans _ _ _
  le_antisymm a b h h' := by
    cases a; cases b; exact congrArg Pt.mk (ptLE_antisymm _ _ h h')

lemma pos_inj : Function.Injective Pt.pos := fun a b h => by
  cases a; cases b; exact congrArg Pt.mk h

instance : Finite Pt := Finite.of_injective Pt.pos pos_inj

lemma pt_lt (a b : Pt) : a < b ↔ ptLT a.pos b.pos := by
  have key : ∀ x y : Fin 9, (ptLE x y ∧ ¬ ptLE y x) ↔ ptLT x y := by decide +kernel
  rw [lt_iff_le_not_ge]
  exact key a.pos b.pos

lemma arb : IsArborescent Pt.pos where
  injective := pos_inj
  reversing := fun s t h => by
    have key : ∀ x y : Fin 9, ptLT x y → y < x := by decide +kernel
    exact key _ _ ((pt_lt _ _).1 h)
  consistent := fun s t r h1 h2 h => by
    have key : ∀ x y z : Fin 9, x < y → y < z → ptLT z x → ptLT z y := by decide +kernel
    exact (pt_lt _ _).2 (key _ _ _ h1 h2 ((pt_lt _ _).1 h))

/-- the partition `(6,5,5,4,3,3,2,2,1)` of `31` -/
def lam : Nat.Partition 31 where
  parts := {6, 5, 5, 4, 3, 3, 2, 2, 1}
  parts_pos := by intro i hi; simp at hi; omega
  parts_sum := by decide

lemma dom_iff (d : Fin 9 → ℕ) :
    IsDominant Pt.pos d ↔ (d 2 ≤ d 1 ∧ d 4 ≤ d 3 ∧ d 7 ≤ d 6) := by
  constructor
  · intro h
    exact ⟨h.2 ⟨1⟩ ⟨2⟩ ((pt_lt _ _).2 (by decide)), h.2 ⟨3⟩ ⟨4⟩ ((pt_lt _ _).2 (by decide)),
      h.2 ⟨6⟩ ⟨7⟩ ((pt_lt _ _).2 (by decide))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun l hl => absurd ⟨⟨l⟩, rfl⟩ hl, ?_⟩
    rintro ⟨s⟩ ⟨t⟩ h
    rw [pt_lt] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only at h h' <;> subst h <;> subst h' <;>
      assumption

lemma ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

/-- count of entries at least `c` in a list -/
def cl (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => bif Nat.ble c x then cl c l + 1 else cl c l

/-- the counts for prefixes of length `1..8` and thresholds `2..6` -/
def sig (l : List ℕ) : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8].flatMap fun n => [2, 3, 4, 5, 6].map fun c => cl c (l.take n)

/-- entrywise `≥` for lists -/
def geb : List ℕ → List ℕ → Bool
  | x :: l, y :: l' => bif Nat.ble y x then geb l l' else false
  | _, _ => true

/-- the bottom of the interval -/
def aL : List ℕ := [5, 6, 3, 3, 2, 4, 5, 1, 2]
/-- the top of the interval -/
def bL : List ℕ := [3, 5, 2, 4, 1, 3, 6, 2, 5]

/-- part of the table `T` -/
def T1 : List (List ℕ × List ℕ × ℤ) := [
  ([3, 5, 2, 4, 1, 3, 6, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -2),
  ([3, 5, 2, 4, 1, 3, 6, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 2, 4, 1, 5, 6, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 5, 2, 4, 1, 5, 6, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 4, 1, 6, 3, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 4, 1, 6, 5, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 2, 4, 1, 6, 5, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 2, 4, 2, 3, 6, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 4, 2, 5, 6, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 5, 2, 4, 2, 6, 3, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 4, 2, 6, 5, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 2, 4, 3, 1, 6, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 4, 3, 1, 6, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 2, 4, 3, 2, 6, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 4, 3, 5, 6, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 4, 3, 6, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 2, 4, 3, 6, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 2, 5, 1, 3, 6, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 2, 5, 1, 3, 6, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 5, 1, 4, 6, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 5, 2, 5, 1, 4, 6, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 5, 2, 3, 6, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 2, 5, 2, 4, 6, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 5, 2, 5, 3, 1, 6, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 2, 5, 3, 1, 6, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 5, 3, 2, 6, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 2, 5, 3, 4, 6, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 6, 1, 3, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 6, 1, 3, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 2, 6, 1, 3, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1)]

/-- part of the table `T` -/
def T2 : List (List ℕ × List ℕ × ℤ) := [
  ([3, 5, 2, 6, 1, 4, 3, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 2, 6, 1, 4, 5, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 2, 6, 1, 4, 5, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 2, 6, 2, 3, 4, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 6, 2, 3, 5, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 2, 6, 2, 4, 3, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 6, 2, 4, 5, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 2, 6, 3, 1, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 6, 3, 1, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 2, 6, 3, 1, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 2, 6, 3, 2, 4, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 2, 6, 3, 2, 5, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 2, 6, 3, 4, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 6, 3, 4, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 4, 1, 2, 6, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 3, 4, 1, 2, 6, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 3, 4, 1, 5, 6, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 4, 1, 6, 2, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 3, 4, 1, 6, 5, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 4, 2, 1, 6, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 3, 4, 2, 1, 6, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 3, 4, 2, 2, 6, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 3, 4, 2, 5, 6, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 4, 2, 6, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 3, 4, 2, 6, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 5, 1, 2, 6, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 3, 5, 1, 2, 6, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 5, 1, 4, 6, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 5, 2, 1, 6, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 3, 5, 2, 1, 6, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1)]

/-- part of the table `T` -/
def T3 : List (List ℕ × List ℕ × ℤ) := [
  ([3, 5, 3, 5, 2, 2, 6, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 3, 5, 2, 4, 6, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 6, 1, 2, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 3, 6, 1, 2, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 3, 6, 1, 2, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 6, 1, 4, 2, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 3, 6, 1, 4, 5, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 6, 2, 1, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 3, 6, 2, 1, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 3, 6, 2, 1, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 6, 2, 2, 4, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 3, 6, 2, 2, 5, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 3, 6, 2, 4, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 3, 6, 2, 4, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 4, 2, 1, 3, 6, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 4, 2, 1, 3, 6, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 4, 2, 1, 5, 6, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 5, 4, 2, 1, 5, 6, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 4, 2, 1, 6, 3, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 2, 1, 6, 5, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 4, 2, 1, 6, 5, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 4, 2, 2, 3, 6, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 4, 2, 2, 5, 6, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 5, 4, 2, 2, 6, 3, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 2, 2, 6, 5, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 4, 3, 1, 2, 6, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 3, 1, 2, 6, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 4, 3, 1, 5, 6, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 4, 3, 1, 6, 2, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 3, 1, 6, 5, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0)]

/-- part of the table `T` -/
def T4 : List (List ℕ × List ℕ × ℤ) := [
  ([3, 5, 4, 3, 2, 1, 6, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 4, 3, 2, 1, 6, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 4, 3, 2, 2, 6, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 4, 3, 2, 5, 6, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 4, 3, 2, 6, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 3, 2, 6, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 5, 2, 1, 3, 6, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 5, 2, 1, 3, 6, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 5, 2, 1, 4, 6, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 5, 5, 2, 1, 4, 6, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 5, 2, 2, 3, 6, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 5, 2, 2, 4, 6, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 5, 5, 3, 1, 2, 6, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 5, 3, 1, 2, 6, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 5, 3, 1, 4, 6, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 5, 3, 2, 1, 6, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 5, 3, 2, 1, 6, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 5, 3, 2, 2, 6, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 5, 3, 2, 4, 6, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 2, 4, 1, 3, 5, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 2, 4, 1, 3, 5, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 2, 4, 1, 5, 3, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 4, 1, 5, 5, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 6, 2, 4, 1, 5, 5, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 2, 4, 2, 3, 5, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 4, 2, 5, 3, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 2, 4, 2, 5, 5, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 6, 2, 4, 3, 1, 5, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 2, 4, 3, 1, 5, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 2, 4, 3, 2, 5, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0)]

/-- part of the table `T` -/
def T5 : List (List ℕ × List ℕ × ℤ) := [
  ([3, 6, 2, 4, 3, 5, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 2, 4, 3, 5, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 2, 5, 1, 3, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 5, 1, 3, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 6, 2, 5, 1, 3, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 2, 5, 1, 4, 3, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 5, 1, 4, 5, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 6, 2, 5, 1, 4, 5, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 2, 5, 2, 3, 4, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 2, 5, 2, 3, 5, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 6, 2, 5, 2, 4, 3, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 2, 5, 2, 4, 5, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 6, 2, 5, 3, 1, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 5, 3, 1, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 6, 2, 5, 3, 1, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 2, 5, 3, 2, 4, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 2, 5, 3, 2, 5, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 6, 2, 5, 3, 4, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 2, 5, 3, 4, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 3, 4, 1, 2, 5, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 1, 2, 5, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 4, 1, 5, 2, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 1, 5, 5, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 4, 2, 1, 5, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 2, 1, 5, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 4, 2, 2, 5, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 2, 5, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 2, 5, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 5, 1, 2, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 1, 2, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0)]

/-- part of the table `T` -/
def T6 : List (List ℕ × List ℕ × ℤ) := [
  ([3, 6, 3, 5, 1, 2, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 5, 1, 4, 2, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 1, 4, 5, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 5, 2, 1, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 2, 1, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 6, 3, 5, 2, 1, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 5, 2, 2, 4, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 2, 2, 5, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 6, 3, 5, 2, 4, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 2, 4, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 4, 2, 1, 3, 5, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 4, 2, 1, 3, 5, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 4, 2, 1, 5, 3, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 4, 2, 1, 5, 5, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 6, 4, 2, 1, 5, 5, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 4, 2, 2, 3, 5, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 4, 2, 2, 5, 3, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 4, 2, 2, 5, 5, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 6, 4, 3, 1, 2, 5, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 4, 3, 1, 2, 5, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 4, 3, 1, 5, 2, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 4, 3, 1, 5, 5, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 4, 3, 2, 1, 5, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 4, 3, 2, 1, 5, 5, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 4, 3, 2, 2, 5, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 4, 3, 2, 5, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 4, 3, 2, 5, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 5, 2, 1, 3, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 5, 2, 1, 3, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 6, 5, 2, 1, 3, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0)]

/-- part of the table `T` -/
def T7 : List (List ℕ × List ℕ × ℤ) := [
  ([3, 6, 5, 2, 1, 4, 3, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 5, 2, 1, 4, 5, 2, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 6, 5, 2, 1, 4, 5, 3, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 5, 2, 2, 3, 4, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 5, 2, 2, 3, 5, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 6, 5, 2, 2, 4, 3, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 5, 2, 2, 4, 5, 1, 3],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 6, 5, 3, 1, 2, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 5, 3, 1, 2, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 6, 5, 3, 1, 2, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 5, 3, 1, 4, 2, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 5, 3, 1, 4, 5, 2, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 5, 3, 2, 1, 4, 2, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 5, 3, 2, 1, 5, 2, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 6, 5, 3, 2, 1, 5, 4, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 5, 3, 2, 2, 4, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 5, 3, 2, 2, 5, 1, 4],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 6, 5, 3, 2, 4, 2, 1, 5],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 5, 3, 2, 4, 5, 1, 2],
    [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 2, 3, 1, 3, 6, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 2, 3, 1, 3, 6, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 2, 3, 1, 5, 6, 2, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([4, 5, 2, 3, 1, 5, 6, 3, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 2, 3, 1, 6, 3, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 2, 3, 1, 6, 5, 2, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([4, 5, 2, 3, 1, 6, 5, 3, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([4, 5, 2, 3, 2, 3, 6, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 2, 3, 2, 5, 6, 1, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([4, 5, 2, 3, 2, 6, 3, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 2, 3, 2, 6, 5, 1, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1)]

/-- part of the table `T` -/
def T8 : List (List ℕ × List ℕ × ℤ) := [
  ([4, 5, 2, 3, 3, 1, 6, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 2, 3, 3, 1, 6, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([4, 5, 2, 3, 3, 2, 6, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 2, 3, 3, 5, 6, 1, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 2, 3, 3, 6, 2, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 2, 3, 3, 6, 5, 1, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 3, 2, 1, 3, 6, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 3, 2, 1, 3, 6, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 2, 1, 5, 6, 2, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([4, 5, 3, 2, 1, 5, 6, 3, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 2, 1, 6, 3, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 3, 2, 1, 6, 5, 2, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([4, 5, 3, 2, 1, 6, 5, 3, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 2, 2, 3, 6, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 3, 2, 2, 5, 6, 1, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([4, 5, 3, 2, 2, 6, 3, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 3, 2, 2, 6, 5, 1, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([4, 5, 3, 3, 1, 2, 6, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 3, 3, 1, 2, 6, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([4, 5, 3, 3, 1, 5, 6, 2, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 3, 1, 6, 2, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 3, 3, 1, 6, 5, 2, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 3, 3, 2, 1, 6, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 3, 3, 2, 1, 6, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 3, 3, 2, 2, 6, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 3, 3, 2, 5, 6, 1, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 3, 2, 6, 2, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 3, 3, 2, 6, 5, 1, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 2, 3, 1, 3, 5, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 2, 3, 1, 3, 5, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1)]

/-- part of the table `T` -/
def T9 : List (List ℕ × List ℕ × ℤ) := [
  ([4, 6, 2, 3, 1, 5, 3, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 2, 3, 1, 5, 5, 2, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([4, 6, 2, 3, 1, 5, 5, 3, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([4, 6, 2, 3, 2, 3, 5, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 2, 3, 2, 5, 3, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 2, 3, 2, 5, 5, 1, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([4, 6, 2, 3, 3, 1, 5, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 2, 3, 3, 1, 5, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([4, 6, 2, 3, 3, 2, 5, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 2, 3, 3, 5, 2, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 2, 3, 3, 5, 5, 1, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 3, 2, 1, 3, 5, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 3, 2, 1, 3, 5, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([4, 6, 3, 2, 1, 5, 3, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 3, 2, 1, 5, 5, 2, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([4, 6, 3, 2, 1, 5, 5, 3, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 6, 3, 2, 2, 3, 5, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 3, 2, 2, 5, 3, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 3, 2, 2, 5, 5, 1, 3],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([4, 6, 3, 3, 1, 2, 5, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 3, 3, 1, 2, 5, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([4, 6, 3, 3, 1, 5, 2, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 3, 3, 1, 5, 5, 2, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 3, 3, 2, 1, 5, 2, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 3, 3, 2, 1, 5, 5, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 3, 3, 2, 2, 5, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 3, 3, 2, 5, 2, 1, 5],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 3, 3, 2, 5, 5, 1, 2],
    [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 4, 1, 3, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 2, 4, 1, 3, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0)]

/-- part of the table `T` -/
def T10 : List (List ℕ × List ℕ × ℤ) := [
  ([5, 3, 2, 4, 1, 5, 6, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 4, 1, 5, 6, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 4, 1, 6, 3, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 2, 4, 1, 6, 5, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 4, 1, 6, 5, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 4, 2, 3, 6, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 4, 2, 5, 6, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 4, 2, 6, 3, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 4, 2, 6, 5, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 4, 3, 1, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 4, 3, 1, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 3, 2, 4, 3, 2, 6, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 2, 4, 3, 5, 6, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 4, 3, 6, 2, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 2, 4, 3, 6, 5, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 5, 1, 3, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 2, 5, 1, 3, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 5, 1, 4, 6, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 5, 1, 4, 6, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 5, 2, 3, 6, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 2, 5, 2, 4, 6, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 5, 3, 1, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 3, 2, 5, 3, 1, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 5, 3, 2, 6, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 3, 2, 5, 3, 4, 6, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 6, 1, 3, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 2, 6, 1, 3, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 2, 6, 1, 3, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 6, 1, 4, 3, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 2, 6, 1, 4, 5, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0)]

/-- part of the table `T` -/
def T11 : List (List ℕ × List ℕ × ℤ) := [
  ([5, 3, 2, 6, 1, 4, 5, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 6, 2, 3, 4, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 6, 2, 3, 5, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 2, 6, 2, 4, 3, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 6, 2, 4, 5, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 6, 3, 1, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 6, 3, 1, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 3, 2, 6, 3, 1, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 6, 3, 2, 4, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 2, 6, 3, 2, 5, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 3, 2, 6, 3, 4, 2, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 2, 6, 3, 4, 5, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 4, 1, 2, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 3, 4, 1, 2, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 3, 3, 4, 1, 5, 6, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 4, 1, 6, 2, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 3, 4, 1, 6, 5, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 4, 2, 1, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 3, 4, 2, 1, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 3, 3, 4, 2, 2, 6, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 3, 4, 2, 5, 6, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 4, 2, 6, 2, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 3, 4, 2, 6, 5, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 5, 1, 2, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 3, 5, 1, 2, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 5, 1, 4, 6, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 5, 2, 1, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 3, 3, 5, 2, 1, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 5, 2, 2, 6, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 3, 3, 5, 2, 4, 6, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1)]

/-- part of the table `T` -/
def T12 : List (List ℕ × List ℕ × ℤ) := [
  ([5, 3, 3, 6, 1, 2, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 3, 6, 1, 2, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 3, 6, 1, 2, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 6, 1, 4, 2, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 3, 6, 1, 4, 5, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 6, 2, 1, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 3, 6, 2, 1, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 3, 3, 6, 2, 1, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 6, 2, 2, 4, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 3, 6, 2, 2, 5, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 3, 3, 6, 2, 4, 2, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 3, 6, 2, 4, 5, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 4, 2, 3, 1, 3, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 4, 2, 3, 1, 3, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 2, 3, 1, 5, 6, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 4, 2, 3, 1, 5, 6, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 4, 2, 3, 1, 6, 3, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 4, 2, 3, 1, 6, 5, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 4, 2, 3, 1, 6, 5, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 4, 2, 3, 2, 3, 6, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 2, 3, 2, 5, 6, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 4, 2, 3, 2, 6, 3, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 2, 3, 2, 6, 5, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 4, 2, 3, 3, 1, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 4, 2, 3, 3, 1, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 2, 3, 3, 2, 6, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 2, 3, 3, 5, 6, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 4, 2, 3, 3, 6, 2, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 2, 3, 3, 6, 5, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 4, 3, 2, 1, 3, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1)]

/-- part of the table `T` -/
def T13 : List (List ℕ × List ℕ × ℤ) := [
  ([5, 4, 3, 2, 1, 3, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 2, 1, 5, 6, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 4, 3, 2, 1, 5, 6, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 2, 1, 6, 3, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 3, 2, 1, 6, 5, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 4, 3, 2, 1, 6, 5, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 2, 2, 3, 6, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 3, 2, 2, 5, 6, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 4, 3, 2, 2, 6, 3, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 3, 2, 2, 6, 5, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 4, 3, 3, 1, 2, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 3, 3, 1, 2, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 3, 1, 5, 6, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 4, 3, 3, 1, 6, 2, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 3, 3, 1, 6, 5, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 4, 3, 3, 2, 1, 6, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 4, 3, 3, 2, 1, 6, 5, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 3, 2, 2, 6, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 3, 3, 2, 5, 6, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 4, 3, 3, 2, 6, 2, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 3, 3, 2, 6, 5, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 5, 2, 3, 1, 3, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 5, 2, 3, 1, 3, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 5, 2, 3, 1, 4, 6, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 5, 2, 3, 1, 4, 6, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 5, 2, 3, 2, 3, 6, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 5, 2, 3, 2, 4, 6, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 5, 2, 3, 3, 1, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 5, 2, 3, 3, 1, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 5, 2, 3, 3, 2, 6, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1)]

/-- part of the table `T` -/
def T14 : List (List ℕ × List ℕ × ℤ) := [
  ([5, 5, 2, 3, 3, 4, 6, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 5, 3, 2, 1, 3, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 5, 3, 2, 1, 3, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 5, 3, 2, 1, 4, 6, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 5, 3, 2, 1, 4, 6, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 5, 3, 2, 2, 3, 6, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 5, 3, 2, 2, 4, 6, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 5, 3, 3, 1, 2, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 5, 3, 3, 1, 2, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 5, 3, 3, 1, 4, 6, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 5, 3, 3, 2, 1, 6, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 5, 3, 3, 2, 1, 6, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 5, 3, 3, 2, 2, 6, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 5, 3, 3, 2, 4, 6, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 2, 3, 1, 3, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 6, 2, 3, 1, 3, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 6, 2, 3, 1, 3, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 2, 3, 1, 4, 3, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 6, 2, 3, 1, 4, 5, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 6, 2, 3, 1, 4, 5, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 6, 2, 3, 2, 3, 4, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 2, 3, 2, 3, 5, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 6, 2, 3, 2, 4, 3, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 2, 3, 2, 4, 5, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 6, 2, 3, 3, 1, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 6, 2, 3, 3, 1, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 6, 2, 3, 3, 1, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 6, 2, 3, 3, 2, 4, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 2, 3, 3, 2, 5, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 6, 2, 3, 3, 4, 2, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1)]

/-- part of the table `T` -/
def T15 : List (List ℕ × List ℕ × ℤ) := [
  ([5, 6, 2, 3, 3, 4, 5, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 3, 2, 1, 3, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 3, 2, 1, 3, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 6, 3, 2, 1, 3, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 6, 3, 2, 1, 4, 3, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 3, 2, 1, 4, 5, 2, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 6, 3, 2, 1, 4, 5, 3, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 6, 3, 2, 2, 3, 4, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 3, 2, 2, 3, 5, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 6, 3, 2, 2, 4, 3, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 3, 2, 2, 4, 5, 1, 3],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 6, 3, 3, 1, 2, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 3, 3, 1, 2, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 6, 3, 3, 1, 2, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 6, 3, 3, 1, 4, 2, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 3, 3, 1, 4, 5, 2, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 3, 3, 2, 1, 4, 2, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 6, 3, 3, 2, 1, 5, 2, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 6, 3, 3, 2, 1, 5, 4, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 3, 3, 2, 2, 4, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 3, 3, 2, 2, 5, 1, 4],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 6, 3, 3, 2, 4, 2, 1, 5],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 3, 3, 2, 4, 5, 1, 2],
    [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1)]

/-- The interval `[a,b]`: compositions, their prefix counts, and the values `μ(a, ·)`. -/
def T : List (List ℕ × List ℕ × ℤ) :=
  T1 ++ T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7 ++ T8 ++
  T9 ++ T10 ++ T11 ++ T12 ++ T13 ++ T14 ++ T15

/-- test for a prefix of an element of the interval -/
def ok (p : List ℕ) : Bool :=
  ([2, 3, 4, 5, 6].all fun c =>
    Nat.ble (cl c (bL.take p.length)) (cl c p) && Nat.ble (cl c p) (cl c (aL.take p.length))) &&
  (bif p.length == 3 || p.length == 5 || p.length == 8 then
    Nat.ble (p.getD (p.length - 1) 0) (p.getD (p.length - 2) 0) else true)

/-- all prefixes of length `n` passing the test -/
def enum : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (enum n).flatMap fun p =>
      ([1, 2, 3, 4, 5, 6].map fun v => p ++ [v]).filter ok

/-- partial sum of the certificate below `s` -/
def below (s : List ℕ) : List (List ℕ × List ℕ × ℤ) → ℤ
  | [] => 0
  | x :: l => if x.2.2 = 0 then below s l else
      bif geb x.2.1 s then x.2.2 + below s l else below s l

lemma enum_eq : enum 9 = T.map Prod.fst := by decide +kernel

lemma T_sig : ∀ x ∈ T, x.2.1 = sig x.1 := by decide +kernel

lemma T_nodup : (T.map Prod.fst).Nodup := by
  have h : ((T.map Prod.fst).map (fun l => l.foldl (fun s d => 10 * s + d) 0)).Pairwise (· < ·) := by
    rw [← List.isChain_iff_pairwise]
    decide +kernel
  exact List.Nodup.of_map _ (h.imp (fun h => ne_of_lt h))

lemma T_good : ∀ x ∈ T, x.1.length = 9 ∧ (x.1 : Multiset ℕ) = lam.parts ∧
    x.1.getD 2 0 ≤ x.1.getD 1 0 ∧ x.1.getD 4 0 ≤ x.1.getD 3 0 ∧ x.1.getD 7 0 ≤ x.1.getD 6 0 := by
  decide +kernel

lemma T_sum1 : ∀ z ∈ T1, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum2 : ∀ z ∈ T2, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum3 : ∀ z ∈ T3, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum4 : ∀ z ∈ T4, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum5 : ∀ z ∈ T5, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum6 : ∀ z ∈ T6, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum7 : ∀ z ∈ T7, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum8 : ∀ z ∈ T8, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum9 : ∀ z ∈ T9, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum10 : ∀ z ∈ T10, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum11 : ∀ z ∈ T11, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum12 : ∀ z ∈ T12, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum13 : ∀ z ∈ T13, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum14 : ∀ z ∈ T14, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum15 : ∀ z ∈ T15, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum : ∀ z ∈ T, below z.2.1 T = if z.1 = aL then 1 else 0 := by
  intro z hz
  simp only [T, List.mem_append] at hz
  rcases hz with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact T_sum1 z h
  · exact T_sum2 z h
  · exact T_sum3 z h
  · exact T_sum4 z h
  · exact T_sum5 z h
  · exact T_sum6 z h
  · exact T_sum7 z h
  · exact T_sum8 z h
  · exact T_sum9 z h
  · exact T_sum10 z h
  · exact T_sum11 z h
  · exact T_sum12 z h
  · exact T_sum13 z h
  · exact T_sum14 z h
  · exact T_sum15 z h

lemma T_ge : ∀ x ∈ T, geb (sig aL) x.2.1 = true := by decide +kernel

lemma T_a : aL ∈ T.map Prod.fst := by decide +kernel

lemma T_b : (bL, sig bL, (-2 : ℤ)) ∈ T := by decide +kernel

attribute [irreducible] T

lemma below_eq (s : List ℕ) (L : List (List ℕ × List ℕ × ℤ)) :
    below s L = (L.map fun x => if geb x.2.1 s = true then x.2.2 else 0).sum := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    simp only [below, List.map_cons, List.sum_cons, ih]
    by_cases h0 : x.2.2 = 0
    · simp [h0]
    · by_cases h1 : geb x.2.1 s = true
      · simp [h0, h1]
      · simp [h0, h1]

lemma cl_eq {m : ℕ} (d : Fin m → ℕ) (n c : ℕ) : cl c ((List.ofFn d).take n) = cnt d n c := by
  induction m generalizing n with
  | zero => simp [cl, cnt]
  | succ m ih =>
    cases n with
    | zero => simp [cl, cnt]
    | succ n =>
      rw [List.ofFn_succ, List.take_succ_cons]
      unfold cnt
      rw [Fin.sum_univ_succ]
      have h := ih (fun i => d i.succ) n
      unfold cnt at h
      have e : ∀ k : Fin m, ((k.succ.val < n + 1 ∧ c ≤ d k.succ) ↔ (k.val < n ∧ c ≤ d k.succ)) := by
        intro k; simp
      simp only [e, ← h, cl]
      by_cases hc : c ≤ d 0
      · have : Nat.ble c (d 0) = true := ble_iff.2 hc
        simp [this, hc]; omega
      · have : Nat.ble c (d 0) = false := by
          rw [Bool.eq_false_iff]; intro h; exact hc (ble_iff.1 h)
        simp [this, hc]

/-- a list as a function on positions -/
def toF (l : List ℕ) : Fin 9 → ℕ := fun i => l.getD i.val 0

lemma ofFn_toF {l : List ℕ} (h : l.length = 9) : List.ofFn (toF l) = l := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp [toF, List.getD, h2]

lemma rearr_iff (d : Fin 9 → ℕ) :
    IsRearrangement lam d ↔ Finset.univ.val.map d = lam.parts := by
  unfold IsRearrangement
  constructor
  · intro h
    rw [← h]
    symm
    apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
    rw [h]
    have h9 : lam.parts.card = 9 := by decide
    rw [h9]
    simp
  · intro h
    rw [h]
    decide

/-- the poset of the counterexample -/
abbrev Q : Type := DS Pt.pos lam

lemma Q_map (x : Q) : Finset.univ.val.map x.1 = lam.parts := (rearr_iff _).1 x.2.1

lemma Q_bound (x : Q) (i : Fin 9) : 1 ≤ x.1 i ∧ x.1 i ≤ 6 := by
  have h : x.1 i ∈ Finset.univ.val.map x.1 := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [Q_map] at h
  have key : ∀ u ∈ lam.parts, 1 ≤ u ∧ u ≤ 6 := by decide
  exact key _ h

lemma cnt_full (x y : Q) (n c : ℕ) (hn : 9 ≤ n) : cnt x.1 n c = cnt y.1 n c := by
  have h := (Q_map x).trans (Q_map y).symm
  have h' := congrArg (fun s : Multiset ℕ => (s.map (fun w => if c ≤ w then 1 else 0)).sum) h
  simp only [Multiset.map_map] at h'
  have e : ∀ z : Q, cnt z.1 n c = ∑ k : Fin 9, if c ≤ z.1 k then 1 else 0 := by
    intro z
    apply Finset.sum_congr rfl
    intro k _
    have : k.val < n := by omega
    simp [this]
  rw [e, e]
  exact h'

lemma geb_sig (l l' : List ℕ) (h : ∀ n c, 1 ≤ n → n ≤ 8 → cl c (l'.take n) ≤ cl c (l.take n)) :
    geb (sig l) (sig l') = true := by
  have h' : ∀ n c, 1 ≤ n → n ≤ 8 → Nat.ble (cl c (l'.take n)) (cl c (l.take n)) = true :=
    fun n c h1 h2 => ble_iff.2 (h n c h1 h2)
  simp only [sig, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, geb,
    h' 1 _ (by omega) (by omega), h' 2 _ (by omega) (by omega), h' 3 _ (by omega) (by omega),
    h' 4 _ (by omega) (by omega), h' 5 _ (by omega) (by omega), h' 6 _ (by omega) (by omega),
    h' 7 _ (by omega) (by omega), h' 8 _ (by omega) (by omega), Bool.cond_true]

lemma geb_map {α : Type} (f g : α → ℕ) (L : List α)
    (h : geb (L.map f) (L.map g) = true) : ∀ a ∈ L, g a ≤ f a := by
  induction L with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, geb] at h
    cases hb : Nat.ble (g b) (f b) with
    | false => rw [hb] at h; simp at h
    | true =>
      rw [hb] at h
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ble_iff.1 hb
      · exact ih h a ha

/-- the pairs (prefix length, threshold) used in `sig` -/
def cells : List (ℕ × ℕ) :=
  [1, 2, 3, 4, 5, 6, 7, 8].flatMap fun n => [2, 3, 4, 5, 6].map fun c => (n, c)

lemma sig_cells (l : List ℕ) : sig l = cells.map fun p => cl p.2 (l.take p.1) := rfl

lemma le_iff (x y : Q) :
    x ≤ y ↔ geb (sig (List.ofFn x.1)) (sig (List.ofFn y.1)) = true := by
  constructor
  · intro h
    apply geb_sig
    intro n c _ _
    rw [cl_eq, cl_eq]
    exact cnt_le h n c
  · intro h
    rw [sig_cells, sig_cells] at h
    have h1 := geb_map _ _ _ h
    apply le_of_cnt _ _ rfl (mult_eq ((Q_map x).trans (Q_map y).symm))
    intro n c
    by_cases hn : 9 ≤ n
    · exact (cnt_full x y n c hn).ge
    by_cases hc : c ≤ 1
    · apply Finset.sum_le_sum
      intro k _
      have := (Q_bound x k).1
      have := (Q_bound y k).1
      split_ifs <;> omega
    by_cases hc' : 7 ≤ c
    · apply Finset.sum_le_sum
      intro k _
      have := (Q_bound y k).2
      rw [ite_eq_right (by omega)]
      exact Nat.zero_le _
    by_cases hn0 : n = 0
    · subst hn0
      simp [cnt]
    · have hmem : (n, c) ∈ cells := by
        have : ∀ n : Fin 9, ∀ c : Fin 7, (n.val ≠ 0 ∧ ¬ c.val ≤ 1) → (n.val, c.val) ∈ cells := by
          decide +kernel
        exact this ⟨n, by omega⟩ ⟨c, by omega⟩ ⟨hn0, hc⟩
      have := h1 _ hmem
      simp only [cl_eq] at this
      exact this

lemma T_mem_DS (x : List ℕ × List ℕ × ℤ) (hx : x ∈ T) :
    IsRearrangement lam (toF x.1) ∧ IsDominant Pt.pos (toF x.1) := by
  obtain ⟨h1, h2, h3⟩ := T_good x hx
  refine ⟨(rearr_iff _).2 ?_, (dom_iff _).2 h3⟩
  rw [← h2, Fin.univ_val_map, ofFn_toF h1]

/-- the elements of the interval -/
def el (i : Fin T.length) : Q := ⟨toF (T.get i).1, T_mem_DS _ (List.get_mem T i)⟩

lemma ofFn_el (i : Fin T.length) : List.ofFn (el i).1 = (T.get i).1 :=
  ofFn_toF (T_good _ (List.get_mem T i)).1

lemma sig_el (i : Fin T.length) : sig (List.ofFn (el i).1) = (T.get i).2.1 := by
  rw [ofFn_el, T_sig _ (List.get_mem T i)]

lemma el_inj : Function.Injective el := by
  intro i j h
  have h1 : (T.get i).1 = (T.get j).1 := by rw [← ofFn_el, ← ofFn_el, h]
  have h2 := List.inj_on_of_nodup_map T_nodup (List.get_mem T i) (List.get_mem T j) h1
  exact (List.nodup_iff_injective_get.1 (List.Nodup.of_map _ T_nodup)) h2

lemma exists_el {l : List ℕ} (h : l ∈ T.map Prod.fst) : ∃ i, List.ofFn (el i).1 = l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact ⟨i, ofFn_el i⟩

lemma Q_ext {x y : Q} (h : List.ofFn x.1 = List.ofFn y.1) : x = y :=
  Subtype.ext (List.ofFn_injective h)

lemma mem_enum (a b x : Q) (ha : List.ofFn a.1 = aL) (hb : List.ofFn b.1 = bL)
    (h1 : a ≤ x) (h2 : x ≤ b) : ∀ n, n ≤ 9 → (List.ofFn x.1).take n ∈ enum n := by
  intro n
  induction n with
  | zero => intro _; simp [enum]
  | succ n ih =>
    intro hn
    have hlen : (List.ofFn x.1).length = 9 := by simp
    have hlen' : ((List.ofFn x.1).take (n + 1)).length = n + 1 := by
      rw [List.length_take, hlen]; omega
    have e : (List.ofFn x.1).take (n + 1) = (List.ofFn x.1).take n ++ [x.1 ⟨n, hn⟩] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      simp
    unfold enum
    rw [List.mem_flatMap]
    refine ⟨_, ih (by omega), ?_⟩
    rw [List.mem_filter]
    constructor
    · rw [e]
      apply List.mem_map_of_mem
      have := Q_bound x ⟨n, hn⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · unfold ok
      rw [hlen', Bool.and_eq_true]
      constructor
      · rw [List.all_eq_true]
        intro c _
        rw [Bool.and_eq_true, ble_iff, ble_iff, ← ha, ← hb, cl_eq, cl_eq, cl_eq]
        exact ⟨cnt_le h2 _ _, cnt_le h1 _ _⟩
      · obtain ⟨d1, d2, d3⟩ := (dom_iff _).1 x.2.2
        have g : ∀ k (hk : k < n + 1), ((List.ofFn x.1).take (n + 1)).getD k 0
            = x.1 ⟨k, by omega⟩ := by
          intro k hk
          have hk9 : k < 9 := by omega
          simp [List.getD, List.getElem?_take, hk, hk9]
        have hc : (n = 2 ∨ n = 4 ∨ n = 7) ∨ ¬ (n = 2 ∨ n = 4 ∨ n = 7) := em _
        rcases hc with (rfl | rfl | rfl) | hc
        · rw [g _ (by omega), g _ (by omega)]
          exact ble_iff.2 d1
        · rw [g _ (by omega), g _ (by omega)]
          exact ble_iff.2 d2
        · rw [g _ (by omega), g _ (by omega)]
          exact ble_iff.2 d3
        · have : (n + 1 == 3 || n + 1 == 5 || n + 1 == 8) = false := by
            simp; omega
          rw [this]; rfl

/-- The Möbius function takes the value `-2`. -/
lemma mu_value : ∃ a b : Q,
    @IncidenceAlgebra.mu ℤ Q _ _ _ (Classical.decEq _) a b = -2 := by
  classical
  obtain ⟨ia, ha⟩ := exists_el T_a
  obtain ⟨ib, hib⟩ := List.get_of_mem T_b
  have hb : List.ofFn (el ib).1 = bL := by rw [ofFn_el, hib]
  refine ⟨el ia, el ib, ?_⟩
  have hsurj : ∀ x : Q, el ia ≤ x → x ≤ el ib → ∃ i, el i = x := by
    intro x h1 h2
    have h := mem_enum _ _ x ha hb h1 h2 9 le_rfl
    rw [enum_eq, List.take_of_length_le (by simp)] at h
    obtain ⟨i, hi⟩ := exists_el h
    exact ⟨i, Q_ext hi⟩
  have hge : ∀ i, el ia ≤ el i := by
    intro i
    rw [le_iff, ha, sig_el]
    exact T_ge _ (List.get_mem T i)
  let g : Q → ℤ := fun x => if h : ∃ i, el i = x then (T.get h.choose).2.2 else 0
  have hg : ∀ i, g (el i) = (T.get i).2.2 := by
    intro i
    have h : ∃ j, el j = el i := ⟨i, rfl⟩
    have h1 : g (el i) = (T.get h.choose).2.2 := dite_eq_left h
    rw [h1, el_inj h.choose_spec]
  have hcert : ∀ z, el ia ≤ z → z ≤ el ib →
      ∑ x ∈ Finset.Icc (el ia) z, g x = if el ia = z then 1 else 0 := by
    intro z h1 h2
    obtain ⟨j, rfl⟩ := hsurj z h1 h2
    have hI : Finset.Icc (el ia) (el j)
        = (Finset.univ.filter fun i => el i ≤ el j).map ⟨el, el_inj⟩ := by
      ext x
      rw [Finset.mem_Icc, Finset.mem_map]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨i, rfl⟩ := hsurj x h3 (h4.trans h2)
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hge i, (Finset.mem_filter.1 hi).2⟩
    rw [hI, Finset.sum_map, Finset.sum_filter]
    have h3 : ∀ i, (if el i ≤ el j then g ((⟨el, el_inj⟩ : Fin T.length ↪ Q) i) else 0)
        = (fun x : List ℕ × List ℕ × ℤ =>
            if geb x.2.1 (T.get j).2.1 = true then x.2.2 else 0) (T.get i) := by
      intro i
      have : (el i ≤ el j) ↔ geb (T.get i).2.1 (T.get j).2.1 = true := by
        rw [le_iff, sig_el, sig_el]
      simp only [Function.Embedding.coeFn_mk, hg, this]
    rw [Finset.sum_congr rfl (fun i _ => h3 i)]
    have h4 := Fin.sum_univ_fun_getElem T (fun x : List ℕ × List ℕ × ℤ =>
            if geb x.2.1 (T.get j).2.1 = true then x.2.2 else 0)
    refine Eq.trans h4 ?_
    rw [← below_eq, T_sum _ (List.get_mem T j)]
    have h5 : ((T.get j).1 = aL) ↔ el ia = el j := by
      constructor
      · intro h; apply Q_ext; rw [ha, ofFn_el, h]
      · intro h; rw [← ofFn_el, ← h, ha]
    simp only [h5]
  have h := mu_eq_of_cert (el ia) (el ib) g hcert (el ib) (hge ib) le_rfl
  rw [hg, hib] at h
  convert h

/-- Conjecture 2.42 is false: for `S = {s_0,...,s_8}` with the relations `s_1 ≻ s_2`, `s_3 ≻ s_4`,
`s_6 ≻ s_7` and the partition `(6,5,5,4,3,3,2,2,1)` the Möbius function takes the value `-2`. -/
theorem solution : ¬ Statement := by
  intro hS
  obtain ⟨a, b, h⟩ := mu_value
  have h1 := hS Pt 9 Pt.pos arb 31 lam a b
  rw [show IncidenceAlgebra.mu ℤ a b = -2 by convert h] at h1
  simp at h1

end Swarm
