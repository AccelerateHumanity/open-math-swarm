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

/-- a list of small numbers packed into one number, five bits each -/
def pk : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 32 * pk l

/-- the number with guard bit `16` in each of `n` blocks of five bits -/
def guard : ℕ → ℕ
  | 0 => 0
  | n + 1 => 16 + 32 * guard n

lemma pk_le_guard : ∀ l : List ℕ, (∀ d ∈ l, d < 16) → pk l ≤ guard l.length
  | [], _ => le_rfl
  | d :: l, h => by
    have h1 := h d List.mem_cons_self
    have h2 := pk_le_guard l (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [pk, guard, List.length_cons]
    omega

lemma land_split (u U H : ℕ) (hu : u < 32) :
    Nat.land (u + 32 * U) (16 + 32 * H) = 16 + 32 * H ↔ 16 ≤ u ∧ Nat.land U H = H := by
  change (u + 32 * U) &&& (16 + 32 * H) = 16 + 32 * H ↔ 16 ≤ u ∧ U &&& H = H
  have hd := Nat.and_div_two_pow (a := u + 32 * U) (b := 16 + 32 * H) (n := 5)
  have hm := Nat.and_mod_two_pow (a := u + 32 * U) (b := 16 + 32 * H) (n := 5)
  have e1 : (u + 32 * U) / 2 ^ 5 = U := by omega
  have e2 : (16 + 32 * H) / 2 ^ 5 = H := by omega
  have e3 : (u + 32 * U) % 2 ^ 5 = u := by omega
  have e4 : (16 + 32 * H) % 2 ^ 5 = 16 := by omega
  rw [e1, e2] at hd
  rw [e3, e4] at hm
  have key : ∀ u < 32, (u &&& 16 = 16 ↔ 16 ≤ u) := by decide +kernel
  rw [← key u hu]
  constructor
  · intro h
    rw [h] at hd hm
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    rw [h1] at hm
    rw [h2] at hd
    omega

lemma guard_test : ∀ l l' : List ℕ, l.length = l'.length → (∀ d ∈ l, d < 16) →
    (∀ d ∈ l', d < 16) → (Nat.land (pk l + guard l.length - pk l') (guard l.length)
      = guard l.length ↔ List.Forall₂ (fun x y => y ≤ x) l l')
  | [], [], _, _, _ => by simp [pk, guard]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: l, y :: l', h, h1, h2 => by
    have hl : l.length = l'.length := by simpa using h
    have hx := h1 x List.mem_cons_self
    have hy := h2 y List.mem_cons_self
    have h1' : ∀ d ∈ l, d < 16 := fun e he => h1 e (List.mem_cons_of_mem _ he)
    have h2' : ∀ d ∈ l', d < 16 := fun e he => h2 e (List.mem_cons_of_mem _ he)
    have ih := guard_test l l' hl h1' h2'
    have hle := pk_le_guard l' h2'
    rw [← hl] at hle
    rw [List.forall₂_cons, ← ih]
    simp only [pk, guard, List.length_cons]
    have e : x + 32 * pk l + (16 + 32 * guard l.length) - (y + 32 * pk l')
        = (x + 16 - y) + 32 * (pk l + guard l.length - pk l') := by omega
    rw [e, land_split _ _ _ (by omega)]
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨by omega, h4⟩
    · rintro ⟨h3, h4⟩; exact ⟨by omega, h4⟩

/-- the guard for the 40 counts in `sig` -/
def G40 : ℕ := 829387377682059497053915918627696827108233803242731785962000

/-- entrywise comparison of packed lists of 40 counts -/
def geb (p q : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add p G40) q) G40) G40

lemma guard_eq : guard 40 = G40 := by decide +kernel

lemma test_gen (G p q : ℕ) : Nat.beq (Nat.land (Nat.sub (Nat.add p G) q) G) G = true ↔
    Nat.land (p + G - q) G = G := by
  rw [Nat.beq_eq]
  exact Iff.rfl

lemma geb_iff_land (p q : ℕ) : geb p q = true ↔ Nat.land (p + G40 - q) G40 = G40 := by
  unfold geb
  exact test_gen G40 p q

attribute [irreducible] G40 geb

/-- number of entries of `L` that are below `q` -/
def nb (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: l => bif geb p q then Nat.succ (nb q l) else nb q l

/-- the bottom of the interval -/
def aL : List ℕ := [5, 6, 3, 3, 2, 4, 5, 1, 2]
/-- the top of the interval -/
def bL : List ℕ := [3, 5, 2, 4, 1, 3, 6, 2, 5]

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

/-- everything that has to be checked by computation about the table `T` of the interval, and the
lists `Tp`, `Tn` of its elements with positive and negative value -/
structure Cert (T : List (List ℕ × ℕ × ℤ)) (Tp Tn : List ℕ) : Prop where
  enum_eq : enum 9 = T.map Prod.fst
  T_sig : ∀ x ∈ T, x.2.1 = pk (sig x.1)
  T_nodup : (T.map Prod.fst).Nodup
  T_good : ∀ x ∈ T, x.1.length = 9 ∧ (x.1 : Multiset ℕ) = lam.parts ∧
    x.1.getD 2 0 ≤ x.1.getD 1 0 ∧ x.1.getD 4 0 ≤ x.1.getD 3 0 ∧ x.1.getD 7 0 ≤ x.1.getD 6 0
  Tp_eq : Tp = T.flatMap fun x => List.replicate x.2.2.toNat x.2.1
  Tn_eq : Tn = T.flatMap fun x => List.replicate (-x.2.2).toNat x.2.1
  T_sum : ∀ z ∈ T, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0
  T_ge : ∀ x ∈ T, geb (pk (sig aL)) x.2.1 = true
  T_a : aL ∈ T.map Prod.fst
  T_b : (bL, pk (sig bL), (-2 : ℤ)) ∈ T



lemma nb_append (q : ℕ) (L L' : List ℕ) : nb q (L ++ L') = nb q L + nb q L' := by
  induction L with
  | nil => simp [nb]
  | cons p l ih =>
    cases h : geb p q <;> simp only [List.cons_append, nb, h, ih, cond_true, cond_false] <;> omega

lemma nb_replicate (q p k : ℕ) : nb q (List.replicate k p) = if geb p q = true then k else 0 := by
  induction k with
  | zero => simp [nb]
  | succ k ih =>
    cases h : geb p q <;> simp [List.replicate_succ, nb, h, ih]

lemma below_eq (q : ℕ) (L : List (List ℕ × ℕ × ℤ)) :
    (L.map fun x => if geb x.2.1 q = true then x.2.2 else 0).sum
      = (nb q (L.flatMap fun x => List.replicate x.2.2.toNat x.2.1) : ℤ)
        - nb q (L.flatMap fun x => List.replicate (-x.2.2).toNat x.2.1) := by
  induction L with
  | nil => simp [nb]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, nb_append, nb_replicate, ih]
    split_ifs <;> push_cast <;> omega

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

/-- the pairs (prefix length, threshold) used in `sig` -/
def cells : List (ℕ × ℕ) :=
  [1, 2, 3, 4, 5, 6, 7, 8].flatMap fun n => [2, 3, 4, 5, 6].map fun c => (n, c)

lemma sig_cells (l : List ℕ) : sig l = cells.map fun p => cl p.2 (l.take p.1) := rfl

lemma sig_length (l : List ℕ) : (sig l).length = 40 := rfl

lemma sig_lt (x : Q) : ∀ d ∈ sig (List.ofFn x.1), d < 16 := by
  intro d hd
  rw [sig_cells] at hd
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hd
  rw [cl_eq]
  have : cnt x.1 p.1 p.2 ≤ ∑ _k : Fin 9, 1 := by
    apply Finset.sum_le_sum
    intro k _
    split_ifs <;> omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

lemma geb_iff (x y : Q) :
    geb (pk (sig (List.ofFn x.1))) (pk (sig (List.ofFn y.1))) = true ↔
      ∀ p ∈ cells, cl p.2 ((List.ofFn y.1).take p.1) ≤ cl p.2 ((List.ofFn x.1).take p.1) := by
  have h := guard_test (sig (List.ofFn x.1)) (sig (List.ofFn y.1)) rfl (sig_lt x) (sig_lt y)
  rw [sig_length, guard_eq] at h
  rw [geb_iff_land, h, sig_cells, sig_cells, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]

lemma le_iff (x y : Q) :
    x ≤ y ↔ geb (pk (sig (List.ofFn x.1))) (pk (sig (List.ofFn y.1))) = true := by
  rw [geb_iff]
  constructor
  · intro h p _
    rw [cl_eq, cl_eq]
    exact cnt_le h _ _
  · intro h1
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

section
variable {T : List (List ℕ × ℕ × ℤ)} {Tp Tn : List ℕ} (C : Cert T Tp Tn)
include C

lemma T_mem_DS (x : List ℕ × ℕ × ℤ) (hx : x ∈ T) :
    IsRearrangement lam (toF x.1) ∧ IsDominant Pt.pos (toF x.1) := by
  obtain ⟨h1, h2, h3⟩ := C.T_good x hx
  refine ⟨(rearr_iff _).2 ?_, (dom_iff _).2 h3⟩
  rw [← h2, Fin.univ_val_map, ofFn_toF h1]

/-- the elements of the interval -/
def el (i : Fin T.length) : Q := ⟨toF (T.get i).1, (T_mem_DS C) _ (List.get_mem T i)⟩

lemma ofFn_el (i : Fin T.length) : List.ofFn ((el C) i).1 = (T.get i).1 :=
  ofFn_toF (C.T_good _ (List.get_mem T i)).1

lemma sig_el (i : Fin T.length) : pk (sig (List.ofFn ((el C) i).1)) = (T.get i).2.1 := by
  rw [(ofFn_el C), C.T_sig _ (List.get_mem T i)]

lemma el_inj : Function.Injective (el C) := by
  intro i j h
  have h1 : (T.get i).1 = (T.get j).1 := by rw [← (ofFn_el C), ← (ofFn_el C), h]
  have h2 := List.inj_on_of_nodup_map C.T_nodup (List.get_mem T i) (List.get_mem T j) h1
  exact (List.nodup_iff_injective_get.1 (List.Nodup.of_map _ C.T_nodup)) h2

lemma exists_el {l : List ℕ} (h : l ∈ T.map Prod.fst) : ∃ i, List.ofFn ((el C) i).1 = l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact ⟨i, (ofFn_el C) i⟩

/-- The Möbius function takes the value `-2`. -/
lemma mu_value : ∃ a b : Q,
    @IncidenceAlgebra.mu ℤ Q _ _ _ (Classical.decEq _) a b = -2 := by
  classical
  obtain ⟨ia, ha⟩ := (exists_el C) C.T_a
  obtain ⟨ib, hib⟩ := List.get_of_mem C.T_b
  have hb : List.ofFn ((el C) ib).1 = bL := by rw [(ofFn_el C), hib]
  refine ⟨(el C) ia, (el C) ib, ?_⟩
  have hsurj : ∀ x : Q, (el C) ia ≤ x → x ≤ (el C) ib → ∃ i, (el C) i = x := by
    intro x h1 h2
    have h := mem_enum _ _ x ha hb h1 h2 9 le_rfl
    rw [C.enum_eq, List.take_of_length_le (by simp)] at h
    obtain ⟨i, hi⟩ := (exists_el C) h
    exact ⟨i, Q_ext hi⟩
  have hge : ∀ i, (el C) ia ≤ (el C) i := by
    intro i
    rw [le_iff, ha, (sig_el C)]
    exact C.T_ge _ (List.get_mem T i)
  let g : Q → ℤ := fun x => if h : ∃ i, (el C) i = x then (T.get h.choose).2.2 else 0
  have hg : ∀ i, g ((el C) i) = (T.get i).2.2 := by
    intro i
    have h : ∃ j, (el C) j = (el C) i := ⟨i, rfl⟩
    have h1 : g ((el C) i) = (T.get h.choose).2.2 := dite_eq_left h
    rw [h1, (el_inj C) h.choose_spec]
  have hcert : ∀ z, (el C) ia ≤ z → z ≤ (el C) ib →
      ∑ x ∈ Finset.Icc ((el C) ia) z, g x = if (el C) ia = z then 1 else 0 := by
    intro z h1 h2
    obtain ⟨j, rfl⟩ := hsurj z h1 h2
    have hI : Finset.Icc ((el C) ia) ((el C) j)
        = (Finset.univ.filter fun i => (el C) i ≤ (el C) j).map ⟨(el C), (el_inj C)⟩ := by
      ext x
      rw [Finset.mem_Icc, Finset.mem_map]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨i, rfl⟩ := hsurj x h3 (h4.trans h2)
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hge i, (Finset.mem_filter.1 hi).2⟩
    rw [hI, Finset.sum_map, Finset.sum_filter]
    have h3 : ∀ i, (if (el C) i ≤ (el C) j then g ((⟨(el C), (el_inj C)⟩ : Fin T.length ↪ Q) i) else 0)
        = (fun x : List ℕ × ℕ × ℤ =>
            if geb x.2.1 (T.get j).2.1 = true then x.2.2 else 0) (T.get i) := by
      intro i
      have : ((el C) i ≤ (el C) j) ↔ geb (T.get i).2.1 (T.get j).2.1 = true := by
        rw [le_iff, (sig_el C), (sig_el C)]
      simp only [Function.Embedding.coeFn_mk, hg, this]
    rw [Finset.sum_congr rfl (fun i _ => h3 i)]
    have h4 := Fin.sum_univ_fun_getElem T (fun x : List ℕ × ℕ × ℤ =>
            if geb x.2.1 (T.get j).2.1 = true then x.2.2 else 0)
    refine Eq.trans h4 ?_
    rw [below_eq, ← C.Tp_eq, ← C.Tn_eq, C.T_sum _ (List.get_mem T j)]
    have h5 : ((T.get j).1 = aL) ↔ (el C) ia = (el C) j := by
      constructor
      · intro h; apply Q_ext; rw [ha, (ofFn_el C), h]
      · intro h; rw [← (ofFn_el C), ← h, ha]
    by_cases h6 : (el C) ia = (el C) j
    · rw [ite_eq_left (h5.2 h6), ite_eq_left h6]; push_cast; ring
    · rw [ite_eq_right (fun h => h6 (h5.1 h)), ite_eq_right h6]; push_cast; ring
  have h := mu_eq_of_cert ((el C) ia) ((el C) ib) g hcert ((el C) ib) (hge ib) le_rfl
  rw [hg, hib] at h
  convert h

end

/-! ### The table -/

/-- part of the table `T` -/
def T1 : List (List ℕ × ℕ × ℤ) := [
  ([3, 5, 2, 4, 1, 3, 6, 2, 5],
    53510483628549016612056541587169834464708547074567398490145, -2),
  ([3, 5, 2, 4, 1, 3, 6, 5, 2],
    55130331415244261135341314394867711271793554326715465990177, 1),
  ([3, 5, 2, 4, 1, 5, 6, 2, 3],
    55128798967932950715755470222606230111541617028027981496353, 1),
  ([3, 5, 2, 4, 1, 5, 6, 3, 2],
    55130331463473816604613828569633380420725235767150165098529, 0),
  ([3, 5, 2, 4, 1, 6, 3, 2, 5],
    53510483628549062650899656522460187205439434163079335641121, 1),
  ([3, 5, 2, 4, 1, 6, 5, 2, 3],
    55128798967932995317245867283852513182978162324750993457185, 0),
  ([3, 5, 2, 4, 1, 6, 5, 3, 2],
    55130331463473861206104225630879663492161781063873177059361, -1),
  ([3, 5, 2, 4, 2, 3, 6, 1, 5],
    53510483628550443859791782844183660658839147797129455468577, 1),
  ([3, 5, 2, 4, 2, 5, 6, 1, 3],
    55128798967934377963490711479620056305672217750590038474785, -1),
  ([3, 5, 2, 4, 2, 6, 3, 1, 5],
    53510483628550489898634897779474013399570034885641392619553, 0),
  ([3, 5, 2, 4, 2, 6, 5, 1, 3],
    55128798967934422564981108540866339377108763047313050435617, 0),
  ([3, 5, 2, 4, 3, 1, 6, 2, 5],
    53510483628549016612056541629002304272240117323958604267553, 1),
  ([3, 5, 2, 4, 3, 1, 6, 5, 2],
    55130331415244261135341314436700181079325124576106671767585, -1),
  ([3, 5, 2, 4, 3, 2, 6, 1, 5],
    53510483628550443859791782884748479866142488645023958040609, 0),
  ([3, 5, 2, 4, 3, 5, 6, 1, 2],
    55130331463520915779876790051089644827035059611698045386785, 0),
  ([3, 5, 2, 4, 3, 6, 2, 1, 5],
    53510483628550489899996027287722586460726874163262968037409, -1),
  ([3, 5, 2, 4, 3, 6, 5, 1, 2],
    55130331463520960381367187112335927898471604908421057347617, 1),
  ([3, 5, 2, 5, 1, 3, 6, 2, 4],
    55079759109163740591400998772029718280297898229441375502369, 1),
  ([3, 5, 2, 5, 1, 3, 6, 4, 2],
    55130331462012314923726824223925678483357316620473434374177, 0),
  ([3, 5, 2, 5, 1, 4, 6, 2, 3],
    55128798967932950715755511760982336330201930652273514381345, -1),
  ([3, 5, 2, 5, 1, 4, 6, 3, 2],
    55130331463473816604613870108009486639385549391395697983521, 0),
  ([3, 5, 2, 5, 2, 3, 6, 1, 4],
    55079759109165167839136240029043544474428498952003432480801, -1),
  ([3, 5, 2, 5, 2, 4, 6, 1, 3],
    55128798967934377963490753017996162524332531374835571359777, 1),
  ([3, 5, 2, 5, 3, 1, 6, 2, 4],
    55079759109163740591400998813862188087829468478832581279777, 0),
  ([3, 5, 2, 5, 3, 1, 6, 4, 2],
    55130331462012314923726824265758148290888886869864640151585, 0),
  ([3, 5, 2, 5, 3, 2, 6, 1, 4],
    55079759109165167839136240069608363681731839799897935052833, 0),
  ([3, 5, 2, 5, 3, 4, 6, 1, 2],
    55130331463520915779876831589465751045695373235943578271777, 0),
  ([3, 5, 2, 6, 1, 3, 4, 2, 5],
    53510483628549062607344884322991569097917834011915589779489, 1),
  ([3, 5, 2, 6, 1, 3, 5, 2, 4],
    55079759109163785192892725061311400348864479502021439782945, 0),
  ([3, 5, 2, 6, 1, 3, 5, 4, 2],
    55130331462012359525218550513207360551923897893053498654753, -1)]

/-- part of the table `T` -/
def T2 : List (List ℕ × ℕ × ℤ) := [
  ([3, 5, 2, 6, 1, 4, 3, 2, 5],
    53510483628549062650901027288871692421229783763181920845857, -1),
  ([3, 5, 2, 6, 1, 4, 5, 2, 3],
    55128798967932995317247238050264018398768511924853578661921, 0),
  ([3, 5, 2, 6, 1, 4, 5, 3, 2],
    55130331463473861206105596397291168707952130663975762264097, 1),
  ([3, 5, 2, 6, 2, 3, 4, 1, 5],
    53510483628550489855080125580005395292048434734477646757921, 0),
  ([3, 5, 2, 6, 2, 3, 5, 1, 4],
    55079759109165212440627966318325226542995080224583496761377, 0),
  ([3, 5, 2, 6, 2, 4, 3, 1, 5],
    53510483628550489898636268545885518615360384485743977824289, 0),
  ([3, 5, 2, 6, 2, 4, 5, 1, 3],
    55128798967934422564982479307277844592899112647415635640353, 0),
  ([3, 5, 2, 6, 3, 1, 4, 2, 5],
    53510483628549062607344884364824038905449404261306795556897, 0),
  ([3, 5, 2, 6, 3, 1, 5, 2, 4],
    55079759109163785192892725103143870156396049751412645560353, -1),
  ([3, 5, 2, 6, 3, 1, 5, 4, 2],
    55130331462012359525218550555039830359455468142444704432161, 1),
  ([3, 5, 2, 6, 3, 2, 4, 1, 5],
    53510483628550489855080125620570214499351775582372149329953, -1),
  ([3, 5, 2, 6, 3, 2, 5, 1, 4],
    55079759109165212440627966358890045750298421072477999333409, 1),
  ([3, 5, 2, 6, 3, 4, 2, 1, 5],
    53510483628550489899997398054134091676517223763365553242145, 1),
  ([3, 5, 2, 6, 3, 4, 5, 1, 2],
    55130331463520960381368557878747433114261954508523642552353, -1),
  ([3, 5, 3, 4, 1, 2, 6, 2, 5],
    53510483628549016612056541627734654880937743565888094732321, 1),
  ([3, 5, 3, 4, 1, 2, 6, 5, 2],
    55130331415244261135341314435432531688022750818036162232353, 0),
  ([3, 5, 3, 4, 1, 5, 6, 2, 2],
    55130331463519488532141548794075819841830314532562182078497, -1),
  ([3, 5, 3, 4, 1, 6, 2, 2, 5],
    53510483628549062652260786030708761475522129084127104729121, -1),
  ([3, 5, 3, 4, 1, 6, 5, 2, 2],
    55130331463519533133631945855322102913266859829285194039329, 1),
  ([3, 5, 3, 4, 2, 1, 6, 2, 5],
    53510483628549016612056541629002305481165972967384797937697, 0),
  ([3, 5, 3, 4, 2, 1, 6, 5, 2],
    55130331415244261135341314436700182288250980219532865437729, 0),
  ([3, 5, 3, 4, 2, 2, 6, 1, 5],
    53510483628550443859791782884748481075068344288450151710753, -1),
  ([3, 5, 3, 4, 2, 5, 6, 1, 2],
    55130331463520915779876790051089646035960915255124239056929, 1),
  ([3, 5, 3, 4, 2, 6, 2, 1, 5],
    53510483628550489899996027287722587669652729806689161707553, 1),
  ([3, 5, 3, 4, 2, 6, 5, 1, 2],
    55130331463520960381367187112335929107397460551847251017761, -1),
  ([3, 5, 3, 5, 1, 2, 6, 2, 4],
    55079759109163740591400998812594538696527094720762071744545, 0),
  ([3, 5, 3, 5, 1, 2, 6, 4, 2],
    55130331462012314923726824264490498899586513111794130616353, -1),
  ([3, 5, 3, 5, 1, 4, 6, 2, 2],
    55130331463519488532141590332451926060490628156807714963489, 1),
  ([3, 5, 3, 5, 2, 1, 6, 2, 4],
    55079759109163740591400998813862189296755324122258774949921, -1),
  ([3, 5, 3, 5, 2, 1, 6, 4, 2],
    55130331462012314923726824265758149499814742513290833821729, 1)]

/-- part of the table `T` -/
def T3 : List (List ℕ × ℕ × ℤ) := [
  ([3, 5, 3, 5, 2, 2, 6, 1, 4],
    55079759109165167839136240069608364890657695443324128722977, 1),
  ([3, 5, 3, 5, 2, 4, 6, 1, 2],
    55130331463520915779876831589465752254621228879369771941921, -1),
  ([3, 5, 3, 6, 1, 2, 4, 2, 5],
    53510483628549062607344884363556389514147030503236286021665, -1),
  ([3, 5, 3, 6, 1, 2, 5, 2, 4],
    55079759109163785192892725101876220765093675993342136025121, 0),
  ([3, 5, 3, 6, 1, 2, 5, 4, 2],
    55130331462012359525218550553772180968153094384374194896929, 1),
  ([3, 5, 3, 6, 1, 4, 2, 2, 5],
    53510483628549062652262156797120266691312478684229689933857, 1),
  ([3, 5, 3, 6, 1, 4, 5, 2, 2],
    55130331463519533133633316621733608129057209429387779244065, -1),
  ([3, 5, 3, 6, 2, 1, 4, 2, 5],
    53510483628549062607344884364824040114375259904732989227041, 0),
  ([3, 5, 3, 6, 2, 1, 5, 2, 4],
    55079759109163785192892725103143871365321905394838839230497, 1),
  ([3, 5, 3, 6, 2, 1, 5, 4, 2],
    55130331462012359525218550555039831568381323785870898102305, -1),
  ([3, 5, 3, 6, 2, 2, 4, 1, 5],
    53510483628550489855080125620570215708277631225798343000097, 1),
  ([3, 5, 3, 6, 2, 2, 5, 1, 4],
    55079759109165212440627966358890046959224276715904193003553, -1),
  ([3, 5, 3, 6, 2, 4, 2, 1, 5],
    53510483628550489899997398054134092885443079406791746912289, -1),
  ([3, 5, 3, 6, 2, 4, 5, 1, 2],
    55130331463520960381368557878747434323187810151949836222497, 1),
  ([3, 5, 4, 2, 1, 3, 6, 2, 5],
    53510483628549016612056541587169834464709736024869024301089, 1),
  ([3, 5, 4, 2, 1, 3, 6, 5, 2],
    55130331415244261135341314394867711271794743277017091801121, 0),
  ([3, 5, 4, 2, 1, 5, 6, 2, 3],
    55128798967932950715755470222606230111542805978329607307297, -1),
  ([3, 5, 4, 2, 1, 5, 6, 3, 2],
    55130331463473816604613828569633380420726424717451790909473, 0),
  ([3, 5, 4, 2, 1, 6, 3, 2, 5],
    53510483628549062650899656522460187205440623113380961452065, 0),
  ([3, 5, 4, 2, 1, 6, 5, 2, 3],
    55128798967932995317245867283852513182979351275052619268129, 0),
  ([3, 5, 4, 2, 1, 6, 5, 3, 2],
    55130331463473861206104225630879663492162970014174802870305, 0),
  ([3, 5, 4, 2, 2, 3, 6, 1, 5],
    53510483628550443859791782844183660658840336747431081279521, -1),
  ([3, 5, 4, 2, 2, 5, 6, 1, 3],
    55128798967934377963490711479620056305673406700891664285729, 1),
  ([3, 5, 4, 2, 2, 6, 3, 1, 5],
    53510483628550489898634897779474013399571223835943018430497, 0),
  ([3, 5, 4, 2, 2, 6, 5, 1, 3],
    55128798967934422564981108540866339377109951997614676246561, 0),
  ([3, 5, 4, 3, 1, 2, 6, 2, 5],
    53510483628549016612056541627734654880938896487392701579297, 0),
  ([3, 5, 4, 3, 1, 2, 6, 5, 2],
    55130331415244261135341314435432531688023903739540769079329, -1),
  ([3, 5, 4, 3, 1, 5, 6, 2, 2],
    55130331463519488532141548794075819841831467454066788925473, 1),
  ([3, 5, 4, 3, 1, 6, 2, 2, 5],
    53510483628549062652260786030708761475523282005631711576097, 0),
  ([3, 5, 4, 3, 1, 6, 5, 2, 2],
    55130331463519533133631945855322102913268012750789800886305, 0)]

/-- part of the table `T` -/
def T4 : List (List ℕ × ℕ × ℤ) := [
  ([3, 5, 4, 3, 2, 1, 6, 2, 5],
    53510483628549016612056541629002305481167125888889404784673, -1),
  ([3, 5, 4, 3, 2, 1, 6, 5, 2],
    55130331415244261135341314436700182288252133141037472284705, 1),
  ([3, 5, 4, 3, 2, 2, 6, 1, 5],
    53510483628550443859791782884748481075069497209954758557729, 1),
  ([3, 5, 4, 3, 2, 5, 6, 1, 2],
    55130331463520915779876790051089646035962068176628845903905, -1),
  ([3, 5, 4, 3, 2, 6, 2, 1, 5],
    53510483628550489899996027287722587669653882728193768554529, 0),
  ([3, 5, 4, 3, 2, 6, 5, 1, 2],
    55130331463520960381367187112335929107398613473351857864737, 0),
  ([3, 5, 5, 2, 1, 3, 6, 2, 4],
    55079759109163740591400998772029718280335980667890420416545, -1),
  ([3, 5, 5, 2, 1, 3, 6, 4, 2],
    55130331462012314923726824223925678483395399058922479288353, 0),
  ([3, 5, 5, 2, 1, 4, 6, 2, 3],
    55128798967932950715755511760982336330240013090722559295521, 1),
  ([3, 5, 5, 2, 1, 4, 6, 3, 2],
    55130331463473816604613870108009486639423631829844742897697, 0),
  ([3, 5, 5, 2, 2, 3, 6, 1, 4],
    55079759109165167839136240029043544474466581390452477394977, 1),
  ([3, 5, 5, 2, 2, 4, 6, 1, 3],
    55128798967934377963490753017996162524370613813284616273953, -1),
  ([3, 5, 5, 3, 1, 2, 6, 2, 4],
    55079759109163740591400998812594538696565141130414097694753, 0),
  ([3, 5, 5, 3, 1, 2, 6, 4, 2],
    55130331462012314923726824264490498899624559521446156566561, 1),
  ([3, 5, 5, 3, 1, 4, 6, 2, 2],
    55130331463519488532141590332451926060528674566459740913697, -1),
  ([3, 5, 5, 3, 2, 1, 6, 2, 4],
    55079759109163740591400998813862189296793370531910800900129, 1),
  ([3, 5, 5, 3, 2, 1, 6, 4, 2],
    55130331462012314923726824265758149499852788922942859771937, -1),
  ([3, 5, 5, 3, 2, 2, 6, 1, 4],
    55079759109165167839136240069608364890695741852976154673185, -1),
  ([3, 5, 5, 3, 2, 4, 6, 1, 2],
    55130331463520915779876831589465752254659275289021797892129, 1),
  ([3, 6, 2, 4, 1, 3, 5, 2, 5],
    53510483628549061213548267876451516534455720003049246162977, 1),
  ([3, 6, 2, 4, 1, 3, 5, 5, 2],
    55130331415244305736833040684149393341540727255197313663009, -1),
  ([3, 6, 2, 4, 1, 5, 3, 2, 5],
    53510483628549062650900985750495586203750061794838171353121, 0),
  ([3, 6, 2, 4, 1, 5, 5, 2, 3],
    55128798967932995317247196511887912181288789956509829169185, -1),
  ([3, 6, 2, 4, 1, 5, 5, 3, 2],
    55130331463473861206105554858915062490472408695632012771361, 1),
  ([3, 6, 2, 4, 2, 3, 5, 1, 5],
    53510483628550488461283509133465342728586320725611303141409, 0),
  ([3, 6, 2, 4, 2, 5, 3, 1, 5],
    53510483628550489898636227007509412397880662517400228331553, -1),
  ([3, 6, 2, 4, 2, 5, 5, 1, 3],
    55128798967934422564982437768901738375419390679071886147617, 1),
  ([3, 6, 2, 4, 3, 1, 5, 2, 5],
    53510483628549061213548267918283986341987290252440451940385, -1),
  ([3, 6, 2, 4, 3, 1, 5, 5, 2],
    55130331415244305736833040725981863149072297504588519440417, 1),
  ([3, 6, 2, 4, 3, 2, 5, 1, 5],
    53510483628550488461283509174030161935889661573505805713441, 0)]

/-- part of the table `T` -/
def T5 : List (List ℕ × ℕ × ℤ) := [
  ([3, 6, 2, 4, 3, 5, 2, 1, 5],
    53510483628550489899997356515757985459037501795021803749409, 1),
  ([3, 6, 2, 4, 3, 5, 5, 1, 2],
    55130331463520960381368516340371326896782232540179893059617, -1),
  ([3, 6, 2, 5, 1, 3, 4, 2, 5],
    53510483628549062607344884322991569099098425667817373171745, 0),
  ([3, 6, 2, 5, 1, 3, 5, 2, 4],
    55079759109163785192892725061311400350045071157923223175201, -1),
  ([3, 6, 2, 5, 1, 3, 5, 4, 2],
    55130331462012359525218550513207360553104489548955282047009, 1),
  ([3, 6, 2, 5, 1, 4, 3, 2, 5],
    53510483628549062650901027288871692422410375419083704238113, 0),
  ([3, 6, 2, 5, 1, 4, 5, 2, 3],
    55128798967932995317247238050264018399949103580755362054177, 1),
  ([3, 6, 2, 5, 1, 4, 5, 3, 2],
    55130331463473861206105596397291168709132722319877545656353, -1),
  ([3, 6, 2, 5, 2, 3, 4, 1, 5],
    53510483628550489855080125580005395293229026390379430150177, -1),
  ([3, 6, 2, 5, 2, 3, 5, 1, 4],
    55079759109165212440627966318325226544175671880485280153633, 1),
  ([3, 6, 2, 5, 2, 4, 3, 1, 5],
    53510483628550489898636268545885518616540976141645761216545, 1),
  ([3, 6, 2, 5, 2, 4, 5, 1, 3],
    55128798967934422564982479307277844594079704303317419032609, -1),
  ([3, 6, 2, 5, 3, 1, 4, 2, 5],
    53510483628549062607344884364824038906629995917208578949153, 0),
  ([3, 6, 2, 5, 3, 1, 5, 2, 4],
    55079759109163785192892725103143870157576641407314428952609, 1),
  ([3, 6, 2, 5, 3, 1, 5, 4, 2],
    55130331462012359525218550555039830360636059798346487824417, -1),
  ([3, 6, 2, 5, 3, 2, 4, 1, 5],
    53510483628550489855080125620570214500532367238273932722209, 1),
  ([3, 6, 2, 5, 3, 2, 5, 1, 4],
    55079759109165212440627966358890045751479012728379782725665, -1),
  ([3, 6, 2, 5, 3, 4, 2, 1, 5],
    53510483628550489899997398054134091677697815419267336634401, -1),
  ([3, 6, 2, 5, 3, 4, 5, 1, 2],
    55130331463520960381368557878747433115442546164425425944609, 1),
  ([3, 6, 3, 4, 1, 2, 5, 2, 5],
    53510483628549061213548267917016336950684916494369942405153, 0),
  ([3, 6, 3, 4, 1, 2, 5, 5, 2],
    55130331415244305736833040724714213757769923746518009905185, 0),
  ([3, 6, 3, 4, 1, 5, 2, 2, 5],
    53510483628549062652262115258744160473832756715885940441121, 0),
  ([3, 6, 3, 4, 1, 5, 5, 2, 2],
    55130331463519533133633275083357501911577487461044029751329, 0),
  ([3, 6, 3, 4, 2, 1, 5, 2, 5],
    53510483628549061213548267918283987550913145895866645610529, 0),
  ([3, 6, 3, 4, 2, 1, 5, 5, 2],
    55130331415244305736833040725981864357998153148014713110561, 0),
  ([3, 6, 3, 4, 2, 2, 5, 1, 5],
    53510483628550488461283509174030163144815517216931999383585, 0),
  ([3, 6, 3, 4, 2, 5, 2, 1, 5],
    53510483628550489899997356515757986667963357438447997419553, 0),
  ([3, 6, 3, 4, 2, 5, 5, 1, 2],
    55130331463520960381368516340371328105708088183606086729761, 0),
  ([3, 6, 3, 5, 1, 2, 4, 2, 5],
    53510483628549062607344884363556389515327622159138069413921, 0),
  ([3, 6, 3, 5, 1, 2, 5, 2, 4],
    55079759109163785192892725101876220766274267649243919417377, 0)]

/-- part of the table `T` -/
def T6 : List (List ℕ × ℕ × ℤ) := [
  ([3, 6, 3, 5, 1, 2, 5, 4, 2],
    55130331462012359525218550553772180969333686040275978289185, 0),
  ([3, 6, 3, 5, 1, 4, 2, 2, 5],
    53510483628549062652262156797120266692493070340131473326113, 0),
  ([3, 6, 3, 5, 1, 4, 5, 2, 2],
    55130331463519533133633316621733608130237801085289562636321, 0),
  ([3, 6, 3, 5, 2, 1, 4, 2, 5],
    53510483628549062607344884364824040115555851560634772619297, 0),
  ([3, 6, 3, 5, 2, 1, 5, 2, 4],
    55079759109163785192892725103143871366502497050740622622753, 0),
  ([3, 6, 3, 5, 2, 1, 5, 4, 2],
    55130331462012359525218550555039831569561915441772681494561, 0),
  ([3, 6, 3, 5, 2, 2, 4, 1, 5],
    53510483628550489855080125620570215709458222881700126392353, 0),
  ([3, 6, 3, 5, 2, 2, 5, 1, 4],
    55079759109165212440627966358890046960404868371805976395809, 0),
  ([3, 6, 3, 5, 2, 4, 2, 1, 5],
    53510483628550489899997398054134092886623671062693530304545, 0),
  ([3, 6, 3, 5, 2, 4, 5, 1, 2],
    55130331463520960381368557878747434324368401807851619614753, 0),
  ([3, 6, 4, 2, 1, 3, 5, 2, 5],
    53510483628549061213548267876451516534456908953350871973921, 0),
  ([3, 6, 4, 2, 1, 3, 5, 5, 2],
    55130331415244305736833040684149393341541916205498939473953, 0),
  ([3, 6, 4, 2, 1, 5, 3, 2, 5],
    53510483628549062650900985750495586203751250745139797164065, -1),
  ([3, 6, 4, 2, 1, 5, 5, 2, 3],
    55128798967932995317247196511887912181289978906811454980129, 1),
  ([3, 6, 4, 2, 1, 5, 5, 3, 2],
    55130331463473861206105554858915062490473597645933638582305, 0),
  ([3, 6, 4, 2, 2, 3, 5, 1, 5],
    53510483628550488461283509133465342728587509675912928952353, 0),
  ([3, 6, 4, 2, 2, 5, 3, 1, 5],
    53510483628550489898636227007509412397881851467701854142497, 1),
  ([3, 6, 4, 2, 2, 5, 5, 1, 3],
    55128798967934422564982437768901738375420579629373511958561, -1),
  ([3, 6, 4, 3, 1, 2, 5, 2, 5],
    53510483628549061213548267917016336950686069415874549252129, -1),
  ([3, 6, 4, 3, 1, 2, 5, 5, 2],
    55130331415244305736833040724714213757771076668022616752161, 1),
  ([3, 6, 4, 3, 1, 5, 2, 2, 5],
    53510483628549062652262115258744160473833909637390547288097, 1),
  ([3, 6, 4, 3, 1, 5, 5, 2, 2],
    55130331463519533133633275083357501911578640382548636598305, -1),
  ([3, 6, 4, 3, 2, 1, 5, 2, 5],
    53510483628549061213548267918283987550914298817371252457505, 1),
  ([3, 6, 4, 3, 2, 1, 5, 5, 2],
    55130331415244305736833040725981864357999306069519319957537, -1),
  ([3, 6, 4, 3, 2, 2, 5, 1, 5],
    53510483628550488461283509174030163144816670138436606230561, 0),
  ([3, 6, 4, 3, 2, 5, 2, 1, 5],
    53510483628550489899997356515757986667964510359952604266529, -1),
  ([3, 6, 4, 3, 2, 5, 5, 1, 2],
    55130331463520960381368516340371328105709241105110693576737, 1),
  ([3, 6, 5, 2, 1, 3, 4, 2, 5],
    53510483628549062607344884322991569099136508106266418085921, -1),
  ([3, 6, 5, 2, 1, 3, 5, 2, 4],
    55079759109163785192892725061311400350083153596372268089377, 1),
  ([3, 6, 5, 2, 1, 3, 5, 4, 2],
    55130331462012359525218550513207360553142571987404326961185, 0)]

/-- part of the table `T` -/
def T7 : List (List ℕ × ℕ × ℤ) := [
  ([3, 6, 5, 2, 1, 4, 3, 2, 5],
    53510483628549062650901027288871692422448457857532749152289, 1),
  ([3, 6, 5, 2, 1, 4, 5, 2, 3],
    55128798967932995317247238050264018399987186019204406968353, -1),
  ([3, 6, 5, 2, 1, 4, 5, 3, 2],
    55130331463473861206105596397291168709170804758326590570529, 0),
  ([3, 6, 5, 2, 2, 3, 4, 1, 5],
    53510483628550489855080125580005395293267108828828475064353, 1),
  ([3, 6, 5, 2, 2, 3, 5, 1, 4],
    55079759109165212440627966318325226544213754318934325067809, -1),
  ([3, 6, 5, 2, 2, 4, 3, 1, 5],
    53510483628550489898636268545885518616579058580094806130721, -1),
  ([3, 6, 5, 2, 2, 4, 5, 1, 3],
    55128798967934422564982479307277844594117786741766463946785, 1),
  ([3, 6, 5, 3, 1, 2, 4, 2, 5],
    53510483628549062607344884363556389515365668568790095364129, 1),
  ([3, 6, 5, 3, 1, 2, 5, 2, 4],
    55079759109163785192892725101876220766312314058895945367585, 0),
  ([3, 6, 5, 3, 1, 2, 5, 4, 2],
    55130331462012359525218550553772180969371732449928004239393, -1),
  ([3, 6, 5, 3, 1, 4, 2, 2, 5],
    53510483628549062652262156797120266692531116749783499276321, -1),
  ([3, 6, 5, 3, 1, 4, 5, 2, 2],
    55130331463519533133633316621733608130275847494941588586529, 1),
  ([3, 6, 5, 3, 2, 1, 4, 2, 5],
    53510483628549062607344884364824040115593897970286798569505, 0),
  ([3, 6, 5, 3, 2, 1, 5, 2, 4],
    55079759109163785192892725103143871366540543460392648572961, -1),
  ([3, 6, 5, 3, 2, 1, 5, 4, 2],
    55130331462012359525218550555039831569599961851424707444769, 1),
  ([3, 6, 5, 3, 2, 2, 4, 1, 5],
    53510483628550489855080125620570215709496269291352152342561, -1),
  ([3, 6, 5, 3, 2, 2, 5, 1, 4],
    55079759109165212440627966358890046960442914781458002346017, 1),
  ([3, 6, 5, 3, 2, 4, 2, 1, 5],
    53510483628550489899997398054134092886661717472345556254753, 1),
  ([3, 6, 5, 3, 2, 4, 5, 1, 2],
    55130331463520960381368557878747434324406448217503645564961, -1),
  ([4, 5, 2, 3, 1, 3, 6, 2, 5],
    53510483628549016612056541587169834464709699996106365076513, 1),
  ([4, 5, 2, 3, 1, 3, 6, 5, 2],
    55130331415244261135341314394867711271794707248254432576545, -1),
  ([4, 5, 2, 3, 1, 5, 6, 2, 3],
    55128798967932950715755470222606230111542769949566948082721, 0),
  ([4, 5, 2, 3, 1, 5, 6, 3, 2],
    55130331463473816604613828569633380420726388688689131684897, 0),
  ([4, 5, 2, 3, 1, 6, 3, 2, 5],
    53510483628549062650899656522460187205440587084618302227489, 0),
  ([4, 5, 2, 3, 1, 6, 5, 2, 3],
    55128798967932995317245867283852513182979315246289960043553, -1),
  ([4, 5, 2, 3, 1, 6, 5, 3, 2],
    55130331463473861206104225630879663492162933985412143645729, 1),
  ([4, 5, 2, 3, 2, 3, 6, 1, 5],
    53510483628550443859791782844183660658840300718668422054945, 0),
  ([4, 5, 2, 3, 2, 5, 6, 1, 3],
    55128798967934377963490711479620056305673370672129005061153, 0),
  ([4, 5, 2, 3, 2, 6, 3, 1, 5],
    53510483628550489898634897779474013399571187807180359205921, -1),
  ([4, 5, 2, 3, 2, 6, 5, 1, 3],
    55128798967934422564981108540866339377109915968852017021985, 1)]

/-- part of the table `T` -/
def T8 : List (List ℕ × ℕ × ℤ) := [
  ([4, 5, 2, 3, 3, 1, 6, 2, 5],
    53510483628549016612056541629002304272241270245497570853921, -1),
  ([4, 5, 2, 3, 3, 1, 6, 5, 2],
    55130331415244261135341314436700181079326277497645638353953, 1),
  ([4, 5, 2, 3, 3, 2, 6, 1, 5],
    53510483628550443859791782884748479866143641566562924626977, 0),
  ([4, 5, 2, 3, 3, 5, 6, 1, 2],
    55130331463520915779876790051089644827036212533237011973153, 0),
  ([4, 5, 2, 3, 3, 6, 2, 1, 5],
    53510483628550489899996027287722586460728027084801934623777, 1),
  ([4, 5, 2, 3, 3, 6, 5, 1, 2],
    55130331463520960381367187112335927898472757829960023933985, -1),
  ([4, 5, 3, 2, 1, 3, 6, 2, 5],
    53510483628549016612056541587169834464709736024903384040481, 0),
  ([4, 5, 3, 2, 1, 3, 6, 5, 2],
    55130331415244261135341314394867711271794743277051451540513, 0),
  ([4, 5, 3, 2, 1, 5, 6, 2, 3],
    55128798967932950715755470222606230111542805978363967046689, 0),
  ([4, 5, 3, 2, 1, 5, 6, 3, 2],
    55130331463473816604613828569633380420726424717486150648865, 0),
  ([4, 5, 3, 2, 1, 6, 3, 2, 5],
    53510483628549062650899656522460187205440623113415321191457, -1),
  ([4, 5, 3, 2, 1, 6, 5, 2, 3],
    55128798967932995317245867283852513182979351275086979007521, 1),
  ([4, 5, 3, 2, 1, 6, 5, 3, 2],
    55130331463473861206104225630879663492162970014209162609697, 0),
  ([4, 5, 3, 2, 2, 3, 6, 1, 5],
    53510483628550443859791782844183660658840336747465441018913, 0),
  ([4, 5, 3, 2, 2, 5, 6, 1, 3],
    55128798967934377963490711479620056305673406700926024025121, 0),
  ([4, 5, 3, 2, 2, 6, 3, 1, 5],
    53510483628550489898634897779474013399571223835977378169889, 1),
  ([4, 5, 3, 2, 2, 6, 5, 1, 3],
    55128798967934422564981108540866339377109951997649035985953, -1),
  ([4, 5, 3, 3, 1, 2, 6, 2, 5],
    53510483628549016612056541627734654880938896487427061318689, -1),
  ([4, 5, 3, 3, 1, 2, 6, 5, 2],
    55130331415244261135341314435432531688023903739575128818721, 1),
  ([4, 5, 3, 3, 1, 5, 6, 2, 2],
    55130331463519488532141548794075819841831467454101148664865, 0),
  ([4, 5, 3, 3, 1, 6, 2, 2, 5],
    53510483628549062652260786030708761475523282005666071315489, 1),
  ([4, 5, 3, 3, 1, 6, 5, 2, 2],
    55130331463519533133631945855322102913268012750824160625697, -1),
  ([4, 5, 3, 3, 2, 1, 6, 2, 5],
    53510483628549016612056541629002305481167125888923764524065, 1),
  ([4, 5, 3, 3, 2, 1, 6, 5, 2],
    55130331415244261135341314436700182288252133141071832024097, -1),
  ([4, 5, 3, 3, 2, 2, 6, 1, 5],
    53510483628550443859791782884748481075069497209989118297121, 0),
  ([4, 5, 3, 3, 2, 5, 6, 1, 2],
    55130331463520915779876790051089646035962068176663205643297, 0),
  ([4, 5, 3, 3, 2, 6, 2, 1, 5],
    53510483628550489899996027287722587669653882728228128293921, -1),
  ([4, 5, 3, 3, 2, 6, 5, 1, 2],
    55130331463520960381367187112335929107398613473386217604129, 1),
  ([4, 6, 2, 3, 1, 3, 5, 2, 5],
    53510483628549061213548267876451516534456872924588212749345, -1),
  ([4, 6, 2, 3, 1, 3, 5, 5, 2],
    55130331415244305736833040684149393341541880176736280249377, 1)]

/-- part of the table `T` -/
def T9 : List (List ℕ × ℕ × ℤ) := [
  ([4, 6, 2, 3, 1, 5, 3, 2, 5],
    53510483628549062650900985750495586203751214716377137939489, 0),
  ([4, 6, 2, 3, 1, 5, 5, 2, 3],
    55128798967932995317247196511887912181289942878048795755553, 1),
  ([4, 6, 2, 3, 1, 5, 5, 3, 2],
    55130331463473861206105554858915062490473561617170979357729, -1),
  ([4, 6, 2, 3, 2, 3, 5, 1, 5],
    53510483628550488461283509133465342728587473647150269727777, 0),
  ([4, 6, 2, 3, 2, 5, 3, 1, 5],
    53510483628550489898636227007509412397881815438939194917921, 1),
  ([4, 6, 2, 3, 2, 5, 5, 1, 3],
    55128798967934422564982437768901738375420543600610852733985, -1),
  ([4, 6, 2, 3, 3, 1, 5, 2, 5],
    53510483628549061213548267918283986341988443173979418526753, 1),
  ([4, 6, 2, 3, 3, 1, 5, 5, 2],
    55130331415244305736833040725981863149073450426127486026785, -1),
  ([4, 6, 2, 3, 3, 2, 5, 1, 5],
    53510483628550488461283509174030161935890814495044772299809, 0),
  ([4, 6, 2, 3, 3, 5, 2, 1, 5],
    53510483628550489899997356515757985459038654716560770335777, -1),
  ([4, 6, 2, 3, 3, 5, 5, 1, 2],
    55130331463520960381368516340371326896783385461718859645985, 1),
  ([4, 6, 3, 2, 1, 3, 5, 2, 5],
    53510483628549061213548267876451516534456908953385231713313, 0),
  ([4, 6, 3, 2, 1, 3, 5, 5, 2],
    55130331415244305736833040684149393341541916205533299213345, 0),
  ([4, 6, 3, 2, 1, 5, 3, 2, 5],
    53510483628549062650900985750495586203751250745174156903457, 1),
  ([4, 6, 3, 2, 1, 5, 5, 2, 3],
    55128798967932995317247196511887912181289978906845814719521, -1),
  ([4, 6, 3, 2, 1, 5, 5, 3, 2],
    55130331463473861206105554858915062490473597645967998321697, 0),
  ([4, 6, 3, 2, 2, 3, 5, 1, 5],
    53510483628550488461283509133465342728587509675947288691745, 0),
  ([4, 6, 3, 2, 2, 5, 3, 1, 5],
    53510483628550489898636227007509412397881851467736213881889, -1),
  ([4, 6, 3, 2, 2, 5, 5, 1, 3],
    55128798967934422564982437768901738375420579629407871697953, 1),
  ([4, 6, 3, 3, 1, 2, 5, 2, 5],
    53510483628549061213548267917016336950686069415908908991521, 1),
  ([4, 6, 3, 3, 1, 2, 5, 5, 2],
    55130331415244305736833040724714213757771076668056976491553, -1),
  ([4, 6, 3, 3, 1, 5, 2, 2, 5],
    53510483628549062652262115258744160473833909637424907027489, -1),
  ([4, 6, 3, 3, 1, 5, 5, 2, 2],
    55130331463519533133633275083357501911578640382582996337697, 1),
  ([4, 6, 3, 3, 2, 1, 5, 2, 5],
    53510483628549061213548267918283987550914298817405612196897, -1),
  ([4, 6, 3, 3, 2, 1, 5, 5, 2],
    55130331415244305736833040725981864357999306069553679696929, 1),
  ([4, 6, 3, 3, 2, 2, 5, 1, 5],
    53510483628550488461283509174030163144816670138470965969953, 0),
  ([4, 6, 3, 3, 2, 5, 2, 1, 5],
    53510483628550489899997356515757986667964510359986964005921, 1),
  ([4, 6, 3, 3, 2, 5, 5, 1, 2],
    55130331463520960381368516340371328105709241105145053316129, -1),
  ([5, 3, 2, 4, 1, 3, 6, 2, 5],
    53510483628549016612056541587169834464708547074567398523937, 1),
  ([5, 3, 2, 4, 1, 3, 6, 5, 2],
    55130331415244261135341314394867711271793554326715466023969, 0)]

/-- part of the table `T` -/
def T10 : List (List ℕ × ℕ × ℤ) := [
  ([5, 3, 2, 4, 1, 5, 6, 2, 3],
    55128798967932950715755470222606230111541617028027981530145, 0),
  ([5, 3, 2, 4, 1, 5, 6, 3, 2],
    55130331463473816604613828569633380420725235767150165132321, -1),
  ([5, 3, 2, 4, 1, 6, 3, 2, 5],
    53510483628549062650899656522460187205439434163079335674913, -1),
  ([5, 3, 2, 4, 1, 6, 5, 2, 3],
    55128798967932995317245867283852513182978162324750993490977, 0),
  ([5, 3, 2, 4, 1, 6, 5, 3, 2],
    55130331463473861206104225630879663492161781063873177093153, 1),
  ([5, 3, 2, 4, 2, 3, 6, 1, 5],
    53510483628550443859791782844183660658839147797129455502369, 0),
  ([5, 3, 2, 4, 2, 5, 6, 1, 3],
    55128798967934377963490711479620056305672217750590038508577, 0),
  ([5, 3, 2, 4, 2, 6, 3, 1, 5],
    53510483628550489898634897779474013399570034885641392653345, 0),
  ([5, 3, 2, 4, 2, 6, 5, 1, 3],
    55128798967934422564981108540866339377108763047313050469409, 0),
  ([5, 3, 2, 4, 3, 1, 6, 2, 5],
    53510483628549016612056541629002304272240117323958604301345, 0),
  ([5, 3, 2, 4, 3, 1, 6, 5, 2],
    55130331415244261135341314436700181079325124576106671801377, 0),
  ([5, 3, 2, 4, 3, 2, 6, 1, 5],
    53510483628550443859791782884748479866142488645023958074401, -1),
  ([5, 3, 2, 4, 3, 5, 6, 1, 2],
    55130331463520915779876790051089644827035059611698045420577, 1),
  ([5, 3, 2, 4, 3, 6, 2, 1, 5],
    53510483628550489899996027287722586460726874163262968071201, 1),
  ([5, 3, 2, 4, 3, 6, 5, 1, 2],
    55130331463520960381367187112335927898471604908421057381409, -1),
  ([5, 3, 2, 5, 1, 3, 6, 2, 4],
    55079759109163740591400998772029718280297898229441375536161, 0),
  ([5, 3, 2, 5, 1, 3, 6, 4, 2],
    55130331462012314923726824223925678483357316620473434407969, -1),
  ([5, 3, 2, 5, 1, 4, 6, 2, 3],
    55128798967932950715755511760982336330201930652273514415137, 0),
  ([5, 3, 2, 5, 1, 4, 6, 3, 2],
    55130331463473816604613870108009486639385549391395698017313, 1),
  ([5, 3, 2, 5, 2, 3, 6, 1, 4],
    55079759109165167839136240029043544474428498952003432514593, 0),
  ([5, 3, 2, 5, 2, 4, 6, 1, 3],
    55128798967934377963490753017996162524332531374835571393569, 0),
  ([5, 3, 2, 5, 3, 1, 6, 2, 4],
    55079759109163740591400998813862188087829468478832581313569, -1),
  ([5, 3, 2, 5, 3, 1, 6, 4, 2],
    55130331462012314923726824265758148290888886869864640185377, 1),
  ([5, 3, 2, 5, 3, 2, 6, 1, 4],
    55079759109165167839136240069608363681731839799897935086625, 1),
  ([5, 3, 2, 5, 3, 4, 6, 1, 2],
    55130331463520915779876831589465751045695373235943578305569, -1),
  ([5, 3, 2, 6, 1, 3, 4, 2, 5],
    53510483628549062607344884322991569097917834011915589813281, -1),
  ([5, 3, 2, 6, 1, 3, 5, 2, 4],
    55079759109163785192892725061311400348864479502021439816737, 0),
  ([5, 3, 2, 6, 1, 3, 5, 4, 2],
    55130331462012359525218550513207360551923897893053498688545, 1),
  ([5, 3, 2, 6, 1, 4, 3, 2, 5],
    53510483628549062650901027288871692421229783763181920879649, 1),
  ([5, 3, 2, 6, 1, 4, 5, 2, 3],
    55128798967932995317247238050264018398768511924853578695713, 0)]

/-- part of the table `T` -/
def T11 : List (List ℕ × ℕ × ℤ) := [
  ([5, 3, 2, 6, 1, 4, 5, 3, 2],
    55130331463473861206105596397291168707952130663975762297889, -1),
  ([5, 3, 2, 6, 2, 3, 4, 1, 5],
    53510483628550489855080125580005395292048434734477646791713, 0),
  ([5, 3, 2, 6, 2, 3, 5, 1, 4],
    55079759109165212440627966318325226542995080224583496795169, 0),
  ([5, 3, 2, 6, 2, 4, 3, 1, 5],
    53510483628550489898636268545885518615360384485743977858081, 0),
  ([5, 3, 2, 6, 2, 4, 5, 1, 3],
    55128798967934422564982479307277844592899112647415635674145, 0),
  ([5, 3, 2, 6, 3, 1, 4, 2, 5],
    53510483628549062607344884364824038905449404261306795590689, 0),
  ([5, 3, 2, 6, 3, 1, 5, 2, 4],
    55079759109163785192892725103143870156396049751412645594145, 1),
  ([5, 3, 2, 6, 3, 1, 5, 4, 2],
    55130331462012359525218550555039830359455468142444704465953, -1),
  ([5, 3, 2, 6, 3, 2, 4, 1, 5],
    53510483628550489855080125620570214499351775582372149363745, 1),
  ([5, 3, 2, 6, 3, 2, 5, 1, 4],
    55079759109165212440627966358890045750298421072477999367201, -1),
  ([5, 3, 2, 6, 3, 4, 2, 1, 5],
    53510483628550489899997398054134091676517223763365553275937, -1),
  ([5, 3, 2, 6, 3, 4, 5, 1, 2],
    55130331463520960381368557878747433114261954508523642586145, 1),
  ([5, 3, 3, 4, 1, 2, 6, 2, 5],
    53510483628549016612056541627734654880937743565888094766113, -1),
  ([5, 3, 3, 4, 1, 2, 6, 5, 2],
    55130331415244261135341314435432531688022750818036162266145, 0),
  ([5, 3, 3, 4, 1, 5, 6, 2, 2],
    55130331463519488532141548794075819841830314532562182112289, 1),
  ([5, 3, 3, 4, 1, 6, 2, 2, 5],
    53510483628549062652260786030708761475522129084127104762913, 1),
  ([5, 3, 3, 4, 1, 6, 5, 2, 2],
    55130331463519533133631945855322102913266859829285194073121, -1),
  ([5, 3, 3, 4, 2, 1, 6, 2, 5],
    53510483628549016612056541629002305481165972967384797971489, 0),
  ([5, 3, 3, 4, 2, 1, 6, 5, 2],
    55130331415244261135341314436700182288250980219532865471521, 0),
  ([5, 3, 3, 4, 2, 2, 6, 1, 5],
    53510483628550443859791782884748481075068344288450151744545, 1),
  ([5, 3, 3, 4, 2, 5, 6, 1, 2],
    55130331463520915779876790051089646035960915255124239090721, -1),
  ([5, 3, 3, 4, 2, 6, 2, 1, 5],
    53510483628550489899996027287722587669652729806689161741345, -1),
  ([5, 3, 3, 4, 2, 6, 5, 1, 2],
    55130331463520960381367187112335929107397460551847251051553, 1),
  ([5, 3, 3, 5, 1, 2, 6, 2, 4],
    55079759109163740591400998812594538696527094720762071778337, 0),
  ([5, 3, 3, 5, 1, 2, 6, 4, 2],
    55130331462012314923726824264490498899586513111794130650145, 1),
  ([5, 3, 3, 5, 1, 4, 6, 2, 2],
    55130331463519488532141590332451926060490628156807714997281, -1),
  ([5, 3, 3, 5, 2, 1, 6, 2, 4],
    55079759109163740591400998813862189296755324122258774983713, 1),
  ([5, 3, 3, 5, 2, 1, 6, 4, 2],
    55130331462012314923726824265758149499814742513290833855521, -1),
  ([5, 3, 3, 5, 2, 2, 6, 1, 4],
    55079759109165167839136240069608364890657695443324128756769, -1),
  ([5, 3, 3, 5, 2, 4, 6, 1, 2],
    55130331463520915779876831589465752254621228879369771975713, 1)]

/-- part of the table `T` -/
def T12 : List (List ℕ × ℕ × ℤ) := [
  ([5, 3, 3, 6, 1, 2, 4, 2, 5],
    53510483628549062607344884363556389514147030503236286055457, 1),
  ([5, 3, 3, 6, 1, 2, 5, 2, 4],
    55079759109163785192892725101876220765093675993342136058913, 0),
  ([5, 3, 3, 6, 1, 2, 5, 4, 2],
    55130331462012359525218550553772180968153094384374194930721, -1),
  ([5, 3, 3, 6, 1, 4, 2, 2, 5],
    53510483628549062652262156797120266691312478684229689967649, -1),
  ([5, 3, 3, 6, 1, 4, 5, 2, 2],
    55130331463519533133633316621733608129057209429387779277857, 1),
  ([5, 3, 3, 6, 2, 1, 4, 2, 5],
    53510483628549062607344884364824040114375259904732989260833, 0),
  ([5, 3, 3, 6, 2, 1, 5, 2, 4],
    55079759109163785192892725103143871365321905394838839264289, -1),
  ([5, 3, 3, 6, 2, 1, 5, 4, 2],
    55130331462012359525218550555039831568381323785870898136097, 1),
  ([5, 3, 3, 6, 2, 2, 4, 1, 5],
    53510483628550489855080125620570215708277631225798343033889, -1),
  ([5, 3, 3, 6, 2, 2, 5, 1, 4],
    55079759109165212440627966358890046959224276715904193037345, 1),
  ([5, 3, 3, 6, 2, 4, 2, 1, 5],
    53510483628550489899997398054134092885443079406791746946081, 1),
  ([5, 3, 3, 6, 2, 4, 5, 1, 2],
    55130331463520960381368557878747434323187810151949836256289, -1),
  ([5, 4, 2, 3, 1, 3, 6, 2, 5],
    53510483628549016612056541587169834464709699996106365109281, 0),
  ([5, 4, 2, 3, 1, 3, 6, 5, 2],
    55130331415244261135341314394867711271794707248254432609313, 0),
  ([5, 4, 2, 3, 1, 5, 6, 2, 3],
    55128798967932950715755470222606230111542769949566948115489, -1),
  ([5, 4, 2, 3, 1, 5, 6, 3, 2],
    55130331463473816604613828569633380420726388688689131717665, 1),
  ([5, 4, 2, 3, 1, 6, 3, 2, 5],
    53510483628549062650899656522460187205440587084618302260257, 0),
  ([5, 4, 2, 3, 1, 6, 5, 2, 3],
    55128798967932995317245867283852513182979315246289960076321, 1),
  ([5, 4, 2, 3, 1, 6, 5, 3, 2],
    55130331463473861206104225630879663492162933985412143678497, -1),
  ([5, 4, 2, 3, 2, 3, 6, 1, 5],
    53510483628550443859791782844183660658840300718668422087713, -1),
  ([5, 4, 2, 3, 2, 5, 6, 1, 3],
    55128798967934377963490711479620056305673370672129005093921, 1),
  ([5, 4, 2, 3, 2, 6, 3, 1, 5],
    53510483628550489898634897779474013399571187807180359238689, 1),
  ([5, 4, 2, 3, 2, 6, 5, 1, 3],
    55128798967934422564981108540866339377109915968852017054753, -1),
  ([5, 4, 2, 3, 3, 1, 6, 2, 5],
    53510483628549016612056541629002304272241270245497570886689, 0),
  ([5, 4, 2, 3, 3, 1, 6, 5, 2],
    55130331415244261135341314436700181079326277497645638386721, 0),
  ([5, 4, 2, 3, 3, 2, 6, 1, 5],
    53510483628550443859791782884748479866143641566562924659745, 1),
  ([5, 4, 2, 3, 3, 5, 6, 1, 2],
    55130331463520915779876790051089644827036212533237012005921, -1),
  ([5, 4, 2, 3, 3, 6, 2, 1, 5],
    53510483628550489899996027287722586460728027084801934656545, -1),
  ([5, 4, 2, 3, 3, 6, 5, 1, 2],
    55130331463520960381367187112335927898472757829960023966753, 1),
  ([5, 4, 3, 2, 1, 3, 6, 2, 5],
    53510483628549016612056541587169834464709736024903384073249, -1)]

/-- part of the table `T` -/
def T13 : List (List ℕ × ℕ × ℤ) := [
  ([5, 4, 3, 2, 1, 3, 6, 5, 2],
    55130331415244261135341314394867711271794743277051451573281, 0),
  ([5, 4, 3, 2, 1, 5, 6, 2, 3],
    55128798967932950715755470222606230111542805978363967079457, 1),
  ([5, 4, 3, 2, 1, 5, 6, 3, 2],
    55130331463473816604613828569633380420726424717486150681633, 0),
  ([5, 4, 3, 2, 1, 6, 3, 2, 5],
    53510483628549062650899656522460187205440623113415321224225, 1),
  ([5, 4, 3, 2, 1, 6, 5, 2, 3],
    55128798967932995317245867283852513182979351275086979040289, -1),
  ([5, 4, 3, 2, 1, 6, 5, 3, 2],
    55130331463473861206104225630879663492162970014209162642465, 0),
  ([5, 4, 3, 2, 2, 3, 6, 1, 5],
    53510483628550443859791782844183660658840336747465441051681, 1),
  ([5, 4, 3, 2, 2, 5, 6, 1, 3],
    55128798967934377963490711479620056305673406700926024057889, -1),
  ([5, 4, 3, 2, 2, 6, 3, 1, 5],
    53510483628550489898634897779474013399571223835977378202657, -1),
  ([5, 4, 3, 2, 2, 6, 5, 1, 3],
    55128798967934422564981108540866339377109951997649036018721, 1),
  ([5, 4, 3, 3, 1, 2, 6, 2, 5],
    53510483628549016612056541627734654880938896487427061351457, 1),
  ([5, 4, 3, 3, 1, 2, 6, 5, 2],
    55130331415244261135341314435432531688023903739575128851489, 0),
  ([5, 4, 3, 3, 1, 5, 6, 2, 2],
    55130331463519488532141548794075819841831467454101148697633, -1),
  ([5, 4, 3, 3, 1, 6, 2, 2, 5],
    53510483628549062652260786030708761475523282005666071348257, -1),
  ([5, 4, 3, 3, 1, 6, 5, 2, 2],
    55130331463519533133631945855322102913268012750824160658465, 1),
  ([5, 4, 3, 3, 2, 1, 6, 2, 5],
    53510483628549016612056541629002305481167125888923764556833, 0),
  ([5, 4, 3, 3, 2, 1, 6, 5, 2],
    55130331415244261135341314436700182288252133141071832056865, 0),
  ([5, 4, 3, 3, 2, 2, 6, 1, 5],
    53510483628550443859791782884748481075069497209989118329889, -1),
  ([5, 4, 3, 3, 2, 5, 6, 1, 2],
    55130331463520915779876790051089646035962068176663205676065, 1),
  ([5, 4, 3, 3, 2, 6, 2, 1, 5],
    53510483628550489899996027287722587669653882728228128326689, 1),
  ([5, 4, 3, 3, 2, 6, 5, 1, 2],
    55130331463520960381367187112335929107398613473386217636897, -1),
  ([5, 5, 2, 3, 1, 3, 6, 2, 4],
    55079759109163740591400998772029718280335944640227272852513, -1),
  ([5, 5, 2, 3, 1, 3, 6, 4, 2],
    55130331462012314923726824223925678483395363031259331724321, 1),
  ([5, 5, 2, 3, 1, 4, 6, 2, 3],
    55128798967932950715755511760982336330239977063059411731489, 1),
  ([5, 5, 2, 3, 1, 4, 6, 3, 2],
    55130331463473816604613870108009486639423595802181595333665, -1),
  ([5, 5, 2, 3, 2, 3, 6, 1, 4],
    55079759109165167839136240029043544474466545362789329830945, 1),
  ([5, 5, 2, 3, 2, 4, 6, 1, 3],
    55128798967934377963490753017996162524370577785621468709921, -1),
  ([5, 5, 2, 3, 3, 1, 6, 2, 4],
    55079759109163740591400998813862188087867514889618478629921, 1),
  ([5, 5, 2, 3, 3, 1, 6, 4, 2],
    55130331462012314923726824265758148290926933280650537501729, -1),
  ([5, 5, 2, 3, 3, 2, 6, 1, 4],
    55079759109165167839136240069608363681769886210683832402977, -1)]

/-- part of the table `T` -/
def T14 : List (List ℕ × ℕ × ℤ) := [
  ([5, 5, 2, 3, 3, 4, 6, 1, 2],
    55130331463520915779876831589465751045733419646729475621921, 1),
  ([5, 5, 3, 2, 1, 3, 6, 2, 4],
    55079759109163740591400998772029718280335980669024291816481, 1),
  ([5, 5, 3, 2, 1, 3, 6, 4, 2],
    55130331462012314923726824223925678483395399060056350688289, 0),
  ([5, 5, 3, 2, 1, 4, 6, 2, 3],
    55128798967932950715755511760982336330240013091856430695457, -1),
  ([5, 5, 3, 2, 1, 4, 6, 3, 2],
    55130331463473816604613870108009486639423631830978614297633, 0),
  ([5, 5, 3, 2, 2, 3, 6, 1, 4],
    55079759109165167839136240029043544474466581391586348794913, -1),
  ([5, 5, 3, 2, 2, 4, 6, 1, 3],
    55128798967934377963490753017996162524370613814418487673889, 1),
  ([5, 5, 3, 3, 1, 2, 6, 2, 4],
    55079759109163740591400998812594538696565141131547969094689, 0),
  ([5, 5, 3, 3, 1, 2, 6, 4, 2],
    55130331462012314923726824264490498899624559522580027966497, -1),
  ([5, 5, 3, 3, 1, 4, 6, 2, 2],
    55130331463519488532141590332451926060528674567593612313633, 1),
  ([5, 5, 3, 3, 2, 1, 6, 2, 4],
    55079759109163740591400998813862189296793370533044672300065, -1),
  ([5, 5, 3, 3, 2, 1, 6, 4, 2],
    55130331462012314923726824265758149499852788924076731171873, 1),
  ([5, 5, 3, 3, 2, 2, 6, 1, 4],
    55079759109165167839136240069608364890695741854110026073121, 1),
  ([5, 5, 3, 3, 2, 4, 6, 1, 2],
    55130331463520915779876831589465752254659275290155669292065, -1),
  ([5, 6, 2, 3, 1, 3, 4, 2, 5],
    53510483628549062607344884322991569099136472078603270521889, 0),
  ([5, 6, 2, 3, 1, 3, 5, 2, 4],
    55079759109163785192892725061311400350083117568709120525345, 1),
  ([5, 6, 2, 3, 1, 3, 5, 4, 2],
    55130331462012359525218550513207360553142535959741179397153, -1),
  ([5, 6, 2, 3, 1, 4, 3, 2, 5],
    53510483628549062650901027288871692422448421829869601588257, 0),
  ([5, 6, 2, 3, 1, 4, 5, 2, 3],
    55128798967932995317247238050264018399987149991541259404321, -1),
  ([5, 6, 2, 3, 1, 4, 5, 3, 2],
    55130331463473861206105596397291168709170768730663443006497, 1),
  ([5, 6, 2, 3, 2, 3, 4, 1, 5],
    53510483628550489855080125580005395293267072801165327500321, 1),
  ([5, 6, 2, 3, 2, 3, 5, 1, 4],
    55079759109165212440627966318325226544213718291271177503777, -1),
  ([5, 6, 2, 3, 2, 4, 3, 1, 5],
    53510483628550489898636268545885518616579022552431658566689, -1),
  ([5, 6, 2, 3, 2, 4, 5, 1, 3],
    55128798967934422564982479307277844594117750714103316382753, 1),
  ([5, 6, 2, 3, 3, 1, 4, 2, 5],
    53510483628549062607344884364824038906668042327994476299297, 0),
  ([5, 6, 2, 3, 3, 1, 5, 2, 4],
    55079759109163785192892725103143870157614687818100326302753, -1),
  ([5, 6, 2, 3, 3, 1, 5, 4, 2],
    55130331462012359525218550555039830360674106209132385174561, 1),
  ([5, 6, 2, 3, 3, 2, 4, 1, 5],
    53510483628550489855080125620570214500570413649059830072353, -1),
  ([5, 6, 2, 3, 3, 2, 5, 1, 4],
    55079759109165212440627966358890045751517059139165680075809, 1),
  ([5, 6, 2, 3, 3, 4, 2, 1, 5],
    53510483628550489899997398054134091677735861830053233984545, 1)]

/-- part of the table `T` -/
def T15 : List (List ℕ × ℕ × ℤ) := [
  ([5, 6, 2, 3, 3, 4, 5, 1, 2],
    55130331463520960381368557878747433115480592575211323294753, -1),
  ([5, 6, 3, 2, 1, 3, 4, 2, 5],
    53510483628549062607344884322991569099136508107400289485857, 1),
  ([5, 6, 3, 2, 1, 3, 5, 2, 4],
    55079759109163785192892725061311400350083153597506139489313, -1),
  ([5, 6, 3, 2, 1, 3, 5, 4, 2],
    55130331462012359525218550513207360553142571988538198361121, 0),
  ([5, 6, 3, 2, 1, 4, 3, 2, 5],
    53510483628549062650901027288871692422448457858666620552225, -1),
  ([5, 6, 3, 2, 1, 4, 5, 2, 3],
    55128798967932995317247238050264018399987186020338278368289, 1),
  ([5, 6, 3, 2, 1, 4, 5, 3, 2],
    55130331463473861206105596397291168709170804759460461970465, 0),
  ([5, 6, 3, 2, 2, 3, 4, 1, 5],
    53510483628550489855080125580005395293267108829962346464289, -1),
  ([5, 6, 3, 2, 2, 3, 5, 1, 4],
    55079759109165212440627966318325226544213754320068196467745, 1),
  ([5, 6, 3, 2, 2, 4, 3, 1, 5],
    53510483628550489898636268545885518616579058581228677530657, 1),
  ([5, 6, 3, 2, 2, 4, 5, 1, 3],
    55128798967934422564982479307277844594117786742900335346721, -1),
  ([5, 6, 3, 3, 1, 2, 4, 2, 5],
    53510483628549062607344884363556389515365668569923966764065, -1),
  ([5, 6, 3, 3, 1, 2, 5, 2, 4],
    55079759109163785192892725101876220766312314060029816767521, 0),
  ([5, 6, 3, 3, 1, 2, 5, 4, 2],
    55130331462012359525218550553772180969371732451061875639329, 1),
  ([5, 6, 3, 3, 1, 4, 2, 2, 5],
    53510483628549062652262156797120266692531116750917370676257, 1),
  ([5, 6, 3, 3, 1, 4, 5, 2, 2],
    55130331463519533133633316621733608130275847496075459986465, -1),
  ([5, 6, 3, 3, 2, 1, 4, 2, 5],
    53510483628549062607344884364824040115593897971420669969441, 0),
  ([5, 6, 3, 3, 2, 1, 5, 2, 4],
    55079759109163785192892725103143871366540543461526519972897, 1),
  ([5, 6, 3, 3, 2, 1, 5, 4, 2],
    55130331462012359525218550555039831569599961852558578844705, -1),
  ([5, 6, 3, 3, 2, 2, 4, 1, 5],
    53510483628550489855080125620570215709496269292486023742497, 1),
  ([5, 6, 3, 3, 2, 2, 5, 1, 4],
    55079759109165212440627966358890046960442914782591873745953, -1),
  ([5, 6, 3, 3, 2, 4, 2, 1, 5],
    53510483628550489899997398054134092886661717473479427654689, -1),
  ([5, 6, 3, 3, 2, 4, 5, 1, 2],
    55130331463520960381368557878747434324406448218637516964897, 1)]

/-- The interval `[a,b]`: compositions, their prefix counts, and the values `μ(a, ·)`. -/
def T : List (List ℕ × ℕ × ℤ) :=
  T1 ++ T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7 ++ T8 ++
  T9 ++ T10 ++ T11 ++ T12 ++ T13 ++ T14 ++ T15

/-- packed counts of the elements with positive value -/
def Tp : List ℕ := [
  55130331415244261135341314394867711271793554326715465990177,
  55128798967932950715755470222606230111541617028027981496353,
  53510483628549062650899656522460187205439434163079335641121,
  53510483628550443859791782844183660658839147797129455468577,
  53510483628549016612056541629002304272240117323958604267553,
  55130331463520960381367187112335927898471604908421057347617,
  55079759109163740591400998772029718280297898229441375502369,
  55128798967934377963490753017996162524332531374835571359777,
  53510483628549062607344884322991569097917834011915589779489,
  55130331463473861206105596397291168707952130663975762264097,
  55130331462012359525218550555039830359455468142444704432161,
  55079759109165212440627966358890045750298421072477999333409,
  53510483628550489899997398054134091676517223763365553242145,
  53510483628549016612056541627734654880937743565888094732321,
  55130331463519533133631945855322102913266859829285194039329,
  55130331463520915779876790051089646035960915255124239056929,
  53510483628550489899996027287722587669652729806689161707553,
  55130331463519488532141590332451926060490628156807714963489,
  55130331462012314923726824265758149499814742513290833821729,
  55079759109165167839136240069608364890657695443324128722977,
  55130331462012359525218550553772180968153094384374194896929,
  53510483628549062652262156797120266691312478684229689933857,
  55079759109163785192892725103143871365321905394838839230497,
  53510483628550489855080125620570215708277631225798343000097,
  55130331463520960381368557878747434323187810151949836222497,
  53510483628549016612056541587169834464709736024869024301089,
  55128798967934377963490711479620056305673406700891664285729,
  55130331463519488532141548794075819841831467454066788925473,
  55130331415244261135341314436700182288252133141037472284705,
  53510483628550443859791782884748481075069497209954758557729,
  55128798967932950715755511760982336330240013090722559295521,
  55079759109165167839136240029043544474466581390452477394977,
  55130331462012314923726824264490498899624559521446156566561,
  55079759109163740591400998813862189296793370531910800900129,
  55130331463520915779876831589465752254659275289021797892129,
  53510483628549061213548267876451516534455720003049246162977,
  55130331463473861206105554858915062490472408695632012771361,
  55128798967934422564982437768901738375419390679071886147617,
  55130331415244305736833040725981863149072297504588519440417,
  53510483628550489899997356515757985459037501795021803749409,
  55130331462012359525218550513207360553104489548955282047009,
  55128798967932995317247238050264018399949103580755362054177,
  55079759109165212440627966318325226544175671880485280153633,
  53510483628550489898636268545885518616540976141645761216545,
  55079759109163785192892725103143870157576641407314428952609,
  53510483628550489855080125620570214500532367238273932722209,
  55130331463520960381368557878747433115442546164425425944609,
  55128798967932995317247196511887912181289978906811454980129,
  53510483628550489898636227007509412397881851467701854142497,
  55130331415244305736833040724714213757771076668022616752161,
  53510483628549062652262115258744160473833909637390547288097,
  53510483628549061213548267918283987550914298817371252457505,
  55130331463520960381368516340371328105709241105110693576737,
  55079759109163785192892725061311400350083153596372268089377,
  53510483628549062650901027288871692422448457857532749152289,
  53510483628550489855080125580005395293267108828828475064353,
  55128798967934422564982479307277844594117786741766463946785,
  53510483628549062607344884363556389515365668568790095364129,
  55130331463519533133633316621733608130275847494941588586529,
  55130331462012359525218550555039831569599961851424707444769,
  55079759109165212440627966358890046960442914781458002346017,
  53510483628550489899997398054134092886661717472345556254753,
  53510483628549016612056541587169834464709699996106365076513,
  55130331463473861206104225630879663492162933985412143645729,
  55128798967934422564981108540866339377109915968852017021985,
  55130331415244261135341314436700181079326277497645638353953,
  53510483628550489899996027287722586460728027084801934623777,
  55128798967932995317245867283852513182979351275086979007521,
  53510483628550489898634897779474013399571223835977378169889,
  55130331415244261135341314435432531688023903739575128818721,
  53510483628549062652260786030708761475523282005666071315489,
  53510483628549016612056541629002305481167125888923764524065,
  55130331463520960381367187112335929107398613473386217604129,
  55130331415244305736833040684149393341541880176736280249377,
  55128798967932995317247196511887912181289942878048795755553,
  53510483628550489898636227007509412397881815438939194917921,
  53510483628549061213548267918283986341988443173979418526753,
  55130331463520960381368516340371326896783385461718859645985,
  53510483628549062650900985750495586203751250745174156903457,
  55128798967934422564982437768901738375420579629407871697953,
  53510483628549061213548267917016336950686069415908908991521,
  55130331463519533133633275083357501911578640382582996337697,
  55130331415244305736833040725981864357999306069553679696929,
  53510483628550489899997356515757986667964510359986964005921,
  53510483628549016612056541587169834464708547074567398523937,
  55130331463473861206104225630879663492161781063873177093153,
  55130331463520915779876790051089644827035059611698045420577,
  53510483628550489899996027287722586460726874163262968071201,
  55130331463473816604613870108009486639385549391395698017313,
  55130331462012314923726824265758148290888886869864640185377,
  55079759109165167839136240069608363681731839799897935086625,
  55130331462012359525218550513207360551923897893053498688545,
  53510483628549062650901027288871692421229783763181920879649,
  55079759109163785192892725103143870156396049751412645594145,
  53510483628550489855080125620570214499351775582372149363745,
  55130331463520960381368557878747433114261954508523642586145,
  55130331463519488532141548794075819841830314532562182112289,
  53510483628549062652260786030708761475522129084127104762913,
  53510483628550443859791782884748481075068344288450151744545,
  55130331463520960381367187112335929107397460551847251051553,
  55130331462012314923726824264490498899586513111794130650145,
  55079759109163740591400998813862189296755324122258774983713,
  55130331463520915779876831589465752254621228879369771975713,
  53510483628549062607344884363556389514147030503236286055457,
  55130331463519533133633316621733608129057209429387779277857,
  55130331462012359525218550555039831568381323785870898136097,
  55079759109165212440627966358890046959224276715904193037345,
  53510483628550489899997398054134092885443079406791746946081,
  55130331463473816604613828569633380420726388688689131717665,
  55128798967932995317245867283852513182979315246289960076321,
  55128798967934377963490711479620056305673370672129005093921,
  53510483628550489898634897779474013399571187807180359238689,
  53510483628550443859791782884748479866143641566562924659745,
  55130331463520960381367187112335927898472757829960023966753,
  55128798967932950715755470222606230111542805978363967079457,
  53510483628549062650899656522460187205440623113415321224225,
  53510483628550443859791782844183660658840336747465441051681,
  55128798967934422564981108540866339377109951997649036018721,
  53510483628549016612056541627734654880938896487427061351457,
  55130331463519533133631945855322102913268012750824160658465,
  55130331463520915779876790051089646035962068176663205676065,
  53510483628550489899996027287722587669653882728228128326689,
  55130331462012314923726824223925678483395363031259331724321,
  55128798967932950715755511760982336330239977063059411731489,
  55079759109165167839136240029043544474466545362789329830945,
  55079759109163740591400998813862188087867514889618478629921,
  55130331463520915779876831589465751045733419646729475621921,
  55079759109163740591400998772029718280335980669024291816481,
  55128798967934377963490753017996162524370613814418487673889,
  55130331463519488532141590332451926060528674567593612313633,
  55130331462012314923726824265758149499852788924076731171873,
  55079759109165167839136240069608364890695741854110026073121,
  55079759109163785192892725061311400350083117568709120525345,
  55130331463473861206105596397291168709170768730663443006497,
  53510483628550489855080125580005395293267072801165327500321,
  55128798967934422564982479307277844594117750714103316382753,
  55130331462012359525218550555039830360674106209132385174561,
  55079759109165212440627966358890045751517059139165680075809,
  53510483628550489899997398054134091677735861830053233984545,
  53510483628549062607344884322991569099136508107400289485857,
  55128798967932995317247238050264018399987186020338278368289,
  55079759109165212440627966318325226544213754320068196467745,
  53510483628550489898636268545885518616579058581228677530657,
  55130331462012359525218550553772180969371732451061875639329,
  53510483628549062652262156797120266692531116750917370676257,
  55079759109163785192892725103143871366540543461526519972897,
  53510483628550489855080125620570215709496269292486023742497,
  55130331463520960381368557878747434324406448218637516964897]

/-- packed counts of the elements with negative value, with multiplicity -/
def Tn : List ℕ := [
  53510483628549016612056541587169834464708547074567398490145,
  53510483628549016612056541587169834464708547074567398490145,
  55130331463473861206104225630879663492161781063873177059361,
  55128798967934377963490711479620056305672217750590038474785,
  55130331415244261135341314436700181079325124576106671767585,
  53510483628550489899996027287722586460726874163262968037409,
  55128798967932950715755511760982336330201930652273514381345,
  55079759109165167839136240029043544474428498952003432480801,
  55130331462012359525218550513207360551923897893053498654753,
  53510483628549062650901027288871692421229783763181920845857,
  55079759109163785192892725103143870156396049751412645560353,
  53510483628550489855080125620570214499351775582372149329953,
  55130331463520960381368557878747433114261954508523642552353,
  55130331463519488532141548794075819841830314532562182078497,
  53510483628549062652260786030708761475522129084127104729121,
  53510483628550443859791782884748481075068344288450151710753,
  55130331463520960381367187112335929107397460551847251017761,
  55130331462012314923726824264490498899586513111794130616353,
  55079759109163740591400998813862189296755324122258774949921,
  55130331463520915779876831589465752254621228879369771941921,
  53510483628549062607344884363556389514147030503236286021665,
  55130331463519533133633316621733608129057209429387779244065,
  55130331462012359525218550555039831568381323785870898102305,
  55079759109165212440627966358890046959224276715904193003553,
  53510483628550489899997398054134092885443079406791746912289,
  55128798967932950715755470222606230111542805978329607307297,
  53510483628550443859791782844183660658840336747431081279521,
  55130331415244261135341314435432531688023903739540769079329,
  53510483628549016612056541629002305481167125888889404784673,
  55130331463520915779876790051089646035962068176628845903905,
  55079759109163740591400998772029718280335980667890420416545,
  55128798967934377963490753017996162524370613813284616273953,
  55130331463519488532141590332451926060528674566459740913697,
  55130331462012314923726824265758149499852788922942859771937,
  55079759109165167839136240069608364890695741852976154673185,
  55130331415244305736833040684149393341540727255197313663009,
  55128798967932995317247196511887912181288789956509829169185,
  53510483628550489898636227007509412397880662517400228331553,
  53510483628549061213548267918283986341987290252440451940385,
  55130331463520960381368516340371326896782232540179893059617,
  55079759109163785192892725061311400350045071157923223175201,
  55130331463473861206105596397291168709132722319877545656353,
  53510483628550489855080125580005395293229026390379430150177,
  55128798967934422564982479307277844594079704303317419032609,
  55130331462012359525218550555039830360636059798346487824417,
  55079759109165212440627966358890045751479012728379782725665,
  53510483628550489899997398054134091677697815419267336634401,
  53510483628549062650900985750495586203751250745139797164065,
  55128798967934422564982437768901738375420579629373511958561,
  53510483628549061213548267917016336950686069415874549252129,
  55130331463519533133633275083357501911578640382548636598305,
  55130331415244305736833040725981864357999306069519319957537,
  53510483628550489899997356515757986667964510359952604266529,
  53510483628549062607344884322991569099136508106266418085921,
  55128798967932995317247238050264018399987186019204406968353,
  55079759109165212440627966318325226544213754318934325067809,
  53510483628550489898636268545885518616579058580094806130721,
  55130331462012359525218550553772180969371732449928004239393,
  53510483628549062652262156797120266692531116749783499276321,
  55079759109163785192892725103143871366540543460392648572961,
  53510483628550489855080125620570215709496269291352152342561,
  55130331463520960381368557878747434324406448217503645564961,
  55130331415244261135341314394867711271794707248254432576545,
  55128798967932995317245867283852513182979315246289960043553,
  53510483628550489898634897779474013399571187807180359205921,
  53510483628549016612056541629002304272241270245497570853921,
  55130331463520960381367187112335927898472757829960023933985,
  53510483628549062650899656522460187205440623113415321191457,
  55128798967934422564981108540866339377109951997649035985953,
  53510483628549016612056541627734654880938896487427061318689,
  55130331463519533133631945855322102913268012750824160625697,
  55130331415244261135341314436700182288252133141071832024097,
  53510483628550489899996027287722587669653882728228128293921,
  53510483628549061213548267876451516534456872924588212749345,
  55130331463473861206105554858915062490473561617170979357729,
  55128798967934422564982437768901738375420543600610852733985,
  55130331415244305736833040725981863149073450426127486026785,
  53510483628550489899997356515757985459038654716560770335777,
  55128798967932995317247196511887912181289978906845814719521,
  53510483628550489898636227007509412397881851467736213881889,
  55130331415244305736833040724714213757771076668056976491553,
  53510483628549062652262115258744160473833909637424907027489,
  53510483628549061213548267918283987550914298817405612196897,
  55130331463520960381368516340371328105709241105145053316129,
  55130331463473816604613828569633380420725235767150165132321,
  53510483628549062650899656522460187205439434163079335674913,
  53510483628550443859791782884748479866142488645023958074401,
  55130331463520960381367187112335927898471604908421057381409,
  55130331462012314923726824223925678483357316620473434407969,
  55079759109163740591400998813862188087829468478832581313569,
  55130331463520915779876831589465751045695373235943578305569,
  53510483628549062607344884322991569097917834011915589813281,
  55130331463473861206105596397291168707952130663975762297889,
  55130331462012359525218550555039830359455468142444704465953,
  55079759109165212440627966358890045750298421072477999367201,
  53510483628550489899997398054134091676517223763365553275937,
  53510483628549016612056541627734654880937743565888094766113,
  55130331463519533133631945855322102913266859829285194073121,
  55130331463520915779876790051089646035960915255124239090721,
  53510483628550489899996027287722587669652729806689161741345,
  55130331463519488532141590332451926060490628156807714997281,
  55130331462012314923726824265758149499814742513290833855521,
  55079759109165167839136240069608364890657695443324128756769,
  55130331462012359525218550553772180968153094384374194930721,
  53510483628549062652262156797120266691312478684229689967649,
  55079759109163785192892725103143871365321905394838839264289,
  53510483628550489855080125620570215708277631225798343033889,
  55130331463520960381368557878747434323187810151949836256289,
  55128798967932950715755470222606230111542769949566948115489,
  55130331463473861206104225630879663492162933985412143678497,
  53510483628550443859791782844183660658840300718668422087713,
  55128798967934422564981108540866339377109915968852017054753,
  55130331463520915779876790051089644827036212533237012005921,
  53510483628550489899996027287722586460728027084801934656545,
  53510483628549016612056541587169834464709736024903384073249,
  55128798967932995317245867283852513182979351275086979040289,
  55128798967934377963490711479620056305673406700926024057889,
  53510483628550489898634897779474013399571223835977378202657,
  55130331463519488532141548794075819841831467454101148697633,
  53510483628549062652260786030708761475523282005666071348257,
  53510483628550443859791782884748481075069497209989118329889,
  55130331463520960381367187112335929107398613473386217636897,
  55079759109163740591400998772029718280335944640227272852513,
  55130331463473816604613870108009486639423595802181595333665,
  55128798967934377963490753017996162524370577785621468709921,
  55130331462012314923726824265758148290926933280650537501729,
  55079759109165167839136240069608363681769886210683832402977,
  55128798967932950715755511760982336330240013091856430695457,
  55079759109165167839136240029043544474466581391586348794913,
  55130331462012314923726824264490498899624559522580027966497,
  55079759109163740591400998813862189296793370533044672300065,
  55130331463520915779876831589465752254659275290155669292065,
  55130331462012359525218550513207360553142535959741179397153,
  55128798967932995317247238050264018399987149991541259404321,
  55079759109165212440627966318325226544213718291271177503777,
  53510483628550489898636268545885518616579022552431658566689,
  55079759109163785192892725103143870157614687818100326302753,
  53510483628550489855080125620570214500570413649059830072353,
  55130331463520960381368557878747433115480592575211323294753,
  55079759109163785192892725061311400350083153597506139489313,
  53510483628549062650901027288871692422448457858666620552225,
  53510483628550489855080125580005395293267108829962346464289,
  55128798967934422564982479307277844594117786742900335346721,
  53510483628549062607344884363556389515365668569923966764065,
  55130331463519533133633316621733608130275847496075459986465,
  55130331462012359525218550555039831569599961852558578844705,
  55079759109165212440627966358890046960442914782591873745953,
  53510483628550489899997398054134092886661717473479427654689]

lemma Tp_eq : Tp = T.flatMap fun x => List.replicate x.2.2.toNat x.2.1 := by decide +kernel

lemma Tn_eq : Tn = T.flatMap fun x => List.replicate (-x.2.2).toNat x.2.1 := by decide +kernel

lemma enum_eq : enum 9 = T.map Prod.fst := by decide +kernel

lemma T_sig : ∀ x ∈ T, x.2.1 = pk (sig x.1) := by decide +kernel

lemma T_nodup : (T.map Prod.fst).Nodup := by
  have h : ((T.map Prod.fst).map (fun l => l.foldl (fun s d => 10 * s + d) 0)).Pairwise (· < ·) := by
    rw [← List.isChain_iff_pairwise]
    decide +kernel
  exact List.Nodup.of_map _ (h.imp (fun h => ne_of_lt h))

lemma T_good : ∀ x ∈ T, x.1.length = 9 ∧ (x.1 : Multiset ℕ) = lam.parts ∧
    x.1.getD 2 0 ≤ x.1.getD 1 0 ∧ x.1.getD 4 0 ≤ x.1.getD 3 0 ∧ x.1.getD 7 0 ≤ x.1.getD 6 0 := by
  decide +kernel

lemma T_sum1 : ∀ z ∈ T1, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum2 : ∀ z ∈ T2, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum3 : ∀ z ∈ T3, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum4 : ∀ z ∈ T4, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum5 : ∀ z ∈ T5, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum6 : ∀ z ∈ T6, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum7 : ∀ z ∈ T7, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum8 : ∀ z ∈ T8, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum9 : ∀ z ∈ T9, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum10 : ∀ z ∈ T10, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum11 : ∀ z ∈ T11, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum12 : ∀ z ∈ T12, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum13 : ∀ z ∈ T13, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum14 : ∀ z ∈ T14, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum15 : ∀ z ∈ T15, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
  decide +kernel

lemma T_sum : ∀ z ∈ T, nb z.2.1 Tp = nb z.2.1 Tn + if z.1 = aL then 1 else 0 := by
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

lemma T_ge : ∀ x ∈ T, geb (pk (sig aL)) x.2.1 = true := by decide +kernel

lemma T_a : aL ∈ T.map Prod.fst := by decide +kernel

lemma T_b : (bL, pk (sig bL), (-2 : ℤ)) ∈ T := by decide +kernel

lemma cert : Cert T Tp Tn := ⟨enum_eq, T_sig, T_nodup, T_good, Tp_eq, Tn_eq, T_sum, T_ge, T_a, T_b⟩

/-- Conjecture 2.42 is false: for `S = {s_0,...,s_8}` with the relations `s_1 ≻ s_2`, `s_3 ≻ s_4`,
`s_6 ≻ s_7` and the partition `(6,5,5,4,3,3,2,2,1)` the Möbius function takes the value `-2`. -/
theorem solution : ¬ Statement := by
  intro hS
  obtain ⟨a, b, h⟩ := mu_value cert
  have h1 := hS Pt 9 Pt.pos arb 31 lam a b
  rw [show IncidenceAlgebra.mu ℤ a b = -2 by convert h] at h1
  simp at h1

end Swarm
