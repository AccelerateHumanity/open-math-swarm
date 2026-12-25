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
  · rw [if_neg (by omega), add_zero]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val < n
    · have a1 : k ≠ i := fun e => by subst e; omega
      have a2 : k ≠ j := fun e => by subst e; omega
      simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne a1 a2]
    · simp [hk]
  by_cases h2 : j.val < n
  · rw [if_neg (by omega), add_zero]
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
      simp only [Finset.mem_univ, if_true]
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
        simp only [Function.comp, Equiv.swap_apply_left, hk, true_and, if_true]
        split_ifs <;> omega
      · have a2 : k ≠ j := fun e => by subst e; omega
        simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne a1 a2, if_neg a1, add_zero]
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
  simpa [mult, Multiset.map_map, Finset.sum] using this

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
        · subst h; rw [if_neg (by omega)]; exact Nat.zero_le _
        · have : i.val < k.val := h
          rw [if_neg (by omega)]; exact Nat.zero_le _
      · exact ⟨i, Finset.mem_univ _, by rw [if_neg (by omega), if_pos ⟨by omega, le_rfl⟩]; omega⟩
    omega
  have hex : ∃ k, i < k ∧ y i ≤ x k ∧ x k < x i := by
    by_contra hno
    push Not at hno
    have h2 : mult x (y i) < mult y (y i) := by
      apply Finset.sum_lt_sum
      · intro k _
        rcases lt_trichotomy k i with h | h | h
        · rw [heq k h]
        · subst h; rw [if_neg hi']; exact Nat.zero_le _
        · rw [if_neg (fun e => by have := hno k h e.ge; omega)]; exact Nat.zero_le _
      · exact ⟨i, Finset.mem_univ _, by rw [if_neg hi', if_pos rfl]; omega⟩
    have := hm (y i)
    omega
  obtain ⟨j, ⟨hij, hj1, hj2⟩, hjmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin m))
    {k | i < k ∧ y i ≤ x k ∧ x k < x i} hex
  refine ⟨i, j, hij, hj2, fun n t => ?_⟩
  have hs := cnt_swap x i j hij hj2 n t
  by_cases hcond : i.val < n ∧ n ≤ j.val ∧ x j < t ∧ t ≤ x i
  · rw [if_pos hcond] at hs
    obtain ⟨c1, c2, c3, c4⟩ := hcond
    have key : cnt y n t + cnt x n (y i) + (∑ k : Fin m, if k = i then 1 else 0)
        ≤ cnt x n t + cnt y n (y i) := by
      unfold cnt
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      rcases lt_trichotomy k i with h | h | h
      · rw [heq k h, if_neg h.ne]; omega
      · subst h
        rw [if_neg (by omega), if_pos ⟨c1, by omega⟩, if_pos rfl, if_pos ⟨c1, c4⟩,
          if_pos ⟨c1, le_rfl⟩]
      · rw [if_neg h.ne']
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
  · rw [if_neg hcond] at hs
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
  induction z using (Finite.to_wellFoundedLT (α := P)).wf.induction with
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

/-- The interval `[a,b]`: compositions, their prefix counts, and the values `μ(a, ·)`. -/
def T : List (List ℕ × List ℕ × ℤ) := [
  ([3, 5, 2, 4, 1, 3, 6, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -2),
  ([3, 5, 2, 4, 1, 3, 6, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 2, 4, 1, 5, 6, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 5, 2, 4, 1, 5, 6, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 4, 1, 6, 3, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 4, 1, 6, 5, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 2, 4, 1, 6, 5, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 2, 4, 2, 3, 6, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 4, 2, 5, 6, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 5, 2, 4, 2, 6, 3, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 4, 2, 6, 5, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 2, 4, 3, 1, 6, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 4, 3, 1, 6, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 2, 4, 3, 2, 6, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 4, 3, 5, 6, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 4, 3, 6, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 2, 4, 3, 6, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 2, 5, 1, 3, 6, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 2, 5, 1, 3, 6, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 5, 1, 4, 6, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 5, 2, 5, 1, 4, 6, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 5, 2, 3, 6, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 2, 5, 2, 4, 6, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 5, 2, 5, 3, 1, 6, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 2, 5, 3, 1, 6, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 5, 3, 2, 6, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 2, 5, 3, 4, 6, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 2, 6, 1, 3, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 6, 1, 3, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 2, 6, 1, 3, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 2, 6, 1, 4, 3, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 2, 6, 1, 4, 5, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 2, 6, 1, 4, 5, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 2, 6, 2, 3, 4, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 6, 2, 3, 5, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 2, 6, 2, 4, 3, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 6, 2, 4, 5, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 2, 6, 3, 1, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 2, 6, 3, 1, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 2, 6, 3, 1, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 2, 6, 3, 2, 4, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 2, 6, 3, 2, 5, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 2, 6, 3, 4, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 2, 6, 3, 4, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 4, 1, 2, 6, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 3, 4, 1, 2, 6, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 3, 4, 1, 5, 6, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 4, 1, 6, 2, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 3, 4, 1, 6, 5, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 4, 2, 1, 6, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 3, 4, 2, 1, 6, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 3, 4, 2, 2, 6, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 3, 4, 2, 5, 6, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 4, 2, 6, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 3, 4, 2, 6, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 5, 1, 2, 6, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 3, 5, 1, 2, 6, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 5, 1, 4, 6, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 5, 2, 1, 6, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 3, 5, 2, 1, 6, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 5, 2, 2, 6, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 3, 5, 2, 4, 6, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 6, 1, 2, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 3, 6, 1, 2, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 3, 6, 1, 2, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 3, 6, 1, 4, 2, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 3, 6, 1, 4, 5, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 6, 2, 1, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 3, 6, 2, 1, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 3, 6, 2, 1, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 3, 6, 2, 2, 4, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 3, 6, 2, 2, 5, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 3, 6, 2, 4, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 3, 6, 2, 4, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 4, 2, 1, 3, 6, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 4, 2, 1, 3, 6, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 4, 2, 1, 5, 6, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 5, 4, 2, 1, 5, 6, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 4, 2, 1, 6, 3, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 2, 1, 6, 5, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 4, 2, 1, 6, 5, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 4, 2, 2, 3, 6, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 4, 2, 2, 5, 6, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 5, 4, 2, 2, 6, 3, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 2, 2, 6, 5, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([3, 5, 4, 3, 1, 2, 6, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 3, 1, 2, 6, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 4, 3, 1, 5, 6, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 4, 3, 1, 6, 2, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 3, 1, 6, 5, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 4, 3, 2, 1, 6, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 5, 4, 3, 2, 1, 6, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 4, 3, 2, 2, 6, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 5, 4, 3, 2, 5, 6, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 4, 3, 2, 6, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 5, 4, 3, 2, 6, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 5, 2, 1, 3, 6, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 5, 2, 1, 3, 6, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 5, 2, 1, 4, 6, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 5, 5, 2, 1, 4, 6, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 5, 5, 2, 2, 3, 6, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 5, 2, 2, 4, 6, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 5, 5, 3, 1, 2, 6, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 5, 5, 3, 1, 2, 6, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 5, 5, 3, 1, 4, 6, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 5, 3, 2, 1, 6, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 5, 5, 3, 2, 1, 6, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 5, 5, 3, 2, 2, 6, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 5, 5, 3, 2, 4, 6, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 2, 4, 1, 3, 5, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 2, 4, 1, 3, 5, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 2, 4, 1, 5, 3, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 4, 1, 5, 5, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 6, 2, 4, 1, 5, 5, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 2, 4, 2, 3, 5, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 4, 2, 5, 3, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 2, 4, 2, 5, 5, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 6, 2, 4, 3, 1, 5, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 2, 4, 3, 1, 5, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 2, 4, 3, 2, 5, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 4, 3, 5, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 2, 4, 3, 5, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 2, 5, 1, 3, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 5, 1, 3, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 6, 2, 5, 1, 3, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 2, 5, 1, 4, 3, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 5, 1, 4, 5, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 6, 2, 5, 1, 4, 5, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 2, 5, 2, 3, 4, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 2, 5, 2, 3, 5, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 6, 2, 5, 2, 4, 3, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 2, 5, 2, 4, 5, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 6, 2, 5, 3, 1, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 2, 5, 3, 1, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 6, 2, 5, 3, 1, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 2, 5, 3, 2, 4, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 2, 5, 3, 2, 5, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 6, 2, 5, 3, 4, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 2, 5, 3, 4, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 2, 1, 1, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 3, 4, 1, 2, 5, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 1, 2, 5, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 4, 1, 5, 2, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 1, 5, 5, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 4, 2, 1, 5, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 2, 1, 5, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 4, 2, 2, 5, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 2, 5, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 4, 2, 5, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 5, 1, 2, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 1, 2, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 6, 3, 5, 1, 2, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 5, 1, 4, 2, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 1, 4, 5, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 5, 2, 1, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 2, 1, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 6, 3, 5, 2, 1, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 3, 5, 2, 2, 4, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 2, 2, 5, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 6, 3, 5, 2, 4, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 3, 5, 2, 4, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 4, 2, 1, 3, 5, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 4, 2, 1, 3, 5, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 4, 2, 1, 5, 3, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 4, 2, 1, 5, 5, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 6, 4, 2, 1, 5, 5, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 4, 2, 2, 3, 5, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 4, 2, 2, 5, 3, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 4, 2, 2, 5, 5, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 6, 4, 3, 1, 2, 5, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 4, 3, 1, 2, 5, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 4, 3, 1, 5, 2, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 4, 3, 1, 5, 5, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 4, 3, 2, 1, 5, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 4, 3, 2, 1, 5, 5, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 4, 3, 2, 2, 5, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 4, 3, 2, 5, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 4, 3, 2, 5, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 5, 2, 1, 3, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 5, 2, 1, 3, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 6, 5, 2, 1, 3, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 5, 2, 1, 4, 3, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 5, 2, 1, 4, 5, 2, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([3, 6, 5, 2, 1, 4, 5, 3, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([3, 6, 5, 2, 2, 3, 4, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 5, 2, 2, 3, 5, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 6, 5, 2, 2, 4, 3, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 5, 2, 2, 4, 5, 1, 3], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([3, 6, 5, 3, 1, 2, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 5, 3, 1, 2, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([3, 6, 5, 3, 1, 2, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([3, 6, 5, 3, 1, 4, 2, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 5, 3, 1, 4, 5, 2, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 5, 3, 2, 1, 4, 2, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([3, 6, 5, 3, 2, 1, 5, 2, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([3, 6, 5, 3, 2, 1, 5, 4, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([3, 6, 5, 3, 2, 2, 4, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([3, 6, 5, 3, 2, 2, 5, 1, 4], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([3, 6, 5, 3, 2, 4, 2, 1, 5], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([3, 6, 5, 3, 2, 4, 5, 1, 2], [1, 1, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 2, 3, 1, 3, 6, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 2, 3, 1, 3, 6, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 2, 3, 1, 5, 6, 2, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([4, 5, 2, 3, 1, 5, 6, 3, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 2, 3, 1, 6, 3, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 2, 3, 1, 6, 5, 2, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([4, 5, 2, 3, 1, 6, 5, 3, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([4, 5, 2, 3, 2, 3, 6, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 2, 3, 2, 5, 6, 1, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([4, 5, 2, 3, 2, 6, 3, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 2, 3, 2, 6, 5, 1, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([4, 5, 2, 3, 3, 1, 6, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 2, 3, 3, 1, 6, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([4, 5, 2, 3, 3, 2, 6, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 2, 3, 3, 5, 6, 1, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 2, 3, 3, 6, 2, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 2, 3, 3, 6, 5, 1, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 3, 2, 1, 3, 6, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 3, 2, 1, 3, 6, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 2, 1, 5, 6, 2, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([4, 5, 3, 2, 1, 5, 6, 3, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 2, 1, 6, 3, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 3, 2, 1, 6, 5, 2, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([4, 5, 3, 2, 1, 6, 5, 3, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 2, 2, 3, 6, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 3, 2, 2, 5, 6, 1, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([4, 5, 3, 2, 2, 6, 3, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 3, 2, 2, 6, 5, 1, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([4, 5, 3, 3, 1, 2, 6, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 3, 3, 1, 2, 6, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([4, 5, 3, 3, 1, 5, 6, 2, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 3, 1, 6, 2, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 3, 3, 1, 6, 5, 2, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 3, 3, 2, 1, 6, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 5, 3, 3, 2, 1, 6, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([4, 5, 3, 3, 2, 2, 6, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 5, 3, 3, 2, 5, 6, 1, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 5, 3, 3, 2, 6, 2, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 5, 3, 3, 2, 6, 5, 1, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 2, 3, 1, 3, 5, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 2, 3, 1, 3, 5, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 2, 3, 1, 5, 3, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 2, 3, 1, 5, 5, 2, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([4, 6, 2, 3, 1, 5, 5, 3, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([4, 6, 2, 3, 2, 3, 5, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 2, 3, 2, 5, 3, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 2, 3, 2, 5, 5, 1, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([4, 6, 2, 3, 3, 1, 5, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 2, 3, 3, 1, 5, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([4, 6, 2, 3, 3, 2, 5, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 2, 3, 3, 5, 2, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 2, 3, 3, 5, 5, 1, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 3, 2, 1, 3, 5, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 3, 2, 1, 3, 5, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([4, 6, 3, 2, 1, 5, 3, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 3, 2, 1, 5, 5, 2, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([4, 6, 3, 2, 1, 5, 5, 3, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([4, 6, 3, 2, 2, 3, 5, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 3, 2, 2, 5, 3, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 3, 2, 2, 5, 5, 1, 3], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 3, 2, 1, 1, 5, 3, 2, 1, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([4, 6, 3, 3, 1, 2, 5, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 3, 3, 1, 2, 5, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], -1),
  ([4, 6, 3, 3, 1, 5, 2, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 3, 3, 1, 5, 5, 2, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 4, 4, 2, 1, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 3, 3, 2, 1, 5, 2, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([4, 6, 3, 3, 2, 1, 5, 5, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 1),
  ([4, 6, 3, 3, 2, 2, 5, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 4, 2, 1, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([4, 6, 3, 3, 2, 5, 2, 1, 5], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([4, 6, 3, 3, 2, 5, 5, 1, 2], [1, 1, 1, 0, 0, 2, 2, 2, 1, 1, 3, 3, 2, 1, 1, 4, 4, 2, 1, 1, 5, 4, 2, 1, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 4, 1, 3, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 2, 4, 1, 3, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 3, 2, 4, 1, 5, 6, 2, 3], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 4, 1, 5, 6, 3, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 4, 1, 6, 3, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 2, 4, 1, 6, 5, 2, 3], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 4, 1, 6, 5, 3, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 4, 2, 3, 6, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 4, 2, 5, 6, 1, 3], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 4, 2, 6, 3, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 4, 2, 6, 5, 1, 3], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 4, 3, 1, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 4, 3, 1, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 3, 2, 4, 3, 2, 6, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 2, 4, 3, 5, 6, 1, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 4, 3, 6, 2, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 2, 4, 3, 6, 5, 1, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 5, 1, 3, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 2, 5, 1, 3, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 5, 1, 4, 6, 2, 3], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 5, 1, 4, 6, 3, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 5, 2, 3, 6, 1, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 2, 5, 2, 4, 6, 1, 3], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 5, 3, 1, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 3, 2, 5, 3, 1, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 5, 3, 2, 6, 1, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 3, 2, 5, 3, 4, 6, 1, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 6, 1, 3, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 2, 6, 1, 3, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 2, 6, 1, 3, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 2, 6, 1, 4, 3, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 2, 6, 1, 4, 5, 2, 3], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 6, 1, 4, 5, 3, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 6, 2, 3, 4, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 6, 2, 3, 5, 1, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 2, 6, 2, 4, 3, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 6, 2, 4, 5, 1, 3], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 0),
  ([5, 3, 2, 6, 3, 1, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 2, 6, 3, 1, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 3, 2, 6, 3, 1, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 2, 6, 3, 2, 4, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 2, 6, 3, 2, 5, 1, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 3, 2, 6, 3, 4, 2, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 2, 6, 3, 4, 5, 1, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 2, 1, 1, 0, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 4, 1, 2, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 3, 4, 1, 2, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 3, 3, 4, 1, 5, 6, 2, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 4, 1, 6, 2, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 3, 4, 1, 6, 5, 2, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 4, 2, 1, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 3, 4, 2, 1, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 3, 3, 4, 2, 2, 6, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 3, 4, 2, 5, 6, 1, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 4, 2, 6, 2, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 3, 4, 2, 6, 5, 1, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 5, 1, 2, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 3, 5, 1, 2, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 5, 1, 4, 6, 2, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 5, 2, 1, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 3, 3, 5, 2, 1, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 5, 2, 2, 6, 1, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 3, 3, 5, 2, 4, 6, 1, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 6, 1, 2, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 3, 6, 1, 2, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 3, 3, 6, 1, 2, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 3, 3, 6, 1, 4, 2, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 3, 6, 1, 4, 5, 2, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 6, 2, 1, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 3, 3, 6, 2, 1, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 3, 3, 6, 2, 1, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 3, 3, 6, 2, 2, 4, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 3, 3, 6, 2, 2, 5, 1, 4], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 3, 3, 6, 2, 4, 2, 1, 5], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 3, 3, 6, 2, 4, 5, 1, 2], [1, 1, 1, 1, 0, 2, 2, 1, 1, 0, 3, 3, 1, 1, 0, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 4, 2, 3, 1, 3, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 4, 2, 3, 1, 3, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 2, 3, 1, 5, 6, 2, 3], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 4, 2, 3, 1, 5, 6, 3, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 4, 2, 3, 1, 6, 3, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 4, 2, 3, 1, 6, 5, 2, 3], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 4, 2, 3, 1, 6, 5, 3, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 4, 2, 3, 2, 3, 6, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 2, 3, 2, 5, 6, 1, 3], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 4, 2, 3, 2, 6, 3, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 2, 3, 2, 6, 5, 1, 3], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 4, 2, 3, 3, 1, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 4, 2, 3, 3, 1, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 2, 3, 3, 2, 6, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 2, 3, 3, 5, 6, 1, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 4, 2, 3, 3, 6, 2, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 2, 3, 3, 6, 5, 1, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 2, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 4, 3, 2, 1, 3, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 3, 2, 1, 3, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 2, 1, 5, 6, 2, 3], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 4, 3, 2, 1, 5, 6, 3, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 2, 1, 6, 3, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 3, 2, 1, 6, 5, 2, 3], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 4, 3, 2, 1, 6, 5, 3, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 2, 2, 3, 6, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 3, 2, 2, 5, 6, 1, 3], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 4, 3, 2, 2, 6, 3, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 3, 2, 2, 6, 5, 1, 3], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 3, 2, 1, 0, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 4, 3, 3, 1, 2, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 3, 3, 1, 2, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 3, 1, 5, 6, 2, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 4, 3, 3, 1, 6, 2, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 3, 3, 1, 6, 5, 2, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 4, 4, 2, 1, 0, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 4, 3, 3, 2, 1, 6, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 4, 3, 3, 2, 1, 6, 5, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1], 0),
  ([5, 4, 3, 3, 2, 2, 6, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 4, 2, 1, 0, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 4, 3, 3, 2, 5, 6, 1, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 4, 3, 3, 2, 6, 2, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 4, 3, 3, 2, 6, 5, 1, 2], [1, 1, 1, 1, 0, 2, 2, 2, 1, 0, 3, 3, 2, 1, 0, 4, 4, 2, 1, 0, 5, 4, 2, 1, 0, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 5, 2, 3, 1, 3, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 5, 2, 3, 1, 3, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 5, 2, 3, 1, 4, 6, 2, 3], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 5, 2, 3, 1, 4, 6, 3, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 5, 2, 3, 2, 3, 6, 1, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 5, 2, 3, 2, 4, 6, 1, 3], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 5, 2, 3, 3, 1, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 5, 2, 3, 3, 1, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 5, 2, 3, 3, 2, 6, 1, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 5, 2, 3, 3, 4, 6, 1, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 2, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 5, 3, 2, 1, 3, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 5, 3, 2, 1, 3, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 5, 3, 2, 1, 4, 6, 2, 3], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 5, 3, 2, 1, 4, 6, 3, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 5, 3, 2, 2, 3, 6, 1, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 5, 3, 2, 2, 4, 6, 1, 3], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 3, 2, 2, 0, 5, 3, 2, 2, 0, 6, 4, 3, 2, 0, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 5, 3, 3, 1, 2, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 5, 3, 3, 1, 2, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 5, 3, 3, 1, 4, 6, 2, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 4, 4, 2, 2, 0, 5, 5, 3, 2, 0, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 5, 3, 3, 2, 1, 6, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 5, 3, 3, 2, 1, 6, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 5, 3, 3, 2, 2, 6, 1, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 5, 3, 3, 2, 4, 6, 1, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 3, 3, 2, 2, 0, 4, 4, 2, 2, 0, 5, 4, 2, 2, 0, 6, 5, 3, 2, 0, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 2, 3, 1, 3, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 6, 2, 3, 1, 3, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 6, 2, 3, 1, 3, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 2, 3, 1, 4, 3, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 6, 2, 3, 1, 4, 5, 2, 3], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 6, 2, 3, 1, 4, 5, 3, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 6, 2, 3, 2, 3, 4, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 2, 3, 2, 3, 5, 1, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 6, 2, 3, 2, 4, 3, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 2, 3, 2, 4, 5, 1, 3], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 6, 2, 3, 3, 1, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 6, 2, 3, 3, 1, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 6, 2, 3, 3, 1, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 6, 2, 3, 3, 2, 4, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 2, 3, 3, 2, 5, 1, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 6, 2, 3, 3, 4, 2, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 2, 3, 3, 4, 5, 1, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 2, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 3, 2, 1, 3, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 3, 2, 1, 3, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 6, 3, 2, 1, 3, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 6, 3, 2, 1, 4, 3, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 3, 2, 1, 4, 5, 2, 3], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 5, 4, 3, 1], 1),
  ([5, 6, 3, 2, 1, 4, 5, 3, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 4, 3, 2, 1, 6, 5, 4, 3, 1, 7, 6, 4, 3, 1], 0),
  ([5, 6, 3, 2, 2, 3, 4, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 3, 2, 2, 3, 5, 1, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 6, 3, 2, 2, 4, 3, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 3, 2, 2, 4, 5, 1, 3], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 3, 2, 2, 1, 5, 3, 2, 2, 1, 6, 4, 3, 2, 1, 7, 5, 4, 3, 1, 7, 5, 4, 3, 1], -1),
  ([5, 6, 3, 3, 1, 2, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 3, 3, 1, 2, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 0),
  ([5, 6, 3, 3, 1, 2, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], 1),
  ([5, 6, 3, 3, 1, 4, 2, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 3, 3, 1, 4, 5, 2, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 4, 4, 2, 2, 1, 5, 5, 3, 2, 1, 6, 6, 4, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 3, 3, 2, 1, 4, 2, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1], 0),
  ([5, 6, 3, 3, 2, 1, 5, 2, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 5, 3, 3, 1], 1),
  ([5, 6, 3, 3, 2, 1, 5, 4, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 3, 1, 7, 6, 4, 3, 1], -1),
  ([5, 6, 3, 3, 2, 2, 4, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], 1),
  ([5, 6, 3, 3, 2, 2, 5, 1, 4], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 4, 2, 2, 1, 7, 5, 3, 3, 1, 7, 5, 3, 3, 1], -1),
  ([5, 6, 3, 3, 2, 4, 2, 1, 5], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 5, 3, 2, 1, 7, 5, 3, 2, 1], -1),
  ([5, 6, 3, 3, 2, 4, 5, 1, 2], [1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 4, 4, 2, 2, 1, 5, 4, 2, 2, 1, 6, 5, 3, 2, 1, 7, 6, 4, 3, 1, 7, 6, 4, 3, 1], 1)]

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

lemma T_sum : ∀ z ∈ T, below z.2.1 T = if z.1 = aL then 1 else 0 := by decide +kernel

end Swarm
