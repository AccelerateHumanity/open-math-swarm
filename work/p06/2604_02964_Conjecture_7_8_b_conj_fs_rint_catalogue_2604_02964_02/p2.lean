/-! ### The finite automaton -/

/-- The nine states of the automaton. -/
inductive Lab | s0 | s1 | vm | vp | d2 | d1 | d0 | e2 | e0
  deriving DecidableEq

/-- Meaning of the states: `k` is the last position, `z` its value, `a` the first position of the
last block, `ca` its value, `cq` the value at the first position of the block before,
`cy` the value at position `k - 1`. -/
def Corr : Lab → (k z a ca cq cy : ℕ) → Prop
  | .s0, k, z, a, _, _, _ => z = k ∧ a = k
  | .s1, k, z, a, _, _, _ => z = k ∧ a < k
  | .vm, k, z, a, ca, _, cy => a < k ∧ z < cy ∧ z < ca
  | .vp, k, z, a, ca, _, cy => a < k ∧ z < cy ∧ ca < z
  | .d2, k, z, a, _, cq, _ => a = k ∧ z < k ∧ cq = k
  | .d1, k, z, a, _, cq, _ => a = k ∧ z < cq ∧ cq < k
  | .d0, k, z, a, _, cq, _ => a = k ∧ z < k ∧ cq ≤ z
  | .e2, k, z, a, ca, cq, cy => a < k ∧ cy < z ∧ ca < z ∧ z < k ∧ cq = k
  | .e0, k, z, a, ca, cq, cy => a < k ∧ cy < z ∧ ca < z ∧ z < k ∧ cq ≤ z

/-- The state of a pair `(c, I)`. -/
def St (l : Lab) (k : ℕ) (c : Perm ℕ) (I : Finset ℕ) : Prop :=
  Corr l k (c k) (fst I k) (c (fst I k)) (c (prv I k)) (c (k - 1))

/-- Transitions: new state, whether the new position joins the last block, the extension of the
permutation, and the change of the number of records. -/
def next : Lab → List (Lab × Bool × G × ℤ)
  | .s0 => [(.s0, false, .I, 1), (.d2, false, .R, 0), (.s1, true, .I, 0), (.vm, true, .R, -1)]
  | .s1 => [(.s0, false, .I, 1), (.d0, false, .R, 1), (.s1, true, .I, 0), (.vp, true, .R, 0)]
  | .vm => [(.d1, false, .R, 1), (.vm, true, .R, 0)]
  | .vp => [(.d0, false, .R, 1), (.vp, true, .R, 0)]
  | .d2 => [(.d2, false, .R, 0), (.s1, true, .I, 0), (.e2, true, .L, 0), (.vm, true, .R, -1)]
  | .d1 => [(.d2, false, .R, 0), (.s1, true, .I, 0), (.e0, true, .L, 0), (.vm, true, .R, -1)]
  | .d0 => [(.s0, false, .I, 1), (.d0, false, .L, 1), (.d2, false, .R, 0), (.s1, true, .I, 0),
      (.e0, true, .L, 0), (.vm, true, .R, -1)]
  | .e2 => [(.d0, false, .R, 1), (.s1, true, .I, 0), (.e2, true, .L, 0), (.vp, true, .R, 0)]
  | .e0 => [(.s0, false, .I, 1), (.d0, false, .L, 1), (.d0, false, .R, 1), (.s1, true, .I, 0),
      (.e0, true, .L, 0), (.vp, true, .R, 0)]

/-- A labelled pair `(c, I)` together with its number of records. -/
structure Conf where
  /-- state -/
  l : Lab
  /-- permutation -/
  c : Perm ℕ
  /-- set of joined positions -/
  I : Finset ℕ
  /-- number of records -/
  r : ℤ

/-- New set of joined positions. -/
def jn (j : Bool) (k : ℕ) (I : Finset ℕ) : Finset ℕ := if j then insert k I else I

/-- The extensions of a configuration. -/
def step (k : ℕ) (x : Conf) : List Conf :=
  (next x.l).map fun t => ⟨t.1, app t.2.2.1 k x.c, jn t.2.1 k x.I, x.r + t.2.2.2⟩

/-- All configurations with last position `k`. -/
def confs : ℕ → List Conf
  | 0 => [⟨.s0, 1, ∅, 1⟩]
  | k + 1 => (confs k).flatMap (step k)

/-- The conditions on `(c, I)` that are not affected by later extensions. -/
structure GI (k : ℕ) (c : Perm ℕ) (I : Finset ℕ) : Prop where
  bool : IsBoolean (k + 1) c
  sub : ∀ i ∈ I, i < k
  edge : ∀ i ∈ I, i + 1 < k → c i < c (i + 1)
  con : ∀ e < k, e ∉ I → c (prv I e) ≤ c e

lemma app_val {k c} (h : c ∈ Sn (k + 1)) (g : G) {i} (hi : i ≤ k + 1) : app g k c i =
    match g with
    | .I => if i = k + 1 then k + 1 else c i
    | .R => if i = k then k + 1 else if i = k + 1 then c k else c i
    | .L => if i = k + 1 then k else if c i = k then k + 1 else c i := by
  have h1 := h (k + 1) le_rfl
  cases g with
  | I => simp only [app]; split_ifs with h2
         · rw [h2, h1]
         · rfl
  | R => simp only [app, Perm.mul_apply, simple_apply]
         split_ifs <;> simp_all
  | L => simp only [app, Perm.mul_apply, simple_apply]
         split_ifs with h2 h3 h4 h5 h6 <;> try simp_all
         have := Sn_lt h (show i < k + 1 by omega)
         omega

lemma jn_iff {j k I} {i : ℕ} (h : i < k) : i ∈ jn j k I ↔ i ∈ I := by
  unfold jn; split_ifs
  · simp; omega
  · rfl

lemma fst_jn {j k I} {i : ℕ} (h : i ≤ k) : fst (jn j k I) i = fst I i :=
  fst_congr fun _ hj => jn_iff (by omega)

lemma prv_jn {j k I} {i : ℕ} (h : i ≤ k) : prv (jn j k I) i = prv I i :=
  prv_congr fun _ hj => jn_iff (by omega)

lemma mem_jn {j k I} (hI : ∀ i ∈ I, i < k) : k ∈ jn j k I ↔ j = true := by
  unfold jn; split_ifs with h
  · simp [h]
  · simp only [h]; simp; intro h; have := hI k h; omega

lemma fst_jn_succ {j k I} (hI : ∀ i ∈ I, i < k) :
    fst (jn j k I) (k + 1) = if j then fst I k else k + 1 := by
  rw [fst, fst_jn le_rfl]; simp only [mem_jn hI]

lemma prv_jn_succ {j k I} (hI : ∀ i ∈ I, i < k) :
    prv (jn j k I) (k + 1) = if j then prv I k else fst I k := by
  rw [prv, fst_jn_succ hI]
  have := fst_le I k
  split_ifs
  · rw [fst_jn (by omega), prv]
  · rw [fst_jn (by omega)]; simp

/-- Numerical facts about a pair. -/
lemma facts {k c I} (h : c ∈ Sn (k + 1)) :
    c k ≤ k ∧ c (fst I k) ≤ k ∧ c (prv I k) ≤ k ∧ c (k - 1) ≤ k ∧ fst I k ≤ k ∧ prv I k ≤ fst I k ∧
    (fst I k = k ↔ c (fst I k) = c k) ∧ (prv I k = k ↔ c (prv I k) = c k) ∧
    (prv I k = fst I k ↔ c (prv I k) = c (fst I k)) ∧ (k - 1 = k ↔ c (k - 1) = c k) := by
  have h1 := fst_le I k
  have h2 := prv_le I k
  have h3 := fun i (hi : i < k + 1) => Sn_lt h hi
  refine ⟨?_, ?_, ?_, ?_, h1, h2, c.injective.eq_iff.symm, c.injective.eq_iff.symm,
    c.injective.eq_iff.symm, c.injective.eq_iff.symm⟩ <;>
  exact Nat.lt_succ_iff.1 (h3 _ (by omega))

lemma st_next {l k c I} (hc : c ∈ Sn (k + 1)) (hI : ∀ i ∈ I, i < k) (hs : St l k c I) :
    ∀ t ∈ next l, St t.1 (k + 1) (app t.2.2.1 k c) (jn t.2.1 k I) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := facts (I := I) hc
  unfold St at hs
  have e1 : ∀ g, _ := fun g => app_val hc g (i := k + 1) (by omega)
  have e2 : ∀ g, _ := fun g => app_val hc g (i := k) (by omega)
  have e3 : ∀ g, _ := fun g => app_val hc g (i := fst I k) (by omega)
  have e4 : ∀ g, _ := fun g => app_val hc g (i := prv I k) (by omega)
  cases l <;> simp only [next, List.forall_mem_cons, Corr] at hs ⊢ <;> and_intros <;>
  first
  | (intro x hx; simp at hx; done)
  | (simp only [St, Corr, fst_jn_succ hI, prv_jn_succ hI, Nat.add_sub_cancel, ite_true, e1, e2, e3,
      e4, Bool.false_eq_true, ite_false]
     first | done | omega | (split_ifs <;> omega))

lemma gi_next {l k c I} (h : GI k c I) (hs : St l k c I) :
    ∀ t ∈ next l, GI (k + 1) (app t.2.2.1 k c) (jn t.2.1 k I) := by
  have hc := bool_mem h.bool
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := facts (I := I) hc
  unfold St at hs
  have key : ∀ t ∈ next l, (t.2.2.1 ≠ G.R → fst I k < k → c (k - 1) < c k) ∧
      (t.2.2.1 ≠ G.R → t.2.1 = false → c (prv I k) ≤ c k) := by
    cases l <;> simp only [next, List.forall_mem_cons, Corr] at hs ⊢ <;> and_intros <;>
    first
    | (intro x hx; simp at hx; done)
    | (simp; done)
    | (simp; omega)
  intro t ht
  obtain ⟨k1, k2⟩ := key t ht
  obtain ⟨l', j, g, d⟩ := t
  simp only at k1 k2 ⊢
  refine ⟨bool_app g h.bool, ?_, ?_, ?_⟩
  · intro i hi
    unfold jn at hi
    split_ifs at hi
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · omega
      · have := h.sub i hi; omega
    · have := h.sub i hi; omega
  · intro i hi hik
    have hi' := (jn_iff (show i < k by omega)).1 hi
    have hv := app_val hc g (i := i) (by omega)
    have hv' := app_val hc g (i := i + 1) (by omega)
    have b1 := Sn_lt hc (show i < k + 1 by omega)
    have b2 := Sn_lt hc (show i + 1 < k + 1 by omega)
    rw [hv, hv']
    rcases Nat.lt_or_ge (i + 1) k with hlt | hge
    · have := h.edge i hi' hlt
      cases g <;> simp only <;> split_ifs <;> omega
    · obtain rfl : k = i + 1 := by omega
      have hf : fst I (i + 1) < i + 1 := by
        rw [fst, ite_eq_left hi']; have := fst_le I i; omega
      simp only [Nat.add_sub_cancel] at k1
      cases g
      · have := k1 (by simp) hf
        simp only; split_ifs <;> omega
      · have := k1 (by simp) hf
        simp only; split_ifs <;> omega
      · simp only; split_ifs <;> omega
  · intro e he heI
    rw [prv_jn (by omega)]
    have p1 := prv_le I e
    have p2 := fst_le I e
    have hv := app_val hc g (i := e) (by omega)
    have hv' := app_val hc g (i := prv I e) (by omega)
    have b1 := Sn_lt hc (show e < k + 1 by omega)
    have b2 := Sn_lt hc (show prv I e < k + 1 by omega)
    rw [hv, hv']
    rcases Nat.lt_or_ge e k with hlt | hge
    · have := h.con e hlt (fun h => heI ((jn_iff hlt).2 h))
      cases g <;> simp only <;> split_ifs <;> omega
    · have hek : e = k := by omega
      subst hek
      have hj : j = false := by
        rw [mem_jn h.sub] at heI; simpa using heI
      cases g
      · have := k2 (by simp) hj
        simp only; split_ifs <;> omega
      · have := k2 (by simp) hj
        simp only; split_ifs <;> omega
      · simp only; split_ifs <;> omega

/-- The records of `w`, seen on `(c, I)`. -/
def Rs (k : ℕ) (c : Perm ℕ) (I : Finset ℕ) : Set ℕ :=
  {u | u ≤ k ∧ fst I u = u ∧ ∀ u', u < u' → c u < c u'}

lemma Rs_finite (k c I) : (Rs k c I).Finite := (Set.finite_Iic k).subset fun _ h => h.1

lemma Rs_next {k c I} (hc : c ∈ Sn (k + 1)) (hI : ∀ i ∈ I, i < k) (j : Bool) (g : G)
    (hg : g = .L → c k ≠ k) :
    ((Rs (k + 1) (app g k c) (jn j k I)).ncard : ℤ) = (Rs k c I).ncard + (if j then 0 else 1)
      - (if g = .R ∧ fst I k = k then 1 else 0) := by
  have hc' : app g k c ∈ Sn (k + 2) := by
    intro i hi
    cases g
    · exact hc i (by omega)
    · simp only [app, Perm.mul_apply]
      rw [hc i (by omega), simple_apply]; split_ifs <;> omega
    · simp only [app, Perm.mul_apply]
      rw [simple_apply]
      split_ifs
      · omega
      · omega
      · exact hc i (by omega)
  have hlow : ∀ u < k, u ∈ Rs (k + 1) (app g k c) (jn j k I) ↔ u ∈ Rs k c I := by
    intro u hu
    simp only [Rs, Set.mem_ofPred_eq, fst_jn (j := j) (I := I) hu.le]
    refine and_congr (by omega) (and_congr Iff.rfl ?_)
    have bu := Sn_lt hc (show u < k + 1 by omega)
    have bk := Sn_lt hc (show k < k + 1 by omega)
    have vu := app_val hc g (i := u) (by omega)
    have nuk : c u ≠ c k := fun h => by have := c.injective h; omega
    constructor
    · intro h u' hu'
      rcases Nat.lt_or_ge k u' with h1 | h1
      · rw [hc u' (by omega)]; omega
      · have h2 := h u' hu'
        have h3 := h (k + 1) (by omega)
        have b' := Sn_lt hc (show u' < k + 1 by omega)
        have ne : c u ≠ c u' := fun h => by have := c.injective h; omega
        rw [vu, app_val hc g (by omega)] at h2 h3
        cases g <;> simp only at h2 h3 <;> split_ifs at h2 h3 <;> first | omega | (subst_vars; omega)
    · intro h u' hu'
      rcases Nat.lt_or_ge (k + 1) u' with h1 | h1
      · rw [hc' u' (by omega)]
        have := Sn_lt hc' (show u < k + 2 by omega)
        omega
      · have hk := h k hu
        rw [vu, app_val hc g (by omega)]
        rcases Nat.lt_or_ge k u' with h4 | h4
        · cases g <;> simp only <;> split_ifs <;> omega
        · have h2 := h u' hu'
          have b' := Sn_lt hc (show u' < k + 1 by omega)
          cases g <;> simp only <;> split_ifs <;> omega
  have htop : k + 1 ∈ Rs (k + 1) (app g k c) (jn j k I) ↔ j = false := by
    simp only [Rs, Set.mem_ofPred_eq, fst_jn_succ hI]
    have := fst_le I k
    constructor
    · rintro ⟨-, h, -⟩
      by_contra hj; simp only [Bool.not_eq_false] at hj; simp [hj] at h; omega
    · intro hj
      refine ⟨le_rfl, by simp [hj], fun u' hu' => ?_⟩
      rw [hc' u' (by omega)]
      have := Sn_lt hc' (show k + 1 < k + 2 by omega)
      omega
  have hk1 : k ∈ Rs k c I ↔ fst I k = k := by
    simp only [Rs, Set.mem_ofPred_eq]
    refine ⟨fun h => h.2.1, fun h => ⟨le_rfl, h, fun u' hu' => ?_⟩⟩
    rw [hc u' (by omega)]
    have := Sn_lt hc (show k < k + 1 by omega)
    omega
  have hk2 : k ∈ Rs (k + 1) (app g k c) (jn j k I) ↔ fst I k = k ∧ g ≠ .R := by
    simp only [Rs, Set.mem_ofPred_eq, fst_jn (j := j) (I := I) le_rfl]
    have bk := Sn_lt hc (show k < k + 1 by omega)
    constructor
    · rintro ⟨-, h, h'⟩
      refine ⟨h, ?_⟩
      rintro rfl
      have := h' (k + 1) (by omega)
      rw [app_val hc _ (by omega), app_val hc _ (by omega)] at this
      simp at this; omega
    · rintro ⟨h, h'⟩
      refine ⟨by omega, h, fun u' hu' => ?_⟩
      rcases Nat.lt_or_ge (k + 1) u' with h1 | h1
      · rw [hc' u' (by omega)]
        have := Sn_lt hc' (show k < k + 2 by omega)
        omega
      · have : u' = k + 1 := by omega
        subst this
        rw [app_val hc _ (by omega), app_val hc _ (by omega)]
        cases g
        · simp; omega
        · have := hg rfl
          simp [this]; omega
        · exact absurd rfl h'
  have hB : (Rs k c I \ {k}).Finite := (Rs_finite k c I).subset Set.sdiff_subset
  have hcard1 : (Rs k c I).ncard = (Rs k c I \ {k}).ncard + if fst I k = k then 1 else 0 := by
    split_ifs with h
    · exact (Set.ncard_sdiff_singleton_add_one (hk1.2 h) (Rs_finite k c I)).symm
    · rw [Set.sdiff_singleton_eq_self (fun h' => h (hk1.1 h'))]; rfl
  have hset : Rs (k + 1) (app g k c) (jn j k I) =
      ((Rs k c I \ {k}) ∪ (if fst I k = k ∧ g ≠ .R then {k} else ∅)) ∪
        (if j = false then {k + 1} else ∅) := by
    ext u
    have hu1 : u ∈ (if fst I k = k ∧ g ≠ .R then ({k} : Set ℕ) else ∅) ↔
        u = k ∧ (fst I k = k ∧ g ≠ .R) := by split_ifs with h <;> simp [h]
    have hu2 : u ∈ (if j = false then ({k + 1} : Set ℕ) else ∅) ↔ u = k + 1 ∧ j = false := by
      split_ifs with h <;> simp [h]
    rw [Set.mem_union, Set.mem_union, hu1, hu2, Set.mem_sdiff, Set.mem_singleton_iff]
    rcases lt_trichotomy u k with h | h | h
    · rw [hlow u h]
      constructor
      · intro h'; exact Or.inl (Or.inl ⟨h', by omega⟩)
      · rintro ((h' | h') | h')
        · exact h'.1
        · omega
        · omega
    · subst h; rw [hk2]
      constructor
      · intro h'; exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · rintro ((h' | h') | h')
        · exact absurd rfl h'.2
        · exact h'.2
        · omega
    · constructor
      · intro h'
        have := h'.1
        have h2 : u = k + 1 := by omega
        subst h2; exact Or.inr ⟨rfl, htop.1 h'⟩
      · rintro ((h' | h') | h')
        · have := h'.1.1; omega
        · omega
        · rw [h'.1]; exact htop.2 h'.2
  have f1 : (if fst I k = k ∧ g ≠ .R then ({k} : Set ℕ) else ∅).Finite := by split_ifs <;> simp
  have f2 : (if j = false then ({k + 1} : Set ℕ) else ∅).Finite := by split_ifs <;> simp
  rw [hset, Set.ncard_union_eq _ (hB.union f1) f2, Set.ncard_union_eq _ hB f1, hcard1]
  · by_cases h1 : fst I k = k <;> by_cases h2 : g = .R <;> cases j <;> simp [h1, h2]
  · split_ifs <;> simp
  · rw [Set.disjoint_left]
    intro u hu hu'
    have h1 : u = k + 1 := by split_ifs at hu' <;> simp_all
    have h2 : u ≤ k := by
      rcases hu with h | h
      · exact h.1.1
      · split_ifs at h <;> simp_all
    omega

lemma sound {k} : ∀ x ∈ confs k, GI k x.c x.I ∧ St x.l k x.c x.I ∧
    x.r = (Rs k x.c x.I).ncard := by
  induction k with
  | zero =>
    intro x hx
    simp only [confs, List.mem_singleton] at hx
    subst hx
    refine ⟨⟨⟨[], by simp, by simp, by simp⟩, by simp, by simp, by simp⟩, by simp [St, Corr, fst], ?_⟩
    have : Rs 0 1 ∅ = {0} := by
      ext u; simp only [Rs, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h; omega
      · rintro rfl; simp [fst]
    simp [this]
  | succ k ih =>
    intro x hx
    simp only [confs, List.mem_flatMap, step, List.mem_map] at hx
    obtain ⟨y, hy, t, ht, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := ih y hy
    have hc := bool_mem h1.bool
    refine ⟨gi_next h1 h2 t ht, st_next hc h1.sub h2 t ht, ?_⟩
    have hd : (t.2.2.1 = .L → y.c k ≠ k) ∧
        t.2.2.2 = (if t.2.1 then 0 else 1) - (if t.2.2.1 = .R ∧ fst y.I k = k then 1 else 0) := by
      unfold St at h2
      revert t
      cases hl : y.l <;> rw [hl] at h2 <;>
        simp only [next, List.forall_mem_cons, Corr] at h2 ⊢ <;> and_intros <;>
      first
      | (intro x hx; simp at hx; done)
      | (simp; done)
      | (simp; omega)
    simp only
    rw [Rs_next hc h1.sub _ _ hd.1, h3, hd.2]; ring
