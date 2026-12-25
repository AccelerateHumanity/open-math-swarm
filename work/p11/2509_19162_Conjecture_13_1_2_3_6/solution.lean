import Mathlib

namespace Swarm

/-- Binary words of length `n` with `⌊n/2⌋` zeros (`false`) and hence `n - ⌊n/2⌋` ones (`true`). -/
abbrev Word (n : ℕ) : Type := {w : List Bool // w.length = n ∧ w.count false = n / 2}

/-- The sorted word: first all zeros, then all ones. -/
def sortedWord (n : ℕ) : Word n :=
  ⟨List.replicate (n / 2) false ++ List.replicate (n - n / 2) true, by
    constructor
    · simp only [List.length_append, List.length_replicate]; omega
    · simp [List.count_append, List.count_replicate]⟩

/-- `w'` arises from `w` by a reversal: a contiguous segment `u` (of length at least 2) is reversed. -/
def Reversal (w w' : List Bool) : Prop :=
  ∃ x u y : List Bool, 2 ≤ u.length ∧ w = x ++ u ++ y ∧ w' = x ++ u.reverse ++ y

/-- `w'` arises from `w` by a transposon (block transposition): two adjacent nonempty contiguous
segments `u`, `v` are exchanged. -/
def Transposon (w w' : List Bool) : Prop :=
  ∃ x u v y : List Bool, u ≠ [] ∧ v ≠ [] ∧ w = x ++ u ++ v ++ y ∧ w' = x ++ v ++ u ++ y

/-- The Schreier coset graph (without loops) on binary words whose edges are the given moves. -/
def cosetGraph (move : List Bool → List Bool → Prop) (n : ℕ) : SimpleGraph (Word n) :=
  SimpleGraph.fromRel fun w w' => move w.1 w'.1

/-- The growth `a(n,k)`: the number of words at distance exactly `k` from the sorted word. -/
noncomputable def growth (move : List Bool → List Bool → Prop) (n k : ℕ) : ℕ :=
  Set.ncard {w : Word n | (cosetGraph move n).dist (sortedWord n) w = k}

/-- The antipodes: the words whose distance from the sorted word is maximal. -/
def antipodes (move : List Bool → List Bool → Prop) (n : ℕ) : Set (Word n) :=
  {w | ∀ v : Word n, (cosetGraph move n).dist (sortedWord n) v ≤
    (cosetGraph move n).dist (sortedWord n) w}

/-- The word `1,0,1,0,...,1,0` with `m` repeats of `1,0`. -/
def alt (m : ℕ) : List Bool := (List.replicate m [true, false]).flatten

/-- Conjecture 13, parts (1), (2), (3), (6), of arXiv:2509.19162 (CayleyPy Growth).
Consider binary words of length `n ≥ 2` with `⌊n/2⌋` zeros and `n - ⌊n/2⌋` ones.
(1) The growth from the sorted word is the same for reversals and for transposons.
For each of the two generating sets: every word can be reached (so distances are genuine);
(2) God's number, the largest distance from the sorted word, equals `⌊n/2⌋`;
(3) for `n = 2m` the growth is `binom(m,k)^2`, for `n = 2m+1` it is `binom(m,k) * binom(m+1,k)`,
`0 ≤ k ≤ m`;
(6) for even `n` there is a single farthest word, namely `1,0,1,0,...,1,0`; for odd `n = 2m+1` there
are `(n+1)/2` farthest words, namely those obtained from `1,0,...,1,0` by inserting one more `1`. -/
def Statement : Prop :=
  (∀ n, 2 ≤ n → ∀ k, growth Reversal n k = growth Transposon n k) ∧
  ∀ move, (move = Reversal ∨ move = Transposon) →
    (∀ n, 2 ≤ n → (cosetGraph move n).Connected) ∧
    (∀ n, 2 ≤ n → IsGreatest
      (Set.range fun w : Word n => (cosetGraph move n).dist (sortedWord n) w) (n / 2)) ∧
    (∀ m, 1 ≤ m → ∀ k ≤ m, growth move (2 * m) k = m.choose k ^ 2) ∧
    (∀ m, 1 ≤ m → ∀ k ≤ m, growth move (2 * m + 1) k = m.choose k * (m + 1).choose k) ∧
    (∀ n, 2 ≤ n → Even n → (antipodes move n).ncard = 1 ∧
      ∀ w : Word n, w ∈ antipodes move n ↔ w.1 = alt (n / 2)) ∧
    (∀ n, 2 ≤ n → Odd n → (antipodes move n).ncard = (n + 1) / 2 ∧
      ∀ w : Word n, w ∈ antipodes move n ↔
        ∃ i ≤ n / 2, w.1 = alt i ++ [true] ++ alt (n / 2 - i))

/-- 1 if the pair is `10`, else 0. -/
def j (a b : Bool) : ℕ := if a = true ∧ b = false then 1 else 0

/-- Number of factors `10`. -/
def D : List Bool → ℕ
  | [] => 0
  | a :: l => j a (l.head?.getD true) + D l

@[simp] lemma D_nil : D [] = 0 := rfl
lemma D_cons (a l) : D (a :: l) = j a (l.head?.getD true) + D l := rfl
@[simp] lemma j_false (b) : j false b = 0 := by simp [j]
@[simp] lemma j_true (a) : j a true = 0 := by simp [j]
@[simp] lemma j_tf : j true false = 1 := by simp [j]

lemma D_append (x y : List Bool) :
    D (x ++ y) = D x + D y + j (x.getLast?.getD false) (y.head?.getD true) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.cons_append, D_cons, D_cons, ih]
    cases x with
    | nil => simp; omega
    | cons b x => simp [List.getLast?_cons_cons]; omega

lemma ends (u : List Bool) (h : u ≠ []) :
    ∃ a b, u.head? = some a ∧ u.getLast? = some b :=
  ⟨u.head h, u.getLast h, List.head?_eq_some_head h, List.getLast?_eq_some_getLast h⟩

lemma D_reverse (u : List Bool) :
    ∀ a b, u.head? = some a → u.getLast? = some b →
      D u.reverse + a.toNat = D u + b.toNat := by
  induction u with
  | nil => simp
  | cons c u ih =>
    intro a b ha hb
    cases u with
    | nil => simp at ha hb; subst ha; subst hb; simp
    | cons d u =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      rw [List.getLast?_cons_cons] at hb
      have := ih d b rfl hb
      rw [List.reverse_cons, D_append, D_cons c (d :: u), D_cons c []]
      have h2 : (d :: u).reverse.getLast? = some d := by simp
      rw [h2]
      simp only [List.head?_cons, List.head?_nil, Option.getD_some, Option.getD_none, D_nil, j_true]
      revert this
      cases c <;> cases d <;> simp [j] <;> omega

/-- the number of factors `10` changes by at most one -/
def Near (w w' : List Bool) : Prop := D w ≤ D w' + 1 ∧ D w' ≤ D w + 1

lemma near_rev {w w'} (h : Reversal w w') : Near w w' := by
  obtain ⟨x, u, y, hu, rfl, rfl⟩ := h
  have hu' : u ≠ [] := by rintro rfl; simp at hu
  obtain ⟨a, b, ha, hb⟩ := ends u hu'
  have := D_reverse u a b ha hb
  unfold Near
  simp only [List.append_assoc, D_append, List.head?_append, List.head?_reverse,
    List.getLast?_reverse, ha, hb, Option.some_or, Option.getD_some]
  generalize x.getLast?.getD false = p
  generalize y.head?.getD true = q
  revert this
  cases a <;> cases b <;> cases p <;> cases q <;> simp [j] <;> omega

lemma near_tra {w w'} (h : Transposon w w') : Near w w' := by
  obtain ⟨x, u, v, y, hu, hv, rfl, rfl⟩ := h
  obtain ⟨a, b, ha, hb⟩ := ends u hu
  obtain ⟨c, d, hc, hd⟩ := ends v hv
  unfold Near
  simp only [List.append_assoc, D_append, List.head?_append, 
    ha, hb, hc, hd, Option.some_or, Option.getD_some]
  generalize x.getLast?.getD false = p
  generalize y.head?.getD true = q
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;> simp [j] <;> omega

lemma strip (l : List Bool) :
    ∃ b y, l = List.replicate b false ++ y ∧ y.head?.getD true = true := by
  induction l with
  | nil => exact ⟨0, [], by simp⟩
  | cons c l ih =>
    cases c with
    | true => exact ⟨0, true :: l, by simp⟩
    | false =>
      obtain ⟨b, y, rfl, h⟩ := ih
      exact ⟨b + 1, y, by simp [List.replicate_succ], h⟩

lemma decomp (l : List Bool) : D l ≠ 0 → ∃ x a b y,
    l = x ++ List.replicate (a + 1) true ++ List.replicate (b + 1) false ++ y ∧
    x.getLast?.getD false = false ∧ y.head?.getD true = true := by
  induction l with
  | nil => simp
  | cons c l ih =>
    intro h
    by_cases hc : c = true ∧ l.head?.getD true = false
    · obtain ⟨rfl, hl⟩ := hc
      cases l with
      | nil => simp at hl
      | cons d l =>
        simp at hl; subst hl
        obtain ⟨b, y, rfl, hy⟩ := strip l
        exact ⟨[], 0, b, y, by simp [List.replicate_succ], rfl, hy⟩
    · have h0 : D l ≠ 0 := by
        rw [D_cons] at h
        simpa [j, hc] using h
      obtain ⟨x, a, b, y, rfl, hx, hy⟩ := ih h0
      cases x with
      | nil =>
        cases c with
        | true => exact ⟨[], a + 1, b, y, by simp [List.replicate_succ], rfl, hy⟩
        | false => exact ⟨[false], a, b, y, by simp, rfl, hy⟩
      | cons e x =>
        refine ⟨c :: e :: x, a, b, y, by simp, ?_, hy⟩
        rw [List.getLast?_cons_cons]; exact hx

lemma D_rep (a : ℕ) (c : Bool) : D (List.replicate a c) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, D_cons, ih]
    cases a <;> cases c <;> simp [List.replicate_succ]

lemma improve (l : List Bool) (h : D l ≠ 0) :
    ∃ l', Reversal l l' ∧ Transposon l l' ∧ D l' + 1 = D l ∧ l'.Perm l := by
  obtain ⟨x, a, b, y, rfl, hx, hy⟩ := decomp l h
  refine ⟨x ++ List.replicate (b + 1) false ++ List.replicate (a + 1) true ++ y,
    ⟨x, List.replicate (a + 1) true ++ List.replicate (b + 1) false, y, ?_, by simp, by simp⟩,
    ⟨x, _, _, y, by simp, by simp, rfl, rfl⟩, ?_, ?_⟩
  · simp; omega
  · simp only [List.append_assoc, D_append, D_rep, hx, hy, List.head?_append, List.getLast?_append,
      List.head?_replicate, List.getLast?_replicate]
    simp
    omega
  · simp only [List.append_assoc]
    refine List.Perm.append_left x ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right y List.perm_append_comm

lemma D_zero (l : List Bool) (h : D l = 0) :
    l = List.replicate (l.count false) false ++ List.replicate (l.count true) true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [D_cons] at h
    have h1 := ih (by omega)
    cases c with
    | false => simpa [List.replicate_succ] using h1
    | true =>
      have h2 : l.count false = 0 := by
        by_contra h3
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h3
        rw [ht, Nat.succ_eq_add_one, List.replicate_succ] at h1
        rw [h1] at h
        simp at h
      rw [h2] at h1
      simp only [List.count_cons, h2]
      simpa [List.replicate_succ] using h1

lemma count_add (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => cases c <;> simp <;> omega

lemma eq_sorted {n} (w : Word n) (h : D w.1 = 0) : w = sortedWord n := by
  apply Subtype.ext
  have h1 := D_zero w.1 h
  have h2 := count_add w.1
  have h3 := w.2.1
  have h4 := w.2.2
  rw [h1]
  show _ = List.replicate (n / 2) false ++ List.replicate (n - n / 2) true
  rw [h4, show w.1.count true = n - n / 2 by omega]

lemma D_sorted (n) : D (sortedWord n).1 = 0 := by
  show D (List.replicate (n / 2) false ++ List.replicate (n - n / 2) true) = 0
  rw [D_append, D_rep, D_rep]
  simp only [List.head?_replicate]
  split <;> simp

section dist
variable {move : List Bool → List Bool → Prop} (hm : move = Reversal ∨ move = Transposon)
include hm

lemma near_move {w w'} (h : move w w') : Near w w' := by
  rcases hm with rfl | rfl
  · exact near_rev h
  · exact near_tra h

lemma walk_bound {n} {u v : Word n} (p : (cosetGraph move n).Walk u v) :
    D v.1 ≤ D u.1 + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h' := (SimpleGraph.fromRel_adj _ _ _).1 h
    rcases h'.2 with h1 | h1
    · have := (near_move hm h1).2; omega
    · have := (near_move hm h1).1; omega

lemma walk_exists {n} (k : ℕ) : ∀ w : Word n, D w.1 = k →
    ∃ p : (cosetGraph move n).Walk (sortedWord n) w, p.length = k := by
  induction k with
  | zero =>
    intro w h
    obtain rfl := eq_sorted w h
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro w h
    obtain ⟨l', h1, h2, h3, h4⟩ := improve w.1 (by omega)
    let w' : Word n := ⟨l', by rw [h4.length_eq]; exact w.2.1, by rw [h4.count_eq]; exact w.2.2⟩
    obtain ⟨p, hp⟩ := ih w' (by show D l' = k; omega)
    have hadj : (cosetGraph move n).Adj w' w := by
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inr ?_⟩
      · intro e
        have : l' = w.1 := congrArg Subtype.val e
        rw [this] at h3; omega
      · rcases hm with rfl | rfl
        · exact h1
        · exact h2
    exact ⟨p.concat hadj, by simp [hp]⟩

lemma dist_eq {n} (w : Word n) : (cosetGraph move n).dist (sortedWord n) w = D w.1 := by
  obtain ⟨p, hp⟩ := walk_exists hm _ w rfl
  apply le_antisymm
  · rw [← hp]; exact SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := walk_bound hm q
    rw [D_sorted] at this
    omega

lemma conn (n) : (cosetGraph move n).Connected := by
  have h : ∀ w, (cosetGraph move n).Reachable (sortedWord n) w := fun w =>
    (walk_exists hm _ w rfl).choose.reachable
  have : Nonempty (Word n) := ⟨sortedWord n⟩
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

end dist

/-- Words with `p` zeros, `q` ones and property `P`. -/
def S (p q : ℕ) (P : List Bool → Prop) : Set (List Bool) :=
  {l | l.count false = p ∧ l.count true = q ∧ P l}

lemma S_fin (p q P) : (S p q P).Finite := by
  refine (List.finite_length_eq Bool (p + q)).subset ?_
  rintro l ⟨h1, h2, -⟩
  have := count_add l
  show l.length = p + q
  omega

lemma ncard_cons (c : Bool) (s : Set (List Bool)) : ((List.cons c) '' s).ncard = s.ncard :=
  Set.ncard_image_of_injective _ (List.cons_injective)

lemma S_ss (p q P) : (S (p + 1) (q + 1) P).ncard =
    (S p (q + 1) fun l => P (false :: l)).ncard + (S (p + 1) q fun l => P (true :: l)).ncard := by
  have e : S (p + 1) (q + 1) P = (List.cons false '' S p (q + 1) fun l => P (false :: l)) ∪
      (List.cons true '' S (p + 1) q fun l => P (true :: l)) := by
    ext l
    rcases l with _ | ⟨c, l⟩
    · simp [S]
    · cases c <;> simp [S]
  rw [e, Set.ncard_union_eq _ ((S_fin _ _ _).image _) ((S_fin _ _ _).image _),
    ncard_cons, ncard_cons]
  rw [Set.disjoint_left]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
  exact absurd (List.cons.inj hb).1 (by decide)

lemma S_zs (q P) : (S 0 (q + 1) P).ncard = (S 0 q fun l => P (true :: l)).ncard := by
  have e : S 0 (q + 1) P = List.cons true '' S 0 q fun l => P (true :: l) := by
    ext l
    rcases l with _ | ⟨c, l⟩
    · simp [S]
    · cases c <;> simp [S]
  rw [e, ncard_cons]

lemma S_sz (p P) : (S (p + 1) 0 P).ncard = (S p 0 fun l => P (false :: l)).ncard := by
  have e : S (p + 1) 0 P = List.cons false '' S p 0 fun l => P (false :: l) := by
    ext l
    rcases l with _ | ⟨c, l⟩
    · simp [S]
    · cases c <;> simp [S]
  rw [e, ncard_cons]

lemma S_zz (P) (h : P []) : (S 0 0 P).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨[], ?_⟩
  ext l
  constructor
  · rintro ⟨h1, h2, -⟩
    have := count_add l
    exact List.length_eq_zero_iff.1 (by omega)
  · rintro rfl
    exact ⟨rfl, rfl, h⟩

lemma S_empty (p q P) (h : ∀ l, ¬ P l) : (S p q P).ncard = 0 := by
  have : S p q P = ∅ := by
    ext l; simp [S, h]
  rw [this, Set.ncard_empty]

lemma S_zz' (P) (h : ¬ P []) : (S 0 0 P).ncard = 0 := by
  have : S 0 0 P = ∅ := by
    ext l
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3⟩
    have := count_add l
    obtain rfl := List.length_eq_zero_iff.1 (show l.length = 0 by omega)
    exact h h3
  rw [this, Set.ncard_empty]

/-- value of the number of `l` with `D (true :: l) = k` -/
def G : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 0
  | p + 1, q, k + 1 => p.choose k * (q + 1).choose (k + 1)

lemma D_f (l) : D (false :: l) = D l := by simp [D_cons]
lemma D_tt (l) : D (true :: true :: l) = D (true :: l) := by simp [D_cons]
lemma D_tf (l) : D (true :: false :: l) = D l + 1 := by simp [D_cons]; omega
lemma D_t : D [true] = 0 := by simp [D_cons]

lemma count_main (n : ℕ) : ∀ p q, p + q = n → ∀ k,
    (S p q fun l => D l = k).ncard = p.choose k * q.choose k ∧
    (S p q fun l => D (true :: l) = k).ncard = G p q k := by
  induction n with
  | zero =>
    intro p q h k
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    cases k with
    | zero => exact ⟨by rw [S_zz (fun l => D l = 0) rfl]; simp, by rw [S_zz (fun l => D (true :: l) = 0) D_t]; rfl⟩
    | succ k =>
      exact ⟨by rw [S_zz' (fun l => D l = k + 1) (by simp)]; simp,
        by rw [S_zz' (fun l => D (true :: l) = k + 1) (by simp [D_t])]; rfl⟩
  | succ n ih =>
    intro p q h k
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · rw [S_zs, S_zs]
      simp only [D_tt]
      rw [(ih 0 q (by omega) k).2]
      cases k <;> simp [G]
    · rw [S_sz, S_sz]
      simp only [D_tf, D_f]
      rw [(ih p 0 (by omega) k).1]
      cases k with
      | zero => exact ⟨by simp, by rw [S_empty _ _ _ (by simp)]; rfl⟩
      | succ k =>
        simp only [Nat.add_right_cancel_iff]
        rw [(ih p 0 (by omega) k).1]
        cases k with
        | zero => simp [G]
        | succ k => simp [G, Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)]
    · rw [S_ss, S_ss]
      simp only [D_tf, D_f, D_tt]
      rw [(ih p (q + 1) (by omega) k).1, (ih (p + 1) q (by omega) k).2]
      cases k with
      | zero => exact ⟨by simp [G], by rw [S_empty _ _ _ (by simp)]; rfl⟩
      | succ k =>
        simp only [Nat.add_right_cancel_iff]
        rw [(ih p (q + 1) (by omega) k).1]
        simp only [G]
        constructor
        · rw [Nat.choose_succ_succ p k]; ring
        · rw [Nat.choose_succ_succ (q + 1) k]; ring

lemma growth_eq {move} (hm : move = Reversal ∨ move = Transposon) (n k : ℕ) :
    growth move n k = (n / 2).choose k * (n - n / 2).choose k := by
  rw [← (count_main n (n / 2) (n - n / 2) (by omega) k).1, growth,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext l
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : D w.1 = k := by rw [← dist_eq hm w]; exact hw
    have := count_add w.1
    have h1 := w.2.1
    have h2 := w.2.2
    exact ⟨h2, by omega, hw'⟩
  · rintro ⟨h1, h2, h3⟩
    have := count_add l
    refine ⟨⟨l, by omega, h1⟩, ?_, rfl⟩
    show SimpleGraph.dist _ _ _ = k
    rw [dist_eq hm]; exact h3

lemma alt_succ (m) : alt (m + 1) = true :: false :: alt m := by
  simp [alt, List.replicate_succ]

lemma D_le (l : List Bool) : D l ≤ l.count false ∧ D (true :: l) ≤ l.count false := by
  induction l with
  | nil => simp [D_t]
  | cons c l ih =>
    cases c with
    | false => rw [D_tf, D_f]; simp; omega
    | true => rw [D_tt]; simp; omega

lemma D_alt (i : ℕ) (l) : D (alt i ++ l) = i + D l := by
  induction i with
  | zero => simp [alt]
  | succ i ih => rw [alt_succ, List.cons_append, List.cons_append, D_tf, ih]; omega

lemma alt0 (m : ℕ) : ∀ l : List Bool, l.count false = m → l.count true = m →
    D l = m → l = alt m := by
  induction m with
  | zero =>
    intro l h1 h2 _
    have := count_add l
    obtain rfl := List.length_eq_zero_iff.1 (show l.length = 0 by omega)
    rfl
  | succ m ih =>
    intro l h1 h2 h3
    rcases l with _ | ⟨_ | _, l⟩
    · simp at h1
    · rw [D_f] at h3
      have := (D_le l).1
      simp at h1; omega
    · rcases l with _ | ⟨_ | _, l⟩
      · simp at h1
      · rw [D_tf] at h3
        simp at h1 h2
        rw [alt_succ, ← ih l h1 h2 (by omega)]
      · -- two leading ones: too few ones remain
        exfalso
        rw [D_tt] at h3
        simp at h1 h2
        have key : ∀ l : List Bool, D l ≤ l.count true ∧ D (true :: l) ≤ l.count true + 1 := by
          intro l
          induction l with
          | nil => simp [D_t]
          | cons c l ih =>
            cases c with
            | false => rw [D_tf, D_f]; simp; omega
            | true => rw [D_tt]; simp; omega
        have := (key l).2
        omega

lemma alt1 (m : ℕ) : ∀ l : List Bool, l.count false = m → l.count true = m + 1 →
    D l = m → ∃ i ≤ m, l = alt i ++ [true] ++ alt (m - i) := by
  induction m with
  | zero =>
    intro l h1 h2 h3
    have := D_zero l h3
    rw [h1, h2] at this
    exact ⟨0, le_rfl, by simpa [alt] using this⟩
  | succ m ih =>
    intro l h1 h2 h3
    rcases l with _ | ⟨_ | _, l⟩
    · simp at h1
    · rw [D_f] at h3
      have := (D_le l).1
      simp at h1; omega
    · rcases l with _ | ⟨_ | _, l⟩
      · simp at h1
      · rw [D_tf] at h3
        simp at h1 h2
        obtain ⟨i, hi, rfl⟩ := ih l h1 h2 (by omega)
        exact ⟨i + 1, by omega, by simp [alt_succ]⟩
      · rw [D_tt] at h3
        have := alt0 (m + 1) (true :: l) (by simpa using h1) (by simpa using h2) h3
        exact ⟨0, by omega, by rw [this]; simp [alt]⟩

lemma D_top {n} (w : Word n) : D w.1 ≤ n / 2 := by
  have := (D_le w.1).1
  rw [w.2.2] at this
  exact this

lemma top_exists (n) : ∃ w : Word n, D w.1 = n / 2 := by
  have h := (count_main n (n / 2) (n - n / 2) (by omega) (n / 2)).1
  have h2 : 0 < (n / 2).choose (n / 2) * (n - n / 2).choose (n / 2) :=
    Nat.mul_pos (Nat.choose_pos le_rfl) (Nat.choose_pos (by omega))
  rw [← h] at h2
  obtain ⟨l, h3, h4, h5⟩ := Set.nonempty_of_ncard_ne_zero h2.ne'
  have := count_add l
  exact ⟨⟨l, by omega, h3⟩, h5⟩

lemma antipodes_eq {move} (hm : move = Reversal ∨ move = Transposon) (n : ℕ) :
    antipodes move n = {w | (cosetGraph move n).dist (sortedWord n) w = n / 2} := by
  ext w
  simp only [antipodes, Set.mem_ofPred_eq, dist_eq hm]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := top_exists n
    have := h v
    have := D_top w
    omega
  · intro h v
    rw [h]; exact D_top v

theorem solution : Statement := by
  refine ⟨fun n _ k => by rw [growth_eq (Or.inl rfl), growth_eq (Or.inr rfl)], ?_⟩
  intro move hm
  refine ⟨fun n _ => conn hm n, fun n _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := top_exists n
    exact ⟨w, by simp only [dist_eq hm, hw]⟩
  · rintro _ ⟨w, rfl⟩
    simp only [dist_eq hm]
    exact D_top w
  · intro m _ k _
    rw [growth_eq hm, show 2 * m / 2 = m by omega, show 2 * m - m = m by omega, sq]
  · intro m _ k _
    rw [growth_eq hm, show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega]
  · intro n _ he
    obtain ⟨m, rfl⟩ := he
    have e : (m + m) / 2 = m := by omega
    refine ⟨?_, fun w => ?_⟩
    · rw [antipodes_eq hm]
      show growth move (m + m) ((m + m) / 2) = 1
      rw [growth_eq hm, e, show m + m - m = m by omega]; simp
    · rw [antipodes_eq hm, Set.mem_ofPred_eq, dist_eq hm]
      have h1 := w.2.1
      have h2 := w.2.2
      have h3 := count_add w.1
      constructor
      · exact alt0 _ w.1 h2 (by omega)
      · intro h
        have := D_alt ((m + m) / 2) []
        rw [List.append_nil] at this
        rw [h, this]; simp
  · intro n _ ho
    obtain ⟨m, rfl⟩ := ho
    have e : (2 * m + 1) / 2 = m := by omega
    refine ⟨?_, fun w => ?_⟩
    · rw [antipodes_eq hm]
      show growth move (2 * m + 1) ((2 * m + 1) / 2) = _
      rw [growth_eq hm, e, show 2 * m + 1 - m = m + 1 by omega]
      simp; omega
    · rw [antipodes_eq hm, Set.mem_ofPred_eq, dist_eq hm]
      have h1 := w.2.1
      have h2 := w.2.2
      have h3 := count_add w.1
      constructor
      · exact alt1 _ w.1 h2 (by omega)
      · rintro ⟨i, hi, h⟩
        have h4 := D_alt ((2 * m + 1) / 2 - i) []
        rw [List.append_nil] at h4
        have h5 : D (true :: alt ((2 * m + 1) / 2 - i)) = D (alt ((2 * m + 1) / 2 - i)) := by
          rw [D_cons]
          cases (2 * m + 1) / 2 - i with
          | zero => simp [alt]
          | succ t => simp [alt_succ]
        rw [h, List.append_assoc, D_alt, List.singleton_append, h5, h4]
        simp; omega

end Swarm
