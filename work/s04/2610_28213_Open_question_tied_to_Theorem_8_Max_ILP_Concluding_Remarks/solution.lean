import Mathlib

namespace Swarm

open Finset

/-- A Max-ILP instance: constraints indexed by a finite type `ι` (a multiset of inequalities),
constraint `c` reads `b c ≤ ∑ v, a c v * x v`. It is a YES-instance if some
`x : V → {0,…,d}` violates at most `budget` constraints. -/
def MaxILPYes {V ι : Type} [Fintype V] [Fintype ι] [DecidableEq ι]
    (a : ι → V → ℤ) (b : ι → ℤ) (d budget : ℕ) : Prop :=
  ∃ x : V → ℕ, (∀ v, x v ≤ d) ∧
    (univ.filter (fun c => ¬ (b c ≤ ∑ v, a c v * (x v : ℤ)))).card ≤ budget

/-- Index type of the constraints in the reduction. -/
abbrev Idx (k n : ℕ) := Option (Bool × Fin k × Fin k × Fin n × Fin n)

/-- Whether the quadruple `(i,j,u,v)` is an edge of the multicolored graph with `i < j`. -/
def act {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool)
    (i j : Fin k) (u v : Fin n) : Bool := decide (i < j) && E i u j v

/-- Coefficients of the reduction. -/
def redA {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) : Idx k n → Fin k → ℤ
  | none => fun _ => 0
  | some (s, i, j, u, v) => fun w =>
      if act E i j u v then (if s then 1 else -1) *
        ((n : ℤ) * (if w = i then 1 else 0) + (if w = j then 1 else 0)) else 0

/-- Right-hand sides of the reduction. -/
def redB {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) : Idx k n → ℤ
  | none => 1
  | some (s, i, j, u, v) =>
      if act E i j u v then (if s then 1 else -1) * ((n : ℤ) * (u : ℤ) + (v : ℤ)) else 0

/-- Budget of the reduction: (#edges between distinct classes) + 1 − (#pairs of classes). -/
def redBudget {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) : ℕ :=
  (univ.filter (fun q : Fin k × Fin k × Fin n × Fin n => act E q.1 q.2.1 q.2.2.1 q.2.2.2 = true)).card
    + 1 - (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card

lemma lin_sum {k : ℕ} (n : ℕ) (i j : Fin k) (hij : i ≠ j) (x : Fin k → ℕ) :
    ∑ w, ((n : ℤ) * (if w = i then 1 else 0) + (if w = j then 1 else 0)) * (x w : ℤ)
      = (n : ℤ) * x i + x j := by
  simp [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

lemma enc_eq {n a b u v : ℕ} (ha : a < n) (hb : b < n) (hu : u < n) (hv : v < n) :
    n * a + b = n * u + v ↔ a = u ∧ b = v := by
  constructor
  · intro h
    rcases lt_trichotomy a u with h1 | h1 | h1
    · have : n * (a + 1) ≤ n * u := Nat.mul_le_mul_left n h1
      nlinarith
    · subst h1; omega
    · have : n * (u + 1) ≤ n * a := Nat.mul_le_mul_left n h1
      nlinarith
  · rintro ⟨rfl, rfl⟩; rfl


/-- Value of the left-hand side for the assignment `y`. -/
def lhs {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) (y : Fin k → Fin n) (c : Idx k n) : ℤ :=
  ∑ w, redA E c w * ((y w : ℕ) : ℤ)

lemma per_q {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) (y : Fin k → Fin n)
    (i j : Fin k) (u v : Fin n) :
    (if ¬ (redB E (some (true, i, j, u, v)) ≤ lhs E y (some (true, i, j, u, v))) then 1 else 0)
    + (if ¬ (redB E (some (false, i, j, u, v)) ≤ lhs E y (some (false, i, j, u, v))) then 1 else 0)
    + (if act E i j u v = true ∧ y i = u ∧ y j = v then 1 else 0)
    = (if act E i j u v = true then 1 else 0 : ℕ) := by
  by_cases ha : act E i j u v = true
  · have hij : i ≠ j := by
      simp [act] at ha; exact ne_of_lt ha.1
    have hs := lin_sum n i j hij (fun w => (y w : ℕ))
    have key : ((n : ℤ) * ((y i : ℕ) : ℤ) + ((y j : ℕ) : ℤ) = (n : ℤ) * (u : ℤ) + (v : ℤ)) ↔
        (y i = u ∧ y j = v) := by
      have := enc_eq (n := n) (y i).isLt (y j).isLt u.isLt v.isLt
      rw [Fin.ext_iff, Fin.ext_iff, ← this]
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    simp only [redB, lhs, redA, ha, if_true]
    simp only [Bool.false_eq_true, if_true, if_false, one_mul, neg_one_mul, ← Finset.sum_neg_distrib,
      neg_mul, hs, true_and]
    rw [Finset.sum_neg_distrib, hs]
    simp only [not_le, neg_lt_neg_iff]
    rcases lt_trichotomy ((n : ℤ) * ((y i : ℕ) : ℤ) + ((y j : ℕ) : ℤ)) ((n : ℤ) * (u : ℤ) + (v : ℤ))
      with h | h | h
    · have hne : ¬ (y i = u ∧ y j = v) := fun hh => by have := key.mpr hh; linarith
      simp only [h, (lt_asymm h), hne, if_true, if_false]
    · have h' := key.mp h
      simp only [h, lt_irrefl, h', if_true, if_false, and_self]
    · have hne : ¬ (y i = u ∧ y j = v) := fun hh => by have := key.mpr hh; linarith
      simp only [h, (lt_asymm h), hne, if_true, if_false]
  · simp [redB, lhs, redA, ha]


lemma inner_uv {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) (y : Fin k → Fin n) (i j : Fin k) :
    ∑ u : Fin n, ∑ v : Fin n, (if act E i j u v = true ∧ y i = u ∧ y j = v then 1 else 0 : ℕ)
      = if act E i j (y i) (y j) = true then 1 else 0 := by
  rw [Fintype.sum_eq_single (y i)]
  · rw [Fintype.sum_eq_single (y j)]
    · simp
    · intro v hv; simp [Ne.symm hv]
  · intro u hu
    apply Finset.sum_eq_zero
    intro v _; simp [Ne.symm hu]

lemma G_eq {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) (y : Fin k → Fin n) :
    ∑ q : Fin k × Fin k × Fin n × Fin n,
      (if act E q.1 q.2.1 q.2.2.1 q.2.2.2 = true ∧ y q.1 = q.2.2.1 ∧ y q.2.1 = q.2.2.2 then 1 else 0 : ℕ)
    = (univ.filter (fun p : Fin k × Fin k => act E p.1 p.2 (y p.1) (y p.2) = true)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  exact inner_uv E y i j

lemma count {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) (y : Fin k → Fin n) :
    (univ.filter (fun c => ¬ (redB E c ≤ lhs E y c))).card
      + (univ.filter (fun p : Fin k × Fin k => act E p.1 p.2 (y p.1) (y p.2) = true)).card
    = 1 + (univ.filter (fun q : Fin k × Fin k × Fin n × Fin n =>
        act E q.1 q.2.1 q.2.2.1 q.2.2.2 = true)).card := by
  rw [← G_eq, Finset.card_filter, Finset.card_filter, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool]
  have h0 : ¬ (redB E none ≤ lhs E y none) := by simp [redB, lhs, redA]
  rw [if_pos h0, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨i, j, u, v⟩ _
  exact per_q E y i j u v


/-- Multicolored Clique on the graph with color classes `Fin k`, each class `Fin n`;
`E i u j v` says that vertex `u` of class `i` is adjacent to vertex `v` of class `j`
(only pairs with `i < j` are consulted). -/
def MulticoloredClique (k n : ℕ) (E : Fin k → Fin n → Fin k → Fin n → Bool) : Prop :=
  ∃ f : Fin k → Fin n, ∀ i j : Fin k, i < j → E i (f i) j (f j) = true

lemma none_mem {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) (y : Fin k → Fin n) :
    1 ≤ (univ.filter (fun c => ¬ (redB E c ≤ lhs E y c))).card := by
  apply Finset.card_pos.mpr
  exact ⟨none, by simp [redB, lhs, redA]⟩

lemma G_sub {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) (y : Fin k → Fin n) :
    univ.filter (fun p : Fin k × Fin k => act E p.1 p.2 (y p.1) (y p.2) = true)
      ⊆ univ.filter (fun p : Fin k × Fin k => p.1 < p.2) := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, act, Bool.and_eq_true,
    decide_eq_true_eq] at hp ⊢
  exact hp.1

lemma main_iff {k n : ℕ} (E : Fin k → Fin n → Fin k → Fin n → Bool) :
    (∃ y : Fin k → Fin n, (univ.filter (fun c => ¬ (redB E c ≤ lhs E y c))).card ≤ redBudget E)
      ↔ MulticoloredClique k n E := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hc := count E y
    have h1 := none_mem E y
    have hsub := G_sub E y
    have hle := Finset.card_le_card hsub
    unfold redBudget at hy
    have hG : (univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card ≤
        (univ.filter (fun p : Fin k × Fin k => act E p.1 p.2 (y p.1) (y p.2) = true)).card := by
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hG
    intro i j hij
    have : (i, j) ∈ univ.filter (fun p : Fin k × Fin k => p.1 < p.2) := by simp [hij]
    rw [← heq] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, act, Bool.and_eq_true] at this
    exact this.2
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    have hc := count E f
    have hsub := G_sub E f
    have heq : univ.filter (fun p : Fin k × Fin k => act E p.1 p.2 (f p.1) (f p.2) = true)
        = univ.filter (fun p : Fin k × Fin k => p.1 < p.2) := by
      apply Finset.Subset.antisymm hsub
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp [act, hp, hf p.1 p.2 hp]
    rw [heq] at hc
    unfold redBudget
    omega

/-- The core of the answer to the open question of arXiv:2610.28213 (Theorem 8 / Concluding
Remarks: is Max-ILP FPT in the number of variables?). For every Multicolored Clique instance
with `k` color classes of size `n ≥ 1`, the Max-ILP instance with exactly `k` variables, domain
`{0,…,n-1}` (so `d = n - 1`), the constraints `redA`/`redB` (coefficients bounded by `n`,
right-hand sides below `n^2`, `2·k^2·n^2 + 1` constraints) and budget `redBudget E` is a
YES-instance iff the graph has a multicolored clique. Since this is a polynomial-time,
parameter-preserving reduction and Multicolored Clique is W[1]-hard, Max-ILP is W[1]-hard
parameterized by the number of variables. -/
def Statement : Prop :=
  ∀ (k n : ℕ), 0 < n → ∀ E : Fin k → Fin n → Fin k → Fin n → Bool,
    (MaxILPYes (redA E) (redB E) (n - 1) (redBudget E) ↔ MulticoloredClique k n E)

theorem solution : Statement := by
  intro k n hn E
  rw [← main_iff E]
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨fun w => ⟨x w, by have := hx w; omega⟩, ?_⟩
    exact hv
  · rintro ⟨y, hy⟩
    refine ⟨fun w => (y w : ℕ), fun w => by show (y w : ℕ) ≤ n - 1; have := (y w).isLt; omega, ?_⟩
    exact hy

end Swarm
