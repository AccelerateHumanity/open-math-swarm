import Mathlib

namespace Swarm

/-- The `j`-th binary row of the decomposition of a word `s` over `{0, ..., k}`.
The letter `i` is decomposed into the column `0^(k-i) 1^i`, so (rows being numbered from `0`)
the entry of row `j` at position `t` is `1` exactly when `k - j ≤ s t`. -/
def row {k n : ℕ} (s : Fin n → Fin (k + 1)) (j : Fin k) : Fin n → Bool :=
  fun t => decide (k - (j : ℕ) ≤ (s t : ℕ))

/-- `Reachable e s y`: the tuple of binary words `y = (y_0, ..., y_{k-1})` can be received when `s`
is sent and the `j`-th channel makes at most `e j` substitution errors in the `j`-th row of `s`. -/
def Reachable {k n : ℕ} (e : Fin k → ℕ) (s : Fin n → Fin (k + 1))
    (y : Fin k → Fin n → Bool) : Prop :=
  ∀ j, hammingDist (row s j) (y j) ≤ e j

/-- `C` is an `(e_0, ..., e_{k-1})`-composite-error-correcting code (Definition 1 of the paper):
the sent codeword is determined by the received tuple whenever the `j`-th channel makes at most
`e j` substitution errors, for every `j`. -/
def IsCECC {k n : ℕ} (e : Fin k → ℕ) (C : Finset (Fin n → Fin (k + 1))) : Prop :=
  ∀ x ∈ C, ∀ x' ∈ C, ∀ y, Reachable e x y → Reachable e x' y → x = x'

/-- `S_k(n; (e_0, ..., e_{k-1}))`: the largest cardinality of an
`(e_0, ..., e_{k-1})`-CECC of length `n`. -/
noncomputable def S (k n : ℕ) (e : Fin k → ℕ) : ℕ :=
  sSup {m | ∃ C : Finset (Fin n → Fin (k + 1)), IsCECC e C ∧ C.card = m}

/-- The question asked after Proposition 3 of "Coding for Ordered Composite DNA Sequences"
(arXiv:2509.26119), as an assertion: for every resolution `k`, every length `n`, every error tuple
`(e_0, ..., e_{k-1})` and every permutation `π` of the indices,
`S_k(n; (e_0, ..., e_{k-1})) = S_k(n; (e_{π(0)}, ..., e_{π(k-1)}))`. -/
def Statement : Prop :=
  ∀ (k n : ℕ) (e : Fin k → ℕ) (π : Equiv.Perm (Fin k)),
    S k n e = S k n (fun j => e (π j))

/-- The set of cardinalities of codes is bounded. -/
lemma bdd (k n : ℕ) (e : Fin k → ℕ) :
    BddAbove {m | ∃ C : Finset (Fin n → Fin (k + 1)), IsCECC e C ∧ C.card = m} := by
  refine ⟨Fintype.card (Fin n → Fin (k + 1)), ?_⟩
  rintro m ⟨C, -, rfl⟩
  exact Finset.card_le_univ C

/-- Two words with some pair of rows at distance more than `2 e_j` have no common output. -/
lemma sep {k n : ℕ} (e : Fin k → ℕ) (x x' : Fin n → Fin (k + 1)) (j : Fin k)
    (h : 2 * e j < hammingDist (row x j) (row x' j)) (y : Fin k → Fin n → Bool)
    (h1 : Reachable e x y) (h2 : Reachable e x' y) : False := by
  have a := h1 j
  have b := h2 j
  have c := hammingDist_triangle_right (row x j) (row x' j) (y j)
  omega

/-- A 28-word code for the error tuple `(1,1,0)`. -/
def code28 : Finset (Fin 4 → Fin 4) :=
  {![0,0,0,0], ![0,0,0,1], ![0,0,1,0], ![0,0,1,1], ![0,1,0,0], ![0,1,0,1], ![0,1,1,0],
   ![0,1,2,1], ![0,2,1,2], ![0,3,3,3], ![1,0,0,0], ![1,0,0,1], ![1,0,1,0], ![1,0,1,1],
   ![1,1,0,1], ![1,1,1,0], ![1,1,2,3], ![1,3,3,1], ![2,0,3,2], ![2,3,0,2], ![2,3,1,3],
   ![2,3,2,0], ![3,0,2,3], ![3,1,3,2], ![3,2,0,3], ![3,2,1,1], ![3,2,3,0], ![3,3,0,0]}

lemma code28_card : code28.card = 28 := by decide +kernel

lemma code28_sep : ∀ x ∈ code28, ∀ x' ∈ code28, x ≠ x' →
    ∃ j : Fin 3, 2 * (![1,1,0] : Fin 3 → ℕ) j < hammingDist (row x j) (row x' j) := by
  decide +kernel

lemma lower : 28 ≤ S 3 4 ![1,1,0] := by
  refine le_csSup (bdd _ _ _) ⟨code28, ?_, code28_card⟩
  intro x hx x' hx' y h1 h2
  by_contra hne
  obtain ⟨j, hj⟩ := code28_sep x hx x' hx' hne
  exact sep _ x x' j hj y h1 h2

/-- Two binary words of length 4 at distance at most 2 have a common neighbour. -/
lemma mid : ∀ u v : Fin 4 → Bool, hammingDist u v ≤ 2 →
    ∃ z, hammingDist u z ≤ 1 ∧ hammingDist v z ≤ 1 := by
  decide +kernel

/-- Distinct codewords of a `(1,0,1)`-CECC with the same middle row are at distance at least 3
in row 0 or in row 2. -/
lemma far {C : Finset (Fin 4 → Fin 4)} (hC : IsCECC (k := 3) ![1,0,1] C)
    {x x' : Fin 4 → Fin 4} (hx : x ∈ C) (hx' : x' ∈ C) (hne : x ≠ x')
    (h1 : row (k := 3) x 1 = row (k := 3) x' 1) :
    2 < hammingDist (row (k := 3) x 0) (row (k := 3) x' 0) ∨
    2 < hammingDist (row (k := 3) x 2) (row (k := 3) x' 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz, hz'⟩ := mid _ _ hcon.1
  obtain ⟨w, hw, hw'⟩ := mid _ _ hcon.2
  refine hne (hC x hx x' hx' ![z, row (k := 3) x 1, w] ?_ ?_)
  · intro j
    fin_cases j
    · simpa using hz
    · simp
    · simpa using hw
  · intro j
    fin_cases j
    · simpa using hz'
    · simp [h1]
    · simpa using hw'

/-- Bound for the number of codewords with a given middle row: 1 if it has weight 2, else 2. -/
def fib (m : Fin 4 → Bool) : ℕ :=
  if (Finset.univ.filter fun t => m t = true).card = 2 then 1 else 2

/-- The word over `{0,1,2,3}` with middle row `m` and low bits `b`. -/
def word (m b : Fin 4 → Bool) : Fin 4 → Fin 4 :=
  fun t => if m t then (if b t then 3 else 2) else (if b t then 1 else 0)

/-- Every word is given by its middle row and its low bits. -/
lemma word_surj (x : Fin 4 → Fin 4) :
    ∃ b, x = word (row (k := 3) x 1) b := by
  have aux : ∀ a : Fin 4, a = if decide (3 - ((1 : Fin 3) : ℕ) ≤ (a : ℕ)) = true
      then (if decide (a = 1 ∨ a = 3) = true then 3 else 2)
      else (if decide (a = 1 ∨ a = 3) = true then 1 else 0) := by decide
  exact ⟨fun t => decide (x t = 1 ∨ x t = 3), funext fun t => aux (x t)⟩

/-- Compatibility of two words. -/
def Far (x x' : Fin 4 → Fin 4) : Prop :=
  2 < hammingDist (row (k := 3) x 0) (row (k := 3) x' 0) ∨
  2 < hammingDist (row (k := 3) x 2) (row (k := 3) x' 2)

instance : DecidableRel Far := fun _ _ => by unfold Far; infer_instance

lemma noTwo : ∀ m : Fin 4 → Bool, fib m = 1 → ∀ b c, ¬ Far (word m b) (word m c) := by
  decide +kernel

lemma noThree : ∀ m b c : Fin 4 → Bool, Far (word m b) (word m c) →
    ∀ d, ¬ (Far (word m b) (word m d) ∧ Far (word m c) (word m d)) := by
  decide +kernel

lemma fibre_le {C : Finset (Fin 4 → Fin 4)} (hC : IsCECC (k := 3) ![1,0,1] C)
    (m : Fin 4 → Bool) : (C.filter fun x => row (k := 3) x 1 = m).card ≤ fib m := by
  have key : ∀ x ∈ C.filter (fun x => row (k := 3) x 1 = m),
      ∀ x' ∈ C.filter (fun x => row (k := 3) x 1 = m), x ≠ x' → Far x x' := by
    intro x hx x' hx' hne
    rw [Finset.mem_filter] at hx hx'
    exact far hC hx.1 hx'.1 hne (hx.2.trans hx'.2.symm)
  have surj : ∀ x ∈ C.filter (fun x => row (k := 3) x 1 = m), ∃ b, x = word m b := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨b, hb⟩ := word_surj x
    exact ⟨b, by rw [hx.2] at hb; exact hb⟩
  have two : (C.filter fun x => row (k := 3) x 1 = m).card ≤ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hcon
    obtain ⟨b, rfl⟩ := surj x hx
    obtain ⟨c, rfl⟩ := surj y hy
    obtain ⟨d, rfl⟩ := surj z hz
    exact noThree m b c (key _ hx _ hy hxy) d ⟨key _ hx _ hz hxz, key _ hy _ hz hyz⟩
  by_cases h : fib m = 1
  · rw [h]
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcon
    obtain ⟨b, rfl⟩ := surj x hx
    obtain ⟨c, rfl⟩ := surj y hy
    exact noTwo m h b c (key _ hx _ hy hxy)
  · have : fib m = 2 := by
      unfold fib at h ⊢
      split_ifs at h ⊢ <;> simp_all
    rw [this]
    exact two

lemma upper : S 3 4 ![1,0,1] ≤ 26 := by
  refine csSup_le ⟨0, ∅, by intro x hx; simp at hx, rfl⟩ ?_
  rintro m ⟨C, hC, rfl⟩
  calc C.card = ∑ m : Fin 4 → Bool, (C.filter fun x => row (k := 3) x 1 = m).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ m : Fin 4 → Bool, fib m := Finset.sum_le_sum fun m _ => fibre_le hC m
    _ = 26 := by decide +kernel

/-- The answer is no: `S_3(4; (1,1,0)) ≥ 28` but `S_3(4; (1,0,1)) ≤ 26`. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := h 3 4 ![1,1,0] (Equiv.swap 1 2)
  have h2 : (fun j => (![1,1,0] : Fin 3 → ℕ) (Equiv.swap 1 2 j)) = ![1,0,1] := by
    decide
  rw [h2] at h1
  have := lower
  have := upper
  omega

end Swarm
