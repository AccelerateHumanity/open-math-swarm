import Mathlib
namespace Swarm

/-- `w`, read from left to right contains the classical pattern `21`:
some letter is followed (not necessarily immediately) by a smaller one. -/
def Contains21 (w : List ℕ) : Prop := ∃ a b, List.Sublist [a, b] w ∧ b < a

/-- `w`, read from left to right, contains the vincular pattern `231` in which the letters playing
the roles of `2` and `3` are required to be adjacent (the pattern "231 with 23 underlined"):
there are adjacent letters `a, b` of `w` and a letter `c` further right with `c < a < b`. -/
def ContainsVinc231 (w : List ℕ) : Prop :=
  ∃ (u v : List ℕ) (a b c : ℕ), w = u ++ a :: b :: v ∧ c ∈ v ∧ c < a ∧ a < b

open Classical in
/-- The pops made before `x` is pushed on the stack `s` (written from top to bottom), when the stack
has to avoid the pattern whose containment predicate is `bad`: as long as the stack
with `x` on top would contain the pattern, the top of the stack is popped.
Returns the popped letters in the order in which they are popped, and the remaining stack. -/
noncomputable def pops (bad : List ℕ → Prop) (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | y :: s => if bad (x :: y :: s) then (y :: (pops bad x s).1, (pops bad x s).2) else ([], y :: s)

/-- One step of the machine on a state `(output so far, stack from top to bottom)`:
the popped letters go to the output, then the next input letter `x` is pushed. -/
noncomputable def step (bad : List ℕ → Prop) (st : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
  (st.1 ++ (pops bad x st.2).1, x :: (pops bad x st.2).2)

/-- The stack-sorting map with a stack avoiding the given pattern: read the word `t` from
left to right, and at the end pop the whole stack, from top to bottom, to the output. -/
noncomputable def stackSort (bad : List ℕ → Prop) (t : List ℕ) : List ℕ :=
  (t.foldl (step bad) ([], [])).1 ++ (t.foldl (step bad) ([], [])).2

/-- The one-line word `π(1) π(2) ⋯ π(n)` of a permutation, with letters `1, ..., n`. -/
def word {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (π i : ℕ) + 1

/-- `Sort_n(SC_σ)` for `σ = 231` with `23` underlined: the permutations of `{1, ..., n}` sent to the
identity `1 2 ⋯ n` by `s ∘ SC_σ`, where `s = SC_21` is West's stack-sorting map. -/
def SortClass (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π | stackSort Contains21 (stackSort ContainsVinc231 (word π)) = List.range' 1 n}

/-- Conjecture 3.30 of W. Zhao, "Stack-sorting with Stacks Avoiding Vincular Patterns"
(arXiv:2410.17057): for `n ≥ 1`, the sorting class `Sort_n(SC_σ)`, for `σ = 231` with `23`
underlined, has `S_{n-1}` elements, where `S_0, S_1, S_2, ... = 1, 2, 6, 22, 90, ...` are the
large Schröder numbers (OEIS A006318). -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.card (SortClass n) = Nat.largeSchroder (n - 1)

