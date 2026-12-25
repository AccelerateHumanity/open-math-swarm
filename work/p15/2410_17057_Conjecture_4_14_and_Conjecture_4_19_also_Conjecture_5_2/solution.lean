import Mathlib

namespace Swarm

/-- `l`, read from left to right, contains the vincular pattern `1 23` in which the letters
playing the roles of `2` and `3` are required to be adjacent: there are positions `i < j` with
`l i < l j < l (j + 1)`. -/
def Contains123 {n : ℕ} (l : List (Fin n)) : Prop :=
  ∃ j k : Fin l.length, (k : ℕ) = j + 1 ∧ l.get j < l.get k ∧ ∃ i : Fin l.length, i < j ∧ l.get i < l.get j

/-- `l`, read from left to right, contains the vincular pattern `3 21` in which the letters
playing the roles of `2` and `1` are required to be adjacent: there are positions `i < j` with
`l i > l j > l (j + 1)`. -/
def Contains321 {n : ℕ} (l : List (Fin n)) : Prop :=
  ∃ j k : Fin l.length, (k : ℕ) = j + 1 ∧ l.get k < l.get j ∧ ∃ i : Fin l.length, i < j ∧ l.get j < l.get i

/-- A quick test for `Contains123`: `m` is a lower bound to beat, the smallest letter read so far. -/
def quick {n : ℕ} : ℕ → List (Fin n) → Bool
  | _, [] => false
  | _, [_] => false
  | m, y :: z :: r => (Nat.blt m y && Nat.blt y z) || quick (min m y) (z :: r)

theorem quick_iff {n : ℕ} (l : List (Fin n)) : ∀ m : ℕ, quick m l = true ↔
    ∃ j : ℕ, ∃ h : j + 1 < l.length, l[j] < l[j + 1] ∧
      (m < (l[j] : ℕ) ∨ ∃ i : ℕ, ∃ hi : i < j, l[i] < l[j]) := by
  induction l with
  | nil => intro m; simp [quick]
  | cons y l ih =>
    intro m
    cases l with
    | nil => simp [quick]
    | cons z r =>
      simp only [quick, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, ih]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨j, h, h1, h2⟩)
        · exact ⟨0, by simp, by simpa using h2, Or.inl (by simpa using h1)⟩
        · refine ⟨j + 1, by simpa using h, by simpa using h1, ?_⟩
          rcases h2 with h2 | ⟨i, hi, h2⟩
          · rcases min_lt_iff.mp h2 with h3 | h3
            · exact Or.inl (by simpa using h3)
            · exact Or.inr ⟨0, by omega, by simpa using h3⟩
          · exact Or.inr ⟨i + 1, by omega, by simpa using h2⟩
      · rintro ⟨j, h, h1, h2⟩
        cases j with
        | zero =>
          rcases h2 with h2 | ⟨i, hi, _⟩
          · exact Or.inl ⟨by simpa using h2, by simpa using h1⟩
          · omega
        | succ j =>
          refine Or.inr ⟨j, by simpa using h, by simpa using h1, ?_⟩
          rcases h2 with h2 | ⟨i, hi, h2⟩
          · exact Or.inl (min_lt_iff.mpr (Or.inl (by simpa using h2)))
          · cases i with
            | zero => exact Or.inl (min_lt_iff.mpr (Or.inr (by simpa using h2)))
            | succ i => exact Or.inr ⟨i, by omega, by simpa using h2⟩

theorem quick_contains {n : ℕ} (l : List (Fin n)) : quick n l = true ↔ Contains123 l := by
  rw [quick_iff]
  constructor
  · rintro ⟨j, h, h1, h2 | ⟨i, hi, h2⟩⟩
    · exact absurd l[j].isLt (by omega)
    · exact ⟨⟨j, by omega⟩, ⟨j + 1, h⟩, rfl, h1, ⟨i, by omega⟩, hi, h2⟩
  · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩, e, h1, ⟨i, hi'⟩, hi, h2⟩
    obtain rfl : k = j + 1 := e
    exact ⟨j, hk, h1, Or.inr ⟨i, hi, h2⟩⟩

instance {n : ℕ} : DecidablePred (@Contains123 n) := fun l =>
  decidable_of_iff (quick n l = true) (quick_contains l)

instance {n : ℕ} : DecidablePred (@Contains321 n) := fun l => by
  unfold Contains321; infer_instance

section Map
variable {n : ℕ} (C : List (Fin n) → Prop) [DecidablePred C]

/-- Before the letter `x` is pushed, the top of the stack is popped as long as the stack with `x`
on top (read from top to bottom, the head of the list being the top) contains the forbidden pattern.
The result is the pair (popped letters in the order of popping, remaining stack). -/
def popFor (x : Fin n) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | y :: S => if C (x :: y :: S) then (y :: (popFor x S).1, (popFor x S).2) else ([], y :: S)

/-- The output produced from the remaining input (first argument) and the current stack (second
argument); when the input is used up, the stack is emptied from top to bottom. -/
def run : List (Fin n) → List (Fin n) → List (Fin n)
  | [], S => S
  | x :: xs, S => (popFor C x S).1 ++ run xs (x :: (popFor C x S).2)

/-- The stack-sorting map `SC`, on words, for a stack that must avoid the pattern described by `C`. -/
def SC (t : List (Fin n)) : List (Fin n) := run C t []

/-- The word `π(1) π(2) ... π(n)` of a permutation (letters `0, ..., n-1` instead of `1, ..., n`). -/
def word (π : Equiv.Perm (Fin n)) : List (Fin n) := List.ofFn π

/-- The number `|SC⁻¹(π)|` of permutations `τ` with `SC(τ) = π`. -/
noncomputable def numPre (π : Equiv.Perm (Fin n)) : ℕ :=
  Set.ncard {τ : Equiv.Perm (Fin n) | SC C (word τ) = word π}

end Map

/-- Conjecture 4.14 of W. Zhao, "Stack-sorting with stacks avoiding vincular patterns"
(arXiv:2410.17057): for `n ≥ 2`,
`max_{π ∈ S_n} |SC_{1 23}⁻¹(π)| = max_{π ∈ S_n} |SC_{3 21}⁻¹(π)| = 2^(n-2)`,
where `23` resp. `21` are underlined (the two letters must be adjacent). -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsGreatest (Set.range fun π : Equiv.Perm (Fin n) => numPre Contains123 π) (2 ^ (n - 2)) ∧
    IsGreatest (Set.range fun π : Equiv.Perm (Fin n) => numPre Contains321 π) (2 ^ (n - 2))

/-- A permutation given by its word. -/
noncomputable def ofWord {n : ℕ} (l : List (Fin n)) (h : l.length = n) (hd : l.Nodup) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => l.get (Fin.cast h.symm i))
    (Finite.injective_iff_bijective.mp fun a b hab => by
      have := (List.nodup_iff_injective_get.mp hd) hab
      simpa [Fin.ext_iff] using this)

theorem word_ofWord {n : ℕ} (l : List (Fin n)) (h : l.length = n) (hd : l.Nodup) :
    word (ofWord l h hd) = l := by
  apply List.ext_getElem
  · simp [word, h]
  · intro i h1 h2
    simp [word, ofWord]

/-- A list of distinct words of preimages bounds the number of preimages from below. -/
theorem le_numPre {n : ℕ} (C : List (Fin n) → Prop) [DecidablePred C] (p : List (Fin n))
    (π : Equiv.Perm (Fin n)) (hπ : word π = p) (L : List (List (Fin n))) (hL : L.Nodup)
    (h : ∀ l ∈ L, l.length = n ∧ l.Nodup ∧ SC C l = p) : L.length ≤ numPre C π := by
  let f : Fin L.length → Equiv.Perm (Fin n) := fun i =>
    ofWord (L.get i) (h _ (L.get_mem i)).1 (h _ (L.get_mem i)).2.1
  have hw : ∀ i, word (f i) = L.get i := fun i => word_ofWord _ _ _
  have hf : Function.Injective f := fun a b hab => by
    have : L.get a = L.get b := by rw [← hw a, ← hw b, hab]
    exact (List.nodup_iff_injective_get.mp hL) this
  have h1 : Set.range f ⊆ {τ : Equiv.Perm (Fin n) | SC C (word τ) = word π} := by
    rintro _ ⟨i, rfl⟩
    change SC C (word (f i)) = word π
    rw [hw, hπ]
    exact (h _ (L.get_mem i)).2.2
  calc L.length = (Set.range f).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]; simp
    _ ≤ _ := Set.ncard_le_ncard h1 (Set.toFinite _)

/-- The 144 preimages of `765432819` (letters lowered by one). -/
def pre9 : List (List (Fin 9)) :=
  [[8,0,7,1,2,3,4,5,6],
   [8,0,7,2,3,4,5,6,1],
   [8,0,7,3,4,5,6,1,2],
   [8,0,7,3,4,5,6,2,1],
   [8,0,7,4,5,6,1,2,3],
   [8,0,7,4,5,6,2,3,1],
   [8,0,7,4,5,6,3,1,2],
   [8,0,7,4,5,6,3,2,1],
   [8,0,7,5,6,1,2,3,4],
   [8,0,7,5,6,2,3,4,1],
   [8,0,7,5,6,3,4,1,2],
   [8,0,7,5,6,3,4,2,1],
   [8,0,7,5,6,4,1,2,3],
   [8,0,7,5,6,4,2,3,1],
   [8,0,7,5,6,4,3,1,2],
   [8,0,7,5,6,4,3,2,1],
   [8,0,7,6,1,2,3,4,5],
   [8,0,7,6,2,3,4,5,1],
   [8,0,7,6,3,4,5,1,2],
   [8,0,7,6,3,4,5,2,1],
   [8,0,7,6,4,5,1,2,3],
   [8,0,7,6,4,5,2,3,1],
   [8,0,7,6,4,5,3,1,2],
   [8,0,7,6,4,5,3,2,1],
   [8,0,7,6,5,1,2,3,4],
   [8,0,7,6,5,2,3,4,1],
   [8,0,7,6,5,3,4,1,2],
   [8,0,7,6,5,3,4,2,1],
   [8,0,7,6,5,4,1,2,3],
   [8,0,7,6,5,4,2,3,1],
   [8,0,7,6,5,4,3,1,2],
   [8,0,7,6,5,4,3,2,1],
   [8,1,2,3,4,5,6,0,7],
   [8,2,3,4,5,6,0,7,1],
   [8,2,3,4,5,6,1,0,7],
   [8,3,4,5,6,0,7,1,2],
   [8,3,4,5,6,0,7,2,1],
   [8,3,4,5,6,1,2,0,7],
   [8,3,4,5,6,2,0,7,1],
   [8,3,4,5,6,2,1,0,7],
   [8,4,5,6,0,7,1,2,3],
   [8,4,5,6,0,7,2,3,1],
   [8,4,5,6,0,7,3,1,2],
   [8,4,5,6,0,7,3,2,1],
   [8,4,5,6,1,2,3,0,7],
   [8,4,5,6,2,3,0,7,1],
   [8,4,5,6,2,3,1,0,7],
   [8,4,5,6,3,0,7,1,2],
   [8,4,5,6,3,0,7,2,1],
   [8,4,5,6,3,1,2,0,7],
   [8,4,5,6,3,2,0,7,1],
   [8,4,5,6,3,2,1,0,7],
   [8,5,6,0,7,1,2,3,4],
   [8,5,6,0,7,2,3,4,1],
   [8,5,6,0,7,3,4,1,2],
   [8,5,6,0,7,3,4,2,1],
   [8,5,6,0,7,4,1,2,3],
   [8,5,6,0,7,4,2,3,1],
   [8,5,6,0,7,4,3,1,2],
   [8,5,6,0,7,4,3,2,1],
   [8,5,6,1,2,3,4,0,7],
   [8,5,6,2,3,4,0,7,1],
   [8,5,6,2,3,4,1,0,7],
   [8,5,6,3,4,0,7,1,2],
   [8,5,6,3,4,0,7,2,1],
   [8,5,6,3,4,1,2,0,7],
   [8,5,6,3,4,2,0,7,1],
   [8,5,6,3,4,2,1,0,7],
   [8,5,6,4,0,7,1,2,3],
   [8,5,6,4,0,7,2,3,1],
   [8,5,6,4,0,7,3,1,2],
   [8,5,6,4,0,7,3,2,1],
   [8,5,6,4,1,2,3,0,7],
   [8,5,6,4,2,3,0,7,1],
   [8,5,6,4,2,3,1,0,7],
   [8,5,6,4,3,0,7,1,2],
   [8,5,6,4,3,0,7,2,1],
   [8,5,6,4,3,1,2,0,7],
   [8,5,6,4,3,2,0,7,1],
   [8,5,6,4,3,2,1,0,7],
   [8,6,0,7,1,2,3,4,5],
   [8,6,0,7,2,3,4,5,1],
   [8,6,0,7,3,4,5,1,2],
   [8,6,0,7,3,4,5,2,1],
   [8,6,0,7,4,5,1,2,3],
   [8,6,0,7,4,5,2,3,1],
   [8,6,0,7,4,5,3,1,2],
   [8,6,0,7,4,5,3,2,1],
   [8,6,0,7,5,1,2,3,4],
   [8,6,0,7,5,2,3,4,1],
   [8,6,0,7,5,3,4,1,2],
   [8,6,0,7,5,3,4,2,1],
   [8,6,0,7,5,4,1,2,3],
   [8,6,0,7,5,4,2,3,1],
   [8,6,0,7,5,4,3,1,2],
   [8,6,0,7,5,4,3,2,1],
   [8,6,1,2,3,4,5,0,7],
   [8,6,2,3,4,5,0,7,1],
   [8,6,2,3,4,5,1,0,7],
   [8,6,3,4,5,0,7,1,2],
   [8,6,3,4,5,0,7,2,1],
   [8,6,3,4,5,1,2,0,7],
   [8,6,3,4,5,2,0,7,1],
   [8,6,3,4,5,2,1,0,7],
   [8,6,4,5,0,7,1,2,3],
   [8,6,4,5,0,7,2,3,1],
   [8,6,4,5,0,7,3,1,2],
   [8,6,4,5,0,7,3,2,1],
   [8,6,4,5,1,2,3,0,7],
   [8,6,4,5,2,3,0,7,1],
   [8,6,4,5,2,3,1,0,7],
   [8,6,4,5,3,0,7,1,2],
   [8,6,4,5,3,0,7,2,1],
   [8,6,4,5,3,1,2,0,7],
   [8,6,4,5,3,2,0,7,1],
   [8,6,4,5,3,2,1,0,7],
   [8,6,5,0,7,1,2,3,4],
   [8,6,5,0,7,2,3,4,1],
   [8,6,5,0,7,3,4,1,2],
   [8,6,5,0,7,3,4,2,1],
   [8,6,5,0,7,4,1,2,3],
   [8,6,5,0,7,4,2,3,1],
   [8,6,5,0,7,4,3,1,2],
   [8,6,5,0,7,4,3,2,1],
   [8,6,5,1,2,3,4,0,7],
   [8,6,5,2,3,4,0,7,1],
   [8,6,5,2,3,4,1,0,7],
   [8,6,5,3,4,0,7,1,2],
   [8,6,5,3,4,0,7,2,1],
   [8,6,5,3,4,1,2,0,7],
   [8,6,5,3,4,2,0,7,1],
   [8,6,5,3,4,2,1,0,7],
   [8,6,5,4,0,7,1,2,3],
   [8,6,5,4,0,7,2,3,1],
   [8,6,5,4,0,7,3,1,2],
   [8,6,5,4,0,7,3,2,1],
   [8,6,5,4,1,2,3,0,7],
   [8,6,5,4,2,3,0,7,1],
   [8,6,5,4,2,3,1,0,7],
   [8,6,5,4,3,0,7,1,2],
   [8,6,5,4,3,0,7,2,1],
   [8,6,5,4,3,1,2,0,7],
   [8,6,5,4,3,2,0,7,1],
   [8,6,5,4,3,2,1,0,7]]

/-- The word `765432819` (letters lowered by one). -/
def w9 : List (Fin 9) := [6, 5, 4, 3, 2, 1, 7, 0, 8]

/-- The conjecture fails for `n = 9`: `765432819` has at least `144 > 128` preimages. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := le_numPre Contains123 w9 (ofWord w9 (by decide) (by decide)) (word_ofWord _ _ _)
    pre9 (by decide +kernel) (by decide +kernel)
  have h2 := (h 9 (by norm_num)).1.2 ⟨ofWord w9 (by decide) (by decide), rfl⟩
  have h3 : pre9.length = 144 := by decide +kernel
  rw [h3] at h1
  norm_num at h2
  omega

end Swarm
