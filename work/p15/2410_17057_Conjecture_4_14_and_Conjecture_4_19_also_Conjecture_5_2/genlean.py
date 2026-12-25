P=lambda n: open("/root/lab/tmp/%s.txt"%n).read()
HEAD='''import Mathlib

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

'''
LOW='''/-- A permutation given by its word. -/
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

'''
UP='''/-- `strip a T` removes the prefix `a` from `T`, if it is one. -/
def strip {n : ℕ} : List (Fin n) → List (Fin n) → Option (List (Fin n))
  | [], T => some T
  | _ :: _, [] => none
  | a :: as, b :: T => if a = b then strip as T else none

theorem strip_append {n : ℕ} (a T : List (Fin n)) : strip a (a ++ T) = some T := by
  induction a with
  | nil => simp [strip]
  | cons b a ih => simp [strip, ih]

/-- Pruned exhaustive search: every completion of `pre` by `k` letters whose output is as
prescribed is in the list `L`. -/
def good {n : ℕ} (C : List (Fin n) → Prop) [DecidablePred C] (L : List (List (Fin n))) :
    ℕ → List (Fin n) → List (Fin n) → List (Fin n) → Bool
  | 0, pre, S, T => if S = T then decide (pre ∈ L) else true
  | k + 1, pre, S, T => (List.finRange n).all fun x =>
      if x ∈ pre then true else
        match strip (popFor C x S).1 T with
        | none => true
        | some T' => good C L k (pre ++ [x]) (x :: (popFor C x S).2) T'

theorem good_spec {n : ℕ} (C : List (Fin n) → Prop) [DecidablePred C] (L : List (List (Fin n)))
    (k : ℕ) : ∀ pre S T : List (Fin n), good C L k pre S T = true →
      ∀ xs : List (Fin n), xs.length = k → (pre ++ xs).Nodup → run C xs S = T → pre ++ xs ∈ L := by
  induction k with
  | zero =>
    intro pre S T hg xs hx _ hr
    obtain rfl := List.length_eq_zero_iff.mp hx
    simp only [run] at hr
    simpa [good, hr] using hg
  | succ k ih =>
    intro pre S T hg xs hx hd hr
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [good, List.all_eq_true] at hg
      have h1 := hg x (List.mem_finRange x)
      have hxp : x ∉ pre := fun hm => (List.disjoint_of_nodup_append hd) hm (by simp)
      simp only [run] at hr
      rw [ite_eq_right hxp, ← hr, strip_append] at h1
      have := ih _ _ _ h1 xs (by simpa using hx) (by simpa using hd) rfl
      simpa using this

theorem popFor_last {n : ℕ} (C : List (Fin n) → Prop) [DecidablePred C]
    (hC : ∀ x b : Fin n, ¬ C [x, b]) (x b : Fin n) (S : List (Fin n)) :
    ∃ S', (popFor C x (S ++ [b])).2 = S' ++ [b] := by
  induction S with
  | nil =>
    refine ⟨[], ?_⟩
    change (if C [x, b] then _ else _ : List (Fin n) × List (Fin n)).2 = _
    rw [ite_eq_right (hC x b)]
    rfl
  | cons y S ih =>
    change ∃ S', (if C (x :: y :: (S ++ [b])) then _ else _ : List (Fin n) × List (Fin n)).2 = _
    by_cases h : C (x :: y :: (S ++ [b]))
    · rw [ite_eq_left h]
      exact ih
    · rw [ite_eq_right h]
      exact ⟨y :: S, rfl⟩

theorem run_last {n : ℕ} (C : List (Fin n) → Prop) [DecidablePred C]
    (hC : ∀ x b : Fin n, ¬ C [x, b]) (b : Fin n) (xs : List (Fin n)) :
    ∀ S : List (Fin n), ∃ o, run C xs (S ++ [b]) = o ++ [b] := by
  induction xs with
  | nil => exact fun S => ⟨S, rfl⟩
  | cons x xs ih =>
    intro S
    obtain ⟨S', h⟩ := popFor_last C hC x b S
    obtain ⟨o, h'⟩ := ih (x :: S')
    exact ⟨(popFor C x (S ++ [b])).1 ++ o, by simp only [run, h]; simpa using h'⟩

/-- The first letter of a preimage is the last letter of the image, so an exhaustive search over
the words with that first letter bounds the number of preimages from above. -/
theorem numPre_le {n : ℕ} (C : List (Fin n) → Prop) [DecidablePred C]
    (hC : ∀ x b : Fin n, ¬ C [x, b]) (q : List (Fin n)) (a : Fin n)
    (π : Equiv.Perm (Fin n)) (hπ : word π = q ++ [a]) (L : List (List (Fin n)))
    (h : good C L (n - 1) [a] [a] (q ++ [a]) = true) : numPre C π ≤ L.length := by
  have hinj : Function.Injective (word (n := n)) := fun a b hab =>
    Equiv.coe_fn_injective (List.ofFn_injective hab)
  have hsub : word '' {τ : Equiv.Perm (Fin n) | SC C (word τ) = word π} ⊆ (L.toFinset : Set _) := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : SC C (word τ) = q ++ [a] := by rw [← hπ]; exact hτ
    have hlen : (word τ).length = n := by simp [word]
    have hnd : (word τ).Nodup := List.nodup_ofFn.mpr τ.injective
    rw [List.coe_toFinset, Set.mem_setOf_eq]
    generalize word τ = w at hτ' hlen hnd
    cases w with
    | nil => simp [SC, run] at hτ'
    | cons x xs =>
      have h1 : run C xs [x] = q ++ [a] := by simpa [SC, run, popFor] using hτ'
      obtain ⟨o, h2⟩ := run_last C hC x xs []
      have h3 : x = a := by
        have := h2.symm.trans h1
        simpa using (List.append_inj' this rfl).2
      subst h3
      exact good_spec C L (n - 1) [x] [x] _ h xs (by simp at hlen; omega) (by simpa using hnd) h1
  calc numPre C π = (word '' {τ : Equiv.Perm (Fin n) | SC C (word τ) = word π}).ncard :=
        (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ (L.toFinset : Set (List (Fin n))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ L.length := by rw [Set.ncard_coe_finset]; exact L.toFinset_card_le

theorem not_contains_pair {n : ℕ} (x b : Fin n) : ¬ Contains123 [x, b] := by
  rw [← quick_contains]
  have := x.isLt
  simp [quick]
  omega

'''
def lst(name,doc,n,k): return f"/-- {doc} -/\ndef {name} : List (List (Fin {n})) :=\n  {P(k)}\n\n"
S1='''/-- Conjecture 4.14 of W. Zhao, "Stack-sorting with stacks avoiding vincular patterns"
(arXiv:2410.17057): for `n ≥ 2`,
`max_{π ∈ S_n} |SC_{1 23}⁻¹(π)| = max_{π ∈ S_n} |SC_{3 21}⁻¹(π)| = 2^(n-2)`,
where `23` resp. `21` are underlined (the two letters must be adjacent). -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsGreatest (Set.range fun π : Equiv.Perm (Fin n) => numPre Contains123 π) (2 ^ (n - 2)) ∧
    IsGreatest (Set.range fun π : Equiv.Perm (Fin n) => numPre Contains321 π) (2 ^ (n - 2))

'''
F1=HEAD+S1+LOW+lst("pre9","The 144 preimages of `765432819` (letters lowered by one).",9,"pre9")+'''/-- The word `765432819` (letters lowered by one). -/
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
'''
S2='''/-- Conjecture 4.19 of W. Zhao, "Stack-sorting with stacks avoiding vincular patterns"
(arXiv:2410.17057): the maximum of `|SC_{1 23}⁻¹|` over `S_n` is uniquely achieved by
`(n-1)(n-2)⋯1 n`, and the maximum of `|SC_{3 21}⁻¹|` is uniquely achieved by `23⋯n 1`
(`n ≥ 2` as in Conjecture 4.14). In the letters `0, ..., n-1` and with positions `0, ..., n-1` these
permutations send the position `i < n-1` to `n-2-i` resp. `i+1`, and the last position to
`n-1` resp. `0`. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ π₀ : Equiv.Perm (Fin n),
      (∀ i : Fin n, (π₀ i : ℕ) = if (i : ℕ) = n - 1 then n - 1 else n - 2 - i) →
        ∀ π : Equiv.Perm (Fin n), π ≠ π₀ → numPre Contains123 π < numPre Contains123 π₀) ∧
    (∀ π₀ : Equiv.Perm (Fin n),
      (∀ i : Fin n, (π₀ i : ℕ) = if (i : ℕ) = n - 1 then 0 else (i : ℕ) + 1) →
        ∀ π : Equiv.Perm (Fin n), π ≠ π₀ → numPre Contains321 π < numPre Contains321 π₀)

'''
F2=HEAD+S2+LOW+UP+lst("preA","The 64 preimages of `65432718` (letters lowered by one).",8,"pre8a")+lst("preB","The 64 preimages of `76543218` (letters lowered by one).",8,"pre8b")+'''/-- The word `65432718` (letters lowered by one). -/
def wA : List (Fin 8) := [5, 4, 3, 2, 1, 6, 0, 7]

/-- The word `76543218` (letters lowered by one). -/
def wB : List (Fin 8) := [6, 5, 4, 3, 2, 1, 0, 7]

/-- The conjecture fails for `n = 8`: `65432718` has at least as many preimages (64) as
`76543218`. -/
theorem solution : ¬ Statement := by
  intro h
  have hA := le_numPre Contains123 wA (ofWord wA (by decide) (by decide)) (word_ofWord _ _ _)
    preA (by decide +kernel) (by decide +kernel)
  have hB := numPre_le Contains123 not_contains_pair wB.dropLast (Fin.last _)
    (ofWord wB (by decide) (by decide)) ((word_ofWord _ _ _).trans (by decide))
    preB (by decide +kernel)
  have hlt := (h 8 (by norm_num)).1 (ofWord wB (by decide) (by decide))
    (by
      intro i
      change ((wB.get (Fin.cast _ i) : Fin 8) : ℕ) = _
      revert i; decide)
    (ofWord wA (by decide) (by decide))
    (by
      intro he
      have := congrArg word he
      rw [word_ofWord, word_ofWord] at this
      revert this; decide)
  have h3 : preA.length = 64 := by decide +kernel
  have h4 : preB.length = 64 := by decide +kernel
  omega

end Swarm
'''
S3='''/-- Conjecture 5.2 of W. Zhao, "Stack-sorting with stacks avoiding vincular patterns"
(arXiv:2410.17057): for `n ≥ 3` the second-largest number of preimages under `SC_{1 23}` that a
permutation in `S_n` can have is `2^(n-3)`, and exactly `2n-2` permutations in `S_n` have that many.
(The second-largest number is the largest element of the set of values after its maximum `M`
has been removed.) -/
def Statement : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∃ M : ℕ, IsGreatest (Set.range fun π : Equiv.Perm (Fin n) => numPre Contains123 π) M ∧
      IsGreatest ((Set.range fun π : Equiv.Perm (Fin n) => numPre Contains123 π) \\ {M})
        (2 ^ (n - 3))) ∧
    Set.ncard {π : Equiv.Perm (Fin n) | numPre Contains123 π = 2 ^ (n - 3)} = 2 * n - 2

'''
F3=HEAD+S3+LOW+UP+lst("preA","The 8 preimages of `43215` (letters lowered by one).",5,"pre5a")+lst("preB","The 5 preimages of `32415` (letters lowered by one).",5,"pre5b")+'''/-- The word `43215` (letters lowered by one). -/
def wA : List (Fin 5) := [3, 2, 1, 0, 4]

/-- The word `32415` (letters lowered by one). -/
def wB : List (Fin 5) := [2, 1, 3, 0, 4]

/-- The conjecture fails for `n = 5`: `43215` has at least 8 preimages and `32415` has exactly 5,
which is more than `2^(5-3) = 4` and is not the maximum. -/
theorem solution : ¬ Statement := by
  intro h
  have hA := le_numPre Contains123 wA (ofWord wA (by decide) (by decide)) (word_ofWord _ _ _)
    preA (by decide +kernel) (by decide +kernel)
  have hB := le_numPre Contains123 wB (ofWord wB (by decide) (by decide)) (word_ofWord _ _ _)
    preB (by decide +kernel) (by decide +kernel)
  have hB' := numPre_le Contains123 not_contains_pair wB.dropLast (Fin.last _)
    (ofWord wB (by decide) (by decide)) ((word_ofWord _ _ _).trans (by decide))
    preB (by decide +kernel)
  have h3 : preA.length = 8 := by decide +kernel
  have h4 : preB.length = 5 := by decide +kernel
  obtain ⟨⟨M, hM, hS⟩, -⟩ := h 5 (by norm_num)
  have hM1 := hM.2 ⟨ofWord wA (by decide) (by decide), rfl⟩
  have hS1 := hS.2
    ⟨⟨ofWord wB (by decide) (by decide), rfl⟩, by simp only [Set.mem_singleton_iff]; simp only at hM1 ⊢; omega⟩
  norm_num at hS1
  omega

end Swarm
'''
for f,s in (("solution.lean",F1),("solution_4_19.lean",F2),("solution_5_2.lean",F3)): open(f,"w").write(s)
