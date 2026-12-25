import Mathlib

namespace Swarm

/-- A partition is `t`-regular if none of its parts is divisible by `t`. -/
def IsRegular (t : ℕ) {n : ℕ} (p : n.Partition) : Prop := ∀ i ∈ p.parts, ¬ t ∣ i

instance (t : ℕ) {n : ℕ} (p : n.Partition) : Decidable (IsRegular t p) := by
  unfold IsRegular; infer_instance

/-- The Young diagram of a partition: its row lengths are the parts in weakly decreasing order. -/
def diagram {n : ℕ} (p : n.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·)) (p.parts.pairwise_sort (· ≥ ·)).sortedGE

/-- The hook length of the cell `c = (i, j)` (row `i`, column `j`, counted from `0`):
the number of cells to its right in its row (`rowLen i - j - 1`), plus the number of cells below it
in its column (`colLen j - i - 1`), plus one for the cell itself. -/
def hookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (μ.rowLen c.1 - c.2 - 1) + (μ.colLen c.2 - c.1 - 1) + 1

/-- `b t i n` is `b_{t,i}(n)`: the total number of cells of hook length `i` in the Young diagrams
of all `t`-regular partitions of `n`. -/
def b (t i n : ℕ) : ℕ :=
  ∑ p : n.Partition with IsRegular t p,
    ((diagram p).cells.filter (fun c => hookLength (diagram p) c = i)).card

/-- Conjecture 1.7 of W. Qu and W. J. T. Zang, "On the hook length biases of the 2- and 3-regular
partitions", arXiv:2501.13753: for even `k ≥ 8`, `b_{2,k}(n) ≥ b_{2,k+1}(n)` for all `n ≥ 0`
with `n ≠ k + 1`. -/
def Statement : Prop :=
  ∀ k : ℕ, Even k → 8 ≤ k → ∀ n : ℕ, n ≠ k + 1 → b 2 (k + 1) n ≤ b 2 k n

/-- Computable form of the number of cells of hook length `i` in the diagram with row lengths `w`. -/
def cnt (i : ℕ) (w : List ℕ) : ℕ :=
  let C := YoungDiagram.cellsOfRowLens w
  (C.filter (fun c => ((C.filter (fun d => d.1 = c.1)).card - c.2 - 1) +
    ((C.filter (fun d => d.2 = c.2)).card - c.1 - 1) + 1 = i)).card

lemma cnt_eq (i : ℕ) (w : List ℕ) (hw : w.SortedGE) :
    ((YoungDiagram.ofRowLens w hw).cells.filter
      (fun c => hookLength (YoungDiagram.ofRowLens w hw) c = i)).card = cnt i w := by
  unfold cnt hookLength
  simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  rfl

/-- Weakly decreasing lists of odd numbers `≤ m` with sum `n` (the first argument is fuel). -/
def enum : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m => if n = 0 then [[]] else
      ((List.range (min n m + 1)).filter (fun a => a % 2 = 1)).flatMap
        (fun a => (enum f (n - a) a).map (fun l => a :: l))

lemma mem_enum : ∀ (f n m : ℕ) (w : List ℕ), n ≤ f →
    (w ∈ enum f n m ↔ w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, x % 2 = 1 ∧ x ≤ m) ∧ w.sum = n) := by
  have nilcase : ∀ (m : ℕ) (w : List ℕ), w ∈ ([[]] : List (List ℕ)) ↔
      w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, x % 2 = 1 ∧ x ≤ m) ∧ w.sum = 0 := by
    intro m w
    constructor
    · intro h
      have : w = [] := by simpa using h
      subst this; simp
    · rintro ⟨-, h2, h3⟩
      cases w with
      | nil => simp
      | cons a l =>
        have := (h2 a (by simp)).1
        simp only [List.sum_cons] at h3
        omega
  intro f
  induction f with
  | zero =>
    intro n m w hn
    obtain rfl : n = 0 := by omega
    simpa [enum] using nilcase m w
  | succ f ih =>
    intro n m w hn
    by_cases h0 : n = 0
    · subst h0
      have : enum (f + 1) 0 m = [[]] := by simp [enum]
      rw [this]; exact nilcase m w
    · rw [enum, ite_eq_right h0]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        decide_eq_true_eq]
      constructor
      · rintro ⟨a, ⟨ha, hodd⟩, l, hl, rfl⟩
        obtain ⟨h1, h2, h3⟩ := (ih (n - a) a l (by omega)).1 hl
        refine ⟨List.pairwise_cons.2 ⟨fun x hx => (h2 x hx).2, h1⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨hodd, by omega⟩
          · have := h2 x hx
            exact ⟨this.1, by omega⟩
        · rw [List.sum_cons, h3]; omega
      · rintro ⟨h1, h2, h3⟩
        cases w with
        | nil => simp at h3; omega
        | cons a l =>
          rw [List.sum_cons] at h3
          have ha := h2 a (by simp)
          have hp := List.pairwise_cons.1 h1
          refine ⟨a, ⟨by omega, ha.1⟩, l, ?_, rfl⟩
          refine (ih (n - a) a l (by omega)).2 ⟨hp.2, ?_, by omega⟩
          intro x hx
          exact ⟨(h2 x (by simp [hx])).1, hp.1 x hx⟩

/-- For odd partitions the total hook count is the sum of `cnt` over the enumeration. -/
lemma b_eq (i n : ℕ) : b 2 i n = ∑ w ∈ (enum n n n).toFinset, cnt i w := by
  unfold b
  refine Finset.sum_bij (fun p _ => p.parts.sort (· ≥ ·)) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' : IsRegular 2 p := (Finset.mem_filter.1 hp).2
    rw [List.mem_toFinset, mem_enum n n n _ le_rfl]
    refine ⟨p.parts.pairwise_sort (· ≥ ·), ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ p.parts := (Multiset.mem_sort _).1 hx
      have h1 := hp' x hx'
      have h2 := Multiset.le_sum_of_mem hx'
      rw [p.parts_sum] at h2
      exact ⟨by omega, h2⟩
    · rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  · intro p _ q _ h
    apply Nat.Partition.ext
    have := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
    simpa [Multiset.sort_eq] using this
  · intro w hw
    rw [List.mem_toFinset, mem_enum n n n _ le_rfl] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    refine ⟨⟨(w : Multiset ℕ), ?_, by simpa using h3⟩, ?_, ?_⟩
    · intro x hx
      have := (h2 x (by simpa using hx)).1
      omega
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      intro x hx
      have := (h2 x (by simpa using hx)).1
      omega
    · show Multiset.sort (w : Multiset ℕ) (· ≥ ·) = w
      rw [Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (by simpa using h1)
  · intro p _
    exact cnt_eq i _ _

lemma b_ten : b 2 10 13 = 5 := by rw [b_eq]; decide +kernel

lemma b_eleven : b 2 11 13 = 6 := by rw [b_eq]; decide +kernel

/-- Conjecture 1.7 is false: `b_{2,10}(13) = 5 < 6 = b_{2,11}(13)`. -/
theorem solution : ¬ Statement := by
  intro h
  have := h 10 (by decide) (by norm_num) 13 (by norm_num)
  rw [b_ten, b_eleven] at this
  omega

end Swarm
