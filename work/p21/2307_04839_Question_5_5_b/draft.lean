import Mathlib

/-!
DRAFT, not a finished proof: exactly one `sorry` remains, in `hpoly_expansion`.  It is the
known, published input (the product formula for the zeta polynomial of the noncrossing partition
lattice, and the resulting expansion of the h-polynomial); everything else is proved.
-/

namespace Swarm

open Finset Polynomial

/-! ### The objects of the question -/

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Absolute length: the least number of reflections whose product is `w`. -/
noncomputable def absLength (w : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}

/-- The absolute order: `a ≤ b` iff `ℓ_T(a) + ℓ_T(a⁻¹ b) = ℓ_T(b)`. -/
def AbsLE (a b : W) : Prop :=
  absLength cs a + absLength cs (a⁻¹ * b) = absLength cs b

/-- `c` is a Coxeter element: the product of all simple reflections, each once, in some order. -/
def IsCoxeterElement (c : W) : Prop :=
  ∃ l : List B, l.Nodup ∧ (∀ b, b ∈ l) ∧ cs.wordProd l = c

/-- The noncrossing partition lattice `[1, c]` with its minimum and maximum removed. -/
def properNC (c : W) : Set W :=
  {w | AbsLE cs 1 w ∧ AbsLE cs w c ∧ w ≠ 1 ∧ w ≠ c}

/-- The number of faces with `k` vertices of the order complex of `properNC cs c`,
i.e. of `k`-element chains. -/
noncomputable def faceCount (c : W) (k : ℕ) : ℕ :=
  {s : Finset W | s.card = k ∧ (↑s : Set W) ⊆ properNC cs c ∧
    IsChain (AbsLE cs) (↑s : Set W)}.ncard

/-- The h-polynomial `∑ f_{k-1} x^k (1-x)^(r-k)` of the order complex, whose facets have
`r` vertices. -/
noncomputable def hPoly (c : W) (r : ℕ) : ℤ[X] :=
  ∑ k ∈ range (r + 1), (faceCount cs c k : ℤ[X]) * X ^ k * (1 - X) ^ (r - k)

end Defs

/-- arXiv:2307.04839, Question 5.5 (b), answered affirmatively. For every finite Coxeter group
`W` of rank `r + 1 ≥ 1` (not assumed irreducible) and every Coxeter element `c`, the coefficients
`h_0, ..., h_r` of the h-polynomial of the order complex of the proper part of the noncrossing
partition lattice are positive (so that the ratios make sense) and
`h_0/h_r ≤ h_1/h_{r-1} ≤ ... ≤ h_r/h_0`. -/
def Statement : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Finite W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (c : W) (r : ℕ),
    Fintype.card B = r + 1 → IsCoxeterElement cs c →
    (∀ i ≤ r, 0 < (hPoly cs c r).coeff i) ∧
    ∀ i < r, ((hPoly cs c r).coeff i : ℚ) / (hPoly cs c r).coeff (r - i) ≤
      ((hPoly cs c r).coeff (i + 1) : ℚ) / (hPoly cs c r).coeff (r - (i + 1))

/-! ### The refined Eulerian numbers -/

/-- `e n k s`: the number of permutations of `{1, ..., n+1}` with first value `k+1` and `s`
descents, given by its recursion. -/
def e : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => if s = 0 then 1 else 0
  | n + 1, j, 0 => ∑ k ∈ Ico j (n + 1), e n k 0
  | n + 1, j, s + 1 => ∑ k ∈ range j, e n k s + ∑ k ∈ Ico j (n + 1), e n k (s + 1)

lemma e_zero' (n j : ℕ) : e (n + 1) j 0 = ∑ k ∈ Ico j (n + 1), e n k 0 := by rw [e]

lemma e_succ (n j s : ℕ) : e (n + 1) j (s + 1) =
    ∑ k ∈ range j, e n k s + ∑ k ∈ Ico j (n + 1), e n k (s + 1) := by rw [e]

lemma e_big (n : ℕ) : ∀ k s, n < s → e n k s = 0 := by
  induction n with
  | zero => intro k s h; simp [e]; omega
  | succ n ih =>
    intro k s h
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [e_succ, sum_eq_zero (fun x _ => ih x t (by omega)),
      sum_eq_zero (fun x _ => ih x (t + 1) (by omega)), add_zero]

lemma e_last (n s : ℕ) : e (n + 1) (n + 1) (s + 1) = e (n + 1) 0 s := by
  rw [e_succ]
  cases s with
  | zero => rw [e_zero']; simp
  | succ s => rw [e_succ]; simp

lemma e_first_zero (n s : ℕ) (h : n + 1 ≤ s) : e (n + 1) 0 s = 0 := by
  rw [← e_last]; exact e_big _ _ _ (by omega)

lemma e_first_sum (n s : ℕ) : e (n + 1) 0 s = ∑ k ∈ range (n + 1), e n k s := by
  cases s with
  | zero => rw [e_zero']; simp
  | succ s => rw [e_succ]; simp

lemma e_pos (n : ℕ) : ∀ s, s < n → 0 < e n 0 s := by
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s h
    rw [e_first_sum]
    rcases Nat.lt_or_ge s n with h1 | h1
    · exact lt_of_lt_of_le (ih s h1)
        (single_le_sum (f := fun k => e n k s) (fun _ _ => Nat.zero_le _) (by simp))
    · obtain rfl : s = n := by omega
      refine lt_of_lt_of_le ?_
        (single_le_sum (f := fun k => e s k s) (fun _ _ => Nat.zero_le _) (self_mem_range_succ s))
      cases s with
      | zero => simp [e]
      | succ m => show 0 < e (m + 1) (m + 1) (m + 1); rw [e_last]; exact ih m (by omega)

/-- Reversal symmetry. -/
lemma e_symm (n : ℕ) : ∀ k s, k ≤ n → s ≤ n → e n k s = e n (n - k) (n - s) := by
  induction n with
  | zero => intro k s hk hs; simp [e]; omega
  | succ n ih =>
    have R1 : ∀ j ≤ n + 1, ∀ f : ℕ → ℕ,
        ∑ k ∈ Ico j (n + 1), f k = ∑ k ∈ range (n + 1 - j), f (n - k) := by
      intro j hj f
      refine sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [mem_Ico, mem_range] <;> intros <;> first | omega | (congr 1; omega)
    have R2 : ∀ j ≤ n + 1, ∀ f : ℕ → ℕ,
        ∑ k ∈ range j, f k = ∑ k ∈ Ico (n + 1 - j) (n + 1), f (n - k) := by
      intro j hj f
      refine sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [mem_Ico, mem_range] <;> intros <;> first | omega | (congr 1; omega)
    intro j s hj hs
    cases s with
    | zero =>
      rw [e_zero', Nat.sub_zero, e_succ, R1 j hj,
        sum_eq_zero (s := Ico _ _) (fun x _ => e_big n x (n + 1) (by omega)), add_zero]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ih (n - k) 0 (by omega) (by omega)]
      congr 1; omega
    | succ s =>
      rw [e_succ, R1 j hj, R2 j hj]
      rcases Nat.lt_or_ge s n with h | h
      · obtain ⟨t, ht⟩ : ∃ t, n + 1 - (s + 1) = t + 1 := ⟨n - s - 1, by omega⟩
        rw [ht, e_succ, add_comm]
        congr 1
        · refine sum_congr rfl fun k hk => ?_
          rw [mem_range] at hk
          rw [ih (n - k) (s + 1) (by omega) (by omega)]
          congr 1 <;> omega
        · refine sum_congr rfl fun k hk => ?_
          rw [mem_Ico] at hk
          rw [ih (n - k) s (by omega) (by omega)]
          congr 1 <;> omega
      · obtain rfl : s = n := by omega
        rw [Nat.sub_self, e_zero',
          sum_eq_zero (s := range _) (fun x _ => e_big s _ (s + 1) (by omega)), add_zero]
        refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        rw [ih (s - k) s (by omega) (by omega)]
        congr 1 <;> omega

/-- Bilinear summation of an inequality between products. -/
lemma sum_mul_le {S T : Finset ℕ} {f f' g g' : ℕ → ℕ}
    (h : ∀ k ∈ S, ∀ l ∈ T, f k * g l ≤ f' k * g' l) :
    (∑ k ∈ S, f k) * ∑ l ∈ T, g l ≤ (∑ k ∈ S, f' k) * ∑ l ∈ T, g' l := by
  rw [sum_mul_sum, sum_mul_sum]
  exact sum_le_sum fun k hk => sum_le_sum fun l hl => h k hk l hl

/-- Likelihood-ratio order, together with its cyclic continuation. -/
lemma e_order (n : ℕ) :
    (∀ k l s, k ≤ l → l ≤ n → e n l s * e n k (s + 1) ≤ e n k s * e n l (s + 1)) ∧
    (∀ k l s, k ≤ n → l ≤ n → e n l (s + 2) * e n k s ≤ e n l (s + 1) * e n k (s + 1)) := by
  induction n with
  | zero => constructor <;> intros <;> simp [e]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have A : ∀ a b s, a ≤ b → b ≤ n + 1 →
        e (n + 1) b s * e (n + 1) a (s + 1) ≤ e (n + 1) a s * e (n + 1) b (s + 1) := by
      intro a b s hab hb
      have hR : ∀ f : ℕ → ℕ, ∑ k ∈ Ico a (n + 1), f k =
          ∑ k ∈ Ico a b, f k + ∑ k ∈ Ico b (n + 1), f k :=
        fun f => (sum_Ico_consecutive f hab hb).symm
      have hL : ∀ f : ℕ → ℕ, ∑ k ∈ range b, f k =
          ∑ k ∈ range a, f k + ∑ k ∈ Ico a b, f k :=
        fun f => (sum_range_add_sum_Ico f hab).symm
      have mr : ∀ t, (∑ k ∈ Ico b (n + 1), e n k t) * (∑ k ∈ Ico a b, e n k (t + 1)) ≤
          (∑ k ∈ Ico b (n + 1), e n k (t + 1)) * (∑ k ∈ Ico a b, e n k t) := by
        intro t
        refine sum_mul_le fun k hk l hl => ?_
        rw [mem_Ico] at hk hl
        have := ih1 l k t (by omega) (by omega)
        linarith
      cases s with
      | zero =>
        rw [e_zero', e_zero', e_succ, e_succ, hR, hR, hL]
        have h1 := mr 0
        simp only [zero_add] at h1 ⊢
        generalize ∑ k ∈ range a, e n k 0 = L0 at *
        generalize ∑ k ∈ Ico a b, e n k 0 = M0 at *
        generalize ∑ k ∈ Ico a b, e n k 1 = M1 at *
        generalize ∑ k ∈ Ico b (n + 1), e n k 0 = R0 at *
        generalize ∑ k ∈ Ico b (n + 1), e n k 1 = R1 at *
        nlinarith [h1, Nat.zero_le (M0 * L0), Nat.zero_le (M0 * M0), Nat.zero_le (R0 * M0)]
      | succ t =>
        rw [e_succ, e_succ, e_succ, e_succ, hR, hR, hL, hL]
        have h1 := mr (t + 1)
        have h2 : (∑ k ∈ Ico a b, e n k t) * (∑ k ∈ range a, e n k (t + 1)) ≤
            (∑ k ∈ Ico a b, e n k (t + 1)) * (∑ k ∈ range a, e n k t) := by
          refine sum_mul_le fun k hk l hl => ?_
          rw [mem_Ico] at hk; rw [mem_range] at hl
          have := ih1 l k t (by omega) (by omega)
          linarith
        have h3 : (∑ k ∈ Ico a b, e n k (t + 2)) * (∑ k ∈ range a, e n k t) ≤
            (∑ k ∈ Ico a b, e n k (t + 1)) * (∑ k ∈ range a, e n k (t + 1)) := by
          refine sum_mul_le fun k hk l hl => ?_
          rw [mem_Ico] at hk; rw [mem_range] at hl
          exact ih2 l k t (by omega) (by omega)
        have h4 : (∑ k ∈ Ico a b, e n k (t + 2)) * (∑ k ∈ Ico a b, e n k t) ≤
            (∑ k ∈ Ico a b, e n k (t + 1)) * (∑ k ∈ Ico a b, e n k (t + 1)) := by
          refine sum_mul_le fun k hk l hl => ?_
          rw [mem_Ico] at hk hl
          exact ih2 l k t (by omega) (by omega)
        have h5 : (∑ k ∈ Ico b (n + 1), e n k (t + 2)) * (∑ k ∈ Ico a b, e n k t) ≤
            (∑ k ∈ Ico b (n + 1), e n k (t + 1)) * (∑ k ∈ Ico a b, e n k (t + 1)) := by
          refine sum_mul_le fun k hk l hl => ?_
          rw [mem_Ico] at hk hl
          exact ih2 l k t (by omega) (by omega)
        simp only [add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 ⊢
        generalize ∑ k ∈ range a, e n k t = L0 at *
        generalize ∑ k ∈ range a, e n k (t + 1) = L1 at *
        generalize ∑ k ∈ Ico a b, e n k t = M0 at *
        generalize ∑ k ∈ Ico a b, e n k (t + 1) = M1 at *
        generalize ∑ k ∈ Ico a b, e n k (t + 2) = M2 at *
        generalize ∑ k ∈ Ico b (n + 1), e n k (t + 1) = R1 at *
        generalize ∑ k ∈ Ico b (n + 1), e n k (t + 2) = R2 at *
        nlinarith [h1, h2, h3, h4, h5]
    refine ⟨A, ?_⟩
    intro a b s ha hb
    rcases Nat.lt_or_ge (s + 1) (n + 1) with h | h
    · have p0 := e_pos (n + 1) s (by omega)
      have p1 := e_pos (n + 1) (s + 1) h
      have h1 := A b (n + 1) (s + 1) hb le_rfl
      rw [e_last, show s + 1 + 1 = (s + 1) + 1 from rfl, e_last] at h1
      have h2 := A 0 a s (Nat.zero_le _) ha
      have h3 := Nat.mul_le_mul h1 h2
      have p := Nat.mul_pos p0 p1
      refine Nat.le_of_mul_le_mul_left ?_ p
      calc _ = _ := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    · rw [e_big (n + 1) b (s + 2) (by omega)]; simp

/-- The key termwise inequality. -/
lemma e_key (n k l i j : ℕ) (hk : k ≤ n) (hl : l ≤ n) (h : i + j + 2 = n) :
    e n k i * e n l j ≤ e n k (i + 1) * e n l (j + 1) := by
  have h1 := (e_order n).2 k (n - l) i hk (by omega)
  rw [e_symm n l j hl (by omega), e_symm n l (j + 1) hl (by omega),
    show n - j = i + 2 by omega, show n - (j + 1) = i + 1 by omega]
  linarith

/-- Nonnegative combinations of the refined Eulerian polynomials satisfy the inequalities. -/
theorem core (r : ℕ) (c h : ℕ → ℚ) (hc : ∀ k, 0 ≤ c k) (hc0 : 0 < c 0)
    (hh : ∀ s ≤ r, h s = ∑ k ∈ range (r + 2), c k * e (r + 1) k s) :
    (∀ i ≤ r, 0 < h i) ∧ ∀ i < r, h i / h (r - i) ≤ h (i + 1) / h (r - (i + 1)) := by
  have pos : ∀ i ≤ r, 0 < h i := by
    intro i hi
    rw [hh i hi]
    refine sum_pos' (fun k _ => mul_nonneg (hc k) (Nat.cast_nonneg _)) ⟨0, by simp, ?_⟩
    exact mul_pos hc0 (Nat.cast_pos.2 (e_pos _ _ (by omega)))
  refine ⟨pos, fun i hi => ?_⟩
  rw [div_le_div_iff₀ (pos _ (by omega)) (pos _ (by omega))]
  obtain ⟨j, hj⟩ : ∃ j, r = i + 1 + j := ⟨r - (i + 1), by omega⟩
  rw [show r - (i + 1) = j by omega, show r - i = j + 1 by omega,
    hh i (by omega), hh j (by omega), hh (i + 1) (by omega), hh (j + 1) (by omega),
    sum_mul_sum, sum_mul_sum]
  refine sum_le_sum fun k hk => sum_le_sum fun l hl => ?_
  rw [mem_range] at hk hl
  have h1 : ((e (r + 1) k i * e (r + 1) l j : ℕ) : ℚ) ≤
      ((e (r + 1) k (i + 1) * e (r + 1) l (j + 1) : ℕ) : ℚ) :=
    Nat.cast_le.2 (e_key (r + 1) k l i j (by omega) (by omega) (by omega))
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hc k) (hc l))
  linarith

/-- KNOWN INPUT, NOT YET FORMALIZED. The h-polynomial is a nonnegative combination of the refined
Eulerian polynomials, with positive coefficient at `k = 0`. On paper: for irreducible `W` with
degrees `d_i` and Coxeter number `h`, `[1, c]` has `∏ (m h + d_i) / d_i` multichains with `m`
elements (Chapoton; see Armstrong, Memoirs AMS 949, Theorem 3.5.2), this is multiplicative over
irreducible components, `m h + d_i = (h - d_i) m + d_i (m + 1)` with `d_i ≤ h`, and
`∑ m^k (m+1)^(n-k) x^m = (∑ e n k s x^s) / (1-x)^(n+1)`. -/
theorem hpoly_expansion (B W : Type) [Fintype B] [Group W] [Finite W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (c : W) (r : ℕ) (hr : Fintype.card B = r + 1)
    (hc : IsCoxeterElement cs c) :
    ∃ a : ℕ → ℚ, (∀ k, 0 ≤ a k) ∧ 0 < a 0 ∧
      ∀ s ≤ r, ((hPoly cs c r).coeff s : ℚ) = ∑ k ∈ range (r + 2), a k * e (r + 1) k s := by
  sorry

theorem solution : Statement := by
  intro B W _ _ _ M cs c r hr hc
  obtain ⟨a, h1, h2, h3⟩ := hpoly_expansion B W M cs c r hr hc
  obtain ⟨p, q⟩ := core r a (fun s => ((hPoly cs c r).coeff s : ℚ)) h1 h2 h3
  exact ⟨fun i hi => by exact_mod_cast p i hi, q⟩

end Swarm
