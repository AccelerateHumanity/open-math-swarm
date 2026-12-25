import Mathlib

open Filter Topology Finset

namespace Swarm

/-- The subword of `w` read at the set `P` of positions, in increasing order. -/
def subwordAt (w : List Bool) (P : Finset (Fin w.length)) : List Bool :=
  (P.sort (· ≤ ·)).map w.get

/-- `occ w u` is the number of occurrences of `u` in `w` as a (not necessarily consecutive)
subword, i.e. the number of sets of positions of `w` at which `u` is read. -/
def occ (w u : List Bool) : ℕ :=
  (Finset.univ.filter (fun P : Finset (Fin w.length) => subwordAt w P = u)).card

/-- `maxocc w` is the maximal value of `occ w u` over all binary words `u`. -/
noncomputable def maxocc (w : List Bool) : ℕ := ⨆ u : List Bool, occ w u

/-- The subword entropy of `w`, `log₂ (maxocc w)`. -/
noncomputable def subwordEntropy (w : List Bool) : ℝ := Real.logb 2 (maxocc w)

/-- The minimal subword entropy over all binary words of length `n`
(the infimum is over a finite nonempty set, so it is a minimum). -/
noncomputable def minEntropy (n : ℕ) : ℝ := ⨅ w : Fin n → Bool, subwordEntropy (List.ofFn w)

/-- Conjecture 5.2 of W. Fang, "Maximal number of subword occurrences in a word"
(arXiv:2406.02971): the limit `L₂` of (minimal subword entropy of binary words of length `n`) / `n`
satisfies `L₂ > log₂ (3/2)`. The existence of the limit (Theorem 3.8 there) is part of the
statement. -/
def Statement : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => minEntropy n / n) atTop (𝓝 L) ∧ Real.logb 2 (3 / 2) < L

/-! ### Sums over all position sets -/

/-- Sum of `F` over all subwords of `w`, with multiplicity, by recursion on `w`. -/
def SS : List Bool → (List Bool → ℝ) → ℝ
  | [], F => F []
  | a :: w, F => SS w F + SS w (fun u => F (a :: u))

lemma subwordAt_map (a : Bool) (w : List Bool) (P : Finset (Fin w.length)) :
    subwordAt (a :: w) (P.map (Fin.succEmb _)) = subwordAt w P := by
  unfold subwordAt
  have h : (P.map (Fin.succEmb w.length)).sort (· ≤ ·) = (P.sort (· ≤ ·)).map Fin.succ := by
    symm
    exact Finset.map_sort (Fin.succEmb w.length) P (· ≤ ·) (· ≤ ·) (by simp)
  have h' := congrArg (List.map (a :: w).get) h
  refine h'.trans ?_
  rw [List.map_map]
  rfl

lemma subwordAt_insert (a : Bool) (w : List Bool) (P : Finset (Fin w.length)) :
    subwordAt (a :: w) (insert 0 (P.map (Fin.succEmb _))) = a :: subwordAt w P := by
  rw [← subwordAt_map a w P]
  unfold subwordAt
  rw [Finset.sort_insert]
  · simp
  · intro b _; exact Fin.zero_le b
  · simp

lemma SS_eq (w : List Bool) (F : List Bool → ℝ) :
    SS w F = ∑ P : Finset (Fin w.length), F (subwordAt w P) := by
  induction w generalizing F with
  | nil =>
    have : (Finset.univ : Finset (Finset (Fin ([] : List Bool).length))) = {∅} := by decide
    rw [this]; simp [SS, subwordAt]
  | cons a w ih =>
    have h1 : (Finset.univ : Finset (Finset (Fin (w.length + 1))))
        = (insert 0 ((Finset.univ : Finset (Fin w.length)).map (Fin.succEmb _))).powerset := by
      rw [← Finset.powerset_univ]
      congr 1
      ext x
      refine Fin.cases ?_ (fun i => ?_) x <;> simp
    have h2 : (((Finset.univ : Finset (Fin w.length)).map (Fin.succEmb _))).powerset
        = (Finset.univ : Finset (Finset (Fin w.length))).map
          (Finset.mapEmbedding (Fin.succEmb _)).toEmbedding := by
      ext x
      simp only [Finset.mem_powerset, Finset.mem_map, Finset.mem_univ, true_and]
      rw [Finset.subset_map_iff]
      constructor
      · rintro ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨u, by simp, rfl⟩
    have h3 : ∀ G : Finset (Fin (w.length + 1)) → ℝ, ∑ P, G P
        = ∑ P : Finset (Fin w.length), G (P.map (Fin.succEmb _))
          + ∑ P : Finset (Fin w.length), G (insert 0 (P.map (Fin.succEmb _))) := by
      intro G
      rw [h1, Finset.sum_powerset_insert (by simp), h2, Finset.sum_map, Finset.sum_map]
      rfl
    refine Eq.trans ?_ (h3 (fun P => F (subwordAt (a :: w) P))).symm
    simp only [SS, ih]
    congr 1
    · refine Finset.sum_congr rfl fun P _ => ?_
      exact congrArg F (subwordAt_map a w P).symm
    · refine Finset.sum_congr rfl fun P _ => ?_
      exact congrArg F (subwordAt_insert a w P).symm

lemma occ_eq (w u : List Bool) : (occ w u : ℝ) = SS w (fun v => if v = u then 1 else 0) := by
  rw [SS_eq, occ, Finset.card_filter]; push_cast; rfl

lemma SS_mono {w : List Bool} {F G : List Bool → ℝ} (h : ∀ u, F u ≤ G u) : SS w F ≤ SS w G := by
  rw [SS_eq, SS_eq]; exact Finset.sum_le_sum fun _ _ => h _

lemma SS_mul (w : List Bool) (F : List Bool → ℝ) (c : ℝ) :
    SS w (fun u => F u * c) = SS w F * c := by
  rw [SS_eq, SS_eq, Finset.sum_mul]

lemma SS_append (w w' : List Bool) (F : List Bool → ℝ) :
    SS (w ++ w') F = SS w (fun u => SS w' (fun v => F (u ++ v))) := by
  induction w generalizing F with
  | nil => simp [SS]
  | cons a w ih => simp [SS, ih]

lemma occ_append (w w' u u' : List Bool) : occ w u * occ w' u' ≤ occ (w ++ w') (u ++ u') := by
  have : (occ w u : ℝ) * occ w' u' ≤ occ (w ++ w') (u ++ u') := by
    rw [occ_eq, occ_eq, occ_eq, SS_append, ← SS_mul]
    refine SS_mono fun v => ?_
    split_ifs with h
    · subst h; rw [one_mul]
      refine SS_mono fun v' => ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · subst h1; exact absurd rfl h2
      · norm_num
      · exact le_rfl
    · rw [zero_mul, SS_eq]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  exact_mod_cast this

lemma occ_le (w u : List Bool) : occ w u ≤ 2 ^ w.length := by
  refine (Finset.card_le_univ _).trans ?_
  simp

lemma bdd_occ (w : List Bool) : BddAbove (Set.range (occ w)) :=
  ⟨2 ^ w.length, by rintro _ ⟨u, rfl⟩; exact occ_le w u⟩

lemma occ_le_max (w u : List Bool) : occ w u ≤ maxocc w := le_ciSup (bdd_occ w) u

lemma maxocc_le (w : List Bool) : maxocc w ≤ 2 ^ w.length := ciSup_le (occ_le w)

lemma exists_max (w : List Bool) : ∃ u, occ w u = maxocc w :=
  Nat.sSup_mem (Set.range_nonempty _) (bdd_occ w)

lemma one_le_maxocc (w : List Bool) : 1 ≤ maxocc w := by
  refine le_trans ?_ (occ_le_max w [])
  refine Finset.card_pos.mpr ⟨∅, ?_⟩
  simp [subwordAt]

lemma maxocc_append (w w' : List Bool) : maxocc w * maxocc w' ≤ maxocc (w ++ w') := by
  obtain ⟨u, hu⟩ := exists_max w
  obtain ⟨u', hu'⟩ := exists_max w'
  rw [← hu, ← hu']
  exact (occ_append w w' u u').trans (occ_le_max _ _)

/-! ### Words of given length -/

/-- All binary words of length `l`. -/
def W : ℕ → Finset (List Bool)
  | 0 => {[]}
  | l + 1 => (W l).image (List.cons true) ∪ (W l).image (List.cons false)

lemma mem_W (u : List Bool) : u ∈ W u.length := by
  induction u with
  | nil => simp [W]
  | cons a u ih => cases a <;> simp [W, ih]

lemma sum_W (l : ℕ) (F : List Bool → ℝ) :
    ∑ u ∈ W (l + 1), F u = ∑ u ∈ W l, (F (true :: u) + F (false :: u)) := by
  rw [W, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_add_distrib]
  · intro a _ b _ h; simpa using h
  · intro a _ b _ h; simpa using h
  · rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, hb⟩ := hy
    simp at hb

lemma len_subwordAt (w : List Bool) (P : Finset (Fin w.length)) :
    (subwordAt w P).length ≤ w.length := by
  unfold subwordAt
  rw [List.length_map, Finset.length_sort]
  simpa using Finset.card_le_univ P

lemma SS_le (w : List Bool) (F : List Bool → ℝ) (hF : ∀ u, 0 ≤ F u) :
    SS w F ≤ maxocc w * ∑ l ∈ range (w.length + 1), ∑ u ∈ W l, F u := by
  classical
  set U : Finset (List Bool) := (range (w.length + 1)).biUnion W with hU
  have h1 : SS w F = ∑ u ∈ U, (occ w u : ℝ) * F u := by
    rw [SS_eq, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := U)
      (g := fun P => subwordAt w P)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => F u)]
      · rw [Finset.sum_const, nsmul_eq_mul, occ]
      · intro P hP; rw [(Finset.mem_filter.mp hP).2]
    · intro P _
      rw [hU, Finset.mem_biUnion]
      exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (len_subwordAt w P)), mem_W _⟩
  rw [h1]
  have h2 : ∑ u ∈ U, F u ≤ ∑ l ∈ range (w.length + 1), ∑ u ∈ W l, F u := by
    have hd : ∀ l, ∀ u ∈ W l, u.length = l := by
      intro l; induction l with
      | zero => intro u hu; simpa [W] using hu
      | succ l ih =>
        intro u hu
        simp only [W, Finset.mem_union, Finset.mem_image] at hu
        rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ih v hv]
    rw [hU, Finset.sum_biUnion]
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    exact hab ((hd a u hu).symm.trans (hd b u hu'))
  calc ∑ u ∈ U, (occ w u : ℝ) * F u ≤ ∑ u ∈ U, (maxocc w : ℝ) * F u :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast occ_le_max w u) (hF u)
    _ = maxocc w * ∑ u ∈ U, F u := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### The random subword: keep every letter with probability 1/3 -/

/-- Expectation of `F` at the random subword of `w` that keeps each letter independently with
probability `1/3`. -/
noncomputable def E : List Bool → (List Bool → ℝ) → ℝ
  | [], F => F []
  | a :: w, F => 2 / 3 * E w F + 1 / 3 * E w (fun u => F (a :: u))

lemma SS_E (w : List Bool) (F : List Bool → ℝ) :
    SS w (fun u => (1 / 2 : ℝ) ^ u.length * F u) = (3 / 2) ^ w.length * E w F := by
  induction w generalizing F with
  | nil => simp [SS, E]
  | cons a w ih =>
    have : (fun u : List Bool => (1 / 2 : ℝ) ^ (a :: u).length * F (a :: u))
        = fun u => ((1 / 2 : ℝ) ^ u.length * F (a :: u)) * (1 / 2) := by
      funext u; rw [List.length_cons, pow_succ]; ring
    simp only [SS, E]
    rw [this, SS_mul, ih, ih, List.length_cons, pow_succ]; ring

lemma E_exp (w : List Bool) (h : List Bool → ℝ) :
    Real.exp (E w h) ≤ E w (fun u => Real.exp (h u)) := by
  induction w generalizing h with
  | nil => simp [E]
  | cons a w ih =>
    simp only [E]
    have := convexOn_exp.2 (Set.mem_univ (E w h)) (Set.mem_univ (E w (fun u => h (a :: u))))
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    simp only [smul_eq_mul] at this
    linarith [ih h, ih (fun u => h (a :: u))]

/-- The basic lower bound: test functions `exp h`. -/
lemma core (w : List Bool) (h : List Bool → ℝ) (C : ℝ)
    (hC : ∀ l ≤ w.length, ∑ u ∈ W l, Real.exp (h u) ≤ 2 ^ l * Real.exp C) :
    w.length * Real.log (3 / 2) - Real.log (w.length + 1) + E w h - C
      ≤ Real.log (maxocc w) := by
  have hd : ∀ l, ∀ u ∈ W l, u.length = l := by
    intro l; induction l with
    | zero => intro u hu; simpa [W] using hu
    | succ l ih =>
      intro u hu
      simp only [W, Finset.mem_union, Finset.mem_image] at hu
      rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ih v hv]
  have h1 := SS_le w (fun u => (1 / 2 : ℝ) ^ u.length * Real.exp (h u)) (fun u => by positivity)
  rw [SS_E] at h1
  have h2 : ∑ l ∈ range (w.length + 1), ∑ u ∈ W l, (1 / 2 : ℝ) ^ u.length * Real.exp (h u)
      ≤ (w.length + 1) * Real.exp C := by
    calc _ ≤ ∑ l ∈ range (w.length + 1), Real.exp C := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [Finset.sum_congr rfl (g := fun u => (1 / 2 : ℝ) ^ l * Real.exp (h u))
            (fun u hu => by rw [hd l u hu]), ← Finset.mul_sum]
          calc _ ≤ (1 / 2 : ℝ) ^ l * (2 ^ l * Real.exp C) :=
                mul_le_mul_of_nonneg_left (hC l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
                  (by positivity)
            _ = Real.exp C := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ = _ := by simp
  have hM : (0 : ℝ) < maxocc w := by exact_mod_cast one_le_maxocc w
  have h3 : (3 / 2 : ℝ) ^ w.length * Real.exp (E w h)
      ≤ maxocc w * ((w.length + 1) * Real.exp C) :=
    (mul_le_mul_of_nonneg_left (E_exp w h) (by positivity)).trans
      (h1.trans (mul_le_mul_of_nonneg_left h2 hM.le))
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp] at h4
  linarith

lemma E_add (w : List Bool) (F G : List Bool → ℝ) :
    E w (fun u => F u + G u) = E w F + E w G := by
  induction w generalizing F G with
  | nil => simp [E]
  | cons a w ih => simp only [E]; rw [ih, ih]; ring

lemma E_mul (w : List Bool) (F : List Bool → ℝ) (c : ℝ) :
    E w (fun u => c * F u) = c * E w F := by
  induction w generalizing F with
  | nil => simp [E]
  | cons a w ih => simp only [E]; rw [ih, ih]; ring

lemma E_const (w : List Bool) (c : ℝ) : E w (fun _ => c) = c := by
  induction w with
  | nil => simp [E]
  | cons a w ih => simp only [E]; rw [ih]; ring

lemma E_sum (w : List Bool) (m : ℕ) (F : ℕ → List Bool → ℝ) :
    E w (fun u => ∑ i ∈ range m, F i u) = ∑ i ∈ range m, E w (F i) := by
  induction m with
  | zero => simp [E_const]
  | succ m ih => simp only [Finset.sum_range_succ]; rw [E_add, ih]

/-! ### Spins -/

/-- The sign of a letter. -/
noncomputable def s (a : Bool) : ℝ := if a then 1 else -1

/-- The sign of the `i`-th letter (from 0), and `0` beyond the end of the word. -/
noncomputable def sp : List Bool → ℕ → ℝ
  | [], _ => 0
  | a :: _, 0 => s a
  | _ :: u, i + 1 => sp u i

lemma sp_cases (u : List Bool) (i : ℕ) :
    (i < u.length ∧ (sp u i = 1 ∨ sp u i = -1)) ∨ (u.length ≤ i ∧ sp u i = 0) := by
  induction u generalizing i with
  | nil => right; simp [sp]
  | cons a u ih =>
    cases i with
    | zero => left; cases a <;> simp [sp, s]
    | succ i => simpa [sp] using ih i

lemma sp_abs (u : List Bool) (i : ℕ) : |sp u i| ≤ 1 := by
  rcases sp_cases u i with ⟨_, h | h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num

lemma sp_big {u : List Bool} {i : ℕ} (h : u.length ≤ i) : sp u i = 0 := by
  rcases sp_cases u i with ⟨h', _⟩ | ⟨_, h⟩
  · omega
  · exact h

lemma sp_sq {u : List Bool} {i : ℕ} (h : i < u.length) : sp u i * sp u i = 1 := by
  rcases sp_cases u i with ⟨_, h | h⟩ | ⟨h', _⟩
  · rw [h]; norm_num
  · rw [h]; norm_num
  · omega

lemma sp_eq_get (u : List Bool) (i : ℕ) : sp u i = (u[i]?).elim 0 s := by
  induction u generalizing i with
  | nil => simp [sp]
  | cons a u ih => cases i <;> simp [sp, ih]

/-- `β x i` is the binomial probability `P(Bin(x,1/3) = i)`, by Pascal's recursion. -/
noncomputable def β : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | x + 1, 0 => 2 / 3 * β x 0
  | x + 1, i + 1 => 2 / 3 * β x (i + 1) + 1 / 3 * β x i

lemma mean_sp (w : List Bool) (i m : ℕ) (hm : w.length ≤ m) :
    E w (fun u => sp u i) = ∑ x ∈ range m, β x i / 3 * sp w x := by
  induction w generalizing i m with
  | nil => simp [E, sp]
  | cons a w ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
    have hm' : w.length ≤ m := by simpa using hm
    rw [Finset.sum_range_succ']
    simp only [E]
    rw [ih i m hm']
    cases i with
    | zero =>
      simp only [sp, E_const, β, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    | succ i =>
      simp only [sp, β]
      rw [ih i m hm', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, zero_div,
        zero_mul, add_zero]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Sum of `u_j u_{j+r+1}`. -/
noncomputable def T (r : ℕ) : List Bool → ℝ
  | [] => 0
  | a :: u => T r u + s a * sp u r

/-- The correlation sum `∑_y w_y w_{y+t}`. -/
noncomputable def cor (w : List Bool) (t : ℕ) : ℝ := ∑ y ∈ range w.length, sp w y * sp w (y + t)

lemma mean_T (w : List Bool) (r m : ℕ) (hm : w.length ≤ m) :
    E w (T r) = 1 / 9 * ∑ x ∈ range m, β x r * cor w (x + 1) := by
  induction w with
  | nil => simp [E, T, cor]
  | cons a w ih =>
    have hm' : w.length ≤ m := by simp at hm; omega
    have h1 : E w (fun u => T r (a :: u)) = E w (T r) + s a * E w (fun u => sp u r) := by
      simp only [T]; rw [E_add, E_mul]
    have h2 : ∀ x, cor (a :: w) (x + 1) = cor w (x + 1) + s a * sp w x := by
      intro x
      simp only [cor, List.length_cons, Finset.sum_range_succ']
      simp only [sp, ← add_assoc]
      congr 1
      · refine Finset.sum_congr rfl fun y _ => ?_
        have : (y + 1).add x = y + x + 1 := by change y + 1 + x = _; omega
        rw [this]
      · rw [show Nat.add 0 x = x from Nat.zero_add x]
    simp only [E]
    rw [h1, ih hm', mean_sp w r m hm']
    simp only [h2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have : ∀ x, β x r * (s a * sp w x) = s a * (β x r * sp w x) := fun x => by ring
    simp only [this, ← Finset.mul_sum, div_mul_eq_mul_div, ← Finset.sum_div]
    ring

/-! ### Exponential moments under the uniform measure -/

lemma pair_exp (z y : ℝ) (hy : y ^ 2 ≤ z) :
    Real.exp y + Real.exp (-y) ≤ 2 * Real.exp (z / 2) := by
  have h := Real.cosh_le_exp_half_sq y
  rw [Real.cosh_eq] at h
  have : Real.exp (y ^ 2 / 2) ≤ Real.exp (z / 2) := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma mgf_T (r l : ℕ) (ε : ℝ) :
    ∑ u ∈ W l, Real.exp (ε * T r u) ≤ 2 ^ l * Real.exp (l * (ε ^ 2 / 2)) := by
  induction l with
  | zero => simp [W, T]
  | succ l ih =>
    rw [sum_W]
    calc _ ≤ ∑ u ∈ W l, Real.exp (ε * T r u) * (2 * Real.exp (ε ^ 2 / 2)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have h := pair_exp (ε ^ 2) (ε * sp u r) (by
            rw [mul_pow]
            have := sp_abs u r
            have h2 : sp u r ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (sp u r)]
            nlinarith [sq_nonneg ε])
          have e1 : Real.exp (ε * T r (true :: u))
              = Real.exp (ε * T r u) * Real.exp (ε * sp u r) := by
            rw [← Real.exp_add]; congr 1; simp [T, s]; ring
          have e2 : Real.exp (ε * T r (false :: u))
              = Real.exp (ε * T r u) * Real.exp (-(ε * sp u r)) := by
            rw [← Real.exp_add]; congr 1; simp [T, s]; ring
          rw [e1, e2, ← mul_add]
          exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = (∑ u ∈ W l, Real.exp (ε * T r u)) * (2 * Real.exp (ε ^ 2 / 2)) := by
          rw [Finset.sum_mul]
      _ ≤ (2 ^ l * Real.exp (l * (ε ^ 2 / 2))) * (2 * Real.exp (ε ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by
          push_cast
          rw [add_mul, one_mul, Real.exp_add, pow_succ]; ring

lemma mgf_B (l m : ℕ) (b : ℕ → ℝ) :
    ∑ u ∈ W l, Real.exp (∑ i ∈ range m, b i * sp u i)
      ≤ 2 ^ l * Real.exp ((∑ i ∈ range m, b i ^ 2) / 2) := by
  induction l generalizing m b with
  | zero =>
    simp only [W, Finset.sum_singleton, sp, mul_zero, Finset.sum_const_zero, Real.exp_zero,
      pow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  | succ l ih =>
    rw [sum_W]
    cases m with
    | zero =>
      have := ih 0 b
      simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero, zero_div, mul_one] at this ⊢
      rw [Finset.sum_add_distrib, pow_succ]; linarith
    | succ m =>
      simp only [Finset.sum_range_succ', sp]
      have h := pair_exp (b 0 ^ 2) (b 0) le_rfl
      calc _ = (∑ u ∈ W l, Real.exp (∑ i ∈ range m, b (i + 1) * sp u i))
              * (Real.exp (b 0) + Real.exp (-b 0)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Real.exp_add, Real.exp_add]; simp [s]; ring
        _ ≤ (2 ^ l * Real.exp ((∑ i ∈ range m, b (i + 1) ^ 2) / 2))
              * (2 * Real.exp (b 0 ^ 2 / 2)) :=
            mul_le_mul (ih m _) h (by positivity) (by positivity)
        _ = _ := by rw [add_div, Real.exp_add, pow_succ]; ring

/-- Case A: a pair statistic gives a gain. -/
lemma caseA (w : List Bool) (r : ℕ) (ε : ℝ) :
    w.length * Real.log (3 / 2) - Real.log (w.length + 1) + ε * E w (T r)
      - w.length * (ε ^ 2 / 2) ≤ Real.log (maxocc w) := by
  have := core w (fun u => ε * T r u) (w.length * (ε ^ 2 / 2)) (by
    intro l hl
    refine (mgf_T r l ε).trans ?_
    have : (l : ℝ) ≤ w.length := by exact_mod_cast hl
    gcongr)
  rwa [E_mul] at this

/-- Case B: block means give a gain. -/
lemma caseB (v : List Bool) (K : ℕ) (hK : v.length = K) :
    K * Real.log (3 / 2) - Real.log (K + 1)
      + (∑ i ∈ range K, (∑ x ∈ range K, β x i / 3 * sp v x) ^ 2) / 2
      ≤ Real.log (maxocc v) := by
  set b : ℕ → ℝ := fun i => ∑ x ∈ range K, β x i / 3 * sp v x with hb
  have h := core v (fun u => ∑ i ∈ range K, b i * sp u i) ((∑ i ∈ range K, b i ^ 2) / 2)
    (fun l _ => mgf_B l K b)
  rw [E_sum] at h
  have h2 : ∑ i ∈ range K, E v (fun u => b i * sp u i) = ∑ i ∈ range K, b i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [E_mul, mean_sp v i K hK.le]; ring
  rw [h2, hK] at h
  linarith
