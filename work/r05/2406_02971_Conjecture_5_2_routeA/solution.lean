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

/-! ### The binomial weights -/

lemma β_nonneg (x i : ℕ) : 0 ≤ β x i := by
  induction x generalizing i with
  | zero => cases i <;> simp [β]
  | succ x ih =>
    cases i with
    | zero => simp only [β]; linarith [ih 0]
    | succ i => simp only [β]; linarith [ih i, ih (i + 1)]

lemma β_big {x i : ℕ} (h : x < i) : β x i = 0 := by
  induction x generalizing i with
  | zero => obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩; simp [β]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [β]; rw [ih (by omega), ih (by omega)]; ring

lemma β_step (x m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m + 1), β (x + 1) i * f i
      = 2 / 3 * ∑ i ∈ range (m + 1), β x i * f i + 1 / 3 * ∑ i ∈ range m, β x i * f (i + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => β x i * f i)]
  simp only [β, mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ i, 2 / 3 * β x (i + 1) * f (i + 1) = 2 / 3 * (β x (i + 1) * f (i + 1)) :=
    fun i => by ring
  have h2 : ∀ i, 1 / 3 * β x i * f (i + 1) = 1 / 3 * (β x i * f (i + 1)) := fun i => by ring
  simp only [h1, h2]; ring

lemma β_gen (x m : ℕ) (hm : x < m) (z : ℝ) :
    ∑ i ∈ range m, β x i * z ^ i = ((2 + z) / 3) ^ x := by
  induction x generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp [β]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [β_step, ih _ (by omega)]
    have : ∀ i, β x i * z ^ (i + 1) = z * (β x i * z ^ i) := fun i => by ring
    simp only [this]
    rw [← Finset.mul_sum, ih _ (by omega), pow_succ]; ring

lemma β_sum (x m : ℕ) (hm : x < m) : ∑ i ∈ range m, β x i = 1 := by
  have := β_gen x m hm 1
  simp only [one_pow, mul_one] at this
  rw [this]; norm_num

lemma β_le_one (x i : ℕ) : β x i ≤ 1 := by
  rw [← β_sum x (x + i + 1) (by omega)]
  exact Finset.single_le_sum (f := fun i => β x i) (fun j _ => β_nonneg x j)
    (Finset.mem_range.mpr (by omega))

lemma β_mean (x m : ℕ) (hm : x < m) : ∑ i ∈ range m, β x i * (i : ℝ) = x / 3 := by
  induction x generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp [β]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [β_step x k (fun i => (i : ℝ)), ih _ (by omega)]
    push_cast
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    rw [ih _ (by omega), β_sum _ _ (by omega)]; ring

lemma β_second (x m : ℕ) (hm : x < m) :
    ∑ i ∈ range m, β x i * (i : ℝ) ^ 2 = x ^ 2 / 9 + 2 * x / 9 := by
  induction x generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp [β]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [β_step x k (fun i => (i : ℝ) ^ 2), ih _ (by omega)]
    have : ∀ i : ℕ, β x i * ((i + 1 : ℕ) : ℝ) ^ 2
        = β x i * (i : ℝ) ^ 2 + 2 * (β x i * (i : ℝ)) + β x i := fun i => by push_cast; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih _ (by omega), β_sum _ _ (by omega), β_mean _ _ (by omega)]; push_cast; ring

lemma β_var (x m : ℕ) (hm : x < m) :
    ∑ i ∈ range m, (β x i * ((i : ℝ) - (x : ℝ) / 3) ^ 2 : ℝ) = 2 * (x : ℝ) / 9 := by
  have h : ∀ i : ℕ, (β x i * ((i : ℝ) - (x : ℝ) / 3) ^ 2 : ℝ)
      = β x i * (i : ℝ) ^ 2 + (-(2 * (x : ℝ) / 3)) * (β x i * (i : ℝ))
        + ((x : ℝ) ^ 2 / 9) * β x i := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, β_second _ _ hm, β_mean _ _ hm, β_sum _ _ hm]
  ring

lemma collision (x m M : ℕ) (hm : x < m) (hM : 0 < M) (hx : x ≤ M ^ 2) :
    1 / (4 * ((M : ℝ) + 1)) ≤ ∑ i ∈ range m, β x i ^ 2 := by
  classical
  set I := (range m).filter (fun i : ℕ => |(i : ℝ) - x / 3| ≤ M) with hI
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiv1 : ((x / 3 : ℕ) : ℝ) ≤ x / 3 := by
    have : 3 * (x / 3) ≤ x := by omega
    have : (3 : ℝ) * ((x / 3 : ℕ) : ℝ) ≤ x := by exact_mod_cast this
    linarith
  have hdiv2 : (x : ℝ) / 3 < ((x / 3 : ℕ) : ℝ) + 1 := by
    have : x < 3 * (x / 3) + 3 := by omega
    have : (x : ℝ) < 3 * ((x / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast this
    linarith
  have hcard : (I.card : ℝ) ≤ 2 * M + 2 := by
    have h1 : I ⊆ Finset.Icc (x / 3 - M) (x / 3 + M + 1) := by
      intro i hi
      have hi := (Finset.mem_filter.mp hi).2
      rw [abs_le] at hi
      rw [Finset.mem_Icc]
      constructor
      · have : ((x / 3 : ℕ) : ℝ) ≤ i + M := by linarith
        have : x / 3 ≤ i + M := by exact_mod_cast this
        omega
      · have : (i : ℝ) < ((x / 3 : ℕ) : ℝ) + 1 + M := by linarith
        have : i < x / 3 + 1 + M := by exact_mod_cast this
        omega
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    have : I.card ≤ 2 * M + 2 := by omega
    exact_mod_cast this
  have hmass : (7 / 9 : ℝ) ≤ ∑ i ∈ I, β x i := by
    have h1 := β_sum x m hm
    rw [← Finset.sum_filter_add_sum_filter_not (range m) (fun i : ℕ => |(i : ℝ) - x / 3| ≤ M)] at h1
    have h2 : (M : ℝ) ^ 2 * ∑ i ∈ (range m).filter (fun i : ℕ => ¬ |(i : ℝ) - x / 3| ≤ M), β x i
        ≤ 2 * x / 9 := by
      rw [← β_var x m hm, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (g := fun i : ℕ => β x i * ((i : ℝ) - x / 3) ^ 2)
        fun i hi => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => mul_nonneg (β_nonneg _ _) (sq_nonneg _))
      have hi := not_le.mp (Finset.mem_filter.mp hi).2
      have : (M : ℝ) ^ 2 ≤ ((i : ℝ) - x / 3) ^ 2 := by
        rw [← sq_abs ((i : ℝ) - x / 3)]; gcongr
      nlinarith [β_nonneg x i]
    have h3 : (x : ℝ) ≤ M ^ 2 := by exact_mod_cast hx
    have h4 : ∑ i ∈ (range m).filter (fun i : ℕ => ¬ |(i : ℝ) - x / 3| ≤ M), β x i ≤ 2 / 9 := by
      refine le_of_mul_le_mul_left (h2.trans ?_) (pow_pos hMr 2)
      linarith
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => β x i)
  have hsub : ∑ i ∈ I, β x i ^ 2 ≤ ∑ i ∈ range m, β x i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => sq_nonneg _
  have hnn : 0 ≤ ∑ i ∈ I, β x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h5 : (49 / 81 : ℝ) ≤ (2 * M + 2) * ∑ i ∈ I, β x i ^ 2 := by
    calc (49 / 81 : ℝ) ≤ (∑ i ∈ I, β x i) ^ 2 := by nlinarith
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hnn
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma growth : ∃ K : ℕ, 0 < K ∧
    18 * (Real.log (K + 1) + 1) ≤ ∑ x ∈ range K, ∑ i ∈ range K, β x i ^ 2 := by
  refine ⟨4096 ^ 2, by norm_num, ?_⟩
  have h1 : ∀ x ∈ range (4096 ^ 2), 1 / (4 * (((4096 : ℕ) : ℝ) + 1))
      ≤ ∑ i ∈ range (4096 ^ 2), β x i ^ 2 := fun x hx =>
    collision x _ 4096 (Finset.mem_range.mp hx) (by norm_num) (Finset.mem_range.mp hx).le
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : Real.log (((4096 ^ 2 : ℕ) : ℝ) + 1) ≤ 25 := by
    calc _ ≤ Real.log (2 ^ 25) := Real.log_le_log (by positivity) (by norm_num)
      _ = 25 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 25 := by linarith [Real.log_two_lt_d9]
  refine le_trans (by linarith : _ ≤ (18 * (25 + 1) : ℝ)) ?_
  norm_num

/-! ### Injectivity of binomial thinning, and compactness -/

lemma β_tsum (x : ℕ) (z : ℝ) : HasSum (fun r => β x r * z ^ r) (((2 + z) / 3) ^ x) := by
  rw [← β_gen x (x + 1) (Nat.lt_succ_self x) z]
  refine hasSum_sum_of_ne_finset_zero fun r hr => ?_
  rw [β_big (by simpa using hr), zero_mul]

lemma β_summable (r : ℕ) : Summable (fun x => β x r) := by
  have h : Summable (fun x : ℕ => (2 : ℝ) ^ r * (5 / 6 : ℝ) ^ x) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun x => β_nonneg x r) (fun x => ?_) h
  have h1 := (β_tsum x (1 / 2)).summable.le_tsum r
    (fun j _ => mul_nonneg (β_nonneg x j) (by positivity))
  rw [(β_tsum x (1 / 2)).tsum_eq] at h1
  have h2 : (2 : ℝ) ^ r * (1 / 2) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc β x r = 2 ^ r * (β x r * (1 / 2) ^ r) := by rw [mul_left_comm, h2, mul_one]
    _ ≤ 2 ^ r * ((2 + 1 / 2) / 3) ^ x := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by norm_num

lemma thin_inj (C : ℕ → ℝ) (hC : ∀ x, |C x| ≤ 1) (h0 : ∀ r, ∑' x, β x r * C x = 0) :
    ∀ x, C x = 0 := by
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ C with hp
  have hterm : ∀ (n : ℕ) (t : ℝ), p n (fun _ => t) = C n * t ^ n := by
    intro n t
    rw [hp, FormalMultilinearSeries.ofScalars_apply_eq]; simp
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have := p.le_radius_of_bound (r := 1) 1 (fun n => by
      rw [NNReal.coe_one, one_pow, mul_one, hp]
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact hC n)
    simpa using this
  have hball : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hrad)).mono one_pos hrad
  have hsum : ∀ t : ℝ, p.sum t = ∑' n, C n * t ^ n := by
    intro t; unfold FormalMultilinearSeries.sum
    exact tsum_congr fun n => hterm n t
  have hzero : ∀ z : ℝ, 0 < z → z < 1 → p.sum ((2 + z) / 3) = 0 := by
    intro z hz0 hz1
    rw [hsum]
    have hg : Summable (fun q : ℕ × ℕ => β q.1 q.2 * z ^ q.2) := by
      rw [summable_prod_of_nonneg (fun q => mul_nonneg (β_nonneg _ _) (by positivity))]
      refine ⟨fun x => (β_tsum x z).summable, ?_⟩
      simp only [(β_tsum _ z).tsum_eq]
      exact summable_geometric_of_lt_one (by positivity) (by linarith)
    have hf : Summable (Function.uncurry (fun x r : ℕ => C x * (β x r * z ^ r))) := by
      refine Summable.of_norm_bounded hg fun q => ?_
      simp only [Function.uncurry]
      have : 0 ≤ β q.1 q.2 * z ^ q.2 := mul_nonneg (β_nonneg _ _) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this]
      nlinarith [hC q.1]
    calc ∑' x, C x * ((2 + z) / 3) ^ x = ∑' x, ∑' r, C x * (β x r * z ^ r) :=
          tsum_congr fun x => by rw [tsum_mul_left, (β_tsum x z).tsum_eq]
      _ = ∑' r, ∑' x, C x * (β x r * z ^ r) := hf.tsum_comm.symm
      _ = ∑' r : ℕ, (0 : ℝ) := tsum_congr fun r => by
          have : ∀ x, C x * (β x r * z ^ r) = (β x r * C x) * z ^ r := fun x => by ring
          simp only [this]; rw [tsum_mul_right, h0, zero_mul]
      _ = 0 := tsum_zero
  have han : AnalyticOnNhd ℝ p.sum (Metric.eball 0 1) := hball.analyticOnNhd
  have hb : Metric.eball (0 : ℝ) 1 = Metric.ball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  rw [hb] at han
  have hev : p.sum =ᶠ[𝓝 (3 / 4 : ℝ)] 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (2 / 3 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)] with t ht
    have := hzero (3 * t - 2) (by linarith [ht.1]) (by linarith [ht.2])
    rw [show (2 + (3 * t - 2)) / 3 = t by ring] at this
    exact this
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℝ) 1).isPreconnected
    (by rw [Metric.mem_ball, Real.dist_eq]; norm_num [abs_of_pos]) hev
  have hev0 : p.sum =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht using hall ht
  have hp0 : p = 0 := hball.hasFPowerSeriesAt.eq_zero_of_eventually hev0
  intro x
  have := hterm x 1
  rw [hp0] at this
  simpa using this.symm

lemma compact_inv (K : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ C : ℕ → ℝ, (∀ x, |C x| ≤ 1) → (∃ x < K, η ≤ |C x|) →
      ∃ r, δ ≤ |∑' x, β x r * C x| := by
  set cl : ℝ → ℝ := fun t => max (-1) (min t 1) with hcl
  have hcl1 : ∀ t, |cl t| ≤ 1 := by
    intro t; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcl2 : ∀ t, |t| ≤ 1 → cl t = t := by
    intro t ht; rw [abs_le] at ht
    simp only [hcl]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hclc : Continuous cl := by fun_prop
  set g : ℕ → (ℕ → ℝ) → ℝ := fun r C => ∑' x, β x r * cl (C x) with hg
  have hgc : ∀ r, Continuous (g r) := by
    intro r
    refine continuous_tsum (u := fun x => β x r) (fun x => ?_) (β_summable r) (fun x C => ?_)
    · exact continuous_const.mul (hclc.comp (continuous_apply x))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (β_nonneg x r)]
      nlinarith [hcl1 (C x), β_nonneg x r]
  set X : Set (ℕ → ℝ) := Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1) with hX
  have hXc : IsCompact X := isCompact_univ_pi fun _ => isCompact_Icc
  set Y : Set (ℕ → ℝ) := ⋃ x ∈ Set.Iio K, {C | η ≤ |C x|} with hY
  have hYc : IsClosed Y := by
    refine (Set.finite_Iio K).isClosed_biUnion fun x _ => ?_
    exact isClosed_le continuous_const (continuous_apply x).abs
  set U : ℕ → Set (ℕ → ℝ) := fun m => ⋃ r, {C | 1 / ((m : ℝ) + 1) < |g r C|} with hU
  have hmem : ∀ C ∈ X, ∀ x, |C x| ≤ 1 := by
    intro C hC x
    have := hC x (Set.mem_univ x)
    exact abs_le.mpr this
  obtain ⟨m, hm⟩ := (hXc.inter_right hYc).elim_directed_cover U
    (fun m => isOpen_iUnion fun r => isOpen_lt continuous_const (hgc r).abs)
    (by
      rintro C ⟨hCX, hCY⟩
      simp only [hY, Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq] at hCY
      obtain ⟨x, _, hx⟩ := hCY
      have hC1 := hmem C hCX
      by_contra hcon
      simp only [hU, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
      have h0 : ∀ r, ∑' x, β x r * C x = 0 := by
        intro r
        have h1 : g r C = 0 := by
          by_contra hne
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
          exact absurd (hcon m r) (not_le.mpr hm)
        rw [← h1]
        exact tsum_congr fun x => by rw [hcl2 _ (hC1 x)]
      have := thin_inj C hC1 h0 x
      rw [this, abs_zero] at hx
      linarith)
    (by
      refine directed_of_isDirected_le ?_
      intro a b hab
      refine Set.iUnion_mono fun r C hC => ?_
      simp only [Set.mem_ofPred_eq] at hC ⊢
      refine lt_of_le_of_lt ?_ hC
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      gcongr)
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun C hC ⟨x, hxK, hx⟩ => ?_⟩
  have : C ∈ X ∩ Y := by
    refine ⟨fun x _ => abs_le.mp (hC x), ?_⟩
    simp only [hY, Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq]
    exact ⟨x, hxK, hx⟩
  have := hm this
  simp only [hU, Set.mem_iUnion, Set.mem_ofPred_eq] at this
  obtain ⟨r, hr⟩ := this
  refine ⟨r, hr.le.trans (le_of_eq ?_)⟩
  congr 1
  exact tsum_congr fun x => by rw [hcl2 _ (hC x)]

/-! ### Windows -/

/-- `log (maxocc w)`. -/
noncomputable def Φ (w : List Bool) : ℝ := Real.log (maxocc w)

lemma Φ_nonneg (w : List Bool) : 0 ≤ Φ w :=
  Real.log_nonneg (by exact_mod_cast one_le_maxocc w)

lemma Φ_append (w w' : List Bool) : Φ w + Φ w' ≤ Φ (w ++ w') := by
  have h1 : (0 : ℝ) < maxocc w := by exact_mod_cast one_le_maxocc w
  have h2 : (0 : ℝ) < maxocc w' := by exact_mod_cast one_le_maxocc w'
  unfold Φ
  rw [← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (by positivity) (by exact_mod_cast maxocc_append w w')

lemma Φ_take (w : List Bool) (j : ℕ) : Φ (w.take j) ≤ Φ w := by
  have := Φ_append (w.take j) (w.drop j)
  rw [List.take_append_drop] at this
  linarith [Φ_nonneg (w.drop j)]

lemma windows (w : List Bool) (K N : ℕ) :
    ∑ j ∈ range N, Φ ((w.drop j).take K) ≤ K * Φ w := by
  have h1 : ∀ j, Φ ((w.drop j).take K) ≤ Φ (w.take (j + K)) - Φ (w.take j) := by
    intro j
    have := Φ_append (w.take j) ((w.drop j).take K)
    rw [← List.take_add] at this
    linarith
  have h2 := Finset.sum_range_add (fun j => Φ (w.take j)) N K
  have h3 := Finset.sum_range_add (fun j => Φ (w.take j)) K N
  rw [add_comm K N, h2] at h3
  have h4 : ∑ j ∈ range K, Φ (w.take (N + j)) ≤ K * Φ w := by
    refine (Finset.sum_le_sum fun j _ => Φ_take w (N + j)).trans ?_
    simp
  have h5 : 0 ≤ ∑ j ∈ range K, Φ (w.take j) := Finset.sum_nonneg fun j _ => Φ_nonneg _
  have h6 := Finset.sum_le_sum fun j (_ : j ∈ range N) => h1 j
  rw [Finset.sum_sub_distrib] at h6
  simp only [add_comm K] at h3
  linarith

lemma sp_window (w : List Bool) (j K x : ℕ) (hx : x < K) :
    sp ((w.drop j).take K) x = sp w (j + x) := by
  rw [sp_eq_get, sp_eq_get, List.getElem?_take_of_lt hx, List.getElem?_drop]

lemma shift_sum (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (n N x : ℕ) (h : x + N ≤ n) :
    |∑ j ∈ range N, f (x + j)| ≤ |∑ i ∈ range n, f i| + (n - N : ℕ) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = x + N + d := ⟨n - (x + N), by omega⟩
  have e : ∑ i ∈ range (x + N + d), f i = ∑ i ∈ range x, f i + ∑ j ∈ range N, f (x + j)
      + ∑ j ∈ range d, f (x + N + j) := by
    rw [Finset.sum_range_add, Finset.sum_range_add]
  have b : ∀ (g : ℕ → ℝ) (k : ℕ), (∀ i, |g i| ≤ 1) → |∑ i ∈ range k, g i| ≤ k := by
    intro g k hg
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hg i).trans ?_)
    simp
  have b1 := b f x hf
  have b2 := b (fun j => f (x + N + j)) d (fun i => hf _)
  have : ((x + N + d - N : ℕ) : ℝ) = x + d := by
    rw [show x + N + d - N = x + d by omega]; push_cast; ring
  rw [this]
  have h3 : ∑ j ∈ range N, f (x + j) = ∑ i ∈ range (x + N + d), f i - ∑ i ∈ range x, f i
      - ∑ j ∈ range d, f (x + N + j) := by rw [e]; ring
  rw [h3]
  refine (abs_sub _ _).trans ?_
  have := abs_sub (∑ i ∈ range (x + N + d), f i) (∑ i ∈ range x, f i)
  linarith

lemma pair_window (w : List Bool) (K N : ℕ) (hN : N + K = w.length + 1) (D : ℝ)
    (hD : ∀ x, x + 1 < K → |cor w (x + 1)| ≤ D) (x y : ℕ) (hxy : x < y) (hy : y < K) :
    |∑ j ∈ range N, sp w (j + x) * sp w (j + y)| ≤ D + K := by
  obtain ⟨t, rfl⟩ : ∃ t, y = x + (t + 1) := ⟨y - x - 1, by omega⟩
  have h := shift_sum (fun i => sp w i * sp w (i + (t + 1))) (fun i => by
    rw [abs_mul]; exact mul_le_one₀ (sp_abs _ _) (abs_nonneg _) (sp_abs _ _))
    w.length N x (by omega)
  have h1 := hD t (by omega)
  have h2 : ((w.length - N : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : w.length - N ≤ K)
  have h3 : ∑ j ∈ range N, sp w (j + x) * sp w (j + (x + (t + 1)))
      = ∑ j ∈ range N, sp w (x + j) * sp w (x + j + (t + 1)) :=
    Finset.sum_congr rfl fun j _ => by
      rw [add_comm j x, show j + (x + (t + 1)) = x + j + (t + 1) by omega]
  rw [h3]
  unfold cor at h1
  linarith

lemma block_energy (w : List Bool) (K N : ℕ) (hN : N + K = w.length + 1) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ x, x + 1 < K → |cor w (x + 1)| ≤ D) :
    (N * ∑ x ∈ range K, ∑ i ∈ range K, β x i ^ 2 - K ^ 3 * (D + K)) / 9
      ≤ ∑ j ∈ range N, ∑ i ∈ range K, (∑ x ∈ range K, β x i / 3 * sp w (j + x)) ^ 2 := by
  have e1 : ∑ j ∈ range N, ∑ i ∈ range K, (∑ x ∈ range K, β x i / 3 * sp w (j + x)) ^ 2
      = ∑ i ∈ range K, ∑ x ∈ range K, ∑ y ∈ range K,
          β x i * β y i / 9 * ∑ j ∈ range N, sp w (j + x) * sp w (j + y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ i ∈ range K, ∀ x ∈ range K, ∀ y ∈ range K,
      (if x = y then N * β x i ^ 2 / 9 else 0) - (D + K) / 9
        ≤ β x i * β y i / 9 * ∑ j ∈ range N, sp w (j + x) * sp w (j + y) := by
    intro i _ x hx y hy
    have hx := Finset.mem_range.mp hx
    have hy := Finset.mem_range.mp hy
    split_ifs with hxy
    · subst hxy
      have : ∑ j ∈ range N, sp w (j + x) * sp w (j + x) = N := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
          (fun j hj => sp_sq (by have := Finset.mem_range.mp hj; omega))]
        simp
      rw [this]
      have : (0 : ℝ) ≤ K := by positivity
      nlinarith
    · have hP : |∑ j ∈ range N, sp w (j + x) * sp w (j + y)| ≤ D + K := by
        rcases Nat.lt_or_gt_of_ne hxy with h | h
        · exact pair_window w K N hN D hD x y h hy
        · have := pair_window w K N hN D hD y x h hx
          simpa only [mul_comm] using this
      have h1 : 0 ≤ β x i * β y i := mul_nonneg (β_nonneg _ _) (β_nonneg _ _)
      have h2 : β x i * β y i ≤ 1 := mul_le_one₀ (β_le_one _ _) (β_nonneg _ _) (β_le_one _ _)
      have h3 := (abs_le.mp hP).1
      have h4 : (0 : ℝ) ≤ D + K := by positivity
      nlinarith
  rw [e1]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun y hy => e2 i hi x hx y hy)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e3 : ∑ i ∈ range K, ∑ x ∈ range K, ∑ y ∈ range K,
      (if x = y then N * β x i ^ 2 / 9 else 0)
      = N / 9 * ∑ x ∈ range K, ∑ i ∈ range K, β x i ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos hx]; ring
  rw [e3]; ring

/-- Case B, assembled: all short correlations are small. -/
lemma caseB_total (w : List Bool) (K N : ℕ) (hN : N + K = w.length + 1)
    (hg : 18 * (Real.log (K + 1) + 1) ≤ ∑ x ∈ range K, ∑ i ∈ range K, β x i ^ 2)
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ x, x + 1 < K → |cor w (x + 1)| ≤ D) :
    N * (K * Real.log (3 / 2) + 1) - K ^ 3 * (D + K) / 18 ≤ K * Φ w := by
  refine le_trans ?_ (windows w K N)
  have h1 : ∀ j ∈ range N, K * Real.log (3 / 2) - Real.log (K + 1)
      + (∑ i ∈ range K, (∑ x ∈ range K, β x i / 3 * sp w (j + x)) ^ 2) / 2
      ≤ Φ ((w.drop j).take K) := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    have := caseB ((w.drop j).take K) K (by
      rw [List.length_take, List.length_drop]; omega)
    refine le_trans (le_of_eq ?_) this
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [sp_window _ _ _ _ (Finset.mem_range.mp hx)]
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := block_energy w K N hN D hD0 hD
  have h3 : (0 : ℝ) ≤ N := by positivity
  have h4 := mul_le_mul_of_nonneg_left hg h3
  linarith

/-! ### The uniform exponential gain -/

lemma cor_abs (w : List Bool) (t : ℕ) : |cor w t| ≤ w.length := by
  unfold cor
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ))
    fun i _ => ?_).trans (by simp))
  rw [abs_mul]; exact mul_le_one₀ (sp_abs _ _) (abs_nonneg _) (sp_abs _ _)

lemma cor_big (w : List Bool) (t : ℕ) (h : w.length ≤ t) : cor w t = 0 :=
  Finset.sum_eq_zero fun y _ => by rw [sp_big (i := y + t) (by omega), mul_zero]

lemma gain : ∃ γ > 0, ∃ A : ℝ, ∀ w : List Bool, 0 < w.length →
    w.length * (Real.log (3 / 2) + γ) - Real.log (w.length + 1) - A ≤ Φ w := by
  obtain ⟨K, hK, hg⟩ := growth
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨δ, hδ, hinv⟩ := compact_inv K (1 / K ^ 3) (by positivity)
  have hL : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set γ : ℝ := min (δ ^ 2 / 162) (1 / (2 * (K : ℝ))) with hγ
  have hγ1 : γ ≤ δ ^ 2 / 162 := min_le_left _ _
  have hγ2 : γ ≤ 1 / (2 * K) := min_le_right _ _
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  set A : ℝ := K * (Real.log (3 / 2) + 1) + K ^ 3 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨γ, hγ0, A, fun w hw => ?_⟩
  have hn : (0 : ℝ) < w.length := by exact_mod_cast hw
  have hlog : 0 ≤ Real.log (w.length + 1) := Real.log_nonneg (by linarith)
  by_cases hc : ∃ x < K, 1 / (K : ℝ) ^ 3 ≤ |cor w (x + 1) / w.length|
  · -- a non-negligible correlation
    obtain ⟨r, hr⟩ := hinv (fun x => cor w (x + 1) / w.length) (fun x => by
      rw [abs_div, abs_of_pos hn, div_le_one hn]; exact cor_abs _ _) hc
    have ht : ∑' x, β x r * (cor w (x + 1) / w.length) = 9 * E w (T r) / w.length := by
      rw [tsum_eq_sum (s := range w.length) (fun x hx => by
        rw [cor_big w (x + 1) (by simp at hx; omega)]; simp), mean_T w r w.length le_rfl,
        Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [ht, abs_div, abs_of_pos hn, le_div_iff₀ hn, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9)]
      at hr
    have key : w.length * Real.log (3 / 2) - Real.log (w.length + 1) + w.length * (δ ^ 2 / 162)
        ≤ Φ w := by
      rcases le_total 0 (E w (T r)) with hs | hs
      · rw [abs_of_nonneg hs] at hr
        have := caseA w r (δ / 9)
        unfold Φ
        nlinarith
      · rw [abs_of_nonpos hs] at hr
        have := caseA w r (-(δ / 9))
        unfold Φ
        nlinarith
    have := mul_le_mul_of_nonneg_left hγ1 hn.le
    linarith
  · -- all short correlations are small
    push Not at hc
    rcases Nat.lt_or_ge w.length K with hsm | hbig
    · have h1 : (w.length : ℝ) ≤ K := by exact_mod_cast hsm.le
      have h2 : γ ≤ 1 := hγ2.trans (by rw [div_le_one (by positivity)]; linarith)
      have h3 : w.length * (Real.log (3 / 2) + γ) ≤ K * (Real.log (3 / 2) + 1) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      have : (0 : ℝ) ≤ K ^ 3 := by positivity
      linarith [Φ_nonneg w]
    · obtain ⟨N, hN⟩ : ∃ N, N + K = w.length + 1 := ⟨w.length + 1 - K, by omega⟩
      have hNr : (N : ℝ) = w.length + 1 - K := by
        have : (N : ℝ) + K = w.length + 1 := by exact_mod_cast hN
        linarith
      have hb := caseB_total w K N hN hg (w.length / K ^ 3) (by positivity) (fun x hx => by
        have := (hc x (by omega)).le
        rw [abs_div, abs_of_pos hn, div_le_iff₀ hn] at this
        refine this.trans (le_of_eq (by ring)))
      rw [hNr] at hb
      have e : (K : ℝ) ^ 3 * (w.length / K ^ 3 + K) = w.length + K ^ 4 := by
        field_simp
      rw [e] at hb
      have h5 : (K : ℝ) * (w.length * (Real.log (3 / 2) + γ) - A) ≤ K * Φ w := by
        have h6 : (K : ℝ) * γ ≤ 1 / 2 := by
          calc (K : ℝ) * γ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hγ2 (by linarith)
            _ = 1 / 2 := by field_simp
        have h7 := mul_le_mul_of_nonneg_left h6 hn.le
        have h8 : (K : ℝ) * A = K * (K * Real.log (3 / 2)) + K * K + K ^ 4 := by rw [hA]; ring
        have h9 : 0 ≤ (K : ℝ) * Real.log (3 / 2) := by positivity
        have h10 : (K : ℝ) ≤ K * K := by nlinarith
        have h11 : (0 : ℝ) ≤ K ^ 4 := by positivity
        nlinarith
      have := le_of_mul_le_mul_left h5 (by linarith)
      linarith

/-! ### The limit -/

lemma minEntropy_le (w : List Bool) : minEntropy w.length ≤ subwordEntropy w := by
  have h := ciInf_le (Set.finite_range (fun v : Fin w.length → Bool =>
    subwordEntropy (List.ofFn v))).bddBelow w.get
  simpa [minEntropy] using h

lemma exists_minEntropy (n : ℕ) : ∃ w : List Bool, w.length = n ∧ subwordEntropy w = minEntropy n := by
  obtain ⟨v, hv⟩ := exists_eq_ciInf_of_finite (f := fun v : Fin n → Bool =>
    subwordEntropy (List.ofFn v))
  exact ⟨List.ofFn v, by simp, hv⟩

lemma entropy_eq (w : List Bool) : subwordEntropy w = Φ w / Real.log 2 := rfl

lemma minEntropy_super (m n : ℕ) : minEntropy m + minEntropy n ≤ minEntropy (m + n) := by
  obtain ⟨w, hw, he⟩ := exists_minEntropy (m + n)
  have h1 := minEntropy_le (w.take m)
  have h2 := minEntropy_le (w.drop m)
  rw [List.length_take, hw, min_eq_left (by omega)] at h1
  rw [List.length_drop, hw, Nat.add_sub_cancel_left] at h2
  have h3 := Φ_append (w.take m) (w.drop m)
  rw [List.take_append_drop] at h3
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← he]
  refine (add_le_add h1 h2).trans ?_
  rw [entropy_eq, entropy_eq, entropy_eq, ← add_div]
  gcongr

lemma minEntropy_upper (n : ℕ) : minEntropy n ≤ n := by
  obtain ⟨w, hw, he⟩ := exists_minEntropy n
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← he, entropy_eq, div_le_iff₀ h4, ← hw, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast one_le_maxocc w) (by exact_mod_cast maxocc_le w)

/-- Conjecture 5.2 holds. -/
theorem solution : Statement := by
  have hsub : Subadditive (fun n => -minEntropy n) := by
    intro m n
    have := minEntropy_super m n
    linarith
  have hlim := hsub.tendsto_lim ⟨-1, by
    rintro _ ⟨n, rfl⟩
    have h := minEntropy_upper n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have : (0 : ℝ) < n := by exact_mod_cast h0
      simp only
      rw [le_div_iff₀ this]; linarith⟩
  have hlim2 : Tendsto (fun n : ℕ => minEntropy n / n) atTop (𝓝 (-hsub.lim)) := by
    refine hlim.neg.congr fun n => ?_
    ring
  refine ⟨_, hlim2, ?_⟩
  obtain ⟨γ, hγ, A, hA⟩ := gain
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : Tendsto (fun n : ℕ => ((Real.log (3 / 2) + γ)
      - Real.log ((n : ℝ) + 1) / n - A / n) / Real.log 2) atTop
      (𝓝 (((Real.log (3 / 2) + γ) - 0 - 0) / Real.log 2)) := by
    refine Tendsto.div_const (Tendsto.sub (Tendsto.sub tendsto_const_nhds ?_) ?_) _
    · have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have h' : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 (1 + 0)) := by
        refine (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (0 : ℝ) < n := by exact_mod_cast hn
        field_simp
      have h3 := h.mul h'
      rw [zero_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (0 : ℝ) < n + 1 := by linarith
      simp only [Function.comp, id]
      field_simp
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hge := le_of_tendsto_of_tendsto hlow hlim2 (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨w, hw, he⟩ := exists_minEntropy n
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have := hA w (by omega)
    rw [hw] at this
    rw [← he, entropy_eq, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ h2.le
    rw [le_div_iff₀ hnr]
    refine le_trans (le_of_eq ?_) this
    field_simp)
  refine lt_of_lt_of_le ?_ hge
  rw [Real.logb]
  refine div_lt_div_of_pos_right ?_ h2
  linarith

end Swarm
