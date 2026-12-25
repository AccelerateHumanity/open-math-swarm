import Mathlib

namespace Swarm

open Finset Equiv

/-- The window of length `k` of the permutation `σ` of `{0,...,n-1}` that starts at position `i`
(positions are counted from `0`) has the same relative order as the pattern `A`. -/
def Occurs {k n : ℕ} (A : Perm (Fin k)) (σ : Perm (Fin n)) (i : ℕ) : Prop :=
  ∃ h : i + k ≤ n, ∀ s t : Fin k,
    σ ⟨i + s, by omega⟩ < σ ⟨i + t, by omega⟩ ↔ A s < A t

/-- The rotation `a_k a_1 ... a_{k-1}` of the pattern `A = a_1 a_2 ... a_k`. -/
def rot {k : ℕ} (A : Perm (Fin k)) : Perm (Fin k) := (finRotate k).symm.trans A

open Classical in
/-- The number of permutations of length `n` whose last `k` entries have the relative order of `P`
and in which no earlier window of `k` consecutive entries has the relative order of `P` or `Q`:
the orderings for which the game between `P` and `Q` ends at time `n` with `P`. -/
noncomputable def firstCount {k : ℕ} (P Q : Perm (Fin k)) (n : ℕ) : ℕ :=
  (univ.filter fun σ : Perm (Fin n) =>
    Occurs P σ (n - k) ∧ ∀ i < n - k, ¬ Occurs P σ i ∧ ¬ Occurs Q σ i).card

/-- Question 7.1 of H. Roy Choudhury, "The rotation strategy wins Penney's game for permutations"
(arXiv:2611.28063), answered affirmatively: for every `k ≥ 3`, every pattern `A` of length `k` with
rotation `B = a_k a_1 ... a_{k-1}`, and every `n > k`, the number `b_n` of orderings of length `n`
for which the game ends at time `n` with `B` is larger than the number `a_n` of those for which it
ends at time `n` with `A`. -/
def Statement : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Perm (Fin k), ∀ n : ℕ, k < n →
    firstCount A (rot A) n < firstCount (rot A) A n

/-! ### Permutations as sequences, expectations -/

/-- A permutation as a sequence of natural numbers, `0` outside its range. -/
def ext {n : ℕ} (σ : Perm (Fin n)) : ℕ → ℕ := fun i => if h : i < n then (σ ⟨i, h⟩ : ℕ) else 0

theorem ext_lt {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (h : i < n) : ext σ i = σ ⟨i, h⟩ := by
  simp [ext, h]

theorem ext_inj {n : ℕ} (σ : Perm (Fin n)) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : ext σ i = ext σ j) : i = j := by
  rw [ext_lt σ hi, ext_lt σ hj] at h
  have := σ.injective (Fin.ext h)
  simpa using this

theorem ext_bound {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (hi : i < n) : ext σ i < n := by
  rw [ext_lt σ hi]; exact (σ _).2

/-- Average of `F` over all orderings of length `n`. -/
noncomputable def ex (n : ℕ) (F : (ℕ → ℕ) → ℚ) : ℚ :=
  (∑ σ : Perm (Fin n), F (ext σ)) / (n.factorial : ℚ)

open Classical in
/-- Indicator. -/
noncomputable def ind (p : Prop) : ℚ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases p <;> by_cases q <;> simp [*]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp_all
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

theorem ex_add (n F H) : ex n (fun v => F v + H v) = ex n F + ex n H := by
  simp [ex, sum_add_distrib, add_div]
theorem ex_sub (n F H) : ex n (fun v => F v - H v) = ex n F - ex n H := by
  simp [ex, sum_sub_distrib, sub_div]
theorem ex_mul (n F) (c : ℚ) : ex n (fun v => c * F v) = c * ex n F := by
  simp [ex, ← mul_sum, mul_div_assoc]
theorem ex_sum {ι : Type*} (n) (s : Finset ι) (F : ι → (ℕ → ℕ) → ℚ) :
    ex n (fun v => ∑ i ∈ s, F i v) = ∑ i ∈ s, ex n (F i) := by
  simp only [ex]; rw [sum_comm, sum_div]
theorem ex_mono (n) {F H : (ℕ → ℕ) → ℚ} (h : ∀ σ : Perm (Fin n), F (ext σ) ≤ H (ext σ)) :
    ex n F ≤ ex n H := by
  unfold ex; exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (by positivity)
theorem ex_congr (n) {F H : (ℕ → ℕ) → ℚ} (h : ∀ σ : Perm (Fin n), F (ext σ) = H (ext σ)) :
    ex n F = ex n H := by
  unfold ex; rw [sum_congr rfl fun σ _ => h σ]
theorem ex_nonneg (n) {F : (ℕ → ℕ) → ℚ} (h : ∀ v, 0 ≤ F v) : 0 ≤ ex n F := by
  unfold ex; exact div_nonneg (sum_nonneg fun σ _ => h _) (by positivity)
theorem ex_one (n) : ex n (fun _ => 1) = 1 := by
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  simp [ex, Fintype.card_perm, this]
theorem ex_zero (n) : ex n (fun _ => 0) = 0 := by simp [ex]

/-- `F` depends only on the relative order of the first `m` terms. -/
def Dep (F : (ℕ → ℕ) → ℚ) (m : ℕ) : Prop :=
  ∀ v w : ℕ → ℕ, (∀ i j, i < m → j < m → (v i < v j ↔ w i < w j)) → F v = F w

theorem exists_std {m : ℕ} (v : ℕ → ℕ) (hv : ∀ i j, i < m → j < m → v i = v j → i = j) :
    ∃ π : Perm (Fin m), ∀ i j, i < m → j < m → (v i < v j ↔ ext π i < ext π j) := by
  let f : Fin m → ℕ := fun i => v i
  have hf : Function.Injective f := fun a b h => Fin.ext (hv _ _ a.2 b.2 h)
  have hs : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  refine ⟨(Tuple.sort f).symm, fun i j hi hj => ?_⟩
  rw [ext_lt _ hi, ext_lt _ hj]
  have := hs.lt_iff_lt (a := (Tuple.sort f).symm ⟨i, hi⟩) (b := (Tuple.sort f).symm ⟨j, hj⟩)
  simp only [Function.comp, Equiv.apply_symm_apply] at this
  rw [Fin.val_fin_lt, ← this]

theorem sum_comp {m : ℕ} {F : (ℕ → ℕ) → ℚ} (hF : Dep F m) (v : ℕ → ℕ)
    (hv : ∀ i j, i < m → j < m → v i = v j → i = j) :
    ∑ ρ : Perm (Fin m), F (fun i => v (ext ρ i)) = ∑ ρ : Perm (Fin m), F (ext ρ) := by
  obtain ⟨π, hπ⟩ := exists_std v hv
  rw [← Equiv.sum_comp (Equiv.mulLeft π) (fun ρ => F (ext ρ))]
  refine sum_congr rfl fun ρ _ => hF _ _ fun i j hi hj => ?_
  have h1 : ∀ i (hi : i < m), ext (Equiv.mulLeft π ρ) i = ext π (ext ρ i) := by
    intro i hi
    rw [ext_lt _ hi, ext_lt ρ hi, ext_lt π (ρ _).2]; rfl
  rw [h1 i hi, h1 j hj]
  exact hπ _ _ (ext_bound ρ hi) (ext_bound ρ hj)

theorem exists_block {n s l : ℕ} (h : s + l ≤ n) (ρ : Perm (Fin s)) (τ : Perm (Fin l)) :
    ∃ θ : Perm (Fin n), (∀ i < s, ext θ i = ext ρ i) ∧
      ∀ i < l, ext θ (n - l + i) = n - l + ext τ i := by
  let f : Fin n → Fin n := fun i =>
    if h1 : (i : ℕ) < s then ⟨ext ρ i, by have := ext_bound ρ h1; omega⟩
    else if h2 : n - l ≤ i then ⟨n - l + ext τ (i - (n - l)), by
      have := ext_bound τ (i := i - (n - l)) (by omega); omega⟩
    else i
  have hf : Function.Injective f := by
    intro a b hab
    have hab' := congrArg Fin.val hab
    have ha := a.2; have hb := b.2
    have r1 : ∀ i < s, ext ρ i < s := fun i hi => ext_bound ρ hi
    have r2 : ∀ i < l, ext τ i < l := fun i hi => ext_bound τ hi
    apply Fin.ext
    simp only [f] at hab'
    split_ifs at hab' with h1 h2 h3 h4 h5 h6 h7 h8 <;> (try simp only at hab')
    · exact ext_inj ρ h1 h2 hab'
    · have := r1 _ h1; omega
    · have := r1 _ h1; omega
    · have := r1 _ h5; omega
    · have := ext_inj τ (i := a - (n - l)) (j := b - (n - l)) (by omega) (by omega) (by omega)
      omega
    · omega
    · have := r1 _ h7; omega
    · omega
    · exact hab'
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i hi => ?_, fun i hi => ?_⟩
  · rw [ext_lt _ (by omega)]
    simp [f, hi]
  · rw [ext_lt _ (by omega)]
    have h1 : ¬ (n - l + i < s) := by omega
    have h2 : n - l ≤ n - l + i := by omega
    have h3 : f ⟨n - l + i, by omega⟩ = ⟨n - l + ext τ (n - l + i - (n - l)), by
        have := ext_bound τ (i := n - l + i - (n - l)) (by omega); omega⟩ := by
      simp only [f]
      rw [dite_eq_right h1, dite_eq_left h2]
    rw [Equiv.ofBijective_apply, h3]
    simp only
    rw [show n - l + i - (n - l) = i by omega]

/-- Disjoint blocks of observations are independent. -/
theorem ex_block {n s l : ℕ} (h : s + l ≤ n) {F H : (ℕ → ℕ) → ℚ} (hF : Dep F s) (hH : Dep H l) :
    ex n (fun v => F v * H (fun i => v (n - l + i))) = ex s F * ex l H := by
  have key : ∀ (ρ : Perm (Fin s)) (τ : Perm (Fin l)),
      ∑ σ : Perm (Fin n), F (ext σ) * H (fun i => ext σ (n - l + i)) =
      ∑ σ : Perm (Fin n), F (fun i => ext σ (ext ρ i)) *
        H (fun i => ext σ (n - l + ext τ i)) := by
    intro ρ τ
    obtain ⟨θ, h1, h2⟩ := exists_block h ρ τ
    rw [← Equiv.sum_comp (Equiv.mulRight θ)]
    have h3 : ∀ (σ : Perm (Fin n)) i, i < n → ext (Equiv.mulRight θ σ) i = ext σ (ext θ i) := by
      intro σ i hi
      rw [ext_lt _ hi, ext_lt θ hi, ext_lt σ (θ _).2]; rfl
    refine sum_congr rfl fun σ _ => ?_
    congr 1
    · refine hF _ _ fun i j hi hj => ?_
      rw [h3 _ _ (by omega), h3 _ _ (by omega), h1 i hi, h1 j hj]
    · refine hH _ _ fun i j hi hj => ?_
      rw [h3 _ _ (by omega), h3 _ _ (by omega), h2 i hi, h2 j hj]
  have tot : ((s.factorial : ℚ) * l.factorial) *
      ∑ σ : Perm (Fin n), F (ext σ) * H (fun i => ext σ (n - l + i)) =
      n.factorial * ((∑ ρ : Perm (Fin s), F (ext ρ)) * ∑ τ : Perm (Fin l), H (ext τ)) := by
    have e1 : ((s.factorial : ℚ) * l.factorial) *
      ∑ σ : Perm (Fin n), F (ext σ) * H (fun i => ext σ (n - l + i)) =
      ∑ ρ : Perm (Fin s), ∑ τ : Perm (Fin l), ∑ σ : Perm (Fin n),
        F (fun i => ext σ (ext ρ i)) * H (fun i => ext σ (n - l + ext τ i)) := by
      rw [sum_congr rfl fun ρ _ => sum_congr rfl fun τ _ => (key ρ τ).symm]
      simp [Fintype.card_perm, mul_assoc]
    rw [e1, sum_congr rfl fun ρ _ => sum_comm, sum_comm]
    have e2 : ∀ σ : Perm (Fin n), ∑ ρ : Perm (Fin s), ∑ τ : Perm (Fin l),
        F (fun i => ext σ (ext ρ i)) * H (fun i => ext σ (n - l + ext τ i)) =
        (∑ ρ : Perm (Fin s), F (ext ρ)) * ∑ τ : Perm (Fin l), H (ext τ) := by
      intro σ
      rw [← sum_mul_sum, sum_comp hF (ext σ) fun i j hi hj e => ext_inj σ (by omega) (by omega) e,
        sum_comp hH (fun i => ext σ (n - l + i)) fun i j hi hj e => by
          have := ext_inj σ (i := n - l + i) (j := n - l + j) (by omega) (by omega) e
          omega]
    rw [sum_congr rfl fun σ _ => e2 σ]
    simp [Fintype.card_perm]
  have a1 : (n.factorial : ℚ) ≠ 0 := by positivity
  have a2 : (s.factorial : ℚ) ≠ 0 := by positivity
  have a3 : (l.factorial : ℚ) ≠ 0 := by positivity
  unfold ex
  field_simp
  linarith [tot]

theorem ex_marg {n s : ℕ} (h : s ≤ n) {F : (ℕ → ℕ) → ℚ} (hF : Dep F s) : ex n F = ex s F := by
  have := ex_block (n := n) (s := s) (l := 0) (by omega) hF (H := fun _ => 1) (fun _ _ _ => rfl)
  simpa [ex_one] using this

/-! ### Occurrences -/

/-- The window of `v` starting at `e` has the relative order of `U`. -/
def occ {k : ℕ} (U : Perm (Fin k)) (v : ℕ → ℕ) (e : ℕ) : Prop :=
  ∀ s t : Fin k, v (e + s) < v (e + t) ↔ U s < U t

theorem occ_congr {k : ℕ} (U : Perm (Fin k)) {v w : ℕ → ℕ} {e e' : ℕ}
    (h : ∀ i j, i < k → j < k → (v (e + i) < v (e + j) ↔ w (e' + i) < w (e' + j))) :
    occ U v e ↔ occ U w e' := by
  unfold occ
  exact forall_congr' fun s => forall_congr' fun t => by rw [h s t s.2 t.2]

theorem occ_shift {k : ℕ} (U : Perm (Fin k)) (v : ℕ → ℕ) (a e : ℕ) :
    occ U (fun i => v (a + i)) e ↔ occ U v (a + e) := by
  apply occ_congr; intro i j _ _; simp [add_assoc]

theorem perm_eq_of_lt {m : ℕ} {σ τ : Perm (Fin m)} (h : ∀ i j, σ i < σ j ↔ τ i < τ j) : σ = τ := by
  have hs : StrictMono (τ ∘ σ.symm) := by
    intro a b hab
    have := (h (σ.symm a) (σ.symm b)).1 (by simpa using hab)
    simpa using this
  have : (τ ∘ σ.symm) = id := by
    refine (StrictMono.range_inj_of_wellFoundedLT hs strictMono_id).1 ?_
    rw [(τ.surjective.comp σ.symm.surjective).range_eq]; simp
  ext i
  have := congrFun this (σ i)
  simp at this
  rw [this]

theorem perm_eq_of_ext {m : ℕ} {σ τ : Perm (Fin m)}
    (h : ∀ i j, i < m → j < m → (ext σ i < ext σ j ↔ ext τ i < ext τ j)) : σ = τ := by
  apply perm_eq_of_lt
  intro i j
  have := h i j i.2 j.2
  rwa [ext_lt _ i.2, ext_lt _ j.2, ext_lt _ i.2, ext_lt _ j.2] at this

theorem occ_ext_iff {k : ℕ} (U σ : Perm (Fin k)) : occ U (ext σ) 0 ↔ σ = U := by
  constructor
  · intro h
    apply perm_eq_of_lt
    intro i j
    have := h i j
    rwa [zero_add, zero_add, ext_lt _ i.2, ext_lt _ j.2] at this
  · rintro rfl s t
    rw [zero_add, zero_add, ext_lt _ s.2, ext_lt _ t.2]; rfl

theorem dep_occ {k : ℕ} (U : Perm (Fin k)) {e m : ℕ} (h : e + k ≤ m) :
    Dep (fun v => ind (occ U v e)) m := by
  intro v w hvw
  exact ind_congr (occ_congr U fun i j hi hj => hvw _ _ (by omega) (by omega))

theorem ex_occ {k : ℕ} (U : Perm (Fin k)) :
    ex k (fun v => ind (occ U v 0)) = 1 / k.factorial := by
  unfold ex ind
  simp [occ_ext_iff]

theorem occ_unique {k : ℕ} {U V : Perm (Fin k)} {v : ℕ → ℕ} {e : ℕ} (h : occ U v e)
    (h' : occ V v e) : U = V :=
  perm_eq_of_lt fun i j => by rw [← h i j, ← h' i j]

/-- One of the two patterns occurs at `e`. -/
def T {k : ℕ} (A B : Perm (Fin k)) (v : ℕ → ℕ) (e : ℕ) : Prop := occ A v e ∨ occ B v e

/-- No occurrence of a pattern inside the first `m` terms. -/
def G {k : ℕ} (A B : Perm (Fin k)) (m : ℕ) (v : ℕ → ℕ) : Prop := ∀ e, e + k ≤ m → ¬ T A B v e

section two
variable {k : ℕ} (A B : Perm (Fin k))

theorem T_shift (v : ℕ → ℕ) (a e : ℕ) : T A B (fun i => v (a + i)) e ↔ T A B v (a + e) := by
  unfold T; rw [occ_shift, occ_shift]

theorem dep_T {e m : ℕ} (h : e + k ≤ m) : Dep (fun v => ind (T A B v e)) m := by
  intro v w hvw
  refine ind_congr (or_congr ?_ ?_) <;>
    exact occ_congr _ fun i j hi hj => hvw _ _ (by omega) (by omega)

theorem dep_G {m m' : ℕ} (h : m ≤ m') : Dep (fun v => ind (G A B m v)) m' := by
  intro v w hvw
  refine ind_congr (forall_congr' fun e => forall_congr' fun he => not_congr (or_congr ?_ ?_)) <;>
    exact occ_congr _ fun i j hi hj => hvw _ _ (by omega) (by omega)

theorem dep_mul {F H : (ℕ → ℕ) → ℚ} {m : ℕ} (hF : Dep F m) (hH : Dep H m) :
    Dep (fun v => F v * H v) m := fun v w h => by simp only [hF v w h, hH v w h]

theorem G_mono {m m' : ℕ} (h : m ≤ m') {v : ℕ → ℕ} (hv : G A B m' v) : G A B m v :=
  fun e he => hv e (by omega)

theorem not_G {m : ℕ} {v : ℕ → ℕ} (h : ¬ G A B m v) : ∃ e, e + k ≤ m ∧ T A B v e := by
  by_contra h'
  exact h fun e he hT => h' ⟨e, he, hT⟩

/-- The probability that no pattern occurs within `m` observations. -/
noncomputable def g (m : ℕ) : ℚ := ex m (fun v => ind (G A B m v))

theorem ex_G {m n : ℕ} (h : m ≤ n) : ex n (fun v => ind (G A B m v)) = g A B m :=
  ex_marg h (dep_G A B le_rfl)

theorem g_nonneg (m) : 0 ≤ g A B m := ex_nonneg _ fun _ => ind_nonneg _

theorem g_small {m : ℕ} (h : m < k) : g A B m = 1 := by
  unfold g
  rw [ex_congr m (H := fun _ => 1), ex_one]
  intro σ; exact ind_true fun e he => by omega

theorem ex_T (hAB : A ≠ B) : ex k (fun v => ind (T A B v 0)) = 2 / k.factorial := by
  have : ∀ v, ind (T A B v 0) = ind (occ A v 0) + ind (occ B v 0) := by
    intro v
    by_cases h1 : occ A v 0
    · have h2 : ¬ occ B v 0 := fun h2 => hAB (occ_unique h1 h2)
      rw [ind_true h1, ind_false h2, ind_true (p := T A B v 0) (Or.inl h1)]; norm_num
    · by_cases h2 : occ B v 0
      · rw [ind_false h1, ind_true h2, ind_true (p := T A B v 0) (Or.inr h2)]; norm_num
      · rw [ind_false h1, ind_false h2, ind_false (p := T A B v 0) (by rintro (h | h) <;> contradiction)]; norm_num
  simp only [this]
  rw [ex_add, ex_occ, ex_occ]; ring

/-- `P(pattern at 0 and Y at d)` in `k+d` observations. -/
noncomputable def mm (Y : Perm (Fin k)) (d : ℕ) : ℚ :=
  ex (k + d) (fun v => ind (T A B v 0) * ind (occ Y v d))

theorem ex_GTY (Y : Perm (Fin k)) {n d : ℕ} (h : k + d ≤ n) :
    ex n (fun v => ind (G A B (n - k - d) v) *
      (ind (T A B v (n - k - d)) * ind (occ Y v (n - k)))) = g A B (n - k - d) * mm A B Y d := by
  unfold mm g
  rw [← ex_block (n := n) (s := n - k - d) (l := k + d) (by omega) (dep_G A B le_rfl)
    (dep_mul (dep_T A B (by omega)) (dep_occ Y (by omega)))]
  refine ex_congr _ fun σ => ?_
  rw [ind_congr (T_shift A B _ _ _), ind_congr (occ_shift Y _ _ _)]
  rw [show n - (k + d) + 0 = n - k - d by omega, show n - (k + d) + d = n - k by omega]

/-- `g (n-l)`, or `0` when `l > n`. -/
noncomputable def gi (n l : ℕ) : ℚ := if l ≤ n then g A B (n - l) else 0

theorem gi_nonneg (n l) : 0 ≤ gi A B n l := by
  unfold gi; split_ifs; exacts [g_nonneg A B _, le_rfl]

theorem mm_nonneg (Y d) : 0 ≤ mm A B Y d :=
  ex_nonneg _ fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)

theorem mm_k (hAB : A ≠ B) (Y : Perm (Fin k)) :
    mm A B Y k = 2 / k.factorial * (1 / k.factorial) := by
  unfold mm
  rw [← ex_T A B hAB, ← ex_occ Y, ← ex_block (n := k + k) (s := k) (l := k) le_rfl
    (dep_T A B (by omega)) (dep_occ Y (by omega))]
  refine ex_congr _ fun σ => ?_
  rw [ind_congr (occ_shift Y _ _ _)]; simp

/-- `P(the game ends at time n with Y)`. -/
noncomputable def en (Y : Perm (Fin k)) (n : ℕ) : ℚ :=
  ex n (fun v => ind (G A B (n - 1) v) * ind (occ Y v (n - k)))

theorem ex_GY (Y : Perm (Fin k)) {n m : ℕ} (h : m + k ≤ n) :
    ex n (fun v => ind (G A B m v) * ind (occ Y v (n - k))) = g A B m * (1 / k.factorial) := by
  rw [← ex_occ Y]; unfold g
  rw [← ex_block (n := n) h (dep_G A B le_rfl) (dep_occ Y (by omega))]
  refine ex_congr _ fun σ => ?_
  rw [ind_congr (occ_shift Y _ _ _)]; simp

/-- The key inequality. -/
theorem key (hk : 2 ≤ k) (hAB : A ≠ B) {n : ℕ} (hn : k < n) :
    gi A B n (k + 1) * mm A B A 1 - ∑ d ∈ Ico 1 k, gi A B n (k + d) * mm A B B d
      - gi A B n (k + k) * (2 / k.factorial * (1 / k.factorial))
      ≤ en A B B n - en A B A n := by
  have term : ∀ (Y : Perm (Fin k)) d, ex n (fun v => if k + d ≤ n then ind (G A B (n - k - d) v) *
      (ind (T A B v (n - k - d)) * ind (occ Y v (n - k))) else 0) =
      gi A B n (k + d) * mm A B Y d := by
    intro Y d
    unfold gi
    split_ifs with h
    · rw [ex_GTY A B Y h, Nat.sub_sub]
    · rw [ex_zero, zero_mul]
  rw [← mm_k A B hAB A, ← term, ← term, sum_congr rfl fun d _ => (term B d).symm]
  have h0 : ex n (fun v => ind (G A B (n - k) v) * ind (occ B v (n - k))) =
      ex n (fun v => ind (G A B (n - k) v) * ind (occ A v (n - k))) := by
    rw [ex_GY A B B (by omega), ex_GY A B A (by omega)]
  have h1 : ex n (fun v => ind (G A B (n - k) v) * ind (occ B v (n - k))) -
      ∑ d ∈ Ico 1 k, ex n (fun v => if k + d ≤ n then ind (G A B (n - k - d) v) *
      (ind (T A B v (n - k - d)) * ind (occ B v (n - k))) else 0) ≤ en A B B n := by
    unfold en
    rw [← ex_sum, ← ex_sub]
    refine ex_mono _ fun σ => ?_
    set v := ext σ
    have nn : ∀ d ∈ Ico 1 k, 0 ≤ (if k + d ≤ n then ind (G A B (n - k - d) v) *
      (ind (T A B v (n - k - d)) * ind (occ B v (n - k))) else 0) := by
      intro d _; split_ifs
      · exact mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
      · exact le_rfl
    by_cases hB : occ B v (n - k)
    · by_cases hG : G A B (n - k) v
      · by_cases hG' : G A B (n - 1) v
        · rw [ind_true hG, ind_true hG', ind_true hB]
          have := sum_nonneg nn
          rw [ind_true hB] at this
          linarith
        · obtain ⟨e, he, hT⟩ := not_G A B hG'
          have h2 : ¬ e + k ≤ n - k := fun h => hG e h hT
          have hd : n - k - e ∈ Ico 1 k := by rw [mem_Ico]; omega
          have := single_le_sum nn hd
          have e1 : n - k - (n - k - e) = e := by omega
          simp only [e1] at this
          rw [ite_eq_left (by omega), ind_true hT, ind_true hB, ind_true (G_mono A B (by omega) hG)]
            at this
          rw [ind_true hG, ind_false hG', ind_true hB]
          linarith
      · have := sum_nonneg nn
        rw [ind_false hG]
        have := mul_nonneg (ind_nonneg (G A B (n - 1) v)) (ind_nonneg (occ B v (n - k)))
        linarith
    · have := sum_nonneg nn
      rw [ind_false hB] at *
      linarith
  have h2 : en A B A n ≤ ex n (fun v => ind (G A B (n - k) v) * ind (occ A v (n - k))) -
      ex n (fun v => if k + 1 ≤ n then ind (G A B (n - k - 1) v) *
      (ind (T A B v (n - k - 1)) * ind (occ A v (n - k))) else 0) +
      ex n (fun v => if k + k ≤ n then ind (G A B (n - k - k) v) *
      (ind (T A B v (n - k - k)) * ind (occ A v (n - k))) else 0) := by
    unfold en
    rw [← ex_sub, ← ex_add]
    refine ex_mono _ fun σ => ?_
    set v := ext σ
    rw [ite_eq_left (by omega)]
    have nn : 0 ≤ (if k + k ≤ n then ind (G A B (n - k - k) v) *
      (ind (T A B v (n - k - k)) * ind (occ A v (n - k))) else 0) := by
      split_ifs
      · exact mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
      · exact le_rfl
    by_cases hA : occ A v (n - k)
    swap
    · rw [ind_false hA] at *; linarith
    by_cases hG' : G A B (n - 1) v
    · have : ¬ T A B v (n - k - 1) := hG' _ (by omega)
      rw [ind_false this, ind_true hG', ind_true (G_mono A B (by omega) hG' : G A B (n - k) v)]
      linarith
    rw [ind_false hG', ind_true hA] at *
    by_cases hG : G A B (n - k) v
    · rw [ind_true hG]
      nlinarith [ind_le_one (G A B (n - k - 1) v), ind_le_one (T A B v (n - k - 1)),
        ind_nonneg (G A B (n - k - 1) v), ind_nonneg (T A B v (n - k - 1))]
    rw [ind_false hG]
    by_cases hG1 : G A B (n - k - 1) v
    swap
    · rw [ind_false hG1]; linarith
    obtain ⟨e, he, hT⟩ := not_G A B hG
    have h2 : ¬ e + k ≤ n - k - 1 := fun h => hG1 e h hT
    have e1 : n - k - k = e := by omega
    rw [ite_eq_left (by omega), e1, ind_true hT, ind_true (G_mono A B (by omega) hG1 : G A B e v),
      ind_true hG1]
    linarith [ind_le_one (T A B v (n - k - 1))]
  linarith

/-! ### Ratio of consecutive survival probabilities -/

theorem ratio_gen {s : ℕ} {u lam : ℚ} (hs : 1 ≤ s) (hu : 0 ≤ u) (h1 : 1 ≤ lam)
    (h2 : 1 ≤ lam * (1 - u * lam ^ (s - 1)))
    (small : ∀ m, m + 1 < s → g A B m ≤ lam * g A B (m + 1))
    (big : ∀ m, s ≤ m + 1 → g A B m ≤ g A B (m + 1) + u * g A B (m + 1 - s)) (m : ℕ) :
    g A B m ≤ lam * g A B (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m + 1 < s
    · exact small m h
    have it : ∀ j, j ≤ s - 1 → g A B (m - j) ≤ lam ^ j * g A B m := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ihj =>
        intro hj
        have a := ihj (by omega)
        have b := ih (m - (j + 1)) (by omega)
        rw [show m - (j + 1) + 1 = m - j by omega] at b
        calc _ ≤ _ := b
          _ ≤ lam * (lam ^ j * g A B m) := mul_le_mul_of_nonneg_left a (by linarith)
          _ = _ := by ring
    have a := it (s - 1) le_rfl
    rw [show m - (s - 1) = m + 1 - s by omega] at a
    have b := big m (by omega)
    have c := g_nonneg A B m
    have d : g A B m * (1 - u * lam ^ (s - 1)) ≤ g A B (m + 1) := by
      have := mul_le_mul_of_nonneg_left a hu
      linarith
    have e := mul_le_mul_of_nonneg_left d (by linarith : (0:ℚ) ≤ lam)
    nlinarith

theorem big_k (hk : 1 ≤ k) (hAB : A ≠ B) (m : ℕ) (h : k ≤ m + 1) :
    g A B m ≤ g A B (m + 1) + 2 / k.factorial * g A B (m + 1 - k) := by
  have e1 : ex (m + 1) (fun v => ind (G A B (m + 1 - k) v) * ind (T A B v (m + 1 - k))) =
      2 / k.factorial * g A B (m + 1 - k) := by
    rw [mul_comm, ← ex_T A B hAB]
    unfold g
    rw [← ex_block (n := m + 1) (by omega) (dep_G A B le_rfl) (dep_T A B (by omega))]
    refine ex_congr _ fun σ => ?_
    rw [ind_congr (T_shift A B _ _ _)]; simp
  rw [← e1, ← ex_G A B (Nat.le_succ m), g, ← ex_add]
  refine ex_mono _ fun σ => ?_
  set v := ext σ
  have nn := mul_nonneg (ind_nonneg (G A B (m + 1 - k) v)) (ind_nonneg (T A B v (m + 1 - k)))
  by_cases h1 : G A B (m + 1) v
  · rw [ind_true h1]; linarith [ind_le_one (G A B m v)]
  by_cases h2 : G A B m v
  · obtain ⟨e, he, hT⟩ := not_G A B h1
    have h3 : ¬ e + k ≤ m := fun h => h2 e h hT
    have h4 : m + 1 - k = e := by omega
    rw [h4, ind_true hT, ind_true (G_mono A B (by omega) h2 : G A B e v), ind_true h2]
    linarith [ind_nonneg (G A B (m + 1) v)]
  · rw [ind_false h2]; linarith [ind_nonneg (G A B (m + 1) v)]

theorem ratio_k (hk : 1 ≤ k) (hAB : A ≠ B) {lam : ℚ} (h1 : 1 ≤ lam)
    (h2 : 1 ≤ lam * (1 - 2 / k.factorial * lam ^ (k - 1))) (m : ℕ) :
    g A B m ≤ lam * g A B (m + 1) := by
  refine ratio_gen A B hk (by positivity) h1 h2 (fun m hm => ?_) (big_k A B hk hAB) m
  rw [g_small A B hm, g_small A B (by omega)]; linarith

theorem g_pos {lam : ℚ} (h1 : 1 ≤ lam) (hr : ∀ m, g A B m ≤ lam * g A B (m + 1)) (hk : 1 ≤ k)
    (m : ℕ) : 0 < g A B m := by
  induction m with
  | zero => rw [g_small A B (by omega)]; norm_num
  | succ m ih => by_contra h; nlinarith [hr m, g_nonneg A B (m + 1)]

theorem gi_ratio {lam : ℚ} (h1 : 1 ≤ lam) (hr : ∀ m, g A B m ≤ lam * g A B (m + 1)) (n l j : ℕ) :
    gi A B n (l + j) ≤ lam ^ j * gi A B n l := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ (show lam * gi A B n (l + j) ≤ _ by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by linarith))
    by_cases h : l + (j + 1) ≤ n
    · unfold gi
      rw [ite_eq_left h, ite_eq_left (by omega)]
      have := hr (n - (l + (j + 1)))
      rwa [show n - (l + (j + 1)) + 1 = n - (l + j) by omega] at this
    · rw [gi, ite_eq_right h]
      exact mul_nonneg (by linarith) (gi_nonneg A B _ _)

theorem en_lt (hk : 2 ≤ k) (hAB : A ≠ B) {lam : ℚ} (h1 : 1 ≤ lam)
    (hr : ∀ m, g A B m ≤ lam * g A B (m + 1)) {n : ℕ} (hn : k < n)
    (hfin : 0 < mm A B A 1 - ∑ d ∈ Ico 1 k, lam ^ (d - 1) * mm A B B d
      - lam ^ (k - 1) * (2 / k.factorial * (1 / k.factorial))) :
    en A B A n < en A B B n := by
  have a := key A B hk hAB hn
  have gp : 0 < gi A B n (k + 1) := by
    unfold gi; rw [ite_eq_left (by omega)]; exact g_pos A B h1 hr (by omega) _
  have b : ∑ d ∈ Ico 1 k, gi A B n (k + d) * mm A B B d ≤
      gi A B n (k + 1) * ∑ d ∈ Ico 1 k, lam ^ (d - 1) * mm A B B d := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mem_Ico] at hd
    have := gi_ratio A B h1 hr n (k + 1) (d - 1)
    rw [show k + 1 + (d - 1) = k + d by omega] at this
    calc _ ≤ _ := mul_le_mul_of_nonneg_right this (mm_nonneg A B B d)
      _ = _ := by ring
  have c := gi_ratio A B h1 hr n (k + 1) (k - 1)
  rw [show k + 1 + (k - 1) = k + k by omega] at c
  have c' := mul_le_mul_of_nonneg_right c
    (by positivity : (0:ℚ) ≤ 2 / k.factorial * (1 / k.factorial))
  have := mul_pos gp hfin
  nlinarith

end two

