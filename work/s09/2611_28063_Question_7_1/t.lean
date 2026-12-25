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

/-! ### Counting overlaps -/

theorem lower_set {N : ℕ} (D : Finset (Fin N)) (h : ∀ x ∈ D, ∀ y, y < x → y ∈ D) (x : Fin N) :
    x ∈ D ↔ (x : ℕ) < D.card := by
  constructor
  · intro hx
    have : Finset.Iic x ⊆ D := by
      intro y hy
      rcases (Finset.mem_Iic.1 hy).lt_or_eq with h1 | h1
      · exact h x hx y h1
      · rwa [h1]
    have := card_le_card this
    rw [Fin.card_Iic] at this; omega
  · intro hx
    by_contra hn
    have : D ⊆ Finset.Iio x := by
      intro y hy
      rw [Finset.mem_Iio]
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with h1 | h1
      · exact hn (h y hy x h1)
      · exact hn (h1 ▸ hy)
    have := card_le_card this
    rw [Fin.card_Iio] at this; omega

theorem lower_iff {N : ℕ} (τ : Perm (Fin N)) (D : Finset (Fin N))
    (h : ∀ x ∈ D, ∀ y, τ y < τ x → y ∈ D) (x : Fin N) : x ∈ D ↔ (τ x : ℕ) < D.card := by
  have := lower_set (D.map τ.toEmbedding) (by
    intro x hx y hy
    rw [Finset.mem_map_equiv] at hx ⊢
    exact h _ hx _ (by simpa using hy)) (τ x)
  rw [card_map] at this
  rw [← this, Finset.mem_map_equiv]; simp

theorem rank_eq {k : ℕ} (U : Perm (Fin k)) {c : ℕ} (hc : c < k) :
    ((range k).filter fun i => ext U i < ext U c).card = ext U c := by
  have h1 : ((range k).filter fun i => ext U i < ext U c).image (ext U) = range (ext U c) := by
    ext y
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨_, h⟩, rfl⟩; exact h
    · intro hy
      have hyk : y < k := lt_trans hy (ext_bound U hc)
      refine ⟨U.symm ⟨y, hyk⟩, ⟨(U.symm _).2, ?_⟩, ?_⟩ <;> rw [ext_lt U (U.symm _).2] <;> simp [hy]
  rw [← card_range (ext U c), ← h1, card_image_of_injOn]
  intro i hi j hj h
  simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hi hj
  exact ext_inj U hi.1 hj.1 h

section overlap
variable {k : ℕ}

theorem occ_ext {U : Perm (Fin k)} {v : ℕ → ℕ} {e : ℕ} (h : occ U v e) {i j : ℕ} (hi : i < k)
    (hj : j < k) : v (e + i) < v (e + j) ↔ ext U i < ext U j := by
  rw [ext_lt U hi, ext_lt U hj, Fin.val_fin_lt]; exact h ⟨i, hi⟩ ⟨j, hj⟩

theorem occ_of_ext {U : Perm (Fin k)} {v : ℕ → ℕ} {e : ℕ}
    (h : ∀ i j, i < k → j < k → (v (e + i) < v (e + j) ↔ ext U i < ext U j)) : occ U v e := by
  intro s t
  have := h s t s.2 t.2
  rwa [ext_lt U s.2, ext_lt U t.2, Fin.val_fin_lt] at this

/-- Probability of `U` at `0` and `V` at `d` in `k+d` observations. -/
noncomputable def pu (U V : Perm (Fin k)) (d : ℕ) : ℚ :=
  ex (k + d) (fun v => ind (occ U v 0) * ind (occ V v d))

open Classical in
/-- The orderings with `U` at `0` and `V` at `d`. -/
noncomputable def cset (U V : Perm (Fin k)) (d : ℕ) : Finset (Perm (Fin (k + d))) :=
  univ.filter fun σ => occ U (ext σ) 0 ∧ occ V (ext σ) d

theorem pu_eq (U V : Perm (Fin k)) (d : ℕ) :
    pu U V d = ((cset U V d).card : ℚ) / (k + d).factorial := by
  unfold pu ex cset
  congr 1
  rw [card_filter]; push_cast
  refine sum_congr rfl fun σ _ => ?_
  rw [← ind_and]; unfold ind; congr

/-- the exclusive positions -/
def ps (k d i : ℕ) : ℕ := if i < d then i else k + (i - d)

theorem exists_phi {d : ℕ} (hd : d < k) (σ : Perm (Fin (k + d))) :
    ∃ τ : Perm (Fin (d + d)), ∀ i j, i < d + d → j < d + d →
      (ext σ (ps k d i) < ext σ (ps k d j) ↔ ext τ i < ext τ j) := by
  refine exists_std (fun i => ext σ (ps k d i)) fun i j hi hj h => ?_
  have h1 : ∀ i < d + d, ps k d i < k + d := by intro i hi; unfold ps; split_ifs <;> omega
  have := ext_inj σ (h1 i hi) (h1 j hj) h
  unfold ps at this
  split_ifs at this <;> omega

/-- the relative order of the exclusive entries -/
noncomputable def phi {d : ℕ} (hd : d < k) (σ : Perm (Fin (k + d))) : Perm (Fin (d + d)) :=
  (exists_phi hd σ).choose

theorem phi_spec {d : ℕ} (hd : d < k) (σ : Perm (Fin (k + d))) {i j : ℕ} (hi : i < d + d)
    (hj : j < d + d) : ext σ (ps k d i) < ext σ (ps k d j) ↔ ext (phi hd σ) i < ext (phi hd σ) j :=
  (exists_phi hd σ).choose_spec i j hi hj

theorem mem_cset {U V : Perm (Fin k)} {d : ℕ} {σ : Perm (Fin (k + d))} :
    σ ∈ cset U V d ↔ occ U (ext σ) 0 ∧ occ V (ext σ) d := by simp [cset]

theorem phi_inj {U V : Perm (Fin k)} {d : ℕ} (hd : d < k) :
    Set.InjOn (phi hd) (cset U V d : Set (Perm (Fin (k + d)))) := by
  intro σ hσ σ' hσ' h
  rw [mem_coe, mem_cset] at hσ hσ'
  have cross : ∀ i j, i < d → k ≤ j → j < k + d →
      ((ext σ i < ext σ j ↔ ext σ' i < ext σ' j) ∧ (ext σ j < ext σ i ↔ ext σ' j < ext σ' i)) := by
    intro i j hi hj hj'
    have e1 : ps k d i = i := by simp [ps, hi]
    have e2 : ps k d (d + (j - k)) = j := by
      unfold ps; rw [ite_eq_right (by omega)]; omega
    have a := phi_spec hd σ (i := i) (j := d + (j - k)) (by omega) (by omega)
    have b := phi_spec hd σ' (i := i) (j := d + (j - k)) (by omega) (by omega)
    have a' := phi_spec hd σ (i := d + (j - k)) (j := i) (by omega) (by omega)
    have b' := phi_spec hd σ' (i := d + (j - k)) (j := i) (by omega) (by omega)
    rw [e1, e2] at a b a' b'
    rw [h] at a a'
    exact ⟨a.trans b.symm, a'.trans b'.symm⟩
  apply perm_eq_of_ext
  intro i j hi hj
  by_cases h1 : i < k ∧ j < k
  · have a := occ_ext hσ.1 h1.1 h1.2
    have b := occ_ext hσ'.1 h1.1 h1.2
    rw [zero_add, zero_add] at a b
    exact a.trans b.symm
  by_cases h2 : d ≤ i ∧ d ≤ j
  · have a := occ_ext hσ.2 (i := i - d) (j := j - d) (by omega) (by omega)
    have b := occ_ext hσ'.2 (i := i - d) (j := j - d) (by omega) (by omega)
    rw [show d + (i - d) = i by omega, show d + (j - d) = j by omega] at a b
    exact a.trans b.symm
  by_cases h3 : i < d
  · exact (cross i j h3 (by omega) hj).1
  · exact (cross j i (by omega) (by omega) hi).2

theorem half_bound (U V : Perm (Fin k)) {d : ℕ} (hd : d < k) :
    (cset U V d).card ≤ (d + d).choose d ∧
    ((∃ c, d ≤ c ∧ c < k ∧ ext U c ≠ ext V (c - d)) →
      2 * (cset U V d).card ≤ (d + d).choose d) := by
  classical
  obtain ⟨p1, hp1⟩ := exists_std (m := d) (ext U) fun i j hi hj h =>
    ext_inj U (by omega) (by omega) h
  obtain ⟨p2, hp2⟩ := exists_std (m := d) (fun i => ext V (k - d + i)) fun i j hi hj h => by
    have := ext_inj V (i := k - d + i) (j := k - d + j) (by omega) (by omega) h; omega
  let Q : Finset (Perm (Fin (d + d))) := univ.filter fun τ => occ p1 (ext τ) 0 ∧ occ p2 (ext τ) d
  have hQ : Q.card = (d + d).choose d := by
    have e1 : ex (d + d) (fun v => ind (occ p1 v 0) * ind (occ p2 v d)) =
        1 / d.factorial * (1 / d.factorial) := by
      nth_rewrite 1 [← ex_occ p1]
      rw [← ex_occ p2, ← ex_block (n := d + d) le_rfl (dep_occ p1 (by omega)) (dep_occ p2 (by omega))]
      refine ex_congr _ fun σ => ?_
      rw [ind_congr (occ_shift p2 _ _ _)]; simp
    have e2 : ex (d + d) (fun v => ind (occ p1 v 0) * ind (occ p2 v d)) =
        (Q.card : ℚ) / (d + d).factorial := by
      unfold ex
      congr 1
      rw [card_filter]; push_cast
      refine sum_congr rfl fun σ _ => ?_
      rw [← ind_and]; unfold ind; congr
    have e3 := Nat.add_choose_mul_factorial_mul_factorial d d
    have : ((d + d).choose d : ℚ) * d.factorial * d.factorial = (d + d).factorial := by
      exact_mod_cast e3
    rw [e2] at e1
    have a1 : (d.factorial : ℚ) ≠ 0 := by positivity
    have a2 : ((d + d).factorial : ℚ) ≠ 0 := by positivity
    field_simp at e1
    have : (Q.card : ℚ) = (d + d).choose d := by
      apply mul_right_cancel₀ (pow_ne_zero 2 a1)
      rw [e1, ← this]; ring
    exact_mod_cast this
  have ps1 : ∀ i < d, ps k d i = i := by intro i hi; simp [ps, hi]
  have ps2 : ∀ i, ps k d (d + i) = k + i := by intro i; simp [ps]
  have memQ : ∀ σ ∈ cset U V d, phi hd σ ∈ Q := by
    intro σ hσ
    rw [mem_cset] at hσ
    simp only [Q, mem_filter, mem_univ, true_and]
    constructor
    · apply occ_of_ext; intro i j hi hj
      rw [zero_add, zero_add, ← phi_spec hd σ (by omega) (by omega), ps1 i hi, ps1 j hj, ← hp1 i j hi hj]
      simpa using occ_ext hσ.1 (i := i) (j := j) (by omega) (by omega)
    · apply occ_of_ext; intro i j hi hj
      rw [← phi_spec hd σ (by omega) (by omega), ps2, ps2, ← hp2 i j hi hj]
      have := occ_ext hσ.2 (i := k - d + i) (j := k - d + j) (by omega) (by omega)
      rwa [show d + (k - d + i) = k + i by omega, show d + (k - d + j) = k + j by omega] at this
  refine ⟨?_, ?_⟩
  · rw [← hQ]
    exact card_le_card_of_injOn _ memQ (phi_inj hd)
  rintro ⟨c, hc1, hc2, hc3⟩
  -- the involution exchanging the two blocks
  let kf : Fin (d + d) → Fin (d + d) := fun i =>
    if h : (i : ℕ) < d then ⟨d + p2.symm (p1 ⟨i, h⟩), by omega⟩
    else ⟨p1.symm (p2 ⟨i - d, by omega⟩), by omega⟩
  have hkf : Function.Involutive kf := by
    intro i
    by_cases h : (i : ℕ) < d
    · apply Fin.ext; simp [kf, h]
    · apply Fin.ext; simp [kf, h]; omega
  let κ : Perm (Fin (d + d)) := hkf.toPerm
  have κ1 : ∀ i (hi : i < d), ext κ i = d + p2.symm (p1 ⟨i, hi⟩) := by
    intro i hi
    rw [ext_lt _ (by omega : i < d + d)]
    simp [κ, kf, hi]
  have κ2 : ∀ i (hi : i < d), ext κ (d + i) = p1.symm (p2 ⟨i, hi⟩) := by
    intro i hi
    rw [ext_lt _ (by omega : d + i < d + d)]
    simp [κ, kf]
  have hmul : ∀ (τ : Perm (Fin (d + d))) i, i < d + d → ext (τ * κ) i = ext τ (ext κ i) := by
    intro τ i hi
    rw [ext_lt _ hi, ext_lt κ hi, ext_lt τ (κ _).2]; rfl
  have memQ2 : ∀ σ ∈ cset U V d, phi hd σ * κ ∈ Q := by
    intro σ hσ
    have := memQ σ hσ
    simp only [Q, mem_filter, mem_univ, true_and] at this ⊢
    constructor
    · apply occ_of_ext; intro i j hi hj
      rw [zero_add, zero_add, hmul _ _ (by omega), hmul _ _ (by omega), κ1 i hi, κ1 j hj,
        occ_ext this.2 (p2.symm _).2 (p2.symm _).2, ext_lt p2 (p2.symm _).2,
        ext_lt p2 (p2.symm _).2, ext_lt p1 hi, ext_lt p1 hj]
      simp
    · apply occ_of_ext; intro i j hi hj
      have h1 := occ_ext this.1 (p1.symm (p2 ⟨i, hi⟩)).2 (p1.symm (p2 ⟨j, hj⟩)).2
      rw [zero_add, zero_add] at h1
      rw [hmul _ _ (by omega), hmul _ _ (by omega), κ2 i hi, κ2 j hj, h1,
        ext_lt p1 (p1.symm _).2, ext_lt p1 (p1.symm _).2, ext_lt p2 hi, ext_lt p2 hj]
      simp
  have disj : ∀ σ ∈ cset U V d, ∀ σ' ∈ cset U V d, phi hd σ' ≠ phi hd σ * κ := by
    intro σ hσ σ' hσ' heq
    rw [mem_cset] at hσ hσ'
    let L : Finset (Fin (d + d)) := univ.filter fun p => ext σ (ps k d p) < ext σ c
    have side1 : ∀ s : Perm (Fin (k + d)), occ U (ext s) 0 → ∀ i < d,
        (ext s (ps k d i) < ext s c ↔ ext U i < ext U c) := by
      intro s hs i hi
      rw [ps1 i hi]
      simpa using occ_ext hs (i := i) (j := c) (by omega) (by omega)
    have side2 : ∀ s : Perm (Fin (k + d)), occ V (ext s) d → ∀ i < d,
        (ext s (ps k d (d + i)) < ext s c ↔ ext V (k - d + i) < ext V (c - d)) := by
      intro s hs i hi
      rw [ps2]
      have := occ_ext hs (i := k - d + i) (j := c - d) (by omega) (by omega)
      rwa [show d + (k - d + i) = k + i by omega, show d + (c - d) = c by omega] at this
    have L' : ∀ p : Fin (d + d), p ∈ L ↔ ext σ' (ps k d p) < ext σ' c := by
      intro p
      simp only [L, mem_filter, mem_univ, true_and]
      by_cases hp : (p : ℕ) < d
      · rw [side1 σ hσ.1 p hp, side1 σ' hσ'.1 p hp]
      · have e : (p : ℕ) = d + (p - d) := by omega
        rw [e, side2 σ hσ.2 _ (by omega), side2 σ' hσ'.2 _ (by omega)]
    have l1 : ∀ p, p ∈ L ↔ (phi hd σ p : ℕ) < L.card := lower_iff _ L (by
      intro x hx y hy
      simp only [L, mem_filter, mem_univ, true_and] at hx ⊢
      refine lt_trans ?_ hx
      rw [phi_spec hd σ y.2 x.2, ext_lt _ y.2, ext_lt _ x.2]; exact hy)
    have l2 : ∀ p, p ∈ L ↔ (phi hd σ' p : ℕ) < L.card := lower_iff _ L (by
      intro x hx y hy
      rw [L'] at hx ⊢
      refine lt_trans ?_ hx
      rw [phi_spec hd σ' y.2 x.2, ext_lt _ y.2, ext_lt _ x.2]; exact hy)
    have l3 : ∀ p, p ∈ L ↔ κ p ∈ L := by
      intro p; rw [l2, l1, heq]; rfl
    have cardeq : ((range d).filter fun i => ext U i < ext U c).card =
        ((range d).filter fun i => ext V (k - d + i) < ext V (c - d)).card := by
      refine card_bij (fun i hi => (p2.symm (p1 ⟨i, by
        rw [mem_filter, mem_range] at hi; exact hi.1⟩) : ℕ)) ?_ ?_ ?_
      · intro i hi
        rw [mem_filter, mem_range] at hi ⊢
        refine ⟨(p2.symm _).2, ?_⟩
        rw [← side2 σ hσ.2 _ (p2.symm _).2]
        have a : (⟨i, by omega⟩ : Fin (d + d)) ∈ L := by
          simp only [L, mem_filter, mem_univ, true_and]
          rw [side1 σ hσ.1 i hi.1]; exact hi.2
        rw [l3] at a
        simp only [L, mem_filter, mem_univ, true_and] at a
        have b := κ1 i hi.1
        rw [ext_lt _ (by omega : i < d + d)] at b
        rwa [b] at a
      · intro i hi j hj h
        have := p1.injective (p2.symm.injective (Fin.ext h))
        simpa using this
      · intro j hj
        rw [mem_filter, mem_range] at hj
        have a : (⟨d + j, by omega⟩ : Fin (d + d)) ∈ L := by
          simp only [L, mem_filter, mem_univ, true_and]
          rw [side2 σ hσ.2 j hj.1]; exact hj.2
        rw [l3] at a
        simp only [L, mem_filter, mem_univ, true_and] at a
        have b := κ2 j hj.1
        rw [ext_lt _ (by omega : d + j < d + d)] at b
        rw [b, side1 σ hσ.1 _ (p1.symm _).2] at a
        refine ⟨p1.symm (p2 ⟨j, hj.1⟩), ?_, ?_⟩
        · rw [mem_filter, mem_range]; exact ⟨(p1.symm _).2, a⟩
        · simp
    have r1 := rank_eq U hc2
    have r2 := rank_eq V (c := c - d) (by omega)
    have s1 : ((range k).filter fun i => ext U i < ext U c).card =
        ((range d).filter fun i => ext U i < ext U c).card +
        ((range (k - d)).filter fun i => ext V i < ext V (c - d)).card := by
      conv_lhs => rw [show k = d + (k - d) by omega]
      simp only [card_filter]
      rw [sum_range_add]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have a := occ_ext hσ.1 (i := d + i) (j := c) (by omega) (by omega)
      have b := occ_ext hσ.2 (i := i) (j := c - d) (by omega) (by omega)
      rw [show d + (c - d) = c by omega] at b
      rw [zero_add, zero_add] at a
      simp only [← a, ← b]
    have s2 : ((range k).filter fun i => ext V i < ext V (c - d)).card =
        ((range (k - d)).filter fun i => ext V i < ext V (c - d)).card +
        ((range d).filter fun i => ext V (k - d + i) < ext V (c - d)).card := by
      conv_lhs => rw [show k = (k - d) + d by omega]
      simp only [card_filter]
      rw [sum_range_add]
    apply hc3
    omega
  have hu : ((cset U V d).image (phi hd) ∪ (cset U V d).image fun σ => phi hd σ * κ) ⊆ Q := by
    intro τ hτ
    rcases mem_union.1 hτ with h | h <;> obtain ⟨σ, h1, rfl⟩ := mem_image.1 h
    exacts [memQ σ h1, memQ2 σ h1]
  have := card_le_card hu
  rw [card_union_of_disjoint, card_image_of_injOn (phi_inj hd), card_image_of_injOn, hQ] at this
  · omega
  · intro a ha b hb h
    exact phi_inj hd ha hb (mul_right_cancel h)
  · rw [disjoint_left]
    intro τ h1 h2
    obtain ⟨σ', a1, rfl⟩ := mem_image.1 h1
    obtain ⟨σ, a2, h3⟩ := mem_image.1 h2
    exact disj σ a2 σ' a1 h3.symm

end overlap
end Swarm
