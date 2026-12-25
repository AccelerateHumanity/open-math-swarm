import Mathlib

/-!
# The refined constant term for Boolean permutations is not 3

A. Hardt, R. Hodges, H. Yin, *The record statistic and forward stability of Schubert products*,
arXiv:2604.02964, Conjecture 7.7(a), predicts `E[FS(u,v)] = n + 3 + o(1)` for independent uniform
Boolean permutations `u, v` in `S_n`.  This file disproves it: the mean of `E[FS(u,v)] - n` over
long ranges of `n` cannot exceed `5/2`.

Permutations are written on positions `1, 2, 3, ...` exactly as in the paper: `S_n` is the set of
permutations of `ℕ` fixing `0` and every `k > n`, so that `S_n ⊆ S_{n+1}`.
-/

namespace Swarm

open Filter Topology Equiv

/-- The symmetric group `S_n`, as the set of permutations of `ℕ` that fix every number outside
`{1, ..., n}`. In particular `S_n ⊆ S_{n+1}`, as in the paper. -/
def symm (n : ℕ) : Set (Perm ℕ) := {w | ∀ k, (k < 1 ∨ n < k) → w k = k}

/-- The simple transposition `s_i = (i  i+1)`. -/
def simple (i : ℕ) : Perm ℕ := Equiv.swap i (i + 1)

/-- The set `B_n` of Boolean permutations in `S_n`: those that can be written as a product of
simple transpositions `s_i` (`1 ≤ i ≤ n - 1`) in which no generator appears more than once. -/
def boolean (n : ℕ) : Set (Perm ℕ) :=
  {w | w ∈ symm n ∧ ∃ l : List ℕ, l.Nodup ∧ (∀ i ∈ l, 1 ≤ i ∧ i + 1 ≤ n) ∧
    (l.map simple).prod = w}

/-- `FS(w) = min {n ≥ 1 | w ∈ S_n}`. -/
noncomputable def FS₁ (w : Perm ℕ) : ℕ := sInf {n | 1 ≤ n ∧ w ∈ symm n}

/-- `Λ_i(w)`: the number of positions `j ≥ i` that are not records (left-to-right maxima) of `w`,
that is, for which some earlier position `j'` has `w(j') > w(j)`. -/
noncomputable def Lam (i : ℕ) (w : Perm ℕ) : ℕ :=
  {j | i ≤ j ∧ ∃ j', 1 ≤ j' ∧ j' < j ∧ w j' > w j}.ncard

/-- The forward stability of the pair `(u, v)`, given by the Hardt-Wallach formula, equation (1.2)
of the paper: the maximum of `Λ_i(u) + Λ_i(v) + i - 1` over `1 ≤ i ≤ 1 + max(FS(u), FS(v))`. -/
noncomputable def FS (u v : Perm ℕ) : ℕ :=
  (Finset.Icc 1 (1 + max (FS₁ u) (FS₁ v))).sup fun i => Lam i u + Lam i v + i - 1

/-- `E[FS(u, v)]` for `u, v` independent and uniform in `B_n`: the average of `FS(u, v)` over the
finite set `B_n × B_n`. -/
noncomputable def meanFS (n : ℕ) : ℝ :=
  (∑ᶠ p ∈ boolean n ×ˢ boolean n, (FS p.1 p.2 : ℝ)) / ((boolean n ×ˢ boolean n).ncard : ℝ)

/-- Conjecture 7.7(a) of arXiv:2604.02964 (Boolean, refined constant term): if `u, v` are
independent and uniform in `B_n`, then `E[FS(u, v)] = n + 3 + o(1)` as `n → ∞`. -/
def Statement : Prop :=
  Tendsto (fun n : ℕ => meanFS n - ((n : ℝ) + 3)) atTop (𝓝 0)

/-! ### Recursive description of the Boolean permutations -/

open Classical in
/-- `A m` is `B_{m+1}` as a finite set, generated recursively. -/
noncomputable def A : ℕ → Finset (Perm ℕ)
  | 0 => {1}
  | m + 1 => A m ∪ (A m).image (fun c => simple (m + 1) * c)
      ∪ (A m).image (fun c => c * simple (m + 1))

lemma simple_mem_symm {i n : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ n) : simple i ∈ symm n := by
  intro k hk
  unfold simple
  apply Equiv.swap_apply_of_ne_of_ne <;> omega

lemma mul_mem_symm {n : ℕ} {a b : Perm ℕ} (ha : a ∈ symm n) (hb : b ∈ symm n) :
    a * b ∈ symm n := by
  intro k hk
  rw [Perm.mul_apply, hb k hk, ha k hk]

lemma symm_mono {n m : ℕ} (h : n ≤ m) : symm n ⊆ symm m := by
  intro w hw k hk
  exact hw k (by omega)

lemma prod_mem_symm {n : ℕ} (l : List ℕ) (h : ∀ i ∈ l, 1 ≤ i ∧ i + 1 ≤ n) :
    (l.map simple).prod ∈ symm n := by
  induction l with
  | nil => intro k _; simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_mem_symm (simple_mem_symm (h a (by simp)).1 (h a (by simp)).2)
      (ih fun i hi => h i (by simp [hi]))

lemma simple_comm {i j : ℕ} (h : i + 1 < j) : Commute (simple i) (simple j) := by
  unfold simple Commute SemiconjBy
  ext x
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- `w` is a product of distinct generators among `s_1, ..., s_m`. -/
def IsB (m : ℕ) (w : Perm ℕ) : Prop :=
  ∃ l : List ℕ, l.Nodup ∧ (∀ i ∈ l, 1 ≤ i ∧ i ≤ m) ∧ (l.map simple).prod = w

lemma comm_prod {m : ℕ} (l : List ℕ) (h : ∀ i ∈ l, i < m) :
    Commute (l.map simple).prod (simple (m + 1)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (simple_comm (by have := h a (by simp); omega)).mul_left
      (ih fun i hi => h i (by simp [hi]))

lemma mem_A (m : ℕ) (w : Perm ℕ) : w ∈ A m ↔ IsB m w := by
  classical
  induction m generalizing w with
  | zero =>
    simp only [A, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], by simp, by simp, by simp⟩
    · rintro ⟨l, -, h, rfl⟩
      cases l with
      | nil => simp
      | cons a l => have := h a (by simp); omega
  | succ m ih =>
    simp only [A, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h | ⟨c, h, rfl⟩) | ⟨c, h, rfl⟩)
      · obtain ⟨l, h1, h2, h3⟩ := (ih _).1 h
        exact ⟨l, h1, fun i hi => ⟨(h2 i hi).1, by have := (h2 i hi).2; omega⟩, h3⟩
      · obtain ⟨l, h1, h2, h3⟩ := (ih _).1 h
        have hn : m + 1 ∉ l := fun hi => by have := (h2 _ hi).2; omega
        refine ⟨(m + 1) :: l, List.nodup_cons.2 ⟨hn, h1⟩, ?_, by simp [h3]⟩
        intro i hi
        rcases List.mem_cons.1 hi with rfl | hi
        · omega
        · have := h2 i hi; omega
      · obtain ⟨l, h1, h2, h3⟩ := (ih _).1 h
        have hn : m + 1 ∉ l := fun hi => by have := (h2 _ hi).2; omega
        refine ⟨l ++ [m + 1], ?_, ?_, by simp [h3]⟩
        · rw [List.nodup_append]
          refine ⟨h1, by simp, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          subst hab; subst hb; exact hn ha
        · intro i hi
          rcases List.mem_append.1 hi with hi | hi
          · have := h2 i hi; omega
          · simp only [List.mem_singleton] at hi; omega
    · rintro ⟨l, h1, h2, rfl⟩
      by_cases hm : m + 1 ∈ l
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
        have hnd := h1
        rw [List.nodup_middle, List.nodup_cons] at hnd
        obtain ⟨hn, hnd⟩ := hnd
        have hle : ∀ i ∈ l₁ ++ l₂, 1 ≤ i ∧ i ≤ m := by
          intro i hi
          have hi' : i ∈ l₁ ++ (m + 1) :: l₂ := by
            rcases List.mem_append.1 hi with h | h <;> simp [h]
          have h3 := h2 i hi'
          have : i ≠ m + 1 := fun e => hn (e ▸ hi)
          omega
        have hc : ((l₁ ++ l₂).map simple).prod ∈ A m := (ih _).2 ⟨_, hnd, hle, rfl⟩
        by_cases hm1 : m ∈ l₁
        · -- then `m ∉ l₂`
          right
          refine ⟨_, hc, ?_⟩
          have h5 : ∀ i ∈ l₂, i < m := by
            intro i hi
            have := hle i (by simp [hi])
            have hne : i ≠ m := by
              rintro rfl
              exact (List.nodup_append.1 hnd).2.2 _ hm1 _ hi rfl
            omega
          simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_assoc]
          rw [(comm_prod l₂ h5).eq]
        · left; right
          refine ⟨_, hc, ?_⟩
          have h5 : ∀ i ∈ l₁, i < m := by
            intro i hi
            have := hle i (by simp [hi])
            have hne : i ≠ m := by rintro rfl; exact hm1 hi
            omega
          simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
          rw [← mul_assoc, ← mul_assoc, (comm_prod l₁ h5).eq]
      · left; left
        refine (ih _).2 ⟨l, h1, fun i hi => ⟨(h2 i hi).1, ?_⟩, rfl⟩
        have := (h2 i hi).2
        have : i ≠ m + 1 := fun e => hm (e ▸ hi)
        omega

lemma boolean_eq (m : ℕ) : boolean (m + 1) = ↑(A m) := by
  ext w
  rw [Finset.mem_coe, mem_A]
  constructor
  · rintro ⟨-, l, h1, h2, h3⟩
    exact ⟨l, h1, fun i hi => by have := h2 i hi; omega, h3⟩
  · rintro ⟨l, h1, h2, h3⟩
    have h4 : ∀ i ∈ l, 1 ≤ i ∧ i + 1 ≤ m + 1 := fun i hi => by have := h2 i hi; omega
    exact ⟨h3 ▸ prod_mem_symm l h4, l, h1, h4, h3⟩

lemma A_symm {m : ℕ} {w : Perm ℕ} (h : w ∈ A m) : w ∈ symm (m + 1) := by
  have : w ∈ boolean (m + 1) := by rw [boolean_eq]; exact h
  exact this.1

/-! ### Elementary facts about elements of `S_n` -/

lemma symm_le {n : ℕ} {w : Perm ℕ} (h : w ∈ symm n) {k : ℕ} (hk : k ≤ n) : w k ≤ n := by
  by_contra hc
  have h1 : w (w k) = w k := h _ (by omega)
  have h2 : w k = k := w.injective h1
  omega

/-- position `j` is not a record -/
def NR (w : Perm ℕ) (j : ℕ) : Prop := ∃ j', 1 ≤ j' ∧ j' < j ∧ w j' > w j

open Classical in
/-- indicator that `j` is not a record -/
noncomputable def chi (w : Perm ℕ) (j : ℕ) : ℤ := if NR w j then 1 else 0

lemma chi_cases (w : Perm ℕ) (j : ℕ) : chi w j = 0 ∨ chi w j = 1 := by
  unfold chi; split_ifs <;> simp

lemma chi_congr {w w' : Perm ℕ} {j : ℕ} (h : NR w j ↔ NR w' j) : chi w j = chi w' j := by
  unfold chi
  by_cases hh : NR w' j
  · rw [ite_eq_left hh, ite_eq_left (h.2 hh)]
  · rw [ite_eq_right hh, ite_eq_right (fun h' => hh (h.1 h'))]

lemma not_NR_of_gt {n : ℕ} {w : Perm ℕ} (h : w ∈ symm n) {j : ℕ} (hj : n < j) : ¬ NR w j := by
  rintro ⟨k, h1, h2, h3⟩
  rw [h j (Or.inr hj)] at h3
  by_cases hk : k ≤ n
  · have := symm_le h hk; omega
  · rw [h k (Or.inr (by omega))] at h3; omega

/-- The last position is a non-record iff it is not fixed. -/
lemma chi_last {n : ℕ} (hn : 1 ≤ n) {w : Perm ℕ} (h : w ∈ symm n) :
    chi w n = if w n = n then 0 else 1 := by
  unfold chi
  by_cases hw : w n = n
  · rw [ite_eq_left hw, ite_eq_right]
    rintro ⟨k, h1, h2, h3⟩
    have := symm_le h (show k ≤ n by omega); omega
  · rw [ite_eq_right hw, ite_eq_left]
    have h0 := h 0 (by omega)
    have h1 : w (w.symm n) = n := w.apply_symm_apply n
    have h2 := symm_le h (le_refl n)
    refine ⟨w.symm n, ?_, ?_, by rw [h1]; omega⟩
    · by_contra hc
      have : w.symm n = 0 := by omega
      rw [this] at h1; omega
    · by_contra hc
      rcases Nat.lt_or_ge n (w.symm n) with h4 | h4
      · have := h _ (Or.inr h4); omega
      · have : w.symm n = n := by omega
        rw [this] at h1; exact hw h1

lemma simple_left (n : ℕ) : simple n n = n + 1 := by simp [simple]
lemma simple_right (n : ℕ) : simple n (n + 1) = n := by simp [simple]
lemma simple_other {n k : ℕ} (h1 : k ≠ n) (h2 : k ≠ n + 1) : simple n k = k := by
  unfold simple; exact Equiv.swap_apply_of_ne_of_ne h1 h2

/-- `s_n c` has the same records as `c` in positions `≤ n`. -/
lemma chi_left {n : ℕ} {c : Perm ℕ} (h : c ∈ symm n) {j : ℕ} (hj : j ≤ n) :
    chi (simple n * c) j = chi c j := by
  have key : ∀ x y, x ≤ n → y ≤ n → (simple n x > simple n y ↔ x > y) := by
    intro x y hx hy
    simp only [simple, Equiv.swap_apply_def]
    split_ifs <;> omega
  apply chi_congr
  unfold NR
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    exact ⟨k, h1, h2, (key _ _ (symm_le h (by omega)) (symm_le h hj)).1 h3⟩
  · rintro ⟨k, h1, h2, h3⟩
    exact ⟨k, h1, h2, (key _ _ (symm_le h (by omega)) (symm_le h hj)).2 h3⟩

/-- `c s_n` has the same records as `c` in positions `< n`. -/
lemma chi_right {n : ℕ} (c : Perm ℕ) {j : ℕ} (hj : j < n) :
    chi (c * simple n) j = chi c j := by
  have key : ∀ x, x < n → (c * simple n) x = c x := by
    intro x hx
    rw [Perm.mul_apply, simple_other (by omega) (by omega)]
  apply chi_congr
  unfold NR
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    exact ⟨k, h1, h2, by rwa [key k (by omega), key j hj] at h3⟩
  · rintro ⟨k, h1, h2, h3⟩
    exact ⟨k, h1, h2, by rwa [key k (by omega), key j hj]⟩

/-- `c s_n` has a record in position `n`. -/
lemma chi_right_n {n : ℕ} {c : Perm ℕ} (h : c ∈ symm n) : chi (c * simple n) n = 0 := by
  unfold chi
  rw [ite_eq_right]
  rintro ⟨k, h1, h2, h3⟩
  rw [Perm.mul_apply, Perm.mul_apply, simple_left, simple_other (by omega) (by omega),
    h (n + 1) (by omega)] at h3
  have := symm_le h (show k ≤ n by omega); omega

lemma left_last {n : ℕ} {c : Perm ℕ} (h : c ∈ symm n) : (simple n * c) (n + 1) = n := by
  rw [Perm.mul_apply, h (n + 1) (by omega), simple_right]

lemma right_last {n : ℕ} {c : Perm ℕ} : (c * simple n) (n + 1) = c n := by
  rw [Perm.mul_apply, simple_right]

/-! ### Transfer identity -/

/-- Sums over `B_{n+1}` in terms of sums over `B_n`. -/
lemma sum_succ (m : ℕ) (Φ : Perm ℕ → ℝ) :
    ∑ w ∈ A (m + 1), Φ w = ∑ c ∈ A m, (Φ c + Φ (simple (m + 1) * c)
      + if c (m + 1) = m + 1 then 0 else Φ (c * simple (m + 1))) := by
  classical
  set s := simple (m + 1) with hs
  have hset : A (m + 1) = (A m ∪ (A m).image (fun c => s * c))
      ∪ ((A m).filter (fun c => ¬ c (m + 1) = m + 1)).image (fun c => c * s) := by
    ext w
    simp only [A, Finset.mem_union, Finset.mem_image, Finset.mem_filter, ← hs]
    constructor
    · rintro (h | ⟨c, hc, rfl⟩)
      · exact Or.inl h
      · by_cases hf : c (m + 1) = m + 1
        · left; right
          refine ⟨c, hc, ?_⟩
          -- `c` fixes `m+1` and `m+2`, hence commutes with `s`
          have h2 : c (m + 1 + 1) = m + 1 + 1 := A_symm hc _ (by omega)
          ext x
          simp only [Perm.mul_apply]
          by_cases h3 : x = m + 1
          · subst h3; rw [hf, hs, simple_left, h2]
          by_cases h4 : x = m + 1 + 1
          · subst h4; rw [h2, hs, simple_right, hf]
          · rw [hs, simple_other h3 h4, simple_other]
            · intro e; exact h3 (c.injective (e.trans hf.symm))
            · intro e; exact h4 (c.injective (e.trans h2.symm))
        · right; exact ⟨c, ⟨hc, hf⟩, rfl⟩
    · rintro (h | ⟨c, ⟨hc, -⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, hc, rfl⟩
  have d1 : Disjoint (A m) ((A m).image (fun c => s * c)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw'
    have h1 := A_symm hw (m + 1 + 1) (by omega)
    have h2 := left_last (A_symm hc)
    simp only [← hs] at h2
    omega
  have d2 : Disjoint (A m ∪ (A m).image (fun c => s * c))
      (((A m).filter (fun c => ¬ c (m + 1) = m + 1)).image (fun c => c * s)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw'
    obtain ⟨hc, hf⟩ := Finset.mem_filter.1 hc
    have h3 : (c * s) (m + 1 + 1) = c (m + 1) := right_last
    have h4 := symm_le (A_symm hc) (le_refl (m + 1))
    rcases Finset.mem_union.1 hw with hw | hw
    · have h1 := A_symm hw (m + 1 + 1) (by omega)
      omega
    · obtain ⟨c', hc', he⟩ := Finset.mem_image.1 hw
      have h2 := left_last (A_symm hc')
      simp only [← hs] at h2
      rw [he] at h2
      omega
  rw [hset, Finset.sum_union d2, Finset.sum_union d1,
    Finset.sum_image (fun a _ b _ h => mul_left_cancel h),
    Finset.sum_image (fun a _ b _ h => mul_right_cancel h), Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c (m + 1) = m + 1 <;> simp [h]

/-! ### The reflected walk -/

/-- The reflected walk with increments `χ_j(u) + χ_j(v) - 1`. -/
noncomputable def W (u v : Perm ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => max 0 (W u v k + chi u (k + 1) + chi v (k + 1) - 1)

lemma W_nonneg (u v : Perm ℕ) (k : ℕ) : 0 ≤ W u v k := by
  cases k <;> simp [W]

lemma W_congr {u u' v v' : Perm ℕ} {k : ℕ} (hu : ∀ j ≤ k, chi u j = chi u' j)
    (hv : ∀ j ≤ k, chi v j = chi v' j) : W u v k = W u' v' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [W]
    rw [ih (fun j hj => hu j (by omega)) (fun j hj => hv j (by omega)), hu _ le_rfl, hv _ le_rfl]

lemma W_ge (u v : Perm ℕ) (k i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k + 1) :
    ∑ j ∈ Finset.Icc i k, chi u j + ∑ j ∈ Finset.Icc i k, chi v j - (k + 1 - i) ≤ W u v k := by
  induction k with
  | zero =>
    have : i = 1 := by omega
    subst this; simp [W]
  | succ k ih =>
    rcases Nat.lt_or_ge (k + 1) i with h | h
    · have : i = k + 1 + 1 := by omega
      subst this
      have := W_nonneg u v (k + 1)
      simp
      exact this
    · have := ih h
      rw [Finset.sum_Icc_succ_top h, Finset.sum_Icc_succ_top h]
      simp only [W]
      push_cast
      refine le_trans ?_ (le_max_right _ _)
      linarith

lemma Lam_eq {n : ℕ} {w : Perm ℕ} (h : w ∈ symm n) (i : ℕ) :
    (Lam i w : ℤ) = ∑ j ∈ Finset.Icc i n, chi w j := by
  classical
  have : {j | i ≤ j ∧ ∃ j', 1 ≤ j' ∧ j' < j ∧ w j' > w j}
      = ↑((Finset.Icc i n).filter (NR w)) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      by_contra hc
      exact not_NR_of_gt h (by omega) h2
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  unfold Lam
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  unfold chi
  split_ifs <;> simp

lemma FS_le {n : ℕ} (hn : 1 ≤ n) {u v : Perm ℕ} (hu : u ∈ symm n) (hv : v ∈ symm n) :
    (FS u v : ℤ) ≤ n + W u v n := by
  have h1 : FS₁ u ≤ n := Nat.sInf_le ⟨hn, hu⟩
  have h2 : FS₁ v ≤ n := Nat.sInf_le ⟨hn, hv⟩
  have h0 := W_nonneg u v n
  have : FS u v ≤ (n + W u v n).toNat := by
    unfold FS
    apply Finset.sup_le
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h3 : i ≤ n + 1 := by
      have := max_le h1 h2; omega
    have h4 := W_ge u v n i hi.1 h3
    rw [← Lam_eq hu, ← Lam_eq hv] at h4
    omega
  omega

/-! ### The Lyapunov certificate -/

local notation "φ" => Real.goldenRatio

lemma phi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq

lemma phi_lo : (1.6 : ℝ) < φ := by
  have := phi_sq; have := Real.goldenRatio_pos; nlinarith

lemma phi_hi : φ < 1.62 := by
  have := phi_sq; have := Real.goldenRatio_pos; nlinarith

/-- The test function; `p, q` are the indicators at the last position, `r` the reflected walk. -/
noncomputable def G (p q : ℤ) (r : ℝ) : ℝ :=
  if p = 0 then
    if q = 0 then 1 / 2 * r * (r + 1) - r + 1 / 4
    else φ / 2 * r * (r + 1) - 3 / 4 * r + 1 / 2
  else
    if q = 0 then φ / 2 * r * (r + 1) - 3 / 4 * r + 1 / 2
    else (φ + 1) / 2 * r * (r + 1) + 1 / 2 * r + 2

lemma G_nonneg (p q : ℤ) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ G p q r := by
  have h1 := phi_lo
  have h2 : 0 ≤ (φ - 1.6) * r := mul_nonneg (by linarith) hr
  have h3 : 0 ≤ (φ - 1.6) * r * r := mul_nonneg h2 hr
  unfold G
  split_ifs <;> nlinarith [sq_nonneg (r - 1 / 2)]

/-- One step of the reflected walk. -/
noncomputable def stp (r a b : ℤ) : ℤ := max 0 (r + a + b - 1)

lemma stp_pos {r a b : ℤ} (h : 1 ≤ r + a + b) : stp r a b = r + a + b - 1 := by
  unfold stp; exact max_eq_right (by omega)

/-- Sum over the (two or three) successors of a permutation whose last indicator is `p`:
the arguments of `f` are the final value of the indicator at `n` and the indicator at `n+1`. -/
noncomputable def S (p : ℤ) (f : ℤ → ℤ → ℝ) : ℝ := f p 0 + f p 1 + if p = 0 then 0 else f 0 1

lemma pow4_of_sq {x : ℝ} (h : x ^ 2 = x + 1) : x ^ 4 = 3 * x + 2 := by
  linear_combination (x ^ 2 + x + 2) * h

lemma phi4 : φ ^ 4 = 3 * φ + 2 := pow4_of_sq phi_sq

lemma pow_aux1 (x : ℝ) (m : ℕ) : (x ^ 4) ^ m = (x ^ (2 * m)) ^ 2 := by
  rw [← pow_mul, ← pow_mul]; congr 1; ring

lemma pow_aux2 {x : ℝ} (hx : 0 < x) (m : ℕ) (a : ℝ) :
    x ^ 4 * a - 1 / 4 * ((x ^ 4) ^ m / x ^ 2)
      = (a / (x ^ 4) ^ m - 1 / (4 * x ^ 2 * x ^ 4)) * (x ^ 4) ^ (m + 1) := by
  have hp : 0 < (x ^ 4) ^ m := by positivity
  rw [pow_succ (x ^ 4) m]
  revert hp
  generalize (x ^ 4) ^ m = y
  intro hp
  field_simp

/-- The drift inequality. -/
lemma cert (p q r : ℤ) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) (hr : 0 ≤ r) :
    S p (fun a p' => S q (fun b q' => G p' q' (stp r a b)))
      ≤ φ ^ 4 * G p q r - (stp r p q : ℤ) + 5 / 2 := by
  have h1 := phi_lo
  have h2 := phi_hi
  have h3 := phi_sq
  rw [phi4]
  rcases eq_or_lt_of_le hr with h0 | h0
  · subst h0
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      norm_num [S, G, stp] <;> nlinarith
  · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
    have h4 : 0 ≤ (φ - 1.6) * (r - 1) := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ (1.62 - φ) * ((r : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    have h6 : φ ^ 2 * r = (φ + 1) * r := by rw [h3]
    have h7 : φ ^ 2 * r ^ 2 = (φ + 1) * r ^ 2 := by rw [h3]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp only [S, one_ne_zero, ite_true, ite_false] <;>
      (repeat rw [stp_pos (by omega)]) <;>
      simp only [G, one_ne_zero, ite_true, ite_false] <;> push_cast <;> nlinarith

/-! ### Assembling the recursion -/

/-- The total of the test function over `B_n × B_n`, `n = m + 1`. -/
noncomputable def U (m : ℕ) : ℝ :=
  ∑ u ∈ A m, ∑ v ∈ A m, G (chi u (m + 1)) (chi v (m + 1)) (W u v m)

/-- The total of the reflected walk over `B_n × B_n`, `n = m + 1`. -/
noncomputable def R (m : ℕ) : ℝ := ∑ u ∈ A m, ∑ v ∈ A m, (W u v (m + 1) : ℝ)

lemma U_nonneg (m : ℕ) : 0 ≤ U m :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    G_nonneg _ _ _ (by exact_mod_cast W_nonneg u v m)

/-- The indicators of the three kinds of successor of `c`. -/
lemma succ_sum {m : ℕ} {c : Perm ℕ} (hc : c ∈ A m) (Ψ : (ℕ → ℤ) → ℤ → ℤ → ℝ)
    (hΨ : ∀ f g a b, (∀ j ≤ m, f j = g j) → Ψ f a b = Ψ g a b) :
    (fun w => Ψ (chi w) (chi w (m + 1)) (chi w (m + 2))) c
      + (fun w => Ψ (chi w) (chi w (m + 1)) (chi w (m + 2))) (simple (m + 1) * c)
      + (if c (m + 1) = m + 1 then 0 else
          (fun w => Ψ (chi w) (chi w (m + 1)) (chi w (m + 2))) (c * simple (m + 1)))
      = S (chi c (m + 1)) (fun a p => Ψ (chi c) a p) := by
  have h := A_symm hc
  have e1 : chi c (m + 2) = 0 := by
    unfold chi; rw [ite_eq_right (not_NR_of_gt h (by omega))]
  have e2 : chi (simple (m + 1) * c) (m + 2) = 1 := by
    rw [chi_last (by omega) (mul_mem_symm (simple_mem_symm (by omega) (by omega))
      (symm_mono (by omega) h)), ite_eq_right]
    have := left_last h
    change ¬ (simple (m + 1) * c) (m + 1 + 1) = m + 1 + 1
    omega
  have e3 := chi_left h (le_refl (m + 1))
  have e4 := chi_right_n h
  have e0 := chi_last (by omega) h
  have e6 : Ψ (chi (simple (m + 1) * c)) = Ψ (chi c) := by
    funext a b; exact hΨ _ _ _ _ fun j hj => chi_left h (by omega)
  have e7 : Ψ (chi (c * simple (m + 1))) = Ψ (chi c) := by
    funext a b; exact hΨ _ _ _ _ fun j hj => chi_right c (by omega)
  simp only [e1, e2, e3, e4, e6, e7, S]
  by_cases hf : c (m + 1) = m + 1
  · rw [ite_eq_left hf] at e0
    simp [hf, e0]
  · rw [ite_eq_right hf] at e0
    have e5 : chi (c * simple (m + 1)) (m + 2) = 1 := by
      rw [chi_last (by omega) (mul_mem_symm (symm_mono (by omega) h)
        (simple_mem_symm (by omega) (by omega))), ite_eq_right]
      have := right_last (n := m + 1) (c := c)
      have h4 := symm_le h (le_refl (m + 1))
      change ¬ (c * simple (m + 1)) (m + 1 + 1) = m + 1 + 1
      omega
    simp [hf, e0, e5]

/-- the reflected walk as a function of the indicator sequences -/
noncomputable def WW (f g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => max 0 (WW f g k + f (k + 1) + g (k + 1) - 1)

lemma WW_eq (u v : Perm ℕ) (k : ℕ) : WW (chi u) (chi v) k = W u v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [WW, W, ih]

lemma WW_congr {f f' g g' : ℕ → ℤ} {k : ℕ} (hu : ∀ j ≤ k, f j = f' j)
    (hv : ∀ j ≤ k, g j = g' j) : WW f g k = WW f' g' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [WW]
    rw [ih (fun j hj => hu j (by omega)) (fun j hj => hv j (by omega)), hu _ le_rfl, hv _ le_rfl]

lemma sum_S {m : ℕ} (Ψ : (ℕ → ℤ) → ℤ → ℤ → ℝ)
    (hΨ : ∀ f g a b, (∀ j ≤ m, f j = g j) → Ψ f a b = Ψ g a b) :
    ∑ w ∈ A (m + 1), Ψ (chi w) (chi w (m + 1)) (chi w (m + 2))
      = ∑ c ∈ A m, S (chi c (m + 1)) (fun a p => Ψ (chi c) a p) := by
  rw [sum_succ m (fun w => Ψ (chi w) (chi w (m + 1)) (chi w (m + 2)))]
  exact Finset.sum_congr rfl fun c hc => succ_sum hc Ψ hΨ

lemma sum_S_comm (s : Finset (Perm ℕ)) (p : ℤ) (F : ℤ → ℤ → Perm ℕ → ℝ) :
    ∑ d ∈ s, S p (fun a b => F a b d) = S p (fun a b => ∑ d ∈ s, F a b d) := by
  unfold S
  by_cases hp : p = 0
  · simp [hp, Finset.sum_add_distrib]
  · simp [hp, Finset.sum_add_distrib]

lemma U_succ (m : ℕ) :
    U (m + 1) = ∑ c ∈ A m, ∑ d ∈ A m, S (chi c (m + 1)) (fun a p => S (chi d (m + 1))
      (fun b q => G p q (stp (W c d m) a b))) := by
  have e : U (m + 1) = ∑ u ∈ A (m + 1), ∑ v ∈ A (m + 1),
      (fun f a p => G p (chi v (m + 2)) (stp (WW f (chi v) m) a (chi v (m + 1))))
        (chi u) (chi u (m + 1)) (chi u (m + 2)) := by
    unfold U
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [WW_eq, stp, W]
  rw [e]
  rw [sum_S (m := m) (fun f a p => ∑ v ∈ A (m + 1),
      G p (chi v (m + 2)) (stp (WW f (chi v) m) a (chi v (m + 1))))
    (fun f g a b h => Finset.sum_congr rfl fun v _ => by
      rw [WW_congr h (fun _ _ => rfl)])]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_S_comm]
  congr 1
  funext a p
  rw [sum_S (m := m) (fun g b q => G p q (stp (WW (chi c) g m) a b))
    (fun f g a b h => by rw [WW_congr (fun _ _ => rfl) h])]
  simp only [WW_eq]

lemma U_le (m : ℕ) :
    U (m + 1) ≤ φ ^ 4 * U m - R m + 5 / 2 * ((A m).card : ℝ) ^ 2 := by
  rw [U_succ]
  have e : φ ^ 4 * U m - R m + 5 / 2 * ((A m).card : ℝ) ^ 2
      = ∑ c ∈ A m, ∑ d ∈ A m, (φ ^ 4 * G (chi c (m + 1)) (chi d (m + 1)) (W c d m)
        - (W c d (m + 1) : ℝ) + 5 / 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, U, R, Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [e]
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  exact cert _ _ _ (chi_cases _ _) (chi_cases _ _) (W_nonneg _ _ _)

/-! ### Lower bound for the number of Boolean permutations -/

/-- weights of the two states -/
noncomputable def h (p : ℤ) : ℝ := if p = 0 then 1 else φ

lemma H_eq (m : ℕ) : ∑ w ∈ A m, h (chi w (m + 1)) = φ ^ (2 * m) := by
  induction m with
  | zero =>
    have : chi 1 1 = 0 := by rw [chi_last le_rfl (by intro k _; simp)]; simp
    simp [A, this, h]
  | succ m ih =>
    rw [sum_S (m := m) (fun _ _ p => h p) (fun _ _ _ _ _ => rfl)]
    have : φ ^ (2 * (m + 1)) = φ ^ (2 * m) * φ ^ 2 := by ring
    rw [this, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 := phi_sq
    rcases chi_cases c (m + 1) with e | e <;> simp only [e, S, h] <;> norm_num <;> nlinarith

lemma card_lower (m : ℕ) : φ ^ (2 * m) ≤ φ * (A m).card := by
  rw [← H_eq]
  have h1 := phi_lo
  calc ∑ w ∈ A m, h (chi w (m + 1)) ≤ ∑ w ∈ A m, φ := by
        refine Finset.sum_le_sum fun c _ => ?_
        unfold h; split_ifs <;> linarith
    _ = φ * (A m).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma meanFS_le (m : ℕ) :
    meanFS (m + 1) ≤ ((m + 1 : ℕ) : ℝ) + R m / ((A m).card : ℝ) ^ 2 := by
  have hφ := Real.goldenRatio_pos
  have hc : (0 : ℝ) < (A m).card := by
    have := card_lower m
    have h2 : 0 < φ ^ (2 * m) := by positivity
    by_contra hc
    have : φ * ((A m).card : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hφ.le (not_lt.1 hc)
    linarith
  unfold meanFS
  rw [boolean_eq, ← Finset.coe_product, finsum_mem_coe_finset, Set.ncard_coe_finset,
    Finset.card_product, Finset.sum_product]
  push_cast
  have : ∑ u ∈ A m, ∑ v ∈ A m, (FS u v : ℝ) ≤ ((m : ℝ) + 1) * ((A m).card : ℝ) ^ 2 + R m := by
    have e : ((m : ℝ) + 1) * ((A m).card : ℝ) ^ 2 + R m
        = ∑ u ∈ A m, ∑ v ∈ A m, ((m : ℝ) + 1 + (W u v (m + 1) : ℝ)) := by
      simp only [Finset.sum_add_distrib, R, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e]
    refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
    have := FS_le (by omega) (A_symm hu) (A_symm hv)
    exact_mod_cast this
  calc _ ≤ (((m : ℝ) + 1) * ((A m).card : ℝ) ^ 2 + R m) / (((A m).card : ℝ) * (A m).card) := by
        gcongr
    _ = _ := by field_simp

/-- Conjecture 7.7(a) is false. -/
theorem solution : ¬ Statement := by
  intro hS
  have hφ := Real.goldenRatio_pos
  have h1 := (hS.eventually (lt_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num)))
  obtain ⟨M, hM⟩ := eventually_atTop.1 h1
  -- lower bound for `R`
  have hR : ∀ m ≥ M, 11 / 4 * ((A m).card : ℝ) ^ 2 ≤ R m := by
    intro m hm
    have h2 := hM (m + 1) (by omega)
    have h3 := meanFS_le m
    have hc : (0 : ℝ) < ((A m).card : ℝ) ^ 2 := by
      have h4 := card_lower m
      have h5 : 0 < φ ^ (2 * m) := by positivity
      have : ((A m).card : ℝ) ≠ 0 := by
        intro h0; rw [h0] at h4; linarith
      positivity
    have h6 : 11 / 4 ≤ R m / ((A m).card : ℝ) ^ 2 := by linarith
    exact (le_div_iff₀ hc).1 h6
  have hstep : ∀ m ≥ M, U (m + 1) / (φ ^ 4) ^ (m + 1) ≤ U m / (φ ^ 4) ^ m
      - 1 / (4 * φ ^ 2 * φ ^ 4) := by
    intro m hm
    have h2 := U_le m
    have h3 := hR m hm
    have h4 : (φ ^ 4) ^ m ≤ φ ^ 2 * ((A m).card : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (card_lower m) 2
      calc (φ ^ 4) ^ m = (φ ^ (2 * m)) ^ 2 := pow_aux1 _ _
        _ ≤ _ := this
        _ = _ := by rw [mul_pow]
    have hp : 0 < (φ ^ 4) ^ m := by positivity
    have h5 : U (m + 1) ≤ φ ^ 4 * U m - 1 / 4 * ((φ ^ 4) ^ m / φ ^ 2) := by
      have : (φ ^ 4) ^ m / φ ^ 2 ≤ ((A m).card : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    rw [div_le_iff₀ (by positivity)]
    exact h5.trans (le_of_eq (pow_aux2 hφ m _))
  have hind : ∀ k : ℕ, U (M + k) / (φ ^ 4) ^ (M + k)
      ≤ U M / (φ ^ 4) ^ M - k * (1 / (4 * φ ^ 2 * φ ^ 4)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (M + k) (by omega)
      rw [← add_assoc]
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((U M / (φ ^ 4) ^ M) / (1 / (4 * φ ^ 2 * φ ^ 4)))
  rw [div_lt_iff₀ (by positivity)] at hk
  have h7 := hind k
  have h8 : 0 ≤ U (M + k) / (φ ^ 4) ^ (M + k) := div_nonneg (U_nonneg _) (by positivity)
  linarith

end Swarm
