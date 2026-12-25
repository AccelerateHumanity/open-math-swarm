import Mathlib

open Finset Filter Asymptotics

set_option linter.unusedSectionVars false

namespace Swarm

/-! ## Definitions -/

/-- The word `s` of length `n`, extended to all indices (by an irrelevant letter) so that
`k`-mers can be indexed by natural numbers. Only positions inside `s` are ever used below. -/
def ext {σ : ℕ} [NeZero σ] {n : ℕ} (s : Fin n → Fin σ) : ℕ → Fin σ :=
  fun m => if h : m < n then s ⟨m, h⟩ else 0

/-- The `k`-mer starting at position `i`. -/
def kmer {σ : ℕ} (k : ℕ) (u : ℕ → Fin σ) (i : ℕ) : Fin k → Fin σ := fun j => u (i + j)

/-- A linear order on the `σ`-ary `k`-mers, given as a bijective ranking
(so there are `(σ^k)!` of them). -/
abbrev Order (σ k : ℕ) := (Fin k → Fin σ) ≃ Fin (σ ^ k)

/-- In the window of `w` consecutive `k`-mers starting at position `a`, the minimizer with order
`ρ` chooses position `i`: the `k`-mer at `i` is minimal, and ties are broken to the left. -/
def Chosen {σ k : ℕ} (ρ : Order σ k) (w : ℕ) (u : ℕ → Fin σ) (a i : ℕ) : Prop :=
  a ≤ i ∧ i < a + w ∧ (∀ j, a ≤ j → j < i → ρ (kmer k u i) < ρ (kmer k u j)) ∧
    (∀ j, i ≤ j → j < a + w → ρ (kmer k u i) ≤ ρ (kmer k u j))

open Classical in
/-- The marked positions of a word of length `n`: those chosen in some window (a window
is a factor of length `w + k - 1`, so it starts at some `a` with `a + (w + k - 1) ≤ n`). -/
noncomputable def marked {σ k : ℕ} (ρ : Order σ k) (w n : ℕ) (u : ℕ → Fin σ) : Finset ℕ :=
  (range n).filter fun i => ∃ a, a + w + k ≤ n + 1 ∧ Chosen ρ w u a i

/-- Expected density of the markup of a uniformly random word of length `n`. -/
noncomputable def expDensity {σ k : ℕ} [NeZero σ] (ρ : Order σ k) (w n : ℕ) : ℝ :=
  (∑ s : Fin n → Fin σ, ((marked ρ w n (ext s)).card : ℝ) / n) / (σ : ℝ) ^ n

/-- The density of the minimizer with order `ρ`: the limit of the expected densities. -/
noncomputable def density {σ k : ℕ} [NeZero σ] (ρ : Order σ k) (w : ℕ) : ℝ :=
  limUnder atTop fun n => expDensity ρ w n

/-- `DR_σ(k,w)`: the expected density for a uniformly random order. -/
noncomputable def DR (σ k w : ℕ) [NeZero σ] : ℝ :=
  (∑ ρ : Order σ k, density ρ w) / (Fintype.card (Order σ k) : ℝ)

/-- For the alphabet size `σ` and the constant `C`, the third range is `w = Ω(σ^k · k ln σ)`:
a window-length function `w = W k` (with `w ≥ 2`) has density at most `C / σ^k` for all large `k`
if and only if `W k = Ω(σ^k · k ln σ)`. -/
def ThirdRange (σ : ℕ) [NeZero σ] (C : ℝ) : Prop :=
  ∀ W : ℕ → ℕ, (∀ k, 2 ≤ W k) →
    ((∀ᶠ k in atTop, DR σ k (W k) ≤ C / (σ : ℝ) ^ k) ↔
      (fun k : ℕ => (σ : ℝ) ^ k * (k * Real.log σ)) =O[atTop] fun k => (W k : ℝ))

/-- Golan and Shur, "Expected Density of Random Minimizers", arXiv:2410.16968, Section 5:
the range of `w = w(σ,k)` in which the density of the random order is at most `C/σ^k`,
for an absolute constant `C > 1`, is `w = Ω(σ^k · k ln σ)` (`σ` is treated as a constant). -/
def Statement : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∀ (σ : ℕ) [NeZero σ], 2 ≤ σ → ThirdRange σ C

/-! ## Averages over random words -/

section avg
variable {σ : ℕ} [NeZero σ]

/-- Average of `F` over the words of length `n`. -/
noncomputable def E (n : ℕ) (F : (ℕ → Fin σ) → ℝ) : ℝ :=
  (∑ s : Fin n → Fin σ, F (ext s)) / (σ : ℝ) ^ n

/-- `F` depends only on the first `n` letters. -/
def Dep (n : ℕ) (F : (ℕ → Fin σ) → ℝ) : Prop :=
  ∀ u v : ℕ → Fin σ, (∀ i < n, u i = v i) → F u = F v

/-- Drop the first `a` letters. -/
def shift (a : ℕ) (u : ℕ → Fin σ) : ℕ → Fin σ := fun i => u (a + i)

lemma spos : (0 : ℝ) < σ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne σ)

lemma E_mono {n : ℕ} {F G : (ℕ → Fin σ) → ℝ} (h : ∀ u, F u ≤ G u) : E n F ≤ E n G := by
  unfold E
  have := spos (σ := σ)
  gcongr
  exact h _

lemma E_const (n : ℕ) (c : ℝ) : E n (fun _ : ℕ → Fin σ => c) = c := by
  unfold E
  have := (spos (σ := σ)).ne'
  simp
  field_simp

lemma E_sum {ι : Type*} (n : ℕ) (S : Finset ι) (F : ι → (ℕ → Fin σ) → ℝ) :
    E n (fun u => ∑ i ∈ S, F i u) = ∑ i ∈ S, E n (F i) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

lemma E_add (n : ℕ) (F G : (ℕ → Fin σ) → ℝ) :
    E n (fun u => F u + G u) = E n F + E n G := by
  unfold E
  rw [Finset.sum_add_distrib, add_div]

lemma E_mul_const (n : ℕ) (F : (ℕ → Fin σ) → ℝ) (c : ℝ) :
    E n (fun u => F u * c) = E n F * c := by
  unfold E
  rw [← Finset.sum_mul]; ring

lemma E_nonneg {n : ℕ} {F : (ℕ → Fin σ) → ℝ} (h : ∀ u, 0 ≤ F u) : 0 ≤ E n F := by
  have := E_mono (n := n) h
  rwa [E_const] at this

lemma E_indep (a b : ℕ) (F G : (ℕ → Fin σ) → ℝ) (hF : Dep a F) (hG : Dep b G) :
    E (a + b) (fun u => F u * G (shift a u)) = E a F * E b G := by
  unfold E
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type, div_mul_div_comm,
    Finset.sum_mul_sum, pow_add]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · apply hF
    intro i hi
    have h2 : i < a + b := by omega
    simp only [ext, hi, h2, dite_eq_left, Fin.appendEquiv, Equiv.coe_fn_mk]
    exact Fin.append_left s t ⟨i, hi⟩
  · apply hG
    intro i hi
    have h2 : a + i < a + b := by omega
    simp only [shift, ext, hi, h2, dite_eq_left, Fin.appendEquiv, Equiv.coe_fn_mk]
    exact Fin.append_right s t ⟨i, hi⟩

lemma E_left (a b : ℕ) (F : (ℕ → Fin σ) → ℝ) (hF : Dep a F) : E (a + b) F = E a F := by
  have := E_indep a b F (fun _ => 1) hF (fun _ _ _ => rfl)
  simpa [E_const] using this

lemma E_right (a b : ℕ) (G : (ℕ → Fin σ) → ℝ) (hG : Dep b G) :
    E (a + b) (fun u => G (shift a u)) = E b G := by
  have := E_indep a b (fun _ => 1) G (fun _ _ _ => rfl) hG
  simpa [E_const] using this

lemma E_succ (n : ℕ) (F : (ℕ → Fin σ) → ℝ) (hF : Dep (n + 1) F) :
    E (n + 1) F = E n (fun u => (∑ c : Fin σ, F (Function.update u n c)) / σ) := by
  unfold E
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Fin σ).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm, ← Finset.sum_div, div_div, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
  apply hF
  intro i hi
  by_cases h : i < n
  · have h1 : i ≠ n := by omega
    simp only [ext, hi, h, dite_eq_left, Function.update_of_ne h1, Fin.snocEquiv, Equiv.coe_fn_mk]
    exact Fin.snoc_castSucc (α := fun _ => Fin σ) c s ⟨i, h⟩
  · have h1 : i = n := by omega
    subst h1
    simp only [ext, hi, dite_eq_left, Function.update_self, Fin.snocEquiv, Equiv.coe_fn_mk]
    exact Fin.snoc_last (α := fun _ => Fin σ) c s

end avg

/-! ## Repeated k-mers -/

section words
variable {σ : ℕ} [NeZero σ]

lemma kmer_congr {k i : ℕ} {u v : ℕ → Fin σ} (h : ∀ m < i + k, u m = v m) :
    kmer k u i = kmer k v i := by
  funext j
  exact h _ (by omega)

lemma kmer_shift (k a i : ℕ) (u : ℕ → Fin σ) : kmer k (shift a u) i = kmer k u (a + i) := by
  funext j
  simp [kmer, shift, add_assoc]

lemma kmer_eq_iff {k i j : ℕ} {u : ℕ → Fin σ} :
    kmer k u i = kmer k u j ↔ ∀ l < k, u (i + l) = u (j + l) :=
  ⟨fun h l hl => congrFun h ⟨l, hl⟩, fun h => funext fun l => h l l.2⟩

lemma pair_prob_aux (k i j : ℕ) (hij : i < j) :
    E (j + k) (fun u : ℕ → Fin σ => if kmer k u i = kmer k u j then (1 : ℝ) else 0)
      = 1 / (σ : ℝ) ^ k := by
  induction k with
  | zero =>
    have : (fun u : ℕ → Fin σ => if kmer 0 u i = kmer 0 u j then (1 : ℝ) else 0)
        = fun _ => 1 := by
      funext u
      rw [ite_eq_left (Subsingleton.elim _ _)]
    rw [this, E_const]; simp
  | succ k ih =>
    have hs := (spos (σ := σ)).ne'
    rw [← add_assoc, E_succ]
    · have : (fun u : ℕ → Fin σ => (∑ c : Fin σ,
          if kmer (k + 1) (Function.update u (j + k) c) i
            = kmer (k + 1) (Function.update u (j + k) c) j then (1 : ℝ) else 0) / σ)
          = fun u => (if kmer k u i = kmer k u j then (1 : ℝ) else 0) * (1 / σ) := by
        funext u
        have key : ∀ c : Fin σ, (kmer (k + 1) (Function.update u (j + k) c) i
            = kmer (k + 1) (Function.update u (j + k) c) j) ↔
            (kmer k u i = kmer k u j ∧ u (i + k) = c) := by
          intro c
          rw [kmer_eq_iff, kmer_eq_iff]
          have h1 : ∀ m, m < j + k → Function.update u (j + k) c m = u m := fun m hm =>
            Function.update_of_ne (by omega) _ _
          constructor
          · intro h
            refine ⟨fun l hl => ?_, ?_⟩
            · have := h l (by omega)
              rwa [h1 _ (by omega), h1 _ (by omega)] at this
            · have := h k (by omega)
              rwa [h1 _ (by omega), Function.update_self] at this
          · rintro ⟨h, h'⟩ l hl
            by_cases hlk : l < k
            · rw [h1 _ (by omega), h1 _ (by omega)]; exact h l hlk
            · have : l = k := by omega
              subst this
              rw [h1 _ (by omega), Function.update_self]; exact h'
        simp only [key]
        by_cases h : kmer k u i = kmer k u j
        · simp [h]
        · simp [h]
      rw [this, E_mul_const, ih, pow_succ]
      field_simp
    · intro u v h
      have a1 : kmer (k + 1) u i = kmer (k + 1) v i := kmer_congr fun m hm => h m (by omega)
      have a2 : kmer (k + 1) u j = kmer (k + 1) v j := kmer_congr fun m hm => h m (by omega)
      simp only [a1, a2]

lemma pair_prob (k i j n : ℕ) (hij : i < j) (hn : j + k ≤ n) :
    E n (fun u : ℕ → Fin σ => if kmer k u i = kmer k u j then (1 : ℝ) else 0)
      = 1 / (σ : ℝ) ^ k := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [E_left, pair_prob_aux k i j hij]
  intro u v h
  have a1 : kmer k u i = kmer k v i := kmer_congr fun m hm => h m (by omega)
  have a2 : kmer k u j = kmer k v j := kmer_congr fun m hm => h m (by omega)
  simp only [a1, a2]

/-- The set of `k`-mers at the positions `0, …, w`. -/
def kset (k w : ℕ) (u : ℕ → Fin σ) : Finset (Fin k → Fin σ) := (range (w + 1)).image (kmer k u)

lemma kset_congr {k w : ℕ} {u v : ℕ → Fin σ} (h : ∀ m < w + k, u m = v m) :
    kset k w u = kset k w v := by
  unfold kset
  apply Finset.image_congr
  intro i hi
  have : i < w + 1 := by simpa using hi
  exact kmer_congr fun m hm => h m (by omega)

lemma kset_pos (k w : ℕ) (u : ℕ → Fin σ) : 0 < (kset k w u).card :=
  Finset.card_pos.2 ⟨kmer k u 0, Finset.mem_image_of_mem _ (by simp)⟩

lemma kset_card_le (k w : ℕ) (u : ℕ → Fin σ) : (kset k w u).card ≤ σ ^ k := by
  refine (Finset.card_le_univ _).trans ?_
  simp

/-- Cauchy–Schwarz: `1/t` is bounded by the number of coincidences. -/
lemma inv_card_le (k w : ℕ) (u : ℕ → Fin σ) :
    1 / ((kset k w u).card : ℝ) ≤
      (∑ i ∈ range (w + 1), ∑ j ∈ range (w + 1),
        if kmer k u i = kmer k u j then (1 : ℝ) else 0) * (1 / ((w : ℝ) + 1) ^ 2) := by
  classical
  have ht : (0 : ℝ) < (kset k w u).card := by exact_mod_cast kset_pos k w u
  set c : (Fin k → Fin σ) → ℝ :=
    fun x => ∑ i ∈ range (w + 1), if kmer k u i = x then (1 : ℝ) else 0 with hc
  have h1 : ∑ x ∈ kset k w u, c x = (w : ℝ) + 1 := by
    rw [hc, Finset.sum_comm]
    have : ∀ i ∈ range (w + 1),
        (∑ x ∈ kset k w u, if kmer k u i = x then (1 : ℝ) else 0) = 1 := by
      intro i hi
      rw [Finset.sum_ite_eq, ite_eq_left (show kmer k u i ∈ kset k w u from Finset.mem_image_of_mem _ hi)]
    rw [Finset.sum_congr rfl this]; simp
  have h2 : ∑ x ∈ kset k w u, c x ^ 2 = ∑ i ∈ range (w + 1), ∑ j ∈ range (w + 1),
        if kmer k u i = kmer k u j then (1 : ℝ) else 0 := by
    have : ∀ x ∈ kset k w u, c x ^ 2
        = ∑ i ∈ range (w + 1), if kmer k u i = x then c x else 0 := by
      intro x _
      rw [sq]
      nth_rewrite 1 [hc]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (show kmer k u i ∈ kset k w u from Finset.mem_image_of_mem _ hi), hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eq_comm]
  have h3 := sq_sum_le_card_mul_sum_sq (s := kset k w u) (f := c)
  rw [h1, h2] at h3
  have hw : (0 : ℝ) < ((w : ℝ) + 1) ^ 2 := by positivity
  rw [mul_one_div, div_le_div_iff₀ ht hw]
  linarith

/-- `E[1/t] ≤ 1/(w+1) + 1/σ^k`. -/
lemma E_inv_card (k w : ℕ) :
    E (w + k) (fun u : ℕ → Fin σ => 1 / ((kset k w u).card : ℝ))
      ≤ 1 / ((w : ℝ) + 1) + 1 / (σ : ℝ) ^ k := by
  refine (E_mono fun u => inv_card_le k w u).trans ?_
  rw [E_mul_const, E_sum]
  have hN : (0 : ℝ) < (σ : ℝ) ^ k := pow_pos spos k
  have hw : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hb : ∀ i ∈ range (w + 1),
      E (w + k) (fun u : ℕ → Fin σ => ∑ j ∈ range (w + 1),
        if kmer k u i = kmer k u j then (1 : ℝ) else 0)
      ≤ 1 + ((w : ℝ) + 1) * (1 / (σ : ℝ) ^ k) := by
    intro i hi
    rw [E_sum]
    have hi' : i < w + 1 := by simpa using hi
    have : ∀ j ∈ range (w + 1),
        E (w + k) (fun u : ℕ → Fin σ => if kmer k u i = kmer k u j then (1 : ℝ) else 0)
        ≤ (if i = j then 1 else 0) + 1 / (σ : ℝ) ^ k := by
      intro j hj
      have hj' : j < w + 1 := by simpa using hj
      rcases lt_trichotomy i j with h | h | h
      · rw [pair_prob k i j _ h (by omega), ite_eq_right h.ne]; simp
      · subst h
        simp only [ite_true, E_const]
        have : 0 ≤ 1 / (σ : ℝ) ^ k := by positivity
        linarith
      · have e : (fun u : ℕ → Fin σ => if kmer k u i = kmer k u j then (1 : ℝ) else 0)
            = fun u => if kmer k u j = kmer k u i then (1 : ℝ) else 0 := by
          funext u; simp only [eq_comm]
        rw [e, pair_prob k j i _ h (by omega), ite_eq_right h.ne']; simp
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi]
    simp
  have hs := Finset.sum_le_sum hb
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  push_cast at hs
  calc _ ≤ (((w : ℝ) + 1) * (1 + ((w : ℝ) + 1) * (1 / (σ : ℝ) ^ k))) * (1 / ((w : ℝ) + 1) ^ 2) := by
        gcongr
    _ = _ := by field_simp

open Classical in
/-- Indicator that the `k`-mer at position `w` does not occur at positions `0, …, w-1`. -/
noncomputable def fresh (k w : ℕ) (u : ℕ → Fin σ) : ℝ :=
  if ∀ j < w, kmer k u j ≠ kmer k u w then 1 else 0

lemma fresh_nonneg (k w : ℕ) (u : ℕ → Fin σ) : 0 ≤ fresh k w u := by
  unfold fresh; split_ifs <;> norm_num

lemma fresh_dep (k w : ℕ) : Dep (w + k) (fresh (σ := σ) k w) := by
  intro u v h
  have a : ∀ j ≤ w, kmer k u j = kmer k v j := fun j hj => kmer_congr fun m hm => h m (by omega)
  have : (∀ j < w, kmer k u j ≠ kmer k u w) ↔ (∀ j < w, kmer k v j ≠ kmer k v w) := by
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [a j hj.le, a w le_rfl]
  unfold fresh
  simp only [this]

lemma fresh_shift (k a b : ℕ) (u : ℕ → Fin σ) : fresh k (a + b) u ≤ fresh k b (shift a u) := by
  unfold fresh
  by_cases h : ∀ j < a + b, kmer k u j ≠ kmer k u (a + b)
  · rw [ite_eq_left h, ite_eq_left]
    intro j hj
    rw [kmer_shift, kmer_shift]
    exact h _ (by omega)
  · rw [ite_eq_right h]; split_ifs <;> norm_num

lemma sum_fresh_le (k w : ℕ) (u : ℕ → Fin σ) :
    ∑ i ∈ range (w + 1), fresh k i u ≤ (σ : ℝ) ^ k := by
  classical
  unfold fresh
  rw [Finset.sum_boole]
  have : ((range (w + 1)).filter fun i => ∀ j < i, kmer k u j ≠ kmer k u i).card
      ≤ (Finset.univ : Finset (Fin k → Fin σ)).card := by
    apply Finset.card_le_card_of_injOn (kmer k u) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    intro i hi j hj hij
    have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    have hj' := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hj' i h)
    · exact h
    · exact absurd hij.symm (hi' j h)
  have h2 : (Finset.univ : Finset (Fin k → Fin σ)).card = σ ^ k := by simp
  rw [h2] at this
  exact_mod_cast this

/-- The last `k`-mer is new with probability at most `σ^k/(w+1)`. -/
lemma E_fresh (k w : ℕ) :
    E (w + k) (fresh (σ := σ) k w) ≤ (σ : ℝ) ^ k / ((w : ℝ) + 1) := by
  have h1 : ∀ i ∈ range (w + 1), E (w + k) (fresh (σ := σ) k w) ≤ E (w + k) (fresh (σ := σ) k i) := by
    intro i hi
    have hi' : i ≤ w := by simpa [Nat.lt_succ_iff] using hi
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi'
    calc E (a + i + k) (fresh (σ := σ) k (a + i))
        ≤ E (a + i + k) (fun u => fresh k i (shift a u)) := E_mono fun u => fresh_shift k a i u
      _ = E (i + k) (fresh k i) := by rw [add_assoc, E_right _ _ _ (fresh_dep k i)]
      _ = E (a + i + k) (fresh k i) := by
          rw [show a + i + k = (i + k) + a by ring, E_left _ _ _ (fresh_dep k i)]
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← E_sum] at h2
  have h3 := (E_mono (n := w + k) fun u : ℕ → Fin σ => sum_fresh_le k w u)
  rw [E_const] at h3
  have hw : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hw]
  push_cast at h2
  linarith

/-- `E[1_fresh/t]` is small, by splitting the word into two independent parts. -/
lemma E_fresh_div (k a b : ℕ) :
    E (a + k + b + k) (fun u : ℕ → Fin σ =>
        fresh k (a + k + b) u * (1 / ((kset k (a + k + b) u).card : ℝ)))
      ≤ (1 / ((a : ℝ) + 1) + 1 / (σ : ℝ) ^ k) * ((σ : ℝ) ^ k / ((b : ℝ) + 1)) := by
  have h1 : ∀ u : ℕ → Fin σ, fresh k (a + k + b) u * (1 / ((kset k (a + k + b) u).card : ℝ))
      ≤ (1 / ((kset k a u).card : ℝ)) * fresh k b (shift (a + k) u) := by
    intro u
    rw [mul_comm]
    have hp : (0 : ℝ) < (kset k a u).card := by exact_mod_cast kset_pos k a u
    have hle : ((kset k a u).card : ℝ) ≤ (kset k (a + k + b) u).card := by
      exact_mod_cast Finset.card_le_card
        (Finset.image_subset_image (Finset.range_subset_range.2 (by omega)))
    exact mul_le_mul (one_div_le_one_div_of_le hp hle) (fresh_shift k (a + k) b u)
      (fresh_nonneg _ _ _) (by positivity)
  refine (E_mono h1).trans ?_
  rw [add_assoc (a + k) b k, E_indep (a + k) (b + k) (fun u => 1 / ((kset k a u).card : ℝ))
    (fresh k b) ?_ (fresh_dep k b)]
  · exact mul_le_mul (E_inv_card k a) (E_fresh k b) (E_nonneg (fresh_nonneg k b))
      (by have := spos (σ := σ); positivity)
  · intro u v h
    simp only [kset_congr h]

end words

/-! ## Random orders -/

section orders

open Classical in
lemma card_min_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [LinearOrder β]
    (S : Finset α) (x : α) (hx : x ∈ S) :
    ((univ : Finset (α ≃ β)).filter fun ρ => ∀ y ∈ S, ρ x ≤ ρ y).card * S.card
      = Fintype.card (α ≃ β) := by
  have h1 : ∀ z ∈ S, ((univ : Finset (α ≃ β)).filter fun ρ => ∀ y ∈ S, ρ z ≤ ρ y).card
      = ((univ : Finset (α ≃ β)).filter fun ρ => ∀ y ∈ S, ρ x ≤ ρ y).card := by
    intro z hz
    have hsw : ∀ y ∈ S, Equiv.swap x z y ∈ S := by
      intro y hy
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    refine Finset.card_bij' (fun ρ _ => (Equiv.swap x z).trans ρ)
      (fun ρ _ => (Equiv.swap x z).trans ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.swap_apply_left] at hρ ⊢
      exact fun y hy => hρ _ (hsw y hy)
    · intro ρ hρ
      simp only [mem_filter, mem_univ, true_and, Equiv.trans_apply, Equiv.swap_apply_right] at hρ ⊢
      exact fun y hy => hρ _ (hsw y hy)
    · intro ρ _; ext y; simp
    · intro ρ _; ext y; simp
  have h2 : (univ : Finset (α ≃ β)).card
      = ∑ z ∈ S, ((univ : Finset (α ≃ β)).filter fun ρ => ∀ y ∈ S, ρ z ≤ ρ y).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ρ
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      obtain ⟨z, hz, h⟩ := S.exists_min_image ρ ⟨x, hx⟩
      exact ⟨z, hz, h⟩
    · intro z hz z' hz' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ρ h h'
      simp only [mem_filter, mem_univ, true_and] at h h'
      exact hne (ρ.injective (le_antisymm (h _ hz') (h' _ hz)))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Finset.card_univ] at h2
  rw [h2, mul_comm]

/-- The word starting at `u` is a gamechanger (charged context): among the `k`-mers at
positions `0, …, w` the first one is minimal, or the last one is the unique minimal one. -/
def Game {σ k : ℕ} (ρ : Order σ k) (w : ℕ) (u : ℕ → Fin σ) : Prop :=
  (∀ j ≤ w, ρ (kmer k u 0) ≤ ρ (kmer k u j)) ∨ (∀ j < w, ρ (kmer k u w) < ρ (kmer k u j))

lemma card_order (σ k : ℕ) : 0 < Fintype.card (Order σ k) :=
  Fintype.card_pos_iff.2 ⟨Fintype.equivFinOfCardEq (by simp)⟩

open Classical in
/-- Upper-bound half of Lemma 1 of the paper. -/
lemma game_prob {σ : ℕ} [NeZero σ] (k w : ℕ) (u : ℕ → Fin σ) :
    (((univ : Finset (Order σ k)).filter fun ρ => Game ρ w u).card : ℝ)
        / Fintype.card (Order σ k)
      ≤ 1 / ((kset k w u).card : ℝ) + fresh k w u * (1 / ((kset k w u).card : ℝ)) := by
  have hN : (0 : ℝ) < Fintype.card (Order σ k) := by exact_mod_cast card_order σ k
  have ht : (0 : ℝ) < (kset k w u).card := by exact_mod_cast kset_pos k w u
  have hm : ∀ i ≤ w, ((((univ : Finset (Order σ k)).filter
      fun ρ => ∀ y ∈ kset k w u, ρ (kmer k u i) ≤ ρ y).card : ℕ) : ℝ)
      / Fintype.card (Order σ k) = 1 / ((kset k w u).card : ℝ) := by
    intro i hi
    have := card_min_mul (β := Fin (σ ^ k)) (kset k w u) (kmer k u i)
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
    rw [div_eq_div_iff hN.ne' ht.ne', one_mul, ← this, Nat.cast_mul]
  set A := (univ : Finset (Order σ k)).filter
    fun ρ => ∀ y ∈ kset k w u, ρ (kmer k u 0) ≤ ρ y with hA
  set B := (univ : Finset (Order σ k)).filter
    fun ρ => ∀ j < w, ρ (kmer k u w) < ρ (kmer k u j) with hB
  have hsub : ((univ : Finset (Order σ k)).filter fun ρ => Game ρ w u) ⊆ A ∪ B := by
    intro ρ hρ
    simp only [hA, hB, mem_union, mem_filter, mem_univ, true_and] at hρ ⊢
    rcases hρ with h | h
    · left
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      exact h j (by simpa [Nat.lt_succ_iff] using hj)
    · exact Or.inr h
  have hBle : (B.card : ℝ) / Fintype.card (Order σ k)
      ≤ fresh k w u * (1 / ((kset k w u).card : ℝ)) := by
    unfold fresh
    by_cases hf : ∀ j < w, kmer k u j ≠ kmer k u w
    · rw [ite_eq_left hf, one_mul, ← hm w le_rfl]
      gcongr
      intro ρ hρ
      simp only [hB, mem_filter, mem_univ, true_and] at hρ ⊢
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      have hj' : j ≤ w := by simpa [Nat.lt_succ_iff] using hj
      rcases hj'.lt_or_eq with h | h
      · exact (hρ j h).le
      · rw [h]
    · rw [ite_eq_right hf, zero_mul]
      push Not at hf
      obtain ⟨j, hj, he⟩ := hf
      have : B = ∅ := by
        rw [hB, Finset.filter_eq_empty_iff]
        intro ρ _ h
        have := h j hj
        rw [he] at this
        exact lt_irrefl _ this
      rw [this]; simp
  have hc : ((((univ : Finset (Order σ k)).filter fun ρ => Game ρ w u).card : ℕ) : ℝ)
      ≤ (A.card : ℝ) + B.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  calc _ ≤ ((A.card : ℝ) + B.card) / Fintype.card (Order σ k) := by gcongr
    _ = (A.card : ℝ) / Fintype.card (Order σ k) + (B.card : ℝ) / Fintype.card (Order σ k) :=
        add_div _ _ _
    _ ≤ _ := add_le_add (hm 0 (Nat.zero_le _)).le hBle

end orders

/-! ## From marked positions to gamechangers -/

section marked
variable {σ : ℕ} [NeZero σ] {k : ℕ}

lemma chosen_exists (ρ : Order σ k) {w : ℕ} (hw : 0 < w) (u : ℕ → Fin σ) (a : ℕ) :
    ∃ i, Chosen ρ w u a i := by
  classical
  have hex : ∃ i, a ≤ i ∧ i < a + w ∧
      ∀ j, a ≤ j → j < a + w → ρ (kmer k u i) ≤ ρ (kmer k u j) := by
    obtain ⟨i, hi, h⟩ := (Finset.Ico a (a + w)).exists_min_image (fun i => ρ (kmer k u i))
      ⟨a, by simp [hw]⟩
    rw [Finset.mem_Ico] at hi
    exact ⟨i, hi.1, hi.2, fun j h1 h2 => h j (Finset.mem_Ico.2 ⟨h1, h2⟩)⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, fun j hj hlt => ?_, fun j hj hlt => h3 j (h1.trans hj) hlt⟩
  by_contra hcon
  exact Nat.find_min hex hlt ⟨hj, hlt.trans h2, fun l hl hl' => (not_lt.1 hcon).trans (h3 l hl hl')⟩

lemma chosen_unique {ρ : Order σ k} {w : ℕ} {u : ℕ → Fin σ} {a i i' : ℕ}
    (h : Chosen ρ w u a i) (h' : Chosen ρ w u a i') : i = i' := by
  rcases lt_trichotomy i i' with hl | hl | hl
  · exact absurd (h'.2.2.1 i h.1 hl) (not_lt.2 (h.2.2.2 i' hl.le h'.2.1))
  · exact hl
  · exact absurd (h.2.2.1 i' h'.1 hl) (not_lt.2 (h'.2.2.2 i hl.le h.2.1))

lemma chosen_mono {ρ : Order σ k} {w : ℕ} {u : ℕ → Fin σ} {a i i' : ℕ}
    (h : Chosen ρ w u a i) (h' : Chosen ρ w u (a + 1) i') : i ≤ i' := by
  by_contra hcon
  have hl : i' < i := not_le.1 hcon
  have h2 := h.2.1
  have h3 := h'.1
  exact absurd (h.2.2.1 i' (by omega) hl) (not_lt.2 (h'.2.2.2 i hl.le (by omega)))

lemma chosen_ne_iff {ρ : Order σ k} {w : ℕ} (hw : 0 < w) {u : ℕ → Fin σ} {a i i' : ℕ}
    (h : Chosen ρ w u a i) (h' : Chosen ρ w u (a + 1) i') :
    i ≠ i' ↔ Game ρ w (shift a u) := by
  unfold Game
  simp only [kmer_shift, add_zero]
  constructor
  · intro hne
    by_cases hlt : ∀ j < w, ρ (kmer k u (a + w)) < ρ (kmer k u (a + j))
    · exact Or.inr hlt
    left
    push Not at hlt
    obtain ⟨j0, hj0, hle⟩ := hlt
    have hmin : ∀ j, a ≤ j → j < a + w → ρ (kmer k u i) ≤ ρ (kmer k u j) := by
      intro j h1 h2
      rcases lt_or_ge j i with h3 | h3
      · exact (h.2.2.1 j h1 h3).le
      · exact h.2.2.2 j h3 h2
    have hlast : ρ (kmer k u i) ≤ ρ (kmer k u (a + w)) :=
      (hmin (a + j0) (by omega) (by omega)).trans hle
    have hia : i = a := by
      by_contra hia
      have h1 := h.1
      have h2 := h.2.1
      apply hne
      refine chosen_unique (a := a + 1) ⟨by omega, by omega, fun j hj hj' =>
        h.2.2.1 j (by omega) hj', fun j hj hj' => ?_⟩ h'
      rcases Nat.lt_or_ge j (a + w) with h3 | h3
      · exact h.2.2.2 j hj h3
      · have : j = a + w := by omega
        rw [this]; exact hlast
    subst hia
    intro j hj
    rcases hj.lt_or_eq with h3 | h3
    · exact hmin _ (by omega) (by omega)
    · rw [h3]; exact hlast
  · rintro (hg | hg)
    · have : i = a := chosen_unique h ⟨le_rfl, by omega, fun j h1 h2 => by omega, fun j h1 h2 => by
        have := hg (j - a) (by omega)
        rwa [show a + (j - a) = j by omega] at this⟩
      have := h'.1
      omega
    · have : i' = a + w := chosen_unique h' ⟨by omega, by omega, fun j h1 h2 => by
        have := hg (j - a) (by omega)
        rwa [show a + (j - a) = j by omega] at this, fun j h1 h2 => by
        have : j = a + w := by omega
        rw [this]⟩
      have := h.2.1
      omega

lemma card_image_mono (c : ℕ → ℕ) (hc : Monotone c) (m : ℕ) :
    ((range (m + 1)).image c).card = 1 + ((range m).filter fun a => c a ≠ c (a + 1)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.image_insert, Finset.range_add_one (n := m),
      Finset.filter_insert]
    by_cases h : c m = c (m + 1)
    · rw [ite_eq_right (not_not.2 h), Finset.insert_eq_of_mem, ← Finset.range_add_one, ih]
      rw [← h]; exact Finset.mem_image_of_mem _ (by simp)
    · rw [ite_eq_left h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (by simp),
        ← Finset.range_add_one, ih]
      · ring
      · intro hmem
        obtain ⟨i, hi, he⟩ := Finset.mem_image.1 hmem
        have hi' : i ≤ m := by simp at hi; omega
        have h1 := hc hi'
        have h2 := hc (Nat.le_succ m)
        simp only [Nat.succ_eq_add_one] at h2
        omega

open Classical in
lemma card_marked (hk : 0 < k) (ρ : Order σ k) {w : ℕ} (hw : 0 < w) (u : ℕ → Fin σ) (n m : ℕ)
    (hn : n + 1 = m + w + k) :
    (marked ρ w n u).card = 1 + ((range m).filter fun a => Game ρ w (shift a u)).card := by
  choose c hc using chosen_exists ρ hw u
  have hmono : Monotone c := monotone_nat_of_le_succ fun a => chosen_mono (hc a) (hc (a + 1))
  have h1 : marked ρ w n u = (range (m + 1)).image c := by
    ext i
    simp only [marked, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, a, ha, h⟩
      exact ⟨a, by omega, chosen_unique (hc a) h⟩
    · rintro ⟨a, ha, rfl⟩
      have := (hc a).2.1
      exact ⟨by omega, a, by omega, hc a⟩
  rw [h1, card_image_mono c hmono]
  congr 2
  refine Finset.filter_congr fun a _ => ?_
  exact chosen_ne_iff hw (hc a) (hc (a + 1))

open Classical in
/-- Indicator of a gamechanger. -/
noncomputable def gameInd (ρ : Order σ k) (w : ℕ) (u : ℕ → Fin σ) : ℝ :=
  if Game ρ w u then 1 else 0

lemma gameInd_dep (ρ : Order σ k) (w : ℕ) : Dep (w + k) (gameInd ρ w) := by
  intro u v h
  have a : ∀ j ≤ w, kmer k u j = kmer k v j := fun j hj => kmer_congr fun m hm => h m (by omega)
  have : Game ρ w u ↔ Game ρ w v := by
    unfold Game
    rw [a 0 (Nat.zero_le _), a w le_rfl]
    refine or_congr (forall_congr' fun j => forall_congr' fun hj => ?_)
      (forall_congr' fun j => forall_congr' fun hj => ?_)
    · rw [a j hj]
    · rw [a j hj.le]
  unfold gameInd
  by_cases hg : Game ρ w v
  · rw [ite_eq_left (this.2 hg), ite_eq_left hg]
  · rw [ite_eq_right (fun h' => hg (this.1 h')), ite_eq_right hg]

lemma expDensity_eq (hk : 0 < k) (ρ : Order σ k) {w : ℕ} (hw : 0 < w) (n m : ℕ)
    (hn : n + 1 = m + w + k) :
    expDensity ρ w n = (1 + m * E (w + k) (gameInd ρ w)) / n := by
  classical
  have h0 : expDensity ρ w n = E n (fun u => ((marked ρ w n u).card : ℝ) * (1 / n)) := by
    unfold expDensity E
    simp only [mul_one_div]
  have h1 : (fun u : ℕ → Fin σ => ((marked ρ w n u).card : ℝ))
      = fun u => 1 + ∑ a ∈ range m, gameInd ρ w (shift a u) := by
    funext u
    rw [card_marked hk ρ hw u n m hn]
    unfold gameInd
    rw [Finset.sum_boole]
    push_cast; rfl
  have h2 : ∀ a ∈ range m,
      E n (fun u => gameInd ρ w (shift a u)) = E (w + k) (gameInd ρ w) := by
    intro a ha
    have ha' : a < m := by simpa using ha
    obtain ⟨b, hb⟩ : ∃ b, n = a + (w + k + b) := ⟨n - (a + (w + k)), by omega⟩
    have hd : Dep (w + k + b) (gameInd ρ w) := fun u v h =>
      gameInd_dep ρ w u v fun i hi => h i (by omega)
    rw [hb, E_right _ _ _ hd, E_left _ _ _ (gameInd_dep ρ w)]
  rw [h0, E_mul_const, h1, E_add, E_const, E_sum, Finset.sum_congr rfl h2]
  simp [div_eq_mul_inv]

/-- The density is the fraction of gamechangers among the words of length `w + k`. -/
lemma density_eq (hk : 0 < k) (ρ : Order σ k) {w : ℕ} (hw : 0 < w) :
    density ρ w = E (w + k) (gameInd ρ w) := by
  apply Tendsto.limUnder_eq
  set p := E (w + k) (gameInd ρ w)
  have h1 : Tendsto (fun n : ℕ => p + (1 + (1 - (w : ℝ) - k) * p) / n) atTop (nhds (p + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (w + k)] with n hn
  obtain ⟨m, hm⟩ : ∃ m, n + 1 = m + w + k := ⟨n + 1 - (w + k), by omega⟩
  rw [expDensity_eq hk ρ hw n m hm]
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  have hm' : (m : ℝ) = n + 1 - w - k := by
    have : (n : ℝ) + 1 = m + w + k := by exact_mod_cast hm
    linarith
  rw [hm']
  field_simp
  ring

/-- The main estimate. -/
theorem DR_le (hk : 0 < k) (a b : ℕ) :
    DR σ k (a + k + b) ≤ (1 / (((a + k + b : ℕ) : ℝ) + 1) + 1 / (σ : ℝ) ^ k)
      + (1 / ((a : ℝ) + 1) + 1 / (σ : ℝ) ^ k) * ((σ : ℝ) ^ k / ((b : ℝ) + 1)) := by
  classical
  set w := a + k + b with hw
  have hw0 : 0 < w := by omega
  have h1 : DR σ k w = E (w + k) (fun u => (∑ ρ : Order σ k, gameInd ρ w u)
      * (1 / (Fintype.card (Order σ k) : ℝ))) := by
    unfold DR
    rw [E_mul_const, E_sum, Finset.sum_congr rfl fun ρ _ => density_eq hk ρ hw0, mul_one_div]
  rw [h1]
  refine (E_mono (G := fun u => 1 / ((kset k w u).card : ℝ)
    + fresh k w u * (1 / ((kset k w u).card : ℝ))) fun u => ?_).trans ?_
  · have := game_prob k w u
    unfold gameInd
    rw [Finset.sum_boole, mul_one_div]
    exact this
  · rw [E_add]
    exact add_le_add (E_inv_card k w) (E_fresh_div k a b)

end marked

/-! ## The conjecture fails for every alphabet and every constant -/

/-- Linear windows suffice: with `w = 2Kσ^k + k` the density is at most `(1 + 3/K)/σ^k`. -/
theorem DR_linear {σ : ℕ} [NeZero σ] {k K : ℕ} (hk : 0 < k) (hK : 0 < K) :
    DR σ k (K * σ ^ k + k + K * σ ^ k) ≤ (1 + 3 / (K : ℝ)) / (σ : ℝ) ^ k := by
  refine (DR_le hk _ _).trans ?_
  have hN : (0 : ℝ) < (σ : ℝ) ^ k := pow_pos spos k
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set N := (σ : ℝ) ^ k with hNdef
  have hP : (0 : ℝ) < K * N := by positivity
  have hkk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  rw [← hNdef]
  have e1 : 1 / ((K : ℝ) * N + k + K * N + 1) ≤ 1 / (K * N) :=
    one_div_le_one_div_of_le hP (by linarith)
  have e2 : 1 / ((K : ℝ) * N + 1) ≤ 1 / (K * N) := one_div_le_one_div_of_le hP (by linarith)
  have e3 : N / ((K : ℝ) * N + 1) ≤ N / (K * N) :=
    div_le_div_of_nonneg_left hN.le hP (by linarith)
  have e4 : 1 / ((K : ℝ) * N) ≤ 1 / N := one_div_le_one_div_of_le hN (by nlinarith)
  calc _ ≤ (1 / (K * N) + 1 / N) + (1 / N + 1 / N) * (N / (K * N)) := by
        have := e2.trans e4
        gcongr
    _ = _ := by field_simp; ring

/-- For every alphabet size `σ ≥ 2` and every constant `C > 1` the third range is not
`Ω(σ^k · k ln σ)`. -/
theorem not_thirdRange (σ : ℕ) [NeZero σ] (hσ : 2 ≤ σ) (C : ℝ) (hC : 1 < C) :
    ¬ ThirdRange σ C := by
  intro h
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (3 / (C - 1)))
  have hK1 : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hK2 : 3 / (C - 1) < K := (le_max_right _ _).trans_lt hK
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this
  have hNpos : ∀ k, 1 ≤ σ ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have hW := (h (fun k => K * σ ^ k + k + K * σ ^ k) (fun k => by
    have := Nat.mul_le_mul hKpos (hNpos k)
    change 2 ≤ K * σ ^ k + k + K * σ ^ k
    omega)).1 (by
      filter_upwards [eventually_gt_atTop 0] with k hk
      refine (DR_linear hk hKpos).trans ?_
      have hN : (0 : ℝ) < (σ : ℝ) ^ k := pow_pos spos k
      have hC' : 0 < C - 1 := by linarith
      have : 3 / (K : ℝ) ≤ C - 1 := by
        rw [div_le_iff₀ (by linarith)]
        rw [div_lt_iff₀ hC'] at hK2
        linarith
      gcongr
      linarith)
  obtain ⟨c, hc⟩ := hW.bound
  have hlog : 0 < Real.log σ := Real.log_pos (by exact_mod_cast hσ)
  obtain ⟨k0, hk0⟩ := exists_nat_gt (|c| * (2 * K + 1) / Real.log σ)
  obtain ⟨k, hk, hkk⟩ := (hc.and (eventually_ge_atTop k0)).exists
  have hN : (0 : ℝ) < (σ : ℝ) ^ k := pow_pos spos k
  have hkN : (k : ℝ) ≤ (σ : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_pow_self (by omega : 1 < σ)).le
  have hk' : |c| * (2 * K + 1) / Real.log σ < k := hk0.trans_le (by exact_mod_cast hkk)
  rw [div_lt_iff₀ hlog] at hk'
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hk
  push_cast at hk
  have h1 : c * ((K : ℝ) * (σ : ℝ) ^ k + k + K * (σ : ℝ) ^ k)
      ≤ |c| * ((2 * K + 1) * (σ : ℝ) ^ k) := by
    apply mul_le_mul (le_abs_self c) (by linarith) (by positivity) (abs_nonneg c)
  have h2 : (σ : ℝ) ^ k * (|c| * (2 * K + 1)) < (σ : ℝ) ^ k * (k * Real.log σ) :=
    mul_lt_mul_of_pos_left hk' hN
  linarith

theorem solution : ¬ Statement := by
  rintro ⟨C, hC, h⟩
  exact not_thirdRange 2 le_rfl C hC (h 2 le_rfl)

end Swarm
