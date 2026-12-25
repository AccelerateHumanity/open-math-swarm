import Mathlib

namespace Swarm

open Finset

/-- The multiplicities of a tuple `x = (x_1, ..., x_m)` with entries in `[n+1]`: the multiset of the
nonzero numbers `#{j | x_j = i}`, for `i` in `[n+1]`. The value `i ∈ [n+1] = {1, ..., n+1}` is
represented by the element `i - 1` of `Fin (n+1)`, and the position `j ∈ [m]` by `j - 1` in `Fin m`.
For a weakly increasing tuple these are the lengths of the maximal runs of equal entries. -/
def runSizes {m n : ℕ} (x : Fin m → Fin (n + 1)) : Multiset ℕ :=
  ((univ : Finset (Fin (n + 1))).val.map
    (fun i => (univ.filter (fun j => x j = i)).card)).filter (fun a => a ≠ 0)

/-- `max (max_j (x_j - j), 0)`: the supremum over `j` of the truncated differences `x_j - j`, where
`x_j` and `j` are the 1-based values `(x j) + 1` and `j + 1`. -/
def defect {m n : ℕ} (x : Fin m → Fin (n + 1)) : ℕ :=
  univ.sup (fun j : Fin m => ((x j : ℕ) + 1) - ((j : ℕ) + 1))

/-- The defective Kreweras number `Krew_{d,n}(lam)` of a partition `lam` of `m`: the number of weakly
increasing tuples in `[n+1]^m` whose run lengths are the parts of `lam` in some order and for which
`max (max_j (x_j - j), 0) = d`. -/
noncomputable def krew (d n : ℕ) {m : ℕ} (lam : m.Partition) : ℕ :=
  Nat.card {x : Fin m → Fin (n + 1) // Monotone x ∧ runSizes x = lam.parts ∧ defect x = d}

/-- Conjecture 3.11 of Garcia, Harris, Moon, Ortiz, Quesada, Rivera Sánchez, Williams and Wilson,
"The Defective Parking Space and Defective Kreweras Numbers" (arXiv:2405.14635):
for `n ≥ d + m - 1` and a partition `lam` of `m` with `k` parts,
`Krew_{d,n}(lam) = (m + d k)/(m + d) * 1/(m + d + 1) *
  multinomial (m + d + 1; m + d + 1 - k, μ_1(lam), ..., μ_m(lam))`,
where `μ_i(lam)` is the number of parts of `lam` equal to `i`. -/
def Statement : Prop :=
  ∀ m n d : ℕ, 1 ≤ m → 1 ≤ n → d + m - 1 ≤ n → ∀ lam : m.Partition,
    (krew d n lam : ℚ) =
      ((m : ℚ) + d * (Multiset.card lam.parts : ℚ)) / ((m : ℚ) + d) * (1 / ((m : ℚ) + d + 1)) *
        (Nat.multinomial (Finset.range (m + 1))
          (fun i => if i = 0 then m + d + 1 - Multiset.card lam.parts else lam.parts.count i) : ℚ)

/-- Nonzero entries of a weak composition. -/
def ps {N : ℕ} (α : Fin N → ℕ) : Multiset ℕ :=
  ((univ : Finset (Fin N)).val.map α).filter (fun a => a ≠ 0)

lemma ps_cons {N : ℕ} (v : ℕ) (β : Fin N → ℕ) :
    ps (Fin.cons v β : Fin (N + 1) → ℕ) = if v = 0 then ps β else v ::ₘ ps β := by
  unfold ps
  rw [Fin.univ_succ]
  simp only [Finset.cons_val, Multiset.map_cons, Fin.cons_zero, Finset.map_val, Multiset.map_map]
  have : ((Fin.cons v β : Fin (N + 1) → ℕ) ∘ (⟨Fin.succ, Fin.succ_injective _⟩ : Fin N ↪ Fin (N+1)))
      = β := by
    funext i; simp
  rw [this]
  split_ifs with h
  · subst h; simp
  · simp [h]

/-- Partial sums of a weak composition. -/
def pre {N : ℕ} (α : Fin N → ℕ) (t : ℕ) : ℕ := ∑ i : Fin N, if (i : ℕ) < t then α i else 0

lemma pre_cons {N : ℕ} (v : ℕ) (β : Fin N → ℕ) (t : ℕ) :
    pre (Fin.cons v β : Fin (N + 1) → ℕ) (t + 1) = v + pre β t := by
  unfold pre
  rw [Fin.sum_univ_succ]
  simp

/-- The ballot condition. -/
def Good {N : ℕ} (d : ℕ) (s : Multiset ℕ) (α : Fin N → ℕ) : Prop :=
  ps α = s ∧ ∀ t ≤ N, t ≤ s.sum + d → t ≤ d + pre α t

/-- Weak compositions with the ballot condition, listed by their first entry. -/
def A : (N : ℕ) → ℕ → Multiset ℕ → Finset (Fin N → ℕ)
  | 0, _, s => if s = 0 then {0} else ∅
  | N + 1, d, s => if s = 0 then {0} else
      ((insert 0 s.toFinset).filter (fun v => 1 ≤ d + v)).biUnion
        (fun v => (A N (d + v - 1) (s.erase v)).image (fun β => (Fin.cons v β : Fin (N + 1) → ℕ)))

lemma ps_eq_zero {N : ℕ} (α : Fin N → ℕ) : ps α = 0 ↔ α = 0 := by
  unfold ps
  rw [Multiset.filter_eq_nil]
  constructor
  · intro h
    funext i
    have := h (α i) (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    simpa using this
  · rintro rfl a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 ha
    simp

lemma sum_pos_of {s : Multiset ℕ} (h0 : 0 ∉ s) (hs : s ≠ 0) : 1 ≤ s.sum := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) a ha
  have : a ≠ 0 := fun h => h0 (h ▸ ha)
  omega

lemma sum_erase' {s : Multiset ℕ} {v : ℕ} (h0 : 0 ∉ s) (hv : v = 0 ∨ v ∈ s) :
    v + (s.erase v).sum = s.sum := by
  rcases hv with rfl | hv
  · rw [Multiset.erase_of_notMem h0]; simp
  · exact Multiset.sum_erase hv

lemma mem_A (N : ℕ) : ∀ (d : ℕ) (s : Multiset ℕ), 0 ∉ s → s.sum + d ≤ N → ∀ α : Fin N → ℕ,
    α ∈ A N d s ↔ Good d s α := by
  induction N with
  | zero =>
    intro d s h0 hN α
    have hs : s = 0 := by
      by_contra h
      have := sum_pos_of h0 h
      omega
    subst hs
    simp only [A, if_true, Good, ps_eq_zero, Finset.mem_singleton]
    constructor
    · intro h; exact ⟨h, fun t ht _ => by omega⟩
    · exact fun h => h.1
  | succ N ih =>
    intro d s h0 hN α
    by_cases hs : s = 0
    · subst hs
      simp only [A, if_true, Good, ps_eq_zero, Finset.mem_singleton, Multiset.sum_zero]
      constructor
      · intro h; exact ⟨h, fun t _ ht => by omega⟩
      · exact fun h => h.1
    · have hpos := sum_pos_of h0 hs
      simp only [A, if_neg hs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
        Multiset.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨v, ⟨hv, hdv⟩, β, hβ, rfl⟩
        have hsum := sum_erase' h0 hv
        have h0' : 0 ∉ s.erase v := fun h => h0 (Multiset.mem_of_mem_erase h)
        rw [ih _ _ h0' (by omega)] at hβ
        obtain ⟨h1, h2⟩ := hβ
        refine ⟨?_, ?_⟩
        · rw [ps_cons, h1]
          split_ifs with hv0
          · subst hv0; exact Multiset.erase_of_notMem h0
          · exact Multiset.cons_erase (hv.resolve_left hv0)
        · intro t ht ht'
          cases t with
          | zero => omega
          | succ t =>
            rw [pre_cons]
            have := h2 t (by omega) (by omega)
            omega
      · rintro ⟨h1, h2⟩
        obtain ⟨v, β, rfl⟩ : ∃ v β, α = (Fin.cons v β : Fin (N + 1) → ℕ) :=
          ⟨α 0, Fin.tail α, (Fin.cons_self_tail α).symm⟩
        have hdv : 1 ≤ d + v := by
          have := h2 1 (by omega) (by omega)
          have h4 := pre_cons v β 0
          have h3 : pre β 0 = 0 := by simp [pre]
          rw [zero_add] at h4
          omega
        rw [ps_cons] at h1
        have hv : v = 0 ∨ v ∈ s := by
          by_cases hv0 : v = 0
          · exact Or.inl hv0
          · rw [if_neg hv0] at h1
            right; rw [← h1]; exact Multiset.mem_cons_self _ _
        have hsum := sum_erase' h0 hv
        have h0' : 0 ∉ s.erase v := fun h => h0 (Multiset.mem_of_mem_erase h)
        refine ⟨v, ⟨hv, hdv⟩, β, ?_, rfl⟩
        rw [ih _ _ h0' (by omega)]
        refine ⟨?_, ?_⟩
        · split_ifs at h1 with hv0
          · subst hv0; rw [h1, Multiset.erase_of_notMem h0]
          · rw [← h1, Multiset.erase_cons_head]
        · intro t ht ht'
          have := h2 (t + 1) (by omega) (by omega)
          rw [pre_cons] at this
          omega

/-- Product of the factorials of the multiplicities. -/
def W (s : Multiset ℕ) : ℕ := ∏ v ∈ s.toFinset, (s.count v).factorial

lemma W_eq {s : Multiset ℕ} {T : Finset ℕ} (h : s.toFinset ⊆ T) :
    W s = ∏ v ∈ T, (s.count v).factorial := by
  unfold W
  apply Finset.prod_subset h
  intro v _ hv
  rw [Multiset.mem_toFinset] at hv
  rw [Multiset.count_eq_zero_of_notMem hv]; rfl

lemma W_pos (s : Multiset ℕ) : 0 < W s := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

lemma W_erase {s : Multiset ℕ} {v : ℕ} (hv : v ∈ s) : W s = s.count v * W (s.erase v) := by
  have hv' : v ∈ s.toFinset := Multiset.mem_toFinset.2 hv
  have hsub : (s.erase v).toFinset ⊆ s.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset] at *
    exact Multiset.mem_of_mem_erase hx
  rw [W_eq hsub, W, ← Finset.mul_prod_erase _ _ hv', ← Finset.mul_prod_erase _ _ hv']
  have h1 : ∏ x ∈ s.toFinset.erase v, ((s.erase v).count x).factorial =
      ∏ x ∈ s.toFinset.erase v, (s.count x).factorial := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h1, Multiset.count_erase_self, ← mul_assoc,
    Nat.mul_factorial_pred (Multiset.count_pos.2 hv).ne']

lemma card_le_sum {s : Multiset ℕ} (h0 : 0 ∉ s) : Multiset.card s ≤ s.sum := by
  have := Multiset.card_nsmul_le_sum (s := s) (a := 1) (fun x hx => by
    have : x ≠ 0 := fun h => h0 (h ▸ hx)
    omega)
  simpa using this

lemma sum_count_mul (s : Multiset ℕ) (d : ℕ) :
    ∑ v ∈ s.toFinset, (s.count v) * (d + v) = d * Multiset.card s + s.sum := by
  have h1 : s.sum = ∑ v ∈ s.toFinset, s.count v * v := by
    conv_lhs => rw [← Multiset.map_id s]
    rw [Finset.sum_multiset_map_count]; simp
  rw [h1, ← Multiset.toFinset_sum_count_eq s, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros; ring

lemma card_A_succ (N d : ℕ) (s : Multiset ℕ) (hs : s ≠ 0) :
    (A (N + 1) d s).card =
      ∑ v ∈ (insert 0 s.toFinset).filter (fun v => 1 ≤ d + v),
        (A N (d + v - 1) (s.erase v)).card := by
  simp only [A, if_neg hs]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro v _
    apply Finset.card_image_of_injective
    exact Fin.cons_right_injective (α := fun _ => ℕ) v
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_image] at hx hy
    obtain ⟨β, _, rfl⟩ := hx
    obtain ⟨γ, _, h⟩ := hy
    have := congrFun h 0
    simp at this
    exact hvw this.symm

lemma card_A (N : ℕ) : ∀ (d : ℕ) (s : Multiset ℕ), 0 ∉ s → s.sum + d ≤ N →
    ((A N d s).card : ℚ) = (d + 1) * ((s.sum + d).factorial : ℚ) /
      (((s.sum + d + 1 - Multiset.card s).factorial : ℚ) * W s) := by
  have base : ∀ d : ℕ, (1 : ℚ) = (d + 1) * (((0 : Multiset ℕ).sum + d).factorial : ℚ) /
      ((((0 : Multiset ℕ).sum + d + 1 - Multiset.card (0 : Multiset ℕ)).factorial : ℚ) *
        W 0) := by
    intro d
    have : W 0 = 1 := by simp [W]
    rw [this]
    simp only [Multiset.sum_zero, Multiset.card_zero, zero_add, Nat.sub_zero, Nat.factorial_succ]
    have := Nat.factorial_pos d
    push_cast
    field_simp
  induction N with
  | zero =>
    intro d s h0 hN
    have hs : s = 0 := by
      by_contra h
      have := sum_pos_of h0 h
      omega
    subst hs
    rw [← base d]; simp [A]
  | succ N ih =>
    intro d s h0 hN
    by_cases hs : s = 0
    · subst hs
      rw [← base d]; simp [A]
    · have hpos := sum_pos_of h0 hs
      have hk := card_le_sum h0
      rw [card_A_succ N d s hs]
      obtain ⟨K, hK⟩ : ∃ K, s.sum + d = K + 1 := ⟨s.sum + d - 1, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, s.sum + d + 1 - Multiset.card s = c + 1 :=
        ⟨s.sum + d - Multiset.card s, by omega⟩
      have hWq : (W s : ℚ) ≠ 0 := by exact_mod_cast (W_pos s).ne'
      have hfc : ((c + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have hfc' : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have h0T : (0 : ℕ) ∉ s.toFinset := by rwa [Multiset.mem_toFinset]
      rw [Finset.sum_filter, Finset.sum_insert h0T, Nat.cast_add, Nat.cast_sum]
      have hterm : ∀ v ∈ s.toFinset,
          ((if 1 ≤ d + v then (A N (d + v - 1) (s.erase v)).card else 0 : ℕ) : ℚ) =
            ((s.count v * (d + v) : ℕ) : ℚ) * (K.factorial / ((c + 1).factorial * W s)) := by
        intro v hv
        rw [Multiset.mem_toFinset] at hv
        have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
        have hsum := sum_erase' h0 (Or.inr hv)
        have h0' : 0 ∉ s.erase v := fun h => h0 (Multiset.mem_of_mem_erase h)
        rw [if_pos (by omega), ih _ _ h0' (by omega)]
        have hcard := Multiset.card_erase_add_one hv
        have e1 : (s.erase v).sum + (d + v - 1) = K := by omega
        have e2 : (s.erase v).sum + (d + v - 1) + 1 - Multiset.card (s.erase v) = c + 1 := by omega
        have e3 : ((d + v - 1 : ℕ) : ℚ) + 1 = d + v := by
          have : d + v - 1 + 1 = d + v := by omega
          exact_mod_cast this
        rw [e2, e1, e3]
        have hW := W_erase hv
        have hW' : (W (s.erase v) : ℚ) ≠ 0 := by exact_mod_cast (W_pos _).ne'
        have hcnt : (s.count v : ℚ) ≠ 0 := by exact_mod_cast (Multiset.count_pos.2 hv).ne'
        rw [hW]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_mul]
      have hzero : ((if 1 ≤ d + 0 then (A N (d + 0 - 1) (s.erase 0)).card else 0 : ℕ) : ℚ) =
          (d : ℚ) * (c + 1) * (K.factorial / ((c + 1).factorial * W s)) := by
        by_cases hd : d = 0
        · subst hd; simp
        · rw [if_pos (by omega), Multiset.erase_of_notMem h0, ih _ _ h0 (by omega)]
          have e1 : s.sum + (d + 0 - 1) = K := by omega
          have e2 : s.sum + (d + 0 - 1) + 1 - Multiset.card s = c := by omega
          have e3 : ((d + 0 - 1 : ℕ) : ℚ) + 1 = d := by
            have : d + 0 - 1 + 1 = d := by omega
            exact_mod_cast this
          rw [e2, e1, e3, Nat.factorial_succ]
          push_cast
          field_simp
      rw [hzero, hc, hK, Nat.factorial_succ K]
      have q1 : (s.sum : ℚ) + d = K + 1 := by exact_mod_cast hK
      have q2 : (c : ℚ) + Multiset.card s = s.sum + d := by
        have : c + Multiset.card s = s.sum + d := by omega
        exact_mod_cast this
      have q3 : (d : ℚ) * (c + 1) + (d * Multiset.card s + s.sum) = (d + 1) * (K + 1) := by
        linear_combination (d : ℚ) * q2 + (d + 1) * q1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      rw [← add_mul, q3]
      ring

/-- The multiplicity vector of a tuple. -/
def cnt {m n : ℕ} (x : Fin m → Fin (n + 1)) : Fin (n + 1) → ℕ :=
  fun i => (univ.filter (fun j => x j = i)).card

lemma pre_cnt {m n : ℕ} (x : Fin m → Fin (n + 1)) (t : ℕ) :
    pre (cnt x) t = (univ.filter (fun j => (x j : ℕ) < t)).card := by
  unfold pre cnt
  rw [← Finset.sum_filter]
  rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := univ.filter (fun i : Fin (n+1) => (i:ℕ) < t))]
  · apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    constructor
    · intro h; exact ⟨h ▸ hi, h⟩
    · exact fun h => h.2
  · intro j hj
    simpa using hj

lemma defect_le {m n : ℕ} (x : Fin m → Fin (n + 1)) (d : ℕ) :
    defect x ≤ d ↔ ∀ j, (x j : ℕ) ≤ j + d := by
  unfold defect
  rw [Finset.sup_le_iff]
  constructor
  · intro h j
    have := h j (Finset.mem_univ j)
    omega
  · intro h j _
    have := h j
    omega

lemma ballot_iff {m n d : ℕ} (hn : m + d ≤ n + 1) (x : Fin m → Fin (n + 1)) (hx : Monotone x) :
    (∀ j, (x j : ℕ) ≤ j + d) ↔ ∀ t ≤ n + 1, t ≤ m + d → t ≤ d + pre (cnt x) t := by
  constructor
  · intro h t _ ht
    rw [pre_cnt]
    by_contra hlt
    set c := (univ.filter (fun j => (x j : ℕ) < t)).card with hc
    have hsub : (univ.filter (fun j : Fin m => (j : ℕ) < c + 1)) ⊆
        univ.filter (fun j => (x j : ℕ) < t) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      have := h j
      omega
    have h1 := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at h1
    omega
  · intro h j
    by_contra hlt
    have h1 := h (j + d + 1) (by omega) (by omega)
    rw [pre_cnt] at h1
    have hsub : univ.filter (fun i => (x i : ℕ) < j + d + 1) ⊆
        (univ.filter (fun i : Fin m => (i : ℕ) < j)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      by_contra hij
      have : x j ≤ x i := hx (by rw [Fin.le_def]; omega)
      rw [Fin.le_def] at this
      omega
    have h2 := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at h2
    omega

lemma count_ofFn {m n : ℕ} (x : Fin m → Fin (n + 1)) (i : Fin (n + 1)) :
    (List.ofFn x).count i = cnt x i := by
  unfold cnt
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
  simp only [eq_comm]
  rfl

lemma cnt_inj {m n : ℕ} {x y : Fin m → Fin (n + 1)} (hx : Monotone x) (hy : Monotone y)
    (h : cnt x = cnt y) : x = y := by
  apply List.ofFn_injective
  have hp : (List.ofFn x).Perm (List.ofFn y) := by
    rw [List.perm_iff_count]
    intro i
    rw [count_ofFn, count_ofFn, h]
  exact hp.eq_of_sortedLE hx.sortedLE_ofFn hy.sortedLE_ofFn

lemma sum_ps {N : ℕ} (α : Fin N → ℕ) : (ps α).sum = ∑ i, α i := by
  unfold ps
  have h := Multiset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin N)).val.map α)
    (fun a => a ≠ 0)
  have h2 : (((univ : Finset (Fin N)).val.map α).filter (fun a => ¬ a ≠ 0)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro a ha
    simpa using (Multiset.mem_filter.1 ha).2
  rw [h2, add_zero] at h
  exact h

lemma cnt_surj {m n : ℕ} (α : Fin (n + 1) → ℕ) (h : ∑ i, α i = m) :
    ∃ x : Fin m → Fin (n + 1), Monotone x ∧ cnt x = α := by
  let M : Multiset (Fin (n + 1)) := ∑ i, Multiset.replicate (α i) i
  have hM : ∀ i, M.count i = α i := by
    intro i
    simp [M, Multiset.count_sum', Multiset.count_replicate]
  have hc : (M.sort (· ≤ ·)).length = m := by
    rw [Multiset.length_sort]
    simp [M, h]
  subst hc
  refine ⟨(M.sort (· ≤ ·)).get, ?_, ?_⟩
  · exact (Multiset.pairwise_sort M (· ≤ ·)).sortedLE.monotone_get
  · funext i
    rw [← count_ofFn, List.ofFn_get, ← Multiset.coe_count, Multiset.sort_eq, hM]

/-- The number of tuples of defect at most `d`. -/
lemma card_le_defect {m n d : ℕ} (hn : m + d ≤ n + 1) (s : Multiset ℕ) (h0 : 0 ∉ s)
    (hs : s.sum = m) :
    Nat.card {x : Fin m → Fin (n + 1) // Monotone x ∧ runSizes x = s ∧ defect x ≤ d} =
      (A (n + 1) d s).card := by
  classical
  rw [← Nat.card_eq_finsetCard]
  have hsum : s.sum + d ≤ n + 1 := by omega
  have hrun : ∀ x : Fin m → Fin (n + 1), runSizes x = ps (cnt x) := fun _ => rfl
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨cnt x.1, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨x, h1, h2, h3⟩ := x
    rw [mem_A _ _ _ h0 hsum]
    refine ⟨by rw [← hrun]; exact h2, ?_⟩
    rw [hs]
    exact (ballot_iff hn x h1).1 ((defect_le x d).1 h3)
  · rintro ⟨x, h1, _⟩ ⟨y, h2, _⟩ h
    exact Subtype.ext (cnt_inj h1 h2 (congrArg Subtype.val h))
  · rintro ⟨α, hα⟩
    have hα' := (mem_A _ _ _ h0 hsum α).1 hα
    obtain ⟨h1, h2⟩ := hα'
    have hm : ∑ i, α i = m := by rw [← sum_ps, h1, hs]
    obtain ⟨x, hx, rfl⟩ := cnt_surj α hm
    refine ⟨⟨x, hx, by rw [hrun]; exact h1, ?_⟩, rfl⟩
    rw [hs] at h2
    exact (defect_le x d).2 ((ballot_iff hn x hx).2 h2)

lemma card_split {m n d : ℕ} (s : Multiset ℕ) :
    Nat.card {x : Fin m → Fin (n + 1) // Monotone x ∧ runSizes x = s ∧ defect x ≤ d + 1} =
      Nat.card {x : Fin m → Fin (n + 1) // Monotone x ∧ runSizes x = s ∧ defect x ≤ d} +
      Nat.card {x : Fin m → Fin (n + 1) // Monotone x ∧ runSizes x = s ∧ defect x = d + 1} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Nat.le_succ_iff]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    omega

lemma multinomial_eq {m : ℕ} (d : ℕ) (lam : m.Partition) (hk : Multiset.card lam.parts ≤ m) :
    (Nat.multinomial (Finset.range (m + 1))
      (fun i => if i = 0 then m + d + 1 - Multiset.card lam.parts else lam.parts.count i) : ℚ) =
      (m + d + 1).factorial /
        (((m + d + 1 - Multiset.card lam.parts).factorial : ℚ) * W lam.parts) := by
  have h0 : (0 : ℕ) ∉ lam.parts := fun h => absurd (lam.parts_pos h) (lt_irrefl _)
  have hsub : lam.parts.toFinset ⊆ Finset.range (m + 1) := by
    intro i hi
    rw [Multiset.mem_toFinset] at hi
    have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) i hi
    rw [lam.parts_sum] at this
    rw [Finset.mem_range]; omega
  have hW := W_eq hsub
  have hcard : ∑ i ∈ Finset.range (m + 1), lam.parts.count i = Multiset.card lam.parts :=
    Multiset.sum_count_eq_card (fun a ha => hsub (Multiset.mem_toFinset.2 ha))
  have hc0 : lam.parts.count 0 = 0 := Multiset.count_eq_zero_of_notMem h0
  have hspec := Nat.multinomial_spec (Finset.range (m + 1))
    (fun i => if i = 0 then m + d + 1 - Multiset.card lam.parts else lam.parts.count i)
  rw [Finset.prod_range_succ', Finset.sum_range_succ'] at hspec
  rw [Finset.prod_range_succ', hc0] at hW
  rw [Finset.sum_range_succ', hc0] at hcard
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, if_true] at hspec
  have e : m + d + 1 = ∑ k ∈ Finset.range m, lam.parts.count (k + 1) +
      (m + d + 1 - Multiset.card lam.parts) := by omega
  rw [← e] at hspec
  rw [Nat.factorial_zero, mul_one] at hW
  rw [← hW] at hspec
  have hWq : (W lam.parts : ℚ) ≠ 0 := by exact_mod_cast (W_pos _).ne'
  have hf : ((m + d + 1 - Multiset.card lam.parts).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  rw [eq_div_iff (mul_ne_zero hf hWq), ← hspec]
  push_cast
  ring

theorem solution : Statement := by
  intro m n d hm _ hn lam
  have h0 : (0 : ℕ) ∉ lam.parts := fun h => absurd (lam.parts_pos h) (lt_irrefl _)
  have hs := lam.parts_sum
  have hk : Multiset.card lam.parts ≤ m := by
    have := card_le_sum h0
    rwa [hs] at this
  have hWq : (W lam.parts : ℚ) ≠ 0 := by exact_mod_cast (W_pos _).ne'
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [multinomial_eq d lam hk]
  have key : ∀ e : ℕ, e ≤ d →
      (Nat.card {x : Fin m → Fin (n + 1) // Monotone x ∧ runSizes x = lam.parts ∧ defect x ≤ e} : ℚ)
        = (e + 1) * ((m + e).factorial : ℚ) /
          (((m + e + 1 - Multiset.card lam.parts).factorial : ℚ) * W lam.parts) := by
    intro e he
    rw [card_le_defect (by omega) lam.parts h0 hs, card_A _ _ _ h0 (by omega), hs]
  unfold krew
  cases d with
  | zero =>
    have h := key 0 le_rfl
    simp only [Nat.le_zero] at h
    have hf : ((m + 0 + 1 - Multiset.card lam.parts).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    rw [h, Nat.factorial_succ (m + 0)]
    have : (m : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    simp only [add_zero, zero_mul, zero_add, one_mul]
    field_simp
  | succ e =>
    have h1 := key (e + 1) le_rfl
    have h2 := key e (by omega)
    rw [card_split] at h1
    push_cast at h1
    rw [h2] at h1
    obtain ⟨c, hc⟩ : ∃ c, m + e + 1 - Multiset.card lam.parts = c :=  ⟨_, rfl⟩
    have hc' : m + (e + 1) + 1 - Multiset.card lam.parts = c + 1 := by omega
    have hq : (c : ℚ) + Multiset.card lam.parts = m + e + 1 := by
      have : c + Multiset.card lam.parts = m + e + 1 := by omega
      exact_mod_cast this
    have hcq : (c : ℚ) = m + e + 1 - Multiset.card lam.parts := by linarith
    rw [hc, hc'] at h1
    rw [hc']
    have hf : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hc1 : (c : ℚ) + 1 ≠ 0 := by positivity
    have hm1 : (m : ℚ) + (e + 1) ≠ 0 := by positivity
    have hm2 : (m : ℚ) + (e + 1) + 1 ≠ 0 := by positivity
    rw [← eq_sub_iff_add_eq'] at h1
    rw [h1, Nat.factorial_succ (m + (e + 1)), ← add_assoc m e 1, Nat.factorial_succ (m + e),
      Nat.factorial_succ c]
    push_cast
    have hm3 : (m : ℚ) + e + 1 ≠ 0 := by positivity
    have hm4 : (m : ℚ) + e + 1 + 1 ≠ 0 := by positivity
    have hk' : (Multiset.card lam.parts : ℚ) = m + e + 1 - c := by linarith
    rw [hk']
    field_simp
    ring

end Swarm
