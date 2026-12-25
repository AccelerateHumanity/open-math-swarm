import Mathlib

namespace Swarm

open Set Filter Topology

/-- `comp f i n` is the paper's `f_i^n = f_{i+(n-1)} ∘ ⋯ ∘ f_i`, the composition of `n` maps
starting with `f_i`; `comp f i 0 = id`. The maps of the system are `f 1, f 2, f 3, …`
(the value `f 0` is never used when `i ≥ 1`). -/
def comp {X : Type*} (f : ℕ → X → X) (i : ℕ) : ℕ → X → X
  | 0 => id
  | n + 1 => f (i + n) ∘ comp f i n

/-- Strong transitivity of `(X, f_{1,∞})`: for every nonempty open `U` there is `M ≥ 1` with
`⋃_{i=1}^M f_1^i(U) = X`. -/
def StronglyTransitive {X : Type*} [TopologicalSpace X] (f : ℕ → X → X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ M : ℕ, 1 ≤ M ∧ (⋃ i ∈ Set.Icc 1 M, comp f 1 i '' U) = Set.univ

/-- `N(U,V) = {n ≥ 1 : f_1^n(U) ∩ V ≠ ∅}`. -/
def hitting {X : Type*} (f : ℕ → X → X) (U V : Set X) : Set ℕ :=
  {n | 1 ≤ n ∧ (comp f 1 n '' U ∩ V).Nonempty}

/-- A set `A` of positive integers is syndetic if there is a positive integer `M` such that
`{i, i+1, …, i+M} ∩ A ≠ ∅` for every `i ≥ 1`. -/
def Syndetic (A : Set ℕ) : Prop :=
  ∃ M : ℕ, 1 ≤ M ∧ ∀ i : ℕ, 1 ≤ i → (Set.Icc i (i + M) ∩ A).Nonempty

/-- Syndetical transitivity of `(X, f_{1,∞})`: `N(U,V)` is syndetic for all nonempty
open `U`, `V`. -/
def SyndeticallyTransitive {X : Type*} [TopologicalSpace X] (f : ℕ → X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty → Syndetic (hitting f U V)

/-- Question 2 of H. Zeng, "A note on multi-transitivity in non-autonomous discrete systems"
(arXiv:2505.24657), read as an assertion: for every compact metric space `X` and every sequence
`f_1, f_2, …` of continuous self-maps of `X`, if `(X, f_{1,∞})` is strongly transitive then it is
syndetically transitive. -/
def Statement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (f : ℕ → X → X),
    (∀ n, 1 ≤ n → Continuous (f n)) → StronglyTransitive f → SyndeticallyTransitive f

/-- Collective convergence of the tails to the iterates of `g`: `f_r^k` is uniformly close to
`g^k` for all large `r`, uniformly in `k`. -/
def CollectivelyConverges {X : Type*} [MetricSpace X] (f : ℕ → X → X) (g : X → X) : Prop :=
  ∀ ε > 0, ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ k : ℕ, ∀ x, dist (comp f r k x) (g^[k] x) < ε

lemma comp_add {X : Type*} (f : ℕ → X → X) (a i n : ℕ) (x : X) :
    comp f a (i + n) x = comp f (a + i) n (comp f a i x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f (a + (i + n)) (comp f a (i + n) x) = f (a + i + n) (comp f (a + i) n (comp f a i x))
    rw [ih, add_assoc]

lemma comp_continuous {X : Type*} [TopologicalSpace X] {f : ℕ → X → X}
    (hf : ∀ n, 1 ≤ n → Continuous (f n)) (n : ℕ) : Continuous (comp f 1 n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (hf _ (by omega)).comp ih

lemma StronglyTransitive.exists_hit {X : Type*} [TopologicalSpace X] {f : ℕ → X → X}
    (h : StronglyTransitive f) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ M : ℕ, ∀ x, ∃ i, 1 ≤ i ∧ i ≤ M ∧ ∃ u ∈ U, comp f 1 i u = x := by
  obtain ⟨M, -, hM⟩ := h U hU hne
  refine ⟨M, fun x => ?_⟩
  have hx : x ∈ ⋃ i ∈ Set.Icc 1 M, comp f 1 i '' U := hM ▸ Set.mem_univ x
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_image] at hx
  obtain ⟨i, hi, u, hu, e⟩ := hx
  exact ⟨i, hi.1, hi.2, u, hu, e⟩

/-! ### Two-point example: collective convergence, homeomorphisms, but not syndetic -/

/-- `f_1 = f_2 =` swap, `f_n = id` otherwise, on the two-point space. -/
def swapSys (n : ℕ) : Bool → Bool := if n = 1 ∨ n = 2 then not else id

lemma swapSys_comp (n : ℕ) : comp swapSys 1 (n + 2) = id := by
  induction n with
  | zero => funext b; cases b <;> simp [comp, swapSys]
  | succ n ih =>
    show swapSys (1 + (n + 2)) ∘ comp swapSys 1 (n + 2) = id
    rw [ih]
    have : swapSys (1 + (n + 2)) = id := by
      unfold swapSys; rw [ite_eq_right (by omega)]
    rw [this]; rfl

lemma swapSys_strong : StronglyTransitive swapSys := by
  rintro U - ⟨u, hu⟩
  refine ⟨2, by norm_num, Set.eq_univ_of_forall fun x => ?_⟩
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_image]
  by_cases h : u = x
  · exact ⟨2, by norm_num, u, hu, by rw [swapSys_comp 0]; exact h⟩
  · refine ⟨1, by norm_num, u, hu, ?_⟩
    cases u <;> cases x <;> simp_all [comp, swapSys]

lemma swapSys_not_syndetic : ¬ SyndeticallyTransitive swapSys := by
  intro h
  obtain ⟨M, -, hM⟩ := h {false} {true} (isOpen_discrete _) ⟨_, rfl⟩ (isOpen_discrete _) ⟨_, rfl⟩
  obtain ⟨n, hn, -, y, ⟨u, hu, e⟩, hy⟩ := hM 2 (by norm_num)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := hn.1; omega⟩
  rw [swapSys_comp] at e
  simp_all

/-- For any metric on the two-point space the tails of `swapSys` converge collectively to `id`. -/
lemma swapSys_collective [MetricSpace Bool] : CollectivelyConverges swapSys id := by
  intro ε hε
  refine ⟨3, fun r hr k x => ?_⟩
  have : comp swapSys r k = id := by
    induction k with
    | zero => rfl
    | succ k ih =>
      show swapSys (r + k) ∘ comp swapSys r k = id
      rw [ih]; unfold swapSys; rw [ite_eq_right (by omega)]; rfl
  rw [this, Function.iterate_id]; simpa using hε

/-! ### Rotations of the circle by `1/n` -/

/-- `f_n` is the rotation of `ℝ/ℤ` by `1/n`. -/
noncomputable def rotSys (n : ℕ) (x : UnitAddCircle) : UnitAddCircle :=
  x + ((1 / (n : ℝ) : ℝ) : UnitAddCircle)

/-- Harmonic numbers. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := Finset.sum_range_succ _ _

lemma H_tendsto : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop

lemma H_mono : Monotone H :=
  monotone_nat_of_le_succ fun n => by rw [H_succ]; have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
                                      linarith

lemma rot_comp (n : ℕ) (x : UnitAddCircle) :
    comp rotSys 1 n x = x + ((H n : ℝ) : UnitAddCircle) := by
  induction n with
  | zero => simp [comp, H]
  | succ n ih =>
    show rotSys (1 + n) (comp rotSys 1 n x) = _
    rw [ih, H_succ, rotSys, AddCircle.coe_add, add_assoc]
    congr 4
    push_cast; ring

lemma rot_strong : StronglyTransitive rotSys := by
  rintro U hU ⟨u, hu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU u hu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨M, hM⟩ := (H_tendsto.eventually_ge_atTop (H N + 1)).exists
  refine ⟨M + 1, by omega, Set.eq_univ_of_forall fun x => ?_⟩
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_image]
  -- a lift `t` of `x - u` in `(H N, H N + 1]`
  obtain ⟨t, ht, htx⟩ : ∃ t ∈ Set.Ioc (H N) (H N + 1), ((t : ℝ) : UnitAddCircle) = x - u := by
    have := AddCircle.coe_image_Ioc_eq (p := (1 : ℝ)) (H N)
    have hx : x - u ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioc (H N) (H N + 1) := by
      rw [this]; trivial
    exact hx
  have hex : ∃ i, t ≤ H i := ⟨M, ht.2.trans hM⟩
  classical
  set i := Nat.find hex with hi
  have hi1 : t ≤ H i := Nat.find_spec hex
  have hiM : i ≤ M := Nat.find_min' hex (ht.2.trans hM)
  have hNi : N < i := by
    by_contra hc
    have := H_mono (not_lt.1 hc)
    linarith [ht.1]
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj2 : H j < t := not_le.1 (Nat.find_min hex (by omega))
  have hstep : H i - t < ε := by
    rw [hj, H_succ]
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : N ≤ j := by omega
      exact_mod_cast Nat.succ_le_succ this
    linarith
  refine ⟨i, ⟨by omega, by omega⟩, u + ((t - H i : ℝ) : UnitAddCircle), hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    calc ‖((t - H i : ℝ) : UnitAddCircle)‖ ≤ |t - H i| := by
          rw [UnitAddCircle.norm_eq]; simpa using round_le (t - H i) 0
      _ < ε := by rw [abs_lt]; constructor <;> linarith
  · rw [rot_comp, add_assoc, ← AddCircle.coe_add, sub_add_cancel, htx]; abel

lemma rot_not_syndetic : ¬ SyndeticallyTransitive rotSys := by
  intro h
  obtain ⟨K, -, hK⟩ := h (Metric.ball 0 (1/8)) (Metric.ball ((1/2 : ℝ) : UnitAddCircle) (1/8))
    Metric.isOpen_ball ⟨0, by simp⟩ Metric.isOpen_ball ⟨_, Metric.mem_ball_self (by norm_num)⟩
  -- choose an integer `m` and the first `i` with `m ≤ H i`, large enough
  obtain ⟨L, hL⟩ := exists_nat_gt (4 * ((K : ℝ) + 1))
  obtain ⟨m, hm⟩ := exists_nat_gt (H L)
  have hex : ∃ i, (m : ℝ) ≤ H i := (H_tendsto.eventually_ge_atTop _).exists
  classical
  set i := Nat.find hex with hi
  have hi1 : (m : ℝ) ≤ H i := Nat.find_spec hex
  have hLi : L < i := by
    by_contra hc
    have := H_mono (not_lt.1 hc)
    linarith
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj2 : H j < m := not_le.1 (Nat.find_min hex (by omega))
  have hLj : (L : ℝ) ≤ j := by exact_mod_cast (by omega : L ≤ j)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hjpos : (0 : ℝ) < j := by linarith
  have growth : ∀ k : ℕ, H (j + k) ≤ H j + k * (1 / (j : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, H_succ]
      have : 1 / (((j + k : ℕ) : ℝ) + 1) ≤ 1 / (j : ℝ) := by
        apply one_div_le_one_div_of_le hjpos
        push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      push_cast at *; linarith
  obtain ⟨n, hn, -, y, ⟨u, hu, e⟩, hy⟩ := hK i (by omega)
  have h1 : (m : ℝ) ≤ H n := hi1.trans (H_mono hn.1)
  have h2 : H n < m + 1/4 := by
    have a := (H_mono (show n ≤ j + (K + 1) by have := hn.2; omega)).trans (growth (K + 1))
    have b : ((K + 1 : ℕ) : ℝ) * (1 / (j : ℝ)) < 1/4 := by
      rw [mul_one_div, div_lt_iff₀ hjpos]; push_cast; linarith
    linarith
  rw [rot_comp] at e
  rw [Metric.mem_ball, dist_zero_right] at hu
  rw [Metric.mem_ball, dist_eq_norm, ← e] at hy
  have h3 : ‖((H n - m - 1/2 : ℝ) : UnitAddCircle)‖ < 1/4 := by
    have e2 : ((H n - m - 1/2 : ℝ) : UnitAddCircle)
        = (u + ((H n : ℝ) : UnitAddCircle) - ((1/2 : ℝ) : UnitAddCircle)) - u := by
      have hm0 : ((m : ℝ) : UnitAddCircle) = 0 := by
        have := AddCircle.coe_nsmul (p := (1:ℝ)) (n := m) (x := 1)
        rw [AddCircle.coe_period, smul_zero] at this
        simpa using this
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hm0]; abel
    rw [e2]
    calc _ ≤ _ := norm_sub_le _ _
      _ < 1/4 := by linarith
  rw [(AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2
    (by rw [abs_le]; constructor <;> norm_num <;> linarith)] at h3
  rw [abs_lt] at h3
  linarith [h3.1]

/-! ### On spaces without isolated points collective convergence restores the implication -/

section positive

variable {X : Type*} [MetricSpace X] [CompactSpace X] {f : ℕ → X → X}

/-- If no point is isolated and the system is strongly transitive, no `f_1^j` is constant on a
nonempty open set. -/
lemma no_collapse (hf : ∀ n, 1 ≤ n → Continuous (f n)) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (h : StronglyTransitive f) (j : ℕ) (p : X) : interior (comp f 1 j ⁻¹' {p}) = ∅ := by
  by_contra hne
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 hne
  have key : ∀ x, ∃ i, comp f 1 i w = x := by
    intro x
    by_contra hx
    push Not at hx
    have hev : ∀ᶠ a in 𝓝 w, a ∈ interior (comp f 1 j ⁻¹' {p}) ∧
        ∀ i ∈ Finset.range j, comp f 1 i a ≠ x := by
      refine Filter.Eventually.and (isOpen_interior.mem_nhds hw) ?_
      rw [Filter.eventually_all_finset]
      intro i _
      exact (comp_continuous hf i).continuousAt.eventually_ne (hx i)
    obtain ⟨W, hW, hWo, hwW⟩ := eventually_nhds_iff.1 hev
    obtain ⟨M, hM⟩ := h.exists_hit hWo ⟨w, hwW⟩
    obtain ⟨i, -, -, a, ha, e⟩ := hM x
    by_cases hij : i < j
    · exact (hW a ha).2 i (Finset.mem_range.2 hij) e
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hij)
      have ea : comp f 1 j a = p := interior_subset (hW a ha).1
      have ew : comp f 1 j w = p := interior_subset hw
      apply hx (j + k)
      rw [← e, comp_add, comp_add, ea, ew]
  have : Nonempty X := ⟨w⟩
  obtain ⟨i, z, hz⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i : ℕ => ({comp f 1 i w} : Set X)) (fun i => isClosed_singleton)
    (Set.eq_univ_of_forall fun x => by
      obtain ⟨i, hi⟩ := key x; exact Set.mem_iUnion.2 ⟨i, hi.symm⟩)
  apply hX (comp f 1 i w)
  have : interior ({comp f 1 i w} : Set X) = {comp f 1 i w} := by
    refine Set.Subset.antisymm interior_subset ?_
    rintro y rfl
    have := interior_subset hz
    rw [Set.mem_singleton_iff] at this
    rwa [this] at hz
  rw [← this]; exact isOpen_interior

/-- Late images already cover: for every `r`, finitely many `f_1^i(U)` with `i ≥ r` cover `X`. -/
lemma late_cover (hf : ∀ n, 1 ≤ n → Continuous (f n)) (hX : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (h : StronglyTransitive f) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (r : ℕ) :
    ∃ M : ℕ, ∀ x, ∃ i, r ≤ i ∧ i ≤ M ∧ ∃ u ∈ U, comp f 1 i u = x := by
  obtain ⟨u, hu⟩ := hne
  have hd : Dense (⋂ q : ℕ × ℕ, (comp f 1 q.2 ⁻¹' {comp f 1 q.1 u})ᶜ) := by
    apply dense_iInter_of_isOpen
    · intro q
      exact (isClosed_singleton.preimage (comp_continuous hf q.2)).isOpen_compl
    · intro q
      exact interior_eq_empty_iff_dense_compl.1 (no_collapse hf hX h _ _)
  obtain ⟨v, hv, hvU⟩ := hd.exists_mem_open hU ⟨u, hu⟩
  have hsep : ∀ i j, comp f 1 i u ≠ comp f 1 j v := by
    intro i j e
    exact Set.mem_iInter.1 hv (i, j) e.symm
  have hev : ∀ᶠ q : X × X in 𝓝 (u, v), ∀ s ∈ Finset.range r ×ˢ Finset.range r,
      comp f 1 s.1 q.1 ≠ comp f 1 s.2 q.2 := by
    rw [Filter.eventually_all_finset]
    intro s _
    exact (isOpen_ne_fun ((comp_continuous hf s.1).comp continuous_fst)
      ((comp_continuous hf s.2).comp continuous_snd)).mem_nhds (hsep s.1 s.2)
  obtain ⟨A, B, hA, huA, hB, hvB, hAB⟩ := mem_nhds_prod_iff'.1 hev
  obtain ⟨M₁, h₁⟩ := h.exists_hit (hA.inter hU) ⟨u, huA, hu⟩
  obtain ⟨M₂, h₂⟩ := h.exists_hit (hB.inter hU) ⟨v, hvB, hvU⟩
  refine ⟨max M₁ M₂, fun x => ?_⟩
  obtain ⟨i, -, hi, a, ha, ea⟩ := h₁ x
  obtain ⟨j, -, hj, b, hb, eb⟩ := h₂ x
  by_cases hir : r ≤ i
  · exact ⟨i, hir, hi.trans (le_max_left _ _), a, ha.2, ea⟩
  by_cases hjr : r ≤ j
  · exact ⟨j, hjr, hj.trans (le_max_right _ _), b, hb.2, eb⟩
  exfalso
  have hmem : (a, b) ∈ A ×ˢ B := ⟨ha.1, hb.1⟩
  exact hAB hmem (i, j) (by simp; omega) (ea.trans eb.symm)

/-- Positive counterpart: on a compact metric space without isolated points, if the tails converge
collectively to the iterates of some map `g`, then strong transitivity implies syndetical
transitivity. -/
theorem syndetic_of_collective (hf : ∀ n, 1 ≤ n → Continuous (f n))
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) {g : X → X} (hg : CollectivelyConverges f g)
    (h : StronglyTransitive f) : SyndeticallyTransitive f := by
  have hone : ∀ ε > 0, ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ x, dist (f r x) (g x) < ε := by
    intro ε hε
    obtain ⟨r₀, hr⟩ := hg ε hε
    exact ⟨r₀, fun r hrr x => by simpa [comp] using hr r hrr 1 x⟩
  have hgc : Continuous g := by
    have ht : TendstoUniformly (fun n => f (n + 1)) g atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨r₀, hr⟩ := hone ε hε
      filter_upwards [eventually_ge_atTop r₀] with n hn x
      rw [dist_comm]; exact hr (n + 1) (by omega) x
    exact ht.continuous (Filter.Frequently.of_forall fun n => hf _ (by omega))
  have hgs : Function.Surjective g := by
    intro x
    have hcl : IsClosed (Set.range g) := (isCompact_range hgc).isClosed
    have : x ∈ closure (Set.range g) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r₀, hr⟩ := hone ε hε
      obtain ⟨M, hM⟩ := late_cover hf hX h isOpen_univ ⟨x, trivial⟩ (r₀ + 1)
      obtain ⟨i, hi, -, a, -, e⟩ := hM x
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨g (comp f 1 j a), ⟨_, rfl⟩, ?_⟩
      rw [← e]
      exact hr (1 + j) (by omega) _
    rwa [hcl.closure_eq] at this
  intro U V hU hUne hV ⟨y, hy⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV y hy
  obtain ⟨r₀, hr⟩ := hg ε hε
  obtain ⟨M, hM⟩ := late_cover hf hX h hU hUne r₀
  refine ⟨M + 1, by omega, fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := hgs.iterate n y
  obtain ⟨i, hi, hiM, u, hu, e⟩ := hM z
  refine ⟨i + n, ⟨by omega, by omega⟩, by omega, comp f 1 (i + n) u, ⟨u, hu, rfl⟩, hball ?_⟩
  rw [Metric.mem_ball, comp_add, e, ← hz]
  exact hr (1 + i) (by omega) n z

end positive

/-- The answer to Question 2 is negative: rotations of the circle by `1/n` are a counterexample
(and so is `swapSys`, on two points, even with collective convergence). -/
theorem solution : ¬ Statement := by
  intro h
  refine rot_not_syndetic (h UnitAddCircle rotSys (fun n _ => ?_) rot_strong)
  exact continuous_id.add continuous_const

end Swarm
