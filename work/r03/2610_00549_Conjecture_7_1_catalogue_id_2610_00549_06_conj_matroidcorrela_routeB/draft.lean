import Mathlib

namespace Swarm

open Finset

/-- `H = M - e - f`, the deletion of the two marked elements from the matroid `M`. -/
def deletePair {α : Type} (M : Matroid α) (e f : α) : Matroid α := M.delete {e, f}

open Classical in
/-- The unnormalised weight of a set `A` in the random independent set model on `H = M - e - f`:
the product of the element weights `z g`, `g ∈ A`, if `A` is independent in `H`, and `0` otherwise. -/
noncomputable def weight {α : Type} (M : Matroid α) (e f : α) (z : α → ℝ) (A : Finset α) : ℝ :=
  if (deletePair M e f).Indep (A : Set α) then ∏ g ∈ A, z g else 0

/-- The normalising constant (partition function). -/
noncomputable def partitionFunction {α : Type} [Fintype α] (M : Matroid α) (e f : α)
    (z : α → ℝ) : ℝ := ∑ A : Finset α, weight M e f z A

/-- Expectation of a function `X` of the random independent set `A` of `H = M - e - f`, where
`Pr(A)` is proportional to the product of the weights of the elements of `A`. -/
noncomputable def expectation {α : Type} [Fintype α] (M : Matroid α) (e f : α)
    (z : α → ℝ) (X : Finset α → ℝ) : ℝ :=
  ∑ A : Finset α, weight M e f z A / partitionFunction M e f z * X A

/-- Covariance of two functions of the random independent set. -/
noncomputable def covariance {α : Type} [Fintype α] (M : Matroid α) (e f : α)
    (z : α → ℝ) (X Y : Finset α → ℝ) : ℝ :=
  expectation M e f z (fun A => X A * Y A) - expectation M e f z X * expectation M e f z Y

open Classical in
/-- The indicator of the event `g ∈ cl_M(A)`, with the closure taken in `M`. -/
noncomputable def closureIndicator {α : Type} (M : Matroid α) (g : α) (A : Finset α) : ℝ :=
  if g ∈ M.closure (A : Set α) then 1 else 0

/-- Conjecture 7.1 of "Negative Correlations for Forests and the q<1 Random Cluster Model"
(arXiv:2610.00549). Let `M` be a finite matroid, `e, f` distinct elements of its ground set,
`H = M - e - f`, and let `z g ≥ 0` be weights. Sample an independent set `A` of `H` with probability
proportional to the product of the weights of its elements. Then the indicators of `e ∈ cl_M(A)` and
`f ∈ cl_M(A)` have nonnegative covariance. -/
def Statement : Prop :=
  ∀ (α : Type) [Fintype α] (M : Matroid α) (e f : α), e ∈ M.E → f ∈ M.E → e ≠ f →
    ∀ z : α → ℝ, (∀ g, 0 ≤ z g) →
      0 ≤ covariance M e f z (closureIndicator M e) (closureIndicator M f)

/-! ### The counterexample: a binary matroid on 54 elements, all weights equal to 1 -/

/-- Legs: two blocks of 13. -/
abbrev Leg := Bool × Fin 13
/-- Ground set: two elements per leg, and the two marked elements `inr true`, `inr false`. -/
abbrev El := (Leg × Bool) ⊕ Bool
/-- The ambient binary vector space. -/
abbrev Vec := (Leg → ZMod 2) × ZMod 2

/-- The representing vectors. -/
def vec : El → Vec
  | .inl (i, b) => (Pi.single i 1, if b then 1 else 0)
  | .inr c => (fun i => if i.1 = c then 1 else 0, 0)

lemma vec_aug (I J : Finset El) (hI : LinearIndepOn (ZMod 2) vec (I : Set El))
    (hJ : LinearIndepOn (ZMod 2) vec (J : Set El)) (h : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ LinearIndepOn (ZMod 2) vec ((insert e I : Finset El) : Set El) := by
  by_contra hcon
  push Not at hcon
  have hsub : Submodule.span (ZMod 2) (vec '' (J : Set El)) ≤
      Submodule.span (ZMod 2) (vec '' (I : Set El)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxI : x ∈ I
    · exact Submodule.subset_span ⟨x, hxI, rfl⟩
    · by_contra hns
      apply hcon x hx hxI
      rw [Finset.coe_insert]
      exact hI.insert hns
  have h1 := Submodule.finrank_mono hsub
  have hc : ∀ K : Finset El, LinearIndepOn (ZMod 2) vec (K : Set El) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (vec '' (K : Set El))) = K.card := by
    intro K hK
    have := finrank_span_eq_card (R := ZMod 2) hK
    rw [Set.image_eq_range]
    simpa using this
  rw [hc I hI, hc J hJ] at h1
  omega

/-- The binary matroid represented by `vec`, given by its independent sets. -/
noncomputable def Nind : IndepMatroid El :=
  IndepMatroid.ofFinset Set.univ (fun I => LinearIndepOn (ZMod 2) vec (I : Set El))
    (by simp) (fun I J hJ h => LinearIndepOn.mono hJ (by exact_mod_cast h))
    (fun I J hI hJ h => vec_aug I J hI hJ h) (fun I _ => Set.subset_univ _)

/-- The binary matroid represented by `vec`. -/
noncomputable def N : Matroid El := Nind.matroid

lemma N_E : N.E = Set.univ := rfl

lemma N_indep (I : Finset El) : N.Indep (I : Set El) ↔ LinearIndepOn (ZMod 2) vec (I : Set El) := by
  change Nind.Indep (I : Set El) ↔ _
  unfold Nind
  rw [IndepMatroid.ofFinset_indep]

lemma N_closure (I : Finset El) (hI : N.Indep (I : Set El)) (x : El) (hx : x ∉ I) :
    x ∈ N.closure (I : Set El) ↔ vec x ∈ Submodule.span (ZMod 2) (vec '' (I : Set El)) := by
  rw [hI.mem_closure_iff', N_E]
  have hI' := (N_indep I).1 hI
  rw [← Finset.coe_insert, N_indep, Finset.coe_insert]
  constructor
  · rintro ⟨-, h⟩
    by_contra hns
    exact hx (h (hI'.insert hns))
  · intro h
    refine ⟨trivial, fun h2 => ?_⟩
    exact absurd h (h2.notMem_span_of_insert (by simpa using hx))

/-- The set of elements encoded by a choice of a subset of each leg. -/
def toA (σ : Leg → Finset Bool) : Finset El :=
  (univ.filter fun p : Leg × Bool => p.2 ∈ σ p.1).map Function.Embedding.inl

lemma mem_toA_inl (σ : Leg → Finset Bool) (i : Leg) (b : Bool) :
    (Sum.inl (i, b) : El) ∈ toA σ ↔ b ∈ σ i := by simp [toA]

lemma mem_toA_inr (σ : Leg → Finset Bool) (c : Bool) :
    (Sum.inr c : El) ∉ toA σ := by simp [toA]

lemma toA_inj : Function.Injective toA := by
  intro σ τ h
  ext i b
  rw [← mem_toA_inl, h, mem_toA_inl]

lemma sum_toA {V : Type} [AddCommMonoid V] (σ : Leg → Finset Bool) (h : El → V) :
    ∑ x ∈ toA σ, h x = ∑ i, ∑ b : Bool, if b ∈ σ i then h (.inl (i, b)) else 0 := by
  unfold toA
  rw [Finset.sum_map, Finset.sum_filter, Fintype.sum_prod_type]
  rfl

lemma z2 (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma ne_univ_cases (s : Finset Bool) (h : s ≠ univ) (hs : s ≠ ∅) : s = {true} ∨ s = {false} := by
  revert h hs; revert s; decide

lemma indep_iff (σ : Leg → Finset Bool) :
    N.Indep (toA σ : Set El) ↔ ∀ i j, σ i = univ → σ j = univ → i = j := by
  rw [N_indep, linearIndepOn_finset_iff]
  constructor
  · intro h i j hi hj
    by_contra hij
    have := h (fun x => match x with
      | .inl (k, _) => if k = i ∨ k = j then 1 else 0
      | .inr _ => 0) ?_ (.inl (i, true)) (by rw [mem_toA_inl, hi]; simp)
    · simp at this
    · rw [sum_toA]
      have h2 : ∀ k : Leg, (∑ b : Bool, if b ∈ σ k then
          (if k = i ∨ k = j then (1 : ZMod 2) else 0) • vec (.inl (k, b)) else 0)
          = (if k = i then ((0, 1) : Vec) else 0) + (if k = j then ((0, 1) : Vec) else 0) := by
        intro k
        have hss : (Pi.single k 1 + Pi.single k 1 : Leg → ZMod 2) = 0 := by
          ext l; exact z2 _
        by_cases h1 : k = i
        · subst h1
          simp [hi, hij, vec, hss]
        · by_cases h3 : k = j
          · subst h3
            simp [hj, h1, vec, hss]
          · simp [h1, h3]
      simp only []
      rw [Finset.sum_congr rfl (fun k _ => h2 k), Finset.sum_add_distrib]
      simp [z2]
  · intro h g hg
    rw [sum_toA] at hg
    have h1 : ∀ k, (∑ b : Bool, if b ∈ σ k then g (.inl (k, b)) else 0) = 0 := by
      intro k
      have := congrFun (congrArg Prod.fst hg) k
      rw [Prod.fst_sum, Finset.sum_apply] at this
      rw [Finset.sum_eq_single k] at this
      · simp only [Fintype.sum_bool, Prod.fst_add, Pi.add_apply] at this ⊢
        refine Eq.trans ?_ this
        congr 1 <;> split_ifs <;> simp [vec]
      · intro l _ hl
        simp only [Fintype.sum_bool, Prod.fst_add, Pi.add_apply]
        split_ifs <;> simp [vec, hl.symm]
      · simp
    have h2 : (∑ k, if true ∈ σ k then g (.inl (k, true)) else 0) = 0 := by
      have := congrArg Prod.snd hg
      rw [Prod.snd_sum] at this
      simp only [Prod.snd_zero] at this
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this
      simp only [Fintype.sum_bool, Prod.snd_add]
      split_ifs <;> simp [vec]
    have h3 : ∀ k, σ k ≠ univ → ∀ b ∈ σ k, g (.inl (k, b)) = 0 := by
      intro k hk b hb
      have := h1 k
      rcases ne_univ_cases _ hk (Finset.ne_empty_of_mem hb) with hs | hs
      · rw [hs] at this hb; simp at this hb; subst hb; exact this
      · rw [hs] at this hb; simp at this hb; subst hb; exact this
    rintro (⟨k, b⟩ | c) hx
    · rw [mem_toA_inl] at hx
      by_cases hk : σ k = univ
      · have ht : g (.inl (k, true)) = 0 := by
          rw [Finset.sum_eq_single k] at h2
          · simpa [hk] using h2
          · intro l _ hl
            split_ifs with hm
            · exact h3 l (fun hu => hl (h _ _ hu hk)) _ hm
            · rfl
          · simp
        have := h1 k
        simp [hk, ht] at this
        cases b
        · exact this
        · exact ht
      · exact h3 k hk b hx
    · exact absurd hx (mem_toA_inr σ c)

lemma vec_inr (c : Bool) : vec (.inr c) =
    ∑ i ∈ univ.filter (fun i : Leg => i.1 = c), ((Pi.single i 1, 0) : Vec) := by
  ext j
  · simp only [vec, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq]
    simp
  · simp [vec, Prod.snd_sum]

lemma cover_of_span (σ : Leg → Finset Bool) (c : Bool)
    (h : vec (.inr c) ∈ Submodule.span (ZMod 2) (vec '' (toA σ : Set El))) :
    ∀ i : Leg, i.1 = c → σ i ≠ ∅ := by
  intro i hi he
  have hle : Submodule.span (ZMod 2) (vec '' (toA σ : Set El)) ≤
      LinearMap.ker ((LinearMap.proj i).comp (LinearMap.fst (ZMod 2) (Leg → ZMod 2) (ZMod 2))) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases x with ⟨k, b⟩ | d
    · have hx' : b ∈ σ k := (mem_toA_inl σ k b).1 hx
      have : i ≠ k := by rintro rfl; rw [he] at hx'; simp at hx'
      simp [vec, this]
    · exact absurd hx (mem_toA_inr σ d)
  have := hle h
  simp [vec, hi] at this

lemma span_one (σ : Leg → Finset Bool) (c : Bool) (k : Leg) (hk : σ k = univ) :
    vec (.inr c) ∈ Submodule.span (ZMod 2) (vec '' (toA σ : Set El)) ↔
      ∀ i : Leg, i.1 = c → σ i ≠ ∅ := by
  refine ⟨cover_of_span σ c, fun h => ?_⟩
  have hm : ∀ i b, b ∈ σ i →
      vec (.inl (i, b)) ∈ Submodule.span (ZMod 2) (vec '' (toA σ : Set El)) :=
    fun i b hb => Submodule.subset_span ⟨_, (mem_toA_inl σ i b).2 hb, rfl⟩
  have htip : ((0, 1) : Vec) ∈ Submodule.span (ZMod 2) (vec '' (toA σ : Set El)) := by
    have := Submodule.add_mem _ (hm k true (by simp [hk])) (hm k false (by simp [hk]))
    convert this using 1
    ext j
    · simp [vec, z2]
    · simp [vec]
  rw [vec_inr]
  refine Submodule.sum_mem _ fun i hi => ?_
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (h i (by simpa using hi))
  cases b
  · simpa [vec] using hm i false hb
  · have := Submodule.add_mem _ (hm i true hb) htip
    convert this using 1
    ext j
    · simp [vec]
    · simp [vec, z2]

lemma span_zero (σ : Leg → Finset Bool) (c : Bool) (hσ : ∀ i, σ i ≠ univ) :
    vec (.inr c) ∈ Submodule.span (ZMod 2) (vec '' (toA σ : Set El)) ↔
      (∀ i : Leg, i.1 = c → σ i ≠ ∅) ∧
      ∑ i ∈ univ.filter (fun i : Leg => i.1 = c), (if true ∈ σ i then (1 : ZMod 2) else 0) = 0 := by
  constructor
  · intro h
    refine ⟨cover_of_span σ c h, ?_⟩
    let φ : Vec →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.snd (ZMod 2) (Leg → ZMod 2) (ZMod 2)) +
      (∑ i : Leg, (if true ∈ σ i then (1 : ZMod 2) else 0) • LinearMap.proj i).comp
        (LinearMap.fst (ZMod 2) (Leg → ZMod 2) (ZMod 2))
    have hφ : ∀ x : Vec, φ x = x.2 + ∑ i : Leg, (if true ∈ σ i then (1 : ZMod 2) else 0) * x.1 i := by
      intro x
      simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.snd_apply, LinearMap.fst_apply, LinearMap.proj_apply,
        smul_eq_mul]
    have hle : Submodule.span (ZMod 2) (vec '' (toA σ : Set El)) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rcases x with ⟨k, b⟩ | d
      · have hx' : b ∈ σ k := (mem_toA_inl σ k b).1 hx
        have hb : true ∈ σ k ↔ b = true := by
          rcases ne_univ_cases _ (hσ k) (Finset.ne_empty_of_mem hx') with hs | hs <;>
            rw [hs] at hx' ⊢ <;> simp at hx' <;> simp [hx']
        rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
        simp only [vec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, hb]
        exact z2 _
      · exact absurd hx (mem_toA_inr σ d)
    have h2 := hle h
    rw [LinearMap.mem_ker, hφ] at h2
    rw [Finset.sum_filter]
    simpa [vec, mul_ite] using h2
  · rintro ⟨h, hp⟩
    have key : vec (.inr c) = ∑ i ∈ univ.filter (fun i : Leg => i.1 = c),
        vec (.inl (i, decide (true ∈ σ i))) := by
      rw [vec_inr]
      ext j
      · simp [Prod.fst_sum, vec]
      · rw [Prod.snd_sum, Prod.snd_sum]
        simp only [vec, decide_eq_true_eq]
        rw [hp]; simp
    rw [key]
    refine Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨_, ?_, rfl⟩
    refine (mem_toA_inl σ i _).2 ?_
    rcases ne_univ_cases _ (hσ i) (h i (by simpa using hi)) with hs | hs <;> simp [hs]

/-! ### Counting -/

/-- Leg factor: the leg is met (if it lies in block `c`). -/
def cv (c : Bool) (i : Leg) (s : Finset Bool) : ℝ := if i.1 = c then (if s = ∅ then 0 else 1) else 1
/-- Leg factor: signed version of `cv`. -/
def sg (c : Bool) (i : Leg) (s : Finset Bool) : ℝ :=
  if i.1 = c then (if s = ∅ then 0 else if true ∈ s then -1 else 1) else 1

/-- Proper subsets of a leg. -/
def pr : Finset (Finset Bool) := {∅, {false}, {true}}

lemma mem_pr (s : Finset Bool) : s ∈ pr ↔ s ≠ univ := by revert s; decide

/-- Choices with no full leg. -/
def S0 : Finset (Leg → Finset Bool) := Fintype.piFinset fun _ => pr
/-- Choices whose only full leg is `k`. -/
def S1 (k : Leg) : Finset (Leg → Finset Bool) :=
  Fintype.piFinset fun i => if i = k then {univ} else pr

lemma mem_S0 (σ) : σ ∈ S0 ↔ ∀ i, σ i ≠ univ := by simp [S0, mem_pr]
lemma mem_S1 (σ k) : σ ∈ S1 k ↔ σ k = univ ∧ ∀ i, i ≠ k → σ i ≠ univ := by
  simp only [S1, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h k, fun i hi => ?_⟩
    have := h i
    rw [ite_eq_right hi, mem_pr] at this
    exact this
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = k
    · subst hi; simp [h1]
    · rw [ite_eq_right hi, mem_pr]; exact h2 i hi

/-- Real indicator that block `c` is entirely met. -/
lemma prod_cv (c : Bool) (σ : Leg → Finset Bool) [Decidable (∀ i : Leg, i.1 = c → σ i ≠ ∅)] :
    ∏ i, cv c i (σ i) = if (∀ i : Leg, i.1 = c → σ i ≠ ∅) then 1 else 0 := by
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ => ?_
    unfold cv
    split_ifs with h1 h2
    · exact absurd h2 (h i h1)
    · rfl
    · rfl
  · push Not at h
    obtain ⟨i, h1, h2⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [cv, h1, h2])

lemma sign_sum (T : Finset Leg) (p : Leg → Prop) [DecidablePred p] :
    (∏ i ∈ T, (if p i then (-1 : ℝ) else 1)) =
      if (∑ i ∈ T, (if p i then (1 : ZMod 2) else 0)) = 0 then 1 else -1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    generalize (∑ i ∈ T, (if p i then (1 : ZMod 2) else 0)) = t
    have : t = 0 ∨ t = 1 := by revert t; decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases hp : p a <;> rcases this with rfl | rfl <;> simp [hp, h11]

lemma prod_sg (c : Bool) (σ : Leg → Finset Bool) (h : ∀ i : Leg, i.1 = c → σ i ≠ ∅) :
    ∏ i, sg c i (σ i) =
      if ∑ i ∈ univ.filter (fun i : Leg => i.1 = c), (if true ∈ σ i then (1 : ZMod 2) else 0) = 0
        then 1 else -1 := by
  rw [← sign_sum, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold sg
  by_cases h1 : i.1 = c
  · simp [h1, h i h1]
  · simp [h1]

lemma prod_sg_zero (c : Bool) (σ : Leg → Finset Bool) (h : ¬ ∀ i : Leg, i.1 = c → σ i ≠ ∅) :
    ∏ i, sg c i (σ i) = 0 := by
  push Not at h
  obtain ⟨i, h1, h2⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sg, h1, h2])

/-- closure indicator on the encoded set -/
noncomputable abbrev X (c : Bool) (σ : Leg → Finset Bool) : ℝ := closureIndicator N (.inr c) (toA σ)

lemma X_zero (c : Bool) (σ) (h : σ ∈ S0) :
    X c σ = ((∏ i, cv c i (σ i)) + ∏ i, sg c i (σ i)) / 2 := by
  classical
  rw [mem_S0] at h
  have hI : N.Indep (toA σ : Set El) := (indep_iff σ).2 fun i j hi _ => absurd hi (h i)
  unfold X closureIndicator
  simp only [N_closure _ hI _ (mem_toA_inr σ c), span_zero σ c h]
  rw [prod_cv]
  by_cases h1 : ∀ i : Leg, i.1 = c → σ i ≠ ∅
  · rw [prod_sg c σ h1]
    by_cases h2 : ∑ i ∈ univ.filter (fun i : Leg => i.1 = c),
        (if true ∈ σ i then (1 : ZMod 2) else 0) = 0
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; norm_num
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right h2]; norm_num
  · rw [prod_sg_zero c σ h1, ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; norm_num

lemma X_one (c : Bool) (σ) (k : Leg) (h : σ ∈ S1 k) : X c σ = ∏ i, cv c i (σ i) := by
  classical
  rw [mem_S1] at h
  have hu : ∀ i, σ i = univ → i = k := fun i hi => by
    by_contra hne; exact h.2 i hne hi
  have hI : N.Indep (toA σ : Set El) :=
    (indep_iff σ).2 fun i j hi hj => (hu i hi).trans (hu j hj).symm
  unfold X closureIndicator
  simp only [N_closure _ hI _ (mem_toA_inr σ c), span_one σ c k h.1]
  rw [prod_cv]

lemma del_indep (σ : Leg → Finset Bool) :
    (deletePair N (.inr true) (.inr false)).Indep (toA σ : Set El) ↔
      ∀ i j, σ i = univ → σ j = univ → i = j := by
  rw [← indep_iff, deletePair, Matroid.delete_indep_iff, and_iff_left_iff_imp]
  intro _
  rw [Set.disjoint_left]
  rintro (x | c) hx
  · simp
  · exact absurd hx (mem_toA_inr σ c)

/-- Sums over the random set split according to the full leg. -/
lemma sum_split (Y : Finset El → ℝ) :
    ∑ A : Finset El, weight N (.inr true) (.inr false) (fun _ => 1) A * Y A =
      ∑ σ ∈ S0, Y (toA σ) + ∑ k, ∑ σ ∈ S1 k, Y (toA σ) := by
  classical
  have h1 : ∑ A : Finset El, weight N (.inr true) (.inr false) (fun _ => 1) A * Y A =
      ∑ σ : Leg → Finset Bool,
        weight N (.inr true) (.inr false) (fun _ => 1) (toA σ) * Y (toA σ) := by
    symm
    refine Finset.sum_of_injOn toA (toA_inj.injOn) (by simp) ?_ (fun _ _ => rfl)
    intro A _ hA
    have : ¬ (deletePair N (.inr true) (.inr false)).Indep (A : Set El) := by
      intro hi
      rw [deletePair, Matroid.delete_indep_iff] at hi
      apply hA
      refine ⟨fun i => univ.filter fun b => (Sum.inl (i, b) : El) ∈ A, by simp, ?_⟩
      ext x
      rcases x with ⟨i, b⟩ | c
      · rw [mem_toA_inl]; simp
      · have h2 : (Sum.inr c : El) ∉ A := by
          intro hc
          refine Set.disjoint_left.1 hi.2 (Finset.mem_coe.2 hc) ?_
          cases c <;> simp
        exact iff_of_false (mem_toA_inr _ c) h2
    simp [weight, this]
  rw [h1]
  have h2 : ∀ σ : Leg → Finset Bool,
      weight N (.inr true) (.inr false) (fun _ => 1) (toA σ) * Y (toA σ) =
        (if σ ∈ S0 then Y (toA σ) else 0) + ∑ k, if σ ∈ S1 k then Y (toA σ) else 0 := by
    intro σ
    unfold weight
    rw [del_indep]
    simp only [Finset.prod_const_one]
    by_cases h0 : σ ∈ S0
    · have h0' := (mem_S0 σ).1 h0
      rw [ite_eq_left (fun i j hi _ => absurd hi (h0' i)), ite_eq_left h0, Finset.sum_eq_zero]
      · ring
      · intro k _
        rw [ite_eq_right]
        intro hk
        exact h0' k ((mem_S1 σ k).1 hk).1
    · rw [ite_eq_right h0]
      rw [mem_S0] at h0
      push Not at h0
      obtain ⟨k, hk⟩ := h0
      by_cases hu : ∀ i j, σ i = univ → σ j = univ → i = j
      · rw [ite_eq_left hu, Finset.sum_eq_single k]
        · rw [ite_eq_left ((mem_S1 σ k).2 ⟨hk, fun i hi h => hi (hu i k h hk)⟩)]; ring
        · intro l _ hl
          rw [ite_eq_right]
          intro h
          exact hl (hu l k ((mem_S1 σ l).1 h).1 hk)
        · simp
      · rw [ite_eq_right hu, Finset.sum_eq_zero]
        · ring
        · intro l _
          rw [ite_eq_right]
          intro h
          apply hu
          have h3 := (mem_S1 σ l).1 h
          have : ∀ i, σ i = univ → i = l := fun i hi => by
            by_contra hne; exact h3.2 i hne hi
          exact fun i j hi hj => (this i hi).trans (this j hj).symm
  rw [Finset.sum_congr rfl (fun σ _ => h2 σ), Finset.sum_add_distrib, Finset.sum_comm]
  simp

lemma sum_S0 (G : Leg → Finset Bool → ℝ) :
    ∑ σ ∈ S0, ∏ i, G i (σ i) = ∏ i, ∑ s ∈ pr, G i s :=
  (Finset.prod_univ_sum (fun _ => pr) G).symm

lemma sum_S1 (G : Leg → Finset Bool → ℝ) (k : Leg) (h : ∑ s ∈ pr, G k s ≠ 0) :
    ∑ σ ∈ S1 k, ∏ i, G i (σ i) = G k univ * (∏ i, ∑ s ∈ pr, G i s) / ∑ s ∈ pr, G k s := by
  unfold S1
  rw [← Finset.prod_univ_sum (fun i => if i = k then {univ} else pr) G,
    ← Finset.mul_prod_erase univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase univ (fun i => ∑ s ∈ pr, G i s) (Finset.mem_univ k)]
  rw [Finset.prod_congr rfl (g := fun i => ∑ s ∈ pr, G i s)
    (fun i hi => by rw [ite_eq_right (Finset.ne_of_mem_erase hi)])]
  simp only [ite_true, Finset.sum_singleton]
  field_simp

lemma sum_pr (h : Finset Bool → ℝ) : ∑ s ∈ pr, h s = h ∅ + h {false} + h {true} := by
  unfold pr
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma val_Z : ∑ _σ ∈ S0, (1 : ℝ) + ∑ k, ∑ _σ ∈ S1 k, (1 : ℝ) = 24571369673847 := by
  have h0 := sum_S0 (fun _ _ => 1)
  have h1 := fun k => sum_S1 (fun _ _ => 1) k (by rw [sum_pr]; norm_num)
  simp only [Finset.prod_const_one, sum_pr] at h0 h1
  rw [h0, Finset.sum_congr rfl (fun k _ => h1 k)]
  simp
  norm_num

lemma val_X (c : Bool) :
    ∑ σ ∈ S0, X c σ + ∑ k, ∑ σ ∈ S1 k, X c σ = 148021198848 := by
  rw [Finset.sum_congr rfl (fun σ h => X_zero c σ h),
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun σ h => X_one c σ k h))]
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_S0 (cv c), sum_S0 (sg c),
    Finset.sum_congr rfl (fun k _ => sum_S1 (cv c) k (by
      rw [sum_pr]; unfold cv; split_ifs <;> simp_all <;> norm_num))]
  simp only [sum_pr, Fintype.prod_prod_type, Fintype.sum_prod_type]
  cases c <;> simp [cv, sg] <;> norm_num

lemma val_XX :
    ∑ σ ∈ S0, X true σ * X false σ + ∑ k, ∑ σ ∈ S1 k, X true σ * X false σ = 889192448 := by
  have e0 : ∀ σ ∈ S0, X true σ * X false σ =
      ((∏ i, cv true i (σ i) * cv false i (σ i)) + (∏ i, cv true i (σ i) * sg false i (σ i)) +
       (∏ i, sg true i (σ i) * cv false i (σ i)) + ∏ i, sg true i (σ i) * sg false i (σ i)) / 4 := by
    intro σ h
    rw [X_zero _ σ h, X_zero _ σ h]
    simp only [Finset.prod_mul_distrib]
    ring
  have e1 : ∀ k, ∀ σ ∈ S1 k, X true σ * X false σ = ∏ i, cv true i (σ i) * cv false i (σ i) := by
    intro k σ h
    rw [X_one _ σ k h, X_one _ σ k h, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl e0,
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (e1 k))]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_S0 (fun i s => cv true i s * cv false i s), sum_S0 (fun i s => cv true i s * sg false i s),
    sum_S0 (fun i s => sg true i s * cv false i s), sum_S0 (fun i s => sg true i s * sg false i s),
    Finset.sum_congr rfl (fun k _ => sum_S1 (fun i s => cv true i s * cv false i s) k (by
      rw [sum_pr]; rcases k with ⟨_ | _, k⟩ <;> simp [cv] <;> norm_num))]
  simp only [sum_pr, Fintype.prod_prod_type, Fintype.sum_prod_type]
  simp [cv, sg]
  norm_num

/-- With all weights equal to `1`, the covariance is negative. -/
theorem cov_neg : covariance N (.inr true) (.inr false) (fun _ => 1)
    (closureIndicator N (.inr true)) (closureIndicator N (.inr false)) < 0 := by
  have hZ : partitionFunction N (.inr true) (.inr false) (fun _ => 1) = 24571369673847 := by
    have := sum_split (fun _ => 1)
    simp only [mul_one] at this
    rw [partitionFunction, this, val_Z]
  have hE : ∀ Y : Finset El → ℝ, expectation N (.inr true) (.inr false) (fun _ => 1) Y =
      (∑ σ ∈ S0, Y (toA σ) + ∑ k, ∑ σ ∈ S1 k, Y (toA σ)) / 24571369673847 := by
    intro Y
    rw [← sum_split, expectation, hZ, Finset.sum_div]
    exact Finset.sum_congr rfl fun A _ => by ring
  rw [covariance, hE, hE, hE, val_X true, val_X false, val_XX]
  norm_num

/-- Conjecture 7.1 is false. -/
theorem solution : ¬ Statement := by
  intro h
  have hE : ∀ x : El, x ∈ N.E := fun x => by rw [N_E]; exact Set.mem_univ x
  have hne : (Sum.inr true : El) ≠ Sum.inr false := fun h0 => by
    have := Sum.inr.inj h0
    exact Bool.noConfusion this
  have hz : ∀ g : El, (0 : ℝ) ≤ (fun _ : El => (1 : ℝ)) g := fun _ => zero_le_one
  unfold Statement at h
  have h0 := @h El inferInstance
  have h1 := h0 N (Sum.inr true) (Sum.inr false) (hE _) (hE _) hne (fun _ => 1) hz
  have key : ∀ x : ℝ, x < 0 → 0 ≤ x → False := fun x a b => absurd a (not_lt.2 b)
  exact key _ cov_neg h1

end Swarm
