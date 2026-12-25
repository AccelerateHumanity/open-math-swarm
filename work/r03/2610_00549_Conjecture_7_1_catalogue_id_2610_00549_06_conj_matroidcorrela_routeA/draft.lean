import Mathlib

namespace Swarm

open Finset
open scoped Matroid

section Defs
open Classical in
/-- The independent sets of the deletion `H = M ＼ {e, f}`, as a finite set of finite sets. -/
noncomputable def indepSets {α : Type} [Fintype α] (M : Matroid α) (e f : α) :
    Finset (Finset α) :=
  Finset.univ.filter fun A => (M ＼ ({e, f} : Set α)).Indep (A : Set α)

/-- Expectation of `X` when an independent set `A` of `H = M ＼ {e, f}` is sampled with
probability proportional to `∏ g ∈ A, z g`. -/
noncomputable def expect {α : Type} [Fintype α] (M : Matroid α) (e f : α) (z : α → ℝ)
    (X : Finset α → ℝ) : ℝ :=
  (∑ A ∈ indepSets M e f, (∏ g ∈ A, z g) * X A) / ∑ A ∈ indepSets M e f, ∏ g ∈ A, z g

/-- Covariance of `X` and `Y` under the same random independent set. -/
noncomputable def cov {α : Type} [Fintype α] (M : Matroid α) (e f : α) (z : α → ℝ)
    (X Y : Finset α → ℝ) : ℝ :=
  expect M e f z (fun A => X A * Y A) - expect M e f z X * expect M e f z Y

open Classical in
/-- The indicator of the event that `g` lies in the closure `cl_M(A)`, taken in `M`. -/
noncomputable def inCl {α : Type} (M : Matroid α) (g : α) (A : Finset α) : ℝ :=
  if g ∈ M.closure (A : Set α) then 1 else 0
end Defs

/-- Conjecture 7.1 of "Negative Correlations for Forests and the q<1 Random Cluster Model"
(arXiv:2610.00549). Let `M` be a finite matroid, `e ≠ f` elements of its ground set,
`H = M - e - f`, and let `z g ≥ 0` be weights. Sample an independent set `A` of `H` with
probability proportional to the product of the weights of its elements. Then the events
`e ∈ cl_M(A)` and `f ∈ cl_M(A)` have nonnegative covariance. -/
def Statement : Prop :=
  ∀ (α : Type) [Fintype α] (M : Matroid α) (e f : α), e ∈ M.E → f ∈ M.E → e ≠ f →
    ∀ z : α → ℝ, (∀ g, 0 ≤ z g) → 0 ≤ cov M e f z (inCl M e) (inCl M f)

/-! ### The matroid -/

/-- The 26 legs: 13 legs on each of two sides. -/
abbrev Leg := Bool × Fin 13
/-- The ground set: two elements for each leg, and the two marked elements `inr s`. -/
abbrev El := Leg × Bool ⊕ Bool
/-- Coordinates: one for each leg, and one extra coordinate `none`. -/
abbrev Vec := Option Leg → ZMod 2

/-- The vectors: the leg `l` carries `δ_l` and `δ_l + δ_none`, and the marked element of side `s` is
the sum of `δ_l` over the legs `l` of side `s`. -/
def vec : El → Vec
  | .inl (l, b), o => if o = some l then 1 else if o = none ∧ b = true then 1 else 0
  | .inr s, o => match o with
    | none => 0
    | some l => if l.1 = s then 1 else 0

/-- Linear independence over a field satisfies the augmentation axiom. -/
lemma aug (I J : Set El) (hI : LinearIndepOn (ZMod 2) vec I) (hJ : LinearIndepOn (ZMod 2) vec J)
    (h : I.ncard < J.ncard) : ∃ e ∈ J, e ∉ I ∧ LinearIndepOn (ZMod 2) vec (insert e I) := by
  classical
  by_contra hc
  push Not at hc
  have hsub : vec '' J ⊆ Submodule.span (ZMod 2) (vec '' I) := by
    rintro _ ⟨e, he, rfl⟩
    by_cases heI : e ∈ I
    · exact Submodule.subset_span ⟨e, heI, rfl⟩
    · by_contra hn
      exact hc e he heI (hI.insert hn)
  have h1 : Submodule.span (ZMod 2) (vec '' J) ≤ Submodule.span (ZMod 2) (vec '' I) :=
    Submodule.span_le.2 hsub
  have key : ∀ K : Set El, LinearIndepOn (ZMod 2) vec K →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (vec '' K)) = K.ncard := by
    intro K hK
    have := finrank_span_eq_card (R := ZMod 2) (b := fun x : K => vec x) hK
    rw [Set.image_eq_range, this, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have := Submodule.finrank_mono h1
  rw [key J hJ, key I hI] at this
  omega

/-- The binary matroid represented by `vec`. -/
noncomputable def BM : Matroid El :=
  (IndepMatroid.ofFinite (E := Set.univ) Set.finite_univ (fun I => LinearIndepOn (ZMod 2) vec I)
    (linearIndepOn_empty _ _) (fun _ _ hJ hIJ => hJ.mono hIJ) (fun I J hI hJ h => aug I J hI hJ h)
    (fun _ _ => Set.subset_univ _)).matroid

lemma BM_indep (I : Set El) : BM.Indep I ↔ LinearIndepOn (ZMod 2) vec I := Iff.rfl
lemma BM_E : BM.E = Set.univ := rfl

lemma BM_closure {I : Set El} (hI : BM.Indep I) {x : El} (hx : x ∉ I) :
    x ∈ BM.closure I ↔ vec x ∈ Submodule.span (ZMod 2) (vec '' I) := by
  rw [hI.mem_closure_iff_of_notMem hx, Matroid.Dep, BM_indep, BM_E, linearIndepOn_insert hx]
  rw [BM_indep] at hI
  simp [hI]

/-! ### Encoding of the subsets avoiding the marked elements -/

/-- Is the element `x` selected by `g`? -/
def sel (g : Leg → Bool × Bool) : El → Bool
  | .inl (l, false) => (g l).1
  | .inl (l, true) => (g l).2
  | .inr _ => false
/-- The set of leg elements selected by `g`. -/
def dec (g : Leg → Bool × Bool) : Finset El := Finset.univ.filter fun x => sel g x = true

@[simp] lemma mem_dec_ff (g l) : (Sum.inl (l, false) : El) ∈ dec g ↔ (g l).1 = true := by
  rw [dec, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)
@[simp] lemma mem_dec_tt (g l) : (Sum.inl (l, true) : El) ∈ dec g ↔ (g l).2 = true := by
  rw [dec, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)
@[simp] lemma mem_dec_r (g s) : (Sum.inr s : El) ∉ dec g := by
  rw [dec, Finset.mem_filter]; exact fun h => Bool.false_ne_true h.2

lemma dec_inj : Function.Injective dec := by
  intro g g' h
  funext l
  have h1 := mem_dec_ff g l
  have h2 := mem_dec_tt g l
  rw [h, mem_dec_ff] at h1
  rw [h, mem_dec_tt] at h2
  exact Prod.ext (Bool.eq_iff_iff.2 h1.symm) (Bool.eq_iff_iff.2 h2.symm)

lemma dec_surj (A : Finset El) (h : ∀ s, (Sum.inr s : El) ∉ A) : ∃ g, dec g = A := by
  refine ⟨fun l => (decide ((Sum.inl (l, false) : El) ∈ A), decide ((Sum.inl (l, true) : El) ∈ A)), ?_⟩
  ext x
  rcases x with ⟨l, b⟩ | s
  · cases b <;> simp
  · simp [h s]

lemma vec_some (l l' : Leg) (b) : vec (.inl (l, b)) (some l') = if l' = l then 1 else 0 := by
  simp [vec]
lemma vec_none (l : Leg) (b) : vec (.inl (l, b)) none = if b = true then 1 else 0 := by
  simp [vec]
lemma vecr_some (s) (l' : Leg) : vec (.inr s) (some l') = if l'.1 = s then 1 else 0 := by
  simp [vec]
lemma vecr_none (s) : vec (.inr s) none = 0 := by
  simp [vec]

/-- At most one leg is full. -/
def AtMost (g : Leg → Bool × Bool) : Prop := ∀ l l', g l = (true, true) → g l' = (true, true) → l = l'

lemma zmod2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma indep_iff (g : Leg → Bool × Bool) :
    LinearIndepOn (ZMod 2) vec (dec g : Set El) ↔ AtMost g := by
  rw [linearIndepOn_finset_iff]
  constructor
  · intro h l l' hl hl'
    by_contra hne
    have hs : ({.inl (l, false), .inl (l, true), .inl (l', false), .inl (l', true)} : Finset El)
        ⊆ dec g := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [hl, hl']
    have := h (fun x => if x ∈ ({.inl (l, false), .inl (l, true), .inl (l', false),
        .inl (l', true)} : Finset El) then 1 else 0) ?_ (.inl (l, false)) (by simp [hl])
    · simp at this
    · simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs]
      rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp [hne]),
        Finset.sum_insert (by simp), Finset.sum_singleton]
      funext o
      cases o with
      | none =>
        simp only [Pi.add_apply, vec_none, Pi.zero_apply]
        have h2 : ∀ a : ZMod 2, (if false = true then a else 0) + (a + ((if false = true then a else 0) + a)) = 0 := by decide
        exact h2 1
      | some m =>
        simp only [Pi.add_apply, vec_some, Pi.zero_apply]
        generalize (if m = l then (1 : ZMod 2) else 0) = a
        generalize (if m = l' then (1 : ZMod 2) else 0) = b
        revert a b; decide
  · intro h c hc
    set c' : El → ZMod 2 := fun x => if x ∈ dec g then c x else 0 with hc'
    have hsum : ∑ x, c' x • vec x = 0 := by
      rw [← hc]
      simp [hc', ite_smul, Finset.sum_ite_mem]
    have hr : ∀ s, c' (.inr s) = 0 := fun s => by simp [hc']
    have hco : ∀ o, ∑ l : Leg, (c' (.inl (l, true)) * vec (.inl (l, true)) o
        + c' (.inl (l, false)) * vec (.inl (l, false)) o) = 0 := by
      intro o
      have := congrFun hsum o
      rw [Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type] at this
      simpa [hr] using this
    have h1 : ∀ l, c' (.inl (l, true)) + c' (.inl (l, false)) = 0 := by
      intro l
      have := hco (some l)
      have h4 : ∀ m : Leg, c' (.inl (m, true)) * vec (.inl (m, true)) (some l)
          + c' (.inl (m, false)) * vec (.inl (m, false)) (some l) =
          if l = m then c' (.inl (m, true)) + c' (.inl (m, false)) else 0 := by
        intro m
        rw [vec_some, vec_some]
        by_cases hm : l = m
        · rw [ite_eq_left hm, ite_eq_left hm, mul_one, mul_one]
        · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, mul_zero, add_zero]
      rw [Finset.sum_congr rfl fun m _ => h4 m, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)] at this
      exact this
    have h2 : ∑ l : Leg, c' (.inl (l, true)) = 0 := by
      have := hco none
      simpa [vec_none] using this
    have hnf : ∀ l, g l ≠ (true, true) → c' (.inl (l, true)) = 0 := by
      intro l hl
      by_cases ha : (g l).2 = true
      · have hb : ¬ (g l).1 = true := fun hb => hl (Prod.ext hb ha)
        have := h1 l
        have h0 : c' (.inl (l, false)) = 0 := by simp [hc', hb]
        rwa [h0, add_zero] at this
      · simp [hc', ha]
    have h3 : ∀ l, c' (.inl (l, true)) = 0 := by
      intro l
      by_cases hl : g l = (true, true)
      · rw [Finset.sum_eq_single l] at h2
        · exact h2
        · intro l' _ hne
          exact hnf l' fun hl' => hne (h _ _ hl' hl)
        · simp
      · exact hnf l hl
    intro x hx
    have hx' : c' x = c x := by simp [hc', hx]
    rw [← hx']
    rcases x with ⟨l, b⟩ | s
    · cases b
      · have := h1 l
        rwa [h3 l, zero_add] at this
      · exact h3 l
    · exact hr s

/-- Every leg of side `s` is hit. -/
def Hit (g : Leg → Bool × Bool) (s : Bool) : Prop := ∀ i, g (s, i) ≠ (false, false)

lemma hit_of_span (g : Leg → Bool × Bool) (s : Bool)
    (h : vec (.inr s) ∈ Submodule.span (ZMod 2) (vec '' (dec g : Set El))) : Hit g s := by
  intro i hi
  have hle : Submodule.span (ZMod 2) (vec '' (dec g : Set El)) ≤
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Option Leg => ZMod 2)
        (some (s, i))) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe] at hx
    rcases x with ⟨l, b⟩ | s'
    · have : (s, i) ≠ l := by
        rintro rfl
        cases b
        · rw [mem_dec_ff, hi] at hx; simp at hx
        · rw [mem_dec_tt, hi] at hx; simp at hx
      simp [vec_some, this]
    · simp at hx
  have := hle h
  simp [vecr_some] at this

/-- Parity of the number of second elements chosen on side `s`. -/
def par (g : Leg → Bool × Bool) (s : Bool) : ZMod 2 := ∑ i, if (g (s, i)).2 = true then 1 else 0

lemma par_of_span (g : Leg → Bool × Bool) (s : Bool) (hn : ∀ l, g l ≠ (true, true))
    (h : vec (.inr s) ∈ Submodule.span (ZMod 2) (vec '' (dec g : Set El))) : par g s = 0 := by
  let φ : Vec →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Option Leg => ZMod 2) none +
      ∑ l : Leg, (if (g l).2 = true then (1 : ZMod 2) else 0) •
        LinearMap.proj (R := ZMod 2) (φ := fun _ : Option Leg => ZMod 2) (some l)
  have hφ : ∀ w, φ w = w none + ∑ l : Leg, (if (g l).2 = true then (1 : ZMod 2) else 0) * w (some l) := by
    intro w
    simp only [φ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hle : Submodule.span (ZMod 2) (vec '' (dec g : Set El)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe] at hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    rcases x with ⟨l, b⟩ | s'
    · simp only [vec_none, vec_some, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      cases b
      · rw [mem_dec_ff] at hx
        have : ¬ (g l).2 = true := fun h2 => hn l (Prod.ext hx h2)
        simp [this]
      · rw [mem_dec_tt] at hx
        simp only [hx, ite_true]; decide
    · simp at hx
  have := hle h
  rw [LinearMap.mem_ker, hφ, vecr_none, zero_add, Fintype.sum_prod_type] at this
  simp only [vecr_some, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_eq_single s] at this
  · simpa [par] using this
  · intro b _ hb; simp [hb]
  · simp

lemma vecr_eq (g : Leg → Bool × Bool) (s : Bool) (c : Fin 13 → Bool) (k : ZMod 2)
    (hk : k = ∑ i, if c i = true then 1 else 0) :
    vec (.inr s) = ∑ i, vec (.inl ((s, i), c i)) + k • (vec (.inl ((s, 0), false)) +
      vec (.inl ((s, 0), true))) := by
  funext o
  cases o with
  | none =>
    simp only [vecr_none, Pi.add_apply, Finset.sum_apply, vec_none, Pi.smul_apply, ← hk]
    clear hk; revert k; decide
  | some l =>
    simp only [vecr_some, Pi.add_apply, Finset.sum_apply, vec_some, Pi.smul_apply]
    have h2 : ∀ a : ZMod 2, k • (a + a) = 0 := by clear hk; revert k; decide
    rw [h2, add_zero]
    obtain ⟨t, j⟩ := l
    by_cases ht : t = s
    · subst ht; simp
    · simp [ht]

lemma span_of (g : Leg → Bool × Bool) (s : Bool) (hh : Hit g s)
    (h : (∃ l, g l = (true, true)) ∨ par g s = 0) :
    vec (.inr s) ∈ Submodule.span (ZMod 2) (vec '' (dec g : Set El)) := by
  have hm : ∀ x ∈ dec g, vec x ∈ Submodule.span (ZMod 2) (vec '' (dec g : Set El)) :=
    fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
  have hsum : ∑ i, vec (.inl ((s, i), (g (s, i)).2)) ∈
      Submodule.span (ZMod 2) (vec '' (dec g : Set El)) := by
    refine Submodule.sum_mem _ fun i _ => hm _ ?_
    have := hh i
    rcases hg : g (s, i) with ⟨a, b⟩
    rw [hg] at this
    cases b
    · cases a
      · simp at this
      · simp [hg]
    · simp [hg]
  rw [vecr_eq g s (fun i => (g (s, i)).2) (par g s) rfl]
  refine Submodule.add_mem _ hsum ?_
  rcases h with ⟨l, hl⟩ | h
  · refine Submodule.smul_mem _ _ ?_
    have : vec (.inl ((s, 0), false)) + vec (.inl ((s, 0), true)) =
        vec (.inl (l, false)) + vec (.inl (l, true)) := by
      funext o
      cases o with
      | none => simp [vec_none]
      | some m =>
        simp only [Pi.add_apply, vec_some]
        have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
        rw [h2, h2]
    rw [this]
    exact Submodule.add_mem _ (hm _ (by simp [hl])) (hm _ (by simp [hl]))
  · rw [h, zero_smul]; exact Submodule.zero_mem _

lemma span_iff (g : Leg → Bool × Bool) (s : Bool) :
    vec (.inr s) ∈ Submodule.span (ZMod 2) (vec '' (dec g : Set El)) ↔
      Hit g s ∧ ((∃ l, g l = (true, true)) ∨ par g s = 0) := by
  refine ⟨fun h => ⟨hit_of_span g s h, ?_⟩, fun h => span_of g s h.1 h.2⟩
  by_cases hn : ∃ l, g l = (true, true)
  · exact Or.inl hn
  · push Not at hn
    exact Or.inr (par_of_span g s hn h)

/-! ### Counting on one side -/

/-- Number of full legs. -/
def fu {n : ℕ} (g : Fin n → Bool × Bool) : ℕ := ∑ i, if g i = (true, true) then 1 else 0
/-- Parity. -/
def pa {n : ℕ} (g : Fin n → Bool × Bool) : ZMod 2 := ∑ i, if (g i).2 = true then 1 else 0
/-- All legs hit. -/
def hi {n : ℕ} (g : Fin n → Bool × Bool) : Prop := ∀ i, g i ≠ (false, false)
instance {n : ℕ} (g : Fin n → Bool × Bool) : Decidable (hi g) := by unfold hi; infer_instance

lemma fu_cons {n : ℕ} (k) (g : Fin n → Bool × Bool) :
    fu (Fin.cons k g : Fin (n+1) → Bool × Bool) = (if k = (true, true) then 1 else 0) + fu g := by
  simp only [fu, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
lemma pa_cons {n : ℕ} (k) (g : Fin n → Bool × Bool) :
    pa (Fin.cons k g : Fin (n+1) → Bool × Bool) = (if k.2 = true then 1 else 0) + pa g := by
  simp only [pa, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
lemma hi_cons {n : ℕ} (k) (g : Fin n → Bool × Bool) :
    hi (Fin.cons k g : Fin (n+1) → Bool × Bool) ↔ k ≠ (false, false) ∧ hi g := by
  simp [hi, Fin.forall_fin_succ]

/-- Indicator as a natural number. -/
def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

lemma sum_cons {n : ℕ} (φ : (Fin (n+1) → Bool × Bool) → ℕ) :
    ∑ g, φ g = ∑ g : Fin n → Bool × Bool, (φ (Fin.cons (false, false) g) +
      φ (Fin.cons (false, true) g) + φ (Fin.cons (true, false) g) + φ (Fin.cons (true, true) g)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool × Bool)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.consEquiv, Equiv.coe_fn_mk]
  ring

/-- no full leg -/
def cA (n : ℕ) : ℕ := ∑ g : Fin n → Bool × Bool, ind (fu g = 0)
/-- one full leg -/
def cB (n : ℕ) : ℕ := ∑ g : Fin n → Bool × Bool, ind (fu g = 1)
/-- no full leg, all hit -/
def cC (n : ℕ) : ℕ := ∑ g : Fin n → Bool × Bool, ind (fu g = 0 ∧ hi g)
/-- no full leg, all hit, given parity -/
def cD (n : ℕ) (p : ZMod 2) : ℕ := ∑ g : Fin n → Bool × Bool, ind (fu g = 0 ∧ hi g ∧ pa g = p)
/-- one full leg, all hit -/
def cE (n : ℕ) : ℕ := ∑ g : Fin n → Bool × Bool, ind (fu g = 1 ∧ hi g)

lemma cA_succ (n) : cA (n+1) = 3 * cA n := by
  unfold cA; rw [sum_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [fu_cons, ind]
  (split_ifs <;> rfl)
lemma cB_succ (n) : cB (n+1) = 3 * cB n + cA n := by
  unfold cA cB; rw [sum_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [fu_cons, ind]
  (split_ifs <;> rfl)
lemma cC_succ (n) : cC (n+1) = 2 * cC n := by
  unfold cC; rw [sum_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [fu_cons, hi_cons, ind]
  (split_ifs <;> rfl)
lemma cE_succ (n) : cE (n+1) = 2 * cE n + cC n := by
  unfold cE cC; rw [sum_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [fu_cons, hi_cons, ind]
  (split_ifs <;> rfl)
lemma cD_succ (n p) : cD (n+1) p = cD n p + cD n (p + 1) := by
  unfold cD; rw [sum_cons, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : (1 + pa g = p) ↔ pa g = p + 1 := by
    generalize pa g = a; revert a p; decide
  simp [fu_cons, hi_cons, pa_cons, ind, h]
  (split_ifs <;> rfl)

lemma vA : cA 13 = 1594323 := by
  have h0 : cA 0 = 1 := by decide
  simp [cA_succ, h0]
lemma vB : cB 13 = 6908733 := by
  have h0 : cA 0 = 1 := by decide
  have h1 : cB 0 = 0 := by decide
  simp [cA_succ, cB_succ, h0, h1]
lemma vC : cC 13 = 8192 := by
  have h0 : cC 0 = 1 := by decide
  simp [cC_succ, h0]
lemma vE : cE 13 = 53248 := by
  have h0 : cC 0 = 1 := by decide
  have h1 : cE 0 = 0 := by decide
  simp [cC_succ, cE_succ, h0, h1]
lemma vD : cD 13 0 = 4096 := by
  have h : ∀ n, cD (n+1) 0 = 2 ^ n ∧ cD (n+1) 1 = 2 ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 : cD 0 0 = 1 := by decide
      have h1 : cD 0 1 = 0 := by decide
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      simp [cD_succ, h0, h1, h2]
    | succ n ih =>
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [cD_succ, cD_succ n.succ 1, zero_add, h2, ih.1, ih.2]
      constructor <;> ring
  have := (h 12).1
  norm_num at this ⊢
  exact this

/-! ### Combination of the two sides -/

/-- Join the two sides. -/
def join (a : (Fin 13 → Bool × Bool) × (Fin 13 → Bool × Bool)) : Leg → Bool × Bool :=
  fun l => if l.1 = false then a.1 l.2 else a.2 l.2

lemma join_bij : Function.Bijective join := by
  constructor
  · intro a b h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa [join] using congrFun h (false, i)
    · simpa [join] using congrFun h (true, i)
  · intro g
    refine ⟨(fun i => g (false, i), fun i => g (true, i)), ?_⟩
    funext ⟨s, i⟩
    cases s <;> simp [join]

lemma fu_zero {n : ℕ} (g : Fin n → Bool × Bool) : fu g = 0 ↔ ∀ i, g i ≠ (true, true) := by
  simp [fu]

lemma fu_card {n : ℕ} (g : Fin n → Bool × Bool) :
    fu g = (Finset.univ.filter fun i => g i = (true, true)).card := by
  simp [fu]

lemma atMost_join (a) : AtMost (join a) ↔ fu a.1 + fu a.2 ≤ 1 := by
  have h1 : fu a.1 + fu a.2 = (Finset.univ.filter fun l => join a l = (true, true)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [join, fu, add_comm]
  rw [h1, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, AtMost]
  exact ⟨fun h l hl l' hl' => h l l' hl hl', fun h l l' hl hl' => h l hl l' hl'⟩

lemma ex_join (a) : (∃ l, join a l = (true, true)) ↔ fu a.1 ≠ 0 ∨ fu a.2 ≠ 0 := by
  rw [Ne, Ne, fu_zero, fu_zero]
  push Not
  constructor
  · rintro ⟨⟨s, i⟩, h⟩
    cases s
    · exact Or.inl ⟨i, by simpa [join] using h⟩
    · exact Or.inr ⟨i, by simpa [join] using h⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨(false, i), by simpa [join] using h⟩
    · exact ⟨(true, i), by simpa [join] using h⟩

lemma hit_ff (a) : Hit (join a) false ↔ hi a.1 := by simp [Hit, hi, join]
lemma hit_tt (a) : Hit (join a) true ↔ hi a.2 := by simp [Hit, hi, join]
lemma par_ff (a) : par (join a) false = pa a.1 := by simp [par, pa, join]
lemma par_tt (a) : par (join a) true = pa a.2 := by simp [par, pa, join]

lemma sum_transfer (F : Finset El → ℝ) (φ : (Fin 13 → Bool × Bool) × (Fin 13 → Bool × Bool) → ℕ)
    (h0 : ∀ a, ¬ fu a.1 + fu a.2 ≤ 1 → φ a = 0)
    (h : ∀ a, fu a.1 + fu a.2 ≤ 1 → F (dec (join a)) = φ a) :
    ∑ A ∈ indepSets BM (.inr false) (.inr true), F A = ((∑ a, φ a : ℕ) : ℝ) := by
  push_cast
  symm
  rw [← Finset.sum_filter_of_ne (p := fun a => fu a.1 + fu a.2 ≤ 1)]
  · refine Finset.sum_bij (fun a _ => dec (join a)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      rw [indepSets, Finset.mem_filter, Matroid.delete_indep_iff, BM_indep, indep_iff, atMost_join]
      refine ⟨Finset.mem_univ _, ha.2, ?_⟩
      rw [Set.disjoint_right]
      rintro x (rfl | rfl) <;> simp
    · intro a _ b _ hab
      exact join_bij.1 (dec_inj hab)
    · intro A hA
      rw [indepSets, Finset.mem_filter, Matroid.delete_indep_iff, BM_indep, Set.disjoint_right] at hA
      obtain ⟨g, rfl⟩ := dec_surj A (by
        intro s
        have := hA.2.2 (a := (Sum.inr s : El)) (by cases s <;> simp)
        exact fun h => this (Finset.mem_coe.2 h))
      obtain ⟨a, rfl⟩ := join_bij.2 g
      have h5 : fu a.1 + fu a.2 ≤ 1 := (atMost_join a).1 ((indep_iff _).1 hA.2.1)
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, h5⟩, rfl⟩
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact (h a ha.2).symm
  · intro a _ hne
    by_contra hc
    exact hne (by rw [h0 a hc]; simp)

lemma cl_iff (a) (ha : fu a.1 + fu a.2 ≤ 1) (s : Bool) :
    (.inr s : El) ∈ BM.closure (dec (join a) : Set El) ↔
      Hit (join a) s ∧ ((fu a.1 ≠ 0 ∨ fu a.2 ≠ 0) ∨ par (join a) s = 0) := by
  have hI : BM.Indep (dec (join a) : Set El) := by
    rw [BM_indep, indep_iff, atMost_join]; exact ha
  rw [BM_closure hI (by simp), span_iff, ex_join]

lemma inCl_e (a) (ha : fu a.1 + fu a.2 ≤ 1) : inCl BM (.inr false) (dec (join a)) =
    ((ind (hi a.1 ∧ ((fu a.1 ≠ 0 ∨ fu a.2 ≠ 0) ∨ pa a.1 = 0)) : ℕ) : ℝ) := by
  have h := cl_iff a ha false
  rw [hit_ff, par_ff] at h
  unfold inCl ind
  by_cases hh : _
  · rw [ite_eq_left (h.2 hh), ite_eq_left hh, Nat.cast_one]
  · rw [ite_eq_right (fun h' => hh (h.1 h')), ite_eq_right hh, Nat.cast_zero]

lemma inCl_f (a) (ha : fu a.1 + fu a.2 ≤ 1) : inCl BM (.inr true) (dec (join a)) =
    ((ind (hi a.2 ∧ ((fu a.1 ≠ 0 ∨ fu a.2 ≠ 0) ∨ pa a.2 = 0)) : ℕ) : ℝ) := by
  have h := cl_iff a ha true
  rw [hit_tt, par_tt] at h
  unfold inCl ind
  by_cases hh : _
  · rw [ite_eq_left (h.2 hh), ite_eq_left hh, Nat.cast_one]
  · rw [ite_eq_right (fun h' => hh (h.1 h')), ite_eq_right hh, Nat.cast_zero]

lemma split3 {ι κ : Type} [Fintype ι] [Fintype κ] (F₁ F₂ F₃ : ι → ℕ) (G₁ G₂ G₃ : κ → ℕ) :
    ∑ a : ι × κ, (F₁ a.1 * G₁ a.2 + F₂ a.1 * G₂ a.2 + F₃ a.1 * G₃ a.2) =
      (∑ g, F₁ g) * (∑ g, G₁ g) + (∑ g, F₂ g) * (∑ g, G₂ g) + (∑ g, F₃ g) * ∑ g, G₃ g := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]

lemma cases_fu {m n : ℕ} (h : m + n ≤ 1) : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) := by
  omega

lemma cases_fu' {m n : ℕ} (h : ¬ m + n ≤ 1) :
    (¬ m = 0 ∧ ¬ m = 1) ∨ (¬ n = 0 ∧ ¬ n = 1) ∨ (m = 1 ∧ n = 1) := by
  omega

lemma tot : ∑ A ∈ indepSets BM (.inr false) (.inr true), (1 : ℝ) =
    ((cA 13 * cA 13 + cB 13 * cA 13 + cA 13 * cB 13 : ℕ) : ℝ) := by
  rw [sum_transfer (fun _ => 1) (fun a => ind (fu a.1 = 0) * ind (fu a.2 = 0) +
    ind (fu a.1 = 1) * ind (fu a.2 = 0) + ind (fu a.1 = 0) * ind (fu a.2 = 1))]
  · exact congrArg _ (split3 (fun g => ind (fu g = 0)) (fun g => ind (fu g = 1)) (fun g => ind (fu g = 0))
      (fun g => ind (fu g = 0)) (fun g => ind (fu g = 0)) (fun g => ind (fu g = 1)))
  · intro a ha
    rcases cases_fu' ha with h | h | h <;> simp [ind, h]
  · intro a ha
    rcases cases_fu ha with h | h | h <;> simp [ind, h]

lemma totE : ∑ A ∈ indepSets BM (.inr false) (.inr true), inCl BM (.inr false) A =
    ((cD 13 0 * cA 13 + cE 13 * cA 13 + cC 13 * cB 13 : ℕ) : ℝ) := by
  rw [sum_transfer _ (fun a => ind (fu a.1 = 0 ∧ hi a.1 ∧ pa a.1 = 0) * ind (fu a.2 = 0) +
    ind (fu a.1 = 1 ∧ hi a.1) * ind (fu a.2 = 0) + ind (fu a.1 = 0 ∧ hi a.1) * ind (fu a.2 = 1))]
  · exact congrArg _ (split3 (fun g => ind (fu g = 0 ∧ hi g ∧ pa g = 0)) (fun g => ind (fu g = 1 ∧ hi g)) (fun g => ind (fu g = 0 ∧ hi g))
      (fun g => ind (fu g = 0)) (fun g => ind (fu g = 0)) (fun g => ind (fu g = 1)))
  · intro a ha
    rcases cases_fu' ha with h | h | h <;> simp [ind, h]
  · intro a ha
    rw [inCl_e a ha]
    rcases cases_fu ha with h | h | h <;> simp [ind, h]

lemma totF : ∑ A ∈ indepSets BM (.inr false) (.inr true), inCl BM (.inr true) A =
    ((cA 13 * cD 13 0 + cB 13 * cC 13 + cA 13 * cE 13 : ℕ) : ℝ) := by
  rw [sum_transfer _ (fun a => ind (fu a.1 = 0) * ind (fu a.2 = 0 ∧ hi a.2 ∧ pa a.2 = 0) +
    ind (fu a.1 = 1) * ind (fu a.2 = 0 ∧ hi a.2) + ind (fu a.1 = 0) * ind (fu a.2 = 1 ∧ hi a.2))]
  · exact congrArg _ (split3 (fun g => ind (fu g = 0)) (fun g => ind (fu g = 1)) (fun g => ind (fu g = 0))
      (fun g => ind (fu g = 0 ∧ hi g ∧ pa g = 0)) (fun g => ind (fu g = 0 ∧ hi g)) (fun g => ind (fu g = 1 ∧ hi g)))
  · intro a ha
    rcases cases_fu' ha with h | h | h <;> simp [ind, h]
  · intro a ha
    rw [inCl_f a ha]
    rcases cases_fu ha with h | h | h <;> simp [ind, h]

lemma totEF : ∑ A ∈ indepSets BM (.inr false) (.inr true),
      inCl BM (.inr false) A * inCl BM (.inr true) A =
    ((cD 13 0 * cD 13 0 + cE 13 * cC 13 + cC 13 * cE 13 : ℕ) : ℝ) := by
  rw [sum_transfer _ (fun a =>
    ind (fu a.1 = 0 ∧ hi a.1 ∧ pa a.1 = 0) * ind (fu a.2 = 0 ∧ hi a.2 ∧ pa a.2 = 0) +
    ind (fu a.1 = 1 ∧ hi a.1) * ind (fu a.2 = 0 ∧ hi a.2) +
    ind (fu a.1 = 0 ∧ hi a.1) * ind (fu a.2 = 1 ∧ hi a.2))]
  · exact congrArg _ (split3 (fun g => ind (fu g = 0 ∧ hi g ∧ pa g = 0)) (fun g => ind (fu g = 1 ∧ hi g)) (fun g => ind (fu g = 0 ∧ hi g))
      (fun g => ind (fu g = 0 ∧ hi g ∧ pa g = 0)) (fun g => ind (fu g = 0 ∧ hi g)) (fun g => ind (fu g = 1 ∧ hi g)))
  · intro a ha
    rcases cases_fu' ha with h | h | h <;> simp [ind, h]
  · intro a ha
    rw [inCl_e a ha, inCl_f a ha]
    generalize pa a.1 = p1
    generalize pa a.2 = p2
    rcases cases_fu ha with h | h | h <;> by_cases h1 : hi a.1 <;> by_cases h2 : hi a.2 <;>
      by_cases h3 : p1 = 0 <;> by_cases h4 : p2 = 0 <;> simp [ind, h, h1, h2, h3, h4]

/-- Conjecture 7.1 is false: the binary matroid `BM` on 54 elements with all weights 1 has
negative covariance. -/
theorem solution : ¬ Statement := by
  intro h
  have := h El BM (.inr false) (.inr true) (Set.mem_univ _) (Set.mem_univ _) (by simp)
    (fun _ => 1) (fun _ => zero_le_one)
  unfold cov expect at this
  simp only [Finset.prod_const_one, one_mul] at this
  rw [tot, totE, totF, totEF, vA, vB, vC, vD, vE] at this
  norm_num at this

end Swarm
