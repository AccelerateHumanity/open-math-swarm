import Mathlib
set_option linter.unusedSectionVars false
namespace Swarm
universe u v
open MvPolynomial Finset

section core
variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

/-- linear form with coefficient vector `a` -/
noncomputable def lin {σ : Type*} [Fintype σ] (a : σ → K) : MvPolynomial σ K := ∑ k, C (a k) * X k

/-- `f(x) ↦ f(x + t η)` as a polynomial in `t` -/
noncomputable def shift {σ : Type*} (η : σ → K) :
    MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval (fun k => Polynomial.C (X k) + Polynomial.X * Polynomial.C (C (η k)))

open Classical in
/-- number of forms not vanishing at `η` -/
noncomputable def mult {σ : Type*} [Fintype σ] (l : ι → σ → K) (E : Finset ι) (η : σ → K) : ℕ :=
  #{e ∈ E | l e ⬝ᵥ η ≠ 0}

/-- the forms in `E` have no common nonzero root -/
def Spans {σ : Type*} [Fintype σ] (l : ι → σ → K) (E : Finset ι) : Prop :=
  ∀ η : σ → K, (∀ e ∈ E, l e ⬝ᵥ η = 0) → η = 0

/-- upper space -/
noncomputable def KK {σ : Type*} [Fintype σ] (l : ι → σ → K) (E : Finset ι) (j : ℕ) :
    Submodule K (MvPolynomial σ K) :=
  homogeneousSubmodule σ K j ⊓
    ⨅ η : {η : σ → K // η ≠ 0}, ((Polynomial.degreeLT (MvPolynomial σ K) (mult l E η.1)).restrictScalars K).comap
      (shift η.1).toLinearMap

lemma mem_KK {σ : Type*} [Fintype σ] {l : ι → σ → K} {E : Finset ι} {j : ℕ} {f : MvPolynomial σ K} :
    f ∈ KK l E j ↔ f.IsHomogeneous j ∧ ∀ η : σ → K, η ≠ 0 → (shift η f).degree < mult l E η := by
  simp [KK, Polynomial.mem_degreeLT]

/-- lower space -/
noncomputable def PP {σ : Type*} [Fintype σ] (l : ι → σ → K) (E : Finset ι) (j : ℕ) :
    Submodule K (MvPolynomial σ K) :=
  Submodule.span K {f | ∃ Y ⊆ E, #Y = j ∧ Spans l (E \ Y) ∧ f = ∏ e ∈ Y, lin (l e)}

open Classical in
/-- generating polynomial of cospanning sets -/
noncomputable def genI {σ : Type*} [Fintype σ] (l : ι → σ → K) (E : Finset ι) : Polynomial ℤ :=
  ∑ Y ∈ E.powerset with Spans l (E \ Y), Polynomial.X ^ #Y * (1 - Polynomial.X) ^ (#E - #Y)

lemma shift_lin {σ : Type*} [Fintype σ] (a η : σ → K) :
    shift η (lin a) = Polynomial.C (lin a) + Polynomial.X * Polynomial.C (C (a ⬝ᵥ η)) := by
  simp only [lin, shift, map_sum, map_mul, dotProduct, aeval_X, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [algHom_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

lemma shift_inj {σ : Type*} (η : σ → K) (f : MvPolynomial σ K) (h : shift η f = 0) : f = 0 := by
  have : ((Polynomial.aeval (R := MvPolynomial σ K) (0 : MvPolynomial σ K)).restrictScalars K).comp (shift η)
      = AlgHom.id K _ := by
    ext k; simp [shift]
  have h2 := DFunLike.congr_fun this f
  simpa [h] using h2.symm

lemma lin_ne_zero {σ : Type*} [Fintype σ] {a : σ → K} (ha : a ≠ 0) : lin a ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  intro h
  apply hi
  have := congrArg (MvPolynomial.eval (Pi.single i (1:K))) h
  simpa [lin, Pi.single_apply] using this

lemma lin_hom {σ : Type*} [Fintype σ] (a : σ → K) : (lin a).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  simpa using (isHomogeneous_C σ (a k)).mul (isHomogeneous_X K k)

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- substitution `x_i := -∑ (a_k / a_i) x_k` -/
noncomputable def res (a : σ → K) (i : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial {k // k ≠ i} K :=
  aeval (fun k => if h : k = i then - ∑ k' : {k // k ≠ i}, C (a k' / a i) * X k' else X ⟨k, h⟩)

/-- contracted coefficient vector -/
def con (a : σ → K) (i : σ) (b : σ → K) : {k // k ≠ i} → K := fun k => b k - b i * (a k / a i)

/-- point of the hyperplane -/
def lift (a : σ → K) (i : σ) (η : {k // k ≠ i} → K) : σ → K :=
  fun k => if h : k = i then - ∑ k' : {k // k ≠ i}, (a k' / a i) * η k' else η ⟨k, h⟩

lemma sum_split {M : Type*} [AddCommMonoid M] (i : σ) (F : σ → M) :
    ∑ k, F k = F i + ∑ k : {k // k ≠ i}, F k := by
  rw [Fintype.sum_eq_add_sum_subtype_ne]

lemma res_lin (a : σ → K) (i : σ) (b : σ → K) : res a i (lin b) = lin (con a i b) := by
  have h : ∀ k : {k // k ≠ i}, (res a i) (X (k:σ)) = X k := fun k => by simp [res, k.2]
  have h' : (res a i) (X i) = - ∑ k' : {k // k ≠ i}, C (a k' / a i) * X k' := by simp [res]
  simp only [lin, map_sum, map_mul]
  rw [sum_split i]
  simp only [h, h', algHom_C, MvPolynomial.algebraMap_eq, con, mul_neg, Finset.mul_sum]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_sub, map_mul]; ring

lemma dot_lift (a : σ → K) (i : σ) (b : σ → K) (η : {k // k ≠ i} → K) :
    b ⬝ᵥ lift a i η = con a i b ⬝ᵥ η := by
  simp only [dotProduct]
  rw [sum_split i]
  have h : ∀ k : {k // k ≠ i}, lift a i η k = η k := fun k => by simp [lift, k.2]
  simp only [h, con]
  simp only [lift, dite_true, mul_neg, Finset.mul_sum]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma con_self {a : σ → K} {i : σ} (hi : a i ≠ 0) : con a i a = 0 := by
  ext k; simp [con]; field_simp; simp

lemma lift_surj {a : σ → K} {i : σ} (hi : a i ≠ 0) (η : σ → K) (h : a ⬝ᵥ η = 0) :
    lift a i (fun k => η k) = η := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp only [dotProduct] at h
    rw [sum_split k] at h
    simp only [lift, dite_true]
    have : ∑ k' : {k' // k' ≠ k}, a k' / a k * η k' = (∑ k' : {k' // k' ≠ k}, a k' * η k') / a k := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, eq_neg_of_add_eq_zero_right h]; field_simp
  · simp [lift, hk]

lemma lift_eq_zero {a : σ → K} {i : σ} {η : {k // k ≠ i} → K} (h : lift a i η = 0) : η = 0 := by
  ext k
  have := congrFun h k
  simpa [lift, k.2] using this

lemma res_dvd {a : σ → K} {i : σ} (hi : a i ≠ 0) (f : MvPolynomial σ K) (h : res a i f = 0) :
    lin a ∣ f := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have key : ((Ideal.Quotient.mkₐ K (Ideal.span {lin a})).comp
      ((rename (Subtype.val : {k // k ≠ i} → σ)).comp (res a i))) = Ideal.Quotient.mkₐ K (Ideal.span {lin a}) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨- C (1 / a k), ?_⟩
      simp only [res, aeval_X, dite_true, map_neg, map_sum, map_mul, rename_C, rename_X, lin]
      rw [sum_split k (fun k' => C (a k') * X k'), add_mul, Finset.sum_mul]
      have e1 : C (a k) * X k * -C (1 / a k) = - (X k : MvPolynomial σ K) := by
        have : C (a k) * C (1 / a k) = (1 : MvPolynomial σ K) := by
          rw [← C_mul, mul_one_div_cancel hi, C_1]
        linear_combination - X k * this
      rw [e1, neg_sub_left, neg_add, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [div_eq_mul_one_div, C_mul]; ring
    · simp [res, hk]
  have := DFunLike.congr_fun key f
  simpa [h] using this.symm

lemma res_hom (a : σ → K) (i : σ) {f : MvPolynomial σ K} {j : ℕ} (hf : f.IsHomogeneous j) :
    (res a i f).IsHomogeneous j := by
  have := hf.aeval (fun k => if h : k = i then - ∑ k' : {k // k ≠ i}, C (a k' / a i) * X k' else X ⟨k, h⟩)
    (n := 1) ?_
  · simpa [res] using this
  · intro k
    by_cases hk : k = i
    · simp only [hk, dite_true]
      refine IsHomogeneous.neg ?_
      exact lin_hom (fun k' : {k // k ≠ i} => a k' / a i)
    · simp only [hk, dite_false]
      exact isHomogeneous_X K _

lemma shift_res (a : σ → K) (i : σ) (η : {k // k ≠ i} → K) (f : MvPolynomial σ K) :
    shift η (res a i f) = Polynomial.map (res a i).toRingHom (shift (lift a i η) f) := by
  have : (shift η).comp (res a i) = (Polynomial.mapAlgHom (res a i)).comp (shift (lift a i η)) := by
    ext1 k
    by_cases hk : k = i
    · subst hk
      have h1 : res a k (X k) = lin (fun k' : {k' // k' ≠ k} => - (a k' / a k)) := by
        simp [res, lin]
      rw [AlgHom.comp_apply, h1, shift_lin, ← h1]
      simp [shift, lift, dotProduct, Polynomial.map_sum]
      try rw [← Polynomial.X_mul]
    · simp [shift, res, lift, hk]
  exact DFunLike.congr_fun this f

lemma mult_con {l : ι → σ → K} {e : ι} {i : σ} (hi : l e i ≠ 0) (E : Finset ι)
    (η : {k // k ≠ i} → K) :
    mult l (insert e E) (lift (l e) i η) = mult (fun f => con (l e) i (l f)) E η := by
  classical
  unfold mult
  rw [Finset.filter_insert]
  simp [dot_lift, con_self hi]

lemma spans_con {l : ι → σ → K} {e : ι} {i : σ} (hi : l e i ≠ 0) (E : Finset ι) :
    Spans l (insert e E) ↔ Spans (fun f => con (l e) i (l f)) E := by
  constructor
  · intro h η hη
    apply lift_eq_zero (a := l e)
    apply h
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · rw [dot_lift, con_self hi, zero_dotProduct]
    · rw [dot_lift]; exact hη f hf
  · intro h η hη
    have h0 := lift_surj hi η (hη e (mem_insert_self _ _))
    have : (fun k : {k // k ≠ i} => η k) = 0 := by
      apply h
      intro f hf
      rw [← dot_lift, h0]; exact hη f (mem_insert_of_mem hf)
    rw [← h0, this]
    ext k; by_cases hk : k = i <;> simp [lift, hk]

lemma genI_insert (l : ι → σ → K) {e : ι} {E : Finset ι} (he : e ∉ E) :
    genI l (insert e E) = Polynomial.X * genI l E + (1 - Polynomial.X) *
      (by classical exact ∑ Y ∈ E.powerset with Spans l (insert e (E \ Y)),
        Polynomial.X ^ #Y * (1 - Polynomial.X) ^ (#E - #Y)) := by
  classical
  unfold genI
  simp only [Finset.sum_filter]
  rw [Finset.sum_powerset_insert he, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY := Finset.mem_powerset.1 hY
    have h1 : insert e E \ insert e Y = E \ Y := by
      ext x; simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h | h, h2⟩ <;> tauto
      · rintro ⟨h, h2⟩; refine ⟨Or.inr h, ?_⟩; rintro (rfl | h3) <;> tauto
    rw [h1, card_insert_of_notMem he, card_insert_of_notMem (fun h => he (hY h))]
    split_ifs
    · rw [Nat.add_sub_add_right]; ring
    · simp
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY := Finset.mem_powerset.1 hY
    rw [Finset.insert_sdiff_of_notMem _ (fun h => he (hY h)), card_insert_of_notMem he,
      Nat.sub_add_comm (card_le_card hY)]
    split_ifs
    · ring
    · simp

attribute [local instance] MvPolynomial.gradedAlgebra in
lemma hom_factor {a : σ → K} {f : MvPolynomial σ K} {j : ℕ} (hf : f.IsHomogeneous (j+1))
    (h : lin a ∣ f) : ∃ g : MvPolynomial σ K, g.IsHomogeneous j ∧ f = lin a * g := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨(DirectSum.decompose (homogeneousSubmodule σ K) g j : MvPolynomial σ K),
    (DirectSum.decompose (homogeneousSubmodule σ K) g j).2, ?_⟩
  have h1 := DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule σ K) (i := 1) (j := j)
    (a := lin a) (b := g) (lin_hom a)
  rw [add_comm 1 j] at h1
  have h2 := DirectSum.decompose_of_mem_same (homogeneousSubmodule σ K) (x := lin a * g) hf
  rw [h2] at h1
  exact h1


section dims
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

lemma finrank_split (S : Submodule K V) [Module.Finite K S] (φ : V →ₗ[K] W) :
    Module.finrank K S = Module.finrank K (S.map φ) + Module.finrank K (S ⊓ LinearMap.ker φ : Submodule K V) := by
  rw [← (φ.domRestrict S).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker (φ.domRestrict S))]
  congr 2
  · ext x; simp [LinearMap.mem_ker, and_comm]
  all_goals
  · congr 1
    ext x; simp [LinearMap.mem_ker, and_comm]

lemma dim_upper (S : Submodule K V) (φ : V →ₗ[K] W) (N : Submodule K W) (T : Submodule K V)
    [Module.Finite K N] [Module.Finite K T] (h1 : S.map φ ≤ N) (h2 : S ⊓ LinearMap.ker φ ≤ T) :
    Module.Finite K S ∧ Module.finrank K S ≤ Module.finrank K N + Module.finrank K T := by
  have f1 : Module.Finite K (S.map φ) := Submodule.finiteDimensional_of_le h1
  have f2 : Module.Finite K (S ⊓ LinearMap.ker φ : Submodule K V) := Submodule.finiteDimensional_of_le h2
  have f : Module.Finite K S := Module.Finite.iff_fg.2
    (Submodule.fg_of_fg_map_of_fg_inf_ker φ (Module.Finite.iff_fg.1 f1) (Module.Finite.iff_fg.1 f2))
  refine ⟨f, ?_⟩
  rw [finrank_split S φ]
  exact add_le_add (Submodule.finrank_mono h1) (Submodule.finrank_mono h2)

lemma dim_lower (S : Submodule K V) (φ : V →ₗ[K] W) (N : Submodule K W) (T : Submodule K V)
    [Module.Finite K S] (h1 : N ≤ S.map φ) (h2 : T ≤ S ⊓ LinearMap.ker φ) :
    Module.finrank K N + Module.finrank K T ≤ Module.finrank K S := by
  have f2 : Module.Finite K (S ⊓ LinearMap.ker φ : Submodule K V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  rw [finrank_split S φ]
  exact add_le_add (Submodule.finrank_mono h1) (Submodule.finrank_mono h2)
end dims

/-- multiplication by a linear form -/
noncomputable def mulLin (a : σ → K) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  LinearMap.mulLeft K (lin a)

instance PP_fin (l : ι → σ → K) (E : Finset ι) (j : ℕ) : Module.Finite K (PP l E j) := by
  classical
  apply Module.Finite.span_of_finite
  refine (E.powerset.image (fun Y => ∏ e ∈ Y, lin (l e))).finite_toSet.subset ?_
  rintro f ⟨Y, hY, -, -, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_powerset.2 hY))

lemma map_res_KK {l : ι → σ → K} {e : ι} {i : σ} (hi : l e i ≠ 0) (E : Finset ι) (j : ℕ) :
    (KK l (insert e E) j).map (res (l e) i).toLinearMap ≤ KK (fun f => con (l e) i (l f)) E j := by
  rintro _ ⟨f, hf, rfl⟩
  have hf := mem_KK.1 hf
  refine mem_KK.2 ⟨res_hom _ _ hf.1, fun η hη => ?_⟩
  have := hf.2 (lift (l e) i η) (fun h => hη (lift_eq_zero h))
  rw [mult_con hi] at this
  rw [AlgHom.toLinearMap_apply, shift_res]
  exact lt_of_le_of_lt Polynomial.degree_map_le this

lemma ker_res_KK {l : ι → σ → K} {e : ι} {i : σ} (hi : l e i ≠ 0) {E : Finset ι} (he : e ∉ E) (j : ℕ) :
    KK l (insert e E) (j+1) ⊓ LinearMap.ker (res (l e) i).toLinearMap ≤ (KK l E j).map (mulLin (l e)) := by
  classical
  rintro f ⟨hf, h0⟩
  have hf := mem_KK.1 hf
  obtain ⟨g, hg, rfl⟩ := hom_factor hf.1 (res_dvd hi f (by simpa using h0))
  refine ⟨g, mem_KK.2 ⟨hg, fun η hη => ?_⟩, rfl⟩
  have h := hf.2 η hη
  by_cases hg0 : shift η g = 0
  · rw [hg0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  have hl : lin (l e) ≠ 0 := lin_ne_zero (fun h => hi (by simp [h]))
  rw [map_mul, Polynomial.degree_mul, shift_lin] at h
  rw [Polynomial.degree_eq_natDegree hg0] at h ⊢
  by_cases hd : l e ⬝ᵥ η = 0
  · have hm : mult l (insert e E) η = mult l E η := by
      unfold mult; rw [Finset.filter_insert]; simp [hd]
    rw [hm, hd] at h
    simp only [map_zero, mul_zero, add_zero] at h
    rw [Polynomial.degree_C hl, zero_add] at h
    exact h
  · have hm : mult l (insert e E) η = mult l E η + 1 := by
      unfold mult; rw [Finset.filter_insert, ite_eq_left hd, card_insert_of_notMem (by simp [he])]
    have hd' : (C (l e ⬝ᵥ η) : MvPolynomial σ K) ≠ 0 := by simpa using hd
    rw [hm, add_comm (Polynomial.C _), mul_comm Polynomial.X, Polynomial.degree_linear hd'] at h
    have h' : 1 + (shift η g).natDegree < mult l E η + 1 := by exact_mod_cast h
    have : (shift η g).natDegree < mult l E η := by omega
    exact_mod_cast this

lemma ker_res_KK_zero {l : ι → σ → K} {e : ι} {i : σ} (E : Finset ι) :
    KK l (insert e E) 0 ⊓ LinearMap.ker (res (l e) i).toLinearMap ≤ ⊥ := by
  rintro f ⟨hf, h0⟩
  have hf := (mem_KK.1 hf).1
  have h1 := (totalDegree_zero_iff_isHomogeneous _).2 hf
  rw [totalDegree_eq_zero_iff_eq_C] at h1
  rw [h1] at h0 ⊢
  simpa [algHom_C] using h0

lemma map_res_PP {l : ι → σ → K} {e : ι} {i : σ} (hi : l e i ≠ 0) {E : Finset ι} (he : e ∉ E) (j : ℕ) :
    PP (fun f => con (l e) i (l f)) E j ≤ (PP l (insert e E) j).map (res (l e) i).toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨Y, hY, hj, hs, rfl⟩
  refine ⟨∏ e ∈ Y, lin (l e), Submodule.subset_span ⟨Y, hY.trans (subset_insert _ _), hj, ?_, rfl⟩, ?_⟩
  · rw [Finset.insert_sdiff_of_notMem _ (fun h => he (hY h))]
    exact (spans_con hi _).2 hs
  · simp [map_prod, res_lin]

lemma ker_res_PP {l : ι → σ → K} {e : ι} {i : σ} (hi : l e i ≠ 0) {E : Finset ι} (he : e ∉ E) (j : ℕ) :
    (PP l E j).map (mulLin (l e)) ≤ PP l (insert e E) (j+1) ⊓ LinearMap.ker (res (l e) i).toLinearMap := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.2 ?_
  rintro f ⟨Y, hY, hj, hs, rfl⟩
  have heY : e ∉ Y := fun h => he (hY h)
  refine ⟨Submodule.subset_span ⟨insert e Y, insert_subset_insert _ hY, ?_, ?_, ?_⟩, ?_⟩
  · rw [card_insert_of_notMem heY, hj]
  · have h1 : insert e E \ insert e Y = E \ Y := by
      ext x; simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h | h, h2⟩ <;> tauto
      · rintro ⟨h, h2⟩; refine ⟨Or.inr h, ?_⟩; rintro (rfl | h3) <;> tauto
    rw [h1]; exact hs
  · rw [Finset.prod_insert heY]; rfl
  · have : lin (0 : {k // k ≠ i} → K) = 0 := by simp [lin]
    simp [mulLin, res_lin, con_self hi, this]

lemma mulLin_inj {a : σ → K} (ha : a ≠ 0) : Function.Injective (mulLin a) :=
  fun _ _ h => mul_left_cancel₀ (lin_ne_zero ha) h

/-- The two spaces have the same graded dimension, given by the generating polynomial. -/
theorem core (E : Finset ι) : ∀ {σ : Type v} [Fintype σ] [DecidableEq σ] (l : ι → σ → K),
    ∃ H : Polynomial ℤ, genI l E = (1 - Polynomial.X) ^ Fintype.card σ * H ∧
      ∀ j, H.coeff j ≤ Module.finrank K (PP l E j) ∧ Module.Finite K (KK l E j) ∧
        (Module.finrank K (KK l E j) : ℤ) ≤ H.coeff j := by
  classical
  induction E using Finset.induction with
  | empty =>
    intro σ _ _ l
    by_cases hσ : IsEmpty σ
    · refine ⟨1, ?_, fun j => ?_⟩
      · have : Spans l ∅ := fun η _ => Subsingleton.elim _ _
        simp [genI, Finset.sum_filter, this]
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hle : KK l ∅ 0 ≤ Submodule.span K {(1 : MvPolynomial σ K)} := by
            intro f hf
            have h1 := (totalDegree_zero_iff_isHomogeneous _).2 (mem_KK.1 hf).1
            rw [totalDegree_eq_zero_iff_eq_C] at h1
            rw [h1, Submodule.mem_span_singleton]
            exact ⟨_, by rw [smul_eq_C_mul, mul_one]⟩
          have hP : Submodule.span K {(1 : MvPolynomial σ K)} ≤ PP l ∅ 0 := by
            refine Submodule.span_mono ?_
            rintro _ rfl
            exact ⟨∅, by simp, by simp, fun η _ => Subsingleton.elim _ _, by simp⟩
          have hd := finrank_span_singleton (K := K) (one_ne_zero : (1 : MvPolynomial σ K) ≠ 0)
          have a1 := Submodule.finrank_mono hle
          have a2 := Submodule.finrank_mono hP
          rw [hd] at a1 a2
          refine ⟨by simpa using a2, Submodule.finiteDimensional_of_le hle, by simpa using a1⟩
        · have h0 : KK l ∅ j = ⊥ := by
            rw [eq_bot_iff]; intro f hf
            by_contra hne
            exact hj.ne ((isHomogeneous_of_isEmpty _ f).inj_right (mem_KK.1 hf).1 hne)
          have : (1 : Polynomial ℤ).coeff j = 0 := by rw [Polynomial.coeff_one]; simp [hj.ne']
          rw [h0, this]
          exact ⟨by positivity, inferInstance, by simp⟩
    · have : Nonempty σ := not_isEmpty_iff.1 hσ
      have hne : (1 : σ → K) ≠ 0 := one_ne_zero
      refine ⟨0, ?_, fun j => ?_⟩
      · have : ¬ Spans l ∅ := fun h => hne (h 1 (by simp))
        simp [genI, Finset.sum_filter, this]
      · have h0 : KK l ∅ j = ⊥ := by
          rw [eq_bot_iff]; intro f hf
          have := (mem_KK.1 hf).2 1 hne
          simp only [mult, filter_empty, card_empty] at this
          have := (Polynomial.degree_lt_iff_coeff_zero _ _).1 this
          exact shift_inj 1 f (Polynomial.ext fun n => by simpa using this n (Nat.zero_le _))
        rw [h0]
        exact ⟨by simp, inferInstance, by simp⟩
  | insert e E he ih =>
    intro σ _ _ l
    obtain ⟨H, hH, hd⟩ := ih l
    by_cases hl : l e = 0
    · refine ⟨H, ?_, fun j => ?_⟩
      · rw [genI_insert l he, ← hH]
        have : ∀ F : Finset ι, Spans l (insert e F) ↔ Spans l F := by
          intro F; unfold Spans; simp [hl]
        simp only [this]
        have e1 : (∑ Y ∈ E.powerset with Spans l (E \ Y),
          (Polynomial.X : Polynomial ℤ) ^ #Y * (1 - Polynomial.X) ^ (#E - #Y)) = genI l E := by
          unfold genI; congr!
        rw [e1]; ring
      · have hK : KK l (insert e E) j = KK l E j := by
          ext f
          have : ∀ η, mult l (insert e E) η = mult l E η := by
            intro η; unfold mult; rw [Finset.filter_insert]; simp [hl]
          simp only [mem_KK, this]
        have hP : PP l E j ≤ PP l (insert e E) j := by
          refine Submodule.span_mono ?_
          rintro f ⟨Y, hY, hj, hs, rfl⟩
          refine ⟨Y, hY.trans (subset_insert _ _), hj, fun η hη => hs η fun f hf => hη f ?_, rfl⟩
          exact Finset.sdiff_subset_sdiff (subset_insert _ _) le_rfl hf
        obtain ⟨h1, h2, h3⟩ := hd j
        rw [hK]
        exact ⟨h1.trans (by exact_mod_cast Submodule.finrank_mono hP), h2, h3⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
      have hi : l e i ≠ 0 := hi
      obtain ⟨H', hH', hd'⟩ := ih (fun f => con (l e) i (l f))
      have hc : Fintype.card σ = Fintype.card {k // k ≠ i} + 1 := by
        have := Fintype.card_pos_iff.2 ⟨i⟩
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      refine ⟨Polynomial.X * H + H', ?_, fun j => ?_⟩
      · rw [genI_insert l he, hH]
        have e1 : (∑ Y ∈ E.powerset with Spans l (insert e (E \ Y)),
          (Polynomial.X : Polynomial ℤ) ^ #Y * (1 - Polynomial.X) ^ (#E - #Y))
            = genI (fun f => con (l e) i (l f)) E := by
          unfold genI; simp only [spans_con hi]
        rw [e1, hH', hc]; ring
      · obtain ⟨b1, b2, b3⟩ := hd' j
        cases j with
        | zero =>
          have u := dim_upper _ _ _ _ (map_res_KK hi E 0) (ker_res_KK_zero (l := l) (e := e) (i := i) E)
          have lo := dim_lower _ _ _ _ (map_res_PP hi he 0) (bot_le)
          rw [finrank_bot, add_zero] at u lo
          simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, zero_add]
          exact ⟨b1.trans (by exact_mod_cast lo), u.1, le_trans (by exact_mod_cast u.2) b3⟩
        | succ j =>
          obtain ⟨a1, a2, a3⟩ := hd j
          have u := dim_upper _ _ _ _ (map_res_KK hi E (j+1)) (ker_res_KK hi he j)
          have lo := dim_lower _ _ _ _ (map_res_PP hi he (j+1)) (ker_res_PP hi he j)
          rw [← (Submodule.equivMapOfInjective _ (mulLin_inj hl) _).finrank_eq] at u lo
          rw [Polynomial.coeff_add, Polynomial.coeff_X_mul]
          refine ⟨?_, u.1, ?_⟩
          · have : ((Module.finrank K (PP (fun f => con (l e) i (l f)) E (j+1)) : ℤ) + Module.finrank K (PP l E j))
              ≤ Module.finrank K (PP l (insert e E) (j+1)) := by exact_mod_cast lo
            linarith
          · have : (Module.finrank K (KK l (insert e E) (j+1)) : ℤ) ≤
              (Module.finrank K (KK (fun f => con (l e) i (l f)) E (j+1)) : ℤ) + Module.finrank K (KK l E j) := by
              exact_mod_cast u.2
            linarith

end core


section generic
variable {L R : Type u} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- field of rational functions in one variable per pair `(s,e)` -/
abbrev GF (L R : Type u) : Type u := FractionRing (MvPolynomial (L × R) ℚ)

/-- generic matrix supported on the graph -/
noncomputable def gen (N : L → Finset R) (e : R) (s : L) : GF L R :=
  if e ∈ N s then algebraMap (MvPolynomial (L × R) ℚ) _ (X (s, e)) else 0

lemma gen_matching (N : L → Finset R) (T : Finset L) (f : T → R) (hf : Function.Injective f)
    (hN : ∀ s, f s ∈ N s) (η : L → GF L R) (h : ∀ s : T, ∑ s' ∈ T, gen N (f s) s' * η s' = 0) :
    ∀ s ∈ T, η s = 0 := by
  classical
  let M0 : Matrix T T (MvPolynomial (L × R) ℚ) := fun s s' => if f s ∈ N s' then X ((s' : L), f s) else 0
  let φ : MvPolynomial (L × R) ℚ →+* ℚ :=
    (MvPolynomial.aeval (fun p : L × R => if ∃ h : p.1 ∈ T, f ⟨p.1, h⟩ = p.2 then (1:ℚ) else 0)).toRingHom
  have h1 : φ.mapMatrix M0 = 1 := by
    ext s s'
    by_cases hs : s = s'
    · subst hs
      simp [φ, M0, hN]
    · have : ¬ f s' = f s := fun h => hs (hf h).symm
      simp [φ, M0, Matrix.one_apply, hs, apply_ite, this]
  have h2 : M0.det ≠ 0 := by
    intro h0
    have := congrArg φ h0
    rw [RingHom.map_det, h1] at this
    simp at this
  let M : Matrix T T (GF L R) := (algebraMap (MvPolynomial (L × R) ℚ) (GF L R)).mapMatrix M0
  have h3 : M.det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0
    exact h2 ((IsFractionRing.injective (MvPolynomial (L × R) ℚ) (GF L R)) (by rw [h0, map_zero]))
  have h4 : M.mulVec (fun s => η s) = 0 := by
    ext s
    have := h s
    rw [← Finset.sum_coe_sort] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [M, M0, gen, RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs <;> simp
  have h5 := Matrix.eq_zero_of_mulVec_eq_zero h3 h4
  intro s hs
  exact congrFun h5 ⟨s, hs⟩

lemma gen_few (N : L → Finset R) (η : L → GF L R) : ∀ (n : ℕ) (T : Finset L) (Z : Finset R), #T = n → T.Nonempty →
    (∀ e ∈ Z, ∃ s ∈ T, e ∈ N s) → (∀ e ∈ Z, ∑ s ∈ T, gen N e s * η s = 0) → (∀ s ∈ T, η s ≠ 0) →
    #Z < #T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T Z hn hT hadj hz hη
  by_contra hcon
  push Not at hcon
  by_cases hall : ∀ U : Finset T, #U ≤ #(U.biUnion fun s => N s ∩ Z)
  · obtain ⟨f, hf, hf2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    obtain ⟨s, hs⟩ := hT
    exact hη s hs (gen_matching N T f hf (fun s => (mem_inter.1 (hf2 s)).1) η
      (fun s => hz _ (mem_inter.1 (hf2 s)).2) s hs)
  · push Not at hall
    obtain ⟨U, hU⟩ := hall
    let T' : Finset L := U.map (Function.Embedding.subtype _)
    have hT' : T' ⊆ T := by
      intro x hx
      simp only [T', mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    have hc : #T' = #U := card_map _
    set W := U.biUnion fun s => N s ∩ Z with hW
    have hWZ : W ⊆ Z := by
      intro x hx; simp only [hW, mem_biUnion, mem_inter] at hx; tauto
    have hmem : ∀ e ∈ Z, ∀ s ∈ T', e ∈ N s → e ∈ W := by
      intro e he s hs hes
      simp only [T', mem_map] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      exact mem_biUnion.2 ⟨y, hy, mem_inter.2 ⟨hes, he⟩⟩
    have c1 := card_sdiff_add_card_eq_card hWZ
    have c2 := card_sdiff_add_card_eq_card hT'
    have hadj' : ∀ e ∈ Z \ W, ∃ s ∈ T \ T', e ∈ N s := by
      intro e he
      obtain ⟨he, heW⟩ := mem_sdiff.1 he
      obtain ⟨s, hs, hes⟩ := hadj e he
      exact ⟨s, mem_sdiff.2 ⟨hs, fun h => heW (hmem e he s h hes)⟩, hes⟩
    have hne : (T \ T').Nonempty := by
      have : 0 < #(Z \ W) := by omega
      obtain ⟨e, he⟩ := card_pos.1 this
      obtain ⟨s, hs, _⟩ := hadj' e he
      exact ⟨s, hs⟩
    have := ih #(T \ T') (by omega) (T \ T') (Z \ W) rfl hne hadj' ?_
      (fun s hs => hη s (mem_sdiff.1 hs).1)
    · omega
    · intro e he
      obtain ⟨he, heW⟩ := mem_sdiff.1 he
      rw [← hz e he]
      refine Finset.sum_subset sdiff_subset ?_
      intro s hs hs'
      have hsT' : s ∈ T' := by by_contra h; exact hs' (mem_sdiff.2 ⟨hs, h⟩)
      have : e ∉ N s := fun h => heW (hmem e he s hsT' h)
      simp [gen, this]

lemma spans_gen_iff (N : L → Finset R) (B : Finset R) :
    Spans (gen N) B ↔ ∀ T : Finset L, #T ≤ #(T.biUnion N ∩ B) := by
  constructor
  · intro h T
    by_contra hcon
    push Not at hcon
    set Q := T.biUnion N ∩ B with hQ
    let F : (T → GF L R) →ₗ[GF L R] (Q → GF L R) :=
      LinearMap.pi fun e => ∑ s : T, (gen N e s) • LinearMap.proj s
    have hF : LinearMap.ker F ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simpa using hcon
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
    let η : L → GF L R := fun s => if h : s ∈ T then x ⟨s, h⟩ else 0
    have hη : η = 0 := by
      apply h
      intro e he
      have hsum : gen N e ⬝ᵥ η = ∑ s : T, gen N e s * x s := by
        simp only [dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ T) (by intro s _ hs; simp [η, hs]), ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [η]
      rw [hsum]
      by_cases heQ : e ∈ Q
      · have := congrFun (LinearMap.mem_ker.1 hx) ⟨e, heQ⟩
        simpa [F] using this
      · refine Finset.sum_eq_zero fun s _ => ?_
        have : e ∉ N s := fun h => heQ (mem_inter.2 ⟨mem_biUnion.2 ⟨s, s.2, h⟩, he⟩)
        simp [gen, this]
    apply hx0
    ext s
    have := congrFun hη s
    simpa [η] using this
  · intro h η hη
    have hall : ∀ U : Finset (univ : Finset L), #U ≤ #(U.biUnion fun s => N s ∩ B) := by
      intro U
      have := h (U.map (Function.Embedding.subtype _))
      rw [card_map] at this
      refine this.trans (card_le_card ?_)
      intro e he
      simp only [mem_inter, mem_biUnion, mem_map] at he ⊢
      obtain ⟨⟨_, ⟨s, hs, rfl⟩, h1⟩, h2⟩ := he
      exact ⟨s, hs, h1, h2⟩
    obtain ⟨f, hf, hf2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    ext s
    exact gen_matching N univ f hf (fun s => (mem_inter.1 (hf2 s)).1) η
      (fun s => hη _ (mem_inter.1 (hf2 s)).2) s (mem_univ _)

/-- the admissible vectors `c` -/
def CC (N : L → Finset R) : Finset (L → ℕ) :=
  {c ∈ Fintype.piFinset fun _ => range (Fintype.card R + 1) | ∀ T : Finset L, ∑ s ∈ T, c s + #T ≤ #(T.biUnion N)}

lemma mem_CC (N : L → Finset R) (c : L → ℕ) :
    c ∈ CC N ↔ ∀ T : Finset L, ∑ s ∈ T, c s + #T ≤ #(T.biUnion N) := by
  simp only [CC, mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset, mem_range]
  intro h s
  have := h {s}
  have h2 := card_le_univ (({s} : Finset L).biUnion N)
  simp only [sum_singleton] at this
  omega

/-- monomial of a vector -/
noncomputable def mono (K : Type*) [Field K] (c : L → ℕ) : MvPolynomial L K :=
  monomial (Finsupp.equivFunOnFinite.symm c) 1

lemma mono_eq (K : Type*) [Field K] (c : L → ℕ) : mono K c = ∏ s, X s ^ c s := by
  rw [mono, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

lemma mono_mem_KK (N : L → Finset R) (c : L → ℕ) (hc : c ∈ CC N) :
    mono (GF L R) c ∈ KK (gen N) univ (∑ s, c s) := by
  classical
  rw [mem_KK]
  constructor
  · apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum]
    rfl
  · intro η hη
    let T : Finset L := univ.filter fun s => η s ≠ 0
    have hT : T.Nonempty := by
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hη
      exact ⟨s, by simpa [T] using hs⟩
    have hdot : ∀ e, gen N e ⬝ᵥ η = ∑ s ∈ T, gen N e s * η s := by
      intro e
      simp only [dotProduct]
      refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
      intro s _ hs
      have : η s = 0 := by simpa [T] using hs
      simp [this]
    let Z : Finset R := (T.biUnion N).filter fun e => gen N e ⬝ᵥ η = 0
    have hZ : #Z < #T := by
      apply gen_few N η _ T Z rfl hT
      · intro e he
        simpa using (mem_filter.1 he).1
      · intro e he
        rw [← hdot]; exact (mem_filter.1 he).2
      · intro s hs; simpa [T] using hs
    have hsub : T.biUnion N ⊆ Z ∪ univ.filter fun e => gen N e ⬝ᵥ η ≠ 0 := by
      intro e he
      by_cases h : gen N e ⬝ᵥ η = 0
      · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
      · exact mem_union_right _ (by simpa using h)
    have hcard : #(T.biUnion N) ≤ #Z + mult (gen N) univ η := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      unfold mult
      apply le_of_eq; congr!
    have hcT := (mem_CC N c).1 hc T
    have hdeg : (shift η (mono (GF L R) c)).degree ≤ ((∑ s ∈ T, c s : ℕ) : WithBot ℕ) := by
      rw [mono_eq, map_prod]
      refine (Polynomial.degree_prod_le _ _).trans ?_
      rw [Nat.cast_sum]
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_le_sum fun s _ => ?_
        rw [map_pow]
        refine (Polynomial.degree_pow_le _ _).trans ?_
        have h1 : (shift η (X s)).degree ≤ 1 := by
          simp only [shift, aeval_X]
          rw [add_comm, mul_comm]
          exact Polynomial.degree_linear_le
        calc c s • (shift η (X s)).degree ≤ c s • (1 : WithBot ℕ) := nsmul_le_nsmul_right h1 _
          _ = _ := by simp
      · intro s _ hs
        have : η s = 0 := by simpa [T] using hs
        have hX : (X s : MvPolynomial L (GF L R)) ^ c s ≠ 0 := pow_ne_zero _ (X_ne_zero s)
        simp only [map_pow, shift, aeval_X, this, map_zero, mul_zero, add_zero]
        rw [← map_pow, Polynomial.degree_C hX]
    refine lt_of_le_of_lt hdeg ?_
    have : ∑ s ∈ T, c s < mult (gen N) univ η := by omega
    exact_mod_cast this

lemma supp_prod (N : L → Finset R) (Y : Finset R) : ∀ d ∈ (∏ e ∈ Y, lin (gen N e)).support,
    ∀ T : Finset L, ∑ s ∈ T, d s ≤ #(T.biUnion N ∩ Y) := by
  classical
  induction Y using Finset.induction with
  | empty =>
    intro d hd T
    rw [prod_empty] at hd
    have : d = 0 := by
      by_contra h
      rw [mem_support_iff, coeff_one] at hd
      simp [Ne.symm h] at hd
    simp [this]
  | insert e Y he ih =>
    intro d hd T
    rw [prod_insert he] at hd
    obtain ⟨d1, h1, d2, h2, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hd)
    have hh := ih d2 h2 T
    obtain ⟨s, hs, hd1⟩ : ∃ s, e ∈ N s ∧ d1 = Finsupp.single s 1 := by
      have h1 := Finset.mem_biUnion.1 (support_sum h1)
      obtain ⟨s, _, hs⟩ := h1
      refine ⟨s, ?_, ?_⟩
      · by_contra hn
        simp [gen, hn] at hs
      · rw [C_mul_X_eq_monomial] at hs
        simpa using support_monomial_subset hs
    subst hd1
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    by_cases hsT : s ∈ T
    · have e1 : ∑ x ∈ T, (Finsupp.single s 1 : L →₀ ℕ) x = 1 := by
        simp [Finsupp.single_apply, hsT]
      have e2 : T.biUnion N ∩ insert e Y = insert e (T.biUnion N ∩ Y) :=
        inter_insert_of_mem (mem_biUnion.2 ⟨s, hsT, hs⟩)
      rw [e1, e2, card_insert_of_notMem (by simp [he])]
      omega
    · have e1 : ∑ x ∈ T, (Finsupp.single s 1 : L →₀ ℕ) x = 0 := by
        simp [Finsupp.single_apply, hsT]
      rw [e1, zero_add]
      exact hh.trans (card_le_card (inter_subset_inter_left (subset_insert _ _)))

lemma PP_le (N : L → Finset R) (j : ℕ) :
    PP (gen N) univ j ≤ Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R))) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro f ⟨Y, -, hj, hs, rfl⟩
  have hs := (spans_gen_iff N _).1 hs
  have hhom : (∏ e ∈ Y, lin (gen N e)).IsHomogeneous j := by
    have := IsHomogeneous.prod Y (fun e => lin (gen N e)) (fun _ => 1) (fun e _ => lin_hom _)
    simpa [hj] using this
  rw [SetLike.mem_coe, MvPolynomial.as_sum (∏ e ∈ Y, lin (gen N e))]
  refine Submodule.sum_mem _ fun d hd => ?_
  have : monomial d (coeff d (∏ e ∈ Y, lin (gen N e))) =
      (coeff d (∏ e ∈ Y, lin (gen N e))) • mono (GF L R) (fun s => d s) := by
    rw [mono, smul_monomial, smul_eq_mul, mul_one]
    congr 1
    ext; rfl
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (mem_filter.2 ⟨(mem_CC _ _).2 fun T => ?_, ?_⟩))
  · have h1 := supp_prod N Y d hd T
    have h2 := hs T
    have h3 : #(T.biUnion N ∩ Y) + #(T.biUnion N ∩ (univ \ Y)) = #(T.biUnion N) := by
      rw [← card_union_of_disjoint, ← inter_union_distrib_left]
      · simp
      · exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
    omega
  · have := hhom (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp

/-- Key lemma, polynomial form, for every bipartite graph. -/
theorem key (N : L → Finset R) :
    genI (gen N) univ = (1 - Polynomial.X) ^ Fintype.card L * ∑ c ∈ CC N, Polynomial.X ^ (∑ s, c s) := by
  classical
  obtain ⟨H, h1, h2⟩ := core (univ : Finset R) (gen N)
  rw [h1]
  congr 1
  ext j
  obtain ⟨a, b, c⟩ := h2 j
  have hcard : ((∑ c ∈ CC N, (Polynomial.X : Polynomial ℤ) ^ (∑ s, c s)).coeff j) =
      #((CC N).filter fun c => ∑ s, c s = j) := by
    rw [Polynomial.finset_sum_coeff, card_filter]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Polynomial.coeff_X_pow]
    simp [eq_comm]
  rw [hcard]
  have hinj : Function.Injective (mono (GF L R) : (L → ℕ) → _) := by
    intro c c' h
    have := monomial_left_injective (one_ne_zero : (1 : GF L R) ≠ 0) h
    exact Finsupp.equivFunOnFinite.symm.injective this
  have hli : LinearIndependent (GF L R) (mono (GF L R) : (L → ℕ) → _) := by
    have := (basisMonomials L (GF L R)).linearIndependent.comp _ Finsupp.equivFunOnFinite.symm.injective
    convert this using 1
    ext1 c
    simp [mono]
  have hfin : Module.finrank (GF L R) (Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R)))) =
      #((CC N).filter fun c => ∑ s, c s = j) := by
    rw [← card_image_of_injective _ hinj]
    apply finrank_span_finset_eq_card
    have := hli.linearIndepOn_id
    exact this.mono (by intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx; exact ⟨y, rfl⟩)
  apply le_antisymm
  · refine a.trans ?_
    rw [← hfin]
    have : Module.Finite (GF L R) (Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R)))) :=
      Module.Finite.span_of_finite _ (Finset.finite_toSet _)
    exact_mod_cast Submodule.finrank_mono (PP_le N j)
  · refine le_trans ?_ c
    rw [← hfin]
    have : Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R)))
      ≤ KK (gen N) univ j := by
      refine Submodule.span_le.2 ?_
      intro f hf
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
      obtain ⟨hc, rfl⟩ := mem_filter.1 hc
      exact mono_mem_KK N c hc
    exact_mod_cast Submodule.finrank_mono this

/-- Key lemma evaluated: `∑_A v^|A| = ∑_c v^|c| (1+v)^(|R|-|L|-|c|)`. -/
theorem key_eval {F : Type*} [Field F] (N : L → Finset R) (v : F) (hv : 1 + v ≠ 0) :
    ∑ A : Finset R with (∀ T : Finset L, #T ≤ #(T.biUnion N ∩ (univ \ A))), v ^ #A =
      ∑ c ∈ CC N, v ^ (∑ s, c s) * (1 + v) ^ (Fintype.card R - Fintype.card L - ∑ s, c s) := by
  classical
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom F) (v / (1 + v))) (key N)
  have hz : 1 - v / (1 + v) = 1 / (1 + v) := by field_simp; ring
  have hg : genI (gen N) (univ : Finset R) = ∑ A : Finset R with (∀ T : Finset L, #T ≤ #(T.biUnion N ∩ (univ \ A))),
      Polynomial.X ^ #A * (1 - Polynomial.X) ^ (Fintype.card R - #A) := by
    unfold genI
    simp only [spans_gen_iff, powerset_univ, card_univ]
  rw [hg] at h
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_one, hz] at h
  have h' := congrArg (fun t => (1 + v) ^ Fintype.card R * t) h
  simp only [Finset.mul_sum] at h'
  convert h' using 1
  · refine Finset.sum_congr rfl fun A _ => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (card_le_univ A)
    rw [hk, Nat.add_sub_cancel_left, pow_add]
    field_simp
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hc := (mem_CC N c).1 hc univ
    rw [card_univ] at hc
    have h2 := card_le_univ ((univ : Finset L).biUnion N)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hc.trans h2)
    have : Fintype.card R - Fintype.card L - ∑ s, c s = k := by omega
    rw [this, hk, pow_add, pow_add]
    field_simp

end generic
end Swarm
