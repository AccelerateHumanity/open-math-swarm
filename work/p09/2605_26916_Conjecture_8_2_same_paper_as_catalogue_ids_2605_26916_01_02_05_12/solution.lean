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
      rw [Polynomial.X_mul]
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
  all_goals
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
        simp [genI, this]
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
            exact hj.ne ((isHomogeneous_of_isEmpty (σ := σ) (R := K) (f := f)).inj_right (mem_KK.1 hf).1 hne)
          have : (1 : Polynomial ℤ).coeff j = 0 := by rw [Polynomial.coeff_one]; simp [hj.ne']
          rw [h0, this]
          exact ⟨by positivity, inferInstance, by simp⟩
    · have : Nonempty σ := not_isEmpty_iff.1 hσ
      have hne : (1 : σ → K) ≠ 0 := one_ne_zero
      refine ⟨0, ?_, fun j => ?_⟩
      · have : ¬ Spans l ∅ := fun h => hne (h 1 (by simp))
        simp [genI, this]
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
    (hN : ∀ s : T, f s ∈ N s) (η : L → GF L R) (h : ∀ s : T, ∑ s' ∈ T, gen N (f s) s' * η s' = 0) :
    ∀ s ∈ T, η s = 0 := by
  classical
  let M0 : Matrix T T (MvPolynomial (L × R) ℚ) :=
    Matrix.of fun s s' => if f s ∈ N s' then X ((s' : L), f s) else 0
  let φ : MvPolynomial (L × R) ℚ →+* ℚ :=
    (MvPolynomial.aeval (fun p : L × R => if ∃ h : p.1 ∈ T, f ⟨p.1, h⟩ = p.2 then (1:ℚ) else 0)).toRingHom
  have h1 : φ.mapMatrix M0 = 1 := by
    ext s s'
    by_cases hs : s = s'
    · subst hs
      simp [φ, M0, hN, Matrix.map_apply]
    · have : ¬ f s' = f s := fun h => hs (hf h).symm
      simp [φ, M0, Matrix.map_apply, Matrix.one_apply, hs, apply_ite, this]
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
    simp only [M, M0, gen, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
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
    exact hη s hs (gen_matching N T f hf (fun s : T => (mem_inter.1 (hf2 s)).1) η
      (fun s : T => hz _ (mem_inter.1 (hf2 s)).2) s hs)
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
    exact gen_matching N univ f hf (fun s : (univ : Finset L) => (mem_inter.1 (hf2 s)).1) η
      (fun s : (univ : Finset L) => hη _ (mem_inter.1 (hf2 s)).2) s (mem_univ _)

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
  have : monomial d ((∏ e ∈ Y, lin (gen N e)).coeff d) =
      ((∏ e ∈ Y, lin (gen N e)).coeff d) • mono (GF L R) (fun s => d s) := by
    have hd' : Finsupp.equivFunOnFinite.symm (fun s => d s) = d := by ext; rfl
    rw [mono, smul_monomial, smul_eq_mul, mul_one, hd']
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
    rw [Polynomial.finsetSum_coeff, card_filter]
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
    clear a c
    rw [← hfin]
    have : Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R)))
      ≤ KK (gen N) univ j := by
      refine Submodule.span_le.2 ?_
      intro f hf
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
      obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
      rw [SetLike.mem_coe, ← hc2]
      exact mono_mem_KK N c hc1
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
    rw [hk, Nat.add_sub_cancel_left, pow_add, div_pow, div_pow, one_pow]
    field_simp
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hc := (mem_CC N c).1 hc univ
    rw [card_univ] at hc
    have h2 := card_le_univ ((univ : Finset L).biUnion N)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hc.trans h2)
    have : Fintype.card R - Fintype.card L - ∑ s, c s = k := by omega
    rw [this, hk, pow_add, pow_add, div_pow, div_pow, one_pow]
    field_simp

end generic

section statement
open Classical in
/-- The preorder polytope `Q_τ ⊆ ℝ^E` of a preorder `τ` on a finite set `E`: all `x` with `x_e ≥ 0` for `e ∈ E`
and `∑_{e ∈ I} x_e ≤ |I|` for every order ideal (lower set) `I` of `τ`. -/
def preorderPolytope (E : Type) [Fintype E] [Preorder E] : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ I : LowerSet E, ∑ e with e ∈ I, x e ≤ (#{e : E | e ∈ I} : ℝ)}

/-- The set `P_τ` of lattice points of `Q_τ`. -/
def LatticePoset (E : Type) [Fintype E] [Preorder E] : Type :=
  {a : E → ℤ // (fun e => (a e : ℝ)) ∈ preorderPolytope E}

/-- `P_τ` is ordered componentwise. -/
instance (E : Type) [Fintype E] [Preorder E] : PartialOrder (LatticePoset E) :=
  inferInstanceAs (PartialOrder {a : E → ℤ // (fun e => (a e : ℝ)) ∈ preorderPolytope E})

open Classical in
/-- The `M`-triangle `M_P(x, y) = ∑_{a ≤ b} μ_P(a, b) x^ρ(a) y^ρ(b)` of a finite graded poset `P`, where `μ_P` is the
Möbius function and `ρ` the rank function (`grade`: minimal elements have rank `0`, and the rank increases
by one along covering relations). The variables `x`, `y` are `X 0`, `X 1`. -/
noncomputable def mTriangle (P : Type) [PartialOrder P] [Fintype P] [GradeMinOrder ℕ P] :
    MvPolynomial (Fin 2) ℤ :=
  letI : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  ∑ p : P × P with p.1 ≤ p.2,
    C (IncidenceAlgebra.mu ℤ p.1 p.2) * X 0 ^ (grade ℕ p.1) * X 1 ^ (grade ℕ p.2)

/-- The field `ℚ(x, y)`, as the fraction field of `ℤ[x, y]`. -/
abbrev Rat2 : Type := FractionRing (MvPolynomial (Fin 2) ℤ)

/-- The variable `x` of `ℚ(x, y)`. -/
noncomputable def xx : Rat2 := algebraMap (MvPolynomial (Fin 2) ℤ) Rat2 (X 0)

/-- The variable `y` of `ℚ(x, y)`. -/
noncomputable def yy : Rat2 := algebraMap (MvPolynomial (Fin 2) ℤ) Rat2 (X 1)

/-- The transmutation `f((1 - y) / (1 - x y), 1 - x y)` of a polynomial `f(x, y)`, an element of `ℚ(x, y)`. -/
noncomputable def transmute (f : MvPolynomial (Fin 2) ℤ) : Rat2 :=
  aeval ![(1 - yy) / (1 - xx * yy), 1 - xx * yy] f

end statement

section comb
variable {E : Type u} [Fintype E] [DecidableEq E] [Preorder E]

/-- natural-number form of the inequalities -/
def Adm (b : E → ℕ) : Prop := ∀ I : Finset E, IsLowerSet (I : Set E) → ∑ e ∈ I, b e ≤ #I

open Classical in
/-- lattice points as a finite set -/
noncomputable def PF (E : Type u) [Fintype E] [DecidableEq E] [Preorder E] : Finset (E → ℕ) :=
  {b ∈ Fintype.piFinset fun _ => range (Fintype.card E + 1) | Adm b}

lemma mem_PF (b : E → ℕ) : b ∈ PF E ↔ Adm b := by
  simp only [PF, mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset, mem_range]
  intro h e
  have h1 := h univ (by simpa using isLowerSet_univ)
  have h2 := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ e)
  rw [card_univ] at h1
  omega

/-- support -/
def supp (b : E → ℕ) : Finset E := {e | b e ≠ 0}

/-- symmetric condition on pairs -/
def POK (S A : Finset E) : Prop := ∀ I : Finset E, IsLowerSet (I : Set E) → #(I ∩ S) + #(I ∩ A) ≤ #I

lemma POK_symm (S A : Finset E) : POK S A ↔ POK A S := by
  unfold POK; simp only [add_comm]

open Classical in
/-- principal ideals of elements of `S` -/
noncomputable def nb (S : Finset E) (s : S) : Finset E := {e | e ≤ s}

lemma nb_lower (S : Finset E) (T : Finset S) : IsLowerSet ((T.biUnion (nb S) : Finset E) : Set E) := by
  intro a b hba ha
  simp only [nb, coe_biUnion, Set.mem_iUnion, mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
  obtain ⟨s, hs, h⟩ := ha
  exact ⟨s, hs, hba.trans h⟩

lemma nb_self (S : Finset E) (T : Finset S) : T.map (Function.Embedding.subtype _) ⊆ T.biUnion (nb S) := by
  intro e he
  simp only [mem_map] at he
  obtain ⟨s, hs, rfl⟩ := he
  exact mem_biUnion.2 ⟨s, hs, by simp [nb]⟩

/-- the elements of `S` in `I` -/
def sub (S I : Finset E) : Finset S := {s | (s : E) ∈ I}

lemma sub_map (S I : Finset E) : (sub S I).map (Function.Embedding.subtype _) = I ∩ S := by
  ext e; simp [sub, and_comm]

lemma sub_nb (S I : Finset E) (hI : IsLowerSet (I : Set E)) : (sub S I).biUnion (nb S) ⊆ I := by
  intro e he
  simp only [sub, nb, mem_biUnion, mem_filter, mem_univ, true_and] at he
  obtain ⟨s, hs, h⟩ := he
  exact hI h hs

lemma POK_iff (S A : Finset E) :
    (∀ T : Finset S, #T ≤ #(T.biUnion (nb S) ∩ (univ \ A))) ↔ POK S A := by
  have hsplit : ∀ J : Finset E, #(J ∩ A) + #(J ∩ (univ \ A)) = #J := by
    intro J
    rw [← card_union_of_disjoint, ← inter_union_distrib_left]
    · simp
    · exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
  constructor
  · intro h I hI
    have h1 := h (sub S I)
    have h2 := card_le_card (inter_subset_inter_right (u := univ \ A) (sub_nb S I hI))
    have h3 := hsplit I
    rw [← card_map (Function.Embedding.subtype _), sub_map] at h1
    omega
  · intro h T
    have h1 := h _ (nb_lower S T)
    have h2 := hsplit (T.biUnion (nb S))
    have h3 : T.map (Function.Embedding.subtype _) ⊆ T.biUnion (nb S) ∩ S := by
      refine subset_inter (nb_self S T) ?_
      intro e he
      obtain ⟨s, _, rfl⟩ := mem_map.1 he
      exact s.2
    have h4 := card_le_card h3
    rw [card_map] at h4
    omega

/-- `b = c + 1` on `S` -/
def ext1 (S : Finset E) (c : S → ℕ) : E → ℕ := fun e => if h : e ∈ S then c ⟨e, h⟩ + 1 else 0

lemma sum_ext1 (S I : Finset E) (c : S → ℕ) :
    ∑ e ∈ I, ext1 S c e = ∑ s ∈ sub S I, c s + #(sub S I) := by
  have h1 : ∑ e ∈ I, ext1 S c e = ∑ e ∈ I ∩ S, ext1 S c e := by
    refine (Finset.sum_subset inter_subset_left ?_).symm
    intro e he h
    have : e ∉ S := fun h' => h (mem_inter.2 ⟨he, h'⟩)
    simp [ext1, this]
  rw [h1, ← sub_map, sum_map, card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [ext1]

lemma CC_iff (S : Finset E) (c : S → ℕ) : c ∈ CC (nb S) ↔ Adm (ext1 S c) := by
  rw [mem_CC]
  constructor
  · intro h I hI
    rw [sum_ext1]
    exact (h _).trans (card_le_card (sub_nb S I hI))
  · intro h T
    have h1 := h _ (nb_lower S T)
    rw [sum_ext1] at h1
    have h2 : T ⊆ sub S (T.biUnion (nb S)) := by
      intro s hs
      simp only [sub, mem_filter, mem_univ, true_and]
      exact nb_self S T (mem_map_of_mem _ hs)
    have h3 := card_le_card h2
    have h4 : ∑ s ∈ T, c s ≤ ∑ s ∈ sub S (T.biUnion (nb S)), c s :=
      Finset.sum_le_sum_of_subset h2
    omega

lemma supp_ext1 (S : Finset E) (c : S → ℕ) : supp (ext1 S c) = S := by
  ext e; by_cases h : e ∈ S <;> simp [supp, ext1, h]

lemma sum_univ_ext1 (S : Finset E) (c : S → ℕ) : ∑ e, ext1 S c e = ∑ s, c s + #S := by
  rw [sum_ext1]
  have : sub S univ = univ := by ext; simp [sub]
  rw [this, card_univ, Fintype.card_coe]

open Classical in
lemma slice {F : Type*} [Field F] (S : Finset E) (v : F) (hv : 1 + v ≠ 0) :
    ∑ A : Finset E with POK S A, v ^ #A =
      ∑ b ∈ PF E with supp b = S, v ^ (∑ e, b e - #S) * (1 + v) ^ (Fintype.card E - ∑ e, b e) := by
  have h := key_eval (nb S) v hv
  simp only [POK_iff] at h
  convert h using 1
  symm
  refine Finset.sum_bij (fun c _ => ext1 S c) ?_ ?_ ?_ ?_
  · intro c hc
    exact mem_filter.2 ⟨(mem_PF _).2 ((CC_iff S c).1 hc), supp_ext1 S c⟩
  · intro c _ c' _ h
    ext s
    have := congrFun h s
    simpa [ext1] using this
  · intro b hb
    obtain ⟨hb1, rfl⟩ := mem_filter.1 hb
    have he : ext1 (supp b) (fun s => b s - 1) = b := by
      ext e
      by_cases h : b e = 0
      · simp [ext1, supp, h]
      · simp [ext1, supp, h]; omega
    refine ⟨fun s => b s - 1, ?_, he⟩
    rw [CC_iff, he]; exact (mem_PF b).1 hb1
  · intro c _
    rw [sum_univ_ext1, Fintype.card_coe]
    congr 2 <;> omega

open Classical in
/-- the symmetric two-variable sum -/
noncomputable def TT (E : Type u) [Fintype E] [DecidableEq E] [Preorder E] {F : Type*} [Field F] (p q : F) : F :=
  ∑ S : Finset E, ∑ A : Finset E, if POK S A then p ^ #S * q ^ #A else 0

open Classical in
lemma TT_symm {F : Type*} [Field F] (p q : F) : TT E p q = TT E q p := by
  unfold TT
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun A _ => ?_
  rw [mul_comm]
  exact if_congr (POK_symm A S) rfl rfl

lemma TT_eq {F : Type*} [Field F] (p v : F) (hv : 1 + v ≠ 0) :
    TT E p v = ∑ b ∈ PF E, p ^ #(supp b) * (v ^ (∑ e, b e - #(supp b)) * (1 + v) ^ (Fintype.card E - ∑ e, b e)) := by
  classical
  rw [← Finset.sum_fiberwise (PF E) supp]
  unfold TT
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum, slice S v hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(mem_filter.1 hb).2]

lemma supp_le (b : E → ℕ) : #(supp b) ≤ ∑ e, b e := by
  rw [card_eq_sum_ones]
  refine (Finset.sum_le_sum (g := b) ?_).trans (Finset.sum_le_sum_of_subset (subset_univ _))
  intro e he
  have : b e ≠ 0 := by simpa [supp] using he
  omega

/-- the transmuted triangle in closed form -/
noncomputable def QQ (E : Type u) [Fintype E] [DecidableEq E] [Preorder E] {F : Type*} [CommRing F] (x y : F) : F :=
  ∑ b ∈ PF E, (1 - y) ^ (∑ e, b e - #(supp b)) * (y * (x - 1)) ^ #(supp b)

theorem QQ_dual {F : Type*} [Field F] (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y) ^ Fintype.card E * QQ E (1 / x) (1 / y) = QQ E y x := by
  have h1 : (x * y) ^ Fintype.card E * QQ E (1 / x) (1 / y) = x ^ Fintype.card E * TT E ((1 - x) / x) (y - 1) := by
    rw [TT_eq _ _ (by simpa using hy)]
    unfold QQ
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb := (mem_PF b).1 hb univ (by simpa using isLowerSet_univ)
    rw [card_univ] at hb
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (supp_le b)
    have e1 : 1 - 1 / y = (y - 1) / y := by field_simp
    have e2 : 1 / y * (1 / x - 1) = ((1 - x) / x) / y := by field_simp
    have e3 : 1 + (y - 1) = y := by ring
    rw [hk, Nat.add_sub_cancel_left, hm, Nat.add_sub_cancel_left, e1, e2, e3, div_pow _ y, div_pow _ y, mul_pow,
      pow_add y, pow_add y]
    field_simp
  have h2 : QQ E y x = x ^ Fintype.card E * TT E (y - 1) ((1 - x) / x) := by
    have e3 : 1 + (1 - x) / x = 1 / x := by field_simp; ring
    rw [TT_eq _ _ (by rw [e3]; exact one_div_ne_zero hx)]
    unfold QQ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb := (mem_PF b).1 hb univ (by simpa using isLowerSet_univ)
    rw [card_univ] at hb
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (supp_le b)
    rw [e3, hk, Nat.add_sub_cancel_left, hm, Nat.add_sub_cancel_left, div_pow, div_pow, one_pow, mul_pow,
      pow_add x, pow_add x]
    field_simp
  rw [h1, h2, TT_symm]

end comb

section poset
variable {E : Type} [Fintype E] [Preorder E]

lemma mem_poly_iff [DecidableEq E] (a : E → ℤ) :
    (fun e => (a e : ℝ)) ∈ preorderPolytope E ↔ (∀ e, 0 ≤ a e) ∧ Adm (fun e => (a e).toNat) := by
  classical
  unfold preorderPolytope Adm
  simp only [Set.mem_ofPred_eq, Int.cast_nonneg_iff]
  refine and_congr_right fun h0 => ?_
  have hc : ∀ I : Finset E, ((∑ e ∈ I, (a e).toNat : ℕ) : ℝ) = ∑ e ∈ I, (a e : ℝ) := by
    intro I
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    exact_mod_cast Int.toNat_of_nonneg (h0 e)
  constructor
  · intro h I hI
    have := h ⟨(I : Set E), hI⟩
    have hf : (univ.filter fun e : E => e ∈ (⟨(I : Set E), hI⟩ : LowerSet E)) = I := by
      ext e; simp [← SetLike.mem_coe]
    rw [hf, ← hc] at this
    exact_mod_cast this
  · intro h I
    have := h (univ.filter fun e => e ∈ I) (by
      intro x y hxy hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact I.lower hxy hx)
    rw [← hc]
    exact_mod_cast this

/-- coordinates as natural numbers -/
def nat (a : LatticePoset E) : E → ℕ := fun e => (a.1 e).toNat

lemma nonneg (a : LatticePoset E) (e : E) : 0 ≤ a.1 e := by
  classical exact ((mem_poly_iff a.1).1 a.2).1 e

lemma nat_cast (a : LatticePoset E) (e : E) : ((nat a e : ℕ) : ℤ) = a.1 e := Int.toNat_of_nonneg (nonneg a e)

lemma le_iff_nat (a b : LatticePoset E) : a ≤ b ↔ ∀ e, nat a e ≤ nat b e := by
  have : a ≤ b ↔ ∀ e, a.1 e ≤ b.1 e := Iff.rfl
  rw [this]
  refine forall_congr' fun e => ?_
  rw [← nat_cast a, ← nat_cast b]; exact_mod_cast Iff.rfl

lemma nat_inj : Function.Injective (nat : LatticePoset E → E → ℕ) := by
  intro a b h
  apply Subtype.ext
  ext e
  rw [← nat_cast a, ← nat_cast b, h]

/-- lattice point from natural coordinates -/
def ofNat [DecidableEq E] (b : E → ℕ) (hb : Adm b) : LatticePoset E :=
  ⟨fun e => b e, (mem_poly_iff _).2 ⟨fun e => by positivity, by simpa using hb⟩⟩

lemma nat_ofNat [DecidableEq E] (b : E → ℕ) (hb : Adm b) : nat (ofNat b hb) = b := by
  ext e; simp [nat, ofNat]

lemma nat_adm [DecidableEq E] (a : LatticePoset E) : Adm (nat a) := ((mem_poly_iff a.1).1 a.2).2

lemma adm_mono {b c : E → ℕ} (hc : Adm c) (h : ∀ e, b e ≤ c e) : Adm b :=
  fun I hI => (Finset.sum_le_sum fun e _ => h e).trans (hc I hI)

/-- `P_τ` is finite. -/
noncomputable instance : Fintype (LatticePoset E) := by
  classical
  exact Fintype.ofInjective (fun a : LatticePoset E => (⟨nat a, (mem_PF _).2 (nat_adm a)⟩ : PF E))
    (fun a b h => nat_inj (congrArg Subtype.val h))

/-- `P_τ` is graded, and the rank of a lattice point is the sum of its coordinates. -/
instance : GradeMinOrder ℕ (LatticePoset E) where
  grade a := ∑ e, (a.1 e).toNat
  grade_strictMono := by
    intro a b hab
    obtain ⟨h1, h2⟩ := lt_iff_le_not_ge.1 hab
    rw [le_iff_nat] at h1 h2
    push Not at h2
    obtain ⟨e, he⟩ := h2
    exact Finset.sum_lt_sum (fun e _ => h1 e) ⟨e, mem_univ _, he⟩
  covBy_grade := by
    classical
    intro a b hab
    obtain ⟨h1, h2⟩ := lt_iff_le_not_ge.1 hab.1
    rw [le_iff_nat] at h1 h2
    push Not at h2
    obtain ⟨e, he⟩ := h2
    have hle : ∀ x, (nat a + Pi.single e 1 : E → ℕ) x ≤ nat b x := by
      intro x
      by_cases hx : x = e
      · subst hx; simpa using he
      · simpa [hx] using h1 x
    let c := ofNat _ (adm_mono (nat_adm b) hle)
    have hc : nat c = nat a + Pi.single e 1 := nat_ofNat _ _
    have hac : a < c := by
      rw [lt_iff_le_not_ge, le_iff_nat, le_iff_nat, hc]
      refine ⟨fun x => by simp, fun h => ?_⟩
      have := h e
      simp at this
    have hcb : c ≤ b := by rw [le_iff_nat, hc]; exact hle
    have hcb' : c = b := by
      rcases hcb.eq_or_lt with h | h
      · exact h
      · exact absurd h (hab.2 hac)
    have : ∑ e, nat b e = ∑ e, nat a e + 1 := by
      rw [← hcb', hc]; simp [Finset.sum_add_distrib]
    change ∑ e, nat a e ⋖ ∑ e, nat b e
    rw [this]
    exact Order.covBy_add_one _
  isMin_grade := by
    classical
    intro a ha
    have h0 : Adm (fun _ : E => 0) := fun I _ => by simp
    have : ofNat _ h0 ≤ a := by rw [le_iff_nat, nat_ofNat]; intro e; exact Nat.zero_le _
    have h1 := (le_iff_nat _ _).1 (ha this)
    rw [nat_ofNat] at h1
    have : ∑ e, nat a e = 0 := Finset.sum_eq_zero fun e _ => Nat.le_zero.1 (h1 e)
    change IsMin (∑ e, nat a e)
    rw [this]; exact isMin_bot

lemma grade_eq (a : LatticePoset E) : grade ℕ a = ∑ e, nat a e := rfl

/-- one-variable factor -/
def tf {F : Type*} [CommRing F] (w : F) (k : ℕ) : F := if k = 0 then 1 else w ^ (k - 1) * (w - 1)

lemma sum_tf {F : Type*} [CommRing F] (w : F) (m : ℕ) : ∑ k ∈ range (m + 1), tf w k = w ^ m := by
  induction m with
  | zero => simp [tf]
  | succ m ih => rw [Finset.sum_range_succ, ih]; simp [tf]; ring

lemma prod_tf [DecidableEq E] {F : Type*} [CommRing F] (w : F) (b : E → ℕ) :
    ∏ e, tf w (b e) = w ^ (∑ e, b e - #(supp b)) * (w - 1) ^ #(supp b) := by
  have h1 : ∏ e, tf w (b e) = ∏ e ∈ supp b, (w ^ (b e - 1) * (w - 1)) := by
    unfold supp tf
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases h : b e = 0 <;> simp [h]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  congr 2
  have h2 : ∑ e, b e = ∑ e ∈ supp b, b e := by
    refine (Finset.sum_subset (subset_univ _) ?_).symm
    intro e _ he
    simpa [supp] using he
  have h3 : ∑ e ∈ supp b, b e = ∑ e ∈ supp b, (b e - 1) + #(supp b) := by
    rw [card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have : b e ≠ 0 := by simpa [supp] using he
    omega
  omega

lemma mobius {P F : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
    [DecidableLE P] [CommRing F] (f g : P → F) (h : ∀ c, ∑ b with b ≤ c, g b = f c) (b : P) :
    ∑ a with a ≤ b, (IncidenceAlgebra.mu ℤ a b : F) * f a = g b := by
  have h1 : ∀ c, (∑ a ∈ Icc c b, (IncidenceAlgebra.mu ℤ a b : F)) = if c = b then 1 else 0 := by
    intro c
    have := congrArg (Int.cast : ℤ → F) (IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) c b)
    push_cast at this
    exact this
  calc ∑ a with a ≤ b, (IncidenceAlgebra.mu ℤ a b : F) * f a
      = ∑ a, ∑ c, if c ≤ a ∧ a ≤ b then (IncidenceAlgebra.mu ℤ a b : F) * g c else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with hab
        · rw [← h, Finset.mul_sum, Finset.sum_filter]
          simp [hab]
        · simp [hab]
    _ = ∑ c, ∑ a, if c ≤ a ∧ a ≤ b then (IncidenceAlgebra.mu ℤ a b : F) * g c else 0 := Finset.sum_comm
    _ = ∑ c, (if c = b then 1 else 0) * g c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← h1, Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp
    _ = g b := by simp

lemma sum_below {F : Type*} [CommRing F] [DecidableLE (LatticePoset E)] (w : F) (c : LatticePoset E) :
    ∑ b with b ≤ c, ∏ e, tf w (nat b e) = w ^ (grade ℕ c) := by
  classical
  rw [grade_eq, ← Finset.prod_pow_eq_pow_sum]
  simp only [← sum_tf]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun b _ => nat b) ?_ ?_ ?_ ?_
  · intro b hb
    have := (le_iff_nat _ _).1 (mem_filter.1 hb).2
    exact Fintype.mem_piFinset.2 fun e => mem_range.2 (Nat.lt_succ_of_le (this e))
  · intro a _ b _ h; exact nat_inj h
  · intro b hb
    have hb : ∀ e, b e ≤ nat c e := fun e => Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hb e))
    refine ⟨ofNat b (adm_mono (nat_adm c) hb), ?_, nat_ofNat _ _⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [le_iff_nat, nat_ofNat]; exact hb
  · intro b _; rfl

lemma eval_mTriangle [DecidableEq E] {F : Type*} [Field F] [Algebra ℤ F] (w z : F) :
    aeval ![w, z] (mTriangle (LatticePoset E)) =
      ∑ b ∈ PF E, (w ^ (∑ e, b e - #(supp b)) * (w - 1) ^ #(supp b)) * z ^ (∑ e, b e) := by
  classical
  let _ : LocallyFiniteOrder (LatticePoset E) := Fintype.toLocallyFiniteOrder
  have h1 : aeval ![w, z] (mTriangle (LatticePoset E)) =
      ∑ b : LatticePoset E, (∑ a with a ≤ b, (IncidenceAlgebra.mu ℤ a b : F) * w ^ grade ℕ a) * z ^ grade ℕ b := by
    unfold mTriangle
    rw [map_sum, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    split_ifs
    · simp
    · rfl
  rw [h1]
  refine Finset.sum_bij (fun b _ => nat b) ?_ ?_ ?_ ?_
  · intro b _; exact (mem_PF _).2 (nat_adm b)
  · intro a _ b _ h; exact nat_inj h
  · intro b hb; exact ⟨ofNat b ((mem_PF b).1 hb), mem_univ _, nat_ofNat _ _⟩
  · intro b _
    rw [mobius _ _ (sum_below w) b, prod_tf, grade_eq]

end poset

/-- **Conjecture 8.2** of C. A. Athanasiadis and F. Chapoton, *Polytopes and posets associated to preorders*,
arXiv:2605.26916. For every preorder `τ` on a finite set `E` of size `n`, the transmuted `M`-triangle `Mbar` of the
poset `P_τ` of lattice points of the preorder polytope `Q_τ` (which is a polynomial in `x` and `y`) satisfies
`(x y)^n Mbar(1/x, 1/y) = Mbar(y, x)`. -/
def Statement : Prop :=
  ∀ (E : Type) [Fintype E] [Preorder E],
    ∃ Mbar : MvPolynomial (Fin 2) ℤ,
      algebraMap (MvPolynomial (Fin 2) ℤ) Rat2 Mbar = transmute (mTriangle (LatticePoset E)) ∧
      (xx * yy) ^ Fintype.card E * aeval ![1 / xx, 1 / yy] Mbar = aeval ![yy, xx] Mbar

theorem solution : Statement := by
  classical
  intro E _ _
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) Rat2
  have hx : xx ≠ 0 := fun h => X_ne_zero (R := ℤ) (0 : Fin 2) (hinj (by rw [map_zero]; exact h))
  have hy : yy ≠ 0 := fun h => X_ne_zero (R := ℤ) (1 : Fin 2) (hinj (by rw [map_zero]; exact h))
  have hxy : 1 - xx * yy ≠ 0 := by
    intro h
    have h1 : (1 - X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = 0 := by
      apply hinj
      rw [map_zero, map_sub, map_one, map_mul]; exact h
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h1
    simp at this
  have hev : ∀ p q : Rat2, aeval ![p, q] (QQ E (X 0) (X 1) : MvPolynomial (Fin 2) ℤ) = QQ E p q := by
    intro p q; simp [QQ]
  refine ⟨QQ E (X 0) (X 1), ?_, ?_⟩
  · have h1 : algebraMap (MvPolynomial (Fin 2) ℤ) Rat2 (QQ E (X 0) (X 1)) = QQ E xx yy := by
      simp [QQ, xx, yy]
    rw [h1, transmute, eval_mTriangle]
    unfold QQ
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (supp_le b)
    obtain ⟨d, hd⟩ : ∃ d, d = 1 - xx * yy := ⟨_, rfl⟩
    rw [← hd] at hxy ⊢
    have e1 : yy * (xx - 1) = ((1 - yy) / d - 1) * d := by
      rw [sub_mul, div_mul_cancel₀ _ hxy, hd]; ring
    rw [hm, Nat.add_sub_cancel_left, e1, mul_pow, pow_add, div_pow]
    field_simp
  · rw [hev, hev]
    exact QQ_dual xx yy hx hy

end Swarm
