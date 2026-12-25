/-! ### Part 5: minors -/

section adj
variable {R : Type*} [CommRing R] [IsDomain R] {n : Type*} [Fintype n] [DecidableEq n]

lemma adj_row (M : Matrix n n R) (v : n → R) (hv : v ≠ 0) (h : M *ᵥ v = 0) (i i' j : n) :
    M.adjugate i j * v i' = M.adjugate i' j * v i := by
  have h0 : (M.updateRow j (v i' • Pi.single i 1 + (-v i) • Pi.single i' 1)).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    ext a
    by_cases ha : a = j
    · subst ha
      simp only [mulVec, updateRow_self, add_dotProduct, smul_dotProduct, single_dotProduct,
        smul_eq_mul, Pi.zero_apply]
      ring
    · have := congrFun h a
      simpa [mulVec, updateRow_ne ha] using this
  rw [det_updateRow_add, det_updateRow_smul, det_updateRow_smul, ← adjugate_apply,
    ← adjugate_apply] at h0
  linear_combination h0

lemma adj_rel (M : Matrix n n R) (v : n → R) (hv : v ≠ 0) (h1 : M *ᵥ 1 = 0) (h2 : v ᵥ* M = 0)
    (i i' j j' : n) : M.adjugate i j * v j' = M.adjugate i' j' * v j := by
  haveI : Nonempty n := ⟨i⟩
  have a1 := adj_row M 1 one_ne_zero h1 i i' j
  have a2 := adj_row Mᵀ v hv (by rwa [mulVec_transpose]) j j' i'
  rw [← adjugate_transpose, transpose_apply, transpose_apply] at a2
  simp only [Pi.one_apply, mul_one] at a1
  rw [a1, a2]
end adj

section fix
variable {R : Type*} [CommRing R]

lemma gen_mulVec {p : ℕ} (t s : R) (i : ℕ) (pos : Bool) (hi : i + 1 < p) :
    burauGen p t s i pos *ᵥ 1 = 1 := by
  ext a
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  have hI : i < p := by omega
  have key : ∀ b : Fin p, burauGen p t s i pos a b =
      if a.val = i then (if (⟨i, hI⟩ : Fin p) = b then (if pos then 1 - t else 0) else 0) +
        (if (⟨i + 1, hi⟩ : Fin p) = b then (if pos then t else 1) else 0)
      else if a.val = i + 1 then (if (⟨i, hI⟩ : Fin p) = b then (if pos then 1 else s) else 0) +
        (if (⟨i + 1, hi⟩ : Fin p) = b then (if pos then 0 else 1 - s) else 0)
      else if a = b then 1 else 0 := by
    intro b
    simp only [burauGen, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simp only [key]
  by_cases h1 : a.val = i
  · simp only [h1, ite_true, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    cases pos <;> simp
  · by_cases h2 : a.val = i + 1
    · simp only [h1, h2, ite_true, ite_false, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ]
      cases pos <;> simp
    · simp [h1, h2]

lemma gen_vecMul {p : ℕ} (t s : R) (hts : t * s = 1) (i : ℕ) (pos : Bool) (hi : i + 1 < p) :
    (fun a : Fin p => t ^ a.val) ᵥ* burauGen p t s i pos = fun a : Fin p => t ^ a.val := by
  ext b
  simp only [vecMul, dotProduct]
  have hI : i < p := by omega
  have key : ∀ a : Fin p, t ^ a.val * burauGen p t s i pos a b =
      if b.val = i then (if (⟨i, hI⟩ : Fin p) = a then t ^ i * (if pos then 1 - t else 0) else 0) +
        (if (⟨i + 1, hi⟩ : Fin p) = a then t ^ (i + 1) * (if pos then 1 else s) else 0)
      else if b.val = i + 1 then
        (if (⟨i, hI⟩ : Fin p) = a then t ^ i * (if pos then t else 1) else 0) +
        (if (⟨i + 1, hi⟩ : Fin p) = a then t ^ (i + 1) * (if pos then 0 else 1 - s) else 0)
      else if b = a then t ^ b.val else 0 := by
    intro a
    simp only [burauGen, Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
  simp only [key]
  by_cases h1 : b.val = i
  · simp only [h1, ite_true, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    cases pos
    · simp only [Bool.false_eq_true, ite_false]; linear_combination t ^ i * hts
    · simp only [ite_true]; ring
  · by_cases h2 : b.val = i + 1
    · simp only [h2, Nat.succ_ne_self, ite_true, ite_false, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ]
      cases pos
      · simp only [Bool.false_eq_true, ite_false]; linear_combination (-t ^ i) * hts
      · simp only [ite_true]; ring
    · simp [h1, h2]

lemma burau_mulVec {p : ℕ} (t s : R) (w : List (ℕ × Bool)) (hw : ∀ l ∈ w, l.1 + 1 < p) :
    burau p t s w *ᵥ 1 = 1 := by
  induction w with
  | nil => simp [burau]
  | cons l w ih =>
    have h1 := ih fun l hl => hw l (List.mem_cons_of_mem _ hl)
    have h2 := gen_mulVec t s l.1 l.2 (hw l List.mem_cons_self)
    simp only [burau, List.map_cons, List.prod_cons] at h1 ⊢
    rw [← mulVec_mulVec, h1, h2]

lemma burau_vecMul {p : ℕ} (t s : R) (hts : t * s = 1) (w : List (ℕ × Bool))
    (hw : ∀ l ∈ w, l.1 + 1 < p) :
    (fun a : Fin p => t ^ a.val) ᵥ* burau p t s w = fun a : Fin p => t ^ a.val := by
  induction w with
  | nil => simp [burau]
  | cons l w ih =>
    have h1 := ih fun l hl => hw l (List.mem_cons_of_mem _ hl)
    have h2 := gen_vecMul t s hts l.1 l.2 (hw l List.mem_cons_self)
    simp only [burau, List.map_cons, List.prod_cons] at h1 ⊢
    rw [← vecMul_vecMul, h2, h1]

lemma burau_map {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (t s : R) (w : List (ℕ × Bool)) :
    f.mapMatrix (burau p t s w) = burau p (f t) (f s) w := by
  rw [burau, map_list_prod, burau, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  ext a b
  simp only [Function.comp, RingHom.mapMatrix_apply, Matrix.map_apply, burauGen]
  split_ifs <;> simp

lemma burau_turksHead (p q : ℕ) (t s : R) :
    burau p t s (turksHeadWord p q) = burau p t s (alternatingWord p) ^ q := by
  simp [burau, turksHeadWord, List.map_flatten, List.prod_flatten]

lemma mem_alt {p : ℕ} {l : ℕ × Bool} (h : l ∈ alternatingWord p) : l.1 + 1 < p := by
  simp only [alternatingWord, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp only; omega

lemma mem_th {p q : ℕ} {l : ℕ × Bool} (h : l ∈ turksHeadWord p q) : l.1 + 1 < p := by
  simp only [turksHeadWord, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨w, ⟨-, rfl⟩, h⟩ := h
  exact mem_alt h
end fix

lemma burau_alt {K : Type*} [Field K] (t s : K) (m : ℕ) :
    burau (m + 1) t s (alternatingWord (m + 1)) = Cm t s m := by
  simp [burau, alternatingWord, Cm, List.map_map, Function.comp_def]

lemma det_aeval_prod {ι : Type*} (I : Finset ι) (f : ι → ℂ[X]) {n : Type*} [Fintype n]
    [DecidableEq n] (B : Matrix n n ℂ) :
    (aeval B (∏ i ∈ I, f i)).det = ∏ i ∈ I, (aeval B (f i)).det := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, det_mul, ih]

/-- `q` times the minor of `1 - C^q` is `det (1 + C + ⋯ + C^{q-1})` times the minor of `1 - C`. -/
lemma minor_pow (t : ℂ) (ht : t ≠ 0) (m q : ℕ) :
    (q : ℂ) * (1 - Cm t t⁻¹ m ^ q).adjugate (Fin.last m) (Fin.last m) =
      (∑ i ∈ Finset.range q, Cm t t⁻¹ m ^ i).det * Hn t t⁻¹ 1 m := by
  set B := Cm t t⁻¹ m with hB
  set S := ∑ i ∈ Finset.range q, B ^ i with hS
  have hB1 : B *ᵥ 1 = 1 := by
    rw [hB, ← burau_alt]; exact burau_mulVec _ _ _ fun l hl => mem_alt hl
  have hB2 : (fun a : Fin (m + 1) => t ^ a.val) ᵥ* B = fun a => t ^ a.val := by
    rw [hB, ← burau_alt]
    exact burau_vecMul _ _ (mul_inv_cancel₀ ht) _ fun l hl => mem_alt hl
  have hpow : ∀ i, B ^ i *ᵥ 1 = 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mulVec_mulVec, hB1, ih]
  have hS1 : S *ᵥ 1 = (q : ℂ) • 1 := by
    rw [hS, sum_mulVec, Finset.sum_congr rfl fun i _ => hpow i]
    ext a; simp
  have hc : ∀ i, (1 - B).adjugate i (Fin.last m) = Hn t t⁻¹ 1 m := by
    have h1 : (1 - B) *ᵥ 1 = 0 := by rw [sub_mulVec, hB1, one_mulVec, sub_self]
    have h2 : (fun a : Fin (m + 1) => t ^ a.val) ᵥ* (1 - B) = 0 := by
      rw [vecMul_sub, hB2, vecMul_one, sub_self]
    have hv : (fun a : Fin (m + 1) => t ^ a.val) ≠ 0 := fun h => by
      have := congrFun h 0; simp at this
    intro i
    have h3 := adj_rel (1 - B) _ hv h1 h2 i (Fin.last m) (Fin.last m) (Fin.last m)
    rw [mul_right_cancel₀ (pow_ne_zero _ ht) h3, Hn, Dn, one_smul, ← hB,
      ← transpose_apply (adjugate _), adjugate_transpose, adjugate_apply, updateRow_transpose,
      det_transpose]
  have hM : 1 - B ^ q = (1 - B) * S := (mul_neg_geom_sum B q).symm
  have h4 : (q : ℂ) • (S.adjugate *ᵥ 1) = S.det • 1 := by
    rw [← mulVec_smul, ← hS1, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h5 := congrFun h4 (Fin.last m)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, mulVec, dotProduct] at h5
  rw [hM, adjugate_mul_distrib, Matrix.mul_apply, Finset.sum_congr rfl fun i _ => by rw [hc i],
    ← Finset.sum_mul, ← mul_assoc, h5]

lemma minor_eval (k δ q : ℕ) (hk : 1 ≤ k) (hδ : δ = 0 ∨ δ = 1) :
    ∃ (D : ℝ[X]) (ε : ℤ) (e E : ℕ), (ε = 1 ∨ ε = -1) ∧ Peaked ((2 * k + δ) * q) D ∧
      ∀ t : ℂ, t ≠ 0 →
        (1 - Cm t t⁻¹ (2 * k + δ) ^ (q + 1)).adjugate (Fin.last _) (Fin.last _) * t ^ e =
          ε * t ^ E * aeval (-t) D := by
  obtain ⟨r, hr, hfac⟩ := pr_factor (1 - δ) (by rcases hδ with rfl | rfl <;> simp) k
  refine ⟨(∏ j ∈ Finset.range k, A (r j) (q + 1)) *
      (if δ = 0 then 1 else ∑ i ∈ Finset.range (q + 1), X ^ i),
    (-1) ^ ((2 * k + δ + 1) * q + q + q * k + δ * q), k * q, k + δ, neg_one_pow_eq_or ℤ _, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 := prod_peaked q k r hr
    rcases hδ with rfl | rfl
    · simpa [show 2 * (k + 1) * q = 2 * q * (k + 1) by ring] using h1
    · have := h1.mul (geom_weak q) (by nlinarith)
      rw [ite_eq_right one_ne_zero]
      rwa [show (2 * (k + 1) + 1) * q = 2 * q * (k + 1) + q by ring]
  intro t ht
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((q + 1 : ℕ) : ℂ)) with hζ
  have hp : IsPrimitiveRoot ζ (q + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  set B := Cm t t⁻¹ (2 * k + δ) with hB
  -- determinant of a single factor
  have hdet : ∀ x : ℂ, x ≠ 0 → (B - x • 1).det * t ^ k = (-1) ^ (2 * k + δ + 1) * ((x - 1) *
      x ^ k * (if δ = 0 then 1 else x + t) *
        ∏ j ∈ Finset.range k, ((-t) ^ 2 + (r j - x - x⁻¹) * (-t) + 1)) := by
    intro x hx
    have h1 : (B - x • 1).det = (-1) ^ (2 * k + δ + 1) *
        (x • (1 : Matrix (Fin (2 * k + δ + 1)) (Fin (2 * k + δ + 1)) ℂ) - B).det := by
      rw [← neg_sub, det_neg, Fintype.card_fin]
    have h2 := (char_rec t t⁻¹ x x⁻¹ (mul_inv_cancel₀ ht) (mul_inv_cancel₀ hx) (1 - δ)
      (fun n => aeval (x + x⁻¹ + t + t⁻¹ - 2) (pr (1 - δ) n)) (by simp [pr]) (by simp [pr])
      (fun n => by simp [pr]) δ (if δ = 0 then 1 else x + t)
      (by rcases hδ with rfl | rfl <;> simp) k).1
    rw [h1, char_eq, h2, hfac, map_prod]
    have h3 : t ^ k = ∏ _j ∈ Finset.range k, t := by simp
    have h4 : (∏ j ∈ Finset.range k, aeval (x + x⁻¹ + t + t⁻¹ - 2) (X - C (r j - 2))) * t ^ k =
        ∏ j ∈ Finset.range k, ((-t) ^ 2 + (r j - x - x⁻¹) * (-t) + 1) := by
      rw [h3, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, Complex.ofReal_sub,
        Complex.ofReal_ofNat]
      have := mul_inv_cancel₀ ht
      linear_combination this
    rw [← h4]; ring
  -- the three products over roots of unity
  have p1 : ∏ i ∈ Finset.range q, (ζ ^ (i + 1) - 1) = (-1) ^ q * ((q + 1 : ℕ) : ℂ) := by
    have h := geom_eval hp 1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    rw [h, ← Finset.card_range q, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have p2 : ∏ i ∈ Finset.range q, ζ ^ (i + 1) = (-1) ^ q := by
    have h := geom_eval hp 0
    rw [Finset.sum_range_succ'] at h
    simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      pow_zero, zero_add, zero_sub, Finset.prod_neg, Finset.card_range] at h
    have h2 : ((-1 : ℂ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℂ) ^ q * (-h) - (∏ i ∈ Finset.range q, ζ ^ (i + 1)) * h2
  have p3 : ∏ i ∈ Finset.range q, (ζ ^ (i + 1) + t) =
      (-1) ^ q * ∑ i ∈ Finset.range (q + 1), (-t) ^ i := by
    rw [geom_eval hp (-t), ← Finset.card_range q, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have hS : (∑ i ∈ Finset.range (q + 1), B ^ i).det =
      ∏ i ∈ Finset.range q, (B - ζ ^ (i + 1) • 1).det := by
    have h := congrArg (fun P => (aeval B P).det) (geom_prod hp)
    simp only [det_aeval_prod] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  have hz : ∀ i, ζ ^ (i + 1) ≠ 0 := fun i => pow_ne_zero _ (hp.ne_zero (by omega))
  have hS2 : (∑ i ∈ Finset.range (q + 1), B ^ i).det * t ^ (k * q) =
      (-1) ^ ((2 * k + δ + 1) * q) * (((-1) ^ q * ((q + 1 : ℕ) : ℂ)) * ((-1) ^ q) ^ k *
        (∏ i ∈ Finset.range q, (if δ = 0 then 1 else ζ ^ (i + 1) + t)) *
        ∏ j ∈ Finset.range k, aeval (-t) (A (r j) (q + 1))) := by
    have e1 : t ^ (k * q) = ∏ _i ∈ Finset.range q, t ^ k := by simp [pow_mul]
    have e2 : (-1 : ℂ) ^ ((2 * k + δ + 1) * q) =
        ∏ _i ∈ Finset.range q, (-1) ^ (2 * k + δ + 1) := by simp [pow_mul]
    rw [hS, e1, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => hdet _ (hz i),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, p1, Finset.prod_pow, p2, Finset.prod_comm, ← e2]
    congr 2
    exact Finset.prod_congr rfl fun j _ => (A_prod (r j) hp (-t) (neg_ne_zero.2 ht)).symm
  have hH : Hn t t⁻¹ 1 (2 * k + δ) = t ^ (k + δ) := by
    obtain ⟨a1, a2⟩ := HG_one t t⁻¹ k
    rcases hδ with rfl | rfl
    · simpa using a1
    · rw [(HG_two t t⁻¹ 1 k).1.1, a1, a2]; ring
  have hfin := minor_pow t ht (2 * k + δ) (q + 1)
  rw [← hB, hH] at hfin
  have hq : ((q + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  refine mul_left_cancel₀ hq ?_
  rw [← mul_assoc, hfin, mul_right_comm, hS2]
  have hδ' : (∏ i ∈ Finset.range q, (if δ = 0 then 1 else ζ ^ (i + 1) + t)) =
      (-1) ^ (δ * q) * aeval (-t) (if δ = 0 then (1 : ℝ[X])
        else ∑ i ∈ Finset.range (q + 1), X ^ i) := by
    rcases hδ with rfl | rfl
    · simp
    · simp only [one_ne_zero, ite_false, one_mul]
      rw [p3]; simp
  rw [hδ', map_mul, map_prod]
  push_cast
  rw [pow_add _ _ (δ * q), pow_add _ _ (q * k), pow_add _ _ q, pow_mul _ q k]
  ring

/-! ### Part 6: back to the Laurent polynomial ring -/

open LaurentPolynomial in
lemma alexander (k δ q : ℕ) (hk : 1 ≤ k) (hδ : δ = 0 ∨ δ = 1) :
    ∃ (D : ℝ[X]) (α : ℕ → ℤ), Peaked ((2 * k + δ) * q) D ∧ (∀ i, (α i : ℝ) = D.coeff i) ∧
      IsAlexanderPolynomial (2 * k + δ + 1) (turksHeadWord (2 * k + δ + 1) (q + 1))
        (∑ i ∈ Finset.range ((2 * k + δ) * q + 1),
          LaurentPolynomial.C (α i) * (-LaurentPolynomial.T 1) ^ i) := by
  obtain ⟨D, ε, e, E, hε, hD, hev⟩ := minor_eval k δ q hk hδ
  set m := 2 * k + δ with hm
  set N := m * q with hN
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) (LaurentPolynomial ℤ) :=
    burau (m + 1) (T 1) (T (-1)) (turksHeadWord (m + 1) (q + 1)) with hB
  set d := (1 - B).adjugate (Fin.last m) (Fin.last m) with hd
  obtain ⟨n, P, hP⟩ := d.exists_T_pow
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- evaluation
  have h1 : ∀ t : ℂ, t ≠ 0 → eval₂ (Int.castRingHom ℂ) t P =
      (1 - Cm t t⁻¹ m ^ (q + 1)).adjugate (Fin.last m) (Fin.last m) * t ^ n := by
    intro t ht
    have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 t ht)) hP
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, LaurentPolynomial.eval₂_T_n] at h
    simp only [Units.val_mk0] at h
    rw [h]; congr 1
    have h2 := congrFun (congrFun (RingHom.map_adjugate
      (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 t ht)) (1 - B)) (Fin.last m))
        (Fin.last m)
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at h2
    rw [hd, h2, map_sub, map_one, hB, burau_map, burau_turksHead, burau_alt,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
    simp
  have h2 : (P * X ^ e).map (Int.castRingHom ℂ) =
      Polynomial.C (ε : ℂ) * X ^ (E + n) * (D.map (algebraMap ℝ ℂ)).comp (-X) := by
    refine mul_left_cancel₀ (X_ne_zero (R := ℂ)) (Polynomial.funext fun t => ?_)
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have := hev t ht
      rw [aeval_def, ← eval_map] at this
      simp only [eval_mul, eval_X, eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, eval_pow,
        eval_C, eval_comp, eval_neg]
      rw [h1 t ht]
      rw [eval_map] at this
      rw [pow_add]
      linear_combination t * t ^ n * this
  set α : ℕ → ℤ := fun i => ε * (-1) ^ i * (P * X ^ e).coeff (i + (E + n)) with hα
  have h3 : ∀ i, (α i : ℝ) = D.coeff i := by
    intro i
    have h := congrArg (fun Q => Q.coeff (i + (E + n))) h2
    simp only [mul_assoc, coeff_C_mul] at h
    rw [coeff_map, coeff_X_pow_mul, comp_neg_X_coeff, coeff_map] at h
    have h' : (α i : ℂ) = ((D.coeff i : ℝ) : ℂ) := by
      simp only [hα]; push_cast
      have h5 : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      have h6 : (ε : ℂ) * ε = 1 := by exact_mod_cast hεε
      simp only [eq_intCast, Complex.coe_algebraMap] at h
      rw [h]
      linear_combination (D.coeff i : ℂ) * (h6 * (-1) ^ i * (-1) ^ i + h5)
    exact_mod_cast h'
  refine ⟨D, α, hD, h3, ?_⟩
  have h4 : P * X ^ e = Polynomial.C ε * X ^ (E + n) *
      ∑ i ∈ Finset.range (N + 1), Polynomial.C (α i) * (-X) ^ i := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [h2]
    have h5 : D.map (algebraMap ℝ ℂ) =
        ∑ i ∈ Finset.range (N + 1), Polynomial.C (α i : ℂ) * X ^ i := by
      conv_lhs => rw [as_sum_range_C_mul_X_pow' D (Nat.lt_succ_of_le hD.sym.natDegree_le)]
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h3 i]; simp
    rw [h5]
    simp [Polynomial.map_sum, Polynomial.map_mul]
  have h5 : d * T (n + e) = T (E + n) * LaurentPolynomial.C ε *
      ∑ i ∈ Finset.range (N + 1), LaurentPolynomial.C (α i) * (-T 1) ^ i := by
    have h := congrArg toLaurent h4
    rw [map_mul, hP, map_mul, map_mul, map_sum, toLaurent_X_pow, toLaurent_X_pow, toLaurent_C,
      mul_assoc, ← T_add] at h
    rw [h, mul_comm (LaurentPolynomial.C ε)]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, toLaurent_C, toLaurent_X]
  have hTT : ∀ a : ℤ, (T a : LaurentPolynomial ℤ) * T (-a) = 1 := fun a => by
    rw [← T_add]; simp
  have hCC : (LaurentPolynomial.C ε : LaurentPolynomial ℤ) * LaurentPolynomial.C ε = 1 := by
    rw [← map_mul, hεε, map_one]
  set Δ := ∑ i ∈ Finset.range (N + 1), LaurentPolynomial.C (α i) * (-T 1) ^ i with hΔ
  -- all minors are unit multiples of `d`
  have hts : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := hTT 1
  have b1 : (1 - B) *ᵥ 1 = 0 := by
    rw [sub_mulVec, hB, burau_mulVec _ _ _ fun l hl => mem_th hl, one_mulVec, sub_self]
  have b2 : (fun a : Fin (m + 1) => (T 1 : LaurentPolynomial ℤ) ^ a.val) ᵥ* (1 - B) = 0 := by
    rw [vecMul_sub, hB, burau_vecMul _ _ hts _ fun l hl => mem_th hl, vecMul_one, sub_self]
  have hv : (fun a : Fin (m + 1) => (T 1 : LaurentPolynomial ℤ) ^ a.val) ≠ 0 := fun h => by
    have := congrFun h 0; simp at this
  have hTm : (T 1 : LaurentPolynomial ℤ) ^ m * T (-1) ^ m = 1 := by rw [← mul_pow, hts, one_pow]
  have b3 : ∀ i j, (1 - B).adjugate i j = d * (T 1 ^ j.val * T (-1) ^ m) := fun i j => by
    have := adj_rel (1 - B) _ hv b1 b2 i (Fin.last m) j (Fin.last m)
    simp only [Fin.val_last] at this
    linear_combination T (-1) ^ m * this - (1 - B).adjugate i j * hTm
  unfold IsAlexanderPolynomial
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    have : Δ = (LaurentPolynomial.C ε * T (-(E + n : ℤ)) * T (n + e)) * d := by
      have h6 := hTT (E + n)
      linear_combination (-(LaurentPolynomial.C ε * T (-(E + n : ℤ)))) * h5
        - (LaurentPolynomial.C ε * LaurentPolynomial.C ε * Δ) * h6 - Δ * hCC
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(Fin.last m, Fin.last m), rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_span_singleton]
    change Δ ∣ (1 - B).adjugate i j
    rw [b3]
    refine Dvd.dvd.mul_right ⟨T (E + n) * LaurentPolynomial.C ε * T (-(n + e : ℤ)), ?_⟩ _
    linear_combination T (-(n + e : ℤ)) * h5 - d * hTT (n + e)

/-- Fox's trapezoidal conjecture holds for all Turk's head knots (even with `r = 0`). -/
theorem solution : Statement := by
  intro p q hp hq hcop
  obtain ⟨k, δ, hk, hδ, rfl⟩ : ∃ k δ, 1 ≤ k ∧ (δ = 0 ∨ δ = 1) ∧ p = 2 * k + δ + 1 :=
    ⟨(p - 1) / 2, (p - 1) % 2, by omega, by omega, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨D, α, hD, hα, hA⟩ := alexander k δ q hk hδ
  obtain ⟨n, hn⟩ : ∃ n, (2 * k + δ) * q = 2 * n := by
    have : Even ((2 * k + δ) * q) := by
      rw [Nat.even_mul]
      by_contra hcon
      rw [not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hcon
      have h1 : 2 ∣ 2 * k + δ + 1 := (hcon.1.add_one).two_dvd
      have h2 : 2 ∣ q + 1 := (hcon.2.add_one).two_dvd
      have := Nat.dvd_gcd h1 h2
      rw [hcop] at this; omega
    obtain ⟨n, hn⟩ := this; exact ⟨n, by omega⟩
  rw [hn] at hD hA
  have up : ∀ i, i < n → α i < α (i + 1) := fun i hi => by
    have := hD.lt ((i + 1 : ℕ) : ℤ) (by omega) (by push_cast; omega)
    rw [show ((i + 1 : ℕ) : ℤ) - 1 = (i : ℕ) by push_cast; ring, cz_nat, cz_nat, ← hα, ← hα] at this
    exact_mod_cast this
  have sym : ∀ i ≤ 2 * n, α (2 * n - i) = α i := fun i hi => by
    have := hD.sym i
    rw [show ((2 * n : ℕ) : ℤ) - i = ((2 * n - i : ℕ) : ℤ) by omega, cz_nat, cz_nat, ← hα,
      ← hα] at this
    exact_mod_cast this
  have pos0 : 0 < α 0 := by
    have := hD.weak.pos
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, cz_nat, ← hα] at this
    exact_mod_cast this
  have posl : ∀ i ≤ n, 0 < α i := fun i => by
    induction i with
    | zero => exact fun _ => pos0
    | succ i ih => exact fun hi => (ih (by omega)).trans (up i (by omega))
  refine ⟨n, α, fun i hi => ?_, hA, 0, by omega, fun i hi => up i (by omega),
    fun i h1 h2 => by omega, fun i h1 h2 => ?_⟩
  · rcases le_or_gt i n with h | h
    · exact posl i h
    · rw [← sym i hi]; exact posl _ (by omega)
  · have := up (2 * n - (i + 1)) (by omega)
    rwa [show 2 * n - (i + 1) + 1 = 2 * n - i by omega, sym i (by omega), sym (i + 1) (by omega)]
      at this

