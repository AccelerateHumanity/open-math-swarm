
/-! ### Counting vectors of an exchange family -/

section count
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unit vector. -/
def e (i : ι) : ι → ℕ := Pi.single i 1

/-- The number of `z ∈ J` above `a` that agree with `a` outside `S`. -/
def cnt (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) : ℕ :=
  (J.filter fun z => ∀ v, a v ≤ z v ∧ (v ∉ S → z v = a v)).card

lemma e_same (i : ι) : e i i = 1 := by simp [e]
lemma e_ne {i j : ι} (h : j ≠ i) : e i j = 0 := by simp [e, h]
lemma sum_e (i : ι) : ∑ v, e i v = 1 := by simp [e]

lemma cnt_rec (J : Finset (ι → ℕ)) {S : Finset ι} {i : ι} (hi : i ∈ S) (a : ι → ℕ) :
    cnt J S a = cnt J (S.erase i) a + cnt J S (a + e i) := by
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not (s := J.filter _) (fun z => z i = a i),
    Finset.filter_filter, Finset.filter_filter]
  congr 2
  · refine Finset.filter_congr fun z _ => ⟨fun h v => ⟨(h.1 v).1, fun hv => ?_⟩,
      fun h => ⟨fun v => ⟨(h v).1, fun hv => (h v).2 fun hc => hv (Finset.mem_of_mem_erase hc)⟩,
        (h i).2 (by simp)⟩⟩
    by_cases hvi : v = i
    · rw [hvi]; exact h.2
    · exact (h.1 v).2 fun hc => hv (Finset.mem_erase.2 ⟨hvi, hc⟩)
  · refine Finset.filter_congr fun z _ => ⟨fun h v => ?_, fun h => ⟨fun v => ?_, ?_⟩⟩
    · by_cases hvi : v = i
      · subst hvi
        have := (h.1 v).1
        have := h.2
        simp only [Pi.add_apply, e_same]
        exact ⟨by omega, fun hc => absurd hi hc⟩
      · simpa [e_ne hvi] using h.1 v
    · by_cases hvi : v = i
      · subst hvi
        have := (h v).1
        simp only [Pi.add_apply, e_same] at this
        exact ⟨by omega, fun hc => absurd hi hc⟩
      · simpa [e_ne hvi] using h v
    · have := (h i).1
      simp only [Pi.add_apply, e_same] at this
      omega

open MvPolynomial

/-- The functional sending the monomial with exponent `b` to `cnt J S (a + b)`. -/
noncomputable def L (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) :
    MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials ι ℝ).constr ℝ fun b => (cnt J S (a + ⇑b) : ℝ)

lemma L_mon (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) (b : ι →₀ ℕ) :
    L J S a (monomial b 1) = (cnt J S (a + ⇑b) : ℝ) := by
  have := (basisMonomials ι ℝ).constr_basis ℝ (fun b => (cnt J S (a + ⇑b) : ℝ)) b
  simpa [L] using this

lemma L_X (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) (i : ι) (f : MvPolynomial ι ℝ) :
    L J S a (X i * f) = L J S (a + e i) f := by
  have : (L J S a) ∘ₗ LinearMap.mulLeft ℝ (X i) = L J S (a + e i) := by
    refine (basisMonomials ι ℝ).ext fun b => ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [X, monomial_mul_monomial, one_mul, L_mon, L_mon]
    congr 2
    funext v
    simp [e, Finsupp.single_eq_pi_single, add_assoc]
  exact LinearMap.congr_fun this f

lemma L_sub (J : Finset (ι → ℕ)) {S : Finset ι} (a : ι → ℕ) {i : ι} (hi : i ∈ S)
    (f : MvPolynomial ι ℝ) : L J S a ((1 - X i) * f) = L J (S.erase i) a f := by
  have : L J S a - L J S (a + e i) = L J (S.erase i) a := by
    refine (basisMonomials ι ℝ).ext fun b => ?_
    simp only [coe_basisMonomials, LinearMap.sub_apply, L_mon]
    rw [cnt_rec J hi (a + ⇑b)]
    have : a + e i + ⇑b = a + ⇑b + e i := by ring
    rw [this]; push_cast; ring
  rw [← this, sub_mul, one_mul, map_sub, L_X, LinearMap.sub_apply]

/-- The generators `1` and `X j` of the space of affine forms. -/
noncomputable def g : Option ι → MvPolynomial ι ℝ
  | none => 1
  | some j => X j

/-- The exponents of the generators. -/
def sh : Option ι → (ι → ℕ)
  | none => 0
  | some j => e j

lemma L_g (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) (p : Option ι)
    (f : MvPolynomial ι ℝ) : L J S a (g p * f) = L J S (a + sh p) f := by
  cases p with
  | none => simp [g, sh]
  | some j => exact L_X J S a j f

lemma L_one (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) : L J S a 1 = (cnt J S a : ℝ) := by
  have := L_mon J S a 0
  simpa using this

lemma L_gg (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) (p q : Option ι) :
    L J S a (g p * g q) = (cnt J S (a + sh p + sh q) : ℝ) := by
  rw [L_g, ← mul_one (g q), L_g, L_one]

lemma L_exp (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) (c c' : Option ι → ℝ) :
    L J S a ((∑ p, c p • g p) * (∑ p, c' p • g p))
      = ∑ p, ∑ q, c p * c' q * (cnt J S (a + sh p + sh q) : ℝ) := by
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul, L_gg]

/-- The space of affine forms. -/
noncomputable def Lin : Submodule ℝ (MvPolynomial ι ℝ) := Submodule.span ℝ (Set.range g)

/-- Affine forms with nonnegative coefficients. -/
def Pos (y : MvPolynomial ι ℝ) : Prop := ∃ c : Option ι → ℝ, (∀ p, 0 ≤ c p) ∧ y = ∑ p, c p • g p

lemma Pos.lin {y : MvPolynomial ι ℝ} (h : Pos y) : y ∈ Lin := by
  obtain ⟨c, _, rfl⟩ := h
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

lemma L_nonneg (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) {x y : MvPolynomial ι ℝ}
    (hx : Pos x) (hy : Pos y) : 0 ≤ L J S a (x * y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  rw [L_exp]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (hc p) (hc' q)) (Nat.cast_nonneg _)

/-- The reversed Cauchy-Schwarz property of the quadratic form attached to `(S, a)`. -/
def Hyp (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) : Prop :=
  ∀ x ∈ Lin, ∀ y, Pos y → L J S a (x * x) * L J S a (y * y) ≤ L J S a (x * y) ^ 2

lemma hyp_of (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) (φ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ Lin, φ x = 0 → L J S a (x * x) ≤ 0) : Hyp J S a := fun x hx y hy =>
  rev_cs (L J S a) φ Lin h x y hx hy.lin (L_nonneg J S a hy hy)

/-- The coordinate functionals on affine forms. -/
noncomputable def co (p : Option ι) : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials ι ℝ).coord (p.elim 0 fun j => Finsupp.single j 1)

lemma co_g (p q : Option ι) : co p (g q) = if p = q then 1 else 0 := by
  have hq : g q = basisMonomials ι ℝ (q.elim 0 fun j => Finsupp.single j 1) := by
    cases q <;> simp [g, X]
  rw [hq, co, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  congr 1
  cases p <;> cases q <;>
    simp [Finsupp.single_left_inj, eq_comm]

lemma co_sum (p : Option ι) (c : Option ι → ℝ) : co p (∑ q, c q • g q) = c p := by
  rw [map_sum, Finset.sum_eq_single p]
  · simp [co_g]
  · intro q _ hq; simp [co_g, Ne.symm hq]
  · simp

lemma lin_exists {x : MvPolynomial ι ℝ} (h : x ∈ Lin) : ∃ c : Option ι → ℝ, ∑ p, c p • g p = x :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).1 h

lemma cnt_zero_of_gt (J : Finset (ι → ℕ)) (d : ℕ) (hd : ∀ z ∈ J, ∑ v, z v = d) (S : Finset ι)
    (a : ι → ℕ) (h : d < ∑ v, a v) : cnt J S a = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z hz hc
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => (hc v).1
  rw [hd z hz] at this
  omega

lemma cnt_empty (J : Finset (ι → ℕ)) (a : ι → ℕ) : cnt J ∅ a = if a ∈ J then 1 else 0 := by
  have : (J.filter fun z => ∀ v, a v ≤ z v ∧ (v ∉ (∅ : Finset ι) → z v = a v))
      = J.filter fun z => z = a := by
    refine Finset.filter_congr fun z _ => ⟨fun h => funext fun v => (h v).2 (by simp), ?_⟩
    rintro rfl v; simp
  rw [cnt, this, Finset.filter_eq']
  split_ifs <;> simp

lemma hyp_top (J : Finset (ι → ℕ)) (d : ℕ) (hd : ∀ z ∈ J, ∑ v, z v = d) (S : Finset ι)
    (a : ι → ℕ) (h : d < ∑ v, a v + 2) : Hyp J S a := by
  refine hyp_of J S a (co none) fun x hx h0 => ?_
  obtain ⟨c, rfl⟩ := lin_exists hx
  rw [co_sum] at h0
  rw [L_exp]
  refine le_of_eq (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_)
  cases p with
  | none => rw [h0]; ring
  | some j =>
    cases q with
    | none => rw [h0]; ring
    | some k =>
      rw [cnt_zero_of_gt J d hd]
      · simp
      · simp only [sh, Pi.add_apply, Finset.sum_add_distrib, sum_e]; omega

lemma per_nonneg (E : ι → ι → Prop) [DecidableRel E] (hs : ∀ a b, E a b → E b a)
    (ht : ∀ a b c, E a b → E b c → E a c) (x : ι → ℝ) :
    0 ≤ ∑ j, ∑ k, x j * x k * (if E j k then 1 else 0) := by
  let n : ι → ℝ := fun l => ((Finset.univ.filter fun k => E l k).card : ℝ)
  have hn : ∀ j k, ∑ l, (if E l j then 1 else 0) * (if E l k then 1 else 0) / n l
      = if E j k then (1 : ℝ) else 0 := by
    intro j k
    by_cases h : E j k
    · have hjj : E j j := ht _ _ _ h (hs _ _ h)
      have hterm : ∀ l, (if E l j then 1 else 0) * (if E l k then 1 else 0) / n l
          = (if E j l then (1 : ℝ) else 0) * (1 / n j) := by
        intro l
        by_cases hl : E j l
        · have h1 : E l j := hs _ _ hl
          have h2 : E l k := ht _ _ _ h1 h
          have h3 : n l = n j := by
            simp only [n]; congr 2; ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨ht _ _ _ hl, ht _ _ _ h1⟩
          simp [hl, h1, h2, h3]
        · have h1 : ¬ E l j := fun hc => hl (hs _ _ hc)
          simp [hl, h1]
      simp only [hterm]
      rw [← Finset.sum_mul, Finset.sum_boole, ite_eq_left h]
      have : n j ≠ 0 := by
        simp only [n]
        exact_mod_cast (Finset.card_pos.2 ⟨j, by simp [hjj]⟩).ne'
      change n j * (1 / n j) = 1
      field_simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h1 : E l j
      · have h2 : ¬ E l k := fun hc => h (ht _ _ _ (hs _ _ h1) hc)
        simp [h2]
      · simp [h1]
  have : ∑ j, ∑ k, x j * x k * (if E j k then 1 else 0)
      = ∑ l, (∑ j, (if E l j then 1 else 0) * x j) ^ 2 / n l := by
    have hr : ∀ l, (∑ j, (if E l j then 1 else 0) * x j) ^ 2 / n l
        = ∑ j, ∑ k, x j * x k * ((if E l j then 1 else 0) * (if E l k then 1 else 0) / n l) := by
      intro l
      rw [pow_two, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun l _ => hr l]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hn]
  rw [this]
  exact Finset.sum_nonneg fun l _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma hyp_base (J : Finset (ι → ℕ)) (d : ℕ) (hd : ∀ z ∈ J, ∑ v, z v = d)
    (hex : ∀ u ∈ J, ∀ v ∈ J, ∀ k, u k < v k → ∃ m, v m < u m ∧ ∃ z ∈ J, z + e m = u + e k)
    (a : ι → ℕ) (h : ∑ v, a v + 2 ≤ d) : Hyp J ∅ a := by
  classical
  let B : ι → ι → Prop := fun j k => a + e j + e k ∈ J
  let N : ι → Prop := fun j => ∃ k, B j k
  have hBs : ∀ j k, B j k → B k j := fun j k h => by
    simp only [B] at h ⊢; rwa [add_right_comm]
  have hBt : ∀ j k l, B j l → N k → B j k ∨ B k l := by
    rintro j k l hu ⟨m, hv⟩
    by_cases hk : (a + e j + e l) k < (a + e k + e m) k
    · obtain ⟨m', hm', z, hz, hze⟩ := hex _ hu _ hv k hk
      have hm2 : m' = j ∨ m' = l := by
        by_contra hc
        push Not at hc
        simp only [Pi.add_apply, e_ne hc.1, e_ne hc.2] at hm'
        omega
      rcases hm2 with rfl | rfl
      · right
        have : z = a + e k + e l := by
          apply add_right_cancel (b := e m'); rw [hze]; ring
        rwa [this] at hz
      · left
        have : z = a + e j + e k := by
          apply add_right_cancel (b := e m'); rw [hze]; ring
        rwa [this] at hz
    · have hk2 : k = j ∨ k = l := by
        by_contra hc
        push Not at hc
        simp only [Pi.add_apply, e_ne hc.1, e_ne hc.2, e_same] at hk
        omega
      rcases hk2 with rfl | rfl
      · right; exact hu
      · left; exact hu
  let E : ι → ι → Prop := fun j k => N j ∧ N k ∧ ¬ B j k
  have hE := per_nonneg E (fun j k h => ⟨h.2.1, h.1, fun hc => h.2.2 (hBs _ _ hc)⟩)
    (fun j k l h1 h2 => ⟨h1.1, h2.2.1, fun hc => (hBt j k l hc h1.2.1).elim h1.2.2 h2.2.2⟩)
  refine hyp_of J ∅ a (∑ j ∈ Finset.univ.filter N, co (some j)) fun x hx h0 => ?_
  obtain ⟨c, rfl⟩ := lin_exists hx
  simp only [LinearMap.sum_apply, co_sum] at h0
  rw [Finset.sum_filter] at h0
  have hz : ∀ b : ι → ℕ, ∑ v, b v < d → cnt J ∅ b = 0 := by
    intro b hb
    rw [cnt_empty, ite_eq_right]
    intro hc; have := hd b hc; omega
  rw [L_exp, Fintype.sum_option]
  have h1 : ∑ q, c none * c q * (cnt J ∅ (a + sh none + sh q) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [hz]
    · simp
    · cases q <;> simp [sh, Finset.sum_add_distrib, sum_e] <;> omega
  have h2 : ∀ j, ∑ q, c (some j) * c q * (cnt J ∅ (a + sh (some j) + sh q) : ℝ)
      = ∑ k, c (some j) * c (some k) * (if B j k then 1 else 0) := by
    intro j
    rw [Fintype.sum_option, hz]
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cnt_empty]; simp only [sh, B]
      by_cases hb : a + e j + e k ∈ J <;> simp [hb]
    · simp [sh, Finset.sum_add_distrib, sum_e]; omega
  rw [h1, zero_add, Finset.sum_congr rfl fun j _ => h2 j]
  have h3 : ∑ j, ∑ k, c (some j) * c (some k) * (if B j k then 1 else 0)
      = (∑ j, if N j then c (some j) else 0) * (∑ j, if N j then c (some j) else 0)
        - ∑ j, ∑ k, c (some j) * c (some k) * (if E j k then 1 else 0) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : B j k
    · have hj : N j := ⟨k, hjk⟩
      have hk : N k := ⟨j, hBs _ _ hjk⟩
      simp [E, hjk, hj, hk]
    · by_cases hj : N j <;> by_cases hk : N k <;> simp [E, hjk, hj, hk]
  rw [h3, h0]
  have := hE fun j => c (some j)
  linarith

/-! ### The hub and the induction step -/

lemma cnt_move (J : Finset (ι → ℕ)) (o : ι)
    (hhub : ∀ z ∈ J, ∀ v, 0 < z v → ∃ z' ∈ J, z' + e v = z + e o)
    (S : Finset ι) (ho : o ∉ S) (a : ι → ℕ) (j : ι) (h : cnt J S (a + e j) ≠ 0) :
    cnt J S (a + e o) ≠ 0 := by
  rw [cnt, Finset.card_ne_zero] at h ⊢
  obtain ⟨z, hz⟩ := h
  rw [Finset.mem_filter] at hz
  obtain ⟨hz, hzz⟩ := hz
  have hj := (hzz j).1
  simp only [Pi.add_apply, e_same] at hj
  obtain ⟨z', hz', he⟩ := hhub z hz j (by omega)
  refine ⟨z', Finset.mem_filter.2 ⟨hz', fun v => ?_⟩⟩
  have h1 := congrFun he v
  have h2 := hzz v
  simp only [Pi.add_apply] at h1 h2 ⊢
  by_cases hvS : v ∈ S
  · have : v ≠ o := fun hc => ho (hc ▸ hvS)
    rw [e_ne this] at h1 ⊢
    exact ⟨by omega, fun hc => absurd hvS hc⟩
  · have := h2.2 hvS
    exact ⟨by omega, fun _ => by omega⟩

lemma cnt_grow (J : Finset (ι → ℕ)) (d : ℕ) (hd : ∀ z ∈ J, ∑ v, z v = d) (S : Finset ι)
    (a : ι → ℕ) (ha : ∑ v, a v < d) (h : cnt J S a ≠ 0) : ∃ j, cnt J S (a + e j) ≠ 0 := by
  rw [cnt, Finset.card_ne_zero] at h
  obtain ⟨z, hz⟩ := h
  rw [Finset.mem_filter] at hz
  obtain ⟨hz, hzz⟩ := hz
  have : ∃ j, a j < z j := by
    by_contra hc
    push Not at hc
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hc v
    rw [hd z hz] at this; omega
  obtain ⟨j, hj⟩ := this
  refine ⟨j, ?_⟩
  rw [cnt, Finset.card_ne_zero]
  refine ⟨z, Finset.mem_filter.2 ⟨hz, fun v => ?_⟩⟩
  have hv := hzz v
  simp only [Pi.add_apply]
  by_cases hvj : v = j
  · subst hvj
    rw [e_same]
    exact ⟨hj, fun hc => by have := hv.2 hc; omega⟩
  · rw [e_ne hvj]; exact hv

lemma hub_pos (J : Finset (ι → ℕ)) (d : ℕ) (hd : ∀ z ∈ J, ∑ v, z v = d) (o : ι)
    (hhub : ∀ z ∈ J, ∀ v, 0 < z v → ∃ z' ∈ J, z' + e v = z + e o)
    (S : Finset ι) (ho : o ∉ S) (a : ι → ℕ) (ha : ∑ v, a v < d) (c : Option ι → ℝ)
    (hc : ∀ p, 0 < c p)
    (h : L J S a ((∑ p, c p • g p) * (∑ p, c p • g p)) ≠ 0) :
    0 < L J S a ((∑ p, c p • g p) * X o) := by
  have hpq : ∃ p q, cnt J S (a + sh p + sh q) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h
    rw [L_exp]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hcon p q]; simp
  have hp : ∃ p, cnt J S (a + sh p + e o) ≠ 0 := by
    obtain ⟨p, q, hpq⟩ := hpq
    cases q with
    | some j => exact ⟨p, cnt_move J o hhub S ho _ j hpq⟩
    | none =>
      refine ⟨none, ?_⟩
      simp only [sh, add_zero] at hpq ⊢
      cases p with
      | some j => exact cnt_move J o hhub S ho _ j hpq
      | none =>
        simp only [add_zero] at hpq
        obtain ⟨j, hj⟩ := cnt_grow J d hd S a ha hpq
        exact cnt_move J o hhub S ho _ j hj
  have hexp : L J S a ((∑ p, c p • g p) * X o) = ∑ p, c p * (cnt J S (a + sh p + e o) : ℝ) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    congr 1
    exact L_gg J S a p (some o)
  rw [hexp]
  obtain ⟨p, hp⟩ := hp
  refine Finset.sum_pos' (fun q _ => mul_nonneg (hc q).le (Nat.cast_nonneg _))
    ⟨p, Finset.mem_univ _, mul_pos (hc p) ?_⟩
  exact_mod_cast Nat.pos_of_ne_zero hp

lemma L_zero (J : Finset (ι → ℕ)) (S : Finset ι) (a : ι → ℕ) (c : Option ι → ℝ)
    (hc : ∀ p, 0 < c p) (h : L J S a ((∑ p, c p • g p) * (∑ p, c p • g p)) = 0)
    (x y : MvPolynomial ι ℝ) (hx : x ∈ Lin) (hy : y ∈ Lin) : L J S a (x * y) = 0 := by
  rw [L_exp] at h
  have hnn : ∀ p q, 0 ≤ c p * c q * (cnt J S (a + sh p + sh q) : ℝ) := fun p q =>
    mul_nonneg (mul_nonneg (hc p).le (hc q).le) (Nat.cast_nonneg _)
  have hall : ∀ p q, (cnt J S (a + sh p + sh q) : ℝ) = 0 := by
    intro p q
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => Finset.sum_nonneg fun q _ => hnn p q)).1 h p (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hnn p q)).1 h1 q (Finset.mem_univ _)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (mul_pos (hc p) (hc q)).ne'
    · exact h3
  obtain ⟨c1, rfl⟩ := lin_exists hx
  obtain ⟨c2, rfl⟩ := lin_exists hy
  rw [L_exp]
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hall]; simp

lemma limit_ineq (a a' b b' c c' : ℝ)
    (h : ∀ t : ℝ, 0 < t → (a + t * a') * (b + t * b') ≤ (c + t * c') ^ 2) : a * b ≤ c ^ 2 := by
  have h1 : Filter.Tendsto (fun t : ℝ => (a + t * a') * (b + t * b')) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * b)) := by
    have : Continuous fun t : ℝ => (a + t * a') * (b + t * b') := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun t : ℝ => (c + t * c') ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c ^ 2)) := by
    have : Continuous fun t : ℝ => (c + t * c') ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h1 h2
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => h t ht)

/-- The generators used in the induction step. -/
noncomputable def G (i : ι) (t : ℝ) : Option ι → MvPolynomial ι ℝ
  | none => 1 - X i
  | some j => (t + if j = i then 1 else 0) • X j

/-- The coefficients of the perturbed form. -/
def ct (t : ℝ) : Option ι → ℝ
  | none => 1
  | some _ => t

lemma sum_G (i : ι) (t : ℝ) : ∑ p, ct t p • g p = ∑ r, G i t r := by
  simp only [Fintype.sum_option, ct, g, G, add_smul, Finset.sum_add_distrib, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma span_G (i : ι) {t : ℝ} (ht : 0 < t) : Submodule.span ℝ (Set.range (G i t)) = Lin := by
  have hpos : ∀ j : ι, 0 < t + if j = i then (1 : ℝ) else 0 := fun j => by split_ifs <;> linarith
  have hX : ∀ j : ι, (X j : MvPolynomial ι ℝ) ∈ Submodule.span ℝ (Set.range (G i t)) := by
    intro j
    have := Submodule.smul_mem _ (t + if j = i then (1 : ℝ) else 0)⁻¹
      (Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := G i t) (some j)))
    rwa [G, smul_smul, inv_mul_cancel₀ (hpos j).ne', one_smul] at this
  have hg : ∀ p : Option ι, g p ∈ (Lin : Submodule ℝ (MvPolynomial ι ℝ)) :=
    fun p => Submodule.subset_span ⟨p, rfl⟩
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨r, rfl⟩
    cases r with
    | none => exact Submodule.sub_mem _ (hg none) (hg (some i))
    | some j => exact Submodule.smul_mem _ _ (hg (some j))
  · rintro _ ⟨p, rfl⟩
    cases p with
    | none =>
      have := Submodule.add_mem _
        (Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := G i t) none)) (hX i)
      simpa [G, g] using this
    | some j => exact hX j

lemma hyp_step (J : Finset (ι → ℕ)) (d : ℕ) (hd : ∀ z ∈ J, ∑ v, z v = d) (o : ι)
    (hhub : ∀ z ∈ J, ∀ v, 0 < z v → ∃ z' ∈ J, z' + e v = z + e o)
    (S : Finset ι) (ho : o ∉ S) (a : ι → ℕ) (ha : ∑ v, a v + 2 ≤ d) (i : ι) (hi : i ∈ S)
    (h1 : Hyp J (S.erase i) a) (h2 : ∀ j, Hyp J S (a + e j)) : Hyp J S a := by
  classical
  have main : ∀ t : ℝ, 0 < t → ∀ x ∈ Lin, ∀ y, Pos y →
      L J S a ((∑ p, ct t p • g p) * (x * x)) * L J S a ((∑ p, ct t p • g p) * (y * y))
        ≤ L J S a ((∑ p, ct t p • g p) * (x * y)) ^ 2 := by
    intro t ht x hx y hy
    have hct : ∀ p : Option ι, 0 < ct t p := fun p => by cases p <;> simp [ct, ht]
    set h := ∑ p, ct t p • g (ι := ι) p with hh
    have hhP : Pos h := ⟨ct t, fun p => (hct p).le, hh⟩
    have hpos : ∀ j : ι, 0 < t + if j = i then (1 : ℝ) else 0 :=
      fun j => by split_ifs <;> linarith
    have hXP : ∀ j : ι, Pos (X j : MvPolynomial ι ℝ) := fun j =>
      ⟨fun p => if p = some j then 1 else 0, fun p => by positivity, by simp [g]⟩
    -- each generator cuts out a smaller instance
    have hred : ∀ r, ∃ (κ : ℝ) (S' : Finset ι) (a' : ι → ℕ), 0 < κ ∧ o ∉ S' ∧ ∑ v, a' v < d ∧
        Hyp J S' a' ∧ ∀ f, L J S a (G i t r * f) = κ * L J S' a' f := by
      intro r
      cases r with
      | none =>
        exact ⟨1, S.erase i, a, one_pos, fun hc => ho (Finset.mem_of_mem_erase hc), by omega, h1,
          fun f => by rw [one_mul]; exact L_sub J a hi f⟩
      | some j =>
        refine ⟨_, S, a + e j, hpos j, ho, ?_, h2 j, fun f => ?_⟩
        · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_e]; omega
        · rw [G, smul_mul_assoc, map_smul, smul_eq_mul, L_X]
    have hoff' : ∀ r k, 0 ≤ L J S a (h * (G i t r * G i t (some k))) := by
      intro r k
      obtain ⟨κ, S', a', hκ, _, _, _, hf⟩ := hred r
      have : h * (G i t r * G i t (some k)) = G i t r * (h * G i t (some k)) := by ring
      rw [this, hf, G, mul_smul_comm, map_smul, smul_eq_mul]
      exact mul_nonneg hκ.le (mul_nonneg (hpos k).le (L_nonneg J S' a' hhP (hXP k)))
    have hB := bochner (L J S a) (some o) (G i t) h (sum_G i t)
      (by
        intro p q hpq
        cases q with
        | some k => exact hoff' p k
        | none =>
          cases p with
          | none => exact absurd rfl hpq
          | some k => rw [mul_comm (G i t (some k))]; exact hoff' none k)
      (by
        intro r
        obtain ⟨κ, S', a', hκ, _, _, _, hf⟩ := hred r
        rw [hf]; exact mul_nonneg hκ.le (L_nonneg J S' a' hhP hhP))
      (by
        intro r h0 x hx y hy
        rw [span_G i ht] at hx hy
        obtain ⟨κ, S', a', hκ, _, _, _, hf⟩ := hred r
        rw [hf] at h0 ⊢
        rw [L_zero J S' a' (ct t) hct ((mul_eq_zero.1 h0).resolve_left hκ.ne') x y hx hy, mul_zero])
      (by
        intro r h0 _
        obtain ⟨κ, S', a', hκ, ho', ha', _, hf⟩ := hred r
        rw [hf] at h0
        have h3 := hub_pos J d hd o hhub S' ho' a' ha' (ct t) hct
          (fun hc => by rw [hc, mul_zero] at h0; exact lt_irrefl _ h0)
        have : h * (G i t r * G i t (some o)) = G i t r * (h * G i t (some o)) := by ring
        rw [this, hf, G, mul_smul_comm, map_smul, smul_eq_mul]
        exact mul_pos hκ (mul_pos (hpos o) h3))
      (by
        intro r x hx
        rw [span_G i ht] at hx
        obtain ⟨κ, S', a', hκ, _, _, hy', hf⟩ := hred r
        rw [hf, hf, hf]
        have := mul_le_mul_of_nonneg_left (hy' x hx h hhP) (sq_nonneg κ)
        nlinarith [this])
    rw [span_G i ht] at hB
    have hyy : 0 ≤ L J S a (h * (y * y)) := by
      rw [hh, Finset.sum_mul, map_sum]
      refine Finset.sum_nonneg fun p _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, L_g]
      exact mul_nonneg (hct p).le (L_nonneg J S _ hy hy)
    exact rev_cs (L J S a ∘ₗ LinearMap.mulLeft ℝ h) (L J S a ∘ₗ LinearMap.mulLeft ℝ (h * h)) Lin
      (fun x hx h0 => hB x hx h0) x y hx hy.lin hyy
  intro x hx y hy
  have hsplit : ∀ (t : ℝ) (f : MvPolynomial ι ℝ), L J S a ((∑ p, ct t p • g p) * f)
      = L J S a f + t * L J S a ((∑ j, X j) * f) := by
    intro t f
    have : (∑ p, ct t p • g p) = 1 + t • ∑ j : ι, (X j : MvPolynomial ι ℝ) := by
      simp [Fintype.sum_option, ct, g, Finset.smul_sum]
    rw [this, add_mul, one_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  refine limit_ineq _ (L J S a ((∑ j, X j) * (x * x))) _ (L J S a ((∑ j, X j) * (y * y))) _
    (L J S a ((∑ j, X j) * (x * y))) fun t ht => ?_
  rw [← hsplit, ← hsplit, ← hsplit]
  exact main t ht x hx y hy

lemma hyp_all (J : Finset (ι → ℕ)) (d : ℕ) (hd : ∀ z ∈ J, ∑ v, z v = d) (o : ι)
    (hhub : ∀ z ∈ J, ∀ v, 0 < z v → ∃ z' ∈ J, z' + e v = z + e o)
    (hex : ∀ u ∈ J, ∀ v ∈ J, ∀ k, u k < v k → ∃ m, v m < u m ∧ ∃ z ∈ J, z + e m = u + e k) :
    ∀ (n : ℕ) (S : Finset ι) (a : ι → ℕ), o ∉ S → (d - ∑ v, a v) + S.card ≤ n → Hyp J S a := by
  intro n
  induction n with
  | zero =>
    intro S a _ hn
    exact hyp_top J d hd S a (by omega)
  | succ n ih =>
    intro S a ho hn
    by_cases h : d < ∑ v, a v + 2
    · exact hyp_top J d hd S a h
    push Not at h
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact hyp_base J d hd hex a h
    · refine hyp_step J d hd o hhub S ho a h i hi (ih _ _ ?_ ?_) fun j => ih _ _ ho ?_
      · exact fun hc => ho (Finset.mem_of_mem_erase hc)
      · have := Finset.card_erase_add_one hi; omega
      · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_e]; omega

/-- The layers `{z ∈ J : z o = k}` of an exchange family with a hub `o` have log-concave sizes. -/
theorem layers_logconcave (J : Finset (ι → ℕ)) (d : ℕ) (hd : ∀ z ∈ J, ∑ v, z v = d) (o : ι)
    (hhub : ∀ z ∈ J, ∀ v, 0 < z v → ∃ z' ∈ J, z' + e v = z + e o)
    (hex : ∀ u ∈ J, ∀ v ∈ J, ∀ k, u k < v k → ∃ m, v m < u m ∧ ∃ z ∈ J, z + e m = u + e k)
    (k : ℕ) : (J.filter fun z => z o = k).card * (J.filter fun z => z o = k + 2).card
      ≤ (J.filter fun z => z o = k + 1).card ^ 2 := by
  have hc : ∀ k, cnt J (Finset.univ.erase o) (Pi.single o k) = (J.filter fun z => z o = k).card := by
    intro k
    unfold cnt
    congr 1
    refine Finset.filter_congr fun z _ => ⟨fun h => by simpa using (h o).2 (by simp), ?_⟩
    rintro rfl v
    by_cases hv : v = o
    · subst hv; simp
    · simp [hv]
  have hs : ∀ k, (Pi.single o k : ι → ℕ) + e o = Pi.single o (k + 1) := fun k => by
    rw [e, ← Pi.single_add]
  have h := hyp_all J d hd o hhub hex _ (Finset.univ.erase o) (Pi.single o k) (by simp) le_rfl
    (g (some o)) (Submodule.subset_span ⟨_, rfl⟩) (g none)
    ⟨fun p => if p = none then 1 else 0, fun p => by positivity, by simp⟩
  rw [L_gg, L_gg, L_gg] at h
  simp only [sh, add_zero, hs, hc] at h
  rw [mul_comm]
  exact_mod_cast h

end count

end Swarm
