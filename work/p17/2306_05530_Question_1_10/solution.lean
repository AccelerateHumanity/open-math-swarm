import Mathlib

namespace Swarm

open Matrix

/-- `g` is an upper triangular unipotent matrix, that is, `g ∈ U(n, ℂ)`. -/
def IsUnitriangular {n : ℕ} (g : GL (Fin n) ℂ) : Prop :=
  (∀ i, g.val i i = 1) ∧ ∀ i j, j < i → g.val i j = 0

/-- `G` is a closed subgroup of `U(n, ℂ)` defined over `ℚ`: it is the set of upper triangular
unipotent matrices whose entries satisfy some set of polynomial equations with rational
coefficients. -/
def IsUnipotentGroupOverQ {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin n × Fin n) ℚ), ∀ g : GL (Fin n) ℂ,
    g ∈ G ↔ IsUnitriangular g ∧
      ∀ p ∈ P, MvPolynomial.aeval (fun ij : Fin n × Fin n => g.val ij.1 ij.2) p = 0

/-- The points of `G` in the affine space of `n × n` matrices. -/
def points {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Set (Fin n × Fin n → ℂ) :=
  {v | ∃ g ∈ G, v = fun ij => g.val ij.1 ij.2}

/-- The dimension of `G` as an algebraic variety: the Krull dimension of its coordinate ring. -/
noncomputable def dimG {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin n × Fin n) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (points G))

/-- All entries of `g` are natural numbers. -/
def IsNatural {n : ℕ} (g : GL (Fin n) ℂ) : Prop := ∀ i j, ∃ m : ℕ, g.val i j = m

/-- The monoid `G_ℕ` of the elements of `G` all of whose entries are natural numbers. -/
def natPoints {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) : Submonoid (GL (Fin n) ℂ) where
  carrier := {g | g ∈ G ∧ IsNatural g}
  one_mem' := ⟨G.one_mem, fun i j => ⟨if i = j then 1 else 0, by
    by_cases h : i = j <;> simp [h]⟩⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨G.mul_mem ha hb, fun i j => ?_⟩
    choose f hf using ha'
    choose g hg using hb'
    exact ⟨∑ k, f i k * g k j, by simp [Matrix.mul_apply, hf, hg]⟩

/-- The `k`-th fundamental monoid `U(n, ℕ)_k`: the identity and the upper triangular unipotent
matrices with entries in `ℕ` whose maximal entry is at least `k` (some entry is at least `k`). -/
def fundamental (n k : ℕ) : Set (GL (Fin n) ℂ) :=
  {g | IsUnitriangular g ∧ IsNatural g ∧ ∃ i j, ∃ m : ℕ, g.val i j = m ∧ k ≤ m} ∪ {1}

/-- The generating number `r_M(S)`: the least `k ≥ 1` with `U(n, ℕ)_k ∩ M ⊆ S`. -/
noncomputable def generatingNumber {n : ℕ} (M S : Submonoid (GL (Fin n) ℂ)) : ℕ :=
  sInf {k | 1 ≤ k ∧ fundamental n k ∩ (M : Set (GL (Fin n) ℂ)) ⊆ S}
/-- The conductor `c_M(S) = r_M(S) ^ d` of `S` relative to `M`, where `d = d_G`. -/
noncomputable def conductor {n : ℕ} (d : ℕ) (M S : Submonoid (GL (Fin n) ℂ)) : ℕ :=
  generatingNumber M S ^ d

/-- The genus `g_M(S) = |M \ S|` of `S` relative to `M`. -/
noncomputable def genus {n : ℕ} (M S : Submonoid (GL (Fin n) ℂ)) : ℕ :=
  Set.ncard ((M : Set (GL (Fin n) ℂ)) \ S)

/-- A positive answer to Question 1.10 of M. B. Can and N. Sakran, "On Generalized Wilf
Conjectures", arXiv:2306.05530. Let `G` be a closed subgroup, defined over `ℚ`, of the group
`U(n, ℂ)` of upper triangular unipotent matrices, let `d` be its dimension, and assume that the
monoid `M = G_ℕ` is finitely generated. If `S` is a submonoid of `M` with finite complement in `M`
and `S` is not isomorphic to `M` (a convention from the introduction of the paper; it only makes
this statement weaker), then `⌊r_M(S) / 2⌋ ≤ g_M(S) < c_M(S)`. The division is division in `ℕ`,
that is, the floor. -/
def Statement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ G : Subgroup (GL (Fin n) ℂ), IsUnipotentGroupOverQ G →
    ∀ d : ℕ, dimG G = d → (natPoints G).FG →
      ∀ S : Submonoid (GL (Fin n) ℂ), S ≤ natPoints G →
        ((natPoints G : Set (GL (Fin n) ℂ)) \ S).Finite → IsEmpty (S ≃* natPoints G) →
          generatingNumber (natPoints G) S / 2 ≤ genus (natPoints G) S ∧
            genus (natPoints G) S < conductor d (natPoints G) S

/-! ### The counterexample

`G` is the one-parameter group of the unipotent Jordan block of size 3, that is, the set of all
`(1, a, a(a-1)/2; 0, 1, a; 0, 0, 1)`; here `G_ℕ` is isomorphic to `ℕ`. The submonoid `S` consists
of the even `a` and of all `a > 2t+1`, so that the holes are `1, 3, ..., 2t+1`. -/

/-- The `a`-th power of the unipotent Jordan block of size 3. -/
noncomputable def mat (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, a, a * (a - 1) / 2; 0, 1, a; 0, 0, 1]

lemma mat_mul (a b : ℂ) : mat a * mat b = mat (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mat_zero : mat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

/-- `mat a` as an invertible matrix. -/
noncomputable def el (a : ℂ) : GL (Fin 3) ℂ :=
  ⟨mat a, mat (-a), by rw [mat_mul, add_neg_cancel, mat_zero],
    by rw [mat_mul, neg_add_cancel, mat_zero]⟩

lemma el_val (a : ℂ) : (el a).val = mat a := rfl

lemma el_mul (a b : ℂ) : el a * el b = el (a + b) := Units.ext (mat_mul a b)

lemma el_zero : el 0 = 1 := Units.ext mat_zero

lemma el_inj {a b : ℂ} (h : el a = el b) : a = b := by
  have := congrArg (fun g : GL (Fin 3) ℂ => g.val 0 1) h
  simpa [el_val, mat] using this

/-- The one-parameter group `G`. -/
noncomputable def line : Subgroup (GL (Fin 3) ℂ) where
  carrier := Set.range el
  one_mem' := ⟨0, el_zero⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (el_mul a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, eq_inv_of_mul_eq_one_left (by rw [el_mul, neg_add_cancel, el_zero])⟩

lemma el_unitri (a : ℂ) : IsUnitriangular (el a) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> simp [el_val, mat]
  · fin_cases i <;> fin_cases j <;> simp [el_val, mat] at h ⊢

lemma line_over_Q : IsUnipotentGroupOverQ line := by
  refine ⟨{MvPolynomial.X (1, 2) - MvPolynomial.X (0, 1),
    2 * MvPolynomial.X (0, 2) - MvPolynomial.X (0, 1) * (MvPolynomial.X (0, 1) - 1)},
    fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl⟩
    refine ⟨el_unitri a, ?_⟩
    rintro p (rfl | rfl)
    · simp [el_val, mat]
    · simp [el_val, mat]; ring
  · rintro ⟨⟨h1, h2⟩, h⟩
    have e1 := h _ (Set.mem_insert _ _)
    have e2 := h _ (Set.mem_insert_of_mem _ rfl)
    simp [sub_eq_zero] at e1 e2
    have e3 : g.val 0 2 = g.val 0 1 * (g.val 0 1 - 1) / 2 := by
      rw [← e2]; ring
    refine ⟨g.val 0 1, Units.ext ?_⟩
    ext i j
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have b1 := h2 1 0 (by decide)
    have b2 := h2 2 0 (by decide)
    have b3 := h2 2 1 (by decide)
    fin_cases i <;> fin_cases j <;> simp [el_val, mat, a0, a1, a2, b1, b2, b3, e1, e3]

/-- Restriction of polynomial functions on matrices to the group `G`. -/
noncomputable def restr : MvPolynomial (Fin 3 × Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun ij =>
    (!![1, Polynomial.X, Polynomial.C (1 / 2) * (Polynomial.X * (Polynomial.X - 1));
        0, 1, Polynomial.X; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) ij.1 ij.2

lemma restr_eval (p : MvPolynomial (Fin 3 × Fin 3) ℂ) (a : ℂ) :
    (restr p).eval a = MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 => (el a).val ij.1 ij.2) p := by
  have : (Polynomial.aeval a).comp restr =
      MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 => (el a).val ij.1 ij.2) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [restr, el_val, mat]
    ring
  rw [← this]
  simp

lemma restr_surj : Function.Surjective restr := by
  intro q
  refine ⟨Polynomial.aeval (MvPolynomial.X (0, 1)) q, ?_⟩
  rw [← Polynomial.aeval_algHom_apply]
  simp [restr]

lemma restr_ker : RingHom.ker restr = MvPolynomial.vanishingIdeal ℂ (points line) := by
  ext p
  rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · rintro h _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [← restr_eval, h, Polynomial.eval_zero]
  · intro h
    apply Polynomial.funext
    intro a
    rw [restr_eval, Polynomial.eval_zero]
    exact h _ ⟨el a, ⟨a, rfl⟩, rfl⟩

lemma dim_line : dimG line = ((1 : ℕ) : WithBot ℕ∞) := by
  unfold dimG
  rw [← restr_ker,
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective restr_surj).toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  norm_num

/-- The entries of `el a` for a natural number `a`. -/
def natMat (a : ℕ) : Matrix (Fin 3) (Fin 3) ℕ := !![1, a, a.choose 2; 0, 1, a; 0, 0, 1]

lemma el_nat (a : ℕ) (i j : Fin 3) : (el a).val i j = natMat a i j := by
  fin_cases i <;> fin_cases j <;> simp [el_val, mat, natMat, Nat.cast_choose_two]

lemma mem_M {g : GL (Fin 3) ℂ} : g ∈ natPoints line ↔ ∃ a : ℕ, g = el a := by
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    obtain ⟨m, hm⟩ := h 0 1
    refine ⟨m, ?_⟩
    rw [← hm]
    simp [el_val, mat]
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, fun i j => ⟨_, el_nat a i j⟩⟩

lemma M_fg : (natPoints line).FG := by
  refine (Submonoid.fg_iff _).2 ⟨{el 1}, le_antisymm ?_ ?_, Set.finite_singleton _⟩
  · rw [Submonoid.closure_le]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    exact mem_M.2 ⟨1, by simp [hg]⟩
  · intro g hg
    obtain ⟨a, rfl⟩ := mem_M.1 hg
    clear hg
    induction a with
    | zero => rw [Nat.cast_zero, el_zero]; exact Submonoid.one_mem _
    | succ k ih =>
      rw [Nat.cast_succ, ← el_mul]
      exact Submonoid.mul_mem _ ih (Submonoid.subset_closure (by simp))

/-- The submonoid `S` of all `el a` with `a ∈ ℕ` even or `a > 2t+1`. -/
noncomputable def S0 (t : ℕ) : Submonoid (GL (Fin 3) ℂ) where
  carrier := {g | ∃ a : ℕ, (a % 2 = 0 ∨ 2 * t + 1 < a) ∧ g = el a}
  one_mem' := ⟨0, by norm_num, by rw [Nat.cast_zero, el_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by omega, by rw [el_mul, Nat.cast_add]⟩

lemma el_mem_S0 {t a : ℕ} : el a ∈ S0 t ↔ (a % 2 = 0 ∨ 2 * t + 1 < a) := by
  constructor
  · rintro ⟨b, hb, h⟩
    have : a = b := by exact_mod_cast el_inj h
    rwa [this]
  · exact fun h => ⟨a, h, rfl⟩

lemma holes (t : ℕ) : ((natPoints line : Set (GL (Fin 3) ℂ)) \ S0 t) =
    (Finset.range (t + 1)).image (fun i : ℕ => el ((2 * i + 1 : ℕ) : ℂ)) := by
  classical
  ext g
  simp only [Set.mem_sdiff, SetLike.mem_coe, Finset.coe_image, Set.mem_image, Finset.coe_range,
    Set.mem_Iio]
  constructor
  · rintro ⟨hg, hS⟩
    obtain ⟨a, rfl⟩ := mem_M.1 hg
    rw [el_mem_S0] at hS
    refine ⟨a / 2, by omega, ?_⟩
    rw [show 2 * (a / 2) + 1 = a by omega]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨mem_M.2 ⟨_, rfl⟩, by rw [el_mem_S0]; omega⟩

lemma genus_eq (t : ℕ) : genus (natPoints line) (S0 t) = t + 1 := by
  classical
  unfold genus
  rw [holes, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  have : 2 * i + 1 = 2 * j + 1 := by exact_mod_cast el_inj h
  omega

lemma natMat_le {t a : ℕ} (ht : 1 ≤ t) (ha : a ≤ 2 * t + 1) (i j : Fin 3) :
    natMat a i j ≤ (2 * t + 1) * t := by
  have h1 : a ≤ (2 * t + 1) * t := by nlinarith
  have h2 : a.choose 2 ≤ (2 * t + 1) * t := by
    refine (Nat.choose_le_choose 2 ha).trans (le_of_eq ?_)
    rw [Nat.choose_two_right, Nat.add_sub_cancel, show (2 * t + 1) * (2 * t) = (2 * t + 1) * t * 2 by ring]
    simp
  have h3 : 1 ≤ (2 * t + 1) * t := by nlinarith
  fin_cases i <;> fin_cases j <;> simp [natMat] <;> assumption

lemma gen_eq {t : ℕ} (ht : 1 ≤ t) :
    generatingNumber (natPoints line) (S0 t) = (2 * t + 1) * t + 1 := by
  unfold generatingNumber
  have h3 : (2 * t + 1) * t + 1 ∈ {k | 1 ≤ k ∧
      fundamental 3 k ∩ (natPoints line : Set (GL (Fin 3) ℂ)) ⊆ S0 t} := by
    refine ⟨by omega, ?_⟩
    rintro g ⟨hg, hM⟩
    obtain ⟨a, rfl⟩ := mem_M.1 hM
    rcases hg with ⟨-, -, i, j, m, hm, h⟩ | hg
    · refine el_mem_S0.2 (Or.inr ?_)
      by_contra hlt
      have := natMat_le ht (not_lt.1 hlt) i j
      rw [el_nat] at hm
      have : natMat a i j = m := by exact_mod_cast hm
      omega
    · rw [Set.mem_singleton_iff] at hg
      rw [hg]
      exact (S0 t).one_mem
  apply le_antisymm (Nat.sInf_le h3)
  refine le_csInf ⟨_, h3⟩ ?_
  rintro k ⟨-, hk⟩
  by_contra hlt
  have hM : el ((2 * t + 1 : ℕ) : ℂ) ∈ natPoints line := mem_M.2 ⟨_, rfl⟩
  have : el ((2 * t + 1 : ℕ) : ℂ) ∈ S0 t := by
    refine hk ⟨Or.inl ⟨el_unitri _, hM.2, 0, 2, (2 * t + 1).choose 2, ?_, ?_⟩, hM⟩
    · rw [el_nat]; simp [natMat]
    · rw [Nat.choose_two_right, Nat.add_sub_cancel,
        show (2 * t + 1) * (2 * t) = (2 * t + 1) * t * 2 by ring]
      simp
      omega
  rw [el_mem_S0] at this
  omega

lemma el_pow (a : ℂ) (k : ℕ) : el a ^ k = el (k * a) := by
  induction k with
  | zero => simp [el_zero]
  | succ k ih => rw [pow_succ, ih, el_mul]; congr 1; push_cast; ring

/-- `S` is not isomorphic to `M`: `M` is generated by one element and `S` is not. -/
lemma not_iso (t : ℕ) : IsEmpty (S0 t ≃* natPoints line) := by
  refine ⟨fun e => ?_⟩
  let u : natPoints line := ⟨el 1, mem_M.2 ⟨1, by simp⟩⟩
  have hu : ∀ x : natPoints line, ∃ k : ℕ, x = u ^ k := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := mem_M.1 hx
    refine ⟨a, Subtype.ext ?_⟩
    simp only [SubmonoidClass.coe_pow, u]
    rw [el_pow]; simp
  obtain ⟨b, hb, hb'⟩ := (e.symm u).2
  have key : ∀ y : S0 t, ∃ k : ℕ, (y : GL (Fin 3) ℂ) = el ((k * b : ℕ) : ℂ) := by
    intro y
    obtain ⟨k, hk⟩ := hu (e y)
    refine ⟨k, ?_⟩
    have : y = (e.symm u) ^ k := by rw [← map_pow, ← hk, e.symm_apply_apply]
    rw [this, SubmonoidClass.coe_pow, hb', el_pow]; push_cast; rfl
  obtain ⟨i, hi⟩ := key ⟨el (2 : ℕ), 2, by norm_num, rfl⟩
  obtain ⟨j, hj⟩ := key ⟨el (2 * t + 3 : ℕ), 2 * t + 3, by omega, rfl⟩
  have hi' : 2 = i * b := by exact_mod_cast el_inj hi
  have hj' : 2 * t + 3 = j * b := by exact_mod_cast el_inj hj
  have h2 : b ∣ 2 := Dvd.intro_left i hi'.symm
  have h3 : b ∣ 2 * (t + 1) + 1 := by
    rw [show 2 * (t + 1) + 1 = 2 * t + 3 by ring]; exact Dvd.intro_left j hj'.symm
  have : b ∣ 1 := (Nat.dvd_add_right (h2.mul_right _)).1 h3
  have : b = 1 := Nat.dvd_one.1 this
  omega

lemma S0_le (t : ℕ) : S0 t ≤ natPoints line := by
  rintro g ⟨a, -, hg⟩; exact mem_M.2 ⟨a, hg⟩

lemma holes_finite (t : ℕ) : ((natPoints line : Set (GL (Fin 3) ℂ)) \ S0 t).Finite := by
  rw [holes]; exact Finset.finite_toSet _

/-- For this fixed group `G` no linear bound `r_M(S) ≤ C * g_M(S)` holds at all. -/
theorem no_linear_bound (C : ℕ) : ∃ S : Submonoid (GL (Fin 3) ℂ), S ≤ natPoints line ∧
    ((natPoints line : Set (GL (Fin 3) ℂ)) \ S).Finite ∧
      C * genus (natPoints line) S < generatingNumber (natPoints line) S := by
  refine ⟨S0 (C + 1), S0_le _, holes_finite _, ?_⟩
  rw [genus_eq, gen_eq (by omega)]
  nlinarith

/-- The answer to Question 1.10 is negative for general `G`: the lower bound fails. Here `t = 2`,
the holes are `1, 3, 5`, the genus is `3` and the generating number is `11`. -/
theorem solution : ¬ Statement := by
  intro h
  have := (h 3 (by norm_num) line line_over_Q 1 dim_line M_fg (S0 2) (S0_le 2)
    (holes_finite 2) (not_iso 2)).1
  rw [gen_eq (by norm_num), genus_eq] at this
  norm_num at this

end Swarm
