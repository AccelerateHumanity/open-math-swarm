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

/-- The sporadicity `n_M(S) = |{1_n} ∪ (S \ U(n, ℕ)_{r_M(S)})|`. -/
noncomputable def sporadicity {n : ℕ} (M S : Submonoid (GL (Fin n) ℂ)) : ℕ :=
  Set.ncard ({1} ∪ ((S : Set (GL (Fin n) ℂ)) \ fundamental n (generatingNumber M S)))

/-- The embedding dimension `e(S)`: the least cardinality of a finite generating set of the
monoid `S`. -/
noncomputable def embeddingDim {n : ℕ} (S : Submonoid (GL (Fin n) ℂ)) : ℕ :=
  sInf {m | ∃ A : Finset (GL (Fin n) ℂ), A.card = m ∧
    Submonoid.closure (A : Set (GL (Fin n) ℂ)) = S}

/-- The Unipotent Wilf Conjecture, Conjecture 1.5 of M. B. Can and N. Sakran, "On Generalized Wilf
Conjectures", arXiv:2306.05530. Let `G` be a closed subgroup, defined over `ℚ`, of the group
`U(n, ℂ)` of upper triangular unipotent matrices, let `d` be its dimension, and assume that the
monoid `M = G_ℕ` is finitely generated. If `S` is a submonoid of `M` with finite complement in `M`
and `S` is not isomorphic to `M` (the convention of the paper's introduction), then `d * c_M(S) ≤ e(S) * n_M(S)`, where `c_M(S) = r_M(S) ^ d`. -/
def Statement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ G : Subgroup (GL (Fin n) ℂ), IsUnipotentGroupOverQ G →
    ∀ d : ℕ, dimG G = d → (natPoints G).FG →
      ∀ S : Submonoid (GL (Fin n) ℂ), S ≤ natPoints G →
        ((natPoints G : Set (GL (Fin n) ℂ)) \ S).Finite → IsEmpty (S ≃* natPoints G) →
          d * generatingNumber (natPoints G) S ^ d ≤
            embeddingDim S * sporadicity (natPoints G) S

/-! ### The counterexample: `G = {(1, a, 2a; 0, 1, 0; 0, 0, 1)}`, `S = {a ∈ ℕ, a ≠ 1}` -/

/-- The matrix with first row `(1, a, 2a)` and otherwise equal to the identity. -/
def mat (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, a, 2 * a; 0, 1, 0; 0, 0, 1]

lemma mat_mul (a b : ℂ) : mat a * mat b = mat (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mat_zero : mat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

/-- `mat a` as an invertible matrix. -/
def el (a : ℂ) : GL (Fin 3) ℂ :=
  ⟨mat a, mat (-a), by rw [mat_mul, add_neg_cancel, mat_zero],
    by rw [mat_mul, neg_add_cancel, mat_zero]⟩

lemma el_val (a : ℂ) : (el a).val = mat a := rfl

lemma el_mul (a b : ℂ) : el a * el b = el (a + b) := Units.ext (mat_mul a b)

lemma el_zero : el 0 = 1 := Units.ext mat_zero

lemma el_inj {a b : ℂ} (h : el a = el b) : a = b := by
  have := congrArg (fun g : GL (Fin 3) ℂ => g.val 0 1) h
  simpa [el_val, mat] using this

/-- The line `G`. -/
def line : Subgroup (GL (Fin 3) ℂ) where
  carrier := Set.range el
  one_mem' := ⟨0, el_zero⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (el_mul a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, eq_inv_of_mul_eq_one_left (by rw [el_mul, neg_add_cancel, el_zero])⟩

lemma mem_line {g : GL (Fin 3) ℂ} : g ∈ line ↔ ∃ a, el a = g := Iff.rfl

lemma el_unitri (a : ℂ) : IsUnitriangular (el a) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> simp [el_val, mat]
  · fin_cases i <;> fin_cases j <;> simp [el_val, mat] at h ⊢

lemma line_over_Q : IsUnipotentGroupOverQ line := by
  refine ⟨{MvPolynomial.X (1, 2), MvPolynomial.X (0, 2) - 2 * MvPolynomial.X (0, 1)},
    fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl⟩
    refine ⟨el_unitri a, ?_⟩
    rintro p (rfl | rfl) <;> simp [el_val, mat]
  · rintro ⟨⟨h1, h2⟩, h⟩
    have e1 := h _ (Set.mem_insert _ _)
    have e2 := h _ (Set.mem_insert_of_mem _ rfl)
    simp [sub_eq_zero] at e1 e2
    refine ⟨g.val 0 1, Units.ext ?_⟩
    ext i j
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have b1 := h2 1 0 (by decide)
    have b2 := h2 2 0 (by decide)
    have b3 := h2 2 1 (by decide)
    fin_cases i <;> fin_cases j <;> simp [el_val, mat, *]

/-- Restriction of polynomial functions on matrices to the line. -/
noncomputable def restr : MvPolynomial (Fin 3 × Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun ij =>
    (!![1, Polynomial.X, 2 * Polynomial.X; 0, 1, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) ij.1 ij.2

lemma restr_eval (p : MvPolynomial (Fin 3 × Fin 3) ℂ) (a : ℂ) :
    (restr p).eval a = MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 => (el a).val ij.1 ij.2) p := by
  have : (Polynomial.aeval a).comp restr =
      MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 => (el a).val ij.1 ij.2) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [restr, el_val, mat]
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

lemma mem_M {g : GL (Fin 3) ℂ} : g ∈ natPoints line ↔ ∃ a : ℕ, g = el a := by
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    obtain ⟨m, hm⟩ := h 0 1
    refine ⟨m, ?_⟩
    rw [← hm]
    simp [el_val, mat]
  · rintro ⟨a, rfl⟩
    refine ⟨⟨a, rfl⟩, fun i j => ?_⟩
    refine ⟨(!![1, a, 2 * a; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℕ) i j, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [el_val, mat]

lemma M_fg : (natPoints line).FG := by
  refine (Submonoid.fg_iff _).2 ⟨{el 1}, le_antisymm ?_ ?_, Set.finite_singleton _⟩
  · rw [Submonoid.closure_le]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    exact mem_M.2 ⟨1, by simp [hg]⟩
  · intro g hg
    obtain ⟨a, rfl⟩ := mem_M.1 hg
    induction a with
    | zero => rw [Nat.cast_zero, el_zero]; exact Submonoid.one_mem _
    | succ k ih =>
      rw [Nat.cast_succ, ← el_mul]
      exact Submonoid.mul_mem _ (ih (mem_M.2 ⟨k, rfl⟩)) (Submonoid.subset_closure (by simp))

/-- The submonoid `S` of all `el a` with `a ∈ ℕ` and `a ≠ 1`. -/
def S0 : Submonoid (GL (Fin 3) ℂ) where
  carrier := {g | ∃ a : ℕ, a ≠ 1 ∧ g = el a}
  one_mem' := ⟨0, by norm_num, by rw [Nat.cast_zero, el_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by omega, by rw [el_mul, Nat.cast_add]⟩

lemma mem_S0 {g : GL (Fin 3) ℂ} : g ∈ S0 ↔ ∃ a : ℕ, a ≠ 1 ∧ g = el a := Iff.rfl

lemma el_one_not_mem : el 1 ∉ S0 := by
  rintro ⟨a, ha, h⟩
  have := el_inj h
  exact ha (by exact_mod_cast this.symm)

lemma S0_gen : Submonoid.closure (({el 2, el 3} : Finset (GL (Fin 3) ℂ)) :
    Set (GL (Fin 3) ℂ)) = S0 := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    intro g hg
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
  · rintro g ⟨a, ha, rfl⟩
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      rcases Nat.lt_or_ge a 4 with h | h
      · interval_cases a
        · rw [Nat.cast_zero, el_zero]; exact Submonoid.one_mem _
        · exact absurd rfl ha
        · exact Submonoid.subset_closure (by simp)
        · exact Submonoid.subset_closure (by simp)
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ a by omega)
        rw [Nat.cast_add, ← el_mul]
        exact Submonoid.mul_mem _ (ih b (by omega) (by omega))
          (Submonoid.subset_closure (by simp))

lemma el_mem_fund {a k : ℕ} (h : k ≤ 2 * a) : el a ∈ fundamental 3 k := by
  refine Or.inl ⟨el_unitri _, (mem_M.2 ⟨a, rfl⟩).2, 0, 2, 2 * a, ?_, h⟩
  simp [el_val, mat]

lemma gen_eq : generatingNumber (natPoints line) S0 = 3 := by
  unfold generatingNumber
  have h3 : 3 ∈ {k | 1 ≤ k ∧
      fundamental 3 k ∩ (natPoints line : Set (GL (Fin 3) ℂ)) ⊆ S0} := by
    refine ⟨by norm_num, ?_⟩
    rintro g ⟨hg, hM⟩
    obtain ⟨a, rfl⟩ := mem_M.1 hM
    refine ⟨a, ?_, rfl⟩
    rintro rfl
    rcases hg with ⟨-, -, i, j, m, hm, h⟩ | hg
    · have key : ∀ i j, ∃ l : ℕ, l ≤ 2 ∧ (el ((1 : ℕ) : ℂ)).val i j = l := by
        intro i j
        refine ⟨(!![1, 1, 2; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℕ) i j, ?_, ?_⟩
        · fin_cases i <;> fin_cases j <;> simp
        · fin_cases i <;> fin_cases j <;> simp [el_val, mat]
      obtain ⟨l, hl, hl'⟩ := key i j
      rw [hm] at hl'
      have : m = l := by exact_mod_cast hl'
      omega
    · have h1 : el ((1 : ℕ) : ℂ) = el 0 := by rw [el_zero]; exact hg
      simpa using el_inj h1
  apply le_antisymm (Nat.sInf_le h3)
  refine le_csInf ⟨3, h3⟩ ?_
  rintro k ⟨-, hk⟩
  by_contra hlt
  have : el ((1 : ℕ) : ℂ) ∈ S0 :=
    hk ⟨el_mem_fund (by omega), mem_M.2 ⟨1, rfl⟩⟩
  exact el_one_not_mem (by simpa using this)

lemma spor_eq : sporadicity (natPoints line) S0 = 1 := by
  unfold sporadicity
  rw [gen_eq]
  have : ({1} ∪ ((S0 : Set (GL (Fin 3) ℂ)) \ fundamental 3 3)) = {1} := by
    apply Set.union_eq_self_of_subset_right
    rintro g ⟨⟨a, ha, rfl⟩, hg⟩
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp [el_zero]
    · exact absurd (el_mem_fund (by omega)) hg
  rw [this, Set.ncard_singleton]

lemma emb_le : embeddingDim S0 ≤ 2 := by
  have h : ({el 2, el 3} : Finset (GL (Fin 3) ℂ)).card ∈
      {m | ∃ A : Finset (GL (Fin 3) ℂ), A.card = m ∧
        Submonoid.closure (A : Set (GL (Fin 3) ℂ)) = S0} := ⟨_, rfl, S0_gen⟩
  exact (Nat.sInf_le h).trans Finset.card_le_two

lemma el_pow (a : ℂ) (k : ℕ) : el a ^ k = el (k * a) := by
  induction k with
  | zero => simp [el_zero]
  | succ k ih => rw [pow_succ, ih, el_mul]; congr 1; push_cast; ring

/-- `S0` is not isomorphic to `M`: `M` is generated by one element and `S0` is not. -/
lemma not_iso : IsEmpty (S0 ≃* natPoints line) := by
  refine ⟨fun e => ?_⟩
  let u : natPoints line := ⟨el 1, mem_M.2 ⟨1, by simp⟩⟩
  have hu : ∀ x : natPoints line, ∃ k : ℕ, x = u ^ k := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := mem_M.1 hx
    refine ⟨a, Subtype.ext ?_⟩
    simp only [SubmonoidClass.coe_pow, u]
    rw [el_pow]; simp
  obtain ⟨b, hb, hb'⟩ := (e.symm u).2
  have key : ∀ y : S0, ∃ k : ℕ, (y : GL (Fin 3) ℂ) = el ((k * b : ℕ) : ℂ) := by
    intro y
    obtain ⟨k, hk⟩ := hu (e y)
    refine ⟨k, ?_⟩
    have : y = (e.symm u) ^ k := by rw [← map_pow, ← hk, e.symm_apply_apply]
    rw [this, SubmonoidClass.coe_pow, hb', el_pow]; push_cast; rfl
  obtain ⟨i, hi⟩ := key ⟨el (2 : ℕ), 2, by norm_num, rfl⟩
  obtain ⟨j, hj⟩ := key ⟨el (3 : ℕ), 3, by norm_num, rfl⟩
  have hi' : 2 = i * b := by exact_mod_cast el_inj hi
  have hj' : 3 = j * b := by exact_mod_cast el_inj hj
  have : b ∣ 1 := (Nat.dvd_add_right (Dvd.intro_left i hi'.symm)).1 (Dvd.intro_left j hj'.symm : b ∣ 2 + 1)
  exact hb (Nat.dvd_one.1 this)

/-- Conjecture 1.5 is false as stated for arbitrary closed subgroups `G` of `U(n, ℂ)`. -/
theorem solution : ¬ Statement := by
  intro h
  have hfin : ((natPoints line : Set (GL (Fin 3) ℂ)) \ S0).Finite := by
    apply (Set.finite_singleton (el 1)).subset
    rintro g ⟨hg, hS⟩
    obtain ⟨a, rfl⟩ := mem_M.1 hg
    by_cases ha : a = 1
    · simp [ha]
    · exact absurd ⟨a, ha, rfl⟩ hS
  have := h 3 (by norm_num) line line_over_Q 1 dim_line M_fg S0
    (by rintro g ⟨a, -, hg⟩; exact mem_M.2 ⟨a, hg⟩) hfin not_iso
  rw [gen_eq, spor_eq] at this
  have := emb_le
  omega

#print axioms solution

end Swarm
