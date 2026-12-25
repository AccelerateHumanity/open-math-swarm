import Mathlib

namespace Swarm

/-- `U(n, ℕ)`: upper triangular unipotent `n × n` matrices with entries in `ℕ`. -/
def U (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {x | (∀ i, x i i = 1) ∧ ∀ i j, j < i → x i j = 0}

/-- The `k`-th fundamental submonoid
`U(n, ℕ)_k = {x ∈ U(n, ℕ) : k ≤ max_{i,j} x_{ij}} ∪ {1_n}` (as a set). -/
def fundamental (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {x | x ∈ U n ∧ ∃ i j, k ≤ x i j} ∪ {1}

/-- `P(n, ℕ)`, with `n = d + 1`: the matrices with natural entries whose first row is
`(1, a_1, …, a_d)` and whose other rows are those of the identity matrix. -/
def P (d : ℕ) : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) :=
  {x | x 0 0 = 1 ∧ ∀ i j, i ≠ 0 → x i j = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i j}

/-- `S` is a unipotent numerical monoid in `M = P(d + 1, ℕ)`:
a submonoid contained in `M` with finite complement in `M`. -/
def IsUnipotentNumericalMonoid (d : ℕ)
    (S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) : Prop :=
  (S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) ⊆ P d ∧
    (P d \ (S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ))).Finite

/-- The generating number `r_M(S)`: the smallest positive integer `k` with
`U(n, ℕ)_k ∩ M ⊆ S`, where `M = P(d + 1, ℕ)`. -/
noncomputable def generatingNumber (d : ℕ)
    (S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) : ℕ :=
  sInf {k | 0 < k ∧ fundamental (d + 1) k ∩ P d ⊆ S}

/-- The conductor `c_M(S) = r_M(S) ^ dim P(n, ℂ)`, where `dim P(d + 1, ℂ) = d`. -/
noncomputable def conductorM (d : ℕ)
    (S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) : ℕ :=
  generatingNumber d S ^ d

/-- The sporadicity `n_M(S) = |{1_n} ∪ (S \ U(n, ℕ)_{r_M(S)})|`. -/
noncomputable def sporadicityM (d : ℕ)
    (S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) : ℕ :=
  ({1} ∪ ((S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) \
    fundamental (d + 1) (generatingNumber d S))).ncard

/-- The map `φ` sending a matrix to `(a_{12}, …, a_{1n}) ∈ ℕ^{n-1}`. -/
def phi (d : ℕ) (x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) : Fin d → ℕ :=
  fun j => x 0 j.succ

/-- `c(T) = |{a ∈ ℕ^d : a ≤ b for some b ∈ H(T)}|`, where `H(T) = ℕ^d \ T` is the hole set
and `≤` is the componentwise order. -/
noncomputable def c {d : ℕ} (T : Set (Fin d → ℕ)) : ℕ :=
  {a : Fin d → ℕ | ∃ b ∈ Tᶜ, a ≤ b}.ncard

/-- `n(T) = |{a ∈ T : a ≤ b for some b ∈ H(T)}|`. -/
noncomputable def n {d : ℕ} (T : Set (Fin d → ℕ)) : ℕ :=
  {a : Fin d → ℕ | a ∈ T ∧ ∃ b ∈ Tᶜ, a ≤ b}.ncard

/-- Conjecture 1.9 of M. B. Can and N. Sakran, "On Generalized Wilf Conjectures"
(arXiv:2306.05530). Let `M = P(n, ℕ)`, `n = d + 1 ≥ 2`, and let `S` be a unipotent numerical
monoid in `M`. Then `c_M(S) / c(φ(S)) ≤ n_M(S) / n(φ(S))`.
The quotients are quotients of rational numbers. For `S ≠ M` both denominators are positive
(theorem `denominators_pos` below). For `S = M` both are zero, the printed quotients are
undefined, and the inequality here reads `0 ≤ 0`. -/
def Statement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ),
    IsUnipotentNumericalMonoid d S →
      (conductorM d S : ℚ) / (c (phi d '' S) : ℚ) ≤
        (sporadicityM d S : ℚ) / (n (phi d '' S) : ℚ)

/-- The inverse of `φ` on `P(d + 1, ℕ)`. -/
def mat (d : ℕ) (a : Fin d → ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ :=
  fun i j => if i = 0 then (Fin.cons 1 a : Fin (d + 1) → ℕ) j else if i = j then 1 else 0

lemma mat_mem (d : ℕ) (a : Fin d → ℕ) : mat d a ∈ P d := by
  refine ⟨by simp [mat], fun i j hi => by simp [mat, hi, Matrix.one_apply]⟩

lemma phi_mat (d : ℕ) (a : Fin d → ℕ) : phi d (mat d a) = a := by
  funext j; simp [phi, mat]

lemma mat_phi {d : ℕ} {x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (hx : x ∈ P d) :
    mat d (phi d x) = x := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [mat, hx.1]
    · simp [mat, phi]
  · rw [hx.2 i j hi]; simp [mat, hi, Matrix.one_apply]

lemma P_subset_U {d : ℕ} {x : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (hx : x ∈ P d) :
    x ∈ U (d + 1) := by
  constructor
  · intro i
    by_cases hi : i = 0
    · subst hi; exact hx.1
    · rw [hx.2 i i hi]; simp
  · intro i j hij
    have hi : i ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero j)
    rw [hx.2 i j hi]; exact Matrix.one_apply_ne hij.ne'

lemma mat_zero (d : ℕ) : mat d 0 = 1 := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [mat]
    · simp [mat, (Fin.succ_ne_zero j).symm]
  · simp [mat, hi, Matrix.one_apply]

lemma mem_image_iff {d : ℕ} {S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)}
    (hS : IsUnipotentNumericalMonoid d S) (a : Fin d → ℕ) :
    a ∈ phi d '' S ↔ mat d a ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mat_phi (hS.1 hx)]; exact hx
  · intro h; exact ⟨_, h, phi_mat d a⟩

lemma holes_finite {d : ℕ} {S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)}
    (hS : IsUnipotentNumericalMonoid d S) : ((phi d '' S)ᶜ).Finite := by
  refine (hS.2.image (phi d)).subset ?_
  intro a ha
  exact ⟨mat d a, ⟨mat_mem d a, fun h => ha ((mem_image_iff hS a).2 h)⟩, phi_mat d a⟩

/-- Every hole has all coordinates `< r_M(S)`, and `r_M(S) > 0`. -/
lemma gen_spec {d : ℕ} {S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)}
    (hS : IsUnipotentNumericalMonoid d S) :
    0 < generatingNumber d S ∧ ∀ a ∈ (phi d '' S)ᶜ, ∀ j, a j < generatingNumber d S := by
  have hne : {k | 0 < k ∧ fundamental (d + 1) k ∩ P d ⊆ S}.Nonempty := by
    obtain ⟨B, hB⟩ := (holes_finite hS).bddAbove
    refine ⟨(∑ j, B j) + 2, by omega, ?_⟩
    rintro x ⟨hx | hx, hxP⟩
    · obtain ⟨_, i, j, hij⟩ := hx
      by_contra hxS
      have hh : phi d x ∈ (phi d '' S)ᶜ := fun h => hxS (by
        have := (mem_image_iff hS _).1 h
        rwa [mat_phi hxP] at this)
      have hle := hB hh
      by_cases hi : i = 0
      · subst hi
        revert hij
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [hxP.1]; omega
        · intro hij
          have h1 : x 0 j.succ ≤ B j := hle j
          have h2 : B j ≤ ∑ j, B j :=
            Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
      · rw [hxP.2 i j hi, Matrix.one_apply] at hij
        split_ifs at hij <;> omega
    · rw [Set.mem_singleton_iff.1 hx]; exact S.one_mem
  have hm := Nat.sInf_mem hne
  refine ⟨hm.1, fun a ha j => ?_⟩
  by_contra hlt
  apply ha
  rw [mem_image_iff hS]
  refine hm.2 ⟨Or.inl ⟨P_subset_U (mat_mem d a), 0, j.succ, ?_⟩, mat_mem d a⟩
  have : mat d a 0 j.succ = a j := by simp [mat]
  rw [this]; exact not_lt.1 hlt

/-- The box `[0, k)^d`. -/
def box (d k : ℕ) : Set (Fin d → ℕ) := {a | ∀ j, a j < k}

lemma box_eq (d k : ℕ) :
    box d k = ((Fintype.piFinset fun _ : Fin d => Finset.range k : Finset (Fin d → ℕ)) :
      Set (Fin d → ℕ)) := by
  ext a; simp [box]

lemma box_finite (d k : ℕ) : (box d k).Finite := by
  rw [box_eq]; exact Finset.finite_toSet _

lemma box_ncard (d k : ℕ) : (box d k).ncard = k ^ d := by
  rw [box_eq, Set.ncard_coe_finset]; simp

/-- The sporadic elements correspond to the elements of `φ(S)` in the box. -/
lemma sporadic_eq {d : ℕ} {S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)}
    (hS : IsUnipotentNumericalMonoid d S) :
    sporadicityM d S = (box d (generatingNumber d S) \ (phi d '' S)ᶜ).ncard := by
  have hr := (gen_spec hS).1
  unfold sporadicityM
  generalize generatingNumber d S = r at hr ⊢
  have hinj : Function.Injective (mat d) := fun a b h => by
    rw [← phi_mat d a, h, phi_mat]
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext x
  constructor
  · rintro (hx | ⟨hxS, hxU⟩)
    · rw [Set.mem_singleton_iff.1 hx]
      refine ⟨0, ⟨fun j => hr, fun h => h ?_⟩, mat_zero d⟩
      rw [mem_image_iff hS, mat_zero]; exact S.one_mem
    · refine ⟨phi d x, ⟨fun j => ?_, fun h => h ⟨x, hxS, rfl⟩⟩, mat_phi (hS.1 hxS)⟩
      by_contra hlt
      exact hxU (Or.inl ⟨P_subset_U (hS.1 hxS), 0, j.succ, not_lt.1 hlt⟩)
  · rintro ⟨a, ⟨hab, haT⟩, rfl⟩
    have haS : mat d a ∈ S := (mem_image_iff hS a).1 (not_not.1 haT)
    by_cases h1 : mat d a = 1
    · exact Or.inl h1
    refine Or.inr ⟨haS, ?_⟩
    rintro (⟨_, i, j, hij⟩ | h)
    · have hr2 : 2 ≤ r := by
        by_contra hlt
        apply h1
        have : a = 0 := by
          funext j
          have := hab j
          simp only [Pi.zero_apply]; omega
        rw [this, mat_zero]
      by_cases hi : i = 0
      · subst hi
        revert hij
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [(mat_mem d a).1]; omega
        · have h3 : mat d a 0 j.succ = a j := by simp [mat]
          have := hab j
          rw [h3]; omega
      · rw [(mat_mem d a).2 i j hi, Matrix.one_apply] at hij
        split_ifs at hij <;> omega
    · exact h1 h

lemma n_eq {d : ℕ} (T : Set (Fin d → ℕ)) :
    n T = ({a : Fin d → ℕ | ∃ b ∈ Tᶜ, a ≤ b} \ Tᶜ).ncard := by
  unfold n
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_compl_iff, not_not]
  tauto

lemma down_subset_box {d : ℕ} {S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)}
    (hS : IsUnipotentNumericalMonoid d S) :
    {a : Fin d → ℕ | ∃ b ∈ (phi d '' S)ᶜ, a ≤ b} ⊆ box d (generatingNumber d S) := by
  rintro a ⟨b, hb, hab⟩ j
  exact lt_of_le_of_lt (hab j) ((gen_spec hS).2 b hb j)

/-- If `S ≠ M`, the two denominators in the conjecture are positive. -/
theorem denominators_pos {d : ℕ} {S : Submonoid (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)}
    (hS : IsUnipotentNumericalMonoid d S)
    (hne : (S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) ≠ P d) :
    0 < c (phi d '' S) ∧ 0 < n (phi d '' S) := by
  obtain ⟨x, hxP, hxS⟩ : ∃ x ∈ P d, x ∉ S := by
    by_contra h
    push Not at h
    exact hne (Set.Subset.antisymm hS.1 h)
  have hh : phi d x ∈ (phi d '' S)ᶜ := fun h => hxS (by
    have := (mem_image_iff hS _).1 h
    rwa [mat_phi hxP] at this)
  have hfin := (box_finite d _).subset (down_subset_box hS)
  have h0 : (0 : Fin d → ℕ) ∈ phi d '' S := by
    rw [mem_image_iff hS, mat_zero]; exact S.one_mem
  have hle : (0 : Fin d → ℕ) ≤ phi d x := fun j => Nat.zero_le _
  constructor
  · exact (Set.ncard_pos hfin).2 ⟨0, _, hh, hle⟩
  · exact (Set.ncard_pos (hfin.subset (Set.ofPred_subset_ofPred.2 fun _ ha => ha.2))).2 ⟨0, h0, _, hh, hle⟩

theorem solution : Statement := by
  intro d _ S hS
  by_cases hne : (S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) = P d
  · have hempty : (phi d '' (S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)))ᶜ = ∅ := by
      rw [Set.compl_empty_iff, Set.eq_univ_iff_forall]
      intro a
      exact ⟨mat d a, by rw [hne]; exact mat_mem d a, phi_mat d a⟩
    simp [c, n, hempty]
  obtain ⟨hc, hn⟩ := denominators_pos hS hne
  have hHD : (phi d '' (S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)))ᶜ ⊆
      {a : Fin d → ℕ | ∃ b ∈ (phi d '' S)ᶜ, a ≤ b} := fun a ha => ⟨a, ha, le_rfl⟩
  have hDB := down_subset_box hS
  have hfin := holes_finite hS
  have e1 := Set.ncard_sdiff_add_ncard_of_subset hHD ((box_finite d _).subset hDB)
  have e2 := Set.ncard_sdiff_add_ncard_of_subset (hHD.trans hDB) (box_finite d _)
  have e3 := Set.ncard_le_ncard hDB (box_finite d _)
  rw [← n_eq] at e1
  rw [← sporadic_eq hS, box_ncard] at e2
  rw [box_ncard] at e3
  change n (phi d '' S) + _ = c (phi d '' S) at e1
  change c (phi d '' S) ≤ _ at e3
  change _ = conductorM d S at e2
  change _ ≤ conductorM d S at e3
  generalize ((phi d '' (S : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)))ᶜ).ncard = g at e1 e2
  rw [div_le_div_iff₀ (by exact_mod_cast hc) (by exact_mod_cast hn)]
  norm_cast
  rw [← e1, ← e2]
  rw [← e1, ← e2] at e3
  have : n (phi d '' S) ≤ sporadicityM d S := by omega
  nlinarith [Nat.mul_le_mul_left g this]

end Swarm
