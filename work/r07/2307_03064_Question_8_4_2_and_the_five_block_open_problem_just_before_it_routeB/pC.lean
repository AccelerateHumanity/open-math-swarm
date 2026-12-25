import Mathlib
namespace Swarm
open Matrix Finset Filter Topology

/-! ### Casimir elements -/
section LemC
variable {N : ℕ} {R : Type*} [Ring R] [Algebra ℂ R]

/-- sum of squares of (trace of powers minus prescribed values) -/
noncomputable def cas (L : ℕ) (h : ℕ → ℝ) (T : Matrix (Fin N) (Fin N) R) : R :=
  ∑ j ∈ range L, (trace (T ^ j) - algebraMap ℂ R (h j)) ^ 2

lemma map_cas {R' : Type*} [Ring R'] [Algebra ℂ R'] (f : R →ₐ[ℂ] R') (L : ℕ) (h : ℕ → ℝ)
    (T : Matrix (Fin N) (Fin N) R) : f (cas L h T) = cas L h (T.map f) := by
  simp only [cas, map_sum, map_pow, map_sub, AlgHom.commutes]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (T.map f) ^ j = (T ^ j).map f := by
    have := (map_pow (f.mapMatrix (m := Fin N)) T j).symm
    simpa using this
  rw [this]
  simp [trace, map_sum]

lemma comm_pow (T : Matrix (Fin N) (Fin N) R) (ε : ℂ)
    (h : ∀ a b c d, T a b * T c d - T c d * T a b =
      ε • ((if b = c then T a d else 0) - (if a = d then T c b else 0))) (j : ℕ) (a b c d : Fin N) :
    T a b * (T ^ j) c d - (T ^ j) c d * T a b =
      ε • ((if b = c then (T ^ j) a d else 0) - (if a = d then (T ^ j) c b else 0)) := by
  induction j generalizing c d with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h1 : c = d <;> by_cases h2 : b = c <;> by_cases h3 : a = d <;> simp_all
    all_goals (intro h; simp_all)
  | succ j ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have : ∀ e, T a b * ((T ^ j) c e * T e d) - (T ^ j) c e * T e d * T a b
        = (T a b * (T ^ j) c e - (T ^ j) c e * T a b) * T e d
          + (T ^ j) c e * (T a b * T e d - T e d * T a b) := by intro e; noncomm_ring
    simp only [this, ih, h, Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm,
      ← Finset.smul_sum, ← smul_add]
    congr 1
    simp only [sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e1 : ∀ (p : Prop) [Decidable p] (f : Fin N → R),
        (∑ x, if p then f x else 0) = if p then ∑ x, f x else 0 := by
      intro p _ f; split_ifs <;> simp
    rw [e1, e1]
    abel

lemma comm_cas (T : Matrix (Fin N) (Fin N) R) (ε : ℂ)
    (h : ∀ a b c d, T a b * T c d - T c d * T a b =
      ε • ((if b = c then T a d else 0) - (if a = d then T c b else 0)))
    (L : ℕ) (g : ℕ → ℝ) (a b : Fin N) : Commute (T a b) (cas L g T) := by
  refine Commute.sum_right _ _ _ fun j _ => Commute.pow_right (Commute.sub_right ?_ ?_) _
  · rw [commute_iff_eq, ← sub_eq_zero, trace, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    simp only [diag_apply, comm_pow T ε h, ← Finset.smul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, smul_zero]
  · exact (Algebra.commutes _ _).symm

lemma commute_cas_of (x : R) (T : Matrix (Fin N) (Fin N) R) (h : ∀ a b, Commute x (T a b))
    (L : ℕ) (g : ℕ → ℝ) : Commute x (cas L g T) := by
  have hp : ∀ j a b, Commute x ((T ^ j) a b) := by
    intro j
    induction j with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ j ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Commute.sum_right _ _ _ fun e _ => (ih a e).mul_right (h e b)
  refine Commute.sum_right _ _ _ fun j _ => Commute.pow_right (Commute.sub_right ?_ ?_) _
  · exact Commute.sum_right _ _ _ fun e _ => hp j e e
  · exact (Algebra.commutes _ _).symm

omit [Algebra ℂ R] in
lemma trace_pow_star [StarRing R] (T : Matrix (Fin N) (Fin N) R) (hT : Tᴴ = T) (j : ℕ) :
    star (trace (T ^ j)) = trace (T ^ j) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, hT]

/-- equal spectra from power sums -/
lemma eig_eq (M H : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) (hH : H.IsHermitian)
    (h : ∀ j < 2 * N + 1, trace (M ^ j) = trace (H ^ j)) : hM.eigenvalues = hH.eigenvalues := by
  have tp : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) (j : ℕ),
      trace (M ^ j) = ∑ i, ((hM.eigenvalues i : ℂ)) ^ j := by
    intro M hM j
    conv_lhs => rw [hM.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, trace_diagonal]
    simp
  have poly : ∀ p : Polynomial ℂ, p.natDegree < 2 * N + 1 →
      ∑ i, p.eval (hM.eigenvalues i : ℂ) = ∑ i, p.eval (hH.eigenvalues i : ℂ) := by
    intro p hp
    simp only [Polynomial.eval_eq_sum_range' hp]
    rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← tp M hM, ← tp H hH, h j (Finset.mem_range.1 hj)]
  rw [hM.eigenvalues_eq_eigenvalues_iff hH, hM.charpoly_eq, hH.charpoly_eq]
  set f : Fin N → ℂ := fun i => (hM.eigenvalues i : ℂ) with hf
  set g : Fin N → ℂ := fun i => (hH.eigenvalues i : ℂ) with hg
  have hms : univ.val.map f = univ.val.map g := by
    ext c
    let s : Finset ℂ := insert c (univ.image f ∪ univ.image g)
    have hcs : c ∈ s := Finset.mem_insert_self _ _
    have hcard : s.card ≤ 2 * N + 1 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have h1 := Finset.card_union_le (univ.image f) (univ.image g)
      have h2 := Finset.card_image_le (s := (univ : Finset (Fin N))) (f := f)
      have h3 := Finset.card_image_le (s := (univ : Finset (Fin N))) (f := g)
      simp only [Finset.card_univ, Fintype.card_fin] at h2 h3
      omega
    let p := Lagrange.basis s id c
    have hpd : p.natDegree < 2 * N + 1 := by
      have h1 : p.natDegree = s.card - 1 :=
        Lagrange.natDegree_basis (Function.injective_id.injOn) hcs
      have h2 : 0 < s.card := Finset.card_pos.2 ⟨c, hcs⟩
      omega
    have ev : ∀ x ∈ s, p.eval x = if c = x then 1 else 0 := by
      intro x hx
      split_ifs with h
      · subst h
        exact Lagrange.eval_basis_self (v := id) (Function.injective_id.injOn) hcs
      · exact Lagrange.eval_basis_of_ne (v := id) h hx
    have h1 := poly p hpd
    have e1 : ∀ i, p.eval (f i) = if c = f i then 1 else 0 := fun i => ev _ (by simp [s])
    have e2 : ∀ i, p.eval (g i) = if c = g i then 1 else 0 := fun i => ev _ (by simp [s])
    change ∑ i, p.eval (f i) = ∑ i, p.eval (g i) at h1
    simp only [e1, e2, Finset.sum_boole] at h1
    rw [Multiset.count_map, Multiset.count_map]
    exact_mod_cast h1
  have := congrArg (fun m : Multiset ℂ => (m.map (fun a => Polynomial.X - Polynomial.C a)).prod) hms
  simpa [Multiset.map_map, Function.comp_def] using this
end LemC
end Swarm
