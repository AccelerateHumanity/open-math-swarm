import Mathlib

namespace Swarm
open MvPolynomial

/-- Hivert–Thiéry operator. -/
noncomputable def hitOp (n : ℕ) (α : ℂ) (k : ℕ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  ∑ i : Fin n, (LinearMap.mulLeft ℂ (X i ^ k) +
    α • (LinearMap.mulLeft ℂ (X i ^ (k + 1))).comp (pderiv i).toLinearMap)

/-- The Euler operator in one variable, `z_i ∂_i`. -/
noncomputable def th {n : ℕ} (i : Fin n) : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
  (X i : MvPolynomial (Fin n) ℂ) • pderiv i

lemma th_X {n : ℕ} (i j : Fin n) : th i (X j) = if i = j then X i else 0 := by
  classical
  simp only [th, Derivation.smul_apply, pderiv_X, smul_eq_mul, Pi.single_apply]
  split_ifs with h h' h' <;> simp_all

lemma th_monomial {n : ℕ} (i : Fin n) (a : Fin n →₀ ℕ) (c : ℂ) :
    th i (monomial a c) = (a i : ℂ) • monomial a c := by
  classical
  simp only [th, Derivation.smul_apply, pderiv_monomial, smul_eq_mul]
  rw [X, monomial_mul, smul_monomial]
  by_cases h : a i = 0
  · simp [h]
  · have : Finsupp.single i 1 + (a - Finsupp.single i 1) = a := by
      ext j
      by_cases hj : i = j
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, hj]
    rw [this]; congr 1; simp [mul_comm]

/-- The shifted divergence. -/
noncomputable def dl {n : ℕ} (m : Fin n → ℕ) (α : ℂ) :
    (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  ∑ i : Fin n, ((1 + α * m i) • LinearMap.proj i + α • (th i).toLinearMap.comp (LinearMap.proj i))

lemma dl_apply {n : ℕ} (m : Fin n → ℕ) (α : ℂ) (u : Fin n → MvPolynomial (Fin n) ℂ) :
    dl m α u = ∑ i, ((1 + α * m i) • u i + α • th i (u i)) := by
  simp [dl, LinearMap.sum_apply]

/-- The module of vectors `(q(z_1),…,q(z_n))`, `q ∈ t·P[t]`. -/
noncomputable def LL (n : ℕ) : Submodule (MvPolynomial (Fin n) ℂ) (Fin n → MvPolynomial (Fin n) ℂ) where
  carrier := {u | ∃ q : Polynomial (MvPolynomial (Fin n) ℂ), q.coeff 0 = 0 ∧ ∀ i, u i = q.eval (X i)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨q, h, hq⟩ ⟨r, h', hr⟩
    exact ⟨q + r, by simp [h, h'], by simp [hq, hr]⟩
  smul_mem' := by
    rintro c u ⟨q, h, hq⟩
    exact ⟨Polynomial.C c * q, by simp [h], by simp [hq]⟩

noncomputable def NN {n : ℕ} (m : Fin n → ℕ) (α : ℂ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  ((LL n).restrictScalars ℂ).map (dl m α)

def Good (n : ℕ) (α : ℂ) : Prop := ∀ r s : ℕ, 1 ≤ r → r ≤ n → r ≤ s → (r : ℂ) + α * s ≠ 0

noncomputable def QQ {n : ℕ} (j : ℕ) : MvPolynomial (Fin n) ℂ := ∏ i : Fin n with i.val < j, X i

noncomputable def GG {n : ℕ} (j : ℕ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  LinearMap.range (LinearMap.mulLeft ℂ (QQ (n := n) j))

lemma mem_GG {n : ℕ} (j : ℕ) (f) : f ∈ GG (n := n) j ↔ ∃ g, QQ j * g = f := by
  simp [GG]

lemma QQ_succ {n : ℕ} (j : Fin n) : QQ (n := n) (j.val + 1) = QQ j.val * X j := by
  unfold QQ
  have : (Finset.univ.filter fun i : Fin n => i.val < j.val + 1)
      = insert j (Finset.univ.filter fun i : Fin n => i.val < j.val) := by
    ext i; simp [Fin.ext_iff]; omega
  rw [this, Finset.prod_insert (by simp), mul_comm]

lemma const_mem {n : ℕ} (g : MvPolynomial (Fin n) ℂ) :
    (fun _ => (∏ i, X i) * g) ∈ LL n := by
  refine ⟨Polynomial.C g * (Polynomial.C (∏ i, X i) - ∏ i, (Polynomial.C (X i) - Polynomial.X)), ?_, ?_⟩
  · simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  · intro j
    have : ∏ i : Fin n, ((X i : MvPolynomial (Fin n) ℂ) - X j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    simp [Polynomial.eval_prod, this, mul_comm]

lemma top_ideal {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℕ) (α : ℂ) (h : Good n α) :
    GG (n := n) n ≤ NN m α := by
  intro f hf
  obtain ⟨g, rfl⟩ := (mem_GG _ _).1 hf
  have hQ : QQ (n := n) n = ∏ i, X i := by unfold QQ; congr 1; ext i; simp
  rw [hQ]
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add]; exact add_mem (hp ((mem_GG _ _).2 ⟨p, by rw [hQ]⟩)) (hq ((mem_GG _ _).2 ⟨q, by rw [hQ]⟩))
  | monomial a c =>
    have key : dl m α (fun _ => (∏ i, X i) * monomial a c) =
        ((n : ℂ) + α * ((n + ∑ i, m i + ∑ i, a i : ℕ) : ℂ)) • ((∏ i, X i) * monomial a c) := by
      have hp : (∏ i, X i : MvPolynomial (Fin n) ℂ) * monomial a c
          = monomial ((∑ i, Finsupp.single i 1) + a) c := by
        have : (∏ i, X i : MvPolynomial (Fin n) ℂ) = monomial (∑ i, Finsupp.single i 1) 1 := by
          simp only [X]; rw [monomial_sum_one]
        rw [this, monomial_mul, one_mul]
      rw [hp, dl_apply]
      simp only [th_monomial, smul_smul, ← add_smul, ← Finset.sum_smul]
      congr 1
      have h1 : ∀ i : Fin n, ((∑ j, Finsupp.single j 1 + a : Fin n →₀ ℕ) i) = 1 + a i := by
        intro i
        simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
      simp only [h1]
      push_cast
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
      simp; ring
    have hne := h n (n + ∑ i, m i + ∑ i, a i) hn le_rfl (by omega)
    have hm : dl m α (fun _ => (∏ i, X i) * monomial a c) ∈ NN m α :=
      Submodule.mem_map_of_mem (const_mem _)
    rw [key] at hm
    exact (Submodule.smul_mem_iff _ hne).1 hm

noncomputable def iot {n : ℕ} (j : Fin (n + 1)) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  (LinearMap.mulLeft ℂ (QQ j.val)).comp (rename j.succAbove).toLinearMap

lemma iot_apply {n : ℕ} (j : Fin (n + 1)) (g) : iot j g = QQ j.val * rename j.succAbove g := rfl

lemma split_var {n : ℕ} (j : Fin (n + 1)) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    ∃ g0 g1, g = rename j.succAbove g0 + X j * g1 := by
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, rfl⟩ := hp
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
    · exact ⟨0, rename i.succAbove a + X i * b, by simp; ring⟩
    · exact ⟨a * X i', b * X (j.succAbove i'), by simp; ring⟩

lemma GG_step {n : ℕ} (j : Fin (n + 1)) :
    GG (n := n + 1) j.val ≤ GG (j.val + 1) ⊔ LinearMap.range (iot j) := by
  intro f hf
  obtain ⟨g, rfl⟩ := (mem_GG _ _).1 hf
  obtain ⟨g0, g1, rfl⟩ := split_var j g
  rw [mul_add, add_comm]
  refine Submodule.add_mem_sup ((mem_GG _ _).2 ⟨g1, by rw [QQ_succ]; ring⟩) ⟨g0, rfl⟩

lemma th_QQ {n : ℕ} (i : Fin n) (j : ℕ) :
    th i (QQ (n := n) j) = (if i.val < j then (1 : ℂ) else 0) • QQ (n := n) j := by
  classical
  have : QQ (n := n) j = monomial (∑ k : Fin n with k.val < j, Finsupp.single k 1) 1 := by
    unfold QQ; simp only [X]; rw [monomial_sum_one]
  rw [this, th_monomial]
  congr 1
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

lemma th_rename {n : ℕ} (j : Fin (n + 1)) (i : Fin n) (g : MvPolynomial (Fin n) ℂ) :
    th (j.succAbove i) (rename j.succAbove g) = rename j.succAbove (th i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [← algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, th_X, map_add, smul_eq_mul]
    by_cases h : i = k
    · subst h; simp
    · simp [h]

lemma th_rename_self {n : ℕ} (j : Fin (n + 1)) (g : MvPolynomial (Fin n) ℂ) :
    th j (rename j.succAbove g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [← algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, th_X, smul_eq_mul]
    simp [Fin.ne_succAbove]

def shft {n : ℕ} (j : Fin (n + 1)) (m : Fin (n + 1) → ℕ) (i : Fin n) : ℕ :=
  m (j.succAbove i) + if (j.succAbove i).val < j.val then 1 else 0

lemma iot_NN {n : ℕ} (j : Fin (n + 1)) (m : Fin (n + 1) → ℕ) (α : ℂ) :
    (NN (shft j m) α).map (iot j) ≤ NN m α ⊔ GG (j.val + 1) := by
  rintro _ ⟨_, ⟨u', ⟨q', h0, hu⟩, rfl⟩, rfl⟩
  let q := Polynomial.C (QQ (n := n + 1) j.val) * q'.map (rename j.succAbove).toRingHom
  let u : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun i => q.eval (X i)
  have hu' : u ∈ LL (n + 1) := ⟨q, by simp [q, h0], fun i => rfl⟩
  have hs : ∀ i, u (j.succAbove i) = QQ j.val * rename j.succAbove (u' i) := by
    intro i
    simp only [u, q, Polynomial.eval_mul, Polynomial.eval_C, hu]
    congr 1
    rw [← rename_X (R := ℂ) j.succAbove i]
    exact Polynomial.eval_map_apply _ _
  obtain ⟨r, hr⟩ : ∃ r, q' = Polynomial.X * r := Polynomial.X_dvd_iff.2 h0
  have hj : u j = QQ (j.val + 1) * (r.map (rename j.succAbove).toRingHom).eval (X j) := by
    simp only [u, q, hr, QQ_succ]
    simp; ring
  have hsum : dl m α u = ((1 + α * m j) • u j + α • th j (u j)) + iot j (dl (shft j m) α u') := by
    rw [dl_apply, dl_apply, Fin.sum_univ_succAbove _ j, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs, Derivation.leibniz, th_rename, th_QQ]
    simp only [iot_apply, shft, map_add, map_smul, smul_eq_mul]
    split_ifs with h
    · simp only [smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]; ring
    · simp only [smul_eq_C_mul, Nat.cast_add, Nat.cast_zero, map_add, map_mul, map_one, map_zero]; ring
  have : iot j (dl (shft j m) α u') = dl m α u - ((1 + α * m j) • u j + α • th j (u j)) := by
    rw [hsum]; ring
  rw [this]
  have hG : u j ∈ GG (n := n + 1) (j.val + 1) := (mem_GG _ _).2 ⟨_, hj.symm⟩
  have hG' : th j (u j) ∈ GG (n := n + 1) (j.val + 1) := by
    rw [hj, Derivation.leibniz, th_QQ, mem_GG]
    refine ⟨th j ((r.map (rename j.succAbove).toRingHom).eval (X j)) +
      (r.map (rename j.succAbove).toRingHom).eval (X j), ?_⟩
    simp; ring
  exact sub_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem hu'))
    (Submodule.mem_sup_right (add_mem (Submodule.smul_mem _ _ hG) (Submodule.smul_mem _ _ hG')))

theorem upper (n : ℕ) (α : ℂ) (h : Good n α) (m : Fin n → ℕ) :
    ∃ s : Finset (MvPolynomial (Fin n) ℂ), s.card ≤ n.factorial ∧
      ⊤ ≤ NN m α ⊔ Submodule.span ℂ (s : Set (MvPolynomial (Fin n) ℂ)) := by
  classical
  induction n with
  | zero =>
    refine ⟨{1}, by simp, fun f _ => Submodule.mem_sup_right ?_⟩
    rw [eq_C_of_isEmpty f, ← mul_one (C _), ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | succ n ih =>
    have ih' := fun m' => ih (fun r s h1 h2 h3 => h r s h1 (by omega) h3) m'
    have step : ∀ k ≤ n + 1, ∃ s : Finset (MvPolynomial (Fin (n + 1)) ℂ),
        s.card ≤ k * n.factorial ∧
        GG (n + 1 - k) ≤ NN m α ⊔ Submodule.span ℂ (s : Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨∅, by simp, (top_ideal (by omega) m α h).trans le_sup_left⟩
      | succ k ihk =>
        intro hk
        obtain ⟨s, hs, hG⟩ := ihk (by omega)
        let j : Fin (n + 1) := ⟨n - k, by omega⟩
        obtain ⟨t, ht, hT⟩ := ih' (shft j m)
        refine ⟨s ∪ t.image (iot j), ?_, ?_⟩
        · calc _ ≤ s.card + (t.image (iot j)).card := Finset.card_union_le _ _
            _ ≤ k * n.factorial + n.factorial := add_le_add hs (Finset.card_image_le.trans ht)
            _ = _ := by ring
        have e1 : n + 1 - (k + 1) = j.val := by simp [j]
        have e2 : n + 1 - k = j.val + 1 := by simp [j]; omega
        rw [e1]
        rw [e2] at hG
        have a1 : Submodule.span ℂ (s : Set (MvPolynomial (Fin (n + 1)) ℂ)) ≤
            Submodule.span ℂ ((s ∪ t.image (iot j) : Finset _) : Set (MvPolynomial (Fin (n + 1)) ℂ)) :=
          Submodule.span_mono (by simp)
        have a2 : (Submodule.span ℂ (t : Set (MvPolynomial (Fin n) ℂ))).map (iot j) ≤
            Submodule.span ℂ ((s ∪ t.image (iot j) : Finset _) : Set (MvPolynomial (Fin (n + 1)) ℂ)) := by
          rw [Submodule.map_span]; exact Submodule.span_mono (by simp)
        have hG2 := hG.trans (sup_le_sup_left a1 (NN m α))
        refine (GG_step j).trans (sup_le hG2 ?_)
        rw [LinearMap.range_eq_map]
        refine (Submodule.map_mono hT).trans ?_
        rw [Submodule.map_sup]
        refine sup_le ((iot_NN j m α).trans (sup_le le_sup_left hG2)) (a2.trans le_sup_right)
    obtain ⟨s, hs, hG⟩ := step (n + 1) le_rfl
    refine ⟨s, by rw [Nat.factorial_succ]; exact hs, fun f _ => hG ?_⟩
    rw [mem_GG]
    exact ⟨f, by simp [QQ]⟩

end Swarm
