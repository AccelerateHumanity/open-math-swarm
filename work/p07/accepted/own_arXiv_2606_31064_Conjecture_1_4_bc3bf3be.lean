import Mathlib

namespace Swarm

open scoped BigOperators

/-- The join `G ∨ H` of two graphs on disjoint vertex sets: the disjoint union together with all
edges between the two parts. -/
def join {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  SimpleGraph.sum G H ⊔ completeBipartiteGraph V W

/-- `lam G` is `λ(G)`, the largest eigenvalue of the (real) adjacency matrix of `G`. -/
noncomputable def lam {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical exact sSup (spectrum ℝ (G.adjMatrix ℝ))

/-- `H` has a fractional `[a,b]`-factor: there is `h : E(H) → [0,1]` such that at every vertex `v`
the sum of `h e` over the edges `e` incident with `v` lies between `a` and `b`. (`h` is given on all
unordered pairs; only its values on edges matter.) -/
def HasFractionalFactor {V : Type} [Fintype V] (H : SimpleGraph V) (a b : ℕ) : Prop := by
  classical exact
    ∃ h : Sym2 V → ℝ, (∀ e ∈ H.edgeSet, 0 ≤ h e ∧ h e ≤ 1) ∧
      ∀ v : V, (a : ℝ) ≤ ∑ e ∈ H.incidenceFinset v, h e ∧ ∑ e ∈ H.incidenceFinset v, h e ≤ (b : ℝ)

/-- `G` is fractional ID-`[a,b]`-factor-critical (with parameter `r`): for every independent set `I`
of `G` with `|I| = r`, the graph `G - I` has a fractional `[a,b]`-factor. -/
def IsFractionalIDFactorCritical {V : Type} [Fintype V] (G : SimpleGraph V) (a b r : ℕ) : Prop := by
  classical exact
    ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card = r →
      HasFractionalFactor (G.induce {v : V | v ∉ I}) a b

/-- The graph `I_r ∨ (K_p ∨ (K_q ∪ K_1))`, where `I_r` is the edgeless graph on `r` vertices. -/
def extremal (r p q : ℕ) : SimpleGraph (Fin r ⊕ (Fin p ⊕ (Fin q ⊕ Fin 1))) :=
  join (⊥ : SimpleGraph (Fin r))
    (join (⊤ : SimpleGraph (Fin p))
      (SimpleGraph.sum (⊤ : SimpleGraph (Fin q)) (⊤ : SimpleGraph (Fin 1))))

/-- Conjecture 1.4 of arXiv:2606.31064 (posed by Jia, Fan and Liu, Linear Algebra Appl. 732 (2026)
1-17): let `a ≤ b` be positive integers, `r ≥ 1`, and let `G` be a graph of order `n ≥ a + r + 1`.
If `λ(G) ≥ λ(I_r ∨ (K_{a-1} ∨ (K_{n-a-r} ∪ K_1)))`, then `G` is fractional
ID-`[a,b]`-factor-critical unless `G ≅ I_r ∨ (K_{a-1} ∨ (K_{n-a-r} ∪ K_1))`. -/
def Statement : Prop :=
  ∀ a b r n : ℕ, 1 ≤ a → a ≤ b → 1 ≤ r → a + r + 1 ≤ n →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      lam (extremal r (a - 1) (n - a - r)) ≤ lam G →
      ¬ Nonempty (G ≃g extremal r (a - 1) (n - a - r)) →
      IsFractionalIDFactorCritical G a b r

/-- The diamond `K_4 - e`; the missing edge joins `2` and `3`. -/
def diamond : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ (2 ≤ i ∧ 2 ≤ j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 ⟨k.2, k.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel diamond.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ (2 ≤ i ∧ 2 ≤ j)))

lemma mem_spec_iff {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔ ∃ x : V → ℝ, x ≠ 0 ∧ A.mulVec x = μ • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, by simpa using hx.apply_eq_smul⟩
  · rintro ⟨x, h0, hx⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := x) ⟨by rw [Module.End.mem_eigenspace_iff]; simpa using hx, h0⟩

lemma mem_spec_adj {V : Type} {f : Fintype V} {i : DecidableEq V} {G : SimpleGraph V}
    {d : DecidableRel G.Adj} {μ : ℝ} :
    μ ∈ spectrum ℝ (G.adjMatrix ℝ) ↔
      ∃ x : V → ℝ, x ≠ 0 ∧ ∀ v, ∑ w, (if G.Adj v w then x w else 0) = μ * x v := by
  rw [mem_spec_iff]
  simp only [funext_iff, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul,
    zero_mul, Pi.smul_apply, smul_eq_mul]

lemma bdd_spec {V : Type} {f : Fintype V} {i : DecidableEq V} (A : Matrix V V ℝ) :
    BddAbove (spectrum ℝ A) := (Matrix.finite_spectrum A).bddAbove

/-- `λ` of the diamond is at least `5/2`. -/
lemma lam_diamond : (5 / 2 : ℝ) ≤ lam diamond := by
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h4 : (4 : ℝ) ≤ Real.sqrt 17 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold lam
  refine le_trans (b := (1 + Real.sqrt 17) / 2) (by linarith) (le_csSup (bdd_spec _) ?_)
  refine mem_spec_adj.mpr
    ⟨![(1 + Real.sqrt 17) / 2, (1 + Real.sqrt 17) / 2, 2, 2], ?_, ?_⟩
  · intro h
    have := congrFun h 2
    simp at this
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_four, diamond] <;> nlinarith

/-- `λ` of the paw `I_1 ∨ (K_0 ∨ (K_2 ∪ K_1))` is at most `5/2`. -/
lemma lam_paw : lam (extremal 1 0 2) ≤ 5 / 2 := by
  unfold lam
  refine Real.sSup_le ?_ (by norm_num)
  intro μ hμ
  obtain ⟨x, h0, hx⟩ := mem_spec_adj.mp hμ
  by_contra hlt
  push Not at hlt
  have e0 := hx (Sum.inl 0)
  have e1 := hx (Sum.inr (Sum.inr (Sum.inl 0)))
  have e2 := hx (Sum.inr (Sum.inr (Sum.inl 1)))
  have e3 := hx (Sum.inr (Sum.inr (Sum.inr 0)))
  simp [extremal, join, Fin.sum_univ_two] at e0 e1 e2 e3
  apply h0
  have hall : x (Sum.inl 0) = 0 ∧ x (Sum.inr (Sum.inr (Sum.inl 0))) = 0 ∧
      x (Sum.inr (Sum.inr (Sum.inl 1))) = 0 ∧ x (Sum.inr (Sum.inr (Sum.inr 0))) = 0 := by
    generalize x (Sum.inl 0) = p at *
    generalize x (Sum.inr (Sum.inr (Sum.inl 0))) = q at *
    generalize x (Sum.inr (Sum.inr (Sum.inl 1))) = s at *
    generalize x (Sum.inr (Sum.inr (Sum.inr 0))) = t at *
    have hqs : q = s := by
      have : (μ + 1) * (q - s) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    subst hqs
    have hp : p = (μ - 1) * q := by linarith
    have hq : (μ * (μ * (μ - 1)) - 2 * μ - (μ - 1)) * q = 0 := by
      subst hp
      linear_combination (-μ) * e0 - e3
    have hpos : 0 < μ * (μ * (μ - 1)) - 2 * μ - (μ - 1) := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt),
        mul_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt)) (sub_pos.mpr hlt)]
    have hq0 : q = 0 := (mul_eq_zero.mp hq).resolve_left hpos.ne'
    subst hq0
    have hp0 : p = 0 := by linarith
    subst hp0
    refine ⟨rfl, rfl, rfl, ?_⟩
    rcases mul_eq_zero.mp e3.symm with h | h <;> linarith
  obtain ⟨a0, a1, a2, a3⟩ := hall
  funext v
  rcases v with i | i | i | i
  · fin_cases i; exact a0
  · exact i.elim0
  · fin_cases i
    · exact a1
    · exact a2
  · fin_cases i; exact a3

lemma not_iso : ¬ Nonempty (diamond ≃g extremal 1 0 2) := by
  rintro ⟨e⟩
  have key : ∀ v u : Fin 4, ∃ w, w ≠ u ∧ diamond.Adj v w := by decide
  obtain ⟨w, hw, ha⟩ := key (e.symm (Sum.inr (Sum.inr (Sum.inr 0)))) (e.symm (Sum.inl 0))
  have hb := e.map_adj_iff.mpr ha
  rw [RelIso.apply_symm_apply] at hb
  apply hw
  rw [← e.symm_apply_apply w]
  congr 1
  rcases h : e w with i | i | i | i
  · congr 1; exact Subsingleton.elim _ _
  · exact i.elim0
  · rw [h] at hb; simp [extremal, join] at hb
  · rw [h] at hb; exact absurd (Subsingleton.elim 0 i) (by simpa [extremal, join] using hb)

lemma not_critical : ¬ IsFractionalIDFactorCritical diamond 1 1 1 := by
  classical
  intro h
  obtain ⟨h, h01, hv'⟩ := h {0} (by simp) (by simp)
  let c : {v : Fin 4 | v ∉ ({0} : Finset (Fin 4))} := ⟨1, by simp⟩
  let u : {v : Fin 4 | v ∉ ({0} : Finset (Fin 4))} := ⟨2, by simp⟩
  let w : {v : Fin 4 | v ∉ ({0} : Finset (Fin 4))} := ⟨3, by simp⟩
  set P := diamond.induce {v : Fin 4 | v ∉ ({0} : Finset (Fin 4))} with hP
  have hv : ∀ v, (1 : ℝ) ≤ ∑ e ∈ P.incidenceFinset v, h e ∧
      ∑ e ∈ P.incidenceFinset v, h e ≤ (1 : ℝ) := by
    intro v
    have := hv' v
    simp only [Nat.cast_one] at this
    convert this
  have huc : P.Adj u c := by show diamond.Adj 2 1; decide
  have hwc : P.Adj w c := by show diamond.Adj 3 1; decide
  have leaf : ∀ z, (z = u ∨ z = w) → P.incidenceFinset z ⊆ {s(z, c)} := by
    intro z hz e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    obtain ⟨he, hze⟩ := he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hze
    have hadj : diamond.Adj z.1 y.1 := he
    have hy : y.1 ≠ 0 := by simpa using y.2
    have hz' : z.1 = 2 ∨ z.1 = 3 := by rcases hz with rfl | rfl <;> simp [u, w]
    have : ∀ p q : Fin 4, diamond.Adj p q → q ≠ 0 → (p = 2 ∨ p = 3) → q = 1 := by decide
    have hy1 : y = c := Subtype.ext (this _ _ hadj hy hz')
    simp [hy1]
  have big : ∀ z, (z = u ∨ z = w) → P.Adj z c → (1 : ℝ) ≤ h s(z, c) := by
    intro z hz ha
    have h1 := (hv z).1
    have h2 : ∑ e ∈ P.incidenceFinset z, h e ≤ ∑ e ∈ {s(z, c)}, h e := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (leaf z hz) ?_
      intro e he _
      rw [Finset.mem_singleton] at he
      subst he
      exact (h01 _ ha).1
    rw [Finset.sum_singleton] at h2
    linarith
  have b1 := big u (Or.inl rfl) huc
  have b2 := big w (Or.inr rfl) hwc
  have hne : s(u, c) ≠ s(w, c) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (congrArg Subtype.val h) (by decide)
  have hsub : ({s(u, c), s(w, c)} : Finset _) ⊆ P.incidenceFinset c := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_incidenceFinset]
    rcases he with rfl | rfl
    · exact ⟨huc, by simp⟩
    · exact ⟨hwc, by simp⟩
  have h3 : ∑ e ∈ ({s(u, c), s(w, c)} : Finset _), h e ≤ ∑ e ∈ P.incidenceFinset c, h e := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro e he _
    rw [SimpleGraph.mem_incidenceFinset] at he
    exact (h01 e he.1).1
  rw [Finset.sum_pair hne] at h3
  have h4 := (hv c).2
  linarith

/-- The conjecture as printed is false: `a = b = r = 1`, `n = 4`, `G = K_4 - e`. -/
theorem solution : ¬ Statement := by
  intro H
  exact not_critical (H 1 1 1 4 le_rfl le_rfl le_rfl (by norm_num) (Fin 4) diamond (by simp)
    (lam_paw.trans lam_diamond) not_iso)

end Swarm
