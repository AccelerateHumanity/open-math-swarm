import Mathlib

namespace Swarm

open Finset

/-- A finite undirected graph, possibly with multiple edges, whole-loops and half-loops, given as in
the paper by its vertices `V`, its *directed* edges `E`, the tail and head maps and the inversion
of directed edges. The inversion is an involution exchanging tail and head. A half-loop is a
directed edge `e` with `inv e = e`; a whole-loop is a loop with `inv e ≠ e`. -/
structure MultiGraph (V E : Type) where
  /-- the tail (starting vertex) of a directed edge -/
  tail : E → V
  /-- the head (end vertex) of a directed edge -/
  head : E → V
  /-- the inverse of a directed edge -/
  inv : E → E
  inv_inv : ∀ e, inv (inv e) = e
  head_inv : ∀ e, head (inv e) = tail e

namespace MultiGraph

variable {V E : Type}

/-- The graph is connected: it has a vertex, and any two vertices are joined by a walk. -/
def Connected (G : MultiGraph V E) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen (fun a b => ∃ e, G.tail e = a ∧ G.head e = b) u v

open scoped Classical in
/-- The degree of `v`: the number of directed edges with tail `v` (a half-loop counts once, a
whole-loop twice). -/
noncomputable def deg [Fintype E] (G : MultiGraph V E) (v : V) : ℕ :=
  (univ.filter fun e => G.tail e = v).card

open scoped Classical in
/-- The proportion of vertices of degree `d`. -/
noncomputable def degProportion [Fintype V] [Fintype E] (G : MultiGraph V E) (d : ℕ) : ℚ :=
  ((univ.filter fun v => G.deg v = d).card : ℚ) / (Fintype.card V : ℚ)

open scoped Classical in
/-- The non-backtracking matrix, indexed by directed edges: `B f e = 1` if the head of `f` is the
tail of `e` and `e` is not the inverse of `f`, and `B f e = 0` otherwise. -/
noncomputable def nonBacktracking (G : MultiGraph V E) : Matrix E E ℂ :=
  Matrix.of fun f e => if G.head f = G.tail e ∧ e ≠ G.inv f then 1 else 0

/-- `ρ(G)`: the spectral radius (largest absolute value of a complex eigenvalue) of the
non-backtracking matrix. By Corollary 2.5 of the paper it is the growth rate of the balls in the
universal cover of `G`. -/
noncomputable def rho [Fintype E] (G : MultiGraph V E) : ENNReal :=
  spectralRadius ℂ G.nonBacktracking

end MultiGraph

/-- The graph `H₂₃`: vertex `0` has degree 2, vertex `1` has degree 3. Directed edge `0` is a
half-loop at vertex `1`; edges `1`, `3` go from vertex `1` to vertex `0`, and `2`, `4` are their
respective inverses. -/
def H23 : MultiGraph (Fin 2) (Fin 5) where
  tail := ![1, 1, 0, 1, 0]
  head := ![1, 0, 1, 0, 1]
  inv := ![0, 2, 1, 4, 3]
  inv_inv := by decide
  head_inv := by decide

/-- The set of the values `ρ(G)`, for `G` in `D(H)`: the finite connected graphs `G` having the
same proportion of vertices of each degree as `H`. -/
def rhoValuesD {W F : Type} [Fintype W] [Fintype F] (H : MultiGraph W F) : Set ENNReal :=
  {r | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph V E),
    G.Connected ∧ (∀ d, G.degProportion d = H.degProportion d) ∧ G.rho = r}

/-- Conjecture 2 in Section 6 of S. Hoory, "On the Girth of Graph Lifts" (arXiv:2401.01238):
the minimal possible `ρ` for a graph in `D(H₂₃)` is `ρ(H₂₃)`. -/
def Statement : Prop := IsLeast (rhoValuesD H23) H23.rho

namespace MultiGraph

variable {V E : Type}

lemma tail_inv (G : MultiGraph V E) (e : E) : G.tail (G.inv e) = G.head e := by
  rw [← G.head_inv, G.inv_inv]

/-- inversion as a permutation -/
def invEquiv (G : MultiGraph V E) : E ≃ E := ⟨G.inv, G.inv, G.inv_inv, G.inv_inv⟩

lemma sum_inv [Fintype E] (G : MultiGraph V E) (f : V → V → ℝ) :
    ∑ e, f (G.head e) (G.tail e) = ∑ e, f (G.tail e) (G.head e) := by
  rw [← Equiv.sum_comp G.invEquiv]
  refine sum_congr rfl fun e _ => ?_
  simp [invEquiv, G.head_inv, G.tail_inv]

open scoped Classical in
lemma sum_tail [Fintype V] [Fintype E] (G : MultiGraph V E) (y : V → ℝ) (f : E → ℝ) :
    ∑ e, y (G.tail e) * f e = ∑ v, y v * ∑ e with G.tail e = v, f e := by
  rw [← Finset.sum_fiberwise univ G.tail]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [(mem_filter.1 he).2]

lemma sum_deg [Fintype V] [Fintype E] (G : MultiGraph V E) (y : V → ℝ) :
    ∑ e, y (G.tail e) = ∑ v, y v * G.deg v := by
  classical
  have h := G.sum_tail y (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine sum_congr rfl fun v _ => ?_
  simp [deg]

/-- The quadratic form of `I - u A + u² (D - I)`. -/
noncomputable def F [Fintype V] [Fintype E] (G : MultiGraph V E) (u : ℝ) (x : V → ℝ) : ℝ :=
  ∑ v, x v ^ 2 * (1 + u ^ 2 * (G.deg v - 1)) - u * ∑ e, x (G.tail e) * x (G.head e)

open scoped Classical in
/-- The vector `(I - u A + u² (D - I)) x`. -/
noncomputable def R [Fintype E] (G : MultiGraph V E) (u : ℝ) (x : V → ℝ) (v : V) : ℝ :=
  x v * (1 + u ^ 2 * (G.deg v - 1)) - u * ∑ e with G.tail e = v, x (G.head e)

lemma F_add [Fintype V] [Fintype E] (G : MultiGraph V E) (u t : ℝ) (x y : V → ℝ) :
    G.F u (fun v => x v + t * y v) = G.F u x + 2 * t * ∑ v, y v * G.R u x v + t ^ 2 * G.F u y := by
  classical
  have h1 : ∑ v, y v * G.R u x v
      = ∑ v, y v * (x v * (1 + u ^ 2 * (G.deg v - 1))) - u * ∑ e, y (G.tail e) * x (G.head e) := by
    rw [G.sum_tail y (fun e => x (G.head e)), mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold R; ring
  have h2 := G.sum_inv (fun a b => y a * x b)
  have h3 : ∑ e, (x (G.tail e) + t * y (G.tail e)) * (x (G.head e) + t * y (G.head e))
      = ∑ e, x (G.tail e) * x (G.head e) + 2 * t * ∑ e, y (G.tail e) * x (G.head e)
        + t ^ 2 * ∑ e, y (G.tail e) * y (G.head e) := by
    have : ∑ e, (x (G.tail e) + t * y (G.tail e)) * (x (G.head e) + t * y (G.head e))
      = ∑ e, x (G.tail e) * x (G.head e) + t * ∑ e, y (G.tail e) * x (G.head e)
        + t * ∑ e, y (G.head e) * x (G.tail e)
        + t ^ 2 * ∑ e, y (G.tail e) * y (G.head e) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    rw [this, h2]; ring
  have h4 : ∑ v, (x v + t * y v) ^ 2 * (1 + u ^ 2 * ((G.deg v : ℝ) - 1))
      = ∑ v, x v ^ 2 * (1 + u ^ 2 * ((G.deg v : ℝ) - 1))
        + 2 * t * ∑ v, y v * (x v * (1 + u ^ 2 * (G.deg v - 1)))
        + t ^ 2 * ∑ v, y v ^ 2 * (1 + u ^ 2 * ((G.deg v : ℝ) - 1)) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  rw [h1]; unfold F; rw [h3, h4]; ring

lemma F_smul [Fintype V] [Fintype E] (G : MultiGraph V E) (u t : ℝ) (x : V → ℝ) :
    G.F u (fun v => t * x v) = t ^ 2 * G.F u x := by
  unfold F
  have h1 : ∑ e, t * x (G.tail e) * (t * x (G.head e))
      = t ^ 2 * ∑ e, x (G.tail e) * x (G.head e) := by
    rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
  have h2 : ∑ v, (t * x v) ^ 2 * (1 + u ^ 2 * ((G.deg v : ℝ) - 1))
      = t ^ 2 * ∑ v, x v ^ 2 * (1 + u ^ 2 * ((G.deg v : ℝ) - 1)) := by
    rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
  rw [h1, h2]; ring

/-- A zero of a nonnegative form is a kernel vector. -/
lemma kernel_of_psd [Fintype V] [Fintype E] (G : MultiGraph V E) (u : ℝ) (y : V → ℝ)
    (hpsd : ∀ w : V → ℝ, 0 ≤ G.F u w) (hzero : G.F u y = 0) (v : V) : G.R u y v = 0 := by
  -- first variation in the direction of the residual
  obtain ⟨r, hr⟩ : ∃ r, r = G.R u y := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ v, r v * r v := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = G.F u r := ⟨_, rfl⟩
  have hvar : ∀ t : ℝ, 0 ≤ 2 * t * S + t ^ 2 * q := by
    intro t
    have h := hpsd (fun v => y v + t * r v)
    rw [F_add, hzero, ← hr, ← hS, ← hq'] at h
    linarith
  have hSn : 0 ≤ S := hS ▸ sum_nonneg fun v _ => mul_self_nonneg _
  have hq : 0 ≤ q := hq' ▸ hpsd r
  have hS0 : S = 0 := by
    have hd : 0 < q + 1 := by linarith
    have h := hvar (-(S / (q + 1)))
    have e1 : 2 * -(S / (q + 1)) * S + (-(S / (q + 1))) ^ 2 * q
        = -(S ^ 2 * (q + 2) / (q + 1) ^ 2) := by
      field_simp; ring
    rw [e1] at h
    by_contra hne
    have hSp : 0 < S := lt_of_le_of_ne hSn (Ne.symm hne)
    have : 0 < S ^ 2 * (q + 2) / (q + 1) ^ 2 := by positivity
    linarith
  rw [hS] at hS0
  have := (sum_eq_zero_iff_of_nonneg fun v _ => mul_self_nonneg (r v)).1 hS0 v (mem_univ v)
  rw [← hr]
  exact mul_self_eq_zero.1 this

/-- If the form is nonpositive somewhere at `z`, then it degenerates at some `0 < u ≤ z`. -/
lemma exists_kernel [Fintype V] [Fintype E] (G : MultiGraph V E) (z : ℝ) (hz : 0 < z)
    (x : V → ℝ) (hx : x ≠ 0) (hF : G.F z x ≤ 0) :
    ∃ u, 0 < u ∧ u ≤ z ∧ ∃ y : V → ℝ, y ≠ 0 ∧ ∀ v, G.R u y v = 0 := by
  have norm_pos : ∀ y : V → ℝ, y ≠ 0 → 0 < ∑ v, y v ^ 2 := by
    intro y hy
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hy
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨v, mem_univ _, by have := sq_pos_of_ne_zero (a := y v) hv; exact this⟩
  have scale : ∀ y : V → ℝ, y ≠ 0 → ∀ u, G.F u y ≤ 0 →
      ∃ w : V → ℝ, ∑ v, w v ^ 2 = 1 ∧ G.F u w ≤ 0 := by
    intro y hy u hu
    have hp := norm_pos y hy
    refine ⟨fun v => (Real.sqrt (∑ v, y v ^ 2))⁻¹ * y v, ?_, ?_⟩
    · simp only [mul_pow, ← mul_sum]
      rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · rw [F_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu
  have contF : Continuous fun p : ℝ × (V → ℝ) => G.F p.1 p.2 := by
    unfold F; fun_prop
  have contN : Continuous fun p : ℝ × (V → ℝ) => ∑ v, p.2 v ^ 2 := by fun_prop
  let K : Set (ℝ × (V → ℝ)) := {p | p.1 ∈ Set.Icc 0 z ∧ ∑ v, p.2 v ^ 2 = 1 ∧ G.F p.1 p.2 ≤ 0}
  have hKc : IsCompact K := by
    have hbig : IsCompact (Set.Icc (0:ℝ) z ×ˢ Set.Icc (fun _ : V => (-1:ℝ)) (fun _ => 1)) :=
      isCompact_Icc.prod isCompact_Icc
    refine hbig.of_isClosed_subset ?_ ?_
    · exact (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_eq contN continuous_const).inter (isClosed_le contF continuous_const))
    · rintro ⟨u, y⟩ ⟨h1, h2, -⟩
      have h3 : ∀ v, y v ^ 2 ≤ 1 := fun v => by
        rw [← h2]; exact single_le_sum (f := fun v => y v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ v)
      exact ⟨h1, fun v => (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (h3 v))).1,
        fun v => (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (h3 v))).2⟩
  have hKn : K.Nonempty := by
    obtain ⟨w, h1, h2⟩ := scale x hx z hF
    exact ⟨(z, w), ⟨hz.le, le_rfl⟩, h1, h2⟩
  obtain ⟨⟨u, y⟩, ⟨⟨hu0, huz⟩, hy1, hy2⟩, hmin⟩ := hKc.exists_isMinOn hKn continuous_fst.continuousOn
  simp only at hu0 huz hy1 hy2
  have hupos : 0 < u := by
    rcases hu0.eq_or_lt with h | h
    · subst h
      exfalso
      have : G.F 0 y = 1 := by rw [← hy1]; simp [F]
      linarith
    · exact h
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at hy1
  -- the form is nonnegative at `u`
  have hpsd : ∀ w : V → ℝ, 0 ≤ G.F u w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [F]
    have hcont : Continuous fun s : ℝ => G.F s w := by
      unfold F; fun_prop
    have hcl : IsClosed {s : ℝ | 0 ≤ G.F s w} := isClosed_le continuous_const hcont
    have hsub : Set.Ico 0 u ⊆ {s : ℝ | 0 ≤ G.F s w} := by
      intro s hs
      by_contra hneg
      obtain ⟨w', h1, h2⟩ := scale w hw s (not_le.1 hneg).le
      have := hmin (show ((s, w') : ℝ × (V → ℝ)) ∈ K from ⟨⟨hs.1, hs.2.le.trans huz⟩, h1, h2⟩)
      exact absurd hs.2 (not_lt.2 this)
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ico hupos.ne] at this
    exact this ⟨hupos.le, le_rfl⟩
  have hzero : G.F u y = 0 := le_antisymm hy2 (hpsd y)
  refine ⟨u, hupos, huz, y, hy0, ?_⟩
  exact G.kernel_of_psd u y hpsd hzero

/-- A kernel vector at `u` yields the eigenvalue `1/u` of the non-backtracking matrix. -/
lemma rho_ge_of_kernel [Fintype V] [Fintype E] (G : MultiGraph V E) (u : ℝ) (hu : 0 < u)
    (hu1 : u < 1) (hdeg : ∀ v, 0 < G.deg v)
    (y : V → ℝ) (hy : y ≠ 0) (hR : ∀ v, G.R u y v = 0) :
    ENNReal.ofReal u⁻¹ ≤ G.rho := by
  classical
  let g : E → ℝ := fun e => y (G.head e) - u * y (G.tail e)
  have hB : ∀ f, ∑ e, (if G.head f = G.tail e ∧ e ≠ G.inv f then g e else 0) = u⁻¹ * g f := by
    intro f
    have h1 : ∑ e, (if G.head f = G.tail e ∧ e ≠ G.inv f then g e else 0)
        = ∑ e with G.tail e = G.head f, g e - g (G.inv f) := by
      rw [← sum_filter]
      have : (univ.filter fun e => G.head f = G.tail e ∧ e ≠ G.inv f)
          = (univ.filter fun e => G.tail e = G.head f).erase (G.inv f) := by
        ext e; simp only [mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨a, b⟩; exact ⟨b, a.symm⟩
        · rintro ⟨a, b⟩; exact ⟨b.symm, a⟩
      rw [this, sum_erase_eq_sub (by simp [G.tail_inv])]
    have h2 : ∑ e with G.tail e = G.head f, g e
        = ∑ e with G.tail e = G.head f, y (G.head e) - G.deg (G.head f) * (u * y (G.head f)) := by
      simp only [g, sum_sub_distrib]
      congr 1
      rw [sum_congr rfl (g := fun _ => u * y (G.head f))
        (fun e he => by rw [(mem_filter.1 he).2])]
      simp [deg]
    have h3 := hR (G.head f)
    unfold R at h3
    rw [h1, h2]
    simp only [g, G.head_inv, G.tail_inv]
    have h4 : ∑ e with G.tail e = G.head f, y (G.head e)
        = u⁻¹ * (y (G.head f) * (1 + u ^ 2 * (G.deg (G.head f) - 1))) := by
      field_simp; linarith
    rw [h4]; field_simp; ring
  have hg : g ≠ 0 := by
    intro h0
    apply hy
    have key : ∀ e, y (G.head e) = u * y (G.tail e) := fun e => by
      have := congrFun h0 e; simp only [g, Pi.zero_apply] at this; linarith
    funext v
    obtain ⟨e, he⟩ := card_pos.1 (hdeg v)
    have he' : G.tail e = v := (mem_filter.1 he).2
    have a := key e
    have b := key (G.inv e)
    rw [G.head_inv, G.tail_inv, a, he'] at b
    have : y v * (1 - u ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · nlinarith
  have hmem : ((u⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ G.nonBacktracking := by
    rw [← Matrix.spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun e => (g e : ℂ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      funext f
      rw [Matrix.toLin'_apply]
      simp only [Matrix.mulVec, dotProduct, nonBacktracking, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul]
      have := congrArg (fun r : ℝ => (r : ℂ)) (hB f)
      push_cast at this
      rw [Complex.ofReal_inv, ← this]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    · intro h
      apply hg
      funext e
      have := congrFun h e
      simpa using this
  have hle : (‖((u⁻¹ : ℝ) : ℂ)‖₊ : ENNReal) ≤ G.rho := by
    unfold rho
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ G.nonBacktracking) => (‖k‖₊ : ENNReal)) _ hmem
  refine le_trans (le_of_eq ?_) hle
  rw [ENNReal.ofReal, ENNReal.coe_inj]
  ext
  simp [abs_of_pos hu, hu.le]

end MultiGraph

open MultiGraph

lemma exists_z : ∃ z : ℝ, 0 < z ∧ z < 1 ∧ 2 * z ^ 3 + z ^ 2 = 1 := by
  have hc : ContinuousOn (fun z : ℝ => 2 * z ^ 3 + z ^ 2) (Set.Icc 0 1) := by fun_prop
  obtain ⟨z, hz, h⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc
    (show (1:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  simp only at h
  refine ⟨z, lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_, h⟩
  · rintro rfl; norm_num at h
  · rintro rfl; norm_num at h

lemma deg_H23_0 : H23.deg 0 = 2 := by
  unfold MultiGraph.deg
  rw [card_filter]
  simp [H23, Fin.sum_univ_five]

lemma deg_H23_1 : H23.deg 1 = 3 := by
  unfold MultiGraph.deg
  rw [card_filter]
  simp [H23, Fin.sum_univ_five]

lemma prop_H23_2 : H23.degProportion 2 = 1 / 2 := by
  classical
  unfold MultiGraph.degProportion
  have : (univ.filter fun v : Fin 2 => H23.deg v = 2) = {0} := by
    ext v; fin_cases v <;> simp [deg_H23_0, deg_H23_1]
  have h := congrArg Finset.card this
  rw [card_singleton] at h
  have h' : (univ.filter fun v : Fin 2 => H23.deg v = 2).card = 1 := by convert h
  simp [h']

lemma prop_H23_3 : H23.degProportion 3 = 1 / 2 := by
  classical
  unfold MultiGraph.degProportion
  have : (univ.filter fun v : Fin 2 => H23.deg v = 3) = {1} := by
    ext v; fin_cases v <;> simp [deg_H23_0, deg_H23_1]
  have h := congrArg Finset.card this
  rw [card_singleton] at h
  have h' : (univ.filter fun v : Fin 2 => H23.deg v = 3).card = 1 := by convert h
  simp [h']

lemma conn_H23 : H23.Connected := by
  refine ⟨⟨0⟩, fun u v => ?_⟩
  by_cases h : u = v
  · subst h; exact .refl
  · apply Relation.ReflTransGen.single
    fin_cases u <;> fin_cases v
    · exact absurd rfl h
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact absurd rfl h

/-- `ρ(H₂₃) ≤ 1/z`, by a positive left eigenvector. -/
lemma rho_H23_le (z : ℝ) (hz : 0 < z) (h : 2 * z ^ 3 + z ^ 2 = 1) :
    H23.rho ≤ ENNReal.ofReal z⁻¹ := by
  classical
  unfold MultiGraph.rho
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  rw [← Matrix.spectrum_toLin'] at hμ
  obtain ⟨w, hw⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hμ).exists_hasEigenvector
  have hw1 := Module.End.mem_eigenspace_iff.1 hw.1
  have hw2 := hw.2
  have e : ∀ f, ∑ e, H23.nonBacktracking f e * w e = μ * w f := fun f => by
    have := congrFun hw1 f
    rw [Matrix.toLin'_apply] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  simp [Fin.sum_univ_five, MultiGraph.nonBacktracking, H23] at e0 e1 e2 e3 e4
  have n0 : ‖μ‖ * ‖w 0‖ ≤ ‖w 1‖ + ‖w 3‖ := by rw [← norm_mul, ← e0]; exact norm_add_le _ _
  have n1 : ‖μ‖ * ‖w 1‖ ≤ ‖w 4‖ := by rw [← norm_mul, ← e1]
  have n2 : ‖μ‖ * ‖w 2‖ ≤ ‖w 0‖ + ‖w 3‖ := by rw [← norm_mul, ← e2]; exact norm_add_le _ _
  have n3 : ‖μ‖ * ‖w 3‖ ≤ ‖w 2‖ := by rw [← norm_mul, ← e3]
  have n4 : ‖μ‖ * ‖w 4‖ ≤ ‖w 0‖ + ‖w 1‖ := by rw [← norm_mul, ← e4]; exact norm_add_le _ _
  -- weights `2z², 1, z` (times `1/z`)
  set S := 2 * z ^ 2 * ‖w 0‖ + (‖w 1‖ + ‖w 3‖) + z * (‖w 2‖ + ‖w 4‖) with hS
  have hSpos : 0 < S := by
    by_contra hneg
    apply hw2
    have p0 := norm_nonneg (w 0)
    have p1 := norm_nonneg (w 1)
    have p2 := norm_nonneg (w 2)
    have p3 := norm_nonneg (w 3)
    have p4 := norm_nonneg (w 4)
    have q0 : 0 ≤ 2 * z ^ 2 * ‖w 0‖ := by positivity
    have q2 : 0 ≤ z * ‖w 2‖ := by positivity
    have q4 : 0 ≤ z * ‖w 4‖ := by positivity
    have r0 : 2 * z ^ 2 * ‖w 0‖ = 0 := by linarith
    have r1 : ‖w 1‖ = 0 := by linarith
    have r3 : ‖w 3‖ = 0 := by linarith
    have r2 : z * ‖w 2‖ = 0 := by linarith
    have r4 : z * ‖w 4‖ = 0 := by linarith
    have r0' : ‖w 0‖ = 0 := by
      rcases mul_eq_zero.1 r0 with h | h
      · exact absurd h (by positivity)
      · exact h
    have r2' := (mul_eq_zero.1 r2).resolve_left hz.ne'
    have r4' := (mul_eq_zero.1 r4).resolve_left hz.ne'
    funext i
    fin_cases i
    · exact norm_eq_zero.1 r0'
    · exact norm_eq_zero.1 r1
    · exact norm_eq_zero.1 r2'
    · exact norm_eq_zero.1 r3
    · exact norm_eq_zero.1 r4'
  have hmain : z * ‖μ‖ * S ≤ S := by
    have m0 := mul_le_mul_of_nonneg_left n0 (show 0 ≤ 2 * z ^ 3 by positivity)
    have m1 := mul_le_mul_of_nonneg_left n1 hz.le
    have m3 := mul_le_mul_of_nonneg_left n3 hz.le
    have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ z ^ 2 by positivity)
    have m4 := mul_le_mul_of_nonneg_left n4 (show 0 ≤ z ^ 2 by positivity)
    have a1 : 2 * z ^ 3 * ‖w 1‖ + z ^ 2 * ‖w 1‖ = ‖w 1‖ := by rw [← add_mul, h, one_mul]
    have a3 : 2 * z ^ 3 * ‖w 3‖ + z ^ 2 * ‖w 3‖ = ‖w 3‖ := by rw [← add_mul, h, one_mul]
    have : z * ‖μ‖ * S = 2 * z ^ 3 * (‖μ‖ * ‖w 0‖) + z * (‖μ‖ * ‖w 1‖) + z * (‖μ‖ * ‖w 3‖)
        + z ^ 2 * (‖μ‖ * ‖w 2‖) + z ^ 2 * (‖μ‖ * ‖w 4‖) := by rw [hS]; ring
    rw [this, hS]
    linarith
  have h1 : z * ‖μ‖ ≤ 1 := by
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) hSpos
    linarith
  have h2 : ‖μ‖ ≤ z⁻¹ := by
    rw [← one_div, le_div_iff₀ hz]; linarith
  have h3 : (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ := by
    rw [ofReal_norm]; rfl
  rw [h3]
  exact ENNReal.ofReal_le_ofReal h2

/-- The two-valued test vector: `1` on degree 3, `c = 2z/(1+z²)` on degree 2. -/
lemma test_vector {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E) (n : ℕ)
    (hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3)
    (z : ℝ) (hz : 0 < z) (h : 2 * z ^ 3 + z ^ 2 = 1)
    (I : V → ℝ) (hI2 : ∀ v, G.deg v = 2 → I v = 1) (hI3 : ∀ v, G.deg v = 3 → I v = 0)
    (hsum : ∑ v, I v = n) (hcard : (Fintype.card V : ℝ) = 2 * n) :
    G.F z (fun v => 1 + (2 * z / (1 + z ^ 2) - 1) * I v) ≤ 0 := by
  set c := 2 * z / (1 + z ^ 2) with hc
  have hc' : c * (1 + z ^ 2) = 2 * z := by rw [hc]; field_simp
  have hI0 : ∀ v, 0 ≤ I v := fun v => by
    rcases hd v with h | h
    · rw [hI2 v h]; norm_num
    · rw [hI3 v h]
  have a1 : ∑ v, (1 + (c - 1) * I v) ^ 2 * (1 + z ^ 2 * ((G.deg v : ℝ) - 1))
      = ∑ v, ((1 + 2 * z ^ 2) + (c ^ 2 * (1 + z ^ 2) - (1 + 2 * z ^ 2)) * I v) := by
    refine sum_congr rfl fun v _ => ?_
    rcases hd v with h | h
    · rw [hI2 v h, h]; push_cast; ring
    · rw [hI3 v h, h]; push_cast; ring
  have a2 : ∑ v, ((1 + 2 * z ^ 2) + (c ^ 2 * (1 + z ^ 2) - (1 + 2 * z ^ 2)) * I v)
      = n * (1 + 2 * z ^ 2 + c ^ 2 * (1 + z ^ 2)) := by
    rw [sum_add_distrib, ← mul_sum, hsum, sum_const, card_univ, nsmul_eq_mul, hcard]; ring
  have b1 : ∑ e, I (G.tail e) = 2 * n := by
    rw [G.sum_deg I, ← hsum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rcases hd v with h | h
    · rw [hI2 v h, h]; norm_num
    · rw [hI3 v h]; norm_num
  have b2 : ∑ e, I (G.head e) = 2 * n := by
    rw [← b1]; exact G.sum_inv (fun a _ => I a)
  have b3 : (∑ _e : E, (1:ℝ)) = 5 * n := by
    rw [G.sum_deg (fun _ => 1)]
    have : ∀ v ∈ (univ : Finset V), (1:ℝ) * (G.deg v : ℝ) = 3 - I v := fun v _ => by
      rcases hd v with h | h
      · rw [hI2 v h, h]; norm_num
      · rw [hI3 v h, h]; norm_num
    rw [sum_congr rfl this, sum_sub_distrib, hsum, sum_const, card_univ, nsmul_eq_mul, hcard]; ring
  have b4 : (n : ℝ) * (1 + 4 * c) ≤
      ∑ e, (1 + (c - 1) * I (G.tail e)) * (1 + (c - 1) * I (G.head e)) := by
    have : (n : ℝ) * (1 + 4 * c)
        = ∑ e, (1 + (c - 1) * I (G.tail e) + (c - 1) * I (G.head e)) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, b1, b2, b3]; ring
    rw [this]
    refine sum_le_sum fun e _ => ?_
    have := mul_nonneg (sq_nonneg (c - 1)) (mul_nonneg (hI0 (G.tail e)) (hI0 (G.head e)))
    nlinarith
  have key : 1 + 2 * z ^ 2 + c ^ 2 * (1 + z ^ 2) - z * (1 + 4 * c) = 0 := by
    have hne : (1 + z ^ 2) ≠ 0 := by positivity
    have : (1 + 2 * z ^ 2 + c ^ 2 * (1 + z ^ 2) - z * (1 + 4 * c)) * (1 + z ^ 2) = 0 := by
      have e1 : (1 + 2 * z ^ 2 + c ^ 2 * (1 + z ^ 2) - z * (1 + 4 * c)) * (1 + z ^ 2)
          = (1 + 2 * z ^ 2 - z) * (1 + z ^ 2) + (c * (1 + z ^ 2)) ^ 2
            - 4 * z * (c * (1 + z ^ 2)) := by ring
      rw [e1, hc']
      linear_combination (z - 1) * h
    exact (mul_eq_zero.1 this).resolve_right hne
  unfold MultiGraph.F
  rw [a1, a2]
  have := mul_le_mul_of_nonneg_left b4 hz.le
  have k2 : (n:ℝ) * (1 + 2 * z ^ 2 + c ^ 2 * (1 + z ^ 2)) - z * (n * (1 + 4 * c)) = 0 := by
    linear_combination (n:ℝ) * key
  linarith

theorem solution : Statement := by
  classical
  refine ⟨⟨Fin 2, Fin 5, inferInstance, inferInstance, H23, conn_H23, fun _ => rfl, rfl⟩, ?_⟩
  rintro r ⟨V, E, _, _, G, hconn, hprop, rfl⟩
  obtain ⟨z, hz, hz1, h⟩ := exists_z
  refine (rho_H23_le z hz h).trans ?_
  have : Nonempty V := hconn.1
  have hVpos : (0:ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have p2 := (hprop 2).trans prop_H23_2
  have p3 := (hprop 3).trans prop_H23_3
  unfold MultiGraph.degProportion at p2 p3
  rw [div_eq_div_iff hVpos.ne' two_ne_zero] at p2 p3
  set A := univ.filter fun v => G.deg v = 2 with hA
  set C := univ.filter fun v => G.deg v = 3 with hC
  have q2 : A.card * 2 = Fintype.card V := by
    have : ((A.card * 2 : ℕ) : ℚ) = (Fintype.card V : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have q3 : C.card * 2 = Fintype.card V := by
    have : ((C.card * 2 : ℕ) : ℚ) = (Fintype.card V : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    omega
  have hun : A ∪ C = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hdisj]; omega
  have hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3 := by
    intro v
    have : v ∈ A ∪ C := hun ▸ mem_univ v
    rcases mem_union.1 this with h | h
    · exact Or.inl (mem_filter.1 h).2
    · exact Or.inr (mem_filter.1 h).2
  let I : V → ℝ := fun v => if G.deg v = 2 then 1 else 0
  have hF := test_vector G A.card hd z hz h I (fun v hv => by simp [I, hv])
    (fun v hv => by simp [I, hv]) (by simp [I, hA])
    (by rw [← q2]; push_cast; ring)
  have hxne : (fun v => 1 + (2 * z / (1 + z ^ 2) - 1) * I v) ≠ 0 := by
    intro h0
    have hCpos : 0 < C.card := by
      have : 0 < Fintype.card V := Fintype.card_pos
      omega
    obtain ⟨v, hv⟩ := card_pos.1 hCpos
    have := congrFun h0 v
    simp [I, (mem_filter.1 hv).2] at this
  obtain ⟨u, hu, huz, y, hy, hR⟩ := G.exists_kernel z hz _ hxne hF
  refine le_trans (ENNReal.ofReal_le_ofReal (inv_anti₀ hu huz)) ?_
  exact G.rho_ge_of_kernel u hu (huz.trans_lt hz1)
    (fun v => by rcases hd v with h | h <;> omega) y hy hR

end Swarm
