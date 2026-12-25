import Mathlib

namespace Swarm

open Finset

/-- Stanley's chromatic symmetric function `X_G = ∑_κ ∏_v x_{κ(v)}`, over all proper colourings
`κ : V → {1, 2, ...}`, as a formal power series in the variables `x_1, x_2, ...`: the coefficient of
the monomial `x^m` is the number of proper colourings using each colour `i` exactly `m i` times. -/
noncomputable def chromaticSymm {V : Type} [Fintype V] (G : SimpleGraph V) :
    MvPowerSeries ℕ+ ℚ :=
  fun m => (Nat.card {κ : G.Coloring ℕ+ // ∑ v, Finsupp.single (κ v) 1 = m} : ℚ)

/-- The elementary symmetric function `e_k = ∑_{j_1 < ... < j_k} x_{j_1} ⋯ x_{j_k}` in the variables
`x_1, x_2, ...`: the sum of all squarefree monomials of degree `k`. -/
noncomputable def elem (k : ℕ) : MvPowerSeries ℕ+ ℚ :=
  open Classical in fun m => if (∀ i, m i ≤ 1) ∧ m.degree = k then 1 else 0

/-- `e_λ = e_{λ_1} e_{λ_2} ⋯` for an integer partition `λ`. -/
noncomputable def elemPart {n : ℕ} (l : n.Partition) : MvPowerSeries ℕ+ ℚ :=
  (l.parts.map elem).prod

/-- `c` is the family of coefficients of `X_G` in the elementary basis: `X_G = ∑_λ c_λ e_λ`, the sum
being over the integer partitions `λ` of the number of vertices. So `c l` is `[e_l] X_G`. -/
def IsElemExpansion {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : (Fintype.card V).Partition → ℚ) : Prop :=
  chromaticSymm G = ∑ l, c l • elemPart l

/-- `G` has a connected partition of type `l`: a partition of the vertex set into blocks that induce
connected subgraphs, the sizes of the blocks being the parts of `l`. -/
def HasConnectedPartition {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (l : (Fintype.card V).Partition) : Prop :=
  ∃ P : Finpartition (univ : Finset V),
    (∀ B ∈ P.parts, (G.induce (B : Set V)).Connected) ∧ P.parts.val.map Finset.card = l.parts

/-- CPET: `G` has a connected partition of every type. -/
def IsCPET {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ l : (Fintype.card V).Partition, HasConnectedPartition G l

/-- Problem 4.9 of E. Y. H. Li, "A quantitative way to e-positivity of trees" (arXiv:2503.09484),
as an assertion: for every CPET tree `T` with maximum degree `4` and an odd number `n` of vertices,
the coefficient `[e_(3, 2^((n-3)/2))] X_T` in the elementary basis is negative. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → IsCPET T → T.maxDegree = 4 → Odd (Fintype.card V) →
    ∀ c : (Fintype.card V).Partition → ℚ, IsElemExpansion T c →
    ∀ l : (Fintype.card V).Partition,
      l.parts = 3 ::ₘ Multiset.replicate ((Fintype.card V - 3) / 2) 2 → c l < 0

/-! ### Restriction to finitely many variables -/

section restrict

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The chromatic symmetric polynomial in `N` variables. -/
noncomputable def chromPoly (N : ℕ) : MvPolynomial (Fin N) ℚ :=
  ∑ κ : V → Fin N with (∀ u v, G.Adj u v → κ u ≠ κ v), ∏ v, MvPolynomial.X (κ v)

omit [DecidableEq V] in
lemma prod_X_eq {N : ℕ} (κ : V → Fin N) :
    (∏ v, MvPolynomial.X (κ v) : MvPolynomial (Fin N) ℚ) =
      MvPolynomial.monomial (∑ v, Finsupp.single (κ v) 1) 1 := by
  rw [MvPolynomial.monomial_sum_one]; rfl

omit [DecidableEq V] in
lemma sum_embDomain {N : ℕ} (e : Fin N ↪ ℕ+) (κ : V → Fin N) :
    (∑ v, Finsupp.single (κ v) 1 : Fin N →₀ ℕ).embDomain e = ∑ v, Finsupp.single (e (κ v)) 1 := by
  rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
  simp [Finsupp.mapDomain_single]

lemma degree_embDomain {N : ℕ} (e : Fin N ↪ ℕ+) (m : Fin N →₀ ℕ) :
    (m.embDomain e).degree = m.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]
  simp

lemma kill_chrom {N : ℕ} (e : Fin N ↪ ℕ+) :
    MvPowerSeries.killCompl e (chromaticSymm G) = (chromPoly G N : MvPowerSeries (Fin N) ℚ) := by
  ext m
  rw [MvPowerSeries.coeff_killCompl, MvPolynomial.coeff_coe, chromPoly, MvPolynomial.coeff_sum]
  simp_rw [prod_X_eq, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole, Finset.filter_filter]
  change ((Nat.card {κ : G.Coloring ℕ+ // ∑ v, Finsupp.single (κ v) 1 = m.embDomain e} : ℕ) : ℚ) = _
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun κ => ⟨SimpleGraph.Coloring.mk (fun v => e (κ.1 v))
      (fun {u v} h h' => κ.2.1 u v h (e.injective h')), ?_⟩) ⟨?_, ?_⟩)
  · exact (sum_embDomain e κ.1).symm.trans (congrArg _ κ.2.2)
  · intro κ κ' h
    apply Subtype.ext
    funext v
    have := congrArg (fun k => k.1 v) h
    exact e.injective this
  · rintro ⟨κ, hκ⟩
    have hr : ∀ v, ∃ i, e i = κ v := by
      intro v
      have h1 : (∑ v, Finsupp.single (κ v) 1 : ℕ+ →₀ ℕ) (κ v) ≠ 0 := by
        rw [Finsupp.finsetSum_apply]
        have : 0 < ∑ w, (Finsupp.single (κ w) 1 : ℕ+ →₀ ℕ) (κ v) :=
          Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨v, mem_univ v, by simp⟩
        omega
      rw [hκ] at h1
      by_contra hn
      exact h1 (Finsupp.embDomain_of_notMem_range _ _ _ (by simpa using hn))
    choose f hf using hr
    refine ⟨⟨f, ?_, ?_⟩, ?_⟩
    · intro u v h h'
      exact κ.valid h (by rw [← hf u, ← hf v, h'])
    · apply Finsupp.embDomain_injective e
      rw [sum_embDomain, ← hκ]
      simp_rw [hf]
    · apply Subtype.ext
      apply RelHom.ext
      intro v
      exact hf v

lemma kill_elem {N : ℕ} (e : Fin N ↪ ℕ+) (k : ℕ) :
    MvPowerSeries.killCompl e (elem k) =
      (MvPolynomial.esymm (Fin N) ℚ k : MvPowerSeries (Fin N) ℚ) := by
  classical
  ext m
  rw [MvPowerSeries.coeff_killCompl, MvPolynomial.coeff_coe, MvPolynomial.esymm_eq_sum_monomial,
    MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change (if _ then (1 : ℚ) else 0) = _
  have hdeg : (m.embDomain e).degree = m.degree := degree_embDomain e m
  have hle : (∀ i, m.embDomain e i ≤ 1) ↔ ∀ i, m i ≤ 1 := by
    constructor
    · intro h i
      simpa using h (e i)
    · intro h i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        simpa using h j
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hi]; omega
  have hval : ∀ (t : Finset (Fin N)) (i : Fin N),
      (∑ j ∈ t, Finsupp.single j 1 : Fin N →₀ ℕ) i = if i ∈ t then 1 else 0 := by
    intro t i
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have hsupp : ∀ t : Finset (Fin N), (∑ j ∈ t, Finsupp.single j 1 : Fin N →₀ ℕ).support = t := by
    intro t; ext i; rw [Finsupp.mem_support_iff, hval]; simp
  rw [hdeg, hle]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hm : (∑ j ∈ m.support, Finsupp.single j 1 : Fin N →₀ ℕ) = m := by
      ext i
      rw [hval]
      have := h1 i
      split_ifs with h3
      · have := Finsupp.mem_support_iff.1 h3; omega
      · have := Finsupp.notMem_support_iff.1 h3; omega
    have hc : m.support.card = k := by
      rw [← h2]
      conv_rhs => rw [← hm]
      simp
    rw [Finset.sum_eq_single m.support]
    · rw [ite_eq_left hm]
    · intro t _ hne
      rw [ite_eq_right]
      intro h; apply hne; rw [← h, hsupp]
    · intro hn
      exact absurd (by simp [hc]) hn
  · symm
    apply Finset.sum_eq_zero
    intro t ht
    rw [ite_eq_right]
    rintro rfl
    apply h
    constructor
    · intro i; rw [hval]; split_ifs <;> omega
    · simpa using (mem_powersetCard.1 ht).2

lemma kill_elemPart {N n : ℕ} (e : Fin N ↪ ℕ+) (l : n.Partition) :
    MvPowerSeries.killCompl e (elemPart l) =
      (MvPolynomial.esymmPart (Fin N) ℚ l : MvPowerSeries (Fin N) ℚ) := by
  rw [elemPart, MvPolynomial.esymmPart, map_multiset_prod, Multiset.map_map,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro k _
  exact kill_elem e k

lemma kill_sum {N n : ℕ} (e : Fin N ↪ ℕ+) (c : n.Partition → ℚ) :
    MvPowerSeries.killCompl e (∑ l, c l • elemPart l) =
      ((∑ l, c l • MvPolynomial.esymmPart (Fin N) ℚ l : MvPolynomial (Fin N) ℚ) :
        MvPowerSeries (Fin N) ℚ) := by
  rw [map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, kill_elemPart, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  ext m
  simp

lemma chromPoly_eq {c : (Fintype.card V).Partition → ℚ} (h : IsElemExpansion G c) (N : ℕ) :
    chromPoly G N = ∑ l, c l • MvPolynomial.esymmPart (Fin N) ℚ l := by
  let e : Fin N ↪ ℕ+ := ⟨fun i => ⟨i.1 + 1, by omega⟩, fun i j h => by
    have := congrArg PNat.val h
    simp at this
    exact Fin.ext this⟩
  apply MvPolynomial.coe_injective
  rw [← kill_chrom G e, h, kill_sum]

/-! ### Existence of the elementary expansion -/

lemma esymm_homog (N k : ℕ) : (MvPolynomial.esymm (Fin N) ℚ k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  apply MvPolynomial.IsHomogeneous.sum
  intro t ht
  have := MvPolynomial.IsHomogeneous.prod t (fun i => (MvPolynomial.X i : MvPolynomial (Fin N) ℚ))
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X _ _)
  simpa [(mem_powersetCard.1 ht).2] using this

lemma multiset_homog (N : ℕ) (s : Multiset ℕ) :
    (s.map (MvPolynomial.esymm (Fin N) ℚ)).prod.IsHomogeneous s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin N) ℚ
  | cons a s ih => simpa using (esymm_homog N a).mul ih

lemma chrom_homog (N : ℕ) : (chromPoly G N).IsHomogeneous (Fintype.card V) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro κ _
  have := MvPolynomial.IsHomogeneous.prod univ
    (fun v => (MvPolynomial.X (κ v) : MvPolynomial (Fin N) ℚ))
    (fun _ => 1) (fun i _ => MvPolynomial.isHomogeneous_X _ _)
  simpa using this

lemma chrom_symm (N : ℕ) : (chromPoly G N).IsSymmetric := by
  intro σ
  simp only [chromPoly, map_sum, map_prod, MvPolynomial.rename_X]
  refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl V) σ) ?_ ?_
  · intro κ; simp
  · intro κ _; simp

lemma symm_mem_span (n : ℕ) (p : MvPolynomial (Fin n) ℚ) (hs : p.IsSymmetric)
    (hh : p.IsHomogeneous n) :
    p ∈ Submodule.span ℚ (Set.range (MvPolynomial.esymmPart (n := n) (Fin n) ℚ)) := by
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_fin_surjective ℚ (le_refl n) ⟨p, hs⟩
  have hq' : p = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℚ (i + 1)) q := by
    rw [← MvPolynomial.esymmAlgHom_apply, hq]
  rw [← MvPolynomial.homogeneousComponent_eq_self hh, hq', q.as_sum, map_sum, map_sum]
  apply Submodule.sum_mem
  intro t _
  rw [MvPolynomial.aeval_monomial]
  let s : Multiset ℕ := ∑ i : Fin n, Multiset.replicate (t i) (i.1 + 1)
  have hprod : (t.prod fun i k => MvPolynomial.esymm (Fin n) ℚ (i + 1) ^ k) =
      (s.map (MvPolynomial.esymm (Fin n) ℚ)).prod := by
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [s]
    rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    simp
  have hpos : ∀ {i}, i ∈ s → 0 < i := by
    intro i hi
    simp only [s, Multiset.mem_sum, mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := hi
    have := Multiset.eq_of_mem_replicate hj
    omega
  rw [hprod, MvPolynomial.algebraMap_eq, MvPolynomial.homogeneousComponent_C_mul]
  by_cases hn : s.sum = n
  · rw [MvPolynomial.homogeneousComponent_eq_self (hn ▸ multiset_homog n s),
      ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hpos, hn⟩, rfl⟩)
  · rw [MvPolynomial.homogeneousComponent_of_mem (multiset_homog n s), ite_eq_right (Ne.symm hn)]
    simp

/-- `X_G` does have an expansion in the elementary basis. -/
theorem exists_expansion : ∃ c, IsElemExpansion G c := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1
    (symm_mem_span _ _ (chrom_symm G _) (chrom_homog G (Fintype.card V)))
  refine ⟨c, ?_⟩
  have key : ∀ (N : ℕ) (e : Fin N ↪ ℕ+) (m : ℕ+ →₀ ℕ), m ∈ Set.range (Finsupp.embDomain e) →
      chromPoly G N = ∑ l, c l • MvPolynomial.esymmPart (Fin N) ℚ l →
      MvPowerSeries.coeff m (chromaticSymm G) =
        MvPowerSeries.coeff m (∑ l, c l • elemPart l) := by
    rintro N e _ ⟨m, rfl⟩ h
    rw [← MvPowerSeries.coeff_killCompl, ← MvPowerSeries.coeff_killCompl, kill_chrom, kill_sum, h]
  have emb : ∀ (N : ℕ) (m : ℕ+ →₀ ℕ), m.support.card ≤ N →
      ∃ e : Fin N ↪ ℕ+, m ∈ Set.range (Finsupp.embDomain e) := by
    intro N m hN
    obtain ⟨S, hS, hcard⟩ := Infinite.exists_superset_card_eq m.support N hN
    refine ⟨(S.equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    rw [Finsupp.mem_range_embDomain_iff]
    intro x hx
    exact ⟨S.equivFinOfCardEq hcard ⟨x, hS hx⟩, by simp⟩
  ext m
  by_cases hm : m.degree = Fintype.card V
  · have hle : m.support.card ≤ Fintype.card V := by
      rw [← hm, Finsupp.degree, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    obtain ⟨e, he⟩ := emb _ m hle
    exact key _ e m he hc.symm
  · obtain ⟨N, hN⟩ : ∃ N, m.support.card ≤ N := ⟨_, le_rfl⟩
    obtain ⟨e, m', rfl⟩ := emb N m hN
    have hd : m'.degree ≠ Fintype.card V := by
      rwa [degree_embDomain] at hm
    rw [← MvPowerSeries.coeff_killCompl, ← MvPowerSeries.coeff_killCompl, kill_chrom, kill_sum,
      MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, (chrom_homog G _).coeff_eq_zero hd]
    symm
    apply MvPolynomial.IsHomogeneous.coeff_eq_zero (n := Fintype.card V) _ hd
    apply MvPolynomial.IsHomogeneous.sum
    intro l _
    rw [MvPolynomial.smul_eq_C_mul]
    apply MvPolynomial.IsHomogeneous.C_mul
    have := multiset_homog N l.parts
    rw [l.parts_sum] at this
    exact this

end restrict

/-! ### Evaluation of a tree sum by dynamic programming -/

section dp

variable {R : Type} [CommRing R] (par : ℕ → ℕ) (hp : ∀ i, par i ≤ i)

/-- Sum over all maps `κ : {0, ..., n-1} → {0, 1, 2}` in which every `i ≠ 0` gets a colour different
from that of `par i`, with weights `g i (κ i)`. -/
def Z (n : ℕ) (g : ℕ → Fin 3 → R) : R :=
  ∑ κ : Fin n → Fin 3, (∏ i : Fin n, g i (κ i)) *
    ∏ i : Fin n, if i.1 ≠ 0 ∧ κ i = κ ⟨par i, (hp i).trans_lt i.2⟩ then 0 else 1

lemma Z_step (n : ℕ) (hn : par n < n) (g : ℕ → Fin 3 → R) :
    Z par hp (n + 1) g =
      Z par hp n (fun i a => g i a * if par n = i then (∑ d, if d = a then 0 else g n d) else 1) := by
  have hn0 : n ≠ 0 := by omega
  unfold Z
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin 3)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro κ _
  have h1 : ∀ d : Fin 3, ∀ i : Fin n,
      (Fin.snoc (α := fun _ => Fin 3) κ d : Fin (n + 1) → Fin 3)
        ⟨par i, (hp i).trans_lt (i.2.trans (Nat.lt_succ_self n))⟩ =
        κ ⟨par i, (hp i).trans_lt i.2⟩ := by
    intro d i
    exact Fin.snoc_castSucc (α := fun _ => Fin 3) d κ ⟨par i, (hp i).trans_lt i.2⟩
  have h2 : ∀ d : Fin 3, (Fin.snoc (α := fun _ => Fin 3) κ d : Fin (n + 1) → Fin 3)
        ⟨par n, hn.trans (Nat.lt_succ_self n)⟩ = κ ⟨par n, hn⟩ := by
    intro d
    exact Fin.snoc_castSucc (α := fun _ => Fin 3) d κ ⟨par n, hn⟩
  have h3 : (∏ i : Fin n, if par n = i.1 then (∑ d, if d = κ i then 0 else g n d) else 1) =
      ∑ d, if d = κ ⟨par n, hn⟩ then 0 else g n d := by
    rw [Finset.prod_eq_single (⟨par n, hn⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h; exact hb (Fin.ext h.symm)
    · simp
  rw [Finset.prod_mul_distrib, h3, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_castSucc, Fin.val_last, h1, h2]
  by_cases h : d = κ ⟨par n, hn⟩
  · simp [h, hn0]
  · simp [h]

lemma Z_eval (N : ℕ) (hpar : ∀ n, 0 < n → par n < n) (x : Fin 3 → R) (W : ℕ → Fin 3 → R)
    (hW : ∀ i < N + 1, ∀ a, W i a =
      x a * ∏ j ∈ (Ico (i + 1) (N + 1)) with par j = i, ∑ d, if d = a then 0 else W j d) :
    Z par hp (N + 1) (fun _ => x) = ∑ a, W 0 a := by
  have key : ∀ k ≤ N, Z par hp (N + 1) (fun _ => x) = Z par hp (N + 1 - k) (fun i a =>
      x a * ∏ j ∈ (Ico (N + 1 - k) (N + 1)) with par j = i, ∑ d, if d = a then 0 else W j d) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      obtain ⟨n, hn⟩ : ∃ n, N + 1 - k = n + 1 := ⟨N - k, by omega⟩
      have hn' : N + 1 - (k + 1) = n := by omega
      rw [hn, hn', Z_step par hp n (hpar n (by omega))]
      congr 1
      funext i a
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (show n < N + 1 by omega), Finset.filter_insert]
      simp_rw [← hW n (by omega)]
      by_cases h : par n = i
      · simp only [h, ite_true]
        rw [Finset.prod_insert (by simp)]
        ring
      · simp [h]
  rw [key N le_rfl]
  have h1 : N + 1 - N = 1 := by omega
  rw [h1]
  simp_rw [Z]
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [hW 0 (by omega)]
  simp

end dp

/-! ### The tree -/

/-- Parent function of the tree on `{0, ..., 22}`. The path is `0, ..., 10, 12, 15, ..., 22`; the
vertex `11` is a leaf at `10`, and `13`, `14` are leaves at `12`. -/
def par (i : ℕ) : ℕ :=
  if i = 12 then 10 else if i = 14 then 12 else if i = 15 then 12 else i - 1

lemma par_le (i : ℕ) : par i ≤ i := by unfold par; split_ifs <;> omega

lemma par_lt (i : ℕ) (h : 0 < i) : par i < i := by unfold par; split_ifs <;> omega

/-- The counterexample: a tree with 23 vertices. -/
def T : SimpleGraph (Fin 23) where
  Adj i j := (i.1 ≠ 0 ∧ par i = j) ∨ (j.1 ≠ 0 ∧ par j = i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by
    have := par_lt i
    omega⟩

instance : DecidableRel T.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.1 ≠ 0 ∧ par i = j) ∨ (j.1 ≠ 0 ∧ par j = i)))

/-- The vertices `s, ..., s + m - 1`. -/
def chunk (s m : ℕ) : Finset (Fin 23) := univ.filter fun i => s ≤ i.1 ∧ i.1 < s + m

lemma chunk_connected (s m : ℕ) (hm : 0 < m) (hs : s + m ≤ 23)
    (h : ∀ i, s < i → i < s + m → s ≤ par i) :
    (T.induce (chunk s m : Set (Fin 23))).Connected := by
  have h0 : (⟨s, by omega⟩ : Fin 23) ∈ (chunk s m : Set (Fin 23)) := by simp [chunk]; omega
  have key : ∀ n (hn : n < 23) (hmem : (⟨n, hn⟩ : Fin 23) ∈ (chunk s m : Set (Fin 23))),
      (T.induce (chunk s m : Set (Fin 23))).Reachable ⟨_, hmem⟩ ⟨_, h0⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hmem
      have hmem' : s ≤ n ∧ n < s + m := by simpa [chunk] using hmem
      rcases Nat.eq_or_lt_of_le hmem'.1 with h1 | h1
      · subst h1; exact SimpleGraph.Reachable.refl _
      · have hlt := par_lt n (by omega)
        have hge := h n h1 hmem'.2
        have hm2 : (⟨par n, by omega⟩ : Fin 23) ∈ (chunk s m : Set (Fin 23)) := by
          simp [chunk]; omega
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_)
          (ih (par n) hlt (by omega) hm2)
        change T.Adj _ _
        exact Or.inl ⟨by simp; omega, rfl⟩
  have : Nonempty (chunk s m : Set (Fin 23)) := ⟨⟨_, h0⟩⟩
  exact SimpleGraph.Connected.mk fun a b => (key a.1.1 a.1.2 a.2).trans (key b.1.1 b.1.2 b.2).symm

/-- `s, ..., s + m - 1` is an admissible block. -/
def okChunk (s m : ℕ) : Bool :=
  decide (0 < m) && decide (s + m ≤ 23) && (m == 1 || (s != 11 && s != 13 && s != 14))

lemma okChunk_connected {s m : ℕ} (h : okChunk s m = true) :
    0 < m ∧ s + m ≤ 23 ∧ (T.induce (chunk s m : Set (Fin 23))).Connected := by
  simp only [okChunk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, chunk_connected s m h1 h2 ?_⟩
  intro i hi hi'
  unfold par
  split_ifs <;> omega

/-- Search for an arrangement of the block sizes `l` along `s, ..., 22`. -/
def find : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | f + 1, s, l =>
    match l with
    | [] => s == 23
    | _ => l.any fun m => okChunk s m && find f (s + m) (l.erase m)

lemma chunk_card {s m : ℕ} (h : s + m ≤ 23) : (chunk s m).card = m := by
  have : (chunk s m).map Fin.valEmbedding = Ico s (s + m) := by
    ext i
    simp only [chunk, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hi; exact ⟨⟨i, by omega⟩, hi, rfl⟩
  rw [← card_map, this]; simp

lemma find_sound (f s : ℕ) (l : List ℕ) (h : find f s l = true) :
    ∃ P : Finpartition (univ.filter fun i : Fin 23 => s ≤ i.1),
      (∀ B ∈ P.parts, (T.induce (B : Set (Fin 23))).Connected) ∧
        P.parts.val.map Finset.card = (l : Multiset ℕ) := by
  induction f generalizing s l with
  | zero => simp [find] at h
  | succ f ih =>
    cases l with
    | nil =>
      have hs : s = 23 := by simpa [find] using h
      subst hs
      have : (univ.filter fun i : Fin 23 => 23 ≤ i.1) = ⊥ := by decide
      rw [this]
      exact ⟨Finpartition.empty _, by simp [Finpartition.empty], by simp [Finpartition.empty]⟩
    | cons a t =>
      simp only [find] at h
      rw [List.any_eq_true] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨P, hP, hc⟩ := ih _ _ h2
      obtain ⟨hm0, hs, hconn⟩ := okChunk_connected h1
      have hne : chunk s m ≠ ⊥ := by
        intro h
        have := chunk_card hs
        rw [h] at this
        simp at this; omega
      have hdis : Disjoint (univ.filter fun i : Fin 23 => s + m ≤ i.1) (chunk s m) := by
        rw [Finset.disjoint_left]
        intro i; simp [chunk]; omega
      have hun : (univ.filter fun i : Fin 23 => s + m ≤ i.1) ⊔ chunk s m =
          univ.filter fun i : Fin 23 => s ≤ i.1 := by
        ext i; simp [chunk]; omega
      have hnot : chunk s m ∉ P.parts := fun h =>
        hne (hdis.symm.eq_bot_of_le (P.le h))
      refine ⟨P.extend hne hdis hun, ?_, ?_⟩
      · intro B hB
        rw [Finpartition.extend_parts, Finset.mem_insert] at hB
        rcases hB with rfl | hB
        · exact hconn
        · exact hP B hB
      · rw [Finpartition.extend_parts, Finset.insert_val_of_notMem hnot, Multiset.map_cons, hc,
          chunk_card hs, Multiset.cons_coe]
        exact Multiset.coe_eq_coe.2 (List.perm_cons_erase hm).symm

/-- Check `f` on all weakly decreasing lists of positive integers with sum `r` and largest entry at
most `b`, each put in reverse order in front of `acc`. -/
def allP (f : List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | k + 1, r, b, acc =>
    if r = 0 then f acc
    else (List.range (min b r)).all fun m => allP f k (r - (m + 1)) (m + 1) ((m + 1) :: acc)

lemma allP_sound (f : List ℕ → Bool) (k r b : ℕ) (acc : List ℕ) (h : allP f k r b acc = true)
    (l : List ℕ) (hs : l.Pairwise (· ≥ ·)) (hb : ∀ x ∈ l, 0 < x ∧ x ≤ b) (hr : l.sum = r) :
    f (l.reverse ++ acc) = true := by
  induction k generalizing r b acc l with
  | zero => simp [allP] at h
  | succ k ih =>
    cases l with
    | nil =>
      have : r = 0 := by simpa using hr.symm
      simpa [allP, this] using h
    | cons a t =>
      obtain ⟨ha0, hab⟩ := hb a (by simp)
      rw [List.sum_cons] at hr
      have hr0 : r ≠ 0 := by omega
      simp only [allP, hr0, ite_false, List.all_eq_true, List.mem_range] at h
      have h' := h (a - 1) (by omega)
      rw [show a - 1 + 1 = a by omega] at h'
      have := ih _ _ _ h' t (List.pairwise_cons.1 hs).2
        (fun x hx => ⟨(hb x (by simp [hx])).1, (List.pairwise_cons.1 hs).1 x hx⟩) (by omega)
      simpa using this

lemma check : allP (fun l => find 24 0 l.reverse) 24 23 23 [] = true := by decide +kernel

theorem T_CPET : IsCPET T := by
  intro l
  have hsum : l.parts.sum = 23 := by simpa using l.parts_sum
  have hperm : (l.parts.sort (· ≥ ·) : Multiset ℕ) = l.parts := Multiset.sort_eq _ _
  have h := allP_sound _ _ _ _ _ check (l.parts.sort (· ≥ ·)) (Multiset.pairwise_sort _ _)
    (fun x hx => by
      have hx' : x ∈ l.parts := (Multiset.mem_sort _).1 hx
      exact ⟨l.parts_pos hx', hsum ▸ Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx'⟩)
    (by rw [← Multiset.sum_coe, hperm, hsum])
  obtain ⟨P, hP, hc⟩ := find_sound _ _ _ h
  have hu : (univ.filter fun i : Fin 23 => 0 ≤ i.1) = univ := by simp
  refine ⟨P.copy hu, hP, ?_⟩
  change P.parts.val.map Finset.card = _
  rw [hc]; simp

theorem T_tree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have h := chunk_connected 0 23 (by omega) (by omega) (fun _ _ _ => Nat.zero_le _)
    have hu : (chunk 0 23 : Set (Fin 23)) = Set.univ := by ext i; simp [chunk]
    rw [hu] at h
    exact (SimpleGraph.induceUnivIso T).connected_iff.1 h
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

theorem T_maxDegree : T.maxDegree = 4 := by decide +kernel

/-! ### The coefficient -/

open TrivSqZeroExt in
/-- The evaluation point `(ε, 1, -1-ε)` in the dual numbers; note that its `e_1` vanishes. -/
def pt : Fin 3 → DualNumber ℚ := ![inr 1, 1, inl (-1) + inr (-1)]

/-- Table for the tree sum: values `(p, q)` for `p + q ε`. -/
def tab : List (List (ℚ × ℚ)) :=
  [[(0, -2), (-1, -13), (1, 10)],
  [(0, 0), (-1, -9), (-1, -13)],
  [(0, 2), (1, 10), (-1, -11)],
  [(0, 0), (1, 10), (1, 10)],
  [(0, -2), (-1, -7), (1, 12)],
  [(0, 0), (-1, -11), (-1, -7)],
  [(0, 2), (1, 4), (-1, -13)],
  [(0, 0), (1, 12), (1, 4)],
  [(0, -2), (-1, -1), (1, 14)],
  [(0, 0), (-1, -13), (-1, -1)],
  [(0, 0), (1, 0), (-1, -13)],
  [(0, 1), (1, 0), (-1, -1)],
  [(0, 0), (1, 11), (-1, 0)],
  [(0, 1), (1, 0), (-1, -1)],
  [(0, 1), (1, 0), (-1, -1)],
  [(0, 0), (1, -3), (1, 11)],
  [(0, -2), (-1, -8), (1, -1)],
  [(0, 0), (-1, 2), (-1, -8)],
  [(0, 2), (1, 5), (-1, 0)],
  [(0, 0), (1, -1), (1, 5)],
  [(0, -2), (-1, -2), (1, 1)],
  [(0, 0), (-1, 0), (-1, -2)],
  [(0, 1), (1, 0), (-1, -1)]]

open TrivSqZeroExt in
/-- `W i a`: sum over colourings of the subtree below `i` in which `i` has colour `a`. -/
def W (i : ℕ) (a : Fin 3) : DualNumber ℚ :=
  let p := (tab.getD i []).getD a (0, 0)
  inl p.1 + inr p.2

lemma W_spec : ∀ i < 22 + 1, ∀ a, W i a =
    pt a * ∏ j ∈ (Ico (i + 1) (22 + 1)) with par j = i, ∑ d, if d = a then 0 else W j d := by
  have h : ∀ i < 23, ∀ a, TrivSqZeroExt.fst (W i a) = TrivSqZeroExt.fst (pt a *
      ∏ j ∈ (Ico (i + 1) (22 + 1)) with par j = i, ∑ d, if d = a then 0 else W j d) ∧
      TrivSqZeroExt.snd (W i a) = TrivSqZeroExt.snd (pt a *
      ∏ j ∈ (Ico (i + 1) (22 + 1)) with par j = i, ∑ d, if d = a then 0 else W j d) := by
    decide +kernel
  intro i hi a
  exact TrivSqZeroExt.ext (h i hi a).1 (h i hi a).2

lemma chromPoly_eval :
    MvPolynomial.aeval pt (chromPoly T 3) = (TrivSqZeroExt.inr (-5) : DualNumber ℚ) := by
  have h1 : MvPolynomial.aeval pt (chromPoly T 3) = Z par par_le (22 + 1) (fun _ => pt) := by
    rw [chromPoly, map_sum, Z, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro κ _
    by_cases h : ∀ u v, T.Adj u v → κ u ≠ κ v
    · rw [ite_eq_left h, map_prod]
      simp only [MvPolynomial.aeval_X]
      symm
      convert mul_one _
      apply Finset.prod_eq_one
      intro i _
      rw [ite_eq_right]
      rintro ⟨h0, h1⟩
      exact h _ _ (Or.inl ⟨h0, rfl⟩) h1
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨u, v, huv, hc⟩ := h
      symm
      have aux : ∀ i j : Fin 23, i.1 ≠ 0 → par i = j → κ i = κ j →
          (∏ i : Fin 23, if i.1 ≠ 0 ∧ κ i = κ ⟨par i, (par_le i).trans_lt i.2⟩
            then (0 : DualNumber ℚ) else 1) = 0 := by
        intro i j h0 hj hk
        apply Finset.prod_eq_zero (mem_univ i)
        rw [ite_eq_left]
        refine ⟨h0, hk.trans (congrArg κ (Fin.ext hj.symm))⟩
      rcases huv with ⟨h0, hj⟩ | ⟨h0, hj⟩
      · exact mul_eq_zero_of_right _ (aux u v h0 hj hc)
      · exact mul_eq_zero_of_right _ (aux v u h0 hj hc.symm)
  rw [h1, Z_eval par par_le 22 par_lt pt W W_spec]
  apply TrivSqZeroExt.ext <;> decide +kernel

/-- Value of `e_k` at the evaluation point. -/
noncomputable def ev (k : ℕ) : DualNumber ℚ :=
  MvPolynomial.aeval pt (MvPolynomial.esymm (Fin 3) ℚ k)

lemma ev_one : ev 1 = 0 := by
  rw [ev, MvPolynomial.esymm_one, map_sum]
  simp only [MvPolynomial.aeval_X]
  apply TrivSqZeroExt.ext <;> decide +kernel

lemma ev_two : ev 2 = TrivSqZeroExt.inl (-1) + TrivSqZeroExt.inr (-1) := by
  rw [ev, MvPolynomial.esymm, map_sum]
  simp only [map_prod, MvPolynomial.aeval_X]
  apply TrivSqZeroExt.ext <;> decide +kernel

lemma ev_three : ev 3 = TrivSqZeroExt.inr (-1) := by
  rw [ev, MvPolynomial.esymm, map_sum]
  simp only [map_prod, MvPolynomial.aeval_X]
  apply TrivSqZeroExt.ext <;> decide +kernel

lemma ev_big (k : ℕ) (h : 4 ≤ k) : ev k = 0 := by
  rw [ev, MvPolynomial.esymm, Finset.powersetCard_eq_empty.2 (by simp; omega)]
  simp

lemma ev_multiset (s : Multiset ℕ) (hpos : ∀ k ∈ s, 0 < k) (hs : s.sum = 23) :
    (s.map ev).prod =
      if s = 3 ::ₘ Multiset.replicate 10 2 then TrivSqZeroExt.inr (-1) else 0 := by
  by_cases h23 : ∀ k ∈ s, k = 2 ∨ k = 3
  · obtain ⟨i, j, rfl⟩ : ∃ i j, s = Multiset.replicate i 2 + Multiset.replicate j 3 := by
      refine ⟨s.count 2, s.count 3, ?_⟩
      ext a
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases ha : a ∈ s
      · rcases h23 a ha with rfl | rfl <;> simp
      · have h0 := Multiset.count_eq_zero.2 ha
        split_ifs with h1 h2 h2
        · omega
        · subst h1; omega
        · subst h2; omega
        · omega
    have hij : i * 2 + j * 3 = 23 := by simpa using hs
    have he3 : ev 3 * ev 3 = 0 := by rw [ev_three]; simp
    by_cases hj : j = 1
    · subst hj
      obtain rfl : i = 10 := by omega
      rw [ite_eq_left (by decide)]
      simp only [Multiset.map_add, Multiset.map_replicate, Multiset.prod_add,
        Multiset.prod_replicate, ev_two, ev_three]
      apply TrivSqZeroExt.ext <;> decide +kernel
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      rw [ite_eq_right]
      · rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.map_replicate,
          Multiset.prod_replicate, Multiset.prod_replicate, pow_add, pow_two, he3]
        simp
      · intro h
        have := congrArg (Multiset.count 3) h
        simp [Multiset.count_replicate] at this
  · push Not at h23
    obtain ⟨k, hk, h2, h3⟩ := h23
    have h0 : ev k = 0 := by
      have := hpos k hk
      rcases Nat.lt_or_ge k 4 with h | h
      · obtain rfl : k = 1 := by omega
        exact ev_one
      · exact ev_big k h
    rw [ite_eq_right]
    · exact Multiset.prod_eq_zero (h0 ▸ Multiset.mem_map_of_mem ev hk)
    · rintro rfl
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at hk
      omega

/-- In every elementary expansion of `X_T` the coefficient of `e_(3, 2^10)` is `5`. -/
theorem coeff_eq_five (c : (Fintype.card (Fin 23)).Partition → ℚ) (hc : IsElemExpansion T c)
    (l : (Fintype.card (Fin 23)).Partition) (hl : l.parts = 3 ::ₘ Multiset.replicate 10 2) :
    c l = 5 := by
  have h := congrArg (MvPolynomial.aeval pt) (chromPoly_eq T hc 3)
  rw [chromPoly_eval, map_sum] at h
  have h2 : ∀ l' : (Fintype.card (Fin 23)).Partition,
      MvPolynomial.aeval pt (c l' • MvPolynomial.esymmPart (Fin 3) ℚ l') =
        if l' = l then (TrivSqZeroExt.inr (-(c l)) : DualNumber ℚ) else 0 := by
    intro l'
    rw [map_smul, MvPolynomial.esymmPart, map_multiset_prod, Multiset.map_map]
    have h3 := ev_multiset l'.parts (fun k hk => l'.parts_pos hk) (by simpa using l'.parts_sum)
    change c l' • (l'.parts.map ev).prod = _
    rw [h3, ← hl]
    by_cases hll : l' = l
    · subst hll
      simp only [ite_true]
      rw [← TrivSqZeroExt.inr_smul]; simp
    · rw [ite_eq_right hll, ite_eq_right (fun h => hll (Nat.Partition.ext h)), smul_zero]
  simp_rw [h2] at h
  rw [Finset.sum_ite_eq' univ l, ite_eq_left (mem_univ l)] at h
  have := TrivSqZeroExt.inr_injective h
  linarith

theorem solution : ¬ Statement := by
  intro h
  obtain ⟨c, hc⟩ := exists_expansion T
  let l : (Fintype.card (Fin 23)).Partition :=
    ⟨3 ::ₘ Multiset.replicate 10 2, by
      intro i hi
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at hi
      omega, by simp⟩
  have h1 := h (Fin 23) T T_tree T_CPET T_maxDegree (by decide) c hc l (by simp [l])
  rw [coeff_eq_five c hc l rfl] at h1
  norm_num at h1

end Swarm
