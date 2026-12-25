import Mathlib

/-!
# Connectivity of the deleted difference subgroup graph of a non-nilpotent group

Source: A. Das, A. Mandal, L. Sarkar, "The Difference Subgroup Graph of a Finite Group",
arXiv:2511.04411, Section 7, open issue 1.
-/

namespace Swarm

set_option linter.unusedSectionVars false

open scoped Pointwise

/-- The difference subgroup graph `D(G)` (Definition 1.2 of the paper): its vertices are the
non-trivial proper subgroups of `G`, and two distinct vertices `H`, `K` are adjacent when
`⟨H, K⟩ = G` and the product set `HK` is not all of `G`. -/
def diffGraph (G : Type) [Group G] : SimpleGraph {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} where
  Adj H K := H ≠ K ∧ H.1 ⊔ K.1 = ⊤ ∧ (H.1 : Set G) * (K.1 : Set G) ≠ Set.univ
  symm := ⟨by
    rintro H K ⟨h1, h2, h3⟩
    refine ⟨h1.symm, by rwa [sup_comm], fun h => h3 ?_⟩
    have := congrArg (·⁻¹) h
    simpa [mul_inv_rev] using this⟩
  loopless := ⟨fun H h => h.1 rfl⟩

/-- The deleted difference subgroup graph `D*(G)`: the graph obtained from `D(G)` by removing its
isolated vertices, that is, the subgraph induced on the vertices having a neighbour. -/
def deletedDiffGraph (G : Type) [Group G] :
    SimpleGraph {v : {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} | ∃ w, (diffGraph G).Adj v w} :=
  (diffGraph G).induce {v | ∃ w, (diffGraph G).Adj v w}

/-- arXiv:2511.04411, Section 7, open issue 1: if `G` is a finite non-nilpotent group, then the
deleted difference subgroup graph `D*(G)` is connected. -/
def Statement : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsNilpotent G → (deletedDiffGraph G).Connected

section basics

variable {G : Type} [Group G]

/-- `HK = G` as a product set, elementwise. -/
def Fac (H K : Subgroup G) : Prop := ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g

/-- Adjacency in `D(G)`, on all subgroups. -/
def Edge (H K : Subgroup G) : Prop := H ⊔ K = ⊤ ∧ ¬ Fac H K

/-- Non-normal maximal subgroups. -/
def NN (T : Subgroup G) : Prop := IsCoatom T ∧ ¬ T.Normal

/-- `X` is good for `T`. -/
def Good (X T : Subgroup G) : Prop := NN T ∧ ¬ X ≤ T.normalCore ∧ ¬ Fac X T

/-- Conjugate subgroup `g H g⁻¹`. -/
def cj (g : G) (H : Subgroup G) : Subgroup G where
  carrier := {x | g⁻¹ * x * g ∈ H}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have := H.mul_mem ha hb
    simpa [mul_assoc] using this
  inv_mem' {a} ha := by
    have := H.inv_mem ha
    simpa [mul_assoc] using this

theorem mem_cj {g x : G} {H : Subgroup G} : x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := Iff.rfl

/-- Normaliser of a subgroup. -/
def Nm (S : Subgroup G) : Subgroup G where
  carrier := {g | ∀ x, x ∈ S ↔ g * x * g⁻¹ ∈ S}
  one_mem' := by simp
  mul_mem' {a b} ha hb x := by
    rw [hb x, ha]; simp [mul_assoc]
  inv_mem' {a} ha x := by
    rw [ha (a⁻¹ * x * a⁻¹⁻¹)]; simp [mul_assoc]

theorem mem_Nm {g : G} {S : Subgroup G} : g ∈ Nm S ↔ ∀ x, x ∈ S ↔ g * x * g⁻¹ ∈ S := Iff.rfl

theorem le_Nm (S : Subgroup G) : S ≤ Nm S := by
  intro g hg x
  rw [S.mul_mem_cancel_right (S.inv_mem hg), S.mul_mem_cancel_left hg]

theorem mem_Nm_of_cj {g : G} {S : Subgroup G} (h : cj g S = S) : g ∈ Nm S := by
  have : g⁻¹ ∈ Nm S := by
    intro x
    conv_lhs => rw [← h]
    rw [mem_cj, inv_inv]
  simpa using (Nm S).inv_mem this

theorem normal_of_Nm {S : Subgroup G} (h : Nm S = ⊤) : S.Normal :=
  ⟨fun n hn g => ((mem_Nm.1 (h ▸ Subgroup.mem_top g : g ∈ Nm S)) n).1 hn⟩

theorem Fac.symm {H K : Subgroup G} (h : Fac H K) : Fac K H := fun g => by
  obtain ⟨a, ha, b, hb, e⟩ := h g⁻¹
  refine ⟨b⁻¹, K.inv_mem hb, a⁻¹, H.inv_mem ha, ?_⟩
  rw [← mul_inv_rev, e, inv_inv]

theorem Fac.mono {H K H' K' : Subgroup G} (h : Fac H K) (h1 : H ≤ H') (h2 : K ≤ K') :
    Fac H' K' := fun g => by
  obtain ⟨a, ha, b, hb, e⟩ := h g
  exact ⟨a, h1 ha, b, h2 hb, e⟩

theorem Fac.sup {H K : Subgroup G} (h : Fac H K) : H ⊔ K = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨a, ha, b, hb, rfl⟩ := h g
  exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

theorem fac_of_normal {N K : Subgroup G} [hN : N.Normal] (h : N ⊔ K = ⊤) : Fac N K := fun g => by
  have hg : g ∈ ((N ⊔ K : Subgroup G) : Set G) := by rw [h]; trivial
  rw [Subgroup.normal_mul N K] at hg
  exact hg

theorem Edge.symm {H K : Subgroup G} (h : Edge H K) : Edge K H :=
  ⟨by rw [sup_comm]; exact h.1, fun f => h.2 f.symm⟩

theorem fac_top_left (K : Subgroup G) : Fac ⊤ K := fun g => ⟨g, trivial, 1, K.one_mem, by simp⟩

theorem not_fac_self {T : Subgroup G} (hT : T ≠ ⊤) {L : Subgroup G} (h : L ≤ T) : ¬ Fac L T := by
  intro f
  apply hT
  rw [← f.sup, sup_eq_right.2 h]

theorem Edge.ne_top {H K : Subgroup G} (h : Edge H K) : H ≠ ⊤ := by
  rintro rfl; exact h.2 (fac_top_left K)

theorem Edge.ne_bot {H K : Subgroup G} (h : Edge H K) : H ≠ ⊥ := by
  rintro rfl
  have := h.1
  rw [bot_sup_eq] at this
  exact h.symm.ne_top this

theorem Edge.ne {H K : Subgroup G} (h : Edge H K) : H ≠ K := by
  rintro rfl
  have := h.1
  rw [sup_idem] at this
  exact h.ne_top this

theorem fac_cj {H T : Subgroup G} {g : G} (h : Fac H (cj g T)) : Fac H T := by
  intro x
  obtain ⟨h0, hh0, t0, ht0, e0⟩ := h g⁻¹
  obtain ⟨h1, hh1, t1, ht1, e1⟩ := h (x * g⁻¹)
  rw [mem_cj] at ht0 ht1
  refine ⟨h1 * h0⁻¹, H.mul_mem hh1 (H.inv_mem hh0), g⁻¹ * (t0⁻¹ * t1) * g, ?_, ?_⟩
  · have := T.mul_mem (T.inv_mem ht0) ht1
    simpa [mul_assoc] using this
  · have h2 : h0⁻¹ = t0 * g := by
      rw [eq_mul_inv_iff_mul_eq.2 e0]; group
    have h3 : t1 = h1⁻¹ * (x * g⁻¹) := by rw [← e1]; group
    rw [h2, h3]; group

theorem cj_coatom {T : Subgroup G} (hT : IsCoatom T) (g : G) : IsCoatom (cj g T) := by
  constructor
  · intro h
    apply hT.1
    rw [eq_top_iff]
    intro x _
    have : g * x * g⁻¹ ∈ cj g T := by rw [h]; trivial
    rw [mem_cj] at this
    simpa [mul_assoc] using this
  · intro K hK
    have hlt : T < cj g⁻¹ K := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        rw [mem_cj]
        apply hK.le
        rw [mem_cj]; simpa [mul_assoc] using hx
      · rintro h
        apply hK.not_ge
        intro x hx
        rw [mem_cj, h, mem_cj]; simpa [mul_assoc] using hx
    have := hT.2 _ hlt
    rw [eq_top_iff]
    intro x _
    have h : g⁻¹ * x * g ∈ cj g⁻¹ K := by rw [this]; trivial
    rw [mem_cj] at h
    simpa [mul_assoc] using h

/-- Step 1: a good subgroup is adjacent to a conjugate of the maximal subgroup. -/
theorem Good.edge {X T : Subgroup G} (h : Good X T) : ∃ g, Edge X (cj g T) := by
  obtain ⟨⟨hT, _⟩, h2, h3⟩ := h
  obtain ⟨x, hx, hxT⟩ := IsConcreteLE.not_le_iff_exists.1 h2
  have : ∃ b, b * x * b⁻¹ ∉ T := by
    by_contra hc
    push Not at hc
    exact hxT hc
  obtain ⟨b, hb⟩ := this
  refine ⟨b⁻¹, ?_, fun f => h3 (fac_cj f)⟩
  have hc := cj_coatom hT b⁻¹
  refine hc.2 _ (lt_of_le_of_ne le_sup_right fun e => hb ?_)
  have : x ∈ cj b⁻¹ T := e.ge (Subgroup.mem_sup_left hx)
  simpa [mem_cj] using this

theorem NN.edge_cj {T : Subgroup G} (hT : NN T) {g : G} (hg : cj g T ≠ T) : Edge T (cj g T) := by
  refine ⟨hT.1.2 _ (lt_of_le_of_ne le_sup_left fun e => ?_), fun f => ?_⟩
  · have hle : cj g T ≤ T := le_trans le_sup_right e.ge
    rcases eq_or_lt_of_le hle with h | h
    · exact hg h
    · exact hT.1.1 ((cj_coatom hT.1 g).2 _ h)
  · have := (fac_cj f).sup
    rw [sup_idem] at this
    exact hT.1.1 this

theorem sup_of_coatoms {S T : Subgroup G} (hS : IsCoatom S) (hT : IsCoatom T) (h : S ≠ T) :
    S ⊔ T = ⊤ := by
  refine hS.2 _ (lt_of_le_of_ne le_sup_left fun e => ?_)
  have : T ≤ S := le_trans le_sup_right e.ge
  rcases eq_or_lt_of_le this with h' | h'
  · exact h h'.symm
  · exact hS.1 (hT.2 _ h')

/-! ### Sylow subgroups as subgroups of the ambient group -/

/-- `S` is a Sylow `p`-subgroup of the subgroup `R`. -/
def IsSyl (p : ℕ) (S R : Subgroup G) : Prop := S ≤ R ∧ IsPGroup p S ∧ ¬ p ∣ S.relIndex R

theorem isPGroup_cj {p : ℕ} {S : Subgroup G} (h : IsPGroup p S) (g : G) : IsPGroup p (cj g S) := by
  rintro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := h ⟨_, hx⟩
  refine ⟨k, Subtype.ext ?_⟩
  have := congrArg Subtype.val hk
  have h2 : (g⁻¹ * x * g) ^ p ^ k = g⁻¹ * x ^ p ^ k * g := by
    have := conj_pow (a := g⁻¹) (b := x) (i := p ^ k)
    simpa using this
  simp only [Subgroup.coe_pow, Subgroup.coe_one, h2] at this ⊢
  have h3 : x ^ p ^ k = g * (g⁻¹ * x ^ p ^ k * g) * g⁻¹ := by group
  rw [h3, this]; group

theorem cj_eq_map (g : G) (S : Subgroup G) : cj g S = S.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_cj, Subgroup.mem_map]
  constructor
  · intro h; exact ⟨_, h, by simp [mul_assoc]⟩
  · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy

theorem isSyl_cj {p : ℕ} {S R : Subgroup G} (h : IsSyl p S R) {g : G} (hg : cj g R = R) :
    IsSyl p (cj g S) R := by
  refine ⟨?_, isPGroup_cj h.2.1 g, ?_⟩
  · intro x hx
    rw [← hg]; exact h.1 hx
  · have : (cj g S).relIndex (cj g R) = S.relIndex R := by
      rw [cj_eq_map, cj_eq_map]
      exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective
    rw [hg] at this
    rw [this]; exact h.2.2

variable [Finite G]

theorem isSyl_mono {p : ℕ} {S R R' : Subgroup G} (h : IsSyl p S R) (h1 : S ≤ R') (h2 : R' ≤ R) :
    IsSyl p S R' := by
  refine ⟨h1, h.2.1, fun hd => h.2.2 (hd.trans ?_)⟩
  rw [← Subgroup.relIndex_mul_relIndex S R' R h1 h2]
  exact dvd_mul_right _ _

theorem isSyl_conj {p : ℕ} [Fact p.Prime] {S S' R : Subgroup G} (h : IsSyl p S R)
    (h' : IsSyl p S' R) : ∃ r ∈ R, S' = cj r S := by
  have a1 : IsPGroup p (S.subgroupOf R) := h.2.1.comap_subtype
  have a2 : IsPGroup p (S'.subgroupOf R) := h'.2.1.comap_subtype
  obtain ⟨r, hr⟩ := MulAction.exists_smul_eq R (a1.toSylow h.2.2) (a2.toSylow h'.2.2)
  refine ⟨r, r.2, ?_⟩
  have e : ∀ x : R, x ∈ S'.subgroupOf R ↔ r⁻¹ * x * r ∈ S.subgroupOf R := by
    intro x
    have : x ∈ ((a2.toSylow h'.2.2 : Sylow p R) : Subgroup R) ↔
        x ∈ ((r • (a1.toSylow h.2.2) : Sylow p R) : Subgroup R) := by rw [hr]
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
    simpa [← map_inv, MulAut.smul_def, MulAut.conj_apply, IsPGroup.toSylow] using this
  ext x
  constructor
  · intro hx
    exact Subgroup.mem_subgroupOf.1 ((e ⟨x, h'.1 hx⟩).1 (Subgroup.mem_subgroupOf.2 hx))
  · intro hx
    have hxR : x ∈ R := by
      have := R.mul_mem (R.mul_mem r.2 (h.1 hx)) (R.inv_mem r.2)
      simpa [mul_assoc] using this
    exact Subgroup.mem_subgroupOf.1 ((e ⟨x, hxR⟩).2 (Subgroup.mem_subgroupOf.2 hx))

/-- The Frattini argument, elementwise. -/
theorem frat {p : ℕ} [Fact p.Prime] {S R : Subgroup G} (h : IsSyl p S R) {g : G}
    (hg : cj g R = R) : ∃ r ∈ R, ∃ n ∈ Nm S, r * n = g := by
  obtain ⟨r, hr, e⟩ := isSyl_conj h (isSyl_cj h hg)
  refine ⟨r, hr, r⁻¹ * g, mem_Nm_of_cj ?_, by group⟩
  ext x
  have := SetLike.ext_iff.1 e (r * x * r⁻¹)
  simp only [mem_cj] at this ⊢
  simpa [mul_assoc] using this

theorem cj_normal {R : Subgroup G} [hR : R.Normal] (g : G) : cj g R = R := by
  ext x
  rw [mem_cj]
  exact ⟨fun h => by simpa [mul_assoc] using hR.conj_mem _ h g,
    fun h => by simpa using hR.conj_mem _ h g⁻¹⟩

theorem cj_mem {R : Subgroup G} {g : G} (hg : g ∈ R) : cj g R = R := by
  ext x
  rw [mem_cj, R.mul_mem_cancel_right hg, R.mul_mem_cancel_left (R.inv_mem hg)]

theorem exists_isSyl (p : ℕ) [Fact p.Prime] {P R : Subgroup G} (hP : IsPGroup p P) (h : P ≤ R) :
    ∃ S, IsSyl p S R ∧ P ≤ S := by
  obtain ⟨Q, hQ⟩ := (hP.comap_subtype (K := R)).exists_le_sylow
  refine ⟨Q.1.map R.subtype, ⟨Subgroup.map_subtype_le _, Q.isPGroup.map _, ?_⟩, ?_⟩
  · have : (Q.1.map R.subtype).relIndex R = Q.1.index := by
      rw [Subgroup.relIndex, Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective R.subtype_injective]
    rw [this]; exact Q.not_dvd_index
  · intro x hx
    exact ⟨⟨x, h hx⟩, hQ hx, rfl⟩

