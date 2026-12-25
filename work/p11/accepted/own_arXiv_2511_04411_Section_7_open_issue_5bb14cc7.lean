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


/-! ### Bad components -/

theorem coatom_normal (h : Group.IsNilpotent G) {T : Subgroup G} (hT : IsCoatom T) : T.Normal :=
  Subgroup.NormalizerCondition.normal_of_coatom T Group.normalizerCondition_of_isNilpotent hT

theorem card_mul_relIndex' {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  rw [← Subgroup.relIndex_bot_left H, ← Subgroup.relIndex_bot_left K]
  exact Subgroup.relIndex_mul_relIndex _ _ _ bot_le h

/-- A union of components of `D(G)` without good vertices. -/
structure Bad (C : Subgroup G → Prop) : Prop where
  step : ∀ X Y, C X → Edge X Y → C Y
  bad : ∀ X, C X → ∀ T, ¬ Good X T

theorem Bad.le_core {C : Subgroup G → Prop} (hC : Bad C) {X T : Subgroup G} (hX : C X)
    (hT : NN T) (h : X ≤ T) : X ≤ T.normalCore := by
  by_contra hc
  exact hC.bad X hX T ⟨hT, hc, not_fac_self hT.1.1 h⟩

theorem Bad.nc_le {C : Subgroup G → Prop} (hC : Bad C) {X T : Subgroup G} (hX : C X)
    (hT : IsCoatom T) (h : X ≤ T) : Subgroup.normalClosure (X : Set G) ≤ T := by
  by_cases hn : T.Normal
  · exact Subgroup.normalClosure_le_normal h
  · exact (Subgroup.normalClosure_le_normal (hC.le_core hX ⟨hT, hn⟩ h)).trans
      (Subgroup.normalCore_le T)

theorem Bad.join {C : Subgroup G → Prop} (hC : Bad C) {X Y : Subgroup G} (hX : C X)
    (h : Subgroup.normalClosure (X : Set G) ⊔ Y = ⊤) : X ⊔ Y = ⊤ := by
  rcases eq_top_or_exists_le_coatom (X ⊔ Y) with h1 | ⟨T, hT, h1⟩
  · exact h1
  · exact absurd (top_le_iff.1 (h ▸ sup_le (hC.nc_le hX hT (le_sup_left.trans h1))
      (le_sup_right.trans h1))) hT.1

theorem Bad.dedekind {C : Subgroup G → Prop} (hC : Bad C) {H K W T : Subgroup G} [W.Normal]
    (hH : C H) (hHK : Edge H K) (hWH : W ≤ H) (hWK : W ≤ K) (hT : NN T) (hW : W ⊔ T = ⊤) :
    K ⊓ T ≤ T.normalCore ∧ K ≤ W ⊔ T.normalCore := by
  have hf := fac_of_normal hW
  have key : ∀ k ∈ K, ∃ w ∈ W, ∃ t ∈ K ⊓ T, w * t = k := by
    intro k hk
    obtain ⟨w, hw, t, ht, e⟩ := hf k
    refine ⟨w, hw, t, ⟨?_, ht⟩, e⟩
    rw [← eq_inv_mul_iff_mul_eq] at e
    rw [e]; exact K.mul_mem (K.inv_mem (hWK hw)) hk
  have hE : Edge H (K ⊓ T) := by
    refine ⟨?_, fun f => hHK.2 (f.mono le_rfl inf_le_left)⟩
    rw [eq_top_iff, ← hHK.1]
    refine sup_le le_sup_left fun k hk => ?_
    obtain ⟨w, hw, t, ht, rfl⟩ := key k hk
    exact mul_mem (Subgroup.mem_sup_left (hWH hw)) (Subgroup.mem_sup_right ht)
  have h1 := hC.le_core (hC.step _ _ hH hE) hT inf_le_right
  refine ⟨h1, fun k hk => ?_⟩
  obtain ⟨w, hw, t, ht, rfl⟩ := key k hk
  exact mul_mem (Subgroup.mem_sup_left hw) (Subgroup.mem_sup_right (h1 ht))

theorem Bad.le_NN {C : Subgroup G → Prop} (hC : Bad C) {H K W T : Subgroup G} [W.Normal]
    (hH : C H) (hHK : Edge H K) (hWH : W ≤ H) (hWK : W ≤ K) (hT : NN T) : W ≤ T := by
  by_contra hc
  have hW : W ⊔ T = ⊤ := hT.1.2 _ (lt_of_le_of_ne le_sup_right fun e => hc (by
    exact le_sup_left.trans e.ge))
  obtain ⟨a1, a2⟩ := hC.dedekind hH hHK hWH hWK hT hW
  obtain ⟨-, b2⟩ := hC.dedekind (hC.step _ _ hH hHK) hHK.symm hWK hWH hT hW
  have h : W ⊔ T.normalCore = ⊤ := by
    rw [eq_top_iff, ← hHK.1]; exact sup_le b2 a2
  have hf := fac_of_normal h
  have : T ≤ T.normalCore := by
    intro t ht
    obtain ⟨w, hw, n, hn, e⟩ := hf t
    have hw' : w ∈ T := by
      rw [eq_mul_inv_iff_mul_eq.2 e]
      exact T.mul_mem ht (T.inv_mem (T.normalCore_le hn))
    rw [← e]
    exact mul_mem (a1 ⟨hWK hw, hw'⟩) hn
  exact hT.2 (le_antisymm this T.normalCore_le ▸ Subgroup.normalCore_normal T)

theorem fac_mem_sup {H W : Subgroup G} [W.Normal] {x : G} (hx : x ∈ H ⊔ W) :
    ∃ h ∈ H, ∃ w ∈ W, h * w = x := by
  have h2 : x ∈ ((H ⊔ W : Subgroup G) : Set G) := hx
  rw [Subgroup.mul_normal H W] at h2
  exact h2

theorem exists_NN (h : ¬ Group.IsNilpotent G) : ∃ T : Subgroup G, NN T := by
  by_contra hc
  apply h
  refine (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3 |>.2 fun T hT => ?_
  by_contra hn
  exact hc ⟨T, hT, hn⟩

theorem comap_edge {W : Subgroup G} [W.Normal] {X Y : Subgroup (G ⧸ W)} (h : Edge X Y) :
    Edge (X.comap (QuotientGroup.mk' W)) (Y.comap (QuotientGroup.mk' W)) := by
  have hs := QuotientGroup.mk'_surjective W
  constructor
  · rw [Subgroup.comap_sup_eq _ _ _ hs, h.1, Subgroup.comap_top]
  · intro f
    apply h.2
    intro g
    obtain ⟨g, rfl⟩ := hs g
    obtain ⟨a, ha, b, hb, rfl⟩ := f g
    exact ⟨_, ha, _, hb, (map_mul _ _ _).symm⟩

theorem comap_good {W : Subgroup G} [W.Normal] {X T : Subgroup (G ⧸ W)} (h : Good X T) :
    Good (X.comap (QuotientGroup.mk' W)) (T.comap (QuotientGroup.mk' W)) := by
  have hs := QuotientGroup.mk'_surjective W
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · constructor
    · intro e
      apply h1.1
      rw [← Subgroup.comap_top (QuotientGroup.mk' W)] at e
      exact Subgroup.comap_injective hs e
    · intro K hK
      have hW : (QuotientGroup.mk' W).ker ≤ K :=
        (Subgroup.ker_le_comap _ _).trans hK.le
      have e : (K.map (QuotientGroup.mk' W)).comap (QuotientGroup.mk' W) = K :=
        Subgroup.comap_map_eq_self hW
      have : T < K.map (QuotientGroup.mk' W) := by
        rw [← e] at hK
        exact (Subgroup.comap_lt_comap_of_surjective hs).1 hK
      rw [← e, h1.2 _ this, Subgroup.comap_top]
  · intro hn
    apply h2
    have := hn.map (QuotientGroup.mk' W) hs
    rwa [Subgroup.map_comap_eq_self_of_surjective hs] at this
  · intro hc
    apply h3
    intro x hx b
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs b
    have := hc (show x ∈ X.comap (QuotientGroup.mk' W) from hx) b
    simpa using this
  · intro f
    apply h4
    intro g
    obtain ⟨g, rfl⟩ := hs g
    obtain ⟨a, ha, b, hb, rfl⟩ := f g
    exact ⟨_, ha, _, hb, (map_mul _ _ _).symm⟩

/-- `HKW = G` for all edges in `C` and all non-trivial normal subgroups `W`. -/
def Full (C : Subgroup G → Prop) : Prop :=
  ∀ H K : Subgroup G, C H → Edge H K → ∀ W : Subgroup G, W.Normal → W ≠ ⊥ →
    ∀ g, ∃ h ∈ H, ∃ k ∈ K, ∃ w ∈ W, h * k * w = g

/-- Step 3a. -/
theorem Bad.reduce {C : Subgroup G → Prop} (hC : Bad C) (hG : ¬ Group.IsNilpotent G)
    (h : ¬ Full C) : ∃ W : Subgroup G, ∃ _ : W.Normal, W ≠ ⊥ ∧ ¬ Group.IsNilpotent (G ⧸ W) ∧
      ∃ C' : Subgroup (G ⧸ W) → Prop, Bad C' ∧ ∃ H K, C' H ∧ Edge H K := by
  unfold Full at h
  push Not at h
  obtain ⟨H, K, hH, hE, W, hWn, hW, g, hg⟩ := h
  have hs := QuotientGroup.mk'_surjective W
  have hf : ¬ Fac (H ⊔ W) (K ⊔ W) := by
    intro f
    obtain ⟨a, ha, b, hb, e⟩ := f g
    obtain ⟨h, hh, w, hw, rfl⟩ := (fac_mem_sup ha)
    obtain ⟨k, hk, w', hw', rfl⟩ := (fac_mem_sup hb)
    refine hg h hh k hk (k⁻¹ * w * k⁻¹⁻¹ * w') (W.mul_mem (hWn.conj_mem _ hw _) hw') ?_
    rw [← e]; group
  have e1 : Edge H (K ⊔ W) := by
    refine ⟨?_, fun f => hf (f.mono le_sup_left le_rfl)⟩
    rw [eq_top_iff, ← hE.1]; exact sup_le_sup_left le_sup_left _
  have e2 : Edge (H ⊔ W) (K ⊔ W) := by
    refine ⟨?_, hf⟩
    rw [eq_top_iff, ← hE.1]; exact sup_le_sup le_sup_left le_sup_left
  have c2 : C (H ⊔ W) := hC.step _ _ (hC.step _ _ hH e1) e2.symm
  have hk : (QuotientGroup.mk' W).ker = W := QuotientGroup.ker_mk' W
  refine ⟨W, hWn, hW, ?_, fun X => C (X.comap (QuotientGroup.mk' W)), ⟨?_, ?_⟩,
    (H ⊔ W).map (QuotientGroup.mk' W), (K ⊔ W).map (QuotientGroup.mk' W), ?_, ?_, ?_⟩
  · intro hn
    obtain ⟨T, hT⟩ := exists_NN hG
    have hWT := hC.le_NN c2 e2 le_sup_right le_sup_right hT
    have hne : T.map (QuotientGroup.mk' W) ≠ ⊤ := by
      intro e
      apply hT.1.1
      rw [← Subgroup.comap_map_eq_self (f := QuotientGroup.mk' W) (H := T) (by rwa [hk]), e,
        Subgroup.comap_top]
    obtain ⟨M, hM, hTM⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
    have hMn : M.Normal := coatom_normal hn hM
    have h1 : T ≤ M.comap (QuotientGroup.mk' W) := Subgroup.map_le_iff_le_comap.1 hTM
    rcases eq_or_lt_of_le h1 with h2 | h2
    · exact hT.2 (h2 ▸ hMn.comap _)
    · apply hM.1
      have := hT.1.2 _ h2
      rw [← Subgroup.comap_top (QuotientGroup.mk' W)] at this
      exact Subgroup.comap_injective hs this
  · intro X Y hX hXY
    exact hC.step _ _ hX (comap_edge hXY)
  · intro X hX T hT
    exact hC.bad _ hX _ (comap_good hT)
  · show C _
    rwa [Subgroup.comap_map_eq_self (by rw [hk]; exact le_sup_right)]
  · rw [← Subgroup.map_sup, e2.1, Subgroup.map_top_of_surjective _ hs]
  · intro f
    apply hf
    intro g
    obtain ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, e⟩ := f (QuotientGroup.mk' W g)
    refine ⟨a, ha, a⁻¹ * g, ?_, by group⟩
    have : b⁻¹ * (a⁻¹ * g) ∈ W := by
      rw [← hk, MonoidHom.mem_ker, map_mul, map_mul, ← e]; simp
    have h3 := mul_mem hb (Subgroup.mem_sup_right (S := K) this)
    simpa using h3

/-! ### The main argument -/

theorem Full.normal_eq_bot {C : Subgroup G → Prop} (hP : Full C) {H K W : Subgroup G} (hH : C H)
    (hE : Edge H K) (hWn : W.Normal) (hW : W ≤ H) : W = ⊥ := by
  by_contra hne
  apply hE.2
  intro g
  obtain ⟨h, hh, k, hk, w, hw, rfl⟩ := hP H K hH hE W hWn hne g
  exact ⟨h * (k * w * k⁻¹), H.mul_mem hh (hW (hWn.conj_mem _ hw _)), k, hk, by group⟩

/-- Step 4b. -/
theorem Bad.fac_of_syl {C : Subgroup G → Prop} (hC : Bad C) {H R S Y : Subgroup G} {q : ℕ}
    [Fact q.Prime] (hH : C H) (hR : R.Normal) (hS : IsSyl q S R) (hSn : ¬ S.Normal)
    (h1 : S ≤ Y) (h2 : Y ≤ Nm S) (h3 : Subgroup.normalClosure (H : Set G) ⊔ Y = ⊤) : Fac H Y := by
  have hne : Nm S ≠ ⊤ := fun e => hSn (normal_of_Nm e)
  obtain ⟨T, hT, hST⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
  have key : ∀ M : Subgroup G, M.Normal → S ≤ M → M ≤ T → False := by
    intro M hM hSM hMT
    apply hT.1
    rw [eq_top_iff]
    intro g _
    have hs := isSyl_mono hS (le_inf hSM hS.1) (inf_le_right : M ⊓ R ≤ R)
    obtain ⟨r, hr, n, hn, rfl⟩ := frat hs (cj_normal (R := M ⊓ R) g)
    exact T.mul_mem (hMT hr.1) (hST hn)
  have hN : NN T := ⟨hT, fun hn => key T hn ((le_Nm S).trans hST) le_rfl⟩
  by_contra hf
  refine hC.bad Y (hC.step H Y hH ⟨hC.join hH h3, hf⟩) T ⟨hN, fun hc => ?_, ?_⟩
  · exact key _ (Subgroup.normalCore_normal T) (h1.trans hc) T.normalCore_le
  · exact not_fac_self hT.1 (h2.trans hST)

/-- Step 4a. -/
theorem Bad.syl_normal {C : Subgroup G → Prop} (hC : Bad C) {H K S : Subgroup G} {p : ℕ}
    [Fact p.Prime] (hH : C H) (hE : Edge H K) (hmin : ∀ K' ≤ K, Edge H K' → K' = K)
    (hS : IsSyl p S (K ⊓ Subgroup.normalClosure (H : Set G))) : K ≤ Nm S := by
  set A := Subgroup.normalClosure (H : Set G) with hA
  have hAn : A.Normal := Subgroup.normalClosure_normal
  have hHA : H ≤ A := Subgroup.subset_normalClosure
  have hAK : A ⊔ K = ⊤ := by rw [eq_top_iff, ← hE.1]; exact sup_le_sup_right hHA _
  have hsup : A ⊔ (K ⊓ Nm S) = ⊤ := by
    rw [eq_top_iff, ← hAK]
    refine sup_le le_sup_left fun k hk => ?_
    have hcj : cj k (K ⊓ A) = K ⊓ A := by
      ext x
      have e1 : x ∈ cj k K ↔ x ∈ K := by rw [cj_mem hk]
      have e2 : x ∈ cj k A ↔ x ∈ A := by rw [cj_normal]
      rw [mem_cj] at e1 e2 ⊢
      rw [Subgroup.mem_inf, Subgroup.mem_inf, e1, e2]
    obtain ⟨r, hr, n, hn, e⟩ := frat hS hcj
    have hnK : n ∈ K := by
      rw [← eq_inv_mul_iff_mul_eq] at e
      rw [e]; exact K.mul_mem (K.inv_mem hr.1) hk
    rw [← e]
    exact mul_mem (Subgroup.mem_sup_left hr.2) (Subgroup.mem_sup_right ⟨hnK, hn⟩)
  have := hmin _ inf_le_left ⟨hC.join hH hsup, fun f => hE.2 (f.mono le_rfl inf_le_left)⟩
  exact inf_eq_left.1 this

/-- Step 4c. -/
theorem Bad.syl_trans {C : Subgroup G → Prop} (hC : Bad C) {H B D S : Subgroup G} {p : ℕ}
    [Fact p.Prime] (hH : C H) (hB : B.Normal) (hHB : H ⊔ B = ⊤)
    (hD : D = Subgroup.normalClosure (H : Set G) ⊓ B)
    (hS : IsSyl p S D) {d : G} (hd : d ∈ D) : ∃ h ∈ H ⊓ B, ∃ n ∈ Nm S, h * n = d := by
  have hAn : (Subgroup.normalClosure (H : Set G)).Normal := Subgroup.normalClosure_normal
  have hHA : H ≤ Subgroup.normalClosure (H : Set G) := Subgroup.subset_normalClosure
  have hDn : D.Normal := by rw [hD]; infer_instance
  have hDB : D ≤ B := by rw [hD]; exact inf_le_right
  have hDA : D ≤ Subgroup.normalClosure (H : Set G) := by rw [hD]; exact inf_le_left
  by_cases hSn : S.Normal
  · refine ⟨1, one_mem _, d, ?_, one_mul _⟩
    exact mem_Nm_of_cj (cj_normal d)
  · have hsup : Subgroup.normalClosure (H : Set G) ⊔ (B ⊓ Nm S) = ⊤ := by
      rw [eq_top_iff, ← hHB]
      refine sup_le (hHA.trans le_sup_left) fun b hb => ?_
      obtain ⟨r, hr, n, hn, e⟩ := frat hS (cj_normal (R := D) b)
      have hnB : n ∈ B := by
        rw [← eq_inv_mul_iff_mul_eq] at e
        rw [e]; exact B.mul_mem (B.inv_mem (hDB hr)) hb
      rw [← e]
      exact mul_mem (Subgroup.mem_sup_left (hDA hr)) (Subgroup.mem_sup_right ⟨hnB, hn⟩)
    obtain ⟨h, hh, y, hy, e⟩ := hC.fac_of_syl hH hDn hS hSn
      (le_inf (hS.1.trans hDB) (le_Nm S)) inf_le_right hsup d
    refine ⟨h, ⟨hh, ?_⟩, y, hy.2, e⟩
    rw [eq_mul_inv_iff_mul_eq.2 e]
    exact B.mul_mem (hDB hd) (B.inv_mem hy.1)

/-- The intersection of all Sylow `p`-subgroups of `D`. -/
def Op (p : ℕ) (D : Subgroup G) : Subgroup G := sInf {S | IsSyl p S D}

theorem Op_normal (p : ℕ) {D : Subgroup G} (hD : D.Normal) : (Op p D).Normal := by
  constructor
  intro n hn g
  rw [Op, Subgroup.mem_sInf] at hn ⊢
  intro S hS
  have := hn _ (isSyl_cj hS (cj_normal (R := D) g⁻¹))
  rw [mem_cj] at this
  simpa using this

theorem Op_le_syl {p : ℕ} {D S : Subgroup G} (hS : IsSyl p S D) : Op p D ≤ S := sInf_le hS

theorem Op_le (p : ℕ) [Fact p.Prime] (D : Subgroup G) : Op p D ≤ D := by
  obtain ⟨S, hS, _⟩ := exists_isSyl p (IsPGroup.of_bot (G := G)) (bot_le : ⊥ ≤ D)
  exact (Op_le_syl hS).trans hS.1

theorem Op_pgroup (p : ℕ) [Fact p.Prime] (D : Subgroup G) : IsPGroup p (Op p D) := by
  obtain ⟨S, hS, _⟩ := exists_isSyl p (IsPGroup.of_bot (G := G)) (bot_le : ⊥ ≤ D)
  exact hS.2.1.to_le (Op_le_syl hS)

/-- A subgroup containing a Sylow subgroup of `R` for each prime contains `R`. -/
theorem le_of_syl {R E : Subgroup G}
    (h : ∀ p, p.Prime → p ∣ Nat.card G → ∃ S, IsSyl p S R ∧ S ≤ E) : R ≤ E := by
  rw [← Subgroup.relIndex_eq_one]
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have hR : E.relIndex R ∣ Nat.card R := Subgroup.relIndex_dvd_card _ _
  obtain ⟨S, hS, hSE⟩ := h p hp (hd.trans (hR.trans (Subgroup.card_subgroup_dvd_card R)))
  exact hS.2.2 (hd.trans (Subgroup.relIndex_dvd_of_le_left R hSE))

/-- Step 4d. -/
theorem Bad.syl_le_Op {C : Subgroup G → Prop} (hC : Bad C) {H B D P : Subgroup G} {p : ℕ}
    [Fact p.Prime] (hH : C H) (hB : B.Normal) (hHB : H ⊔ B = ⊤)
    (hD : D = Subgroup.normalClosure (H : Set G) ⊓ B)
    (hP : IsSyl p P (H ⊓ B)) (hPn : H ≤ Nm P) : P ≤ Op p D := by
  have hHA : H ≤ Subgroup.normalClosure (H : Set G) := Subgroup.subset_normalClosure
  have hle : H ⊓ B ≤ D := by rw [hD]; exact inf_le_inf_right _ hHA
  obtain ⟨S1, hS1, hPS⟩ := exists_isSyl p hP.2.1 (hP.1.trans hle)
  refine le_sInf fun S hS => ?_
  obtain ⟨d, hd, rfl⟩ := isSyl_conj hS1 hS
  obtain ⟨h, hh, n, hn, rfl⟩ := hC.syl_trans hH hB hHB hD hS1 hd
  intro x hx
  have h1 : h⁻¹ * x * h⁻¹⁻¹ ∈ P := (hPn (H.inv_mem hh.1) x).1 hx
  have h2 : n⁻¹ * (h⁻¹ * x * h⁻¹⁻¹) * n⁻¹⁻¹ ∈ S1 := ((Nm S1).inv_mem hn _).1 (hPS h1)
  rw [mem_cj]
  simpa [mul_assoc] using h2

/-- The join of the `O_p(D)` for `p` in a finite set. -/
def OpS (s : Finset ℕ) (D : Subgroup G) : Subgroup G := s.sup fun p => Op p D

theorem OpS_normal (s : Finset ℕ) {D : Subgroup G} (hD : D.Normal) : (OpS s D).Normal := by
  classical
  unfold OpS
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; infer_instance
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    have := Op_normal a hD
    exact Subgroup.sup_normal _ _

theorem card_sup_dvd {H N : Subgroup G} [N.Normal] :
    Nat.card (H ⊔ N : Subgroup G) ∣ Nat.card N * Nat.card H := by
  rw [← card_mul_relIndex' (le_sup_right : N ≤ H ⊔ N),
    Subgroup.relIndex_sup_right]
  exact Nat.mul_dvd_mul_left _ (Subgroup.relIndex_dvd_card _ _)

theorem OpS_coprime {l : ℕ} (hl : l.Prime) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ l)
    {D : Subgroup G} (hD : D.Normal) : ¬ l ∣ Nat.card (OpS s D) := by
  classical
  unfold OpS
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Subgroup.card_bot]; exact hl.one_lt.ne' ∘ Nat.dvd_one.1
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    have h1 := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have : (s.sup fun p => Op p D).Normal := OpS_normal s hD
    intro h
    rcases (Nat.Prime.dvd_mul hl).1 (h.trans card_sup_dvd) with h | h
    · exact h1 h
    · obtain ⟨ha, hal⟩ := hs a (Finset.mem_insert_self a s)
      have : Fact a.Prime := ⟨ha⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (Op_pgroup a D)
      rw [hk] at h
      exact hal ((Nat.prime_dvd_prime_iff_eq hl ha).1 (hl.dvd_of_dvd_pow h)).symm

theorem mem_of_commute {H : Subgroup G} {a b : G} (h : Commute a b)
    (hc : (orderOf b).Coprime (orderOf a)) (hab : a * b ∈ H) : a ∈ H := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hc
  have : (a * b) ^ orderOf b = a ^ orderOf b := by rw [h.mul_pow, pow_orderOf_eq_one, mul_one]
  rw [← hm, ← this]
  exact H.pow_mem (H.pow_mem hab _) _

/-- Step 4f: components along a direct decomposition. -/
theorem prod_of_two {H K L M D : Subgroup G} (hL : L.Normal) (hM : M.Normal)
    (hc : (Nat.card M).Coprime (Nat.card L)) (hD : D ≤ L ⊔ M) (hH : H ≤ D) (hK : K ≤ D)
    (hLD : L ≤ D) (hMD : M ≤ D)
    (h1 : ∀ d ∈ D, ∃ h ∈ H, ∃ k ∈ K, ∃ w ∈ L, h * k * w = d)
    (h2 : ∀ d ∈ D, ∃ h ∈ H, ∃ k ∈ K, ∃ w ∈ M, h * k * w = d) :
    ∀ d ∈ D, ∃ h ∈ H, ∃ k ∈ K, h * k = d := by
  have hdis : Disjoint L M := by
    rw [disjoint_iff]
    exact Subgroup.inf_eq_bot_of_coprime hc.symm
  have hcomm : ∀ x ∈ L, ∀ y ∈ M, Commute x y := fun x hx y hy =>
    Subgroup.commute_of_normal_of_disjoint L M hL hM hdis x y hx hy
  have hord : ∀ x ∈ L, ∀ y ∈ M, (orderOf y).Coprime (orderOf x) := fun x hx y hy =>
    Nat.Coprime.of_dvd (Subgroup.orderOf_dvd_natCard M hy) (Subgroup.orderOf_dvd_natCard L hx) hc
  have huniq : ∀ x ∈ L, ∀ y ∈ M, ∀ x' ∈ L, ∀ y' ∈ M, x * y = x' * y' → x = x' ∧ y = y' := by
    intro x hx y hy x' hx' y' hy' e
    have e1 : x'⁻¹ * x = y' * y⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, e]; group
    have e2 : x'⁻¹ * x ∈ L ⊓ M :=
      ⟨L.mul_mem (L.inv_mem hx') hx, by rw [e1]; exact M.mul_mem hy' (M.inv_mem hy)⟩
    rw [disjoint_iff.1 hdis, Subgroup.mem_bot] at e2
    have e3 : x = x' := (inv_mul_eq_one.1 e2).symm
    refine ⟨e3, ?_⟩
    rw [e3] at e
    exact mul_left_cancel e
  have hsplit : ∀ X : Subgroup G, X ≤ D → ∀ x ∈ X, ∃ a ∈ X ⊓ L, ∃ b ∈ X ⊓ M, a * b = x := by
    intro X hX x hx
    obtain ⟨a, ha, b, hb, e⟩ := fac_mem_sup (hD (hX hx))
    have c := hcomm a ha b hb
    refine ⟨a, ⟨mem_of_commute c (hord a ha b hb) (e ▸ hx), ha⟩, b,
      ⟨mem_of_commute c.symm (hord a ha b hb).symm (by rw [← c.eq, e]; exact hx), hb⟩, e⟩
  intro d hd
  obtain ⟨x, ⟨hxD, hx⟩, y, ⟨hyD, hy⟩, rfl⟩ := hsplit D le_rfl d hd
  have hx' : ∃ h ∈ H ⊓ L, ∃ k ∈ K ⊓ L, h * k = x := by
    obtain ⟨h, hh, k, hk, w, hw, e⟩ := h2 x hxD
    obtain ⟨h1, hh1, h2, hh2, rfl⟩ := hsplit H hH h hh
    obtain ⟨k1, hk1, k2, hk2, rfl⟩ := hsplit K hK k hk
    refine ⟨h1, hh1, k1, hk1, ?_⟩
    have c := (hcomm k1 hk1.2 h2 hh2.2).eq
    refine (huniq (h1 * k1) (L.mul_mem hh1.2 hk1.2) (h2 * k2 * w)
      (M.mul_mem (M.mul_mem hh2.2 hk2.2) hw) x hx 1 M.one_mem ?_).1
    calc h1 * k1 * (h2 * k2 * w) = h1 * (k1 * h2) * k2 * w := by group
      _ = h1 * (h2 * k1) * k2 * w := by rw [c]
      _ = x * 1 := by rw [mul_one, ← e]; group
  have hy' : ∃ h ∈ H ⊓ M, ∃ k ∈ K ⊓ M, h * k = y := by
    obtain ⟨h, hh, k, hk, w, hw, e⟩ := h1 y hyD
    obtain ⟨h1, hh1, h2, hh2, rfl⟩ := hsplit H hH h hh
    obtain ⟨k1, hk1, k2, hk2, rfl⟩ := hsplit K hK k hk
    refine ⟨h2, hh2, k2, hk2, ?_⟩
    have c := (hcomm k1 hk1.2 h2 hh2.2).eq
    have c2 := (hcomm w hw (h2 * k2) (M.mul_mem hh2.2 hk2.2)).eq
    refine (huniq (h1 * k1 * w) (L.mul_mem (L.mul_mem hh1.2 hk1.2) hw) (h2 * k2)
      (M.mul_mem hh2.2 hk2.2) 1 L.one_mem y hy ?_).2
    calc h1 * k1 * w * (h2 * k2) = h1 * k1 * (w * (h2 * k2)) := by group
      _ = h1 * (k1 * h2) * k2 * w := by rw [c2]; group
      _ = h1 * (h2 * k1) * k2 * w := by rw [c]
      _ = 1 * y := by rw [one_mul, ← e]; group
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  obtain ⟨a', ha', b', hb', rfl⟩ := hy'
  refine ⟨a * a', H.mul_mem ha.1 ha'.1, b * b', K.mul_mem hb.1 hb'.1, ?_⟩
  have c := (hcomm b hb.2 a' ha'.2).eq
  calc a * a' * (b * b') = a * (a' * b) * b' := by group
    _ = a * (b * a') * b' := by rw [c]
    _ = a * b * (a' * b') := by group

/-- Step 4g. -/
theorem Bad.pgroup {C : Subgroup G → Prop} (hC : Bad C) (hP : Full C) {H K B D : Subgroup G}
    {r : ℕ} [Fact r.Prime] (hH : C H) (hE : Edge H K) (hB : B.Normal) (hHB : H ⊔ B = ⊤)
    (hD : D = Subgroup.normalClosure (H : Set G) ⊓ B) (hDr : IsPGroup r D) :
    IsPGroup r (Subgroup.normalClosure (H : Set G)) := by
  set A := Subgroup.normalClosure (H : Set G) with hA
  have hAn : A.Normal := Subgroup.normalClosure_normal
  have hHA : H ≤ A := Subgroup.subset_normalClosure
  have hDn : D.Normal := by rw [hD]; infer_instance
  have hDA : D ≤ A := by rw [hD]; exact inf_le_left
  have hAD : A = H ⊔ D := by
    refine le_antisymm (fun a ha => ?_) (sup_le hHA hDA)
    have : a ∈ H ⊔ B := by rw [hHB]; trivial
    obtain ⟨h, hh, b, hb, e⟩ := fac_mem_sup this
    have hbA : b ∈ A := by
      rw [← eq_inv_mul_iff_mul_eq] at e
      rw [e]; exact A.mul_mem (A.inv_mem (hHA hh)) ha
    rw [← e]
    exact mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right (by rw [hD]; exact ⟨hbA, hb⟩))
  have hidx : H.relIndex A ∣ Nat.card D := by
    have e1 : Nat.card H * H.relIndex A = Nat.card A := card_mul_relIndex' hHA
    have e2 : Nat.card D * D.relIndex A = Nat.card A := card_mul_relIndex' hDA
    have e3 : D.relIndex A = D.relIndex H := by
      conv_lhs => rw [hAD]
      exact Subgroup.relIndex_sup_right _ _
    have hpos : 0 < D.relIndex H := Nat.pos_of_ne_zero (by
      intro h0
      have := Subgroup.relIndex_dvd_card D H
      rw [h0, zero_dvd_iff] at this
      exact Nat.card_pos.ne' this)
    obtain ⟨c, hc⟩ := Subgroup.relIndex_dvd_card D H
    rw [e3] at e2
    refine ⟨c, Nat.eq_of_mul_eq_mul_right hpos ?_⟩
    rw [e2, ← e1, hc]; ring
  have huniq : ∀ {q : ℕ}, q.Prime → q ∣ Nat.card A → q = r := by
    intro q hq hqA
    by_contra hqr
    have : Fact q.Prime := ⟨hq⟩
    have hnd : ¬ q ∣ H.relIndex A := by
      intro h
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hDr
      have := h.trans hidx
      rw [hk] at this
      exact hqr ((Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow this))
    obtain ⟨S, hS, -⟩ := exists_isSyl q (IsPGroup.of_bot (G := G)) (bot_le : ⊥ ≤ H)
    have hSA : IsSyl q S A := by
      refine ⟨hS.1.trans hHA, hS.2.1, fun h => ?_⟩
      rw [← Subgroup.relIndex_mul_relIndex S H A hS.1 hHA] at h
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact hS.2.2 h
      · exact hnd h
    have hSne : S ≠ ⊥ := by
      rintro rfl
      apply hSA.2.2
      rwa [Subgroup.relIndex_bot_left]
    have hSn : ¬ S.Normal := fun hn => hSne (hP.normal_eq_bot hH hE hn hS.1)
    have hsup : A ⊔ Nm S = ⊤ := by
      rw [eq_top_iff]
      intro g _
      obtain ⟨a, ha, n, hn, rfl⟩ := frat hSA (cj_normal (R := A) g)
      exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hn)
    have hf := hC.fac_of_syl hH hAn hSA hSn (le_Nm S) le_rfl hsup
    have hle : Subgroup.normalClosure (S : Set G) ≤ H := by
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro x hx
      obtain ⟨s, hs, hx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨g, rfl⟩ := isConj_iff.1 hx
      obtain ⟨h, hh, n, hn, rfl⟩ := hf g
      have h1 := hS.1 ((hn s).1 hs)
      have := H.mul_mem (H.mul_mem hh h1) (H.inv_mem hh)
      simpa [mul_assoc] using this
    have := hP.normal_eq_bot hH hE Subgroup.normalClosure_normal hle
    apply hSne
    rw [eq_bot_iff, ← this]
    exact Subgroup.subset_normalClosure
  exact IsPGroup.iff_card.2 ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' huniq⟩

/-- Steps 4e, 4f: `D` is an `r`-group. -/
theorem Bad.D_pgroup {C : Subgroup G → Prop} (hC : Bad C) (hP : Full C) {H K : Subgroup G}
    (hH : C H) (hE : Edge H K) (hmin : ∀ K' ≤ K, Edge H K' → K' = K)
    (hmin' : ∀ H' ≤ H, Edge K H' → H' = H) :
    ∃ r, r.Prime ∧ IsPGroup r (Subgroup.normalClosure (H : Set G) ⊓
      Subgroup.normalClosure (K : Set G) : Subgroup G) := by
  classical
  have hK : C K := hC.step _ _ hH hE
  obtain ⟨A, hA⟩ : ∃ A, A = Subgroup.normalClosure (H : Set G) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Subgroup.normalClosure (K : Set G) := ⟨_, rfl⟩
  have hAn : A.Normal := by rw [hA]; exact Subgroup.normalClosure_normal
  have hBn : B.Normal := by rw [hB]; exact Subgroup.normalClosure_normal
  have hHA : H ≤ A := by rw [hA]; exact Subgroup.subset_normalClosure
  have hKB : K ≤ B := by rw [hB]; exact Subgroup.subset_normalClosure
  have hHB : H ⊔ B = ⊤ := by rw [eq_top_iff, ← hE.1]; exact sup_le_sup_left hKB _
  have hKA : K ⊔ A = ⊤ := by rw [eq_top_iff, ← hE.symm.1]; exact sup_le_sup_left hHA _
  rw [← hA, ← hB]
  obtain ⟨D, hD⟩ : ∃ D, D = A ⊓ B := ⟨_, rfl⟩
  have hD' : D = B ⊓ A := by rw [hD, inf_comm]
  rw [← hD]
  have hDn : D.Normal := by rw [hD]; infer_instance
  have hHD : H ⊓ B ≤ D := by rw [hD]; exact inf_le_inf_right _ hHA
  have hKD : K ⊓ A ≤ D := by rw [hD']; exact inf_le_inf_right _ hKB
  have hDbot : D ≠ ⊥ := by
    intro h0
    have : A ≤ H := by
      intro a ha
      have h1 : a ∈ H ⊔ B := by rw [hHB]; trivial
      obtain ⟨h, hh, b, hb, e⟩ := fac_mem_sup h1
      have hbA : b ∈ A := by
        rw [← eq_inv_mul_iff_mul_eq] at e
        rw [e]; exact A.mul_mem (A.inv_mem (hHA hh)) ha
      have hbD : b ∈ D := by rw [hD]; exact ⟨hbA, hb⟩
      rw [h0, Subgroup.mem_bot] at hbD
      rw [← e, hbD, mul_one]; exact hh
    have h2 := hP.normal_eq_bot hH hE hAn this
    exact hE.ne_bot (le_bot_iff.1 (h2 ▸ hHA))
  have eq1 : ∀ W : Subgroup G, W.Normal → W ≠ ⊥ → W ≤ D → ∀ d ∈ D,
      ∃ h ∈ H ⊓ B, ∃ k ∈ K ⊓ A, ∃ w ∈ W, h * k * w = d := by
    intro W hW hne hWD d hd
    obtain ⟨h, hh, k, hk, w, hw, e⟩ := hP H K hH hE W hW hne d
    have hdw : h * k ∈ D := by
      rw [eq_mul_inv_iff_mul_eq.2 e]; exact D.mul_mem hd (D.inv_mem (hWD hw))
    have hdA : h * k ∈ A := (hD ▸ hdw : h * k ∈ A ⊓ B).1
    have hdB : h * k ∈ B := (hD ▸ hdw : h * k ∈ A ⊓ B).2
    exact ⟨h, ⟨hh, (B.mul_mem_cancel_right (hKB hk)).1 hdB⟩, k,
      ⟨hk, (A.mul_mem_cancel_left (hHA hh)).1 hdA⟩, w, hw, e⟩
  have memPP : ∀ p, p.Prime → p ∣ Nat.card G → p ∈ (Nat.card G).primeFactors := fun p hp hd =>
    Nat.mem_primeFactors.2 ⟨hp, hd, Nat.card_pos.ne'⟩
  set PP := (Nat.card G).primeFactors with hPP
  have hOp : ∀ p ∈ PP, Op p D ≤ OpS PP D := fun p hp =>
    Finset.le_sup (f := fun p => Op p D) hp
  have hOSD : ∀ s ⊆ PP, OpS s D ≤ D := fun s hs => Finset.sup_le fun p hp => by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (hs hp)⟩
    exact Op_le p D
  have hHE : H ⊓ B ≤ OpS PP D := le_of_syl fun p hp hd => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, hS, -⟩ := exists_isSyl p (IsPGroup.of_bot (G := G)) (bot_le : ⊥ ≤ H ⊓ B)
    refine ⟨S, hS, le_trans ?_ (hOp p (memPP p hp hd))⟩
    refine hC.syl_le_Op hH hBn hHB (by rw [hD, hA]) hS ?_
    exact hC.syl_normal hK hE.symm hmin' (by rw [← hB]; exact hS)
  have hDE : D ≤ OpS PP D := by
    by_cases h0 : OpS PP D = ⊥
    · refine le_of_syl fun p hp hd => ?_
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨S, hS, -⟩ := exists_isSyl p (IsPGroup.of_bot (G := G)) (bot_le : ⊥ ≤ D)
      refine ⟨S, hS, le_trans (le_sInf fun S' hS' => ?_) (hOp p (memPP p hp hd))⟩
      obtain ⟨d, hd, rfl⟩ := isSyl_conj hS hS'
      obtain ⟨h, hh, n, hn, rfl⟩ := hC.syl_trans hH hBn hHB (by rw [hD, hA]) hS hd
      have h1 := hHE hh
      rw [h0, Subgroup.mem_bot] at h1
      subst h1
      intro x hx
      have := ((Nm S).inv_mem hn x).1 hx
      rw [mem_cj]
      simpa using this
    · intro d hd
      obtain ⟨h, hh, k, hk, w, hw, rfl⟩ :=
        eq1 _ (OpS_normal PP hDn) h0 (hOSD _ (Finset.Subset.refl _)) d hd
      refine mul_mem (mul_mem (hHE hh) ?_) hw
      have hKE : K ⊓ A ≤ OpS PP D := le_of_syl fun p hp hd => by
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨S, hS, -⟩ := exists_isSyl p (IsPGroup.of_bot (G := G)) (bot_le : ⊥ ≤ K ⊓ A)
        refine ⟨S, hS, le_trans ?_ (hOp p (memPP p hp hd))⟩
        refine hC.syl_le_Op hK hAn hKA (by rw [hD', hB]) hS ?_
        exact hC.syl_normal hH hE hmin (by rw [← hA]; exact hS)
      exact hKE hk
  obtain ⟨r, hr, hrne⟩ : ∃ r ∈ PP, Op r D ≠ ⊥ := by
    by_contra hc
    push Not at hc
    exact hDbot (le_bot_iff.1 (hDE.trans (Finset.sup_le fun p hp => (hc p hp).le)))
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have : Fact r.Prime := ⟨hrp⟩
  refine ⟨r, hrp, ?_⟩
  have hsub : PP.erase r ⊆ PP := Finset.erase_subset _ _
  have hDLM : D ≤ Op r D ⊔ OpS (PP.erase r) D := by
    refine hDE.trans (Finset.sup_le fun p hp => ?_)
    by_cases hpr : p = r
    · subst hpr; exact le_sup_left
    · exact le_trans (Finset.le_sup (f := fun p => Op p D) (Finset.mem_erase.2 ⟨hpr, hp⟩))
        le_sup_right
  have hMbot : OpS (PP.erase r) D = ⊥ := by
    by_contra hMne
    have hcop : (Nat.card (OpS (PP.erase r) D)).Coprime (Nat.card (Op r D)) := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (Op_pgroup r D)
      rw [hk]
      refine Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hrp).2 ?_))
      exact OpS_coprime hrp _ (fun p hp => ⟨Nat.prime_of_mem_primeFactors (hsub hp),
        (Finset.mem_erase.1 hp).1⟩) hDn
    have hfac := prod_of_two (Op_normal r hDn) (OpS_normal _ hDn) hcop hDLM hHD hKD (Op_le r D)
      (hOSD _ hsub) (eq1 _ (Op_normal r hDn) hrne (Op_le r D))
      (eq1 _ (OpS_normal _ hDn) hMne (hOSD _ hsub))
    apply hE.2
    intro g
    have h1 : g ∈ H ⊔ B := by rw [hHB]; trivial
    obtain ⟨h, hh, b, hb, rfl⟩ := fac_mem_sup h1
    have h2 : b ∈ A ⊔ K := by rw [sup_comm, hKA]; trivial
    obtain ⟨a, ha, k, hk, rfl⟩ := fac_of_normal (by rw [sup_comm]; exact hKA : A ⊔ K = ⊤) b
    have h3 : a ∈ D := by
      rw [hD]; exact ⟨ha, (B.mul_mem_cancel_right (hKB hk)).1 hb⟩
    obtain ⟨h', hh', k', hk', rfl⟩ := hfac a h3
    exact ⟨h * h', H.mul_mem hh hh'.1, k' * k, K.mul_mem hk'.1 hk, by group⟩
  rw [hMbot, sup_bot_eq] at hDLM
  exact (Op_pgroup r D).to_le hDLM

/-- Step 4. -/
theorem Bad.not_full {C : Subgroup G → Prop} (hC : Bad C) (hG : ¬ Group.IsNilpotent G)
    {H K : Subgroup G} (hH : C H) (hE : Edge H K) : ¬ Full C := by
  intro hP
  have hex : ∃ n, ∃ H K : Subgroup G, C H ∧ Edge H K ∧ Nat.card H + Nat.card K = n :=
    ⟨_, H, K, hH, hE, rfl⟩
  classical
  obtain ⟨H, K, hH, hE, hn⟩ := Nat.find_spec hex
  have hm := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  have hK := hC.step _ _ hH hE
  have hmin : ∀ K' ≤ K, Edge H K' → K' = K := by
    intro K' hle hE'
    by_contra hne
    have : Nat.card K' < Nat.card K := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hle) fun e => hne ?_
      exact Subgroup.eq_of_le_of_card_ge hle e.ge
    exact hm _ (by omega) ⟨H, K', hH, hE', rfl⟩
  have hmin' : ∀ H' ≤ H, Edge K H' → H' = H := by
    intro H' hle hE'
    by_contra hne
    have : Nat.card H' < Nat.card H := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hle) fun e => hne ?_
      exact Subgroup.eq_of_le_of_card_ge hle e.ge
    exact hm (Nat.card K + Nat.card H') (by omega) ⟨K, H', hK, hE', rfl⟩
  obtain ⟨r, hr, hD⟩ := hC.D_pgroup hP hH hE hmin hmin'
  have : Fact r.Prime := ⟨hr⟩
  have hHA : H ≤ Subgroup.normalClosure (H : Set G) := Subgroup.subset_normalClosure
  have hKB : K ≤ Subgroup.normalClosure (K : Set G) := Subgroup.subset_normalClosure
  have hA := hC.pgroup hP hH hE (B := Subgroup.normalClosure (K : Set G))
    Subgroup.normalClosure_normal (by rw [eq_top_iff, ← hE.1]; exact sup_le_sup_left hKB _) rfl hD
  have hB := hC.pgroup hP hK hE.symm (B := Subgroup.normalClosure (H : Set G))
    Subgroup.normalClosure_normal (by rw [eq_top_iff, ← hE.symm.1]; exact sup_le_sup_left hHA _)
    rfl (by rw [inf_comm]; exact hD)
  have : (Subgroup.normalClosure (K : Set G)).Normal := Subgroup.normalClosure_normal
  have hT := hA.to_sup_of_normal_right hB
  have htop : Subgroup.normalClosure (H : Set G) ⊔ Subgroup.normalClosure (K : Set G) = ⊤ := by
    rw [eq_top_iff, ← hE.1]; exact sup_le_sup hHA hKB
  rw [htop] at hT
  exact hG (hT.of_equiv Subgroup.topEquiv).isNilpotent

end basics

/-- Statement (*): no bad component has an edge. -/
theorem no_bad : ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
    ¬ Group.IsNilpotent G → ∀ C : Subgroup G → Prop, Bad C → ∀ H K, C H → Edge H K → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn hG C hC H K hH hE
    obtain ⟨W, hW, hne, hq, C', hC', H', K', hH', hE'⟩ := hC.reduce hG (hC.not_full hG hH hE)
    refine ih _ ?_ (G ⧸ W) rfl hq C' hC' H' K' hH' hE'
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup W]
    have h1 : 1 < Nat.card W := by
      rw [Subgroup.one_lt_card_iff_ne_bot]; exact hne
    have h2 : 0 < Nat.card (G ⧸ W) := Nat.card_pos
    exact lt_mul_of_one_lt_right h2 h1

/-! ### Step 2: the non-normal maximal subgroups lie in one component -/

section step2

variable {G : Type} [Group G] [Finite G]

theorem path_cj {T : Subgroup G} (hT : NN T) (g : G) : Relation.ReflTransGen Edge T (cj g T) := by
  by_cases h : cj g T = T
  · rw [h]
  · exact .single (hT.edge_cj h)

theorem path_symm {X Y : Subgroup G} (h : Relation.ReflTransGen Edge X Y) :
    Relation.ReflTransGen Edge Y X := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head e.symm ih

theorem Good.path {X T : Subgroup G} (h : Good X T) : Relation.ReflTransGen Edge X T := by
  obtain ⟨g, hg⟩ := h.edge
  exact .head hg (path_symm (path_cj h.1 g))

theorem no_prime_case {P R : Subgroup G} (hP : NN P) (hR : NN R) (hPR : P ⊓ R = ⊥)
    (hf : Fac P R) (hmin : ∀ L ≤ P, L = ⊥ ∨ L = P) : False := by
  have hPb : P ≠ ⊥ := by
    rintro rfl; exact hP.2 inferInstance
  have hc1 : Nat.card P ≠ 1 := fun h => hPb (Subgroup.card_eq_one.1 h)
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hc1
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hd
  have hx' : orderOf (x : G) = q := by rw [Subgroup.orderOf_coe, hx]
  have hz : Subgroup.zpowers (x : G) = P := by
    refine (hmin _ ?_).resolve_left ?_
    · rw [Subgroup.zpowers_le]; exact x.2
    · intro h
      rw [Subgroup.zpowers_eq_bot] at h
      rw [h, orderOf_one] at hx'
      exact hq.one_lt.ne hx'
  have hcard : Nat.card P = q := by rw [← hz, Nat.card_zpowers, hx']
  have hPp : IsPGroup q P := IsPGroup.of_card (n := 1) (by rw [hcard, pow_one])
  obtain ⟨Q, hQ⟩ := hPp.exists_le_sylow
  have hQP : (Q : Subgroup G) = P := by
    rcases eq_or_lt_of_le hQ with h | h
    · exact h.symm
    · exfalso
      have ht := hP.1.2 _ h
      have h1 : IsPGroup q (⊤ : Subgroup G) := ht ▸ Q.isPGroup
      have hn : Group.IsNilpotent G := (h1.of_equiv Subgroup.topEquiv).isNilpotent
      exact hP.2 (coatom_normal hn hP.1)
  have hN : Subgroup.normalizer (Q : Set G) ≤ Subgroup.centralizer (Q : Set G) := by
    have h1 : Subgroup.normalizer ((Q : Subgroup G) : Set G) = P := by
      have h2 : P ≤ Subgroup.normalizer ((Q : Subgroup G) : Set G) := by
        conv_lhs => rw [← hQP]
        exact Subgroup.le_normalizer
      rcases eq_or_lt_of_le h2 with h | h
      · exact h.symm
      · exfalso
        have h3 := hP.1.2 _ h
        rw [hQP] at h3
        exact hP.2 (Subgroup.normalizer_eq_top_iff.1 h3)
    intro y hy
    have hy' : y ∈ P := h1 ▸ hy
    rw [Subgroup.mem_centralizer_iff]
    intro z hz'
    have hz'' : z ∈ P := hQP ▸ hz'
    rw [← hz] at hy' hz''
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy'
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz''
    exact (Commute.refl (x : G)).zpow_zpow j i
  set M := (MonoidHom.transferSylow Q hN).ker with hM
  have hcomp := MonoidHom.ker_transferSylow_isComplement' Q hN
  have hnd : ¬ q ∣ Nat.card M := MonoidHom.not_dvd_card_ker_transferSylow Q hN
  have c1 : Nat.card M * Nat.card P = Nat.card G := by rw [← hQP]; exact hcomp.card_mul_card
  have c2 : Nat.card P * Nat.card R = Nat.card G := by
    refine (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 hPR) ?_).card_mul_card
    exact Set.eq_univ_of_forall hf
  have hMR : Nat.card M = Nat.card R := by
    rw [mul_comm] at c1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (c1.trans c2.symm)
  by_cases hle : M ≤ R
  · have : M = R := Subgroup.eq_of_le_of_card_ge hle hMR.ge
    apply hR.2
    rw [← this]; infer_instance
  · have ht : R ⊔ M = ⊤ := hR.1.2 _ (lt_of_le_of_ne le_sup_left fun e => hle
      (le_trans le_sup_right e.ge))
    have h1 : M.index = M.relIndex R := by
      rw [← Subgroup.relIndex_top_right, ← ht, Subgroup.relIndex_sup_right]
    have h2 : M.index = q := by
      have := M.card_mul_index
      rw [← c1, hcard] at this
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
    apply hnd
    rw [hMR, ← h2, h1]
    exact Subgroup.relIndex_dvd_card _ _

theorem map_NN {W T : Subgroup G} [W.Normal] (hT : NN T) (hW : W ≤ T) :
    NN (T.map (QuotientGroup.mk' W)) := by
  have hs := QuotientGroup.mk'_surjective W
  have hk : (QuotientGroup.mk' W).ker = W := QuotientGroup.ker_mk' W
  have e : (T.map (QuotientGroup.mk' W)).comap (QuotientGroup.mk' W) = T :=
    Subgroup.comap_map_eq_self (by rwa [hk])
  refine ⟨⟨fun h => hT.1.1 ?_, fun K hK => ?_⟩, fun h => hT.2 ?_⟩
  · rw [← e, h, Subgroup.comap_top]
  · have := (Subgroup.comap_lt_comap_of_surjective hs).2 hK
    rw [e] at this
    have h2 := hT.1.2 _ this
    rw [← Subgroup.comap_top (QuotientGroup.mk' W)] at h2
    exact Subgroup.comap_injective hs h2
  · rw [← e]; exact h.comap _

theorem link_aux {T1 T2 : Subgroup G} (h1 : NN T1) (h2 : NN T2) (hf : Fac T1 T2)
    (hD : T1 ⊓ T2 ≤ T1.normalCore) : ∃ L, Good L T1 ∧ Good L T2 := by
  have split : ∀ L : Subgroup G, L ≤ T1 → Fac L T2 → T1 ≤ L ⊔ T1.normalCore := by
    intro L hL f t ht
    obtain ⟨l, hl, s, hs, rfl⟩ := f t
    exact mul_mem (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right
      (hD ⟨(T1.mul_mem_cancel_left (hL hl)).1 ht, hs⟩))
  by_cases hex : ∃ L, T1.normalCore < L ∧ L < T1
  · obtain ⟨L, a, b⟩ := hex
    refine ⟨L, ⟨h1, a.not_ge, not_fac_self h1.1.1 b.le⟩, h2, fun h => a.not_ge ?_, fun f => ?_⟩
    · exact (le_inf b.le (h.trans T2.normalCore_le)).trans hD
    · apply b.not_ge
      have := split L b.le f
      rwa [sup_eq_left.2 a.le] at this
  · exfalso
    push Not at hex
    have hNn : T1.normalCore.Normal := Subgroup.normalCore_normal T1
    have hN1 := T1.normalCore_le
    have hne : ¬ T1 ≤ T1.normalCore := fun h => h1.2 (le_antisymm h hN1 ▸ hNn)
    have hN2 : T1.normalCore ≤ T2 := by
      by_contra hc
      have ht : T1.normalCore ⊔ T2 = ⊤ := h2.1.2 _ (lt_of_le_of_ne le_sup_right fun e => hc
        (le_trans le_sup_left e.ge))
      have := split _ hN1 (fac_of_normal ht)
      rw [sup_idem] at this
      exact hne this
    set N := T1.normalCore with hN
    have hs := QuotientGroup.mk'_surjective N
    have hk : (QuotientGroup.mk' N).ker = N := QuotientGroup.ker_mk' N
    refine no_prime_case (map_NN h1 hN1) (map_NN h2 hN2) ?_ ?_ ?_
    · rw [eq_bot_iff]
      rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩
      have h3 : b⁻¹ * a ∈ N := by
        rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, e]; simp
      have h4 : a ∈ T2 := by
        have := T2.mul_mem hb (hN2 h3)
        simpa using this
      have h5 : a ∈ N := hD ⟨ha, h4⟩
      rw [Subgroup.mem_bot, ← MonoidHom.mem_ker, hk]; exact h5
    · intro g
      obtain ⟨g, rfl⟩ := hs g
      obtain ⟨a, ha, b, hb, rfl⟩ := hf g
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (map_mul _ _ _).symm⟩
    · intro L hL
      have e1 : (L.comap (QuotientGroup.mk' N)).map (QuotientGroup.mk' N) = L :=
        Subgroup.map_comap_eq_self_of_surjective hs L
      have hNL : N ≤ L.comap (QuotientGroup.mk' N) := by
        conv_lhs => rw [← hk]
        exact Subgroup.ker_le_comap _ _
      have hLT : L.comap (QuotientGroup.mk' N) ≤ T1 := by
        have := Subgroup.comap_mono (f := QuotientGroup.mk' N) hL
        rwa [Subgroup.comap_map_eq_self (by rwa [hk])] at this
      rcases eq_or_lt_of_le hNL with h | h
      · left
        rw [← e1, ← h, Subgroup.map_eq_bot_iff, hk]
      · right
        rcases eq_or_lt_of_le hLT with h' | h'
        · rw [← e1, h']
        · exact absurd h' (hex _ h)

theorem NN_path {T1 T2 : Subgroup G} (h1 : NN T1) (h2 : NN T2) :
    Relation.ReflTransGen Edge T1 T2 := by
  by_cases he : T1 = T2
  · rw [he]
  by_cases hf : Fac T1 T2
  · have : ∃ L, Good L T1 ∧ Good L T2 := by
      by_cases hD1 : T1 ⊓ T2 ≤ T1.normalCore
      · exact link_aux h1 h2 hf hD1
      by_cases hD2 : T1 ⊓ T2 ≤ T2.normalCore
      · obtain ⟨L, a, b⟩ := link_aux h2 h1 hf.symm (by rw [inf_comm]; exact hD2)
        exact ⟨L, b, a⟩
      · exact ⟨_, ⟨h1, hD1, not_fac_self h1.1.1 inf_le_left⟩,
          h2, hD2, not_fac_self h2.1.1 inf_le_right⟩
    obtain ⟨L, a, b⟩ := this
    exact (path_symm a.path).trans b.path
  · exact .single ⟨sup_of_coatoms h1.1 h2.1 he, hf⟩

theorem edge_path (hG : ¬ Group.IsNilpotent G) {H K : Subgroup G} (hE : Edge H K) :
    ∃ T, NN T ∧ Relation.ReflTransGen Edge H T := by
  by_contra hc
  refine no_bad _ G rfl hG (fun X => Relation.ReflTransGen Edge H X)
    ⟨fun X Y h e => h.tail e, fun X h T hT => hc ⟨T, hT.1, h.trans hT.path⟩⟩ H K .refl hE

omit [Finite G] in
theorem adj_iff (H K : {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤}) :
    (diffGraph G).Adj H K ↔ Edge H.1 K.1 := by
  have h : (H.1 : Set G) * (K.1 : Set G) = Set.univ ↔ Fac H.1 K.1 :=
    ⟨fun h g => by
      have hg : g ∈ (H.1 : Set G) * (K.1 : Set G) := by rw [h]; trivial
      exact hg, fun h => Set.eq_univ_of_forall h⟩
  constructor
  · rintro ⟨_, h2, h3⟩; exact ⟨h2, fun f => h3 (h.2 f)⟩
  · intro e; exact ⟨fun e' => e.ne (congrArg Subtype.val e'), e.1, fun f => e.2 (h.1 f)⟩

omit [Finite G] in
theorem reach_of_path {X Y : Subgroup G} (h : Relation.ReflTransGen Edge X Y)
    (hX : X ≠ ⊥ ∧ X ≠ ⊤) (hX' : ∃ w, (diffGraph G).Adj ⟨X, hX⟩ w) :
    ∃ (hY : Y ≠ ⊥ ∧ Y ≠ ⊤) (hY' : ∃ w, (diffGraph G).Adj ⟨Y, hY⟩ w),
      (deletedDiffGraph G).Reachable ⟨⟨X, hX⟩, hX'⟩ ⟨⟨Y, hY⟩, hY'⟩ := by
  induction h with
  | refl => exact ⟨hX, hX', .refl _⟩
  | @tail Y Z _ e ih =>
    obtain ⟨hY, hY', hr⟩ := ih
    have hZ : Z ≠ ⊥ ∧ Z ≠ ⊤ := ⟨e.symm.ne_bot, e.symm.ne_top⟩
    have ha : (diffGraph G).Adj ⟨Y, hY⟩ ⟨Z, hZ⟩ := (adj_iff _ _).2 e
    refine ⟨hZ, ⟨_, ha.symm⟩, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
    exact ha

end step2

/-- For a finite non-nilpotent group `G`, the graph `D*(G)` is connected. -/
theorem solution : Statement := by
  intro G _ _ hG
  have hpre : (deletedDiffGraph G).Preconnected := by
    rintro ⟨⟨X, hX⟩, wX, hwX⟩ ⟨⟨Y, hY⟩, wY, hwY⟩
    obtain ⟨T, hT, p⟩ := edge_path hG ((adj_iff _ _).1 hwX)
    obtain ⟨T', hT', p'⟩ := edge_path hG ((adj_iff _ _).1 hwY)
    obtain ⟨_, _, h⟩ := reach_of_path ((p.trans (NN_path hT hT')).trans (path_symm p')) hX ⟨wX, hwX⟩
    exact h
  obtain ⟨T, hT⟩ := exists_NN hG
  have hg : ∃ g, cj g T ≠ T := by
    by_contra hc
    push Not at hc
    exact hT.2 (normal_of_Nm (eq_top_iff.2 fun g _ => mem_Nm_of_cj (hc g)))
  obtain ⟨g, hg⟩ := hg
  have e := hT.edge_cj hg
  exact { preconnected := hpre
          nonempty := ⟨⟨⟨T, e.ne_bot, e.ne_top⟩, ⟨cj g T, e.symm.ne_bot, e.symm.ne_top⟩,
            (adj_iff _ _).2 e⟩⟩ }

end Swarm
