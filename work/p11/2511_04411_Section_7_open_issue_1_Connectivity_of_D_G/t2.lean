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
  refine (Group.isNilpotent_of_finite_tfae (G := G)).out 0 2 |>.2 fun T hT => ?_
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
    have hMn : M.Normal := (Group.isNilpotent_of_finite_tfae (G := G ⧸ W)).out 0 2 |>.1 hn M hM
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

end basics
end Swarm
