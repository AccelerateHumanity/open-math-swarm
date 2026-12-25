import FormalConjectures.Kourovka.«1_20»

/-!
Partial results on Kourovka 1.20: for groups with boundedly many subgroups, definability of
normality is equivalent to invariance under lattice isomorphisms.
-/

namespace Swarm
open FirstOrder FirstOrder.Language Kourovka.«1.20»

/-- Every lattice isomorphism between subgroup lattices of members of `C` preserves normality. -/
def ProjInv (C : (G : Type) → [Group G] → Prop) : Prop :=
  ∀ (G K : Type) [Group G] [Group K], C G → C K → ∀ (e : Subgroup G ≃o Subgroup K)
    (H : Subgroup G), H.Normal → (e H).Normal

theorem projInv_of_uniform (C : (G : Type) → [Group G] → Prop)
    (h : IsUniformlyNormalLatticeDefinable C) : ProjInv C := by
  obtain ⟨φ, hφ⟩ := h
  intro G K _ _ hG hK e H hH
  let := Language.orderStructure (Subgroup G)
  let := Language.orderStructure (Subgroup K)
  let _ : Language.order.OrderedStructure (Subgroup G) := ⟨fun _ ↦ Iff.rfl⟩
  let _ : Language.order.OrderedStructure (Subgroup K) := ⟨fun _ ↦ Iff.rfl⟩
  let v : Fin 1 → Subgroup G := fun _ ↦ H
  exact (hφ K hK (e ∘ v)).1 ((StrongHomClass.realize_formula e φ).2 ((hφ G hG v).2 hH))

/-- The formula `x i ≤ x j`. -/
def leVar {m : ℕ} (i j : Fin m) : Language.order.Formula (Fin 1 ⊕ Fin m) :=
  Term.le (Term.var (Sum.inl (Sum.inr i))) (Term.var (Sum.inl (Sum.inr j)))

theorem realize_leVar {L : Type*} [PartialOrder L] {m : ℕ} (i j : Fin m) (v : Fin 1 → L)
    (x : Fin m → L) :
    letI := Language.orderStructure L
    (leVar i j).Realize (Sum.elim v x) ↔ x i ≤ x j := by
  let := Language.orderStructure L
  let _ : Language.order.OrderedStructure L := ⟨fun _ ↦ Iff.rfl⟩
  exact Term.realize_le

/-- The variables `x i` enumerate the whole order, with order relation `r`,
and the free variable is `x h`. -/
noncomputable def typeFormula (m : ℕ) (r : Fin m → Fin m → Prop) (h : Fin m) :
    Language.order.Formula (Fin 1) := by
  classical
  exact Formula.iExs (Fin m) (
    (Formula.iInf fun p : Fin m × Fin m =>
      if r p.1 p.2 then leVar p.1 p.2 else (leVar p.1 p.2).not) ⊓
    ((Formula.iAlls (Fin 1) (Formula.iSup fun i : Fin m =>
      Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr i))))) ⊓
    Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr h))))

theorem realize_typeFormula {L : Type*} [PartialOrder L] (m : ℕ) (r : Fin m → Fin m → Prop)
    (h : Fin m) (v : Fin 1 → L) :
    letI := Language.orderStructure L
    (typeFormula m r h).Realize v ↔
      ∃ x : Fin m → L, (∀ i j, r i j ↔ x i ≤ x j) ∧ Function.Surjective x ∧ v 0 = x h := by
  classical
  let := Language.orderStructure L
  let _ : Language.order.OrderedStructure L := ⟨fun _ ↦ Iff.rfl⟩
  unfold typeFormula
  rw [Formula.realize_iExs]
  refine exists_congr fun x => ?_
  rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_iInf, Formula.realize_iAlls]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [Prod.forall]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases hr : r i j
    · simp only [hr, ite_true, true_iff]
      exact realize_leVar i j v x
    · simp only [hr, ite_false, false_iff]
      rw [Formula.realize_not]
      exact not_congr (realize_leVar i j v x)
  · simp only [Formula.realize_iSup, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
      Sum.elim_inl]
    constructor
    · intro H y
      obtain ⟨i, hi⟩ := H (fun _ => y)
      exact ⟨i, hi.symm⟩
    · intro H y
      obtain ⟨i, hi⟩ := H (y 0)
      exact ⟨i, hi.symm⟩
  · simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl]

/-- For classes whose members have boundedly many subgroups, the invariance condition is
sufficient for uniform definability. -/
theorem uniform_of_projInv (C : (G : Type) → [Group G] → Prop) (n : ℕ)
    (hn : ∀ (G : Type) [Group G], C G → Finite (Subgroup G) ∧ Nat.card (Subgroup G) ≤ n)
    (h : ProjInv C) : IsUniformlyNormalLatticeDefinable C := by
  classical
  let T := Σ m : Fin (n + 1), (Fin m → Fin m → Prop) × Fin m
  let S : Set T := {t | ∃ (G : Type) (_ : Group G) (_ : C G) (x : Fin t.1 ≃ Subgroup G),
    (∀ i j, t.2.1 i j ↔ x i ≤ x j) ∧ (x t.2.2).Normal}
  have : Finite T := inferInstance
  refine ⟨Formula.iSup fun t : S => typeFormula t.1.1 t.1.2.1 t.1.2.2, ?_⟩
  intro K _ hK
  let := Language.orderStructure (Subgroup K)
  intro v
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨⟨t, G, _, hG, x, hx, hN⟩, ht⟩
    obtain ⟨y, hy, hs, hv⟩ := (realize_typeFormula _ _ _ v).1 ht
    have hinj : Function.Injective y := by
      intro i j hij
      apply x.injective
      apply le_antisymm
      · exact (hx i j).1 ((hy i j).2 hij.le)
      · exact (hx j i).1 ((hy j i).2 hij.ge)
    let y' := Equiv.ofBijective y ⟨hinj, hs⟩
    let e : Subgroup G ≃o Subgroup K :=
      { toEquiv := x.symm.trans y'
        map_rel_iff' := by
          intro a b
          change y (x.symm a) ≤ y (x.symm b) ↔ a ≤ b
          rw [← hy, hx, x.apply_symm_apply, x.apply_symm_apply] }
    have he : e (x t.2.2) = v 0 := by
      change y (x.symm (x t.2.2)) = v 0
      rw [x.symm_apply_apply, hv]
    exact he ▸ h G K hG hK e _ hN
  · intro hN
    obtain ⟨hf, hc⟩ := hn K hK
    let x : Fin (Nat.card (Subgroup K)) ≃ Subgroup K := (Finite.equivFin _).symm
    let t : T := ⟨⟨Nat.card (Subgroup K), Nat.lt_succ_of_le hc⟩,
      fun i j => x i ≤ x j, x.symm (v 0)⟩
    refine ⟨⟨t, K, inferInstance, hK, x, fun _ _ => Iff.rfl, ?_⟩, ?_⟩
    · change (x (x.symm (v 0))).Normal
      rwa [x.apply_symm_apply]
    · refine (realize_typeFormula _ _ _ v).2 ⟨x, fun _ _ => Iff.rfl, x.surjective, ?_⟩
      exact (x.apply_symm_apply _).symm

/-- For classes of groups of bounded finite number of subgroups, uniform definability
of normality is exactly invariance under lattice isomorphisms between members. -/
theorem uniform_iff (C : (G : Type) → [Group G] → Prop) (n : ℕ)
    (hn : ∀ (G : Type) [Group G], C G → Finite (Subgroup G) ∧ Nat.card (Subgroup G) ≤ n) :
    IsUniformlyNormalLatticeDefinable C ↔ ProjInv C :=
  ⟨projInv_of_uniform C, uniform_of_projInv C n hn⟩

/-- For a finite group, normality is definable in the subgroup lattice exactly when every
automorphism of the subgroup lattice preserves normality. -/
theorem finite_iff (G : Type) [Group G] [Finite G] :
    IsNormalLatticeDefinable G ↔
      ∀ (e : Subgroup G ≃o Subgroup G) (H : Subgroup G), H.Normal → (e H).Normal := by
  classical
  refine ⟨fun hd e H hH => (normal_iff_of_orderIso hd e H).2 hH, fun h => ?_⟩
  have key : IsUniformlyNormalLatticeDefinable (fun K _ => Nonempty (K ≃* G)) := by
    refine uniform_of_projInv _ (Nat.card (Subgroup G)) ?_ ?_
    · rintro K _ ⟨f⟩
      let e := f.mapSubgroup
      exact ⟨Finite.of_equiv _ e.symm.toEquiv, (Nat.card_congr e.toEquiv).le⟩
    · rintro A B _ _ ⟨f⟩ ⟨g⟩ e H hH
      let E : Subgroup G ≃o Subgroup G := (f.mapSubgroup.symm.trans e).trans g.mapSubgroup
      have h1 : (f.mapSubgroup H).Normal := hH.map f.toMonoidHom f.surjective
      have h2 := h E _ h1
      have h3 : E (f.mapSubgroup H) = g.mapSubgroup (e H) := by
        change g.mapSubgroup (e (f.mapSubgroup.symm (f.mapSubgroup H))) = _
        rw [OrderIso.symm_apply_apply]
      rw [h3] at h2
      have h4 : (g.symm.mapSubgroup (g.mapSubgroup (e H))).Normal :=
        h2.map g.symm.toMonoidHom g.symm.surjective
      have h5 : g.symm.mapSubgroup (g.mapSubgroup (e H)) = e H :=
        g.mapSubgroup.symm_apply_apply (e H)
      rwa [h5] at h4
  obtain ⟨φ, hφ⟩ := key
  exact (definable_iff_exists_formula G).2 ⟨φ, hφ G ⟨MulEquiv.refl G⟩⟩

end Swarm
#print axioms Swarm.finite_iff
#print axioms Swarm.uniform_iff
