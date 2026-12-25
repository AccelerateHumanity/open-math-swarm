import Mathlib

namespace Swarm

set_option linter.unusedSectionVars false

open Matrix ValuativeRel

/-- A linear character `χ : G →* ℂˣ` regarded as a one-dimensional complex representation. -/
noncomputable def charRep {G : Type*} [Group G] (χ : G →* ℂˣ) : Representation ℂ G ℂ :=
  ((Algebra.lmul ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp
    ((Units.coeHom ℂ).comp χ)

@[simp] lemma charRep_apply {G : Type*} [Group G] (χ : G →* ℂˣ) (g : G) (z : ℂ) :
    charRep χ g z = (χ g : ℂ) * z := rfl

section Mackey

variable {G : Type} [Group G] [Finite G] (B : Subgroup G) (χ : B →* ℂˣ)

/-- the coinduced (function) model -/
noncomputable abbrev co := Representation.coind B.subtype (charRep χ)

open Classical in
/-- the function supported on `B` -/
noncomputable def phi0 : Representation.coindV B.subtype (charRep χ) :=
  ⟨fun x => if h : x ∈ B then (χ ⟨x, h⟩ : ℂ) else 0, by
    intro b x
    by_cases h : x ∈ B
    · have h' : (b : G) * x ∈ B := B.mul_mem b.2 h
      have : (⟨(b : G) * x, h'⟩ : B) = b * ⟨x, h⟩ := rfl
      simp [h, h', this]
    · have h' : (b : G) * x ∉ B := fun h' => h ((B.mul_mem_cancel_left b.2).1 h')
      simp [h, h']⟩

lemma co_app (y x : G) (φ : Representation.coindV B.subtype (charRep χ)) :
    (co B χ y φ).1 x = φ.1 (x * y) := rfl

lemma sum_app {ι : Type*} (s : Finset ι) (F : ι → Representation.coindV B.subtype (charRep χ))
    (x : G) : (∑ y ∈ s, F y).1 x = ∑ y ∈ s, (F y).1 x := by
  rw [Submodule.coe_sum, Finset.sum_apply]

lemma smul_app (c : ℂ) (φ : Representation.coindV B.subtype (charRep χ)) (x : G) :
    (c • φ).1 x = c * φ.1 x := rfl

lemma phi0_mem (b : B) : (phi0 B χ).1 b = χ b := by simp [phi0]
lemma phi0_not {x : G} (h : x ∉ B) : (phi0 B χ).1 x = 0 := by simp [phi0, h]

lemma co_eq (φ : Representation.coindV B.subtype (charRep χ)) (b : B) (x : G) :
    φ.1 (b * x) = χ b * φ.1 x := φ.2 b x

/-- every function in the module is a combination of translates of `phi0` -/
lemma mem_of_phi0 (W : Subrepresentation (co B χ)) (h : phi0 B χ ∈ W)
    (φ : Representation.coindV B.subtype (charRep χ)) : φ ∈ W := by
  classical
  have := Fintype.ofFinite G
  have key : (Nat.card B : ℂ) • φ = ∑ y : G, φ.1 y • co B χ y⁻¹ (phi0 B χ) := by
    ext x
    have e : ((∑ y : G, φ.1 y • co B χ y⁻¹ (phi0 B χ)).1 x : ℂ)
        = ∑ y : G, φ.1 y * (phi0 B χ).1 (x * y⁻¹) := by
      rw [sum_app]; rfl
    have e2 : ∑ y : G, φ.1 y * (phi0 B χ).1 (x * y⁻¹)
        = ∑ z : G, if z ∈ B then φ.1 x else 0 := by
      refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _ fun y => ?_
      simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
      split_ifs with hz
      · have h1 := phi0_mem B χ ⟨_, hz⟩
        have h2 := co_eq B χ φ ⟨_, hz⟩ y
        simp only at h1 h2
        rw [h1, mul_comm, ← h2]; simp
      · rw [phi0_not B χ hz, mul_zero]
    refine Eq.trans ?_ (e.trans e2).symm
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc : (Nat.card B : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h2 : (Nat.card B : ℂ) • φ ∈ W.toSubmodule := by
    rw [key]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (W.apply_mem_toSubmodule _ h)
  exact (Submodule.smul_mem_iff _ hc).1 h2

lemma irr_of (H : ∀ g ∉ B, ∃ b b' : B, (b : G) * g = g * b' ∧ χ b ≠ χ b') :
    (co B χ).IsIrreducible := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite B
  have hnt : Nontrivial (Subrepresentation (co B χ)) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have h1 : phi0 B χ ∈ (⊤ : Subrepresentation (co B χ)) := by
      change _ ∈ (⊤ : Submodule _ _); trivial
    rw [← h] at h1
    have h2 : phi0 B χ = 0 := by
      change _ ∈ (⊥ : Submodule _ _) at h1; simpa using h1
    have h3 := phi0_mem B χ 1
    rw [h2] at h3; simp at h3
  refine { hnt with eq_bot_or_eq_top := fun W => ?_ }
  by_cases hW : ∃ φ ∈ W, φ ≠ 0
  swap
  · left
    push Not at hW
    apply Subrepresentation.toSubmodule_injective
    change _ = (⊥ : Submodule _ _)
    rw [Submodule.eq_bot_iff]
    exact hW
  right
  obtain ⟨φ, hφ, h0⟩ := hW
  obtain ⟨y, hy⟩ : ∃ y, φ.1 y ≠ 0 := by
    by_contra h; push Not at h
    exact h0 (Subtype.ext (funext h))
  let ψ := co B χ y φ
  have hψ : ψ ∈ W := W.apply_mem_toSubmodule _ hφ
  have hψ1 : ψ.1 1 ≠ 0 := by
    rw [co_app, one_mul]; exact hy
  let h := ∑ b : B, ((χ b)⁻¹ : ℂˣ).1 • co B χ b ψ
  have hh : h ∈ W := Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (W.apply_mem_toSubmodule _ hψ)
  have hval : ∀ x, h.1 x = ∑ b : B, ((χ b)⁻¹ : ℂˣ).1 * ψ.1 (x * b) := by
    intro x; rw [sum_app]; rfl
  have hr : ∀ x (c : B), h.1 (x * c) = h.1 x * χ c := by
    intro x c
    rw [hval, hval, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun b => ?_
    simp only [Equiv.coe_mulLeft, map_mul, mul_inv, Units.val_mul, Subgroup.coe_mul, mul_assoc]
    have : ((χ c)⁻¹ : ℂˣ).1 * (χ c : ℂ) = 1 := by simp
    linear_combination (-(((χ b)⁻¹ : ℂˣ).1 * ψ.1 (x * (c * b)))) * this
  have hoff : ∀ x ∉ B, h.1 x = 0 := by
    intro x hx
    obtain ⟨b, b', e, ne⟩ := H x hx
    have h1 := co_eq B χ h b x
    rw [e, hr] at h1
    by_contra h2
    apply ne
    ext
    exact (mul_right_cancel₀ h2 (h1.symm.trans (mul_comm _ _)))
  have h1 : h.1 1 = Nat.card B * ψ.1 1 := by
    rw [hval]
    have : ∀ b : B, ((χ b)⁻¹ : ℂˣ).1 * ψ.1 (1 * b) = ψ.1 1 := by
      intro b
      have := co_eq B χ ψ b 1
      rw [one_mul]; rw [mul_one] at this; rw [this, ← mul_assoc]; simp
    rw [Finset.sum_congr rfl fun b _ => this b]
    simp [Nat.card_eq_fintype_card]
  have hne : h.1 1 ≠ 0 := by
    rw [h1]; exact mul_ne_zero (by exact_mod_cast Nat.card_pos.ne') hψ1
  have heq : h = h.1 1 • phi0 B χ := by
    ext x
    by_cases hx : x ∈ B
    · have a := co_eq B χ h ⟨x, hx⟩ 1
      have b := phi0_mem B χ ⟨x, hx⟩
      simp only [mul_one] at a b
      change h.1 x = h.1 1 * (phi0 B χ).1 x
      rw [a, b, mul_comm]
    · change h.1 x = h.1 1 * (phi0 B χ).1 x
      rw [hoff x hx, phi0_not B χ hx, mul_zero]
  have hp : phi0 B χ ∈ W := by
    have : h.1 1 • phi0 B χ ∈ W.toSubmodule := by rw [← heq]; exact hh
    exact (Submodule.smul_mem_iff _ hne).1 this
  apply Subrepresentation.toSubmodule_injective
  change _ = (⊤ : Submodule _ _)
  rw [Submodule.eq_top_iff']
  exact mem_of_phi0 B χ W hp

lemma not_irr (g : G) (hg : g ∉ B)
    (H : ∀ b b' : B, (b : G) * g = g * b' → χ b = χ b') : ¬ (co B χ).IsIrreducible := by
  classical
  intro hirr
  have := Fintype.ofFinite G
  have := Fintype.ofFinite B
  let f : G → ℂ := fun x => if h : ∃ p : B × B, x = p.1 * g * p.2 then
    (χ h.choose.1 : ℂ) * χ h.choose.2 else 0
  have hf : ∀ b b' : B, f (b * g * b') = χ b * χ b' := by
    intro b b'
    have h : ∃ p : B × B, (b * g * b' : G) = p.1 * g * p.2 := ⟨(b, b'), rfl⟩
    have e := h.choose_spec
    simp only [f, dite_eq_left h]
    set p := h.choose
    have := H (p.1⁻¹ * b) (p.2 * b'⁻¹) (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc (p.1 : G)⁻¹ * b * g = (p.1 : G)⁻¹ * (b * g * b') * (b' : G)⁻¹ := by group
        _ = _ := by rw [e]; group)
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      eq_mul_inv_iff_mul_eq] at this
    exact_mod_cast this.symm
  have hf0 : ∀ x, (¬ ∃ p : B × B, x = p.1 * g * p.2) → f x = 0 := fun x h => dite_eq_right h
  have hfl : ∀ (c : B) x, f (c * x) = χ c * f x := by
    intro c x
    by_cases h : ∃ p : B × B, x = p.1 * g * p.2
    · obtain ⟨⟨b, b'⟩, rfl⟩ := h
      have := hf (c * b) b'
      simp only [Subgroup.coe_mul, map_mul, Units.val_mul] at this
      rw [hf, ← mul_assoc, ← mul_assoc, ← mul_assoc]; exact this
    · rw [hf0 x h, hf0, mul_zero]
      rintro ⟨⟨b, b'⟩, e⟩
      exact h ⟨(c⁻¹ * b, b'), by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv] at e ⊢
        rw [mul_assoc, mul_assoc, ← mul_assoc (b : G), ← e]; simp⟩
  let T : Representation.coindV B.subtype (charRep χ) →ₗ[ℂ]
      Representation.coindV B.subtype (charRep χ) :=
    { toFun := fun φ => ⟨fun x => ∑ y : G, f (x * y⁻¹) * φ.1 y, by
        intro b x
        simp only [Subgroup.subtype_apply, charRep_apply, Finset.mul_sum, mul_assoc, hfl]⟩
      map_add' := by
        intro a b; ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c a; ext x; simp [Finset.mul_sum, mul_left_comm] }
  have hT : ∀ φ x, (T φ).1 x = ∑ y : G, f (x * y⁻¹) * φ.1 y := fun _ _ => rfl
  let T' : (co B χ).IntertwiningMap (co B χ) := ⟨T, by
    intro a
    refine LinearMap.ext fun φ => Subtype.ext (funext fun x => ?_)
    change ∑ y : G, f (x * y⁻¹) * φ.1 (y * a) = ∑ y : G, f (x * a * y⁻¹) * φ.1 y
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun y => ?_
    simp [mul_assoc]⟩
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := co B χ)).2 T'
  have hc' : ∀ x, c * (phi0 B χ).1 x = ∑ y : G, f (x * y⁻¹) * (phi0 B χ).1 y := by
    intro x
    rw [← hT]
    have := congrArg (fun F : (co B χ).IntertwiningMap (co B χ) => (F (phi0 B χ)).1 x) hc
    exact this
  have hc1 : c = 0 := by
    have := hc' 1
    rw [Finset.sum_eq_zero] at this
    · have h1 := phi0_mem B χ 1
      simp only [Subgroup.coe_one, map_one, Units.val_one] at h1
      rwa [h1, mul_one] at this
    · intro y _
      by_cases hy : y ∈ B
      · rw [hf0, zero_mul]
        rintro ⟨⟨b, b'⟩, e⟩
        apply hg
        have : g = (b : G)⁻¹ * (1 * y⁻¹) * (b' : G)⁻¹ := by rw [e]; group
        rw [this]
        exact B.mul_mem (B.mul_mem (B.inv_mem b.2) (B.mul_mem B.one_mem (B.inv_mem hy)))
          (B.inv_mem b'.2)
      · rw [phi0_not B χ hy, mul_zero]
  have h2 := hc' g
  rw [phi0_not B χ hg, mul_zero] at h2
  have h3 : ∑ y : G, f (g * y⁻¹) * (phi0 B χ).1 y = ∑ y : G, if y ∈ B then 1 else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · have a := hf 1 (⟨y, hy⟩⁻¹)
      have b := phi0_mem B χ ⟨y, hy⟩
      simp only [Subgroup.coe_one, one_mul, Subgroup.coe_inv, map_one, Units.val_one, map_inv] at a b
      rw [a, b]; simp
    · rw [phi0_not B χ hy, mul_zero]
  rw [h3] at h2
  simp only [Finset.sum_boole] at h2
  have h4 : (Finset.univ.filter fun y : G => y ∈ B).card = 0 := by exact_mod_cast h2.symm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h4
  exact h4 (Finset.mem_univ 1) B.one_mem

omit [Finite G] in
lemma irr_congr {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    ρ.IsIrreducible ↔ σ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    Representation.irreducible_iff_isSimpleModule_asModule]
  have e' := LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap)
    e.toLinearEquiv.bijective
  exact e'.isSimpleModule_iff

lemma ind_iff : (Representation.ind B.subtype (charRep χ)).IsIrreducible ↔
    (co B χ).IsIrreducible := by
  classical
  let e := Representation.equivOfIso (Rep.indCoindIso (S := B) (Rep.of (charRep χ)))
  exact irr_congr e

end Mackey

/-- The Borel subgroup `B_n` of upper triangular matrices in `GL_n(R)`. -/
def borel (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | ∀ i j, j < i → g i j = 0}
  one_mem' := fun i j h => by simp [h.ne']
  mul_mem' := fun {a b} ha hb => by
    have h1 : BlockTriangular (a : Matrix (Fin n) (Fin n) R) id := fun i j h => ha i j h
    have h2 : BlockTriangular (b : Matrix (Fin n) (Fin n) R) id := fun i j h => hb i j h
    exact fun i j h => (h1.mul h2) h
  inv_mem' := fun {a} ha => by
    have h1 : BlockTriangular (a : Matrix (Fin n) (Fin n) R) id := fun i j h => ha i j h
    have := a.invertible
    intro i j h
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular h1 h

lemma mem_borel {n : ℕ} {R : Type*} [CommRing R] {g : GL (Fin n) R} :
    g ∈ borel n R ↔ ∀ i j, j < i → g i j = 0 := Iff.rfl

lemma borel_mul_diag {n : ℕ} {R : Type*} [CommRing R] (a b : borel n R) (i : Fin n) :
    (a * b : borel n R).1 i i = a.1 i i * b.1 i i := by
  change ((a.1 : Matrix (Fin n) (Fin n) R) * (b.1 : Matrix (Fin n) (Fin n) R)) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [a.2 i k h, zero_mul]
    · rw [b.2 k i h, mul_zero]
  · simp

/-- The homomorphism `B_n → R^×` sending `b` to its diagonal entry `b_ii`. -/
def diagEntry {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) : borel n R →* Rˣ where
  toFun b := ⟨b.1 i i, (b⁻¹).1 i i, by rw [← borel_mul_diag]; simp, by
    rw [← borel_mul_diag]; simp⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; exact borel_mul_diag a b i

/-- The character `b ↦ ∏ χ_i(b_ii)` of `B_n`. -/
def borelChar {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → Rˣ →* ℂˣ) : borel n R →* ℂˣ :=
  ∏ i, (χ i).comp (diagEntry i)

/-- `U^r = 1 + ϖ^r R` as a subgroup of `R^×` (so `U^0 = R^×`). -/
def U {R : Type*} [CommRing R] (ϖ : R) (r : ℕ) : Subgroup Rˣ where
  carrier := {u | ∃ x : R, (u : R) = 1 + ϖ ^ r * x}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y + ϖ ^ r * x * y, by rw [Units.val_mul, hx, hy]; ring⟩
  inv_mem' := by
    rintro a ⟨x, hx⟩
    refine ⟨-x * (a⁻¹ : Rˣ), ?_⟩
    have h : (a : R) * (a⁻¹ : Rˣ) = 1 := by simp
    linear_combination h - ((a⁻¹ : Rˣ) : R) * hx

section
variable {n : ℕ} {R : Type*} [CommRing R] {ϖ : R} {ℓ : ℕ}

lemma borelChar_apply (χ : Fin n → Rˣ →* ℂˣ) (b : borel n R) :
    borelChar χ b = ∏ i, χ i (diagEntry i b) := by simp [borelChar]

lemma mkB (M : Matrix (Fin n) (Fin n) R) (h : ∀ i j, j < i → M i j = 0)
    (hd : ∀ i, IsUnit (M i i)) : ∃ b : borel n R, (b.1 : Matrix (Fin n) (Fin n) R) = M := by
  have h1 : BlockTriangular M id := fun i j h' => h i j h'
  have : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular h1]
    exact (IsUnit.prod_univ_iff).2 hd
  exact ⟨⟨this.unit, fun i j h' => h i j h'⟩, rfl⟩

lemma exists_b (hℓ : 2 ≤ ℓ) (h0 : ϖ ^ ℓ = 0)
    (hc : ∀ x : R, x ≠ 0 → ∃ m < ℓ, ∃ u : Rˣ, x = ϖ ^ m * u)
    (g : GL (Fin n) R) (hg : g ∉ borel n R) :
    ∃ i j : Fin n, j < i ∧ ∀ c : R, ∃ b b' : borel n R, (b : GL (Fin n) R) * g = g * b' ∧
      (∀ k, b.1 k k = if k = i then 1 + ϖ ^ (ℓ - 1) * c else 1) ∧
      (∀ k, b'.1 k k = if k = j then 1 + ϖ ^ (ℓ - 1) * c else 1) := by
  classical
  have hv : ∀ x : R, ∃ m, (x = 0 ∧ m = ℓ) ∨ (m < ℓ ∧ ∃ u : Rˣ, x = ϖ ^ m * u) := by
    intro x
    by_cases hx : x = 0
    · exact ⟨ℓ, .inl ⟨hx, rfl⟩⟩
    · obtain ⟨m, h, u⟩ := hc x hx; exact ⟨m, .inr ⟨h, u⟩⟩
  choose v hv using hv
  simp only [mem_borel, not_forall] at hg
  obtain ⟨i0, j0, hij0, hne⟩ := hg
  obtain ⟨⟨i, j⟩, hmem, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1)
    (fun p => toLex (v (g p.1 p.2), n - (p.1.val - p.2.val))) ⟨(i0, j0), by simpa using hij0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem hmin
  have hmin' : ∀ a c : Fin n, c < a → v (g i j) < v (g a c) ∨
      v (g i j) = v (g a c) ∧ n - (i.val - j.val) ≤ n - (a.val - c.val) := by
    intro a c h
    have := hmin (a, c) h
    rwa [Prod.Lex.toLex_le_toLex] at this
  have hm : v (g i j) < ℓ := by
    have h1 : v (g i0 j0) < ℓ := by
      rcases hv (g i0 j0) with h | h
      · exact absurd h.1 hne
      · exact h.1
    rcases hmin' i0 j0 hij0 with h | h <;> omega
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, g i j = ϖ ^ v (g i j) * u := by
    rcases hv (g i j) with h | h
    · omega
    · exact h.2
  set m := v (g i j) with hmdef
  have kill : ∀ x : R, m < v x → ϖ ^ (ℓ - 1 - m) * x = 0 := by
    intro x hx
    rcases hv x with h | ⟨h, w, hw⟩
    · rw [h.1, mul_zero]
    · rw [hw, ← mul_assoc, ← pow_add,
        show ℓ - 1 - m + v x = ℓ + (v x - m - 1) by omega, pow_add, h0]; ring
  have nil : ∀ c, IsUnit (1 + ϖ ^ (ℓ - 1) * c) := by
    intro c
    apply IsNilpotent.isUnit_one_add
    refine ⟨2, ?_⟩
    rw [mul_pow, ← pow_mul, show (ℓ - 1) * 2 = ℓ + (ℓ - 2) by omega, pow_add, h0]; ring
  refine ⟨i, j, hmem, fun c => ?_⟩
  let t : R := ϖ ^ (ℓ - 1 - m) * ((u⁻¹ : Rˣ) : R) * c
  have ht : t * g i j = ϖ ^ (ℓ - 1) * c := by
    have h1 : ((u⁻¹ : Rˣ) : R) * u = 1 := by simp
    have h2 : ϖ ^ (ℓ - 1) = ϖ ^ (ℓ - 1 - m) * ϖ ^ m := by rw [← pow_add]; congr 1; omega
    rw [hu, h2]
    linear_combination (ϖ ^ (ℓ - 1 - m) * ϖ ^ m * c) * h1
  have hk1 : ∀ k, i < k → t * g k j = 0 := by
    intro k hk
    have : m < v (g k j) := by
      rcases hmin' k j (hmem.trans hk) with h | h
      · exact h
      · have := k.2; have : j.val < i.val := hmem; have : i.val < k.val := hk; omega
    linear_combination (((u⁻¹ : Rˣ) : R) * c) * kill _ this
  have hk2 : ∀ k, k < j → t * g i k = 0 := by
    intro k hk
    have : m < v (g i k) := by
      rcases hmin' i k (hk.trans hmem) with h | h
      · exact h
      · have := i.2; have : j.val < i.val := hmem; have : k.val < j.val := hk; omega
    linear_combination (((u⁻¹ : Rˣ) : R) * c) * kill _ this
  let N : Matrix (Fin n) (Fin n) R := (g : Matrix (Fin n) (Fin n) R) * single j i t
  let N' : Matrix (Fin n) (Fin n) R := single j i t * (g : Matrix (Fin n) (Fin n) R)
  have eN : ∀ a c, N a c = if c = i then g a j * t else 0 := by
    intro a c
    by_cases h : c = i
    · subst h; simp [N]
    · simp [N, h]
  have eN' : ∀ a c, N' a c = if a = j then t * g i c else 0 := by
    intro a c
    by_cases h : a = j
    · subst h; simp [N']
    · simp [N', h]
  have d1 : ∀ k, (1 + N) k k = if k = i then 1 + ϖ ^ (ℓ - 1) * c else 1 := by
    intro k
    rw [Matrix.add_apply, eN, one_apply_eq]
    split_ifs with h
    · rw [h, mul_comm, ht]
    · simp
  have d2 : ∀ k, (1 + N') k k = if k = j then 1 + ϖ ^ (ℓ - 1) * c else 1 := by
    intro k
    rw [Matrix.add_apply, eN', one_apply_eq]
    split_ifs with h
    · rw [h, ht]
    · simp
  obtain ⟨b, hb⟩ := mkB (1 + N) (by
    intro a c h
    rw [Matrix.add_apply, eN, one_apply_ne h.ne', zero_add]
    split_ifs with h'
    · subst h'; rw [mul_comm]; exact hk1 _ h
    · rfl) (by
    intro k; rw [d1]; split_ifs
    · exact nil c
    · exact isUnit_one)
  obtain ⟨b', hb'⟩ := mkB (1 + N') (by
    intro a c h
    rw [Matrix.add_apply, eN', one_apply_ne h.ne', zero_add]
    split_ifs with h'
    · subst h'; exact hk2 _ h
    · rfl) (by
    intro k; rw [d2]; split_ifs
    · exact nil c
    · exact isUnit_one)
  refine ⟨b, b', ?_, fun k => ?_, fun k => ?_⟩
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, hb, hb']
    simp only [N, N', add_mul, mul_add, one_mul, mul_one, Matrix.mul_assoc]
  · rw [← d1, ← hb]
  · rw [← d2, ← hb']

lemma chi_ne (χ : Fin n → Rˣ →* ℂˣ) (hℓ : 2 ≤ ℓ) (h0 : ϖ ^ ℓ = 0)
    (hc : ∀ x : R, x ≠ 0 → ∃ m < ℓ, ∃ u : Rˣ, x = ϖ ^ m * u)
    (hχ : ∀ i j, i ≠ j → (χ i).domRestrict (U ϖ (ℓ - 1)) ≠ (χ j).domRestrict (U ϖ (ℓ - 1)))
    (g : GL (Fin n) R) (hg : g ∉ borel n R) :
    ∃ b b' : borel n R, (b : GL (Fin n) R) * g = g * b' ∧ borelChar χ b ≠ borelChar χ b' := by
  obtain ⟨i, j, hij, H⟩ := exists_b hℓ h0 hc g hg
  obtain ⟨⟨u, c, hu⟩, hne⟩ := DFunLike.ne_iff.1 (hχ i j hij.ne')
  obtain ⟨b, b', e, h1, h2⟩ := H c
  refine ⟨b, b', e, ?_⟩
  have key : ∀ (b : borel n R) (i : Fin n),
      (∀ k, b.1 k k = if k = i then 1 + ϖ ^ (ℓ - 1) * c else 1) → borelChar χ b = χ i u := by
    intro b i h
    rw [borelChar_apply, Finset.prod_eq_single i]
    · congr 1; ext; change b.1 i i = _; rw [h, hu]; simp
    · intro k _ hk
      have : diagEntry k b = 1 := by ext; change b.1 k k = _; rw [h]; simp [hk]
      rw [this, map_one]
    · simp
  rw [key b i h1, key b' j h2]
  exact hne

lemma chi_eq (χ : Fin n → Rˣ →* ℂˣ) (h1 : ϖ ^ (ℓ - 1) ≠ 0)
    (i j : Fin n) (hij : i < j)
    (hχ : (χ i).domRestrict (U ϖ (ℓ - 1)) = (χ j).domRestrict (U ϖ (ℓ - 1))) :
    ∃ g : GL (Fin n) R, g ∉ borel n R ∧ ∀ b b' : borel n R, (b : GL (Fin n) R) * g = g * b' →
      borelChar χ b = borelChar χ b' := by
  classical
  set π := ϖ ^ (ℓ - 1) with hπ
  have hU : IsUnit (transvection j i π) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_transvection_of_ne _ _ hij.ne']; exact isUnit_one
  refine ⟨hU.unit, fun h => h1 ?_, ?_⟩
  · have := h j i hij
    change transvection j i π j i = 0 at this
    simpa [transvection, one_apply_ne hij.ne'] using this
  intro b b' e
  have e' : ∀ a c, b.1 a c + (if c = i then b.1 a j * π else 0)
      = b'.1 a c + (if a = j then π * b'.1 i c else 0) := by
    intro a c
    have h2 : (b.1 : Matrix (Fin n) (Fin n) R) * transvection j i π
        = transvection j i π * (b'.1 : Matrix (Fin n) (Fin n) R) := congrArg Units.val e
    have h3 := congrFun (congrFun h2 a) c
    simp only [transvection, mul_add, add_mul, mul_one, one_mul, Matrix.add_apply] at h3
    convert h3 using 2
    · by_cases h : c = i
      · subst h; simp
      · simp [h]
    · by_cases h : a = j
      · subst h; simp
      · simp [h]
  have eii := e' i i
  have ejj := e' j j
  have eij := e' i j
  have eji := e' j i
  rw [b.2 j i hij, b'.2 j i hij] at eji
  simp only [ite_true, hij.ne, hij.ne', ite_false, add_zero, zero_add] at eii ejj eij eji
  have ekk : ∀ k, k ≠ i ∧ k ≠ j → diagEntry k b = diagEntry k b' := by
    rintro k ⟨h2, h3⟩
    ext; change b.1 k k = b'.1 k k; have := e' k k; simpa [h2, h3] using this
  let w : Fin n → Rˣ := fun k => diagEntry k b' * (diagEntry k b)⁻¹
  have hw : ∀ k, diagEntry k b' = w k * diagEntry k b := fun k => by simp [w]
  have hwv : ∀ k, (w k : R) * b.1 k k = b'.1 k k := fun k =>
    (congrArg Units.val (hw k)).symm
  have hwij : w i * w j = 1 := by
    have : diagEntry i b' * diagEntry j b' = diagEntry i b * diagEntry j b := by
      ext
      change b'.1 i i * b'.1 j j = b.1 i i * b.1 j j
      linear_combination (-(b'.1 i i)) * ejj - (b.1 j j) * eii + (b'.1 i i * π) * eij
        + (b.1 i j) * eji
    simp only [w]
    rw [mul_mul_mul_comm, this, ← mul_inv, mul_inv_cancel]
  have hwU : w i ∈ U ϖ (ℓ - 1) := by
    refine ⟨b.1 i j * ((diagEntry i b)⁻¹ : Rˣ), ?_⟩
    have h2 : (b.1 i i) * (((diagEntry i b)⁻¹ : Rˣ) : R) = 1 := (diagEntry i b).mul_inv
    have h3 := hwv i
    linear_combination (((diagEntry i b)⁻¹ : Rˣ) : R) * h3 - (w i : R) * h2 + h2
      - (((diagEntry i b)⁻¹ : Rˣ) : R) * eii
  have hχw : χ i (w i) = χ j (w i) := DFunLike.congr_fun hχ ⟨w i, hwU⟩
  rw [borelChar_apply, borelChar_apply]
  have : ∀ k, χ k (diagEntry k b') = χ k (w k) * χ k (diagEntry k b) := fun k => by
    rw [hw, map_mul]
  rw [Finset.prod_congr rfl fun k _ => this k, Finset.prod_mul_distrib,
    Fintype.prod_eq_mul (f := fun k => χ k (w k)) i j hij.ne (fun k hk => by
      have : w k = 1 := by simp only [w]; rw [ekk k hk]; simp
      rw [this, map_one]), hχw, ← map_mul, hwij, map_one, one_mul]
end

section quot
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

lemma quot_facts {ϖ : O} (h : Irreducible ϖ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (Ideal.Quotient.mk (Ideal.span {ϖ ^ ℓ}) ϖ) ^ ℓ = 0 ∧
    (Ideal.Quotient.mk (Ideal.span {ϖ ^ ℓ}) ϖ) ^ (ℓ - 1) ≠ 0 ∧
    ∀ x : O ⧸ Ideal.span {ϖ ^ ℓ}, x ≠ 0 → ∃ m < ℓ, ∃ u : (O ⧸ Ideal.span {ϖ ^ ℓ})ˣ,
      x = (Ideal.Quotient.mk (Ideal.span {ϖ ^ ℓ}) ϖ) ^ m * u := by
  have h0 : (Ideal.Quotient.mk (Ideal.span {ϖ ^ ℓ}) ϖ) ^ ℓ = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  refine ⟨h0, ?_, ?_⟩
  · rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      pow_dvd_pow_iff h.ne_zero h.not_isUnit]
    omega
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy h
    refine ⟨m, ?_, Units.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ ℓ})).toMonoidHom u, ?_⟩
    · by_contra hm
      apply hx
      rw [map_mul, map_pow, ← Nat.sub_add_cancel (not_lt.1 hm), pow_add, h0]; simp
    · rw [map_mul, map_pow, mul_comm]; rfl

lemma quot_finite {ϖ : O} (h : Irreducible ϖ) (ℓ : ℕ) [Finite (IsLocalRing.ResidueField O)] :
    Finite (O ⧸ Ideal.span {ϖ ^ ℓ}) := by
  rw [← Ideal.span_singleton_pow, ← h.maximalIdeal_eq]
  have : Finite (O ⧸ IsLocalRing.maximalIdeal O) := ‹Finite (IsLocalRing.ResidueField O)›
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) ℓ
end quot

/-- The conductor `c(χ) = min {0 ≤ r ≤ ℓ : χ is trivial on U^r}` of a character of `R^×`. -/
noncomputable def conductor {R : Type*} [CommRing R] (ϖ : R) (ℓ : ℕ) (χ : Rˣ →* ℂˣ) : ℕ :=
  sInf {r | r ≤ ℓ ∧ ∀ u ∈ U ϖ r, χ u = 1}

lemma conductor_eq_iff {R : Type*} [CommRing R] {ϖ : R} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : ϖ ^ ℓ = 0)
    (χ ψ : Rˣ →* ℂˣ) : conductor ϖ ℓ (χ * ψ⁻¹) = ℓ ↔
      χ.domRestrict (U ϖ (ℓ - 1)) ≠ ψ.domRestrict (U ϖ (ℓ - 1)) := by
  have hmem : ℓ ∈ {r | r ≤ ℓ ∧ ∀ u ∈ U ϖ r, (χ * ψ⁻¹) u = 1} := by
    refine ⟨le_rfl, ?_⟩
    rintro u ⟨x, hx⟩
    have : u = 1 := by ext; rw [hx, h0]; simp
    rw [this, map_one]
  constructor
  · intro h e
    have : conductor ϖ ℓ (χ * ψ⁻¹) ≤ ℓ - 1 := Nat.sInf_le ⟨by omega, fun u hu => by
      have := DFunLike.congr_fun e ⟨u, hu⟩
      change χ u = ψ u at this
      simp [this]⟩
    omega
  · intro h
    by_contra hne
    have h1 : conductor ϖ ℓ (χ * ψ⁻¹) ≤ ℓ := Nat.sInf_le hmem
    have h2 := (Nat.sInf_mem ⟨ℓ, hmem⟩).2
    change ∀ u ∈ U ϖ (conductor ϖ ℓ (χ * ψ⁻¹)), _ at h2
    apply h
    ext ⟨u, x, hx⟩
    have := h2 u ⟨ϖ ^ (ℓ - 1 - conductor ϖ ℓ (χ * ψ⁻¹)) * x, by
      rw [hx, ← mul_assoc, ← pow_add]; congr 3; omega⟩
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one] at this
    exact congrArg Units.val this

/-- The representation `B(χ_1, …, χ_n) = Ind_{B_n}^{GL_n(R)} χ`, where `χ(b) = ∏ χ_i(b_ii)`,
using Mathlib's induced representation `Representation.ind` along the inclusion `B_n → GL_n(R)`. -/
noncomputable abbrev principalSeries {n : ℕ} {R : Type*} [CommRing R] (χ : Fin n → Rˣ →* ℂˣ) :=
  Representation.ind (borel n R).subtype (charRep (borelChar χ))

/-- The quotient ring `O_ℓ = O/ϖ^ℓ O`, where `O = 𝒪[K]` is the ring of integers of `K`. -/
noncomputable abbrev Oquot (K : Type) [Field K] [ValuativeRel K] (ϖ : 𝒪[K]) (ℓ : ℕ) : Type :=
  𝒪[K] ⧸ Ideal.span {ϖ ^ ℓ}

/-- The image of the uniformiser `ϖ` in `O_ℓ`. -/
noncomputable abbrev unif {K : Type} [Field K] [ValuativeRel K] (ϖ : 𝒪[K]) (ℓ : ℕ) : Oquot K ϖ ℓ :=
  Ideal.Quotient.mk (Ideal.span {ϖ ^ ℓ}) ϖ

/-- Conjecture 1.1 of P. Dagar, "Parabolically induced representations of GL_n(O_ℓ)",
arXiv:2610.15762. Let `K` be a non-archimedean local field with ring of integers `O` and
uniformiser `ϖ`, let `n ≥ 2`, `ℓ ≥ 2`, `O_ℓ = O/ϖ^ℓ O`, and let `χ_1, …, χ_n` be complex characters
of `O_ℓ^×`. Then `B(χ_1, …, χ_n)`, the representation of `GL_n(O_ℓ)` induced from the character
`b ↦ ∏ χ_i(b_ii)` of the upper triangular subgroup, is irreducible if and only if the restrictions
of `χ_1, …, χ_n` to `1 + ϖ^(ℓ-1) O_ℓ` are pairwise distinct; equivalently (second part), if and only
if the conductor of `χ_i χ_j⁻¹` is `ℓ` for all `i < j`. -/
def Statement : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : 𝒪[K]), Irreducible ϖ → ∀ n ℓ : ℕ, 2 ≤ n → 2 ≤ ℓ →
    ∀ χ : Fin n → (Oquot K ϖ ℓ)ˣ →* ℂˣ,
      ((principalSeries χ).IsIrreducible ↔
        ∀ i j, i ≠ j → (χ i).domRestrict (U (unif ϖ ℓ) (ℓ - 1)) ≠
          (χ j).domRestrict (U (unif ϖ ℓ) (ℓ - 1))) ∧
      ((principalSeries χ).IsIrreducible ↔
        ∀ i j, i < j → conductor (unif ϖ ℓ) ℓ (χ i * (χ j)⁻¹) = ℓ)

theorem solution : Statement := by
  intro K _ _ _ _ ϖ hϖ n ℓ _ hℓ χ
  obtain ⟨h0, h1, hc⟩ := quot_facts hϖ hℓ
  have : Finite (Oquot K ϖ ℓ) := quot_finite hϖ ℓ
  have main : (principalSeries χ).IsIrreducible ↔
        ∀ i j, i ≠ j → (χ i).domRestrict (U (unif ϖ ℓ) (ℓ - 1)) ≠
          (χ j).domRestrict (U (unif ϖ ℓ) (ℓ - 1)) := by
    rw [ind_iff]
    constructor
    · intro hirr i j hij e
      rcases lt_or_gt_of_ne hij with h | h
      · obtain ⟨g, hg, H⟩ := chi_eq χ h1 i j h e
        exact not_irr _ _ g hg H hirr
      · obtain ⟨g, hg, H⟩ := chi_eq χ h1 j i h e.symm
        exact not_irr _ _ g hg H hirr
    · intro h
      exact irr_of _ _ fun g hg => chi_ne χ hℓ h0 hc h g hg
  refine ⟨main, main.trans ?_⟩
  simp only [conductor_eq_iff hℓ h0]
  refine ⟨fun h i j hij => h i j hij.ne, fun h i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h i j h'
  · exact (h j i h').symm

end Swarm
