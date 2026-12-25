import Mathlib

namespace Swarm

open CoxeterSystem

section Definitions

variable {B : Type*} (M : CoxeterMatrix B)

/-- The standard symmetric bilinear form of the geometric representation on the real vector space with
basis the simple roots `α_i`: `(α_i, α_j) = -cos (π / m_ij)`. For `m_ij = ∞` (written `0` in Mathlib)
this is `-cos 0 = -1`, as usual, because `π / 0 = 0` in Lean. -/
noncomputable def form : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ
    (fun i => Finsupp.linearCombination ℝ (fun j => -Real.cos (Real.pi / (M i j : ℝ))))

/-- The simple root `α_i`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ := Finsupp.single i 1

variable {M} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- `ρ` is the geometric representation of the Coxeter system `cs`: the simple reflection `s_i` acts
by `v ↦ v - 2 (α_i, v) α_i`. (There is exactly one such `ρ`.) -/
def IsGeometricRep (ρ : W →* Module.End ℝ (B →₀ ℝ)) : Prop :=
  ∀ i v, ρ (cs.simple i) v = v - (2 * form M (simpleRoot i) v) • simpleRoot i

/-- The set `Φ⁺` of positive roots: vectors `w α_i` with nonnegative coordinates. -/
def posRoots (ρ : W →* Module.End ℝ (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {β | (∃ w i, β = ρ w (simpleRoot i)) ∧ 0 ≤ β}

/-- `t` is the reflection `s_β` in the root `β`: `β = w α_i` and `t = w s_i w⁻¹` for some `w`, `i`. -/
def IsReflectionIn (ρ : W →* Module.End ℝ (B →₀ ℝ)) (t : W) (β : B →₀ ℝ) : Prop :=
  ∃ w i, β = ρ w (simpleRoot i) ∧ t = w * cs.simple i * w⁻¹

/-- A set `C` of positive roots is 2-closed if `a α + b β ∈ C` whenever `α, β ∈ C`, `a, b ≥ 0` are
real and `a α + b β` is a positive root. -/
def IsTwoClosed (ρ : W →* Module.End ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) : Prop :=
  C ⊆ posRoots ρ ∧ ∀ α ∈ C, ∀ β ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a • α + b • β ∈ posRoots ρ → a • α + b • β ∈ C

/-- The 2-closure of a set of positive roots: the intersection of all 2-closed sets containing it. -/
def twoClosure (ρ : W →* Module.End ℝ (B →₀ ℝ)) (A : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  ⋂₀ {C | IsTwoClosed ρ C ∧ A ⊆ C}

/-- The 2-closure of a set `A` of reflections, transported along the bijection `β ↦ s_β` from the
positive roots to the reflections. -/
def twoClosureRefl (ρ : W →* Module.End ℝ (B →₀ ℝ)) (A : Set W) : Set W :=
  {t | ∃ β ∈ twoClosure ρ {α | α ∈ posRoots ρ ∧ ∃ a ∈ A, IsReflectionIn cs ρ a α},
    IsReflectionIn cs ρ t β}

/-- The Bruhat preclosure of a set `A` of reflections: the reflections `t = t_1 t_2 ⋯ t_m` with all
`t_r ∈ A` and `ℓ(t_1 ⋯ t_r) < ℓ(t_1 ⋯ t_{r+1})` for `0 ≤ r ≤ m - 1`. -/
def bruhatPreclosure (A : Set W) : Set W :=
  {t | cs.IsReflection t ∧ ∃ l : List W, (∀ x ∈ l, x ∈ A) ∧ t = l.prod ∧
    ∀ r < l.length, cs.length (l.take r).prod < cs.length (l.take (r + 1)).prod}

end Definitions

/-- Conjecture 4.1 of M. Y. Lim, *On inversion sets of joins in weak Bruhat order*, arXiv:2609.25395:
for every Coxeter system `(W, S)` and every set `A` of reflections, the Bruhat preclosure of `A` is
contained in the 2-closure of `A`. -/
def Statement : Prop :=
  ∀ (B : Type) (M : CoxeterMatrix B) (W : Type) [Group W] (cs : CoxeterSystem M W)
    (ρ : W →* Module.End ℝ (B →₀ ℝ)), IsGeometricRep cs ρ →
    ∀ A : Set W, A ⊆ {t | cs.IsReflection t} → bruhatPreclosure cs A ⊆ twoClosureRefl cs ρ A

/-! ### The group: `m_01 = m_02 = 3`, `m_12 = ∞` -/

/-- The Coxeter matrix with `m_01 = m_02 = 3` and `m_12 = ∞`. -/
def M3 : CoxeterMatrix (Fin 3) where
  M := !![1, 3, 3; 3, 1, 0; 3, 0, 1]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal := by decide
  off_diagonal := by decide

lemma form_eq (u v : Fin 3 →₀ ℝ) : form M3 u v =
    u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - (u 0 * v 1 + u 1 * v 0) / 2 - (u 0 * v 2 + u 2 * v 0) / 2
      - (u 1 * v 2 + u 2 * v 1) := by
  have h3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  simp only [form, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.smul_apply,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum_fintype _ _ (fun i => zero_smul ℝ _), Fin.sum_univ_three]
  simp [M3, h3]
  ring

/-- The simple reflection on real vectors. -/
noncomputable def sig (i : Fin 3) : Module.End ℝ (Fin 3 →₀ ℝ) :=
  LinearMap.id - (2 : ℝ) • (form M3 (simpleRoot i)).smulRight (simpleRoot i)

lemma sig_apply (i : Fin 3) (v : Fin 3 →₀ ℝ) :
    sig i v = v - (2 * form M3 (simpleRoot i) v) • simpleRoot i := by
  simp [sig, smul_smul]

lemma sig0 (v : Fin 3 →₀ ℝ) : (sig 0 v) 0 = -v 0 + v 1 + v 2 ∧ (sig 0 v) 1 = v 1 ∧ (sig 0 v) 2 = v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sig_apply, form_eq, simpleRoot] <;> ring

lemma sig1 (v : Fin 3 →₀ ℝ) :
    (sig 1 v) 0 = v 0 ∧ (sig 1 v) 1 = v 0 - v 1 + 2 * v 2 ∧ (sig 1 v) 2 = v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sig_apply, form_eq, simpleRoot] <;> ring

lemma sig2 (v : Fin 3 →₀ ℝ) :
    (sig 2 v) 0 = v 0 ∧ (sig 2 v) 1 = v 1 ∧ (sig 2 v) 2 = v 0 + 2 * v 1 - v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sig_apply, form_eq, simpleRoot] <;> ring

lemma ext3 {u v : Fin 3 →₀ ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

lemma sig_lift : M3.IsLiftable sig := by
  intro i j
  fin_cases i <;> fin_cases j <;> refine LinearMap.ext fun v => ext3 ?_ ?_ ?_ <;>
    simp [M3, pow_succ, sig0, sig1, sig2] <;> ring

/-- The Coxeter system. -/
noncomputable abbrev cs3 : CoxeterSystem M3 M3.Group := M3.toCoxeterSystem

/-- Its geometric representation. -/
noncomputable def rho : M3.Group →* Module.End ℝ (Fin 3 →₀ ℝ) := cs3.lift ⟨sig, sig_lift⟩

lemma rho_simple (i : Fin 3) : rho (cs3.simple i) = sig i := cs3.lift_apply_simple sig_lift i

lemma rho_geom : IsGeometricRep cs3 rho := fun i v => by rw [rho_simple, sig_apply]

/-! ### Roots have integer coordinates -/

/-- Integer vectors inside the real space. -/
noncomputable def toV (z : ℤ × ℤ × ℤ) : Fin 3 →₀ ℝ :=
  Finsupp.single 0 (z.1 : ℝ) + Finsupp.single 1 (z.2.1 : ℝ) + Finsupp.single 2 (z.2.2 : ℝ)

@[simp] lemma toV0 (z) : toV z 0 = z.1 := by simp [toV]
@[simp] lemma toV1 (z) : toV z 1 = z.2.1 := by simp [toV]
@[simp] lemma toV2 (z) : toV z 2 = z.2.2 := by simp [toV]

lemma toV_inj {y z : ℤ × ℤ × ℤ} (h : toV y = toV z) : y = z := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  simp only [toV0, toV1, toV2, Int.cast_inj] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- The simple reflections on integer vectors. -/
def sigZ (i : Fin 3) (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match i with
  | 0 => (-z.1 + z.2.1 + z.2.2, z.2.1, z.2.2)
  | 1 => (z.1, z.1 - z.2.1 + 2 * z.2.2, z.2.2)
  | 2 => (z.1, z.2.1, z.1 + 2 * z.2.1 - z.2.2)

/-- The simple roots as integer vectors. -/
def eZ (i : Fin 3) : ℤ × ℤ × ℤ :=
  match i with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

lemma sig_toV (i : Fin 3) (z) : sig i (toV z) = toV (sigZ i z) := by
  fin_cases i <;> apply ext3 <;> simp [sig0, sig1, sig2, sigZ]

lemma simpleRoot_eq (i : Fin 3) : simpleRoot i = toV (eZ i) := by
  fin_cases i <;> apply ext3 <;> simp [simpleRoot, eZ]

/-- Action of a word. -/
def act (ω : List (Fin 3)) (z : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := ω.foldr sigZ z

lemma rho_word (ω : List (Fin 3)) (z) : rho (cs3.wordProd ω) (toV z) = toV (act ω z) := by
  induction ω with
  | nil => simp [act]
  | cons i ω ih => rw [cs3.wordProd_cons, map_mul, Module.End.mul_apply, ih, rho_simple, sig_toV]; rfl

/-- The quadratic form. -/
def qZ (z : ℤ × ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 - z.1 * z.2.1 - z.1 * z.2.2 - 2 * z.2.1 * z.2.2

lemma qZ_sig (i z) : qZ (sigZ i z) = qZ z := by
  fin_cases i <;> simp only [qZ, sigZ] <;> ring

lemma root_int (w : M3.Group) (i : Fin 3) : ∃ z, rho w (simpleRoot i) = toV z ∧ qZ z = 1 := by
  obtain ⟨ω, rfl⟩ := cs3.wordProd_surjective w
  refine ⟨act ω (eZ i), by rw [simpleRoot_eq, rho_word], ?_⟩
  induction ω with
  | nil => fin_cases i <;> rfl
  | cons j ω ih => exact (qZ_sig j _).trans ih

/-! ### Reflections determine positive roots -/

lemma form_sig (i : Fin 3) (u v) : form M3 (sig i u) (sig i v) = form M3 u v := by
  fin_cases i <;> simp only [form_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sig0, sig1, sig2] <;> ring

lemma form_rho (w : M3.Group) (u v) : form M3 (rho w u) (rho w v) = form M3 u v := by
  obtain ⟨ω, rfl⟩ := cs3.wordProd_surjective w
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [cs3.wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, rho_simple, form_sig, ih]

lemma refl_formula {t : M3.Group} {β} (h : IsReflectionIn cs3 rho t β) (v) :
    rho t v = v - (2 * form M3 β v) • β := by
  obtain ⟨w, i, rfl, rfl⟩ := h
  have hw : ∀ x, rho w (rho w⁻¹ x) = x := fun x => by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, rho_simple, sig_apply, map_sub,
    map_smul, hw]
  congr 3
  rw [← form_rho w, hw]

lemma form_self {t : M3.Group} {β} (h : IsReflectionIn cs3 rho t β) : form M3 β β = 1 := by
  obtain ⟨w, i, rfl, rfl⟩ := h
  rw [form_rho]
  fin_cases i <;> simp [form_eq, simpleRoot]

lemma root_unique {t : M3.Group} {β γ} (hβ : IsReflectionIn cs3 rho t β)
    (hγ : IsReflectionIn cs3 rho t γ) (pβ : 0 ≤ β) (pγ : 0 ≤ γ) : β = γ := by
  have h1 := refl_formula hβ β
  rw [refl_formula hγ β, form_self hβ] at h1
  set c := form M3 γ β with hc
  have h2 : β = c • γ := by
    ext i
    have := DFunLike.congr_fun h1 i
    simp at this ⊢
    linarith
  have h3 : c * c = 1 := by
    have := form_self hβ
    rw [h2] at this
    simpa [form_self hγ] using this
  rcases mul_self_eq_one_iff.1 h3 with h | h
  · rw [h2, h, one_smul]
  · exfalso
    have h4 : ∀ i, β i = 0 := fun i => by
      have a := pβ i
      have b := pγ i
      have := DFunLike.congr_fun h2 i
      simp [h] at this a b
      linarith
    have := form_self hβ
    rw [form_eq, h4, h4, h4] at this
    norm_num at this

/-! ### A cocycle detecting inversions -/

open Classical in
/-- The action of `s_i` on pairs (element, parity). -/
noncomputable def fl (i : Fin 3) : Function.End (M3.Group × ZMod 2) := fun p =>
  (cs3.simple i * p.1 * cs3.simple i, p.2 + if p.1 = cs3.simple i then 1 else 0)

lemma zmod_two_add (x e : ZMod 2) : e + x + x = e := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma conj_iff {a b t : M3.Group} (ha : a * a = 1) : a * t * a = b ↔ t = a * b * a := by
  constructor
  · rintro rfl
    simp only [mul_assoc, ha, mul_one]; simp only [← mul_assoc, ha, one_mul]
  · rintro rfl
    simp only [mul_assoc, ha, mul_one]; simp only [← mul_assoc, ha, one_mul]

lemma fl_sq (i : Fin 3) : fl i * fl i = 1 := by
  funext p
  obtain ⟨t, e⟩ := p
  have ha := cs3.simple_mul_simple_self i
  have h : cs3.simple i * t * cs3.simple i = cs3.simple i ↔ t = cs3.simple i := by
    rw [conj_iff ha, ha, one_mul]
  change (cs3.simple i * (cs3.simple i * t * cs3.simple i) * cs3.simple i, _) = (t, e)
  refine Prod.ext ?_ ?_
  · exact ((conj_iff ha).2 rfl)
  · change e + (if t = _ then 1 else 0) + (if cs3.simple i * t * cs3.simple i = _ then 1 else 0) = e
    simp only [h]
    exact zmod_two_add _ _

lemma fl_braid (i j : Fin 3) (h : M3 i j = 3) : (fl i * fl j) ^ 3 = 1 := by
  funext p
  obtain ⟨t, e⟩ := p
  have ha := cs3.simple_mul_simple_self i
  have hb := cs3.simple_mul_simple_self j
  have hab := cs3.simple_mul_simple_pow i j
  rw [h] at hab
  set a := cs3.simple i with hadef
  set b := cs3.simple j with hbdef
  have br : a * b * a = b * a * b := by
    have h1 : (a * b * a) * (b * a * b) = 1 := by rw [← hab]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have h2 : (b * a * b) * (b * a * b) = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc b b, hb, one_mul, ← mul_assoc a a, ha, one_mul, hb]
    exact mul_right_cancel (h1.trans h2.symm)
  -- the successive conjugates
  have c3 : a * (b * t * b) * a = b ↔ t = a := by
    rw [conj_iff ha, conj_iff hb, br]
    constructor
    · rintro rfl; simp only [mul_assoc, hb, mul_one]; rw [← mul_assoc, hb, one_mul]
    · rintro rfl; simp only [mul_assoc, hb, mul_one]; rw [← mul_assoc, hb, one_mul]
  have c2 : b * t * b = a ↔ t = b * a * b := conj_iff hb
  have swap : b * (a * (b * t * b) * a) * b = a * (b * (a * t * a) * b) * a := by
    calc _ = (b * a * b) * t * (b * a * b) := by simp only [mul_assoc]
      _ = (a * b * a) * t * (a * b * a) := by rw [br]
      _ = _ := by simp only [mul_assoc]
  have c4 : b * (a * (b * t * b) * a) * b = a ↔ t = b := by
    rw [swap, conj_iff ha, ha, one_mul, conj_iff hb, conj_iff ha, ← br]
    constructor
    · rintro rfl; simp only [mul_assoc, ha, mul_one]; rw [← mul_assoc, ha, one_mul]
    · rintro rfl; simp only [mul_assoc, ha, mul_one]; rw [← mul_assoc, ha, one_mul]
  have e5 : a * (b * (a * (b * t * b) * a) * b) * a = b * (a * t * a) * b := by
    rw [swap]; exact (conj_iff ha).2 rfl
  have c5 : a * (b * (a * (b * t * b) * a) * b) * a = b ↔ t = b * a * b := by
    rw [e5, conj_iff hb, hb, one_mul, conj_iff ha, br]
  have e6 : b * (a * (b * (a * (b * t * b) * a) * b) * a) * b = a * t * a := by
    rw [e5]; exact (conj_iff hb).2 rfl
  have c6 : b * (a * (b * (a * (b * t * b) * a) * b) * a) * b = a ↔ t = a := by
    rw [e6, conj_iff ha, ha, one_mul]
  have e7 : a * (b * (a * (b * (a * (b * t * b) * a) * b) * a) * b) * a = t := by
    rw [e6]; exact (conj_iff ha).2 rfl
  have key : ((fl i * fl j) ^ 3 : Function.End _) (t, e) =
      (a * (b * (a * (b * (a * (b * t * b) * a) * b) * a) * b) * a,
        e + (if t = b then 1 else 0) + (if b * t * b = a then 1 else 0)
          + (if a * (b * t * b) * a = b then 1 else 0)
          + (if b * (a * (b * t * b) * a) * b = a then 1 else 0)
          + (if a * (b * (a * (b * t * b) * a) * b) * a = b then 1 else 0)
          + (if b * (a * (b * (a * (b * t * b) * a) * b) * a) * b = a then 1 else 0)) := rfl
  rw [key, e7]
  simp only [c2, c3, c4, c5, c6]
  refine Prod.ext rfl ?_
  change _ = e
  generalize (if t = b then (1 : ZMod 2) else 0) = x
  generalize (if t = b * a * b then (1 : ZMod 2) else 0) = y
  generalize (if t = a then (1 : ZMod 2) else 0) = z
  revert x y z e
  decide

lemma fl_lift : M3.IsLiftable fl := by
  intro i j
  by_cases hij : i = j
  · subst hij; rw [M3.diagonal, pow_one]; exact fl_sq i
  by_cases h : M3 i j = 3
  · rw [h]; exact fl_braid i j h
  · have : M3 i j = 0 := by revert i j; decide
    rw [this, pow_zero]

/-- The cocycle as an action of the group. -/
noncomputable def phi : M3.Group →* Function.End (M3.Group × ZMod 2) := cs3.lift ⟨fl, fl_lift⟩

open Classical in
lemma phi_word (ω : List (Fin 3)) (t : M3.Group) (e : ZMod 2) :
    phi (cs3.wordProd ω) (t, e) =
      (cs3.wordProd ω * t * (cs3.wordProd ω)⁻¹, e + ((cs3.rightInvSeq ω).count t : ZMod 2)) := by
  induction ω with
  | nil => simp; rfl
  | cons i ω ih =>
    have hs : phi (cs3.simple i) = fl i := cs3.lift_apply_simple fl_lift i
    rw [cs3.wordProd_cons, map_mul, hs]
    change fl i (phi (cs3.wordProd ω) (t, e)) = _
    rw [ih]
    refine Prod.ext ?_ ?_
    · simp [fl, mul_assoc]
    · simp only [fl, rightInvSeq, List.count_cons, Nat.cast_add, add_assoc]
      congr 2
      have : (cs3.wordProd ω * t * (cs3.wordProd ω)⁻¹ = cs3.simple i) ↔
          (cs3.wordProd ω)⁻¹ * cs3.simple i * cs3.wordProd ω = t := by
        constructor
        · intro h; rw [← h]; group
        · intro h; rw [← h]; group
      by_cases hh : (cs3.wordProd ω)⁻¹ * cs3.simple i * cs3.wordProd ω = t
      · simp [this.2 hh, hh]
      · simp [hh, this]

open Classical in
lemma length_lt_of_nodup {ω : List (Fin 3)} (hn : (cs3.rightInvSeq ω).Nodup) {t : M3.Group}
    (ht : t ∈ cs3.rightInvSeq ω) : cs3.length (cs3.wordProd ω * t) < cs3.length (cs3.wordProd ω) := by
  obtain ⟨ω', hr, he⟩ := cs3.exists_isReduced (cs3.wordProd ω)
  have h1 := phi_word ω t 0
  rw [he, phi_word ω' t 0, List.count_eq_one_of_mem hn ht] at h1
  have h2 := congrArg Prod.snd h1
  simp only [zero_add, Nat.cast_one] at h2
  have h3 : t ∈ cs3.rightInvSeq ω' := by
    by_contra hc
    rw [List.count_eq_zero_of_not_mem hc] at h2
    exact absurd h2 (by decide)
  have := (cs3.isRightInversion_of_mem_rightInvSeq hr h3).2
  rwa [he]

/-- Words for the right inversion sequence. -/
def risW : List (Fin 3) → List (List (Fin 3))
  | [] => []
  | i :: ω => (ω.reverse ++ i :: ω) :: risW ω

lemma risW_map (ω) : (risW ω).map cs3.wordProd = cs3.rightInvSeq ω := by
  induction ω with
  | nil => rfl
  | cons i ω ih =>
    simp only [risW, List.map_cons, ih, rightInvSeq, cs3.wordProd_append, cs3.wordProd_cons,
      cs3.wordProd_reverse, mul_assoc]

/-- The images of the three simple roots. -/
def act3 (ω : List (Fin 3)) := (act ω (1, 0, 0), act ω (0, 1, 0), act ω (0, 0, 1))

lemma nodup_ris {ω : List (Fin 3)} (h : ((risW ω).map act3).Nodup) : (cs3.rightInvSeq ω).Nodup := by
  rw [← risW_map]
  refine List.Nodup.map_on ?_ (List.Nodup.of_map _ h)
  intro x hx y hy hxy
  refine List.inj_on_of_nodup_map h hx hy ?_
  have : ∀ z, act x z = act y z := fun z => toV_inj (by rw [← rho_word, ← rho_word, hxy])
  simp [act3, this]

lemma up {ω τ : List (Fin 3)} {x : M3.Group} (h : ((risW ω).map act3).Nodup) (hτ : τ ∈ risW ω)
    (hx : x * cs3.wordProd τ = cs3.wordProd ω) :
    cs3.length x < cs3.length (x * cs3.wordProd τ) := by
  have hm : cs3.wordProd τ ∈ cs3.rightInvSeq ω := by
    rw [← risW_map]; exact List.mem_map_of_mem hτ
  have := length_lt_of_nodup (nodup_ris h) hm
  have h2 := (cs3.isReflection_of_mem_rightInvSeq ω hm).mul_self
  rwa [← hx, mul_assoc, h2, mul_one] at this

/-! ### The counterexample -/

/-- The five words (half-words and middle letters) of the reflections in `A`. -/
def half : Fin 5 → List (Fin 3) × Fin 3
  | 0 => ([], 0)
  | 1 => ([0], 2)
  | 2 => ([0, 2], 1)
  | 3 => ([0, 2, 1, 0, 2, 1], 2)
  | 4 => ([0, 2, 1, 0, 2, 1, 2], 0)

/-- The corresponding roots. -/
def rt : Fin 5 → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | 1 => (1, 0, 1)
  | 2 => (3, 1, 2)
  | 3 => (24, 9, 20)
  | 4 => (45, 17, 36)

/-- The word of the reflection. -/
def tw (p : List (Fin 3) × Fin 3) : List (Fin 3) := p.1 ++ p.2 :: p.1.reverse

/-- The reflection with a given palindromic word. -/
noncomputable def tt (p : List (Fin 3) × Fin 3) : M3.Group := cs3.wordProd (tw p)

lemma tt_refl (p) : IsReflectionIn cs3 rho (tt p) (toV (act p.1 (eZ p.2))) :=
  ⟨cs3.wordProd p.1, p.2, by rw [simpleRoot_eq, rho_word], by
    simp only [tt, tw, cs3.wordProd_append, cs3.wordProd_cons, cs3.wordProd_reverse, mul_assoc]⟩

lemma act_half (k : Fin 5) : act (half k).1 (eZ (half k).2) = rt k := by
  revert k; decide

lemma tt_isRefl (p) : cs3.IsReflection (tt p) := by
  obtain ⟨w, i, -, h⟩ := tt_refl p
  exact ⟨w, i, h⟩

lemma toV_nonneg {z : ℤ × ℤ × ℤ} (h0 : 0 ≤ z.1) (h1 : 0 ≤ z.2.1) (h2 : 0 ≤ z.2.2) : 0 ≤ toV z := by
  intro i; fin_cases i <;> simp <;> assumption

/-- The five roots. -/
def C5 : Set (Fin 3 →₀ ℝ) := {v | ∃ k, v = toV (rt k)}

lemma rt_pos (k : Fin 5) : toV (rt k) ∈ posRoots rho := by
  refine ⟨⟨cs3.wordProd (half k).1, (half k).2, by rw [simpleRoot_eq, rho_word, act_half]⟩, ?_⟩
  apply toV_nonneg <;> revert k <;> decide

/-- The reflections in the five roots. -/
def A5 : Set M3.Group := {t | ∃ k, t = tt (half k)}

/-- Twice the inner product. -/
def bZ (y z : ℤ × ℤ × ℤ) : ℤ := 2 * y.1 * z.1 + 2 * y.2.1 * z.2.1 + 2 * y.2.2 * z.2.2
  - (y.1 * z.2.1 + y.2.1 * z.1) - (y.1 * z.2.2 + y.2.2 * z.1) - 2 * (y.2.1 * z.2.2 + y.2.2 * z.2.1)

/-- `g a` and `g b` are integers for `g = 1` or `2`, which leaves only the trivial combinations. -/
lemma small {k : ℝ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 + b ^ 2 + k * (a * b) = 1) (hz : ∃ p : ℤ, a = p) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  obtain ⟨p, rfl⟩ := hz
  have hab := mul_nonneg ha hb
  have hp0 : 0 ≤ p := by exact_mod_cast ha
  have hp1 : (p : ℝ) ≤ 1 := by nlinarith
  have hp1' : p ≤ 1 := by exact_mod_cast hp1
  interval_cases p
  · right; simp at h ⊢; exact h.resolve_right (by linarith)
  · left; simp at h ⊢; nlinarith

end Swarm
