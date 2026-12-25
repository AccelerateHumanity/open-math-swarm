import Mathlib

namespace Swarm

open scoped InnerProductSpace LinearPMap ComplexConjugate ENNReal
open Filter Topology

noncomputable section

section Defs
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A conjugation on a complex Hilbert space: an antilinear map `C` with `C² = I` and
`⟨C f, C g⟩ = ⟨g, f⟩` for all `f, g`. -/
def IsConjugation (C : H →ₗ⋆[ℂ] H) : Prop :=
  (∀ f, C (C f) = f) ∧ ∀ f g, ⟪C f, C g⟫_ℂ = ⟪g, f⟫_ℂ

/-- The operator `C T C`, on its natural domain `{x | C x ∈ D(T)}`. -/
def conjBy (C : H →ₗ⋆[ℂ] H) (T : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain :=
    { carrier := {x | C x ∈ T.domain}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *; exact T.domain.add_mem ha hb
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, LinearMap.map_smulₛₗ] at *
        exact T.domain.smul_mem _ hx }
  toFun :=
    { toFun := fun x => C (T ⟨C x.1, x.2⟩)
      map_add' := fun x y => by
        rw [← map_add, ← LinearPMap.map_add]; congr 3; simp
      map_smul' := fun c x => by
        have : (⟨C (c • x).1, (c • x).2⟩ : T.domain) = (conj c) • (⟨C x.1, x.2⟩ : T.domain) := by
          ext; simp
        rw [this, LinearPMap.map_smul, LinearMap.map_smulₛₗ]; simp }

/-- The square `T²` of an unbounded operator, on its natural domain
`D(T²) = {x ∈ D(T) | T x ∈ D(T)}`. -/
def sq (T : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain :=
    { carrier := {x | ∃ h : x ∈ T.domain, T ⟨x, h⟩ ∈ T.domain}
      zero_mem' := ⟨T.domain.zero_mem, by
        have : (⟨0, T.domain.zero_mem⟩ : T.domain) = 0 := rfl
        rw [this, LinearPMap.map_zero]; exact T.domain.zero_mem⟩
      add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨T.domain.add_mem ha hb, by
        have : (⟨a + b, T.domain.add_mem ha hb⟩ : T.domain) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, LinearPMap.map_add]; exact T.domain.add_mem ha' hb'⟩
      smul_mem' := fun c x ⟨hx, hx'⟩ => ⟨T.domain.smul_mem c hx, by
        have : (⟨c • x, T.domain.smul_mem c hx⟩ : T.domain) = c • ⟨x, hx⟩ := rfl
        rw [this, LinearPMap.map_smul]; exact T.domain.smul_mem _ hx'⟩ }
  toFun :=
    { toFun := fun x => T ⟨T ⟨x.1, x.2.1⟩, x.2.2⟩
      map_add' := fun x y => by
        rw [← LinearPMap.map_add]; congr 1; ext
        simp only [Submodule.coe_add]; rw [← LinearPMap.map_add]; rfl
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [← LinearPMap.map_smul]; congr 1; ext
        simp only [Submodule.coe_smul]; rw [← LinearPMap.map_smul]; rfl }

variable [CompleteSpace H]

/-- `T` is complex selfadjoint: it is densely defined and `T = C T* C` for some conjugation `C`
(`T†` is Mathlib's Hilbert space adjoint of a partially defined operator). -/
def IsComplexSelfadjoint (T : H →ₗ.[ℂ] H) : Prop :=
  Dense (T.domain : Set H) ∧ ∃ C : H →ₗ⋆[ℂ] H, IsConjugation C ∧ T = conjBy C (T†)

end Defs

/-- Problem 7 of Benhida and Budzyński, "On complex symmetric weighted shifts", arXiv:2411.17664,
in its stronger (selfadjoint) form, answered affirmatively: on some nonzero complex separable
Hilbert space there is a complex selfadjoint operator `T` with `D(T²) = {0}`. -/
def Problem7 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    TopologicalSpace.SeparableSpace H ∧ Nontrivial H ∧
    ∃ T : H →ₗ.[ℂ] H, IsComplexSelfadjoint T ∧ (sq T).domain = ⊥

/-- Problem 5 of the same paper, answered affirmatively: on some nonzero complex separable Hilbert
space there is a complex selfadjoint operator `T` such that `T²` is closed and is not complex
selfadjoint. We moreover ask that `T²` be densely defined, so that the failure is not caused by
the domain of `T²` being too small for an adjoint to exist. -/
def Problem5 : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    TopologicalSpace.SeparableSpace H ∧ Nontrivial H ∧
    ∃ T : H →ₗ.[ℂ] H, IsComplexSelfadjoint T ∧ (sq T).IsClosed ∧
      Dense ((sq T).domain : Set H) ∧ ¬ IsComplexSelfadjoint (sq T)

/-- Problems 7 and 5 of arXiv:2411.17664 (Benhida, Budzyński) both have a positive answer. -/
def Statement : Prop := Problem7 ∧ Problem5

/-! ### Abstract part -/

section Abs
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma mem_graph_sq (T : H →ₗ.[ℂ] H) (x z : H) :
    (x, z) ∈ (sq T).graph ↔ ∃ y, (x, y) ∈ T.graph ∧ (y, z) ∈ T.graph := by
  constructor
  · intro h
    rw [LinearPMap.mem_graph_iff] at h
    obtain ⟨u, hu, hz⟩ := h
    simp only at hu hz
    subst hu
    refine ⟨T ⟨u.1, u.2.1⟩, T.mem_graph ⟨u.1, u.2.1⟩, ?_⟩
    rw [← hz]
    exact T.mem_graph ⟨T ⟨u.1, u.2.1⟩, u.2.2⟩
  · rintro ⟨y, h1, h2⟩
    rw [LinearPMap.mem_graph_iff] at h1 h2 ⊢
    obtain ⟨u, hu, hy⟩ := h1
    obtain ⟨v, hv, hz⟩ := h2
    simp only at hu hy hv hz
    subst hu; subst hy
    have hm : T ⟨u.1, u.2⟩ ∈ T.domain := by
      have := v.2; rw [hv] at this; exact this
    refine ⟨⟨u.1, u.2, hm⟩, rfl, ?_⟩
    rw [← hz]
    change T ⟨T ⟨u.1, u.2⟩, hm⟩ = T v
    congr 1; ext; exact hv.symm

variable [CompleteSpace H]

lemma csa_of (C : H →ₗ⋆[ℂ] H) (hC : IsConjugation C) (T : H →ₗ.[ℂ] H)
    (hG : ∀ a b, (a, b) ∈ T.graph ↔ ∀ x t, (x, t) ∈ T.graph → ⟪C a, t⟫_ℂ = ⟪C b, x⟫_ℂ) :
    IsComplexSelfadjoint T := by
  have hd : Dense (T.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro a ha
    rw [Submodule.mem_orthogonal'] at ha
    have : ((0 : H), C a) ∈ T.graph := by
      rw [hG]
      intro x t hx
      rw [hC.1, ha x (LinearPMap.mem_domain_of_mem_graph hx)]; simp
    have h0 := T.graph_fst_eq_zero_snd this rfl
    rw [← hC.1 a, h0, map_zero]
  refine ⟨hd, C, hC, ?_⟩
  apply LinearPMap.eq_of_eq_graph
  ext ⟨a, b⟩
  rw [hG]
  constructor
  · intro h
    have key : ∀ x : T.domain, ⟪C b, (x : H)⟫_ℂ = ⟪C a, T x⟫_ℂ :=
      fun x => (h _ _ (T.mem_graph x)).symm
    have hm : C a ∈ T†.domain := LinearPMap.mem_adjoint_domain_of_exists _ ⟨C b, key⟩
    have hv : T† ⟨C a, hm⟩ = C b := LinearPMap.adjoint_apply_eq hd _ key
    rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨a, hm⟩, rfl, ?_⟩
    change C (T† ⟨C a, hm⟩) = b
    rw [hv, hC.1]
  · intro h x t hx
    rw [LinearPMap.mem_graph_iff] at h hx
    obtain ⟨u, hu, hb⟩ := h
    obtain ⟨v, hv, ht⟩ := hx
    simp only at hu hb hv ht
    subst hu; subst hv; subst ht; subst hb
    change ⟪C u.1, T v⟫_ℂ = ⟪C (C (T† ⟨C u.1, u.2⟩)), v⟫_ℂ
    rw [hC.1]
    exact (LinearPMap.adjoint_isFormalAdjoint hd ⟨C u.1, u.2⟩ v).symm

/-- If `S` is injective but its range is not dense, `S` is not complex selfadjoint. -/
lemma not_csa_of (S : H →ₗ.[ℂ] H) (hinj : ∀ a, (a, 0) ∈ S.graph → a = 0)
    (δ : H) (hδ : δ ≠ 0) (h : ∀ x t, (x, t) ∈ S.graph → ⟪δ, t⟫_ℂ = 0) :
    ¬ IsComplexSelfadjoint S := by
  rintro ⟨hd, C, hC, hS⟩
  have key : ∀ x : S.domain, ⟪(0 : H), (x : H)⟫_ℂ = ⟪δ, S x⟫_ℂ :=
    fun x => by rw [h _ _ (S.mem_graph x)]; simp
  have hm : δ ∈ S†.domain := LinearPMap.mem_adjoint_domain_of_exists _ ⟨0, key⟩
  have hv : S† ⟨δ, hm⟩ = 0 := LinearPMap.adjoint_apply_eq hd _ key
  have : (C δ, (0 : H)) ∈ S.graph := by
    rw [hS, LinearPMap.mem_graph_iff]
    have hm' : C (C δ) ∈ S†.domain := by rw [hC.1]; exact hm
    refine ⟨⟨C δ, hm'⟩, rfl, ?_⟩
    change C (S† ⟨C (C δ), hm'⟩) = 0
    have : (⟨C (C δ), hm'⟩ : S†.domain) = ⟨δ, hm⟩ := by ext; exact hC.1 δ
    rw [this, hv, map_zero]
  have h0 := hinj _ this
  apply hδ
  rw [← hC.1 δ, h0, map_zero]

end Abs

/-! ### The four-block operator -/

/-- The sequence space `ℓ²(ℕ)`. -/
abbrev K : Type := lp (fun _ : ℕ => ℂ) 2
/-- `ℓ²(ℕ)⁴`. -/
abbrev H4 : Type := PiLp 2 (fun _ : Fin 4 => K)

/-- Bounded, real and symmetric operators on `ℓ²(ℕ)`. -/
structure RS (X : K →L[ℂ] K) : Prop where
  sym : ∀ x y, ⟪X x, y⟫_ℂ = ⟪x, X y⟫_ℂ
  real : ∀ x, X (star x) = star (X x)

lemma inner_star_star (x y : K) : ⟪star x, star y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext i
  simp [mul_comm]

/-- The conjugation `(a₀,a₁,a₂,a₃) ↦ (ā₂,ā₃,ā₀,ā₁)`. -/
def C4 : H4 →ₗ⋆[ℂ] H4 where
  toFun a := WithLp.toLp 2 ![star (a 2), star (a 3), star (a 0), star (a 1)]
  map_add' a b := by
    ext i : 1; fin_cases i <;> simp
  map_smul' c a := by
    ext i : 1; fin_cases i <;> simp [star_smul]

@[simp] lemma C4_0 (a : H4) : C4 a 0 = star (a 2) := rfl
@[simp] lemma C4_1 (a : H4) : C4 a 1 = star (a 3) := rfl
@[simp] lemma C4_2 (a : H4) : C4 a 2 = star (a 0) := rfl
@[simp] lemma C4_3 (a : H4) : C4 a 3 = star (a 1) := rfl

lemma ext4 {a b : H4} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3) :
    a = b := by
  ext i : 1; fin_cases i <;> assumption

lemma inner4 (a b : H4) : ⟪a, b⟫_ℂ =
    ⟪a 0, b 0⟫_ℂ + ⟪a 1, b 1⟫_ℂ + ⟪a 2, b 2⟫_ℂ + ⟪a 3, b 3⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]

lemma C4_conj : IsConjugation C4 := by
  refine ⟨fun f => ext4 (by simp) (by simp) (by simp) (by simp), fun f g => ?_⟩
  rw [inner4, inner4]
  simp only [C4_0, C4_1, C4_2, C4_3, inner_star_star]
  ring

/-- The graph `{(a,b) : a₂ = D b₀, b₁ = D a₃, b₂ = A a₀ + B b₃, a₁ = -B a₀ + E b₃}`. -/
def G (A B D E : K →L[ℂ] K) : Submodule ℂ (H4 × H4) where
  carrier := {p | p.1 2 = D (p.2 0) ∧ p.2 1 = D (p.1 3) ∧ p.2 2 = A (p.1 0) + B (p.2 3) ∧
    p.1 1 = -B (p.1 0) + E (p.2 3)}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h4, k1, k2, k3, k4] <;> abel
  smul_mem' := by
    rintro c p ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h4]

/-- The operator with graph `G`. -/
def T4 (A B D E : K →L[ℂ] K) : H4 →ₗ.[ℂ] H4 := (G A B D E).toLinearPMap

/-- Build a vector of `ℓ²(ℕ)⁴`. -/
def mk (a b c d : K) : H4 := WithLp.toLp 2 ![a, b, c, d]
@[simp] lemma mk0 (a b c d : K) : mk a b c d 0 = a := rfl
@[simp] lemma mk1 (a b c d : K) : mk a b c d 1 = b := rfl
@[simp] lemma mk2 (a b c d : K) : mk a b c d 2 = c := rfl
@[simp] lemma mk3 (a b c d : K) : mk a b c d 3 = d := rfl

section four
variable {A B D E : K →L[ℂ] K}

lemma T4_graph (hD : ∀ x, D x = 0 → x = 0) (hE : ∀ x, E x = 0 → x = 0) (a b : H4) :
    (a, b) ∈ (T4 A B D E).graph ↔ a 2 = D (b 0) ∧ b 1 = D (a 3) ∧ b 2 = A (a 0) + B (b 3) ∧
    a 1 = -B (a 0) + E (b 3) := by
  rw [T4, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩ h0
    simp only at h0 h1 h2 h3 h4
    subst h0
    simp only [PiLp.zero_apply, map_zero, neg_zero, zero_add] at h1 h2 h3 h4
    have e3 := hE _ h4.symm
    refine ext4 (hD _ h1.symm) h2 ?_ e3
    rw [h3, e3]; simp

lemma T4_csa (hA : RS A) (hB : RS B) (hDs : RS D) (hEs : RS E)
    (hD : ∀ x, D x = 0 → x = 0) (hE : ∀ x, E x = 0 → x = 0) :
    IsComplexSelfadjoint (T4 A B D E) := by
  apply csa_of C4 C4_conj
  intro a b
  constructor
  · intro h x t hx
    rw [T4_graph hD hE] at h hx
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨k1, k2, k3, k4⟩ := hx
    rw [inner4, inner4]
    simp only [C4_0, C4_1, C4_2, C4_3, h1, h2, h3, h4, k1, k2, k3, k4, star_add, star_neg,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      ← hA.real, ← hB.real, ← hDs.real, ← hEs.real, hA.sym, hB.sym, hDs.sym, hEs.sym]
    ring
  · intro h
    rw [T4_graph hD hE]
    have h' : ∀ p q r s : K, ⟪C4 a, mk p (D q) (A r + B s) s⟫_ℂ =
        ⟪C4 b, mk r (-B r + E s) (D p) q⟫_ℂ := fun p q r s =>
      h _ _ ((T4_graph hD hE _ _).2 ⟨rfl, rfl, rfl, rfl⟩)
    simp only [inner4, C4_0, C4_1, C4_2, C4_3, mk0, mk1, mk2, mk3] at h'
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply star_injective
      refine ext_inner_right ℂ fun p => ?_
      have := h' p 0 0 0
      simp at this
      rw [this, ← hDs.real, hDs.sym]
    · apply star_injective
      refine ext_inner_right ℂ fun q => ?_
      have := h' 0 q 0 0
      simp at this
      rw [← this, ← hDs.real, hDs.sym]
    · apply star_injective
      refine ext_inner_right ℂ fun r => ?_
      have := h' 0 0 r 0
      simp at this
      rw [star_add, inner_add_left, ← hA.real, ← hB.real, hA.sym, hB.sym, this]
      ring
    · apply star_injective
      refine ext_inner_right ℂ fun s => ?_
      have := h' 0 0 0 s
      simp at this
      rw [star_add, star_neg, inner_add_left, inner_neg_left, ← hB.real, ← hEs.real, hB.sym,
        hEs.sym, ← this]
      ring

/-- First example: the domain of the square is trivial. -/
lemma T4_sq_bot (hD : ∀ x, D x = 0 → x = 0) (hE : ∀ x, E x = 0 → x = 0)
    (h1 : ∀ x y z, A x + B y = D z → x = 0 ∧ y = 0)
    (h2 : ∀ x y z, -B x + E y = D z → x = 0 ∧ y = 0) :
    (sq (T4 A B D E)).domain = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro a ha
  rw [LinearPMap.mem_domain_iff] at ha
  obtain ⟨c, hc⟩ := ha
  rw [mem_graph_sq] at hc
  obtain ⟨b, hab, hbc⟩ := hc
  rw [T4_graph hD hE] at hab hbc
  obtain ⟨p1, p2, p3, p4⟩ := hab
  obtain ⟨q1, q2, q3, q4⟩ := hbc
  obtain ⟨a0, b3⟩ := h1 (a 0) (b 3) (c 0) (by rw [← p3, q1])
  obtain ⟨b0, c3⟩ := h2 (b 0) (c 3) (a 3) (by rw [← q4, p2])
  have a3 : a 3 = 0 := hD _ (by rw [← p2, q4, b0, c3]; simp)
  refine ext4 a0 ?_ ?_ a3
  · rw [p4, a0, b3]; simp
  · rw [p1, b0]; simp

/-- Second example. -/
lemma T4_second (hD : ∀ x, D x = 0 → x = 0) (hB0 : ∀ x, B x = 0 → x = 0)
    (hDs : RS D)
    (hbd : ∀ y z, B y = D z → ‖y‖ ≤ 2 * ‖z‖)
    (e : ℕ → K) (he : ∀ x : K, (∀ k, ⟪x, e k⟫_ℂ = 0) → x = 0)
    (heB : ∀ k, ∃ z, B (e k) = D z)
    (δ : K) (hδ0 : δ ≠ 0) (hδ : ∀ y z, B y = D z → ⟪δ, z⟫_ℂ = 0) :
    (sq (T4 (B ∘L B) B D D)).IsClosed ∧
    Dense ((sq (T4 (B ∘L B) B D D)).domain : Set H4) ∧
    ¬ IsComplexSelfadjoint (sq (T4 (B ∘L B) B D D)) := by
  have hgr : ∀ a c : H4, (a, c) ∈ (sq (T4 (B ∘L B) B D D)).graph ↔ ∃ b0 b3 : K,
      a 2 = D b0 ∧ a 1 = -B (a 0) + D b3 ∧ B (B (a 0) + b3) = D (c 0) ∧ c 1 = D b3 ∧
      c 2 = B (B b0) + B (c 3) ∧ B b0 = D (c 3 - a 3) := by
    intro a c
    rw [mem_graph_sq]
    simp only [T4_graph hD hD]
    constructor
    · rintro ⟨b, ⟨p1, p2, p3, p4⟩, q1, q2, q3, q4⟩
      refine ⟨b 0, b 3, p1, p4, ?_, q2, q3, ?_⟩
      · rw [map_add, ← q1, p3]; rfl
      · rw [map_sub, ← p2, q4]; abel
    · rintro ⟨b0, b3, h1, h2, h3, h4, h5, h6⟩
      refine ⟨mk b0 (D (a 3)) (D (c 0)) b3, ⟨h1, rfl, ?_, h2⟩, rfl, h4, h5, ?_⟩
      · simp only [mk2, mk3]; rw [← h3, map_add]; rfl
      · simp only [mk1, mk0]; rw [h6, map_sub]; abel
  refine ⟨?_, ?_, ?_⟩
  · unfold LinearPMap.IsClosed
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu hlim
    have hu' := fun n => (hgr (u n).1 (u n).2).1 (hu n)
    choose b0 b3 h1 h2 h3 h4 h5 h6 using hu'
    have la : ∀ i, Tendsto (fun n => (u n).1 i) atTop (𝓝 (p.1 i)) := fun i =>
      ((PiLp.continuous_apply 2 _ i).tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
    have lc : ∀ i, Tendsto (fun n => (u n).2 i) atTop (𝓝 (p.2 i)) := fun i =>
      ((PiLp.continuous_apply 2 _ i).tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
    have conv : ∀ y z : ℕ → K, (∀ n, B (y n) = D (z n)) → (∃ l, Tendsto z atTop (𝓝 l)) →
        ∃ l, Tendsto y atTop (𝓝 l) := by
      intro y z hyz ⟨l, hl⟩
      apply cauchySeq_tendsto_of_complete
      have hc := hl.cauchySeq
      rw [Metric.cauchySeq_iff] at hc ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hc (ε / 2) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have := hbd (y m - y n) (z m - z n) (by rw [map_sub, map_sub, hyz, hyz])
      have h2 := hN m hm n hn
      rw [dist_eq_norm] at h2 ⊢
      linarith
    obtain ⟨l0, hl0⟩ := conv b0 (fun n => (u n).2 3 - (u n).1 3) h6 ⟨_, (lc 3).sub (la 3)⟩
    obtain ⟨m3, hm3⟩ := conv (fun n => B ((u n).1 0) + b3 n) (fun n => (u n).2 0) h3 ⟨_, lc 0⟩
    have cl : ∀ (X : K →L[ℂ] K) {f : ℕ → K} {l : K}, Tendsto f atTop (𝓝 l) →
        Tendsto (fun n => X (f n)) atTop (𝓝 (X l)) := fun X _ _ h => (X.continuous.tendsto _).comp h
    have hl3 : Tendsto b3 atTop (𝓝 (m3 - B (p.1 0))) := by
      have := hm3.sub (cl B (la 0))
      simpa using this
    refine (hgr p.1 p.2).2 ⟨l0, m3 - B (p.1 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact tendsto_nhds_unique (la 2) (by simpa only [h1] using cl D hl0)
    · exact tendsto_nhds_unique (la 1)
        (by simpa only [h2] using (cl B (la 0)).neg.add (cl D hl3))
    · exact tendsto_nhds_unique (cl B ((cl B (la 0)).add hl3)) (by simpa only [h3] using cl D (lc 0))
    · exact tendsto_nhds_unique (lc 1) (by simpa only [h4] using cl D hl3)
    · exact tendsto_nhds_unique (lc 2)
        (by simpa only [h5] using (cl B (cl B hl0)).add (cl B (lc 3)))
    · exact tendsto_nhds_unique (cl B hl0)
        (by simpa only [h6] using cl D ((lc 3).sub (la 3)))
  · rw [Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal'] at hv
    have hv' : ∀ (b0 b3 x y : K), (∃ z, B b0 = D z) → (∃ z, B (B x + b3) = D z) →
        ⟪v, mk x (-B x + D b3) (D b0) y⟫_ℂ = 0 := by
      rintro b0 b3 x y ⟨z, hz⟩ ⟨w, hw⟩
      apply hv
      rw [LinearPMap.mem_domain_iff]
      refine ⟨mk w (D b3) (B (B b0) + B (z + y)) (z + y), (hgr _ _).2 ⟨b0, b3, rfl, rfl, hw, rfl,
        rfl, ?_⟩⟩
      simp [hz]
    simp only [inner4, mk0, mk1, mk2, mk3] at hv'
    have v1 : v 1 = 0 := by
      apply hD; apply he; intro k
      have := hv' 0 (e k) 0 0 ⟨0, by simp⟩ (by simpa using heB k)
      simp at this
      rw [hDs.sym, this]
    have v2 : v 2 = 0 := by
      apply hD; apply he; intro k
      have := hv' (e k) 0 0 0 (heB k) ⟨0, by simp⟩
      simp at this
      rw [hDs.sym, this]
    have v3 : v 3 = 0 := by
      have := hv' 0 0 0 (v 3) ⟨0, by simp⟩ ⟨0, by simp⟩
      simpa using this
    have v0 : v 0 = 0 := by
      have := hv' 0 (-B (v 0)) (v 0) 0 ⟨0, by simp⟩ ⟨0, by simp⟩
      simpa [v1] using this
    exact ext4 v0 v1 v2 v3
  · apply not_csa_of _ _ (mk δ 0 0 0)
    · intro h
      apply hδ0
      have := congrArg (fun w : H4 => w 0) h
      simpa using this
    · intro x t hx
      obtain ⟨b0, b3, h1, h2, h3, -⟩ := (hgr _ _).1 hx
      rw [inner4]
      simp [hδ _ _ h3]
    · intro a ha
      obtain ⟨b0, b3, h1, h2, h3, h4, h5, h6⟩ := (hgr _ _).1 ha
      simp only [PiLp.zero_apply, map_zero, zero_sub, add_zero] at h3 h4 h5 h6
      have e3 := hD _ h4.symm
      have e0 := hB0 _ (hB0 _ h5.symm)
      rw [e3, add_zero] at h3
      have a0 := hB0 _ (hB0 _ h3)
      rw [e0, map_zero] at h6
      have a3 := neg_eq_zero.1 (hD _ h6.symm)
      refine ext4 a0 ?_ ?_ a3
      · rw [h2, a0, e3]; simp
      · rw [h1, e0]; simp

end four
end
end Swarm
