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

/-! ### Matrix operators on `ℓ²(ℕ)` -/

/-- A real symmetric matrix with entries bounded by `2^{-i} 2^{-j}`. -/
structure Mat where
  /-- the entries -/
  m : ℕ → ℕ → ℝ
  bd : ∀ i j, |m i j| ≤ (1/2)^i * (1/2)^j
  symm : ∀ i j, m i j = m j i

lemma coord_le (x : K) (i : ℕ) : ‖x i‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x i

lemma geo2 : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := hasSum_geometric_two

lemma ent_bd (M : Mat) (x : K) (i j : ℕ) :
    ‖(M.m i j : ℂ) * x j‖ ≤ (1/2)^i * ‖x‖ * (1/2)^j := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ ((1/2)^i * (1/2)^j) * ‖x‖ :=
        mul_le_mul (M.bd i j) (coord_le x j) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma ent_sum (M : Mat) (x : K) (i : ℕ) : Summable fun j => (M.m i j : ℂ) * x j :=
  Summable.of_norm_bounded (geo2.summable.mul_left _) (ent_bd M x i)

lemma row_bd (M : Mat) (x : K) (i : ℕ) :
    ‖∑' j, (M.m i j : ℂ) * x j‖ ≤ (1/2)^i * ‖x‖ * 2 :=
  tsum_of_norm_bounded (geo2.mul_left _) (ent_bd M x i)

lemma norm_sq_K (x : K) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by simp) x
  simpa using this

lemma geo4 : HasSum (fun j : ℕ => (1/4 : ℝ)^j) (4/3) := by
  have := hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

lemma memK {f : ℕ → ℂ} {c : ℝ} (h : ∀ i, ‖f i‖ ≤ (1/2)^i * c) : Memℓp f 2 := by
  apply memℓp_gen
  have : Summable fun i : ℕ => (1/4 : ℝ)^i * c^2 := geo4.summable.mul_right _
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) this
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  calc ‖f i‖ ^ (2:ℝ≥0∞).toReal = ‖f i‖^2 := by simp
    _ ≤ _ := h2
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num

lemma norm_le_K {x : K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖x i‖ ≤ (1/2)^i * c) :
    ‖x‖ ≤ 3/2 * c := by
  have h1 : ‖x‖^2 ≤ 4/3 * c^2 := by
    refine hasSum_le (fun i => ?_) (norm_sq_K x) (geo4.mul_right (c^2))
    calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
  nlinarith [norm_nonneg x]

/-- The bounded operator with matrix `M`. -/
def op (M : Mat) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => ∑' j, (M.m i j : ℂ) * x j,
        memK (c := ‖x‖ * 2) fun i => by rw [← mul_assoc]; exact row_bd M x i⟩
      map_add' := fun x y => by
        ext i
        change ∑' j, (M.m i j : ℂ) * (x j + y j) = ∑' j, (M.m i j : ℂ) * x j + ∑' j, (M.m i j : ℂ) * y j
        rw [← (ent_sum M x i).tsum_add (ent_sum M y i)]
        simp only [mul_add]
      map_smul' := fun c x => by
        ext i
        change ∑' j, (M.m i j : ℂ) * (c * x j) = c * ∑' j, (M.m i j : ℂ) * x j
        rw [← tsum_mul_left]
        congr 1; ext j; ring } 3 (fun x => by
      have := norm_le_K (x := (⟨fun i => ∑' j, (M.m i j : ℂ) * x j,
        memK (c := ‖x‖ * 2) fun i => by rw [← mul_assoc]; exact row_bd M x i⟩ : K))
        (c := ‖x‖ * 2) (by positivity) (fun i => by rw [← mul_assoc]; exact row_bd M x i)
      refine this.trans (le_of_eq (by ring)))

lemma op_apply (M : Mat) (x : K) (i : ℕ) : op M x i = ∑' j, (M.m i j : ℂ) * x j := rfl

lemma op_rs (M : Mat) : RS (op M) := by
  constructor
  · intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    have e1 : ∀ i, ⟪op M x i, y i⟫_ℂ = ∑' j, (M.m i j : ℂ) * conj (x j) * y i := by
      intro i
      rw [op_apply, RCLike.inner_apply, Complex.conj_tsum, mul_comm, ← tsum_mul_right]
      simp
    have e2 : ∀ j, ⟪x j, op M y j⟫_ℂ = ∑' i, (M.m i j : ℂ) * conj (x j) * y i := by
      intro j
      rw [op_apply, RCLike.inner_apply, ← tsum_mul_right]
      congr 1; ext i; rw [M.symm j i]; ring
    simp only [e1, e2]
    apply Summable.tsum_comm
    have hs : Summable fun p : ℕ × ℕ => ((1/2 : ℝ)^p.1 * (1/2)^p.2) * (‖x‖ * ‖y‖) :=
      (geo2.summable.mul_of_nonneg geo2.summable (fun _ => by positivity)
        (fun _ => by positivity)).mul_right _
    refine Summable.of_norm_bounded hs ?_
    rintro ⟨i, j⟩
    simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      RCLike.norm_conj, mul_assoc]
    rw [← mul_assoc ((1/2:ℝ)^i)]
    rw [M.symm j i]
    exact mul_le_mul (M.bd i j) (mul_le_mul (coord_le x i) (coord_le y j) (norm_nonneg _)
      (norm_nonneg _)) (by positivity) (by positivity)
  · intro x
    ext i
    rw [lp.star_apply, op_apply, op_apply]
    change _ = conj _
    rw [Complex.conj_tsum]
    simp

lemma tendK (x : K) : Tendsto (fun i => x i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (norm_sq_K x).summable.tendsto_atTop_zero
  have := (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

/-- The diagonal matrix `diag(q^i)`, for `0 ≤ q ≤ 1/4`. -/
def dg (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1/4) : Mat where
  m i j := if i = j then q^i else 0
  bd i j := by
    split_ifs with h
    · subst h
      rw [abs_of_nonneg (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ h0 (by linarith) i
    · simp
  symm i j := by
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma dg_apply (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1/4) (x : K) (i : ℕ) :
    op (dg q h0 h1) x i = (q : ℂ)^i * x i := by
  rw [op_apply, tsum_eq_single i]
  · simp [dg]
  · intro j hj
    simp [dg, Ne.symm hj]

lemma dg_inj (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1/4) (x : K) (h : op (dg q h0.le h1) x = 0) :
    x = 0 := by
  ext i
  have := congrArg (fun w : K => w i) h
  simp only [dg_apply] at this
  have hq : (q : ℂ)^i ≠ 0 := pow_ne_zero _ (by exact_mod_cast h0.ne')
  simpa [hq] using this

/-! ### First example: a tree -/

open Classical in
/-- Weighted edge from `j` to its children `pair j (2m+t) + 1` of type `t`. -/
def Lt (t i j : ℕ) : ℝ := if ∃ m, i = Nat.pair j (2*m+t) + 1 then (1/4)^i else 0

lemma Lt_zero {t i j : ℕ} (h : i ≤ j) : Lt t i j = 0 := by
  rw [Lt, ite_eq_right]
  rintro ⟨m, rfl⟩
  have := Nat.left_le_pair j (2*m+t)
  omega

lemma Lt_nonneg (t i j : ℕ) : 0 ≤ Lt t i j := by unfold Lt; split_ifs <;> positivity
lemma Lt_le (t i j : ℕ) : Lt t i j ≤ (1/4)^i := by
  unfold Lt; split_ifs; exacts [le_rfl, by positivity]

lemma Lt_bd {t i j : ℕ} (h : j < i) : |Lt t i j| ≤ (1/2)^i * (1/2)^j := by
  rw [abs_of_nonneg (Lt_nonneg _ _ _)]
  refine (Lt_le t i j).trans ?_
  have : (1/4 : ℝ)^i = (1/2)^i * (1/2)^i := by rw [← mul_pow]; norm_num
  rw [this]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le) (by positivity)

/-- The symmetric adjacency matrix of the edges of type `t`. -/
def tr (t : ℕ) : Mat where
  m i j := Lt t i j + Lt t j i
  bd i j := by
    rcases lt_trichotomy i j with h | h | h
    · rw [Lt_zero h.le, zero_add, mul_comm]; exact Lt_bd h
    · rw [Lt_zero h.le, Lt_zero h.ge]; simp
    · rw [Lt_zero h.le (i := j), add_zero]; exact Lt_bd h
  symm i j := add_comm _ _

lemma tail_sum (w : ℕ) (S : ℝ) (hS : 0 ≤ S) :
    ∃ s ≤ (1/4)^w * S, HasSum (fun j : ℕ => if w < j then (1/4 : ℝ)^j * S else 0) s := by
  refine ⟨(1/4)^(w+1) * S * (4/3), ?_, ?_⟩
  · rw [pow_succ]
    have : 0 ≤ (1/4 : ℝ)^w * S := by positivity
    linarith
  · rw [← hasSum_nat_add_iff' (w+1)]
    have h0 : ∑ i ∈ Finset.range (w+1), (if w < i then (1/4 : ℝ)^i * S else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [ite_eq_right (by omega)]
    rw [h0, sub_zero]
    refine (geo4.mul_left ((1/4)^(w+1) * S)).congr_fun ?_
    intro n
    rw [ite_eq_left (by omega), pow_add]; ring

lemma row_est (M : Mat) (x : K) (w v : ℕ) (a : ℂ) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ j, ‖(M.m w j : ℂ) * x j - (if j = v then a else 0)‖ ≤
      if w < j then (1/4 : ℝ)^j * S else 0) :
    ‖op M x w - a‖ ≤ (1/4)^w * S := by
  obtain ⟨s, hs, hsum⟩ := tail_sum w S hS
  have h1 : HasSum (fun j => (M.m w j : ℂ) * x j - (if j = v then a else 0)) (op M x w - a) :=
    (ent_sum M x w).hasSum.sub (hasSum_ite_eq v a)
  rw [← h1.tsum_eq]
  exact (tsum_of_norm_bounded hsum h).trans hs

lemma row_same (t : ℕ) (x : K) (v m : ℕ) (S : ℝ) (hS : 0 ≤ S)
    (hx : ∀ j, Nat.pair v (2*m+t) + 1 < j → ‖x j‖ ≤ S) :
    ‖op (tr t) x (Nat.pair v (2*m+t) + 1) - (1/4)^(Nat.pair v (2*m+t) + 1) * x v‖ ≤
      (1/4)^(Nat.pair v (2*m+t) + 1) * S := by
  have hv := Nat.left_le_pair v (2*m+t)
  set w := Nat.pair v (2*m+t) + 1 with hw
  apply row_est (v := v) _ _ _ _ _ hS
  intro j
  change ‖((Lt t w j + Lt t j w : ℝ) : ℂ) * x j - _‖ ≤ _
  by_cases hj : w < j
  · rw [ite_eq_left hj, ite_eq_right (by omega), Lt_zero hj.le, zero_add, sub_zero, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Lt_nonneg _ _ _)]
    exact mul_le_mul (Lt_le _ _ _) (hx j hj) (norm_nonneg _) (by positivity)
  · rw [ite_eq_right hj, Lt_zero (i := j) (by omega), add_zero]
    by_cases hjv : j = v
    · subst hjv
      have : Lt t w j = (1/4)^w := by rw [Lt, ite_eq_left ⟨m, hw⟩]
      rw [this]; simp
    · have : Lt t w j = 0 := by
        rw [Lt, ite_eq_right]
        rintro ⟨m', hm'⟩
        have h2 : Nat.pair v (2*m+t) = Nat.pair j (2*m'+t) := by omega
        exact hjv (Nat.pair_eq_pair.1 h2).1.symm
      rw [this, ite_eq_right hjv]; simp

lemma row_other (t t' : ℕ) (ht : t < 2) (ht' : t' < 2) (hne : t ≠ t') (x : K) (v m : ℕ)
    (S : ℝ) (hS : 0 ≤ S) (hx : ∀ j, Nat.pair v (2*m+t) + 1 < j → ‖x j‖ ≤ S) :
    ‖op (tr t') x (Nat.pair v (2*m+t) + 1)‖ ≤ (1/4)^(Nat.pair v (2*m+t) + 1) * S := by
  set w := Nat.pair v (2*m+t) + 1 with hw
  have := row_est (tr t') x w v 0 S hS ?_
  · simpa using this
  intro j
  change ‖((Lt t' w j + Lt t' j w : ℝ) : ℂ) * x j - _‖ ≤ _
  rw [ite_self, sub_zero]
  by_cases hj : w < j
  · rw [ite_eq_left hj, Lt_zero hj.le, zero_add, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Lt_nonneg _ _ _)]
    exact mul_le_mul (Lt_le _ _ _) (hx j hj) (norm_nonneg _) (by positivity)
  · rw [ite_eq_right hj, Lt_zero (i := j) (by omega), add_zero]
    have : Lt t' w j = 0 := by
      rw [Lt, ite_eq_right]
      rintro ⟨m', hm'⟩
      have h2 : Nat.pair v (2*m+t) = Nat.pair j (2*m'+t') := by omega
      have := (Nat.pair_eq_pair.1 h2).2
      omega
    rw [this]; simp

/-- `diag(4^{-i})`. -/
def D1 : K →L[ℂ] K := op (dg (1/4) (by norm_num) le_rfl)

lemma tree_aux (t t' : ℕ) (ht : t < 2) (ht' : t' < 2) (hne : t ≠ t') (x y z : K)
    (h : op (tr t) x + op (tr t') y = D1 z) : x = 0 := by
  ext v
  change x v = 0
  rw [← norm_le_zero_iff]
  apply le_of_forall_pos_le_add
  intro ε hε
  have ev : ∀ u : K, ∀ᶠ j in atTop, ‖u j‖ ≤ ε/3 := fun u => by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 (tendK u)).eventually (gt_mem_nhds
      (show (0:ℝ) < ε/3 by positivity))
    exact this.mono fun _ h => h.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev x).and ((ev y).and (ev z)))
  have hw : N ≤ Nat.pair v (2*N+t) + 1 := by
    have := Nat.right_le_pair v (2*N+t); omega
  have e1 := row_same t x v N (ε/3) (by positivity) (fun j hj => (hN j (by omega)).1)
  have e2 := row_other t t' ht ht' hne y v N (ε/3) (by positivity)
    (fun j hj => (hN j (by omega)).2.1)
  have e3 := (hN _ hw).2.2
  generalize Nat.pair v (2*N+t) + 1 = w at *
  have hh : op (tr t) x w + op (tr t') y w = (1/4)^w * z w := by
    have := congrArg (fun u : K => u w) h
    simp only [D1, dg_apply, lp.coeFn_add, Pi.add_apply] at this
    rw [this]; norm_num
  have hp : (0:ℝ) < (1/4)^w := by positivity
  have hn : ‖((1/4 : ℂ))^w‖ = (1/4 : ℝ)^w := by rw [norm_pow]; norm_num
  have e4 : (1/4 : ℂ)^w * x v = (1/4)^w * z w - op (tr t') y w -
      (op (tr t) x w - (1/4)^w * x v) := by rw [← hh]; ring
  have e5 : (1/4 : ℝ)^w * ‖x v‖ ≤ (1/4)^w * (ε/3) + (1/4)^w * (ε/3) + (1/4)^w * (ε/3) := by
    calc (1/4 : ℝ)^w * ‖x v‖ = ‖(1/4 : ℂ)^w * x v‖ := by rw [norm_mul, hn]
      _ ≤ ‖(1/4 : ℂ)^w * z w‖ + ‖op (tr t') y w‖ + ‖op (tr t) x w - (1/4)^w * x v‖ := by
        have a0 := congrArg norm e4
        have a1 := norm_sub_le ((1/4 : ℂ)^w * z w - op (tr t') y w)
          (op (tr t) x w - (1/4)^w * x v)
        have a2 := norm_sub_le ((1/4 : ℂ)^w * z w) (op (tr t') y w)
        linarith
      _ ≤ _ := by
        refine add_le_add (add_le_add ?_ e2) e1
        rw [norm_mul, hn]; exact mul_le_mul_of_nonneg_left e3 hp.le
  have : (1/4 : ℝ)^w * ‖x v‖ ≤ (1/4)^w * ε := by linarith
  rw [zero_add]
  exact le_of_mul_le_mul_left this hp

lemma tree_indep (x y z : K) (h : op (tr 0) x + op (tr 1) y = D1 z) : x = 0 ∧ y = 0 :=
  ⟨tree_aux 0 1 (by norm_num) (by norm_num) (by norm_num) x y z h,
    tree_aux 1 0 (by norm_num) (by norm_num) (by norm_num) y x z (by rw [add_comm]; exact h)⟩

/-! ### Second example: a path Laplacian -/

/-- The edge weights `4^{-k}/8`. -/
def bw (k : ℕ) : ℝ := (1/4)^k / 8

/-- The weighted Laplacian of the half-line. -/
def lap : Mat where
  m i j := if i = j then bw i + (if i = 0 then 0 else bw (i-1)) else
    if j = i + 1 then -bw i else if i = j + 1 then -bw j else 0
  bd i j := by
    have hq : ∀ k, (1/4 : ℝ)^k = (1/2)^k * (1/2)^k := fun k => by rw [← mul_pow]; norm_num
    have hp : ∀ k, (0:ℝ) < (1/2)^k := fun k => by positivity
    have hpp := fun k => mul_pos (hp k) (hp k)
    split_ifs with h1 h2 h3 h4
    · subst h1; subst h2; norm_num [bw]
    · subst h1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, bw]
      rw [abs_of_nonneg (by positivity), hq, hq]
      simp only [pow_succ]
      nlinarith [hpp k]
    · subst h3
      rw [abs_neg, bw, abs_of_nonneg (by positivity), hq, pow_succ]
      nlinarith [hpp i]
    · subst h4
      rw [abs_neg, bw, abs_of_nonneg (by positivity), hq, pow_succ]
      nlinarith [hpp j]
    · simp
  symm i j := by
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases h1 : j = i + 1
      · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : i = j + 1
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

lemma lap_zero (y : K) : op lap y 0 = bw 0 * (y 0 - y 1) := by
  rw [op_apply, tsum_eq_sum (s := {0, 1})]
  · simp [lap]; ring
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have : lap.m 0 j = 0 := by
      simp only [lap]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; simp

lemma lap_succ (y : K) (k : ℕ) : op lap y (k+1) =
    bw (k+1) * (y (k+1) - y (k+2)) - bw k * (y k - y (k+1)) := by
  rw [op_apply, tsum_eq_sum (s := {k, k+1, k+2})]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have h1 : lap.m (k+1) k = -bw k := by
      have a1 : ¬ k + 1 = k := by omega
      have a2 : ¬ k = k + 1 + 1 := by omega
      simp only [lap, a1, a2, ite_false, ite_true]
    have h2 : lap.m (k+1) (k+1) = bw (k+1) + bw k := by simp [lap]
    have h3 : lap.m (k+1) (k+2) = -bw (k+1) := by
      have a1 : ¬ k + 1 = k + 2 := by omega
      have a2 : k + 2 = k + 1 + 1 := by omega
      simp only [lap, a1, a2, ite_false, ite_true]
    rw [h1, h2, h3]; push_cast; ring
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have : lap.m (k+1) j = 0 := by
      simp only [lap]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; simp

/-- `diag(16^{-i})`. -/
def D2 : K →L[ℂ] K := op (dg (1/16) (by norm_num) (by norm_num))

lemma D2_apply (z : K) (i : ℕ) : D2 z i = (1/16 : ℂ)^i * z i := by
  rw [D2, dg_apply]; norm_num

lemma flux (y z : K) (h : op lap y = D2 z) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), (1/16 : ℂ)^i * z i = bw k * (y k - y (k+1)) := by
  have hc : ∀ i, (1/16 : ℂ)^i * z i = op lap y i := fun i => by rw [h, D2_apply]
  induction k with
  | zero => rw [zero_add, Finset.sum_range_one, hc, lap_zero]
  | succ k ih => rw [Finset.sum_range_succ, ih, hc, lap_succ]; ring

lemma flux_tend (y : K) : Tendsto (fun k => (bw k : ℂ) * (y k - y (k+1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => y k - y (k+1)) atTop (𝓝 0) := by
    simpa using (tendK y).sub ((tendK y).comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun k => (bw k : ℂ)) atTop (𝓝 0) := by
    have : Tendsto bw atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4:ℝ)) (by norm_num)
        (by norm_num)).div_const 8
      rw [zero_div] at this; exact this
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
  simpa using h2.mul h1

lemma lap_bd (y z : K) (h : op lap y = D2 z) : ‖y‖ ≤ 2 * ‖z‖ := by
  have hz := norm_nonneg z
  have hF : ∀ k, ‖(bw k : ℂ) * (y k - y (k+1))‖ ≤ ‖z‖ * (1/16)^k / 15 := by
    intro k
    have := dist_le_of_le_geometric_of_tendsto (1/16 : ℝ) (‖z‖/16) (by norm_num)
      (f := fun k => (bw k : ℂ) * (y k - y (k+1))) (fun n => ?_) (flux_tend y) k
    · rw [dist_zero_right] at this
      refine this.trans (le_of_eq (by ring))
    · rw [← flux y z h, ← flux y z h, Finset.sum_range_succ _ (n+1), dist_self_add_right,
        norm_mul, norm_pow]
      have := mul_le_mul_of_nonneg_left (coord_le z (n+1))
        (show (0:ℝ) ≤ (1/16)^(n+1) by positivity)
      calc _ = (1/16 : ℝ)^(n+1) * ‖z (n+1)‖ := by norm_num
        _ ≤ _ := this
        _ = _ := by rw [pow_succ]; ring
  have hd : ∀ k, dist (y k) (y (k+1)) ≤ ‖z‖ * (1/4)^k := by
    intro k
    have h1 := hF k
    have hq : (1/16 : ℝ)^k = (1/4)^k * (1/4)^k := by rw [← mul_pow]; norm_num
    have hp : (0:ℝ) < (1/4)^k := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, bw, abs_of_nonneg (by positivity),
      ← dist_eq_norm, hq] at h1
    have h2 : (1/4 : ℝ)^k * dist (y k) (y (k+1)) ≤ (1/4)^k * (8/15 * (‖z‖ * (1/4)^k)) := by
      linarith
    have h3 := le_of_mul_le_mul_left h2 hp
    have : 0 ≤ ‖z‖ * (1/4)^k := by positivity
    linarith
  have hy : ∀ k, ‖y k‖ ≤ (1/2)^k * (4/3 * ‖z‖) := by
    intro k
    have := dist_le_of_le_geometric_of_tendsto (1/4 : ℝ) ‖z‖ (by norm_num) hd (tendK y) k
    rw [dist_zero_right] at this
    have h3 : (1/4 : ℝ)^k ≤ (1/2)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have := mul_le_mul_of_nonneg_left h3 hz
    have e : ‖z‖ * (1/4 : ℝ)^k / (1 - 1/4) = 4/3 * (‖z‖ * (1/4)^k) := by ring
    have e' : (1/2 : ℝ)^k * (4/3 * ‖z‖) = 4/3 * (‖z‖ * (1/2)^k) := by ring
    linarith
  have := norm_le_K (by positivity) hy
  linarith

lemma lap_inj (y : K) (h : op lap y = 0) : y = 0 := by
  have := lap_bd y 0 (by rw [h, map_zero])
  rw [norm_zero, mul_zero] at this
  exact norm_le_zero_iff.1 this

/-- The unit vectors. -/
def ek (k : ℕ) : K := lp.single 2 k (1 : ℂ)

lemma ek_apply (k i : ℕ) : ek k i = if i = k then 1 else 0 := by
  rw [ek, lp.coeFn_single, Pi.single_apply]

lemma ek_inner (x : K) (k : ℕ) : ⟪x, ek k⟫_ℂ = conj (x k) := by
  rw [ek, lp.inner_single_right]; simp

lemma lap_ek (k : ℕ) : ∃ z, op lap (ek k) = D2 z := by
  have hc : ∀ i, op lap (ek k) i = lap.m i k := fun i => by
    rw [op_apply, tsum_eq_single k]
    · simp [ek_apply]
    · intro j hj; simp [ek_apply, hj]
  have hm : Memℓp (fun i => (16 : ℂ)^i * lap.m i k) 2 := by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := Finset.range (k+2))
    intro i hi
    rw [Finset.mem_range] at hi
    have : lap.m i k = 0 := by
      simp only [lap]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; simp
  refine ⟨⟨_, hm⟩, ?_⟩
  ext i
  rw [hc, D2_apply]
  change _ = (1/16 : ℂ)^i * ((16 : ℂ)^i * lap.m i k)
  rw [← mul_assoc, ← mul_pow]; norm_num

/-- The vector `(16^{-i})`. -/
def dl : K := ⟨fun i => (1/16 : ℂ)^i, memK (c := 1) fun i => by
  rw [norm_pow, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (by norm_num) i⟩

lemma dl_ne : dl ≠ 0 := by
  intro h
  have := congrArg (fun w : K => w 0) h
  simp [dl] at this

lemma dl_perp (y z : K) (h : op lap y = D2 z) : ⟪dl, z⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  have hs := lp.summable_inner (𝕜 := ℂ) dl z
  have h1 := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h1 ?_
  refine (flux_tend y).congr fun k => ?_
  rw [← flux y z h]
  apply Finset.sum_congr rfl
  intro i _
  change _ = z i * conj ((1/16 : ℂ)^i)
  have : conj (1/16 : ℂ) = 1/16 := by
    rw [map_div₀, map_one, Complex.conj_ofNat]
  rw [map_pow, mul_comm, this]

/-! ### Conclusion -/

instance : Nontrivial H4 :=
  ⟨⟨mk dl 0 0 0, 0, fun h => dl_ne (by simpa using congrArg (fun w : H4 => w 0) h)⟩⟩

lemma sepK : TopologicalSpace.SeparableSpace K := by
  have hd : Dense ((Submodule.span ℂ (Set.range ek) : Submodule ℂ K) : Set K) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal'] at hv
    ext k
    have := hv (ek k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [ek_inner] at this
    simpa using this
  have h1 : TopologicalSpace.IsSeparable (Set.range ek) := (Set.countable_range _).isSeparable
  have h2 := (h1.span (R := ℂ)).closure
  rw [hd.closure_eq] at h2
  exact TopologicalSpace.isSeparable_univ_iff.1 h2

lemma sepH : TopologicalSpace.SeparableSpace H4 := by
  have := sepK
  exact (PiLp.homeomorph 2 (fun _ : Fin 4 => K)).symm.surjective.denseRange.separableSpace
    (PiLp.homeomorph 2 (fun _ : Fin 4 => K)).symm.continuous

lemma rs_comp (M : Mat) : RS (op M ∘L op M) where
  sym x y := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [(op_rs M).sym, (op_rs M).sym]
  real x := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [(op_rs M).real, (op_rs M).real]

lemma tr_inj (x : K) (h : op (tr 0) x = 0) : x = 0 :=
  (tree_indep x 0 0 (by rw [h]; simp)).1

theorem solution : Statement := by
  constructor
  · refine ⟨H4, inferInstance, inferInstance, inferInstance, sepH, inferInstance,
      T4 (op (tr 0)) (op (tr 1)) D1 (op (tr 0)), ?_, ?_⟩
    · exact T4_csa (op_rs _) (op_rs _) (op_rs _) (op_rs _)
        (dg_inj _ (by norm_num) _) tr_inj
    · refine T4_sq_bot (dg_inj _ (by norm_num) _) tr_inj tree_indep ?_
      intro x y z h
      have := tree_indep y (-x) z (by rw [map_neg, ← h]; abel)
      exact ⟨neg_eq_zero.1 this.2, this.1⟩
  · refine ⟨H4, inferInstance, inferInstance, inferInstance, sepH, inferInstance,
      T4 (op lap ∘L op lap) (op lap) D2 D2, ?_, ?_⟩
    · exact T4_csa (rs_comp _) (op_rs _) (op_rs _) (op_rs _)
        (dg_inj _ (by norm_num) _) (dg_inj _ (by norm_num) _)
    · refine T4_second (dg_inj _ (by norm_num) _) lap_inj (op_rs _) lap_bd ek ?_ lap_ek
        dl dl_ne dl_perp
      intro x hx
      ext k
      have := hx k
      rw [ek_inner] at this
      simpa using this

end
end Swarm
