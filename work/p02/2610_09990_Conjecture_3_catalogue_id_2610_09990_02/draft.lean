import Mathlib

namespace Swarm

open MeasureTheory Set
open scoped Pointwise

/-- Euclidean space of dimension `n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `P` is a full-dimensional convex polytope in `ℝ^d`. -/
def IsFullPolytope {d : ℕ} (P : Set (E d)) : Prop :=
  ∃ V : Finset (E d), P = convexHull ℝ (V : Set (E d)) ∧ (interior P).Nonempty

/-- A nonempty face of `P` (for polytopes, faces are the exposed faces; `P` itself is a face). -/
def IsFace {d : ℕ} (P F : Set (E d)) : Prop := F.Nonempty ∧ IsExposed ℝ P F

/-- The number of complete flags `F 0 ⊂ F 1 ⊂ ⋯ ⊂ F d` of nonempty faces of `P ⊆ ℝ^d`. -/
noncomputable def flagNumber {d : ℕ} (P : Set (E d)) : ℕ :=
  Nat.card {F : Fin (d + 1) → Set (E d) // StrictMono F ∧ ∀ i, IsFace P (F i)}

/-- The polar body `{y | ⟨x, y⟩ ≤ 1 for all x ∈ P}`. -/
def polarBody {d : ℕ} (P : Set (E d)) : Set (E d) := {y | ∀ x ∈ P, inner ℝ x y ≤ 1}

/-- The volume of a set, as a real number. -/
noncomputable def vol {d : ℕ} (P : Set (E d)) : ℝ := (volume P).toReal

/-- Hanner polytopes (centred at the origin, up to invertible linear maps): segments, and
Cartesian products and free sums of Hanner polytopes. -/
inductive IsHanner : (n : ℕ) → Set (E n) → Prop
  | segment (e : ℝ ≃ₗ[ℝ] E 1) : IsHanner 1 (e '' Icc (-1) 1)
  | prod {m n k : ℕ} {A : Set (E m)} {B : Set (E n)} (e : (E m × E n) ≃ₗ[ℝ] E k) :
      IsHanner m A → IsHanner n B → IsHanner k (e '' (A ×ˢ B))
  | freeSum {m n k : ℕ} {A : Set (E m)} {B : Set (E n)} (e : (E m × E n) ≃ₗ[ℝ] E k) :
      IsHanner m A → IsHanner n B →
      IsHanner k (e '' convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)))

/-- `P` is affinely isomorphic to a nonempty face (possibly improper) of a Hanner polytope. -/
def IsHannerFace {d : ℕ} (P : Set (E d)) : Prop :=
  ∃ (n : ℕ) (H G : Set (E n)) (f : E n →ᵃ[ℝ] E d),
    IsHanner n H ∧ IsFace H G ∧ InjOn f G ∧ f '' G = P

/-- Conjecture 3 of M. Winter, arXiv:2610.09990. (i) For centrally symmetric full-dimensional
polytopes, `vol(P) vol(P°) = 2^d F(P)/(d!)^2` exactly for the Hanner polytopes. (ii) For
full-dimensional polytopes, `vol(P) vol((P-P)°) = F(P)/(d!)^2` exactly for the Hanner polytopes
and their faces (up to invertible linear, resp. affine, maps). -/
def Statement : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ P : Set (E d), IsFullPolytope P → -P = P →
    (vol P * vol (polarBody P) = 2 ^ d * (flagNumber P : ℝ) / (d.factorial : ℝ) ^ 2 ↔
      IsHanner d P)) ∧
  (∀ d : ℕ, 1 ≤ d → ∀ P : Set (E d), IsFullPolytope P →
    (vol P * vol (polarBody (P - P)) = (flagNumber P : ℝ) / (d.factorial : ℝ) ^ 2 ↔
      IsHannerFace P))


/-! ### Property (E) -/

/-- Property (E): every affine function on a nonempty face of `P` with values in `[a, b]` agrees on
that face with an affine function whose values on all of `P` lie in `[a, b]`. -/
def HasE {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (P : Set W) : Prop :=
  ∀ F : Set W, F.Nonempty → IsExposed ℝ P F → ∀ (f : W →ᵃ[ℝ] ℝ) (a b : ℝ),
    (∀ x ∈ F, f x ∈ Icc a b) →
    ∃ h : W →ᵃ[ℝ] ℝ, (∀ x ∈ F, h x = f x) ∧ ∀ x ∈ P, h x ∈ Icc a b

section general
variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

lemma hasE_segment : HasE (Icc (-1 : ℝ) 1) := by
  intro F hF hex f a b hf
  obtain ⟨l, hl⟩ := hex hF
  have hlin : ∀ x : ℝ, l x = x * l 1 := fun x => by
    have := l.map_smul x 1
    simpa using this
  by_cases h0 : l 1 = 0
  · refine ⟨f, fun x _ => rfl, fun x hx => hf x ?_⟩
    rw [hl]
    exact ⟨hx, fun y _ => by rw [hlin y, hlin x, h0]; simp⟩
  · obtain ⟨p, hp⟩ := hF
    have huniq : ∀ x ∈ F, x = p := by
      intro x hx
      have h1 := hx
      have h2 := hp
      rw [hl] at h1 h2
      have e1 := h1.2 p h2.1
      have e2 := h2.2 x h1.1
      rw [hlin x, hlin p] at e1 e2
      exact mul_right_cancel₀ h0 (le_antisymm e2 e1)
    refine ⟨AffineMap.const ℝ ℝ (f p), fun x hx => by simp [huniq x hx], fun x _ => ?_⟩
    simpa using hf p hp

lemma HasE.image_linearEquiv [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] {P : Set W}
    (hP : HasE P) (e : W ≃ₗ[ℝ] W') : HasE (e '' P) := by
  intro F hF hex f a b hf
  obtain ⟨l, hl⟩ := hex hF
  have hF' : IsExposed ℝ P (e ⁻¹' F) := by
    intro _
    refine ⟨l.comp (LinearMap.toContinuousLinearMap (e : W →ₗ[ℝ] W')), ?_⟩
    ext x
    rw [mem_preimage, hl]
    simp
  have hne : (e ⁻¹' F).Nonempty := by
    obtain ⟨y, hy⟩ := hF
    exact ⟨e.symm y, by simpa using hy⟩
  obtain ⟨h, h1, h2⟩ := hP _ hne hF' (f.comp (e : W →ₗ[ℝ] W').toAffineMap) a b
    (fun x hx => by simpa using hf (e x) hx)
  refine ⟨h.comp (e.symm : W' →ₗ[ℝ] W).toAffineMap, fun y hy => ?_, ?_⟩
  · have := h1 (e.symm y) (by simpa using hy)
    simpa using this
  · rintro _ ⟨x, hx, rfl⟩
    simpa using h2 x hx

lemma HasE.prod {A : Set W} {B : Set W'} (hA : HasE A) (hB : HasE B) : HasE (A ×ˢ B) := by
  intro F hF hex f a b hf
  obtain ⟨l, hl⟩ := hex hF
  set l₁ := l.comp (ContinuousLinearMap.inl ℝ W W') with hl₁
  set l₂ := l.comp (ContinuousLinearMap.inr ℝ W W') with hl₂
  have hsum : ∀ z : W × W', l z = l₁ z.1 + l₂ z.2 := fun z => by
    simp [hl₁, hl₂, ← map_add]
  set F₁ := {x ∈ A | ∀ y ∈ A, l₁ y ≤ l₁ x} with hF₁
  set F₂ := {x ∈ B | ∀ y ∈ B, l₂ y ≤ l₂ x} with hF₂
  have key : ∀ z, z ∈ F ↔ z.1 ∈ F₁ ∧ z.2 ∈ F₂ := by
    intro z
    rw [hl]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun y hy => ?_⟩, ⟨h2, fun y hy => ?_⟩⟩
      · have := h3 (y, z.2) ⟨hy, h2⟩
        rw [hsum, hsum z] at this; simpa using this
      · have := h3 (z.1, y) ⟨h1, hy⟩
        rw [hsum, hsum z] at this; simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1.1, h2.1⟩, fun y hy => ?_⟩
      rw [hsum, hsum z]
      exact add_le_add (h1.2 _ hy.1) (h2.2 _ hy.2)
  obtain ⟨z, hz⟩ := hF
  have hz' := (key z).1 hz
  set f₁ : W →ₗ[ℝ] ℝ := f.linear.comp (LinearMap.inl ℝ W W') with hf₁
  set f₂ : W' →ₗ[ℝ] ℝ := f.linear.comp (LinearMap.inr ℝ W W') with hf₂
  have fsum : ∀ x y, f (x, y) = f₁ x + f₂ y + f 0 := fun x y => by
    have h := f.decomp' 
    have h1 : f (x, y) = f.linear (x, y) + f 0 := by
      have := congrFun f.decomp (x, y); simpa using this
    rw [h1, hf₁, hf₂]
    simp [← map_add]
  have hrange : ∀ x ∈ F₁, ∀ y ∈ F₂, f₁ x + f₂ y + f 0 ∈ Icc a b := fun x hx y hy => by
    rw [← fsum]; exact hf _ ((key _).2 ⟨hx, hy⟩)
  have ne₁ : (f₁ '' F₁).Nonempty := ⟨_, z.1, hz'.1, rfl⟩
  have ne₂ : (f₂ '' F₂).Nonempty := ⟨_, z.2, hz'.2, rfl⟩
  have bb₁ : BddBelow (f₁ '' F₁) := ⟨a - f 0 - f₂ z.2, by
    rintro _ ⟨x, hx, rfl⟩; linarith [(hrange x hx _ hz'.2).1]⟩
  have ba₁ : BddAbove (f₁ '' F₁) := ⟨b - f 0 - f₂ z.2, by
    rintro _ ⟨x, hx, rfl⟩; linarith [(hrange x hx _ hz'.2).2]⟩
  have bb₂ : BddBelow (f₂ '' F₂) := ⟨a - f 0 - f₁ z.1, by
    rintro _ ⟨x, hx, rfl⟩; linarith [(hrange _ hz'.1 x hx).1]⟩
  have ba₂ : BddAbove (f₂ '' F₂) := ⟨b - f 0 - f₁ z.1, by
    rintro _ ⟨x, hx, rfl⟩; linarith [(hrange _ hz'.1 x hx).2]⟩
  have lo : a - f 0 ≤ sInf (f₁ '' F₁) + sInf (f₂ '' F₂) := by
    have : a - f 0 - sInf (f₁ '' F₁) ≤ sInf (f₂ '' F₂) := by
      refine le_csInf ne₂ ?_
      rintro _ ⟨y, hy, rfl⟩
      have : a - f 0 - f₂ y ≤ sInf (f₁ '' F₁) := by
        refine le_csInf ne₁ ?_
        rintro _ ⟨x, hx, rfl⟩
        linarith [(hrange x hx y hy).1]
      linarith
    linarith
  have hi : sSup (f₁ '' F₁) + sSup (f₂ '' F₂) ≤ b - f 0 := by
    have : sSup (f₂ '' F₂) ≤ b - f 0 - sSup (f₁ '' F₁) := by
      refine csSup_le ne₂ ?_
      rintro _ ⟨y, hy, rfl⟩
      have : sSup (f₁ '' F₁) ≤ b - f 0 - f₂ y := by
        refine csSup_le ne₁ ?_
        rintro _ ⟨x, hx, rfl⟩
        linarith [(hrange x hx y hy).2]
      linarith
    linarith
  obtain ⟨h₁, e₁, r₁⟩ := hA F₁ ⟨_, hz'.1⟩ (fun _ => ⟨l₁, rfl⟩) f₁.toAffineMap _ _
    (fun x hx => ⟨csInf_le bb₁ ⟨x, hx, rfl⟩, le_csSup ba₁ ⟨x, hx, rfl⟩⟩)
  obtain ⟨h₂, e₂, r₂⟩ := hB F₂ ⟨_, hz'.2⟩ (fun _ => ⟨l₂, rfl⟩) f₂.toAffineMap _ _
    (fun x hx => ⟨csInf_le bb₂ ⟨x, hx, rfl⟩, le_csSup ba₂ ⟨x, hx, rfl⟩⟩)
  refine ⟨h₁.comp AffineMap.fst + h₂.comp AffineMap.snd + AffineMap.const ℝ _ (f 0), ?_, ?_⟩
  · rintro ⟨x, y⟩ hxy
    have := (key _).1 hxy
    have h1 := e₁ x this.1
    have h2 := e₂ y this.2
    simp at h1 h2 ⊢
    rw [h1, h2]
    exact (fsum x y).symm
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h1 := r₁ x hx
    have h2 := r₂ y hy
    simp only [FunLike.coe_add, Pi.add_apply, AffineMap.comp_apply, AffineMap.coe_fst,
      AffineMap.coe_snd, AffineMap.const_apply, mem_Icc] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The free sum (at the origin) of two sets. -/
def freeSumSet (A : Set W) (B : Set W') : Set (W × W') :=
  convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))

lemma mem_freeSumSet {A : Set W} {B : Set W'} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (nA : A.Nonempty) (nB : B.Nonempty) {p : W × W'} (hp : p ∈ freeSumSet A B) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ p = (s • x, t • y) := by
  have c1 : Convex ℝ (A ×ˢ ({0} : Set W')) := hA.prod (convex_singleton _)
  have c2 : Convex ℝ (({0} : Set W) ×ˢ B) := (convex_singleton _).prod hB
  rw [freeSumSet, c1.convexHull_union c2 (nA.prod (singleton_nonempty _))
    ((singleton_nonempty _).prod nB), mem_convexJoin] at hp
  obtain ⟨⟨x, x0⟩, ⟨hx, hx0⟩, ⟨y0, y⟩, ⟨hy0, hy⟩, s, t, hs, ht, hst, rfl⟩ := hp
  simp only [mem_singleton_iff] at hx0 hy0
  subst hx0 hy0
  exact ⟨x, hx, y, hy, s, t, hs, ht, hst, by simp⟩

/-- On a symmetric set, the extension of a function from the face `{n = 1}` can be taken linear
after subtracting the midpoint of the range. -/
lemma linear_extension {A : Set W} (hE : HasE A) (symA : ∀ x ∈ A, -x ∈ A)
    (n : StrongDual ℝ W) (hn : ∀ x ∈ A, n x ≤ 1) (f : W →ᵃ[ℝ] ℝ) (c ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf : ∀ x ∈ A, n x = 1 → |f x - c| ≤ ρ) :
    ∃ G : W →ₗ[ℝ] ℝ, (∀ x ∈ A, n x = 1 → G x = f x - c) ∧ ∀ x ∈ A, |G x| ≤ ρ := by
  by_cases hne : ∃ x ∈ A, n x = 1
  · obtain ⟨x₀, hx₀, hn₀⟩ := hne
    obtain ⟨h, h1, h2⟩ := hE {x ∈ A | n x = 1} ⟨x₀, hx₀, hn₀⟩
      (fun _ => ⟨n, by
        ext x
        constructor
        · rintro ⟨hx, h⟩; exact ⟨hx, fun y hy => by rw [h]; exact hn y hy⟩
        · rintro ⟨hx, h⟩; exact ⟨hx, le_antisymm (hn x hx) (hn₀ ▸ h x₀ hx₀)⟩⟩)
      f (c - ρ) (c + ρ) (fun x hx => by
        have := abs_le.1 (hf x hx.1 hx.2)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩)
    have hd : ∀ x, h x = h.linear x + h 0 := fun x => by
      have := congrFun h.decomp x; simpa using this
    refine ⟨h.linear + (h 0 - c) • (n : W →ₗ[ℝ] ℝ), fun x hx hx1 => ?_, fun x hx => ?_⟩
    · have := h1 x ⟨hx, hx1⟩
      rw [hd] at this
      simp [hx1]; linarith
    · have p1 := h2 x hx
      have p2 := h2 (-x) (symA x hx)
      rw [hd] at p1 p2
      rw [map_neg] at p2
      have n1 := hn x hx
      have n2 := hn (-x) (symA x hx)
      rw [map_neg] at n2
      have q1 : |h.linear x| + |h 0 - c| ≤ ρ := by
        rcases abs_cases (h.linear x) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases abs_cases (h 0 - c) with ⟨e', _⟩ | ⟨e', _⟩ <;>
        rw [e, e'] <;> linarith [p1.1, p1.2, p2.1, p2.2]
      have q2 : |(h 0 - c) * n x| ≤ |h 0 - c| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, n1⟩)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans ((add_le_add le_rfl q2).trans q1)
  · push Not at hne
    exact ⟨0, fun x hx h => absurd h (hne x hx), fun x _ => by simpa using hρ⟩

lemma HasE.freeSum {A : Set W} {B : Set W'} (hA : HasE A) (hB : HasE B)
    (cA : Convex ℝ A) (cB : Convex ℝ B) (nA : A.Nonempty) (nB : B.Nonempty)
    (symA : ∀ x ∈ A, -x ∈ A) (symB : ∀ x ∈ B, -x ∈ B) : HasE (freeSumSet A B) := by
  intro F hF hex f a b hf
  obtain ⟨l, hl⟩ := hex hF
  obtain ⟨z, hz⟩ := hF
  have hzS : z ∈ freeSumSet A B := by rw [hl] at hz; exact hz.1
  have hmax : ∀ y ∈ freeSumSet A B, l y ≤ l z := by rw [hl] at hz; exact hz.2
  have inA : ∀ x ∈ A, ((x, 0) : W × W') ∈ freeSumSet A B := fun x hx =>
    subset_convexHull _ _ (Or.inl ⟨hx, rfl⟩)
  have inB : ∀ y ∈ B, ((0, y) : W × W') ∈ freeSumSet A B := fun y hy =>
    subset_convexHull _ _ (Or.inr ⟨rfl, hy⟩)
  have split : ∀ (x : W) (y : W'), l (x, y) = l (x, 0) + l (0, y) := fun x y => by
    rw [← map_add]; simp
  have hsm1 : ∀ (s : ℝ) (x : W), l (s • x, 0) = s * l (x, 0) := fun s x => by
    have := l.map_smul s (x, (0 : W')); simpa using this
  have hsm2 : ∀ (s : ℝ) (x : W'), l (0, s • x) = s * l (0, x) := fun s x => by
    have := l.map_smul s ((0 : W), x); simpa using this
  have neg1 : ∀ x : W, l (-x, 0) = - l (x, 0) := fun x => by simpa using hsm1 (-1) x
  have neg2 : ∀ x : W', l (0, -x) = - l (0, x) := fun x => by simpa using hsm2 (-1) x
  have absA : ∀ x ∈ A, |l (x, 0)| ≤ l z := fun x hx => abs_le.2
    ⟨by have := hmax _ (inA _ (symA x hx)); rw [neg1] at this; linarith, hmax _ (inA x hx)⟩
  have absB : ∀ x ∈ B, |l (0, x)| ≤ l z := fun x hx => abs_le.2
    ⟨by have := hmax _ (inB _ (symB x hx)); rw [neg2] at this; linarith, hmax _ (inB x hx)⟩
  have hM : 0 ≤ l z := by
    obtain ⟨x, hx⟩ := nA
    exact (abs_nonneg _).trans (absA x hx)
  rcases hM.eq_or_lt with hM0 | hMpos
  · -- the face is everything
    refine ⟨f, fun x _ => rfl, fun p hp => hf p ?_⟩
    rw [hl]
    refine ⟨hp, fun y hy => (hmax y hy).trans ?_⟩
    obtain ⟨x, hx, y, hy, s, t, -, -, -, rfl⟩ := mem_freeSumSet cA cB nA nB hp
    have h1 := absA x hx
    have h2 := absB y hy
    rw [← hM0] at h1 h2
    have h1' := abs_nonpos_iff.1 h1
    have h2' := abs_nonpos_iff.1 h2
    rw [split (s • x) (t • y), hsm1, hsm2, h1', h2', ← hM0]; simp
  · set n := (l z)⁻¹ • l with hn
    have nA1 : ∀ x ∈ A, (n.comp (ContinuousLinearMap.inl ℝ W W')) x ≤ 1 := fun x hx => by
      have := hmax _ (inA x hx)
      simp only [hn, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ hMpos]; linarith
    have nB1 : ∀ x ∈ B, (n.comp (ContinuousLinearMap.inr ℝ W W')) x ≤ 1 := fun x hx => by
      have := hmax _ (inB x hx)
      simp only [hn, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ hMpos]; linarith
    have hFiff : ∀ p, p ∈ F ↔ p ∈ freeSumSet A B ∧ n p = 1 := fun p => by
      have e : n p = 1 ↔ l p = l z := by
        simp only [hn, smul_apply, smul_eq_mul]
        rw [inv_mul_eq_iff_eq_mul₀ hMpos.ne', mul_one]
      rw [e, hl]
      exact ⟨fun h => ⟨h.1, le_antisymm (hmax p h.1) (h.2 z hzS)⟩,
        fun h => ⟨h.1, fun y hy => by rw [h.2]; exact hmax y hy⟩⟩
    have hab : a ≤ b := (hf z hz).1.trans (hf z hz).2
    have conv : ∀ p ∈ F, |f p - (a + b) / 2| ≤ (b - a) / 2 := fun p hp =>
      abs_le.2 ⟨by linarith [(hf p hp).1], by linarith [(hf p hp).2]⟩
    obtain ⟨G₁, g1, g1'⟩ := linear_extension hA symA _ nA1
      (f.comp (LinearMap.inl ℝ W W').toAffineMap) ((a + b) / 2) ((b - a) / 2) (by linarith)
      (fun x hx hx1 => by
        simpa using conv (x, 0) ((hFiff _).2 ⟨inA x hx, by simpa using hx1⟩))
    obtain ⟨G₂, g2, g2'⟩ := linear_extension hB symB _ nB1
      (f.comp (LinearMap.inr ℝ W W').toAffineMap) ((a + b) / 2) ((b - a) / 2) (by linarith)
      (fun x hx hx1 => by
        simpa using conv (0, x) ((hFiff _).2 ⟨inB x hx, by simpa using hx1⟩))
    refine ⟨(G₁.coprod G₂).toAffineMap + AffineMap.const ℝ _ ((a + b) / 2), ?_, ?_⟩
    · intro p hp
      obtain ⟨hpS, hp1⟩ := (hFiff p).1 hp
      obtain ⟨x, hx, y, hy, s, t, hs, ht, hst, rfl⟩ := mem_freeSumSet cA cB nA nB hpS
      have hx1 := nA1 x hx
      have hy1 := nB1 y hy
      have hsplit : n (s • x, t • y) = s * n (x, 0) + t * n (0, y) := by
        simp only [hn, smul_apply, smul_eq_mul]
        rw [split (s • x) (t • y), hsm1, hsm2]; ring
      rw [hsplit] at hp1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply] at hx1 hy1 g1 g2
      have m1 := mul_nonneg hs (sub_nonneg.2 hx1)
      have m2 := mul_nonneg ht (sub_nonneg.2 hy1)
      have hs0 : s * (n (x, 0) - 1) = 0 := by linarith
      have ht0 : t * (n (0, y) - 1) = 0 := by linarith
      have es : s * G₁ x = s * (f (x, 0) - (a + b) / 2) := by
        rcases mul_eq_zero.1 hs0 with h | h
        · simp [h]
        · rw [g1 x hx (by linarith)]; simp
      have et : t * G₂ y = t * (f (0, y) - (a + b) / 2) := by
        rcases mul_eq_zero.1 ht0 with h | h
        · simp [h]
        · rw [g2 y hy (by linarith)]; simp
      have hfd : ∀ q, f q = f.linear q + f 0 := fun q => by
        have := congrFun f.decomp q; simpa using this
      have hfl : f.linear (s • x, t • y) = s * f.linear (x, 0) + t * f.linear (0, y) := by
        rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; simp
      rw [hfd, hfl]
      rw [hfd] at es et
      simp only [FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.coprod_apply,
        map_smul, smul_eq_mul, AffineMap.const_apply]
      rw [es, et]
      linear_combination (f 0 - (a + b) / 2) * hst
    · intro p hp
      obtain ⟨x, hx, y, hy, s, t, hs, ht, hst, rfl⟩ := mem_freeSumSet cA cB nA nB hp
      have h1 := abs_le.1 (g1' x hx)
      have h2 := abs_le.1 (g2' y hy)
      simp only [FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.coprod_apply,
        map_smul, smul_eq_mul, AffineMap.const_apply, mem_Icc]
      have q1 := mul_le_mul_of_nonneg_left h1.1 hs
      have q2 := mul_le_mul_of_nonneg_left h1.2 hs
      have q3 := mul_le_mul_of_nonneg_left h2.1 ht
      have q4 := mul_le_mul_of_nonneg_left h2.2 ht
      have ht' : t = 1 - s := by linarith
      subst ht'
      constructor <;> linarith

end general

/-! ### Hanner polytopes are centrally symmetric full-dimensional polytopes -/

lemma isHanner_symm {n : ℕ} {P : Set (E n)} (h : IsHanner n P) : ∀ x ∈ P, -x ∈ P := by
  induction h with
  | segment e =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp⟩
  | prod e _ _ ihA ihB =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, ⟨ihA _ hx.1, ihB _ hx.2⟩, by simp⟩
  | @freeSum m n k A B e _ _ ihA ihB =>
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, ?_, by simp⟩
    have hs : -((A ×ˢ ({0} : Set (E n))) ∪ (({0} : Set (E m)) ×ˢ B)) ⊆
        (A ×ˢ ({0} : Set (E n))) ∪ (({0} : Set (E m)) ×ˢ B) := by
      rintro ⟨u, v⟩ h
      rcases h with h | h
      · have h1 := ihA _ h.1
        have h2 := h.2
        refine Or.inl ⟨by simpa using h1, by simpa using h2⟩
      · have h1 := h.1
        have h2 := ihB _ h.2
        refine Or.inr ⟨by simpa using h1, by simpa using h2⟩
    have := convexHull_mono (𝕜 := ℝ) hs
    rw [convexHull_neg] at this
    exact this (by simpa using hx)

/-- The convex hull of a finite set. -/
def IsPoly {W : Type*} [AddCommGroup W] [Module ℝ W] (P : Set W) : Prop :=
  ∃ V : Set W, V.Finite ∧ P = convexHull ℝ V

lemma IsPoly.image {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    {P : Set W} (h : IsPoly P) (e : W →ₗ[ℝ] W') : IsPoly (e '' P) := by
  obtain ⟨V, hV, rfl⟩ := h
  exact ⟨e '' V, hV.image _, e.image_convexHull V⟩

lemma isHanner_poly {n : ℕ} {P : Set (E n)} (h : IsHanner n P) : IsPoly P := by
  induction h with
  | segment e =>
    refine IsPoly.image (P := Icc (-1 : ℝ) 1) ⟨{-1, 1}, by simp, ?_⟩ (e : ℝ →ₗ[ℝ] E 1)
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  | @prod m n k A B e _ _ ihA ihB =>
    refine IsPoly.image (P := A ×ˢ B) ?_ (e : (E m × E n) →ₗ[ℝ] E k)
    obtain ⟨V, hV, rfl⟩ := ihA
    obtain ⟨V', hV', rfl⟩ := ihB
    exact ⟨V ×ˢ V', hV.prod hV', (convexHull_prod _ _).symm⟩
  | @freeSum m n k A B e _ _ ihA ihB =>
    refine IsPoly.image (P := convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) ?_
      (e : (E m × E n) →ₗ[ℝ] E k)
    obtain ⟨V, hV, rfl⟩ := ihA
    obtain ⟨V', hV', rfl⟩ := ihB
    refine ⟨(V ×ˢ {0}) ∪ ({0} ×ˢ V'), (hV.prod (finite_singleton _)).union
      ((finite_singleton _).prod hV'), ?_⟩
    have e1 : convexHull ℝ V ×ˢ ({0} : Set (E n)) = convexHull ℝ (V ×ˢ {0}) := by
      rw [convexHull_prod, convexHull_singleton]
    have e2 : ({0} : Set (E m)) ×ˢ convexHull ℝ V' = convexHull ℝ ({0} ×ˢ V') := by
      rw [convexHull_prod, convexHull_singleton]
    rw [e1, e2, convexHull_convexHull_union_left, convexHull_convexHull_union_right]

lemma isHanner_convex {n : ℕ} {P : Set (E n)} (h : IsHanner n P) : Convex ℝ P := by
  obtain ⟨V, -, rfl⟩ := isHanner_poly h
  exact convex_convexHull ℝ V

lemma interior_image_equiv {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (e : W ≃ₗ[ℝ] W') {S : Set W} (h : (interior S).Nonempty) : (interior (e '' S)).Nonempty := by
  have := e.toContinuousLinearEquiv.toHomeomorph.image_interior S
  have h2 : (interior (e.toContinuousLinearEquiv.toHomeomorph '' S)).Nonempty := by
    rw [← this]; exact h.image _
  exact h2

lemma isHanner_interior {n : ℕ} {P : Set (E n)} (h : IsHanner n P) :
    (interior P).Nonempty := by
  induction h with
  | segment e =>
    refine interior_image_equiv e ?_
    rw [interior_Icc]; exact ⟨0, by norm_num, by norm_num⟩
  | prod e _ _ ihA ihB =>
    refine interior_image_equiv e ?_
    rw [interior_prod_eq]; exact ihA.prod ihB
  | @freeSum m n k A B e _ _ ihA ihB =>
    refine interior_image_equiv e ?_
    have hsub : (fun p : E m × E n => (2 : ℝ) • p) ⁻¹' (A ×ˢ B) ⊆
        convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have h1 : ((2 : ℝ) • x, (0 : E n)) ∈ convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) :=
        subset_convexHull _ _ (Or.inl ⟨hx, rfl⟩)
      have h2 : ((0 : E m), (2 : ℝ) • y) ∈ convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B)) :=
        subset_convexHull _ _ (Or.inr ⟨rfl, hy⟩)
      have := (convex_convexHull ℝ _) h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have e : (1 / 2 : ℝ) • ((2 : ℝ) • x, (0 : E n)) + (1 / 2 : ℝ) • ((0 : E m), (2 : ℝ) • y)
          = (x, y) := by simp [smul_smul]
      rwa [e] at this
    refine Set.Nonempty.mono (interior_mono hsub) ?_
    have hc : Continuous (fun p : E m × E n => (2 : ℝ) • p) := continuous_const_smul _
    refine Set.Nonempty.mono (preimage_interior_subset_interior_preimage hc) ?_
    obtain ⟨a, ha⟩ := ihA
    obtain ⟨b, hb⟩ := ihB
    refine ⟨(1 / 2 : ℝ) • (a, b), ?_⟩
    rw [mem_preimage, smul_smul, interior_prod_eq]
    norm_num
    exact ⟨ha, hb⟩

/-- Sanity check of the definitions: a Hanner polytope is a full-dimensional centrally
symmetric polytope. -/
theorem isHanner_isFullPolytope {n : ℕ} {P : Set (E n)} (h : IsHanner n P) :
    IsFullPolytope P ∧ -P = P := by
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, e⟩ := isHanner_poly h
    exact ⟨hV.toFinset, by simpa using e, isHanner_interior h⟩
  · ext x
    rw [Set.mem_neg]
    exact ⟨fun hx => by simpa using isHanner_symm h _ hx, isHanner_symm h x⟩

/-! ### Hanner polytopes and their faces have (E) -/

lemma isHanner_hasE {n : ℕ} {P : Set (E n)} (h : IsHanner n P) : HasE P := by
  induction h with
  | segment e => exact hasE_segment.image_linearEquiv e
  | prod e _ _ ihA ihB => exact (ihA.prod ihB).image_linearEquiv e
  | freeSum e hA hB ihA ihB =>
    exact (ihA.freeSum ihB (isHanner_convex hA) (isHanner_convex hB)
      ((isHanner_interior hA).mono interior_subset) ((isHanner_interior hB).mono interior_subset)
      (isHanner_symm hA) (isHanner_symm hB)).image_linearEquiv e

section faces
variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- For polytopes, a face of a face is a face. -/
lemma isExposed_trans {H G F : Set W} (hH : IsPoly H) (hG : IsExposed ℝ H G)
    (hF : IsExposed ℝ G F) (hne : F.Nonempty) : IsExposed ℝ H F := by
  obtain ⟨V, hV, rfl⟩ := hH
  obtain ⟨p, hp⟩ := hne
  obtain ⟨l, hl⟩ := hF ⟨p, hp⟩
  have hpG : p ∈ G := by rw [hl] at hp; exact hp.1
  have hpl : ∀ y ∈ G, l y ≤ l p := by rw [hl] at hp; exact hp.2
  obtain ⟨L, hL⟩ := hG ⟨p, hpG⟩
  have hpH : p ∈ convexHull ℝ V := by rw [hL] at hpG; exact hpG.1
  have hpL : ∀ y ∈ convexHull ℝ V, L y ≤ L p := by rw [hL] at hpG; exact hpG.2
  have memG : ∀ x ∈ convexHull ℝ V, L x = L p → x ∈ G := fun x hx h => by
    rw [hL]; exact ⟨hx, fun y hy => by rw [h]; exact hpL y hy⟩
  have eqL : ∀ x ∈ G, L x = L p := fun x hx => by
    have hx' := hx
    rw [hL] at hx'
    exact le_antisymm (hpL x hx'.1) (hx'.2 p hpH)
  have GH : ∀ x ∈ G, x ∈ convexHull ℝ V := fun x hx => by rw [hL] at hx; exact hx.1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ v ∈ V, (l v - l p) / (L p - L v) ≤ N := by
    obtain ⟨N, hN⟩ := (hV.image (fun v => (l v - l p) / (L p - L v))).bddAbove
    exact ⟨N, fun v hv => hN ⟨v, hv, rfl⟩⟩
  have hb : ∀ x ∈ convexHull ℝ V, (N • L + l) x ≤ N * L p + l p := by
    have hc : Convex ℝ {x | (N • L + l) x ≤ N * L p + l p} :=
      convex_halfSpace_le (N • L + l).toLinearMap.isLinear _
    refine fun x hx => convexHull_min ?_ hc hx
    intro v hv
    have hvH := subset_convexHull ℝ V hv
    simp only [mem_ofPred_eq, add_apply, smul_apply, smul_eq_mul]
    rcases (hpL v hvH).eq_or_lt with h | h
    · have := hpl v (memG v hvH h)
      rw [h]; linarith
    · have := hN v hv
      rw [div_le_iff₀ (by linarith)] at this
      linarith
  have hb' : ∀ x ∈ convexHull ℝ V, (L + (N • L + l)) x ≤ L p + (N * L p + l p) := fun x hx => by
    have := hb x hx
    have := hpL x hx
    rw [add_apply]; linarith
  have hpe : (L + (N • L + l)) p = L p + (N * L p + l p) := by simp
  intro _
  refine ⟨L + (N • L + l), ?_⟩
  ext x
  constructor
  · intro hx
    have hx' := hx
    rw [hl] at hx'
    have h1 : L x = L p := eqL x hx'.1
    have h2 : l x = l p := le_antisymm (hpl x hx'.1) (hx'.2 p hpG)
    refine ⟨GH x hx'.1, fun y hy => (hb' y hy).trans (le_of_eq ?_)⟩
    simp [h1, h2]
  · rintro ⟨hx, hm⟩
    have h1 := hm p hpH
    rw [hpe, add_apply] at h1
    have h2 := hb x hx
    have h3 := hpL x hx
    have h4 : L x = L p := by linarith
    have hxG := memG x hx h4
    rw [hl]
    refine ⟨hxG, fun y hy => (hpl y hy).trans ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, h4] at h1
    linarith

/-- (E) passes to faces. -/
lemma HasE.face {H G : Set W} (hE : HasE H) (hH : IsPoly H) (hG : IsExposed ℝ H G) : HasE G := by
  intro F hF hex f a b hf
  obtain ⟨h, h1, h2⟩ := hE F hF (isExposed_trans hH hG hex hF) f a b hf
  exact ⟨h, h1, fun x hx => h2 x (hG.subset hx)⟩

/-- An affine map that is injective on a convex set has an affine left inverse there. -/
lemma exists_leftInverse {G : Set W} (cG : Convex ℝ G) (f : W →ᵃ[ℝ] W') (hf : InjOn f G) :
    ∃ g : W' →ᵃ[ℝ] W, ∀ x ∈ G, g (f x) = x := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨AffineMap.const ℝ W' 0, fun x hx => absurd hx (notMem_empty x)⟩
  set D : Submodule ℝ W := Submodule.span ℝ ((fun x => x - p) '' G) with hD
  have hrep : ∀ z ∈ D, ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ G, ∃ y ∈ G, z = r • (x - y) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨1, zero_le_one, x, hx, p, hp, by simp⟩
    | zero => exact ⟨0, le_rfl, p, hp, p, hp, by simp⟩
    | smul c z _ ih =>
      obtain ⟨r, hr, x, hx, y, hy, rfl⟩ := ih
      rcases le_total 0 c with hc | hc
      · exact ⟨c * r, mul_nonneg hc hr, x, hx, y, hy, by rw [smul_smul]⟩
      · refine ⟨-c * r, mul_nonneg (by linarith) hr, y, hy, x, hx, ?_⟩
        rw [smul_smul]; module
    | add z z' _ _ ih ih' =>
      obtain ⟨r, hr, x, hx, y, hy, rfl⟩ := ih
      obtain ⟨r', hr', x', hx', y', hy', rfl⟩ := ih'
      rcases (add_nonneg hr hr').eq_or_lt with h0 | hpos
      · have : r = 0 := by linarith
        have : r' = 0 := by linarith
        subst_vars
        exact ⟨0, le_rfl, p, hp, p, hp, by simp⟩
      · have hsum : r / (r + r') + r' / (r + r') = 1 := by field_simp
        refine ⟨r + r', hpos.le, _, cG hx hx' (div_nonneg hr hpos.le) (div_nonneg hr' hpos.le) hsum,
          _, cG hy hy' (div_nonneg hr hpos.le) (div_nonneg hr' hpos.le) hsum, ?_⟩
        simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne']
        abel
  have hinj : LinearMap.ker (f.linear.comp D.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨z, hz⟩ h0
    obtain ⟨r, hr, x, hx, y, hy, rfl⟩ := hrep z hz
    have h1 : r • (f x - f y) = 0 := by
      have : f.linear (r • (x - y)) = 0 := h0
      rw [map_smul] at this
      rw [← this, ← vsub_eq_sub, ← vsub_eq_sub, AffineMap.linearMap_vsub]
    rcases smul_eq_zero.1 h1 with h | h
    · simp [h]
    · have := hf hx hy (sub_eq_zero.1 h)
      simp [this]
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨(D.subtype.comp M).toAffineMap.comp (AffineMap.id ℝ W' - AffineMap.const ℝ W' (f p)) +
    AffineMap.const ℝ W' p, fun x hx => ?_⟩
  have hm : x - p ∈ D := Submodule.subset_span ⟨x, hx, rfl⟩
  have h1 := LinearMap.congr_fun hM ⟨x - p, hm⟩
  have h2 : f.linear (x - p) = f x - f p := by
    rw [← vsub_eq_sub, AffineMap.linearMap_vsub, vsub_eq_sub]
  have h3 : M (f x - f p) = ⟨x - p, hm⟩ := by rw [← h2]; exact h1
  have h4 : (M (f x - f p) : W) = x - p := by rw [h3]
  have h5 : (M (f x) : W) - M (f p) = x - p := by rw [← h4, map_sub]; rfl
  simp [h5]

/-- (E) is invariant under affine maps injective on the set. -/
lemma HasE.image_affine [FiniteDimensional ℝ W] {G : Set W} (hE : HasE G) (cG : Convex ℝ G)
    (φ : W →ᵃ[ℝ] W') (hφ : InjOn φ G) : HasE (φ '' G) := by
  obtain ⟨g, hg⟩ := exists_leftInverse cG φ hφ
  intro F hF hex f a b hf
  obtain ⟨l, hl⟩ := hex hF
  have hd : ∀ x, φ x = φ.linear x + φ 0 := fun x => by
    have := congrFun φ.decomp x; simpa using this
  set F' := {x ∈ G | φ x ∈ F} with hF'
  have hex' : IsExposed ℝ G F' := by
    intro _
    refine ⟨l.comp (LinearMap.toContinuousLinearMap φ.linear), ?_⟩
    ext x
    have e : ∀ x y, l (φ x) ≤ l (φ y) ↔ l (φ.linear x) ≤ l (φ.linear y) := fun x y => by
      rw [hd x, hd y, map_add, map_add]; simp
    simp only [hF', hl, mem_ofPred_eq, forall_mem_image, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', e]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨x, h.1, rfl⟩, h.2⟩⟩
  have hne : F'.Nonempty := by
    obtain ⟨y, hy⟩ := hF
    have hy' := hy
    rw [hl] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'.1
    exact ⟨x, hx, hy⟩
  obtain ⟨h, h1, h2⟩ := hE F' hne hex' (f.comp φ) a b (fun x hx => hf _ hx.2)
  refine ⟨h.comp g, fun y hy => ?_, ?_⟩
  · have hy' := hy
    rw [hl] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'.1
    have := h1 x ⟨hx, hy⟩
    simpa [hg x hx] using this
  · rintro _ ⟨x, hx, rfl⟩
    simpa [hg x hx] using h2 x hx

end faces

/-- **Theorem B, first half.** Hanner polytopes and their faces have property (E). -/
theorem isHannerFace_hasE {d : ℕ} {P : Set (E d)} (h : IsHannerFace P) : HasE P := by
  obtain ⟨n, H, G, f, hH, hG, hf, rfl⟩ := h
  exact ((isHanner_hasE hH).face (isHanner_poly hH) hG.2).image_affine
    (hG.2.convex (isHanner_convex hH)) f hf

/-! ### Parts (i) and (ii) concern the same equation when `P = -P` -/

lemma polarBody_sub_self {d : ℕ} {P : Set (E d)} (cP : Convex ℝ P) (sP : -P = P) :
    polarBody (P - P) = (2 : ℝ)⁻¹ • polarBody P := by
  have h2 : P - P = (2 : ℝ) • P := by
    rw [sub_eq_add_neg, sP, show (2 : ℝ) = 1 + 1 by norm_num,
      cP.add_smul zero_le_one zero_le_one, one_smul]
  ext y
  rw [h2, mem_inv_smul_set_iff₀ (two_ne_zero)]
  simp only [polarBody, mem_ofPred_eq]
  constructor
  · intro h x hx
    have := h _ (smul_mem_smul_set hx)
    rwa [real_inner_smul_left, ← real_inner_smul_right] at this
  · rintro h _ ⟨x, hx, rfl⟩
    have := h x hx
    rwa [real_inner_smul_right, ← real_inner_smul_left] at this

/-- For `P = -P` the equality in (i) is the equality in (ii). -/
theorem equality_i_iff_equality_ii {d : ℕ} {P : Set (E d)} (cP : Convex ℝ P) (sP : -P = P) :
    vol P * vol (polarBody P) = 2 ^ d * (flagNumber P : ℝ) / (d.factorial : ℝ) ^ 2 ↔
      vol P * vol (polarBody (P - P)) = (flagNumber P : ℝ) / (d.factorial : ℝ) ^ 2 := by
  have hv : vol (polarBody (P - P)) = (2 ^ d)⁻¹ * vol (polarBody P) := by
    rw [polarBody_sub_self cP sP, vol, vol, Measure.addHaar_smul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    simp [abs_of_pos]
  rw [hv]
  have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  constructor
  · intro h
    rw [show vol P * ((2 ^ d)⁻¹ * vol (polarBody P)) = (2 ^ d)⁻¹ * (vol P * vol (polarBody P)) by
      ring, h]
    field_simp
  · intro h
    rw [mul_div_assoc, ← h]
    field_simp

/- STATUS: `Statement` is NOT proved in this file. Proved here: the definitions behave as expected
(`isHanner_isFullPolytope`), Hanner polytopes and their faces have property (E)
(`isHannerFace_hasE`), and for `P = -P` the equalities in (i) and (ii) are equivalent
(`equality_i_iff_equality_ii`). Still only by hand (writeup.md): equality in (ii) iff (E)
(Theorem A), (E) implies 2-level (Theorem C), (E) implies face of a Hanner polytope (Theorem D),
and that a centrally symmetric face of a Hanner polytope is a Hanner polytope (H1). -/

end Swarm
