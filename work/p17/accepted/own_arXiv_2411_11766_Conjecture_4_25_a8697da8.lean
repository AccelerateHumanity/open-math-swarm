import Mathlib

open CategoryTheory Limits Opposite

namespace Swarm

/-- A many-sorted first-order signature `(S, F, R)`: sorts, function symbols with a profile
`s₁ × ⋯ × sₙ → s` (a constant is the case `n = 0`), relation symbols with a profile
`s₁ × ⋯ × sₙ`. -/
structure Signature where
  /-- the sorts -/
  Srt : Type
  /-- the function symbols -/
  Fn : Type
  /-- the relation symbols -/
  Rel : Type
  /-- the argument sorts of a function symbol -/
  dom : Fn → List Srt
  /-- the value sort of a function symbol -/
  cod : Fn → Srt
  /-- the argument sorts of a relation symbol -/
  ar : Rel → List Srt

variable {S : Signature}

/-- Terms in context `Γ = (x₁ : s₁, …, xₙ : sₙ)`, of a given sort. A context is the list of the
sorts of its variables. -/
inductive Term (S : Signature) (Γ : List S.Srt) : S.Srt → Type
  | var (k : Fin Γ.length) : Term S Γ (Γ.get k)
  | app (f : S.Fn) (t : ∀ k : Fin (S.dom f).length, Term S Γ ((S.dom f).get k)) :
      Term S Γ (S.cod f)

/-- First-order formulas in context: `⊥`, `⊤`, equations, relations, `∧`, `∨`, `⇒`, `¬`, `∃`, `∀`.
The bound variable of a quantifier is the first variable of the enlarged context `s :: Γ`. -/
inductive Formula (S : Signature) : List S.Srt → Type
  | bot {Γ} : Formula S Γ
  | top {Γ} : Formula S Γ
  | eq {Γ} {s : S.Srt} (t t' : Term S Γ s) : Formula S Γ
  | rel {Γ} (r : S.Rel) (t : ∀ k : Fin (S.ar r).length, Term S Γ ((S.ar r).get k)) : Formula S Γ
  | and {Γ} (φ ψ : Formula S Γ) : Formula S Γ
  | or {Γ} (φ ψ : Formula S Γ) : Formula S Γ
  | imp {Γ} (φ ψ : Formula S Γ) : Formula S Γ
  | neg {Γ} (φ : Formula S Γ) : Formula S Γ
  | ex {Γ} (s : S.Srt) (φ : Formula S (s :: Γ)) : Formula S Γ
  | all {Γ} (s : S.Srt) (φ : Formula S (s :: Γ)) : Formula S Γ

section General

variable {C : Type 1} [Category.{0} C] [HasLimits C]

/-- The product `M_{s₁} × ⋯ × M_{sₙ}` for a list of sorts `Γ = [s₁, …, sₙ]`. -/
noncomputable def ctxObj {A : Type} (M : A → C) (Γ : List A) : C :=
  ∏ᶜ fun k : Fin Γ.length => M (Γ.get k)

/-- The `k`-th projection of `ctxObj`. -/
noncomputable def ctxπ {A : Type} (M : A → C) (Γ : List A) (k : Fin Γ.length) :
    ctxObj M Γ ⟶ M (Γ.get k) :=
  Pi.π (fun k : Fin Γ.length => M (Γ.get k)) k

/-- The morphism into `ctxObj` with given components. -/
noncomputable def ctxLift {A : Type} (M : A → C) (Γ : List A) {X : C}
    (f : ∀ k : Fin Γ.length, X ⟶ M (Γ.get k)) : X ⟶ ctxObj M Γ :=
  Pi.lift f

/-- The product `h_{s₁} × ⋯ × h_{sₙ}` of a sort-indexed family of morphisms. -/
noncomputable def ctxMap {A : Type} {M N : A → C} (h : ∀ s, M s ⟶ N s) (Γ : List A) :
    ctxObj M Γ ⟶ ctxObj N Γ :=
  ctxLift N Γ fun k => ctxπ M Γ k ≫ h _

/-- The projection `M_s × M_Γ ⟶ M_Γ` which forgets the first variable. -/
noncomputable def ctxTail {A : Type} (M : A → C) (s : A) (Γ : List A) :
    ctxObj M (s :: Γ) ⟶ ctxObj M Γ :=
  ctxLift M Γ fun k => ctxπ M (s :: Γ) k.succ

variable (C) in
/-- A `Σ`-structure in `C` (Definition 3.1). -/
structure Str (S : Signature) where
  /-- the object interpreting a sort -/
  sort : S.Srt → C
  /-- the morphism interpreting a function symbol -/
  fn (f : S.Fn) : ctxObj sort (S.dom f) ⟶ sort (S.cod f)
  /-- the subobject interpreting a relation symbol -/
  rel (r : S.Rel) : Subobject (ctxObj sort (S.ar r))

/-- The interpretation `⟦Γ.t⟧ : M_Γ ⟶ M_s` of a term in context. -/
noncomputable def Term.interp (M : Str C S) {Γ : List S.Srt} :
    ∀ {s : S.Srt}, Term S Γ s → (ctxObj M.sort Γ ⟶ M.sort s)
  | _, .var k => ctxπ M.sort Γ k
  | _, .app f t => ctxLift M.sort (S.dom f) (fun k => (t k).interp M) ≫ M.fn f

open Classical in
/-- The least subobject with a property. Every use below is one for which it exists in any topos
(joins, images, unions); the value `⊤` otherwise is a dummy. -/
noncomputable def least {X : C} (P : Set (Subobject X)) : Subobject X :=
  if h : ∃ A, IsLeast P A then h.choose else ⊤

open Classical in
/-- The greatest subobject with a property. Every use below is one for which it exists in any topos
(Heyting implication, universal quantification); the value `⊤` otherwise is a dummy. -/
noncomputable def greatest {X : C} (P : Set (Subobject X)) : Subobject X :=
  if h : ∃ A, IsGreatest P A then h.choose else ⊤

/-- The interpretation `⟦Γ.φ⟧ ∈ Sub(M_Γ)` of a formula in context (Section 3.1): `⊥`, `⊤`, `∧`,
`∨`, `⇒`, `¬` by the operations of the Heyting algebra `Sub(M_Γ)`, an equation by an equalizer, a
relation by a pullback, and `∃`, `∀` by the left adjoint and the right adjoint of the pullback
`π^* : Sub(M_Γ) → Sub(M_s × M_Γ)`. (The left adjoint sends `A` to the least `B` with `A ≤ π^* B`,
the right adjoint sends `A` to the greatest `B` with `π^* B ≤ A`.) -/
noncomputable def Formula.interp (M : Str C S) :
    ∀ {Γ : List S.Srt}, Formula S Γ → Subobject (ctxObj M.sort Γ)
  | _, .bot => least Set.univ
  | _, .top => ⊤
  | _, .eq t t' => equalizerSubobject (t.interp M) (t'.interp M)
  | _, .rel r t => (Subobject.pullback (ctxLift M.sort (S.ar r) fun k => (t k).interp M)).obj (M.rel r)
  | _, .and φ ψ => φ.interp M ⊓ ψ.interp M
  | _, .or φ ψ => least {B | φ.interp M ≤ B ∧ ψ.interp M ≤ B}
  | _, .imp φ ψ => greatest {B | B ⊓ φ.interp M ≤ ψ.interp M}
  | _, .neg φ => greatest {B | B ⊓ φ.interp M ≤ least Set.univ}
  | Γ, .ex s φ => least {B | φ.interp M ≤ (Subobject.pullback (ctxTail M.sort s Γ)).obj B}
  | Γ, .all s φ => greatest {B | (Subobject.pullback (ctxTail M.sort s Γ)).obj B ≤ φ.interp M}

/-- Kripke–Joyal satisfaction `M ⊧_α Γ.φ` at a generalized element `α : U ⟶ M_Γ`
(Definition 3.3): `α` factors through `⟦Γ.φ⟧`. -/
def Sat (M : Str C S) {Γ : List S.Srt} (φ : Formula S Γ) {U : C} (α : U ⟶ ctxObj M.sort Γ) : Prop :=
  (φ.interp M).Factors α

/-- The product `∏_K M_k` of a family of structures (Proposition 3.2). A relation symbol is
interpreted by the subobject `∏ O_k ↣ (∏ M_k)_Γ`, that is by the greatest subobject which each
projection to `(M_k)_Γ` maps into `O_k`. -/
noncomputable abbrev Str.prod {K : Type} (M : K → Str C S) : Str C S where
  sort s := ∏ᶜ fun k => (M k).sort s
  fn f := Pi.lift fun k =>
    ctxMap (fun s => Pi.π (fun k => (M k).sort s) k) (S.dom f) ≫ (M k).fn f
  rel r := greatest {B | ∀ k,
    B ≤ (Subobject.pullback (ctxMap (fun s => Pi.π (fun k => (M k).sort s) k) (S.ar r))).obj
      ((M k).rel r)}

/-- The canonical projection `p : ∏_{J'} X_j ⟶ ∏_J X_j` for `J ⊆ J'`. -/
noncomputable def restr {I : Type} (X : I → C) {J J' : Set I} (h : J ⊆ J') :
    (∏ᶜ fun j : J' => X j) ⟶ ∏ᶜ fun j : J => X j :=
  Pi.lift fun j => Pi.π (fun j : J' => X j) ⟨j, h j.2⟩

/-- The canonical projection `p_{I,J} : ∏_I X_i ⟶ ∏_J X_j`. -/
noncomputable def restrAll {I : Type} (X : I → C) (J : Set I) :
    (∏ᶜ X) ⟶ ∏ᶜ fun j : J => X j :=
  Pi.lift fun j => Pi.π X j

/-- The diagram `J ↦ ∏_{j ∈ J} X_j`, for `J` in the filter `F` ordered by reverse inclusion
(Definition 2.1). -/
noncomputable abbrev fpDiagram {I : Type} (F : Filter I) (X : I → C) : {J : Set I // J ∈ F}ᵒᵖ ⥤ C where
  obj J := ∏ᶜ fun j : J.unop.1 => X j
  map h := restr X (leOfHom h.unop)
  map_id J := by
    apply Pi.hom_ext; intro j; simp [restr]
  map_comp f g := by
    apply Pi.hom_ext; intro j; simp [restr]

/-- A filtered product `∏_F M` of a family of structures (Definition 2.1, Section 4.2): a structure
`str` with maps `μ_J : ∏_J M_j → str` for `J ∈ F` such that
* on each sort, `str` is the colimit of `J ↦ ∏_J (M_j)_s`,
* the maps `μ_J` commute with the function symbols,
* the interpretation of a relation symbol is the filtered colimit (union) of the
  interpretations in the `∏_J M_j`: the least subobject through which they all factor.
These conditions determine `str` up to isomorphism. -/
structure FilteredProduct {I : Type} (M : I → Str C S) (F : Filter I) where
  /-- the structure `∏_F M` -/
  str : Str C S
  /-- the maps `μ_J`, natural in `J` -/
  μ (s : S.Srt) : fpDiagram F (fun i => (M i).sort s) ⟶ (Functor.const _).obj (str.sort s)
  isColimit (s : S.Srt) : Nonempty (IsColimit (Cocone.mk _ (μ s)))
  fn_comp (J : {J : Set I // J ∈ F}) (f : S.Fn) :
    ctxMap (N := str.sort) (fun s => (μ s).app (op J)) (S.dom f) ≫ str.fn f =
      (Str.prod fun j : J.1 => M j).fn f ≫ (μ (S.cod f)).app (op J)
  rel_isLeast (r : S.Rel) : IsLeast {B | ∀ J : {J : Set I // J ∈ F},
    (Str.prod fun j : J.1 => M j).rel r ≤
      (Subobject.pullback (ctxMap (N := str.sort) (fun s => (μ s).app (op J)) (S.ar r))).obj B}
    (str.rel r)

/-- The canonical map `μ_I : ∏_I M_i → ∏_F M` on the sort `s`. -/
noncomputable def FilteredProduct.quot {I : Type} {M : I → Str C S} {F : Filter I}
    (N : FilteredProduct M F) (s : S.Srt) : (Str.prod M).sort s ⟶ N.str.sort s :=
  restrAll (fun i => (M i).sort s) Set.univ ≫ (N.μ s).app (op ⟨Set.univ, Filter.univ_mem⟩)

variable (C) in
/-- Łoś's property for full first-order logic (Definition 4.22): for every signature, every family
of internally inhabited structures (`M_s → 1` is an epimorphism for every sort), every ultrafilter,
every formula in context and every global element `α : 1 ⟶ (∏_I M_i)_Γ`, the filtered product
satisfies the formula at `μ_I ∘ α` iff the set of the `i` such that `M_i` satisfies it at
`p_i ∘ α` belongs to the ultrafilter. -/
def LosProperty : Prop :=
  ∀ (S : Signature) (I : Type) (M : I → Str C S),
    (∀ i s, Epi (terminal.from ((M i).sort s))) →
    ∀ (F : Ultrafilter I) (N : FilteredProduct M (F : Filter I)) (Γ : List S.Srt)
      (φ : Formula S Γ) (α : ⊤_ C ⟶ ctxObj (Str.prod M).sort Γ),
      Sat N.str φ (α ≫ ctxMap N.quot Γ) ↔
        {i | Sat (M i) φ (α ≫ ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Γ)} ∈ F

/-- `t : Ω₀ ⟶ Ω` is a subobject classifier: a monomorphism such that for every monomorphism
`m : U ⟶ X` there is a unique `χ : X ⟶ Ω` for which `m` is a pullback of `t` along `χ`. -/
def IsClassifier {D : Type*} [Category D] {Ω₀ Ω : D} (t : Ω₀ ⟶ Ω) : Prop :=
  Mono t ∧ ∀ {U X : D} (m : U ⟶ X) [Mono m], ∃! χ : X ⟶ Ω, ∃ χ₀ : U ⟶ Ω₀, IsPullback m χ₀ χ t

/-- A logical point of a topos `C`, given by its inverse image functor `p^* : C ⥤ Set`
(Section 4.4): `p^*` preserves finite limits and has a right adjoint (so it is the inverse image of
a geometric morphism), and it preserves the subobject classifier and exponentials. -/
structure IsLogicalPoint [CartesianMonoidalCategory C] [MonoidalClosed C] (p : C ⥤ Type) : Prop where
  lex : PreservesFiniteLimits p
  leftAdjoint : p.IsLeftAdjoint
  classifier : ∀ {Ω₀ Ω : C} (t : Ω₀ ⟶ Ω), IsClassifier t → IsClassifier (p.map t)
  exponentials : ∀ A B : C, IsIso ((expComparison p A).app B)

variable (C) in
/-- `C` admits a conservative family of logical points commuting with filtered colimits. -/
def HasConservativeLogicalPoints [CartesianMonoidalCategory C] [MonoidalClosed C] : Prop :=
  ∃ P : Set (C ⥤ Type),
    (∀ p ∈ P, IsLogicalPoint p ∧ PreservesFilteredColimits p) ∧
    ∀ {X Y : C} (f : X ⟶ Y), (∀ p ∈ P, IsIso (p.map f)) → IsIso f

end General

/-- Conjecture 4.25 of M. Aiguier and R. Pascual, "How Far Does Łoś's Theorem Extend To
Kripke–Joyal Semantics?" (arXiv:2411.11766v2): Łoś's property for full first-order logic holds in a
locally presentable topos `C` if and only if `C` admits a conservative family of logical points
commuting with filtered colimits. (A topos is a finitely complete cartesian closed category with a
subobject classifier; `HasLimits C` is automatic for a locally presentable category.) -/
def Statement : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [IsLocallyPresentable.{0} C] [HasLimits C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasSubobjectClassifier C],
    LosProperty C ↔ HasConservativeLogicalPoints C

/-! ### Subobjects of set-valued functors, elementwise -/

section Presheaf

variable {J : Type} [SmallCategory J]

/-- The element `x ∈ X(d)` belongs to the subobject `A`. -/
def Mem {X : J ⥤ Type} (A : Subobject X) (d : J) (x : X.obj d) : Prop :=
  x ∈ ((Subfunctor.orderIsoSubobject X).symm A).obj d

lemma mem_iff {X : J ⥤ Type} (A : Subobject X) (d : J) (x : X.obj d) :
    Mem A d x ↔ ∃ y, A.arrow.app d y = x := Iff.rfl

lemma le_iff_mem {X : J ⥤ Type} (A B : Subobject X) :
    A ≤ B ↔ ∀ d x, Mem A d x → Mem B d x := by
  rw [← (Subfunctor.orderIsoSubobject X).symm.le_iff_le]
  rfl

lemma Mem.map {X : J ⥤ Type} {A : Subobject X} {d e : J} (f : d ⟶ e) {x : X.obj d}
    (h : Mem A d x) : Mem A e (X.map f x) :=
  ((Subfunctor.orderIsoSubobject X).symm A).map f h

lemma exists_sub {X : J ⥤ Type} (P : ∀ d, X.obj d → Prop)
    (hP : ∀ d e (f : d ⟶ e) x, P d x → P e (X.map f x)) :
    ∃ A : Subobject X, ∀ d x, Mem A d x ↔ P d x := by
  refine ⟨Subfunctor.orderIsoSubobject X ⟨fun d => {x | P d x}, ?_⟩, fun d x => ?_⟩
  · intro d e f x hx
    exact hP d e f x hx
  · unfold Mem
    rw [OrderIso.symm_apply_apply]
    rfl

lemma mem_pullback {X Y : J ⥤ Type} (f : X ⟶ Y) (A : Subobject Y) (d : J) (x : X.obj d) :
    Mem ((Subobject.pullback f).obj A) d x ↔ Mem A d (f.app d x) := by
  rw [mem_iff, mem_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(Subobject.pullbackπ f A).app d y, ?_⟩
    have := congr($(NatTrans.congr_app (Subobject.isPullback f A).w d) y)
    simpa using this
  · rintro ⟨y, hy⟩
    have h := (Subobject.isPullback f A).map ((evaluation J Type).obj d)
    obtain ⟨z, _, hz⟩ := (Types.exists_of_isPullback h y x hy)
    exact ⟨z, hz⟩

lemma factors_iff_mem {X Y : J ⥤ Type} (f : X ⟶ Y) (A : Subobject Y) :
    A.Factors f ↔ ∀ d x, Mem A d (f.app d x) := by
  constructor
  · intro h d x
    rw [mem_iff]
    refine ⟨(A.factorThru f h).app d x, ?_⟩
    exact congr($(NatTrans.congr_app (A.factorThru_arrow f h) d) x)
  · intro h
    have hr : (Subfunctor.range f) ≤ Subfunctor.range A.arrow := by
      rintro d _ ⟨x, rfl⟩
      exact h d x
    have hA := Subfunctor.subobjectMk_range_arrow A
    rw [← hA]
    rw [Subobject.mk_factors_iff]
    exact ⟨Subfunctor.lift f hr, Subfunctor.lift_ι f hr⟩

lemma least_eq {X : J ⥤ Type} {P : Set (Subobject X)} {A : Subobject X} (h : IsLeast P A) :
    least P = A := by
  have h' : ∃ A, IsLeast P A := ⟨A, h⟩
  unfold least
  rw [dite_eq_left h']
  exact h'.choose_spec.unique h

lemma greatest_eq {X : J ⥤ Type} {P : Set (Subobject X)} {A : Subobject X} (h : IsGreatest P A) :
    greatest P = A := by
  have h' : ∃ A, IsGreatest P A := ⟨A, h⟩
  unfold greatest
  rw [dite_eq_left h']
  exact h'.choose_spec.unique h

lemma mem_top {X : J ⥤ Type} (d : J) (x : X.obj d) : Mem (⊤ : Subobject X) d x := by
  obtain ⟨A, hA⟩ := exists_sub (X := X) (fun _ _ => True) (by simp)
  exact (le_iff_mem A ⊤).1 le_top d x ((hA d x).2 trivial)

lemma mem_bot {X : J ⥤ Type} (d : J) (x : X.obj d) :
    ¬ Mem (least (Set.univ : Set (Subobject X))) d x := by
  obtain ⟨A, hA⟩ := exists_sub (X := X) (fun _ _ => False) (by simp)
  rw [least_eq (A := A) ⟨trivial, fun B _ => (le_iff_mem _ _).2 fun d x h => ((hA d x).1 h).elim⟩]
  simp [hA]

lemma mem_inf {X : J ⥤ Type} (A B : Subobject X) (d : J) (x : X.obj d) :
    Mem (A ⊓ B) d x ↔ Mem A d x ∧ Mem B d x := by
  obtain ⟨D, hD⟩ := exists_sub (X := X) (fun d x => Mem A d x ∧ Mem B d x)
    (fun d e f x h => ⟨h.1.map f, h.2.map f⟩)
  constructor
  · intro h
    exact ⟨(le_iff_mem _ _).1 inf_le_left d x h, (le_iff_mem _ _).1 inf_le_right d x h⟩
  · intro h
    refine (le_iff_mem D (A ⊓ B)).1 (le_inf ?_ ?_) d x ((hD d x).2 h)
    · exact (le_iff_mem _ _).2 fun d x h => ((hD d x).1 h).1
    · exact (le_iff_mem _ _).2 fun d x h => ((hD d x).1 h).2

lemma mem_sup {X : J ⥤ Type} (A B : Subobject X) (d : J) (x : X.obj d) :
    Mem (least {D | A ≤ D ∧ B ≤ D}) d x ↔ Mem A d x ∨ Mem B d x := by
  obtain ⟨D, hD⟩ := exists_sub (X := X) (fun d x => Mem A d x ∨ Mem B d x)
    (fun d e f x h => h.imp (fun h => h.map f) (fun h => h.map f))
  rw [least_eq (A := D), hD]
  refine ⟨⟨(le_iff_mem _ _).2 fun d x h => (hD d x).2 (Or.inl h),
    (le_iff_mem _ _).2 fun d x h => (hD d x).2 (Or.inr h)⟩, fun E hE => (le_iff_mem _ _).2 ?_⟩
  intro d x h
  rcases (hD d x).1 h with h | h
  · exact (le_iff_mem _ _).1 hE.1 d x h
  · exact (le_iff_mem _ _).1 hE.2 d x h

lemma mem_himp {X : J ⥤ Type} (A B : Subobject X) (d : J) (x : X.obj d) :
    Mem (greatest {D | D ⊓ A ≤ B}) d x ↔
      ∀ e (f : d ⟶ e), Mem A e (X.map f x) → Mem B e (X.map f x) := by
  obtain ⟨D, hD⟩ := exists_sub (X := X)
    (fun d x => ∀ e (f : d ⟶ e), Mem A e (X.map f x) → Mem B e (X.map f x))
    (fun d e f x h e' f' => by
      have := h e' (f ≫ f')
      simpa using this)
  rw [greatest_eq (A := D), hD]
  refine ⟨(le_iff_mem _ _).2 fun d x h => ?_, fun E hE => (le_iff_mem _ _).2 fun d x h => ?_⟩
  · rw [mem_inf] at h
    have := (hD d x).1 h.1 d (𝟙 d)
    simp only [Functor.map_id_apply] at this
    exact this h.2
  · refine (hD d x).2 fun e f hA => (le_iff_mem _ _).1 hE e _ ((mem_inf _ _ _ _).2 ⟨h.map f, hA⟩)

lemma mem_ex {X Y : J ⥤ Type} (π : X ⟶ Y) (A : Subobject X) (d : J) (y : Y.obj d) :
    Mem (least {B | A ≤ (Subobject.pullback π).obj B}) d y ↔ ∃ x, π.app d x = y ∧ Mem A d x := by
  obtain ⟨D, hD⟩ := exists_sub (X := Y) (fun d y => ∃ x, π.app d x = y ∧ Mem A d x)
    (by
      rintro d e f _ ⟨x, rfl, h⟩
      exact ⟨X.map f x, NatTrans.naturality_apply π f x, h.map f⟩)
  rw [least_eq (A := D), hD]
  refine ⟨(le_iff_mem _ _).2 fun d x h => ?_, fun E hE => (le_iff_mem _ _).2 fun d y h => ?_⟩
  · rw [mem_pullback]
    exact (hD _ _).2 ⟨x, rfl, h⟩
  · obtain ⟨x, hx, h'⟩ := (hD _ _).1 h
    rw [← hx]
    exact (mem_pullback _ _ _ _).1 ((le_iff_mem _ _).1 hE d x h')

lemma mem_all {X Y : J ⥤ Type} (π : X ⟶ Y) (A : Subobject X) (d : J) (y : Y.obj d) :
    Mem (greatest {B | (Subobject.pullback π).obj B ≤ A}) d y ↔
      ∀ e (f : d ⟶ e) x, π.app e x = Y.map f y → Mem A e x := by
  obtain ⟨D, hD⟩ := exists_sub (X := Y)
    (fun d y => ∀ e (f : d ⟶ e) x, π.app e x = Y.map f y → Mem A e x)
    (fun d e f y h e' f' x hx => h e' (f ≫ f') x (by simpa using hx))
  rw [greatest_eq (A := D), hD]
  refine ⟨(le_iff_mem _ _).2 fun d x h => ?_, fun E hE => (le_iff_mem _ _).2 fun d y h => ?_⟩
  · rw [mem_pullback] at h
    exact (hD _ _).1 h d (𝟙 d) x (by simp)
  · refine (hD _ _).2 fun e f x hx => (le_iff_mem _ _).1 hE e x ?_
    rw [mem_pullback, hx]
    exact h.map f

lemma mem_equalizer {X Y : J ⥤ Type} (f g : X ⟶ Y) (d : J) (x : X.obj d) :
    Mem (equalizerSubobject f g) d x ↔ f.app d x = g.app d x := by
  constructor
  · rintro ⟨y, rfl⟩
    have := congr($(NatTrans.congr_app (equalizerSubobject_arrow_comp f g) d) y)
    simpa using this
  · intro h
    obtain ⟨D, hD⟩ := exists_sub (X := X) (fun d x => f.app d x = g.app d x)
      (fun d e u x h => by
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h])
    have : D ≤ equalizerSubobject f g := by
      have h1 : D.arrow ≫ f = D.arrow ≫ g := by
        ext e y
        exact (hD e _).1 ⟨y, rfl⟩
      exact Subobject.le_of_comm ((equalizerSubobject f g).factorThru D.arrow
          ((equalizerSubobject_factors_iff f g D.arrow).2 h1)) (by simp)
    exact (le_iff_mem _ _).1 this d x ((hD d x).2 h)

/-! ### Products, elementwise -/

lemma pi_ext {K : Type} (Z : K → J ⥤ Type) (d : J) (x y : (∏ᶜ Z).obj d)
    (h : ∀ k, (Pi.π Z k).app d x = (Pi.π Z k).app d y) : x = y := by
  have : coyonedaEquiv.symm x = coyonedaEquiv.symm y := by
    apply Pi.hom_ext
    intro k
    apply coyonedaEquiv.injective
    rw [coyonedaEquiv_comp, coyonedaEquiv_comp]
    simpa using h k
  exact coyonedaEquiv.symm.injective this

lemma pi_mk {K : Type} (Z : K → J ⥤ Type) (d : J) (z : ∀ k, (Z k).obj d) :
    ∃ x : (∏ᶜ Z).obj d, ∀ k, (Pi.π Z k).app d x = z k := by
  refine ⟨coyonedaEquiv (Pi.lift fun k => coyonedaEquiv.symm (z k)), fun k => ?_⟩
  rw [← coyonedaEquiv_comp, show Pi.lift _ ≫ Pi.π Z k = _ from limit.lift_π _ _, Fan.mk_π_app, Equiv.apply_symm_apply]

lemma lift_app {K : Type} (Z : K → J ⥤ Type) {X : J ⥤ Type} (f : ∀ k, X ⟶ Z k) (d : J)
    (x : X.obj d) (k : K) : (Pi.π Z k).app d ((Pi.lift f).app d x) = (f k).app d x := by
  have h : Pi.lift f ≫ Pi.π Z k = f k := by simp
  exact congr($(NatTrans.congr_app h d) x)

variable {A : Type}

lemma ctx_ext (M : A → J ⥤ Type) (Γ : List A) (d : J) (x y : (ctxObj M Γ).obj d)
    (h : ∀ k, (ctxπ M Γ k).app d x = (ctxπ M Γ k).app d y) : x = y :=
  pi_ext _ d x y h

lemma ctx_mk (M : A → J ⥤ Type) (Γ : List A) (d : J) (z : ∀ k : Fin Γ.length, (M (Γ.get k)).obj d) :
    ∃ x : (ctxObj M Γ).obj d, ∀ k, (ctxπ M Γ k).app d x = z k :=
  pi_mk _ d z

lemma ctxLift_app (M : A → J ⥤ Type) (Γ : List A) {X : J ⥤ Type}
    (f : ∀ k : Fin Γ.length, X ⟶ M (Γ.get k)) (d : J) (x : X.obj d) (k : Fin Γ.length) :
    (ctxπ M Γ k).app d ((ctxLift M Γ f).app d x) = (f k).app d x :=
  lift_app _ f d x k

lemma ctxMap_app {M N : A → J ⥤ Type} (h : ∀ s, M s ⟶ N s) (Γ : List A) (d : J)
    (x : (ctxObj M Γ).obj d) (k : Fin Γ.length) :
    (ctxπ N Γ k).app d ((ctxMap h Γ).app d x) = (h _).app d ((ctxπ M Γ k).app d x) := by
  unfold ctxMap
  rw [ctxLift_app]; rfl

lemma ctxTail_app (M : A → J ⥤ Type) (s : A) (Γ : List A) (d : J)
    (x : (ctxObj M (s :: Γ)).obj d) (k : Fin Γ.length) :
    (ctxπ M Γ k).app d ((ctxTail M s Γ).app d x) = (ctxπ M (s :: Γ) k.succ).app d x := by
  unfold ctxTail
  rw [ctxLift_app]

lemma ctxMap_tail {M N : A → J ⥤ Type} (h : ∀ s, M s ⟶ N s) (s : A) (Γ : List A) (d : J)
    (x : (ctxObj M (s :: Γ)).obj d) :
    (ctxTail N s Γ).app d ((ctxMap h (s :: Γ)).app d x) =
      (ctxMap h Γ).app d ((ctxTail M s Γ).app d x) := by
  apply ctx_ext
  intro k
  rw [ctxTail_app, ctxMap_app, ctxMap_app, ctxTail_app]; rfl

lemma cons_mk (M : A → J ⥤ Type) (s : A) (Γ : List A) (d : J) (a : (M s).obj d)
    (x : (ctxObj M Γ).obj d) :
    ∃ z : (ctxObj M (s :: Γ)).obj d, (ctxTail M s Γ).app d z = x ∧
      (ctxπ M (s :: Γ) ⟨0, by simp⟩).app d z = a := by
  obtain ⟨z, hz⟩ := ctx_mk M (s :: Γ) d
    (Fin.cons (α := fun k : Fin (Γ.length + 1) => (M ((s :: Γ).get k)).obj d) a
      (fun k => (ctxπ M Γ k).app d x))
  refine ⟨z, ?_, by rw [hz]; rfl⟩
  apply ctx_ext
  intro k
  rw [ctxTail_app, hz]; rfl

lemma cons_ext (M : A → J ⥤ Type) (s : A) (Γ : List A) (d : J)
    (x y : (ctxObj M (s :: Γ)).obj d)
    (h : (ctxTail M s Γ).app d x = (ctxTail M s Γ).app d y)
    (h0 : (ctxπ M (s :: Γ) ⟨0, by simp⟩).app d x = (ctxπ M (s :: Γ) ⟨0, by simp⟩).app d y) :
    x = y := by
  apply ctx_ext
  intro k
  refine Fin.cases h0 (fun k => ?_) k
  have := congrArg ((ctxπ M Γ k).app d) h
  rw [ctxTail_app, ctxTail_app] at this
  exact this

end Presheaf
/-! ### Filtered products, elementwise -/

section Los

variable {J : Type} [SmallCategory J]

lemma nat_ext {X Y : J ⥤ Type} {f g : X ⟶ Y} (h : ∀ d x, f.app d x = g.app d x) : f = g := by
  ext d x
  exact h d x

lemma interp_hom {M N : Str (J ⥤ Type) S} (h : ∀ s, M.sort s ⟶ N.sort s)
    (hf : ∀ f, ctxMap h (S.dom f) ≫ N.fn f = M.fn f ≫ h (S.cod f)) {Γ : List S.Srt} :
    ∀ {s : S.Srt} (t : Term S Γ s) (d : J) (x : (ctxObj M.sort Γ).obj d),
      (t.interp N).app d ((ctxMap h Γ).app d x) = (h s).app d ((t.interp M).app d x)
  | _, .var k, d, x => by
    unfold Term.interp
    exact ctxMap_app h Γ d x k
  | _, .app f t, d, x => by
    unfold Term.interp
    have h1 : (ctxLift N.sort (S.dom f) fun k => (t k).interp N).app d ((ctxMap h Γ).app d x) =
        (ctxMap h (S.dom f)).app d
          ((ctxLift M.sort (S.dom f) fun k => (t k).interp M).app d x) := by
      apply ctx_ext
      intro k
      rw [ctxLift_app, ctxMap_app, ctxLift_app, interp_hom h hf (t k)]
    have h2 := congr($(NatTrans.congr_app (hf f) d)
      ((ctxLift M.sort (S.dom f) fun k => (t k).interp M).app d x))
    simp only [NatTrans.comp_app, comp_apply] at h2 ⊢
    rw [h1, h2]

lemma tuple_hom {M N : Str (J ⥤ Type) S} (h : ∀ s, M.sort s ⟶ N.sort s)
    (hf : ∀ f, ctxMap h (S.dom f) ≫ N.fn f = M.fn f ≫ h (S.cod f)) {Γ Δ : List S.Srt}
    (t : ∀ k : Fin Δ.length, Term S Γ (Δ.get k)) (d : J) (x : (ctxObj M.sort Γ).obj d) :
    (ctxLift N.sort Δ fun k => (t k).interp N).app d ((ctxMap h Γ).app d x) =
      (ctxMap h Δ).app d ((ctxLift M.sort Δ fun k => (t k).interp M).app d x) := by
  apply ctx_ext
  intro k
  rw [ctxLift_app, ctxMap_app, ctxLift_app, interp_hom h hf (t k)]

lemma mem_prod_rel {K : Type} (M : K → Str (J ⥤ Type) S) (r : S.Rel) (d : J)
    (x : (ctxObj (Str.prod M).sort (S.ar r)).obj d) :
    Mem ((Str.prod M).rel r) d x ↔
      ∀ k, Mem ((M k).rel r) d
        ((ctxMap (fun s => Pi.π (fun k => (M k).sort s) k) (S.ar r)).app d x) := by
  obtain ⟨D, hD⟩ := exists_sub (X := ctxObj (Str.prod M).sort (S.ar r))
    (fun d x => ∀ k, Mem ((M k).rel r) d
        ((ctxMap (fun s => Pi.π (fun k => (M k).sort s) k) (S.ar r)).app d x))
    (fun d e f x h k => by
      have := (h k).map f
      rwa [← NatTrans.naturality_apply] at this)
  have : (Str.prod M).rel r = D := by
    apply greatest_eq
    refine ⟨fun k => (le_iff_mem _ _).2 fun d x h => ?_,
      fun E hE => (le_iff_mem _ _).2 fun d x h => ?_⟩
    · rw [mem_pullback]
      exact (hD _ _).1 h k
    · refine (hD _ _).2 fun k => ?_
      have := (le_iff_mem _ _).1 (hE k) d x h
      rwa [mem_pullback] at this
  rw [this, hD]

instance {I : Type} (F : Filter I) : IsCofiltered {J : Set I // J ∈ F} := by
  have : Nonempty {J : Set I // J ∈ F} := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
  have : IsCodirectedOrder {J : Set I // J ∈ F} :=
    ⟨fun a b => ⟨⟨a.1 ∩ b.1, Filter.inter_mem a.2 b.2⟩, Set.inter_subset_left,
      Set.inter_subset_right⟩⟩
  infer_instance

variable {I : Type} {M : I → Str (J ⥤ Type) S} {F : Filter I} (N : FilteredProduct M F)

lemma restrAll_app (X : I → J ⥤ Type) (U : Set I) (d : J) (a : (∏ᶜ X).obj d) (j : U) :
    (Pi.π (fun j : U => X j) j).app d ((restrAll X U).app d a) = (Pi.π X j).app d a := by
  unfold restrAll
  rw [lift_app]

lemma restrAll_surj (X : I → J ⥤ Type) (U : Set I) (d : J) (hX : ∀ i, Nonempty ((X i).obj d))
    (b : (∏ᶜ fun j : U => X j).obj d) : ∃ a, (restrAll X U).app d a = b := by
  classical
  obtain ⟨a, ha⟩ := pi_mk X d (fun i => if h : i ∈ U then
    (Pi.π (fun j : U => X j) ⟨i, h⟩).app d b else (hX i).some)
  refine ⟨a, pi_ext _ _ _ _ fun j => ?_⟩
  rw [restrAll_app, ha]
  simp

lemma restrAll_sort (M : I → Str (J ⥤ Type) S) (s : S.Srt) (U : Set I) (d : J)
    (a : ((Str.prod M).sort s).obj d) (j : U) :
    (Pi.π (fun j : U => (M j).sort s) j).app d ((restrAll (fun i => (M i).sort s) U).app d a) =
      (Pi.π (fun i => (M i).sort s) j).app d a :=
  restrAll_app (fun i => (M i).sort s) U d a j

/-- `μ_I = μ_U ∘ p_{I,U}`. -/
lemma quot_eq_μ (U : {U : Set I // U ∈ F}) (s : S.Srt) :
    N.quot s = restrAll (fun i => (M i).sort s) U.1 ≫ (N.μ s).app (op U) := by
  have h := (N.μ s).naturality (X := op ⟨Set.univ, Filter.univ_mem⟩) (Y := op U)
    (homOfLE (Set.subset_univ _)).op
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h
  unfold FilteredProduct.quot
  rw [← h, ← Category.assoc]
  congr 1
  apply Pi.hom_ext
  intro j
  simp [restrAll, restr]

lemma quot_eq_iff (s : S.Srt) (d : J) (a b : ((Str.prod M).sort s).obj d) :
    (N.quot s).app d a = (N.quot s).app d b ↔
      ∀ᶠ i in F, (Pi.π (fun i => (M i).sort s) i).app d a =
        (Pi.π (fun i => (M i).sort s) i).app d b := by
  constructor
  · intro h
    have hc := isColimitOfPreserves ((evaluation J Type).obj d) (N.isColimit s).some
    let R : ((Str.prod M).sort s).obj d →
        ((fpDiagram F fun i => (M i).sort s) ⋙ (evaluation J Type).obj d).obj
          (op ⟨Set.univ, Filter.univ_mem⟩) :=
      fun c => (restrAll (fun i => (M i).sort s) Set.univ).app d c
    obtain ⟨U, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (R a) (R b)).1 h
    filter_upwards [U.unop.2] with i hi
    have h2 := congrArg ((Pi.π (fun j : U.unop.1 => (M j).sort s) ⟨i, hi⟩).app d) hf
    have key : ∀ c : ((Str.prod M).sort s).obj d,
        (Pi.π (fun j : U.unop.1 => (M j).sort s) ⟨i, hi⟩).app d
          ((restr (J := U.unop.1) (J' := Set.univ) (fun i => (M i).sort s) (Set.subset_univ _)).app d
            ((restrAll (fun i => (M i).sort s) Set.univ).app d c)) =
        (Pi.π (fun i => (M i).sort s) i).app d c := by
      intro c
      unfold restr
      rw [lift_app]
      exact restrAll_sort M s Set.univ d c ⟨i, trivial⟩
    rw [← key a, ← key b]
    exact h2
  · intro h
    obtain ⟨U, hU⟩ : ∃ U : {U : Set I // U ∈ F}, ∀ i ∈ U.1,
        (Pi.π (fun i => (M i).sort s) i).app d a = (Pi.π (fun i => (M i).sort s) i).app d b :=
      ⟨⟨_, h⟩, fun i hi => hi⟩
    rw [quot_eq_μ N U s]
    refine congrArg (((N.μ s).app (op U)).app d) (?_ : (restrAll (fun i => (M i).sort s) U.1).app d a =
      (restrAll (fun i => (M i).sort s) U.1).app d b)
    apply pi_ext
    intro j
    rw [restrAll_sort, restrAll_sort]
    exact hU j.1 j.2

lemma quot_surj (hM : ∀ i s d, Nonempty (((M i).sort s).obj d)) (s : S.Srt) (d : J)
    (y : (N.str.sort s).obj d) : ∃ a, (N.quot s).app d a = y := by
  have hc := isColimitOfPreserves ((evaluation J Type).obj d) (N.isColimit s).some
  obtain ⟨U, b, hb⟩ := Types.jointly_surjective _ hc y
  obtain ⟨a, ha⟩ := restrAll_surj (fun i => (M i).sort s) U.unop.1 d (fun i => hM i s d) b
  refine ⟨a, ?_⟩
  rw [quot_eq_μ N U.unop s]
  exact (congrArg (((N.μ s).app U).app d) ha).trans hb

lemma quot_fn (f : S.Fn) :
    ctxMap N.quot (S.dom f) ≫ N.str.fn f = (Str.prod M).fn f ≫ N.quot (S.cod f) := by
  apply nat_ext
  intro d x
  have h := N.fn_comp ⟨Set.univ, Filter.univ_mem⟩ f
  have h2 := congr($(NatTrans.congr_app h d)
    ((ctxMap (fun s => restrAll (fun i => (M i).sort s) Set.univ) (S.dom f)).app d x))
  have h3 : (ctxMap N.quot (S.dom f)).app d x =
      (ctxMap (N := N.str.sort) (fun s => (N.μ s).app (op ⟨Set.univ, Filter.univ_mem⟩))
        (S.dom f)).app d
        ((ctxMap (fun s => restrAll (fun i => (M i).sort s) Set.univ) (S.dom f)).app d x) := by
    apply ctx_ext
    intro k
    rw [ctxMap_app, ctxMap_app, ctxMap_app]; rfl
  refine (congrArg ((N.str.fn f).app d) h3).trans (h2.trans ?_)
  refine congrArg (((N.μ _).app (op ⟨Set.univ, Filter.univ_mem⟩)).app d)
    (?_ : ((Str.prod fun j : (Set.univ : Set I) => M j).fn f).app d _ =
      (restrAll (fun i => (M i).sort (S.cod f)) Set.univ).app d (((Str.prod M).fn f).app d x))
  apply pi_ext
  intro j
  refine Eq.trans ?_ (restrAll_sort M _ Set.univ d _ j).symm
  rw [lift_app, lift_app]
  refine congrArg (((M j).fn f).app d) (?_ :
    (ctxMap (fun s => Pi.π (fun k : (Set.univ : Set I) => (M k).sort s) j) (S.dom f)).app d _ =
      (ctxMap (fun s => Pi.π (fun k => (M k).sort s) j.1) (S.dom f)).app d x)
  apply ctx_ext
  intro k
  rw [ctxMap_app, ctxMap_app, ctxMap_app, restrAll_sort]

lemma proj_fn (i : I) (f : S.Fn) :
    ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) (S.dom f) ≫ (M i).fn f =
      (Str.prod M).fn f ≫ Pi.π (fun i => (M i).sort (S.cod f)) i := by
  unfold Str.prod
  simp

lemma mem_rel (hM : ∀ i s d, Nonempty (((M i).sort s).obj d)) (r : S.Rel) (d : J)
    (x : (ctxObj (Str.prod M).sort (S.ar r)).obj d) :
    Mem (N.str.rel r) d ((ctxMap N.quot (S.ar r)).app d x) ↔
      ∀ᶠ i in F, Mem ((M i).rel r) d
        ((ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) (S.ar r)).app d x) := by
  obtain ⟨D, hD⟩ := exists_sub (X := ctxObj N.str.sort (S.ar r))
    (fun d y => ∃ (U : {U : Set I // U ∈ F}) (o : _),
      Mem ((Str.prod fun j : U.1 => M j).rel r) d o ∧
      (ctxMap (N := N.str.sort) (fun s => (N.μ s).app (op U)) (S.ar r)).app d o = y)
    (by
      rintro d e f _ ⟨U, o, h, rfl⟩
      exact ⟨U, _, h.map f, NatTrans.naturality_apply
        (ctxMap (N := N.str.sort) (fun s => (N.μ s).app (op U)) (S.ar r)) f o⟩)
  have hND : N.str.rel r = D := by
    refine (N.rel_isLeast r).unique ⟨fun U => (le_iff_mem _ _).2 fun d o h => ?_,
      fun E hE => (le_iff_mem _ _).2 fun d y h => ?_⟩
    · rw [mem_pullback]
      exact (hD _ _).2 ⟨U, o, h, rfl⟩
    · obtain ⟨U, o, h, hy⟩ := (hD _ _).1 h
      have := (le_iff_mem _ _).1 (hE U) d o h
      rw [mem_pullback, hy] at this
      exact this
  rw [hND, hD]
  constructor
  · rintro ⟨U, o, ho, hxo⟩
    rw [mem_prod_rel] at ho
    have h1 : ∀ k : Fin (S.ar r).length, ∀ᶠ i in F, ∀ hi : i ∈ U.1,
        (Pi.π (fun i => (M i).sort ((S.ar r).get k)) i).app d
          ((ctxπ (Str.prod M).sort (S.ar r) k).app d x) =
        (Pi.π (fun j : U.1 => (M j).sort ((S.ar r).get k)) ⟨i, hi⟩).app d
          ((ctxπ (Str.prod fun j : U.1 => M j).sort (S.ar r) k).app d o) := by
      intro k
      obtain ⟨a, ha⟩ := restrAll_surj (fun i => (M i).sort ((S.ar r).get k)) U.1 d
        (fun i => hM i _ d) ((ctxπ (Str.prod fun j : U.1 => M j).sort (S.ar r) k).app d o)
      have h2 := congrArg ((ctxπ N.str.sort (S.ar r) k).app d) hxo
      rw [ctxMap_app, ctxMap_app, ← ha] at h2
      have h3 : (N.quot _).app d a = (N.quot _).app d ((ctxπ (Str.prod M).sort (S.ar r) k).app d x) := by
        refine Eq.trans ?_ h2
        rw [quot_eq_μ N U]; rfl
      filter_upwards [(quot_eq_iff N _ d _ _).1 h3] with i hi hiU
      rw [← hi, ← ha, restrAll_sort]
    filter_upwards [Filter.eventually_all.2 h1, U.2] with i hi hiU
    have h4 := ho ⟨i, hiU⟩
    convert h4 using 1
    apply ctx_ext
    intro k
    rw [ctxMap_app, ctxMap_app]
    exact hi k hiU
  · intro h
    obtain ⟨U, hU⟩ : ∃ U : {U : Set I // U ∈ F}, ∀ i ∈ U.1, Mem ((M i).rel r) d
        ((ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) (S.ar r)).app d x) :=
      ⟨⟨_, h⟩, fun i hi => hi⟩
    refine ⟨U, (ctxMap (fun s => restrAll (fun i => (M i).sort s) U.1) (S.ar r)).app d x, ?_, ?_⟩
    · rw [mem_prod_rel]
      rintro ⟨i, hi⟩
      convert hU i hi using 1
      apply ctx_ext
      intro k
      rw [ctxMap_app, ctxMap_app, ctxMap_app, restrAll_sort]
    · apply ctx_ext
      intro k
      rw [ctxMap_app, ctxMap_app, ctxMap_app, quot_eq_μ N U]; rfl

/-! ### Filtered products of structures exist -/

lemma restr_sort (M : I → Str (J ⥤ Type) S) (s : S.Srt) {U V : Set I} (h : U ⊆ V) (d : J)
    (a : ((Str.prod fun j : V => M j).sort s).obj d) (j : U) :
    (Pi.π (fun j : U => (M j).sort s) j).app d ((restr (fun i => (M i).sort s) h).app d a) =
      (Pi.π (fun j : V => (M j).sort s) ⟨j, h j.2⟩).app d a := by
  unfold restr
  exact lift_app (fun j : U => (M j).sort s) _ d a j

lemma restr_fn (M : I → Str (J ⥤ Type) S) (f : S.Fn) {U V : Set I} (h : U ⊆ V) (d : J)
    (o : (ctxObj (Str.prod fun j : V => M j).sort (S.dom f)).obj d) :
    ((Str.prod fun j : U => M j).fn f).app d
        ((ctxMap (fun s => restr (fun i => (M i).sort s) h) (S.dom f)).app d o) =
      (restr (fun i => (M i).sort (S.cod f)) h).app d
        (((Str.prod fun j : V => M j).fn f).app d o) := by
  apply pi_ext
  intro j
  refine Eq.trans ?_ (restr_sort M _ h d _ j).symm
  rw [lift_app, lift_app]
  refine congrArg (((M j).fn f).app d) (?_ :
    (ctxMap (fun s => Pi.π (fun k : U => (M k).sort s) j) (S.dom f)).app d _ =
      (ctxMap (fun s => Pi.π (fun k : V => (M k).sort s) ⟨j, h j.2⟩) (S.dom f)).app d o)
  apply ctx_ext
  intro k
  rw [ctxMap_app, ctxMap_app, ctxMap_app, restr_sort]

/-- Filtered products of structures exist in every topos of functors to sets. -/
theorem exists_filteredProduct (M : I → Str (J ⥤ Type) S) (F : Filter I) :
    Nonempty (FilteredProduct M F) := by
  let srt : S.Srt → (J ⥤ Type) := fun s => colimit (fpDiagram F fun i => (M i).sort s)
  let ν : ∀ s : S.Srt, fpDiagram F (fun i => (M i).sort s) ⟶ (Functor.const _).obj (srt s) :=
    fun s => (colimit.cocone (fpDiagram F fun i => (M i).sort s)).ι
  have hν : ∀ s, IsColimit (Cocone.mk _ (ν s)) := fun s => colimit.isColimit _
  clear_value ν
  clear_value srt
  -- the maps `μ_U` as maps of sorts
  let m : ∀ (W : {W : Set I // W ∈ F}) (s : S.Srt),
      (Str.prod fun j : W.1 => M j).sort s ⟶ srt s := fun W s => (ν s).app (op W)
  have m_restr : ∀ (W V : {W : Set I // W ∈ F}) (h : W.1 ⊆ V.1) (s : S.Srt) (d : J)
      (a : ((Str.prod fun j : V.1 => M j).sort s).obj d),
      (m W s).app d ((restr (fun i => (M i).sort s) h).app d a) = (m V s).app d a := by
    intro W V h s d a
    have h1 := (ν s).naturality (X := op V) (Y := op W) (homOfLE h).op
    exact congr($(NatTrans.congr_app h1 d) a)
  have m_eq : ∀ (V V' : {W : Set I // W ∈ F}) (s : S.Srt) (d : J)
      (a : ((Str.prod fun j : V.1 => M j).sort s).obj d)
      (b : ((Str.prod fun j : V'.1 => M j).sort s).obj d),
      (m V s).app d a = (m V' s).app d b →
      ∀ᶠ i in F, ∀ (h : i ∈ V.1) (h' : i ∈ V'.1),
        (Pi.π (fun j : V.1 => (M j).sort s) ⟨i, h⟩).app d a =
          (Pi.π (fun j : V'.1 => (M j).sort s) ⟨i, h'⟩).app d b := by
    intro V V' s d a b hab
    let T : {W : Set I // W ∈ F} := ⟨V.1 ∩ V'.1, Filter.inter_mem V.2 V'.2⟩
    have hT : T.1 ⊆ V.1 := Set.inter_subset_left
    have hT' : T.1 ⊆ V'.1 := Set.inter_subset_right
    rw [← m_restr T V hT, ← m_restr T V' hT'] at hab
    have hc := isColimitOfPreserves ((evaluation J Type).obj d) (hν s)
    let a' : ((fpDiagram F fun i => (M i).sort s) ⋙ (evaluation J Type).obj d).obj (op T) :=
      (restr (fun i => (M i).sort s) hT).app d a
    let b' : ((fpDiagram F fun i => (M i).sort s) ⋙ (evaluation J Type).obj d).obj (op T) :=
      (restr (fun i => (M i).sort s) hT').app d b
    obtain ⟨W, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc a' b').1 hab
    have hW : W.unop.1 ⊆ T.1 := leOfHom f.unop
    have hf' : (restr (fun i => (M i).sort s) hW).app d ((restr (fun i => (M i).sort s) hT).app d a) =
      (restr (fun i => (M i).sort s) hW).app d ((restr (fun i => (M i).sort s) hT').app d b) := hf
    filter_upwards [W.unop.2] with i hi h h'
    have h2 := congrArg ((Pi.π (fun j : W.unop.1 => (M j).sort s) ⟨i, hi⟩).app d) hf'
    rw [restr_sort, restr_sort, restr_sort, restr_sort] at h2
    exact h2
  have m_surj : ∀ (s : S.Srt) (d : J) (y : (srt s).obj d), ∃ W a, (m W s).app d a = y := by
    intro s d y
    obtain ⟨W, b, hb⟩ := Types.jointly_surjective _
      (isColimitOfPreserves ((evaluation J Type).obj d) (hν s)) y
    exact ⟨W.unop, b, hb⟩
  -- every tuple comes from one stage
  have tup_surj : ∀ (Γ : List S.Srt) (d : J) (y : (ctxObj srt Γ).obj d),
      ∃ W o, (ctxMap (m W) Γ).app d o = y := by
    intro Γ d y
    choose W a ha using fun k => m_surj _ d ((ctxπ srt Γ k).app d y)
    let T : {W : Set I // W ∈ F} := ⟨⋂ k, (W k).1, Filter.iInter_mem.2 fun k => (W k).2⟩
    have hT : ∀ k, T.1 ⊆ (W k).1 := fun k => Set.iInter_subset _ k
    obtain ⟨o, ho⟩ := ctx_mk (Str.prod fun j : T.1 => M j).sort Γ d
      (fun k => (restr (fun i => (M i).sort _) (hT k)).app d (a k))
    refine ⟨T, o, ?_⟩
    apply ctx_ext
    intro k
    rw [ctxMap_app, ho, m_restr, ha]
  -- the function symbols are well defined
  have fn_wd : ∀ (f : S.Fn) (d : J) (V V' : {W : Set I // W ∈ F}) (o) (o'),
      (ctxMap (m V) (S.dom f)).app d o = (ctxMap (m V') (S.dom f)).app d o' →
      (m V _).app d (((Str.prod fun j : V.1 => M j).fn f).app d o) =
        (m V' _).app d (((Str.prod fun j : V'.1 => M j).fn f).app d o') := by
    intro f d V V' o o' h
    have h1 := fun k : Fin (S.dom f).length => m_eq V V' _ d _ _ (by
      have := congrArg ((ctxπ srt (S.dom f) k).app d) h
      rwa [ctxMap_app, ctxMap_app] at this)
    obtain ⟨T, hT⟩ : ∃ T : {W : Set I // W ∈ F}, T.1 ⊆ V.1 ∧ T.1 ⊆ V'.1 ∧
        ∀ i ∈ T.1, ∀ k, ∀ (h : i ∈ V.1) (h' : i ∈ V'.1),
        (Pi.π (fun j : V.1 => (M j).sort ((S.dom f).get k)) ⟨i, h⟩).app d
            ((ctxπ (Str.prod fun j : V.1 => M j).sort (S.dom f) k).app d o) =
          (Pi.π (fun j : V'.1 => (M j).sort ((S.dom f).get k)) ⟨i, h'⟩).app d
            ((ctxπ (Str.prod fun j : V'.1 => M j).sort (S.dom f) k).app d o') :=
      ⟨⟨_, Filter.inter_mem (Filter.inter_mem V.2 V'.2) (Filter.eventually_all.2 h1)⟩,
        fun i hi => hi.1.1, fun i hi => hi.1.2, fun i hi => hi.2⟩
    rw [← m_restr T V hT.1, ← m_restr T V' hT.2.1, ← restr_fn, ← restr_fn]
    congr 2
    apply ctx_ext
    intro k
    rw [ctxMap_app, ctxMap_app]
    apply pi_ext
    intro j
    rw [restr_sort, restr_sort]
    exact hT.2.2 j.1 j.2 k _ _
  have fn_ex : ∀ f : S.Fn, ∃ g : ctxObj srt (S.dom f) ⟶ srt (S.cod f),
      ∀ d V o, g.app d ((ctxMap (m V) (S.dom f)).app d o) =
        (m V _).app d (((Str.prod fun j : V.1 => M j).fn f).app d o) := by
    intro f
    choose W o ho using fun d y => tup_surj (S.dom f) d y
    let g0 : ∀ d, (ctxObj srt (S.dom f)).obj d → (srt (S.cod f)).obj d := fun d y =>
      (m (W d y) (S.cod f)).app d (((Str.prod fun j : (W d y).1 => M j).fn f).app d (o d y))
    have hg : ∀ d V o', g0 d ((ctxMap (m V) (S.dom f)).app d o') =
        (m V _).app d (((Str.prod fun j : V.1 => M j).fn f).app d o') :=
      fun d V o' => fn_wd f d _ _ _ _ (ho d _)
    suffices hnat : ∀ d e (u : d ⟶ e) y, g0 e ((ctxObj srt (S.dom f)).map u y) =
        (srt (S.cod f)).map u (g0 d y)  from
      ⟨NatTrans.mk (fun d => ↾(g0 d)) (fun d e u => by
        ext y
        exact hnat d e u y), hg⟩
    intro d e u y
    have h1 := hg e (W d y) ((ctxObj (Str.prod fun j : (W d y).1 => M j).sort (S.dom f)).map u (o d y))
    have h2 : (ctxMap (m (W d y)) (S.dom f)).app e ((ctxObj (Str.prod fun j : (W d y).1 => M j).sort (S.dom f)).map u (o d y)) =
        (ctxObj srt (S.dom f)).map u y :=
      (NatTrans.naturality_apply (ctxMap (m (W d y)) (S.dom f)) u (o d y)).trans
        (congrArg ((ctxObj srt (S.dom f)).map u) (ho d y))
    rw [h2] at h1
    refine h1.trans ?_
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  choose g hg using fn_ex
  have rel_ex : ∀ r : S.Rel, ∃ D : Subobject (ctxObj srt (S.ar r)), ∀ d y, Mem D d y ↔
      ∃ (W : {W : Set I // W ∈ F}) (o : _), Mem ((Str.prod fun j : W.1 => M j).rel r) d o ∧
        (ctxMap (m W) (S.ar r)).app d o = y := by
    intro r
    refine exists_sub _ ?_
    rintro d e f _ ⟨W, o, h, rfl⟩
    exact ⟨W, _, h.map f, NatTrans.naturality_apply (ctxMap (m W) (S.ar r)) f o⟩
  choose D hD using rel_ex
  refine ⟨⟨⟨srt, g, D⟩, ν, fun s => ⟨hν s⟩, fun W f => ?_, fun r => ⟨fun W => ?_, fun E hE => ?_⟩⟩⟩
  · apply nat_ext
    intro d o
    exact hg f d W o
  · refine (le_iff_mem _ _).2 fun d o h => ?_
    refine (mem_pullback (ctxMap (m W) (S.ar r)) (D r) d o).2 ?_
    exact (hD _ _ _).2 ⟨W, o, h, rfl⟩
  · refine (le_iff_mem (D r) E).2 fun d y h => ?_
    obtain ⟨W, o, h', rfl⟩ := (hD _ _ _).1 h
    exact (mem_pullback (ctxMap (m W) (S.ar r)) E d o).1 ((le_iff_mem _ _).1 (hE W) d o h')

/-- Lifting an element of `(∏_F M)_{s :: Γ}` over a given lift of its tail. -/
lemma lift_cons (hM : ∀ i s d, Nonempty (((M i).sort s).obj d)) (s : S.Srt) (Γ : List S.Srt)
    (d : J) (w : (ctxObj (Str.prod M).sort Γ).obj d) (y : (ctxObj N.str.sort (s :: Γ)).obj d)
    (h : (ctxTail N.str.sort s Γ).app d y = (ctxMap N.quot Γ).app d w) :
    ∃ z, (ctxTail (Str.prod M).sort s Γ).app d z = w ∧ (ctxMap N.quot (s :: Γ)).app d z = y := by
  obtain ⟨a, ha⟩ := quot_surj N hM s d ((ctxπ N.str.sort (s :: Γ) ⟨0, by simp⟩).app d y)
  obtain ⟨z, hz1, hz2⟩ := cons_mk (Str.prod M).sort s Γ d a w
  refine ⟨z, hz1, ?_⟩
  apply cons_ext
  · rw [ctxMap_tail, hz1, h]
  · rw [ctxMap_app, hz2]
    exact ha

/-- Choosing coordinates in an element of `(∏ M)_{s :: Γ}` over a given tail. -/
lemma choose_cons (hM : ∀ i s d, Nonempty (((M i).sort s).obj d)) (s : S.Srt) (Γ : List S.Srt)
    (d : J) (w : (ctxObj (Str.prod M).sort Γ).obj d)
    (P : ∀ i, (ctxObj (M i).sort (s :: Γ)).obj d → Prop) :
    ∃ z, (ctxTail (Str.prod M).sort s Γ).app d z = w ∧
      ∀ i, (∃ y, (ctxTail (M i).sort s Γ).app d y =
          (ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Γ).app d w ∧ P i y) →
        P i ((ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) (s :: Γ)).app d z) := by
  classical
  obtain ⟨a, ha⟩ := pi_mk (fun i => (M i).sort s) d (fun i =>
    if h : ∃ y, (ctxTail (M i).sort s Γ).app d y =
          (ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Γ).app d w ∧ P i y then
      (ctxπ (M i).sort (s :: Γ) ⟨0, by simp⟩).app d h.choose else (hM i s d).some)
  obtain ⟨z, hz1, hz2⟩ := cons_mk (Str.prod M).sort s Γ d a w
  refine ⟨z, hz1, fun i h => ?_⟩
  have h1 := h.choose_spec
  convert h1.2 using 1
  apply cons_ext
  · rw [ctxMap_tail, hz1, h1.1]
  · rw [ctxMap_app, hz2]
    refine (ha i).trans ?_
    rw [dite_eq_left h]

lemma interp_proj (i : I) {Γ : List S.Srt} {s : S.Srt} (t : Term S Γ s) (d : J)
    (x : (ctxObj (Str.prod M).sort Γ).obj d) :
    (t.interp (M i)).app d ((ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Γ).app d x) =
      (Pi.π (fun i => (M i).sort s) i).app d ((t.interp (Str.prod M)).app d x) :=
  interp_hom (M := Str.prod M) (N := M i) (fun s => Pi.π (fun i => (M i).sort s) i)
    (proj_fn i) t d x

lemma tuple_proj (i : I) {Γ Δ : List S.Srt} (t : ∀ k : Fin Δ.length, Term S Γ (Δ.get k)) (d : J)
    (x : (ctxObj (Str.prod M).sort Γ).obj d) :
    (ctxLift (M i).sort Δ fun k => (t k).interp (M i)).app d
        ((ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Γ).app d x) =
      (ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Δ).app d
        ((ctxLift (Str.prod M).sort Δ fun k => (t k).interp (Str.prod M)).app d x) :=
  tuple_hom (M := Str.prod M) (N := M i) (fun s => Pi.π (fun i => (M i).sort s) i)
    (proj_fn i) t d x

set_option maxHeartbeats 1000000 in
/-- Łoś's theorem for elements of the ultraproduct at each stage `d`, when the index category is
finite: Kripke–Joyal satisfaction at `d` quantifies over finitely many arrows only. -/
theorem los_stage [Finite J] [∀ d e : J, Finite (d ⟶ e)] {F : Ultrafilter I}
    (N : FilteredProduct M (F : Filter I))
    (hM : ∀ i s d, Nonempty (((M i).sort s).obj d)) :
    ∀ {Γ : List S.Srt} (φ : Formula S Γ) (d : J) (x : (ctxObj (Str.prod M).sort Γ).obj d),
      Mem (φ.interp N.str) d ((ctxMap N.quot Γ).app d x) ↔
        ∀ᶠ i in (F : Filter I), Mem (φ.interp (M i)) d
          ((ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Γ).app d x) := by
  intro Γ φ
  induction φ with
  | bot =>
    intro d x
    unfold Formula.interp
    simp only [mem_bot, Filter.eventually_false_iff_eq_bot, false_iff]
    exact F.neBot.ne
  | top =>
    intro d x
    unfold Formula.interp
    simp only [mem_top, Filter.eventually_true]
  | eq t t' =>
    intro d x
    unfold Formula.interp
    simp only [mem_equalizer]
    rw [interp_hom N.quot (quot_fn N), interp_hom N.quot (quot_fn N), quot_eq_iff]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun i => ?_)
    rw [interp_proj, interp_proj]
  | rel r t =>
    intro d x
    unfold Formula.interp
    simp only [mem_pullback]
    rw [tuple_hom N.quot (quot_fn N), mem_rel N hM]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun i => ?_)
    rw [tuple_proj]
  | and φ ψ h1 h2 =>
    intro d x
    unfold Formula.interp
    simp only [mem_inf, h1, h2, Filter.eventually_and]
  | or φ ψ h1 h2 =>
    intro d x
    unfold Formula.interp
    simp only [mem_sup, h1, h2, Ultrafilter.eventually_or]
  | imp φ ψ h1 h2 =>
    intro d x
    unfold Formula.interp
    simp only [mem_himp, ← NatTrans.naturality_apply, h1, h2, Filter.eventually_all,
      Ultrafilter.eventually_imp]
  | neg φ h1 =>
    intro d x
    unfold Formula.interp
    simp only [mem_himp, mem_bot, ← NatTrans.naturality_apply, h1, Filter.eventually_all,
      Ultrafilter.eventually_imp, Filter.eventually_false_iff_eq_bot, F.neBot.ne]
  | @ex Γ s φ h1 =>
    intro d x
    unfold Formula.interp
    simp only [mem_ex]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨z, hz, rfl⟩ := lift_cons N hM s Γ d x y hy
      filter_upwards [(h1 d z).1 h] with i hi
      exact ⟨_, by rw [ctxMap_tail, hz], hi⟩
    · intro h
      obtain ⟨z, hz, hP⟩ := choose_cons hM s Γ d x (fun i y => Mem (φ.interp (M i)) d y)
      refine ⟨(ctxMap N.quot (s :: Γ)).app d z, by rw [ctxMap_tail, hz], (h1 d z).2 ?_⟩
      filter_upwards [h] with i hi
      exact hP i hi
  | @all Γ s φ h1 =>
    intro d x
    unfold Formula.interp
    simp only [mem_all, ← NatTrans.naturality_apply]
    rw [Filter.eventually_all]
    refine forall_congr' fun e => ?_
    rw [Filter.eventually_all]
    refine forall_congr' fun f => ?_
    constructor
    · intro h
      obtain ⟨z, hz, hP⟩ := choose_cons hM s Γ e ((ctxObj (Str.prod M).sort Γ).map f x)
        (fun i y => ¬ Mem (φ.interp (M i)) e y)
      have h2 := (h1 e z).1 (h _ (by rw [ctxMap_tail, hz]))
      filter_upwards [h2] with i hi y hy
      by_contra hc
      exact hP i ⟨y, hy, hc⟩ hi
    · intro h y hy
      obtain ⟨z, hz, rfl⟩ := lift_cons N hM s Γ e _ y hy
      refine (h1 e z).2 ?_
      filter_upwards [h] with i hi
      exact hi _ (by rw [ctxMap_tail, hz])

lemma nonempty_of_epi {X : J ⥤ Type} (h : Epi (terminal.from X)) (d : J) : Nonempty (X.obj d) := by
  have h1 : Epi ((terminal.from X).app d) := inferInstance
  have h2 := (epi_iff_surjective _).1 h1
  have h3 : IsTerminal ((⊤_ (J ⥤ Type)).obj d) :=
    IsTerminal.isTerminalObj ((evaluation J Type).obj d) _ terminalIsTerminal
  obtain ⟨y, _⟩ := h2 ((h3.from PUnit) PUnit.unit)
  exact ⟨y⟩

lemma terminal_elem (d : J) : ∃ y : (⊤_ (J ⥤ Type)).obj d, ∀ z, z = y := by
  have h3 : IsTerminal ((⊤_ (J ⥤ Type)).obj d) :=
    IsTerminal.isTerminalObj ((evaluation J Type).obj d) _ terminalIsTerminal
  refine ⟨(h3.from PUnit) PUnit.unit, fun z => ?_⟩
  have := h3.hom_ext (↾fun _ : PUnit => z) (h3.from PUnit)
  exact congr($this PUnit.unit)

/-- The topos of functors from a finite category to sets has Łoś's property. -/
theorem los_of_finite (J : Type) [SmallCategory J] [Finite J] [∀ d e : J, Finite (d ⟶ e)] :
    LosProperty (J ⥤ Type) := by
  intro S I M hM F N Γ φ α
  have hM' : ∀ i s d, Nonempty (((M i).sort s).obj d) := fun i s d => nonempty_of_epi (hM i s) d
  have key : ∀ (K : Str (J ⥤ Type) S) (β : ⊤_ (J ⥤ Type) ⟶ ctxObj K.sort Γ),
      Sat K φ β ↔ ∀ d, Mem (φ.interp K) d (β.app d (terminal_elem d).choose) := by
    intro K β
    unfold Sat
    rw [factors_iff_mem]
    refine forall_congr' fun d => ⟨fun h => h _, fun h x => ?_⟩
    rw [(terminal_elem d).choose_spec x]
    exact h
  rw [key]
  have h2 : ({i | Sat (M i) φ (α ≫ ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Γ)} ∈ F) ↔
      ∀ᶠ i in (F : Filter I), ∀ d, Mem (φ.interp (M i)) d
        ((α ≫ ctxMap (fun s => Pi.π (fun i => (M i).sort s) i) Γ).app d
          (terminal_elem d).choose) := by
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun i => ?_)
    exact key (M i) _
  rw [h2, Filter.eventually_all]
  exact forall_congr' fun d => los_stage N hM' φ d (α.app d (terminal_elem d).choose)

end Los
/-! ### The "only if" direction fails: the topos of functors `{0 → 1} ⥤ Set` -/

section OnlyIf

/-- The arrow category `{0 → 1}`. -/
abbrev Two : Type := Fin 2

instance (d e : Two) : Finite (d ⟶ e) := Finite.of_injective (fun _ => ()) fun _ _ _ =>
  Subsingleton.elim _ _

/-- The subterminal object which is empty at `0` and a point at `1`. -/
def U : Two ⥤ Type := coyoneda.obj (op (1 : Two))

lemma U_zero : IsEmpty (U.obj 0) := ⟨fun f => absurd (leOfHom f) (by decide)⟩

lemma initial_empty {J : Type} [SmallCategory J] (d : J) : IsEmpty ((⊥_ (J ⥤ Type)).obj d) := by
  have h3 : IsInitial ((⊥_ (J ⥤ Type)).obj d) :=
    IsInitial.isInitialObj ((evaluation J Type).obj d) _ initialIsInitial
  exact ⟨fun x => PEmpty.elim ((h3.to PEmpty) x)⟩

/-- The exponential `0^U` is empty at every stage. -/
lemma exp_empty (d : Two) : IsEmpty (((ihom U).obj (⊥_ (Two ⥤ Type))).obj d) := by
  refine ⟨fun x => ?_⟩
  let g : MonoidalCategoryStruct.tensorObj U (coyoneda.obj (op d)) ⟶ ⊥_ (Two ⥤ Type) :=
    MonoidalClosed.uncurry (coyonedaEquiv.symm x)
  have u : U.obj 1 := 𝟙 (1 : Two)
  have v : (coyoneda.obj (op d)).obj 1 := homOfLE (Fin.le_last d)
  exact (initial_empty (J := Two) 1).false (g.app 1 (u, v))

instance : Mono (terminal.from U) := by
  constructor
  intro Z f g _
  apply nat_ext
  intro d x
  exact Subsingleton.elim (α := ((1 : Two) ⟶ d)) _ _

/-- `U → 1` is not an isomorphism, but every logical point inverts it, since `0^U = 0`. -/
theorem not_hasConservativeLogicalPoints : ¬ HasConservativeLogicalPoints (Two ⥤ Type) := by
  rintro ⟨P, hP, hcons⟩
  have h : IsIso (terminal.from U) := by
    refine hcons _ fun p hp => ?_
    obtain ⟨⟨hlex, hadj, _, hexp⟩, _⟩ := hP p hp
    have hcol : PreservesColimitsOfSize.{0, 0} p :=
      (Adjunction.ofIsLeftAdjoint p).leftAdjoint_preservesColimits
    -- the image of `0` is empty
    have h0 : IsEmpty (p.obj (⊥_ (Two ⥤ Type))) := by
      have h3 : IsInitial (p.obj (⊥_ (Two ⥤ Type))) :=
        IsInitial.isInitialObj p _ initialIsInitial
      exact ⟨fun x => PEmpty.elim ((h3.to PEmpty) x)⟩
    -- so is the image of `0^U`
    have h1 : IsEmpty (p.obj ((ihom U).obj (⊥_ (Two ⥤ Type)))) := by
      let g : (ihom U).obj (⊥_ (Two ⥤ Type)) ⟶ ⊥_ (Two ⥤ Type) :=
        { app := fun d => ↾fun x => ((exp_empty d).false x).elim
          naturality := fun d e f => by
            ext x
            exact ((exp_empty d).false x).elim }
      exact ⟨fun x => h0.false (p.map g x)⟩
    have hc := hexp U (⊥_ (Two ⥤ Type))
    -- hence the image of `U` is nonempty
    have hU : Nonempty (p.obj U) := by
      by_contra hne
      have hne' : IsEmpty (p.obj U) := not_nonempty_iff.1 hne
      let k : MonoidalCategoryStruct.tensorObj (p.obj U) PUnit ⟶ p.obj (⊥_ (Two ⥤ Type)) :=
        ↾fun x => (hne'.false x.1).elim
      exact h1.false ((inv ((expComparison p U).app (⊥_ (Two ⥤ Type))))
        ((MonoidalClosed.curry k) PUnit.unit))
    have hT : IsTerminal (p.obj (⊤_ (Two ⥤ Type))) :=
      IsTerminal.isTerminalObj p _ terminalIsTerminal
    have hT' : Subsingleton (p.obj (⊤_ (Two ⥤ Type))) := by
      refine ⟨fun a b => ?_⟩
      exact congr($(hT.hom_ext (↾fun _ : PUnit => a) (↾fun _ : PUnit => b)) PUnit.unit)
    have hm : Mono (p.map (terminal.from U)) := inferInstance
    rw [isIso_iff_bijective]
    exact ⟨(mono_iff_injective _).1 hm, fun y => ⟨hU.some, Subsingleton.elim _ _⟩⟩
  have h0 : IsIso ((terminal.from U).app 0) := inferInstance
  obtain ⟨y, _⟩ := terminal_elem (J := Two) 0
  exact U_zero.false ((inv ((terminal.from U).app 0)) y)

end OnlyIf

/-! ### The "if" direction fails: the topos `Set^ℕ` -/

section If

/-- The signature with one sort and one propositional constant. -/
def sigP : Signature where
  Srt := Unit
  Fn := Empty
  Rel := Unit
  dom := Empty.elim
  cod := Empty.elim
  ar _ := []

/-- The discrete category on `ℕ`; functors from it to sets form the topos `Set^ℕ`. -/
abbrev DN : Type := Discrete ℕ

lemma exists_rel (i : ℕ) (X : DN ⥤ Type) :
    ∃ A : Subobject X, ∀ d x, Mem A d x ↔ d.as ≠ i :=
  exists_sub (X := X) (fun d _ => d.as ≠ i) (by
    intro d e f _ h
    rwa [← Discrete.eq_of_hom f])

/-- The structure `M_i`: a point as sort, the constant is true at every coordinate except `i`. -/
noncomputable def strP (i : ℕ) : Str (DN ⥤ Type) sigP where
  sort _ := ⊤_ (DN ⥤ Type)
  fn f := f.elim
  rel _ := (exists_rel i _).choose

lemma strP_mem (i : ℕ) (r : Unit) (d : DN) (x : (ctxObj (strP i).sort (sigP.ar r)).obj d) :
    Mem ((strP i).rel r) d x ↔ d.as ≠ i :=
  (exists_rel i _).choose_spec d x

/-- `Set^ℕ` does not have Łoś's property. -/
theorem not_los : ¬ LosProperty (DN ⥤ Type) := by
  intro h
  obtain ⟨N⟩ := exists_filteredProduct strP (Filter.hyperfilter ℕ : Filter ℕ)
  have hM : ∀ i s d, Nonempty (((strP i).sort s).obj d) := fun i s d =>
    ⟨(terminal_elem (J := DN) d).choose⟩
  let φ : Formula sigP [] := Formula.rel () (fun k => k.elim0)
  let α : ⊤_ (DN ⥤ Type) ⟶ ctxObj (Str.prod strP).sort [] := ctxLift _ _ (fun k => k.elim0)
  have h1 := (h sigP ℕ strP (fun i s => by
    have h0 : terminal.from (⊤_ (DN ⥤ Type)) = 𝟙 _ := Subsingleton.elim _ _
    have h1 : Epi (terminal.from (⊤_ (DN ⥤ Type))) := h0 ▸ inferInstance
    exact h1) (Filter.hyperfilter ℕ) N [] φ α).1 (by
      unfold Sat
      rw [factors_iff_mem]
      intro d x
      show Mem ((Subobject.pullback _).obj (N.str.rel ())) d _
      rw [mem_pullback]
      have h2 := (mem_rel N hM () d (α.app d x)).2 (by
        have h3 : ∀ᶠ i in (Filter.hyperfilter ℕ : Filter ℕ), i ≠ d.as := by
          have := (Set.finite_singleton d.as).compl_mem_hyperfilter
          filter_upwards [this] with i hi using hi
        filter_upwards [h3] with i hi
        exact (strP_mem i () d _).2 hi.symm)
      convert h2 using 1
      apply ctx_ext
      intro k
      exact k.elim0)
  have h4 : {i | Sat (strP i) φ (α ≫ ctxMap (fun s => Pi.π (fun i => (strP i).sort s) i) [])} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    unfold Sat
    rw [factors_iff_mem]
    intro h5
    have h6 := h5 ⟨i⟩ (terminal_elem (J := DN) ⟨i⟩).choose
    change Mem ((Subobject.pullback _).obj ((strP i).rel ())) _ _ at h6
    rw [mem_pullback, strP_mem] at h6
    exact h6 rfl
  rw [h4] at h1
  exact (Filter.hyperfilter ℕ).empty_notMem h1

/-- Two maps out of the representable functor of `n : ℕ` agree if they agree at the identity. -/
lemma coy_ext {X : DN ⥤ Type} {d : DN} {f g : coyoneda.obj (op d) ⟶ X}
    (h : f.app d (𝟙 d) = g.app d (𝟙 d)) : f = g :=
  coyonedaEquiv.injective h

/-- Evaluation at `n` preserves the subobject classifier of `Set^ℕ`. -/
lemma eval_classifier (d : DN) {Ω₀ Ω : DN ⥤ Type} (t : Ω₀ ⟶ Ω) (ht : IsClassifier t) :
    IsClassifier (((evaluation DN Type).obj d).map t) := by
  obtain ⟨hm, hc⟩ := ht
  have hinj : Function.Injective (t.app d) := (mono_iff_injective _).1 inferInstance
  -- `Ω₀(d)` is a point
  obtain ⟨χ1, ⟨χ0, hχ0⟩, hu1⟩ := hc (𝟙 (coyoneda.obj (op d)))
  let pt : Ω₀.obj d := χ0.app d (𝟙 d)
  have hpt : ∀ y, y = pt := by
    intro y
    apply hinj
    have h1 : ∀ z : Ω₀.obj d, coyonedaEquiv.symm z ≫ t = χ1 := fun z =>
      hu1 _ ⟨coyonedaEquiv.symm z, IsPullback.of_horiz_isIso_mono ⟨by simp⟩⟩
    have h2 := (h1 y).trans (h1 pt).symm
    have h3 := congr($(NatTrans.congr_app h2 d) (𝟙 d))
    have h4 : ∀ z : Ω₀.obj d, (coyonedaEquiv.symm z ≫ t).app d (𝟙 d) = t.app d z := by
      intro z
      have : (coyonedaEquiv.symm z).app d (𝟙 d) = z := coyonedaEquiv.apply_symm_apply z
      exact congrArg (t.app d) this
    rwa [h4, h4] at h3
  -- outside the image of `t` there is exactly one element
  have hbot : Mono (initial.to (coyoneda.obj (op d))) := by
    constructor
    intro Z f g _
    apply nat_ext
    intro e x
    exact ((initial_empty (J := DN) e).false (f.app e x)).elim
  obtain ⟨χ2, ⟨χ0', hχ2⟩, hu2⟩ := hc (initial.to (coyoneda.obj (op d)))
  let om : Ω.obj d := χ2.app d (𝟙 d)
  have hom1 : ∀ y, t.app d y ≠ om := by
    intro y hy
    obtain ⟨z, _⟩ := Types.exists_of_isPullback (hχ2.map ((evaluation DN Type).obj d))
      (𝟙 d) y hy.symm
    exact (initial_empty (J := DN) d).false z
  have hom2 : ∀ w, (∀ y, t.app d y ≠ w) → w = om := by
    intro w hw
    have h1 : coyonedaEquiv.symm w = χ2 := by
      refine hu2 _ ⟨initial.to _, ?_⟩
      apply IsPullback.of_forall_isPullback_app
      intro e
      rw [Types.isPullback_iff]
      refine ⟨?_, fun x => ((initial_empty (J := DN) e).false x).elim, fun x y hxy => ?_⟩
      · exact ConcreteCategory.hom_ext _ _ fun x => ((initial_empty (J := DN) e).false x).elim
      · exfalso
        obtain rfl : d = e := Discrete.ext (Discrete.eq_of_hom (x : d ⟶ e))
        obtain rfl : x = 𝟙 d := Subsingleton.elim (α := (d ⟶ d)) _ _
        refine hw y (hxy.symm.trans ?_)
        exact coyonedaEquiv.apply_symm_apply w
    exact (coyonedaEquiv.apply_symm_apply w).symm.trans (congr($(NatTrans.congr_app h1 d) (𝟙 d)))
  refine ⟨inferInstance, ?_⟩
  intro A X m hmono
  classical
  have hminj : Function.Injective m := (mono_iff_injective _).1 hmono
  refine ⟨↾fun x => if x ∈ Set.range m then t.app d pt else om, ⟨↾fun _ => pt, ?_⟩, ?_⟩
  · rw [Types.isPullback_iff]
    refine ⟨?_, fun x y h => hminj h.1, fun x y hxy => ?_⟩
    · ext x
      exact ite_eq_left ⟨x, rfl⟩
    · by_cases hx : x ∈ Set.range m
      · obtain ⟨a, rfl⟩ := hx
        exact ⟨a, rfl, (hpt y).symm⟩
      · have h1 : om = t.app d y := (ite_eq_right hx).symm.trans hxy
        exact (hom1 y h1.symm).elim
  · rintro χ ⟨c, hχ⟩
    rw [Types.isPullback_iff] at hχ
    obtain ⟨hw, -, hex⟩ := hχ
    ext x
    by_cases hx : x ∈ Set.range m
    · refine Eq.trans ?_ (ite_eq_left hx).symm
      obtain ⟨a, rfl⟩ := hx
      refine (congr($hw a)).trans ?_
      exact congrArg (t.app d) (hpt (c a))
    · refine Eq.trans ?_ (ite_eq_right hx).symm
      refine hom2 _ fun y hy => hx ?_
      obtain ⟨a, ha, _⟩ := hex x y hy.symm
      exact ⟨a, ha⟩

/-- An element of the exponential in the category of sets, as a map. -/
def asMap {X Y : Type} (g : (ihom X).obj Y) : X ⟶ Y := g

/-- Evaluation at `n` preserves exponentials of `Set^ℕ`. -/
lemma eval_exp (d : DN) (A B : DN ⥤ Type) :
    IsIso ((expComparison ((evaluation DN Type).obj d) A).app B) := by
  let c : (A.functorHom B).obj d → (A.obj d ⟶ B.obj d) := fun h =>
    asMap (((expComparison ((evaluation DN Type).obj d) A).app B) h)
  -- the comparison map sends `h` to `a ↦ h_d(𝟙, a)`
  have key : ∀ (h : (A.functorHom B).obj d) (a : A.obj d), c h a = h.app d (𝟙 d) a := by
    intro h a
    have h1 := expComparison_ev ((evaluation DN Type).obj d) A B
    rw [IsIso.eq_inv_comp] at h1
    exact congr($h1 ((a, h) : A.obj d × (A.functorHom B).obj d))
  have hc : Function.Bijective c := by
    constructor
    · intro h h' hh
      apply Functor.functorHom_ext
      intro e f
      obtain rfl : d = e := Discrete.ext (Discrete.eq_of_hom f)
      obtain rfl : f = 𝟙 d := Subsingleton.elim _ _
      ext a
      exact ((key h a).symm.trans (congr($hh a))).trans (key h' a)
    · intro g
      let h : (A.functorHom B).obj d :=
        { app := fun e f => ↾fun a => B.map f (g (A.map (inv f) a))
          naturality := by
            intro e e' u f
            obtain rfl : e = e' := Discrete.ext (Discrete.eq_of_hom u)
            obtain rfl : u = 𝟙 e := Subsingleton.elim _ _
            change d ⟶ e at f
            obtain rfl : d = e := Discrete.ext (Discrete.eq_of_hom f)
            obtain rfl : f = 𝟙 d := Subsingleton.elim _ _
            ext a
            simp }
      refine ⟨h, ?_⟩
      ext a
      refine (key h a).trans ?_
      show B.map (𝟙 d) (g (A.map (inv (𝟙 d)) a)) = _
      simp
  rw [isIso_iff_bijective]
  exact hc

/-- The coordinate projections are a conservative family of logical points of `Set^ℕ`; they
preserve all limits and colimits. -/
theorem hasConservativeLogicalPoints : HasConservativeLogicalPoints (DN ⥤ Type) := by
  refine ⟨Set.range fun d : DN => (evaluation DN Type).obj d, ?_, ?_⟩
  · rintro _ ⟨d, rfl⟩
    refine ⟨⟨inferInstance, (evaluationAdjunctionLeft Type d).isLeftAdjoint,
      fun t ht => eval_classifier d t ht, eval_exp d⟩, ⟨fun K _ _ => inferInstance⟩⟩
  · intro X Y f hf
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun d => hf _ ⟨d, rfl⟩

end If

/-! ### Conclusion -/

lemma hasClassifier (J : Type) [SmallCategory J] : HasSubobjectClassifier (J ⥤ Type) :=
  ⟨⟨(Presheaf.classifier.{0} Jᵒᵖ).ofEquivalence (opOpEquivalence J).congrLeft⟩⟩

/-- The "if" direction of the conjecture fails for `Set^ℕ`. -/
theorem if_direction_fails :
    HasConservativeLogicalPoints (Discrete ℕ ⥤ Type) ∧ ¬ LosProperty (Discrete ℕ ⥤ Type) :=
  ⟨hasConservativeLogicalPoints, not_los⟩

/-- The "only if" direction of the conjecture fails for the functor category `Set^{0 → 1}`. -/
theorem only_if_direction_fails :
    LosProperty (Fin 2 ⥤ Type) ∧ ¬ HasConservativeLogicalPoints (Fin 2 ⥤ Type) :=
  ⟨los_of_finite (Fin 2), not_hasConservativeLogicalPoints⟩

/-- Both implications of Conjecture 4.25 fail, each for a locally presentable topos. -/
theorem both_directions_fail :
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : IsLocallyPresentable.{0} C) (_ : HasLimits C)
      (_ : CartesianMonoidalCategory C) (_ : MonoidalClosed C) (_ : HasSubobjectClassifier C),
      HasConservativeLogicalPoints C ∧ ¬ LosProperty C) ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : IsLocallyPresentable.{0} C) (_ : HasLimits C)
      (_ : CartesianMonoidalCategory C) (_ : MonoidalClosed C) (_ : HasSubobjectClassifier C),
      LosProperty C ∧ ¬ HasConservativeLogicalPoints C) :=
  ⟨⟨Discrete ℕ ⥤ Type, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hasClassifier _, if_direction_fails⟩,
    ⟨Fin 2 ⥤ Type, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hasClassifier _, only_if_direction_fails⟩⟩

/-- Conjecture 4.25 is false. -/
theorem solution : ¬ Statement := by
  intro h
  have := hasClassifier (Fin 2)
  exact only_if_direction_fails.2 ((h (Fin 2 ⥤ Type)).1 only_if_direction_fails.1)

end Swarm
