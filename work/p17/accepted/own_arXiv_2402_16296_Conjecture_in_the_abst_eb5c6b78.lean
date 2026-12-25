import Mathlib

/-!
# Framed bicategories need not have length 1

Source: J. Orendain, *Length of fully faithful framed bicategories*, arXiv:2402.16296, abstract and
introduction ("it is natural to conjecture that all framed bicategories are of length 1"); also
J. R. Maldonado-Herrera and J. Orendain, arXiv:2310.18673, introduction, whose Section 2.4 defines
the length.  We formalize the conjecture and disprove it.
-/

namespace Swarm

open CategoryTheory

universe o v h s

/-- A (pseudo) double category.  `Obj` with its category structure is the category `C₀` of objects
and vertical arrows, `H a b` is the type of horizontal arrows, and `Sq M N f g` is the type of
squares with top `M`, bottom `N`, left side `f` and right side `g`.  Vertical composition is
strictly associative and unital, horizontal composition is associative and unital up to coherent
invertible globular squares.  Equations between squares whose sides agree only up to the category
laws of `C₀` are stated with heterogeneous equality `≍`. -/
structure DoubleCategory where
  /-- objects -/
  Obj : Type o
  /-- the category of vertical arrows -/
  [cat : Category.{v} Obj]
  /-- horizontal arrows -/
  H : Obj → Obj → Type h
  /-- squares: top, bottom, left side, right side -/
  Sq : ∀ {a b c d : Obj}, H a b → H c d → (a ⟶ c) → (b ⟶ d) → Type s
  /-- vertical identity squares -/
  vid : ∀ {a b : Obj} (M : H a b), Sq M M (𝟙 a) (𝟙 b)
  /-- vertical composition, first argument on top -/
  vcomp : ∀ {a b c d e k : Obj} {M : H a b} {N : H c d} {P : H e k}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ k},
    Sq M N f g → Sq N P f' g' → Sq M P (f ≫ f') (g ≫ g')
  vid_vcomp : ∀ {a b c d : Obj} {M : H a b} {N : H c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Sq M N f g), vcomp (vid M) α ≍ α
  vcomp_vid : ∀ {a b c d : Obj} {M : H a b} {N : H c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Sq M N f g), vcomp α (vid N) ≍ α
  vcomp_assoc : ∀ {a b c d e k l m : Obj} {M : H a b} {N : H c d} {P : H e k} {Q : H l m}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ k} {f'' : e ⟶ l} {g'' : k ⟶ m}
    (α : Sq M N f g) (β : Sq N P f' g') (γ : Sq P Q f'' g''),
    vcomp (vcomp α β) γ ≍ vcomp α (vcomp β γ)
  /-- horizontal identity arrows -/
  U : ∀ a : Obj, H a a
  /-- the unit (horizontal identity) square of a vertical arrow -/
  Usq : ∀ {a b : Obj} (f : a ⟶ b), Sq (U a) (U b) f f
  Usq_id : ∀ a : Obj, Usq (𝟙 a) = vid (U a)
  Usq_comp : ∀ {a b c : Obj} (f : a ⟶ b) (g : b ⟶ c), Usq (f ≫ g) = vcomp (Usq f) (Usq g)
  /-- horizontal composition of horizontal arrows, in diagrammatic order -/
  comp : ∀ {a b c : Obj}, H a b → H b c → H a c
  /-- horizontal composition of squares, first argument on the left -/
  hcomp : ∀ {a b c a' b' c' : Obj} {M : H a b} {M' : H b c} {N : H a' b'} {N' : H b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {k : c ⟶ c'},
    Sq M N f g → Sq M' N' g k → Sq (comp M M') (comp N N') f k
  hcomp_vid : ∀ {a b c : Obj} (M : H a b) (M' : H b c),
    hcomp (vid M) (vid M') = vid (comp M M')
  /-- the exchange law -/
  exchange : ∀ {a b c a' b' c' a'' b'' c'' : Obj}
    {M : H a b} {M' : H b c} {N : H a' b'} {N' : H b' c'} {P : H a'' b''} {P' : H b'' c''}
    {f : a ⟶ a'} {g : b ⟶ b'} {k : c ⟶ c'} {f' : a' ⟶ a''} {g' : b' ⟶ b''} {k' : c' ⟶ c''}
    (α : Sq M N f g) (α' : Sq M' N' g k) (β : Sq N P f' g') (β' : Sq N' P' g' k'),
    hcomp (vcomp α β) (vcomp α' β') = vcomp (hcomp α α') (hcomp β β')
  /-- associator -/
  assoc : ∀ {a b c d : Obj} (M : H a b) (N : H b c) (P : H c d),
    Sq (comp (comp M N) P) (comp M (comp N P)) (𝟙 a) (𝟙 d)
  /-- inverse associator -/
  assocInv : ∀ {a b c d : Obj} (M : H a b) (N : H b c) (P : H c d),
    Sq (comp M (comp N P)) (comp (comp M N) P) (𝟙 a) (𝟙 d)
  assoc_assocInv : ∀ {a b c d : Obj} (M : H a b) (N : H b c) (P : H c d),
    vcomp (assoc M N P) (assocInv M N P) ≍ vid (comp (comp M N) P)
  assocInv_assoc : ∀ {a b c d : Obj} (M : H a b) (N : H b c) (P : H c d),
    vcomp (assocInv M N P) (assoc M N P) ≍ vid (comp M (comp N P))
  assoc_naturality : ∀ {a b c d a' b' c' d' : Obj}
    {M : H a b} {N : H b c} {P : H c d} {M' : H a' b'} {N' : H b' c'} {P' : H c' d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {k : c ⟶ c'} {l : d ⟶ d'}
    (α : Sq M M' f g) (β : Sq N N' g k) (γ : Sq P P' k l),
    vcomp (hcomp (hcomp α β) γ) (assoc M' N' P') ≍ vcomp (assoc M N P) (hcomp α (hcomp β γ))
  /-- left unitor -/
  lunit : ∀ {a b : Obj} (M : H a b), Sq (comp (U a) M) M (𝟙 a) (𝟙 b)
  /-- inverse left unitor -/
  lunitInv : ∀ {a b : Obj} (M : H a b), Sq M (comp (U a) M) (𝟙 a) (𝟙 b)
  lunit_lunitInv : ∀ {a b : Obj} (M : H a b),
    vcomp (lunit M) (lunitInv M) ≍ vid (comp (U a) M)
  lunitInv_lunit : ∀ {a b : Obj} (M : H a b), vcomp (lunitInv M) (lunit M) ≍ vid M
  lunit_naturality : ∀ {a b c d : Obj} {M : H a b} {N : H c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Sq M N f g), vcomp (hcomp (Usq f) α) (lunit N) ≍ vcomp (lunit M) α
  /-- right unitor -/
  runit : ∀ {a b : Obj} (M : H a b), Sq (comp M (U b)) M (𝟙 a) (𝟙 b)
  /-- inverse right unitor -/
  runitInv : ∀ {a b : Obj} (M : H a b), Sq M (comp M (U b)) (𝟙 a) (𝟙 b)
  runit_runitInv : ∀ {a b : Obj} (M : H a b),
    vcomp (runit M) (runitInv M) ≍ vid (comp M (U b))
  runitInv_runit : ∀ {a b : Obj} (M : H a b), vcomp (runitInv M) (runit M) ≍ vid M
  runit_naturality : ∀ {a b c d : Obj} {M : H a b} {N : H c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Sq M N f g), vcomp (hcomp α (Usq g)) (runit N) ≍ vcomp (runit M) α
  pentagon : ∀ {a b c d e : Obj} (M : H a b) (N : H b c) (P : H c d) (Q : H d e),
    vcomp (vcomp (hcomp (assoc M N P) (vid Q)) (assoc M (comp N P) Q))
        (hcomp (vid M) (assoc N P Q)) ≍
      vcomp (assoc (comp M N) P Q) (assoc M N (comp P Q))
  triangle : ∀ {a b c : Obj} (M : H a b) (N : H b c),
    vcomp (assoc M (U b) N) (hcomp (vid M) (lunit N)) ≍ hcomp (runit M) (vid N)

attribute [instance] DoubleCategory.cat

namespace DoubleCategory

variable (C : DoubleCategory.{o, v, h, s})

/-- `φ : Sq M N f g` is cartesian for the frame functor `(L, R) : C₁ ⥤ C₀ × C₀`: every square into
`N` whose sides factor through `f` and `g` factors uniquely through `φ`. -/
def IsCartesian {a b c d : C.Obj} {M : C.H a b} {N : C.H c d} {f : a ⟶ c} {g : b ⟶ d}
    (φ : C.Sq M N f g) : Prop :=
  ∀ {x y : C.Obj} (P : C.H x y) (k : x ⟶ a) (l : y ⟶ b) (β : C.Sq P N (k ≫ f) (l ≫ g)),
    ∃! ψ : C.Sq P M k l, C.vcomp ψ φ = β

/-- `φ : Sq M N f g` is opcartesian for the frame functor `(L, R) : C₁ ⥤ C₀ × C₀`. -/
def IsOpcartesian {a b c d : C.Obj} {M : C.H a b} {N : C.H c d} {f : a ⟶ c} {g : b ⟶ d}
    (φ : C.Sq M N f g) : Prop :=
  ∀ {x y : C.Obj} (P : C.H x y) (k : c ⟶ x) (l : d ⟶ y) (β : C.Sq M P (f ≫ k) (g ≫ l)),
    ∃! ψ : C.Sq N P k l, C.vcomp φ ψ = β

/-- A double category is a framed bicategory if the frame functor `(L, R) : C₁ ⥤ C₀ × C₀` is a
bifibration: all cartesian and all opcartesian lifts exist (Shulman; arXiv:2402.16296, 2.5). -/
def IsFramed : Prop :=
  (∀ {a b c d : C.Obj} (N : C.H c d) (f : a ⟶ c) (g : b ⟶ d),
    ∃ (M : C.H a b) (φ : C.Sq M N f g), C.IsCartesian φ) ∧
  (∀ {a b c d : C.Obj} (M : C.H a b) (f : a ⟶ c) (g : b ⟶ d),
    ∃ (N : C.H c d) (φ : C.Sq M N f g), C.IsOpcartesian φ)

/-- The squares of the globularly generated piece `γC`: the smallest class of squares that contains
all globular squares (both sides identities) and all unit squares `U_f` and is closed under
vertical and horizontal composition. -/
inductive GlobularlyGen : ∀ {a b c d : C.Obj} {M : C.H a b} {N : C.H c d}
    {f : a ⟶ c} {g : b ⟶ d}, C.Sq M N f g → Prop
  | glob {a b : C.Obj} {M N : C.H a b} (α : C.Sq M N (𝟙 a) (𝟙 b)) : GlobularlyGen α
  | unit {a b : C.Obj} (f : a ⟶ b) : GlobularlyGen (C.Usq f)
  | vcomp {a b c d e k : C.Obj} {M : C.H a b} {N : C.H c d} {P : C.H e k}
      {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ k}
      {α : C.Sq M N f g} {β : C.Sq N P f' g'} :
      GlobularlyGen α → GlobularlyGen β → GlobularlyGen (C.vcomp α β)
  | hcomp {a b c a' b' c' : C.Obj} {M : C.H a b} {M' : C.H b c} {N : C.H a' b'} {N' : C.H b' c'}
      {f : a ⟶ a'} {g : b ⟶ b'} {k : c ⟶ c'} {α : C.Sq M N f g} {β : C.Sq M' N' g k} :
      GlobularlyGen α → GlobularlyGen β → GlobularlyGen (C.hcomp α β)

/-- The class `V¹` of the vertical filtration: vertical composites of globular squares and unit
squares `U_f`. -/
inductive VertGen : ∀ {a b c d : C.Obj} {M : C.H a b} {N : C.H c d}
    {f : a ⟶ c} {g : b ⟶ d}, C.Sq M N f g → Prop
  | glob {a b : C.Obj} {M N : C.H a b} (α : C.Sq M N (𝟙 a) (𝟙 b)) : VertGen α
  | unit {a b : C.Obj} (f : a ⟶ b) : VertGen (C.Usq f)
  | vcomp {a b c d e k : C.Obj} {M : C.H a b} {N : C.H c d} {P : C.H e k}
      {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ k}
      {α : C.Sq M N f g} {β : C.Sq N P f' g'} :
      VertGen α → VertGen β → VertGen (C.vcomp α β)

/-- `C` has length 1 (arXiv:2310.18673, 2.4; arXiv:2402.16296, 2.3): every square of the globularly
generated piece `γC` is a vertical composite of globular squares and unit squares. -/
def LengthOne : Prop :=
  ∀ {a b c d : C.Obj} {M : C.H a b} {N : C.H c d} {f : a ⟶ c} {g : b ⟶ d} (α : C.Sq M N f g),
    C.GlobularlyGen α → C.VertGen α

/-- `VertGen` does not depend on how the sides are written: it is invariant under transport along
equalities of vertical arrows (sanity check, not used below). -/
theorem VertGen.transport {a b c d : C.Obj} {M : C.H a b} {N : C.H c d} {f f' : a ⟶ c}
    {g g' : b ⟶ d} (hf : f = f') (hg : g = g') {α : C.Sq M N f g} {α' : C.Sq M N f' g'}
    (e : α ≍ α') (hα : C.VertGen α) : C.VertGen α' := by
  subst hf; subst hg; cases e; exact hα

end DoubleCategory

/-- The conjecture of arXiv:2402.16296 (abstract and introduction) and arXiv:2310.18673
(introduction): every framed bicategory is of length 1.  The universe levels allow small
sets of objects and vertical arrows and large hom-categories of horizontal arrows, as for
bimodules over a set of rings. -/
def Statement : Prop :=
  ∀ C : DoubleCategory.{0, 0, 1, 1}, C.IsFramed → C.LengthOne

/-! ## The counterexample -/

/-- A set with a left action of the monoid `A`. -/
structure ASet (A : Type) [Monoid A] : Type 1 where
  /-- underlying set -/
  X : Type
  /-- action -/
  act : A → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ a b x, act (a * b) x = act a (act b x)

/-- Equivariant maps. -/
@[ext] structure AHom {A : Type} [Monoid A] (S T : ASet A) : Type where
  /-- underlying map -/
  fn : S.X → T.X
  equi : ∀ a x, fn (S.act a x) = T.act a (fn x)

instance (A : Type) [Monoid A] : Category (ASet A) where
  Hom := AHom
  id S := ⟨fun x => x, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.fn (f.fn x), fun a x => by rw [f.equi, g.equi]⟩

theorem map_id_fn {A B : Type} [Monoid A] [Monoid B] (F : ASet A ⥤ ASet B) (S : ASet A)
    (x : (F.obj S).X) : (F.map (𝟙 S)).fn x = x := by rw [F.map_id]; rfl

theorem map_comp_fn {A B : Type} [Monoid A] [Monoid B] (F : ASet A ⥤ ASet B) {S T W : ASet A}
    (f : S ⟶ T) (g : T ⟶ W) (x : (F.obj S).X) :
    (F.map (f ≫ g)).fn x = (F.map g).fn ((F.map f).fn x) := by rw [F.map_comp]; rfl

/-- Restriction of the action along `h`. -/
def res {A B : Type} [Monoid A] [Monoid B] (h : B →* A) : ASet A ⥤ ASet B where
  obj S := ⟨S.X, fun b x => S.act (h b) x, fun x => by rw [h.map_one, S.act_one],
    fun a b x => by rw [h.map_mul, S.act_mul]⟩
  map f := ⟨f.fn, fun b x => f.equi (h b) x⟩

/-- Coinduction along `h`, the right adjoint of `res h`. -/
def coind {A B : Type} [Monoid A] [Monoid B] (h : B →* A) : ASet B ⥤ ASet A where
  obj S := ⟨{φ : A → S.X // ∀ b a, φ (h b * a) = S.act b (φ a)},
    fun a φ => ⟨fun x => φ.1 (x * a), fun b x => (congrArg φ.1 (mul_assoc _ _ _)).trans (φ.2 _ _)⟩,
    fun φ => Subtype.ext (funext fun x => by simp),
    fun a b φ => Subtype.ext (funext fun x => by simp [mul_assoc])⟩
  map f := ⟨fun φ => ⟨fun x => f.fn (φ.1 x), fun b a => (congrArg f.fn (φ.2 b a)).trans (f.equi _ _)⟩, fun _ _ => rfl⟩

/-- Counit of `res h ⊣ coind h`. -/
def cou {A B : Type} [Monoid A] [Monoid B] (h : B →* A) (S : ASet B) :
    (res h).obj ((coind h).obj S) ⟶ S :=
  ⟨fun φ => φ.1 1, fun b φ => by
    have := φ.2 b 1
    simpa [res, coind] using this⟩

/-- Unit of `res h ⊣ coind h`. -/
def uni {A B : Type} [Monoid A] [Monoid B] (h : B →* A) (S : ASet A) :
    S ⟶ (coind h).obj ((res h).obj S) :=
  ⟨fun x => ⟨fun a => S.act a x, fun _ _ => S.act_mul _ _ _⟩, fun _ _ =>
    Subtype.ext (funext fun _ => (S.act_mul _ _ _).symm)⟩

/-- The four objects: `b` is the free monoid on two letters, `p` and `q` are copies of the free
monoid on one letter, `k` is the trivial monoid. -/
inductive Ob : Type
  | b | p | q | k

/-- The monoid of an object. -/
def Mon : Ob → Type
  | .b => FreeMonoid Bool
  | .p => Multiplicative ℕ
  | .q => Multiplicative ℕ
  | .k => PUnit

instance instMon : ∀ x, Monoid (Mon x)
  | .b => inferInstanceAs (Monoid (FreeMonoid Bool))
  | .p => inferInstanceAs (Monoid (Multiplicative ℕ))
  | .q => inferInstanceAs (Monoid (Multiplicative ℕ))
  | .k => inferInstanceAs (Monoid PUnit)

/-- The inclusion of the submonoid generated by the letter `i`. -/
def pw (i : Bool) : Multiplicative ℕ →* FreeMonoid Bool := powersHom _ (FreeMonoid.of i)

/-- The allowed monoid homomorphisms `Mon y →* Mon x`. -/
def Allowed : ∀ x y : Ob, (Mon y →* Mon x) → Prop
  | .b, .b, h => h = MonoidHom.id _
  | .p, .p, h => h = MonoidHom.id _
  | .q, .q, h => h = MonoidHom.id _
  | .k, .k, _ => True
  | .b, .p, h => h = pw true
  | .b, .q, h => h = pw false
  | .b, .k, _ => True
  | .p, .k, _ => True
  | .q, .k, _ => True
  | _, _, _ => False

theorem allowed_id : ∀ x, Allowed x x (MonoidHom.id _)
  | .b => rfl
  | .p => rfl
  | .q => rfl
  | .k => trivial

theorem allowed_comp : ∀ (x y z : Ob) (f : Mon y →* Mon x) (g : Mon z →* Mon y),
    Allowed x y f → Allowed y z g → Allowed x z (f.comp g) := by
  intro x y z f g hf hg
  cases x <;> cases y <;> cases z <;>
    first
    | exact hf.elim
    | exact hg.elim
    | trivial
    | (cases hf; cases hg; rfl)

instance : Category Ob where
  Hom x y := {h : Mon y →* Mon x // Allowed x y h}
  id x := ⟨MonoidHom.id _, allowed_id x⟩
  comp f g := ⟨f.1.comp g.1, allowed_comp _ _ _ _ _ f.2 g.2⟩

/-- Restriction along a vertical arrow. -/
abbrev R {x y : Ob} (f : x ⟶ y) : ASet (Mon x) ⥤ ASet (Mon y) := res f.1

/-- Squares: natural transformations `M ⋙ R g ⟶ R f ⋙ N`, written out in components. -/
@[ext] structure Sqr {a b c d : Ob} (M : ASet (Mon a) ⥤ ASet (Mon b))
    (N : ASet (Mon c) ⥤ ASet (Mon d)) (f : a ⟶ c) (g : b ⟶ d) : Type 1 where
  /-- components -/
  app : ∀ S : ASet (Mon a), (M.obj S).X → (N.obj ((R f).obj S)).X
  equi : ∀ S (t : Mon d) x, app S ((M.obj S).act (g.1 t) x) = (N.obj ((R f).obj S)).act t (app S x)
  nat : ∀ {S T : ASet (Mon a)} (φ : S ⟶ T) x,
    app T ((M.map φ).fn x) = (N.map ((R f).map φ)).fn (app S x)

/-- Vertical composition. -/
def sv {a b c d e k : Ob} {M : ASet (Mon a) ⥤ ASet (Mon b)} {N : ASet (Mon c) ⥤ ASet (Mon d)}
    {P : ASet (Mon e) ⥤ ASet (Mon k)} {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ k}
    (α : Sqr M N f g) (β : Sqr N P f' g') : Sqr M P (f ≫ f') (g ≫ g') where
  app S x := β.app _ (α.app S x)
  equi S t x := (congrArg _ (α.equi S (g'.1 t) x)).trans (β.equi _ t _)
  nat φ x := (congrArg _ (α.nat φ x)).trans (β.nat _ _)

/-- Horizontal composition. -/
def sh {a b c a' b' c' : Ob} {M : ASet (Mon a) ⥤ ASet (Mon b)} {M' : ASet (Mon b) ⥤ ASet (Mon c)}
    {N : ASet (Mon a') ⥤ ASet (Mon b')} {N' : ASet (Mon b') ⥤ ASet (Mon c')}
    {f : a ⟶ a'} {g : b ⟶ b'} {k : c ⟶ c'}
    (α : Sqr M N f g) (β : Sqr M' N' g k) : Sqr (M ⋙ M') (N ⋙ N') f k where
  app S x := (N'.map (X := (R g).obj (M.obj S)) (Y := N.obj ((R f).obj S))
    ⟨α.app S, α.equi S⟩).fn (β.app (M.obj S) x)
  equi S t x := (congrArg _ (β.equi _ t x)).trans (AHom.equi _ _ _)
  nat {S T} φ x := by
    refine (congrArg _ (β.nat (M.map φ) x)).trans ?_
    refine (map_comp_fn N' _ _ _).symm.trans ?_
    refine Eq.trans ?_ (map_comp_fn N' _ _ _)
    refine congrArg (fun z => (N'.map z).fn _) ?_
    exact AHom.ext (funext fun y => α.nat φ y)

/-- The globular square with identity components. -/
def sid {a b : Ob} (M : ASet (Mon a) ⥤ ASet (Mon b)) : Sqr M M (𝟙 a) (𝟙 b) where
  app _ x := x
  equi _ _ _ := rfl
  nat _ _ := rfl

/-- Unit squares. -/
def su {a b : Ob} (f : a ⟶ b) : Sqr (𝟭 (ASet (Mon a))) (𝟭 (ASet (Mon b))) f f where
  app _ x := x
  equi _ _ _ := rfl
  nat _ _ := rfl

/-- The double category of the counterexample. -/
def E : DoubleCategory.{0, 0, 1, 1} where
  Obj := Ob
  H a b := ASet (Mon a) ⥤ ASet (Mon b)
  Sq := Sqr
  vid := sid
  vcomp := sv
  vid_vcomp _ := HEq.rfl
  vcomp_vid _ := HEq.rfl
  vcomp_assoc _ _ _ := HEq.rfl
  U a := 𝟭 _
  Usq := su
  Usq_id _ := rfl
  Usq_comp _ _ := rfl
  comp M N := M ⋙ N
  hcomp := sh
  hcomp_vid M M' := Sqr.ext (funext fun S => funext fun x => map_id_fn M' (M.obj S) x)
  exchange := by
    intro a b c a' b' c' a'' b'' c'' M M' N N' P P' f g k f' g' k' α α' β β'
    refine Sqr.ext (funext fun S => funext fun x => ?_)
    refine (map_comp_fn P' (S := (R g').obj ((R g).obj (M.obj S)))
      (T := (R g').obj (N.obj ((R f).obj S))) (W := P.obj ((R f').obj ((R f).obj S)))
      ((R g').map ⟨α.app S, α.equi S⟩) ⟨β.app _, β.equi _⟩ _).trans ?_
    exact congrArg _ (β'.nat (S := (R g).obj (M.obj S)) (T := N.obj ((R f).obj S))
      ⟨α.app S, α.equi S⟩ _).symm
  assoc M N P := sid (M ⋙ N ⋙ P)
  assocInv M N P := sid (M ⋙ N ⋙ P)
  assoc_assocInv _ _ _ := HEq.rfl
  assocInv_assoc _ _ _ := HEq.rfl
  assoc_naturality := by
    intro a b c d a' b' c' d' M N P M' N' P' f g k l α β γ
    refine heq_of_eq (Sqr.ext (funext fun S => funext fun x => ?_))
    exact (map_comp_fn P' (S := (R k).obj (N.obj (M.obj S))) (T := N'.obj ((R g).obj (M.obj S)))
      (W := N'.obj (M'.obj ((R f).obj S))) ⟨β.app _, β.equi _⟩
      (N'.map (X := (R g).obj (M.obj S)) (Y := M'.obj ((R f).obj S)) ⟨α.app S, α.equi S⟩) _)
  lunit M := sid M
  lunitInv M := sid M
  lunit_lunitInv _ := HEq.rfl
  lunitInv_lunit _ := HEq.rfl
  lunit_naturality := by
    intro a b c d M N f g α
    exact heq_of_eq (Sqr.ext (funext fun S => funext fun x =>
      map_id_fn N ((R f).obj S) (α.app S x)))
  runit M := sid M
  runitInv M := sid M
  runit_runitInv _ := HEq.rfl
  runitInv_runit _ := HEq.rfl
  runit_naturality _ := HEq.rfl
  pentagon := by
    intro a b c d e M N P Q
    refine heq_of_eq (Sqr.ext (funext fun S => funext fun x => ?_))
    refine (map_id_fn (N ⋙ P ⋙ Q) (M.obj S) _).trans ?_
    exact map_id_fn Q _ _
  triangle M N := HEq.rfl

/-- Cartesian lifts. -/
theorem E_cart {a b c d : Ob} (N : ASet (Mon c) ⥤ ASet (Mon d)) (f : a ⟶ c) (g : b ⟶ d) :
    ∃ (M : ASet (Mon a) ⥤ ASet (Mon b)) (φ : Sqr M N f g),
      ∀ {x y : Ob} (P : ASet (Mon x) ⥤ ASet (Mon y)) (k : x ⟶ a) (l : y ⟶ b)
        (β : Sqr P N (k ≫ f) (l ≫ g)), ∃! ψ : Sqr P M k l, sv ψ φ = β := by
  refine ⟨R f ⋙ N ⋙ coind g.1,
    (⟨fun S φ => (cou g.1 _).fn φ, fun S t φ => (cou g.1 _).equi t φ, fun φ x => rfl⟩ :
      Sqr (R f ⋙ N ⋙ coind g.1) N f g), ?_⟩
  intro x y P k l β
  refine ⟨(⟨fun S z => ⟨fun t => β.app S ((P.obj S).act (l.1 t) z), ?_⟩, ?_, ?_⟩ :
      Sqr P (R f ⋙ N ⋙ coind g.1) k l), ?_, ?_⟩
  · intro t t'
    refine (congrArg (fun w => β.app S ((P.obj S).act w z)) (l.1.map_mul _ _)).trans ?_
    refine (congrArg (β.app S) ((P.obj S).act_mul _ _ _)).trans ?_
    exact β.equi S t _
  · intro S t z
    refine Subtype.ext (funext fun t' => ?_)
    exact congrArg (β.app S) (((P.obj S).act_mul _ _ _).symm.trans
      (congrArg (fun w => (P.obj S).act w z) (l.1.map_mul _ _).symm))
  · intro S T φ z
    refine Subtype.ext (funext fun t' => ?_)
    exact (congrArg (β.app T) ((P.map φ).equi _ _).symm).trans (β.nat φ _)
  · refine Sqr.ext (funext fun S => funext fun z => ?_)
    refine congrArg (β.app S) ?_
    exact (congrArg (fun w => (P.obj S).act w z) l.1.map_one).trans ((P.obj S).act_one z)
  · intro ψ hψ
    refine Sqr.ext (funext fun S => funext fun z => Subtype.ext (funext fun t => ?_))
    subst hψ
    have h1 := congrArg (fun w => w.1 1) (Sqr.equi ψ S t z)
    refine Eq.trans ?_ h1.symm
    exact congrArg (Sqr.app ψ S z).1 (one_mul t).symm

/-- Opcartesian lifts. -/
theorem E_opcart {a b c d : Ob} (M : ASet (Mon a) ⥤ ASet (Mon b)) (f : a ⟶ c) (g : b ⟶ d) :
    ∃ (N : ASet (Mon c) ⥤ ASet (Mon d)) (φ : Sqr M N f g),
      ∀ {x y : Ob} (P : ASet (Mon x) ⥤ ASet (Mon y)) (k : c ⟶ x) (l : d ⟶ y)
        (β : Sqr M P (f ≫ k) (g ≫ l)), ∃! ψ : Sqr N P k l, sv φ ψ = β := by
  refine ⟨coind f.1 ⋙ M ⋙ R g,
    (⟨fun S z => (M.map (uni f.1 S)).fn z, fun S t z => (M.map (uni f.1 S)).equi _ z, ?_⟩ :
      Sqr M (coind f.1 ⋙ M ⋙ R g) f g), ?_⟩
  · intro S T φ z
    refine (map_comp_fn M _ _ _).symm.trans (Eq.trans ?_ (map_comp_fn M _ _ _))
    refine congrArg (fun w => (M.map w).fn z) (AHom.ext (funext fun y => Subtype.ext
      (funext fun t => ?_)))
    exact (φ.equi _ _).symm
  intro x y P k l β
  refine ⟨(⟨fun S z => (P.map ((R k).map (cou f.1 S))).fn (β.app ((coind f.1).obj S) z),
    ?_, ?_⟩ : Sqr (coind f.1 ⋙ M ⋙ R g) P k l), ?_, ?_⟩
  · intro S t z
    exact (congrArg _ (β.equi _ t z)).trans (AHom.equi _ _ _)
  · intro S T φ z
    refine (congrArg _ (β.nat ((coind f.1).map φ) z)).trans ?_
    exact (map_comp_fn P _ _ _).symm.trans (map_comp_fn P
      ((R k).map (cou f.1 S)) ((R k).map φ) _)
  · refine Sqr.ext (funext fun S => funext fun z => ?_)
    refine (congrArg _ (β.nat (uni f.1 S) z)).trans ?_
    refine (map_comp_fn P _ _ _).symm.trans ?_
    refine Eq.trans ?_ (map_id_fn P _ _)
    refine congrArg (fun w => (P.map w).fn _) (AHom.ext (funext fun y => ?_))
    exact S.act_one y
  · intro ψ hψ
    refine Sqr.ext (funext fun S => funext fun z => ?_)
    subst hψ
    refine Eq.trans ?_ (Sqr.nat ψ (cou f.1 S) _)
    refine congrArg (Sqr.app ψ S) ?_
    refine Eq.trans ?_ (map_comp_fn M (uni f.1 ((coind f.1).obj S))
      ((coind f.1).map (cou f.1 S)) z)
    refine Eq.trans (map_id_fn M _ z).symm ?_
    refine congrArg (fun w => (M.map w).fn z) (AHom.ext (funext fun y => Subtype.ext
      (funext fun t => ?_)))
    exact congrArg y.1 (one_mul t).symm

theorem E_framed : E.IsFramed :=
  ⟨fun N f g => E_cart N f g, fun M f g => E_opcart M f g⟩

/-- The free `A`-set on one generator. -/
def free (A : Type) [Monoid A] : ASet A := ⟨A, fun a x => a * x, one_mul, mul_assoc⟩

/-- The map from the free `A`-set picking out `x`. -/
def pick {A : Type} [Monoid A] (S : ASet A) (x : S.X) : free A ⟶ S :=
  ⟨fun a => S.act a x, fun a y => S.act_mul a y x⟩

/-- Squares between units. -/
abbrev UU {a c : Ob} (f : a ⟶ c) := Sqr (𝟭 (ASet (Mon a))) (𝟭 (ASet (Mon c))) f f

/-- The element of `Mon a` representing a square between units. -/
def el {a c : Ob} {f : a ⟶ c} (ρ : UU f) : Mon a := ρ.app (free (Mon a)) (1 : Mon a)

theorem app_eq {a c : Ob} {f : a ⟶ c} (ρ : UU f) (S : ASet (Mon a)) (x : S.X) :
    ρ.app S x = S.act (el ρ) x := by
  have h1 := ρ.nat (pick S x) (1 : Mon a)
  exact (congrArg (ρ.app S) (S.act_one x).symm).trans h1

theorem el_comm {a c : Ob} {f : a ⟶ c} (ρ : UU f) (t : Mon c) :
    el ρ * f.1 t = f.1 t * el ρ := by
  have h1 := ρ.equi (free (Mon a)) t (1 : Mon a)
  have h2 := app_eq ρ (free (Mon a)) (f.1 t * 1 : Mon a)
  have h3 : el ρ * (f.1 t * 1) = f.1 t * el ρ := h2.symm.trans h1
  rwa [mul_one] at h3

theorem el_sv {a c e : Ob} {f : a ⟶ c} {g : c ⟶ e} (ρ : UU f) (σ : UU g) :
    el (sv ρ σ : UU (f ≫ g)) = f.1 (el σ) * el ρ :=
  app_eq σ ((R f).obj (free (Mon a))) (el ρ)

/-- Words in one letter only. -/
def Pure (w : FreeMonoid Bool) : Prop := ∃ i : Bool, ∃ n : ℕ, w = FreeMonoid.of i ^ n

/-- The invariant: a square of units from `b` to `k` is given by a word in one letter. -/
def Good : ∀ {a c : Ob} {f : a ⟶ c}, UU f → Prop
  | .b, .k, _, ρ => Pure (el ρ)
  | _, _, _, _ => True

theorem toList_pow (i : Bool) (n : ℕ) :
    FreeMonoid.toList (FreeMonoid.of i ^ n) = List.replicate n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', FreeMonoid.toList_mul, ih]; rfl

theorem comm_pow (i : Bool) (w : FreeMonoid Bool)
    (h : w * FreeMonoid.of i = FreeMonoid.of i * w) : ∃ n : ℕ, w = FreeMonoid.of i ^ n := by
  have key : ∀ l : List Bool, l ++ [i] = i :: l → l = List.replicate l.length i := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      have h' : x :: (l ++ [i]) = i :: x :: l := h
      injection h' with h1 h2
      subst h1
      rw [List.length_cons, List.replicate_succ, ← ih h2]
  have h2 := key (FreeMonoid.toList w) (congrArg (fun z => FreeMonoid.toList z) h)
  refine ⟨(FreeMonoid.toList w).length, ?_⟩
  apply FreeMonoid.ext
  rw [toList_pow]
  exact h2

theorem pw_comm (i : Bool) (w : FreeMonoid Bool) (h : ∀ t, w * pw i t = pw i t * w) :
    ∃ n : ℕ, w = FreeMonoid.of i ^ n := by
  have h1 := h (Multiplicative.ofAdd 1)
  have h2 : pw i (Multiplicative.ofAdd 1) = FreeMonoid.of i := pow_one _
  rw [h2] at h1
  exact comm_pow i w h1

theorem pure_pw (i : Bool) (t : Multiplicative ℕ) (n : ℕ) :
    Pure (pw i t * FreeMonoid.of i ^ n) :=
  ⟨i, Multiplicative.toAdd t + n, (pow_add _ _ _).symm⟩

theorem central_one (w : FreeMonoid Bool) (h : ∀ t, w * t = t * w) : w = 1 := by
  obtain ⟨n, hn⟩ := comm_pow true w (h _)
  obtain ⟨m, hm⟩ := comm_pow false w (h _)
  have h1 := congrArg (fun z => FreeMonoid.toList z) hn
  have h2 := congrArg (fun z => FreeMonoid.toList z) hm
  simp only [toList_pow] at h1 h2
  apply FreeMonoid.ext
  rw [h1]
  cases n with
  | zero => rfl
  | succ n =>
    exfalso
    have h3 : true ∈ FreeMonoid.toList w := by rw [h1]; simp
    rw [h2] at h3
    simp at h3

theorem good_sv {a c e : Ob} {f : a ⟶ c} {g : c ⟶ e} (ρ : UU f) (σ : UU g)
    (hρ : Good ρ) (hσ : Good σ) : Good (sv ρ σ : UU (f ≫ g)) := by
  cases a <;> cases e <;> try trivial
  have e1 := el_sv ρ σ
  have e2 := el_comm ρ
  change Pure (el (sv ρ σ : UU (f ≫ g)))
  rw [e1]
  obtain ⟨f, hf⟩ := f
  cases c
  · cases hf
    have h1 : el ρ = 1 := central_one _ fun t => e2 t
    rw [h1, mul_one]
    exact hσ
  · cases hf
    obtain ⟨n, hn⟩ := pw_comm true (el ρ) (fun t => e2 t)
    rw [hn]
    exact pure_pw true _ n
  · cases hf
    obtain ⟨n, hn⟩ := pw_comm false (el ρ) (fun t => e2 t)
    rw [hn]
    exact pure_pw false _ n
  · have h1 : f (el σ) = 1 := f.map_one
    change Pure (f (el σ) * el ρ)
    rw [h1, one_mul]
    exact hρ

theorem good_glob {a : Ob} (ρ : UU (𝟙 a)) : Good ρ := by cases a <;> trivial

theorem good_su {a c : Ob} (f : a ⟶ c) : Good (su f) := by
  cases a <;> cases c <;> try trivial
  exact ⟨true, 0, rfl⟩

/-- Normal form of vertical composites: globular, or globular–good square of units–globular. -/
inductive NF : ∀ {a b c d : Ob} {M : ASet (Mon a) ⥤ ASet (Mon b)}
    {N : ASet (Mon c) ⥤ ASet (Mon d)} {f : a ⟶ c} {g : b ⟶ d}, Sqr M N f g → Prop
  | glob {a b : Ob} {M N : ASet (Mon a) ⥤ ASet (Mon b)} (γ α : Sqr M N (𝟙 a) (𝟙 b))
      (hα : γ = α) : NF α
  | thru {a c : Ob} {M : ASet (Mon a) ⥤ ASet (Mon a)} {N : ASet (Mon c) ⥤ ASet (Mon c)}
      {f : a ⟶ c} (γ : Sqr M (𝟭 _) (𝟙 a) (𝟙 a)) (ρ : UU f) (δ : Sqr (𝟭 _) N (𝟙 c) (𝟙 c))
      (hρ : Good ρ) (α : Sqr M N f f) (hα : α = sv (sv γ ρ) δ) : NF α

theorem NF.comp {a b c d e k : Ob} {M : ASet (Mon a) ⥤ ASet (Mon b)}
    {N : ASet (Mon c) ⥤ ASet (Mon d)} {P : ASet (Mon e) ⥤ ASet (Mon k)}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ k}
    {α : Sqr M N f g} {β : Sqr N P f' g'} (hα : NF α) (hβ : NF β) : NF (sv α β) := by
  cases hα with
  | glob κ _ h =>
    subst h
    cases hβ with
    | glob κ' _ h' => subst h'; exact NF.glob (sv κ κ') _ rfl
    | thru γ ρ δ hρ _ h' => subst h'; exact NF.thru (sv κ γ) ρ δ hρ _ rfl
  | thru γ ρ δ hρ _ h =>
    subst h
    cases hβ with
    | glob κ' _ h' => subst h'; exact NF.thru γ ρ (sv δ κ') hρ _ rfl
    | thru γ' ρ' δ' hρ' _ h' =>
      subst h'
      exact NF.thru γ (sv (sv ρ (sv δ γ' : UU (𝟙 _))) ρ') δ'
        (good_sv _ _ (good_sv ρ (sv δ γ' : UU (𝟙 _)) hρ (good_glob _)) hρ') _ rfl

theorem nf_of_vertGen {a b c d : E.Obj} {M : E.H a b} {N : E.H c d} {f : a ⟶ c} {g : b ⟶ d}
    {α : E.Sq M N f g} (hα : E.VertGen α) : NF α := by
  induction hα with
  | glob α => exact NF.glob α α rfl
  | unit f => exact NF.thru (sid _) (su f) (sid _) (good_su f) _ rfl
  | vcomp _ _ h1 h2 => exact NF.comp h1 h2

theorem good_of_nf {a c : Ob} {f : a ⟶ c} (α : UU f) (h : NF α) : Good α := by
  cases h with
  | glob => exact good_glob _
  | thru γ ρ δ hρ _ h =>
    subst h
    exact good_sv (sv γ ρ : UU f) δ (good_sv (γ : UU (𝟙 _)) ρ (good_glob _) hρ) (good_glob _)

/-- The vertical arrow `b ⟶ p`. -/
def bp : Ob.b ⟶ Ob.p := ⟨pw true, rfl⟩
/-- The vertical arrow `b ⟶ q`. -/
def bq : Ob.b ⟶ Ob.q := ⟨pw false, rfl⟩
/-- The vertical arrow `p ⟶ k`. -/
def pk : Ob.p ⟶ Ob.k := ⟨1, trivial⟩
/-- The vertical arrow `q ⟶ k`. -/
def qk : Ob.q ⟶ Ob.k := ⟨1, trivial⟩
/-- The vertical arrow `b ⟶ k`. -/
def bk : Ob.b ⟶ Ob.k := ⟨1, trivial⟩

theorem bpk : bp ≫ pk = bk := Subtype.ext (MonoidHom.ext fun _ => map_one (pw true))
theorem bqk : bq ≫ qk = bk := Subtype.ext (MonoidHom.ext fun _ => map_one (pw false))

/-- Action of the generator, on sets with an action of the free monoid on one letter. -/
def tp : UU (𝟙 Ob.p) where
  app S x := S.act (Multiplicative.ofAdd (1 : ℕ)) x
  equi S t x := by
    refine (S.act_mul _ _ _).symm.trans (Eq.trans ?_ (S.act_mul _ _ _))
    exact congrArg (fun w => S.act w x) (mul_comm (G := Multiplicative ℕ) _ _)
  nat φ x := (φ.equi _ x).symm

/-- The same for the second copy. -/
def tq : UU (𝟙 Ob.q) where
  app S x := S.act (Multiplicative.ofAdd (1 : ℕ)) x
  equi S t x := by
    refine (S.act_mul _ _ _).symm.trans (Eq.trans ?_ (S.act_mul _ _ _))
    exact congrArg (fun w => S.act w x) (mul_comm (G := Multiplicative ℕ) _ _)
  nat φ x := (φ.equi _ x).symm

/-- The square given by the first letter. -/
def sp : UU (bp ≫ pk) := sv (sv (su bp) tp) (su pk)
/-- The square given by the second letter. -/
def sq : UU (bq ≫ qk) := sv (sv (su bq) tq) (su qk)

theorem gen_sp : E.GlobularlyGen sp :=
  .vcomp (.vcomp (DoubleCategory.GlobularlyGen.unit (C := E) bp) (DoubleCategory.GlobularlyGen.glob (C := E) tp))
    (DoubleCategory.GlobularlyGen.unit (C := E) pk)
theorem gen_sq : E.GlobularlyGen sq :=
  .vcomp (.vcomp (DoubleCategory.GlobularlyGen.unit (C := E) bq) (DoubleCategory.GlobularlyGen.glob (C := E) tq))
    (DoubleCategory.GlobularlyGen.unit (C := E) qk)

theorem not_pure : ¬ Pure (FreeMonoid.of true * FreeMonoid.of false) := by
  rintro ⟨i, n, h⟩
  have h1 := congrArg (fun z => FreeMonoid.toList z) h
  simp only [toList_pow, FreeMonoid.toList_of, FreeMonoid.toList_mul] at h1
  have h2 : true ∈ List.replicate n i := by rw [← h1]; simp
  have h3 : false ∈ List.replicate n i := by rw [← h1]; simp
  simp at h2 h3
  exact absurd (h2.2.symm.trans h3.2) (by decide)

/-- The conjecture is false. -/
theorem solution : ¬ Statement := by
  intro H
  have e : bq ≫ qk = bp ≫ pk := bqk.trans bpk.symm
  obtain ⟨σ, hσ, eσ⟩ : ∃ σ : UU (bp ≫ pk), E.GlobularlyGen σ ∧
      el σ = (FreeMonoid.of false : FreeMonoid Bool) := by
    rw [← e]
    exact ⟨sq, gen_sq, by exact mul_one (M := FreeMonoid Bool) _⟩
  have h1 := nf_of_vertGen (H E E_framed _ (.hcomp gen_sp hσ))
  have h2 : Pure (el (sh sp σ : UU (bp ≫ pk))) := good_of_nf (sh sp σ : UU (bp ≫ pk)) h1
  have h3 : el (sh sp σ : UU (bp ≫ pk)) =
      (FreeMonoid.of true * FreeMonoid.of false : FreeMonoid Bool) := by
    refine Eq.trans ?_ (congrArg (fun w : FreeMonoid Bool => FreeMonoid.of true * w) eσ)
    rfl
  rw [h3] at h2
  exact not_pure h2

end Swarm
