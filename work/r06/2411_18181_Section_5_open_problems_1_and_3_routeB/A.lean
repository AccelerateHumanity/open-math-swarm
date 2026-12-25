import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Swarm
open FirstOrder FirstOrder.Language

/-- The structure `(ℤ, <)`. -/
instance orderStr : Language.order.Structure ℤ := FirstOrder.Language.orderStructure ℤ

/-- one binary relation symbol. -/
inductive SuccRel : ℕ → Type
  | succ : SuccRel 2

/-- language of successor -/
def succLang : FirstOrder.Language := ⟨fun _ => Empty, SuccRel⟩

/-- The structure `(ℤ, y = x + 1)`. -/
instance succStr : succLang.Structure ℤ where
  funMap := fun f _ => nomatch f
  RelMap | .succ => fun v => v 1 = v 0 + 1

/-- definable without parameters, as predicates -/
def Df (L : FirstOrder.Language.{0,0}) [L.Structure ℤ] {α : Type} (P : (α → ℤ) → Prop) : Prop :=
  (∅ : Set ℤ).Definable L {v | P v}

section closure
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {α β γ : Type}

lemma Df.congr {P Q : (α → ℤ) → Prop} (h : Df L P) (e : ∀ v, P v ↔ Q v) : Df L Q := by
  have : P = Q := funext fun v => propext (e v)
  exact this ▸ h

lemma Df.re {P : (α → ℤ) → Prop} (h : Df L P) (f : α → β) :
    Df L (fun v : β → ℤ => P (fun i => v (f i))) := Set.Definable.preimage_comp f h

lemma Df.not {P : (α → ℤ) → Prop} (h : Df L P) : Df L (fun v => ¬ P v) := Set.Definable.compl h

lemma Df.and {P Q : (α → ℤ) → Prop} (h : Df L P) (h' : Df L Q) : Df L (fun v => P v ∧ Q v) :=
  Set.Definable.inter h h'

lemma Df.or {P Q : (α → ℤ) → Prop} (h : Df L P) (h' : Df L Q) : Df L (fun v => P v ∨ Q v) :=
  Set.Definable.union h h'

lemma Df.imp {P Q : (α → ℤ) → Prop} (h : Df L P) (h' : Df L Q) : Df L (fun v => P v → Q v) :=
  (h.not.or h').congr fun v => by tauto

lemma Df.iff {P Q : (α → ℤ) → Prop} (h : Df L P) (h' : Df L Q) : Df L (fun v => (P v ↔ Q v)) :=
  ((h.imp h').and (h'.imp h)).congr fun v => by tauto

lemma Df.const (p : Prop) : Df L (fun _ : α → ℤ => p) := by
  by_cases hp : p
  · have := Set.definable_univ (L := L) (A := (∅ : Set ℤ)) (α := α)
    unfold Df; convert this using 1; ext v; simp [hp]
  · have := Set.definable_empty (L := L) (A := (∅ : Set ℤ)) (α := α)
    unfold Df; convert this using 1; ext v; simp [hp]

lemma Df.exF [Finite β] {P : (α → ℤ) → (β → ℤ) → Prop}
    (h : Df L (fun u : α ⊕ β → ℤ => P (fun i => u (.inl i)) (fun j => u (.inr j)))) :
    Df L (fun v => ∃ w, P v w) := Set.Definable.exists_of_finite h

lemma Df.allF [Finite β] {P : (α → ℤ) → (β → ℤ) → Prop}
    (h : Df L (fun u : α ⊕ β → ℤ => P (fun i => u (.inl i)) (fun j => u (.inr j)))) :
    Df L (fun v => ∀ w, P v w) := Set.Definable.forall_of_finite h

lemma Df.ex1 {P : (α → ℤ) → ℤ → Prop}
    (h : Df L (fun u : α ⊕ Unit → ℤ => P (fun i => u (.inl i)) (u (.inr ())))) :
    Df L (fun v => ∃ z, P v z) := by
  refine (Df.exF (β := Unit) (P := fun v w => P v (w ())) h).congr fun v => ?_
  exact ⟨fun ⟨w, hw⟩ => ⟨_, hw⟩, fun ⟨z, hz⟩ => ⟨fun _ => z, hz⟩⟩

lemma Df.all1 {P : (α → ℤ) → ℤ → Prop}
    (h : Df L (fun u : α ⊕ Unit → ℤ => P (fun i => u (.inl i)) (u (.inr ())))) :
    Df L (fun v => ∀ z, P v z) := by
  refine (Df.allF (β := Unit) (P := fun v w => P v (w ())) h).congr fun v => ?_
  exact ⟨fun hw z => hw fun _ => z, fun hz w => hz _⟩

lemma Df.exι {ι : Type} [Finite ι] {P : ι → (α → ℤ) → Prop} (h : ∀ i, Df L (P i)) :
    Df L (fun v => ∃ i, P i v) := by
  have := Set.definable_iUnion_of_finite (L := L) (A := ∅) (f := fun i => {v | P i v}) h
  unfold Df; convert this using 1; ext v; simp

lemma Df.allι {ι : Type} [Finite ι] {P : ι → (α → ℤ) → Prop} (h : ∀ i, Df L (P i)) :
    Df L (fun v => ∀ i, P i v) := by
  have := Set.definable_iInter_of_finite (L := L) (A := ∅) (f := fun i => {v | P i v}) h
  unfold Df; convert this using 1; ext v; simp

lemma Df.eq (i j : α) : Df L (fun v : α → ℤ => v i = v j) := by
  refine Set.empty_definable_iff.2 ⟨(Term.var i).equal (Term.var j), ?_⟩
  ext v; simp
end closure

/-- `m`-indistinguishable -/
def Ind {α : Type} (m : ℤ) (a b : α → ℤ) : Prop :=
  ∀ i j, (a i < a j ↔ b i < b j) ∧ (|a i - a j| ≤ m ∨ |b i - b j| ≤ m → a i - a j = b i - b j)

lemma Ind.symm {α : Type} {m : ℤ} {a b : α → ℤ} (h : Ind m a b) : Ind m b a := fun i j =>
  ⟨(h i j).1.symm, fun hh => ((h i j).2 hh.symm).symm⟩

lemma Ind.mono {α : Type} {m m' : ℤ} (hm : m ≤ m') {a b : α → ℤ} (h : Ind m' a b) : Ind m a b :=
  fun i j => ⟨(h i j).1, fun hh => (h i j).2 (hh.imp (fun x => x.trans hm) (fun x => x.trans hm))⟩

lemma Ind.re {α β : Type} {m : ℤ} {a b : α → ℤ} (h : Ind m a b) (f : β → α) :
    Ind m (fun i => a (f i)) (fun i => b (f i)) := fun i j => h _ _

lemma ind_iff {α : Type} {m : ℤ} {a b : α → ℤ} : Ind m a b ↔
    ∀ i j, a i ≤ a j → b i ≤ b j ∧ (a j - a i ≤ m ∨ b j - b i ≤ m → a j - a i = b j - b i)
      ∧ (a i < a j → b i < b j) := by
  constructor
  · intro h i j hij
    have h1 := h i j; have h2 := h j i
    have h3 : b i ≤ b j := by by_contra hc; have := h2.1.2 (by omega); omega
    refine ⟨h3, fun hh => ?_, h1.1.1⟩
    apply h2.2
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; exact hh
  · intro h i j
    have h1 := h i j; have h2 := h j i
    refine ⟨⟨fun hh => (h1 hh.le).2.2 hh, fun hh => ?_⟩, fun hh => ?_⟩
    · by_contra hc; have := (h2 (by omega)).1; omega
    · rcases le_total (a i) (a j) with hij | hij
      · have := h1 hij
        rw [abs_sub_comm (a i), abs_sub_comm (b i), abs_of_nonneg (by omega),
          abs_of_nonneg (by omega)] at hh
        have := this.2.1 hh; omega
      · have := h2 hij
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at hh
        have := this.2.1 hh; omega

lemma ind_step {α : Type} [Finite α] {m : ℤ} (hm : 0 ≤ m) {a b : α → ℤ} (h : Ind (2*m+1) a b)
    (x : ℤ) : ∃ y, ∀ i, (a i < x ↔ b i < y) ∧ (x < a i ↔ y < b i) ∧
      (|a i - x| ≤ m ∨ |b i - y| ≤ m → a i - x = b i - y) := by
  classical
  by_cases hn : ∃ i, |a i - x| ≤ m
  · obtain ⟨i, hi⟩ := hn
    refine ⟨b i - a i + x, fun j => ?_⟩
    have h1 := h i j; have h2 := h j i
    rw [abs_le] at hi
    simp only [abs_le] at h1 h2 ⊢
    by_cases hc : a j - a i = b j - b i
    · refine ⟨by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, by omega⟩
  · push Not at hn
    by_cases hL : ∃ i, a i < x
    · obtain ⟨i, hi, hmax⟩ := (Set.toFinite {i | a i < x}).exists_maximalFor a _ hL
      refine ⟨b i + m + 1, fun j => ?_⟩
      have h1 := h i j; have h2 := h j i
      have hni := hn i; have hnj := hn j
      simp only [Set.mem_ofPred_eq] at hi hmax
      have hmj : a j < x → a j ≤ a i := fun hj => by
        rcases le_total (a j) (a i) with h | h
        · exact h
        · exact hmax hj h
      simp only [abs_le, lt_abs] at h1 h2 hni hnj ⊢
      refine ⟨by omega, by omega, by omega⟩
    · push Not at hL
      by_cases hR : ∃ i : α, True
      · obtain ⟨i, _, hmin⟩ := (Set.toFinite {i : α | True}).exists_minimalFor b _ hR
        refine ⟨b i - m - 1, fun j => ?_⟩
        have hnj := hn j; have := hL j
        have hmj : b i ≤ b j := by
          rcases le_total (b i) (b j) with h | h
          · exact h
          · exact hmin trivial h
        simp only [abs_le, lt_abs] at hnj ⊢
        refine ⟨by omega, by omega, by omega⟩
      · exact ⟨0, fun i => (hR ⟨i, trivial⟩).elim⟩

/-- boundary -/
def Bd {α : Type} (P : (α → ℤ) → Prop) (m : ℤ) : Prop := ∀ a b, Ind m a b → (P a ↔ P b)

lemma bounded_bd {α : Type} [Finite α] {n : ℕ} (φ : Language.order.BoundedFormula α n) :
    ∃ m : ℤ, 0 ≤ m ∧ ∀ (a b : α → ℤ) (x y : Fin n → ℤ), Ind m (Sum.elim a x) (Sum.elim b y) →
      (φ.Realize a x ↔ φ.Realize b y) := by
  have hterm : ∀ {k : ℕ} (t : Language.order.Term (α ⊕ Fin k)), ∃ i, t = Term.var i := by
    intro k t
    cases t with
    | var i => exact ⟨i, rfl⟩
    | func f _ => exact nomatch f
  induction φ with
  | falsum => exact ⟨0, le_rfl, fun a b x y _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := hterm t₁
    obtain ⟨j, rfl⟩ := hterm t₂
    refine ⟨0, le_rfl, fun a b x y h => ?_⟩
    have h1 := h i j; have h2 := h j i
    simp only [BoundedFormula.Realize, Term.realize_var]
    omega
  | rel R ts =>
    refine ⟨0, le_rfl, fun a b x y h => ?_⟩
    cases R
    obtain ⟨i, hi⟩ := hterm (ts 0)
    obtain ⟨j, hj⟩ := hterm (ts 1)
    have h2 := h j i
    simp only [BoundedFormula.Realize]
    show ((ts 0).realize _ ≤ (ts 1).realize _) ↔ ((ts 0).realize _ ≤ (ts 1).realize _)
    rw [hi, hj]
    simp only [Term.realize_var]
    omega
  | imp f g hf hg =>
    obtain ⟨m, hm, h1⟩ := hf
    obtain ⟨m', hm', h2⟩ := hg
    refine ⟨max m m', by omega, fun a b x y h => ?_⟩
    simp only [BoundedFormula.realize_imp]
    rw [h1 a b x y (h.mono (le_max_left _ _)), h2 a b x y (h.mono (le_max_right _ _))]
  | @all k f hf =>
    obtain ⟨m, hm, h1⟩ := hf
    have key : ∀ (a b : α → ℤ) (x y : Fin k → ℤ), Ind (2*m+1) (Sum.elim a x) (Sum.elim b y) →
        (∀ z, f.Realize b (Fin.snoc y z)) → ∀ z, f.Realize a (Fin.snoc x z) := by
      intro a b x y h H z
      obtain ⟨w, hw⟩ := ind_step hm h z
      refine (h1 a b _ _ ?_).2 (H w)
      have e : ∀ (a : α → ℤ) (x : Fin k → ℤ) (z : ℤ), (Sum.elim a (Fin.snoc x z : Fin (k+1) → ℤ)) =
          fun i => (Sum.elim (Sum.elim a x) (fun _ : Unit => z) : (α ⊕ Fin k) ⊕ Unit → ℤ)
            (Sum.elim (fun i => .inl (.inl i))
              (Fin.lastCases (.inr ()) (fun j => .inl (.inr j))) i) := by
        intro a x z; funext i
        rcases i with i | i
        · rfl
        · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [e, e b]
      apply Ind.re
      rintro (i | i) (j | j)
      · exact (h.mono (by omega)) i j
      · exact ⟨(hw i).1, (hw i).2.2⟩
      · refine ⟨(hw j).2.1, fun hh => ?_⟩
        have := (hw j).2.2
        simp only [Sum.elim_inl, Sum.elim_inr] at hh ⊢
        rw [abs_sub_comm z, abs_sub_comm w] at hh
        have := this hh; omega
      · simp
    refine ⟨2*m+1, by omega, fun a b x y h => ?_⟩
    simp only [BoundedFormula.realize_all]
    exact ⟨key b a y x h.symm, key a b x y h⟩

lemma Df.bd {α : Type} [Finite α] {P : (α → ℤ) → Prop} (h : Df Language.order P) :
    ∃ m : ℤ, 0 ≤ m ∧ Bd P m := by
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 h
  obtain ⟨m, hm, H⟩ := bounded_bd φ
  refine ⟨m, hm, fun a b hab => ?_⟩
  have e : ∀ a, P a ↔ φ.Realize a := fun a =>
    Iff.of_eq (congrArg (fun s : Set (α → ℤ) => a ∈ s) hφ)
  rw [e, e]
  refine H a b _ _ ?_
  rintro (i | i) (j | j)
  · exact hab i j
  · exact j.elim0
  · exact i.elim0
  · exact i.elim0
