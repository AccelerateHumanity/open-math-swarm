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

/-! ### differences -/
section T2
open Pointwise
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {α β γ : Type}

/-- the relation `y - x ∈ F` is definable -/
def T2 (L : FirstOrder.Language.{0,0}) [L.Structure ℤ] (F : Set ℤ) : Prop :=
  Df L (fun v : Fin 2 → ℤ => v 1 - v 0 ∈ F)

lemma T2.df {F : Set ℤ} (h : T2 L F) (i j : α) : Df L (fun v : α → ℤ => v j - v i ∈ F) :=
  Df.re h ![i, j]

/-- bounded differences -/
def D0 (L : FirstOrder.Language.{0,0}) [L.Structure ℤ] (k : ℤ) : Prop :=
  ∃ F : Set ℤ, F.Finite ∧ k ∈ F ∧ T2 L F

lemma T2.neg {F : Set ℤ} (h : T2 L F) : T2 L (-F) :=
  (h.df (1 : Fin 2) 0).congr fun v => by rw [Set.mem_neg, neg_sub]

lemma T2.inter {F G : Set ℤ} (h : T2 L F) (h' : T2 L G) : T2 L (F ∩ G) := Df.and h h'
lemma T2.union {F G : Set ℤ} (h : T2 L F) (h' : T2 L G) : T2 L (F ∪ G) := Df.or h h'
lemma T2.compl {F : Set ℤ} (h : T2 L F) : T2 L (Fᶜ) := Df.not h
lemma T2.sdiff {F G : Set ℤ} (h : T2 L F) (h' : T2 L G) : T2 L (F \ G) := Df.and h h'.not
lemma T2.zero : T2 L ({0} : Set ℤ) :=
  (Df.eq (0 : Fin 2) 1).congr fun v => by rw [Set.mem_singleton_iff]; omega

lemma D0.zero : D0 L 0 := ⟨{0}, Set.finite_singleton 0, rfl, T2.zero⟩
lemma D0.neg {k : ℤ} (h : D0 L k) : D0 L (-k) := by
  obtain ⟨F, hf, hk, h⟩ := h
  exact ⟨-F, hf.neg, by simpa using hk, h.neg⟩
lemma D0.add {k l : ℤ} (h : D0 L k) (h' : D0 L l) : D0 L (k + l) := by
  obtain ⟨F, hf, hk, h⟩ := h
  obtain ⟨G, hg, hl, h'⟩ := h'
  refine ⟨F + G, hf.add hg, Set.add_mem_add hk hl, ?_⟩
  have : Df L (fun v : Fin 2 → ℤ => ∃ z, z - v 0 ∈ F ∧ v 1 - z ∈ G) :=
    Df.ex1 ((h.df (α := Fin 2 ⊕ Unit) (.inl 0) (.inr ())).and
      (h'.df (α := Fin 2 ⊕ Unit) (.inr ()) (.inl 1)))
  refine this.congr fun v => ⟨fun ⟨z, h1, h2⟩ => ?_, fun hh => ?_⟩
  · exact ⟨_, h1, _, h2, by ring⟩
  · obtain ⟨f, hf, g, hg, e⟩ := hh
    simp only at e
    exact ⟨v 0 + f, by simpa using hf, by
      have : v 1 - (v 0 + f) = g := by omega
      rwa [this]⟩
lemma D0.sub {k l : ℤ} (h : D0 L k) (h' : D0 L l) : D0 L (k - l) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma common_F {B : Type} [Finite B] {o : B → ℤ} (h : ∀ e, D0 L (o e)) :
    ∃ F : Set ℤ, F.Finite ∧ T2 L F ∧ ∀ e, o e ∈ F := by
  choose F h1 h2 h3 using h
  refine ⟨⋃ e, F e, Set.finite_iUnion h1, ?_, fun e => Set.mem_iUnion.2 ⟨e, h2 e⟩⟩
  exact (Df.exι h3).congr fun v => by simp
end T2

lemma cover {S : Set ℤ} (h : S.Finite) : ∃ (s : ℕ) (P : Fin s → ℤ), ∀ z ∈ S, ∃ i, z = P i := by
  obtain ⟨s, f, hf⟩ := h.fin_param
  exact ⟨s, f, fun z hz => by
    have := hf.2 ▸ hz
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.symm⟩⟩

lemma bd_shift {α : Type} {P : (α → ℤ) → Prop} {m : ℤ} (h : Bd P m) (a : α → ℤ) (c : ℤ) :
    P (fun i => a i + c) ↔ P a :=
  h _ _ fun i j => ⟨by omega, fun _ => by omega⟩

lemma infinite_gap {S : Set ℤ} (h : S.Infinite) (N : ℤ) : ∃ d ∈ S, ∃ d' ∈ S, N < d' - d := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := h.nonempty
  refine h ((Set.finite_Icc (x - N) (x + N)).subset fun y hy => ?_)
  have := hc x hx y hy; have := hc y hy x hx
  constructor <;> omega

lemma bdd_abs {S : Set ℤ} (h : S.Finite) : ∃ N : ℤ, 0 ≤ N ∧ ∀ z ∈ S, -N ≤ z ∧ z ≤ N := by
  obtain ⟨M, hM⟩ := (h.image fun z => |z|).bddAbove
  refine ⟨max M 0, by omega, fun z hz => ?_⟩
  have : |z| ≤ M := hM ⟨z, hz, rfl⟩
  have := abs_le.1 this
  constructor <;> omega

/-! ### hitting sets -/
section hit
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {γ : Type}

def Hit (H : Set (γ → ℤ)) {s : ℕ} (p : Fin s → ℤ) : Prop := ∀ w ∈ H, ∃ j i, w j = p i

lemma hit_finite [Finite γ] : ∀ (s : ℕ) (H : Set (γ → ℤ)),
    (∀ s' < s, ¬ ∃ p : Fin s' → ℤ, Hit H p) → {p : Fin s → ℤ | Hit H p}.Finite := by
  intro s
  induction s with
  | zero => intro H _; exact Set.toFinite _
  | succ s ih =>
    intro H hs
    have hne : H.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      exact hs 0 (by omega) ⟨Fin.elim0, fun w hw => by simp [hc] at hw⟩
    obtain ⟨w, hw⟩ := hne
    let H' : γ → Set (γ → ℤ) := fun j => {v | v ∈ H ∧ ∀ l, v l ≠ w j}
    have hfin : ∀ j, {q : Fin s → ℤ | Hit (H' j) q}.Finite := by
      intro j
      refine ih _ fun s' hs' ⟨q, hq⟩ => hs (s'+1) (by omega) ⟨Fin.cons (w j) q, fun v hv => ?_⟩
      by_cases hc : ∀ l, v l ≠ w j
      · obtain ⟨a, i, hi⟩ := hq v ⟨hv, hc⟩
        exact ⟨a, i.succ, by simpa using hi⟩
      · push Not at hc
        obtain ⟨l, hl⟩ := hc
        exact ⟨l, 0, by simpa using hl⟩
    refine (Set.finite_iUnion fun i : Fin (s+1) => Set.finite_iUnion fun j : γ =>
      (hfin j).image (fun q => (Fin.insertNth i (w j) q : Fin (s+1) → ℤ))).subset fun p hp => ?_
    obtain ⟨j, i, hij⟩ := hp w hw
    simp only [Set.mem_iUnion]
    refine ⟨i, j, fun k => p (i.succAbove k), ?_, ?_⟩
    · intro v hv
      obtain ⟨a, k, hk⟩ := hp v hv.1
      have : k ≠ i := fun e => hv.2 a (by rw [hk, e, hij])
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq this
      exact ⟨a, k', hk⟩
    · rw [hij]; exact Fin.insertNth_self_removeNth i p

lemma hitting (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite γ] {H : ℤ → (γ → ℤ) → Prop}
    (hH : Df L (fun v : Unit ⊕ γ → ℤ => H (v (.inl ())) (fun j => v (.inr j)))) {C : ℤ}
    (hC : ∀ x w, H x w → ∃ j, |x - w j| ≤ C) :
    ∃ F : Set ℤ, F.Finite ∧ (∀ k ∈ F, D0 L k) ∧ ∀ x w, H x w → ∃ j, w j - x ∈ F := by
  classical
  have hsh : ∀ x w c, H (x + c) (fun j => w j + c) ↔ H x w := by
    intro x w c
    obtain ⟨m, _, hm⟩ := (hL hH).bd
    exact bd_shift hm (Sum.elim (fun _ => x) w) c
  have hex : ∃ s : ℕ, ∃ p : Fin s → ℤ, Hit {w | H 0 w} p := by
    obtain ⟨s, P, hP⟩ := cover (Set.finite_Icc (-C) C)
    refine ⟨s, P, fun w hw => ?_⟩
    obtain ⟨j, hj⟩ := hC 0 w hw
    have := abs_le.1 hj
    obtain ⟨i, hi⟩ := hP (w j) ⟨by omega, by omega⟩
    exact ⟨j, i, hi⟩
  let s := Nat.find hex
  have hs : ∃ p : Fin s → ℤ, Hit {w | H 0 w} p := Nat.find_spec hex
  have hmin : ∀ s' < s, ¬ ∃ p : Fin s' → ℤ, Hit {w | H 0 w} p := fun s' h => Nat.find_min hex h
  let F : Set ℤ := {k | ∃ p : Fin s → ℤ, Hit {w | H 0 w} p ∧ ∃ i, k = p i}
  have hF : F.Finite := by
    refine ((hit_finite s _ hmin).biUnion fun p _ => Set.finite_range p).subset ?_
    rintro k ⟨p, hp, i, rfl⟩
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, i, rfl⟩
  have hT : T2 L F := by
    have h1 : Df L (fun v : Fin 2 → ℤ => ∃ p : Fin s → ℤ,
        (∀ w : γ → ℤ, H (v 0) w → ∃ j i, w j = p i) ∧ ∃ i, v 1 = p i) := by
      refine Df.exF (.and (Df.allF (.imp ?_ (Df.exι fun j => Df.exι fun i => ?_))) (Df.exι fun i => ?_))
      · exact hH.re (β := (Fin 2 ⊕ Fin s) ⊕ γ) (Sum.elim (fun _ => .inl (.inl 0)) .inr)
      · exact Df.eq (α := (Fin 2 ⊕ Fin s) ⊕ γ) (.inr j) (.inl (.inr i))
      · exact Df.eq (α := Fin 2 ⊕ Fin s) (.inl 1) (.inr i)
    refine h1.congr fun v => ?_
    constructor
    · rintro ⟨p, hp, i, hi⟩
      refine ⟨fun i => p i - v 0, fun w hw => ?_, i, by simp [hi]⟩
      have := (hsh 0 w (v 0)).2 hw
      rw [zero_add] at this
      obtain ⟨j, i, h⟩ := hp _ this
      exact ⟨j, i, by simp only [← h]; ring⟩
    · rintro ⟨p, hp, i, hi⟩
      refine ⟨fun i => p i + v 0, fun w hw => ?_, i, by simp only [← hi]; ring⟩
      have := (hsh (v 0) w (- v 0)).2 hw
      rw [add_neg_cancel] at this
      obtain ⟨j, i, h⟩ := hp _ this
      exact ⟨j, i, by simp only [← h]; ring⟩
  refine ⟨F, hF, fun k hk => ⟨F, hF, hk, hT⟩, fun x w hw => ?_⟩
  obtain ⟨p, hp⟩ := hs
  have := (hsh x w (-x)).2 hw
  rw [add_neg_cancel] at this
  obtain ⟨j, i, h⟩ := hp _ this
  exact ⟨j, p, hp, i, by rw [← h]; ring⟩
end hit

/-! ### generic independence -/
section core
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {B γ δ : Type}

/-- `R u` and `R v` agree outside `s` points -/
def Ap (R : (B → ℤ) → (γ → ℤ) → Prop) (s : ℕ) (u v : B → ℤ) : Prop :=
  ∃ P : Fin s → ℤ, ∀ w : γ → ℤ, (∀ j i, w j ≠ P i) → (R u w ↔ R v w)

variable {R : (B → ℤ) → (γ → ℤ) → Prop}

lemma Ap.symm {s : ℕ} {u v : B → ℤ} (h : Ap R s u v) : Ap R s v u := by
  obtain ⟨P, h⟩ := h; exact ⟨P, fun w hw => (h w hw).symm⟩

lemma Ap.trans {s t : ℕ} {u v x : B → ℤ} (h : Ap R s u v) (h' : Ap R t v x) :
    Ap R (s + t) u x := by
  obtain ⟨P, h⟩ := h; obtain ⟨Q, h'⟩ := h'
  refine ⟨Fin.append P Q, fun w hw => (h w fun j i => ?_).trans (h' w fun j i => ?_)⟩
  · simpa using hw j (Fin.castAdd t i)
  · simpa using hw j (Fin.natAdd s i)

lemma Ap.df [Finite B] [Finite γ]
    (hR : Df L (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j)))) (s : ℕ)
    (f g : B → δ) [Finite δ] :
    Df L (fun x : δ → ℤ => Ap R s (fun e => x (f e)) (fun e => x (g e))) := by
  refine Df.exF (Df.allF (.imp (Df.allι fun j => Df.allι fun i => ?_) (.iff ?_ ?_)))
  · exact (Df.eq (α := (δ ⊕ Fin s) ⊕ γ) (.inr j) (.inl (.inr i))).not
  · exact hR.re (β := (δ ⊕ Fin s) ⊕ γ) (Sum.elim (fun e => .inl (.inl (f e))) .inr)
  · exact hR.re (β := (δ ⊕ Fin s) ⊕ γ) (Sum.elim (fun e => .inl (.inl (g e))) .inr)

lemma ap_near [Finite B] {m : ℤ} (hm0 : 0 ≤ m)
    (hm : Bd (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))) m)
    (o : B → ℤ) : ∃ s, Ap R s o (fun e => 1 + o e) := by
  obtain ⟨s, P, hP⟩ := cover (Set.finite_iUnion fun e : B => Set.finite_Icc (o e - m - 1) (o e + m + 1))
  refine ⟨s, P, fun w hw => hm (Sum.elim o w) (Sum.elim (fun e => 1 + o e) w) ?_⟩
  have hw' : ∀ e j, w j < o e - m - 1 ∨ o e + m + 1 < w j := by
    intro e j
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := hP (w j) (Set.mem_iUnion.2 ⟨e, hc.1, hc.2⟩)
    exact hw j i hi
  rintro (i | i) (j | j) <;> try exact ⟨Iff.rfl, fun _ => rfl⟩
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, abs_le]
  · exact ⟨by omega, fun _ => by omega⟩
  · have := hw' i j; exact ⟨by omega, by omega⟩
  · have := hw' j i; exact ⟨by omega, by omega⟩

lemma ap_all (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite B] [Finite γ]
    (hR : Df L (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))))
    (h1 : ¬ D0 L 1) {F : Set ℤ} (hF : F.Finite) (hT : T2 L F) {o : B → ℤ} (ho : ∀ e, o e ∈ F) :
    ∃ s, ∀ x y : ℤ, Ap R s (fun e => x + o e) (fun e => y + o e) := by
  obtain ⟨m, hm0, hm⟩ := (hL hR).bd
  obtain ⟨s₁, hs₁⟩ := ap_near hm0 hm o
  have hsh : ∀ s (u v : B → ℤ) c, Ap R s (fun e => u e + c) (fun e => v e + c) ↔ Ap R s u v := by
    intro s u v c
    obtain ⟨m, _, hm⟩ := (hL (Ap.df (δ := B ⊕ B) hR s .inl .inr)).bd
    exact bd_shift hm (Sum.elim u v) c
  let A : (B → ℤ) → ℤ → Prop := fun u y => ∃ v : B → ℤ, (∀ e, v e - y ∈ F) ∧ Ap R s₁ u v
  have hA1 : A o 1 := ⟨_, fun e => by simpa using ho e, hs₁⟩
  have hAdf : ∀ {δ : Type} [Finite δ] (f : B → δ) (g : δ),
      Df L (fun x : δ → ℤ => A (fun e => x (f e)) (x g)) := by
    intro δ _ f g
    refine Df.exF (.and (Df.allι fun e => ?_) ?_)
    · exact hT.df (α := δ ⊕ B) (.inl g) (.inr e)
    · exact Ap.df (δ := δ ⊕ B) hR s₁ (fun e => .inl (f e)) .inr
  have hAsh : ∀ u y c, A (fun e => u e + c) (y + c) ↔ A u y := by
    intro u y c
    obtain ⟨m, _, hm⟩ := (hL (hAdf (δ := B ⊕ Unit) .inl (.inr ()))).bd
    exact bd_shift hm (Sum.elim u fun _ => y) c
  have hFB : {v : B → ℤ | ∀ e, v e ∈ F}.Finite := Set.Finite.pi' fun _ => hF
  -- infinitely many
  have hinf : {d | A o d}.Infinite := by
    by_contra hc
    rw [Set.not_infinite] at hc
    obtain ⟨t, Q, hQ⟩ := cover hc
    let E : ℤ → ℤ → Prop := fun x y => ∃ u : B → ℤ, (∀ e, u e - x ∈ F) ∧ A u y ∧
      ∃ Q : Fin t → ℤ, ∀ z, A u z → ∃ i, z = Q i
    have hE : Df L (fun v : Fin 2 → ℤ => E (v 0) (v 1)) := by
      refine Df.exF (.and (Df.allι fun e => ?_) (.and ?_ (Df.exF (Df.all1 (.imp ?_ (Df.exι fun i => ?_))))))
      · exact hT.df (α := Fin 2 ⊕ B) (.inl 0) (.inr e)
      · exact hAdf (δ := Fin 2 ⊕ B) .inr (.inl 1)
      · exact hAdf (δ := ((Fin 2 ⊕ B) ⊕ Fin t) ⊕ Unit) (fun e => .inl (.inl (.inr e))) (.inr ())
      · exact Df.eq (α := ((Fin 2 ⊕ B) ⊕ Fin t) ⊕ Unit) (.inr ()) (.inl (.inr i))
    refine h1 ⟨{d | E 0 d}, ?_, ⟨o, fun e => by simpa using ho e, hA1, Q, hQ⟩, ?_⟩
    · refine (hFB.biUnion (t := fun u => {y | A u y ∧
        ∃ Q : Fin t → ℤ, ∀ z, A u z → ∃ i, z = Q i}) fun u _ => ?_).subset ?_
      · by_cases hQ : ∃ Q : Fin t → ℤ, ∀ z, A u z → ∃ i, z = Q i
        · obtain ⟨Q, hQ⟩ := hQ
          refine (Set.finite_range Q).subset ?_
          rintro y ⟨hy, _⟩
          obtain ⟨i, hi⟩ := hQ y hy
          exact ⟨i, hi.symm⟩
        · refine Set.finite_empty.subset ?_
          rintro y ⟨_, hy⟩; exact hQ hy
      · rintro y ⟨u, h1, h2, h3⟩
        simp only [Set.mem_iUnion]
        exact ⟨u, fun e => by simpa using h1 e, h2, h3⟩
    · refine hE.congr fun v => ?_
      obtain ⟨m, _, hm⟩ := (hL hE).bd
      have := bd_shift hm ![0, v 1 - v 0] (v 0)
      simpa using this
  -- pigeonhole
  obtain ⟨o', ho', hinf'⟩ : ∃ o' ∈ {v : B → ℤ | ∀ e, v e ∈ F},
      {d | Ap R s₁ o (fun e => d + o' e)}.Infinite := by
    by_contra hc
    push Not at hc
    refine hinf ((hFB.biUnion fun v hv => hc v hv).subset ?_)
    rintro d ⟨v, hv, hv'⟩
    simp only [Set.mem_iUnion]
    refine ⟨fun e => v e - d, hv, ?_⟩
    simpa using hv'
  obtain ⟨m', hm0', hm'⟩ := (hL (Ap.df (δ := B ⊕ B) hR (s₁ + s₁) .inl .inr)).bd
  obtain ⟨S, hS0, hS⟩ := bdd_abs hF
  obtain ⟨d, hd, d', hd', hdd⟩ := infinite_gap hinf' (m' + 2 * S)
  have hk : Ap R (s₁ + s₁) (fun e => o e + -(d' - d)) o := by
    have h2 : Ap R s₁ (fun e => o e + -(d'-d)) (fun e => d + o' e) := by
      have := (hsh s₁ _ _ (-(d'-d))).2 hd'
      convert this using 2; ring
    exact h2.trans hd.symm
  have hfar : ∀ x k, m' + 2 * S < k →
      Ap R (s₁ + s₁) (fun e => x + o e) (fun e => x + k + o e) := by
    intro x k hk'
    refine (hm' (Sum.elim (fun e => o e + -(d' - d)) o)
      (Sum.elim (fun e => x + o e) (fun e => x + k + o e)) ?_).1 hk
    have hSo := fun e => hS _ (ho e)
    rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, abs_le]
    · exact ⟨by omega, fun _ => by omega⟩
    · have h1 := hSo i; have h2 := hSo j; exact ⟨by omega, by omega⟩
    · have h1 := hSo i; have h2 := hSo j; exact ⟨by omega, by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
  refine ⟨(s₁ + s₁) + (s₁ + s₁), fun x y => ?_⟩
  have e1 := hfar x (max x y + (m' + 2 * S) + 1 - x) (by omega)
  have e2 := hfar y (max x y + (m' + 2 * S) + 1 - y) (by omega)
  rw [show x + (max x y + (m' + 2 * S) + 1 - x) = max x y + (m' + 2 * S) + 1 by ring] at e1
  rw [show y + (max x y + (m' + 2 * S) + 1 - y) = max x y + (m' + 2 * S) + 1 by ring] at e2
  exact e1.trans e2.symm

/-- translation trick -/
lemma generic_eq [Finite γ] {m S : ℤ} (hm0 : 0 ≤ m)
    (hm : Bd (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))) m)
    (hS0 : 0 ≤ S) (s : ℕ) : ∃ N : ℤ, ∀ (o₁ o₂ : B → ℤ), (∀ e, -S ≤ o₁ e ∧ o₁ e ≤ S) →
      (∀ e, -S ≤ o₂ e ∧ o₂ e ≤ S) → ∀ (x y : ℤ) (w : γ → ℤ), (∀ j, ¬ |x - w j| ≤ m + 2 * S) →
      (∀ j, w j + N < y) → x + N < y →
      Ap R s (fun e => x + o₁ e) (fun e => y + o₂ e) →
      (R (fun e => x + o₁ e) w ↔ R (fun e => y + o₂ e) w) := by
  classical
  have := Fintype.ofFinite γ
  let n := Fintype.card (γ × Fin s)
  refine ⟨n + m + 2 * S + 1, ?_⟩
  intro o₁ o₂ h1 h2 x y w hx hy hxy ⟨P, hP⟩
  let W : Fin (n + 1) → γ → ℤ := fun i j => if w j < x then w j - i else w j + i
  obtain ⟨i, hi⟩ : ∃ i, ∀ j k, W i j ≠ P k := by
    by_contra hc
    push Not at hc
    choose f g hfg using hc
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (f i, g i))
      (by simp [n])
    simp only [Prod.mk.injEq] at he
    have e1 := hfg a; have e2 := hfg b
    rw [he.1, he.2, ← e2] at e1
    apply hab
    ext
    simp only [W] at e1
    split_ifs at e1 <;> omega
  have hile : (i : ℤ) ≤ n := by have := i.2; omega
  have hx' : ∀ j, x - w j < -(m + 2*S) ∨ m + 2*S < x - w j := fun j => by
    have := hx j; rw [abs_le] at this; omega
  have k1 : R (fun e => x + o₁ e) w ↔ R (fun e => x + o₁ e) (W i) := by
    refine hm (Sum.elim (fun e => x + o₁ e) w) (Sum.elim (fun e => x + o₁ e) (W i)) ?_
    rintro (a | a) (b | b) <;> try exact ⟨Iff.rfl, fun _ => rfl⟩
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, abs_le, W]
    · have := h1 a; have := hx' b; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := h1 b; have := hx' a; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := hx' a; have := hx' b; split_ifs <;> exact ⟨by omega, by omega⟩
  have k2 : R (fun e => y + o₂ e) w ↔ R (fun e => y + o₂ e) (W i) := by
    refine hm (Sum.elim (fun e => y + o₂ e) w) (Sum.elim (fun e => y + o₂ e) (W i)) ?_
    rintro (a | a) (b | b) <;> try exact ⟨Iff.rfl, fun _ => rfl⟩
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, abs_le, W]
    · have := h2 a; have := hy b; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := h2 b; have := hy a; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := hx' a; have := hx' b; split_ifs <;> exact ⟨by omega, by omega⟩
  rw [k1, k2]
  exact hP _ hi

/-- moving one block -/
lemma move (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite B] [Finite γ]
    (hR : Df L (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))))
    (h1 : ¬ D0 L 1) {o : B → ℤ} (ho : ∀ e, D0 L (o e)) :
    ∃ F : Set ℤ, F.Finite ∧ (∀ k ∈ F, D0 L k) ∧ ∀ (x x' : ℤ) (w : γ → ℤ),
      (∀ j, w j - x ∉ F) → (∀ j, w j - x' ∉ F) →
      (R (fun e => x + o e) w ↔ R (fun e => x' + o e) w) := by
  classical
  obtain ⟨F, hF, hT, hoF⟩ := common_F ho
  obtain ⟨m, hm0, hm⟩ := (hL hR).bd
  obtain ⟨S, hS0, hS⟩ := bdd_abs hF
  obtain ⟨s, hs⟩ := ap_all hL hR h1 hF hT hoF
  let C := m + 2 * S
  let ι := γ × Set.Icc (-C) C
  let H : ℤ → (γ → ℤ) → Prop := fun x w => ∃ u : B → ℤ, (∀ e, u e - x ∈ F) ∧
    ∀ Q : ι → ℤ, ∃ y, (∀ i, y ≠ Q i) ∧ ∃ v : B → ℤ, (∀ e, v e - y ∈ F) ∧ Ap R s u v ∧
      ¬ (R u w ↔ R v w)
  have hH : Df L (fun v : Unit ⊕ γ → ℤ => H (v (.inl ())) (fun j => v (.inr j))) := by
    refine Df.exF (.and (Df.allι fun e => ?_) (Df.allF (Df.ex1 (.and (Df.allι fun i => ?_)
      (Df.exF (.and (Df.allι fun e => ?_) (.and ?_ (.not (.iff ?_ ?_)))))))))
    · exact hT.df (α := (Unit ⊕ γ) ⊕ B) (.inl (.inl ())) (.inr e)
    · exact (Df.eq (α := (((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) (.inr ()) (.inl (.inr i))).not
    · exact hT.df (α := ((((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) ⊕ B) (.inl (.inr ())) (.inr e)
    · exact Ap.df (δ := ((((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) ⊕ B) hR s
        (fun e => .inl (.inl (.inl (.inr e)))) .inr
    · exact hR.re (β := ((((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) ⊕ B)
        (Sum.elim (fun e => .inl (.inl (.inl (.inr e)))) (fun j => .inl (.inl (.inl (.inl (.inr j))))))
    · exact hR.re (β := ((((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) ⊕ B)
        (Sum.elim .inr (fun j => .inl (.inl (.inl (.inl (.inr j))))))
  have hC : ∀ x w, H x w → ∃ j, |x - w j| ≤ C := by
    rintro x w ⟨u, hu, hQ⟩
    by_contra hc
    push Not at hc
    obtain ⟨y, hy, v, hv, huv, hne⟩ := hQ (fun i => w i.1 + i.2)
    have hy' : ∀ j, ¬ |y - w j| ≤ C := fun j hj =>
      hy (j, ⟨y - w j, abs_le.1 hj⟩) (by simp)
    obtain ⟨s', hs'⟩ := ap_all hL hR h1 hF hT hv
    obtain ⟨N₁, hN₁⟩ := generic_eq (R := R) hm0 hm hS0 (s + s')
    obtain ⟨N₂, hN₂⟩ := generic_eq (R := R) hm0 hm hS0 s'
    obtain ⟨M, hM0, hM⟩ := bdd_abs (Set.finite_range w)
    let z := M + |x| + |y| + |N₁| + |N₂| + 1
    have a1 := le_abs_self x; have a2 := le_abs_self y
    have a3 := le_abs_self N₁; have a4 := le_abs_self N₂
    have b1 := abs_nonneg x; have b2 := abs_nonneg y
    have b3 := abs_nonneg N₁; have b4 := abs_nonneg N₂
    have hw : ∀ j, w j ≤ M := fun j => (hM _ ⟨j, rfl⟩).2
    have eu : (fun e => x + (u e - x)) = u := by funext e; ring
    have ev : (fun e => y + (v e - y)) = v := by funext e; ring
    have ap1 := hs' y z
    have r1 := hN₁ (fun e => u e - x) (fun e => v e - y) (fun e => hS _ (hu e))
      (fun e => hS _ (hv e)) x z w (fun j => not_le.2 (hc j)) (fun j => by have := hw j; omega)
      (by omega) (by rw [eu]; refine huv.trans ?_; rw [ev] at ap1; exact ap1)
    have r2 := hN₂ (fun e => v e - y) (fun e => v e - y) (fun e => hS _ (hv e))
      (fun e => hS _ (hv e)) y z w hy' (fun j => by have := hw j; omega)
      (by omega) ap1
    rw [eu] at r1; rw [ev] at r2
    exact hne (r1.trans r2.symm)
  obtain ⟨F', hF', hD, hhit⟩ := hitting hL hH hC
  refine ⟨F', hF', hD, fun x x' w hx hx' => ?_⟩
  have key : ∀ x, (∀ j, w j - x ∉ F') → ∃ Q : ι → ℤ, ∀ y, (∀ i, y ≠ Q i) →
      (R (fun e => x + o e) w ↔ R (fun e => y + o e) w) := by
    intro x hx
    by_contra hc
    push Not at hc
    have : H x w := by
      refine ⟨fun e => x + o e, fun e => by simpa using hoF e, fun Q => ?_⟩
      obtain ⟨y, hy, hne⟩ := hc Q
      exact ⟨y, hy, fun e => y + o e, fun e => by simpa using hoF e, hs x y, by tauto⟩
    obtain ⟨j, hj⟩ := hhit x w this
    exact hx j hj
  obtain ⟨Q, hQ⟩ := key x hx
  obtain ⟨Q', hQ'⟩ := key x' hx'
  obtain ⟨y, hy⟩ := ((Set.finite_range Q).union (Set.finite_range Q')).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_range, not_or, not_exists] at hy
  exact (hQ y fun i e => hy.1 i e.symm).trans (hQ' y fun i e => hy.2 i e.symm).symm
end core

/-! ### rearranging blocks -/
section final
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {α : Type}

/-- separated position functions -/
def Good (L : FirstOrder.Language.{0,0}) [L.Structure ℤ] (ρ : α → α) (o : α → ℤ) (K : ℤ)
    (p : α → ℤ) : Prop :=
  ∀ i k, ρ i ≠ ρ k → ¬ D0 L (p (ρ i) + o i - p (ρ k)) ∨ K < |p (ρ i) + o i - p (ρ k)|

lemma move_one (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite α] {P : (α → ℤ) → Prop} (hP : Df L P) (h1 : ¬ D0 L 1) (ρ : α → α) {o : α → ℤ}
    (ho : ∀ i, D0 L (o i)) (r : α) :
    ∃ K : ℤ, 0 ≤ K ∧ ∀ p x', Good L ρ o K p →
      (∀ i, ρ i ≠ r → K < |p (ρ i) + o i - x'|) → 
      (P (fun i => p (ρ i) + o i) ↔ P (fun i => (if ρ i = r then x' else p (ρ i)) + o i)) := by
  classical
  let B := {i // ρ i = r}
  let γ := {i // ρ i ≠ r}
  let g : α → B ⊕ γ := fun i => if h : ρ i = r then .inl ⟨i, h⟩ else .inr ⟨i, h⟩
  let R : (B → ℤ) → (γ → ℤ) → Prop := fun u w => P (fun i => Sum.elim u w (g i))
  have hR : Df L (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))) := by
    refine (hP.re g).congr fun v => Iff.of_eq (congrArg P (funext fun i => ?_))
    cases g i <;> rfl
  obtain ⟨F, hF, hFD, H⟩ := move hL hR h1 (o := fun e : B => o e) fun e => ho e
  obtain ⟨K, hK0, hK⟩ := bdd_abs hF
  refine ⟨K, hK0, fun p x' hp hx' => ?_⟩
  by_cases hr : ∃ k, ρ k = r
  · obtain ⟨k, hk⟩ := hr
    have := H (p r) x' (fun j => p (ρ j) + o j) (fun j hj => ?_) (fun j hj => ?_)
    · refine Iff.trans (Iff.of_eq (congrArg P (funext fun i => ?_)))
        (this.trans (Iff.of_eq (congrArg P (funext fun i => ?_))))
      · by_cases h : ρ i = r <;> simp [g, h]
      · by_cases h : ρ i = r <;> simp [g, h]
    · have h2 := hp j k (by rw [hk]; exact j.2)
      rw [hk] at h2
      rcases h2 with h2 | h2
      · exact h2 (hFD _ hj)
      · have := hK _ hj; rw [lt_abs] at h2; omega
    · have h2 := hx' j j.2
      have := hK _ hj; rw [lt_abs] at h2; omega
  · push Not at hr
    refine Iff.of_eq (congrArg P (funext fun i => ?_))
    rw [if_neg (hr i)]

lemma move_all (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite α] {P : (α → ℤ) → Prop} (hP : Df L P) (h1 : ¬ D0 L 1) (ρ : α → α) {o : α → ℤ}
    (ho : ∀ i, D0 L (o i)) :
    ∃ K : ℤ, ∀ p q, Good L ρ o K p → Good L ρ o K q →
      (P (fun i => p (ρ i) + o i) ↔ P (fun i => q (ρ i) + o i)) := by
  classical
  have := Fintype.ofFinite α
  choose k hk0 hk using move_one hL hP h1 ρ ho
  obtain ⟨K, hK0, hK⟩ := bdd_abs (Set.finite_range k)
  obtain ⟨S, hS0, hS⟩ := bdd_abs (Set.finite_range o)
  have hKk : ∀ r, k r ≤ K := fun r => (hK _ ⟨r, rfl⟩).2
  have hSo : ∀ i, -S ≤ o i ∧ o i ≤ S := fun i => hS _ ⟨i, rfl⟩
  refine ⟨K, ?_⟩
  let e := Fintype.equivFin α
  -- a far configuration
  have far : ∀ M : ℤ, 0 ≤ M → ∃ f : α → ℤ, (∀ i, M + K + S < f i) ∧
      ∀ i j, i ≠ j → K + S < |f i - f j| := by
    intro M hM
    refine ⟨fun i => M + (K + S + 1) * ((e i : ℕ) + 1), fun i => ?_, fun i j hij => ?_⟩
    · have : (0:ℤ) ≤ (e i : ℕ) := by positivity
      nlinarith
    · have hne : ((e i : ℕ) : ℤ) ≠ (e j : ℕ) := fun h => hij (e.injective (Fin.ext (by exact_mod_cast h)))
      have : M + (K + S + 1) * (((e i : ℕ) : ℤ) + 1) - (M + (K + S + 1) * (((e j : ℕ) : ℤ) + 1))
        = (K + S + 1) * (((e i : ℕ) : ℤ) - (e j : ℕ)) := by ring
      rw [this, abs_mul, abs_of_nonneg (by omega : 0 ≤ K + S + 1)]
      have : 1 ≤ |((e i : ℕ) : ℤ) - (e j : ℕ)| := Int.one_le_abs (by omega)
      nlinarith
  have step : ∀ (p f : α → ℤ) (M : ℤ), 0 ≤ M → (∀ i, -M ≤ p i ∧ p i ≤ M) →
      (∀ i, M + K + S < f i) → (∀ i j, i ≠ j → K + S < |f i - f j|) → Good L ρ o K p →
      ∀ T : Finset α, (P (fun i => p (ρ i) + o i) ↔
        P (fun i => (if ρ i ∈ T then f (ρ i) else p (ρ i)) + o i)) := by
    intro p f M hM hpM hf1 hf2 hp T
    induction T using Finset.induction_on with
    | empty => simp
    | insert r T hr ih =>
      rw [ih]
      refine (hk r (fun c => if c ∈ T then f c else p c) (f r) ?_ ?_).trans
        (Iff.of_eq (congrArg P (funext fun i => ?_)))
      · intro i j hij
        have a1 := hSo i; have a2 := hpM (ρ i); have a3 := hpM (ρ j)
        have a4 := hf1 (ρ i); have a5 := hf1 (ρ j); have a6 := hf2 _ _ hij
        have a7 := hKk r
        dsimp only
        rw [lt_abs] at a6 ⊢
        split_ifs
        · right; omega
        · right; omega
        · right; omega
        · refine (hp i j hij).imp_right fun h => ?_
          rw [lt_abs] at h; omega
      · intro i hi
        have a1 := hSo i; have a2 := hpM (ρ i); have a3 := hKk r
        have a4 := hf1 (ρ i); have a5 := hf1 r; have a6 := hf2 _ _ hi
        dsimp only
        rw [lt_abs] at a6 ⊢
        split_ifs <;> omega
      · by_cases h : ρ i = r
        · simp [h]
        · simp [h]
  intro p q hp hq
  obtain ⟨M, hM0, hM⟩ := bdd_abs ((Set.finite_range p).union (Set.finite_range q))
  obtain ⟨f, hf1, hf2⟩ := far M hM0
  have s1 := step p f M hM0 (fun i => hM _ (.inl ⟨i, rfl⟩)) hf1 hf2 hp Finset.univ
  have s2 := step q f M hM0 (fun i => hM _ (.inr ⟨i, rfl⟩)) hf1 hf2 hq Finset.univ
  simp only [Finset.mem_univ, if_true] at s1 s2
  exact s1.trans s2.symm

/-- near-generated clusters -/
def Cl (m : ℤ) (a : α → ℤ) : α → α → Prop := Relation.EqvGen fun i j => |a i - a j| ≤ m

lemma cl_diff {m : ℤ} {a b : α → ℤ} (h : ∀ i j, |a i - a j| ≤ m → a i - a j = b i - b j) {i j : α}
    (hij : Cl m a i j) : a i - a j = b i - b j := by
  induction hij with
  | rel i j h' => exact h i j h'
  | refl => simp
  | symm i j _ ih => omega
  | trans i j k _ _ ih ih' => omega

lemma spread [Finite α] {m : ℤ} (hm : 0 ≤ m) (a : α → ℤ) (K : ℤ) :
    ∃ b : α → ℤ, Ind m a b ∧ ∀ i j, ¬ Cl m a i j → K < |b i - b j| := by
  classical
  have := Fintype.ofFinite α
  let c : α → Finset ℤ := fun i =>
    (Finset.univ.image a).filter fun z => z < a i ∧ ∀ k, ¬ (z < a k ∧ a k ≤ z + m)
  let K' := |K| + 1
  have hK' : K < K' ∧ 0 < K' := ⟨by have := le_abs_self K; omega, by have := abs_nonneg K; omega⟩
  have hmono : ∀ i j, a i ≤ a j → c i ⊆ c j := by
    intro i j hij z hz
    simp only [c, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, by omega, hz.2.2⟩
  have hnear : ∀ i j, a i ≤ a j → a j - a i ≤ m → c i = c j := by
    intro i j hij hd
    refine (hmono i j hij).antisymm fun z hz => ?_
    simp only [c, Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_, hz.2.2⟩
    by_contra hc
    exact hz.2.2 j ⟨hz.2.1, by omega⟩
  have hchain : ∀ (n : ℕ) i j, a i ≤ a j → a j - a i ≤ n → c i = c j → Cl m a i j := by
    intro n
    induction n with
    | zero => intro i j h1 h2 _; exact .rel _ _ (by rw [abs_le]; constructor <;> simp at h2 <;> omega)
    | succ n ih =>
      intro i j h1 h2 h3
      rcases h1.eq_or_lt with h4 | h4
      · exact .rel _ _ (by rw [abs_le]; omega)
      have h5 : a i ∉ c j := by rw [← h3]; simp [c]
      simp only [c, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and,
        not_forall, not_not] at h5
      obtain ⟨k, hk1, hk2⟩ := h5 ⟨i, rfl⟩ h4
      have h6 : Cl m a i k := .rel _ _ (by rw [abs_le]; omega)
      by_cases h7 : a j ≤ a k
      · exact .rel _ _ (by rw [abs_le]; omega)
      · refine .trans _ _ _ h6 (ih k j (by omega) (by push_cast at h2; omega) ?_)
        rw [← hnear i k hk1.le (by omega), h3]
  let b : α → ℤ := fun i => a i + K' * (c i).card
  have hcard : ∀ i j, a i ≤ a j → ((c i).card : ℤ) ≤ (c j).card := fun i j h => by
    exact_mod_cast Finset.card_le_card (hmono i j h)
  have hle : ∀ i j, a i ≤ a j → a j - a i ≤ b j - b i := fun i j h => by
    have := hcard i j h
    simp only [b]; nlinarith
  have hfar : ∀ i j, a i ≤ a j → ¬ Cl m a i j → K < b j - b i := by
    intro i j h hc
    have h1 : c i ≠ c j := fun e => hc (hchain (a j - a i).toNat i j h (by omega) e)
    have h2 : ((c i).card : ℤ) + 1 ≤ (c j).card := by
      exact_mod_cast Finset.card_lt_card ((hmono i j h).ssubset_of_ne h1)
    simp only [b]; nlinarith
  refine ⟨b, ind_iff.2 fun i j hij => ?_, fun i j hc => ?_⟩
  · have h1 := hle i j hij
    refine ⟨by omega, fun hh => ?_, by omega⟩
    have h2 := hnear i j hij (by omega)
    simp only [b, h2]; ring
  · rw [lt_abs]
    rcases le_total (a i) (a j) with h | h
    · right; have := hfar i j h hc; omega
    · left; exact hfar j i h fun h' => hc h'.symm

/-- `P` depends only on small differences -/
lemma order_free (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite α] {P : (α → ℤ) → Prop} (hP : Df L P) (h1 : ¬ D0 L 1) :
    ∃ m : ℤ, ∀ a b : α → ℤ, (∀ i j, |a i - a j| ≤ m ∨ |b i - b j| ≤ m → a i - a j = b i - b j) →
      (P a ↔ P b) := by
  classical
  obtain ⟨m, hm0, hm⟩ := (hL hP).bd
  refine ⟨m, fun a b hab => ?_⟩
  have hcl : Cl m a = Cl m b := by
    unfold Cl; congr 1; funext i j
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · rwa [← hab i j (.inl h)]
    · rwa [hab i j (.inr h)]
  have hd : ∀ {i j}, Cl m a i j → a i - a j = b i - b j := cl_diff fun i j h => hab i j (.inl h)
  let σ : Setoid α :=
    { r := fun i j => Cl m a i j ∧ D0 L (a i - a j)
      iseqv := ⟨fun i => ⟨.refl _, by simpa using D0.zero⟩,
        fun h => ⟨.symm _ _ h.1, by have := h.2.neg; rwa [neg_sub] at this⟩,
        fun h h' => ⟨.trans _ _ _ h.1 h'.1, by
          have := h.2.add h'.2; rwa [sub_add_sub_cancel] at this⟩⟩ }
  let ρ : α → α := fun i => (Quotient.mk σ i).out
  have hρ : ∀ i, Cl m a i (ρ i) ∧ D0 L (a i - a (ρ i)) := fun i =>
    σ.symm (Quotient.mk_out (s := σ) i)
  let o : α → ℤ := fun i => a i - a (ρ i)
  obtain ⟨K, hK⟩ := move_all hL hP h1 ρ (o := o) fun i => (hρ i).2
  have key : ∀ c : α → ℤ, Cl m a = Cl m c → (∀ {i j}, Cl m a i j → a i - a j = c i - c j) →
      ∃ p, Good L ρ o K p ∧ (P c ↔ P (fun i => p (ρ i) + o i)) := by
    intro c hc hdc
    obtain ⟨c', h2, h3⟩ := spread hm0 c K
    have h4 : ∀ {i j}, Cl m a i j → a i - a j = c' i - c' j := fun {i j} h => by
      rw [hdc h]
      exact cl_diff (fun i j h => (h2 i j).2 (.inl h)) (hc ▸ h)
    have h5 : ∀ i, c' (ρ i) + o i = c' i := fun i => by
      have := h4 (hρ i).1; simp only [o]; omega
    refine ⟨c', fun i k hik => ?_, ?_⟩
    · rw [h5]
      by_cases h : Cl m a i (ρ k)
      · left; intro h6
        rw [← h4 h] at h6
        apply hik
        have e : σ i k := σ.trans (show σ i (ρ k) from ⟨h, h6⟩) (Quotient.mk_out (s := σ) k)
        simp only [ρ]; rw [Quotient.sound e]
      · right; exact h3 _ _ (hc ▸ h)
    · rw [hm c c' h2]
      exact Iff.of_eq (congrArg P (funext fun i => (h5 i).symm))
  obtain ⟨p, hp, e1⟩ := key a rfl (fun _ => rfl)
  obtain ⟨q, hq, e2⟩ := key b hcl hd
  rw [e1, e2]; exact hK p q hp hq

lemma df_succ_diff (i j : α) (d : ℤ) : Df succLang (fun v : α → ℤ => v i - v j = d) := by
  have nat : ∀ (n : ℕ) (α : Type) (i j : α), Df succLang (fun v : α → ℤ => v i - v j = n) := by
    intro n
    induction n with
    | zero => intro α i j; exact (Df.eq i j).congr fun v => by simp [sub_eq_zero]
    | succ n ih =>
      intro α i j
      have hs : Df succLang (fun v : Fin 2 → ℤ => v 1 = v 0 + 1) := by
        refine Set.empty_definable_iff.2 ⟨Relations.formula₂ (L := succLang) SuccRel.succ
          (Term.var (0 : Fin 2)) (Term.var 1), ?_⟩
        ext v
        simp only [Set.mem_ofPred_eq, Set.ofPred, Formula.realize_rel₂, Term.realize_var]
        exact Iff.rfl
      refine (Df.ex1 (P := fun v z => z - v j = n ∧ v i = z + 1) (.and
        (ih (α ⊕ Unit) (.inr ()) (.inl j)) (hs.re (β := α ⊕ Unit) ![.inr (), .inl i]))).congr fun v => ?_
      constructor
      · rintro ⟨z, h1, h2⟩; push_cast; omega
      · intro h; exact ⟨v j + n, by omega, by push_cast at h; omega⟩
  rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
  · exact nat n α i j
  · exact (nat n α j i).congr fun v => by omega

lemma df_succ_of [Finite α] {P : (α → ℤ) → Prop} {m : ℤ}
    (h : ∀ a b : α → ℤ, (∀ i j, |a i - a j| ≤ m ∨ |b i - b j| ≤ m → a i - a j = b i - b j) →
      (P a ↔ P b)) : Df succLang P := by
  classical
  let I := Set.Icc (-m) m
  let Pat : (α × α → Option I) → (α → ℤ) → Prop := fun t a =>
    ∀ (x : α × α) (d : I), (t x = some d ↔ a x.1 - a x.2 = d)
  have hdf : Df succLang (fun v => ∃ t, (∃ a, P a ∧ Pat t a) ∧ Pat t v) :=
    Df.exι fun t => .and (.const _) (Df.allι fun x => Df.allι fun d =>
      .iff (.const _) (df_succ_diff _ _ _))
  refine hdf.congr fun v => ⟨?_, fun hv => ?_⟩
  · rintro ⟨t, ⟨a, ha, hta⟩, htv⟩
    refine (h a v fun i j hij => ?_).1 ha
    rcases hij with hij | hij
    · exact (((hta (i, j) ⟨_, abs_le.1 hij⟩).2 rfl |> (htv (i, j) ⟨_, abs_le.1 hij⟩).1)).symm
    · exact ((htv (i, j) ⟨_, abs_le.1 hij⟩).2 rfl |> (hta (i, j) ⟨_, abs_le.1 hij⟩).1)
  · have : Pat (fun x => if h : -m ≤ v x.1 - v x.2 ∧ v x.1 - v x.2 ≤ m then some ⟨_, h⟩ else none) v := by
      intro x d
      dsimp only
      split_ifs with hc
      · simp [Subtype.ext_iff]
      · simp only [reduceCtorEq, false_iff]
        intro e; exact hc (e ▸ d.2)
    exact ⟨_, ⟨v, hv, this⟩, this⟩
end final

/-! ### bounded differences contain 1 implies neighbourhood is definable (Schur) -/
section schur
open Pointwise
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ]

/-- number of representations -/
noncomputable def cnt (F A : Set ℤ) (d : ℤ) : ℕ := {f | f ∈ F ∧ d - f ∈ A}.ncard

lemma cnt_ge {F A : Set ℤ} (hF : F.Finite) (h : T2 L F) (h' : T2 L A) (n : ℕ) :
    T2 L {d | n ≤ cnt F A d} := by
  have : Df L (fun v : Fin 2 → ℤ => ∃ z : Fin n → ℤ, (∀ i j, z i = z j → i = j) ∧
      ∀ i, z i - v 0 ∈ F ∧ v 1 - z i ∈ A) :=
    Df.exF (.and (Df.allι fun i => Df.allι fun j =>
        (Df.eq (α := Fin 2 ⊕ Fin n) (.inr i) (.inr j)).imp (.const _))
      (Df.allι fun i => .and (h.df (α := Fin 2 ⊕ Fin n) (.inl 0) (.inr i))
        (h'.df (α := Fin 2 ⊕ Fin n) (.inr i) (.inl 1))))
  refine this.congr fun v => ?_
  have hfin : {f | f ∈ F ∧ v 1 - v 0 - f ∈ A}.Finite := hF.subset fun f hf => hf.1
  constructor
  · rintro ⟨z, hz, hz'⟩
    have hr : Set.range (fun i => z i - v 0) ⊆ {f | f ∈ F ∧ v 1 - v 0 - f ∈ A} := by
      rintro _ ⟨i, rfl⟩
      refine ⟨(hz' i).1, ?_⟩
      have := (hz' i).2
      rwa [show v 1 - v 0 - (z i - v 0) = v 1 - z i by ring]
    have := Set.ncard_le_ncard hr hfin
    rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun i j e => hz i j (by simpa using e))] at this
    simpa using this
  · intro hn
    have hn' : n ≤ {f | f ∈ F ∧ v 1 - v 0 - f ∈ A}.ncard := hn
    obtain ⟨t, ht, htn⟩ := Set.exists_subset_card_eq hn'
    have : Finite t := hfin.subset ht
    let e : t ≃ Fin n := (Finite.equivFinOfCardEq (by rw [← htn]; rfl))
    refine ⟨fun i => (e.symm i : ℤ) + v 0, fun i j hij => ?_, fun i => ?_⟩
    · have : (e.symm i : ℤ) = e.symm j := by simpa using hij
      exact e.symm.injective (Subtype.ext this)
    · have := ht (e.symm i).2
      refine ⟨by simpa using this.1, ?_⟩
      rw [show v 1 - ((e.symm i : ℤ) + v 0) = v 1 - v 0 - (e.symm i : ℤ) by ring]
      exact this.2

lemma cnt_eq {F A : Set ℤ} (hF : F.Finite) (h : T2 L F) (h' : T2 L A) (n : ℕ) :
    T2 L {d | cnt F A d = n} := by
  refine (Df.and (cnt_ge hF h h' n) (cnt_ge hF h h' (n+1)).not).congr fun v => ?_
  simp only [Set.mem_ofPred_eq]; omega

/-- all level sets definable -/
def Lev (L : FirstOrder.Language.{0,0}) [L.Structure ℤ] {p : ℕ} (g : ℤ → ZMod p) : Prop :=
  ∀ c, T2 L {d | g d = c}

lemma lev_conv {p : ℕ} [NeZero p] {F : Finset ℤ} (h : T2 L (F : Set ℤ)) {g : ℤ → ZMod p}
    (hg : Lev L g) : Lev L (fun d => ∑ f ∈ F, g (d - f)) := by
  classical
  intro c
  have e : ∀ d, ∑ f ∈ F, g (d - f) = ∑ x : ZMod p, (cnt (F : Set ℤ) {d | g d = x} d : ZMod p) * x := by
    intro d
    rw [← Finset.sum_fiberwise F (fun f => g (d - f)) (fun f => g (d - f))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => x) (fun f hf => (Finset.mem_filter.1 hf).2),
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [cnt, ← Set.ncard_coe_finset]
    congr 1; ext f; simp
  have hb : ∀ x d, cnt (F : Set ℤ) {d | g d = x} d < F.card + 1 := by
    intro x d
    have := Set.ncard_le_ncard (s := {f | f ∈ (F : Set ℤ) ∧ d - f ∈ {d | g d = x}}) (t := F)
      (fun f hf => hf.1) F.finite_toSet
    rw [Set.ncard_coe_finset] at this
    exact Nat.lt_succ_of_le this
  have : Df L (fun v : Fin 2 → ℤ => ∃ n : ZMod p → Fin (F.card + 1),
      (∑ x : ZMod p, ((n x : ℕ) : ZMod p) * x = c) ∧
      ∀ x, v 1 - v 0 ∈ {d | cnt (F : Set ℤ) {d | g d = x} d = (n x : ℕ)}) :=
    Df.exι fun n => .and (.const _) (Df.allι fun x => cnt_eq F.finite_toSet h (hg x) _)
  refine this.congr fun v => ?_
  simp only [Set.mem_ofPred_eq, e]
  constructor
  · rintro ⟨n, h1, h2⟩
    rw [← h1]; exact Finset.sum_congr rfl fun x _ => by rw [h2]
  · intro hc
    exact ⟨fun x => ⟨_, hb x (v 1 - v 0)⟩, hc, fun x => rfl⟩

lemma T2.prime_smul {p : ℕ} (hp : p.Prime) {F : Set ℤ} (hF : F.Finite) (h : T2 L F) :
    T2 L ((fun x => (p : ℤ) * x) '' F) := by
  classical
  haveI := Fact.mk hp
  obtain ⟨F, rfl⟩ := hF.exists_finset_coe
  let φ : AddMonoidAlgebra (ZMod p) ℤ := ∑ f ∈ F, AddMonoidAlgebra.single f 1
  have hl : ∀ n : ℕ, Lev L (fun d => (φ ^ n) d) := by
    intro n
    induction n with
    | zero =>
      intro c
      have : Df L (fun v : Fin 2 → ℤ => (v 1 - v 0 ∈ ({0} : Set ℤ) ∧ (1 : ZMod p) = c) ∨
        (¬ v 1 - v 0 ∈ ({0} : Set ℤ) ∧ (0 : ZMod p) = c)) :=
        .or (.and T2.zero (.const _)) (.and T2.zero.not (.const _))
      refine this.congr fun v => ?_
      simp only [pow_zero, AddMonoidAlgebra.one_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      rw [AddMonoidAlgebra.single_apply]
      by_cases h0 : v 1 - v 0 = 0
      · simp [h0]
      · simp [h0, Ne.symm h0]
    | succ n ih =>
      have := lev_conv h ih
      convert this using 2 with d
      rw [pow_succ', Finset.sum_mul, Finset.sum_apply']
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [AddMonoidAlgebra.single_mul_apply]
      rw [one_mul, neg_add_eq_sub]
  have hpow : φ ^ p = ∑ f ∈ F, AddMonoidAlgebra.single ((p:ℤ) * f) 1 := by
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [AddMonoidAlgebra.single_pow]; simp
  refine (hl p 0).compl.congr fun v => ?_
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, hpow, Finset.sum_apply']
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · intro hne
    obtain ⟨f, hf, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [AddMonoidAlgebra.single_apply] at h2
    exact ⟨f, hf, by by_contra hc; exact h2 (if_neg hc)⟩
  · rintro ⟨f, hf, h2⟩
    dsimp only at h2
    rw [← h2, Finset.sum_eq_single f]
    · rw [AddMonoidAlgebra.single_apply, if_pos rfl]; exact one_ne_zero
    · intro f' _ hne
      rw [AddMonoidAlgebra.single_apply, if_neg]
      intro e; exact hne (mul_left_cancel₀ hp0 e)
    · intro h; exact absurd hf h

lemma T2.nat_smul {F : Set ℤ} (hF : F.Finite) (h : T2 L F) (n : ℕ) (hn : n ≠ 0) :
    T2 L ((fun x => (n : ℤ) * x) '' F) := by
  induction n using Nat.recOnMul generalizing F with
  | zero => exact absurd rfl hn
  | one => simpa using h
  | prime p hp => exact h.prime_smul hp hF
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := by rintro rfl; simp at hn
    have hb0 : b ≠ 0 := by rintro rfl; simp at hn
    have := ha (hF.image _) (hb hF h hb0) ha0
    rw [Set.image_image] at this
    convert this using 2; funext x; push_cast; ring

lemma nbr_of_one (h : D0 L 1) : Df L (fun v : Fin 2 → ℤ => |v 0 - v 1| = 1) := by
  classical
  have hex : ∃ n : ℕ, ∃ F : Set ℤ, F.Finite ∧ 1 ∈ F ∧ T2 L F ∧ F.ncard = n := by
    obtain ⟨F, h1, h2, h3⟩ := h; exact ⟨_, F, h1, h2, h3, rfl⟩
  obtain ⟨T, hT, h1T, hdT, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ S, T2 L S → 1 ∈ S → T ⊆ S := by
    intro S hS h1S
    have h2 : T.ncard ≤ (T ∩ S).ncard := by
      rw [hcard]; exact Nat.find_min' hex ⟨_, hT.inter_of_left S, ⟨h1T, h1S⟩, hdT.inter hS, rfl⟩
    have := Set.eq_of_subset_of_ncard_le Set.inter_subset_left h2 hT
    exact fun x hx => (this ▸ hx : x ∈ T ∩ S).2
  have horb : ∀ S k, T2 L S → k ∈ T → k ∈ S → 1 ∈ S := by
    intro S k hS hk hkS
    by_contra hc
    exact (hmin _ (hdT.sdiff hS) ⟨h1T, hc⟩ hk).2 hkS
  have hT1 : ∀ k ∈ T, k = 1 ∨ k = -1 := by
    intro k hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      have := horb {0} 0 T2.zero hk rfl
      simp at this
    have hn : k.natAbs ≠ 0 := by omega
    have hS := hdT.nat_smul hT k.natAbs hn
    have : (1 : ℤ) ∣ 1 ∧ k ∣ 1 := by
      refine ⟨dvd_rfl, ?_⟩
      rcases le_total 0 k with h0 | h0
      · obtain ⟨x, _, hx⟩ := horb _ k hS hk ⟨1, h1T, by simp [abs_of_nonneg h0]⟩
        exact ⟨x, by dsimp only at hx; rw [← hx]; simp [abs_of_nonneg h0]⟩
      · have := horb _ k hS.neg hk (by
          rw [Set.mem_neg]; exact ⟨1, h1T, by simp [abs_of_nonpos h0]⟩)
        rw [Set.mem_neg] at this
        obtain ⟨x, _, hx⟩ := this
        refine ⟨x, ?_⟩
        dsimp only at hx
        have e : ((k.natAbs : ℕ) : ℤ) = -k := by omega
        rw [e] at hx; linarith
    exact Int.isUnit_iff.1 (isUnit_of_dvd_one this.2)
  refine (hdT.union hdT.neg).congr fun v => ?_
  rw [abs_eq (by norm_num), Set.mem_union, Set.mem_neg]
  constructor
  · rintro (h | h)
    · have := hT1 _ h; omega
    · have := hT1 _ h; omega
  · rintro (h | h)
    · right; rwa [show -(v 1 - v 0) = 1 by omega]
    · left; rwa [show v 1 - v 0 = 1 by omega]
end schur
end Swarm
