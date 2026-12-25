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
  rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, abs_le]
  · exact ⟨by omega, fun _ => by omega⟩
  · have := hw' i j; exact ⟨by omega, by omega⟩
  · have := hw' j i; exact ⟨by omega, by omega⟩
  · exact ⟨Iff.rfl, fun _ => rfl⟩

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
    rintro (a | a) (b | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, abs_le, W]
    · exact ⟨by omega, fun _ => by omega⟩
    · have := h1 a; have := hx' b; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := h1 b; have := hx' a; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := hx' a; have := hx' b; split_ifs <;> exact ⟨by omega, by omega⟩
  have k2 : R (fun e => y + o₂ e) w ↔ R (fun e => y + o₂ e) (W i) := by
    refine hm (Sum.elim (fun e => y + o₂ e) w) (Sum.elim (fun e => y + o₂ e) (W i)) ?_
    rintro (a | a) (b | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, abs_le, W]
    · exact ⟨by omega, fun _ => by omega⟩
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
end Swarm
