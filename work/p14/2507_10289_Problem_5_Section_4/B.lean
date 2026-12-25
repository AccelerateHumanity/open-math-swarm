import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Swarm
open Matrix FirstOrder

inductive OAffRel : ℕ → Type
  | bw : OAffRel 3
def LOAff : FirstOrder.Language.{0,0} := ⟨fun _ => Empty, OAffRel⟩

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Bw {d : ℕ} (p q r : Fin d → F) : Prop := ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ q = p + t • (r - p)

instance (d : ℕ) : LOAff.Structure (Fin d → F) where
  funMap := fun f => nomatch f
  RelMap := fun r v => match r with
    | .bw => Bw (v 0) (v 1) (v 2)

variable {d : ℕ}

/-- parameter-free definability in ordered affine geometry -/
def Df {α : Type} (S : Set (α → (Fin d → F))) : Prop := (∅ : Set (Fin d → F)).Definable LOAff S

variable {α β : Type}

lemma Df.of_eq {S T : Set (α → (Fin d → F))} (h : Df S) (e : ∀ v, v ∈ T ↔ v ∈ S) : Df T := by
  have : T = S := Set.ext e
  rwa [this]

lemma Df.and {S T : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) (h' : Df {v | T v}) : Df {v | S v ∧ T v} :=
  Set.Definable.inter h h'
lemma Df.or {S T : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) (h' : Df {v | T v}) : Df {v | S v ∨ T v} :=
  Set.Definable.union h h'
lemma Df.not {S : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) : Df {v | ¬ S v} :=
  Set.Definable.compl h
lemma Df.imp {S T : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) (h' : Df {v | T v}) : Df {v | S v → T v} :=
  (h.not.or h').of_eq (fun v => by simp only [Set.mem_ofPred_eq]; tauto)
lemma Df.iff {S T : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) (h' : Df {v | T v}) : Df {v | S v ↔ T v} :=
  ((h.imp h').and (h'.imp h)).of_eq (fun v => by simp only [Set.mem_ofPred_eq]; tauto)
lemma Df.all_fin [Finite β] {S : β → (α → (Fin d → F)) → Prop} (h : ∀ b, Df {v | S b v}) : Df {v | ∀ b, S b v} := by
  have := Set.definable_iInter_of_finite (L := LOAff) (A := (∅ : Set (Fin d → F))) (f := fun b => {v | S b v}) h
  exact Df.of_eq this (fun v => by simp)
lemma Df.comp {S : (β → (Fin d → F)) → Prop} (h : Df {v | S v}) (f : β → α) : Df {v : α → (Fin d → F) | S (fun b => v (f b))} :=
  Set.Definable.preimage_comp f h
lemma Df.exs [Finite β] {S : (α → (Fin d → F)) → (β → (Fin d → F)) → Prop}
    (h : Df {w : α ⊕ β → (Fin d → F) | S (fun a => w (Sum.inl a)) (fun b => w (Sum.inr b))}) :
    Df {v | ∃ x, S v x} := by
  have := Set.Definable.exists_of_finite (L := LOAff) (A := (∅ : Set (Fin d → F))) (α := α) (β := β) h
  exact Df.of_eq this (fun v => by simp)
lemma Df.ex {S : (α → (Fin d → F)) → (Fin d → F) → Prop}
    (h : Df {w : α ⊕ Unit → (Fin d → F) | S (fun a => w (Sum.inl a)) (w (Sum.inr ()))}) :
    Df {v | ∃ x, S v x} := by
  refine (Df.exs (β := Unit) (S := fun v x => S v (x ())) h).of_eq (fun v => ?_)
  exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩, fun ⟨x, hx⟩ => ⟨x (), hx⟩⟩
lemma Df.all {S : (α → (Fin d → F)) → (Fin d → F) → Prop}
    (h : Df {w : α ⊕ Unit → (Fin d → F) | S (fun a => w (Sum.inl a)) (w (Sum.inr ()))}) :
    Df {v | ∀ x, S v x} := by
  refine (Df.ex (S := fun v x => ¬ S v x) h.not).not.of_eq (fun v => ?_)
  simp

lemma df_eq (i j : α) : Df {v : α → (Fin d → F) | v i = v j} := by
  refine Set.empty_definable_iff.2 ⟨Language.Term.equal (Language.var i) (Language.var j), ?_⟩
  ext v; simp [Language.Formula.realize_equal]

lemma df_bw (i j k : α) : Df {v : α → (Fin d → F) | Bw (v i) (v j) (v k)} := by
  refine Set.empty_definable_iff.2 ⟨Language.Relations.formula (L := LOAff) OAffRel.bw ![Language.var i, Language.var j, Language.var k], ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Set.ofPred, Language.Formula.realize_rel]
  rfl

/-- `r` lies on the line through `p` and `q`, parametrised. -/
def K (p q r : Fin d → F) : Prop := ∃ t : F, r = p + t • (q - p)

lemma K_iff (p q r : Fin d → F) : K p q r ↔ (p = q ∧ r = p) ∨ (p ≠ q ∧ (Bw p r q ∨ Bw p q r ∨ Bw r p q)) := by
  constructor
  · rintro ⟨t, rfl⟩
    by_cases h : p = q
    · left; subst h; simp
    · right; refine ⟨h, ?_⟩
      rcases le_or_gt t 0 with h0 | h0
      · right; right
        have : (0:F) < 1 - t := by linarith
        refine ⟨-t/(1-t), div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith), ?_⟩
        ext i; simp; field_simp; ring
      · rcases le_or_gt t 1 with h1 | h1
        · left; exact ⟨t, h0.le, h1, rfl⟩
        · right; left
          refine ⟨1/t, by positivity, (div_le_one h0).2 h1.le, ?_⟩
          ext i; simp; field_simp; ring
  · rintro (⟨rfl, rfl⟩ | ⟨h, ⟨t, _, _, h1⟩ | ⟨t, _, _, h1⟩ | ⟨t, _, _, h1⟩⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨t, h1⟩
    · have ht : t ≠ 0 := by rintro rfl; apply h; simp [h1]
      refine ⟨1/t, ?_⟩
      rw [h1]; ext i; simp; field_simp; ring
    · have ht : 1 - t ≠ 0 := by
        intro h0; have : t = 1 := by linarith
        subst this; apply h; simp [h1]
      refine ⟨-t/(1-t), ?_⟩
      have : ∀ i, p i = r i + t * (q i - r i) := fun i => by rw [h1]; simp
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp; linear_combination -this i

lemma df_K (i j k : α) : Df {v : α → (Fin d → F) | K (v i) (v j) (v k)} := by
  simp only [K_iff]
  exact ((df_eq _ _).and (df_eq _ _)).or ((df_eq _ _).not.and ((df_bw _ _ _).or ((df_bw _ _ _).or (df_bw _ _ _))))

/-- noncollinear -/
def NC (p q r : Fin d → F) : Prop := p ≠ q ∧ ¬ K p q r
lemma df_NC (i j k : α) : Df {v : α → (Fin d → F) | NC (v i) (v j) (v k)} :=
  (df_eq _ _).not.and (df_K _ _ _).not

lemma NC.ind {p q r : Fin d → F} (h : NC p q r) {a b : F} (e : a • (q - p) + b • (r - p) = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply h.2
    refine ⟨-a/b, ?_⟩
    ext i
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    field_simp; linear_combination this
  subst hb
  refine ⟨?_, rfl⟩
  by_contra ha
  apply h.1
  have : q - p = 0 := by simpa [ha] using e
  exact (sub_eq_zero.1 this).symm

lemma NC.of_ind {p q r : Fin d → F} (h : ∀ a b : F, a • (q - p) + b • (r - p) = 0 → a = 0 ∧ b = 0) : NC p q r := by
  constructor
  · rintro rfl; have := (h 1 0 (by simp)).1; exact one_ne_zero this
  · rintro ⟨t, rfl⟩; have := (h (-t) 1 (by simp)).2; exact one_ne_zero this

lemma NC.ext {p q r : Fin d → F} (h : NC p q r) {a b a' b' : F}
    (e : a • (q - p) + b • (r - p) = a' • (q - p) + b' • (r - p)) : a = a' ∧ b = b' := by
  have := h.ind (a := a - a') (b := b - b') (by
    have := sub_eq_zero.2 e
    rw [← this]; module)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- parallel, for noncollinear p q r -/
def Par (p q r s : Fin d → F) : Prop :=
  s = r ∨ ((∃ u : Fin d → F, ∃ v : Fin d → F, K p q u ∧ K p r v ∧ K u v s) ∧ ¬ ∃ z : Fin d → F, K p q z ∧ K r s z)
lemma df_Par (i j k l : α) : Df {v : α → (Fin d → F) | Par (v i) (v j) (v k) (v l)} :=
  (df_eq _ _).or ((Df.ex (Df.ex ((df_K _ _ _).and ((df_K _ _ _).and (df_K _ _ _))))).and
    (Df.ex ((df_K _ _ _).and (df_K _ _ _))).not)

lemma plane_iff {p q r s : Fin d → F} :
    (∃ u : Fin d → F, ∃ v : Fin d → F, K p q u ∧ K p r v ∧ K u v s) ↔ ∃ a b : F, s = p + a • (q - p) + b • (r - p) := by
  constructor
  · rintro ⟨u, v, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
    exact ⟨a - c * a, c * b, by module⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨p + (2*a) • (q - p), p + (2*b) • (r - p), ⟨_, rfl⟩, ⟨_, rfl⟩, 1/2, by module⟩

lemma Par_iff {p q r s : Fin d → F} (h : NC p q r) : Par p q r s ↔ ∃ k : F, s - r = k • (q - p) := by
  rw [Par, plane_iff]
  constructor
  · rintro (rfl | ⟨⟨a, b, rfl⟩, h2⟩)
    · exact ⟨0, by simp⟩
    · by_cases hb : b = 1
      · subst hb; exact ⟨a, by module⟩
      · exfalso; apply h2
        have hb' : 1 - b ≠ 0 := fun h => hb (by linarith)
        refine ⟨p + (a/(1-b)) • (q-p), ⟨_, rfl⟩, 1/(1-b), ?_⟩
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp; ring
  · rintro ⟨k, hk⟩
    by_cases h0 : k = 0
    · left; subst h0; rw [zero_smul] at hk; exact sub_eq_zero.1 hk
    right
    have hs : s = r + k • (q - p) := by rw [← hk]; abel
    refine ⟨⟨k, 1, by rw [hs]; module⟩, ?_⟩
    rintro ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have := h.ext (a := a) (b := 0) (a' := b*k) (b' := 1) (by
      have e := ha.symm.trans hb
      rw [hs] at e
      calc _ = p + a • (q - p) - p := by module
        _ = r + b • (r + k • (q - p) - r) - p := by rw [e]
        _ = _ := by module)
    exact zero_ne_one this.2

/-- scalar transport : x = o + t(a-o), y = o + t(b-o) for noncollinear o a b -/
def Sc (o a b x y : Fin d → F) : Prop :=
  (x = a ∧ y = b) ∨ (x ≠ a ∧ K o a x ∧ K o b y ∧ Par a b x y)
lemma df_Sc (i j k l m : α) : Df {v : α → (Fin d → F) | Sc (v i) (v j) (v k) (v l) (v m)} :=
  ((df_eq _ _).and (df_eq _ _)).or ((df_eq _ _).not.and ((df_K _ _ _).and ((df_K _ _ _).and (df_Par _ _ _ _))))

lemma Sc_iff {o a b x y : Fin d → F} (h : NC o a b) :
    Sc o a b x y ↔ ∃ t : F, x = o + t • (a - o) ∧ y = o + t • (b - o) := by
  have nc : ∀ t : F, t ≠ 1 → NC a b (o + t • (a - o)) := by
    intro t ht
    refine NC.of_ind (fun c e he => ?_)
    have := h.ind (a := -c + e*(t-1)) (b := c) (by rw [← he]; module)
    obtain ⟨h1, h2⟩ := this
    subst h2
    refine ⟨rfl, ?_⟩
    have : e * (t-1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 ht)
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hx, ⟨t, rfl⟩, ⟨u, rfl⟩, h2⟩)
    · exact ⟨1, by module, by module⟩
    · have ht : t ≠ 1 := by rintro rfl; apply hx; module
      obtain ⟨k, hk⟩ := (Par_iff (nc t ht)).1 h2
      have := h.ext (a := -t) (b := u) (a' := -k) (b' := k) (by
        calc _ = o + u • (b - o) - (o + t • (a - o)) := by module
          _ = _ := hk
          _ = _ := by module)
      have : u = t := by linarith [this.1, this.2]
      exact ⟨t, rfl, by rw [this]⟩
  · rintro ⟨t, rfl, rfl⟩
    by_cases ht : t = 1
    · left; subst ht; exact ⟨by module, by module⟩
    · right
      refine ⟨?_, ⟨t, rfl⟩, ⟨t, rfl⟩, (Par_iff (nc t ht)).2 ⟨t, by module⟩⟩
      intro e
      have := h.ext (a := t) (b := 0) (a' := 1) (b' := 0) (by
        calc _ = o + t • (a - o) - o := by module
          _ = a - o := by rw [e]
          _ = _ := by module)
      exact ht this.1

/-- vector addition with origin `o`, generic case -/
def Va0 (o p q r : Fin d → F) : Prop :=
  (p = o ∧ r = q) ∨ (q = o ∧ r = p) ∨ (NC o p q ∧ Par o p q r ∧ NC o q p ∧ Par o q p r)
lemma df_Va0 (i j k l : α) : Df {v : α → (Fin d → F) | Va0 (v i) (v j) (v k) (v l)} :=
  ((df_eq _ _).and (df_eq _ _)).or (((df_eq _ _).and (df_eq _ _)).or
    ((df_NC _ _ _).and ((df_Par _ _ _ _).and ((df_NC _ _ _).and (df_Par _ _ _ _)))))

lemma Va0.sound {o p q r : Fin d → F} (h : Va0 o p q r) : r - o = (p - o) + (q - o) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, h1, h', h2⟩
  · simp
  · simp
  · obtain ⟨k, hk⟩ := (Par_iff h).1 h1
    obtain ⟨l, hl⟩ := (Par_iff h').1 h2
    have := h.ext (a := k) (b := 1) (a' := 1) (b' := l) (by
      calc _ = (r - q) + (q - o) := by rw [hk]; module
        _ = (r - p) + (p - o) := by abel
        _ = _ := by rw [hl]; module)
    have e : r - o = (r - q) + (q - o) := by abel
    rw [e, hk, this.1, one_smul]

lemma NC.symm {p q r : Fin d → F} (h : NC p q r) : NC p r q :=
  NC.of_ind (fun a b e => (h.ind (a := b) (b := a) (by rw [← e]; abel)).symm)

lemma Va0.complete {o p q : Fin d → F} (h : NC o p q ∨ p = o ∨ q = o) : Va0 o p q (p + q - o) := by
  rcases h with h | rfl | rfl
  · right; right
    exact ⟨h, (Par_iff h).2 ⟨1, by module⟩, h.symm, (Par_iff h.symm).2 ⟨1, by module⟩⟩
  · left; exact ⟨rfl, by abel⟩
  · right; left; exact ⟨rfl, by abel⟩

/-- vector addition with origin `o` -/
def Va (o p q r : Fin d → F) : Prop := ∃ c, ∃ u, ∃ w, Va0 o p c u ∧ Va0 o u q w ∧ Va0 o r c w
lemma df_Va (i j k l : α) : Df {v : α → (Fin d → F) | Va (v i) (v j) (v k) (v l)} :=
  Df.ex (Df.ex (Df.ex ((df_Va0 _ _ _ _).and ((df_Va0 _ _ _ _).and (df_Va0 _ _ _ _)))))

end

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

lemma exists_NC (o p : Fin (n+2) → F) (h : p ≠ o) : ∃ c, NC o p c := by
  by_contra hc
  push Not at hc
  have hk : ∀ c, K o p c := fun c => by
    by_contra hk; exact hc c ⟨h.symm, hk⟩
  obtain ⟨s, hs⟩ := hk (o + Pi.single 0 1)
  obtain ⟨t, ht⟩ := hk (o + Pi.single 1 1)
  have hs := add_left_cancel hs
  have ht := add_left_cancel ht
  have a := congrFun hs 0
  have b := congrFun hs 1
  have a' := congrFun ht 0
  have b' := congrFun ht 1
  simp at a b a' b'
  rcases b with b | b
  · subst b; simp at a
  · rw [b] at b'; simp at b'

lemma Va_iff {o p q r : Fin (n+2) → F} : Va o p q r ↔ r - o = (p - o) + (q - o) := by
  constructor
  · rintro ⟨c, u, w, h1, h2, h3⟩
    have h1 := h1.sound
    have h2 := h2.sound
    have h3 := h3.sound
    rw [h1, h3] at h2
    have : r - o = (r - o + (c - o)) - (c - o) := by abel
    rw [this, h2]; abel
  · intro h
    have hr : r = p + q - o := by rw [← sub_add_cancel r o, h]; abel
    subst hr
    by_cases hp : p = o
    · subst hp
      refine ⟨p, p, q, ?_, ?_, ?_⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, by abel⟩)
    by_cases hk : K o p q
    · obtain ⟨t, rfl⟩ := hk
      obtain ⟨c, hc⟩ := exists_NC o p hp
      refine ⟨c, p + c - o, p + (o + t • (p - o)) - o + c - o, Va0.complete (Or.inl hc), ?_, ?_⟩
      · have : p + (o + t • (p - o)) - o + c - o = (p + c - o) + (o + t • (p - o)) - o := by abel
        rw [this]
        apply Va0.complete
        by_cases ht : t = 0
        · right; right; subst ht; simp
        · left
          refine NC.of_ind (fun a b e => ?_)
          have := hc.ind (a := a + b * t) (b := a) (by rw [← e]; module)
          obtain ⟨h1, h2⟩ := this
          subst h2
          refine ⟨rfl, ?_⟩
          have : b * t = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right ht
      · apply Va0.complete
        by_cases ht : 1 + t = 0
        · right; left
          have : t = -1 := by linarith
          subst this; module
        · left
          refine NC.of_ind (fun a b e => ?_)
          have := hc.ind (a := a * (1+t)) (b := b) (by rw [← e]; module)
          exact ⟨(mul_eq_zero.1 this.1).resolve_right ht, this.2⟩
    · refine ⟨o, p, p + q - o, ?_, ?_, ?_⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Va0.complete (Or.inl ⟨fun h => hp h.symm, hk⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- finite sums with origin o -/
lemma df_sum {α : Type} (o : α) : ∀ (k : ℕ) (y : Fin k → α) (p : α),
    Df {v : α → (Fin (n+2) → F) | v p - v o = ∑ i, (v (y i) - v o)} := by
  intro k
  induction k generalizing α with
  | zero =>
    intro y p
    refine (df_eq p o).of_eq (fun v => ?_)
    simp [sub_eq_zero]
  | succ k ih =>
    intro y p
    refine (Df.ex (S := fun v s => (s - v o = ∑ i : Fin k, (v (y i.castSucc) - v o)) ∧ Va (v o) s (v (y (Fin.last k))) (v p)) ?_).of_eq ?_
    · exact (ih (Sum.inl o) (fun i => Sum.inl (y i.castSucc)) (Sum.inr ())).and (df_Va _ _ _ _)
    · intro v
      simp only [Set.mem_ofPred_eq, Va_iff, Fin.sum_univ_castSucc]
      constructor
      · intro h
        exact ⟨(∑ i : Fin k, (v (y i.castSucc) - v o)) + v o, by abel, by rw [h]; abel⟩
      · rintro ⟨s, h1, h2⟩
        rw [h2, h1]

end
end Swarm
