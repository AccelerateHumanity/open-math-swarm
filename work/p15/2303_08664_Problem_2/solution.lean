import Mathlib

namespace Swarm

open TopologicalSpace

universe u

/-- The axioms (C0)-(C4) of a contact relation on a Boolean algebra. A Boolean contact algebra
(BCA) is a Boolean algebra `B` together with a relation `C` with `IsContact C`. -/
structure IsContact {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop where
  c0 : ∀ x, ¬ C ⊥ x
  c1 : ∀ x y, x ≤ y → x ≠ ⊥ → C x y
  c2 : ∀ x y, C x y → C y x
  c3 : ∀ x y, x ≤ y → ∀ z, C z x → C z y
  c4 : ∀ x y z, C x (y ⊔ z) → C x y ∨ C x z

/-- Non-tangential inclusion `x ≪ y`: `x` is not in contact with the complement of `y`. -/
def WB {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (x y : B) : Prop := ¬ C x yᶜ

/-- The interpolation axiom (IA). -/
def Interpolation {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop :=
  ∀ x y, WB C x y → ∃ z, WB C x z ∧ WB C z y

/-- The coherence axiom (C6): `x ∉ {0,1}` implies `x C -x`. -/
def Coherence {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop :=
  ∀ x : B, x ≠ ⊥ → x ≠ ⊤ → C x xᶜ

/-- The algebra has no atoms: every non-zero `x` has a non-zero `y < x`. -/
def NoAtoms (B : Type*) [BooleanAlgebra B] : Prop :=
  ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ y < x

/-- `Y` covers `X`: every `y ∈ Y` has some `x ∈ X` with `x ≤ y`. -/
def Covers {B : Type*} [BooleanAlgebra B] (Y X : Set B) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, x ≤ y

/-- Condition (r1): any two different members are comparable under `≪`. -/
def WBChain {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u = v ∨ WB C u v ∨ WB C v u

/-- Abstractive sets: (r0), (r1) and (A), no non-zero region is below all members. -/
def IsAbstractive {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  ⊥ ∉ A ∧ WBChain C A ∧ ¬ ∃ x : B, x ≠ ⊥ ∧ ∀ y ∈ A, x ≤ y

/-- Whitehead representatives: abstractive sets `A` such that every abstractive set covered
by `A` covers `A` (condition (3.1) of the paper). -/
def IsWRep {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  IsAbstractive C A ∧ ∀ D : Set B, IsAbstractive C D → Covers A D → Covers D A

/-- Grzegorczyk representatives: non-empty sets with (r0), (r1), (r2), (r3). -/
def IsGRep {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (Q : Set B) : Prop :=
  Q.Nonempty ∧ ⊥ ∉ Q ∧ WBChain C Q ∧ (∀ u ∈ Q, ∃ v ∈ Q, WB C v u) ∧
    ∀ x y : B, (∀ u ∈ Q, u ⊓ x ≠ ⊥ ∧ u ⊓ y ≠ ⊥) → C x y

/-- The coinitiality of the chain `A` is `ω`: there is an antitone `f : ℕ → A` with coinitial
range, and no finite cardinal has this property. -/
def CoinitialityOmega {B : Type*} [BooleanAlgebra B] (A : Set B) : Prop :=
  (∃ f : ℕ → B, Antitone f ∧ (∀ n, f n ∈ A) ∧ ∀ a ∈ A, ∃ n, f n ≤ a) ∧
    ∀ k : ℕ, ¬ ∃ f : Fin k → B, Antitone f ∧ (∀ n, f n ∈ A) ∧ ∀ a ∈ A, ∃ n, f n ≤ a

/-- The inclusion `Q^ω_W ⊆ Q_G`: every Whitehead representative of coinitiality `ω` is a
Grzegorczyk representative. -/
def OmegaInclusion {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop :=
  ∀ A : Set B, IsWRep C A → CoinitialityOmega A → IsGRep C A

/-- First half of Problem 2: `Q^ω_W ⊆ Q_G` fails in some atomless Boolean contact algebra with
the interpolation axiom. -/
def FirstHalf.{v} : Prop :=
  ∃ (B : Type v) (_ : BooleanAlgebra B) (C : B → B → Prop),
    IsContact C ∧ Interpolation C ∧ NoAtoms B ∧ ¬ OmegaInclusion C

/-- Second half of Problem 2: `Q^ω_W ⊆ Q_G` fails in some atomless Boolean contact algebra with
the coherence axiom. -/
def SecondHalf.{v} : Prop :=
  ∃ (B : Type v) (_ : BooleanAlgebra B) (C : B → B → Prop),
    IsContact C ∧ Coherence C ∧ NoAtoms B ∧ ¬ OmegaInclusion C

/-- R. Gruszczynski and S. Jockwich Martinez, "Grzegorczyk and Whitehead points: the story
continues" (arXiv:2303.08664), Problem 2: show that `Q^ω_W ⊆ Q_G` cannot be deduced from the
axioms of Boolean contact algebras with the interpolation axiom, i.e. it fails in some atomless
algebra with (IA); similarly, show that it fails in some atomless algebra with (C6).
Below, the first half is refuted and the second half is proved. -/
def Statement.{v} : Prop := FirstHalf.{v} ∧ SecondHalf.{v}

section basic
variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}

lemma IsContact.mono (h : IsContact C) {x y x' y' : B} (hx : x ≤ x') (hy : y ≤ y')
    (hc : C x y) : C x' y' :=
  h.c3 _ _ hy _ (h.c2 _ _ (h.c3 _ _ hx _ (h.c2 _ _ hc)))

lemma WB.le (h : IsContact C) {x y : B} (hw : WB C x y) : x ≤ y := by
  by_contra hn
  have h1 : x ⊓ yᶜ ≠ ⊥ := fun h0 => hn (by rwa [← sdiff_eq, sdiff_eq_bot_iff] at h0)
  exact hw (h.mono inf_le_left inf_le_right (h.c1 _ _ le_rfl h1))

lemma WB.inf (h : IsContact C) {x y u v : B} (h1 : WB C x u) (h2 : WB C y v) :
    WB C (x ⊓ y) (u ⊓ v) := by
  intro hc
  rw [compl_inf] at hc
  rcases h.c4 _ _ _ hc with hc | hc
  · exact h1 (h.mono inf_le_left le_rfl hc)
  · exact h2 (h.mono inf_le_right le_rfl hc)

lemma WB.trans (h : IsContact C) {x y z : B} (h1 : WB C x y) (h2 : WB C y z) : WB C x z :=
  fun hc => h2 (h.mono (h1.le h) le_rfl hc)

lemma IsAbstractive.nonempty_of {A : Set B} (hA : IsAbstractive C A) (hB : (⊤ : B) ≠ ⊥) :
    A.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  exact hA.2.2 ⟨⊤, hB, by simp [hne]⟩

lemma IsAbstractive.r2 (h : IsContact C) {A : Set B} (hA : IsAbstractive C A) {u : B}
    (hu : u ∈ A) : ∃ v ∈ A, WB C v u ∧ v ≠ u := by
  by_contra hn
  push Not at hn
  refine hA.2.2 ⟨u, fun h0 => hA.1 (h0 ▸ hu), fun y hy => ?_⟩
  rcases hA.2.1 u hu y hy with h1 | h1 | h1
  · exact h1.le
  · exact h1.le h
  · exact (hn y hy h1).ge

/-- The inclusion `Q^ω_W ⊆ Q_G` follows from the contact axioms and interpolation alone. -/
theorem omegaInclusion_of_interpolation (h : IsContact C) (hI : Interpolation C) :
    OmegaInclusion C := by
  intro A hW hco
  obtain ⟨⟨f, hf, hfA, hfc⟩, -⟩ := hco
  have hA := hW.1
  refine ⟨⟨f 0, hfA 0⟩, hA.1, hA.2.1,
    fun u hu => let ⟨v, hv, hw, _⟩ := hA.r2 h hu; ⟨v, hv, hw⟩, ?_⟩
  intro u v huv
  by_contra hc
  have h0 : WB C u vᶜ := by unfold WB; rwa [compl_compl]
  -- next index of a sequence descending under `≪`
  have hnext : ∀ n, ∃ m, WB C (f m) (f n) := fun n => by
    obtain ⟨w, hw, hwf, _⟩ := hA.r2 h (hfA n)
    obtain ⟨m, hm⟩ := hfc w hw
    exact ⟨m, fun hc => hwf (h.mono hm le_rfl hc)⟩
  choose g hg using hnext
  let S := {z : B // WB C u z}
  have hS : ∀ z : S, ∃ z' : S, WB C z'.1 z.1 := fun z => by
    obtain ⟨t, h1, h2⟩ := hI _ _ z.2
    exact ⟨⟨t, h1⟩, h2⟩
  choose k hk using hS
  let U : ℕ → S := fun n => k^[n] ⟨vᶜ, h0⟩
  let I : ℕ → ℕ := fun n => (fun m => max (g m) (m + 1))^[n] 0
  have hU : ∀ n, WB C (U (n+1)).1 (U n).1 := fun n => by
    simp only [U, Function.iterate_succ_apply']; exact hk _
  have hIs : ∀ n, I (n+1) = max (g (I n)) (I n + 1) := fun n => by
    simp only [I, Function.iterate_succ_apply']
  have hIn : ∀ n, n ≤ I n := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [hIs]; have := le_max_right (g (I n)) (I n + 1); omega
  have hF : ∀ n, WB C (f (I (n+1))) (f (I n)) := fun n hc =>
    hg (I n) (h.mono (hf (by rw [hIs]; exact le_max_left _ _)) le_rfl hc)
  let D : ℕ → B := fun n => (U n).1 ⊓ f (I n)
  have hD : ∀ n, WB C (D (n+1)) (D n) := fun n => (hU n).inf h (hF n)
  have hDlt : ∀ m n, m < n → WB C (D n) (D m) := fun m n hmn => by
    induction n, hmn using Nat.le_induction with
    | base => exact hD m
    | succ n _ ih => exact (hD n).trans h ih
  have hDne : ∀ n, D n ≠ ⊥ := fun n hb => by
    refine (huv _ (hfA (I n))).1 (le_bot_iff.1 ?_)
    rw [← hb]
    exact le_inf (inf_le_right.trans ((U n).2.le h)) inf_le_left
  have hDabs : IsAbstractive C (Set.range D) := by
    refine ⟨fun ⟨n, hn⟩ => hDne n hn, ?_, ?_⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      rcases lt_trichotomy m n with hl | hl | hl
      · exact .inr (.inr (hDlt _ _ hl))
      · exact .inl (by rw [hl])
      · exact .inr (.inl (hDlt _ _ hl))
    · rintro ⟨x, hx, hxD⟩
      refine hA.2.2 ⟨x, hx, fun a ha => ?_⟩
      obtain ⟨n, hn⟩ := hfc a ha
      exact ((hxD _ ⟨n, rfl⟩).trans inf_le_right).trans ((hf (hIn n)).trans hn)
  have hcov : Covers A (Set.range D) := fun a ha => by
    obtain ⟨n, hn⟩ := hfc a ha
    exact ⟨D n, ⟨n, rfl⟩, inf_le_right.trans ((hf (hIn n)).trans hn)⟩
  obtain ⟨a, ha, hle⟩ := hW.2 _ hDabs hcov (D 0) ⟨0, rfl⟩
  refine (huv a ha).2 (le_bot_iff.1 ?_)
  have h2 : a ≤ vᶜ := hle.trans inf_le_left
  calc a ⊓ v ≤ vᶜ ⊓ v := inf_le_inf_right _ h2
    _ = ⊥ := compl_inf_eq_bot

end basic

theorem not_firstHalf : ¬ FirstHalf.{u} := by
  rintro ⟨B, _, C, hC, hI, -, hn⟩
  exact hn (omegaInclusion_of_interpolation hC hI)

/-- The atomless algebra of clopen subsets of the Cantor space. -/
abbrev K0 := Clopens (ℕ → Bool)

lemma noAtoms_K0 : NoAtoms K0 := by
  intro U hU
  obtain ⟨x, hx⟩ : (U : Set (ℕ → Bool)).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hU (SetLike.coe_injective (by simpa using hne))
  have ht : Filter.Tendsto (fun n => Function.update x n (!x n)) Filter.atTop (nhds x) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    simp [Function.update_of_ne hn.ne]
  obtain ⟨n, hn⟩ := (ht.eventually (U.isOpen.mem_nhds hx)).exists
  let V : K0 := ⟨{w | w n = x n}, (isClopen_discrete {x n}).preimage (continuous_apply n)⟩
  have hxV : x ∈ U ⊓ V := ⟨hx, rfl⟩
  refine ⟨U ⊓ V, fun h0 => ?_, lt_of_le_of_ne inf_le_left fun h0 => ?_⟩
  · rw [h0] at hxV; exact hxV
  · have : Function.update x n (!x n) ∈ U ⊓ V := by rw [h0]; exact hn
    have h2 : Function.update x n (!x n) n = x n := this.2
    simp at h2

lemma K0_top_ne : (⊤ : K0) ≠ ⊥ := fun h => by
  have : (fun _ => false : ℕ → Bool) ∈ (⊤ : K0) := trivial
  rw [h] at this; exact this

/-- Equal or king-move adjacent cells of the grid `ℕ × {0,1,2}`. -/
def Adj (p q : ℕ × Fin 3) : Prop :=
  p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1

/-- Functions from the grid to `K0` that on each column are eventually `⊥` or eventually `⊤`. -/
def G : BooleanSubalgebra (ℕ × Fin 3 → K0) where
  carrier := {x | ∀ i, (∃ N, ∀ n ≥ N, x (n, i) = ⊥) ∨ (∃ N, ∀ n ≥ N, x (n, i) = ⊤)}
  supClosed' := by
    intro x hx y hy i
    rcases hx i with ⟨N, hN⟩ | ⟨N, hN⟩ <;> rcases hy i with ⟨M, hM⟩ | ⟨M, hM⟩
    · exact .inl ⟨max N M, fun n hn => by
        simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
    · exact .inr ⟨M, fun n hn => by simp [hM n hn]⟩
    · exact .inr ⟨N, fun n hn => by simp [hN n hn]⟩
    · exact .inr ⟨N, fun n hn => by simp [hN n hn]⟩
  infClosed' := by
    intro x hx y hy i
    rcases hx i with ⟨N, hN⟩ | ⟨N, hN⟩ <;> rcases hy i with ⟨M, hM⟩ | ⟨M, hM⟩
    · exact .inl ⟨N, fun n hn => by simp [hN n hn]⟩
    · exact .inl ⟨N, fun n hn => by simp [hN n hn]⟩
    · exact .inl ⟨M, fun n hn => by simp [hM n hn]⟩
    · exact .inr ⟨max N M, fun n hn => by
        simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
  compl_mem' := by
    intro x hx i
    rcases hx i with ⟨N, hN⟩ | ⟨N, hN⟩
    · exact .inr ⟨N, fun n hn => by simp [hN n hn]⟩
    · exact .inl ⟨N, fun n hn => by simp [hN n hn]⟩
  bot_mem' := fun i => .inl ⟨0, fun n _ => rfl⟩

/-- Contact in `G`: the supports contain equal or adjacent cells. -/
def CG (x y : G) : Prop := ∃ p q, Adj p q ∧ x.1 p ≠ ⊥ ∧ y.1 q ≠ ⊥

lemma ne_bot_of_le {α : Type*} [PartialOrder α] [OrderBot α] {a b : α} (h : a ≤ b)
    (ha : a ≠ ⊥) : b ≠ ⊥ := fun hb => ha (le_bot_iff.1 (hb ▸ h))

lemma exists_ne_bot {x : G} (hx : x ≠ ⊥) : ∃ p, x.1 p ≠ ⊥ := by
  by_contra hn
  push Not at hn
  exact hx (Subtype.ext (funext hn))

lemma isContact_CG : IsContact CG where
  c0 := by rintro x ⟨p, q, _, h, _⟩; exact h rfl
  c1 := by
    intro x y hxy hx
    obtain ⟨p, hp⟩ := exists_ne_bot hx
    exact ⟨p, p, by simp [Adj], hp, ne_bot_of_le (hxy p) hp⟩
  c2 := by
    rintro x y ⟨p, q, h, hp, hq⟩
    exact ⟨q, p, ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩, hq, hp⟩
  c3 := by
    rintro x y hxy z ⟨p, q, h, hp, hq⟩
    exact ⟨p, q, h, hp, ne_bot_of_le (hxy q) hq⟩
  c4 := by
    rintro x y z ⟨p, q, h, hp, hq⟩
    by_cases hy : y.1 q = ⊥
    · refine .inr ⟨p, q, h, hp, fun hz => hq ?_⟩
      change y.1 q ⊔ z.1 q = ⊥
      rw [hy, hz, sup_bot_eq]
    · exact .inl ⟨p, q, h, hp, hy⟩

lemma WB_CG {x y : G} (h : WB CG x y) {p q} (hpq : Adj p q) (hp : x.1 p ≠ ⊥) :
    y.1 q = ⊤ := by
  by_contra hn
  exact h ⟨p, q, hpq, hp, fun h0 => hn (compl_eq_bot.1 h0)⟩

lemma coherence_CG : Coherence CG := by
  intro x hx hx1
  by_contra hn
  have key : ∀ p q, Adj p q → x.1 p ≠ ⊥ → x.1 q ≠ ⊥ := fun p q hpq hp => by
    have : x.1 q = ⊤ := WB_CG (x := x) (y := x) hn hpq hp
    rw [this]; exact K0_top_ne
  have down : ∀ n i, x.1 (n, i) ≠ ⊥ → x.1 (0, i) ≠ ⊥ := by
    intro n i
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (key _ _ (by simp [Adj]; omega) h)
  have up : ∀ n i, x.1 (0, i) ≠ ⊥ → x.1 (n, i) ≠ ⊥ := by
    intro n i h
    induction n with
    | zero => exact h
    | succ n ih => exact key _ _ (by simp [Adj]; omega) ih
  have to1 : ∀ i, x.1 (0, i) ≠ ⊥ → x.1 (0, 1) ≠ ⊥ := fun i =>
    key _ _ (by fin_cases i <;> simp [Adj])
  have from1 : ∀ i, x.1 (0, 1) ≠ ⊥ → x.1 (0, i) ≠ ⊥ := fun i =>
    key _ _ (by fin_cases i <;> simp [Adj])
  obtain ⟨⟨n, i⟩, hp⟩ := exists_ne_bot hx
  refine hx1 (Subtype.ext (funext fun ⟨m, j⟩ => ?_))
  exact WB_CG (x := x) (y := x) hn (p := (m, j)) (by simp [Adj])
    (up _ _ (from1 _ (to1 _ (down _ _ hp))))

lemma noAtoms_G : NoAtoms G := by
  classical
  intro x hx
  obtain ⟨p, hp⟩ := exists_ne_bot hx
  obtain ⟨b, hb, hbx⟩ := noAtoms_K0 _ hp
  let y : G := ⟨fun q => if q = p then b else ⊥, fun i => .inl ⟨p.1 + 1, fun n hn => by
    have : (n, i) ≠ p := by rintro rfl; simp at hn
    simp [this]⟩⟩
  have hyp : y.1 p = b := by simp [y]
  refine ⟨y, fun h0 => hb ?_, lt_of_le_of_ne (fun q => ?_) fun h0 => ?_⟩
  · rw [← hyp, h0]; rfl
  · by_cases hq : q = p
    · subst hq; exact hyp.le.trans hbx.le
    · simp [y, hq]
  · rw [← h0, hyp] at hbx; exact lt_irrefl _ hbx

/-- The tail: `⊤` on the rows `≥ n`, `⊥` elsewhere. -/
noncomputable def T (n : ℕ) : G :=
  ⟨fun q => if n ≤ q.1 then ⊤ else ⊥, fun _ => .inr ⟨n, fun m hm => by simp [hm]⟩⟩

lemma T_anti : Antitone T := fun m n hmn q => by
  by_cases h : n ≤ q.1
  · simp [T, h, hmn.trans h]
  · simp [T, h]

lemma T_wb {m n : ℕ} (h : m < n) : WB CG (T n) (T m) := by
  rintro ⟨p, q, hpq, hp, hq⟩
  have h1 : n ≤ p.1 := by by_contra hn; exact hp (by simp [T, hn])
  have h2 : m ≤ q.1 := by have := hpq.1; omega
  exact hq (compl_eq_bot.2 (by simp [T, h2]))

lemma isAbstractive_T : IsAbstractive CG (Set.range T) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have : (T n).1 (n, 0) = ⊥ := by rw [hn]; rfl
    exact K0_top_ne (by simpa [T] using this)
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases lt_trichotomy m n with hl | hl | hl
    · exact .inr (.inr (T_wb hl))
    · exact .inl (by rw [hl])
    · exact .inr (.inl (T_wb hl))
  · rintro ⟨x, hx, hxT⟩
    obtain ⟨p, hp⟩ := exists_ne_bot hx
    exact ne_bot_of_le (hxT _ ⟨p.1 + 1, rfl⟩ p) hp (by simp [T])

/-- The set of columns on which `x` is eventually `⊤`. -/
def Col (x : G) : Set (Fin 3) := {i | ∃ N, ∀ n ≥ N, x.1 (n, i) = ⊤}

lemma Col_mono {x y : G} (h : x ≤ y) : Col x ⊆ Col y := fun _ ⟨N, hN⟩ =>
  ⟨N, fun n hn => top_le_iff.1 (hN n hn ▸ h _)⟩

lemma isWRep_T : IsWRep CG (Set.range T) := by
  refine ⟨isAbstractive_T, fun D hD hcov => ?_⟩
  have hle : ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x := fun x hx y hy => by
    rcases hD.2.1 x hx y hy with h | h | h
    · exact .inl h.le
    · exact .inl (h.le isContact_CG)
    · exact .inr (h.le isContact_CG)
  have hne : ∀ x ∈ D, (Col x).Nonempty := by
    intro x hx
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : ∀ i, ∃ N, ∀ n ≥ N, x.1 (n, i) = ⊥ := fun i =>
      (x.2 i).resolve_right fun h => by
        have : i ∈ Col x := h
        rw [hemp] at this; exact this
    choose N hN using h1
    obtain ⟨d, hd, hdT⟩ := hcov (T (N 0 + N 1 + N 2)) ⟨_, rfl⟩
    have hx0 : ∀ p, N 0 + N 1 + N 2 ≤ p.1 → x.1 p = ⊥ := by
      rintro ⟨n, i⟩ hp
      refine hN i n ?_
      simp only at hp
      fin_cases i <;> simp <;> omega
    have hd0 : ∀ p, ¬ N 0 + N 1 + N 2 ≤ p.1 → d.1 p = ⊥ := fun p hp =>
      le_bot_iff.1 ((hdT p).trans (by simp [T, hp]))
    rcases hle x hx d hd with h | h
    · refine hD.1 ((Subtype.ext (funext fun p => ?_) : x = ⊥) ▸ hx)
      by_cases hp : N 0 + N 1 + N 2 ≤ p.1
      · exact hx0 p hp
      · exact le_bot_iff.1 ((h p).trans (hd0 p hp).le)
    · refine hD.1 ((Subtype.ext (funext fun p => ?_) : d = ⊥) ▸ hd)
      by_cases hp : N 0 + N 1 + N 2 ≤ p.1
      · exact le_bot_iff.1 ((h p).trans (hx0 p hp).le)
      · exact hd0 p hp
  obtain ⟨d0, hd0, -⟩ := hcov (T 0) ⟨0, rfl⟩
  -- a member with the fewest full columns
  obtain ⟨b, hb, hmin⟩ : ∃ b ∈ D, ∀ c ∈ D, (Col b).ncard ≤ (Col c).ncard := by
    classical
    have hex : ∃ k, ∃ b ∈ D, (Col b).ncard = k := ⟨_, d0, hd0, rfl⟩
    obtain ⟨b, hb, hk⟩ := Nat.find_spec hex
    exact ⟨b, hb, fun c hc => hk ▸ Nat.find_min' hex ⟨c, hc, rfl⟩⟩
  have hsub : ∀ c ∈ D, Col b ⊆ Col c := fun c hc => by
    rcases hle b hb c hc with h | h
    · exact Col_mono h
    · exact (Set.eq_of_subset_of_ncard_le (Col_mono h) (hmin c hc)).ge
  obtain ⟨c, hc, hcb, -⟩ := hD.r2 isContact_CG hb
  have hstep : ∀ i j : Fin 3, i.val ≤ j.val + 1 → j.val ≤ i.val + 1 → i ∈ Col b → j ∈ Col b := by
    intro i j hij hji hi
    obtain ⟨N, hN⟩ := hsub c hc hi
    refine ⟨N, fun n hn => WB_CG hcb (p := (n, i)) ⟨by simp, by simp, hij, hji⟩ ?_⟩
    rw [hN n hn]; exact K0_top_ne
  have hall : ∀ j, j ∈ Col b := by
    obtain ⟨i, hi⟩ := hne b hb
    have h1 : (1 : Fin 3) ∈ Col b :=
      hstep i 1 (by fin_cases i <;> simp) (by fin_cases i <;> simp) hi
    exact fun j => hstep 1 j (by fin_cases j <;> simp) (by fin_cases j <;> simp) h1
  intro d hd
  have h2 : ∀ i, ∃ N, ∀ n ≥ N, d.1 (n, i) = ⊤ := fun i => hsub d hd (hall i)
  choose N hN using h2
  refine ⟨T (N 0 + N 1 + N 2), ⟨_, rfl⟩, fun p => ?_⟩
  by_cases hp : N 0 + N 1 + N 2 ≤ p.1
  · have : d.1 p = ⊤ := by
      obtain ⟨n, i⟩ := p
      refine hN i n ?_
      simp only at hp
      fin_cases i <;> simp <;> omega
    exact le_top.trans this.ge
  · simp [T, hp]

/-- The `i`-th column. -/
noncomputable def Cl (i : Fin 3) : G :=
  ⟨fun q => if q.2 = i then ⊤ else ⊥, fun j => by
    by_cases h : j = i
    · exact .inr ⟨0, fun n _ => by simp [h]⟩
    · exact .inl ⟨0, fun n _ => by simp [h]⟩⟩

lemma not_isGRep_T : ¬ IsGRep CG (Set.range T) := by
  intro h
  have hm : ∀ i n, T n ⊓ Cl i ≠ ⊥ := fun i n h0 => by
    have h1 : (T n ⊓ Cl i).1 (n, i) = ⊥ := by rw [h0]; rfl
    have h2 : (T n).1 (n, i) ⊓ (Cl i).1 (n, i) = ⊥ := h1
    exact K0_top_ne (by simpa [T, Cl] using h2)
  obtain ⟨p, q, hpq, hp, hq⟩ := h.2.2.2.2 (Cl 0) (Cl 2)
    (by rintro _ ⟨n, rfl⟩; exact ⟨hm 0 n, hm 2 n⟩)
  have h1 : p.2 = 0 := by by_contra hn; exact hp (by simp [Cl, hn])
  have h2 : q.2 = 2 := by by_contra hn; exact hq (by simp [Cl, hn])
  have h3 := hpq.2.2.2
  rw [h1, h2] at h3
  simp at h3

lemma coinitialityOmega_T : CoinitialityOmega (Set.range T) := by
  refine ⟨⟨T, T_anti, fun n => ⟨n, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨n, le_rfl⟩
  · rintro k ⟨f, hf, hfA, hfc⟩
    rcases k with _ | k
    · obtain ⟨n, -⟩ := hfc (T 0) ⟨0, rfl⟩
      exact n.elim0
    · refine isAbstractive_T.2.2 ⟨f (Fin.last k), fun h0 => isAbstractive_T.1 (h0 ▸ hfA _), ?_⟩
      intro y hy
      obtain ⟨n, hn⟩ := hfc y hy
      exact (hf (Fin.le_last n)).trans hn

/-- The second half of Problem 2 is true. -/
theorem secondHalf : SecondHalf.{0} :=
  ⟨G, inferInstance, CG, isContact_CG, coherence_CG, noAtoms_G,
    fun h => not_isGRep_T (h _ isWRep_T coinitialityOmega_T)⟩

/-! ### Whitehead representatives of uncountable coinitiality

The inclusion `Q_W ⊆ Q_G` without the restriction to coinitiality `ω` does fail under
interpolation. The points are the pairs `(a, t)` with `a` below the top of a compact linear
order `L` in which countably many points below the top are bounded below the top, and
`t ∈ [0,1]`; contact is computed with closures in the compact space `L × [0,1]`. -/

section uncountable

set_option linter.unusedSectionVars false

variable (L : Type u) [LinearOrder L] [OrderTop L] [TopologicalSpace L] [OrderTopology L]
  [CompactSpace L]

/-- The compact space `L × [0,1]`. -/
abbrev X := L × unitInterval

/-- The points of `L × [0,1]` whose first coordinate is not the top of `L`. -/
abbrev P := {p : X L // p.1 < ⊤}

/-- The algebra of all functions from these points to the atomless algebra `K0`. -/
abbrev F := P L → K0

variable {L}

/-- The support of a function, as a subset of `L × [0,1]`. -/
def supp (x : F L) : Set (X L) := Subtype.val '' {p : P L | x p ≠ ⊥}

/-- Contact: the closures of the supports in `L × [0,1]` meet. -/
def CF (x y : F L) : Prop := (closure (supp x) ∩ closure (supp y)).Nonempty

lemma supp_mono {x y : F L} (h : x ≤ y) : supp x ⊆ supp y :=
  Set.image_mono fun p hp => ne_bot_of_le (h p) hp

lemma supp_sup (x y : F L) : supp (x ⊔ y) ⊆ supp x ∪ supp y := by
  rintro _ ⟨p, hp, rfl⟩
  by_cases hx : x p = ⊥
  · refine .inr ⟨p, fun hy => hp ?_, rfl⟩
    change x p ⊔ y p = ⊥
    rw [hx, hy, sup_bot_eq]
  · exact .inl ⟨p, hx, rfl⟩

lemma exists_ne_botF {x : F L} (hx : x ≠ ⊥) : ∃ p, x p ≠ ⊥ := by
  by_contra hn
  push Not at hn
  exact hx (funext hn)

lemma isContact_CF : IsContact (CF (L := L)) where
  c0 := by
    rintro x ⟨p, hp, _⟩
    have : supp (⊥ : F L) = ∅ := by
      ext q; simp [supp]
    rw [this, closure_empty] at hp; exact hp
  c1 := by
    intro x y hxy hx
    obtain ⟨p, hp⟩ := exists_ne_botF hx
    exact ⟨p.1, subset_closure ⟨p, hp, rfl⟩, subset_closure (supp_mono hxy ⟨p, hp, rfl⟩)⟩
  c2 := by rintro x y ⟨p, h1, h2⟩; exact ⟨p, h2, h1⟩
  c3 := by rintro x y hxy z ⟨p, h1, h2⟩; exact ⟨p, h1, closure_mono (supp_mono hxy) h2⟩
  c4 := by
    rintro x y z ⟨p, h1, h2⟩
    have h3 := closure_mono (supp_sup y z) h2
    rw [closure_union] at h3
    exact h3.imp (fun h => ⟨p, h1, h⟩) (fun h => ⟨p, h1, h⟩)

open Classical in
/-- The indicator function of a set of points. -/
noncomputable def ind (U : Set (X L)) : F L := fun p => if p.1 ∈ U then ⊤ else ⊥

lemma supp_ind (U : Set (X L)) : supp (ind U) ⊆ U := by
  rintro _ ⟨p, hp, rfl⟩
  by_contra hn
  exact hp (by simp [ind, hn])

lemma supp_ind_compl (U : Set (X L)) : supp (ind U)ᶜ ⊆ Uᶜ := by
  rintro _ ⟨p, hp, rfl⟩ hn
  exact hp (by simp [ind, hn])

lemma interpolation_CF : Interpolation (CF (L := L)) := by
  intro x y h
  have hsub : closure (supp x) ⊆ (closure (supp yᶜ))ᶜ := fun p h1 h2 => h ⟨p, h1, h2⟩
  obtain ⟨U, hU, h1, h2⟩ :=
    normal_exists_closure_subset isClosed_closure isClosed_closure.isOpen_compl hsub
  refine ⟨ind U, ?_, ?_⟩
  · rintro ⟨p, hp, hq⟩
    exact closure_minimal (supp_ind_compl U) hU.isClosed_compl hq (h1 hp)
  · rintro ⟨p, hp, hq⟩
    exact h2 (closure_mono (supp_ind U) hp) hq

lemma noAtoms_F : NoAtoms (F L) := by
  classical
  intro x hx
  obtain ⟨p, hp⟩ := exists_ne_botF hx
  obtain ⟨b, hb, hbx⟩ := noAtoms_K0 _ hp
  let y : F L := fun q => if q = p then b else ⊥
  have hyp : y p = b := by simp [y]
  refine ⟨y, fun h0 => hb ?_, lt_of_le_of_ne (fun q => ?_) fun h0 => ?_⟩
  · rw [← hyp, h0]; rfl
  · by_cases hq : q = p
    · subst hq; exact hyp.le.trans hbx.le
    · simp [y, hq]
  · rw [← h0, hyp] at hbx; exact lt_irrefl _ hbx

/-- The tail above `a`. -/
noncomputable def TF (a : L) : F L := ind {p | a < p.1}

/-- The set of all tails above points below the top. -/
def Tails : Set (F L) := {x | ∃ a : L, a < ⊤ ∧ TF a = x}

lemma supp_TF (b : L) : supp (TF b) ⊆ {p : X L | b < p.1} := supp_ind {p : X L | b < p.1}

lemma supp_TF_compl (a : L) : supp (TF a)ᶜ ⊆ {p : X L | p.1 ≤ a} := by
  intro q hq
  have h : q ∈ {p : X L | a < p.1}ᶜ := supp_ind_compl {p : X L | a < p.1} hq
  exact not_lt.1 h

lemma TF_wb {a b : L} (h : a < b) : WB CF (TF b) (TF a) := by
  rintro ⟨p, hp, hq⟩
  have s1 : supp (TF b) ⊆ {p : X L | b ≤ p.1} := (supp_TF b).trans fun q hq => le_of_lt hq
  have c1 : IsClosed {p : X L | b ≤ p.1} := isClosed_le continuous_const continuous_fst
  have c2 : IsClosed {p : X L | p.1 ≤ a} := isClosed_le continuous_fst continuous_const
  have h1 : p ∈ {p : X L | b ≤ p.1} := closure_minimal s1 c1 hp
  have h2 : p ∈ {p : X L | p.1 ≤ a} := closure_minimal (supp_TF_compl a) c2 hq
  have h3 : b ≤ p.1 := h1
  have h4 : p.1 ≤ a := h2
  exact absurd (h3.trans h4) (not_le.2 h)

lemma TF_apply_bot {a : L} {p : P L} (h : p.1.1 ≤ a) : TF a p = ⊥ := by
  simp [TF, ind, not_lt.2 h]

lemma TF_apply_top {a : L} {p : P L} (h : a < p.1.1) : TF a p = ⊤ := by
  simp [TF, ind, h]

lemma isAbstractive_Tails (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤) :
    IsAbstractive CF (Tails (L := L)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hab, hb⟩ := hs a ha
    have h1 : TF a (⟨(b, 0), hb⟩ : P L) = ⊤ := TF_apply_top hab
    rw [h] at h1
    exact K0_top_ne h1.symm
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    rcases lt_trichotomy a b with hl | hl | hl
    · exact .inr (.inr (TF_wb hl))
    · exact .inl (by rw [hl])
    · exact .inr (.inl (TF_wb hl))
  · rintro ⟨x, hx, hxT⟩
    obtain ⟨p, hp⟩ := exists_ne_botF hx
    exact ne_bot_of_le (hxT _ ⟨p.1.1, p.2, rfl⟩ p) hp (TF_apply_bot le_rfl)

/-- A set whose closure misses the top fibre is bounded away from it. -/
lemma tube (h0 : ∃ a : L, a < ⊤) {S : Set (X L)}
    (h : ∀ t, ((⊤ : L), t) ∉ closure S) : ∃ a : L, a < ⊤ ∧ ∀ p ∈ S, p.1 ≤ a := by
  have hc : IsClosed (Prod.fst '' closure S) :=
    (isClosed_closure.isCompact.image continuous_fst).isClosed
  have hn : (Prod.fst '' closure S)ᶜ ∈ nhds (⊤ : L) := by
    refine hc.isOpen_compl.mem_nhds ?_
    rintro ⟨⟨a, t⟩, hp, rfl⟩
    exact h t hp
  obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds hn h0
  refine ⟨a, ha, fun p hp => ?_⟩
  by_contra hlt
  exact hsub ⟨not_le.1 hlt, le_top⟩ ⟨p, subset_closure hp, rfl⟩

lemma dense_union (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤) (h0 : ∃ a : L, a < ⊤) (x : F L)
    (p : X L) : p ∈ closure (supp x) ∪ closure (supp xᶜ) := by
  rw [← closure_union]
  have hU : {q : X L | q.1 < ⊤} ⊆ supp x ∪ supp xᶜ := by
    intro q hq
    by_cases hx : x ⟨q, hq⟩ = ⊥
    · refine .inr ⟨⟨q, hq⟩, fun h => ?_, rfl⟩
      have : (x ⟨q, hq⟩)ᶜ = ⊥ := h
      rw [hx, compl_bot] at this
      exact K0_top_ne this
    · exact .inl ⟨⟨q, hq⟩, hx, rfl⟩
  refine closure_mono hU ?_
  obtain ⟨a, t⟩ := p
  rcases lt_or_eq_of_le (le_top : a ≤ ⊤) with ha | rfl
  · exact subset_closure ha
  · by_contra hn
    have hc : IsClosed {b : L | (b, t) ∈ closure {q : X L | q.1 < ⊤}} :=
      isClosed_closure.preimage (by fun_prop)
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds
      (hc.isOpen_compl.mem_nhds (show (⊤ : L) ∈ _ from hn)) h0
    obtain ⟨b, hab, hb⟩ := hs a ha
    exact hsub ⟨hab, le_top⟩ (subset_closure (show (b, t).1 < ⊤ from hb))

/-- If `L` is connected then the contact relation is coherent as well. -/
lemma coherence_CF [PreconnectedSpace L] (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤)
    (h0 : ∃ a : L, a < ⊤) : Coherence (CF (L := L)) := by
  intro x hx hx1
  have h1 : (closure (supp x)).Nonempty := by
    obtain ⟨p, hp⟩ := exists_ne_botF hx
    exact ⟨p.1, subset_closure ⟨p, hp, rfl⟩⟩
  have h2 : (closure (supp xᶜ)).Nonempty := by
    obtain ⟨p, hp⟩ := exists_ne_botF (x := xᶜ) (fun h => hx1 (compl_eq_bot.1 h))
    exact ⟨p.1, subset_closure ⟨p, hp, rfl⟩⟩
  have := isPreconnected_closed_iff.1 (isPreconnected_univ (α := X L)) _ _
    isClosed_closure isClosed_closure (fun p _ => dense_union hs h0 x p)
    (by simpa using h1) (by simpa using h2)
  simpa [CF] using this

lemma isWRep_Tails (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤) (h0 : ∃ a : L, a < ⊤)
    (hω : ∀ s : ℕ → L, (∀ n, s n < ⊤) → ∃ a, a < ⊤ ∧ ∀ n, s n ≤ a) :
    IsWRep CF (Tails (L := L)) := by
  refine ⟨isAbstractive_Tails hs, fun D hD hcov => ?_⟩
  have hle : ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x := fun x hx y hy => by
    rcases hD.2.1 x hx y hy with h | h | h
    · exact .inl h.le
    · exact .inl (h.le isContact_CF)
    · exact .inr (h.le isContact_CF)
  have hnb : ∀ x ∈ D, ∃ p, x p ≠ ⊥ := fun x hx => exists_ne_botF fun h => hD.1 (h ▸ hx)
  -- countable subsets of `D` have lower bounds in `D`
  have hlow : ∀ b : ℕ → F L, (∀ n, b n ∈ D) → ∃ c ∈ D, ∀ n, c ≤ b n := by
    intro b hb
    choose p hp using fun n => hnb (b n) (hb n)
    obtain ⟨a, ha, hpa⟩ := hω (fun n => (p n).1.1) (fun n => (p n).2)
    obtain ⟨c, hc, hca⟩ := hcov _ ⟨a, ha, rfl⟩
    refine ⟨c, hc, fun n => (hle c hc _ (hb n)).resolve_right fun h => hp n ?_⟩
    exact le_bot_iff.1 (((h _).trans (hca _)).trans (TF_apply_bot (hpa n)).le)
  -- the traces on the top fibre
  let E : F L → Set unitInterval := fun b => {t | ((⊤ : L), t) ∈ closure (supp b)}
  let N : F L → Set unitInterval := fun b => {t | ((⊤ : L), t) ∈ closure (supp bᶜ)}
  have hE : ∀ b, IsClosed (E b) := fun b => isClosed_closure.preimage (by fun_prop)
  have hN : ∀ b, IsClosed (N b) := fun b => isClosed_closure.preimage (by fun_prop)
  have hEN : ∀ b t, t ∈ E b ∨ t ∈ N b := fun b t => dense_union hs h0 b _
  have hdis : ∀ c b, WB CF c b → ∀ t, t ∈ E c → t ∉ N b := fun c b h t h1 h2 => h ⟨_, h1, h2⟩
  obtain ⟨a0, ha0⟩ := h0
  obtain ⟨d0, hd0, -⟩ := hcov _ ⟨a0, ha0, rfl⟩
  -- a member with the smallest trace
  obtain ⟨c, hc, hmin⟩ : ∃ c ∈ D, ∀ b ∈ D, E c ⊆ E b := by
    obtain ⟨S, hS, hSeq⟩ := isOpen_iUnion_countable (fun b : D => (E b.1)ᶜ)
      (fun b => (hE b.1).isOpen_compl)
    obtain ⟨s, hs⟩ := (hS.insert ⟨d0, hd0⟩).exists_eq_range (Set.insert_nonempty _ _)
    obtain ⟨c, hc, hcs⟩ := hlow (fun n => (s n).1) (fun n => (s n).2)
    refine ⟨c, hc, fun b hb t ht => ?_⟩
    by_contra hn
    have h1 : t ∈ ⋃ b : D, (E b.1)ᶜ := Set.mem_iUnion.2 ⟨⟨b, hb⟩, hn⟩
    rw [← hSeq] at h1
    obtain ⟨b', hb', ht'⟩ := Set.mem_iUnion₂.1 h1
    have h2 : b' ∈ Set.range s := hs ▸ Set.mem_insert_of_mem _ hb'
    obtain ⟨n, rfl⟩ := h2
    exact ht' (closure_mono (supp_mono (hcs n)) ht)
  have hdisj : ∀ b ∈ D, ∀ t ∈ E c, t ∉ N b := fun b hb t ht => by
    obtain ⟨d, hd, hdb, -⟩ := hD.r2 isContact_CF hb
    exact hdis d b hdb t (hmin d hd ht)
  have hcl : IsClopen (E c) := by
    refine ⟨hE c, ?_⟩
    have : E c = (N c)ᶜ := by
      ext t; exact ⟨hdisj c hc t, fun h => (hEN c t).resolve_right h⟩
    rw [this]; exact (hN c).isOpen_compl
  rcases isClopen_iff.1 hcl with hemp | huniv
  · exfalso
    obtain ⟨a, ha, hSa⟩ := tube ⟨a0, ha0⟩ (S := supp c)
      (fun t ht => by have : t ∈ E c := ht
                      rw [hemp] at this; exact this)
    obtain ⟨d, hd, hda⟩ := hcov _ ⟨a, ha, rfl⟩
    have hzero : ∀ p, c p = ⊥ ∨ d p = ⊥ := fun p => by
      by_cases hp : c p = ⊥
      · exact .inl hp
      · exact .inr (le_bot_iff.1 ((hda p).trans (TF_apply_bot (hSa _ ⟨p, hp, rfl⟩)).le))
    rcases hle c hc d hd with h | h
    · obtain ⟨p, hp⟩ := hnb c hc
      exact (hzero p).elim hp fun h1 => hp (le_bot_iff.1 (h1 ▸ h p))
    · obtain ⟨p, hp⟩ := hnb d hd
      exact (hzero p).elim (fun h1 => hp (le_bot_iff.1 (h1 ▸ h p))) hp
  · intro b hb
    obtain ⟨a, ha, hSa⟩ := tube ⟨a0, ha0⟩ (S := supp bᶜ)
      (fun t => hdisj b hb t (huniv ▸ Set.mem_univ t))
    refine ⟨_, ⟨a, ha, rfl⟩, fun p => ?_⟩
    by_cases hp : p.1.1 ≤ a
    · rw [TF_apply_bot hp]; exact bot_le
    · have : (b p)ᶜ = ⊥ := by
        by_contra hn
        exact hp (hSa _ ⟨p, hn, rfl⟩)
      rw [compl_eq_bot.1 this]; exact le_top

lemma not_isGRep_Tails (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤) :
    ¬ IsGRep CF (Tails (L := L)) := by
  intro h
  have hm : ∀ (U : Set (X L)) (t : unitInterval), (∀ a, (a, t) ∈ U) →
      ∀ u ∈ Tails (L := L), u ⊓ ind U ≠ ⊥ := by
    rintro U t hU _ ⟨a, ha, rfl⟩ h0
    obtain ⟨b, hab, hb⟩ := hs a ha
    have h1 : TF a (⟨(b, t), hb⟩ : P L) ⊓ ind U ⟨(b, t), hb⟩ = ⊥ := congrFun h0 _
    rw [TF_apply_top hab] at h1
    exact K0_top_ne (by simpa [ind, hU] using h1)
  obtain ⟨p, hp, hq⟩ := h.2.2.2.2 (ind {p | (p.2 : ℝ) ≤ 1/3}) (ind {p | (2/3 : ℝ) ≤ p.2})
    (fun u hu => ⟨hm _ 0 (fun a => by simp) u hu,
      hm _ 1 (fun a => by simp only [Set.mem_ofPred_eq, Set.Icc.coe_one]; norm_num) u hu⟩)
  have h1 : (p.2 : ℝ) ≤ 1/3 := closure_minimal (supp_ind _)
    (isClosed_le (by fun_prop) continuous_const) hp
  have h2 : (2/3 : ℝ) ≤ p.2 := closure_minimal (supp_ind _)
    (isClosed_le continuous_const (by fun_prop)) hq
  linarith

end uncountable

open Ordinal in
lemma isCompact_Iic_omega_one : IsCompact (Set.Iic (ω₁ : Ordinal.{0})) := by
  have h : Set.Iic (ω₁ : Ordinal.{0}) = Set.Icc ⊥ ω₁ := by ext; simp
  rw [h]; exact isCompact_Icc

open Ordinal in
/-- Some atomless Boolean contact algebra with interpolation has a Whitehead representative
(necessarily of uncountable coinitiality) that is not a Grzegorczyk representative. -/
theorem uncountable_example :
    ∃ (B : Type 1) (_ : BooleanAlgebra B) (C : B → B → Prop),
      IsContact C ∧ Interpolation C ∧ NoAtoms B ∧ ∃ A : Set B, IsWRep C A ∧ ¬ IsGRep C A := by
  let L := Set.Iic (ω₁ : Ordinal.{0})
  have : CompactSpace L := isCompact_iff_compactSpace.1 isCompact_Iic_omega_one
  have hlt : ∀ a : L, a < ⊤ ↔ a.1 < ω₁ := fun a => Iff.rfl
  have hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤ := fun a ha => by
    have h1 : Order.succ a.1 < ω₁ := (Cardinal.isSuccLimit_omega 1).succ_lt ha
    exact ⟨⟨Order.succ a.1, h1.le⟩, Order.lt_succ a.1, h1⟩
  have h0 : ∃ a : L, a < ⊤ := ⟨⟨0, (omega_pos 1).le⟩, (omega_pos 1 : 0 < ω₁)⟩
  have hω : ∀ s : ℕ → L, (∀ n, s n < ⊤) → ∃ a, a < ⊤ ∧ ∀ n, s n ≤ a := fun s hsl => by
    have h1 : ⨆ n, (s n).1 < ω₁ := iSup_lt_omega_one hsl
    exact ⟨⟨_, h1.le⟩, h1, fun n => Ordinal.le_iSup (fun n => (s n).1) n⟩
  exact ⟨F L, inferInstance, CF, isContact_CF, interpolation_CF, noAtoms_F, Tails,
    isWRep_Tails hs h0 hω, not_isGRep_Tails hs⟩

/-- Problem 2 as posed is refuted by its first half (see `not_firstHalf`); its second half is
true (see `secondHalf`). -/
theorem solution : ¬ Statement.{u} := fun h => not_firstHalf h.1

end Swarm
