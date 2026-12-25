import Mathlib

namespace Swarm

open FirstOrder FirstOrder.Language

/-- A signature: for every arity `n`, a set of function symbols and a set of predicate symbols.
All symbols are drawn from the fixed set `ℕ` of allowed symbols, so signatures are countable.
Equality is a logical symbol. -/
structure Signature where
  /-- function symbols of each arity -/
  funcs : ℕ → Set ℕ
  /-- predicate symbols of each arity -/
  preds : ℕ → Set ℕ

/-- The first-order language (in the sense of Mathlib) of a signature. -/
def Signature.lang (S : Signature) : FirstOrder.Language.{0, 0} :=
  ⟨fun n => {k : ℕ // k ∈ S.funcs n}, fun n => {k : ℕ // k ∈ S.preds n}⟩

/-- The symbol (a natural number) of a function symbol. -/
def fnSym {S : Signature} {n : ℕ} (f : S.lang.Functions n) : ℕ := Subtype.val f

/-- The symbol (a natural number) of a predicate symbol. -/
def prSym {S : Signature} {n : ℕ} (r : S.lang.Relations n) : ℕ := Subtype.val r

/-- A first-order theory: a signature together with a set of sentences over it. -/
structure Thy where
  /-- the signature -/
  sig : Signature
  /-- the axioms -/
  ax : sig.lang.Theory

/-- Goedel number of a term. The variables are `x_0, x_1, ...` (free) and the de Bruijn
variables of Mathlib (bound). -/
def termCode {S : Signature} {n : ℕ} : S.lang.Term (ℕ ⊕ Fin n) → ℕ
  | .var (.inl x) => 3 * x
  | .var (.inr i) => 3 * (i : ℕ) + 1
  | .func (l := l) f ts =>
      3 * Nat.pair (Nat.pair l (fnSym f)) (Encodable.encode (List.ofFn fun i => termCode (ts i))) + 2

/-- Goedel number of a formula. (Mathlib's primitive connectives are falsum, equality, predicates,
implication and the universal quantifier.) -/
def formCode {S : Signature} : {n : ℕ} → S.lang.BoundedFormula ℕ n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => 5 * Nat.pair (termCode t₁) (termCode t₂) + 1
  | _, .rel (l := l) r ts =>
      5 * Nat.pair (Nat.pair l (prSym r)) (Encodable.encode (List.ofFn fun i => termCode (ts i))) + 2
  | _, .imp φ ψ => 5 * Nat.pair (formCode φ) (formCode ψ) + 3
  | _, .all φ => 5 * formCode φ + 4

/-- `φ` is `T`-satisfiable: some (nonempty) model of `T`, with some values of the variables,
satisfies `φ`. (By Löwenheim-Skolem it does not matter in which universe the models live.) -/
def Thy.Sat (T : Thy) (φ : T.sig.lang.Formula ℕ) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (_ : T.sig.lang.Structure M),
    M ⊨ T.ax ∧ ∃ v : ℕ → M, φ.Realize v

/-- `T` is decidable: there is an algorithm that takes a quantifier-free formula over the signature
of `T` and returns whether it is `T`-satisfiable. -/
def Thy.IsDecidable (T : Thy) : Prop :=
  ∃ f : ℕ →. Bool, Partrec f ∧ ∀ φ : T.sig.lang.Formula ℕ, φ.IsQF →
    ∃ b : Bool, f (formCode φ) = Part.some b ∧ (b = true ↔ T.Sat φ)

/-- The disjoint union of two signatures: a symbol `k` of the first is renamed `2 k`, and a symbol
`k` of the second is renamed `2 k + 1`. -/
def Signature.sum (S₁ S₂ : Signature) : Signature where
  funcs n := {m | (∃ k ∈ S₁.funcs n, m = 2 * k) ∨ ∃ k ∈ S₂.funcs n, m = 2 * k + 1}
  preds n := {m | (∃ k ∈ S₁.preds n, m = 2 * k) ∨ ∃ k ∈ S₂.preds n, m = 2 * k + 1}

/-- The renaming of the first signature into the disjoint union. -/
def inlHom (S₁ S₂ : Signature) : S₁.lang →ᴸ (S₁.sum S₂).lang where
  onFunction := fun _ f => ⟨2 * f.1, Or.inl ⟨f.1, f.2, rfl⟩⟩
  onRelation := fun _ r => ⟨2 * r.1, Or.inl ⟨r.1, r.2, rfl⟩⟩

/-- The renaming of the second signature into the disjoint union. -/
def inrHom (S₁ S₂ : Signature) : S₂.lang →ᴸ (S₁.sum S₂).lang where
  onFunction := fun _ f => ⟨2 * f.1 + 1, Or.inr ⟨f.1, f.2, rfl⟩⟩
  onRelation := fun _ r => ⟨2 * r.1 + 1, Or.inr ⟨r.1, r.2, rfl⟩⟩

/-- The disjoint combination `T₁ ⊔ T₂`: the union of the two sets of axioms after renaming the
symbols so that the signatures are disjoint. -/
abbrev Thy.comb (T₁ T₂ : Thy) : Thy where
  sig := T₁.sig.sum T₂.sig
  ax := (inlHom T₁.sig T₂.sig).onTheory T₁.ax ∪ (inrHom T₁.sig T₂.sig).onTheory T₂.ax

/-- The set `𝔗` of decidable theories. -/
def Dec : Set Thy := {T | T.IsDecidable}

/-- The map `G`: the decidable theories that are combinable with every theory in `X`. -/
def G (X : Set Thy) : Set Thy := {T | T ∈ Dec ∧ ∀ T' ∈ X, T.comb T' ∈ Dec}

/-! ### Symmetry of combinability -/

/-- swaps `2k` and `2k+1` -/
def sw (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

lemma sw_even (k : ℕ) : sw (2 * k) = 2 * k + 1 := by simp [sw]
lemma sw_odd (k : ℕ) : sw (2 * k + 1) = 2 * k := by
  have : (2 * k + 1) % 2 = 1 := by omega
  simp [sw, this]

def swHom (S₁ S₂ : Signature) : (S₁.sum S₂).lang →ᴸ (S₂.sum S₁).lang where
  onFunction := fun _ f => ⟨sw f.1, by
    rcases f.2 with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · exact Or.inr ⟨k, hk, by rw [h, sw_even]⟩
    · exact Or.inl ⟨k, hk, by rw [h, sw_odd]⟩⟩
  onRelation := fun _ f => ⟨sw f.1, by
    rcases f.2 with ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · exact Or.inr ⟨k, hk, by rw [h, sw_even]⟩
    · exact Or.inl ⟨k, hk, by rw [h, sw_odd]⟩⟩

lemma sw_sw (k : ℕ) : sw (sw k) = k := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [sw_even, sw_odd]
  · rw [sw_odd, sw_even]

lemma swHom_comp (S₁ S₂ : Signature) :
    (swHom S₂ S₁).comp (swHom S₁ S₂) = LHom.id _ := by
  refine LHom.funext ?_ ?_
  · funext n f; exact Subtype.ext (sw_sw _)
  · funext n f; exact Subtype.ext (sw_sw _)

lemma swHom_inl (S₁ S₂ : Signature) :
    (swHom S₁ S₂).comp (inlHom S₁ S₂) = inrHom S₂ S₁ := by
  refine LHom.funext ?_ ?_
  · funext n f; exact Subtype.ext (sw_even _)
  · funext n f; exact Subtype.ext (sw_even _)

lemma swHom_inr (S₁ S₂ : Signature) :
    (swHom S₁ S₂).comp (inrHom S₁ S₂) = inlHom S₂ S₁ := by
  refine LHom.funext ?_ ?_
  · funext n f; exact Subtype.ext (sw_odd _)
  · funext n f; exact Subtype.ext (sw_odd _)

/-- recoding of terms, one step from the table of smaller values -/
def recTStep (l : List ℕ) : ℕ :=
  let c := l.length
  if c % 3 = 2 then
    3 * Nat.pair (Nat.pair (c / 3).unpair.1.unpair.1 (sw (c / 3).unpair.1.unpair.2))
      (Encodable.encode ((((Encodable.decode (c / 3).unpair.2 : Option (List ℕ))).getD []).map
        fun a => l.getD a 0)) + 2
  else c

def recT (c : ℕ) : ℕ :=
  recTStep ((List.range c).attach.map fun a => recT a.1)
termination_by c
decreasing_by exact List.mem_range.1 a.2

lemma recT_eq (c : ℕ) : recT c = recTStep ((List.range c).map recT) := by
  rw [recT]; congr 1; simp

/-- recoding of formulas -/
def recFStep (l : List ℕ) : ℕ :=
  let c := l.length
  if c % 5 = 1 then 5 * Nat.pair (recT (c / 5).unpair.1) (recT (c / 5).unpair.2) + 1
  else if c % 5 = 2 then
    5 * Nat.pair (Nat.pair (c / 5).unpair.1.unpair.1 (sw (c / 5).unpair.1.unpair.2))
      (Encodable.encode ((((Encodable.decode (c / 5).unpair.2 : Option (List ℕ))).getD []).map
        recT)) + 2
  else if c % 5 = 3 then
    5 * Nat.pair (l.getD (c / 5).unpair.1 0) (l.getD (c / 5).unpair.2 0) + 3
  else c

def recF (c : ℕ) : ℕ :=
  recFStep ((List.range c).attach.map fun a => recF a.1)
termination_by c
decreasing_by exact List.mem_range.1 a.2

lemma recF_eq (c : ℕ) : recF c = recFStep ((List.range c).map recF) := by
  rw [recF]; congr 1; simp

lemma getD_table (g : ℕ → ℕ) {a c : ℕ} (h : a < c) : ((List.range c).map g).getD a 0 = g a := by
  simp [List.getD, h]

lemma mem_le_encode : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ Encodable.encode l
  | [], a, h => by simp at h
  | b :: l, a, h => by
    rw [Encodable.encode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact ((mem_le_encode l a h).trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

lemma recT_code {S₁ S₂ : Signature} {n : ℕ} (t : (S₁.sum S₂).lang.Term (ℕ ⊕ Fin n)) :
    recT (termCode t) = termCode ((swHom S₁ S₂).onTerm t) := by
  induction t with
  | var x =>
    rcases x with x | x
    · rw [recT_eq]; simp [recTStep, termCode, LHom.onTerm]
    · rw [recT_eq]
      have : (3 * (x : ℕ) + 1) % 3 = 1 := by omega
      simp [recTStep, termCode, LHom.onTerm, this]
  | @func l f ts ih =>
    rw [recT_eq]
    simp only [LHom.onTerm, termCode, recTStep, List.length_map, List.length_range]
    set e := Encodable.encode (List.ofFn fun i => termCode (ts i)) with he
    have h1 : (3 * Nat.pair (Nat.pair l (fnSym f)) e + 2) % 3 = 2 := by omega
    have h2 : (3 * Nat.pair (Nat.pair l (fnSym f)) e + 2) / 3 = Nat.pair (Nat.pair l (fnSym f)) e := by
      omega
    rw [if_pos h1, h2]
    simp only [Nat.unpair_pair]
    rw [he, Encodable.encodek]
    simp only [Option.getD_some, List.map_ofFn]
    congr 3
    congr 2
    funext i
    simp only [Function.comp]
    rw [getD_table, ih]
    have : termCode (ts i) ≤ e := mem_le_encode _ _ (by simp)
    have := Nat.right_le_pair (Nat.pair l (fnSym f)) e
    simp only [← he]
    omega

lemma recF_code {S₁ S₂ : Signature} {n : ℕ} {φ : (S₁.sum S₂).lang.BoundedFormula ℕ n}
    (h : φ.IsQF) : recF (formCode φ) = formCode ((swHom S₁ S₂).onBoundedFormula φ) := by
  induction h with
  | falsum => rw [recF_eq]; rfl
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      change recF (5 * Nat.pair (termCode t₁) (termCode t₂) + 1) =
        5 * Nat.pair (termCode ((swHom S₁ S₂).onTerm t₁)) (termCode ((swHom S₁ S₂).onTerm t₂)) + 1
      rw [recF_eq]
      simp only [recFStep, List.length_map, List.length_range]
      have h1 : (5 * Nat.pair (termCode t₁) (termCode t₂) + 1) % 5 = 1 := by omega
      have h2 : (5 * Nat.pair (termCode t₁) (termCode t₂) + 1) / 5 =
        Nat.pair (termCode t₁) (termCode t₂) := by omega
      rw [if_pos h1, h2]
      simp only [Nat.unpair_pair, recT_code]
    | @rel l r ts =>
      change recF (5 * Nat.pair (Nat.pair l (prSym r))
          (Encodable.encode (List.ofFn fun i => termCode (ts i))) + 2) =
        5 * Nat.pair (Nat.pair l (sw (prSym r)))
          (Encodable.encode (List.ofFn fun i => termCode ((swHom S₁ S₂).onTerm (ts i)))) + 2
      rw [recF_eq]
      simp only [recFStep, List.length_map, List.length_range]
      set p := Nat.pair (Nat.pair l (prSym r))
          (Encodable.encode (List.ofFn fun i => termCode (ts i))) with hp
      have h1 : (5 * p + 2) % 5 = 2 := by omega
      have h2 : (5 * p + 2) / 5 = p := by omega
      rw [if_neg (by omega), if_pos h1, h2, hp]
      simp only [Nat.unpair_pair, Encodable.encodek, Option.getD_some, List.map_ofFn]
      congr 3
      congr 2
      funext i
      simp only [Function.comp, recT_code]
  | @imp φ ψ _ _ ih₁ ih₂ =>
    change recF (5 * Nat.pair (formCode φ) (formCode ψ) + 3) =
      5 * Nat.pair (formCode ((swHom S₁ S₂).onBoundedFormula φ))
        (formCode ((swHom S₁ S₂).onBoundedFormula ψ)) + 3
    rw [recF_eq]
    simp only [recFStep, List.length_map, List.length_range]
    have h1 : (5 * Nat.pair (formCode φ) (formCode ψ) + 3) % 5 = 3 := by omega
    have h2 : (5 * Nat.pair (formCode φ) (formCode ψ) + 3) / 5 =
      Nat.pair (formCode φ) (formCode ψ) := by omega
    have h3 := Nat.left_le_pair (formCode φ) (formCode ψ)
    have h4 := Nat.right_le_pair (formCode φ) (formCode ψ)
    rw [if_neg (by omega), if_neg (by omega), if_pos h1, h2]
    simp only [Nat.unpair_pair]
    rw [getD_table _ (by omega), getD_table _ (by omega), ih₁, ih₂]

lemma sw_primrec : Primrec sw :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
    Primrec.succ (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))

section prim
open Primrec

lemma pD (k : ℕ) : Primrec fun c : ℕ => c / k := nat_div.comp .id (.const k)
lemma pM (k : ℕ) : Primrec fun c : ℕ => c % k := nat_mod.comp .id (.const k)
lemma pU1 : Primrec fun c : ℕ => c.unpair.1 := fst.comp unpair
lemma pU2 : Primrec fun c : ℕ => c.unpair.2 := snd.comp unpair
lemma pMulAdd (a b : ℕ) : Primrec fun c : ℕ => a * c + b :=
  nat_add.comp (nat_mul.comp (.const a) .id) (.const b)

lemma pDec : Primrec fun c : ℕ => ((Encodable.decode c : Option (List ℕ))).getD [] :=
  option_getD.comp Primrec.decode (.const [])

lemma recTStep_primrec : Primrec recTStep := by
  have hc : Primrec fun l : List ℕ => l.length := list_length
  refine Primrec.ite (Primrec.eq.comp ((pM 3).comp hc) (.const 2)) ?_ hc
  refine (pMulAdd 3 2).comp (Primrec₂.natPair.comp (Primrec₂.natPair.comp
    (pU1.comp (pU1.comp ((pD 3).comp hc))) (sw_primrec.comp (pU2.comp (pU1.comp ((pD 3).comp hc)))))
    (Primrec.encode.comp (list_map (pDec.comp (pU2.comp ((pD 3).comp hc))) ?_)))
  exact (list_getD 0).comp fst snd

lemma recT_primrec : Primrec recT := by
  have : Primrec₂ (fun (_ : Unit) c => recT c) :=
    nat_strong_rec _ (g := fun _ l => some (recTStep l))
      (option_some.comp (recTStep_primrec.comp snd)) (fun _ n => by rw [← recT_eq])
  exact this.comp (.const ()) .id

lemma recFStep_primrec : Primrec recFStep := by
  have hc : Primrec fun l : List ℕ => l.length := list_length
  have hd := (pD 5).comp hc
  have hm := (pM 5).comp hc
  refine Primrec.ite (Primrec.eq.comp hm (.const 1)) ?_
    (Primrec.ite (Primrec.eq.comp hm (.const 2)) ?_
      (Primrec.ite (Primrec.eq.comp hm (.const 3)) ?_ hc))
  · exact (pMulAdd 5 1).comp (Primrec₂.natPair.comp (recT_primrec.comp (pU1.comp hd))
      (recT_primrec.comp (pU2.comp hd)))
  · refine (pMulAdd 5 2).comp (Primrec₂.natPair.comp (Primrec₂.natPair.comp
      (pU1.comp (pU1.comp hd)) (sw_primrec.comp (pU2.comp (pU1.comp hd))))
      (Primrec.encode.comp (list_map (pDec.comp (pU2.comp hd)) ?_)))
    exact recT_primrec.comp snd
  · exact (pMulAdd 5 3).comp (Primrec₂.natPair.comp ((list_getD 0).comp .id (pU1.comp hd))
      ((list_getD 0).comp .id (pU2.comp hd)))

lemma recF_primrec : Primrec recF := by
  have : Primrec₂ (fun (_ : Unit) c => recF c) :=
    nat_strong_rec _ (g := fun _ l => some (recFStep l))
      (option_some.comp (recFStep_primrec.comp snd)) (fun _ n => by rw [← recF_eq])
  exact this.comp (.const ()) .id

end prim

lemma onBF_isQF {L L' : FirstOrder.Language.{0,0}} (g : L →ᴸ L') {n : ℕ} {φ : L.BoundedFormula ℕ n}
    (h : φ.IsQF) : (g.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ => exact .of_isAtomic (.equal _ _)
    | rel r ts => exact .of_isAtomic (.rel _ _)
  | imp _ _ h₁ h₂ => exact .imp h₁ h₂

/-- models of the combination -/
lemma comb_model {T₁ T₂ : Thy} {M : Type} (st : (T₁.comb T₂).sig.lang.Structure M) :
    M ⊨ (T₁.comb T₂).ax ↔
      @Theory.Model _ M ((inlHom T₁.sig T₂.sig).reduct M) T₁.ax ∧
      @Theory.Model _ M ((inrHom T₁.sig T₂.sig).reduct M) T₂.ax := by
  letI s1 := (inlHom T₁.sig T₂.sig).reduct M
  letI s2 := (inrHom T₁.sig T₂.sig).reduct M
  haveI : (inlHom T₁.sig T₂.sig).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  haveI : (inrHom T₁.sig T₂.sig).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  unfold Thy.comb
  refine Theory.model_union_iff.trans ?_
  exact and_congr (LHom.onTheory_model _ _) (LHom.onTheory_model _ _)

lemma sat_swap {T₁ T₂ : Thy} (φ : (T₁.comb T₂).sig.lang.Formula ℕ)
    (h : (T₂.comb T₁).Sat ((swHom T₁.sig T₂.sig).onFormula φ)) : (T₁.comb T₂).Sat φ := by
  obtain ⟨M, hM, st, hT, v, hv⟩ := h
  letI s1 := (swHom T₁.sig T₂.sig).reduct M
  haveI : (swHom T₁.sig T₂.sig).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  refine ⟨M, hM, s1, ?_, v, ?_⟩
  · rw [comb_model] at hT ⊢
    have e1 : (inlHom T₁.sig T₂.sig).reduct M = (inrHom T₂.sig T₁.sig).reduct M := by
      rw [← swHom_inl]; rfl
    have e2 : (inrHom T₁.sig T₂.sig).reduct M = (inlHom T₂.sig T₁.sig).reduct M := by
      rw [← swHom_inr]; rfl
    rw [e1, e2]
    exact ⟨hT.2, hT.1⟩
  · exact (LHom.realize_onFormula _ φ).1 hv

lemma sat_swap_iff {T₁ T₂ : Thy} (φ : (T₁.comb T₂).sig.lang.Formula ℕ) :
    (T₂.comb T₁).Sat ((swHom T₁.sig T₂.sig).onFormula φ) ↔ (T₁.comb T₂).Sat φ := by
  refine ⟨sat_swap φ, fun h => ?_⟩
  refine sat_swap (T₁ := T₂) (T₂ := T₁) _ ?_
  have : (swHom T₂.sig T₁.sig).onFormula ((swHom T₁.sig T₂.sig).onFormula φ) = φ := by
    have h1 := LHom.comp_onBoundedFormula (α := ℕ) (n := 0)
      (swHom T₂.sig T₁.sig) (swHom T₁.sig T₂.sig)
    have h2 := congrFun h1 φ
    rw [swHom_comp, LHom.id_onBoundedFormula] at h2
    exact h2.symm
  rwa [this]

lemma comb_symm {T₁ T₂ : Thy} (h : T₂.comb T₁ ∈ Dec) : T₁.comb T₂ ∈ Dec := by
  obtain ⟨f, hf, H⟩ := h
  refine ⟨fun c => f (recF c), hf.comp recF_primrec.to_comp, fun φ hφ => ?_⟩
  obtain ⟨b, hb, hb'⟩ := H ((swHom T₁.sig T₂.sig).onFormula φ) (onBF_isQF _ hφ)
  refine ⟨b, ?_, hb'.trans (sat_swap_iff φ)⟩
  have := recF_code (S₁ := T₁.sig) (S₂ := T₂.sig) hφ
  change f (recF (formCode φ)) = _
  rw [this]; exact hb

/-! ### The lattice -/

lemma G_anti {X Y : Set Thy} (h : X ⊆ Y) : G Y ⊆ G X := fun _ hT => ⟨hT.1, fun T' h' => hT.2 T' (h h')⟩

lemma sub_GG {X : Set Thy} (h : X ⊆ Dec) : X ⊆ G (G X) :=
  fun T hT => ⟨h hT, fun _ hT' => comb_symm (hT'.2 T hT)⟩

lemma G_sub (X : Set Thy) : G X ⊆ Dec := fun _ h => h.1

lemma GGG {X : Set Thy} (h : X ⊆ Dec) : G (G (G X)) = G X :=
  Set.Subset.antisymm (G_anti (sub_GG h)) (sub_GG (G_sub X))

/-- `𝒞`, the set of closed sets of decidable theories: `X ⊆ 𝔗` with `G (G X) = X`. -/
def C : Type := {X : Set Thy // X ⊆ Dec ∧ G (G X) = X}

/-- `𝒞` is ordered by inclusion; the meet is the intersection and the join is the closure
`G (G (X ∪ Y))` of the union. -/
instance : Lattice C where
  le X Y := X.1 ⊆ Y.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := Set.Subset.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := Subtype.ext (Set.Subset.antisymm h₁ h₂)
  sup X Y := ⟨G (G (X.1 ∪ Y.1)), G_sub _, GGG (G_sub _)⟩
  inf X Y := ⟨X.1 ∩ Y.1, fun _ h => X.2.1 h.1, Set.Subset.antisymm
    (Set.subset_inter
      ((G_anti (G_anti Set.inter_subset_left)).trans X.2.2.subset)
      ((G_anti (G_anti Set.inter_subset_right)).trans Y.2.2.subset))
    (sub_GG fun _ h => X.2.1 h.1)⟩
  le_sup_left X Y := Set.subset_union_left.trans (sub_GG (Set.union_subset X.2.1 Y.2.1))
  le_sup_right X Y := Set.subset_union_right.trans (sub_GG (Set.union_subset X.2.1 Y.2.1))
  sup_le _ _ Z h₁ h₂ := (G_anti (G_anti (Set.union_subset h₁ h₂))).trans Z.2.2.subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂

/-- The question of Przybocki, Toledo and Zohar, "Characterizing Sets of Theories That Can Be
Disjointly Combined" (arXiv:2511.17374), Section 6.1, read as an assertion: the lattice `𝒞` of
closed sets of decidable theories is distributive. -/
def Statement : Prop := ∀ X Y Z : C, X ⊓ (Y ⊔ Z) = (X ⊓ Y) ⊔ (X ⊓ Z)
