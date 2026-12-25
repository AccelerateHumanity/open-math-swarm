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

/-! ### Deciding satisfiability over signatures with nullary predicates only -/

/-- value of the variable `x` in the valuation number `w` with values below `n` -/
def dig (w n x : ℕ) : ℕ := w / n ^ x % n

/-- one step of the evaluation of a formula code -/
def evStep (p : (ℕ × ℕ) × List ℕ) (l : List Bool) : Bool :=
  let c := l.length
  if c % 5 = 1 then decide (dig p.1.1 p.1.2 ((c / 5).unpair.1 / 3) = dig p.1.1 p.1.2 ((c / 5).unpair.2 / 3))
  else if c % 5 = 2 then decide ((c / 5).unpair.1.unpair.2 ∈ p.2)
  else if c % 5 = 3 then !(l.getD (c / 5).unpair.1 false) || l.getD (c / 5).unpair.2 false
  else false

def ev (p : (ℕ × ℕ) × List ℕ) (c : ℕ) : Bool :=
  evStep p ((List.range c).attach.map fun a => ev p a.1)
termination_by c
decreasing_by exact List.mem_range.1 a.2

lemma ev_eq (p : (ℕ × ℕ) × List ℕ) (c : ℕ) : ev p c = evStep p ((List.range c).map (ev p)) := by
  rw [ev]; congr 1; simp

lemma getD_tableB (g : ℕ → Bool) {a c : ℕ} (h : a < c) :
    ((List.range c).map g).getD a false = g a := by
  simp [List.getD, h]

section prim
open Primrec

lemma pow_primrec : Primrec₂ (fun n x : ℕ => n ^ x) := by
  have : Primrec₂ (fun n x : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ r => r * n) x) :=
    nat_rec (f := fun _ : ℕ => 1) (g := fun n (q : ℕ × ℕ) => q.2 * n) (.const 1)
      (nat_mul.comp (snd.comp snd) fst)
  refine this.of_eq fun n x => ?_
  induction x with
  | zero => rfl
  | succ x ih => rw [pow_succ, ← ih]

lemma dig_primrec {α : Type} [Primcodable α] {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => dig (f a) (g a) (h a) :=
  nat_mod.comp (nat_div.comp hf (pow_primrec.comp hg hh)) hg

lemma mem_primrec : PrimrecRel (fun (k : ℕ) (l : List ℕ) => k ∈ l) := by
  have h : PrimrecRel fun (l : List ℕ) (k : ℕ) => ∃ a ∈ l, a = k :=
    PrimrecRel.exists_mem_list (R := fun a k => a = k) Primrec.eq
  exact (h.comp snd fst).of_eq (by simp)

lemma evStep_primrec : Primrec₂ evStep := by
  have hc : Primrec fun q : ((ℕ × ℕ) × List ℕ) × List Bool => q.2.length := list_length.comp snd
  have hd := (pD 5).comp hc
  have hm := (pM 5).comp hc
  have hw : Primrec fun q : ((ℕ × ℕ) × List ℕ) × List Bool => q.1.1.1 :=
    fst.comp (fst.comp fst)
  have hn : Primrec fun q : ((ℕ × ℕ) × List ℕ) × List Bool => q.1.1.2 :=
    snd.comp (fst.comp fst)
  refine Primrec.ite (Primrec.eq.comp hm (.const 1)) ?_
    (Primrec.ite (Primrec.eq.comp hm (.const 2)) ?_
      (Primrec.ite (Primrec.eq.comp hm (.const 3)) ?_ (.const false)))
  · exact (Primrec.eq.comp (dig_primrec hw hn ((pD 3).comp (pU1.comp hd)))
      (dig_primrec hw hn ((pD 3).comp (pU2.comp hd)))).decide
  · exact (mem_primrec.comp (pU2.comp (pU1.comp hd)) (snd.comp fst)).decide
  · exact Primrec.or.comp (Primrec.not.comp ((list_getD false).comp snd (pU1.comp hd)))
      ((list_getD false).comp snd (pU2.comp hd))

lemma ev_primrec : Primrec₂ ev :=
  nat_strong_rec _ (g := fun p l => some (evStep p l)) (option_some.comp evStep_primrec)
    (fun _ n => by rw [← ev_eq])

end prim

/-- a signature with nullary predicates only -/
def Signature.Nullary (S : Signature) : Prop :=
  (∀ n, S.funcs n = ∅) ∧ ∀ n, 0 < n → S.preds n = ∅

/-- the nullary predicates true in a structure agree with the list `s`, for symbols up to `N` -/
def Agree {S : Signature} {M : Type} (st : S.lang.Structure M) (s : List ℕ) (N : ℕ) : Prop :=
  ∀ (r : S.lang.Relations 0) (xs : Fin 0 → M), prSym r ≤ N →
    (st.RelMap r xs ↔ prSym r ∈ s)

lemma ev_correct {S : Signature} (hS : S.Nullary) {M : Type} (st : S.lang.Structure M)
    {s : List ℕ} {N w n : ℕ} (hs : Agree st s N) (v : ℕ → M)
    (hv : ∀ x ≤ N, ∀ y ≤ N, v x = v y ↔ dig w n x = dig w n y) (φ : S.lang.Formula ℕ)
    (hφ : φ.IsQF) (hN : formCode φ ≤ N) :
    φ.Realize v ↔ ev ((w, n), s) (formCode φ) = true := by
  have key : ∀ (φ : S.lang.BoundedFormula ℕ 0) (xs : Fin 0 → M), φ.IsQF → formCode φ ≤ N →
      (φ.Realize v xs ↔ ev ((w, n), s) (formCode φ) = true) := by
    intro φ xs hφ hN
    induction hφ with
    | falsum =>
      rw [ev_eq]; simp [evStep, formCode, BoundedFormula.Realize]
    | of_isAtomic h =>
      cases h with
      | equal t₁ t₂ =>
        have var : ∀ t : S.lang.Term (ℕ ⊕ Fin 0), ∃ x, t = Term.var (Sum.inl x) := by
          intro t
          cases t with
          | var x => rcases x with x | x
                     · exact ⟨x, rfl⟩
                     · exact x.elim0
          | @func l f ts =>
            have h1 := f.2
            exact absurd h1 (by rw [hS.1]; exact Set.notMem_empty _)
        obtain ⟨x, rfl⟩ := var t₁
        obtain ⟨y, rfl⟩ := var t₂
        change formCode (BoundedFormula.equal _ _) ≤ N at hN
        change (v x = v y) ↔ ev ((w, n), s) (5 * Nat.pair (3 * x) (3 * y) + 1) = true
        simp only [formCode, termCode] at hN
        have h3 := Nat.left_le_pair (3 * x) (3 * y)
        have h4 := Nat.right_le_pair (3 * x) (3 * y)
        rw [ev_eq]
        simp only [evStep, List.length_map, List.length_range]
        rw [if_pos (by omega),
          show (5 * Nat.pair (3 * x) (3 * y) + 1) / 5 = Nat.pair (3 * x) (3 * y) by omega]
        simp only [Nat.unpair_pair, decide_eq_true_eq]
        rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
        exact hv x (by omega) y (by omega)
      | @rel l r ts =>
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · change formCode (BoundedFormula.rel _ _) ≤ N at hN
          simp only [formCode] at hN
          change st.RelMap r _ ↔ ev ((w, n), s) (5 * Nat.pair (Nat.pair 0 (prSym r))
            (Encodable.encode (List.ofFn fun i => termCode (ts i))) + 2) = true
          set e := (Encodable.encode (List.ofFn fun i => termCode (ts i)))
          have h3 := Nat.left_le_pair (Nat.pair 0 (prSym r)) e
          have h4 := Nat.right_le_pair 0 (prSym r)
          rw [ev_eq]
          simp only [evStep, List.length_map, List.length_range]
          rw [if_neg (by omega), if_pos (by omega),
            show (5 * Nat.pair (Nat.pair 0 (prSym r)) e + 2) / 5 = Nat.pair (Nat.pair 0 (prSym r)) e
              by omega]
          simp only [Nat.unpair_pair, decide_eq_true_eq]
          exact hs r _ (by omega)
        · have h1 := r.2
          exact absurd h1 (by rw [hS.2 l hl]; exact Set.notMem_empty _)
    | @imp φ ψ _ _ ih₁ ih₂ =>
      simp only [formCode] at hN
      change (φ.Realize v xs → ψ.Realize v xs) ↔
        ev ((w, n), s) (5 * Nat.pair (formCode φ) (formCode ψ) + 3) = true
      have h3 := Nat.left_le_pair (formCode φ) (formCode ψ)
      have h4 := Nat.right_le_pair (formCode φ) (formCode ψ)
      rw [ih₁ (by omega), ih₂ (by omega), ev_eq]
      simp only [evStep, List.length_map, List.length_range]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show (5 * Nat.pair (formCode φ) (formCode ψ) + 3) / 5 = Nat.pair (formCode φ) (formCode ψ)
          by omega]
      simp only [Nat.unpair_pair]
      rw [getD_tableB _ (by omega), getD_tableB _ (by omega)]
      cases ev ((w, n), s) (formCode φ) <;> simp
  exact key φ _ hφ hN

lemma exists_dig (n : ℕ) (hn : 0 < n) (g : ℕ → ℕ) (hg : ∀ x, g x < n) :
    ∀ m, ∃ w < n ^ m, ∀ x < m, dig w n x = g x
  | 0 => ⟨0, by simp, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | m + 1 => by
    obtain ⟨w, hw, h⟩ := exists_dig n hn g hg m
    have hp : 0 < n ^ m := Nat.pow_pos hn
    refine ⟨w + n ^ m * g m, ?_, fun x hx => ?_⟩
    · have := hg m
      calc w + n ^ m * g m < n ^ m * 1 + n ^ m * g m := by omega
        _ = n ^ m * (g m + 1) := by ring
        _ ≤ n ^ m * n := Nat.mul_le_mul_left _ this
        _ = n ^ (m + 1) := (pow_succ _ _).symm
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
      · rw [← h x hx]
        unfold dig
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hx
        have : n ^ (x + d + 1) * g (x + d + 1) = n ^ x * (n * (n ^ d * g (x + d + 1))) := by ring
        rw [this, Nat.add_mul_div_left _ _ (Nat.pow_pos hn), Nat.add_mul_mod_self_left]
      · unfold dig
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hw, Nat.zero_add,
          Nat.mod_eq_of_lt (hg _)]

/-- A theory over a signature with nullary predicates only is decidable as soon as its models are
described by a computable table. -/
lemma decL (T : Thy) (hS : T.sig.Nullary) (st : ℕ → ℕ → List ℕ) (sz : ℕ → ℕ → ℕ → ℕ)
    (hst : Primrec₂ st) (hsz : Primrec fun p : ℕ × ℕ × ℕ => sz p.1 p.2.1 p.2.2)
    (sound : ∀ c i j, i < c + 2 → j < c + 2 → 0 < sz c i j →
      ∃ (M : Type) (str : T.sig.lang.Structure M), M ⊨ T.ax ∧ Agree str (st i j) c ∧
        ∃ e : Fin (sz c i j) → M, Function.Injective e)
    (complete : ∀ (M : Type) (_ : Nonempty M) (str : T.sig.lang.Structure M), M ⊨ T.ax → ∀ c,
      ∃ i < c + 2, ∃ j < c + 2, 0 < sz c i j ∧ Agree str (st i j) c ∧
        ((∃ e : M → Fin (sz c i j), Function.Injective e) ∨ c + 1 ≤ sz c i j)) :
    T.IsDecidable := by
  classical
  let P : ℕ → Prop := fun c => ∃ i < c + 2, ∃ j < c + 2, ∃ w < sz c i j ^ (c + 1),
    0 < sz c i j ∧ ev ((w, sz c i j), st i j) c = true
  have hP : PrimrecPred P := by
    open Primrec in
    have e1 : PrimrecRel fun (w : ℕ) (q : ℕ × ℕ × ℕ) =>
        0 < sz q.1 q.2.1 q.2.2 ∧ ev ((w, sz q.1 q.2.1 q.2.2), st q.2.1 q.2.2) q.1 = true := by
      have a : Primrec fun p : ℕ × ℕ × ℕ × ℕ => sz p.2.1 p.2.2.1 p.2.2.2 := hsz.comp snd
      refine PrimrecPred.and (nat_lt.comp (.const 0) a) (Primrec.eq.comp (ev_primrec.comp
        (pair (pair fst a) (hst.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))
        (fst.comp snd)) (.const true))
    have e2 : PrimrecRel fun (j : ℕ) (q : ℕ × ℕ) => ∃ w < sz q.1 q.2 j ^ (q.1 + 1),
        0 < sz q.1 q.2 j ∧ ev ((w, sz q.1 q.2 j), st q.2 j) q.1 = true := by
      have a : Primrec fun p : ℕ × ℕ × ℕ => (p.2.1, p.2.2, p.1) :=
        pair (fst.comp snd) (pair (snd.comp snd) fst)
      exact (e1.exists_lt).comp (pow_primrec.comp (hsz.comp a) (succ.comp (fst.comp snd))) a
    have e3 : PrimrecRel fun (i : ℕ) (c : ℕ) => ∃ j < c + 2, ∃ w < sz c i j ^ (c + 1),
        0 < sz c i j ∧ ev ((w, sz c i j), st i j) c = true :=
      (e2.exists_lt).comp (succ.comp (succ.comp snd)) (pair snd fst)
    exact (e3.exists_lt).comp (succ.comp succ) Primrec.id
  refine ⟨fun c => Part.some (decide (P c)), ?_, fun φ hφ => ⟨_, rfl, ?_⟩⟩
  · exact hP.decide.to_comp.partrec
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi, j, hj, w, _, h0, hev⟩
    obtain ⟨M, str, hM, hag, e, he⟩ := sound _ i j hi hj h0
    have hd : ∀ x, dig w (sz (formCode φ) i j) x < sz (formCode φ) i j :=
      fun x => Nat.mod_lt _ h0
    refine ⟨M, ⟨e ⟨0, h0⟩⟩, str, hM, fun x => e ⟨_, hd x⟩, ?_⟩
    refine (ev_correct hS str hag _ ?_ φ hφ le_rfl).2 hev
    intro x _ y _
    rw [he.eq_iff, Fin.mk.injEq]
  · rintro ⟨M, hne, str, hM, v, hv⟩
    obtain ⟨i, hi, j, hj, h0, hag, hsize⟩ := complete M hne str hM (formCode φ)
    set c := formCode φ with hc
    have : ∃ g : ℕ → ℕ, (∀ x, g x < sz c i j) ∧ ∀ x ≤ c, ∀ y ≤ c, v x = v y ↔ g x = g y := by
      rcases hsize with ⟨e, he⟩ | hle
      · exact ⟨fun x => e (v x), fun x => (e (v x)).2, fun x _ y _ => by
          rw [Fin.val_inj, he.eq_iff]⟩
      · have ex : ∀ x, ∃ y, v y = v (min x c) := fun x => ⟨_, rfl⟩
        refine ⟨fun x => Nat.find (ex x), fun x => ?_, fun x hx y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
        · have := Nat.find_min' (ex x) rfl
          have := min_le_right x c
          omega
        · have : v (min x c) = v (min y c) := by rwa [min_eq_left hx, min_eq_left hy]
          simp only [this]
        · have h1 := Nat.find_spec (ex x)
          have h2 := Nat.find_spec (ex y)
          simp only at h
          rw [h, h2, min_eq_left hx, min_eq_left hy] at h1
          exact h1.symm
    obtain ⟨g, hg, hvg⟩ := this
    obtain ⟨w, hw, hwd⟩ := exists_dig _ h0 g hg (c + 1)
    refine ⟨i, hi, j, hj, w, hw, h0, ?_⟩
    refine (ev_correct hS str hag v ?_ φ hφ le_rfl).1 hv
    intro x hx y hy
    rw [hwd x (by omega), hwd y (by omega), hvg x hx y hy]

/-! ### The theories -/

/-- the signature with nullary predicates `P_0, P_1, ...` -/
def sigP : Signature := ⟨fun _ => ∅, fun n => {_k | n = 0}⟩

/-- the predicate `P_j` -/
def pr (j : ℕ) : sigP.lang.Relations 0 := ⟨j, rfl⟩

/-- the atomic sentence `P_j` -/
def PP (j : ℕ) : sigP.lang.Sentence := (pr j).formula Fin.elim0

/-- The theory `P_j → |M| ∈ X j`, `P_j → ¬ P_k` for `j ≠ k`. -/
def fam (X : ℕ → Set ℕ∞) : Thy where
  sig := sigP
  ax := {σ | ∃ j k, j ≠ k ∧ σ = (PP j).imp (PP k).not} ∪
    {σ | ∃ (j n : ℕ), (n : ℕ∞) ∉ X j ∧
      σ = (PP j).imp (Sentence.cardGe _ n ⊓ (Sentence.cardGe _ (n + 1)).not).not} ∪
    {σ | ∃ j, ⊤ ∉ X j ∧ σ = (PP j).imp (Sentence.cardGe _ (2 * j + 3)).not}

/-- the sets of cardinalities used below -/
def Good (X : ℕ → Set ℕ∞) : Prop := ∀ j, ⊤ ∈ X j ∨ ∀ n ∈ X j, n ≤ ((2 * j + 2 : ℕ) : ℕ∞)

/-- truth of `P_j` -/
def Tr {M : Type} (st : sigP.lang.Structure M) (j : ℕ) : Prop := st.RelMap (pr j) Fin.elim0

lemma natCast_le_mk {M : Type} (n : ℕ) : (n : Cardinal) ≤ Cardinal.mk M ↔ (n : ℕ∞) ≤ ENat.card M := by
  rw [ENat.card, Cardinal.natCast_le_toENat_iff]

lemma realize_PP {M : Type} (st : sigP.lang.Structure M) (j : ℕ) : M ⊨ PP j ↔ Tr st j := by
  unfold PP Sentence.Realize Tr
  rw [Formula.realize_rel]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

lemma fam_model {X : ℕ → Set ℕ∞} (hX : Good X) {M : Type} (st : sigP.lang.Structure M) :
    @Theory.Model sigP.lang M st (fam X).ax ↔
      (∀ j k, Tr st j → Tr st k → j = k) ∧ ∀ j, Tr st j → ENat.card M ∈ X j := by
  have hn : ∀ n : ℕ, M ⊨ Sentence.cardGe sigP.lang n ↔ (n : ℕ∞) ≤ ENat.card M := fun n => by
    rw [Sentence.realize_cardGe, natCast_le_mk]
  have himp : ∀ σ τ : sigP.lang.Sentence, M ⊨ σ.imp τ ↔ (M ⊨ σ → M ⊨ τ) :=
    fun σ τ => Formula.realize_imp
  have hnot : ∀ σ : sigP.lang.Sentence, M ⊨ σ.not ↔ ¬ M ⊨ σ := fun σ => Formula.realize_not
  have hand : ∀ σ τ : sigP.lang.Sentence, M ⊨ σ ⊓ τ ↔ (M ⊨ σ ∧ M ⊨ τ) :=
    fun σ τ => Formula.realize_inf
  rw [Theory.model_iff]
  constructor
  · intro h
    constructor
    · intro j k hj hk
      by_contra hjk
      have := h _ (Or.inl (Or.inl ⟨j, k, hjk, rfl⟩))
      rw [himp, hnot, realize_PP, realize_PP] at this
      exact this hj hk
    · intro j hj
      by_cases htop : ENat.card M = ⊤
      · by_contra hcon
        rw [htop] at hcon
        have := h _ (Or.inr ⟨j, hcon, rfl⟩)
        rw [himp, hnot, realize_PP, hn, htop] at this
        exact this hj le_top
      · obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.1 htop
        by_contra hcon
        rw [← hn'] at hcon
        have := h _ (Or.inl (Or.inr ⟨j, n, hcon, rfl⟩))
        rw [himp, hnot, hand, hnot, realize_PP, hn, hn, ← hn'] at this
        refine this hj ⟨le_rfl, ?_⟩
        rw [Nat.cast_le]; omega
  · rintro ⟨h1, h2⟩ σ ((⟨j, k, hjk, rfl⟩ | ⟨j, n, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · rw [himp, hnot, realize_PP, realize_PP]
      exact fun a b => hjk (h1 j k a b)
    · rw [himp, hnot, hand, hnot, realize_PP, hn, hn]
      rintro a ⟨b, c⟩
      apply hj
      have := h2 j a
      convert this using 1
      refine le_antisymm b ?_
      by_contra hlt
      apply c
      push Not at hlt
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hlt
    · rw [himp, hnot, realize_PP, hn]
      intro a b
      rcases hX j with h | h
      · exact hj h
      · have := b.trans (h _ (h2 j a))
        rw [Nat.cast_le] at this
        omega

end Swarm
