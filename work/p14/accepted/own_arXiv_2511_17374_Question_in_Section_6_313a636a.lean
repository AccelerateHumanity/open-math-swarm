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

/-! ### Sanity check: the Goedel numbering is injective -/

lemma termCode_inj {S : Signature} {n : ℕ} :
    ∀ t s : S.lang.Term (ℕ ⊕ Fin n), termCode t = termCode s → t = s := by
  intro t
  induction t with
  | var x =>
    intro s h
    rcases x with x | x <;> rcases s with (y | y) | ⟨f, ts⟩ <;> simp only [termCode] at h
    · obtain rfl : x = y := by omega
      rfl
    · omega
    · omega
    · omega
    · obtain rfl : x = y := Fin.ext (by omega)
      rfl
    · omega
  | @func l f ts ih =>
    intro s h
    rcases s with (y | y) | @⟨m, g, us⟩ <;> simp only [termCode] at h
    · omega
    · omega
    · have h' := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
      rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h'
      obtain ⟨⟨rfl, hf⟩, h2⟩ := h'
      obtain rfl : f = g := Subtype.ext hf
      have h3 := List.ofFn_injective (Encodable.encode_injective h2)
      congr 1
      funext i
      exact ih i _ (congrFun h3 i)

/-- Distinct formulas have distinct Goedel numbers, so an algorithm that receives `formCode φ`
receives exactly the formula `φ`. -/
theorem formCode_injective {S : Signature} {n : ℕ} :
    Function.Injective (formCode : S.lang.BoundedFormula ℕ n → ℕ) := by
  intro φ
  induction φ with
  | falsum => intro ψ h; cases ψ <;> simp only [formCode] at h <;> first | rfl | omega
  | equal t₁ t₂ =>
    intro ψ h
    cases ψ <;> simp only [formCode] at h <;> try omega
    have h' := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    rw [Nat.pair_eq_pair] at h'
    rw [termCode_inj _ _ h'.1, termCode_inj _ _ h'.2]
  | rel r ts =>
    intro ψ h
    cases ψ <;> simp only [formCode] at h <;> try omega
    have h' := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h'
    obtain ⟨⟨rfl, hf⟩, h2⟩ := h'
    have hf := Subtype.ext hf
    subst hf
    have h3 := List.ofFn_injective (Encodable.encode_injective h2)
    congr 1
    funext i
    exact termCode_inj _ _ (congrFun h3 i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp only [formCode] at h <;> try omega
    have h' := Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)
    rw [Nat.pair_eq_pair] at h'
    rw [ih₁ h'.1, ih₂ h'.2]
  | all φ ih =>
    intro ψ h
    cases ψ <;> simp only [formCode] at h <;> try omega
    exact congrArg _ (ih (Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel h)))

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

lemma ex_lt {β : Type} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) :
    PrimrecRel fun (n : ℕ) (y : β) => ∃ x < n, R x y :=
  (hR.exists_mem_list.comp (list_range.comp fst) snd).of_eq (by simp)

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
            exact absurd h1 (Set.eq_empty_iff_forall_notMem.1 (hS.1 l) _)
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
          exact absurd h1 (Set.eq_empty_iff_forall_notMem.1 (hS.2 l hl) _)
    | @imp φ ψ _ _ ih₁ ih₂ =>
      simp only [formCode] at hN
      change (φ.Realize v xs → ψ.Realize v xs) ↔
        ev ((w, n), s) (5 * Nat.pair (formCode φ) (formCode ψ) + 3) = true
      have h3 := Nat.left_le_pair (formCode φ) (formCode ψ)
      have h4 := Nat.right_le_pair (formCode φ) (formCode ψ)
      rw [ih₁ (by omega), ih₂ (by omega), ev_eq _ (5 * _ + 3)]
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
      have h0 : PrimrecRel fun (m : ℕ) (q : ℕ × ℕ × ℕ) => ∃ w < m,
          0 < sz q.1 q.2.1 q.2.2 ∧ ev ((w, sz q.1 q.2.1 q.2.2), st q.2.1 q.2.2) q.1 = true :=
        ex_lt e1
      have h := h0.comp (f := fun p : ℕ × ℕ × ℕ => sz p.2.1 p.2.2 p.1 ^ (p.2.1 + 1))
        (g := fun p : ℕ × ℕ × ℕ => (p.2.1, p.2.2, p.1))
        (pow_primrec.comp (hsz.comp a) (succ.comp (fst.comp snd))) a
      exact h
    have e3 : PrimrecRel fun (i : ℕ) (c : ℕ) => ∃ j < c + 2, ∃ w < sz c i j ^ (c + 1),
        0 < sz c i j ∧ ev ((w, sz c i j), st i j) c = true := by
      have h0 : PrimrecRel fun (m : ℕ) (q : ℕ × ℕ) => ∃ j < m, ∃ w < sz q.1 q.2 j ^ (q.1 + 1),
          0 < sz q.1 q.2 j ∧ ev ((w, sz q.1 q.2 j), st q.2 j) q.1 = true :=
        ex_lt e2
      have h := h0.comp (f := fun p : ℕ × ℕ => p.2 + 2)
        (g := fun p : ℕ × ℕ => (p.2, p.1)) (succ.comp (succ.comp snd)) (pair snd fst)
      exact h
    have h0 : PrimrecRel fun (m : ℕ) (c : ℕ) => ∃ i < m, ∃ j < c + 2, ∃ w < sz c i j ^ (c + 1),
        0 < sz c i j ∧ ev ((w, sz c i j), st i j) c = true :=
      ex_lt e3
    have h := h0.comp (f := fun c : ℕ => c + 2)
      (g := fun c : ℕ => c) (succ.comp succ) Primrec.id
    exact h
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
          change Nat.find (ex x) < _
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
abbrev fam (X : ℕ → Set ℕ∞) : Thy where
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
  rw [ENat.card, ← Cardinal.enat_gc.le_iff_le, Cardinal.ofENat_nat]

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

/-! ### Models of combinations with a theory `fam X` -/

/-- truth of `P_j` of the left component -/
def TL {S : Signature} {M : Type} (st : (sigP.sum S).lang.Structure M) (j : ℕ) : Prop :=
  Tr ((inlHom sigP S).reduct M) j

/-- truth of `P_j` of the right component -/
def TR {S : Signature} {M : Type} (st : (S.sum sigP).lang.Structure M) (j : ℕ) : Prop :=
  Tr ((inrHom S sigP).reduct M) j

lemma model_right {T : Thy} {X : ℕ → Set ℕ∞} (hX : Good X) {M : Type}
    (st : (T.sig.sum sigP).lang.Structure M) :
    @Theory.Model (T.sig.sum sigP).lang M st (T.comb (fam X)).ax ↔
      @Theory.Model _ M ((inlHom T.sig sigP).reduct M) T.ax ∧
      (∀ j k, TR st j → TR st k → j = k) ∧ ∀ j, TR st j → ENat.card M ∈ X j := by
  exact (comb_model (T₁ := T) (T₂ := fam X) st).trans (and_congr Iff.rfl (fam_model hX _))

lemma inj_of_card {M : Type} {n : ℕ} (h : ENat.card M ≤ n) :
    ∃ e : M → Fin n, Function.Injective e := by
  have h1 : Cardinal.mk M ≤ n := Cardinal.toENat_le_natCast.1 h
  rw [← Cardinal.mk_fin n] at h1
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 h1
  exact ⟨e, e.injective⟩

/-- the structure over a signature of nullary predicates in which exactly the predicates in `s`
hold -/
def mkS (S : Signature) (hS : S.Nullary) (s : Set ℕ) (M : Type) : S.lang.Structure M where
  funMap := fun {_} f _ => absurd f.2 (Set.eq_empty_iff_forall_notMem.1 (hS.1 _) _)
  RelMap := fun r _ => prSym r ∈ s

lemma sigP_nullary : sigP.Nullary :=
  ⟨fun _ => rfl, fun n hn => Set.eq_empty_iff_forall_notMem.2 fun _ h => by
    have : n = 0 := h
    omega⟩

lemma sum_nullary : (sigP.sum sigP).Nullary := by
  refine ⟨fun n => Set.eq_empty_iff_forall_notMem.2 ?_,
    fun n hn => Set.eq_empty_iff_forall_notMem.2 ?_⟩
  · rintro m (⟨k, hk, _⟩ | ⟨k, hk, _⟩) <;> exact hk
  · rintro m (⟨k, hk, _⟩ | ⟨k, hk, _⟩) <;>
    · have : n = 0 := hk
      omega

lemma pick (t : ℕ → Prop) (ht : ∀ j k, t j → t k → j = k) (c : ℕ) :
    ∃ i < c + 2, (i ≤ c → t i) ∧ ∀ k ≤ c, t k ↔ k = i := by
  by_cases h : ∃ i ≤ c, t i
  · obtain ⟨i, hi, h⟩ := h
    exact ⟨i, by omega, fun _ => h, fun k _ => ⟨fun hk => ht _ _ hk h, fun hk => hk ▸ h⟩⟩
  · refine ⟨c + 1, by omega, fun h => by omega, fun k hk => ⟨fun h' => (h ⟨k, hk, h'⟩).elim, ?_⟩⟩
    omega

lemma agree_sum {M : Type} (st : (sigP.sum sigP).lang.Structure M) {c i j : ℕ}
    (hi : ∀ k ≤ c, TL st k ↔ k = i) (hj : ∀ k ≤ c, TR st k ↔ k = j) :
    Agree st [2 * i, 2 * j + 1] c := by
  rintro ⟨m, hm⟩ xs hc
  have hc' : m ≤ c := hc
  rw [Subsingleton.elim xs Fin.elim0]
  change _ ↔ m ∈ _
  rcases hm with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · refine (hi k (by omega)).trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · refine (hj k (by omega)).trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

lemma st_primrec : Primrec₂ (fun i j : ℕ => [2 * i, 2 * j + 1]) :=
  Primrec.list_cons.comp ((pMulAdd 2 0).comp Primrec.fst)
    (Primrec.list_cons.comp ((pMulAdd 2 1).comp Primrec.snd) (Primrec.const []))

lemma exists_card (n : ℕ∞) (m : ℕ) (hm : 0 < m) (h : n = m ∨ n = ⊤) :
    ∃ M : Type, Nonempty M ∧ ENat.card M = n ∧ ∃ e : Fin m → M, Function.Injective e := by
  rcases h with rfl | rfl
  · exact ⟨Fin m, ⟨⟨0, hm⟩⟩, by simp, id, Function.injective_id⟩
  · exact ⟨ℕ, ⟨0⟩, by simp, Fin.val, Fin.val_injective⟩

lemma dec_pair (X Y : ℕ → Set ℕ∞) (hX : Good X) (hY : Good Y) (sz : ℕ → ℕ → ℕ → ℕ)
    (hsz : Primrec fun p : ℕ × ℕ × ℕ => sz p.1 p.2.1 p.2.2)
    (h1 : ∀ c i j, 0 < sz c i j → i < c + 2 → j < c + 2 →
      ∃ n : ℕ∞, (n = sz c i j ∨ n = ⊤) ∧ (i ≤ c → n ∈ X i) ∧ (j ≤ c → n ∈ Y j))
    (h2 : ∀ c i j, i < c + 2 → j < c + 2 → ∀ n : ℕ∞, (i ≤ c → n ∈ X i) → (j ≤ c → n ∈ Y j) →
      0 < sz c i j ∧ (n ≤ sz c i j ∨ c + 1 ≤ sz c i j)) :
    (fam X).comb (fam Y) ∈ Dec := by
  refine decL _ sum_nullary (fun i j => [2 * i, 2 * j + 1]) sz st_primrec hsz ?_ ?_
  · intro c i j hi hj h0
    obtain ⟨n, hn, hnX, hnY⟩ := h1 c i j h0 hi hj
    obtain ⟨M, _, hc, e, he⟩ := exists_card n _ h0 hn
    let s : Set ℕ := {m | (i ≤ c ∧ m = 2 * i) ∨ (j ≤ c ∧ m = 2 * j + 1)}
    let str := mkS _ sum_nullary s M
    have tl : ∀ k, TL str k ↔ (i ≤ c ∧ 2 * k = 2 * i) ∨ (j ≤ c ∧ 2 * k = 2 * j + 1) := fun k => Iff.rfl
    have tr : ∀ k, TR str k ↔ (i ≤ c ∧ 2 * k + 1 = 2 * i) ∨ (j ≤ c ∧ 2 * k + 1 = 2 * j + 1) :=
      fun k => Iff.rfl
    refine ⟨M, str, ?_, agree_sum str ?_ ?_, e, he⟩
    · refine (model_right (T := fam X) hY str).2 ⟨(fam_model hX _).2 ⟨?_, ?_⟩, ?_, ?_⟩
      · intro a b ha hb
        have ha := (tl a).1 ha
        have hb := (tl b).1 hb
        omega
      · intro a ha
        have ha := (tl a).1 ha
        obtain rfl : a = i := by omega
        rw [hc]; exact hnX (by omega)
      · intro a b ha hb
        rw [tr] at ha hb; omega
      · intro a ha
        rw [tr] at ha
        obtain rfl : a = j := by omega
        rw [hc]; exact hnY (by omega)
    · intro k hk; rw [tl]; omega
    · intro k hk; rw [tr]; omega
  · intro M _ str hM c
    obtain ⟨hL, hR1, hR2⟩ := (model_right (T := fam X) hY str).1 hM
    obtain ⟨hL1, hL2⟩ := (fam_model hX _).1 hL
    obtain ⟨i, hi, hi1, hi2⟩ := pick (TL str) hL1 c
    obtain ⟨j, hj, hj1, hj2⟩ := pick (TR str) hR1 c
    obtain ⟨h0, h⟩ := h2 c i j hi hj (ENat.card M) (fun h => hL2 _ (hi1 h)) (fun h => hR2 _ (hj1 h))
    exact ⟨i, hi, j, hj, h0, agree_sum str hi2 hj2, h.imp inj_of_card id⟩

lemma dec_single (X : ℕ → Set ℕ∞) (hX : Good X) (sz : ℕ → ℕ → ℕ)
    (hsz : Primrec₂ sz)
    (h1 : ∀ c i, i < c + 2 → ∃ n : ℕ∞, (n = sz c i ∨ n = ⊤) ∧ (i ≤ c → n ∈ X i))
    (h2 : ∀ c i, i < c + 2 → ∀ n : ℕ∞, (i ≤ c → n ∈ X i) →
      0 < sz c i ∧ (n ≤ sz c i ∨ c + 1 ≤ sz c i)) :
    fam X ∈ Dec := by
  refine decL _ sigP_nullary (fun i _ => [i]) (fun c i _ => sz c i)
    (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
    (hsz.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) ?_ ?_
  · intro c i j hi hj h0
    obtain ⟨n, hn, hnX⟩ := h1 c i hi
    obtain ⟨M, _, hc, e, he⟩ := exists_card n _ h0 hn
    let str := mkS _ sigP_nullary {m | i ≤ c ∧ m = i} M
    have tl : ∀ k, Tr str k ↔ (i ≤ c ∧ k = i) := fun k => Iff.rfl
    refine ⟨M, str, (fam_model hX str).2 ⟨?_, ?_⟩, ?_, e, he⟩
    · intro a b ha hb
      rw [tl] at ha hb; omega
    · intro a ha
      rw [tl] at ha
      obtain ⟨h, rfl⟩ := ha
      rw [hc]; exact hnX h
    · rintro r xs hr
      change (i ≤ c ∧ prSym r = i) ↔ _
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  · intro M _ str hM c
    obtain ⟨hL1, hL2⟩ := (fam_model hX str).1 hM
    obtain ⟨i, hi, hi1, hi2⟩ := pick (Tr str) hL1 c
    obtain ⟨h0, h⟩ := h2 c i hi (ENat.card M) (fun h => hL2 _ (hi1 h))
    refine ⟨i, hi, 0, by omega, h0, ?_, h.imp inj_of_card id⟩
    rintro ⟨m, hm⟩ xs hc
    have hc' : m ≤ c := hc
    rw [Subsingleton.elim xs Fin.elim0]
    change _ ↔ m ∈ _
    refine (hi2 m hc').trans ?_
    simp

/-- `P_i` forces cardinality `2i+2`, or `2i+1` when `i ∈ A` -/
def XA (A : Set ℕ) (i : ℕ) : Set ℕ∞ :=
  {n | n = ((2 * i + 2 : ℕ) : ℕ∞) ∨ (n = ((2 * i + 1 : ℕ) : ℕ∞) ∧ i ∈ A)}

/-- `P_j` forces an infinite model, or cardinality `2j+1` when `j ∈ B` -/
def XR (B : Set ℕ) (j : ℕ) : Set ℕ∞ :=
  {n | n = ⊤ ∨ (n = ((2 * j + 1 : ℕ) : ℕ∞) ∧ j ∈ B)}

/-- `P_j` forces cardinality `2j+1` -/
def XE (j : ℕ) : Set ℕ∞ := {n | n = ((2 * j + 1 : ℕ) : ℕ∞)}

lemma goodA (A : Set ℕ) : Good (XA A) := fun j => Or.inr <| by
  rintro n (rfl | ⟨rfl, _⟩)
  · exact le_rfl
  · rw [Nat.cast_le]; omega

lemma goodR (B : Set ℕ) : Good (XR B) := fun j => Or.inl (Or.inl rfl)

lemma goodE : Good XE := fun j => Or.inr <| by
  rintro n rfl
  rw [Nat.cast_le]; omega

section inst
open Primrec

lemma pIf (f g : ℕ × ℕ × ℕ → ℕ) (k : ℕ × ℕ × ℕ → ℕ) (hk : Primrec k) (hf : Primrec f)
    (hg : Primrec g) : Primrec fun p : ℕ × ℕ × ℕ => if k p = p.1 + 1 then f p else g p :=
  Primrec.ite (Primrec.eq.comp hk (succ.comp fst)) hf hg

lemma decA (A : Set ℕ) : fam (XA A) ∈ Dec := by
  refine dec_single _ (goodA A) (fun c i => if i = c + 1 then c + 1 else 2 * i + 2) ?_ ?_ ?_
  · exact Primrec.ite (Primrec.eq.comp snd (succ.comp fst)) (succ.comp fst) ((pMulAdd 2 2).comp snd)
  · intro c i hi
    refine ⟨_, Or.inl rfl, fun h => Or.inl ?_⟩
    rw [if_neg (by omega)]
  · intro c i hi n hn
    by_cases h : i = c + 1
    · simp [h]
    · rw [if_neg h]
      refine ⟨by omega, Or.inl ?_⟩
      rcases hn (by omega) with rfl | ⟨rfl, _⟩
      · exact le_rfl
      · rw [Nat.cast_le]; omega

lemma decE : fam XE ∈ Dec := by
  refine dec_single _ goodE (fun c i => if i = c + 1 then c + 1 else 2 * i + 1) ?_ ?_ ?_
  · exact Primrec.ite (Primrec.eq.comp snd (succ.comp fst)) (succ.comp fst) ((pMulAdd 2 1).comp snd)
  · intro c i hi
    refine ⟨_, Or.inl rfl, fun h => ?_⟩
    rw [if_neg (by omega)]; rfl
  · intro c i hi n hn
    by_cases h : i = c + 1
    · simp [h]
    · rw [if_neg h]
      refine ⟨by omega, Or.inl ?_⟩
      rw [show n = _ from hn (by omega)]

lemma decR (B : Set ℕ) : fam (XR B) ∈ Dec := by
  refine dec_single _ (goodR B) (fun c _ => c + 1) (succ.comp fst) ?_ ?_
  · intro c i hi
    exact ⟨⊤, Or.inr rfl, fun _ => Or.inl rfl⟩
  · intro c i hi n hn
    exact ⟨by omega, Or.inr le_rfl⟩

lemma decAE : (fam (XA Set.univ)).comb (fam XE) ∈ Dec := by
  refine dec_pair _ _ (goodA _) goodE (fun c i j => if i = c + 1 then (if j = c + 1 then c + 1 else
    2 * j + 1) else if j = c + 1 then 2 * i + 2 else if i = j then 2 * i + 1 else 0) ?_ ?_ ?_
  · refine pIf _ _ (fun p => p.2.1) (fst.comp snd)
      (pIf _ _ (fun p => p.2.2) (snd.comp snd) (succ.comp fst) ((pMulAdd 2 1).comp (snd.comp snd)))
      (pIf _ _ (fun p => p.2.2) (snd.comp snd) ((pMulAdd 2 2).comp (fst.comp snd)) ?_)
    exact Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp snd))
      ((pMulAdd 2 1).comp (fst.comp snd)) (.const 0)
  · intro c i j h0 hi hj
    refine ⟨_, Or.inl rfl, fun h => ?_, fun h => ?_⟩
    · rw [if_neg (by omega)] at h0 ⊢
      by_cases hj' : j = c + 1
      · rw [if_pos hj']; exact Or.inl rfl
      · rw [if_neg hj'] at h0 ⊢
        by_cases hij : i = j
        · rw [if_pos hij]; exact Or.inr ⟨rfl, trivial⟩
        · rw [if_neg hij] at h0; omega
    · by_cases hi' : i = c + 1
      · rw [if_pos hi', if_neg (by omega)]; rfl
      · rw [if_neg hi', if_neg (by omega)] at h0 ⊢
        by_cases hij : i = j
        · rw [if_pos hij, hij]; rfl
        · rw [if_neg hij] at h0; omega
  · intro c i j hi hj n hX hY
    by_cases hi' : i = c + 1
    · rw [if_pos hi']
      by_cases hj' : j = c + 1
      · rw [if_pos hj']; exact ⟨by omega, Or.inr le_rfl⟩
      · rw [if_neg hj']
        exact ⟨by omega, Or.inl (le_of_eq (hY (by omega)))⟩
    · rw [if_neg hi']
      have hX := hX (by omega)
      by_cases hj' : j = c + 1
      · rw [if_pos hj']
        refine ⟨by omega, Or.inl ?_⟩
        rcases hX with rfl | ⟨rfl, _⟩
        · exact le_rfl
        · rw [Nat.cast_le]; omega
      · rw [if_neg hj']
        have hY : n = _ := hY (by omega)
        subst hY
        have : i = j := by
          rcases hX with h | ⟨h, _⟩ <;> (rw [Nat.cast_inj] at h; omega)
        subst this
        rw [if_pos rfl]
        exact ⟨by omega, Or.inl le_rfl⟩

lemma decAR {A B : Set ℕ} (hAB : ∀ i ∈ A, i ∉ B) : (fam (XA A)).comb (fam (XR B)) ∈ Dec := by
  refine dec_pair _ _ (goodA _) (goodR _) (fun c i j => if i = c + 1 then c + 1
    else if j = c + 1 then 2 * i + 2 else 0) ?_ ?_ ?_
  · exact pIf _ _ (fun p => p.2.1) (fst.comp snd) (succ.comp fst)
      (pIf _ _ (fun p => p.2.2) (snd.comp snd) ((pMulAdd 2 2).comp (fst.comp snd)) (.const 0))
  · intro c i j h0 hi hj
    by_cases hi' : i = c + 1
    · exact ⟨⊤, Or.inr rfl, fun h => by omega, fun _ => Or.inl rfl⟩
    · rw [if_neg hi'] at h0 ⊢
      by_cases hj' : j = c + 1
      · rw [if_pos hj']
        exact ⟨_, Or.inl rfl, fun _ => Or.inl rfl, fun h => by omega⟩
      · rw [if_neg hj'] at h0; omega
  · intro c i j hi hj n hX hY
    by_cases hi' : i = c + 1
    · rw [if_pos hi']; exact ⟨by omega, Or.inr le_rfl⟩
    · rw [if_neg hi']
      have hX := hX (by omega)
      by_cases hj' : j = c + 1
      · rw [if_pos hj']
        refine ⟨by omega, Or.inl ?_⟩
        rcases hX with rfl | ⟨rfl, _⟩
        · exact le_rfl
        · rw [Nat.cast_le]; omega
      · exfalso
        rcases hY (by omega) with rfl | ⟨rfl, hB⟩
        · rcases hX with h | ⟨h, _⟩ <;> exact ENat.top_ne_coe _ h
        · rcases hX with h | ⟨h, hA⟩
          · rw [Nat.cast_inj] at h; omega
          · rw [Nat.cast_inj] at h
            obtain rfl : i = j := by omega
            exact hAB _ hA hB

end inst

/-! ### The three reductions -/

/-- If `R` is combinable with `T_A` and with `T_{Aᶜ}` then it is combinable with `T`. -/
lemma main_d (R : Thy) (A : Set ℕ) (h1 : R.comb (fam (XA A)) ∈ Dec)
    (h2 : R.comb (fam (XA Aᶜ)) ∈ Dec) : R.comb (fam (XA Set.univ)) ∈ Dec := by
  obtain ⟨f, hf, F⟩ := h1
  obtain ⟨g, hg, Gg⟩ := h2
  refine ⟨fun c => (f c).bind fun a => (g c).map fun b => a || b, ?_, fun φ hφ => ?_⟩
  · refine hf.bind ?_
    exact Partrec.map (hg.comp Computable.fst)
      (Primrec.or.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨a, ha, ha'⟩ := F φ hφ
  obtain ⟨b, hb, hb'⟩ := Gg φ hφ
  refine ⟨a || b, by simp only [ha, hb, Part.bind_some, Part.map_some], ?_⟩
  rw [Bool.or_eq_true, ha', hb']
  constructor
  · rintro (⟨M, hM, st, h, hv⟩ | ⟨M, hM, st, h, hv⟩)
    all_goals
      refine ⟨M, hM, st, ?_, hv⟩
      obtain ⟨m1, m2, m3⟩ := (model_right (goodA _) st).1 h
      exact (model_right (goodA _) st).2 ⟨m1, m2, fun j hj => (m3 j hj).imp id
        fun h => ⟨h.1, trivial⟩⟩
  · rintro ⟨M, hM, st, h, hv⟩
    obtain ⟨m1, m2, m3⟩ := (model_right (goodA _) st).1 h
    by_cases hj : ∃ j, TR st j ∧ j ∉ A
    · obtain ⟨j, hj, hA⟩ := hj
      refine Or.inr ⟨M, hM, st, (model_right (goodA _) st).2 ⟨m1, m2, fun k hk => ?_⟩, hv⟩
      obtain rfl := m2 _ _ hj hk
      exact (m3 _ hj).imp id fun h => ⟨h.1, hA⟩
    · push Not at hj
      refine Or.inl ⟨M, hM, st, (model_right (goodA _) st).2 ⟨m1, m2, fun k hk => ?_⟩, hv⟩
      exact (m3 _ hk).imp id fun h => ⟨h.1, hj k hk⟩

/-- the nullary predicate with symbol `m` as a formula -/
def atom {S : Signature} (m : ℕ) (h : m ∈ S.preds 0) : S.lang.Formula ℕ :=
  BoundedFormula.rel (n := 0) (l := 0) (show S.lang.Relations 0 from ⟨m, h⟩) Fin.elim0

/-- code of an atom -/
def atomC (m : ℕ) : ℕ := 5 * Nat.pair (Nat.pair 0 m) 0 + 2

/-- code of a conjunction -/
def andC (a b : ℕ) : ℕ := 5 * Nat.pair (5 * Nat.pair a (5 * Nat.pair b 0 + 3) + 3) 0 + 3

/-- conjunction -/
def conj {S : Signature} (φ ψ : S.lang.Formula ℕ) : S.lang.Formula ℕ :=
  BoundedFormula.imp (BoundedFormula.imp φ (BoundedFormula.imp ψ .falsum)) .falsum

lemma code_atom {S : Signature} (m : ℕ) (h : m ∈ S.preds 0) : formCode (atom m h) = atomC m := by
  simp [atom, atomC, formCode, prSym]

lemma code_conj {S : Signature} (φ ψ : S.lang.Formula ℕ) :
    formCode (conj φ ψ) = andC (formCode φ) (formCode ψ) := rfl

lemma realize_conj {S : Signature} {M : Type} (st : S.lang.Structure M) (φ ψ : S.lang.Formula ℕ)
    (v : ℕ → M) : (conj φ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := by
  change ((φ.Realize v → ψ.Realize v → False) → False) ↔ _
  tauto

lemma qf_atom {S : Signature} (m : ℕ) (h : m ∈ S.preds 0) : (atom m h).IsQF :=
  .of_isAtomic (.rel _ _)

lemma qf_conj {S : Signature} {φ ψ : S.lang.Formula ℕ} (h1 : φ.IsQF) (h2 : ψ.IsQF) :
    (conj φ ψ).IsQF := .imp (.imp h1 (.imp h2 .falsum)) .falsum

lemma realize_atom {S : Signature} {M : Type} (st : S.lang.Structure M) (m : ℕ)
    (h : m ∈ S.preds 0) (v : ℕ → M) :
    (atom m h).Realize v ↔ st.RelMap (show S.lang.Relations 0 from ⟨m, h⟩) Fin.elim0 := by
  unfold atom
  refine iff_of_eq (congrArg (st.RelMap _) (Subsingleton.elim _ _))

lemma oddMem (S : Signature) (j : ℕ) : 2 * j + 1 ∈ (S.sum sigP).preds 0 := Or.inr ⟨j, rfl, rfl⟩
lemma evenMem (S : Signature) (j : ℕ) : 2 * j ∈ (sigP.sum S).preds 0 := Or.inl ⟨j, rfl, rfl⟩

lemma realize_odd {S : Signature} {M : Type} (st : (S.sum sigP).lang.Structure M) (j : ℕ)
    (v : ℕ → M) : (atom _ (oddMem S j)).Realize v ↔ TR st j := realize_atom st _ _ v

lemma realize_even {S : Signature} {M : Type} (st : (sigP.sum S).lang.Structure M) (j : ℕ)
    (v : ℕ → M) : (atom _ (evenMem S j)).Realize v ↔ TL st j := realize_atom st _ _ v

/-- switch off all predicates of the right component -/
def offS {S : Signature} {M : Type} (st : (S.sum sigP).lang.Structure M) :
    (S.sum sigP).lang.Structure M where
  funMap := st.funMap
  RelMap := fun r xs => st.RelMap r xs ∧ prSym r % 2 = 0

lemma off_term {S : Signature} {M : Type} (st : (S.sum sigP).lang.Structure M) {α : Type}
    (v : α → M) (t : (S.sum sigP).lang.Term α) :
    @Term.realize _ M (offS st) _ v t = @Term.realize _ M st _ v t := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change st.funMap f _ = st.funMap f _
    congr 1
    funext i
    exact ih i

lemma off_realize {S : Signature} {M : Type} (st : (S.sum sigP).lang.Structure M) {N : ℕ}
    (hoff : ∀ j, 2 * j + 1 ≤ N → ¬ TR st j) (φ : (S.sum sigP).lang.Formula ℕ) (hφ : φ.IsQF)
    (hN : formCode φ ≤ N) (v : ℕ → M) :
    @Formula.Realize _ M (offS st) _ φ v ↔ @Formula.Realize _ M st _ φ v := by
  have key : ∀ (φ : (S.sum sigP).lang.BoundedFormula ℕ 0) (xs : Fin 0 → M), φ.IsQF →
      formCode φ ≤ N → (@BoundedFormula.Realize _ M (offS st) _ _ φ v xs ↔
        @BoundedFormula.Realize _ M st _ _ φ v xs) := by
    intro φ xs hφ hN
    induction hφ with
    | falsum => rfl
    | of_isAtomic h =>
      cases h with
      | equal t₁ t₂ =>
        change @Term.realize _ M (offS st) _ _ t₁ = @Term.realize _ M (offS st) _ _ t₂ ↔
          @Term.realize _ M st _ _ t₁ = @Term.realize _ M st _ _ t₂
        rw [off_term, off_term]
      | @rel l r ts =>
        change (st.RelMap r (fun i => @Term.realize _ M (offS st) _ _ (ts i)) ∧ prSym r % 2 = 0) ↔
          st.RelMap r (fun i => @Term.realize _ M st _ _ (ts i))
        simp only [off_term]
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        change formCode (BoundedFormula.rel _ _) ≤ N at hN
        simp only [formCode] at hN
        have h3 := Nat.left_le_pair (Nat.pair l (prSym r))
          (Encodable.encode (List.ofFn fun i => termCode (ts i)))
        have h4 := Nat.right_le_pair l (prSym r)
        obtain ⟨m, hm⟩ := r
        rcases hm with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
        · change 2 * k % 2 = 0
          omega
        · exfalso
          obtain rfl : l = 0 := hk
          have h5 : 2 * k + 1 ≤ N := by
            change 2 * k + 1 ≤ _ at h4
            omega
          refine hoff k h5 ?_
          rw [Subsingleton.elim (fun i => _) Fin.elim0] at h
          exact h
    | @imp φ ψ _ _ ih₁ ih₂ =>
      simp only [formCode] at hN
      have h3 := Nat.left_le_pair (formCode φ) (formCode ψ)
      have h4 := Nat.right_le_pair (formCode φ) (formCode ψ)
      exact imp_congr (ih₁ (by omega)) (ih₂ (by omega))
  exact key φ _ hφ hN

lemma off_left {S : Signature} {M : Type} (st : (S.sum sigP).lang.Structure M) :
    @LHom.reduct _ _ (inlHom S sigP) M (offS st) = @LHom.reduct _ _ (inlHom S sigP) M st := by
  refine Structure.ext rfl ?_
  funext n r xs
  refine propext ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change 2 * r.1 % 2 = 0
  omega

lemma off_sat {T : Thy} {X Y : ℕ → Set ℕ∞} (hX : Good X) (hY : Good Y)
    (φ : (T.sig.sum sigP).lang.Formula ℕ) (hφ : φ.IsQF) {M : Type} (hM : Nonempty M)
    (st : (T.sig.sum sigP).lang.Structure M)
    (h : @Theory.Model (T.sig.sum sigP).lang M st (T.comb (fam X)).ax)
    (hoff : ∀ j, 2 * j + 1 ≤ formCode φ → ¬ TR st j) (v : ℕ → M)
    (hv : @Formula.Realize _ M st _ φ v) : (T.comb (fam Y)).Sat φ := by
  have h' := ((model_right hX st).1 h).1
  have no : ∀ j, ¬ TR (offS st) j := fun j hj => by
    have : (2 * j + 1) % 2 = 0 := hj.2
    omega
  refine ⟨M, hM, offS st, (model_right hY (offS st)).2
    ⟨?_, fun j _ hj => (no j hj).elim, fun j hj => (no j hj).elim⟩, v,
    (off_realize st hoff φ hφ le_rfl v).2 hv⟩
  rw [off_left]; exact h'

lemma sat_R (T : Thy) (A : Set ℕ) (φ : (T.sig.sum sigP).lang.Formula ℕ) (hφ : φ.IsQF) :
    (T.comb (fam (XR A))).Sat φ ↔ (T.comb (fam (XR ∅))).Sat φ ∨
      ∃ j < formCode φ, (T.comb (fam XE)).Sat (conj φ (atom _ (oddMem T.sig j))) ∧
        ¬ (T.comb (fam (XR Aᶜ))).Sat (conj φ (atom _ (oddMem T.sig j))) := by
  constructor
  · intro hs
    by_cases h0 : (T.comb (fam (XR ∅))).Sat φ
    · exact Or.inl h0
    refine Or.inr ?_
    obtain ⟨M, hM, st, h, v, hv⟩ := hs
    by_cases hoff : ∀ j, 2 * j + 1 ≤ formCode φ → ¬ TR st j
    · exact (h0 (off_sat (goodR _) (goodR _) φ hφ hM st h hoff v hv)).elim
    push Not at hoff
    obtain ⟨j, hj, htr⟩ := hoff
    obtain ⟨m1, m2, m3⟩ := (model_right (goodR _) st).1 h
    refine ⟨j, by omega, ?_, ?_⟩
    · rcases m3 j htr with ht | ⟨hc, hA⟩
      · refine (h0 ⟨M, hM, st, (model_right (goodR _) st).2 ⟨m1, m2, fun k hk => ?_⟩, v, hv⟩).elim
        exact Or.inl ht
      · refine ⟨M, hM, st, (model_right goodE st).2 ⟨m1, m2, fun k hk => ?_⟩, v,
          (realize_conj st _ _ v).2 ⟨hv, (realize_odd st j v).2 htr⟩⟩
        obtain rfl := m2 _ _ htr hk
        exact hc
    · have hA : j ∈ A := by
        rcases m3 j htr with ht | ⟨hc, hA⟩
        · refine (h0 ⟨M, hM, st, (model_right (goodR _) st).2 ⟨m1, m2, fun k hk => ?_⟩, v, hv⟩).elim
          exact Or.inl ht
        · exact hA
      rintro ⟨M', hM', st', h', v', hv'⟩
      obtain ⟨n1, n2, n3⟩ := (model_right (goodR _) st').1 h'
      obtain ⟨hv1, hv2⟩ := (realize_conj st' _ _ v').1 hv'
      have hj' := (realize_odd st' j v').1 hv2
      rcases n3 j hj' with ht | ⟨_, hA'⟩
      · exact h0 ⟨M', hM', st', (model_right (goodR _) st').2 ⟨n1, n2, fun k hk => Or.inl ht⟩,
          v', hv1⟩
      · exact hA' hA
  · rintro (⟨M, hM, st, h, hv⟩ | ⟨j, _, ⟨M, hM, st, h, v, hv⟩, hn⟩)
    · obtain ⟨m1, m2, m3⟩ := (model_right (goodR _) st).1 h
      exact ⟨M, hM, st, (model_right (goodR _) st).2 ⟨m1, m2, fun k hk => (m3 k hk).imp id
        fun h => h.2.elim⟩, hv⟩
    · obtain ⟨m1, m2, m3⟩ := (model_right goodE st).1 h
      obtain ⟨hv1, hv2⟩ := (realize_conj st _ _ v).1 hv
      have htr := (realize_odd st j v).1 hv2
      by_cases hA : j ∈ A
      · refine ⟨M, hM, st, (model_right (goodR _) st).2 ⟨m1, m2, fun k hk => ?_⟩, v, hv1⟩
        obtain rfl := m2 _ _ htr hk
        exact Or.inr ⟨m3 _ htr, hA⟩
      · refine (hn ⟨M, hM, st, (model_right (goodR _) st).2 ⟨m1, m2, fun k hk => ?_⟩, v, hv⟩).elim
        obtain rfl := m2 _ _ htr hk
        exact Or.inr ⟨m3 _ htr, hA⟩

lemma pPair0 {a b : ℕ} {f : ℕ × ℕ → ℕ} (hf : Primrec f) :
    Primrec fun p => 5 * Nat.pair (f p) a + b :=
  (pMulAdd 5 b).comp (Primrec₂.natPair.comp hf (.const a))

lemma atomC_primrec : Primrec atomC :=
  (pMulAdd 5 2).comp (Primrec₂.natPair.comp (Primrec₂.natPair.comp (.const 0) .id) (.const 0))

lemma andC_primrec : Primrec₂ andC :=
  pPair0 ((pMulAdd 5 3).comp (Primrec₂.natPair.comp .fst (pPair0 .snd)))

/-- bounded search over a partial recursive test -/
lemma search {g : ℕ × ℕ →. Bool} (hg : Partrec g) {f : ℕ →. Bool} (hf : Partrec f) :
    ∃ F : ℕ →. Bool, Partrec F ∧ ∀ c (b0 : Bool) (b : ℕ → Bool), f c = Part.some b0 →
      (∀ j, g (c, j) = Part.some (b j)) →
      ∃ r : Bool, F c = Part.some r ∧ (r = true ↔ b0 = true ∨ ∃ j < c, b j = true) := by
  let H : ℕ → ℕ → Part Bool := fun c m => Nat.rec (motive := fun _ => Part Bool) (f c)
    (fun j IH => IH.bind fun a => (g (c, j)).map fun b => a || b) m
  refine ⟨fun c => H c c, ?_, ?_⟩
  · refine Partrec.nat_rec (f := fun c : ℕ => c) (g := f)
      (h := fun c (q : ℕ × Bool) => (g (c, q.1)).map fun b => q.2 || b) Computable.id hf ?_
    refine Partrec.map (hg.comp (Computable.pair Computable.fst
      (Computable.fst.comp Computable.snd))) ?_
    exact Primrec.or.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
      Computable.snd
  · intro c b0 b h0 hb
    suffices ∀ m, ∃ r : Bool, H c m = Part.some r ∧ (r = true ↔ b0 = true ∨ ∃ j < m, b j = true) from
      this c
    intro m
    induction m with
    | zero => exact ⟨b0, h0, by simp⟩
    | succ m ih =>
      obtain ⟨r, hr, hr'⟩ := ih
      refine ⟨r || b m, ?_, ?_⟩
      · change (H c m).bind _ = _
        rw [hr, Part.bind_some, hb, Part.map_some]
      · rw [Bool.or_eq_true, hr', or_assoc]
        refine or_congr Iff.rfl ?_
        constructor
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, by omega, h⟩
          · exact ⟨m, by omega, h⟩
        · rintro ⟨j, hj, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact Or.inl ⟨j, hj, h⟩
          · exact Or.inr h

/-- A theory combinable with `E`, `R_∅` and `R_{Aᶜ}` is combinable with `R_A`. -/
lemma main_c (T : Thy) (A : Set ℕ) (h1 : T.comb (fam XE) ∈ Dec)
    (h2 : T.comb (fam (XR ∅)) ∈ Dec) (h3 : T.comb (fam (XR Aᶜ)) ∈ Dec) :
    T.comb (fam (XR A)) ∈ Dec := by
  obtain ⟨f, hf, hf'⟩ := h1
  obtain ⟨g, hg, hg'⟩ := h2
  obtain ⟨k, hk, hk'⟩ := h3
  have hcode : Computable fun p : ℕ × ℕ => andC p.1 (atomC (2 * p.2 + 1)) :=
    (andC_primrec.comp .fst (atomC_primrec.comp ((pMulAdd 2 1).comp .snd))).to_comp
  let t : ℕ × ℕ →. Bool := fun p => (f (andC p.1 (atomC (2 * p.2 + 1)))).bind fun a =>
    (k (andC p.1 (atomC (2 * p.2 + 1)))).map fun b => a && !b
  have ht : Partrec t := by
    refine (hf.comp hcode).bind (Partrec.map (hk.comp (hcode.comp Computable.fst)) ?_)
    exact Primrec.and.to_comp.comp (Computable.snd.comp Computable.fst)
      (Primrec.not.to_comp.comp Computable.snd)
  obtain ⟨F, hF, hF'⟩ := search ht hg
  refine ⟨F, hF, fun φ hφ => ?_⟩
  obtain ⟨b0, hb0, hb0'⟩ := hg' φ hφ
  have q : ∀ j, (conj φ (atom _ (oddMem T.sig j))).IsQF := fun j => qf_conj hφ (qf_atom _ _)
  have cd : ∀ j, formCode (conj φ (atom _ (oddMem T.sig j))) =
      andC (formCode φ) (atomC (2 * j + 1)) := fun j => by rw [code_conj, code_atom]
  choose x hx hx' using fun j => hf' _ (q j)
  choose y hy hy' using fun j => hk' _ (q j)
  obtain ⟨r, hr, hr'⟩ := hF' (formCode φ) b0 (fun j => x j && !(y j)) hb0 (fun j => by
    have a := hx j
    have b := hy j
    rw [cd] at a b
    simp only [t, a, b, Part.bind_some, Part.map_some])
  refine ⟨r, hr, hr'.trans ?_⟩
  refine Iff.trans ?_ (sat_R T A φ hφ).symm
  refine or_congr hb0' (exists_congr fun j => and_congr Iff.rfl ?_)
  rw [Bool.and_eq_true, Bool.not_eq_true', hx' j]
  refine and_congr Iff.rfl ?_
  rw [← hy' j, Bool.not_eq_true]

/-- `T` and `R_A` are combinable only if `A` is computable. -/
lemma main_e (A : Set ℕ) (h : (fam (XA Set.univ)).comb (fam (XR A)) ∈ Dec) :
    ComputablePred fun i => i ∈ A := by
  classical
  obtain ⟨f, hf, hf'⟩ := h
  have hcode : Computable fun i : ℕ => andC (atomC (2 * i)) (atomC (2 * i + 1)) :=
    (andC_primrec.comp (atomC_primrec.comp (pMulAdd 2 0)) (atomC_primrec.comp (pMulAdd 2 1))).to_comp
  refine ⟨fun _ => Classical.propDecidable _, ?_⟩
  refine Partrec.of_eq (hf.comp hcode) fun i => ?_
  obtain ⟨b, hb, hb'⟩ := hf' (conj (atom _ (evenMem sigP i)) (atom _ (oddMem sigP i)))
    (qf_conj (qf_atom _ _) (qf_atom _ _))
  rw [code_conj, code_atom, code_atom] at hb
  rw [hb]
  change Part.some b = Part.some (decide (i ∈ A))
  congr 1
  rw [Bool.eq_iff_iff, hb', decide_eq_true_iff]
  constructor
  · rintro ⟨M, hM, st, h, v, hv⟩
    obtain ⟨hL, hR1, hR2⟩ := (model_right (T := fam (XA Set.univ)) (goodR _) st).1 h
    obtain ⟨hL1, hL2⟩ := (fam_model (goodA _) _).1 hL
    obtain ⟨h1, h2⟩ := (realize_conj st _ _ v).1 hv
    have h1 := hL2 i ((realize_even st i v).1 h1)
    rcases hR2 i ((realize_odd st i v).1 h2) with h2 | h2
    · rw [h2] at h1
      rcases h1 with h | ⟨h, _⟩ <;> exact (ENat.top_ne_coe _ h).elim
    · exact h2.2
  · intro hA
    let str := mkS _ sum_nullary {m | m = 2 * i ∨ m = 2 * i + 1} (Fin (2 * i + 1))
    have tl : ∀ k, TL str k ↔ (2 * k = 2 * i ∨ 2 * k = 2 * i + 1) := fun k => Iff.rfl
    have tr : ∀ k, TR str k ↔ (2 * k + 1 = 2 * i ∨ 2 * k + 1 = 2 * i + 1) := fun k => Iff.rfl
    have hc : ENat.card (Fin (2 * i + 1)) = ((2 * i + 1 : ℕ) : ℕ∞) := by simp
    refine ⟨Fin (2 * i + 1), ⟨0⟩, str, ?_, fun _ => 0, ?_⟩
    · refine (model_right (T := fam (XA Set.univ)) (goodR _) str).2
        ⟨(fam_model (goodA _) _).2 ⟨?_, ?_⟩, ?_, ?_⟩
      · intro a b ha hb
        have ha := (tl a).1 ha
        have hb := (tl b).1 hb
        omega
      · intro a ha
        have ha := (tl a).1 ha
        obtain rfl : a = i := by omega
        rw [hc]; exact Or.inr ⟨rfl, trivial⟩
      · intro a b ha hb
        rw [tr] at ha hb; omega
      · intro a ha
        rw [tr] at ha
        obtain rfl : a = i := by omega
        rw [hc]; exact Or.inr ⟨rfl, hA⟩
    · refine (realize_conj str _ _ _).2 ⟨(realize_even str i _).2 ?_, (realize_odd str i _).2 ?_⟩
      · rw [tl]; omega
      · rw [tr]; omega

lemma exists_noncomputable : ∃ A : Set ℕ, ¬ ComputablePred fun i => i ∈ A := by
  refine ⟨{n | (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom}, fun h => ?_⟩
  refine ComputablePred.halting_problem 0 ?_
  classical
  obtain ⟨d, hd⟩ := h
  refine ⟨fun _ => Classical.propDecidable _, ?_⟩
  refine (hd.comp Computable.encode).of_eq fun c => decide_eq_decide.2 ?_
  change (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)) 0).Dom ↔ _
  rw [Denumerable.ofNat_encode]

/-- the closure of a single decidable theory, as an element of `𝒞` -/
def cl (T : Thy) : C := ⟨G (G {T}), G_sub _, GGG (G_sub _)⟩

lemma mem_cl {T : Thy} (h : T ∈ Dec) : T ∈ (cl T).1 :=
  sub_GG (Set.singleton_subset_iff.2 h) rfl

lemma mem_G1 {R T : Thy} (hR : R ∈ Dec) (h : R.comb T ∈ Dec) : R ∈ G {T} :=
  ⟨hR, fun _ h' => by rw [Set.mem_singleton_iff.1 h']; exact h⟩

/-- The lattice `𝒞` is not distributive. -/
theorem solution : ¬ Statement := by
  intro hdis
  obtain ⟨A, hA⟩ := exists_noncomputable
  have hdis := hdis (cl (fam (XA Set.univ))) (cl (fam (XA A))) (cl (fam (XA Aᶜ)))
  have hdis := congrArg Subtype.val hdis
  change (cl (fam (XA Set.univ))).1 ∩ G (G ((cl (fam (XA A))).1 ∪ (cl (fam (XA Aᶜ))).1)) =
    G (G ((cl (fam (XA Set.univ))).1 ∩ (cl (fam (XA A))).1 ∪
      (cl (fam (XA Set.univ))).1 ∩ (cl (fam (XA Aᶜ))).1)) at hdis
  have hmem : fam (XA Set.univ) ∈ (cl (fam (XA Set.univ))).1 ∩
      G (G ((cl (fam (XA A))).1 ∪ (cl (fam (XA Aᶜ))).1)) := by
    refine ⟨mem_cl (decA _), decA _, fun R hR => comb_symm ?_⟩
    exact main_d R A (hR.2 _ (Or.inl (mem_cl (decA _)))) (hR.2 _ (Or.inr (mem_cl (decA _))))
  rw [hdis] at hmem
  refine hA (main_e A (hmem.2 _ ⟨decR A, fun T' hT' => comb_symm ?_⟩))
  rcases hT' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine main_c T' A (h1.2 _ (mem_G1 decE (comb_symm decAE)))
      (h1.2 _ (mem_G1 (decR _) (comb_symm (decAR fun _ _ h => h))))
      (h2.2 _ (mem_G1 (decR _) (comb_symm (decAR fun _ h h' => h' h))))
  · exact h2.2 _ (mem_G1 (decR _) (comb_symm (decAR fun _ h h' => h h')))

end Swarm
