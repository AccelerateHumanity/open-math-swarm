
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
