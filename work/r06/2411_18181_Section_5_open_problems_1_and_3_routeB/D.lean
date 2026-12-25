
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
