
section comb
variable {E : Type u} [Fintype E] [DecidableEq E] [Preorder E]

/-- natural-number form of the inequalities -/
def Adm (b : E → ℕ) : Prop := ∀ I : Finset E, IsLowerSet (I : Set E) → ∑ e ∈ I, b e ≤ #I

open Classical in
/-- lattice points as a finite set -/
noncomputable def PF (E : Type u) [Fintype E] [DecidableEq E] [Preorder E] : Finset (E → ℕ) :=
  {b ∈ Fintype.piFinset fun _ => range (Fintype.card E + 1) | Adm b}

lemma mem_PF (b : E → ℕ) : b ∈ PF E ↔ Adm b := by
  simp only [PF, mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset, mem_range]
  intro h e
  have h1 := h univ (by simpa using isLowerSet_univ)
  have h2 := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ e)
  rw [card_univ] at h1
  omega

/-- support -/
def supp (b : E → ℕ) : Finset E := {e | b e ≠ 0}

/-- symmetric condition on pairs -/
def POK (S A : Finset E) : Prop := ∀ I : Finset E, IsLowerSet (I : Set E) → #(I ∩ S) + #(I ∩ A) ≤ #I

lemma POK_symm (S A : Finset E) : POK S A ↔ POK A S := by
  unfold POK; simp only [add_comm]

open Classical in
/-- principal ideals of elements of `S` -/
noncomputable def nb (S : Finset E) (s : S) : Finset E := {e | e ≤ s}

lemma nb_lower (S : Finset E) (T : Finset S) : IsLowerSet ((T.biUnion (nb S) : Finset E) : Set E) := by
  intro a b hba ha
  simp only [nb, coe_biUnion, Set.mem_iUnion, mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
  obtain ⟨s, hs, h⟩ := ha
  exact ⟨s, hs, hba.trans h⟩

lemma nb_self (S : Finset E) (T : Finset S) : T.map (Function.Embedding.subtype _) ⊆ T.biUnion (nb S) := by
  intro e he
  simp only [mem_map] at he
  obtain ⟨s, hs, rfl⟩ := he
  exact mem_biUnion.2 ⟨s, hs, by simp [nb]⟩

/-- the elements of `S` in `I` -/
def sub (S I : Finset E) : Finset S := {s | (s : E) ∈ I}

lemma sub_map (S I : Finset E) : (sub S I).map (Function.Embedding.subtype _) = I ∩ S := by
  ext e; simp [sub, and_comm]

lemma sub_nb (S I : Finset E) (hI : IsLowerSet (I : Set E)) : (sub S I).biUnion (nb S) ⊆ I := by
  intro e he
  simp only [sub, nb, mem_biUnion, mem_filter, mem_univ, true_and] at he
  obtain ⟨s, hs, h⟩ := he
  exact hI h hs

lemma POK_iff (S A : Finset E) :
    (∀ T : Finset S, #T ≤ #(T.biUnion (nb S) ∩ (univ \ A))) ↔ POK S A := by
  have hsplit : ∀ J : Finset E, #(J ∩ A) + #(J ∩ (univ \ A)) = #J := by
    intro J
    rw [← card_union_of_disjoint, ← inter_union_distrib_left]
    · simp
    · exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
  constructor
  · intro h I hI
    have h1 := h (sub S I)
    have h2 := card_le_card (inter_subset_inter_right (u := univ \ A) (sub_nb S I hI))
    have h3 := hsplit I
    rw [← card_map (Function.Embedding.subtype _), sub_map] at h1
    omega
  · intro h T
    have h1 := h _ (nb_lower S T)
    have h2 := hsplit (T.biUnion (nb S))
    have h3 : T.map (Function.Embedding.subtype _) ⊆ T.biUnion (nb S) ∩ S := by
      refine subset_inter (nb_self S T) ?_
      intro e he
      obtain ⟨s, _, rfl⟩ := mem_map.1 he
      exact s.2
    have h4 := card_le_card h3
    rw [card_map] at h4
    omega

/-- `b = c + 1` on `S` -/
def ext1 (S : Finset E) (c : S → ℕ) : E → ℕ := fun e => if h : e ∈ S then c ⟨e, h⟩ + 1 else 0

lemma sum_ext1 (S I : Finset E) (c : S → ℕ) :
    ∑ e ∈ I, ext1 S c e = ∑ s ∈ sub S I, c s + #(sub S I) := by
  have h1 : ∑ e ∈ I, ext1 S c e = ∑ e ∈ I ∩ S, ext1 S c e := by
    refine (Finset.sum_subset inter_subset_left ?_).symm
    intro e he h
    have : e ∉ S := fun h' => h (mem_inter.2 ⟨he, h'⟩)
    simp [ext1, this]
  rw [h1, ← sub_map, sum_map, card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [ext1]

lemma CC_iff (S : Finset E) (c : S → ℕ) : c ∈ CC (nb S) ↔ Adm (ext1 S c) := by
  rw [mem_CC]
  constructor
  · intro h I hI
    rw [sum_ext1]
    exact (h _).trans (card_le_card (sub_nb S I hI))
  · intro h T
    have h1 := h _ (nb_lower S T)
    rw [sum_ext1] at h1
    have h2 : T ⊆ sub S (T.biUnion (nb S)) := by
      intro s hs
      simp only [sub, mem_filter, mem_univ, true_and]
      exact nb_self S T (mem_map_of_mem _ hs)
    have h3 := card_le_card h2
    have h4 : ∑ s ∈ T, c s ≤ ∑ s ∈ sub S (T.biUnion (nb S)), c s :=
      Finset.sum_le_sum_of_subset h2
    omega

lemma supp_ext1 (S : Finset E) (c : S → ℕ) : supp (ext1 S c) = S := by
  ext e; by_cases h : e ∈ S <;> simp [supp, ext1, h]

lemma sum_univ_ext1 (S : Finset E) (c : S → ℕ) : ∑ e, ext1 S c e = ∑ s, c s + #S := by
  rw [sum_ext1]
  have : sub S univ = univ := by ext; simp [sub]
  rw [this, card_univ, Fintype.card_coe]

open Classical in
lemma slice {F : Type*} [Field F] (S : Finset E) (v : F) (hv : 1 + v ≠ 0) :
    ∑ A : Finset E with POK S A, v ^ #A =
      ∑ b ∈ PF E with supp b = S, v ^ (∑ e, b e - #S) * (1 + v) ^ (Fintype.card E - ∑ e, b e) := by
  have h := key_eval (nb S) v hv
  simp only [POK_iff] at h
  convert h using 1
  symm
  refine Finset.sum_bij (fun c _ => ext1 S c) ?_ ?_ ?_ ?_
  · intro c hc
    exact mem_filter.2 ⟨(mem_PF _).2 ((CC_iff S c).1 hc), supp_ext1 S c⟩
  · intro c _ c' _ h
    ext s
    have := congrFun h s
    simpa [ext1] using this
  · intro b hb
    obtain ⟨hb1, rfl⟩ := mem_filter.1 hb
    have he : ext1 (supp b) (fun s => b s - 1) = b := by
      ext e
      by_cases h : b e = 0
      · simp [ext1, supp, h]
      · simp [ext1, supp, h]; omega
    refine ⟨fun s => b s - 1, ?_, he⟩
    rw [CC_iff, he]; exact (mem_PF b).1 hb1
  · intro c _
    rw [sum_univ_ext1, Fintype.card_coe]
    congr 2 <;> omega

open Classical in
/-- the symmetric two-variable sum -/
noncomputable def TT (E : Type u) [Fintype E] [DecidableEq E] [Preorder E] {F : Type*} [Field F] (p q : F) : F :=
  ∑ S : Finset E, ∑ A : Finset E, if POK S A then p ^ #S * q ^ #A else 0

lemma TT_symm {F : Type*} [Field F] (p q : F) : TT E p q = TT E q p := by
  unfold TT
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun A _ => ?_
  rw [mul_comm]
  exact if_congr (POK_symm A S) rfl rfl

lemma TT_eq {F : Type*} [Field F] (p v : F) (hv : 1 + v ≠ 0) :
    TT E p v = ∑ b ∈ PF E, p ^ #(supp b) * (v ^ (∑ e, b e - #(supp b)) * (1 + v) ^ (Fintype.card E - ∑ e, b e)) := by
  classical
  rw [← Finset.sum_fiberwise (PF E) supp]
  unfold TT
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum, slice S v hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(mem_filter.1 hb).2]

lemma supp_le (b : E → ℕ) : #(supp b) ≤ ∑ e, b e := by
  rw [card_eq_sum_ones]
  refine (Finset.sum_le_sum (g := b) ?_).trans (Finset.sum_le_sum_of_subset (subset_univ _))
  intro e he
  have : b e ≠ 0 := by simpa [supp] using he
  omega

/-- the transmuted triangle in closed form -/
noncomputable def QQ (E : Type u) [Fintype E] [DecidableEq E] [Preorder E] {F : Type*} [CommRing F] (x y : F) : F :=
  ∑ b ∈ PF E, (1 - y) ^ (∑ e, b e - #(supp b)) * (y * (x - 1)) ^ #(supp b)

theorem QQ_dual {F : Type*} [Field F] (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y) ^ Fintype.card E * QQ E (1 / x) (1 / y) = QQ E y x := by
  have h1 : (x * y) ^ Fintype.card E * QQ E (1 / x) (1 / y) = x ^ Fintype.card E * TT E ((1 - x) / x) (y - 1) := by
    rw [TT_eq _ _ (by simpa using hy)]
    unfold QQ
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb := (mem_PF b).1 hb univ (by simpa using isLowerSet_univ)
    rw [card_univ] at hb
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (supp_le b)
    have e1 : 1 - 1 / y = (y - 1) / y := by field_simp
    have e2 : 1 / y * (1 / x - 1) = ((1 - x) / x) / y := by field_simp
    have e3 : 1 + (y - 1) = y := by ring
    rw [hk, Nat.add_sub_cancel_left, hm, Nat.add_sub_cancel_left, e1, e2, e3, div_pow _ y, div_pow _ y, mul_pow,
      pow_add y, pow_add y]
    field_simp
  have h2 : QQ E y x = x ^ Fintype.card E * TT E (y - 1) ((1 - x) / x) := by
    have e3 : 1 + (1 - x) / x = 1 / x := by field_simp; ring
    rw [TT_eq _ _ (by rw [e3]; exact one_div_ne_zero hx)]
    unfold QQ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb := (mem_PF b).1 hb univ (by simpa using isLowerSet_univ)
    rw [card_univ] at hb
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (supp_le b)
    rw [e3, hk, Nat.add_sub_cancel_left, hm, Nat.add_sub_cancel_left, div_pow, div_pow, one_pow, mul_pow,
      pow_add x, pow_add x]
    field_simp
  rw [h1, h2, TT_symm]

end comb

section poset
variable {E : Type} [Fintype E] [Preorder E]

lemma mem_poly_iff [DecidableEq E] (a : E → ℤ) :
    (fun e => (a e : ℝ)) ∈ preorderPolytope E ↔ (∀ e, 0 ≤ a e) ∧ Adm (fun e => (a e).toNat) := by
  classical
  unfold preorderPolytope Adm
  simp only [Set.mem_ofPred_eq, Int.cast_nonneg_iff]
  refine and_congr_right fun h0 => ?_
  have hc : ∀ I : Finset E, ((∑ e ∈ I, (a e).toNat : ℕ) : ℝ) = ∑ e ∈ I, (a e : ℝ) := by
    intro I
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    exact_mod_cast Int.toNat_of_nonneg (h0 e)
  constructor
  · intro h I hI
    have := h ⟨(I : Set E), hI⟩
    have hf : (univ.filter fun e : E => e ∈ (⟨(I : Set E), hI⟩ : LowerSet E)) = I := by
      ext e; simp [← SetLike.mem_coe]
    rw [hf, ← hc] at this
    exact_mod_cast this
  · intro h I
    have := h (univ.filter fun e => e ∈ I) (by
      intro x y hxy hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact I.lower hxy hx)
    rw [← hc]
    exact_mod_cast this

/-- coordinates as natural numbers -/
def nat (a : LatticePoset E) : E → ℕ := fun e => (a.1 e).toNat

lemma nonneg (a : LatticePoset E) (e : E) : 0 ≤ a.1 e := by
  classical exact ((mem_poly_iff a.1).1 a.2).1 e

lemma nat_cast (a : LatticePoset E) (e : E) : ((nat a e : ℕ) : ℤ) = a.1 e := Int.toNat_of_nonneg (nonneg a e)

lemma le_iff_nat (a b : LatticePoset E) : a ≤ b ↔ ∀ e, nat a e ≤ nat b e := by
  have : a ≤ b ↔ ∀ e, a.1 e ≤ b.1 e := Iff.rfl
  rw [this]
  refine forall_congr' fun e => ?_
  rw [← nat_cast a, ← nat_cast b]; exact_mod_cast Iff.rfl

lemma nat_inj : Function.Injective (nat : LatticePoset E → E → ℕ) := by
  intro a b h
  apply Subtype.ext
  ext e
  rw [← nat_cast a, ← nat_cast b, h]

/-- lattice point from natural coordinates -/
def ofNat [DecidableEq E] (b : E → ℕ) (hb : Adm b) : LatticePoset E :=
  ⟨fun e => b e, (mem_poly_iff _).2 ⟨fun e => by positivity, by simpa using hb⟩⟩

lemma nat_ofNat [DecidableEq E] (b : E → ℕ) (hb : Adm b) : nat (ofNat b hb) = b := by
  ext e; simp [nat, ofNat]

lemma nat_adm [DecidableEq E] (a : LatticePoset E) : Adm (nat a) := ((mem_poly_iff a.1).1 a.2).2

lemma adm_mono {b c : E → ℕ} (hc : Adm c) (h : ∀ e, b e ≤ c e) : Adm b :=
  fun I hI => (Finset.sum_le_sum fun e _ => h e).trans (hc I hI)

/-- `P_τ` is finite. -/
noncomputable instance : Fintype (LatticePoset E) := by
  classical
  exact Fintype.ofInjective (fun a : LatticePoset E => (⟨nat a, (mem_PF _).2 (nat_adm a)⟩ : PF E))
    (fun a b h => nat_inj (congrArg Subtype.val h))

/-- `P_τ` is graded, and the rank of a lattice point is the sum of its coordinates. -/
instance : GradeMinOrder ℕ (LatticePoset E) where
  grade a := ∑ e, (a.1 e).toNat
  grade_strictMono := by
    intro a b hab
    obtain ⟨h1, h2⟩ := lt_iff_le_not_ge.1 hab
    rw [le_iff_nat] at h1 h2
    push Not at h2
    obtain ⟨e, he⟩ := h2
    exact Finset.sum_lt_sum (fun e _ => h1 e) ⟨e, mem_univ _, he⟩
  covBy_grade := by
    classical
    intro a b hab
    obtain ⟨h1, h2⟩ := lt_iff_le_not_ge.1 hab.1
    rw [le_iff_nat] at h1 h2
    push Not at h2
    obtain ⟨e, he⟩ := h2
    have hle : ∀ x, (nat a + Pi.single e 1 : E → ℕ) x ≤ nat b x := by
      intro x
      by_cases hx : x = e
      · subst hx; simpa using he
      · simpa [hx] using h1 x
    let c := ofNat _ (adm_mono (nat_adm b) hle)
    have hc : nat c = nat a + Pi.single e 1 := nat_ofNat _ _
    have hac : a < c := by
      rw [lt_iff_le_not_ge, le_iff_nat, le_iff_nat, hc]
      refine ⟨fun x => by simp, fun h => ?_⟩
      have := h e
      simp at this
    have hcb : c ≤ b := by rw [le_iff_nat, hc]; exact hle
    have hcb' : c = b := by
      rcases hcb.eq_or_lt with h | h
      · exact h
      · exact absurd h (hab.2 hac)
    have : ∑ e, nat b e = ∑ e, nat a e + 1 := by
      rw [← hcb', hc]; simp [Finset.sum_add_distrib]
    change ∑ e, nat a e ⋖ ∑ e, nat b e
    rw [this]
    exact Order.covBy_add_one _
  isMin_grade := by
    classical
    intro a ha
    have h0 : Adm (fun _ : E => 0) := fun I _ => by simp
    have : ofNat _ h0 ≤ a := by rw [le_iff_nat, nat_ofNat]; intro e; exact Nat.zero_le _
    have h1 := (le_iff_nat _ _).1 (ha this)
    rw [nat_ofNat] at h1
    have : ∑ e, nat a e = 0 := Finset.sum_eq_zero fun e _ => Nat.le_zero.1 (h1 e)
    change IsMin (∑ e, nat a e)
    rw [this]; exact isMin_bot

lemma grade_eq (a : LatticePoset E) : grade ℕ a = ∑ e, nat a e := rfl

/-- one-variable factor -/
def tf {F : Type*} [CommRing F] (w : F) (k : ℕ) : F := if k = 0 then 1 else w ^ (k - 1) * (w - 1)

lemma sum_tf {F : Type*} [CommRing F] (w : F) (m : ℕ) : ∑ k ∈ range (m + 1), tf w k = w ^ m := by
  induction m with
  | zero => simp [tf]
  | succ m ih => rw [Finset.sum_range_succ, ih]; simp [tf]; ring

lemma prod_tf [DecidableEq E] {F : Type*} [CommRing F] (w : F) (b : E → ℕ) :
    ∏ e, tf w (b e) = w ^ (∑ e, b e - #(supp b)) * (w - 1) ^ #(supp b) := by
  have h1 : ∏ e, tf w (b e) = ∏ e ∈ supp b, (w ^ (b e - 1) * (w - 1)) := by
    unfold supp tf
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases h : b e = 0 <;> simp [h]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  congr 2
  have h2 : ∑ e, b e = ∑ e ∈ supp b, b e := by
    refine (Finset.sum_subset (subset_univ _) ?_).symm
    intro e _ he
    simpa [supp] using he
  have h3 : ∑ e ∈ supp b, b e = ∑ e ∈ supp b, (b e - 1) + #(supp b) := by
    rw [card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have : b e ≠ 0 := by simpa [supp] using he
    omega
  omega

lemma mobius {P F : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
    [DecidableLE P] [CommRing F] (f g : P → F) (h : ∀ c, ∑ b with b ≤ c, g b = f c) (b : P) :
    ∑ a with a ≤ b, (IncidenceAlgebra.mu ℤ a b : F) * f a = g b := by
  have h1 : ∀ c, (∑ a ∈ Icc c b, (IncidenceAlgebra.mu ℤ a b : F)) = if c = b then 1 else 0 := by
    intro c
    have := congrArg (Int.cast : ℤ → F) (IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) c b)
    push_cast at this
    exact this
  calc ∑ a with a ≤ b, (IncidenceAlgebra.mu ℤ a b : F) * f a
      = ∑ a, ∑ c, if c ≤ a ∧ a ≤ b then (IncidenceAlgebra.mu ℤ a b : F) * g c else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with hab
        · rw [← h, Finset.mul_sum, Finset.sum_filter]
          simp [hab]
        · simp [hab]
    _ = ∑ c, ∑ a, if c ≤ a ∧ a ≤ b then (IncidenceAlgebra.mu ℤ a b : F) * g c else 0 := Finset.sum_comm
    _ = ∑ c, (if c = b then 1 else 0) * g c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← h1, Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp
    _ = g b := by simp

lemma sum_below {F : Type*} [CommRing F] [DecidableLE (LatticePoset E)] (w : F) (c : LatticePoset E) :
    ∑ b with b ≤ c, ∏ e, tf w (nat b e) = w ^ (grade ℕ c) := by
  classical
  rw [grade_eq, ← Finset.prod_pow_eq_pow_sum]
  simp only [← sum_tf]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun b _ => nat b) ?_ ?_ ?_ ?_
  · intro b hb
    have := (le_iff_nat _ _).1 (mem_filter.1 hb).2
    exact Fintype.mem_piFinset.2 fun e => mem_range.2 (Nat.lt_succ_of_le (this e))
  · intro a _ b _ h; exact nat_inj h
  · intro b hb
    have hb : ∀ e, b e ≤ nat c e := fun e => Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hb e))
    refine ⟨ofNat b (adm_mono (nat_adm c) hb), ?_, nat_ofNat _ _⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [le_iff_nat, nat_ofNat]; exact hb
  · intro b _; rfl

lemma eval_mTriangle [DecidableEq E] {F : Type*} [Field F] [Algebra ℤ F] (w z : F) :
    aeval ![w, z] (mTriangle (LatticePoset E)) =
      ∑ b ∈ PF E, (w ^ (∑ e, b e - #(supp b)) * (w - 1) ^ #(supp b)) * z ^ (∑ e, b e) := by
  classical
  let _ : LocallyFiniteOrder (LatticePoset E) := Fintype.toLocallyFiniteOrder
  have h1 : aeval ![w, z] (mTriangle (LatticePoset E)) =
      ∑ b : LatticePoset E, (∑ a with a ≤ b, (IncidenceAlgebra.mu ℤ a b : F) * w ^ grade ℕ a) * z ^ grade ℕ b := by
    unfold mTriangle
    rw [map_sum, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    split_ifs
    · simp
    · rfl
  rw [h1]
  refine Finset.sum_bij (fun b _ => nat b) ?_ ?_ ?_ ?_
  · intro b _; exact (mem_PF _).2 (nat_adm b)
  · intro a _ b _ h; exact nat_inj h
  · intro b hb; exact ⟨ofNat b ((mem_PF b).1 hb), mem_univ _, nat_ofNat _ _⟩
  · intro b _
    rw [mobius _ _ (sum_below w) b, prod_tf, grade_eq]

end poset

/-- **Conjecture 8.2** of C. A. Athanasiadis and F. Chapoton, *Polytopes and posets associated to preorders*,
arXiv:2605.26916. For every preorder `τ` on a finite set `E` of size `n`, the transmuted `M`-triangle `Mbar` of the
poset `P_τ` of lattice points of the preorder polytope `Q_τ` (which is a polynomial in `x` and `y`) satisfies
`(x y)^n Mbar(1/x, 1/y) = Mbar(y, x)`. -/
def Statement : Prop :=
  ∀ (E : Type) [Fintype E] [Preorder E],
    ∃ Mbar : MvPolynomial (Fin 2) ℤ,
      algebraMap (MvPolynomial (Fin 2) ℤ) Rat2 Mbar = transmute (mTriangle (LatticePoset E)) ∧
      (xx * yy) ^ Fintype.card E * aeval ![1 / xx, 1 / yy] Mbar = aeval ![yy, xx] Mbar

theorem solution : Statement := by
  classical
  intro E _ _
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) Rat2
  have hx : xx ≠ 0 := fun h => X_ne_zero (R := ℤ) (0 : Fin 2) (hinj (by rw [map_zero]; exact h))
  have hy : yy ≠ 0 := fun h => X_ne_zero (R := ℤ) (1 : Fin 2) (hinj (by rw [map_zero]; exact h))
  have hxy : 1 - xx * yy ≠ 0 := by
    intro h
    have h1 : (1 - X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = 0 := by
      apply hinj
      rw [map_zero, map_sub, map_one, map_mul]; exact h
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h1
    simp at this
  have hev : ∀ p q : Rat2, aeval ![p, q] (QQ E (X 0) (X 1) : MvPolynomial (Fin 2) ℤ) = QQ E p q := by
    intro p q; simp [QQ]
  refine ⟨QQ E (X 0) (X 1), ?_, ?_⟩
  · have h1 : algebraMap (MvPolynomial (Fin 2) ℤ) Rat2 (QQ E (X 0) (X 1)) = QQ E xx yy := by
      simp [QQ, xx, yy]
    rw [h1, transmute, eval_mTriangle]
    unfold QQ
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (supp_le b)
    have e1 : yy * (xx - 1) = ((1 - yy) / (1 - xx * yy) - 1) * (1 - xx * yy) := by field_simp; ring
    rw [hm, Nat.add_sub_cancel_left, e1, mul_pow, pow_add, div_pow]
    field_simp
  · rw [hev, hev]
    exact QQ_dual xx yy hx hy
