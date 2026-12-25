import Mathlib

namespace Swarm

/-- Conjecture 5.8 (with Question 5.7) of Karandikar and Dutta, "Improved lower bounds for
Queen's Domination via an exactly-solvable relaxation", arXiv:2304.06620.
Let `e ≥ p ≥ 2` and let `0 = C_0 < ... < C_p = e`, `0 = R_0 < ... < R_p = e` be integers such
that for every `(i, j)` either (i) `C_i + R_j mod e` lies in `C' ∩ R'`, or (ii) `C_i - R_j mod e`
lies in `C'` and `R_j - C_i mod e` lies in `R'` (here `C' = {C_0, ..., C_p}`, and the residues
are taken in `[0, e)`, with integer subtraction). Then for odd `p`: `C_i = R_i` for all `i` and
`C_i + R_{p-i} = e` for all `i`; for even `p` at least one of these two holds. -/
def Statement : Prop :=
  ∀ (e p : ℕ), 2 ≤ p → p ≤ e → ∀ (C R : Fin (p + 1) → ℕ), StrictMono C → StrictMono R →
    C 0 = 0 → C (Fin.last p) = e → R 0 = 0 → R (Fin.last p) = e →
    (∀ i j : Fin (p + 1),
      ((C i + R j) % e ∈ Set.range C ∧ (C i + R j) % e ∈ Set.range R) ∨
      (((C i : ℤ) - R j) % e ∈ Set.range (fun k => (C k : ℤ)) ∧
        ((R j : ℤ) - C i) % e ∈ Set.range (fun k => (R k : ℤ)))) →
    (Odd p → (∀ i, C i = R i) ∧ (∀ i, C i + R (Fin.rev i) = e)) ∧
    (Even p → (∀ i, C i = R i) ∨ (∀ i, C i + R (Fin.rev i) = e))


set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The hypothesis of Question 5.7 (arXiv:2304.06620), in an abelian group: for all `c ∈ C`,
`r ∈ R`, either `c + r ∈ C ∩ R`, or `c - r ∈ C` and `r - c ∈ R`. -/
def PairCond (C R : Finset G) : Prop :=
  ∀ c ∈ C, ∀ r ∈ R, (c + r ∈ C ∧ c + r ∈ R) ∨ (c - r ∈ C ∧ r - c ∈ R)

/-- The condition of Question 5.9 (arXiv:2304.06620): for all `x, y ∈ S`, `x + y ∈ S` or
`x - y ∈ S`. -/
def SingleCond (S : Finset G) : Prop := ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∨ x - y ∈ S

/-- The stabiliser `{g | S + g ⊆ S}` of a finite set (for finite `S` this is `S + g = S`). -/
def stab (S : Finset G) : Finset G := Finset.univ.filter (fun g => ∀ x ∈ S, x + g ∈ S)

/-- The asymmetric part `S \ (-S)`. -/
def asym (S : Finset G) : Finset G := S.filter (fun x => -x ∉ S)

/-- Main Lemma, coset form: for every solution `S ∋ 0` of Question 5.9, the asymmetric part
is empty or a single coset of the stabiliser. -/
def CosetML (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∀ S : Finset G, (0 : G) ∈ S → SingleCond S →
    asym S = ∅ ∨ ∃ a : G, ∀ x, x ∈ asym S ↔ x - a ∈ stab S

lemma mem_stab {S : Finset G} {g : G} : g ∈ stab S ↔ ∀ x ∈ S, x + g ∈ S := by
  simp [stab]

lemma mem_asym {S : Finset G} {x : G} : x ∈ asym S ↔ x ∈ S ∧ -x ∉ S := by
  simp [asym]

lemma stab_sub {S : Finset G} {g : G} (hg : g ∈ stab S) : ∀ x ∈ S, x - g ∈ S := by
  have h1 := mem_stab.mp hg
  have hsub : S.image (fun x => x + g) ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h1 x hx
  have hcard : (S.image (fun x => x + g)).card = S.card :=
    Finset.card_image_of_injective _ (add_left_injective g)
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro x hx
  rw [← heq] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  simpa using hy

lemma stab_neg {S : Finset G} {g : G} (hg : g ∈ stab S) : -g ∈ stab S := by
  rw [mem_stab]; intro x hx
  rw [← sub_eq_add_neg]; exact stab_sub hg x hx

lemma stab_add {S : Finset G} {g h : G} (hg : g ∈ stab S) (hh : h ∈ stab S) :
    g + h ∈ stab S := by
  rw [mem_stab]; intro x hx
  rw [← add_assoc]; exact mem_stab.mp hh _ (mem_stab.mp hg x hx)

lemma stab_sub' {S : Finset G} {g h : G} (hg : g ∈ stab S) (hh : h ∈ stab S) :
    g - h ∈ stab S := by
  rw [sub_eq_add_neg]; exact stab_add hg (stab_neg hh)

lemma zero_mem_stab (S : Finset G) : (0 : G) ∈ stab S := by
  rw [mem_stab]; intro x hx; simpa using hx

lemma stab_subset {S : Finset G} (h0 : (0 : G) ∈ S) {g : G} (hg : g ∈ stab S) : g ∈ S := by
  simpa using mem_stab.mp hg 0 h0

/-- A set carrying a fixed-point-free involution has even size. -/
theorem even_card_of_invol (f : G → G) :
    ∀ (n : ℕ) (S : Finset G), S.card = n → (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f x) = x) →
      (∀ x ∈ S, f x ≠ x) → Even S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hc h1 h2 h3
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hmx : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨h3 x hx, h1 x hx⟩
    have hpos := Finset.card_pos.mpr ⟨_, hmx⟩
    have hc1 := Finset.card_erase_of_mem hmx
    have hc2 := Finset.card_erase_of_mem hx
    have hS' : Even ((S.erase x).erase (f x)).card := by
      refine ih _ (by omega) _ rfl ?_ ?_ ?_
      · intro y hy
        have hy1 := Finset.ne_of_mem_erase hy
        have hy2 := Finset.mem_of_mem_erase hy
        have hy3 := Finset.ne_of_mem_erase hy2
        have hy4 := Finset.mem_of_mem_erase hy2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, h1 y hy4⟩⟩
        · intro h; apply hy3
          have := congrArg f h; rwa [h2 y hy4, h2 x hx] at this
        · intro h; apply hy1; rw [← h, h2 y hy4]
      · intro y hy
        exact h2 y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      · intro y hy
        exact h3 y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
    obtain ⟨r, hr⟩ := hS'
    exact ⟨r + 1, by omega⟩

/-- If the asymmetric part of a solution `S ∋ 0` is a coset of the stabiliser, `|S|` is
even. -/
theorem even_of_coset {S : Finset G} (h0 : (0 : G) ∈ S) (hS : SingleCond S) (a : G)
    (ha : ∀ x, x ∈ asym S ↔ x - a ∈ stab S) : Even S.card := by
  by_cases ht : ∃ t ∈ S, t ≠ 0 ∧ t + t = 0
  · obtain ⟨t, htS, ht0, htt⟩ := ht
    have hneg : -t = t := by
      have : t = -t := eq_neg_of_add_eq_zero_left htt
      exact this.symm
    have hmem : ∀ x ∈ S, x + t ∈ S := by
      intro x hx
      rcases hS x hx t htS with h | h
      · exact h
      · rwa [sub_eq_add_neg, hneg] at h
    refine even_card_of_invol (fun x => x + t) _ S rfl hmem ?_ ?_
    · intro x _; simp [add_assoc, htt]
    · intro x _ h; apply ht0; simpa using h
  · push Not at ht
    have haA : a ∈ asym S := (ha a).mpr (by simpa using zero_mem_stab S)
    obtain ⟨haS, hna⟩ := mem_asym.mp haA
    have ha0 : a ≠ 0 := by rintro rfl; exact hna (by simpa using h0)
    let φ : G → G := fun x => if -x ∈ S then -x else a + a - x
    have key : ∀ x ∈ S, x ≠ 0 → x ≠ a →
        φ x ∈ S ∧ φ x ≠ 0 ∧ φ x ≠ a ∧ φ (φ x) = x ∧ φ x ≠ x := by
      intro x hx hx0 hxa
      by_cases hn : -x ∈ S
      · have e1 : φ x = -x := if_pos hn
        have e2 : φ (-x) = x := by
          show (if - -x ∈ S then - -x else a + a - -x) = x
          rw [if_pos (by simpa using hx)]; simp
        refine ⟨by rw [e1]; exact hn, by rw [e1]; exact neg_ne_zero.mpr hx0, ?_, ?_, ?_⟩
        · rw [e1]; intro h; apply hna; rw [← h, neg_neg]; exact hx
        · rw [e1, e2]
        · rw [e1]; intro h
          exact hx0 (ht x hx hx0 |>.elim (by
            have : x + x = 0 := by
              calc x + x = -x + x := by rw [h]
                _ = 0 := neg_add_cancel x
            exact this))
      · have e1 : φ x = a + a - x := if_neg hn
        have hxA : x ∈ asym S := mem_asym.mpr ⟨hx, hn⟩
        have hp := (ha x).mp hxA
        have hy : a + a - x - a ∈ stab S := by
          have := stab_neg hp
          have e : a + a - x - a = -(x - a) := by abel
          rw [e]; exact this
        have hyA := (ha _).mpr hy
        obtain ⟨hyS, hny⟩ := mem_asym.mp hyA
        have e2 : φ (a + a - x) = x := by
          show (if -(a + a - x) ∈ S then -(a + a - x) else a + a - (a + a - x)) = x
          rw [if_neg hny]; abel
        refine ⟨by rw [e1]; exact hyS, ?_, ?_, ?_, ?_⟩
        · rw [e1]; intro h; apply hny; rw [h, neg_zero]; exact h0
        · rw [e1]; intro h; apply hxa
          have : a + a - x - a = 0 := by rw [h, sub_self]
          have e : x = a + a - (a + a - x) := by abel
          rw [e, h]; abel
        · rw [e1, e2]
        · rw [e1]; intro h
          have htS : x - a ∈ S := stab_subset h0 hp
          have hxa' : x - a ≠ 0 := sub_ne_zero.mpr hxa
          apply ht (x - a) htS hxa'
          have : x + x = a + a := by
            calc x + x = (a + a - x) + x := by rw [h]
              _ = a + a := by abel
          calc x - a + (x - a) = x + x - (a + a) := by abel
            _ = 0 := by rw [this, sub_self]
    set S' := (S.erase 0).erase a with hS'
    have hmemS' : ∀ x, x ∈ S' ↔ x ∈ S ∧ x ≠ 0 ∧ x ≠ a := by
      intro x; simp [hS', Finset.mem_erase]; tauto
    have hev : Even S'.card := by
      refine even_card_of_invol φ _ S' rfl ?_ ?_ ?_
      · intro x hx
        obtain ⟨h1, h2, h3⟩ := (hmemS' x).mp hx
        obtain ⟨k1, k2, k3, _, _⟩ := key x h1 h2 h3
        exact (hmemS' _).mpr ⟨k1, k2, k3⟩
      · intro x hx
        obtain ⟨h1, h2, h3⟩ := (hmemS' x).mp hx
        exact (key x h1 h2 h3).2.2.2.1
      · intro x hx
        obtain ⟨h1, h2, h3⟩ := (hmemS' x).mp hx
        exact (key x h1 h2 h3).2.2.2.2
    have hc1 : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0
    have hc2 : S'.card = (S.erase 0).card - 1 :=
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha0, haS⟩)
    have hpos : 2 ≤ S.card := by
      have : ({0, a} : Finset G) ⊆ S := by
        intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_pair (Ne.symm ha0)] at this; exact this
    obtain ⟨r, hr⟩ := hev
    exact ⟨r + 1, by omega⟩

theorem pairCond_swap {C R : Finset G} (h : PairCond C R) : PairCond R C := by
  intro r hr c hc
  rcases h c hc r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [add_comm]; exact ⟨h2, h1⟩
  · right; exact ⟨h2, h1⟩

theorem mem_or_neg_mem {C R : Finset G} (h : PairCond C R) (hR0 : (0 : G) ∈ R)
    {c : G} (hc : c ∈ C) : c ∈ R ∨ -c ∈ R := by
  rcases h c hc 0 hR0 with ⟨_, h2⟩ | ⟨_, h2⟩
  · left; simpa using h2
  · right; simpa using h2

theorem singleCond_left {C R : Finset G} (h : PairCond C R) (hR0 : (0 : G) ∈ R) :
    SingleCond C := by
  intro x hx y hy
  rcases mem_or_neg_mem h hR0 hy with hyR | hyR
  · rcases h x hx y hyR with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rcases h x hx (-y) hyR with ⟨h1, _⟩ | ⟨h1, _⟩
    · right; simpa [sub_eq_add_neg] using h1
    · left; simpa [sub_eq_add_neg] using h1

/-- `C ∩ R` is a solution of Question 5.9. -/
theorem singleCond_inter {C R : Finset G} (h : PairCond C R) : SingleCond (C ∩ R) := by
  intro x hx y hy
  rw [Finset.mem_inter] at hx hy
  rcases h x hx.1 y hy.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Finset.mem_inter.mpr ⟨h1, h2⟩)
  · rcases h y hy.1 x hx.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; rw [add_comm]; exact Finset.mem_inter.mpr ⟨h3, h4⟩
    · right; exact Finset.mem_inter.mpr ⟨h1, h4⟩

/-- `(C, -R)` again satisfies the hypothesis of Question 5.7. -/
theorem pairCond_neg {C R : Finset G} (h : PairCond C R) :
    PairCond C (R.image (fun x => -x)) := by
  intro c hc r' hr'
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
  have mi : ∀ z, z ∈ R → -z ∈ R.image (fun x => -x) := fun z hz => Finset.mem_image_of_mem _ hz
  rcases h c hc r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    refine ⟨by simpa [sub_eq_add_neg] using h1, ?_⟩
    have := mi _ h2; simpa [neg_add, sub_eq_add_neg, add_comm] using this
  · left
    refine ⟨by simpa [sub_eq_add_neg] using h1, ?_⟩
    have := mi _ h2; simpa [neg_sub, sub_eq_add_neg, add_comm] using this

lemma mem_negImg {R : Finset G} {x : G} : x ∈ R.image (fun y => -y) ↔ -x ∈ R := by
  constructor
  · intro hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; simpa using hy
  · intro hx; exact Finset.mem_image.mpr ⟨-x, hx, by simp⟩

lemma card_asym_eq (S : Finset G) :
    (asym S).card + S.card = (S ∪ S.image (fun y => -y)).card := by
  have hdisj : Disjoint S ((asym S).image (fun y => -y)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    rw [mem_negImg, mem_asym] at hx'; exact hx'.2 (by simpa using hx)
  have hU : S ∪ S.image (fun y => -y) = S ∪ (asym S).image (fun y => -y) := by
    ext x; simp only [Finset.mem_union, mem_negImg, mem_asym, neg_neg]; tauto
  rw [hU, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ neg_injective]; ring

lemma propM (c c' r r' : Prop) (u1 : (c ∨ c') ↔ (r ∨ r'))
    (e1 : ¬((c ∧ ¬c') ∧ (r ∧ ¬r'))) (e2 : ¬((c ∧ ¬c') ∧ (r' ∧ ¬r)))
    (e3 : ¬((c' ∧ ¬c) ∧ (r ∧ ¬r'))) :
    ((c ∧ r) ∧ ¬(c' ∧ r')) ↔ ((c ∧ ¬c') ∨ (r ∧ ¬r')) := by
  tauto

/-- Conditional theorem: the Main Lemma (coset form) together with uniqueness of
stabilisers of a given size (true in cyclic groups) implies Conjecture 5.8 in group form. -/
theorem conj58_of_ML (hML : CosetML G)
    (hcyc : ∀ S T : Finset G, (stab S).card = (stab T).card → stab S = stab T)
    {C R : Finset G} (h : PairCond C R) (hC0 : (0 : G) ∈ C) (hR0 : (0 : G) ∈ R)
    (hcard : C.card = R.card) :
    (Odd C.card → R = C ∧ C.image (fun x => -x) = C) ∧
      (R = C ∨ R = C.image (fun x => -x)) := by
  have hCs := singleCond_left h hR0
  have hRs := singleCond_left (pairCond_swap h) hC0
  -- U-equality
  have hU : ∀ x, (x ∈ C ∨ -x ∈ C) ↔ (x ∈ R ∨ -x ∈ R) := by
    intro x; constructor
    · rintro (hx | hx)
      · exact mem_or_neg_mem h hR0 hx
      · rcases mem_or_neg_mem h hR0 hx with h1 | h1
        · exact Or.inr h1
        · exact Or.inl (by simpa using h1)
    · rintro (hx | hx)
      · exact mem_or_neg_mem (pairCond_swap h) hC0 hx
      · rcases mem_or_neg_mem (pairCond_swap h) hC0 hx with h1 | h1
        · exact Or.inr h1
        · exact Or.inl (by simpa using h1)
  -- if C is symmetric then R = C
  have symC : asym C = ∅ → R = C := by
    intro hA
    have hsub : R ⊆ C := by
      intro r hr
      rcases mem_or_neg_mem (pairCond_swap h) hC0 hr with h1 | h1
      · exact h1
      · by_contra hrC
        have : -r ∈ asym C := mem_asym.mpr ⟨h1, by simpa using hrC⟩
        rw [hA] at this; simp at this
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have symR : asym R = ∅ → R = C := by
    intro hA
    have hsub : C ⊆ R := by
      intro c hc
      rcases mem_or_neg_mem h hR0 hc with h1 | h1
      · exact h1
      · by_contra hcR
        have : -c ∈ asym R := mem_asym.mpr ⟨h1, by simpa using hcR⟩
        rw [hA] at this; simp at this
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have negC_of : asym C = ∅ → C.image (fun x => -x) = C := by
    intro hA
    ext x; rw [mem_negImg]; constructor
    · intro hx; by_contra hxC
      have : -x ∈ asym C := mem_asym.mpr ⟨hx, by simpa using hxC⟩
      rw [hA] at this; simp at this
    · intro hx; by_contra hxC
      have : x ∈ asym C := mem_asym.mpr ⟨hx, hxC⟩
      rw [hA] at this; simp at this
  refine ⟨?_, ?_⟩
  · intro hodd
    rcases hML C hC0 hCs with hA | ⟨a, ha⟩
    · exact ⟨symC hA, negC_of hA⟩
    · exact absurd (even_of_coset hC0 hCs a ha) (Nat.not_even_iff_odd.mpr hodd)
  · rcases hML C hC0 hCs with hA | ⟨a, ha⟩
    · exact Or.inl (symC hA)
    rcases hML R hR0 hRs with hB | ⟨b, hb⟩
    · exact Or.inl (symR hB)
    -- both asymmetric
    have hUU : C ∪ C.image (fun y => -y) = R ∪ R.image (fun y => -y) := by
      ext x; simp only [Finset.mem_union, mem_negImg]; exact hU x
    have cardA : (asym C).card = (stab C).card :=
      by
        have : asym C = (stab C).image (fun p => p + a) := by
          ext x; rw [ha x]; constructor
          · intro hx; exact Finset.mem_image.mpr ⟨x - a, hx, by abel⟩
          · intro hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; simpa using hp
        rw [this, Finset.card_image_of_injective _ (add_left_injective a)]
    have cardB : (asym R).card = (stab R).card :=
      by
        have : asym R = (stab R).image (fun p => p + b) := by
          ext x; rw [hb x]; constructor
          · intro hx; exact Finset.mem_image.mpr ⟨x - b, hx, by abel⟩
          · intro hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; simpa using hp
        rw [this, Finset.card_image_of_injective _ (add_left_injective b)]
    have hAB : (asym C).card = (asym R).card := by
      have h1 := card_asym_eq C; have h2 := card_asym_eq R; rw [hUU] at h1; omega
    have hP : stab C = stab R := hcyc C R (by omega)
    set P := stab C with hPdef
    have hb' : ∀ x, x ∈ asym R ↔ x - b ∈ P := by intro x; rw [hP]; exact hb x
    -- characterisation of membership through U and the asymmetric part
    have memC : ∀ x, x ∈ C ↔ (x ∈ C ∨ -x ∈ C) ∧ -x ∉ asym C := by
      intro x; rw [mem_asym, neg_neg]; tauto
    have memR : ∀ x, x ∈ R ↔ (x ∈ R ∨ -x ∈ R) ∧ -x ∉ asym R := by
      intro x; rw [mem_asym, neg_neg]; tauto
    by_cases hab : a - b ∈ P
    · left
      ext x; rw [memR, memC, ← hU, ha, hb']
      have : -x - b ∈ P ↔ -x - a ∈ P := by
        constructor
        · intro h1; have := stab_sub' h1 hab
          have e : -x - b - (a - b) = -x - a := by abel
          rwa [e] at this
        · intro h1; have := stab_add h1 hab
          have e : -x - a + (a - b) = -x - b := by abel
          rwa [e] at this
      rw [this]
    by_cases hab' : a + b ∈ P
    · right
      ext x
      rw [mem_negImg]
      have k1 := memR x
      have k2 := memC (-x)
      rw [neg_neg, ha] at k2
      rw [hb'] at k1
      have u := hU x
      have : -x - b ∈ P ↔ x - a ∈ P := by
        constructor
        · intro h1; have := stab_neg (stab_add h1 hab')
          have e : -(-x - b + (a + b)) = x - a := by abel
          rwa [e] at this
        · intro h1; have := stab_sub' (stab_neg h1) hab'
          have e : -(x - a) - (a + b) = -x - b := by abel
          rwa [e] at this
      rw [this] at k1
      clear * - k1 k2 u
      tauto
    exfalso
    -- disjointness facts
    have d1 : ∀ x, ¬ (x ∈ asym C ∧ x ∈ asym R) := by
      rintro x ⟨h1, h2⟩; rw [ha] at h1; rw [hb'] at h2
      apply hab; have := stab_sub' h2 h1
      have e : x - b - (x - a) = a - b := by abel
      rwa [e] at this
    have d2 : ∀ x, ¬ (x ∈ asym C ∧ -x ∈ asym R) := by
      rintro x ⟨h1, h2⟩; rw [ha] at h1; rw [hb'] at h2
      apply hab'; have := stab_neg (stab_add h1 h2)
      have e : -(x - a + (-x - b)) = a + b := by abel
      rwa [e] at this
    -- M = C ∩ R and N = C ∩ (-R)
    set N := C ∩ R.image (fun y => -y) with hN
    have hM0 : (0 : G) ∈ C ∩ R := Finset.mem_inter.mpr ⟨hC0, hR0⟩
    have hN0 : (0 : G) ∈ N := Finset.mem_inter.mpr ⟨hC0, mem_negImg.mpr (by simpa using hR0)⟩
    have hMs := singleCond_inter h
    have hNs : SingleCond N := singleCond_inter (pairCond_neg h)
    have asymM : ∀ x, x ∈ asym (C ∩ R) ↔ x ∈ asym C ∨ x ∈ asym R := by
      intro x
      have u1 := hU x; have u2 := hU (-x)
      have e1 := d1 x; have e2 := d2 x; have e3 := d2 (-x)
      clear * - u1 u2 e1 e2 e3
      simp only [mem_asym, Finset.mem_inter, neg_neg] at *
      exact propM _ _ _ _ u1 e1 e2 e3
    have asymN : ∀ x, x ∈ asym N ↔ x ∈ asym C ∨ -x ∈ asym R := by
      intro x
      have u1 := hU x; have u2 := hU (-x)
      have e1 := d1 x; have e2 := d2 x; have e4 := d1 (-x)
      rw [hN]
      clear * - u1 u2 e1 e2 e4
      simp only [mem_asym, Finset.mem_inter, mem_negImg, neg_neg] at *
      exact propM _ _ _ _ (u1.trans or_comm) e2 e1 e4
    have haA : a ∈ asym C := (ha a).mpr (by simpa using zero_mem_stab C)
    have cardM : (asym (C ∩ R)).card = 2 * P.card := by
      have : asym (C ∩ R) = asym C ∪ asym R := by
        ext x; rw [asymM, Finset.mem_union]
      rw [this, Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr (fun x h1 h2 => d1 x ⟨h1, h2⟩))]
      omega
    have cardN : (asym N).card = 2 * P.card := by
      have : asym N = asym C ∪ (asym R).image (fun y => -y) := by
        ext x; rw [asymN, Finset.mem_union, mem_negImg]
      rw [this, Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr (fun x h1 h2 => d2 x ⟨h1, mem_negImg.mp h2⟩)),
        Finset.card_image_of_injective _ neg_injective]
      omega
    have cosetCard : ∀ S : Finset G, (0 : G) ∈ S → SingleCond S → (asym S).Nonempty →
        (asym S).card = (stab S).card := by
      intro S hS0 hSs hne
      rcases hML S hS0 hSs with hA | ⟨c, hc⟩
      · rw [hA] at hne; simp at hne
      · have : asym S = (stab S).image (fun p => p + c) := by
          ext x; rw [hc x]; constructor
          · intro hx; exact Finset.mem_image.mpr ⟨x - c, hx, by abel⟩
          · intro hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; simpa using hp
        rw [this, Finset.card_image_of_injective _ (add_left_injective c)]
    have cM := cosetCard _ hM0 hMs ⟨a, (asymM a).mpr (Or.inl haA)⟩
    have cN := cosetCard _ hN0 hNs ⟨a, (asymN a).mpr (Or.inl haA)⟩
    have hQ : stab (C ∩ R) = stab N := hcyc _ _ (by omega)
    -- stab M ⊆ stab C
    have hsub : stab (C ∩ R) ⊆ P := by
      intro g hg
      have hgN : g ∈ stab N := hQ ▸ hg
      rw [hPdef, mem_stab]; intro x hx
      rcases mem_or_neg_mem h hR0 hx with h1 | h1
      · exact (Finset.mem_inter.mp (mem_stab.mp hg x (Finset.mem_inter.mpr ⟨hx, h1⟩))).1
      · exact (Finset.mem_inter.mp (mem_stab.mp hgN x
          (Finset.mem_inter.mpr ⟨hx, mem_negImg.mpr h1⟩))).1
    have := Finset.card_le_card hsub
    have hPpos : 0 < P.card := Finset.card_pos.mpr ⟨0, zero_mem_stab C⟩
    omega

/-- In a finite cyclic group, two stabilisers of the same size are equal. -/
theorem stab_eq_of_card [IsAddCyclic G] (S T : Finset G)
    (h : (stab S).card = (stab T).card) : stab S = stab T := by
  let H : Finset G → AddSubgroup G := fun S =>
    { carrier := (stab S : Set G)
      add_mem' := fun ha hb => stab_add ha hb
      zero_mem' := zero_mem_stab S
      neg_mem' := fun ha => stab_neg ha }
  have hc : ∀ S : Finset G, Nat.card (H S) = (stab S).card := by
    intro S
    show Nat.card ((stab S : Set G)) = _
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have : H S = H T := by
    rw [IsAddCyclic.addSubgroup_eq_iff_card_eq, hc, hc, h]
  have := congrArg (fun K : AddSubgroup G => (K : Set G)) this
  exact Finset.coe_injective this

/-- Conjecture 5.8 in group form for `ZMod e`, conditional on the Main Lemma (coset form)
in `ZMod e`: for `C, R ⊆ ZMod e` of equal size containing `0` with the hypothesis of
Question 5.7, odd size gives `C = R = -C`, and in general `R = C` or `R = -C`. -/
theorem conj58_ZMod_of_ML (e : ℕ) [NeZero e] (hML : CosetML (ZMod e))
    {C R : Finset (ZMod e)} (h : PairCond C R) (hC0 : (0 : ZMod e) ∈ C)
    (hR0 : (0 : ZMod e) ∈ R) (hcard : C.card = R.card) :
    (Odd C.card → R = C ∧ C.image (fun x => -x) = C) ∧
      (R = C ∨ R = C.image (fun x => -x)) :=
  conj58_of_ML hML (stab_eq_of_card) h hC0 hR0 hcard

/-- Open. What is proved above: `conj58_ZMod_of_ML` (the group form of the conjecture in
`ZMod e`, both parities, conditional on the Main Lemma `CosetML (ZMod e)`). Missing: the Main
Lemma itself, and the translation between the integer form and `ZMod e`. -/
theorem solution : Statement := by
  sorry

end Swarm
