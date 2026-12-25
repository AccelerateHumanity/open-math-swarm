import Mathlib
namespace Swarm
open Finset

/-- The `d`-subsets of `V` that are disjoint from some member of `H`. -/
def Lost (V : Finset ℕ) (d : ℕ) (H : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (V.powersetCard d).filter (fun J => ∃ K ∈ H, Disjoint J K)

/-- `H` is stable under replacing an element by a larger element of `V`. -/
def Up (V : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  ∀ K ∈ H, ∀ i ∈ K, ∀ j ∈ V, j ∉ K → i < j → insert j (K.erase i) ∈ H

lemma lost_compl (V : Finset ℕ) (r e : ℕ) (H : Finset (Finset ℕ))
    (hH : H ⊆ V.powersetCard r) (hV : V.card = r + e) : H.card ≤ (Lost V e H).card := by
  apply Finset.card_le_card_of_injOn (fun K => V \ K)
  · intro K hK
    have h := mem_powersetCard.1 (hH hK)
    simp only [Lost, coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    refine ⟨⟨sdiff_subset, ?_⟩, K, hK, sdiff_disjoint⟩
    rw [card_sdiff_of_subset h.1]; omega
  · intro K hK K' hK' h
    have h1 := (mem_powersetCard.1 (hH hK)).1
    have h2 := (mem_powersetCard.1 (hH hK')).1
    simp only at h
    rw [← Finset.sdiff_sdiff_eq_self h1, h, Finset.sdiff_sdiff_eq_self h2]

/-- One step of the induction: split by the smallest point. -/
lemma split_step (V : Finset ℕ) (d t : ℕ) (H : Finset (Finset ℕ)) (ht : 1 ≤ t)
    (hH : H ⊆ V.powersetCard (d + t)) (hup : Up V H)
    (hint : ∀ K ∈ H, ∀ K' ∈ H, t ≤ (K ∩ K').card) (hV : 2 * d + t + 1 ≤ V.card) :
    ∃ V' : Finset ℕ, ∃ A B : Finset (Finset ℕ), V'.card + 1 = V.card ∧
      A ⊆ V'.powersetCard (d + t) ∧ Up V' A ∧ (∀ K ∈ A, ∀ K' ∈ A, t ≤ (K ∩ K').card) ∧
      B ⊆ V'.powersetCard (d + t - 1) ∧ Up V' B ∧ (∀ K ∈ B, ∀ K' ∈ B, t ≤ (K ∩ K').card) ∧
      H.card = A.card + B.card ∧
      (∀ e, (Lost V' (e + 1) A).card + (Lost V' e A).card ≤ (Lost V (e + 1) H).card) ∧
      (∀ e, e ≤ d → (Lost V' e B).card ≤ (Lost V' e A).card) := by
  have hne : V.Nonempty := card_pos.1 (by omega)
  set y := V.min' hne with hy
  have hyV : y ∈ V := min'_mem _ _
  have hlt : ∀ z ∈ V.erase y, y < z := fun z hz =>
    lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hz)) (ne_of_mem_erase hz).symm
  have hc : (V.erase y).card + 1 = V.card := card_erase_add_one hyV
  set A := H.filter (fun K => y ∉ K) with hA
  set B := (H.filter (fun K => y ∈ K)).image (fun K => K.erase y) with hB
  have memB : ∀ K, K ∈ B ↔ y ∉ K ∧ insert y K ∈ H := by
    intro K
    simp only [hB, mem_image, mem_filter]
    constructor
    · rintro ⟨L, ⟨h1, h2⟩, rfl⟩
      exact ⟨notMem_erase _ _, by rwa [insert_erase h2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨insert y K, ⟨h2, mem_insert_self _ _⟩, erase_insert h1⟩
  have hAsub : A ⊆ (V.erase y).powersetCard (d + t) := by
    intro K hK
    obtain ⟨h1, h2⟩ := mem_filter.1 hK
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 (hH h1)
    exact mem_powersetCard.2 ⟨subset_erase.2 ⟨h3, h2⟩, h4⟩
  have hBsub : B ⊆ (V.erase y).powersetCard (d + t - 1) := by
    intro K hK
    obtain ⟨h1, h2⟩ := (memB K).1 hK
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 (hH h2)
    rw [card_insert_of_notMem h1] at h4
    exact mem_powersetCard.2 ⟨subset_erase.2 ⟨(subset_insert _ _).trans h3, h1⟩, by omega⟩
  -- replacing the smallest point
  have lift : ∀ K ∈ B, ∀ z ∈ V.erase y, z ∉ K → insert z K ∈ A := by
    intro K hK z hz hzK
    obtain ⟨h1, h2⟩ := (memB K).1 hK
    have := hup _ h2 y (mem_insert_self _ _) z (mem_of_mem_erase hz)
      (by simp [hzK, (ne_of_mem_erase hz)]) (hlt z hz)
    rw [erase_insert h1] at this
    exact mem_filter.2 ⟨this, by simp [h1, (hlt z hz).ne]⟩
  refine ⟨V.erase y, A, B, hc, hAsub, ?_, ?_, hBsub, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK i hi j hj hjK hij
    obtain ⟨h1, h2⟩ := mem_filter.1 hK
    refine mem_filter.2 ⟨hup K h1 i hi j (mem_of_mem_erase hj) hjK hij, ?_⟩
    simp [h2, (hlt j hj).ne]
  · intro K hK K' hK'
    exact hint K (mem_filter.1 hK).1 K' (mem_filter.1 hK').1
  · intro K hK i hi j hj hjK hij
    obtain ⟨h1, h2⟩ := (memB K).1 hK
    have hiy : i ≠ y := fun h => h1 (h ▸ hi)
    have := hup _ h2 i (mem_insert_of_mem hi) j (mem_of_mem_erase hj)
      (by simp [hjK, (ne_of_mem_erase hj)]) hij
    refine (memB _).2 ⟨by simp [h1, (hlt j hj).ne], ?_⟩
    rw [erase_insert_of_ne hiy.symm, Finset.insert_comm] at this
    exact this
  · intro K hK K' hK'
    by_contra hcon
    have c1 := (mem_powersetCard.1 (hBsub hK)).2
    have c2 := (mem_powersetCard.1 (hBsub hK')).2
    obtain ⟨h1, h2⟩ := (memB K).1 hK
    obtain ⟨h1', h2'⟩ := (memB K').1 hK'
    have h3 := hint _ h2 _ h2'
    rw [← insert_inter_distrib, card_insert_of_notMem (by simp [h1])] at h3
    have h4 := card_union_add_card_inter K K'
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ V.erase y, z ∉ K ∪ K' :=
      exists_mem_notMem_of_card_lt_card (by omega)
    have h5 := lift K' hK' z hz (fun h => hz' (mem_union_right _ h))
    have h6 := hint _ h2 _ (mem_filter.1 h5).1
    have h7 : insert y K ∩ insert z K' = K ∩ K' := by
      have hyz := (hlt z hz).ne
      ext x
      simp only [mem_inter, mem_insert, mem_union] at *
      grind
    rw [h7] at h6
    exact hcon h6
  · have h1 : B.card = (H.filter (fun K => y ∈ K)).card := by
      apply card_image_of_injOn
      intro K hK K' hK' h
      simp only [coe_filter, Set.mem_ofPred_eq] at hK hK' h
      rw [← insert_erase hK.2, h, insert_erase hK'.2]
    rw [h1, add_comm]
    exact (card_filter_add_card_filter_not _).symm
  · intro e
    have h1 : ((Lost (V.erase y) e A).image (insert y)).card = (Lost (V.erase y) e A).card := by
      apply card_image_of_injOn
      intro K hK K' hK' h
      have hK := (mem_powersetCard.1 (mem_filter.1 hK).1).1
      have hK' := (mem_powersetCard.1 (mem_filter.1 hK').1).1
      have e1 : y ∉ K := fun h => notMem_erase _ _ (hK h)
      have e2 : y ∉ K' := fun h => notMem_erase _ _ (hK' h)
      change insert y K = insert y K' at h
      rw [← erase_insert e1, h, erase_insert e2]
    rw [← h1, ← card_union_of_disjoint]
    · apply card_le_card
      intro J hJ
      rcases mem_union.1 hJ with hJ | hJ
      · obtain ⟨h2, K, hK, h3⟩ := mem_filter.1 hJ
        obtain ⟨h4, h5⟩ := mem_powersetCard.1 h2
        exact mem_filter.2 ⟨mem_powersetCard.2 ⟨h4.trans (erase_subset _ _), h5⟩, K,
          (mem_filter.1 hK).1, h3⟩
      · obtain ⟨J, hJ2, rfl⟩ := mem_image.1 hJ
        obtain ⟨h2, K, hK, h3⟩ := mem_filter.1 hJ2
        obtain ⟨h4, h5⟩ := mem_powersetCard.1 h2
        have e1 : y ∉ J := fun h => notMem_erase _ _ (h4 h)
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hyV (h4.trans (erase_subset _ _)),
          by rw [card_insert_of_notMem e1, h5]⟩, K, (mem_filter.1 hK).1, ?_⟩
        exact disjoint_insert_left.2 ⟨(mem_filter.1 hK).2, h3⟩
    · rw [disjoint_left]
      intro J hJ hJ'
      obtain ⟨J', _, rfl⟩ := mem_image.1 hJ'
      have := (mem_powersetCard.1 (mem_filter.1 hJ).1).1 (mem_insert_self y J')
      exact notMem_erase _ _ this
  · intro e he
    apply card_le_card
    intro J hJ
    obtain ⟨h2, K, hK, h3⟩ := mem_filter.1 hJ
    obtain ⟨h4, h5⟩ := mem_powersetCard.1 h2
    have c1 := (mem_powersetCard.1 (hBsub hK)).2
    have h6 := card_union_le J K
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ V.erase y, z ∉ J ∪ K :=
      exists_mem_notMem_of_card_lt_card (by omega)
    refine mem_filter.2 ⟨h2, insert z K, lift K hK z hz (fun h => hz' (mem_union_right _ h)), ?_⟩
    exact disjoint_insert_right.2 ⟨fun h => hz' (mem_union_left _ h), h3⟩

lemma shadow0 (m : ℕ) : ∀ (V : Finset ℕ) (d t : ℕ) (H : Finset (Finset ℕ)), V.card = m → 1 ≤ t →
    H ⊆ V.powersetCard (d + t) → Up V H → (∀ K ∈ H, ∀ K' ∈ H, t ≤ (K ∩ K').card) →
    2 * d + t ≤ m → H.card ≤ (Lost V d H).card := by
  induction m with
  | zero => intro V d t H _ ht _ _ _ h; omega
  | succ m ih =>
    intro V d t H hm ht hH hup hint hd
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · -- all members are equal
      rcases H.eq_empty_or_nonempty with rfl | ⟨K, hK⟩
      · simp
      · have h1 : H ⊆ {K} := by
          intro K' hK'
          have c1 := (mem_powersetCard.1 (hH hK)).2
          have c2 := (mem_powersetCard.1 (hH hK')).2
          have h2 := hint K hK K' hK'
          have h3 : K ∩ K' = K := eq_of_subset_of_card_le inter_subset_left (by omega)
          have h4 : K ∩ K' = K' := eq_of_subset_of_card_le inter_subset_right (by omega)
          exact mem_singleton.2 (h4.symm.trans h3)
        have h2 := card_le_card h1
        have h3 : 0 < (Lost V 0 H).card :=
          card_pos.2 ⟨∅, mem_filter.2 ⟨by simp, K, hK, disjoint_empty_left _⟩⟩
        simp at h2; omega
    · rcases Nat.eq_or_lt_of_le hd with h | h
      · exact lost_compl V (d + t) d H hH (by omega)
      · obtain ⟨V', A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          split_step V d t H ht hH hup hint (by omega)
        obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        have a1 := ih V' (d + 1) t A (by omega) ht h2 h3 h4 (by omega)
        have a2 := ih V' d t B (by omega) ht (by convert h5 using 2; omega) h6 h7 (by omega)
        have a3 := h9 d
        have a4 := h10 d (by omega)
        omega

lemma shadow1 (m : ℕ) : ∀ (V : Finset ℕ) (d t : ℕ) (H : Finset (Finset ℕ)), V.card = m → 1 ≤ t →
    H ⊆ V.powersetCard (d + t) → Up V H → (∀ K ∈ H, ∀ K' ∈ H, t ≤ (K ∩ K').card) →
    2 * d + t + 1 ≤ m → (m - (d + t)) * H.card ≤ (d + 1) * (Lost V (d + 1) H).card := by
  induction m with
  | zero => intro V d t H _ ht _ _ _ h; omega
  | succ m ih =>
    intro V d t H hm ht hH hup hint hd
    rcases Nat.eq_or_lt_of_le hd with h | h
    · have := lost_compl V (d + t) (d + 1) H hH (by omega)
      have e : m + 1 - (d + t) = d + 1 := by omega
      rw [e]; exact Nat.mul_le_mul_left _ this
    · obtain ⟨V', A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        split_step V d t H ht hH hup hint (by omega)
      have a1 := ih V' d t A (by omega) ht h2 h3 h4 (by omega)
      have a2 := shadow0 m V' d t A (by omega) ht h2 h3 h4 (by omega)
      have a3 := h9 d
      have a4 := h10 d le_rfl
      have a5 : (m + 1 - (d + t)) * B.card ≤ d * (Lost V' d B).card := by
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · have : B = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro K hK
            have c1 := (mem_powersetCard.1 (h5 hK)).2
            have c2 := h7 K hK K hK
            rw [inter_self] at c2; omega
          simp [this]
        · obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
          have := ih V' d t B (by omega) ht (by convert h5 using 2; omega) h6 h7 (by omega)
          have e : m - (d + t) = m + 1 - (d + 1 + t) := by omega
          rwa [e] at this
      obtain ⟨q, hq⟩ : ∃ q, m + 1 - (d + t) = q + 1 := ⟨m - (d + t), by omega⟩
      have hq' : m - (d + t) = q := by omega
      rw [hq] at a5 ⊢
      rw [hq'] at a1
      rw [h8]
      nlinarith [Nat.mul_le_mul_left d a4, Nat.mul_le_mul_left (d+1) a3]

/-- Pairs `(a, C)` with `a ∈ V`, `C ⊆ V`, `|C| = s`, `a ∉ C`. -/
def Flags (s : ℕ) (V : Finset ℕ) : Finset (ℕ × Finset ℕ) :=
  (V ×ˢ V.powersetCard s).filter (fun p => p.1 ∉ p.2)

/-- Opposition, expressed for the complements. -/
def Opp (p q : ℕ × Finset ℕ) : Prop := (∀ x, x ∈ p.2 → x ∉ q.2) ∧ p.1 ∈ q.2 ∧ q.1 ∈ p.2

/-- No two members of `F` are opposite. -/
def Ind (F : Finset (ℕ × Finset ℕ)) : Prop := ∀ p ∈ F, ∀ q ∈ F, ¬ Opp p q

lemma mem_Flags {s : ℕ} {V : Finset ℕ} {a : ℕ} {C : Finset ℕ} :
    (a, C) ∈ Flags s V ↔ a ∈ V ∧ C ⊆ V ∧ C.card = s ∧ a ∉ C := by
  simp [Flags, mem_powersetCard, and_assoc]

/-- The shift: marks move from `j` to `i`, sets from `i` to `j`. -/
def sh (i j : ℕ) (p : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
  (if p.1 = j then i else p.1, if i ∈ p.2 ∧ j ∉ p.2 then insert j (p.2.erase i) else p.2)

lemma sh_mem {s : ℕ} {V : Finset ℕ} {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j)
    {p : ℕ × Finset ℕ} (hp : p ∈ Flags s V) : sh i j p ∈ Flags s V := by
  obtain ⟨a, C⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := mem_Flags.1 hp
  unfold sh
  refine mem_Flags.2 ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; split_ifs <;> assumption
  · dsimp only; split_ifs
    · exact insert_subset hj ((erase_subset _ _).trans h2)
    · exact h2
  · dsimp only; split_ifs with h
    · rw [card_insert_of_notMem (by simp [h.2]), card_erase_add_one h.1, h3]
    · exact h3
  · dsimp only
    split_ifs <;> (try simp only [mem_insert, mem_erase]) <;> grind

lemma mem_sh (i j x : ℕ) (hij : i ≠ j) (p : ℕ × Finset ℕ) : x ∈ (sh i j p).2 ↔
    if i ∈ p.2 ∧ j ∉ p.2 then (x = j ∨ (x ≠ i ∧ x ∈ p.2)) else x ∈ p.2 := by
  unfold sh; dsimp only; split_ifs <;> simp

lemma sh_fst (i j : ℕ) (p : ℕ × Finset ℕ) : (sh i j p).1 = if p.1 = j then i else p.1 := rfl

lemma sh_both {i j : ℕ} (hij : i ≠ j) {p q : ℕ × Finset ℕ} (hp : p.1 ∉ p.2) (hq : q.1 ∉ q.2)
    (h : Opp (sh i j p) (sh i j q)) : Opp p q := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [mem_sh i j _ hij, sh_fst] at h1 h2 h3
  have hi := h1 i
  have hj := h1 j
  refine ⟨fun x hx hx' => ?_, ?_, ?_⟩
  · have hx1 := h1 x
    grind
  · grind
  · grind

lemma sh_one {i j : ℕ} (hij : i ≠ j) {p q : ℕ × Finset ℕ} (hp : p.1 ∉ p.2) (hq : q.1 ∉ q.2)
    (h : Opp p (sh i j q)) : Opp p q ∨ Opp (sh i j p) q := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [mem_sh i j _ hij, sh_fst] at h1 h2 h3
  have hi := h1 i
  have hj := h1 j
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c1, c2⟩ := hcon
  simp only [Opp, mem_sh i j _ hij, sh_fst] at c1 c2
  by_cases d : ∀ x, x ∈ p.2 → x ∉ q.2
  · grind
  · push Not at d
    obtain ⟨x, hx, hx'⟩ := d
    have hx1 := h1 x
    have : x = i := by grind
    subst this
    apply c2
    refine ⟨fun y hy hy' => ?_, ?_, ?_⟩
    · have hy1 := h1 y
      grind
    · grind
    · grind

lemma sh_inj {i j : ℕ} (hij : i ≠ j) {p q : ℕ × Finset ℕ} (hp : p.1 ∉ p.2) (hq : q.1 ∉ q.2)
    (hp' : sh i j p ≠ p) (hq' : sh i j q ≠ q) (h : sh i j p = sh i j q) : p = q := by
  have e1 := congrArg Prod.fst h
  have e2 : ∀ x, x ∈ (sh i j p).2 ↔ x ∈ (sh i j q).2 := by rw [h]; simp
  have np : p.1 = j ∨ (i ∈ p.2 ∧ j ∉ p.2) := by
    by_contra hc
    push Not at hc
    exact hp' (by ext1 <;> simp [sh] <;> grind)
  have nq : q.1 = j ∨ (i ∈ q.2 ∧ j ∉ q.2) := by
    by_contra hc
    push Not at hc
    exact hq' (by ext1 <;> simp [sh] <;> grind)
  simp only [mem_sh i j _ hij, sh_fst] at e1 e2
  have ei := e2 i
  have ej := e2 j
  have f1 : p.1 = q.1 := by grind
  apply Prod.ext f1
  ext x
  have ex := e2 x
  grind

/-- `F` is stable under all shifts inside `V`. -/
def Shifted (V : Finset ℕ) (F : Finset (ℕ × Finset ℕ)) : Prop :=
  ∀ p ∈ F, ∀ i ∈ V, ∀ j ∈ V, i < j → sh i j p ∈ F

/-- The potential decreased by shifts. -/
def pot (p : ℕ × Finset ℕ) : ℤ := (p.1 : ℤ) - ∑ x ∈ p.2, (x : ℤ)

lemma pot_sh {i j : ℕ} (hij : i < j) (p : ℕ × Finset ℕ) (h : sh i j p ≠ p) :
    pot (sh i j p) < pot p := by
  obtain ⟨a, C⟩ := p
  have hij' : (i : ℤ) < j := by exact_mod_cast hij
  unfold pot sh at *
  dsimp only at *
  by_cases h1 : a = j <;> by_cases h2 : i ∈ C ∧ j ∉ C
  · have := Finset.sum_erase_add C (fun x => (x : ℤ)) h2.1
    rw [if_pos h1, if_pos h2, sum_insert (by simp [h2.2])]
    subst h1; linarith
  · rw [if_pos h1, if_neg h2]; subst h1; linarith
  · have := Finset.sum_erase_add C (fun x => (x : ℤ)) h2.1
    rw [if_neg h1, if_pos h2, sum_insert (by simp [h2.2])]
    linarith
  · rw [if_neg h1, if_neg h2] at h; exact absurd rfl h

lemma exists_shifted (s : ℕ) (V : Finset ℕ) (F : Finset (ℕ × Finset ℕ)) (hF : F ⊆ Flags s V)
    (hI : Ind F) : ∃ F' ⊆ Flags s V, Ind F' ∧ F'.card = F.card ∧ Shifted V F' := by
  classical
  obtain ⟨M, hM, hmin⟩ := exists_min_image
    ((Flags s V).powerset.filter (fun M => Ind M ∧ M.card = F.card))
    (fun M => ∑ p ∈ M, pot p) ⟨F, by simp [hF, hI]⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hM
  rw [mem_powerset] at h1
  refine ⟨M, h1, h2, h3, ?_⟩
  by_contra hcon
  unfold Shifted at hcon
  push Not at hcon
  obtain ⟨p, hp, i, hi, j, hj, hij, hpn⟩ := hcon
  have nm : ∀ q ∈ M, q.1 ∉ q.2 := fun q hq => (mem_filter.1 (h1 hq)).2
  let c : ℕ × Finset ℕ → ℕ × Finset ℕ := fun q => if sh i j q ∈ M then q else sh i j q
  have cinj : Set.InjOn c M := by
    intro q hq q' hq' h
    simp only [c] at h
    split_ifs at h with a b b
    · exact h
    · exact absurd (h ▸ hq) b
    · exact absurd (h ▸ hq') a
    · exact sh_inj hij.ne (nm q hq) (nm q' hq') (fun e => a (e.symm ▸ hq))
        (fun e => b (e.symm ▸ hq')) h
  have hsub : M.image c ∈ (Flags s V).powerset.filter (fun M => Ind M ∧ M.card = F.card) := by
    refine mem_filter.2 ⟨mem_powerset.2 ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
      simp only [c]
      split_ifs
      · exact h1 hq
      · exact sh_mem hi hj hij.ne (h1 hq)
    · intro x hx x' hx' ho
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hx'
      have symm : ∀ a b, Opp a b → Opp b a := fun a b ⟨u, v, w⟩ =>
        ⟨fun x hx hx' => u x hx' hx, w, v⟩
      simp only [c] at ho
      split_ifs at ho with a b b
      · exact h2 _ hq _ hq' ho
      · rcases sh_one hij.ne (nm q hq) (nm q' hq') ho with h | h
        · exact h2 _ hq _ hq' h
        · exact h2 _ a _ hq' h
      · rcases sh_one hij.ne (nm q' hq') (nm q hq) (symm _ _ ho) with h | h
        · exact h2 _ hq' _ hq h
        · exact h2 _ b _ hq h
      · exact h2 _ hq _ hq' (sh_both hij.ne (nm q hq) (nm q' hq') ho)
    · rw [card_image_of_injOn cinj, h3]
  have h4 := hmin _ hsub
  rw [sum_image cinj] at h4
  refine absurd h4 (not_le.2 (sum_lt_sum ?_ ⟨p, hp, ?_⟩))
  · intro q hq
    simp only [c]
    split_ifs with a
    · exact le_rfl
    · exact (pot_sh hij q (fun e => a (e.symm ▸ hq))).le
  · simp only [c, if_neg hpn]
    exact pot_sh hij p (fun e => hpn (e.symm ▸ hp))

/-! ### The peeling step -/

/-- Links of the smallest point `y` as a mark. -/
def Gf (F : Finset (ℕ × Finset ℕ)) (X : Finset ℕ) (r y a : ℕ) : Finset (Finset ℕ) :=
  (X.powersetCard r).filter (fun K => (y, insert a K) ∈ F)

lemma mem_Gf {F : Finset (ℕ × Finset ℕ)} {X : Finset ℕ} {r y a : ℕ} {K : Finset ℕ} :
    K ∈ Gf F X r y a ↔ (K ⊆ X ∧ K.card = r) ∧ (y, insert a K) ∈ F := by
  simp [Gf, mem_powersetCard]

lemma peel_count (r : ℕ) (V : Finset ℕ) (F : Finset (ℕ × Finset ℕ)) (hF : F ⊆ Flags (r + 1) V)
    (y : ℕ) (hy : y ∈ V) :
    ∃ F3 ⊆ F, F3 ⊆ Flags (r + 1) (V.erase y) ∧
      (r + 1) * F.card = (r + 1) * F3.card +
        ∑ a ∈ V.erase y, ((Gf F ((V.erase y).erase a) r y a).card
          + (r + 1) * (Gf F ((V.erase y).erase a) r a y).card) := by
  set F1 := F.filter (fun p => p.1 = y) with hF1
  set F2 := F.filter (fun p => p.1 ≠ y ∧ y ∈ p.2) with hF2
  set F3 := F.filter (fun p => p.1 ≠ y ∧ y ∉ p.2) with hF3
  have hcard : F.card = F1.card + F2.card + F3.card := by
    rw [← card_filter_add_card_filter_not (s := F) (fun p => p.1 = y), add_assoc]
    congr 1
    rw [← card_filter_add_card_filter_not
      (s := F.filter (fun p => ¬ p.1 = y)) (fun p => y ∈ p.2), filter_filter, filter_filter]
  have h2 : F2.card = ∑ a ∈ V.erase y, (Gf F ((V.erase y).erase a) r a y).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := V.erase y)]
    · refine sum_congr rfl (fun a ha => ?_)
      refine card_nbij' (fun p => p.2.erase y) (fun K => (a, insert y K)) ?_ ?_ ?_ ?_
      · rintro ⟨b, C⟩ hp
        simp only [hF2, coe_filter, mem_filter, Set.mem_ofPred_eq] at hp
        obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := hp
        obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (hF h1)
        refine mem_coe.2 (mem_Gf.2 ⟨⟨?_, ?_⟩, ?_⟩)
        · intro x hx
          obtain ⟨u, v⟩ := mem_erase.1 hx
          exact mem_erase.2 ⟨fun e => q4 (e ▸ v), mem_erase.2 ⟨u, q2 v⟩⟩
        · rw [card_erase_of_mem h3, q3]; rfl
        · rw [insert_erase h3]; exact h1
      · intro K hK
        obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Gf.1 (mem_coe.1 hK)
        simp only [hF2, coe_filter, mem_filter, Set.mem_ofPred_eq]
        exact ⟨⟨h3, ne_of_mem_erase ha, mem_insert_self _ _⟩, trivial⟩
      · rintro ⟨b, C⟩ hp
        simp only [hF2, coe_filter, mem_filter, Set.mem_ofPred_eq] at hp
        obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := hp
        simp [insert_erase h3]
      · intro K hK
        obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Gf.1 (mem_coe.1 hK)
        exact erase_insert (fun h => by simpa using h1 h)
    · rintro ⟨a, C⟩ hp
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
      exact mem_erase.2 ⟨h2, (mem_Flags.1 (hF h1)).1⟩
  have h1 : (r + 1) * F1.card = ∑ a ∈ V.erase y, (Gf F ((V.erase y).erase a) r y a).card := by
    have e1 : (r + 1) * F1.card = ∑ p ∈ F1, ((V.erase y).filter (fun a => a ∈ p.2)).card := by
      rw [sum_const_nat (m := r + 1), mul_comm]
      rintro ⟨b, C⟩ hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (hF h1)
      dsimp only at h2 ⊢
      subst h2
      rw [← q3]
      congr 1
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨⟨fun e => q4 (e ▸ h), q2 h⟩, h⟩⟩
    rw [e1]
    have e2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F1) (t := V.erase y)
      (fun p a => a ∈ p.2)
    unfold bipartiteAbove bipartiteBelow at e2
    rw [e2]
    refine sum_congr rfl (fun a ha => ?_)
    refine card_nbij' (fun p => p.2.erase a) (fun K => (y, insert a K)) ?_ ?_ ?_ ?_
    · rintro ⟨b, C⟩ hp
      simp only [hF1, coe_filter, mem_filter, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨h1, rfl⟩, h3⟩ := hp
      obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (hF h1)
      refine mem_coe.2 (mem_Gf.2 ⟨⟨?_, ?_⟩, ?_⟩)
      · intro x hx
        obtain ⟨u, v⟩ := mem_erase.1 hx
        exact mem_erase.2 ⟨u, mem_erase.2 ⟨fun e => q4 (e ▸ v), q2 v⟩⟩
      · rw [card_erase_of_mem h3, q3]; rfl
      · rw [insert_erase h3]; exact h1
    · intro K hK
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Gf.1 (mem_coe.1 hK)
      simp only [hF1, coe_filter, mem_filter, Set.mem_ofPred_eq]
      exact ⟨⟨h3, trivial⟩, mem_insert_self _ _⟩
    · rintro ⟨b, C⟩ hp
      simp only [hF1, coe_filter, mem_filter, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨h1, rfl⟩, h3⟩ := hp
      simp [insert_erase h3]
    · intro K hK
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Gf.1 (mem_coe.1 hK)
      exact erase_insert (fun h => by simpa using h1 h)
  refine ⟨F3, filter_subset _ _, ?_, ?_⟩
  · rintro ⟨a, C⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
    obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (hF h1)
    exact mem_Flags.2 ⟨mem_erase.2 ⟨h2, q1⟩, subset_erase.2 ⟨q2, h3⟩, q3, q4⟩
  · rw [sum_add_distrib, ← h1, ← mul_sum, ← h2, hcard]; ring

/-- Properties of the links for a shifted independent `F`. -/
lemma link_props (r : ℕ) (V : Finset ℕ) (F : Finset (ℕ × Finset ℕ)) (hF : F ⊆ Flags (r + 1) V)
    (hI : Ind F) (hS : Shifted V F) (y : ℕ) (hy : y ∈ V) (hmin : ∀ x ∈ V.erase y, y < x)
    (a : ℕ) (ha : a ∈ V.erase y) :
    Gf F ((V.erase y).erase a) r a y ⊆ Gf F ((V.erase y).erase a) r y a ∧
    (∀ K ∈ Gf F ((V.erase y).erase a) r a y, ∀ J ∈ Gf F ((V.erase y).erase a) r y a,
      ¬ Disjoint J K) ∧
    Up ((V.erase y).erase a) (Gf F ((V.erase y).erase a) r a y) ∧
    Up ((V.erase y).erase a) (Gf F ((V.erase y).erase a) r y a) := by
  have hya := hmin a ha
  have haV := mem_of_mem_erase ha
  have nX : ∀ K : Finset ℕ, K ⊆ (V.erase y).erase a → a ∉ K ∧ y ∉ K := fun K hK =>
    ⟨fun h => by simpa using hK h, fun h => by simpa using hK h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Gf.1 hK
    obtain ⟨n1, n2⟩ := nX K h1
    refine mem_Gf.2 ⟨⟨h1, h2⟩, ?_⟩
    have := hS _ h3 y hy a haV hya
    simpa [sh, n1, n2, hya.ne, hya.ne'] using this
  · intro K hK J hJ hd
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Gf.1 hK
    obtain ⟨⟨h1', h2'⟩, h3'⟩ := mem_Gf.1 hJ
    obtain ⟨n1, n2⟩ := nX K h1
    obtain ⟨n1', n2'⟩ := nX J h1'
    refine hI _ h3 _ h3' ⟨?_, mem_insert_self _ _, mem_insert_self _ _⟩
    intro x hx hx'
    rw [disjoint_left] at hd
    have := @hd x
    simp only [mem_insert] at hx hx'
    grind
  all_goals
    intro K hK i hi j hj hjK hij
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Gf.1 hK
    obtain ⟨n1, n2⟩ := nX K h1
    obtain ⟨ja, hj'⟩ := mem_erase.1 hj
    obtain ⟨jy, jV⟩ := mem_erase.1 hj'
    have ia : i ≠ a := fun e => n1 (e ▸ hi)
    have iy : i ≠ y := fun e => n2 (e ▸ hi)
    have iV : i ∈ V := mem_of_mem_erase (mem_of_mem_erase (h1 hi))
    refine mem_Gf.2 ⟨⟨insert_subset hj ((erase_subset _ _).trans h1), ?_⟩, ?_⟩
    · rw [card_insert_of_notMem (by simp [hjK]), card_erase_add_one hi, h2]
    · have := hS _ h3 i iV j jV hij
      simpa [sh, hi, hjK, ja, jy, ja.symm, jy.symm, ia, iy, ia.symm, iy.symm,
        erase_insert_of_ne, Finset.insert_comm] using this

lemma card_le_lost (X : Finset ℕ) (r : ℕ) (G H : Finset (Finset ℕ)) (hG : G ⊆ X.powersetCard r)
    (hc : ∀ K ∈ H, ∀ J ∈ G, ¬ Disjoint J K) :
    G.card + (Lost X r H).card ≤ X.card.choose r := by
  rw [← card_powersetCard, ← card_union_of_disjoint]
  · exact card_le_card (union_subset hG (filter_subset _ _))
  · rw [disjoint_left]
    intro J hJ hJ'
    obtain ⟨_, K, hK, h⟩ := mem_filter.1 hJ'
    exact hc K hK J hJ h

lemma weighted1 (X : Finset ℕ) (r : ℕ) (hr : 1 ≤ r) (G H : Finset (Finset ℕ))
    (hG : G ⊆ X.powersetCard r) (hHG : H ⊆ G) (hc : ∀ K ∈ H, ∀ J ∈ G, ¬ Disjoint J K)
    (hup : Up X H) (hX : (r + 2) * r ≤ X.card) :
    G.card + (r + 1) * H.card ≤ X.card.choose r := by
  have h1 := card_le_lost X r G H hG hc
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  have h2 := shadow1 X.card X d 1 H rfl le_rfl (hHG.trans hG) hup
    (fun K hK K' hK' => by
      have := hc K hK K' (hHG hK')
      rw [disjoint_iff_inter_eq_empty, ← ne_eq, ← nonempty_iff_ne_empty, inter_comm] at this
      exact card_pos.2 this) (by nlinarith)
  have h3 : (d + 1) * (d + 2) ≤ X.card - (d + 1) := by
    apply Nat.le_sub_of_add_le; nlinarith
  have h4 : (d + 1) * ((d + 2) * H.card) ≤ (d + 1) * (Lost X (d + 1) H).card := by
    rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ h3).trans h2
  have h5 := Nat.le_of_mul_le_mul_left h4 (by omega)
  have h6 : (d + 1 + 1) * H.card = (d + 2) * H.card := rfl
  omega

lemma sum_choose_eq (n r : ℕ) : (n + 1) * n.choose r = (r + 1) * (n + 1).choose (r + 1) := by
  have := Nat.add_one_mul_choose_eq n r
  rw [this, mul_comm]

lemma erase_min (V : Finset ℕ) (h : V.Nonempty) :
    ∃ y ∈ V, ∀ x ∈ V.erase y, y < x :=
  ⟨V.min' h, min'_mem _ _, fun z hz =>
    lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hz)) (ne_of_mem_erase hz).symm⟩

/-- `Bd s n m`: independent sets of flags on `n` points have at most `m` elements. -/
def Bd (s n m : ℕ) : Prop :=
  ∀ V : Finset ℕ, V.card = n → ∀ F ⊆ Flags s V, Ind F → F.card ≤ m

lemma step1 (r n m : ℕ) (hr : 1 ≤ r) (hn : (r + 1) ^ 2 ≤ n) (h : Bd (r + 1) n m) :
    Bd (r + 1) (n + 1) (m + n.choose (r + 1)) := by
  intro V hV F0 hF0 hI0
  obtain ⟨F, hF, hI, hcard, hS⟩ := exists_shifted (r + 1) V F0 hF0 hI0
  rw [← hcard]
  obtain ⟨y, hy, hmin⟩ := erase_min V (card_pos.1 (by omega))
  obtain ⟨F3, h31, h32, h33⟩ := peel_count r V F hF y hy
  have hc : (V.erase y).card = n := by rw [card_erase_of_mem hy, hV]; rfl
  have b3 := h _ hc F3 h32 (fun p hp q hq => hI p (h31 hp) q (h31 hq))
  have hn1 : 1 ≤ n := by nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have b : ∀ a ∈ V.erase y, (Gf F ((V.erase y).erase a) r y a).card
          + (r + 1) * (Gf F ((V.erase y).erase a) r a y).card ≤ k.choose r := by
    intro a ha
    obtain ⟨p1, p2, p3, _⟩ := link_props r V F hF hI hS y hy hmin a ha
    have hc' : ((V.erase y).erase a).card = k := by rw [card_erase_of_mem ha, hc]; rfl
    have := weighted1 ((V.erase y).erase a) r hr _ _ (filter_subset _ _) p1 p2 p3
      (by rw [hc']; nlinarith)
    rwa [hc'] at this
  have b' := sum_le_card_nsmul _ _ _ b
  rw [hc, smul_eq_mul, sum_choose_eq] at b'
  refine Nat.le_of_mul_le_mul_left (?_ : (r + 1) * _ ≤ (r + 1) * _) (Nat.succ_pos r)
  rw [h33, mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ b3) b'

/-! ### The middle range -/

lemma disj_filter_card (Y K : Finset ℕ) (e : ℕ) (hK : K ⊆ Y) :
    ((Y.powersetCard e).filter (fun J => Disjoint J K)).card = (Y.card - K.card).choose e := by
  have : (Y.powersetCard e).filter (fun J => Disjoint J K) = (Y \ K).powersetCard e := by
    ext J
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  rw [this, card_powersetCard, card_sdiff_of_subset hK]

/-- Double counting disjoint pairs. -/
lemma lost_count (Y : Finset ℕ) (q M : ℕ) (G : Finset (Finset ℕ))
    (hG : G ⊆ Y.powersetCard (q + 1)) (hM : Y.card = M + q + 1) (hq : q ≤ M) :
    (q + 1) * G.card ≤ (M + 1) * (Lost Y q G).card := by
  have h := card_mul_le_card_mul (s := G) (t := Lost Y q G) (fun K J => Disjoint J K)
    (m := M.choose q) (n := (M + 1).choose (q + 1)) ?_ ?_
  · have e := sum_choose_eq M q
    have pos : 0 < M.choose q := Nat.choose_pos hq
    refine Nat.le_of_mul_le_mul_left (?_ : M.choose q * _ ≤ M.choose q * _) pos
    calc M.choose q * ((q + 1) * G.card) = (q + 1) * (G.card * M.choose q) := by ring
      _ ≤ (q + 1) * ((Lost Y q G).card * (M + 1).choose (q + 1)) := Nat.mul_le_mul_left _ h
      _ = (Lost Y q G).card * ((q + 1) * (M + 1).choose (q + 1)) := by ring
      _ = M.choose q * ((M + 1) * (Lost Y q G).card) := by rw [← e]; ring
  · intro K hK
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (hG hK)
    have e := disj_filter_card Y K q h1
    rw [h2, hM, show M + q + 1 - (q + 1) = M by omega] at e
    rw [← e]
    apply card_le_card
    intro J hJ
    obtain ⟨a, b⟩ := mem_filter.1 hJ
    exact mem_filter.2 ⟨mem_filter.2 ⟨a, K, hK, b⟩, b⟩
  · intro J hJ
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (mem_filter.1 hJ).1
    have e := disj_filter_card Y J (q + 1) h1
    rw [h2, hM, show M + q + 1 - q = M + 1 by omega] at e
    rw [← e]
    apply card_le_card
    intro K hK
    obtain ⟨a, b⟩ := mem_filter.1 hK
    exact mem_filter.2 ⟨hG a, b.symm⟩

/-- The numerical inequality of the middle range (`r = d + 2`, `s = d + 3`, `M = m + 1`). -/
lemma numeric (d m h0 g0 lh lg : ℚ) (hd : 0 ≤ d) (hh0 : 0 ≤ h0)
    (h1 : (d + 1) * lh ≥ m * h0) (h2 : (m + 1) * lg ≥ (d + 2) * g0) (h3 : lh ≤ lg)
    (hm1 : 2 * d + 4 ≤ m) (hm2 : m ≤ (d + 2) ^ 2 + (d + 2) - 2) :
    (m + 1) * g0 + (m + 1) * (d + 3) * h0 + (d + 3) * h0
      ≤ (m + 1) * lh + (m + 1) * (d + 3) * lg := by
  have p1 : 0 < d + 1 := by linarith
  have p2 : 0 < d + 2 := by linarith
  have pm : 0 < m + 1 := by linarith
  -- multiply by (d+2)(d+1)
  have c0 : 0 ≤ (d + 2) * (d + 3) - (m + 1) := by nlinarith
  have s1 : (d + 2) * ((m + 1) * g0) ≤ (m + 1) * ((m + 1) * lg) := by nlinarith
  have s2 : ((d + 2) * (d + 3) - (m + 1)) * lh ≤ ((d + 2) * (d + 3) - (m + 1)) * lg :=
    mul_le_mul_of_nonneg_left h3 c0
  have c1 : 0 ≤ (d + 2) * (d + 4) - (m + 1) := by nlinarith
  have s3 : ((d + 2) * (d + 4) - (m + 1)) * (m * h0) ≤
      ((d + 2) * (d + 4) - (m + 1)) * ((d + 1) * lh) := mul_le_mul_of_nonneg_left h1 c1
  have quad : ((d + 2) * (d + 4) - (m + 1)) * m ≥
      (d + 2) * (d + 1) * (d + 3) + 2 * (d + 3) * (d + 1) := by
    have : 0 ≤ ((d + 2) ^ 2 + (d + 2) - 1 - (m + 1)) * ((m + 1) - (d + 4)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have quad2 : (m + 1) * (((d + 2) * (d + 4) - (m + 1)) * m) ≥
      (d + 2) * (d + 1) * (d + 3) * (m + 2) := by
    have := mul_le_mul_of_nonneg_left quad pm.le
    have e : (m + 1) * (2 * (d + 3) * (d + 1)) ≥ (d + 2) * (d + 1) * (d + 3) := by
      have : 0 ≤ (d + 1) * (d + 3) * (2 * (m + 1) - (d + 2)) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    nlinarith
  have quad3 := mul_le_mul_of_nonneg_right quad2 hh0
  have s4 := mul_le_mul_of_nonneg_left s3 pm.le
  -- combine
  have t1 : (d + 1) * ((d + 2) * ((m + 1) * g0)) ≤ (d + 1) * ((m + 1) * ((m + 1) * lg)) :=
    mul_le_mul_of_nonneg_left s1 p1.le
  have t2 := mul_le_mul_of_nonneg_left s2 (mul_pos p1 pm).le
  have fin : (d + 2) * (d + 1) * ((m + 1) * g0 + (m + 1) * (d + 3) * h0 + (d + 3) * h0)
      ≤ (d + 2) * (d + 1) * ((m + 1) * lh + (m + 1) * (d + 3) * lg) := by
    linarith
  exact le_of_mul_le_mul_left fin (by positivity)

/-- Split a family of `(q+1)`-sets by a point `z`. -/
lemma split_point (X : Finset ℕ) (z q : ℕ) (hz : z ∈ X) (G : Finset (Finset ℕ))
    (hG : G ⊆ X.powersetCard (q + 1)) :
    G.card = (G.filter (fun K => z ∉ K)).card +
      (((X.erase z).powersetCard q).filter (fun J => insert z J ∈ G)).card := by
  rw [← card_filter_add_card_filter_not (s := G) (fun K => z ∉ K)]
  congr 1
  refine card_nbij' (fun K => K.erase z) (fun J => insert z J) ?_ ?_ ?_ ?_
  · intro K hK
    simp only [coe_filter, Set.mem_ofPred_eq, not_not] at hK
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (hG hK.1)
    refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨erase_subset_erase _ h1, ?_⟩, ?_⟩)
    · rw [card_erase_of_mem hK.2, h2]; rfl
    · rw [insert_erase hK.2]; exact hK.1
  · intro J hJ
    have := (mem_filter.1 (mem_coe.1 hJ)).2
    refine mem_coe.2 (mem_filter.2 ⟨this, ?_⟩)
    simp
  · intro K hK
    simp only [coe_filter, Set.mem_ofPred_eq, not_not] at hK
    exact insert_erase hK.2
  · intro J hJ
    have := (mem_powersetCard.1 (mem_filter.1 (mem_coe.1 hJ)).1).1
    exact erase_insert (fun h => by simpa using this h)

/-- The estimate for one mark `a ≠ z`, where `z` is the largest point. -/
lemma weighted2 (X : Finset ℕ) (d m z : ℕ) (hz : z ∈ X) (hzmax : ∀ x ∈ X.erase z, x < z)
    (G H : Finset (Finset ℕ)) (hG : G ⊆ X.powersetCard (d + 2)) (hHG : H ⊆ G)
    (hc : ∀ K ∈ H, ∀ J ∈ G, ¬ Disjoint J K) (hup : Up X H) (hupG : Up X G)
    (hX : X.card = m + d + 3) (hm1 : 2 * d + 4 ≤ m) (hm2 : m + 2 ≤ (d + 2) ^ 2 + (d + 2)) :
    (m + 1) * (G.card + (d + 3) * H.card) + (d + 3) * (H.filter (fun K => z ∉ K)).card
      ≤ (m + 1) * ((d + 4) * (m + d + 2).choose (d + 1)) := by
  set Y := X.erase z with hY
  have hYc : Y.card = m + d + 2 := by rw [hY, card_erase_of_mem hz, hX]; rfl
  set H0 := H.filter (fun K => z ∉ K) with hH0
  set G0 := G.filter (fun K => z ∉ K) with hG0
  have eG := split_point X z (d + 1) hz G hG
  have eH := split_point X z (d + 1) hz H (hHG.trans hG)
  rw [← hG0] at eG
  rw [← hH0] at eH
  set G1 := (Y.powersetCard (d + 1)).filter (fun J => insert z J ∈ G)
  set H1 := (Y.powersetCard (d + 1)).filter (fun J => insert z J ∈ H)
  have sG0 : G0 ⊆ Y.powersetCard (d + 1 + 1) := by
    intro K hK
    obtain ⟨h1, h2⟩ := mem_filter.1 hK
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 (hG h1)
    exact mem_powersetCard.2 ⟨subset_erase.2 ⟨h3, h2⟩, h4⟩
  have sHG0 : H0 ⊆ G0 := fun K hK =>
    mem_filter.2 ⟨hHG (mem_filter.1 hK).1, (mem_filter.1 hK).2⟩
  have c1 := card_le_lost Y (d + 1) G1 H0 (filter_subset _ _) (by
    intro K hK J hJ hd
    refine hc K (mem_filter.1 hK).1 _ (mem_filter.1 hJ).2 ?_
    exact disjoint_insert_left.2 ⟨(mem_filter.1 hK).2, hd⟩)
  have c2 := card_le_lost Y (d + 1) H1 G0 (filter_subset _ _) (by
    intro K hK J hJ hd
    refine hc _ (mem_filter.1 hJ).2 K (mem_filter.1 hK).1 ?_
    exact disjoint_insert_right.2 ⟨(mem_filter.1 hK).2, hd.symm⟩)
  have c3 : (Lost Y (d + 1) H0).card ≤ (Lost Y (d + 1) G0).card := by
    apply card_le_card
    intro J hJ
    obtain ⟨h1, K, h2, h3⟩ := mem_filter.1 hJ
    exact mem_filter.2 ⟨h1, K, sHG0 h2, h3⟩
  have c4 := lost_count Y (d + 1) m G0 sG0 (by omega) (by omega)
  have upH0 : Up Y H0 := by
    intro K hK i hi j hj hjK hij
    obtain ⟨h1, h2⟩ := mem_filter.1 hK
    refine mem_filter.2 ⟨hup K h1 i hi j (mem_of_mem_erase hj) hjK hij, ?_⟩
    simp [h2, (ne_of_mem_erase hj).symm]
  have int2 : ∀ K ∈ H0, ∀ K' ∈ H0, 2 ≤ (K ∩ K').card := by
    intro K hK K' hK'
    obtain ⟨h1, h2⟩ := mem_filter.1 hK
    obtain ⟨h1', h2'⟩ := mem_filter.1 hK'
    have h3 := hc K h1 K' (hHG h1')
    rw [not_disjoint_iff] at h3
    obtain ⟨x, hx', hx⟩ := h3
    have hxz : x < z := hzmax x (mem_erase.2 ⟨fun e => h2 (e ▸ hx),
      (mem_powersetCard.1 (hG (hHG h1))).1 hx⟩)
    have h4 := hc K h1 _ (hupG K' (hHG h1') x hx' z hz h2' hxz)
    rw [not_disjoint_iff] at h4
    obtain ⟨w, hw', hw⟩ := h4
    have hwz : w ≠ z := fun e => h2 (e ▸ hw)
    obtain ⟨w1, w2⟩ := mem_erase.1 ((mem_insert.1 hw').resolve_left hwz)
    exact one_lt_card.2 ⟨x, mem_inter.2 ⟨hx, hx'⟩, w, mem_inter.2 ⟨hw, w2⟩, w1.symm⟩
  have c5 := shadow1 Y.card Y d 2 H0 rfl (by omega) (sHG0.trans sG0) upH0 int2 (by omega)
  rw [hYc, show m + d + 2 - (d + 2) = m by omega] at c5
  rw [hYc] at c1 c2
  have key := numeric d m H0.card G0.card (Lost Y (d + 1) H0).card (Lost Y (d + 1) G0).card
    (by positivity) (by positivity) (by exact_mod_cast c5) (by
      have : ((d + 1 + 1 : ℕ) : ℚ) * G0.card ≤ (m + 1 : ℕ) * (Lost Y (d + 1) G0).card := by
        exact_mod_cast c4
      push_cast at this
      linarith) (by exact_mod_cast c3) (by exact_mod_cast hm1) (by
      have : ((m + 2 : ℕ) : ℚ) ≤ ((d + 2) ^ 2 + (d + 2) : ℕ) := by exact_mod_cast hm2
      push_cast at this
      linarith)
  have key' : (m + 1) * G0.card + (m + 1) * (d + 3) * H0.card + (d + 3) * H0.card
      ≤ (m + 1) * (Lost Y (d + 1) H0).card + (m + 1) * (d + 3) * (Lost Y (d + 1) G0).card := by
    exact_mod_cast key
  rw [eG, eH]
  have k1 := Nat.mul_le_mul_left (m + 1) c1
  have k2 := Nat.mul_le_mul_left ((m + 1) * (d + 3)) c2
  linarith

lemma step2 (d m b : ℕ) (hm1 : 2 * d + 4 ≤ m) (hm2 : m + 2 ≤ (d + 2) ^ 2 + (d + 2))
    (h : Bd (d + 3) (m + d + 4) b) :
    Bd (d + 3) (m + d + 5) (b + (d + 3) * (m + d + 3).choose (d + 2)) := by
  intro V hV F0 hF0 hI0
  obtain ⟨F, hF, hI, hcard, hS⟩ := exists_shifted (d + 3) V F0 hF0 hI0
  rw [← hcard]
  obtain ⟨y, hy, hmin⟩ := erase_min V (card_pos.1 (by omega))
  obtain ⟨F3, h31, h32, h33⟩ := peel_count (d + 2) V F hF y hy
  have hc : (V.erase y).card = m + d + 4 := by rw [card_erase_of_mem hy, hV]; rfl
  have b3 := h _ hc F3 h32 (fun p hp q hq => hI p (h31 hp) q (h31 hq))
  set W := V.erase y with hW
  obtain ⟨z, hzW, hzmax⟩ : ∃ z ∈ W, ∀ x ∈ W.erase z, x < z := by
    have hne : W.Nonempty := card_pos.1 (by omega)
    exact ⟨W.max' hne, max'_mem _ _, fun x hx =>
      lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hx)) (ne_of_mem_erase hx)⟩
  have hWz : (W.erase z).card = m + d + 3 := by rw [card_erase_of_mem hzW, hc]; rfl
  let H0 : ℕ → Finset (Finset ℕ) := fun a =>
    (Gf F (W.erase a) (d + 2) a y).filter (fun K => z ∉ K)
  have b1 : ∀ a ∈ W.erase z, (m + 1) * ((Gf F (W.erase a) (d + 2) y a).card
          + (d + 3) * (Gf F (W.erase a) (d + 2) a y).card) + (d + 3) * (H0 a).card
          ≤ (m + 1) * ((d + 4) * (m + d + 2).choose (d + 1)) := by
    intro a ha
    obtain ⟨haz, haW⟩ := mem_erase.1 ha
    obtain ⟨p1, p2, p3, p4⟩ := link_props (d + 2) V F hF hI hS y hy hmin a haW
    refine weighted2 (W.erase a) d m z (mem_erase.2 ⟨haz.symm, hzW⟩) ?_ _ _
      (filter_subset _ _) p1 p2 p3 p4 ?_ hm1 hm2
    · intro x hx
      obtain ⟨u, v⟩ := mem_erase.1 hx
      exact hzmax x (mem_erase.2 ⟨u, mem_of_mem_erase v⟩)
    · rw [card_erase_of_mem haW, hc]; rfl
  have b2 := sum_le_card_nsmul _ _ _ b1
  rw [hWz, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at b2
  -- the mark z
  have b4 : (Gf F (W.erase z) (d + 2) y z).card ≤ (m + d + 3).choose (d + 2) := by
    rw [← hWz, ← card_powersetCard]
    exact card_le_card (filter_subset _ _)
  have b5 : (m + 1) * (Gf F (W.erase z) (d + 2) z y).card ≤ ∑ a ∈ W.erase z, (H0 a).card := by
    have e2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Gf F (W.erase z) (d + 2) z y) (t := W.erase z) (fun K a => a ∉ K)
    have e3 : ∑ K ∈ Gf F (W.erase z) (d + 2) z y,
        (bipartiteAbove (fun K a => a ∉ K) (W.erase z) K).card
        = (Gf F (W.erase z) (d + 2) z y).card * (m + 1) := by
      refine sum_const_nat (fun K hK => ?_)
      obtain ⟨⟨h1, h2⟩, _⟩ := mem_Gf.1 hK
      have : bipartiteAbove (fun K a => a ∉ K) (W.erase z) K = (W.erase z) \ K := by
        ext x; simp [bipartiteAbove]
      rw [this, card_sdiff_of_subset h1, hWz, h2]; omega
    rw [mul_comm, ← e3, e2]
    refine sum_le_sum (fun a ha => card_le_card ?_)
    intro K hK
    obtain ⟨hK, haK⟩ := mem_filter.1 hK
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Gf.1 hK
    obtain ⟨haz, haW⟩ := mem_erase.1 ha
    have hzK : z ∉ K := fun h => by simpa using h1 h
    refine mem_filter.2 ⟨mem_Gf.2 ⟨⟨?_, h2⟩, ?_⟩, hzK⟩
    · intro x hx
      exact mem_erase.2 ⟨fun e => haK (e ▸ hx), mem_of_mem_erase (h1 hx)⟩
    · have := hS _ h3 a (mem_of_mem_erase haW) z (mem_of_mem_erase hzW) (hzmax a ha)
      have hay : a ≠ y := ne_of_mem_erase haW
      simpa [sh, haK, hay] using this
  have hsplit := add_sum_erase W (fun a => (Gf F (W.erase a) (d + 2) y a).card
          + (d + 3) * (Gf F (W.erase a) (d + 2) a y).card) hzW
  have ch := sum_choose_eq (m + d + 2) (d + 1)
  have tot : (m + 1) * ∑ a ∈ W, ((Gf F (W.erase a) (d + 2) y a).card
          + (d + 3) * (Gf F (W.erase a) (d + 2) a y).card)
      ≤ (m + 1) * ((d + 3) * ((d + 3) * (m + d + 3).choose (d + 2))) := by
    rw [← hsplit]
    have k1 := Nat.mul_le_mul_left (m + 1) b4
    have k2 := Nat.mul_le_mul_left (d + 3) b5
    have k3 : (m + d + 3) * ((m + 1) * ((d + 4) * (m + d + 2).choose (d + 1)))
        = (m + 1) * (d + 4) * ((d + 2) * (m + d + 3).choose (d + 2)) := by
      calc _ = (m + 1) * (d + 4) * ((m + d + 2 + 1) * (m + d + 2).choose (d + 1)) := by ring
        _ = _ := by rw [ch]
    rw [k3] at b2
    nlinarith
  have tot' := Nat.le_of_mul_le_mul_left tot (Nat.succ_pos m)
  refine Nat.le_of_mul_le_mul_left (?_ : (d + 3) * _ ≤ (d + 3) * _) (Nat.succ_pos (d + 2))
  have h33' : (d + 3) * F.card = (d + 3) * F3.card +
        ∑ a ∈ W, ((Gf F (W.erase a) (d + 2) y a).card
          + (d + 3) * (Gf F (W.erase a) (d + 2) a y).card) := h33
  rw [h33', mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ b3) tot'

/-! ### The base case: Katona's circle on `3q + 2` points -/

/-- Arc of length `q + 1` on the circle of length `3q + 2`. -/
def arc (q : ℕ) (i : ZMod (3 * q + 2)) : Finset (ZMod (3 * q + 2)) :=
  (range (q + 1)).image (fun k : ℕ => i + (k : ZMod (3 * q + 2)))

lemma mem_arc {q : ℕ} {i x : ZMod (3 * q + 2)} :
    x ∈ arc q i ↔ ∃ k ≤ q, i + (k : ZMod (3 * q + 2)) = x := by
  unfold arc
  rw [mem_image]
  constructor
  · rintro ⟨k, hk, e⟩; exact ⟨k, Nat.lt_succ_iff.1 (mem_range.1 hk), e⟩
  · rintro ⟨k, hk, e⟩; exact ⟨k, mem_range.2 (Nat.lt_succ_iff.2 hk), e⟩

lemma cast_inj {q a b : ℕ} (ha : a < 3 * q + 2) (hb : b < 3 * q + 2)
    (h : (a : ZMod (3 * q + 2)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

lemma exists_offset (q : ℕ) (i j : ZMod (3 * q + 2)) :
    ∃ v < 3 * q + 2, j = i + (v : ZMod (3 * q + 2)) :=
  ⟨(j - i).val, ZMod.val_lt _, by simp⟩

lemma arc_key {q : ℕ} (i j : ZMod (3 * q + 2)) (h : ∀ x ∈ arc q i, x ∉ arc q j) :
    i + ((2 * q + 1 : ℕ) : ZMod (3 * q + 2)) ∈ arc q j := by
  obtain ⟨v, hv, rfl⟩ := exists_offset q i j
  rcases Nat.lt_or_ge q v with h1 | h1
  · rcases Nat.lt_or_ge (2 * q + 1) v with h2 | h2
    · exfalso
      refine h i (mem_arc.2 ⟨0, by omega, by simp⟩) (mem_arc.2 ⟨3 * q + 2 - v, by omega, ?_⟩)
      rw [add_assoc, ← Nat.cast_add, show v + (3 * q + 2 - v) = 3 * q + 2 by omega,
        ZMod.natCast_self, add_zero]
    · refine mem_arc.2 ⟨2 * q + 1 - v, by omega, ?_⟩
      rw [add_assoc, ← Nat.cast_add, show v + (2 * q + 1 - v) = 2 * q + 1 by omega]
  · exact absurd (mem_arc.2 ⟨0, by omega, by simp⟩) (h _ (mem_arc.2 ⟨v, h1, rfl⟩))

lemma arc_bound {q : ℕ} (I : Finset (ZMod (3 * q + 2)))
    (h : ∀ i ∈ I, ∀ j ∈ I, ∃ x, x ∈ arc q i ∧ x ∈ arc q j) : I.card ≤ q + 1 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have common : ∀ u v : ℕ, i0 + (u : ZMod (3 * q + 2)) ∈ I → i0 + (v : ZMod (3 * q + 2)) ∈ I →
      ∃ k ≤ q, ∃ l ≤ q, ((u + k : ℕ) : ZMod (3 * q + 2)) = (v + l : ℕ) := by
    intro u v hu hv
    obtain ⟨x, h1, h2⟩ := h _ hu _ hv
    obtain ⟨k, hk, rfl⟩ := mem_arc.1 h1
    obtain ⟨l, hl, e⟩ := mem_arc.1 h2
    refine ⟨k, hk, l, hl, ?_⟩
    push_cast
    rw [add_assoc, add_assoc] at e
    exact (add_left_cancel e).symm
  choose v hv hv' using exists_offset q i0
  have hr : ∀ j ∈ I, v j ≤ q ∨ 2 * q + 2 ≤ v j := by
    intro j hj
    by_contra hc
    obtain ⟨k, hk, l, hl, e⟩ := common 0 (v j) (by simpa using hi0) (by rw [← hv' j]; exact hj)
    have := cast_inj (by omega) (by omega) e
    omega
  rw [← card_range (q + 1)]
  refine card_le_card_of_injOn (fun j => if v j ≤ q then v j else v j - (2 * q + 1)) ?_ ?_
  · intro j hj
    have := hr j hj
    have := hv j
    simp only [coe_range, Set.mem_Iio]
    split_ifs <;> omega
  · intro j hj j' hj' e
    have r1 := hr j hj
    have r2 := hr j' hj'
    have key : ∀ a ∈ I, ∀ b ∈ I, v b = v a + (2 * q + 1) → v a ≤ q → False := by
      intro a ha b hb e hh
      obtain ⟨k, hk, l, hl, e'⟩ := common (v a) (v b) (by rw [← hv' a]; exact ha)
        (by rw [← hv' b]; exact hb)
      rw [e] at e'
      have e2 : ((k : ℕ) : ZMod (3 * q + 2)) = (2 * q + 1 + l : ℕ) := by
        push_cast at e' ⊢
        rw [add_assoc, add_assoc] at e'
        have := add_left_cancel e'
        rw [this]; ring
      have := cast_inj (by omega) (by omega) e2
      omega
    have ev : v j = v j' := by
      by_contra hne
      simp only at e
      split_ifs at e with a b b
      · exact hne e
      · exact key j hj j' hj' (by omega) a
      · exact key j' hj' j hj (by omega) b
      · omega
    rw [hv' j, hv' j', ev]

lemma exists_perm {α : Type*} [Fintype α] [DecidableEq α] (a a' : α) (C C' : Finset α)
    (ha : a ∉ C) (ha' : a' ∉ C') (hC : C.card = C'.card) :
    ∃ τ : Equiv.Perm α, τ a = a' ∧ C.image τ = C' := by
  classical
  let e := Finset.equivOfCardEq hC
  let f : α → α := fun x => if h : x ∈ C then (e ⟨x, h⟩ : α) else a'
  have fC : ∀ x (h : x ∈ C), f x = e ⟨x, h⟩ := fun x h => by simp [f, h]
  have fa : f a = a' := by simp [f, ha]
  have hinj : Set.InjOn f (insert a C : Finset α) := by
    intro x hx y hy hxy
    have hx0 := mem_insert.1 (mem_coe.1 hx)
    have hy0 := mem_insert.1 (mem_coe.1 hy)
    clear hx hy
    rcases hx0 with rfl | hx <;> rcases hy0 with rfl | hy
    · rfl
    · rw [fa, fC y hy] at hxy
      exact absurd (hxy ▸ (e ⟨y, hy⟩).2) ha'
    · rw [fa, fC x hx] at hxy
      exact absurd (hxy ▸ (e ⟨x, hx⟩).2) ha'
    · rw [fC x hx, fC y hy] at hxy
      simpa using e.injective (Subtype.ext hxy)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := α) (t := (univ : Finset α))
    (by simp) (s := insert a C) (f := f) (subset_univ _) hinj
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (by simp)), ?_, ?_⟩
  · have := hg a (mem_insert_self _ _)
    simpa [fa] using this
  · apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have := hg x (mem_insert_of_mem hx)
      have h2 : ((g.trans (Equiv.subtypeUnivEquiv (by simp))) x : α) = f x := by simpa using this
      rw [h2, fC x hx]
      exact (e ⟨x, hx⟩).2
    · rw [card_image_of_injective _ (Equiv.injective _), hC]

lemma all_flags_card {α : Type*} [Fintype α] [DecidableEq α] (s : ℕ) :
    ((univ : Finset (α × Finset α)).filter (fun p => p.1 ∉ p.2 ∧ p.2.card = s)).card
      = Fintype.card α * (Fintype.card α - 1).choose s := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  rw [sum_const_nat (m := (Fintype.card α - 1).choose s), card_univ]
  intro a _
  rw [← card_univ, ← card_erase_of_mem (mem_univ a), ← card_powersetCard]
  refine card_nbij' (fun p => p.2) (fun C => (a, C)) ?_ ?_ ?_ ?_
  · rintro ⟨b, C⟩ hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hp
    exact mem_coe.2 (mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ _, h1⟩, h2⟩)
  · intro C hC
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (mem_coe.1 hC)
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨⟨(subset_erase.1 h1).2, h2⟩, trivial⟩
  · rintro ⟨b, C⟩ hp
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    rw [← hp.2]
  · intro C _; rfl

lemma base_zmod (q : ℕ) (F : Finset (ZMod (3 * q + 2) × Finset (ZMod (3 * q + 2))))
    (hF : ∀ p ∈ F, p.1 ∉ p.2 ∧ p.2.card = q + 1)
    (hI : ∀ p ∈ F, ∀ p' ∈ F, ¬ ((∀ x ∈ p.2, x ∉ p'.2) ∧ p.1 ∈ p'.2 ∧ p'.1 ∈ p.2)) :
    F.card ≤ (q + 1) * (3 * q + 1).choose (q + 1) := by
  classical
  let Z := ZMod (3 * q + 2)
  let fl : Equiv.Perm Z × Z → Z × Finset Z := fun x =>
    (x.1 (x.2 + ((2 * q + 1 : ℕ) : Z)), (arc q x.2).image x.1)
  let All : Finset (Z × Finset Z) := univ.filter (fun p => p.1 ∉ p.2 ∧ p.2.card = q + 1)
  have hZ : Fintype.card Z = 3 * q + 2 := ZMod.card _
  have hfl : ∀ x, fl x ∈ All := by
    rintro ⟨g, i⟩
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · intro h
      obtain ⟨x, hx, e⟩ := mem_image.1 h
      have e := g.injective e
      obtain ⟨k, hk, rfl⟩ := mem_arc.1 hx
      have := cast_inj (by omega) (by omega) (add_left_cancel e)
      omega
    · dsimp only [fl]
      rw [card_image_of_injective _ g.injective, arc, card_image_of_injOn, card_range]
      intro a ha b hb e
      simp only [coe_range, Set.mem_Iio] at ha hb
      exact cast_inj (by omega) (by omega) (add_left_cancel e)
  let N : Z × Finset Z → ℕ := fun f => (univ.filter (fun x => fl x = f)).card
  have hN : ∀ f ∈ All, ∀ f' ∈ All, N f ≤ N f' := by
    rintro ⟨a, C⟩ h ⟨a', C'⟩ h'
    obtain ⟨-, h1, h2⟩ := mem_filter.1 h
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 h'
    obtain ⟨τ, t1, t2⟩ := exists_perm a a' C C' h1 h1' (by dsimp only at *; omega)
    refine card_le_card_of_injOn (fun x => (x.1.trans τ, x.2)) ?_ ?_
    · rintro ⟨g, i⟩ hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, fl, Prod.mk.injEq] at hx ⊢
      refine ⟨by rw [Equiv.trans_apply, hx.1, t1], ?_⟩
      rw [← t2, ← hx.2, image_image]; rfl
    · rintro ⟨g, i⟩ _ ⟨g', i'⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      refine ⟨?_, e.2⟩
      ext x
      have := congrArg (fun h : Equiv.Perm Z => h x) e.1
      simpa using this
  have f0 := hfl (1, 0)
  set f1 := fl (1, 0) with hf1
  have hNc : ∀ f ∈ All, N f = N f1 := fun f hf => le_antisymm (hN _ hf _ f0) (hN _ f0 _ hf)
  have hpos : 0 < N f1 := card_pos.2 ⟨(1, 0), by simp [hf1]⟩
  have hFA : F ⊆ All := fun p hp => mem_filter.2 ⟨mem_univ _, hF p hp⟩
  -- count everything
  have tot : All.card * N f1 = Fintype.card (Equiv.Perm Z) * (3 * q + 2) := by
    refine Eq.trans ?_ (congrArg (fun t => Fintype.card (Equiv.Perm Z) * t) hZ)
    rw [← sum_const_nat hNc, ← Fintype.card_prod, ← card_univ]
    exact (card_eq_sum_card_fiberwise (fun x _ => hfl x)).symm
  have part : F.card * N f1 ≤ Fintype.card (Equiv.Perm Z) * (q + 1) := by
    rw [← sum_const_nat (fun f hf => hNc f (hFA hf))]
    have e1 : ∑ f ∈ F, N f = (univ.filter (fun x => fl x ∈ F)).card := by
      rw [card_eq_sum_card_fiberwise (f := fl) (t := F) (fun x hx => mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2)]
      refine sum_congr rfl (fun f hf => ?_)
      refine congrArg Finset.card ?_
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ hf, h⟩, fun h => h.2⟩
    rw [e1, card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
    have hu : Fintype.card (Equiv.Perm Z) * (q + 1)
        = (univ : Finset (Equiv.Perm Z)).card • (q + 1) := by rw [card_univ, smul_eq_mul]
    rw [hu]
    refine sum_le_card_nsmul _ _ _ (fun g _ => ?_)
    have e2 := arc_bound (univ.filter (fun i => fl (g, i) ∈ F)) (by
      intro i hi j hj
      by_contra hc
      push Not at hc
      refine hI _ (mem_filter.1 hi).2 _ (mem_filter.1 hj).2 ⟨?_, ?_, ?_⟩
      · intro x hx hx'
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
        obtain ⟨w, hw, e⟩ := mem_image.1 hx'
        exact hc u hu (g.injective e ▸ hw)
      · exact mem_image_of_mem _ (arc_key i j hc)
      · exact mem_image_of_mem _ (arc_key j i (fun x hx hx' => hc x hx' hx)))
    refine le_trans ?_ e2
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨g', i⟩ hx
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨h1, rfl⟩ := hx
      exact h1
    · rintro ⟨g', i⟩ hx ⟨g'', i'⟩ hx' e
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx' e
      rw [hx.2, hx'.2, e]
  have hAll : All.card = (3 * q + 2) * (3 * q + 1).choose (q + 1) := by
    have := all_flags_card (α := Z) (q + 1)
    rw [hZ] at this
    exact this
  refine Nat.le_of_mul_le_mul_left (?_ : (N f1 * (3 * q + 2)) * _ ≤ (N f1 * (3 * q + 2)) * _)
    (Nat.mul_pos hpos (by omega))
  calc N f1 * (3 * q + 2) * F.card = (3 * q + 2) * (F.card * N f1) := by ring
    _ ≤ (3 * q + 2) * (Fintype.card (Equiv.Perm Z) * (q + 1)) := Nat.mul_le_mul_left _ part
    _ = (q + 1) * (All.card * N f1) := by rw [tot]; ring
    _ = _ := by rw [hAll]; ring

lemma base (q : ℕ) : Bd (q + 1) (3 * q + 2) ((q + 1) * (3 * q + 1).choose (q + 1)) := by
  classical
  intro V hV F hF hI
  obtain ⟨e⟩ : Nonempty (V ≃ ZMod (3 * q + 2)) := by
    apply Fintype.card_eq.1
    rw [Fintype.card_coe, ZMod.card, hV]
  let f : ℕ → ZMod (3 * q + 2) := fun x => if h : x ∈ V then e ⟨x, h⟩ else 0
  have finj : Set.InjOn f V := by
    intro x hx y hy h
    have hx := mem_coe.1 hx
    have hy := mem_coe.1 hy
    simp only [f, hx, hy, dif_pos] at h
    simpa using e.injective h
  let φ : ℕ × Finset ℕ → ZMod (3 * q + 2) × Finset (ZMod (3 * q + 2)) :=
    fun p => (f p.1, p.2.image f)
  have im : ∀ x ∈ V, ∀ C ⊆ V, (f x ∈ C.image f ↔ x ∈ C) := by
    intro x hx C hC
    constructor
    · intro h
      obtain ⟨y, hy, e⟩ := mem_image.1 h
      exact finj (hC hy) hx e ▸ hy
    · exact mem_image_of_mem f
  have hφ : Set.InjOn φ F := by
    rintro ⟨a, C⟩ hp ⟨b, D⟩ hp' h
    obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (hF hp)
    obtain ⟨q1', q2', q3', q4'⟩ := mem_Flags.1 (hF hp')
    simp only [φ, Prod.mk.injEq] at h
    have h1 : a = b := finj q1 q1' h.1
    have h2 : C = D := by
      ext x
      constructor
      · intro hx
        exact (im x (q2 hx) D q2').1 (h.2 ▸ mem_image_of_mem f hx)
      · intro hx
        exact (im x (q2' hx) C q2).1 (h.2 ▸ mem_image_of_mem f hx)
    rw [h1, h2]
  rw [← card_image_of_injOn hφ]
  apply base_zmod
  · intro p hp
    obtain ⟨⟨a, C⟩, hpF, rfl⟩ := mem_image.1 hp
    obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (hF hpF)
    refine ⟨fun h => q4 ((im a q1 C q2).1 h), ?_⟩
    dsimp only [φ]
    rw [card_image_of_injOn (finj.mono (by exact_mod_cast q2)), q3]
  · intro p hp p' hp' ho
    obtain ⟨⟨a, C⟩, hpF, rfl⟩ := mem_image.1 hp
    obtain ⟨⟨b, D⟩, hpF', rfl⟩ := mem_image.1 hp'
    obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (hF hpF)
    obtain ⟨q1', q2', q3', q4'⟩ := mem_Flags.1 (hF hpF')
    obtain ⟨h1, h2, h3⟩ := ho
    exact hI _ hpF _ hpF' ⟨fun x hx hx' => h1 _ (mem_image_of_mem f hx) (mem_image_of_mem f hx'),
      (im a q1 D q2').1 h2, (im b q1' C q2).1 h3⟩

/-! ### Lower bound and conclusion for families -/

/-- `Ex s n m`: on `n` points there is an independent set of flags with `m` elements. -/
def Ex (s n m : ℕ) : Prop :=
  ∀ V : Finset ℕ, V.card = n → ∃ F ⊆ Flags s V, Ind F ∧ F.card = m

lemma ex_star (s k : ℕ) : Ex (s + 1) (k + 1) ((s + 1) * k.choose (s + 1)) := by
  intro V hV
  obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < V.card)
  refine ⟨(Flags (s + 1) V).filter (fun p => z ∈ p.2), filter_subset _ _, ?_, ?_⟩
  · intro p hp q hq h
    exact h.1 z (mem_filter.1 hp).2 (mem_filter.1 hq).2
  · have hc : (V.erase z).card = k := by rw [card_erase_of_mem hz, hV]; rfl
    rw [card_eq_sum_card_fiberwise (f := fun p => p.2.erase z)
      (t := (V.erase z).powersetCard s)]
    · rw [sum_const_nat (m := k - s), card_powersetCard, hc, ← Nat.choose_succ_right_eq, mul_comm]
      intro J hJ
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hJ
      have : k - s = ((V.erase z) \ J).card := by rw [card_sdiff_of_subset h1, hc, h2]
      rw [this]
      have zJ : z ∉ J := fun h => by simpa using h1 h
      refine card_nbij' (fun p => p.1) (fun a => (a, insert z J)) ?_ ?_ ?_ ?_
      · rintro ⟨a, C⟩ hp
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hp
        obtain ⟨⟨h3, h4⟩, rfl⟩ := hp
        obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 h3
        refine mem_coe.2 (mem_sdiff.2 ⟨mem_erase.2 ⟨fun e : a = z => q4 (e.symm ▸ h4), q1⟩, fun h => ?_⟩)
        exact q4 (mem_of_mem_erase h)
      · intro a ha
        obtain ⟨h3, h4⟩ := mem_sdiff.1 (mem_coe.1 ha)
        obtain ⟨h5, h6⟩ := mem_erase.1 h3
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq]
        refine ⟨⟨mem_Flags.2 ⟨h6, insert_subset hz (h1.trans (erase_subset _ _)), ?_, ?_⟩,
          mem_insert_self _ _⟩, erase_insert zJ⟩
        · rw [card_insert_of_notMem zJ, h2]
        · simp [h5, h4]
      · rintro ⟨a, C⟩ hp
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hp
        obtain ⟨⟨h3, h4⟩, rfl⟩ := hp
        simp [insert_erase h4]
      · intro a _; rfl
    · rintro ⟨a, C⟩ hp
      obtain ⟨h3, h4⟩ := mem_filter.1 hp
      obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 h3
      refine mem_powersetCard.2 ⟨erase_subset_erase _ q2, ?_⟩
      dsimp only
      rw [card_erase_of_mem h4, q3]; rfl

lemma ex_step (s n m : ℕ) (h : Ex s n m) : Ex s (n + 1) (m + n.choose s) := by
  intro V hV
  obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < V.card)
  have hc : (V.erase y).card = n := by rw [card_erase_of_mem hy, hV]; rfl
  obtain ⟨F, h1, h2, h3⟩ := h _ hc
  have nF : ∀ p ∈ F, p.1 ≠ y ∧ y ∉ p.2 := by
    rintro ⟨a, C⟩ hp
    obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (h1 hp)
    exact ⟨ne_of_mem_erase q1, fun h => by simpa using q2 h⟩
  have nP : ∀ C ∈ (V.erase y).powersetCard s, y ∉ C := fun C hC h => by
    simpa using (mem_powersetCard.1 hC).1 h
  refine ⟨F ∪ ((V.erase y).powersetCard s).image (fun C => (y, C)), ?_, ?_, ?_⟩
  · refine union_subset ?_ ?_
    · rintro ⟨a, C⟩ hp
      obtain ⟨q1, q2, q3, q4⟩ := mem_Flags.1 (h1 hp)
      exact mem_Flags.2 ⟨mem_of_mem_erase q1, q2.trans (erase_subset _ _), q3, q4⟩
    · intro p hp
      obtain ⟨C, hC, rfl⟩ := mem_image.1 hp
      obtain ⟨q1, q2⟩ := mem_powersetCard.1 hC
      exact mem_Flags.2 ⟨hy, q1.trans (erase_subset _ _), q2, nP C hC⟩
  · have ny : ∀ p ∈ F ∪ ((V.erase y).powersetCard s).image (fun C => (y, C)), y ∉ p.2 := by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      · exact (nF p hp).2
      · obtain ⟨C, hC, rfl⟩ := mem_image.1 hp
        exact nP C hC
    intro p hp q hq ho
    rcases mem_union.1 hp with hp' | hp'
    · rcases mem_union.1 hq with hq' | hq'
      · exact h2 p hp' q hq' ho
      · obtain ⟨C, hC, rfl⟩ := mem_image.1 hq'
        exact ny p hp ho.2.2
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hp'
      exact ny q hq ho.2.1
  · rw [card_union_of_disjoint, h3, card_image_of_injective, card_powersetCard, hc]
    · intro C C' h; simpa using h
    · rw [disjoint_left]
      intro p hp hp'
      obtain ⟨C, hC, rfl⟩ := mem_image.1 hp'
      exact (nF _ hp).1 rfl

lemma middle (d k : ℕ) (hk : 2 * d + 4 + k + 1 ≤ (d + 2) ^ 2 + (d + 2)) :
    Bd (d + 3) (2 * d + 4 + k + d + 4) ((d + 3) * (2 * d + 4 + k + d + 3).choose (d + 3)) := by
  induction k with
  | zero =>
    have := base (d + 2)
    rw [show 3 * (d + 2) + 2 = 2 * d + 4 + 0 + d + 4 by ring,
      show 3 * (d + 2) + 1 = 2 * d + 4 + 0 + d + 3 by ring] at this
    exact this
  | succ k ih =>
    have := step2 d (2 * d + 4 + k) _ (by omega) (by omega) (ih (by omega))
    rw [← mul_add, add_comm (Nat.choose _ _), ← Nat.choose_succ_succ] at this
    have e1 : 2 * d + 4 + (k + 1) + d + 4 = 2 * d + 4 + k + d + 5 := by omega
    have e2 : 2 * d + 4 + (k + 1) + d + 3 = (2 * d + 4 + k + d + 3).succ := by omega
    rw [e1, e2]
    exact this

/-- The number `s * C(s^2 - 1, s)` in terms of the constant of the conjecture. -/
lemma const_eq (r : ℕ) : (r + 1) * ((r + 1) * ((r + 1) ^ 2 - 1).choose (r + 1))
    = (r + 1) * ((r + 1) ^ 2).choose (r + 2) + ((r + 1) ^ 2).choose (r + 2) := by
  obtain ⟨k, hk⟩ : ∃ k, (r + 1) ^ 2 = k + 1 := ⟨r ^ 2 + 2 * r, by ring⟩
  rw [hk, Nat.add_sub_cancel]
  have := sum_choose_eq k (r + 1)
  rw [← hk] at this
  rw [← hk]
  linarith

lemma family_main (r : ℕ) (hr : 1 ≤ r) : ∃ c, (r + 1) * c = ((r + 1) ^ 2).choose (r + 2) ∧
    ∀ k, Bd (r + 1) ((r + 1) ^ 2 + 1 + k) (((r + 1) ^ 2 + 1 + k).choose (r + 2) + c) ∧
      Ex (r + 1) ((r + 1) ^ 2 + 1 + k) (((r + 1) ^ 2 + 1 + k).choose (r + 2) + c) := by
  have hc := const_eq r
  set X := (r + 1) * ((r + 1) ^ 2 - 1).choose (r + 1) with hX
  have hle : ((r + 1) ^ 2).choose (r + 2) ≤ X := by
    refine Nat.le_of_mul_le_mul_left (?_ : (r + 1) * _ ≤ (r + 1) * _) (Nat.succ_pos r)
    omega
  obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le hle
  have c1 : (r + 1) * c = ((r + 1) ^ 2).choose (r + 2) := by rw [hc'] at hc; linarith
  refine ⟨c, c1, ?_⟩
  have pas : ∀ n, n.choose (r + 2) + c + n.choose (r + 1) = (n + 1).choose (r + 2) + c := by
    intro n; rw [Nat.choose_succ_succ n (r + 1)]; ring
  have ex0 : Ex (r + 1) ((r + 1) ^ 2) (((r + 1) ^ 2).choose (r + 2) + c) := by
    have := ex_star r ((r + 1) ^ 2 - 1)
    rw [← hX, hc'] at this
    rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos r))] at this
  have ex1 := ex_step _ _ _ ex0
  rw [pas] at ex1
  have bd1 : Bd (r + 1) ((r + 1) ^ 2 + 1) (((r + 1) ^ 2 + 1).choose (r + 2) + c) := by
    rcases Nat.lt_or_ge r 2 with h | h
    · obtain rfl : r = 1 := by omega
      have := base 1
      have e : c = 2 := by
        have h4 : Nat.choose 4 3 = 4 := rfl
        norm_num [h4] at c1; omega
      subst e
      exact this
    · obtain ⟨d, rfl⟩ : ∃ d, r = d + 2 := ⟨r - 2, by omega⟩
      have h1 := middle d (d ^ 2 + 3 * d + 1) (by ring_nf; omega)
      have e : 2 * d + 4 + (d ^ 2 + 3 * d + 1) + d + 4 = (d + 2 + 1) ^ 2 := by ring
      have e' : 2 * d + 4 + (d ^ 2 + 3 * d + 1) + d + 3 = (d + 2 + 1) ^ 2 - 1 := by omega
      rw [e, e'] at h1
      have h2 := step1 (d + 2) ((d + 2 + 1) ^ 2) _ hr le_rfl h1
      have h3 : (d + 3) * ((d + 2 + 1) ^ 2 - 1).choose (d + 3)
        = ((d + 2 + 1) ^ 2).choose (d + 2 + 2) + c := hc'
      rw [h3, pas] at h2
      exact h2
  intro k
  induction k with
  | zero => exact ⟨bd1, ex1⟩
  | succ k ih =>
    have h1 := step1 r ((r + 1) ^ 2 + 1 + k) _ hr (by omega) ih.1
    have h2 := ex_step _ _ _ ih.2
    rw [pas] at h1 h2
    exact ⟨h1, h2⟩

/-! ### The graph of the paper -/

/-- Two subsets of `[n]` are opposite if their union is `[n]` or their intersection is empty. -/
def OppositeSets {n : ℕ} (X Y : Finset (Fin n)) : Prop := X ∪ Y = univ ∨ X ∩ Y = ∅

/-- The flags of type `{1, n - s}` of `[n]`, written as pairs `(A, B)` with `A ⊆ B`,
`|A| = 1` and `|B| = n - s`. -/
def FlagVertex (n s : ℕ) : Type :=
  {p : Finset (Fin n) × Finset (Fin n) // p.1 ⊆ p.2 ∧ p.1.card = 1 ∧ p.2.card = n - s}

/-- The graph `Γ(n, 1, n - s)`: distinct flags are adjacent iff they are opposite, that is, every
member of the first flag is opposite to every member of the second one. -/
def Gam (n s : ℕ) : SimpleGraph (FlagVertex n s) where
  Adj f g := f ≠ g ∧ OppositeSets f.1.1 g.1.1 ∧ OppositeSets f.1.1 g.1.2 ∧
    OppositeSets f.1.2 g.1.1 ∧ OppositeSets f.1.2 g.1.2
  symm := ⟨by
    rintro f g ⟨h0, h1, h2, h3, h4⟩
    unfold OppositeSets at *
    refine ⟨h0.symm, ?_, ?_, ?_, ?_⟩
    · rwa [union_comm, inter_comm]
    · rwa [union_comm, inter_comm]
    · rwa [union_comm, inter_comm]
    · rwa [union_comm, inter_comm]⟩
  loopless := ⟨fun f h => h.1 rfl⟩

/-- Conjecture of P. Heering, "On the Erdős-Ko-Rado problem of flags with type `{1, n-3}` of finite
sets", arXiv:2506.20556, end of Section 1: for general `s ≥ 2` the graph `Γ(n, 1, n - s)` has
independence number `C(n, s+1) + (1/s) * C(s^2, s+1)` if `n` is large enough compared to `s`. -/
def Statement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ((Gam n s).indepNum : ℚ) = (n.choose (s + 1) : ℚ) + 1 / (s : ℚ) * ((s ^ 2).choose (s + 1) : ℚ)

instance (n s : ℕ) : Fintype (FlagVertex n s) := by
  unfold FlagVertex; infer_instance

/-- The translation to pairs of a point and the complementary `s`-set. -/
def toPair {n s : ℕ} (f : FlagVertex n s) : ℕ × Finset ℕ :=
  (∑ x ∈ f.1.1, (x : ℕ), (f.1.2)ᶜ.map Fin.valEmbedding)

lemma toPair_spec {n s : ℕ} (f : FlagVertex n s) (hs : s ≤ n) :
    ∃ a : Fin n, f.1.1 = {a} ∧ a ∈ f.1.2 ∧ toPair f = ((a : ℕ), (f.1.2)ᶜ.map Fin.valEmbedding) := by
  obtain ⟨⟨A, B⟩, h1, h2, h3⟩ := f
  obtain ⟨a, rfl⟩ := card_eq_one.1 h2
  exact ⟨a, rfl, h1 (mem_singleton_self a), by simp [toPair]⟩

lemma toPair_mem {n s : ℕ} (f : FlagVertex n s) (hs : s ≤ n) :
    toPair f ∈ Flags s (range n) := by
  obtain ⟨a, h1, h2, h3⟩ := toPair_spec f hs
  rw [h3]
  refine mem_Flags.2 ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.1 hx
    simp
  · rw [card_map, card_compl, Fintype.card_fin, f.2.2.2]; omega
  · intro h
    obtain ⟨y, hy, e⟩ := mem_map.1 h
    have : y = a := Fin.ext e
    exact (mem_compl.1 hy) (this ▸ h2)

lemma toPair_inj {n s : ℕ} (hs : s ≤ n) : Function.Injective (toPair (n := n) (s := s)) := by
  intro f g h
  obtain ⟨a, h1, h2, h3⟩ := toPair_spec f hs
  obtain ⟨b, h1', h2', h3'⟩ := toPair_spec g hs
  rw [h3, h3', Prod.mk.injEq] at h
  have e1 : a = b := Fin.ext h.1
  have e2 : f.1.2 = g.1.2 := by
    have := map_injective _ h.2
    exact compl_injective this
  exact Subtype.ext (Prod.ext (by rw [h1, h1', e1]) e2)

lemma toPair_surj {n s : ℕ} (p : ℕ × Finset ℕ) (hp : p ∈ Flags s (range n)) :
    ∃ f : FlagVertex n s, toPair f = p := by
  obtain ⟨a, C⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := mem_Flags.1 hp
  have ha : a < n := mem_range.1 h1
  let D : Finset (Fin n) := univ.filter (fun x => (x : ℕ) ∈ C)
  have hD : D.map Fin.valEmbedding = C := by
    ext x
    simp only [D, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, mem_range.1 (h2 hx)⟩, hx, rfl⟩
  have hDc : D.card = s := by rw [← h3, ← hD, card_map]
  refine ⟨⟨({⟨a, ha⟩}, Dᶜ), ?_, ?_, ?_⟩, ?_⟩
  · simp [D, h4]
  · simp
  · rw [card_compl, Fintype.card_fin, hDc]
  · simp [toPair, hD]

lemma adj_iff {n s : ℕ} (hs : 2 ≤ s) (hn : 2 * s < n) (f g : FlagVertex n s) :
    (Gam n s).Adj f g ↔ Opp (toPair f) (toPair g) := by
  obtain ⟨a, h1, h2, h3⟩ := toPair_spec f (by omega)
  obtain ⟨b, h1', h2', h3'⟩ := toPair_spec g (by omega)
  have cf := f.2.2.2
  have cg := g.2.2.2
  rw [h3, h3']
  have small : ∀ (x : Fin n) (B : Finset (Fin n)), B.card = n - s → {x} ∪ B ≠ univ := by
    intro x B hB h
    have := card_union_le {x} B
    rw [h, card_univ, Fintype.card_fin, card_singleton] at this
    omega
  have big : f.1.2 ∩ g.1.2 ≠ ∅ := by
    intro h
    have e1 := card_union_add_card_inter f.1.2 g.1.2
    have e2 := card_le_univ (f.1.2 ∪ g.1.2)
    rw [h, card_empty] at e1
    rw [Fintype.card_fin] at e2
    omega
  have key : (Gam n s).Adj f g ↔ f.1.2 ∪ g.1.2 = univ ∧ a ∉ g.1.2 ∧ b ∉ f.1.2 := by
    unfold Gam OppositeSets
    dsimp only
    rw [h1, h1']
    constructor
    · rintro ⟨_, _, e2, e3, e4⟩
      refine ⟨e4.resolve_right big, ?_, ?_⟩
      · have := e2.resolve_left (small a _ cg)
        exact fun h => notMem_empty a (this ▸ mem_inter.2 ⟨mem_singleton_self a, h⟩)
      · rw [union_comm, inter_comm] at e3
        have := e3.resolve_left (small b _ cf)
        exact fun h => notMem_empty b (this ▸ mem_inter.2 ⟨mem_singleton_self b, h⟩)
    · rintro ⟨e1, e2, e3⟩
      refine ⟨fun h => e2 (h ▸ h2), Or.inr ?_, Or.inr ?_, Or.inr ?_, Or.inl e1⟩
      · have : a ≠ b := fun h => e2 (h ▸ h2')
        simp [this]
      · simp [e2]
      · rw [inter_comm]; simp [e3]
  rw [key]
  unfold Opp
  dsimp only
  have val_mem : ∀ (x : Fin n) (B : Finset (Fin n)),
      (x : ℕ) ∈ Bᶜ.map Fin.valEmbedding ↔ x ∉ B := by
    intro x B
    simp [mem_map, Fin.val_inj]
  rw [val_mem, val_mem]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    have hy' := (val_mem y _).1 hx'
    have : y ∈ f.1.2 ∪ g.1.2 := by rw [h]; exact mem_univ y
    rcases mem_union.1 this with h' | h'
    · exact (mem_compl.1 hy) h'
    · exact hy' h'
  · intro h
    rw [eq_univ_iff_forall]
    intro y
    by_contra hc
    rw [mem_union, not_or] at hc
    exact h y ((val_mem y _).2 hc.1) ((val_mem y _).2 hc.2)

lemma indepNum_eq {n s m : ℕ} (hs : 2 ≤ s) (hn : 2 * s < n) (hB : Bd s n m) (hE : Ex s n m) :
    (Gam n s).indepNum = m := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (Gam n s).exists_isNIndepSet_indepNum
    rw [← hS.card_eq, ← card_image_of_injective S (toPair_inj (by omega))]
    refine hB (range n) (card_range n) _ ?_ ?_
    · intro p hp
      obtain ⟨f, _, rfl⟩ := mem_image.1 hp
      exact toPair_mem f (by omega)
    · intro p hp q hq ho
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hp
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hq
      have ha := (adj_iff hs hn f g).2 ho
      exact hS.isIndepSet hf hg ha.ne ha
  · obtain ⟨F, h1, h2, h3⟩ := hE (range n) (card_range n)
    let S : Finset (FlagVertex n s) := univ.filter (fun f => toPair f ∈ F)
    have hSF : S.image toPair = F := by
      ext p
      constructor
      · intro hp
        obtain ⟨f, hf, rfl⟩ := mem_image.1 hp
        exact (mem_filter.1 hf).2
      · intro hp
        obtain ⟨f, rfl⟩ := toPair_surj p (h1 hp)
        exact mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hp⟩, rfl⟩
    rw [← h3, ← hSF, card_image_of_injective S (toPair_inj (by omega))]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro f hf g hg _ ha
    exact h2 _ (mem_filter.1 (mem_coe.1 hf)).2 _ (mem_filter.1 (mem_coe.1 hg)).2
      ((adj_iff hs hn f g).1 ha)

/-- The conjecture is true; `n₀ = s ^ 2 + 1` suffices. -/
theorem solution : Statement := by
  intro s hs
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  obtain ⟨c, hc, h⟩ := family_main r (by omega)
  refine ⟨(r + 1) ^ 2 + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [indepNum_eq hs (by nlinarith) (h k).1 (h k).2]
  have hc' : ((r + 1 : ℕ) : ℚ) * c = (((r + 1) ^ 2).choose (r + 1 + 1) : ℕ) := by
    exact_mod_cast hc
  rw [← hc']
  have : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at this ⊢
  field_simp

end Swarm
