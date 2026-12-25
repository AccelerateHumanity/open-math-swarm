
/-! ### Many vertices of small eccentricity -/

lemma DD.good (h : DD r d N) (hN : 2 ≤ N) {k t : ℕ} {v y : V} (hv : d v y = k)
    (ht : 1 ≤ t) (hD : (2 * t : ℤ) ≤ (k * (N + 1) - 3 * Fintype.card V) - 24 * N) :
    (k:ℤ) * (N - 1) + (k * (N + 1) - 3 * Fintype.card V) - 2 * t * N - 13 * N ≤
      3 * #{w | ∀ z, d w z + t ≤ k} := by
  obtain ⟨K, hK, hun⟩ := h.common hN hv ht hD
  have hN' : (2:ℤ) ≤ N := by exact_mod_cast hN
  have g : ∀ a c M X : ℕ, (a - c) * M ≤ 3 * X → ((a:ℤ) - c) * M ≤ 3 * X := by
    intro a c M X ha
    have : ((a:ℤ) - c) * M ≤ ((a - c : ℕ):ℤ) * M :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have : ((a - c : ℕ):ℤ) * M ≤ 3 * X := by exact_mod_cast ha
    omega
  have hbas := g _ _ _ _ (h.basic hv)
  push_cast at hbas
  have hkbig : (k:ℤ) ≥ 2 := by nlinarith
  have hKne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hun v y ⟨by simp, by simp, h.connEmpty _ _ _ rfl, by show k < d v y + t; omega⟩
  obtain ⟨u0, hu0⟩ := hKne
  have hK1 : ∀ x ∈ K, d u0 x ≤ 1 := fun x hx => h.cl1 hK.1 hu0 hx
  have hK2 : ∀ x ∈ K, d x u0 ≤ 1 := fun x hx => h.cl1 hK.1 hx hu0
  have hout : ∃ x, x ∉ K := by
    by_contra hc
    push Not at hc
    have := h.cl1 hK.1 (hc v) (hc y); omega
  obtain ⟨y1, hy1, hmax⟩ := exists_max_image (Kᶜ) (fun x => d u0 x) (by
    obtain ⟨x, hx⟩ := hout; exact ⟨x, by simpa using hx⟩)
  rw [mem_compl] at hy1
  have hmax' : ∀ x, x ∉ K → d u0 x ≤ d u0 y1 := fun x hx => hmax x (by simpa using hx)
  have hq1 : 1 ≤ d u0 y1 := h.pos (fun e => hy1 (e ▸ hu0))
  set A := comp r K y1 with hA
  have pA : Piece r K A := piece_comp hK.1 hy1
  have pB : Piece r K (A ∪ K)ᶜ := pA.co
  set B := (A ∪ K)ᶜ with hB
  have hy1A : y1 ∈ A := mem_comp.2 .refl
  set q1 := d u0 y1 with hq1d
  set qB := B.sup (fun x => d u0 x) with hqB
  have hqB' : ∀ x ∈ B, d u0 x ≤ qB := fun x hx => le_sup (f := fun x => d u0 x) hx
  set G : Finset V := {w | ∀ z, d w z + t ≤ k} with hG
  have goodA : ∀ w ∈ A, d w u0 + max qB 1 + t ≤ k → w ∈ G := by
    intro w hw hle
    rw [hG, mem_filter]
    refine ⟨mem_univ _, fun z => ?_⟩
    have tr := h.tri w u0 z
    by_cases hzK : z ∈ K
    · have := hK1 z hzK; omega
    by_cases hzA : z ∈ A
    · by_contra hc
      rw [hA, mem_comp] at hw hzA
      exact hun w z ⟨hw.notMem hy1, hzK, hw.symm.trans hzA, by show k < d w z + t; omega⟩
    · have := hqB' z (by rw [hB, mem_compl, mem_union]; tauto); omega
  have goodB : ∀ w, d w u0 + q1 + t ≤ k → w ∈ G := by
    intro w hle
    rw [hG, mem_filter]
    refine ⟨mem_univ _, fun z => ?_⟩
    have tr := h.tri w u0 z
    by_cases hzK : z ∈ K
    · have := hK1 z hzK; omega
    · have := hmax' z hzK; omega
  have dAB : Disjoint A B := by
    rw [hB, disjoint_left]; intro x hx hx'
    rw [mem_compl, mem_union] at hx'; exact hx' (Or.inl hx)
  have cAB : #A + #B ≤ Fintype.card V := by
    rw [← card_union_of_disjoint dAB]; exact card_le_univ _
  have cG : #{x ∈ A | x ∈ G} + #{x ∈ B | x ∈ G} ≤ #G := by
    rw [← card_union_of_disjoint (disjoint_filter_filter dAB)]
    apply card_le_card
    intro x hx
    rcases mem_union.1 hx with hx | hx <;> exact (mem_filter.1 hx).2
  have mA := g _ _ _ _ (h.mass_side pA hu0 hy1A (le_refl _))
  have mA' : ((q1:ℤ) - 3) * N ≤ 3 * #A := by
    have := card_filter_le A (fun x => d u0 x ≤ d u0 y1); push_cast at mA; omega
  have mB' : ((qB:ℤ) - 3) * N ≤ 3 * #B := by
    rcases B.eq_empty_or_nonempty with e | hne
    · have e' : qB = 0 := by rw [hqB, e]; simp
      rw [e']; push_cast; nlinarith
    · obtain ⟨y2, hy2, e2⟩ := exists_mem_eq_sup B hne (fun x => d u0 x)
      have := g _ _ _ _ (h.mass_side pB hu0 hy2 (le_refl _))
      have := card_filter_le B (fun x => d u0 x ≤ d u0 y2)
      have e3 : qB = d u0 y2 := e2
      rw [e3]; push_cast at *; omega
  -- side A
  have sideA : ((k:ℤ) - t - max qB 1 - 3) * N ≤ 3 * #{x ∈ A | x ∈ G} ∨ (∀ x ∈ A, x ∈ G) := by
    by_cases c : ∃ w ∈ A, k ≤ d w u0 + max qB 1 + t
    · left
      obtain ⟨w, hw, hle⟩ := c
      by_cases c2 : max qB 1 + t ≤ k
      · have m := g _ _ _ _ (h.flip.mass_side pA.flip hu0 hw
          (show k - (max qB 1 + t) ≤ d w u0 by omega))
        have : #{x ∈ A | d x u0 ≤ k - (max qB 1 + t)} ≤ #{x ∈ A | x ∈ G} := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx ⊢
          exact ⟨hx.1, goodA x hx.1 (by omega)⟩
        push_cast [c2] at m ⊢
        have e : ((k:ℤ) - (max (qB:ℤ) 1 + t) - 3) = (k - t - max (qB:ℤ) 1 - 3) := by ring
        rw [e] at m
        omega
      · have : ((k:ℤ) - t - max qB 1 - 3) * N ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by push_cast; omega) (by omega)
        omega
    · right
      push Not at c
      exact fun x hx => goodA x hx (c x hx).le
  have sideB : ((k:ℤ) - t - q1 - 3) * N ≤ 3 * #{x ∈ B | x ∈ G} ∨ (∀ x ∈ B, x ∈ G) := by
    by_cases c : ∃ w ∈ B, k ≤ d w u0 + q1 + t
    · left
      obtain ⟨w, hw, hle⟩ := c
      by_cases c2 : q1 + t ≤ k
      · have m := g _ _ _ _ (h.flip.mass_side pB.flip hu0 hw
          (show k - (q1 + t) ≤ d w u0 by omega))
        have : #{x ∈ B | d x u0 ≤ k - (q1 + t)} ≤ #{x ∈ B | x ∈ G} := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx ⊢
          exact ⟨hx.1, goodB x (by omega)⟩
        push_cast [c2] at m ⊢
        have e : ((k:ℤ) - (q1 + t) - 3) = (k - t - q1 - 3) := by ring
        rw [e] at m
        omega
      · have : ((k:ℤ) - t - q1 - 3) * N ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    · right
      push Not at c
      exact fun x hx => goodB x (c x hx).le
  have hmx : ((max qB 1 : ℕ):ℤ) ≤ qB + 1 := by omega
  have hmx' := mul_le_mul_of_nonneg_right hmx (show (0:ℤ) ≤ N by omega)
  have htN : (0:ℤ) ≤ t * N := by positivity
  have hkt : (t:ℤ) * N ≥ 0 := htN
  have cAB' : (3 * #A + 3 * #B : ℤ) ≤ 3 * Fintype.card V := by omega
  have cG' : (3 * #{x ∈ A | x ∈ G} + 3 * #{x ∈ B | x ∈ G} : ℤ) ≤ 3 * #G := by omega
  rcases sideA with a | a
  · rcases sideB with b | b
    · push_cast at a hmx' ⊢
      nlinarith
    · rw [filter_true_of_mem b] at cG'
      push_cast at a hmx' ⊢
      nlinarith
  · rw [filter_true_of_mem a] at cG'
    rcases sideB with b | b
    · push_cast at hmx' ⊢
      nlinarith
    · -- everything outside `K` is good, so `v ∈ K`
      have hvG : v ∉ G := by
        rw [hG, mem_filter]; intro c
        have := c.2 y; omega
      have hvK : v ∈ K := by
        by_contra c
        by_cases hvA : v ∈ A
        · exact hvG (a v hvA)
        · exact hvG (b v (by rw [hB, mem_compl, mem_union]; tauto))
      have hk1 : k ≤ 1 + q1 := by
        have := h.tri v u0 y; have := hK2 v hvK
        by_cases hyK : y ∈ K
        · have := hK1 y hyK; omega
        · have := hmax' y hyK; omega
      have hk1' : (k:ℤ) ≤ 1 + q1 := by exact_mod_cast hk1
      have := mul_le_mul_of_nonneg_right hk1' (show (0:ℤ) ≤ N by omega)
      push_cast at hmx' ⊢
      nlinarith
