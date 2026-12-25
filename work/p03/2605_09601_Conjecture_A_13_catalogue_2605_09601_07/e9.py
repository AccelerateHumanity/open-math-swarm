s=open('p3.lean').read()
i=s.index("/-- last upper vertex"); j=s.index("lemma E0_tri")
s=s[:i]+"""/-- last upper vertex (or `0`) before `n` -/
lemma last_up (up : Fin (M + 1) → Bool) (n : ℕ) (hn : 0 < n) : ∃ U : Fin (M + 1),
    clock up U = U.val ∧ U.val < n ∧
    ∀ z : Fin (M + 1), clock up z = z.val → z.val < n → z.val ≤ U.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun z : Fin (M + 1) => clock up z = z.val ∧ z.val < n)
    (fun z => z.val) ⟨0, by simp [hn, clock]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

/-- first lower vertex (or `M`) after `n` -/
lemma first_low (up : Fin (M + 1) → Bool) (n : ℕ) (hn : n < M) : ∃ L : Fin (M + 1),
    (L.val = M ∨ clock up L ≠ L.val) ∧ n < L.val ∧
    ∀ z : Fin (M + 1), (z.val = M ∨ clock up z ≠ z.val) → n < z.val → L.val ≤ z.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_min_image
    (Finset.univ.filter fun z : Fin (M + 1) => (z.val = M ∨ clock up z ≠ z.val) ∧ n < z.val)
    (fun z => z.val) ⟨Fin.last M, by simp [hn]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

lemma E0_mk (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (i : ℕ) (hpq : p.val < q.val) (hi : i < M)
    (hp : OnP M i p.val (clock up p)) (hq : OnP M i q.val (clock up q))
    (hz : ∀ z : Fin (M + 1), OnP M i z.val (clock up z) → ¬ (p.val < z.val ∧ z.val < q.val)) :
    E0 up p q :=
  ⟨fun e => by rw [e] at hpq; omega, i, hi, (onP_iff up i p).2 hp, (onP_iff up i q).2 hq,
    fun z h => ⟨hz z ((onP_iff up i z).1 h), by omega⟩⟩

lemma fin_clock (up : Fin (M + 1) → Bool) {a b : Fin (M + 1)} (h : a.val = b.val) :
    clock up a = clock up b := by rw [Fin.ext h]

/-- crossing chords, by labels -/
lemma cross_same (up : Fin (M + 1) → Bool) {a b c d : Fin (M + 1)} (h1 : a.val < b.val)
    (h2 : b.val < c.val) (h3 : c.val < d.val)
    (h : (clock up b = b.val ∧ clock up c = c.val) ∨ (clock up b ≠ b.val ∧ clock up c ≠ c.val)) :
    Cross (clock up) a c b d := by
  have ca := clock_or up a; have cb := clock_or up b
  have cc := clock_or up c; have cd := clock_or up d
  apply cross_of
  rcases h with h | h <;> rcases ca with ca | ca <;> rcases cd with cd | cd <;> omega

lemma cross_opp (up : Fin (M + 1) → Bool) {a b c d : Fin (M + 1)} (h1 : a.val < b.val)
    (h2 : b.val < c.val) (h3 : c.val < d.val)
    (h : (clock up b = b.val ∧ clock up c ≠ c.val) ∨ (clock up b ≠ b.val ∧ clock up c = c.val)) :
    Cross (clock up) a d b c := by
  have ca := clock_or up a; have cb := clock_or up b
  have cc := clock_or up c; have cd := clock_or up d
  apply cross_of
  rcases h with h | h <;> rcases ca with ca | ca <;> rcases cd with cd | cd <;> omega

lemma E0_max_aux (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (hpq : p.val < q.val)
    (H : ∀ r s, E0 up r s → ¬ Cross (clock up) p q r s) : E0 up p q := by
  have hpM := p.isLt; have hqM := q.isLt
  have cp := clock_or up p; have cq := clock_or up q
  by_cases hq : clock up q = q.val ∧ q.val < M
  · obtain ⟨U, u1, u2, u3⟩ := last_up up q.val (by omega)
    obtain ⟨L, l1, l2, l3⟩ := first_low up q.val hq.2
    have hUL : E0 up U L := by
      refine E0_mk up (q.val - 1) (by omega) (by omega) (by unfold OnP; omega)
        (by unfold OnP; omega) fun z hz => ?_
      have a1 := u3 z; have a2 := l3 z
      have a3 : z.val = q.val → clock up z = clock up q := fin_clock up
      unfold OnP at hz; omega
    have hUp : U = p := by
      by_contra hc
      have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
      have a1 := u3 p
      rcases lt_or_gt_of_ne hc with hc | hc
      · exact H U L hUL (cross_symm (cross_opp up hc hpq l2 (by omega)))
      · exact H U L hUL (cross_same up hc u2 l2 (by omega))
    subst hUp
    refine E0_mk up q.val hpq hq.2 (by unfold OnP; omega) (by unfold OnP; omega) fun z hz => ?_
    have a1 := u3 z
    unfold OnP at hz; omega
  · by_cases hz : ∃ z : Fin (M + 1), clock up z ≠ z.val ∧ p.val < z.val ∧ z.val < q.val
    · classical
      obtain ⟨z, h1, h2⟩ := Finset.exists_max_image
        (Finset.univ.filter fun z : Fin (M + 1) => clock up z ≠ z.val ∧ p.val < z.val ∧ z.val < q.val)
        (fun z => z.val) (by obtain ⟨z, hz⟩ := hz; exact ⟨z, by simpa using hz⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨U, u1, u2, u3⟩ := last_up up z.val (by omega)
      have hUz : E0 up U z := by
        refine E0_mk up (z.val - 1) u2 (by omega) (by unfold OnP; omega)
          (by unfold OnP; omega) fun w hw => ?_
        have a1 := u3 w
        unfold OnP at hw; omega
      have hUp : U = p := by
        by_contra hc
        have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
        have a1 := u3 p
        rcases lt_or_gt_of_ne hc with hc | hc
        · exact H U z hUz (cross_symm (cross_same up hc h1.2.1 h1.2.2 (by omega)))
        · exact H U z hUz (cross_opp up hc u2 h1.2.2 (by omega))
      subst hUp
      refine E0_mk up z.val hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
      have a1 := u3 w
      have a2 := h2 w
      have a3 : w.val = z.val → clock up w = clock up z := fin_clock up
      rintro ⟨g1, g2⟩
      by_cases hw2 : clock up w = w.val
      · unfold OnP at hw; omega
      · have := a2 ⟨hw2, g1, g2⟩
        unfold OnP at hw; omega
    · push Not at hz
      by_cases hp : clock up p = p.val
      · refine E0_mk up p.val hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
        have a1 := hz w
        rintro ⟨g1, g2⟩
        by_cases hw2 : clock up w = w.val
        · unfold OnP at hw; omega
        · have := a1 hw2 g1; omega
      · refine E0_mk up (p.val - 1) hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
        have a1 := hz w
        rintro ⟨g1, g2⟩
        by_cases hw2 : clock up w = w.val
        · unfold OnP at hw; omega
        · have := a1 hw2 g1; omega

"""+s[j:]
i=s.index("lemma smaller_wit")
s=s[:i]+"""lemma smaller_wit (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)}
    (hQ : Quad (clock up) p q r s) (h : IsSmaller up p q r s) : Wit (clock up) (E0 up) p q r s := by
  obtain ⟨a, b, ha, hb, hab, hmin, hif⟩ := h
  have hne := quad_ne hQ
  have hab : a.val < b.val := hab
  have mp := hmin p (Or.inl rfl); have mq := hmin q (Or.inr (Or.inl rfl))
  have mr := hmin r (Or.inr (Or.inr (Or.inl rfl))); have ms := hmin s (Or.inr (Or.inr (Or.inr rfl)))
  have ip := p.isLt; have iq := q.isLt; have ir := r.isLt; have is := s.isLt
  simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at mp mq mr ms ha hb hne hif
  clear hmin
  have hbM : b.val < M := by omega
  obtain ⟨U, u1, u2, u3⟩ := last_up up (b.val + 1) (by omega)
  obtain ⟨L, l1, l2, l3⟩ := first_low up b.val hbM
  have hUL : E0 up U L := by
    refine E0_mk up b.val (by omega) hbM (by unfold OnP; omega) (by unfold OnP; omega) fun z hz => ?_
    have a1 := u3 z; have a2 := l3 z
    unfold OnP at hz; omega
  suffices hs : (Ico' (clock up) p q U ∧ Ico' (clock up) r s L) ∨
      (Ico' (clock up) p q L ∧ Ico' (clock up) r s U) by
    rcases hs with hs | hs
    · exact ⟨U, L, hUL, hs⟩
    · exact ⟨L, U, E0_symm up hUL, hs⟩
  sorry

end labels
"""
open('p3.lean','w').write(s)
