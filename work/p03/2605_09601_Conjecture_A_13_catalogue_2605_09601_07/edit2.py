s=open('c1.lean').read()
s=s.replace("(by unfold Cyc; omega) (by unfold Cyc; omega) hw3","⟨by unfold Cyc; omega, by unfold Cyc; omega⟩ hw3")
i=s.index("lemma coherent"); j=s.index("lemma exists_wit")
s=s[:i]+"""/-- linear form of the four intervals of a quadrilateral, after a rotation of the positions -/
lemma quad_lin (hx : Function.Injective x) {p q r s : V} (hQ : Quad x p q r s) :
    ∃ x' : V → ℕ, Function.Injective x' ∧ (∀ a b c, Cyc x' a b c ↔ Cyc x a b c) ∧
    (∀ u, x' p ≤ x' u) ∧ (x' p < x' q ∧ x' q < x' r ∧ x' r < x' s) ∧
    (∀ u, Ico' x p q u ↔ x' u < x' q) ∧ (∀ u, Ico' x q r u ↔ x' q ≤ x' u ∧ x' u < x' r) ∧
    (∀ u, Ico' x r s u ↔ x' r ≤ x' u ∧ x' u < x' s) ∧ (∀ u, Ico' x s p u ↔ x' s ≤ x' u) := by
  obtain ⟨x', hx', hc, hm⟩ := rebase x hx p
  have hq := hm q; have hr := hm r; have hs := hm s
  have h : x' p < x' q ∧ x' q < x' r ∧ x' r < x' s := by
    have h1 := (hc _ _ _).2 hQ.1
    have h2 := (hc _ _ _).2 hQ.2
    unfold Cyc at h1 h2; omega
  refine ⟨x', hx', hc, hm, h, ?_, ?_, ?_, ?_⟩ <;> intro u <;> have := hm u <;>
    rw [← ico_congr hx hx' hc] <;> unfold Ico' Cyc <;> omega

lemma coherent (hx : Function.Injective x) (hE : IsTri x E) {p q r s : V} (hQ : Quad x p q r s)
    (h1 : Wit x E p q r s) (h2 : Wit x E q r s p) : False := by
  obtain ⟨x', hx', hc, hm, hl, l1, l2, l3, l4⟩ := quad_lin hx hQ
  obtain ⟨u, v, h, hu, hv⟩ := h1
  obtain ⟨u', v', h', hu', hv'⟩ := h2
  rw [l1] at hu; rw [l3] at hv; rw [l2] at hu'; rw [l4] at hv'
  have := nc (cyc_congr hc hE) h h'
  omega

"""+s[j:]
open('c1.lean','w').write(s)
