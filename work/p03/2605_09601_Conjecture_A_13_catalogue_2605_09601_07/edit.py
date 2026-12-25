s=open('c1.lean').read()
s=s.replace("import Mathlib\nnamespace","import Mathlib\nset_option linter.unusedSectionVars false\nnamespace")
s=s.replace("lemma cyc_congr {x'","""lemma cross_lin {p q r s : V} (h : Cross x p q r s) :
    (x p < x r ∧ x r < x q ∧ x q < x s) ∨ (x p < x s ∧ x s < x q ∧ x q < x r) ∨
    (x q < x r ∧ x r < x p ∧ x p < x s) ∨ (x q < x s ∧ x s < x p ∧ x p < x r) ∨
    (x r < x p ∧ x p < x s ∧ x s < x q) ∨ (x r < x q ∧ x q < x s ∧ x s < x p) ∨
    (x s < x p ∧ x p < x r ∧ x r < x q) ∨ (x s < x q ∧ x q < x r ∧ x r < x p) := by
  rcases h with ⟨h1 | h1 | h1, h2 | h2 | h2⟩ | ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> omega

lemma cross_of {p q r s : V}
    (h : (x p < x r ∧ x r < x q ∧ x q < x s) ∨ (x p < x s ∧ x s < x q ∧ x q < x r) ∨
    (x q < x r ∧ x r < x p ∧ x p < x s) ∨ (x q < x s ∧ x s < x p ∧ x p < x r) ∨
    (x r < x p ∧ x p < x s ∧ x s < x q) ∨ (x r < x q ∧ x q < x s ∧ x s < x p) ∨
    (x s < x p ∧ x p < x r ∧ x r < x q) ∨ (x s < x q ∧ x q < x r ∧ x r < x p)) :
    Cross x p q r s := by
  unfold Cross Cyc
  rcases h with h | h | h | h | h | h | h | h <;> simp [h, h.1.trans h.2.1, h.2.1.trans h.2.2]

lemma nc (hE : IsTri x E) {p q r s : V} (h1 : E p q) (h2 : E r s) :
    ¬ (x p < x r ∧ x r < x q ∧ x q < x s) ∧ ¬ (x p < x s ∧ x s < x q ∧ x q < x r) ∧
    ¬ (x q < x r ∧ x r < x p ∧ x p < x s) ∧ ¬ (x q < x s ∧ x s < x p ∧ x p < x r) ∧
    ¬ (x r < x p ∧ x p < x s ∧ x s < x q) ∧ ¬ (x r < x q ∧ x q < x s ∧ x s < x p) ∧
    ¬ (x s < x p ∧ x p < x r ∧ x r < x q) ∧ ¬ (x s < x q ∧ x q < x r ∧ x r < x p) := by
  have := mt cross_of (hE.noncross _ _ _ _ h1 h2)
  simpa only [not_or] using this

lemma cyc_congr {x'""",1)
# apex
s=s.replace("""      unfold Cross Cyc at hcr; omega
  obtain ⟨w, hw, hmin⟩""","""      have := cross_lin hcr; omega
  obtain ⟨w, hw, hmin⟩""")
s=s.replace("""  have h1 := hE'.noncross _ _ _ _ h hrs
  have h2 := hE'.noncross _ _ _ _ hw.2 hrs
""","""  have h1 := nc hE' h hrs
  have h2 := nc hE' hw.2 hrs
  have hcr := cross_lin hcr
""")
s=s.replace("""      unfold Cross Cyc at *; omega
    rcases h3""","""      rcases hcr with hcr | hcr | hcr | hcr | hcr | hcr | hcr | hcr <;> omega
    rcases h3""")
s=s.replace("""  have := hE.noncross _ _ _ _ h h'
  unfold Quad Ico' Cross Cyc at *; omega
""","""  have := nc hE h h'
  unfold Quad Ico' Cyc at *
  rcases hQ with ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> first | omega | skip
  all_goals rcases hu with hu | hu | hu | hu <;> first | omega | skip
  all_goals rcases hv with hv | hv | hv | hv <;> omega
""")
s=s.replace("""      unfold Cross Cyc at hcr; omega
  obtain ⟨⟨u""","""      have := cross_lin hcr; omega
  obtain ⟨⟨u""")
i=s.index("    obtain ⟨w, hw1, hw2, hw3⟩ := apex hx' ht' (z := u)"); j=s.index("lemma tri_eq")
s=s[:i]+"""    have lin : ∀ b c, Cyc x' p b c ↔ x' p < x' b ∧ x' b < x' c := fun b c => by
      have := hm b; have := hm c; unfold Cyc; omega
    have hu1 := (lin _ _).1 hu
    have hc1 := (lin _ _).1 hc
    have hv1 : x' r ≤ x' v := by
      have := hm v; unfold Ico' Cyc at hv; omega
    obtain ⟨w, hw1, hw2, hw3⟩ := apex hx' ht' (z := u) (ht'.symm _ _ h1)
      (by unfold Cyc; omega)
    have hw : x' p < x' w ∧ x' w < x' q := by
      have := hm w; unfold Cyc at hw1; omega
    obtain ⟨u', v', h', hu', hv'⟩ := H p w q r (by unfold Cyc; omega) (by unfold Cyc; omega) hw3
      (ht'.symm _ _ hw2) h2 h3 h1
    have hu2 : x' u' < x' w := by
      have := hm u'; unfold Ico' Cyc at hu'; omega
    have hv2 : x' q ≤ x' v' ∧ x' v' < x' r := by
      have := hm v'; unfold Ico' Cyc at hv'; omega
    have hcr := nc hT' huv h'
    have := hm u'
    refine ih (x' w) hw.2 ((lin _ _).2 hw) hw3 (ht'.symm _ _ hw2) (ht'.symm _ _ h1) h'
      ((lin _ _).2 ⟨by omega, hu2⟩) ?_ rfl
    unfold Ico' Cyc; omega

"""+s[j:]
s=s.replace("(p := p) (q := q) (r := r) (u := u) (v := v) ?_ hq3\n          (ht.symm _ _ hq2)","(p := p) (q := q) (r := r) (u := u) (v := v) ?_ hq3\n          (ht.symm _ _ hq2)")
open('c1.lean','w').write(s)
