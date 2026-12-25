s=open('c1.lean').read()
s=s.replace("""/-- every inner diagonal can be flipped -/""","""omit [Finite V] in
lemma cross_swap {a b c d : V} (h : Cross x a b c d) : Cross x a b d c := by
  apply cross_of; have := cross_lin h; tauto

lemma lin1 {p q r s a b : ℕ} (hl : p < q ∧ q < r ∧ r < s) (hb : p ≤ b) (ha : q < a ∧ a < s)
    (hb' : b < q ∨ s < b) (c1 : ¬ (b < q ∧ q < a ∧ a < r)) (c2 : ¬ (q < a ∧ a < r ∧ r < b))
    (c3 : ¬ (b < r ∧ r < a ∧ a < s)) (c4 : ¬ (r < a ∧ a < s ∧ s < b))
    (c5 : ¬ (p < b ∧ b < q ∧ q < a)) (c6 : ¬ (p < a ∧ a < s ∧ s < b)) : a = r ∧ b = p := by
  omega

/-- a chord crossing a diagonal of a quadrilateral but no side is the other diagonal -/
lemma cross_only (hx : Function.Injective x) {p q r s : V} (hQ : Quad x p q r s) {a b : V}
    (h : Cross x a b q s) (h6 : ¬ Cross x p q a b) (h7 : ¬ Cross x q r a b)
    (h8 : ¬ Cross x r s a b) (h9 : ¬ Cross x s p a b) : Same a b p r := by
  obtain ⟨x', hx', hc, hm, hl, -⟩ := quad_lin hx hQ
  have hcr : ∀ a b c d, Cross x a b c d ↔ Cross x' a b c d := by
    intro a b c d; simp only [Cross, hc]
  rw [hcr] at *
  have key : ∀ a b, ¬ Cross x' p q a b → ¬ Cross x' q r a b → ¬ Cross x' r s a b →
      ¬ Cross x' s p a b → (x' q < x' a ∧ x' a < x' s) → (x' b < x' q ∨ x' s < x' b) →
      a = r ∧ b = p := by
    intro a b h6 h7 h8 h9 h1 h2
    have := lin1 hl (hm b) h1 h2 (fun h => h7 (cross_of (by tauto)))
      (fun h => h7 (cross_of (by tauto))) (fun h => h8 (cross_of (by tauto)))
      (fun h => h8 (cross_of (by tauto))) (fun h => h6 (cross_of (by tauto)))
      (fun h => h9 (cross_of (by tauto)))
    exact ⟨hx' this.1, hx' this.2⟩
  have h := cross_lin h
  by_cases h1 : x' q < x' a ∧ x' a < x' s
  · exact Or.inr (key a b h6 h7 h8 h9 h1 (by clear h6 h7 h8 h9 key; omega))
  · have := key b a (mt cross_swap h6) (mt cross_swap h7) (mt cross_swap h8) (mt cross_swap h9)
      (by clear h6 h7 h8 h9 key; omega) (by clear h6 h7 h8 h9 key; omega)
    exact Or.inl ⟨this.2, this.1⟩

/-- every inner diagonal can be flipped -/""")
i=s.index("  have crossQ :"); j=s.index("  have csymm :")
s=s[:i]+s[j:]
s=s.replace("""hns (crossQ a b hcr (ht.""","""hns (cross_only hx hQ hcr (ht.""")
i=s.index("      obtain ⟨x', hx', hc', hm, hl, -⟩"); j=s.index("    have hns : ¬ Same a b p r")
s=s[:i]+"""      exact cross_only hx hQ2 (cswap _ _ _ _ hc) (fun h => s2 (csymm _ _ _ _ h))
        (fun h => s3 (csymm _ _ _ _ h)) (fun h => s4 (csymm _ _ _ _ h))
        (fun h => s1 (csymm _ _ _ _ h))
"""+s[j:]
open('c1.lean','w').write(s)
