s=open('p3.lean').read()
i=s.index("lemma smaller_wit")
new="""/-- clock values: the position `J` of the vertex with label `j` -/
def Clk (M j J : ℕ) : Prop := (J = j ∧ j ≤ M) ∨ (0 < j ∧ j < M ∧ J + j = 2 * M)

/-- the same as `Cyc`, for numbers -/
def CycN (a b c : ℕ) : Prop := (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

lemma quad4 {P Q R S : ℕ} (h1 : CycN P Q R) (h2 : CycN R S P) :
    (P < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < P) ∨ (R < S ∧ S < P ∧ P < Q) ∨
    (S < P ∧ P < Q ∧ Q < R) := by
  unfold CycN at *; omega

set_option maxHeartbeats 1000000 in
lemma wit_up {M p q r s L Q R S LL : ℕ} (hp : 0 < p ∧ p < M) (cr : Clk M r R) (cq : Clk M q Q)
    (cs : Clk M s S) (cL : Clk M L LL)
    (one : (q < p ∧ p < r ∧ p < s) ∨ (r < p ∧ p < q ∧ p < s) ∨ (s < p ∧ p < q ∧ p < r))
    (hL : p < L) (lL : L = M ∨ LL ≠ L)
    (lr : (r = M ∨ R ≠ r) → p < r → L ≤ r) (ls : (s = M ∨ S ≠ s) → p < s → L ≤ s)
    (er : L = r → LL = R) (es : L = s → LL = S)
    (hQ : (p < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < p) ∨ (R < S ∧ S < p ∧ p < Q) ∨
      (S < p ∧ p < Q ∧ Q < R)) : LL = R ∨ CycN R LL S := by
  unfold CycN
  have hLL : M ≤ LL ∧ LL ≤ 2 * M := by unfold Clk at cL; omega
  rcases hQ with hQ | hQ | hQ | hQ <;> rcases cr with cr | cr <;> rcases cs with cs | cs <;>
    rcases cL with cL | cL <;> unfold Clk at cq <;> omega

set_option maxHeartbeats 2000000 in
lemma wit_low {M p q r s b U L P Q R S UU LL : ℕ} (hb : p < b ∧ b < M)
    (cp : Clk M p P) (cq : Clk M q Q) (cr : Clk M r R) (cs : Clk M s S)
    (cU : UU = U) (cL : Clk M L LL)
    (one : (q = b ∧ b < r ∧ b < s ∧ Q ≠ q) ∨ (r = b ∧ b < q ∧ b < s ∧ R ≠ r) ∨
      (s = b ∧ b < q ∧ b < r ∧ S ≠ s))
    (hU : U < b) (hL : b < L) (lL : L = M ∨ LL ≠ L)
    (up' : P = p → p ≤ U) (uq : Q = q → q ≤ b → q ≤ U)
    (lr : (r = M ∨ R ≠ r) → b < r → L ≤ r) (ls : (s = M ∨ S ≠ s) → b < s → L ≤ s)
    (lq : (q = M ∨ Q ≠ q) → b < q → L ≤ q)
    (ep : U = p → UU = P) (er : L = r → LL = R) (es : L = s → LL = S) (eq : L = q → LL = Q)
    (hQ : (P < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < P) ∨ (R < S ∧ S < P ∧ P < Q) ∨
      (S < P ∧ P < Q ∧ Q < R)) : (UU = P ∨ CycN P UU Q) ∧ (LL = R ∨ CycN R LL S) := by
  unfold CycN
  have hLL : M ≤ LL ∧ LL ≤ 2 * M := by unfold Clk at cL; omega
  constructor
  · clear lr ls lq er es eq lL cL hL hLL
    rcases one with one | one | one <;> rcases hQ with hQ | hQ | hQ | hQ <;>
      rcases cp with cp | cp <;> rcases cq with cq | cq <;>
      unfold Clk at cr cs <;> omega
  · clear up' uq ep cU hU
    rcases one with one | one | one <;> rcases hQ with hQ | hQ | hQ | hQ <;>
      rcases cr with cr | cr <;> rcases cs with cs | cs <;> rcases cL with cL | cL <;>
      unfold Clk at cp cq <;> omega

"""
s=s[:i]+new+s[i:]
i=s.index("  have cL := clock_or up L\n  have cp := clock_or up p; have cq := clock_or up q\n  have cr := clock_or up r; have cs := clock_or up s\n  have ub")
s=s[:i]+"""  have cL : Clk M L.val (clock up L) := clock_or up L
  have cp : Clk M p.val (clock up p) := clock_or up p
  have cq : Clk M q.val (clock up q) := clock_or up q
  have cr : Clk M r.val (clock up r) := clock_or up r
  have cs : Clk M s.val (clock up s) := clock_or up s
  have ub : clock up b = b.val → U.val = b.val := fun h => by
    have := u3 b h (by omega); omega
  have ub' : clock up b ≠ b.val → U.val < b.val := fun h => by
    have : U.val = b.val → clock up U = clock up b := fin_clock up
    omega
  have o1 := quad4 hQ.1 hQ.2
  have o2 := quad4 hQ.2 hQ.1
  have fb : ∀ z : Fin (M + 1), b.val = z.val → clock up b = clock up z := fun z => fin_clock up
  have fL : ∀ z : Fin (M + 1), L.val = z.val → clock up L = clock up z := fun z => fin_clock up
  have fU : ∀ z : Fin (M + 1), U.val = z.val → clock up U = clock up z := fun z => fin_clock up
  by_cases hub : up b = true
  · have hb1 := upb.1 hub
    have hU := ub hb1
    rw [ite_eq_left hub] at hif
    rcases hif with hif | hif
    · left
      have hbp : b = p := Fin.ext hif
      subst hbp
      have hUb : U = b := Fin.ext hU
      refine ⟨Or.inl (by rw [hUb]), ?_⟩
      rw [hb1] at o1
      exact wit_up ⟨by omega, hbM⟩ cr cq cs cL (by omega) l2 l1 (l3 r) (l3 s) (fL r) (fL s) o1
    · right
      have hbp : b = r := Fin.ext hif
      subst hbp
      have hUb : U = b := Fin.ext hU
      refine ⟨?_, Or.inl (by rw [hUb])⟩
      rw [hb1] at o2
      exact wit_up ⟨by omega, hbM⟩ cp cs cq cL (by omega) l2 l1 (l3 p) (l3 q) (fL p) (fL q) o2
  · have hb1 := mt upb.2 hub
    have hU := ub' hb1
    rw [ite_eq_right hub] at hif
    have gq := fb q; have gr := fb r; have gs := fb s; have gp := fb p
    rcases hif with hif | hif
    · left
      have hbp : a = p := Fin.ext hif
      subst hbp
      exact wit_low (b := b.val) ⟨hab, hbM⟩ cp cq cr cs u1 cL (by omega) hU l2 l1
        (fun h => u3 a h (by omega)) (fun h h' => u3 q h (by omega)) (l3 r) (l3 s) (l3 q)
        (fU a) (fL r) (fL s) (fL q) o1
    · right
      have hbp : a = r := Fin.ext hif
      subst hbp
      exact (wit_low (b := b.val) ⟨hab, hbM⟩ cr cs cp cq u1 cL (by omega) hU l2 l1
        (fun h => u3 a h (by omega)) (fun h h' => u3 s h (by omega)) (l3 p) (l3 q) (l3 s)
        (fU a) (fL p) (fL q) (fL s) o2).symm

end labels
"""
open('p3.lean','w').write(s)
