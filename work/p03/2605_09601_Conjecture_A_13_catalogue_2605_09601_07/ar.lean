import Mathlib
namespace Swarm
/-- clock values: the position `J` of the vertex with label `j` -/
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

end Swarm
