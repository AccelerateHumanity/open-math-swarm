import Mathlib

namespace Swarm

/-- The ring of real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- `evalNC P v` is the value `P(v 0, ..., v (k-1))` of a polynomial `P` with integer
coefficients in `k` non-commuting variables at a tuple `v` of real `n × n` matrices. -/
noncomputable def evalNC {n k : ℕ} (P : FreeAlgebra ℤ (Fin k)) (v : Fin k → Mat n) : Mat n :=
  FreeAlgebra.lift ℤ v P

/-- Definition 5 (i): `A` is weakly algebraic if there are `l ≥ 0` and an integer polynomial `P`
in the non-commuting variables `X_0, ..., X_l` with `P(A, B_1, ..., B_l) = 0` for all real
`n × n` matrices `B_1, ..., B_l`, but `P(C_0, ..., C_l) ≠ 0` for some `C_0, ..., C_l`. -/
def WeaklyAlgebraic {n : ℕ} (A : Mat n) : Prop :=
  ∃ (l : ℕ) (P : FreeAlgebra ℤ (Fin (l + 1))),
    (∀ B : Fin l → Mat n, evalNC P (Fin.cons A B : Fin (l + 1) → Mat n) = 0) ∧
    ∃ C : Fin (l + 1) → Mat n, evalNC P C ≠ 0

/-- Definition 5 (ii): `B, C` are weakly algebraically independent if every integer polynomial `P`
in two non-commuting variables with `P(B, C) = 0` vanishes on all pairs of real `n × n`
matrices. -/
def WeaklyAlgIndep {n : ℕ} (B C : Mat n) : Prop :=
  ∀ P : FreeAlgebra ℤ (Fin 2), evalNC P ![B, C] = 0 →
    ∀ C₀ C₁ : Mat n, evalNC P ![C₀, C₁] = 0

/-- Claim (I): `A` is transcendental, i.e. `P(A) ≠ 0` for every nonzero `P ∈ ℤ[X]`. -/
def ClaimI {n : ℕ} (A : Mat n) : Prop := Transcendental ℤ A

/-- Claim (II): `A` is not weakly algebraic. -/
def ClaimII {n : ℕ} (A : Mat n) : Prop := ¬ WeaklyAlgebraic A

/-- Claim (III): `A = B + C` with `B, C` weakly algebraically independent. -/
def ClaimIII {n : ℕ} (A : Mat n) : Prop := ∃ B C : Mat n, A = B + C ∧ WeaklyAlgIndep B C

/-- Problem 6 of J. Schleischitz, "Maillet's property and Mahler's Conjecture on Liouville numbers
fail for matrices" (arXiv:2403.14434), first form: when `n ≥ 2`, a real `n × n` matrix `A` is
transcendental if and only if it is a sum of two weakly algebraically independent matrices,
(I) ⟺ (III). (The stronger form (I) ⟺ (II) ⟺ (III) implies this one; it is refuted, for every
single `n ≥ 2`, in `strong_form_fails` below.) -/
def Statement : Prop := ∀ n : ℕ, 2 ≤ n → ∀ A : Mat n, ClaimI A ↔ ClaimIII A

/-- If a two-variable polynomial `P` vanishes at `(A, B)` for all `B`, but not identically, then
(III) fails for `A`. -/
lemma not_claimIII {n : ℕ} {A : Mat n} (P : FreeAlgebra ℤ (Fin 2))
    (h0 : ∀ B : Mat n, evalNC P ![A, B] = 0) (h1 : ∃ X Y : Mat n, evalNC P ![X, Y] ≠ 0) :
    ¬ ClaimIII A := by
  rintro ⟨B, C, rfl, h⟩
  obtain ⟨X, Y, hXY⟩ := h1
  let s : Fin 2 → FreeAlgebra ℤ (Fin 2) :=
    ![FreeAlgebra.ι ℤ 0 + FreeAlgebra.ι ℤ 1, FreeAlgebra.ι ℤ 0]
  have key : ∀ U V : Mat n,
      evalNC (FreeAlgebra.lift ℤ s P) ![U, V] = evalNC P ![U + V, U] := by
    intro U V
    have : (FreeAlgebra.lift ℤ ![U, V]).comp (FreeAlgebra.lift ℤ s)
        = FreeAlgebra.lift ℤ ![U + V, U] := by
      ext i
      fin_cases i <;> simp [s]
    exact DFunLike.congr_fun this P
  apply hXY
  have := h (FreeAlgebra.lift ℤ s P) (by rw [key]; exact h0 B) Y (X - Y)
  rw [key] at this
  simpa using this

/-- In the same situation (II) fails for `A`. -/
lemma not_claimII {n : ℕ} {A : Mat n} (P : FreeAlgebra ℤ (Fin 2))
    (h0 : ∀ B : Mat n, evalNC P ![A, B] = 0) (h1 : ∃ X Y : Mat n, evalNC P ![X, Y] ≠ 0) :
    ¬ ClaimII A := by
  obtain ⟨X, Y, hXY⟩ := h1
  refine not_not.mpr ⟨1, P, fun B => ?_, ![X, Y], hXY⟩
  have : (Fin.cons A B : Fin 2 → Mat n) = ![A, B 0] := by
    ext i; fin_cases i <;> rfl
  rw [this]
  exact h0 _

/-- A diagonal matrix with a transcendental entry is transcendental. -/
lemma transcendental_diagonal {n : ℕ} (d : Fin n → ℝ) (i : Fin n) (h : Transcendental ℤ (d i)) :
    Transcendental ℤ (Matrix.diagonal d : Mat n) := by
  rintro ⟨p, hp, hp0⟩
  refine h ⟨p, hp, ?_⟩
  have h2 : (Matrix.diagonal d : Mat n) = Matrix.diagonalAlgHom ℤ d := rfl
  rw [h2, Polynomial.aeval_algHom_apply] at hp0
  have h3 := congrFun (congrFun hp0 i) i
  have h4 : (Polynomial.aeval d p) i = 0 := by simpa using h3
  have h5 := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℤ (fun _ : Fin n => ℝ) i) d p
  simpa [h4] using h5

/-- The polynomial `X Y X² - X² Y X`. -/
noncomputable def Q : FreeAlgebra ℤ (Fin 2) :=
  FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 1 * (FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 0)
    - FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0

lemma evalNC_Q {n : ℕ} (X Y : Mat n) :
    evalNC Q ![X, Y] = X * Y * (X * X) - X * X * Y * X := by
  simp [evalNC, Q]

/-- `Q` is not an identity of real `n × n` matrices when `n ≥ 2`. -/
lemma Q_ne {n : ℕ} (hn : 2 ≤ n) : ∃ X Y : Mat n, evalNC Q ![X, Y] ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : j ≠ i := by simp [i, j]
  refine ⟨Matrix.diagonal (fun k => if k = i then 1 else 2), Matrix.of fun _ _ => 1, fun h => ?_⟩
  have := congrFun (congrFun h i) j
  rw [evalNC_Q] at this
  simp only [Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.of_apply, Matrix.zero_apply, ite_eq_right hij, ite_true] at this
  norm_num at this

/-- `Q` vanishes at `(A, B)` for every `B` if `A` is a real multiple of a diagonal idempotent
with a single nonzero entry. -/
lemma Q_single {n : ℕ} (i : Fin n) (t : ℝ) (B : Mat n) :
    evalNC Q ![Matrix.diagonal (Pi.single i t), B] = 0 := by
  rw [evalNC_Q]
  ext a b
  simp only [Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
  ring

/-- `Q` vanishes at `(A, B)` for every `B` if `A` is scalar. -/
lemma Q_scalar {n : ℕ} (t : ℝ) (B : Mat n) :
    evalNC Q ![Matrix.diagonal (fun _ => t), B] = 0 := by
  rw [evalNC_Q]
  ext a b
  simp only [Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.zero_apply]
  ring

/-- For every `n ≥ 2` and every transcendental real `t`, the scalar matrix `t I` satisfies (I),
but neither (II) nor (III). -/
theorem scalar_counterexample {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : Transcendental ℤ t) :
    ClaimI (Matrix.diagonal (fun _ => t) : Mat n) ∧
    ¬ ClaimII (Matrix.diagonal (fun _ => t) : Mat n) ∧
    ¬ ClaimIII (Matrix.diagonal (fun _ => t) : Mat n) :=
  ⟨transcendental_diagonal _ ⟨0, by omega⟩ ht, not_claimII Q (Q_scalar t) (Q_ne hn),
    not_claimIII Q (Q_scalar t) (Q_ne hn)⟩

/-- For every `n ≥ 2` and every transcendental real `t`, the non-scalar matrix
`diag(0, ..., t, ..., 0)` satisfies (I), but neither (II) nor (III). -/
theorem nonscalar_counterexample {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {t : ℝ}
    (ht : Transcendental ℤ t) :
    ClaimI (Matrix.diagonal (Pi.single i t) : Mat n) ∧
    ¬ ClaimII (Matrix.diagonal (Pi.single i t) : Mat n) ∧
    ¬ ClaimIII (Matrix.diagonal (Pi.single i t) : Mat n) :=
  ⟨transcendental_diagonal _ i (by simpa using ht), not_claimII Q (Q_single i t) (Q_ne hn),
    not_claimIII Q (Q_single i t) (Q_ne hn)⟩

/-- A transcendental real number exists (Liouville's constant). -/
lemma exists_transcendental : ∃ t : ℝ, Transcendental ℤ t :=
  ⟨liouvilleNumber (2 : ℕ), transcendental_liouvilleNumber le_rfl⟩

/-- The equivalence (I) ⟺ (III) fails for every single `n ≥ 2`. -/
theorem fails_for_every_n (n : ℕ) (hn : 2 ≤ n) : ¬ ∀ A : Mat n, ClaimI A ↔ ClaimIII A := by
  obtain ⟨t, ht⟩ := exists_transcendental
  obtain ⟨h1, -, h3⟩ := scalar_counterexample hn ht
  exact fun h => h3 ((h _).mp h1)

/-- The stronger form (I) ⟺ (II) ⟺ (III) also fails for every single `n ≥ 2`. -/
theorem strong_form_fails (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ A : Mat n, (ClaimI A ↔ ClaimII A) ∧ (ClaimII A ↔ ClaimIII A) :=
  fun h => fails_for_every_n n hn fun A => (h A).1.trans (h A).2

/-- Problem 6 has a negative answer. -/
theorem solution : ¬ Statement := fun h => fails_for_every_n 2 le_rfl (h 2 le_rfl)

end Swarm

/-! Reviewer's sanity checks (meaning of the definitions). -/
namespace Swarm
example {n : ℕ} (A : Mat n) :
    ClaimI A ↔ ∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval A P ≠ 0 := by
  unfold ClaimI Transcendental IsAlgebraic
  push Not
  rfl
example {n k : ℕ} (v : Fin k → Mat n) (i : Fin k) : evalNC (FreeAlgebra.ι ℤ i) v = v i := by
  simp [evalNC]
example {n k : ℕ} (v : Fin k → Mat n) (c : ℤ) :
    evalNC (algebraMap ℤ (FreeAlgebra ℤ (Fin k)) c) v = (c : Mat n) := by
  simp [evalNC]
example {n k : ℕ} (v : Fin k → Mat n) (P R : FreeAlgebra ℤ (Fin k)) :
    evalNC (P * R) v = evalNC P v * evalNC R v ∧ evalNC (P + R) v = evalNC P v + evalNC R v := by
  simp [evalNC]
/-- The two variables really do not commute. -/
example : FreeAlgebra.ι ℤ (0 : Fin 2) * FreeAlgebra.ι ℤ 1 ≠ FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0 := by
  intro h
  have := congrArg (fun P => evalNC (n := 2) P ![!![0,1;0,0], !![0,0;1,0]]) h
  have := congrFun (congrFun this 0) 0
  simp [evalNC] at this
end Swarm
#print axioms Swarm.scalar_counterexample
#print axioms Swarm.nonscalar_counterexample
#print axioms Swarm.fails_for_every_n
#print axioms Swarm.strong_form_fails
#print axioms Swarm.solution
