import Mathlib

namespace Swarm
open Matrix Polynomial

/-!
A finite digraph (loops and multiple arcs allowed) is encoded, up to isomorphism, by its
adjacency matrix `A : Matrix V V ℕ`, where `A v w` is the number of arcs `v → w`.
(Lei–Müller use the transpose convention; transposition changes neither the characteristic
polynomial nor the dimension of the `1`-eigenspace, so `a`, `b` and `δ` are unaffected.)
-/

/-- Strong connectivity of the digraph with adjacency matrix `A` (`A v w` = number of arcs
`v → w`): for every ordered pair of vertices `(v, w)` there is a directed path of positive
length from `v` to `w`. -/
def StronglyConnected {V : Type*} (A : Matrix V V ℕ) : Prop :=
  ∀ v w : V, Relation.TransGen (fun x y => 0 < A x y) v w

/-- `a(X)`: algebraic multiplicity of the eigenvalue `1` of the adjacency matrix
(= `-ord_{u=1} Z_X(u)` with `Z_X(u) = det(I - u A_X)⁻¹`), i.e. the multiplicity of `1` as a root
of the characteristic polynomial over `ℚ`. -/
noncomputable def algMult {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) : ℕ :=
  (A.map (Nat.cast : ℕ → ℚ)).charpoly.rootMultiplicity 1

/-- `b(X)`: geometric multiplicity of the eigenvalue `1` of the adjacency matrix, i.e.
`dim_ℚ ker(A_X - 1)`, which equals `rank_ℤ coker(I - A_X)` (the rank of the Bowen–Franks group). -/
noncomputable def geomMult {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) : ℕ :=
  Module.finrank ℚ (Module.End.eigenspace (Matrix.toLin' (A.map (Nat.cast : ℕ → ℚ))) 1)

/-- The defect `δ(X) = a(X) - b(X)`. -/
noncomputable def defect {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) : ℤ :=
  (algMult A : ℤ) - (geomMult A : ℤ)

/-- Adjacency matrix of layer `X_m` of the constant `ℤ_p`-tower of `X` with voltage `τ`:
the derived digraph with vertex set `V × ℤ/p^m` and one arc `(v, g) → (w, g + τ)` for each
arc `v → w` of `X` (here `τ` is reduced mod `p^m`). -/
noncomputable def constLayer (p : ℕ) [Fact p.Prime] {V : Type*} (A : Matrix V V ℕ) (τ : ℤ_[p]) (m : ℕ) :
    Matrix (V × ZMod (p ^ m)) (V × ZMod (p ^ m)) ℕ :=
  fun x y => if y.2 = x.2 + PadicInt.toZModPow m τ then A x.1 y.1 else 0

/-- Defect Conjecture (Lei–Müller, arXiv:2601.19571, Conjecture 7.11; restated in
Kundu–Müller–Newton–Stewart–Wang, arXiv:2609.16702): let `(X_m)_m` be a constant `ℤ_p`-tower
(voltage assignment sending every arc to one fixed `τ ∈ ℤ_p^×`) of strongly connected digraphs.
Then `δ(X_m) = δ(X)` for all `m`, where `δ = a - b`. -/
def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (A : Matrix (Fin r) (Fin r) ℕ) (τ : ℤ_[p]),
    IsUnit τ → (∀ m : ℕ, StronglyConnected (constLayer p A τ m)) →
    ∀ m : ℕ, defect (constLayer p A τ m) = defect A

/-- The counterexample digraph on 4 vertices (simple, no loops). -/
def A0 : Matrix (Fin 4) (Fin 4) ℕ := !![0,0,0,1; 0,0,0,1; 1,1,0,1; 1,1,1,0]

/-- Action of a layer's adjacency matrix on a vector. -/
lemma mulVec_layer (p : ℕ) [Fact p.Prime] {V : Type*} [Fintype V] (A : Matrix V V ℕ)
    (τ : ℤ_[p]) (m : ℕ) (x : V × ZMod (p ^ m) → ℚ) (v : V) (g : ZMod (p ^ m)) :
    ((constLayer p A τ m).map (Nat.cast : ℕ → ℚ) *ᵥ x) (v, g) =
      ∑ w, (A v w : ℚ) * x (w, g + PadicInt.toZModPow m τ) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, map_apply, constLayer]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [apply_ite (Nat.cast : ℕ → ℚ), ite_mul]


lemma algMult_A0 : algMult A0 = 0 := by
  unfold algMult
  apply rootMultiplicity_eq_zero
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  intro h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hmem := Module.End.mem_eigenspace_iff.mp hx.1
  have hne := hx.2
  rw [Matrix.toLin'_apply, one_smul] at hmem
  have e : ∀ i, (A0.map (Nat.cast : ℕ → ℚ) *ᵥ x) i = x i := fun i => congrFun hmem i
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp [mulVec, dotProduct, Fin.sum_univ_four, A0] at e0 e1 e2 e3
  apply hne
  funext i
  fin_cases i <;> simp <;> linarith


/-- The layer `X_1` of the constant `ℤ_2`-tower of `A0` with `τ = 1`, over `ℚ`. -/
noncomputable abbrev B1 : Matrix (Fin 4 × ZMod (2 ^ 1)) (Fin 4 × ZMod (2 ^ 1)) ℚ :=
  (constLayer 2 A0 (1 : ℤ_[2]) 1).map (Nat.cast : ℕ → ℚ)

lemma zmod2_cases : ∀ g : ZMod (2 ^ 1), g = 0 ∨ g = 1 := by decide

lemma zmod2_one_add_one : (1 : ZMod (2 ^ 1)) + 1 = 0 := by decide

lemma zmod2_two : (2 : ZMod (2 ^ 1)) = 0 := by decide

lemma B1_apply (x : Fin 4 × ZMod (2 ^ 1) → ℚ) (v : Fin 4) (g : ZMod (2 ^ 1)) :
    (B1 *ᵥ x) (v, g) = ∑ w, (A0 v w : ℚ) * x (w, g + 1) := by
  rw [B1, mulVec_layer]; simp

lemma zmod2_one_ne : (1 : ZMod (2 ^ 1)) ≠ 0 := by decide

lemma B1_apply0 (x : Fin 4 × ZMod (2 ^ 1) → ℚ) (v : Fin 4) :
    (B1 *ᵥ x) (v, 0) = ∑ w, (A0 v w : ℚ) * x (w, 1) := by
  rw [B1_apply, zero_add]

lemma B1_apply1 (x : Fin 4 × ZMod (2 ^ 1) → ℚ) (v : Fin 4) :
    (B1 *ᵥ x) (v, 1) = ∑ w, (A0 v w : ℚ) * x (w, 0) := by
  rw [B1_apply, zmod2_one_add_one]

/-- eigenvector for eigenvalue 1 -/
noncomputable def xv : Fin 4 × ZMod (2 ^ 1) → ℚ :=
  fun i => if i.2 = 0 then ![1, 1, -1, -1] i.1 else -(![1, 1, -1, -1] i.1)

/-- generalized eigenvector -/
noncomputable def yv : Fin 4 × ZMod (2 ^ 1) → ℚ :=
  fun i => if i.2 = 0 then ![-1, -1, 3, 0] i.1 else -(![-1, -1, 3, 0] i.1)

lemma B1_xv : B1 *ᵥ xv = xv := by
  funext ⟨v, g⟩
  rcases zmod2_cases g with rfl | rfl <;>
    simp only [B1_apply0, B1_apply1, Fin.sum_univ_four] <;> fin_cases v <;>
    simp [A0, xv]

lemma B1_yv : B1 *ᵥ yv - yv = xv := by
  funext ⟨v, g⟩
  rw [Pi.sub_apply]
  rcases zmod2_cases g with rfl | rfl <;>
    simp only [B1_apply0, B1_apply1, Fin.sum_univ_four] <;> fin_cases v <;>
    simp [A0, xv, yv] <;> norm_num

lemma geomMult_B1 : geomMult (constLayer 2 A0 (1 : ℤ_[2]) 1) ≤ 1 := by
  unfold geomMult
  have hx : xv ∈ Module.End.eigenspace (Matrix.toLin' B1) 1 := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul, B1_xv]
  refine finrank_le_one ⟨xv, hx⟩ ?_
  rintro ⟨w, hw⟩
  refine ⟨w (0, 0), ?_⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul] at hw
  have e : ∀ v g, (B1 *ᵥ w) (v, g) = w (v, g) := fun v g => congrFun hw (v, g)
  have h00 := e 0 0; have h10 := e 1 0; have h20 := e 2 0; have h30 := e 3 0
  have h01 := e 0 1; have h11 := e 1 1; have h21 := e 2 1; have h31 := e 3 1
  simp only [B1_apply0, B1_apply1, Fin.sum_univ_four] at h00 h10 h20 h30 h01 h11 h21 h31
  simp [A0] at h00 h10 h20 h30 h01 h11 h21 h31
  apply Subtype.ext
  funext ⟨v, g⟩
  rcases zmod2_cases g with rfl | rfl <;> fin_cases v <;> simp [xv] <;> linarith

lemma algMult_B1 : 2 ≤ algMult (constLayer 2 A0 (1 : ℤ_[2]) 1) := by
  unfold algMult
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq]
  set f := Matrix.toLin' B1
  have hfx : (f - (1 : ℚ) • 1) xv = 0 := by
    simp only [f, LinearMap.sub_apply, one_smul, one_apply_eq_self, Matrix.toLin'_apply, B1_xv,
      sub_self]
  have hfy : (f - (1 : ℚ) • 1) yv = xv := by
    simp only [f, LinearMap.sub_apply, one_smul, one_apply_eq_self, Matrix.toLin'_apply]
    exact B1_yv
  have hx : xv ∈ Module.End.maxGenEigenspace f 1 :=
    (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by rw [pow_one (f - (1 : ℚ) • 1)]; exact hfx⟩
  have hy : yv ∈ Module.End.maxGenEigenspace f 1 :=
    (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨2, by rw [pow_two (f - (1 : ℚ) • 1), mul_apply_eq_comp, hfy, hfx]⟩
  have hli : LinearIndependent ℚ ![(⟨xv, hx⟩ : Module.End.maxGenEigenspace f 1), ⟨yv, hy⟩] := by
    apply LinearIndependent.of_comp (Module.End.maxGenEigenspace f 1).subtype
    have hc : ((Module.End.maxGenEigenspace f 1).subtype ∘ ![(⟨xv, hx⟩ : Module.End.maxGenEigenspace f 1), ⟨yv, hy⟩])
        = ![xv, yv] := by
      ext i : 1; fin_cases i <;> rfl
    rw [hc, LinearIndependent.pair_iff]
    intro s t hst
    have a := congrFun hst (0, 0)
    have b := congrFun hst (2, 0)
    simp [xv, yv] at a b
    norm_num at a b
    constructor <;> linarith
  have := hli.fintype_card_le_finrank
  simpa using this

lemma defect_A0_le : defect A0 ≤ 0 := by
  unfold defect; rw [algMult_A0]; simp

lemma defect_B1_pos : 0 < defect (constLayer 2 A0 (1 : ℤ_[2]) 1) := by
  unfold defect
  have := algMult_B1; have := geomMult_B1
  omega


/-- The arc relation of layer `m` of the constant `ℤ_2`-tower of `A0` with `τ = 1`. -/
noncomputable abbrev R (m : ℕ) : Fin 4 × ZMod (2 ^ m) → Fin 4 × ZMod (2 ^ m) → Prop :=
  fun x y => 0 < constLayer 2 A0 (1 : ℤ_[2]) m x y

lemma step {m : ℕ} {v w : Fin 4} (g : ZMod (2 ^ m)) (h : 0 < A0 v w) :
    R m (v, g) (w, g + 1) := by
  simp [R, constLayer, h]

open Relation in
lemma loop2 {m : ℕ} (g : ZMod (2 ^ m)) : TransGen (R m) (0, g) (0, g + 2) := by
  have e : g + 2 = g + 1 + 1 := by ring
  rw [e]
  exact TransGen.head (step (w := 3) g (by decide)) (TransGen.single (step _ (by decide)))

open Relation in
lemma loop3 {m : ℕ} (g : ZMod (2 ^ m)) : TransGen (R m) (0, g) (0, g + 3) := by
  have e : g + 3 = g + 1 + 1 + 1 := by ring
  rw [e]
  exact TransGen.head (step (w := 3) g (by decide))
    (TransGen.head (step (w := 2) _ (by decide)) (TransGen.single (step _ (by decide))))

open Relation in
lemma refl2 {m : ℕ} (g : ZMod (2 ^ m)) (k : ℕ) :
    ReflTransGen (R m) (0, g) (0, g + 2 * (k : ZMod (2 ^ m))) := by
  induction k with
  | zero => simpa using ReflTransGen.refl
  | succ k ih =>
    have e : g + 2 * ((k + 1 : ℕ) : ZMod (2 ^ m)) = (g + 2 * (k : ZMod (2 ^ m))) + 2 := by
      push_cast; ring
    rw [e]
    exact ih.trans (loop2 _).to_reflTransGen

open Relation in
lemma plus1 {m : ℕ} (g : ZMod (2 ^ m)) : TransGen (R m) (0, g) (0, g + 1) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ^ m = k + 1 :=
    ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  have hk0 : (k : ZMod (2 ^ m)) + 1 = 0 := by
    have h : ((k + 1 : ℕ) : ZMod (2 ^ m)) = 0 := by rw [← hk]; exact ZMod.natCast_self _
    push_cast at h
    exact h
  have e : g + 1 = g + 3 + 2 * (k : ZMod (2 ^ m)) := by linear_combination (-2 : ZMod (2 ^ m)) * hk0
  rw [e]
  exact (loop3 g).trans_left (refl2 _ k)

open Relation in
lemma reachN {m : ℕ} (g : ZMod (2 ^ m)) (j : ℕ) :
    ReflTransGen (R m) (0, g) (0, g + (j : ZMod (2 ^ m))) := by
  induction j with
  | zero => simpa using ReflTransGen.refl
  | succ j ih =>
    have e : g + ((j + 1 : ℕ) : ZMod (2 ^ m)) = (g + (j : ZMod (2 ^ m))) + 1 := by
      push_cast; ring
    rw [e]
    exact ih.trans (plus1 _).to_reflTransGen

open Relation in
lemma reach00 {m : ℕ} (g h : ZMod (2 ^ m)) : ReflTransGen (R m) (0, g) (0, h) := by
  have e : h = g + (((h - g).val : ℕ) : ZMod (2 ^ m)) := by
    rw [ZMod.natCast_zmod_val]; ring
  rw [e]; exact reachN g _

open Relation in
lemma to0 {m : ℕ} (v : Fin 4) (g : ZMod (2 ^ m)) : ∃ c, ReflTransGen (R m) (v, g) (0, c) := by
  fin_cases v
  · exact ⟨g, ReflTransGen.refl⟩
  · exact ⟨_, ReflTransGen.head (step (w := 3) g (by decide))
      (ReflTransGen.single (step _ (by decide)))⟩
  · exact ⟨_, ReflTransGen.single (step g (by decide))⟩
  · exact ⟨_, ReflTransGen.single (step g (by decide))⟩

open Relation in
lemma from0 {m : ℕ} (w : Fin 4) (h : ZMod (2 ^ m)) : ∃ c, TransGen (R m) (0, c) (w, h) := by
  have e1 : h - 1 + 1 = h := sub_add_cancel h 1
  have e2 : h - 1 - 1 + 1 + 1 = h := by ring
  fin_cases w
  · refine ⟨h - 1 - 1, ?_⟩
    have := TransGen.head (step (v := 0) (w := 3) (h - 1 - 1) (by decide))
      (TransGen.single (step (v := 3) (w := 0) _ (by decide)))
    simpa [e2] using this
  · refine ⟨h - 1 - 1, ?_⟩
    have := TransGen.head (step (v := 0) (w := 3) (h - 1 - 1) (by decide))
      (TransGen.single (step (v := 3) (w := 1) _ (by decide)))
    simpa [e2] using this
  · refine ⟨h - 1 - 1, ?_⟩
    have := TransGen.head (step (v := 0) (w := 3) (h - 1 - 1) (by decide))
      (TransGen.single (step (v := 3) (w := 2) _ (by decide)))
    simpa [e2] using this
  · refine ⟨h - 1, ?_⟩
    have := TransGen.single (step (v := 0) (w := 3) (h - 1) (by decide))
    simpa [e1] using this

lemma sc_layers (m : ℕ) : StronglyConnected (constLayer 2 A0 (1 : ℤ_[2]) m) := by
  rintro ⟨v, g⟩ ⟨w, h⟩
  obtain ⟨c1, h1⟩ := to0 v g
  obtain ⟨c2, h2⟩ := from0 w h
  exact Relation.TransGen.trans_right (h1.trans (reach00 c1 c2)) h2

theorem solution : ¬ Statement := by
  intro H
  have := H 2 4 A0 1 isUnit_one sc_layers 1
  have h1 := defect_B1_pos
  have h2 := defect_A0_le
  omega

end Swarm
