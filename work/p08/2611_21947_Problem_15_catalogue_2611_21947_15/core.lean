import Mathlib
namespace Swarm

/-- Signs of four vertices of the cube forming a regular tetrahedron. -/
def sg : Fin 4 → Fin 3 → ℤ := ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- The 14 sign patterns of a vector of `ℝ³`, up to a global sign. -/
def T : Fin 14 → Fin 3 → ℤ := ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![0,1,1], ![0,1,-1],
  ![1,0,1], ![1,0,-1], ![1,1,0], ![1,-1,0], ![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- Pattern `r` is nonzero and compatible with the sign vector `sg j`. -/
def act (r : Fin 14) (j : Fin 4) : Bool :=
  decide (r ≠ 0) && (decide (∀ k, 0 ≤ sg j k * T r k) || decide (∀ k, sg j k * T r k ≤ 0))

/-- Pattern `r` is active at `j` and has nonzero coordinate `k`. -/
def cv (r : Fin 14) (j : Fin 4) (k : Fin 3) : Bool := act r j && decide (T r k ≠ 0)

set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 1000

def Cover (r : Fin 4 → Fin 14) : Prop := ∀ j k, ∃ i, cv (r i) j k = true
instance (r : Fin 4 → Fin 14) : Decidable (Cover r ) := by unfold Cover; infer_instance
def Only (r : Fin 4 → Fin 14) (j : Fin 4) (k : Fin 3) (i : Fin 4) : Prop :=
  ∀ i', i' ≠ i → cv (r i') j k = false
instance (r : Fin 4 → Fin 14) (j : Fin 4) (k : Fin 3) (i : Fin 4) : Decidable (Only r j k i) := by unfold Only; infer_instance
def Single (r : Fin 4 → Fin 14) (i : Fin 4) (l m : Fin 3) : Prop :=
  ∃ j, Only r j l i ∧ Only r j m i
instance (r : Fin 4 → Fin 14) (i : Fin 4) (l m : Fin 3) : Decidable (Single r i l m) := by unfold Single; infer_instance
def Dbl (r : Fin 4 → Fin 14) (i : Fin 4) (l : Fin 3) (q : Fin 4) (k : Fin 3) : Prop :=
  ∃ j, Only r j l i ∧ Only r j k q ∧ ∀ i', i' ≠ i → i' ≠ q → act (r i') j = false
instance (r : Fin 4 → Fin 14) (i : Fin 4) (l : Fin 3) (q : Fin 4) (k : Fin 3) : Decidable (Dbl r i l q k) := by unfold Dbl; infer_instance
def Vert (r : Fin 4 → Fin 14) (i : Fin 4) (k : Fin 3) : Prop :=
  r i ≠ 0 ∧ ∀ q, q ≠ k → T (r i) q = 0
instance (r : Fin 4 → Fin 14) (i : Fin 4) (k : Fin 3) : Decidable (Vert r i k) := by unfold Vert; infer_instance
def Zer (r : Fin 4 → Fin 14) (i : Fin 4) (k : Fin 3) : Prop := r i ≠ 0 ∧ T (r i) k = 0
instance (r : Fin 4 → Fin 14) (i : Fin 4) (k : Fin 3) : Decidable (Zer r i k) := by unfold Zer; infer_instance

def CDep (r : Fin 4 → Fin 14) : Prop := ∃ i4 k, ∀ i, i ≠ i4 → Zer r i k
instance (r : Fin 4 → Fin 14) : Decidable (CDep r ) := by unfold CDep; infer_instance
def CA (r : Fin 4 → Fin 14) : Prop :=
  ∃ i0 i1, i1 ≠ i0 ∧ ∃ i2, i2 ≠ i0 ∧ i2 ≠ i1 ∧ Vert r i0 0 ∧ Vert r i1 1 ∧ Vert r i2 2
instance (r : Fin 4 → Fin 14) : Decidable (CA r ) := by unfold CA; infer_instance
def CE (r : Fin 4 → Fin 14) : Prop := ∀ i, Single r i 0 1 ∧ Single r i 1 2
instance (r : Fin 4 → Fin 14) : Decidable (CE r ) := by unfold CE; infer_instance
def CB (r : Fin 4 → Fin 14) : Prop :=
  ∃ l m, l < m ∧ ∃ i1, Single r i1 l m ∧ ∀ i, i ≠ i1 →
    (Zer r i l ∧ Zer r i m) ∨ (Single r i l m ∧
      T (r i) l * T (r i) m = - (T (r i1) l * T (r i1) m))
instance (r : Fin 4 → Fin 14) : Decidable (CB r ) := by unfold CB; infer_instance
def CC (r : Fin 4 → Fin 14) : Prop :=
  ∃ k l m, l < m ∧ k ≠ l ∧ k ≠ m ∧ ∃ i0, Vert r i0 k ∧ ∃ i1, i1 ≠ i0 ∧ Zer r i1 k ∧ Single r i1 l m ∧
    ∃ i2, i2 ≠ i0 ∧ i2 ≠ i1 ∧ Zer r i2 k ∧ Single r i2 l m ∧
      T (r i1) l * T (r i1) m = - (T (r i2) l * T (r i2) m)
instance (r : Fin 4 → Fin 14) : Decidable (CC r ) := by unfold CC; infer_instance
def CG (r : Fin 4 → Fin 14) : Prop :=
  ∃ k l, k ≠ l ∧ ∃ i1, Zer r i1 k ∧ ∃ i2, i2 ≠ i1 ∧ Zer r i2 k ∧ ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧
    Zer r i3 l ∧ ∃ i4, i4 ≠ i1 ∧ i4 ≠ i2 ∧ i4 ≠ i3 ∧ Zer r i4 l ∧
      Dbl r i1 l i3 k ∧ Dbl r i2 l i3 k ∧ Dbl r i1 l i4 k
instance (r : Fin 4 → Fin 14) : Decidable (CG r ) := by unfold CG; infer_instance
def CF (r : Fin 4 → Fin 14) : Prop :=
  ∃ i1, Zer r i1 0 ∧ ∃ i2, i2 ≠ i1 ∧ Zer r i2 1 ∧ ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ Zer r i3 2 ∧
    Dbl r i1 1 i2 0 ∧ Dbl r i1 2 i3 0 ∧ Dbl r i2 2 i3 1
instance (r : Fin 4 → Fin 14) : Decidable (CF r ) := by unfold CF; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma combi : ∀ r0 r1 r2 r3 : Fin 14, Cover ![r0,r1,r2,r3] →
    CDep ![r0,r1,r2,r3] ∨ CA ![r0,r1,r2,r3] ∨ CE ![r0,r1,r2,r3] ∨ CB ![r0,r1,r2,r3] ∨
    CC ![r0,r1,r2,r3] ∨ CG ![r0,r1,r2,r3] ∨ CF ![r0,r1,r2,r3] := by
  decide +kernel

end Swarm
