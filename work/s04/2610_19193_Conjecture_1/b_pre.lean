
/-! ### Certificates for the types without congruence by position -/

/-- A type with an exact equal-area realization over `ℤ[√d]`, in units of `n/420`. -/
structure Cert where
  τ : List Ix
  d : ℕ
  xs : List (ℤ × ℤ)
  ys : List (ℤ × ℤ)
  fin : Option (Bool × Ix × Ix × Ix × Ix × Ix)

/-- star width -/
def dw (c : Cert) (i : Ix) : ℤ × ℤ := c.xs.getD i.r (0, 0) - c.xs.getD i.l (0, 0)
/-- star height -/
def dh (c : Cert) (i : Ix) : ℤ × ℤ := c.ys.getD i.t (0, 0) - c.ys.getD i.b (0, 0)

/-- sufficient condition for `z.1 + z.2 √d > 0` -/
def PosQ (d : ℕ) (z : ℤ × ℤ) : Prop :=
  (0 < z.1 ∧ d * z.2 ^ 2 < z.1 ^ 2) ∨ (0 < z.2 ∧ z.1 ^ 2 < d * z.2 ^ 2)

instance (d : ℕ) (z : ℤ × ℤ) : Decidable (PosQ d z) := by unfold PosQ; infer_instance

/-- the certificate conditions for one rectangle -/
def Good1 (d : ℕ) (w h : ℤ × ℤ) : Prop :=
  PosQ d w ∧ PosQ d h ∧ (w = (420, 0) ∨ PosQ d ((420, 0) - w)) ∧
  (h = (420, 0) ∨ PosQ d ((420, 0) - h)) ∧
  w.1 * h.1 + d * (w.2 * h.2) = 25200 ∧ w.1 * h.2 + w.2 * h.1 = 0

instance (d : ℕ) (w h : ℤ × ℤ) : Decidable (Good1 d w h) := by unfold Good1; infer_instance

/-- the final relations: congruent pair, or the relations of the `√19` tiling -/
def GoodFin (c : Cert) : Prop :=
  match c.fin with
  | none => ∃ i ∈ c.τ, ∃ j ∈ c.τ, i ≠ j ∧ dw c i = dw c j ∧ dh c i = dh c j
  | some (f, i1, i2, i4, i5, i6) =>
    let W := fun i => if f then dh c i else dw c i
    let H := fun i => if f then dw c i else dh c i
    i1 ∈ c.τ ∧ i2 ∈ c.τ ∧ i4 ∈ c.τ ∧ i5 ∈ c.τ ∧ i6 ∈ c.τ ∧
    (25 : ℤ) • W i5 = (63 : ℤ) • H i5 ∧ (5 : ℤ) • W i1 = (7 : ℤ) • H i4 ∧
    (10 : ℤ) • H i2 = (15 : ℤ) • H i4 - (3 : ℤ) • H i5 ∧
    (5 : ℤ) • W i2 = (21 : ℤ) • H i5 - (5 : ℤ) • W i1 ∧
    W i6 = W i1 - W i5 ∧ (2 : ℤ) • H i6 = (5 : ℤ) • H i4 - (7 : ℤ) • H i5

instance (c : Cert) : Decidable (GoodFin c) := by unfold GoodFin; split <;> infer_instance

/-- a certificate is good -/
def Good (c : Cert) : Prop :=
  c.xs.getD 0 (0, 0) = (0, 0) ∧ c.xs.getD 1 (0, 0) = (420, 0) ∧
  c.ys.getD 0 (0, 0) = (0, 0) ∧ c.ys.getD 1 (0, 0) = (420, 0) ∧ c.τ.length = 7 ∧
  (∀ i ∈ c.τ, Good1 c.d (dw c i) (dh c i)) ∧ GoodFin c

instance (c : Cert) : Decidable (Good c) := by unfold Good; infer_instance

/-- no two rectangles between the same two vertical, or the same two horizontal lines -/
def Ok (τ : List Ix) : Prop :=
  τ.Pairwise (fun i j => ¬ (i.l = j.l ∧ i.r = j.r) ∧ ¬ (i.b = j.b ∧ i.t = j.t))

instance (τ : List Ix) : Decidable (Ok τ) := by unfold Ok; infer_instance

