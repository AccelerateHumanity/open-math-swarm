
/-! ### Finite checks in the small cubes with `L = Fin 1` and `L = Fin 2` -/

/-- A numerical code of the layers. -/
def Layer.code {n : ℕ} : Layer (Fin n) → ℕ
  | .center => 0
  | .slice _ j => 1 + 4 * j.val
  | .face _ => 20

/-- The sign of a layer. -/
def Layer.sgn {n : ℕ} : Layer (Fin n) → Bool
  | .center => true
  | .slice s _ => s
  | .face s => s

/-- A label of the clusters of the small cubes: `20` center, `21` and `25` cross clusters, `22` and
`30` diagonal clusters, `26` and `126` the two clusters of type `(±1, ±2)`. -/
def lab {n : ℕ} (p : Point (Fin n)) : ℕ :=
  let a := p.x.code
  let b := p.y.code
  let c := p.z.code
  if a + b + c = 26 then
    if ((p.x.sgn ^^ (p.y.sgn ^^ p.z.sgn)) ^^
      (decide (a < b) ^^ (decide (b < c) ^^ decide (a < c)))) = true then 126 else 26
  else a + b + c

theorem lab_st_one : ∀ (l : Axis × Layer (Fin 1)) (p : Point (Fin 1)), p.IsCell →
    lab (st l p) = lab p := by decide +kernel

theorem lab_st_two : ∀ (l : Axis × Layer (Fin 2)) (p : Point (Fin 2)), p.IsCell →
    lab (st l p) = lab p := by decide +kernel

/-- `w` acts on the cells as the three-cycle `a ↦ b ↦ c ↦ a`. -/
def IsCyc {n : ℕ} (w : List (Axis × Layer (Fin n))) (a b c : Point (Fin n)) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ∀ p : Point (Fin n), p.IsCell →
    ev w p = if p = a then b else if p = b then c else if p = c then a else p

instance {n : ℕ} (w : List (Axis × Layer (Fin n))) (a b c : Point (Fin n)) :
    Decidable (IsCyc w a b c) := by unfold IsCyc; infer_instance

/-- first cell of the basic three-cycle in the diagonal cluster -/
def dA : Cell (Fin 1) := ⟨⟨.slice true 0, .slice false 0, .face true⟩, by decide⟩
/-- second cell -/
def dB : Cell (Fin 1) := ⟨⟨.slice false 0, .slice false 0, .face true⟩, by decide⟩
/-- third cell -/
def dC : Cell (Fin 1) := ⟨⟨.slice true 0, .face true, .slice true 0⟩, by decide⟩
/-- first cell of the basic three-cycle in the cross cluster -/
def cA : Cell (Fin 1) := ⟨⟨.center, .slice true 0, .face false⟩, by decide⟩
/-- second cell -/
def cB : Cell (Fin 1) := ⟨⟨.center, .face true, .slice true 0⟩, by decide⟩
/-- third cell -/
def cC : Cell (Fin 1) := ⟨⟨.face false, .slice true 0, .center⟩, by decide⟩
/-- first cell of the basic three-cycle in the cluster of `(1, 2, +∞)` -/
def pA : Cell (Fin 2) := ⟨⟨.slice true 0, .slice true 1, .face true⟩, by decide⟩
/-- second cell -/
def pB : Cell (Fin 2) := ⟨⟨.face true, .slice true 0, .slice true 1⟩, by decide⟩
/-- third cell -/
def pC : Cell (Fin 2) := ⟨⟨.slice false 1, .face false, .slice true 0⟩, by decide⟩
/-- first cell of the basic three-cycle in the cluster of `(2, 1, +∞)` -/
def nA : Cell (Fin 2) := ⟨⟨.slice true 0, .slice true 1, .face false⟩, by decide⟩
/-- second cell -/
def nB : Cell (Fin 2) := ⟨⟨.face false, .slice true 1, .slice false 0⟩, by decide⟩
/-- third cell -/
def nC : Cell (Fin 2) := ⟨⟨.slice true 1, .slice true 0, .face true⟩, by decide⟩

/-- commutator giving the diagonal three-cycle -/
def dW : List (Axis × Layer (Fin 1)) :=
  commW [(.x, .slice true 0)] (conjW [(.y, .face true)] [(.x, .slice false 0)])
/-- commutator giving the cross three-cycle -/
def cW : List (Axis × Layer (Fin 1)) :=
  commW (conjW [(.x, .center)] [(.y, .slice true 0)])
    (conjW [(.z, .center), (.y, .face true)] [(.y, .slice true 0)])
/-- basic commutator of slice twists -/
def sW : List (Axis × Layer (Fin 2)) := commW [(.x, .slice true 0)] [(.y, .slice true 1)]
/-- second commutator of slice twists -/
def pV : List (Axis × Layer (Fin 2)) := commW [(.y, .slice true 0)] [(.x, .slice false 1)]
/-- third commutator of slice twists -/
def nV : List (Axis × Layer (Fin 2)) := commW [(.z, .slice false 0)] [(.x, .slice true 1)]
/-- word of the three-cycle in the cluster of `(1, 2, +∞)` -/
def pW : List (Axis × Layer (Fin 2)) := commW pV (conjW [(.x, .face true)] sW)
/-- word of the three-cycle in the cluster of `(2, 1, +∞)` -/
def nW : List (Axis × Layer (Fin 2)) := commW nV (conjW [(.x, .face true)] sW)

theorem dW_cyc : IsCyc dW dA.1 dB.1 dC.1 := by decide +kernel
theorem cW_cyc : IsCyc cW cA.1 cB.1 cC.1 := by decide +kernel
theorem pW_cyc : IsCyc pW pA.1 pB.1 pC.1 := by decide +kernel
theorem nW_cyc : IsCyc nW nA.1 nB.1 nC.1 := by decide +kernel

theorem diag_words : ∀ p : Point (Fin 1), p.IsCell → lab p = 22 → p ≠ dA.1 → p ≠ dB.1 →
    ∃ w ∈ diagWords, ev w dA.1 = dA.1 ∧ ev w dB.1 = dB.1 ∧ ev w dC.1 = p := by decide +kernel
theorem cross_words : ∀ p : Point (Fin 1), p.IsCell → lab p = 21 → p ≠ cA.1 → p ≠ cB.1 →
    ∃ w ∈ crossWords, ev w cA.1 = cA.1 ∧ ev w cB.1 = cB.1 ∧ ev w cC.1 = p := by decide +kernel

/-- the letters which are slice twists -/
def IsSliceLetter {n : ℕ} (l : Axis × Layer (Fin n)) : Prop := l.2 ≠ .center ∧ l.2.isFace = false

instance {n : ℕ} (l : Axis × Layer (Fin n)) : Decidable (IsSliceLetter l) := by
  unfold IsSliceLetter; infer_instance

theorem pos_words : ∀ p : Point (Fin 2), p.IsCell → lab p = lab pA.1 → p ≠ pA.1 → p ≠ pB.1 →
    p ≠ pC.1 → ∃ w ∈ posWords, (∀ l ∈ w, IsSliceLetter l) ∧ ev (conjW w sW) pA.1 = pA.1 ∧
      ev (conjW w sW) pB.1 = pB.1 ∧ ev (conjW w sW) pC.1 = p := by decide +kernel
theorem neg_words : ∀ p : Point (Fin 2), p.IsCell → lab p = lab nA.1 → p ≠ nA.1 → p ≠ nB.1 →
    p ≠ nC.1 → ∃ w ∈ negWords, (∀ l ∈ w, IsSliceLetter l) ∧ ev (conjW w sW) nA.1 = nA.1 ∧
      ev (conjW w sW) nB.1 = nB.1 ∧ ev (conjW w sW) nC.1 = p := by decide +kernel

theorem lab_one : ∀ p : Point (Fin 1), p.IsCell → lab p = 20 ∨ lab p = 21 ∨ lab p = 22 := by
  decide +kernel
theorem lab_center_one : ∀ p : Point (Fin 1), p.IsCell → lab p = 20 →
    (p.x = .center ∧ p.y = .center) ∨ (p.y = .center ∧ p.z = .center) ∨
    (p.x = .center ∧ p.z = .center) := by decide +kernel

theorem lab_two : ∀ p : Point (Fin 2), p.IsCell → lab p ≠ lab pA.1 → lab p ≠ lab nA.1 →
    ∃ (j : Fin 2) (q : Point (Fin 1)), q.IsCell ∧ q.map (fun _ => j) = p := by decide +kernel
theorem lab_center_two : ∀ p : Point (Fin 2), p.IsCell →
    ((p.x = .center ∧ p.y = .center) ∨ (p.y = .center ∧ p.z = .center) ∨
    (p.x = .center ∧ p.z = .center)) → lab p ≠ lab pA.1 ∧ lab p ≠ lab nA.1 := by decide +kernel

/-- a representative of the cluster with a given label -/
def labRep (n : ℕ) : Point (Fin 2) :=
  if n = 21 then ⟨.slice true 0, .center, .face true⟩
  else if n = 25 then ⟨.slice true 1, .center, .face true⟩
  else if n = 22 then ⟨.slice true 0, .slice true 0, .face true⟩
  else if n = 30 then ⟨.slice true 1, .slice true 1, .face true⟩
  else if n = lab pA.1 then ⟨.slice true 0, .slice true 1, .face true⟩
  else ⟨.slice true 1, .slice true 0, .face true⟩

theorem reach_words : ∀ p : Point (Fin 2), p.IsCell → ¬ ((p.x = .center ∧ p.y = .center) ∨
    (p.y = .center ∧ p.z = .center) ∨ (p.x = .center ∧ p.z = .center)) →
    (labRep (lab p)).IsCell ∧ ∃ w ∈ reachWords, ev w (labRep (lab p)) = p := by decide +kernel

instance : Fintype Color :=
  ⟨{.red, .white, .green, .orange, .yellow, .blue}, fun a => by cases a <;> simp⟩

theorem solved_count : ∀ p : Point (Fin 2), p.IsCell → ¬ ((p.x = .center ∧ p.y = .center) ∨
    (p.y = .center ∧ p.z = .center) ∨ (p.x = .center ∧ p.z = .center)) → ∀ γ : Color,
    (Finset.univ.filter fun q : Point (Fin 2) =>
      q.IsCell ∧ lab q = lab p ∧ q.solvedColor = γ).card = 4 := by decide +kernel

theorem center_lab_two : ∀ p : Point (Fin 2), p.IsCell →
    ((p.x = .center ∧ p.y = .center) ∨ (p.y = .center ∧ p.z = .center) ∨
    (p.x = .center ∧ p.z = .center)) → lab p = 20 := by decide +kernel
theorem noncenter_lab_two : ∀ p : Point (Fin 2), p.IsCell →
    ¬ ((p.x = .center ∧ p.y = .center) ∨ (p.y = .center ∧ p.z = .center) ∨
    (p.x = .center ∧ p.z = .center)) → lab p ≠ 20 := by decide +kernel
