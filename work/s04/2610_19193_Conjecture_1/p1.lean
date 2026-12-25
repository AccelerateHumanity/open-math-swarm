import Mathlib

namespace Swarm

open Set Filter

/-- An axis-parallel rectangle `[l,r] × [b,t]` in the plane (real corner coordinates). -/
structure Rect where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ

namespace Rect

/-- The closed region of the plane occupied by the rectangle. -/
def region (R : Rect) : Set (ℝ × ℝ) := Icc R.l R.r ×ˢ Icc R.b R.t

/-- The width of the rectangle. -/
def width (R : Rect) : ℝ := R.r - R.l

/-- The height of the rectangle. -/
def height (R : Rect) : ℝ := R.t - R.b

/-- The area of the rectangle. -/
def area (R : Rect) : ℝ := R.width * R.height

/-- Two rectangles are congruent if they have the same side lengths, possibly after rotation. -/
def Congruent (R S : Rect) : Prop :=
  (R.width = S.width ∧ R.height = S.height) ∨ (R.width = S.height ∧ R.height = S.width)

end Rect

/-- `P` is a Mondrian partition of the canvas `[0,n] × [0,n]`: finitely many axis-parallel rectangles
with positive integer side lengths, with pairwise disjoint interiors, covering exactly the canvas,
and pairwise noncongruent (also after rotation). -/
structure IsMondrianPartition (n : ℕ) (P : Finset Rect) : Prop where
  int_sides : ∀ R ∈ P, ∃ w h : ℕ, 0 < w ∧ 0 < h ∧ R.width = w ∧ R.height = h
  disjoint : ∀ R ∈ P, ∀ S ∈ P, R ≠ S → Disjoint (interior R.region) (interior S.region)
  cover : ⋃ R ∈ P, R.region = Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n
  noncongruent : ∀ R ∈ P, ∀ S ∈ P, R ≠ S → ¬ R.Congruent S

/-- The defect of a partition: largest area minus smallest area. -/
noncomputable def defect (P : Finset Rect) : ℝ :=
  sSup (Rect.area '' (P : Set Rect)) - sInf (Rect.area '' (P : Set Rect))

/-- `M7 n` is the minimum defect over all Mondrian partitions of the `n × n` canvas into exactly
seven rectangles (`⊤` if there is no such partition). -/
noncomputable def M7 (n : ℕ) : EReal :=
  ⨅ P : {P : Finset Rect // IsMondrianPartition n P ∧ P.card = 7}, ((defect P.1 : ℝ) : EReal)

/-- Conjecture 1 of O'Kuhn and Slaughter, "A Bounded-Defect Construction for the Mondrian Art
Problem" (arXiv:2610.19193): for partitions of the `n × n` square into seven pairwise noncongruent
integer-sided rectangles, the lower limit of the minimum defect, as `n → ∞`, equals `280`. -/
def Statement : Prop := liminf M7 atTop = 280

/-! ### Combinatorial types -/

/-- A rectangle of a combinatorial type: indices of the lines carrying its four sides.
Index `0` is the left (bottom) side of the canvas and index `1` the right (top) side. -/
structure Ix where
  l : ℕ
  r : ℕ
  b : ℕ
  t : ℕ
deriving DecidableEq

/-- evaluation of an index rectangle at line coordinates -/
def ev (x y : ℕ → ℝ) (i : Ix) : Rect := ⟨x i.l, x i.r, y i.b, y i.t⟩

/-- reflection in the diagonal -/
def sw (i : Ix) : Ix := ⟨i.b, i.t, i.l, i.r⟩

/-- lift the bottom side to line `s` -/
def push (s : ℕ) (i : Ix) : Ix := if i.b = 0 then ⟨i.l, i.r, s, i.t⟩ else i

/-- insert a new bottom left rectangle below an initial part of the bottom rectangles -/
def go (s : ℕ) : List Ix → List Ix → List (List Ix)
  | _, [] => []
  | A, j :: B =>
    (if j.b = 0 then [⟨0, j.r, 0, s⟩ :: ((A ++ [j]).map (push s) ++ B)] else []) ++ go s (A ++ [j]) B

/-- all insertions of a new corner rectangle -/
def children (s : ℕ) (τ : List Ix) : List (List Ix) :=
  go s [] τ ++ (go s [] (τ.map sw)).map (List.map sw)

/-- list of combinatorial types with `k` rectangles -/
def types : ℕ → List (List Ix)
  | 0 => []
  | 1 => [[⟨0, 1, 0, 1⟩]]
  | k + 2 => (types (k + 1)).flatMap (children (k + 2))

theorem mem_go (s : ℕ) (j : Ix) (hj : j.b = 0) (B : List Ix) : ∀ (A pre : List Ix),
    (⟨0, j.r, 0, s⟩ :: ((pre ++ A ++ [j]).map (push s) ++ B)) ∈ go s pre (A ++ j :: B) := by
  intro A
  induction A with
  | nil => intro pre; simp [go, hj]
  | cons a A ih =>
    intro pre
    have := ih (pre ++ [a])
    rw [List.cons_append, go]
    apply List.mem_append_right
    simpa using this

/-- half-open tilings -/
structure Tile (a b : ℝ) (T : Finset Rect) : Prop where
  pos : ∀ R ∈ T, 0 ≤ R.l ∧ R.l < R.r ∧ R.r ≤ a ∧ 0 ≤ R.b ∧ R.b < R.t ∧ R.t ≤ b
  disj : ∀ R ∈ T, ∀ S ∈ T, R ≠ S → R.r ≤ S.l ∨ S.r ≤ R.l ∨ R.t ≤ S.b ∨ S.t ≤ R.b
  cov : ∀ u v, 0 ≤ u → u < a → 0 ≤ v → v < b → ∃ R ∈ T, R.l ≤ u ∧ u < R.r ∧ R.b ≤ v ∧ v < R.t

/-- `T` is a realization of the type `τ` with coordinates `x`, `y` -/
structure Rlz (a b : ℝ) (k : ℕ) (τ : List Ix) (x y : ℕ → ℝ) (T : Finset Rect) : Prop where
  x0 : x 0 = 0
  x1 : x 1 = a
  y0 : y 0 = 0
  y1 : y 1 = b
  mem : ∀ R, R ∈ T ↔ ∃ i ∈ τ, ev x y i = R
  bd : ∀ i ∈ τ, i.l ≤ k ∧ i.r ≤ k ∧ i.b ≤ k ∧ i.t ≤ k
  zl : ∀ i ∈ τ, x i.l = 0 → i.l = 0
  zb : ∀ i ∈ τ, y i.b = 0 → i.b = 0
  ox : τ.Pairwise (fun i j => i.b = 0 → j.b = 0 → x i.r ≤ x j.l)
  oy : τ.Pairwise (fun i j => i.l = 0 → j.l = 0 → y i.t ≤ y j.b)

open Classical in
theorem step_up (a b : ℝ) (k : ℕ) (hk : 1 ≤ k) (S : List Ix → Prop)
    (IH : ∀ T : Finset Rect, Tile a b T → T.card = k → ∃ τ x y, S τ ∧ Rlz a b k τ x y T)
    (T : Finset Rect) (hT : Tile a b T) (hc : T.card = k + 1) (R0 : Rect) (h0 : R0 ∈ T)
    (hl : R0.l = 0) (hb : R0.b = 0) (hq : R0.t < b)
    (hA : ∀ A ∈ T, A.b = R0.t → A.l < R0.r → A.r ≤ R0.r) :
    ∃ τ x y, (∃ τ', S τ' ∧ τ ∈ go (k + 1) [] τ') ∧ Rlz a b (k + 1) τ x y T := by
  obtain ⟨p, hp⟩ : ∃ p, p = R0.r := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = R0.t := ⟨_, rfl⟩
  rw [← hqq] at hq
  rw [← hp, ← hqq] at hA
  have hR0 := hT.pos R0 h0
  rw [← hp, ← hqq, hl, hb] at hR0
  obtain ⟨-, p0, pa, -, q0, qb⟩ := hR0
  -- rectangles other than R0
  have hD : ∀ R ∈ T, R ≠ R0 → p ≤ R.l ∨ q ≤ R.b := by
    intro R hR hne
    have h1 := hT.pos R hR
    have h2 := hT.disj R hR R0 h0 hne
    rw [← hp, ← hqq, hl, hb] at h2
    rcases h2 with h | h | h | h
    · linarith
    · exact Or.inl h
    · linarith
    · exact Or.inr h
  set f : Rect → Rect := fun R => if R.b = q ∧ R.l < p then ⟨R.l, R.r, 0, R.t⟩ else R with hf
  set g : Rect → Rect := fun R => if R.b = 0 ∧ R.l < p then ⟨R.l, R.r, q, R.t⟩ else R with hg
  have hgf : ∀ R ∈ T.erase R0, g (f R) = R := by
    intro R hR
    rw [Finset.mem_erase] at hR
    have h1 := hD R hR.2 hR.1
    by_cases h : R.b = q ∧ R.l < p
    · have : f R = ⟨R.l, R.r, 0, R.t⟩ := by simp [hf, h]
      rw [this]
      have : g ⟨R.l, R.r, 0, R.t⟩ = ⟨R.l, R.r, q, R.t⟩ := by simp [hg, h]
      rw [this, ← h.1]
    · have : f R = R := by simp only [hf, ite_eq_right h]
      rw [this]
      have h2 : ¬ (R.b = 0 ∧ R.l < p) := by
        rintro ⟨h3, h4⟩
        rcases h1 with h1 | h1 <;> linarith
      simp only [hg, ite_eq_right h2]
  set T' := (T.erase R0).image f with hT'
  have hcard : T'.card = k := by
    rw [hT', Finset.card_image_of_injOn, Finset.card_erase_of_mem h0, hc]
    · rfl
    · intro R hR S hS h
      rw [← hgf R hR, ← hgf S hS, h]
  -- the rectangle above R0 at abscissa u
  have habove : ∀ u, 0 ≤ u → u < p → ∃ R ∈ T, R ≠ R0 ∧ R.l ≤ u ∧ u < R.r ∧ R.b = q := by
    intro u hu hup
    obtain ⟨R, hR, h1, h2, h3, h4⟩ := hT.cov u q hu (by linarith) q0.le hq
    have hne : R ≠ R0 := by
      rintro rfl
      linarith
    refine ⟨R, hR, hne, h1, h2, ?_⟩
    rcases hD R hR hne with h | h <;> linarith
  have hTile : Tile a b T' := by
    constructor
    · intro R' hR'
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hR'
      rw [Finset.mem_erase] at hR
      have h1 := hT.pos R hR.2
      by_cases h : R.b = q ∧ R.l < p
      · simp only [hf, ite_eq_left h]
        refine ⟨h1.1, h1.2.1, h1.2.2.1, le_refl _, ?_, h1.2.2.2.2.2⟩
        linarith [h1.2.2.2.1, h1.2.2.2.2.1]
      · simp only [hf, ite_eq_right h]
        exact h1
    · intro R' hR' S' hS' hne
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hR'
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hS'
      rw [Finset.mem_erase] at hR hS
      have hne' : R ≠ S := by
        rintro rfl
        exact hne rfl
      have h1 := hT.disj R hR.2 S hS.2 hne'
      have pR := hT.pos R hR.2
      have pS := hT.pos S hS.2
      have dR := hD R hR.2 hR.1
      have dS := hD S hS.2 hS.1
      by_cases h : R.b = q ∧ R.l < p <;> by_cases h' : S.b = q ∧ S.l < p
      · simp only [hf, ite_eq_left h, ite_eq_left h']
        rcases h1 with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · linarith
        · linarith
      · simp only [hf, ite_eq_left h, ite_eq_right h']
        have := hA R hR.2 h.1 h.2
        rcases h1 with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · rcases dS with d | d
          · left; linarith
          · linarith
      · simp only [hf, ite_eq_right h, ite_eq_left h']
        have := hA S hS.2 h'.1 h'.2
        rcases h1 with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · rcases dR with d | d
          · right; left; linarith
          · linarith
        · exact Or.inr (Or.inr (Or.inr h1))
      · simp only [hf, ite_eq_right h, ite_eq_right h']
        exact h1
    · intro u v hu hu' hv hv'
      obtain ⟨R, hR, h1, h2, h3, h4⟩ := hT.cov u v hu hu' hv hv'
      by_cases hR0 : R = R0
      · rw [hR0] at h1 h2 h3 h4
        rw [← hp] at h2
        rw [← hqq] at h4
        obtain ⟨U, hU, hUne, g1, g2, g3⟩ := habove u hu h2
        refine ⟨f U, Finset.mem_image_of_mem f (Finset.mem_erase.2 ⟨hUne, hU⟩), ?_⟩
        have h : U.b = q ∧ U.l < p := ⟨g3, by linarith⟩
        simp only [hf, ite_eq_left h]
        have := hT.pos U hU
        exact ⟨g1, g2, hv, by linarith⟩
      · refine ⟨f R, Finset.mem_image_of_mem f (Finset.mem_erase.2 ⟨hR0, hR⟩), ?_⟩
        by_cases h : R.b = q ∧ R.l < p
        · simp only [hf, ite_eq_left h]
          exact ⟨h1, h2, hv, h4⟩
        · simp only [hf, ite_eq_right h]
          exact ⟨h1, h2, h3, h4⟩
  obtain ⟨τ, x, y, hS, hr⟩ := IH T' hTile hcard
  -- the pushed rectangle ending at p
  have hend : ∃ R ∈ T, R ≠ R0 ∧ R.b = q ∧ R.l < p ∧ R.r = p := by
    set U := T.filter (fun R => R ≠ R0 ∧ R.b = q ∧ R.l < p) with hU
    have hne : U.Nonempty := by
      obtain ⟨R, hR, h1, h2, h3, h4⟩ := habove 0 le_rfl p0
      exact ⟨R, by rw [hU, Finset.mem_filter]; exact ⟨hR, h1, h4, by linarith⟩⟩
    obtain ⟨R, hR, hmax⟩ := U.exists_max_image Rect.r hne
    rw [hU, Finset.mem_filter] at hR
    obtain ⟨hR, h1, h2, h3⟩ := hR
    refine ⟨R, hR, h1, h2, h3, ?_⟩
    by_contra hcon
    have h4 : R.r < p := lt_of_le_of_ne (hA R hR h2 h3) hcon
    have h5 := hT.pos R hR
    obtain ⟨V, hV, g1, g2, g3, g4⟩ := habove R.r (by linarith) h4
    have := hmax V (by rw [hU, Finset.mem_filter]; exact ⟨hV, g1, g4, by linarith⟩)
    linarith
  obtain ⟨Re, hRe, e1, e2, e3, e4⟩ := hend
  have hfRe : f Re = ⟨Re.l, Re.r, 0, Re.t⟩ := by simp only [hf, ite_eq_left (And.intro e2 e3)]
  have hmemRe : f Re ∈ T' := Finset.mem_image_of_mem f (Finset.mem_erase.2 ⟨e1, hRe⟩)
  obtain ⟨j, hjτ, hj⟩ := (hr.mem _).1 hmemRe
  rw [hfRe] at hj
  have hjr : x j.r = p := by
    have := congrArg Rect.r hj
    simpa [ev, e4] using this
  have hjl : x j.l < p := by
    have := congrArg Rect.l hj
    simp only [ev] at this
    rw [this]; exact e3
  have hjb : j.b = 0 := by
    apply hr.zb j hjτ
    have := congrArg Rect.b hj
    simpa [ev] using this
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hjτ
  set y' : ℕ → ℝ := Function.update y (k + 1) q with hy'
  have hy's : y' (k + 1) = q := by simp [hy']
  have hy'o : ∀ m, m ≤ k → y' m = y m := by
    intro m hm
    rw [hy', Function.update_of_ne]
    omega
  -- which rectangles are pushed
  have hpos : ∀ i ∈ A ++ j :: B, x i.l < x i.r ∧ y i.b < y i.t := by
    intro i hi
    have := hTile.pos _ ((hr.mem _).2 ⟨i, hi, rfl⟩)
    exact ⟨this.2.1, this.2.2.2.2.1⟩
  have hpA : ∀ i ∈ A ++ [j], i.b = 0 → x i.l < p := by
    intro i hi hib
    rcases List.mem_append.1 hi with hi | hi
    · have h1 := (List.pairwise_append.1 hr.ox).2.2 i hi j (by simp) hib hjb
      have h2 := (hpos i (by simp [hi])).1
      linarith
    · simp only [List.mem_singleton] at hi
      rw [hi]; exact hjl
  have hpB : ∀ i ∈ B, i.b = 0 → p ≤ x i.l := by
    intro i hi hib
    have h1 := (List.pairwise_cons.1 (List.pairwise_append.1 hr.ox).2.1).1 i hi hjb hib
    linarith
  have hb0 : ∀ i ∈ A ++ j :: B, (y i.b = 0 ↔ i.b = 0) := by
    intro i hi
    refine ⟨hr.zb i hi, fun h => ?_⟩
    rw [h, hr.y0]
  have hevA : ∀ i ∈ A ++ [j], ev x y' (push (k + 1) i) = g (ev x y i) := by
    intro i hi
    have hi' : i ∈ A ++ j :: B := by
      simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hi ⊢
      tauto
    have hbd := hr.bd i hi'
    by_cases h : i.b = 0
    · have h1 : (ev x y i).b = 0 ∧ (ev x y i).l < p := ⟨(hb0 i hi').2 h, hpA i hi h⟩
      simp only [hg, ite_eq_left h1]
      simp only [push, ite_eq_left h, ev, hy's, hy'o _ hbd.2.2.2]
    · have h1 : ¬ ((ev x y i).b = 0 ∧ (ev x y i).l < p) := fun h2 => h ((hb0 i hi').1 h2.1)
      simp only [hg, ite_eq_right h1]
      simp only [push, ite_eq_right h, ev, hy'o _ hbd.2.2.2, hy'o _ hbd.2.2.1]
  have hevB : ∀ i ∈ B, ev x y' i = g (ev x y i) := by
    intro i hi
    have hi' : i ∈ A ++ j :: B := by simp [hi]
    have hbd := hr.bd i hi'
    have h1 : ¬ ((ev x y i).b = 0 ∧ (ev x y i).l < p) := by
      rintro ⟨h2, h3⟩
      have := hpB i hi ((hb0 i hi').1 h2)
      simp only [ev] at h3
      linarith
    simp only [hg, ite_eq_right h1]
    simp only [ev, hy'o _ hbd.2.2.2, hy'o _ hbd.2.2.1]
  have hTg : ∀ R, (R ∈ T ∧ R ≠ R0) ↔ ∃ R' ∈ T', g R' = R := by
    intro R
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Finset.mem_erase.2 ⟨h2, h1⟩
      exact ⟨f R, Finset.mem_image_of_mem f h3, hgf R h3⟩
    · rintro ⟨R', hR', rfl⟩
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hR'
      rw [hgf V hV]
      rw [Finset.mem_erase] at hV
      exact ⟨hV.2, hV.1⟩
  have hnewev : ev x y' ⟨0, j.r, 0, k + 1⟩ = R0 := by
    simp only [ev, hy's, hy'o 0 (Nat.zero_le _), hr.x0, hr.y0, hjr]
    cases R0
    simp_all
  have hrest : ∀ i ∈ (A ++ [j]).map (push (k + 1)) ++ B, ev x y' i ∈ T ∧ ev x y' i ≠ R0 := by
    intro i hi
    rw [hTg]
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
      refine ⟨ev x y m, (hr.mem _).2 ⟨m, ?_, rfl⟩, (hevA m hm).symm⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hm ⊢
      tauto
    · exact ⟨ev x y i, (hr.mem _).2 ⟨i, by simp [hi], rfl⟩, (hevB i hi).symm⟩
  have hold : (A ++ [j]) ++ B = A ++ j :: B := by simp
  -- orders of the old list, split
  have ox := hr.ox
  have oy := hr.oy
  rw [← hold] at ox oy
  rw [List.pairwise_append] at ox oy
  refine ⟨⟨0, j.r, 0, k + 1⟩ :: ((A ++ [j]).map (push (k + 1)) ++ B), x, y',
    ⟨A ++ j :: B, hS, by simpa using mem_go (k + 1) j hjb B A []⟩, ?_⟩
  have hbj := hr.bd j (by simp)
  have hpush : ∀ i, (push (k + 1) i).l = i.l ∧ (push (k + 1) i).r = i.r ∧ (push (k + 1) i).t = i.t ∧
      (push (k + 1) i).b ≠ 0 := by
    intro i
    unfold push
    split_ifs with h <;> simp [h]
  have hle : ∀ i ∈ A ++ j :: B, (push (k + 1) i).b ≤ k + 1 := by
    intro i hi
    have := hr.bd i hi
    unfold push
    split_ifs with h
    · simp
    · omega
  have hsub : ∀ i ∈ A ++ [j], i ∈ A ++ j :: B := by
    intro i hi
    rw [← hold]
    exact List.mem_append_left _ hi
  constructor
  · exact hr.x0
  · exact hr.x1
  · rw [hy'o 0 (Nat.zero_le _)]; exact hr.y0
  · rw [hy'o 1 hk]; exact hr.y1
  · intro R
    constructor
    · intro hR
      by_cases h : R = R0
      · exact ⟨_, List.mem_cons_self, by rw [hnewev, h]⟩
      · obtain ⟨R', hR', h1⟩ := (hTg R).1 ⟨hR, h⟩
        obtain ⟨i, hi, rfl⟩ := (hr.mem R').1 hR'
        rw [← hold] at hi
        rcases List.mem_append.1 hi with hi | hi
        · refine ⟨push (k + 1) i, ?_, by rw [hevA i hi, h1]⟩
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi))
        · exact ⟨i, List.mem_cons_of_mem _ (List.mem_append_right _ hi), by rw [hevB i hi, h1]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · rw [hnewev]; exact h0
      · exact (hrest i hi).1
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · simp only; omega
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
        have h1 := hr.bd m (hsub m hm)
        have h2 := hpush m
        have h3 := hle m (hsub m hm)
        omega
      · have h1 := hr.bd i (by simp [hi])
        omega
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · simp
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
        rw [(hpush m).1]
        exact hr.zl m (hsub m hm)
      · exact hr.zl i (by simp [hi])
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · simp
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
        have hbd := hr.bd m (hsub m hm)
        unfold push
        split_ifs with h
        · simp only [hy's]; intro h; linarith
        · rw [hy'o _ hbd.2.2.1]
          exact hr.zb m (hsub m hm)
      · have hbd := hr.bd i (by simp [hi])
        rw [hy'o _ hbd.2.2.1]
        exact hr.zb i (by simp [hi])
  · rw [List.pairwise_cons]
    constructor
    · intro i hi _ hib
      have h1 := hrest i hi
      have h2 := hD _ h1.1 h1.2
      simp only [ev, hib, hy'o 0 (Nat.zero_le _), hr.y0] at h2
      simp only [hjr]
      rcases h2 with h2 | h2
      · exact h2
      · linarith
    · rw [List.pairwise_append]
      refine ⟨?_, ox.2.1, ?_⟩
      · rw [List.pairwise_map]
        apply ox.1.imp
        intro i m _ h
        exact absurd h (hpush i).2.2.2
      · intro i hi m _ h
        obtain ⟨i', _, rfl⟩ := List.mem_map.1 hi
        exact absurd h (hpush i').2.2.2
  · rw [List.pairwise_cons]
    constructor
    · intro i hi _ hil
      have h1 := hrest i hi
      have h2 := hD _ h1.1 h1.2
      simp only [ev, hil, hr.x0] at h2
      simp only [hy's]
      rcases h2 with h2 | h2
      · linarith
      · exact h2
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine (List.Pairwise.and_mem.1 oy.1).imp ?_
        rintro i m ⟨hi, hm, h⟩
        have bi := hr.bd i (hsub i hi)
        have bm := hr.bd m (hsub m hm)
        have pi := (hpos i (hsub i hi)).2
        have bni := (hTile.pos _ ((hr.mem _).2 ⟨i, hsub i hi, rfl⟩)).2.2.2.1
        simp only [ev] at bni
        rw [(hpush i).1, (hpush m).1, (hpush i).2.2.1, hy'o _ bi.2.2.2]
        intro h1 h2
        have h3 := h h1 h2
        unfold push
        split_ifs with h4
        · rw [h4, hr.y0] at h3; linarith
        · rw [hy'o _ bm.2.2.1]; exact h3
      · refine (List.Pairwise.and_mem.1 oy.2.1).imp ?_
        rintro i m ⟨hi, hm, h⟩
        have bi := hr.bd i (by simp [hi])
        have bm := hr.bd m (by simp [hm])
        rw [hy'o _ bi.2.2.2, hy'o _ bm.2.2.1]
        exact h
      · intro i hi m hm
        obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
        have bi := hr.bd i' (hsub i' hi')
        have bm := hr.bd m (by simp [hm])
        rw [(hpush i').1, (hpush i').2.2.1, hy'o _ bi.2.2.2, hy'o _ bm.2.2.1]
        exact oy.2.2 i' hi' m hm

/-- reflection of rectangles -/
def rsw (R : Rect) : Rect := ⟨R.b, R.t, R.l, R.r⟩

theorem rsw_rsw (R : Rect) : rsw (rsw R) = R := rfl

theorem rsw_inj : Function.Injective rsw := fun R S h => by
  rw [← rsw_rsw R, h, rsw_rsw]

open Classical in
theorem Tile.swap {a b : ℝ} {T : Finset Rect} (h : Tile a b T) : Tile b a (T.image rsw) := by
  constructor
  · intro R' hR'
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hR'
    have := h.pos R hR
    simp only [rsw]; tauto
  · intro R' hR' S' hS' hne
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hR'
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hS'
    have := h.disj R hR S hS (fun h => hne (by rw [h]))
    simp only [rsw]; tauto
  · intro u v h1 h2 h3 h4
    obtain ⟨R, hR, h⟩ := h.cov v u h3 h4 h1 h2
    exact ⟨rsw R, Finset.mem_image_of_mem _ hR, by simp only [rsw]; tauto⟩

open Classical in
theorem Rlz.swap {a b : ℝ} {k : ℕ} {τ : List Ix} {x y : ℕ → ℝ} {T : Finset Rect}
    (h : Rlz a b k τ x y T) : Rlz b a k (τ.map sw) y x (T.image rsw) := by
  constructor
  · exact h.y0
  · exact h.y1
  · exact h.x0
  · exact h.x1
  · intro R
    rw [Finset.mem_image]
    constructor
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (h.mem S).1 hS
      exact ⟨sw i, List.mem_map_of_mem hi, rfl⟩
    · rintro ⟨i', hi', rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
      exact ⟨ev x y i, (h.mem _).2 ⟨i, hi, rfl⟩, rfl⟩
  · intro i' hi'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
    have := h.bd i hi
    simp only [sw]; tauto
  · intro i' hi'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
    exact h.zb i hi
  · intro i' hi'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
    exact h.zl i hi
  · rw [List.pairwise_map]; exact h.oy
  · rw [List.pairwise_map]; exact h.ox

open Classical in
theorem image_rsw_rsw (T : Finset Rect) : (T.image rsw).image rsw = T := by
  rw [Finset.image_image]
  have : rsw ∘ rsw = id := funext rsw_rsw
  rw [this, Finset.image_id]

theorem map_sw_sw (τ : List Ix) : (τ.map sw).map sw = τ := by
  rw [List.map_map]
  have : sw ∘ sw = id := rfl
  rw [this, List.map_id]

open Classical in
/-- Every tiling realizes one of the listed types. -/
theorem exists_type (k : ℕ) : ∀ (a b : ℝ), 0 < a → 0 < b → ∀ T : Finset Rect, Tile a b T →
    T.card = k + 1 → ∃ τ x y, τ ∈ types (k + 1) ∧ Rlz a b (k + 1) τ x y T := by
  induction k with
  | zero =>
    intro a b ha hb T hT hc
    obtain ⟨R, rfl⟩ := Finset.card_eq_one.1 hc
    have hp := hT.pos R (by simp)
    have h1 : R.r = a := by
      by_contra h
      have h2 : R.r < a := lt_of_le_of_ne hp.2.2.1 h
      obtain ⟨S, hS, h3⟩ := hT.cov R.r 0 (by linarith) h2 le_rfl hb
      rw [Finset.mem_singleton] at hS
      rw [hS] at h3
      linarith [h3.2.1]
    have h2 : R.t = b := by
      by_contra h
      have h2 : R.t < b := lt_of_le_of_ne hp.2.2.2.2.2 h
      obtain ⟨S, hS, h3⟩ := hT.cov 0 R.t le_rfl ha (by linarith) h2
      rw [Finset.mem_singleton] at hS
      rw [hS] at h3
      linarith [h3.2.2.2]
    obtain ⟨S, hS, h3⟩ := hT.cov 0 0 le_rfl ha le_rfl hb
    rw [Finset.mem_singleton] at hS
    rw [hS] at h3
    have h4 : R.l = 0 := by linarith
    have h5 : R.b = 0 := by linarith
    have he : R = ⟨0, a, 0, b⟩ := by
      cases R
      simp_all
    refine ⟨[⟨0, 1, 0, 1⟩], fun n => if n = 0 then 0 else a, fun n => if n = 0 then 0 else b,
      by simp [types], ?_⟩
    constructor <;> simp [ev, he, eq_comm]
  | succ k ih =>
    intro a b ha hb T hT hc
    obtain ⟨R0, h0, h1, h2, h3, h4⟩ := hT.cov 0 0 le_rfl ha le_rfl hb
    have hp := hT.pos R0 h0
    have hl : R0.l = 0 := by linarith
    have hbb : R0.b = 0 := by linarith
    have hdich : (R0.t < b ∧ ∀ A ∈ T, A.b = R0.t → A.l < R0.r → A.r ≤ R0.r) ∨
        (R0.r < a ∧ ∀ A ∈ T, A.l = R0.r → A.b < R0.t → A.t ≤ R0.t) := by
      by_cases ht : R0.t < b
      · by_cases hr : R0.r < a
        · by_contra hcon
          push Not at hcon
          obtain ⟨A, hA, a1, a2, a3⟩ := hcon.1 ht
          obtain ⟨B, hB, b1, b2, b3⟩ := hcon.2 hr
          have hne : A ≠ B := by
            rintro rfl
            linarith
          have pA := hT.pos A hA
          have pB := hT.pos B hB
          rcases hT.disj A hA B hB hne with h | h | h | h <;> linarith
        · left
          refine ⟨ht, fun A hA _ _ => ?_⟩
          have := hT.pos A hA
          linarith
      · right
        by_cases hr : R0.r < a
        · refine ⟨hr, fun A hA _ _ => ?_⟩
          have := hT.pos A hA
          linarith
        · exfalso
          have : 1 < T.card := by omega
          obtain ⟨A, hA, hne⟩ := Finset.exists_mem_ne this R0
          have pA := hT.pos A hA
          rcases hT.disj A hA R0 h0 hne with h | h | h | h <;> linarith
    rcases hdich with ⟨ht, hA⟩ | ⟨hr, hA⟩
    · obtain ⟨τ, x, y, ⟨τ', h5, h6⟩, h7⟩ := step_up a b (k + 1) (by omega) (· ∈ types (k + 1))
        (fun T h h' => ih a b ha hb T h h') T hT hc R0 h0 hl hbb ht hA
      refine ⟨τ, x, y, ?_, h7⟩
      rw [types, List.mem_flatMap]
      exact ⟨τ', h5, List.mem_append_left _ h6⟩
    · have hc' : (T.image rsw).card = k + 1 + 1 := by
        rw [Finset.card_image_of_injective _ rsw_inj, hc]
      obtain ⟨τ, x, y, ⟨τ', h5, h6⟩, h7⟩ := step_up b a (k + 1) (by omega)
        (fun τ => τ.map sw ∈ types (k + 1))
        (fun U h h' => by
          obtain ⟨σ, x, y, g1, g2⟩ := ih a b ha hb (U.image rsw) h.swap
            (by rw [Finset.card_image_of_injective _ rsw_inj, h'])
          refine ⟨σ.map sw, y, x, by rw [map_sw_sw]; exact g1, ?_⟩
          have := g2.swap
          rwa [image_rsw_rsw] at this)
        (T.image rsw) hT.swap hc' (rsw R0) (Finset.mem_image_of_mem _ h0) hbb hl hr
        (by
          intro A hA' e1 e2
          obtain ⟨A, hA'', rfl⟩ := Finset.mem_image.1 hA'
          exact hA A hA'' e1 e2)
      refine ⟨τ.map sw, y, x, ?_, ?_⟩
      · rw [types, List.mem_flatMap]
        refine ⟨τ'.map sw, h5, List.mem_append_right _ ?_⟩
        rw [map_sw_sw]
        exact List.mem_map_of_mem h6
      · have := h7.swap
        rwa [image_rsw_rsw] at this

end Swarm
