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

/-- The 28 types without two rectangles spanning the same lines, with their equal-area
realization in units of `n/420` -/
def certs : List Cert := [
  ⟨[⟨0, 7, 0, 2⟩, ⟨7, 4, 0, 6⟩, ⟨7, 5, 6, 2⟩, ⟨5, 4, 6, 3⟩, ⟨4, 1, 0, 3⟩, ⟨5, 1, 3, 2⟩, ⟨0, 1, 2, 1⟩],
    5, [(0, 0), (420, 0), (0, 0), (0, 0), (245, 35), (245, -35), (0, 0), (70, 0)],
    [(0, 0), (420, 0), (360, 0), (180, 36), (0, 0), (0, 0), (180, -36), (0, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 1⟩, ⟨7, 4, 0, 6⟩, ⟨7, 5, 6, 2⟩, ⟨5, 4, 6, 3⟩, ⟨4, 1, 0, 3⟩, ⟨5, 1, 3, 2⟩, ⟨7, 1, 2, 1⟩],
    5, [(0, 0), (420, 0), (0, 0), (0, 0), (240, 36), (240, -36), (0, 0), (60, 0)],
    [(0, 0), (420, 0), (350, 0), (175, 35), (0, 0), (0, 0), (175, -35), (0, 0)],
    none⟩,
  ⟨[⟨0, 4, 0, 7⟩, ⟨0, 6, 7, 1⟩, ⟨6, 5, 7, 2⟩, ⟨5, 4, 7, 3⟩, ⟨4, 1, 0, 3⟩, ⟨5, 1, 3, 2⟩, ⟨6, 1, 2, 1⟩],
    19, [(0, 0), (420, 0), (0, 0), (0, 0), (196, 28), (168, 0), (196, -28), (0, 0)],
    [(0, 0), (420, 0), (260, 20), (160, 20), (0, 0), (0, 0), (0, 0), (210, -30)],
    some (false, ⟨6, 1, 2, 1⟩, ⟨0, 6, 7, 1⟩, ⟨4, 1, 0, 3⟩, ⟨5, 1, 3, 2⟩, ⟨6, 5, 7, 2⟩)⟩,
  ⟨[⟨0, 7, 0, 2⟩, ⟨7, 6, 0, 4⟩, ⟨6, 1, 0, 5⟩, ⟨6, 3, 5, 4⟩, ⟨7, 3, 4, 2⟩, ⟨3, 1, 5, 2⟩, ⟨0, 1, 2, 1⟩],
    5, [(0, 0), (420, 0), (0, 0), (245, 35), (0, 0), (0, 0), (245, -35), (70, 0)],
    [(0, 0), (420, 0), (360, 0), (0, 0), (180, 36), (180, -36), (0, 0), (0, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 1⟩, ⟨7, 6, 0, 4⟩, ⟨6, 1, 0, 5⟩, ⟨6, 3, 5, 4⟩, ⟨7, 3, 4, 2⟩, ⟨3, 1, 5, 2⟩, ⟨7, 1, 2, 1⟩],
    5, [(0, 0), (420, 0), (0, 0), (240, 36), (0, 0), (0, 0), (240, -36), (60, 0)],
    [(0, 0), (420, 0), (350, 0), (0, 0), (175, 35), (175, -35), (0, 0), (0, 0)],
    none⟩,
  ⟨[⟨0, 5, 0, 7⟩, ⟨0, 6, 7, 2⟩, ⟨6, 5, 7, 4⟩, ⟨5, 3, 0, 4⟩, ⟨6, 3, 4, 2⟩, ⟨3, 1, 0, 2⟩, ⟨0, 1, 2, 1⟩],
    5, [(0, 0), (420, 0), (0, 0), (350, 0), (0, 0), (175, 35), (175, -35), (0, 0)],
    [(0, 0), (420, 0), (360, 0), (0, 0), (180, 36), (0, 0), (0, 0), (180, -36)],
    none⟩,
  ⟨[⟨0, 5, 0, 7⟩, ⟨0, 6, 7, 1⟩, ⟨6, 5, 7, 4⟩, ⟨5, 3, 0, 4⟩, ⟨6, 3, 4, 2⟩, ⟨3, 1, 0, 2⟩, ⟨6, 1, 2, 1⟩],
    19, [(0, 0), (420, 0), (0, 0), (260, 20), (0, 0), (160, 20), (210, -30), (0, 0)],
    [(0, 0), (420, 0), (224, 28), (0, 0), (252, 0), (0, 0), (0, 0), (224, -28)],
    some (true, ⟨3, 1, 0, 2⟩, ⟨6, 1, 2, 1⟩, ⟨0, 5, 0, 7⟩, ⟨5, 3, 0, 4⟩, ⟨6, 3, 4, 2⟩)⟩,
  ⟨[⟨0, 7, 0, 5⟩, ⟨7, 3, 0, 6⟩, ⟨7, 4, 6, 5⟩, ⟨0, 4, 5, 2⟩, ⟨4, 3, 6, 2⟩, ⟨3, 1, 0, 2⟩, ⟨0, 1, 2, 1⟩],
    5, [(0, 0), (420, 0), (0, 0), (350, 0), (175, 35), (0, 0), (0, 0), (175, -35)],
    [(0, 0), (420, 0), (360, 0), (0, 0), (0, 0), (180, 36), (180, -36), (0, 0)],
    none⟩,
  ⟨[⟨0, 3, 0, 7⟩, ⟨0, 4, 7, 6⟩, ⟨0, 5, 6, 1⟩, ⟨5, 4, 6, 2⟩, ⟨4, 3, 7, 2⟩, ⟨3, 1, 0, 2⟩, ⟨5, 1, 2, 1⟩],
    19, [(0, 0), (420, 0), (0, 0), (224, 28), (252, 0), (224, -28), (0, 0), (0, 0)],
    [(0, 0), (420, 0), (210, 30), (0, 0), (0, 0), (0, 0), (260, -20), (160, -20)],
    some (false, ⟨0, 3, 0, 7⟩, ⟨3, 1, 0, 2⟩, ⟨0, 5, 6, 1⟩, ⟨0, 4, 7, 6⟩, ⟨4, 3, 7, 2⟩)⟩,
  ⟨[⟨0, 7, 0, 5⟩, ⟨7, 3, 0, 6⟩, ⟨7, 4, 6, 5⟩, ⟨0, 4, 5, 1⟩, ⟨4, 3, 6, 2⟩, ⟨3, 1, 0, 2⟩, ⟨4, 1, 2, 1⟩],
    1, [(0, 0), (420, 0), (0, 0), (336, 0), (210, 0), (0, 0), (0, 0), (84, 0)],
    [(0, 0), (420, 0), (300, 0), (0, 0), (0, 0), (300, 0), (100, 0), (0, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 5⟩, ⟨7, 1, 0, 6⟩, ⟨7, 3, 6, 5⟩, ⟨0, 4, 5, 1⟩, ⟨4, 3, 5, 2⟩, ⟨3, 1, 6, 2⟩, ⟨4, 1, 2, 1⟩],
    1, [(0, 0), (420, 0), (0, 0), (320, 0), (120, 0), (0, 0), (0, 0), (120, 0)],
    [(0, 0), (420, 0), (336, 0), (0, 0), (0, 0), (210, 0), (84, 0), (0, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 1⟩, ⟨7, 1, 0, 6⟩, ⟨7, 3, 6, 5⟩, ⟨7, 4, 5, 1⟩, ⟨4, 3, 5, 2⟩, ⟨3, 1, 6, 2⟩, ⟨4, 1, 2, 1⟩],
    5, [(0, 0), (420, 0), (0, 0), (240, 36), (240, -36), (0, 0), (0, 0), (60, 0)],
    [(0, 0), (420, 0), (245, 35), (0, 0), (0, 0), (245, -35), (70, 0), (0, 0)],
    none⟩,
  ⟨[⟨0, 3, 0, 7⟩, ⟨0, 6, 7, 1⟩, ⟨6, 3, 7, 5⟩, ⟨6, 4, 5, 1⟩, ⟨4, 3, 5, 2⟩, ⟨3, 1, 0, 2⟩, ⟨4, 1, 2, 1⟩],
    19, [(0, 0), (420, 0), (0, 0), (210, 30), (260, -20), (0, 0), (160, -20), (0, 0)],
    [(0, 0), (420, 0), (196, 28), (0, 0), (0, 0), (168, 0), (0, 0), (196, -28)],
    some (true, ⟨0, 6, 7, 1⟩, ⟨0, 3, 0, 7⟩, ⟨4, 1, 2, 1⟩, ⟨6, 4, 5, 1⟩, ⟨6, 3, 7, 5⟩)⟩,
  ⟨[⟨0, 1, 0, 7⟩, ⟨0, 6, 7, 1⟩, ⟨6, 3, 7, 5⟩, ⟨6, 4, 5, 1⟩, ⟨4, 3, 5, 2⟩, ⟨3, 1, 7, 2⟩, ⟨4, 1, 2, 1⟩],
    5, [(0, 0), (420, 0), (0, 0), (245, 35), (245, -35), (0, 0), (70, 0), (0, 0)],
    [(0, 0), (420, 0), (240, 36), (0, 0), (0, 0), (240, -36), (0, 0), (60, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 3⟩, ⟨7, 6, 0, 4⟩, ⟨6, 1, 0, 5⟩, ⟨6, 2, 5, 4⟩, ⟨7, 2, 4, 3⟩, ⟨0, 2, 3, 1⟩, ⟨2, 1, 5, 1⟩],
    19, [(0, 0), (420, 0), (210, 30), (0, 0), (0, 0), (0, 0), (260, -20), (160, -20)],
    [(0, 0), (420, 0), (0, 0), (224, 28), (252, 0), (224, -28), (0, 0), (0, 0)],
    some (true, ⟨0, 7, 0, 3⟩, ⟨0, 2, 3, 1⟩, ⟨6, 1, 0, 5⟩, ⟨7, 6, 0, 4⟩, ⟨7, 2, 4, 3⟩)⟩,
  ⟨[⟨0, 5, 0, 7⟩, ⟨0, 6, 7, 3⟩, ⟨6, 5, 7, 4⟩, ⟨5, 2, 0, 4⟩, ⟨6, 2, 4, 3⟩, ⟨0, 2, 3, 1⟩, ⟨2, 1, 0, 1⟩],
    5, [(0, 0), (420, 0), (360, 0), (0, 0), (0, 0), (180, 36), (180, -36), (0, 0)],
    [(0, 0), (420, 0), (0, 0), (350, 0), (175, 35), (0, 0), (0, 0), (175, -35)],
    none⟩,
  ⟨[⟨0, 5, 0, 7⟩, ⟨0, 6, 7, 3⟩, ⟨6, 5, 7, 4⟩, ⟨5, 1, 0, 4⟩, ⟨6, 2, 4, 3⟩, ⟨0, 2, 3, 1⟩, ⟨2, 1, 4, 1⟩],
    1, [(0, 0), (420, 0), (300, 0), (0, 0), (0, 0), (300, 0), (100, 0), (0, 0)],
    [(0, 0), (420, 0), (0, 0), (336, 0), (210, 0), (0, 0), (0, 0), (84, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 3⟩, ⟨7, 1, 0, 6⟩, ⟨7, 5, 6, 3⟩, ⟨5, 1, 6, 4⟩, ⟨5, 2, 4, 3⟩, ⟨0, 2, 3, 1⟩, ⟨2, 1, 4, 1⟩],
    19, [(0, 0), (420, 0), (196, 28), (0, 0), (0, 0), (168, 0), (0, 0), (196, -28)],
    [(0, 0), (420, 0), (0, 0), (210, 30), (260, -20), (0, 0), (160, -20), (0, 0)],
    some (false, ⟨7, 1, 0, 6⟩, ⟨0, 7, 0, 3⟩, ⟨2, 1, 4, 1⟩, ⟨5, 1, 6, 4⟩, ⟨7, 5, 6, 3⟩)⟩,
  ⟨[⟨0, 7, 0, 1⟩, ⟨7, 1, 0, 6⟩, ⟨7, 5, 6, 3⟩, ⟨5, 1, 6, 4⟩, ⟨5, 2, 4, 3⟩, ⟨7, 2, 3, 1⟩, ⟨2, 1, 4, 1⟩],
    5, [(0, 0), (420, 0), (240, 36), (0, 0), (0, 0), (240, -36), (0, 0), (60, 0)],
    [(0, 0), (420, 0), (0, 0), (245, 35), (245, -35), (0, 0), (70, 0), (0, 0)],
    none⟩,
  ⟨[⟨0, 5, 0, 7⟩, ⟨0, 6, 7, 1⟩, ⟨6, 5, 7, 3⟩, ⟨5, 1, 0, 4⟩, ⟨5, 2, 4, 3⟩, ⟨6, 2, 3, 1⟩, ⟨2, 1, 4, 1⟩],
    1, [(0, 0), (420, 0), (336, 0), (0, 0), (0, 0), (210, 0), (84, 0), (0, 0)],
    [(0, 0), (420, 0), (0, 0), (320, 0), (120, 0), (0, 0), (0, 0), (120, 0)],
    none⟩,
  ⟨[⟨0, 1, 0, 7⟩, ⟨0, 6, 7, 1⟩, ⟨6, 5, 7, 3⟩, ⟨5, 1, 7, 4⟩, ⟨5, 2, 4, 3⟩, ⟨6, 2, 3, 1⟩, ⟨2, 1, 4, 1⟩],
    5, [(0, 0), (420, 0), (245, 35), (0, 0), (0, 0), (245, -35), (70, 0), (0, 0)],
    [(0, 0), (420, 0), (0, 0), (240, 36), (240, -36), (0, 0), (0, 0), (60, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 5⟩, ⟨7, 2, 0, 6⟩, ⟨7, 4, 6, 5⟩, ⟨0, 4, 5, 3⟩, ⟨4, 2, 6, 3⟩, ⟨0, 2, 3, 1⟩, ⟨2, 1, 0, 1⟩],
    5, [(0, 0), (420, 0), (360, 0), (0, 0), (180, 36), (0, 0), (0, 0), (180, -36)],
    [(0, 0), (420, 0), (0, 0), (350, 0), (0, 0), (175, 35), (175, -35), (0, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 5⟩, ⟨7, 1, 0, 6⟩, ⟨7, 4, 6, 5⟩, ⟨0, 4, 5, 3⟩, ⟨4, 2, 6, 3⟩, ⟨0, 2, 3, 1⟩, ⟨2, 1, 6, 1⟩],
    19, [(0, 0), (420, 0), (224, 28), (0, 0), (252, 0), (0, 0), (0, 0), (224, -28)],
    [(0, 0), (420, 0), (0, 0), (260, 20), (0, 0), (160, 20), (210, -30), (0, 0)],
    some (false, ⟨0, 2, 3, 1⟩, ⟨2, 1, 6, 1⟩, ⟨0, 7, 0, 5⟩, ⟨0, 4, 5, 3⟩, ⟨4, 2, 6, 3⟩)⟩,
  ⟨[⟨0, 2, 0, 7⟩, ⟨0, 4, 7, 6⟩, ⟨0, 5, 6, 1⟩, ⟨5, 4, 6, 3⟩, ⟨4, 2, 7, 3⟩, ⟨5, 2, 3, 1⟩, ⟨2, 1, 0, 1⟩],
    5, [(0, 0), (420, 0), (360, 0), (0, 0), (180, 36), (180, -36), (0, 0), (0, 0)],
    [(0, 0), (420, 0), (0, 0), (245, 35), (0, 0), (0, 0), (245, -35), (70, 0)],
    none⟩,
  ⟨[⟨0, 1, 0, 7⟩, ⟨0, 4, 7, 6⟩, ⟨0, 5, 6, 1⟩, ⟨5, 4, 6, 3⟩, ⟨4, 2, 7, 3⟩, ⟨5, 2, 3, 1⟩, ⟨2, 1, 7, 1⟩],
    5, [(0, 0), (420, 0), (350, 0), (0, 0), (175, 35), (175, -35), (0, 0), (0, 0)],
    [(0, 0), (420, 0), (0, 0), (240, 36), (0, 0), (0, 0), (240, -36), (60, 0)],
    none⟩,
  ⟨[⟨0, 7, 0, 4⟩, ⟨7, 1, 0, 6⟩, ⟨7, 2, 6, 5⟩, ⟨7, 3, 5, 4⟩, ⟨0, 3, 4, 1⟩, ⟨3, 2, 5, 1⟩, ⟨2, 1, 6, 1⟩],
    19, [(0, 0), (420, 0), (260, 20), (160, 20), (0, 0), (0, 0), (0, 0), (210, -30)],
    [(0, 0), (420, 0), (0, 0), (0, 0), (196, 28), (168, 0), (196, -28), (0, 0)],
    some (true, ⟨2, 1, 6, 1⟩, ⟨7, 1, 0, 6⟩, ⟨0, 3, 4, 1⟩, ⟨3, 2, 5, 1⟩, ⟨7, 2, 6, 5⟩)⟩,
  ⟨[⟨0, 2, 0, 7⟩, ⟨0, 6, 7, 4⟩, ⟨6, 2, 7, 5⟩, ⟨6, 3, 5, 4⟩, ⟨0, 3, 4, 1⟩, ⟨3, 2, 5, 1⟩, ⟨2, 1, 0, 1⟩],
    5, [(0, 0), (420, 0), (360, 0), (180, 36), (0, 0), (0, 0), (180, -36), (0, 0)],
    [(0, 0), (420, 0), (0, 0), (0, 0), (245, 35), (245, -35), (0, 0), (70, 0)],
    none⟩,
  ⟨[⟨0, 1, 0, 7⟩, ⟨0, 6, 7, 4⟩, ⟨6, 2, 7, 5⟩, ⟨6, 3, 5, 4⟩, ⟨0, 3, 4, 1⟩, ⟨3, 2, 5, 1⟩, ⟨2, 1, 7, 1⟩],
    5, [(0, 0), (420, 0), (350, 0), (175, 35), (0, 0), (0, 0), (175, -35), (0, 0)],
    [(0, 0), (420, 0), (0, 0), (0, 0), (240, 36), (240, -36), (0, 0), (60, 0)],
    none⟩]

theorem certs_good : ∀ c ∈ certs, Good c := by decide +kernel

theorem certs_complete : ∀ τ ∈ types 7, Ok τ → ∃ c ∈ certs, c.τ = τ := by decide +kernel

theorem certs_identity : ∀ c ∈ certs, ∀ ξ η : ℕ → ℝ,
    (c.τ.map (fun i => (ξ i.r - ξ i.l) * (η i.t - η i.b))).sum = (ξ 1 - ξ 0) * (η 1 - η 0) := by
  simp only [certs, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
  · intro ξ η
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- real value of `z.1 + z.2 √d`, in units of `1/420` -/
noncomputable def val (d : ℕ) (z : ℤ × ℤ) : ℝ := (z.1 + z.2 * √(d : ℝ)) / 420

theorem val_sub (d : ℕ) (z w : ℤ × ℤ) : val d (z - w) = val d z - val d w := by
  simp only [val, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem val_smul (d : ℕ) (m : ℤ) (z : ℤ × ℤ) : val d (m • z) = m * val d z := by
  simp only [val, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring

theorem val_pos (d : ℕ) (z : ℤ × ℤ) (h : PosQ d z) : 0 < val d z := by
  have hs : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have h0 := Real.sqrt_nonneg (d : ℝ)
  unfold val
  apply div_pos _ (by norm_num)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (0 : ℝ) < z.1 := by exact_mod_cast h1
    have h2' : (d : ℝ) * (z.2 : ℝ) ^ 2 < (z.1 : ℝ) ^ 2 := by exact_mod_cast h2
    have h3 : ((z.2 : ℝ) * √(d : ℝ)) ^ 2 < (z.1 : ℝ) ^ 2 := by rw [mul_pow, hs]; linarith
    have := abs_lt.1 (abs_lt_of_sq_lt_sq h3 h1'.le)
    linarith
  · have h1' : (0 : ℝ) < z.2 := by exact_mod_cast h1
    have h2' : (z.1 : ℝ) ^ 2 < (d : ℝ) * (z.2 : ℝ) ^ 2 := by exact_mod_cast h2
    have h3 : (z.1 : ℝ) ^ 2 < ((z.2 : ℝ) * √(d : ℝ)) ^ 2 := by rw [mul_pow, hs]; linarith
    have := abs_lt.1 (abs_lt_of_sq_lt_sq h3 (by positivity))
    linarith

theorem good1_real (d : ℕ) (w h : ℤ × ℤ) (hg : Good1 d w h) :
    0 < val d w ∧ 0 < val d h ∧ val d w ≤ 1 ∧ val d h ≤ 1 ∧ val d w * val d h = 1 / 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  have e : val d (420, 0) = 1 := by simp [val]
  refine ⟨val_pos _ _ h1, val_pos _ _ h2, ?_, ?_, ?_⟩
  · rcases h3 with h3 | h3
    · rw [h3, e]
    · have := val_pos _ _ h3
      rw [val_sub, e] at this; linarith
  · rcases h4 with h4 | h4
    · rw [h4, e]
    · have := val_pos _ _ h4
      rw [val_sub, e] at this; linarith
  · have hs : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have h5' : (w.1 : ℝ) * h.1 + d * (w.2 * h.2) = 25200 := by exact_mod_cast h5
    have h6' : (w.1 : ℝ) * h.2 + w.2 * h.1 = 0 := by exact_mod_cast h6
    unfold val
    linear_combination (1 / 176400) * h5' + (√(d : ℝ) / 176400) * h6' +
      ((w.2 : ℝ) * h.2 / 176400) * hs

/-- one rectangle: the product of the deviations is almost nonpositive -/
theorem single1 (n u v a b δ : ℝ) (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (huv : u * v = 1 / 7)
    (hw : 0 < n * u + a) (hh : 0 < n * v + b) (hδ : |δ| ≤ 280)
    (hA : (n * u + a) * (n * v + b) = n ^ 2 / 7 + δ) : a * b * n ^ 2 ≤ 548800 := by
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  have hs : n * (u * b + v * a) = δ - a * b := by
    linear_combination hA - n ^ 2 * huv
  have hsq : 4 / 7 * (a * b * n ^ 2) ≤ (δ - a * b) ^ 2 := by
    rw [← hs]
    have : (n * (u * b + v * a)) ^ 2 = (n * (u * b - v * a)) ^ 2 + 4 * (u * v) * (a * b * n ^ 2) := by
      ring
    rw [this, huv]
    nlinarith [sq_nonneg (n * (u * b - v * a))]
  rcases le_or_gt (a * b) 0 with h | h
  · nlinarith [sq_nonneg n]
  · rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have : 0 < n * (u * b + v * a) := by positivity
      have h1 : (δ - a * b) ^ 2 ≤ 560 ^ 2 := by
        apply sq_le_sq' <;> linarith
      linarith
    · have h1 : 0 < (n * u + a) * (-b) := mul_pos hw (by linarith)
      have h2 : 0 < (n * v + b) * (-a) := mul_pos hh (by linarith)
      have h3 : a * b < -δ := by nlinarith
      have h4 : (δ - a * b) ^ 2 ≤ 560 ^ 2 := by
        apply sq_le_sq' <;> linarith
      linarith

/-- one rectangle: the deviations are small -/
theorem single2 (n u v a b δ : ℝ) (hn : 1000000000 ≤ n) (hu : 0 < u) (hv : 0 < v) (hu1 : u ≤ 1)
    (huv : u * v = 1 / 7) (hδ : |δ| ≤ 280)
    (hA : (n * u + a) * (n * v + b) = n ^ 2 / 7 + δ)
    (hab : |a * b| * n ^ 2 ≤ 3841600) : |a| < 1 / 1000 := by
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  have hs : n * (u * b + v * a) = δ - a * b := by
    linear_combination hA - n ^ 2 * huv
  have hv1 : 1 / 7 ≤ v := by nlinarith
  have hc : |a * b| ≤ 1 / 100000000000 := by
    have h0 := abs_nonneg (a * b)
    have : (1000000000 : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    nlinarith
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨s, hsd⟩ : ∃ s, s = u * b + v * a := ⟨_, rfl⟩
  rw [← hsd] at hs
  have hs1 : |s| ≤ 1 / 1000000 := by
    have h1 : |n * s| ≤ 281 := by rw [hs, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)] at h1
    have h0 := abs_nonneg s
    nlinarith
  have h1 : v * a ^ 2 = a * s - u * (a * b) := by rw [hsd]; ring
  have h2 : a * s ≤ |a| * (1 / 1000000) := by
    calc a * s ≤ |a * s| := le_abs_self _
      _ = |a| * |s| := abs_mul _ _
      _ ≤ _ := by gcongr
  have h3 : -(u * (a * b)) ≤ 1 / 100000000000 := by nlinarith
  have h4 : 1 / 7 * |a| ^ 2 ≤ v * a ^ 2 := by rw [sq_abs]; gcongr
  by_contra hcon
  push Not at hcon
  nlinarith

theorem list_sum_le (L : List ℝ) (e : ℝ) (he : 0 ≤ e) (h : ∀ x ∈ L, x ≤ e) :
    L.sum ≤ L.length * e ∧ ∀ x ∈ L, L.sum ≤ x + L.length * e := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨by linarith, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · linarith [h2 x hx]

theorem list_sum_bound (L : List ℝ) (m : ℝ) (h : ∀ x ∈ L, |x - m| ≤ 280) :
    |L.sum - L.length * m| ≤ L.length * 280 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := abs_le.1 (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    have h2 := abs_le.1 (h a List.mem_cons_self)
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le]
    constructor <;> linarith

/-- all side lengths of a realization with small defect are close to the equal-area realization -/
theorem close (c : Cert) (hc : c ∈ certs) (n : ℝ) (hn : 1000000000 ≤ n) (x y : ℕ → ℝ)
    (x0 : x 0 = 0) (x1 : x 1 = n) (y0 : y 0 = 0) (y1 : y 1 = n)
    (hp : ∀ i ∈ c.τ, x i.l < x i.r ∧ y i.b < y i.t)
    (hd : ∀ i ∈ c.τ, ∀ j ∈ c.τ, |(ev x y i).area - (ev x y j).area| ≤ 280) :
    ∀ i ∈ c.τ, |(ev x y i).width - n * val c.d (dw c i)| < 1 / 1000 ∧
      |(ev x y i).height - n * val c.d (dh c i)| < 1 / 1000 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := certs_good c hc
  have hn0 : 0 < n := by linarith
  -- areas
  have hsum := certs_identity c hc x y
  rw [x0, x1, y0, y1] at hsum
  have hB : ∀ i ∈ c.τ, |(ev x y i).area - n ^ 2 / 7| ≤ 280 := by
    intro i hi
    have h1 := list_sum_bound (c.τ.map (fun j => (x j.r - x j.l) * (y j.t - y j.b)))
      ((ev x y i).area) (by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
        exact hd j hj i hi)
    rw [hsum, List.length_map, g5] at h1
    have h2 := abs_le.1 h1
    push_cast at h2
    rw [abs_le]
    constructor <;> nlinarith
  -- deviations
  have hdev := certs_identity c hc (fun s => x s - n * val c.d (c.xs.getD s (0, 0)))
    (fun s => y s - n * val c.d (c.ys.getD s (0, 0)))
  have e1 : val c.d (420, 0) = 1 := by simp [val]
  have e0 : val c.d (0, 0) = 0 := by simp [val]
  simp only [g1, g2, g3, g4, e1, e0, x0, x1, y0, y1] at hdev
  have key : ∀ i ∈ c.τ, 0 < val c.d (dw c i) ∧ 0 < val c.d (dh c i) ∧ val c.d (dw c i) ≤ 1 ∧
      val c.d (dh c i) ≤ 1 ∧ val c.d (dw c i) * val c.d (dh c i) = 1 / 7 :=
    fun i hi => good1_real _ _ _ (g6 i hi)
  set a : Ix → ℝ := fun i => (ev x y i).width - n * val c.d (dw c i) with ha
  set b : Ix → ℝ := fun i => (ev x y i).height - n * val c.d (dh c i) with hb
  have hsum0 : (c.τ.map (fun i => a i * b i)).sum = 0 := by
    have : (fun i => a i * b i) = (fun i : Ix =>
        ((x i.r - n * val c.d (c.xs.getD i.r (0, 0))) - (x i.l - n * val c.d (c.xs.getD i.l (0, 0)))) *
        ((y i.t - n * val c.d (c.ys.getD i.t (0, 0))) -
          (y i.b - n * val c.d (c.ys.getD i.b (0, 0))))) := by
      funext i
      simp only [ha, hb, dw, dh, val_sub, ev, Rect.width, Rect.height]
      ring
    rw [this, hdev]; ring
  have hA : ∀ i, (n * val c.d (dw c i) + a i) * (n * val c.d (dh c i) + b i) =
      n ^ 2 / 7 + ((ev x y i).area - n ^ 2 / 7) := by
    intro i
    simp only [ha, hb, Rect.area]; ring
  have hle : ∀ i ∈ c.τ, a i * b i ≤ 548800 / n ^ 2 := by
    intro i hi
    obtain ⟨k1, k2, k3, k4, k5⟩ := key i hi
    have hpi := hp i hi
    rw [le_div_iff₀ (by positivity)]
    refine single1 n _ _ (a i) (b i) _ hn0 k1 k2 k5 ?_ ?_ (hB i hi) (hA i)
    · simp only [ha, ev, Rect.width]; linarith
    · simp only [hb, ev, Rect.height]; linarith
  have habs : ∀ i ∈ c.τ, |a i * b i| * n ^ 2 ≤ 3841600 := by
    intro i hi
    have h1 := (list_sum_le (c.τ.map (fun i => a i * b i)) (548800 / n ^ 2) (by positivity) (by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      exact hle j hj)).2 _ (List.mem_map_of_mem hi)
    rw [hsum0, List.length_map, g5] at h1
    have h2 := hle i hi
    rw [← le_div_iff₀ (by positivity)]
    have h3 : (3841600 : ℝ) / n ^ 2 = 7 * (548800 / n ^ 2) := by ring
    have h4 : 0 ≤ 548800 / n ^ 2 := by positivity
    rw [h3, abs_le]
    push_cast at h1
    constructor <;> linarith
  intro i hi
  obtain ⟨k1, k2, k3, k4, k5⟩ := key i hi
  constructor
  · exact single2 n _ _ (a i) (b i) _ hn k1 k2 k3 k5 (hB i hi) (hA i) (habs i hi)
  · refine single2 n _ _ (b i) (a i) _ hn k2 k1 k4 (by rw [mul_comm]; exact k5) (hB i hi)
      (by rw [mul_comm]; exact hA i) (by rw [mul_comm (b i)]; exact habs i hi)

/-- the arithmetic of the `(p,q)`-family -/
theorem s19_end (w1 h4 w2 h2 w5 h5 w6 h6 : ℤ) (hpos : 0 < h5) (r1 : 25 * w5 = 63 * h5)
    (r2 : 5 * w1 = 7 * h4) (r3 : 10 * h2 = 15 * h4 - 3 * h5) (r4 : 5 * w2 = 21 * h5 - 5 * w1)
    (r5 : w6 = w1 - w5) (r6 : 2 * h6 = 5 * h4 - 7 * h5) : 280 ≤ |w6 * h6 - w2 * h2| := by
  obtain ⟨q, rfl⟩ : ∃ q, h5 = 25 * q := ⟨h5 / 25, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, h4 = 5 * k := ⟨h4 / 5, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = q + 2 * m := ⟨(k - q) / 2, by omega⟩
  have e1 : w1 = 7 * (q + 2 * m) := by omega
  have e5 : w5 = 63 * q := by omega
  have e2 : w2 = 105 * q - 7 * (q + 2 * m) := by omega
  have e3 : h2 = 15 * m := by omega
  have e6 : h6 = 25 * m - 75 * q := by omega
  subst r5 e1 e5 e2 e3 e6
  -- p = k - 8 q = 2 m - 7 q
  have h : (7 * (q + 2 * m) - 63 * q) * (25 * m - 75 * q) - (105 * q - 7 * (q + 2 * m)) * (15 * m) =
      140 * ((2 * m - 7 * q) ^ 2 - 19 * q ^ 2) := by ring
  rw [h, abs_mul]
  have hE : 2 ≤ |(2 * m - 7 * q) ^ 2 - 19 * q ^ 2| := by
    have hne : (2 * m - 7 * q) ^ 2 - 19 * q ^ 2 ≠ 0 := by
      intro h0
      have hirr : Irrational (√(19 : ℕ)) := Nat.Prime.irrational_sqrt (by norm_num)
      apply hirr
      refine ⟨|((2 * m - 7 * q : ℤ) : ℚ)| / (q : ℚ), ?_⟩
      have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have h1 : (((2 * m - 7 * q : ℤ) : ℝ)) ^ 2 = 19 * (q : ℝ) ^ 2 := by
        exact_mod_cast (by linarith : (2 * m - 7 * q) ^ 2 = 19 * q ^ 2)
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by push_cast; positivity)]
      push_cast at h1 ⊢
      rw [div_mul_div_comm, abs_mul_abs_self, eq_comm, div_eq_iff (by positivity)]
      linarith
    have heven : (2 : ℤ) ∣ (2 * m - 7 * q) ^ 2 - 19 * q ^ 2 :=
      ⟨2 * m ^ 2 - 14 * m * q + 15 * q ^ 2, by ring⟩
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 heven)
    exact this
  norm_num
  linarith

/-- integers close to a vanishing linear combination vanish -/
theorem int_zero (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this

/-! ### Lower bound -/

theorem interior_region (R : Rect) : interior R.region = Ioo R.l R.r ×ˢ Ioo R.b R.t := by
  rw [Rect.region, interior_prod_eq, interior_Icc, interior_Icc]

/-- a Mondrian partition is a half-open tiling -/
theorem IsMondrianPartition.tile {n : ℕ} {P : Finset Rect} (h : IsMondrianPartition n P) :
    Tile n n P := by
  have hsz : ∀ R ∈ P, R.l < R.r ∧ R.b < R.t := by
    intro R hR
    obtain ⟨w, k, hw, hk, h1, h2⟩ := h.int_sides R hR
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Rect.width, Rect.height] at h1 h2
    constructor <;> linarith
  have hin : ∀ R ∈ P, R.region ⊆ Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n := by
    intro R hR
    rw [← h.cover]
    exact Set.subset_biUnion_of_mem (u := fun R : Rect => R.region) hR
  constructor
  · intro R hR
    obtain ⟨h1, h2⟩ := hsz R hR
    have a1 := hin R hR (show ((R.l, R.b) : ℝ × ℝ) ∈ R.region from
      ⟨⟨le_rfl, h1.le⟩, ⟨le_rfl, h2.le⟩⟩)
    have a2 := hin R hR (show ((R.r, R.t) : ℝ × ℝ) ∈ R.region from
      ⟨⟨h1.le, le_rfl⟩, ⟨h2.le, le_rfl⟩⟩)
    exact ⟨a1.1.1, h1, a2.1.2, a1.2.1, h2, a2.2.2⟩
  · intro R hR S hS hne
    have hd := h.disjoint R hR S hS hne
    obtain ⟨h1, h2⟩ := hsz R hR
    obtain ⟨h3, h4⟩ := hsz S hS
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2, c3, c4⟩ := hcon
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt (lt_min h1 c2) (lt_min c1 h3))
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt (lt_min h2 c4) (lt_min c3 h4))
    rw [max_lt_iff] at hu1 hv1
    rw [lt_min_iff] at hu2 hv2
    rw [interior_region, interior_region] at hd
    exact Set.disjoint_left.1 hd (show ((u, v) : ℝ × ℝ) ∈ _ from
      ⟨⟨hu1.1, hu2.1⟩, ⟨hv1.1, hv2.1⟩⟩) ⟨⟨hu1.2, hu2.2⟩, ⟨hv1.2, hv2.2⟩⟩
  · intro u v hu hu' hv hv'
    -- a slightly shifted point
    have shift : ∀ z w : ℝ, ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), (z < w → z + e < w) := by
      intro z w
      by_cases hzw : z < w
      · have : ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), e < w - z :=
          eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))
        filter_upwards [this] with e he _
        linarith
      · exact Eventually.of_forall fun e h => absurd h hzw
    have hall : ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), ∀ R ∈ P,
        (u < R.l → u + e < R.l) ∧ (v < R.b → v + e < R.b) := by
      rw [Finset.eventually_all]
      intro R _
      exact (shift u R.l).and (shift v R.b)
    obtain ⟨e, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
      (((shift u n).and (shift v n)).and hall |>.and self_mem_nhdsWithin).exists
    have he : 0 < e := h4
    have hmem : ((u + e, v + e) : ℝ × ℝ) ∈ ⋃ R ∈ P, R.region := by
      rw [h.cover]
      exact ⟨⟨by simp only; linarith, (h1 hu').le⟩, ⟨by simp only; linarith, (h2 hv').le⟩⟩
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨R, hR, ⟨⟨g1, g2⟩, ⟨g3, g4⟩⟩⟩ := hmem
    simp only at g1 g2 g3 g4
    obtain ⟨k1, k2⟩ := h3 R hR
    refine ⟨R, hR, ?_, by linarith, ?_, by linarith⟩
    · by_contra hcon
      linarith [k1 (not_le.1 hcon)]
    · by_contra hcon
      linarith [k2 (not_le.1 hcon)]

theorem area_diff_le_defect (P : Finset Rect) (R S : Rect) (hR : R ∈ P) (hS : S ∈ P) :
    R.area - S.area ≤ defect P := by
  have hfin : (Rect.area '' (P : Set Rect)).Finite := P.finite_toSet.image _
  have h1 := le_csSup hfin.bddAbove (Set.mem_image_of_mem Rect.area (Finset.mem_coe.2 hR))
  have h2 := csInf_le hfin.bddBelow (Set.mem_image_of_mem Rect.area (Finset.mem_coe.2 hS))
  unfold defect
  linarith

open Classical in
theorem lower (n : ℕ) (hn : 1000000000 ≤ n) (P : Finset Rect) (hP : IsMondrianPartition n P)
    (hc : P.card = 7) : 280 ≤ defect P := by
  by_contra hlt
  push Not at hlt
  have hnR : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hT := hP.tile
  obtain ⟨τ, x, y, hτ, hr⟩ := exists_type 6 n n (by linarith) (by linarith) P hT hc
  have hdiff : ∀ i ∈ τ, ∀ j ∈ τ, |(ev x y i).area - (ev x y j).area| < 280 := by
    intro i hi j hj
    have h1 := area_diff_le_defect P _ _ ((hr.mem _).2 ⟨i, hi, rfl⟩) ((hr.mem _).2 ⟨j, hj, rfl⟩)
    have h2 := area_diff_le_defect P _ _ ((hr.mem _).2 ⟨j, hj, rfl⟩) ((hr.mem _).2 ⟨i, hi, rfl⟩)
    rw [abs_lt]
    constructor <;> linarith
  -- integer sides
  have hint : ∀ i ∈ τ, ∃ w h : ℤ, 0 < w ∧ 0 < h ∧ (ev x y i).width = w ∧ (ev x y i).height = h := by
    intro i hi
    obtain ⟨w, h, h1, h2, h3, h4⟩ := hP.int_sides _ ((hr.mem _).2 ⟨i, hi, rfl⟩)
    exact ⟨w, h, by exact_mod_cast h1, by exact_mod_cast h2, by rw [h3]; simp, by rw [h4]; simp⟩
  have hpos : ∀ i ∈ τ, x i.l < x i.r ∧ y i.b < y i.t := by
    intro i hi
    have := hT.pos _ ((hr.mem _).2 ⟨i, hi, rfl⟩)
    exact ⟨this.2.1, this.2.2.2.2.1⟩
  -- length and injectivity
  have hlen : ∀ σ ∈ types 7, σ.length = 7 := by decide +kernel
  have hPim : (τ.map (ev x y)).toFinset = P := by
    ext R
    rw [List.mem_toFinset, List.mem_map, hr.mem]
  have hnd : (τ.map (ev x y)).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    change (τ.map (ev x y)).toFinset.card = (τ.map (ev x y)).length
    rw [hPim, hc, List.length_map, hlen τ hτ]
  have hinj : ∀ i ∈ τ, ∀ j ∈ τ, i ≠ j → ¬ (ev x y i).Congruent (ev x y j) := by
    intro i hi j hj hne
    apply hP.noncongruent _ ((hr.mem _).2 ⟨i, hi, rfl⟩) _ ((hr.mem _).2 ⟨j, hj, rfl⟩)
    intro he
    exact hne (List.inj_on_of_nodup_map hnd hi hj he)
  -- areas are large
  have hbig : ∀ i ∈ τ, 280 ≤ (ev x y i).width ∧ 280 ≤ (ev x y i).height := by
    -- two of eight diagonal points lie in the same rectangle
    have hpt : ∀ j : Fin 8, ∃ R ∈ P, R.l ≤ (j : ℕ) * (n / 8 : ℝ) ∧ (j : ℕ) * (n / 8 : ℝ) < R.r ∧
        R.b ≤ (j : ℕ) * (n / 8 : ℝ) ∧ (j : ℕ) * (n / 8 : ℝ) < R.t := by
      intro j
      have h1 : ((j : ℕ) : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.2
      have h2 : (j : ℕ) * (n / 8 : ℝ) < n := by nlinarith
      exact hT.cov _ _ (by positivity) h2 (by positivity) h2
    choose F hF1 hF2 using hpt
    obtain ⟨j, -, k, -, hjk, hFe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin 8))) (t := P) (f := F) (by rw [hc]; simp)
      (fun j _ => hF1 j)
    have hlarge : ∃ R ∈ P, (n : ℝ) ^ 2 / 64 ≤ R.area := by
      have main : ∀ j k : Fin 8, j < k → F j = F k → (n : ℝ) ^ 2 / 64 ≤ (F j).area := by
        intro j k hlt he
        have h1 := hF2 j
        have h2 := hF2 k
        rw [← he] at h2
        have h3 : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hlt
        have h4 : (n / 8 : ℝ) ≤ (F j).width := by simp only [Rect.width]; nlinarith
        have h5 : (n / 8 : ℝ) ≤ (F j).height := by simp only [Rect.height]; nlinarith
        calc (n : ℝ) ^ 2 / 64 = (n / 8) * (n / 8) := by ring
          _ ≤ (F j).width * (F j).height :=
            mul_le_mul h4 h5 (by positivity) (le_trans (by positivity) h4)
      rcases lt_or_gt_of_ne hjk with h | h
      · exact ⟨F j, hF1 j, main j k h hFe⟩
      · exact ⟨F k, hF1 k, main k j h hFe.symm⟩
    obtain ⟨R, hR, hRa⟩ := hlarge
    intro i hi
    have hiP := (hr.mem _).2 ⟨i, hi, rfl⟩
    have h1 := area_diff_le_defect P _ _ hR hiP
    have hq := hT.pos _ hiP
    have hw0 : 0 < (ev x y i).width := by simp only [Rect.width]; linarith
    have hh0 : 0 < (ev x y i).height := by simp only [Rect.height]; linarith
    have hw1 : (ev x y i).width ≤ n := by simp only [Rect.width]; linarith
    have hh1 : (ev x y i).height ≤ n := by simp only [Rect.height]; linarith
    have h2 : (n : ℝ) ^ 2 / 64 - 280 < (ev x y i).width * (ev x y i).height := by
      have : (ev x y i).area = (ev x y i).width * (ev x y i).height := rfl
      linarith
    constructor
    · by_contra hcon
      push Not at hcon
      nlinarith
    · by_contra hcon
      push Not at hcon
      nlinarith
  have hok : Ok τ := by
    have hnd' : τ.Nodup := hnd.of_map _
    refine (List.Pairwise.and_mem.1 hnd').imp ?_
    rintro i j ⟨hi, hj, hne⟩
    have hnc := hinj i hi j hj hne
    have hdf := hdiff i hi j hj
    obtain ⟨w, h, -, -, e1, e2⟩ := hint i hi
    obtain ⟨w', h', -, -, e3, e4⟩ := hint j hj
    obtain ⟨b1, b2⟩ := hbig i hi
    constructor
    · rintro ⟨g1, g2⟩
      have hw : (ev x y i).width = (ev x y j).width := by simp only [ev, Rect.width, g1, g2]
      have hne' : h - h' ≠ 0 := by
        intro h0
        apply hnc
        left
        refine ⟨hw, ?_⟩
        rw [e2, e4]
        exact_mod_cast (by omega : h = h')
      have h1 : (1 : ℝ) ≤ |((h - h' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne'
      have h2 : (ev x y i).area - (ev x y j).area = (ev x y i).width * ((h - h' : ℤ) : ℝ) := by
        simp only [Rect.area]; rw [← hw, e2, e4]; push_cast; ring
      rw [h2, abs_mul, abs_of_pos (by linarith)] at hdf
      nlinarith
    · rintro ⟨g1, g2⟩
      have hw : (ev x y i).height = (ev x y j).height := by simp only [ev, Rect.height, g1, g2]
      have hne' : w - w' ≠ 0 := by
        intro h0
        apply hnc
        left
        refine ⟨?_, hw⟩
        rw [e1, e3]
        exact_mod_cast (by omega : w = w')
      have h1 : (1 : ℝ) ≤ |((w - w' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne'
      have h2 : (ev x y i).area - (ev x y j).area = (ev x y i).height * ((w - w' : ℤ) : ℝ) := by
        simp only [Rect.area]; rw [← hw, e1, e3]; push_cast; ring
      rw [h2, abs_mul, abs_of_pos (by linarith)] at hdf
      nlinarith
  obtain ⟨c, hcc, rfl⟩ := certs_complete τ hτ hok
  have hclose := close c hcc n hnR x y hr.x0 hr.x1 hr.y0 hr.y1 hpos
    (fun i hi j hj => (hdiff i hi j hj).le)
  obtain ⟨-, -, -, -, -, -, hfin⟩ := certs_good c hcc
  unfold GoodFin at hfin
  split at hfin
  · -- congruent pair
    obtain ⟨i, hi, j, hj, hne, g1, g2⟩ := hfin
    obtain ⟨w, h, -, -, e1, e2⟩ := hint i hi
    obtain ⟨w', h', -, -, e3, e4⟩ := hint j hj
    obtain ⟨c1, c2⟩ := hclose i hi
    obtain ⟨c3, c4⟩ := hclose j hj
    rw [e1, g1, abs_lt] at c1
    rw [e2, g2, abs_lt] at c2
    rw [e3, abs_lt] at c3
    rw [e4, abs_lt] at c4
    have z1 := int_zero (w - w') (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have z2 := int_zero (h - h') (by push_cast; rw [abs_lt]; constructor <;> linarith)
    apply hinj i hi j hj hne
    left
    rw [e1, e2, e3, e4, sub_eq_zero.1 z1, sub_eq_zero.1 z2]
    exact ⟨rfl, rfl⟩
  · -- the `√19` tiling
    rename_i f i1 i2 i4 i5 i6 _
    obtain ⟨m1, m2, m4, m5, m6, r1, r2, r3, r4, r5, r6⟩ := hfin
    -- oriented side lengths
    have hor : ∀ i ∈ c.τ, ∃ w h : ℤ, 0 < h ∧ (ev x y i).area = ((w * h : ℤ) : ℝ) ∧
        |(w : ℝ) - n * val c.d (if f then dh c i else dw c i)| < 1 / 1000 ∧
        |(h : ℝ) - n * val c.d (if f then dw c i else dh c i)| < 1 / 1000 := by
      intro i hi
      obtain ⟨w, h, p1, p2, e1, e2⟩ := hint i hi
      obtain ⟨c1, c2⟩ := hclose i hi
      rw [e1] at c1
      rw [e2] at c2
      cases f
      · exact ⟨w, h, p2, by rw [Rect.area, e1, e2]; push_cast; ring, by simpa using c1,
          by simpa using c2⟩
      · exact ⟨h, w, p1, by rw [Rect.area, e1, e2]; push_cast; ring, by simpa using c2,
          by simpa using c1⟩
    obtain ⟨w1, h1, -, -, u1, -⟩ := hor i1 m1
    obtain ⟨w2, h2, -, A2, u2, v2⟩ := hor i2 m2
    obtain ⟨w4, h4, -, -, -, v4⟩ := hor i4 m4
    obtain ⟨w5, h5, p5, -, u5, v5⟩ := hor i5 m5
    obtain ⟨w6, h6, -, A6, u6, v6⟩ := hor i6 m6
    replace r1 := congrArg (val c.d) r1
    replace r2 := congrArg (val c.d) r2
    replace r3 := congrArg (val c.d) r3
    replace r4 := congrArg (val c.d) r4
    replace r5 := congrArg (val c.d) r5
    replace r6 := congrArg (val c.d) r6
    simp only [val_smul, val_sub] at r1 r2 r3 r4 r5 r6
    generalize val c.d (if f then dh c i1 else dw c i1) = W1 at *
    generalize val c.d (if f then dh c i2 else dw c i2) = W2 at *
    generalize val c.d (if f then dh c i5 else dw c i5) = W5 at *
    generalize val c.d (if f then dh c i6 else dw c i6) = W6 at *
    generalize val c.d (if f then dw c i2 else dh c i2) = H2 at *
    generalize val c.d (if f then dw c i4 else dh c i4) = H4 at *
    generalize val c.d (if f then dw c i5 else dh c i5) = H5 at *
    generalize val c.d (if f then dw c i6 else dh c i6) = H6 at *
    push_cast at r1 r2 r3 r4 r5 r6
    replace r1 := congrArg (fun z => (n : ℝ) * z) r1
    replace r2 := congrArg (fun z => (n : ℝ) * z) r2
    replace r3 := congrArg (fun z => (n : ℝ) * z) r3
    replace r4 := congrArg (fun z => (n : ℝ) * z) r4
    replace r5 := congrArg (fun z => (n : ℝ) * z) r5
    replace r6 := congrArg (fun z => (n : ℝ) * z) r6
    try simp only at r1 r2 r3 r4 r5 r6
    rw [abs_lt] at u1 u2 u5 u6 v2 v4 v5 v6
    have s1 := int_zero (25 * w5 - 63 * h5) (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s2 := int_zero (5 * w1 - 7 * h4) (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s3 := int_zero (10 * h2 - 15 * h4 + 3 * h5)
      (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s4 := int_zero (5 * w2 - 21 * h5 + 5 * w1)
      (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s5 := int_zero (w6 - w1 + w5) (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have s6 := int_zero (2 * h6 - 5 * h4 + 7 * h5)
      (by push_cast; rw [abs_lt]; constructor <;> linarith)
    have hfinal := s19_end w1 h4 w2 h2 w5 h5 w6 h6 p5 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have hd := hdiff i6 m6 i2 m2
    rw [A6, A2] at hd
    have : |w6 * h6 - w2 * h2| < 280 := by exact_mod_cast hd
    omega

/-! ### Upper bound -/

/-- arbitrarily large solutions of `p² - 19 q² = -2` -/
theorem pell (N : ℕ) : ∃ p q : ℕ, N ≤ q ∧ 3 ≤ q ∧ p ^ 2 + 2 = 19 * q ^ 2 := by
  induction N with
  | zero => exact ⟨13, 3, by norm_num, by norm_num, by norm_num⟩
  | succ N ih =>
    obtain ⟨p, q, h1, h2, h3⟩ := ih
    refine ⟨170 * p + 741 * q, 39 * p + 170 * q, by omega, by omega, ?_⟩
    nlinarith

/-- the seven rectangles of the construction -/
noncomputable def fam (p q : ℝ) : Fin 7 → Rect := ![
  ⟨7 * (7 * q - p), 105 * q, 0, 5 * (8 * q - p)⟩,
  ⟨0, 7 * (7 * q - p), 0, 15 / 2 * (7 * q + p)⟩,
  ⟨0, 7 * (7 * q + p), 15 / 2 * (7 * q + p), 105 * q⟩,
  ⟨7 * (7 * q + p), 105 * q, 5 * (13 * q - p), 105 * q⟩,
  ⟨42 * q, 105 * q, 5 * (8 * q - p), 5 * (13 * q - p)⟩,
  ⟨7 * (7 * q - p), 42 * q, 5 * (8 * q - p), 15 / 2 * (7 * q + p)⟩,
  ⟨42 * q, 7 * (7 * q + p), 5 * (13 * q - p), 15 / 2 * (7 * q + p)⟩]

set_option maxHeartbeats 4000000 in
theorem fam_cong (p q : ℝ) (hqR : 3 ≤ q) (lo : (43 / 10 : ℝ) * q < p) (hi : p < 44 / 10 * q) :
    ∀ i j, i ≠ j → ¬ (fam p q i).Congruent (fam p q j) := by
  intro i j hij hc
  fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | (simp [fam, Rect.Congruent, Rect.width, Rect.height] at hc
       rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith)

set_option maxHeartbeats 4000000 in
theorem fam_disj (p q : ℝ) (hqR : 3 ≤ q) (lo : (43 / 10 : ℝ) * q < p) (hi : p < 44 / 10 * q) (i j : Fin 7) (hne : i ≠ j) :
    Disjoint (interior (fam p q i).region) (interior (fam p q j).region) := by
  rw [interior_region, interior_region, Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  fin_cases i <;> fin_cases j <;> first
    | exact hne rfl
    | (simp [fam] at a1 a2 a3 a4 b1 b2 b3 b4; linarith)

set_option maxHeartbeats 4000000 in
theorem fam_cover (p q : ℝ) (hqR : 3 ≤ q) (lo : (43 / 10 : ℝ) * q < p) (hi : p < 44 / 10 * q) (u v : ℝ) :
    (∃ i, ((fam p q i).l ≤ u ∧ u ≤ (fam p q i).r) ∧ ((fam p q i).b ≤ v ∧ v ≤ (fam p q i).t)) ↔
      (0 ≤ u ∧ u ≤ 105 * q) ∧ (0 ≤ v ∧ v ≤ 105 * q) := by
  constructor
  · rintro ⟨i, ⟨a1, a2⟩, ⟨a3, a4⟩⟩
    fin_cases i <;> simp [fam] at a1 a2 a3 a4 <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    rcases le_total u (7 * (7 * q - p)) with ha | ha
    · rcases le_total v (15 / 2 * (7 * q + p)) with hf | hf
      · exact ⟨1, by simp [fam]; exact ⟨⟨a1, ha⟩, ⟨a3, hf⟩⟩⟩
      · exact ⟨2, by simp [fam]; exact ⟨⟨a1, by linarith⟩, ⟨hf, a4⟩⟩⟩
    · rcases le_total v (5 * (8 * q - p)) with hd | hd
      · exact ⟨0, by simp [fam]; exact ⟨⟨ha, a2⟩, ⟨a3, hd⟩⟩⟩
      · rcases le_total u (42 * q) with hb | hb
        · rcases le_total v (15 / 2 * (7 * q + p)) with hf | hf
          · exact ⟨5, by simp [fam]; exact ⟨⟨ha, hb⟩, ⟨hd, hf⟩⟩⟩
          · exact ⟨2, by simp [fam]; exact ⟨⟨a1, by linarith⟩, ⟨hf, a4⟩⟩⟩
        · rcases le_total v (5 * (13 * q - p)) with he | he
          · exact ⟨4, by simp [fam]; exact ⟨⟨hb, a2⟩, ⟨hd, he⟩⟩⟩
          · rcases le_total u (7 * (7 * q + p)) with hc | hc
            · rcases le_total v (15 / 2 * (7 * q + p)) with hf | hf
              · exact ⟨6, by simp [fam]; exact ⟨⟨hb, hc⟩, ⟨he, hf⟩⟩⟩
              · exact ⟨2, by simp [fam]; exact ⟨⟨a1, hc⟩, ⟨hf, a4⟩⟩⟩
            · exact ⟨3, by simp [fam]; exact ⟨⟨hc, a2⟩, ⟨he, a4⟩⟩⟩

set_option maxHeartbeats 2000000 in
open Classical in
theorem upper (p q : ℕ) (hq : 3 ≤ q) (h : p ^ 2 + 2 = 19 * q ^ 2) :
    ∃ P, IsMondrianPartition (105 * q) P ∧ P.card = 7 ∧ defect P ≤ 280 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hR : (p : ℝ) ^ 2 + 2 = 19 * (q : ℝ) ^ 2 := by exact_mod_cast h
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have lo : (43 / 10 : ℝ) * q < p := by
    apply lt_of_pow_lt_pow_left₀ 2 hp0
    nlinarith
  have hi : (p : ℝ) < 44 / 10 * q := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = q + 2 * m := by
    have h1 : ((p : ℤ) ^ 2 + 2) % 2 = (19 * (q : ℤ) ^ 2) % 2 := by
      have : (p : ℤ) ^ 2 + 2 = 19 * (q : ℤ) ^ 2 := by exact_mod_cast h
      rw [this]
    have h2 : ((p : ℤ) - q) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one p with a | a <;>
      rcases Int.emod_two_eq_zero_or_one q with b | b <;>
      simp [pow_two, Int.add_emod, Int.mul_emod, a, b] at h1 <;> omega
    exact ⟨((p : ℤ) - q) / 2, by omega⟩
  have hmR : (p : ℝ) = q + 2 * m := by exact_mod_cast hm
  have hcong := fam_cong p q hqR lo hi
  have hinj : Function.Injective (fam p q) := by
    intro i j hij
    by_contra hne
    apply hcong i j hne
    rw [hij]
    exact Or.inl ⟨rfl, rfl⟩
  have nat : ∀ (z : ℤ) (r : ℝ), r = z → 0 < r → ∃ w : ℕ, 0 < w ∧ r = w := by
    intro z r h1 h2
    rw [h1] at h2
    have h3 : 0 < z := by exact_mod_cast h2
    refine ⟨z.toNat, by omega, ?_⟩
    rw [h1]
    exact_mod_cast (Int.toNat_of_nonneg h3.le).symm
  have sides : ∀ (R : Rect) (z w : ℤ), R.width = z → R.height = w → 0 < R.width → 0 < R.height →
      ∃ w h : ℕ, 0 < w ∧ 0 < h ∧ R.width = w ∧ R.height = h := by
    intro R z w h1 h2 h3 h4
    obtain ⟨a, a1, a2⟩ := nat z _ h1 h3
    obtain ⟨b, b1, b2⟩ := nat w _ h2 h4
    exact ⟨a, b, a1, b1, a2, b2⟩
  refine ⟨Finset.univ.image (fam p q), ?_, ?_, ?_⟩
  · constructor
    · intro R hR
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
      fin_cases i
      · apply sides _ (7 * (8 * q + p)) (5 * (8 * q - p)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (7 * q - p)) (15 * (4 * q + m)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (7 * q + p)) (15 * (3 * q - m)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (8 * q - p)) (5 * (8 * q + p)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (63 * q) (25 * q) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (p - q)) (25 * (q + m)) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
      · apply sides _ (7 * (p + q)) (25 * m) <;>
          simp [fam, Rect.width, Rect.height] <;> linarith
    · intro R hR S hS hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hS
      exact fam_disj p q hqR lo hi i j (fun h => hne (by rw [h]))
    · ext ⟨u, v⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.iUnion_exists,
        Set.iUnion_iUnion_eq', Set.mem_iUnion, Rect.region, Set.mem_prod, Set.mem_Icc]
      push_cast
      exact fam_cover p q hqR lo hi u v
    · intro R hR S hS hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hS
      exact hcong i j (fun h => hne (by rw [h]))
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · have hA : ∀ i, 1575 * (q : ℝ) ^ 2 - 175 ≤ (fam p q i).area ∧
        (fam p q i).area ≤ 1575 * (q : ℝ) ^ 2 + 105 := by
      intro i
      fin_cases i <;> simp [fam, Rect.area, Rect.width, Rect.height] <;>
        constructor <;> nlinarith
    have hne : (Rect.area '' ((Finset.univ.image (fam p q) : Finset Rect) : Set Rect)).Nonempty :=
      ⟨_, Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))⟩
    have h1 : sSup (Rect.area '' ((Finset.univ.image (fam p q) : Finset Rect) : Set Rect)) ≤
        1575 * (q : ℝ) ^ 2 + 105 := by
      apply csSup_le hne
      rintro _ ⟨R, hR, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hR)
      exact (hA i).2
    have h2 : 1575 * (q : ℝ) ^ 2 - 175 ≤
        sInf (Rect.area '' ((Finset.univ.image (fam p q) : Finset Rect) : Set Rect)) := by
      apply le_csInf hne
      rintro _ ⟨R, hR, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hR)
      exact (hA i).1
    unfold defect
    linarith

theorem solution : Statement := by
  unfold Statement
  apply le_antisymm
  · apply liminf_le_of_frequently_le'
    rw [frequently_atTop]
    intro N
    obtain ⟨p, q, h1, h2, h3⟩ := pell N
    obtain ⟨P, hP, hc, hd⟩ := upper p q h2 h3
    refine ⟨105 * q, by omega, ?_⟩
    refine (iInf_le _ ⟨P, hP, hc⟩).trans ?_
    change ((defect P : ℝ) : EReal) ≤ ((280 : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.2 hd
  · apply le_liminf_of_le
    · isBoundedDefault
    · filter_upwards [eventually_ge_atTop 1000000000] with n hn
      apply le_iInf
      rintro ⟨P, hP, hc⟩
      change ((280 : ℝ) : EReal) ≤ ((defect P : ℝ) : EReal)
      exact EReal.coe_le_coe_iff.2 (lower n hn P hP hc)

end Swarm
