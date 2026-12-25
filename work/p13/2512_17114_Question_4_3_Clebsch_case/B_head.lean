/-! ### Weights on the sixteen vertices, coded as `0, …, 15` with bitwise xor -/

/-- adjacency in the Clebsch graph on codes `0,…,15` -/
def A (x y : Fin 16) : Bool :=
  let z := x.val ^^^ y.val
  z == 1 || z == 2 || z == 4 || z == 8 || z == 15

/-- how many vertices of type `x` a family of weighted pairs uses -/
def load (D : List (Fin 16 × Fin 16 × ℕ)) (x : Fin 16) : ℕ :=
  (D.map (fun d => (if d.1 = x then d.2.2 else 0) + (if d.2.1 = x then d.2.2 else 0))).sum

/-- weighted form of a connected dominating matching for the weights `c` -/
structure CDM (c : Fin 16 → ℕ) (D : List (Fin 16 × Fin 16 × ℕ)) : Prop where
  ne : ∀ d ∈ D, d.1 ≠ d.2.1 ∧ A d.1 d.2.1 = false
  sat : ∀ d ∈ D, ∀ z, A z d.1 = true → A z d.2.1 = true → load D z = c z
  joined : ∀ d ∈ D, ∀ d' ∈ D,
    (A d.1 d'.1 && A d.1 d'.2.1 && (A d.2.1 d'.1 && A d.2.1 d'.2.1)) = false
  le : ∀ x, load D x ≤ c x
  pos : ∃ d ∈ D, 0 < d.2.2

/-- either a clique carrying half of the weight, or a connected dominating matching -/
def Step (c : Fin 16 → ℕ) : Prop :=
  (∃ L : Finset (Fin 16), (∀ x ∈ L, ∀ y ∈ L, A x y = false) ∧ ∑ x, c x ≤ 2 * ∑ x ∈ L, c x) ∨
  ∃ D, CDM c D

theorem load_map (g : Equiv.Perm (Fin 16)) (D : List (Fin 16 × Fin 16 × ℕ)) (x : Fin 16) :
    load (D.map (fun d => (g d.1, g d.2.1, d.2.2))) (g x) = load D x := by
  simp [load, List.map_map, Function.comp_def]

theorem Step.transport {c : Fin 16 → ℕ} (g : Equiv.Perm (Fin 16))
    (hg : ∀ x y, A (g x) (g y) = A x y) (h : Step (fun x => c (g x))) : Step c := by
  rcases h with ⟨L, hL, hc⟩ | ⟨D, hD⟩
  · refine Or.inl ⟨L.map g.toEmbedding, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨x, hx0, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y, hy0, rfl⟩ := Finset.mem_map.1 hy
      exact (hg x y).trans (hL x hx0 y hy0)
    · rw [Finset.sum_map, ← Equiv.sum_comp g c]; exact hc
  · refine Or.inr ⟨D.map (fun d => (g d.1, g d.2.1, d.2.2)), ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      exact ⟨fun h => (hD.ne d hd0).1 (g.injective h), (hg _ _).trans (hD.ne d hd0).2⟩
    · intro d hd z h1 h2
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      obtain ⟨z, rfl⟩ := g.surjective z
      rw [load_map]
      exact hD.sat d hd0 z ((hg _ _).symm.trans h1) ((hg _ _).symm.trans h2)
    · intro d hd d' hd'
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      obtain ⟨d', hd'0, rfl⟩ := List.mem_map.1 hd'
      simp only [hg]
      exact hD.joined d hd0 d' hd'0
    · intro x
      obtain ⟨x, rfl⟩ := g.surjective x
      rw [load_map]; exact hD.le x
    · obtain ⟨d, hd, h⟩ := hD.pos
      exact ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, h⟩

/-! ### Reflected linear arithmetic -/

/-- pointwise sum of rows, padding with zeros -/
def radd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => (a + b) :: radd l m

/-- multiple of a row -/
def rsmul (k : ℤ) (l : List ℤ) : List ℤ := l.map (k * ·)

/-- value of a row -/
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

@[simp] theorem dot_nil (v : List ℤ) : dot [] v = 0 := by cases v <;> rfl

theorem dot_radd (l m v : List ℤ) : dot (radd l m) v = dot l v + dot m v := by
  induction l generalizing m v with
  | nil => simp [radd]
  | cons a l ih =>
    cases m with
    | nil => simp [radd]
    | cons b m =>
      cases v with
      | nil => simp [dot]
      | cons x v => simp only [radd, dot, ih]; ring

theorem dot_rsmul (k : ℤ) (l v : List ℤ) : dot (rsmul k l) v = k * dot l v := by
  induction l generalizing v with
  | nil => simp [rsmul]
  | cons a l ih =>
    cases v with
    | nil => simp [dot, rsmul]
    | cons x v =>
      have := ih v
      simp only [rsmul] at this
      simp only [rsmul, List.map_cons, dot, this]; ring

theorem dot_nonneg (l v : List ℤ) (hl : ∀ x ∈ l, 0 ≤ x) (hv : ∀ x ∈ v, 0 ≤ x) : 0 ≤ dot l v := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    cases v with
    | nil => simp [dot]
    | cons x v =>
      simp only [List.mem_cons, forall_eq_or_imp] at hl hv
      have := ih v hl.2 hv.2
      have := mul_nonneg hl.1 hv.1
      simp only [dot]; omega

/-- a Farkas certificate: a multiplier of the target and a sparse list of multipliers of the
hypotheses -/
abbrev Fk := ℕ × List (ℕ × ℕ)

/-- `d * t - s - ∑ k_i ctx_i` -/
def resid (ctx : List (List ℤ)) (s : ℤ) (t : List ℤ) (f : Fk) : List ℤ :=
  f.2.foldr (fun ik r => radd r (rsmul (-(ik.2 : ℤ)) (ctx.getD ik.1 []))) (radd (rsmul f.1 t) [-s])

/-- check of a Farkas certificate for `t ≥ 0` (`s = 0`) or `t > 0` (`s = 1`) -/
def fk (ctx : List (List ℤ)) (s : ℤ) (t : List ℤ) (f : Fk) : Bool :=
  decide (0 < f.1) && (resid ctx s t f).all (fun x => decide (0 ≤ x))

theorem fk_sound {ctx : List (List ℤ)} {s : ℤ} {t : List ℤ} {f : Fk} {v : List ℤ}
    (h : fk ctx s t f = true) (hc : ∀ r ∈ ctx, 0 ≤ dot r (1 :: v)) (hv : ∀ x ∈ v, 0 ≤ x) :
    s ≤ f.1 * dot t (1 :: v) := by
  simp only [fk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h1 := dot_nonneg _ (1 :: v) h.2 (by simpa using hv)
  have h2 : ∀ (l : List (ℕ × ℕ)) (r : List ℤ),
      dot (l.foldr (fun ik r => radd r (rsmul (-(ik.2 : ℤ)) (ctx.getD ik.1 []))) r) (1 :: v)
        ≤ dot r (1 :: v) := by
    intro l r
    induction l with
    | nil => simp
    | cons ik l ih =>
      simp only [List.foldr_cons, dot_radd, dot_rsmul]
      have h3 : 0 ≤ dot (ctx.getD ik.1 []) (1 :: v) := by
        by_cases hi : ik.1 < ctx.length
        · rw [List.getD_eq_getElem _ _ hi]; exact hc _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]; simp
      have := mul_nonneg (Int.natCast_nonneg ik.2) h3
      linarith
  have h3 := h1.trans (h2 _ _)
  rw [dot_radd, dot_rsmul] at h3
  simp only [dot] at h3
  linarith

theorem fk_ge {ctx : List (List ℤ)} {t : List ℤ} {f : Fk} {v : List ℤ}
    (h : fk ctx 0 t f = true) (hc : ∀ r ∈ ctx, 0 ≤ dot r (1 :: v)) (hv : ∀ x ∈ v, 0 ≤ x) :
    0 ≤ dot t (1 :: v) := by
  have h1 := fk_sound h hc hv
  simp only [fk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast h.1)

theorem fk_gt {ctx : List (List ℤ)} {t : List ℤ} {f : Fk} {v : List ℤ}
    (h : fk ctx 1 t f = true) (hc : ∀ r ∈ ctx, 0 ≤ dot r (1 :: v)) (hv : ∀ x ∈ v, 0 ≤ x) :
    0 < dot t (1 :: v) := by
  have h1 := fk_sound h hc hv
  exact pos_of_mul_pos_right (by omega : 0 < (f.1 : ℤ) * dot t (1 :: v)) (by positivity)

/-! ### The decision tree -/

/-- the eleven codes outside the 5-cycle `0, 1, 3, 7, 15` -/
def U : List (Fin 16) := [2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14]

/-- the row of values at which rows are evaluated -/
def vals (c : Fin 16 → ℕ) : List ℤ := U.map (fun x => (c x : ℤ))

/-- row of the weight of `z`, for weights vanishing on the 5-cycle -/
def urow (z : Fin 16) : List ℤ := 0 :: U.map (fun x => if x = z then 1 else 0)

/-- the row with the given positive and negative unit entries -/
def mk (r : List ℕ × List ℕ) : List ℤ :=
  (List.range 12).map (fun i => (r.1.count i : ℤ) - (r.2.count i : ℤ))

/-- decision tree. `sp`: split on the sign of a row; `cl`: a clique with half of the weight;
`mt`: a connected dominating matching with multiplicities linear in the weights -/
inductive Tree
  | sp : List ℕ × List ℕ → Tree → Tree → Tree
  | cl : List (Fin 16) → Fk → Tree
  | mt : List (Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk) → List (Fin 16 × Fk) →
      List (Fin 16 × Fk) → Fk → Tree

/-- symbolic load -/
def rload (D : List (Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk)) (x : Fin 16) : List ℤ :=
  D.foldr (fun d r => radd (radd (if d.1 = x then mk d.2.2.1 else [])
    (if d.2.1 = x then mk d.2.2.1 else [])) r) []

/-- look up a certificate -/
def look (l : List (Fin 16 × Fk)) (z : Fin 16) : Fk := (l.lookup z).getD (1, [])

/-- the checker -/
def check : List (List ℤ) → Tree → Bool
  | ctx, .sp r t1 t2 => check (mk r :: ctx) t1 && check (radd [-1] (rsmul (-1) (mk r)) :: ctx) t2
  | ctx, .cl L f => decide L.Nodup && L.all (fun x => L.all (fun y => !A x y)) &&
      fk ctx 0 (radd (rsmul 2 (L.foldr (fun x r => radd (urow x) r) []))
        (rsmul (-1) ((List.finRange 16).foldr (fun x r => radd (urow x) r) []))) f
  | ctx, .mt D lr lz fp =>
      D.all (fun d => decide (d.1 ≠ d.2.1) && !A d.1 d.2.1 && fk ctx 0 (mk d.2.2.1) d.2.2.2) &&
      D.all (fun d => (List.finRange 16).all (fun z => !(A z d.1 && A z d.2.1) ||
        fk ctx 0 (radd (rload D z) (rsmul (-1) (urow z))) (look lz z))) &&
      D.all (fun d => D.all (fun d' =>
        !(A d.1 d'.1 && A d.1 d'.2.1 && (A d.2.1 d'.1 && A d.2.1 d'.2.1)))) &&
      (List.finRange 16).all (fun z =>
        fk ctx 0 (radd (urow z) (rsmul (-1) (rload D z))) (look lr z)) &&
      fk ctx 1 (D.foldr (fun d r => radd (mk d.2.2.1) r) []) fp

theorem dot_urow {c : Fin 16 → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h3 : c 3 = 0) (h7 : c 7 = 0)
    (h15 : c 15 = 0) (z : Fin 16) : dot (urow z) (1 :: vals c) = c z := by
  fin_cases z <;> simp [urow, vals, U, dot, h0, h1, h3, h7, h15]

theorem dot_sumrow {c : Fin 16 → ℕ} (hu : ∀ z, dot (urow z) (1 :: vals c) = c z)
    (L : List (Fin 16)) :
    dot (L.foldr (fun x r => radd (urow x) r) []) (1 :: vals c) = ((L.map c).sum : ℕ) := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, dot_radd, ih, hu, List.map_cons, List.sum_cons]; push_cast; rfl

theorem check_sound {c : Fin 16 → ℕ} (hu : ∀ z, dot (urow z) (1 :: vals c) = c z)
    (t : Tree) (ctx : List (List ℤ)) (h : check ctx t = true)
    (hc : ∀ r ∈ ctx, 0 ≤ dot r (1 :: vals c)) : Step c := by
  have hv : ∀ x ∈ vals c, 0 ≤ x := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    positivity
  induction t generalizing ctx with
  | sp r t1 t2 ih1 ih2 =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hr : 0 ≤ dot (mk r) (1 :: vals c)
    · exact ih1 _ h.1 (by simpa [hr] using hc)
    · refine ih2 _ h.2 ?_
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [dot_radd, dot_rsmul]
        simp only [dot]
        have : dot ([] : List ℤ) (vals c) = 0 := dot_nil _
        omega
      · exact hc q hq
  | cl L f =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 := fk_ge h3 hc hv
    rw [dot_radd, dot_rsmul, dot_rsmul, dot_sumrow hu, dot_sumrow hu] at h4
    refine Or.inl ⟨L.toFinset, ?_, ?_⟩
    · intro x hx y hy
      exact h2 x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy)
    · rw [List.sum_toFinset _ h1]
      have h5 : ((List.finRange 16).map c).sum = ∑ x, c x := by
        rw [Fin.sum_univ_def]
      rw [h5] at h4
      have h6 : ((L.map (fun x => c x)).sum) = (L.map c).sum := rfl
      omega
  | mt D lr lz fp =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    let g : Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk → Fin 16 × Fin 16 × ℕ :=
      fun d => (d.1, d.2.1, (dot (mk d.2.2.1) (1 :: vals c)).toNat)
    have hload : ∀ (E : List (Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk)) (x : Fin 16),
        (∀ d ∈ E, 0 ≤ dot (mk d.2.2.1) (1 :: vals c)) →
        dot (rload E x) (1 :: vals c) = (load (E.map g) x : ℕ) := by
      intro E x hE
      induction E with
      | nil => simp [rload, load]
      | cons d E ih =>
        have ih' := ih (fun d hd => hE d (List.mem_cons_of_mem _ hd))
        have hd := Int.toNat_of_nonneg (hE d List.mem_cons_self)
        simp only [rload, load] at ih' ⊢
        simp only [List.foldr_cons, dot_radd, ih', List.map_cons, List.sum_cons, g]
        push_cast
        congr 2 <;> split_ifs <;> simp [hd]
    have hm : ∀ d ∈ D, 0 ≤ dot (mk d.2.2.1) (1 :: vals c) :=
      fun d hd => fk_ge (h1 d hd).2 hc hv
    have hle : ∀ z, load (D.map g) z ≤ c z := by
      intro z
      have := fk_ge (h4 z (List.mem_finRange z)) hc hv
      rw [dot_radd, dot_rsmul, hu, hload D z hm] at this
      omega
    refine Or.inr ⟨D.map g, ?_, ?_, ?_, hle, ?_⟩
    · intro d hd
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      exact (h1 d hd0).1
    · intro d hd z hz1 hz2
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      refine le_antisymm (hle z) ?_
      rcases h2 d hd0 z (List.mem_finRange z) with h | h
      · simp only [g] at hz1 hz2
        simp [hz1, hz2] at h
      · have := fk_ge h hc hv
        rw [dot_radd, dot_rsmul, hu, hload D z hm] at this
        omega
    · intro d hd d' hd'
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      obtain ⟨d', hd'0, rfl⟩ := List.mem_map.1 hd'
      exact h3 d hd0 d' hd'0
    · by_contra hcon
      push Not at hcon
      have h6 := fk_gt h5 hc hv
      have h7 : ∀ (E : List (Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk)), (∀ d ∈ E, d ∈ D) →
          dot (E.foldr (fun d r => radd (mk d.2.2.1) r) []) (1 :: vals c) ≤ 0 := by
        intro E hE
        induction E with
        | nil => simp
        | cons d E ih =>
          have ih' := ih (fun d hd => hE d (List.mem_cons_of_mem _ hd))
          have := hcon (g d) (List.mem_map.2 ⟨d, hE d List.mem_cons_self, rfl⟩)
          simp only [g] at this
          simp only [List.foldr_cons, dot_radd]
          omega
      have := h7 D (fun _ h => h)
      omega

