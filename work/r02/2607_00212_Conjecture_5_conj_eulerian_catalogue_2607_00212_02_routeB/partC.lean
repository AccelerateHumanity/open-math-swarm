/-! ### Configurations -/

/-- A list of segments in tour order: label of the start vertex, and type of the length.
Type `0` means length exactly `1`; type `t = 1, 2, 3` means length congruent to `t` modulo `3`. -/
abbrev Segs := List (ℕ × ℕ)

/-- The flags of the labels (`true`: all visits of the vertex are cuts) and the segments. -/
abbrev Cfg := List Bool × Segs

/-- The length `L` has type `t`. -/
def okT (L t : ℕ) : Prop := (t = 0 → L = 1) ∧ (t ≠ 0 → L % 3 = t % 3)

theorem okT_sub (N t : ℕ) (h : N % 3 = t % 3) (hN : 2 ≤ N) (ht : t = 1 ∨ t = 2 ∨ t = 3) :
    okT (N - 1) (if t = 1 then 3 else t - 1) := by
  unfold okT
  rcases ht with rfl | rfl | rfl <;> norm_num <;> omega

/-- The tour `f` from position `p` on is cut into segments of lengths `Ls` that match `s`. -/
def Real {V : Type} (m : ℕ) (f φ : ℕ → V) : ℕ → List ℕ → Segs → Prop
  | p, [], [] => p = m
  | p, L :: Ls, x :: s => f p = φ x.1 ∧ 1 ≤ L ∧ okT L x.2 ∧ Real m f φ (p + L) Ls s
  | _, _, _ => False

/-- Position of the `k`-th cut. -/
def posn (Ls : List ℕ) (k : ℕ) : ℕ := (Ls.take k).sum

theorem posn_cons (L : ℕ) (Ls : List ℕ) (k : ℕ) : posn (L :: Ls) (k + 1) = L + posn Ls k := by
  simp [posn]

theorem real_index {V : Type} {m : ℕ} {f φ : ℕ → V} : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ), Real m f φ p Ls s →
    p + posn Ls s.length = m ∧ ∀ k < s.length,
      f (p + posn Ls k) = φ (s.getD k (0, 0)).1 ∧ 1 ≤ Ls.getD k 0 ∧ okT (Ls.getD k 0) (s.getD k (0, 0)).2 ∧
      posn Ls (k + 1) = posn Ls k + Ls.getD k 0
  | [], p, [], h => ⟨by simpa [posn, Real] using h, fun k hk => by simp at hk⟩
  | [], p, _ :: _, h => h.elim
  | _ :: _, p, [], h => h.elim
  | x :: s, p, L :: Ls, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h5, h6⟩ := real_index s (p + L) Ls h4
    refine ⟨by rw [List.length_cons, posn_cons, ← Nat.add_assoc]; exact h5, ?_⟩
    intro k hk
    cases k with
    | zero => exact ⟨by simpa [posn] using h1, by simpa using h2, by simpa using h3, by simp [posn]⟩
    | succ k =>
      obtain ⟨h7, h8, h9, h10⟩ := h6 k (by simpa using hk)
      rw [posn_cons, posn_cons, ← Nat.add_assoc, h10]
      exact ⟨by simpa using h7, by simpa using h8, by simpa using h9, by simp [Nat.add_assoc]⟩

theorem noncut (K : ℕ) (pos L : ℕ → ℕ) (hs : ∀ k < K, pos (k + 1) = pos k + L k) :
    ∀ k < K, ∀ r < L k, 1 ≤ r → ∀ k' < K, pos k + r ≠ pos k' := by
  have hmono : ∀ b ≤ K, ∀ a ≤ b, pos a ≤ pos b := by
    intro b
    induction b with
    | zero => intro _ a ha; obtain rfl : a = 0 := by omega
              exact le_rfl
    | succ b ih =>
      intro hb a ha
      have h1 := hs b (by omega)
      rcases Nat.lt_or_ge b a with h | h
      · obtain rfl : a = b + 1 := by omega
        exact le_rfl
      · have := ih (by omega) a h; omega
  intro k hk r hr hr1 k' hk' h
  have h1 := hs k hk
  rcases Nat.lt_or_ge k k' with h2 | h2
  · have := hmono k' hk'.le (k + 1) h2; omega
  · have := hmono k hk.le k' h2; omega

/-- Cut segment `k` of a list of segments, putting the label `y` at the new cut. -/
def ins : Segs → ℕ → ℕ → ℕ → ℕ → Segs
  | [], _, _, _, _ => []
  | x :: s, 0, y, p, q => (x.1, p) :: (y, q) :: s
  | x :: s, k + 1, y, p, q => x :: ins s k y p q

/-- The same for the list of lengths. -/
def insL : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | _ :: s, 0, a, b => a :: b :: s
  | x :: s, k + 1, a, b => x :: insL s k a b

/-- `q` is a cut. -/
def IsCut (Ls : List ℕ) (q : ℕ) : Prop := ∃ k < Ls.length, q = posn Ls k

theorem real_length {V : Type} {m : ℕ} {f φ : ℕ → V} : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ), Real m f φ p Ls s →
    Ls.length = s.length
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: s, p, L :: Ls, h => by simp [real_length s (p + L) Ls h.2.2.2]

theorem isCut_cons (L : ℕ) (Ls : List ℕ) (q : ℕ) :
    IsCut (L :: Ls) q ↔ q = 0 ∨ ∃ r, IsCut Ls r ∧ q = L + r := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => left; simp [posn]
    | succ k => right; exact ⟨posn Ls k, ⟨k, by simpa using hk, rfl⟩, posn_cons L Ls k⟩
  · rintro (rfl | ⟨r, ⟨k, hk, rfl⟩, rfl⟩)
    · exact ⟨0, by simp, by simp [posn]⟩
    · exact ⟨k + 1, by simpa using hk, (posn_cons L Ls k).symm⟩

theorem real_ins {V : Type} {m : ℕ} {f φ : ℕ → V} (z a b t1 t2 : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : okT a t1) (h2 : okT b t2) : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ) (k : ℕ), Real m f φ p Ls s →
    k < s.length → Ls.getD k 0 = a + b → f (p + (posn Ls k + a)) = φ z →
    Real m f φ p (insL Ls k a b) (ins s k z t1 t2) ∧
      (∀ q, IsCut Ls q → IsCut (insL Ls k a b) q) ∧ IsCut (insL Ls k a b) (posn Ls k + a)
  | [], _, _, _, _, hk, _, _ => by simp at hk
  | _ :: _, _, [], _, h, _, _, _ => h.elim
  | x :: s, p, L :: Ls, 0, h, _, hL, hz => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    have hL' : L = a + b := by simpa using hL
    subst hL'
    have hz' : f (p + a) = φ z := by simpa [posn] using hz
    refine ⟨⟨h3, ha, h1, hz', hb, h2, by rw [Nat.add_assoc]; exact h6⟩, ?_, ?_⟩
    · intro q hq
      simp only [insL]
      rw [isCut_cons] at hq ⊢
      rcases hq with hq | ⟨r, hr, rfl⟩
      · exact Or.inl hq
      · right
        exact ⟨b + r, (isCut_cons _ _ _).mpr (Or.inr ⟨r, hr, rfl⟩), by omega⟩
    · simp only [insL]
      rw [isCut_cons]
      right
      exact ⟨0, (isCut_cons _ _ _).mpr (Or.inl rfl), by simp [posn]⟩
  | x :: s, p, L :: Ls, k + 1, h, hk, hL, hz => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    have hz' : f (p + L + (posn Ls k + a)) = φ z := by
      rw [posn_cons] at hz; rw [← hz]; congr 1; omega
    obtain ⟨h7, h8, h9⟩ := real_ins z a b t1 t2 ha hb h1 h2 s (p + L) Ls k h6 (by simpa using hk)
      (by simpa using hL) hz'
    refine ⟨⟨h3, h4, h5, h7⟩, ?_, ?_⟩
    · intro q hq
      simp only [insL]
      rw [isCut_cons] at hq ⊢
      rcases hq with hq | ⟨r, hr, rfl⟩
      · exact Or.inl hq
      · exact Or.inr ⟨r, h8 r hr, rfl⟩
    · simp only [insL]
      rw [isCut_cons, posn_cons]
      exact Or.inr ⟨_, h9, by omega⟩

theorem real_set {V : Type} {m : ℕ} {f φ : ℕ → V} : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ) (k : ℕ),
    Real m f φ p Ls s → Ls.getD k 0 = 1 → Real m f φ p Ls (s.set k ((s.getD k (0, 0)).1, 0))
  | [], _, _, _, h, _ => by simpa using h
  | _ :: _, _, [], _, h, _ => h.elim
  | x :: s, p, L :: Ls, 0, h, hL => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact ⟨by simpa using h3, h4, ⟨fun _ => by simpa using hL, fun h => absurd rfl h⟩, h6⟩
  | x :: s, p, L :: Ls, k + 1, h, hL => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact ⟨h3, h4, h5, by simpa using real_set s (p + L) Ls k h6 (by simpa using hL)⟩

theorem real_congr {V : Type} {m : ℕ} {f φ φ' : ℕ → V} : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ),
    (∀ x ∈ s, φ' x.1 = φ x.1) → Real m f φ p Ls s → Real m f φ' p Ls s
  | [], _, [], _, h => h
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, _, [], _, h => h.elim
  | x :: s, p, L :: Ls, hc, h => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact ⟨h3.trans (hc x (by simp)).symm, h4, h5, real_congr s (p + L) Ls (fun y hy => hc y (by simp [hy])) h6⟩

theorem mem_ins (z t1 t2 : ℕ) : ∀ (s : Segs) (k : ℕ) (x : ℕ × ℕ), x ∈ ins s k z t1 t2 →
    x.1 = z ∨ ∃ y ∈ s, x.1 = y.1
  | [], _, x, h => by simp [ins] at h
  | y :: s, 0, x, h => by
    simp only [ins, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Or.inr ⟨y, by simp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, by simp [h], rfl⟩
  | y :: s, k + 1, x, h => by
    simp only [ins, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨x, by simp, rfl⟩
    · rcases mem_ins z t1 t2 s k x h with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, by simp [hw], h⟩

theorem ins_ne_nil (z t1 t2 : ℕ) (s : Segs) (k : ℕ) (h : s ≠ []) : ins s k z t1 t2 ≠ [] := by
  cases s with
  | nil => exact absurd rfl h
  | cons x s => cases k <;> simp [ins]

/-- The tour realises the configuration, with the labels standing for the distinct vertices `φ l`. -/
def SemD {V : Type} (m : ℕ) (f : ℕ → V) (c : Cfg) (φ : ℕ → V) (Ls : List ℕ) : Prop :=
  Real m f φ 0 Ls c.2 ∧ c.2 ≠ [] ∧ (∀ x ∈ c.2, x.1 < c.1.length) ∧
  (∀ l < c.1.length, ∀ l' < c.1.length, φ l = φ l' → l = l') ∧
  ∀ l < c.1.length, c.1.getD l false = true → ∀ q < m, f q = φ l → IsCut Ls q

/-- The tour realises the configuration. -/
def Sem {V : Type} (m : ℕ) (f : ℕ → V) (c : Cfg) : Prop := ∃ φ Ls, SemD m f c φ Ls

/-- The children of a configuration. Operation `k < 50`: cut one edge after the start of segment `k`;
`50 + k`: cut one edge before the end of segment `k`; `100 + u`: either all visits of the vertex with label `u`
are cuts, or there is a further visit, at which we cut. -/
def kids (c : Cfg) (op : ℕ) : List Cfg :=
  if op < 100 then
    let k := op % 50
    let x := c.2.getD k (0, 0)
    let r := if x.2 = 1 then 3 else x.2 - 1
    let p := if op < 50 then 0 else r
    let q := if op < 50 then r else 0
    (if x.2 = 1 then [(c.1, c.2.set k (x.1, 0))] else []) ++
      ((c.1 ++ [false], ins c.2 k c.1.length p q) ::
        (List.range c.1.length).flatMap fun u => if c.1.getD u false then [] else [(c.1, ins c.2 k u p q)])
  else
    (c.1.set (op - 100) true, c.2) ::
      (List.range c.2.length).flatMap fun j =>
        if (c.2.getD j (0, 0)).2 = 0 then [] else
          [1, 2, 3].flatMap fun p => [1, 2, 3].flatMap fun q =>
            if (p + q) % 3 = (c.2.getD j (0, 0)).2 % 3 then [(c.1, ins c.2 j (op - 100) p q)] else []

/-- The operation can be applied. -/
def opOK (c : Cfg) (op : ℕ) : Bool :=
  if op < 100 then decide (op % 50 < c.2.length) && decide ((c.2.getD (op % 50) (0, 0)).2 ≠ 0) &&
    decide ((c.2.getD (op % 50) (0, 0)).2 ≤ 3)
  else decide (op - 100 < c.1.length)

theorem sem_cut_old {V : Type} {m : ℕ} {f : ℕ → V} {c : Cfg} {φ : ℕ → V} {Ls : List ℕ} (h : SemD m f c φ Ls)
    (k a b t1 t2 u : ℕ) (hk : k < c.2.length) (ha : 1 ≤ a) (hb : 1 ≤ b) (h1 : okT a t1) (h2 : okT b t2)
    (hL : Ls.getD k 0 = a + b) (hu : u < c.1.length) (hf : f (posn Ls k + a) = φ u) :
    Sem m f (c.1, ins c.2 k u t1 t2) := by
  obtain ⟨hR, hne, hlab, hinj, hcl⟩ := h
  obtain ⟨h3, h4, _⟩ := real_ins u a b t1 t2 ha hb h1 h2 c.2 0 Ls k hR hk hL (by rw [Nat.zero_add]; exact hf)
  refine ⟨φ, _, h3, ins_ne_nil _ _ _ _ _ hne, ?_, hinj, fun l hl hc q hq hfq => h4 q (hcl l hl hc q hq hfq)⟩
  intro x hx
  rcases mem_ins _ _ _ _ _ _ hx with h | ⟨y, hy, h⟩
  · rw [h]; exact hu
  · rw [h]; exact hlab y hy

theorem sem_cut_new {V : Type} {m : ℕ} {f : ℕ → V} {c : Cfg} {φ : ℕ → V} {Ls : List ℕ} (h : SemD m f c φ Ls)
    (k a b t1 t2 : ℕ) (hk : k < c.2.length) (ha : 1 ≤ a) (hb : 1 ≤ b) (h1 : okT a t1) (h2 : okT b t2)
    (hL : Ls.getD k 0 = a + b) (hf : ∀ u < c.1.length, φ u ≠ f (posn Ls k + a)) :
    Sem m f (c.1 ++ [false], ins c.2 k c.1.length t1 t2) := by
  obtain ⟨hR, hne, hlab, hinj, hcl⟩ := h
  let φ' : ℕ → V := fun l => if l < c.1.length then φ l else f (posn Ls k + a)
  have hold : ∀ l < c.1.length, φ' l = φ l := fun l hl => by simp [φ', hl]
  have hnew : φ' c.1.length = f (posn Ls k + a) := by simp [φ']
  have hR' : Real m f φ' 0 Ls c.2 := real_congr c.2 0 Ls (fun x hx => hold _ (hlab x hx)) hR
  obtain ⟨h3, h4, _⟩ := real_ins c.1.length a b t1 t2 ha hb h1 h2 c.2 0 Ls k hR' hk hL
    (by rw [Nat.zero_add]; exact hnew.symm)
  refine ⟨φ', _, h3, ins_ne_nil _ _ _ _ _ hne, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.length_append, List.length_singleton]
    rcases mem_ins _ _ _ _ _ _ hx with h | ⟨y, hy, h⟩
    · rw [h]; omega
    · rw [h]; have := hlab y hy; omega
  · intro l hl l' hl' he
    simp only [List.length_append, List.length_singleton] at hl hl'
    rcases Nat.lt_or_ge l c.1.length with g | g <;> rcases Nat.lt_or_ge l' c.1.length with g' | g'
    · rw [hold l g, hold l' g'] at he; exact hinj l g l' g' he
    · obtain rfl : l' = c.1.length := by omega
      rw [hold l g, hnew] at he; exact absurd he (hf l g)
    · obtain rfl : l = c.1.length := by omega
      rw [hold l' g', hnew] at he; exact absurd he.symm (hf l' g')
    · omega
  · intro l hl hc q hq hfq
    simp only [List.length_append, List.length_singleton] at hl
    rcases Nat.lt_or_ge l c.1.length with g | g
    · rw [hold l g] at hfq
      have hc' : c.1.getD l false = true := by
        rw [← hc]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left g]
      exact h4 q (hcl l g hc' q hq hfq)
    · obtain rfl : l = c.1.length := by omega
      simp [List.getD_eq_getElem?_getD] at hc

theorem kids_sound {V : Type} {m : ℕ} {f : ℕ → V} {c : Cfg} (h : Sem m f c) (op : ℕ) (hop : opOK c op = true) :
    ∃ c' ∈ kids c op, Sem m f c' := by
  obtain ⟨φ, Ls, h⟩ := h
  have h' := h
  obtain ⟨hR, hne, hlab, hinj, hcl⟩ := h'
  obtain ⟨hend, hidx⟩ := real_index c.2 0 Ls hR
  have hlen := real_length c.2 0 Ls hR
  have hnc := noncut c.2.length (posn Ls) (fun k => Ls.getD k 0) (fun k hk => (hidx k hk).2.2.2)
  have hnc' : ∀ k < c.2.length, ∀ r < Ls.getD k 0, 1 ≤ r → ¬ IsCut Ls (posn Ls k + r) := by
    rintro k hk r hr hr1 ⟨k', hk', e⟩
    exact hnc k hk r hr hr1 k' (hlen ▸ hk') e
  by_cases h100 : op < 100
  · simp only [opOK, h100, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hop
    obtain ⟨⟨hk, ht⟩, ht3⟩ := hop
    simp only [kids, h100, ite_true]
    generalize op % 50 = k at *
    obtain ⟨-, hL1, hokT, hposs⟩ := hidx k hk
    generalize hx : c.2.getD k (0, 0) = x at *
    have hLt := hokT.2 ht
    by_cases hL : Ls.getD k 0 = 1
    · have hx1 : x.2 = 1 := by rw [hL] at hLt; omega
      refine ⟨(c.1, c.2.set k (x.1, 0)), by simp [hx1], φ, Ls, ?_, by simpa using hne, ?_, hinj, hcl⟩
      · have := real_set c.2 0 Ls k hR hL
        rwa [hx] at this
      · intro y hy
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact hlab y hy
        · have := hlab x (by rw [← hx, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
          exact this
    · -- the position of the cut
      have key : ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ Ls.getD k 0 = a + b ∧
          okT a (if op < 50 then 0 else if x.2 = 1 then 3 else x.2 - 1) ∧
          okT b (if op < 50 then (if x.2 = 1 then 3 else x.2 - 1) else 0) := by
        have hx3 : x.2 = 1 ∨ x.2 = 2 ∨ x.2 = 3 := by omega
        by_cases h50 : op < 50
        · refine ⟨1, Ls.getD k 0 - 1, le_rfl, by omega, by omega, ?_, ?_⟩
          · simp [h50, okT]
          · simp only [h50, ite_true, ite_false]; exact okT_sub _ _ hLt (by omega) hx3
        · refine ⟨Ls.getD k 0 - 1, 1, by omega, le_rfl, by omega, ?_, ?_⟩
          · simp only [h50, ite_true, ite_false]; exact okT_sub _ _ hLt (by omega) hx3
          · simp [h50, okT]
      obtain ⟨a, b, ha, hb, hab, ho1, ho2⟩ := key
      by_cases hex : ∃ u < c.1.length, φ u = f (posn Ls k + a)
      · obtain ⟨u, hu, hfu⟩ := hex
        have hopn : c.1.getD u false = false := by
          by_contra hcon
          have hcon' : c.1.getD u false = true := by simpa using hcon
          refine hnc' k hk a (by omega) ha (hcl u hu hcon' _ ?_ hfu.symm)
          have h1 : posn Ls (k + 1) ≤ posn Ls c.2.length := by
            unfold posn
            exact (List.take_sublist_take_left (by omega)).sum_le_sum (by simp)
          omega
        refine ⟨_, ?_, sem_cut_old h k a b _ _ u hk ha hb ho1 ho2 hab hu hfu.symm⟩
        refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
        rw [List.mem_flatMap]
        exact ⟨u, List.mem_range.mpr hu, by rw [hopn]; simp⟩
      · push Not at hex
        refine ⟨_, ?_, sem_cut_new h k a b _ _ hk ha hb ho1 ho2 hab hex⟩
        exact List.mem_append_right _ (List.mem_cons_self ..)
  · simp only [opOK, h100, ite_false, decide_eq_true_eq] at hop
    simp only [kids, h100, ite_false]
    generalize op - 100 = u at *
    by_cases hall : ∀ q < m, f q = φ u → IsCut Ls q
    · refine ⟨_, List.mem_cons_self .., φ, Ls, hR, hne, ?_, ?_, ?_⟩
      · simpa using hlab
      · simpa using hinj
      · intro l hl hc q hq hfq
        by_cases hlu : l = u
        · subst hlu; exact hall q hq hfq
        · refine hcl l (by simpa using hl) ?_ q hq hfq
          rw [← hc]
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hlu)]
    · push Not at hall
      obtain ⟨q, hq, hfq, hqc⟩ := hall
      obtain ⟨j, hj, r, hr, rfl⟩ := exists_seg c.2.length (posn Ls) (fun k => Ls.getD k 0) (by simp [posn])
        (fun k hk => (hidx k hk).2.2.2) q (by omega)
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; exact absurd ⟨j, hlen ▸ hj, rfl⟩ hqc
        · exact h0
      change r < Ls.getD j 0 at hr
      obtain ⟨-, -, hokT, -⟩ := hidx j hj
      have ht : (c.2.getD j (0, 0)).2 ≠ 0 := by
        intro h0
        have := hokT.1 h0
        omega
      have hLt := hokT.2 ht
      have hex : ∀ n : ℕ, ∃ p ∈ [1, 2, 3], okT n p := by
        intro n
        have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases this with h | h | h
        · exact ⟨3, by simp, by unfold okT; omega⟩
        · exact ⟨1, by simp, by unfold okT; omega⟩
        · exact ⟨2, by simp, by unfold okT; omega⟩
      obtain ⟨p1, hp1, ho1⟩ := hex r
      obtain ⟨p2, hp2, ho2⟩ := hex (Ls.getD j 0 - r)
      refine ⟨_, ?_, sem_cut_old h j r (Ls.getD j 0 - r) p1 p2 u hj hr1 (by omega) ho1 ho2 (by omega) hop hfq⟩
      refine List.mem_cons_of_mem _ ?_
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [ite_eq_right ht, List.mem_flatMap]
      refine ⟨p1, hp1, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨p2, hp2, ?_⟩
      have hp1' : p1 ≠ 0 := by rintro rfl; simp at hp1
      have hp2' : p2 ≠ 0 := by rintro rfl; simp at hp2
      have h1 := ho1.2 hp1'
      have h2 := ho2.2 hp2'
      rw [ite_eq_left (by omega)]
      simp

/-! ### Leaves -/

/-- Label of the start of segment `k`. -/
def lb (s : Segs) (k : ℕ) : ℕ := (s.getD k (0, 0)).1
/-- Type of segment `k`. -/
def tp (s : Segs) (k : ℕ) : ℕ := (s.getD k (0, 0)).2
/-- First colour of segment `k`, from the code of its colouring. -/
def cA (s : Segs) (cs : List ℕ) (k : ℕ) : ℕ := if tp s k = 0 then cs.getD k 0 % 3 else cs.getD k 0 / 2 % 3
/-- Step of segment `k`. -/
def cD (cs : List ℕ) (k : ℕ) : ℕ := if cs.getD k 0 % 2 = 0 then 1 else 2
/-- Last colour of segment `k`. -/
def cB (s : Segs) (cs : List ℕ) (k : ℕ) : ℕ :=
  (cA s cs k + cD cs k * (if tp s k = 0 then 0 else (tp s k + 2) % 3)) % 3
/-- Contribution of cut `k` to colour `i`. -/
def cT (s : Segs) (cs : List ℕ) (k i : ℕ) : ℤ :=
  two (cB s cs (if k = 0 then s.length - 1 else k - 1)) (cA s cs k) i
/-- The segment after `k` in cyclic order. -/
def nx (s : Segs) (k : ℕ) : ℕ := if k + 1 = s.length then 0 else k + 1

/-- The colouring coded by `cs` works for every tour that realises the configuration. -/
def leafOK (c : Cfg) (cs : List ℕ) : Bool :=
  (List.range c.1.length).all (fun l => c.1.getD l false ||
    (List.range 3).all fun i => decide (cutExc c.2.length (lb c.2) (cT c.2 cs) l i ≤ 0)) &&
  (List.range c.2.length).all fun k => (List.range 3).all fun i =>
    (decide (2 ≤ tp c.2 k ∧ tp c.2 k ≤ 3) || decide (cutExc c.2.length (lb c.2) (cT c.2 cs) (lb c.2 k) i
      + cutExc c.2.length (lb c.2) (cT c.2 cs) (lb c.2 (nx c.2 k)) i ≤ if i = cA c.2 cs k then 1 else -1)) &&
    (decide (tp c.2 k = 0) || (decide (cutExc c.2.length (lb c.2) (cT c.2 cs) (lb c.2 k) i
        + two (cA c.2 cs k) ((cA c.2 cs k + cD cs k) % 3) i ≤ if i = cA c.2 cs k then 1 else -1) &&
      decide (cutExc c.2.length (lb c.2) (cT c.2 cs) (lb c.2 (nx c.2 k)) i
        + two (cB c.2 cs k) ((cB c.2 cs k + 2 * cD cs k) % 3) i ≤ if i = cB c.2 cs k then 1 else -1)))

theorem leaf_sound {V : Type} [Fintype V] (G : SimpleGraph V) {m : ℕ} {f : ℕ → V} (hT : IsTour G m f) {c : Cfg}
    (h : Sem m f c) (cs : List ℕ) (hc : leafOK c cs = true) :
    ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  obtain ⟨φ, Ls, hR, hne, hlab, hinj, hcl⟩ := h
  obtain ⟨hend, hidx⟩ := real_index c.2 0 Ls hR
  have hlen := real_length c.2 0 Ls hR
  rw [Nat.zero_add] at hend
  simp only [Nat.zero_add] at hidx
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hcD : ∀ k, cD cs k = 1 ∨ cD cs k = 2 := fun k => by unfold cD; split_ifs <;> simp
  have hcA : ∀ k, cA c.2 cs k < 3 := fun k => by unfold cA; split_ifs <;> omega
  obtain ⟨col, h1, h2⟩ := leaf_core m f hT.1 φ c.1.length hinj c.2.length (List.length_pos_iff.mpr hne)
    (posn Ls) (fun k => Ls.getD k 0) (lb c.2) (cA c.2 cs) (cD cs) (cB c.2 cs) (by simp [posn]) hend
    (fun k hk => (hidx k hk).2.2.2) (fun k hk => (hidx k hk).2.1) (fun k hk => (hidx k hk).1)
    (fun k hk => hlab (c.2.getD k (0, 0)) (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk))
    (fun k _ => hcA k) (fun k _ => hcD k)
    (fun k hk => by
      obtain ⟨-, h3, h4, -⟩ := hidx k hk
      unfold cB
      change okT _ (tp c.2 k) at h4
      by_cases h5 : tp c.2 k = 0
      · rw [h4.1 h5]; simp [h5]
      · have h6 := h4.2 h5
        rw [ite_eq_right h5]
        rcases hcD k with h | h <;> rw [h] <;> omega)
    (cT c.2 cs) (fun k _ i => rfl)
    (fun l hl hex i hi => by
      rcases hc1 l hl with h3 | h3
      · obtain ⟨j, hj, hfj, hn⟩ := hex
        obtain ⟨k, hk, e⟩ := hcl l hl h3 j hj hfj
        exact absurd e (hn k (hlen ▸ hk))
      · exact h3 i hi)
    (fun k hk hL i hi => by
      obtain ⟨-, h3, h4, -⟩ := hidx k hk
      change okT _ (tp c.2 k) at h4
      rcases (hc2 k hk i hi).1 with h5 | h5
      · have h6 := h4.2 (by omega)
        rw [hL] at h6
        omega
      · exact h5)
    (fun k hk hL i hi => by
      obtain ⟨-, h3, h4, -⟩ := hidx k hk
      change okT _ (tp c.2 k) at h4
      rcases (hc2 k hk i hi).2 with h5 | h5
      · have := h4.1 h5; omega
      · exact h5.1)
    (fun k hk hL i hi => by
      obtain ⟨-, h3, h4, -⟩ := hidx k hk
      change okT _ (tp c.2 k) at h4
      rcases (hc2 k hk i hi).2 with h5 | h5
      · have := h4.1 h5; omega
      · exact h5.2)
  exact colour_graph G m f hT col h1 h2

/-- The endpoints of segment `k`, in increasing order of labels. -/
def ends (s : Segs) (k : ℕ) : ℕ × ℕ :=
  if lb s k ≤ lb s (nx s k) then (lb s k, lb s (nx s k)) else (lb s (nx s k), lb s k)

/-- The configuration has a loop or a pair of parallel edges. -/
def bad (c : Cfg) : Bool :=
  (List.range c.2.length).any fun k => decide (tp c.2 k = 0) &&
    (decide (lb c.2 k = lb c.2 (nx c.2 k)) || (List.range k).any fun j => decide (tp c.2 j = 0) &&
      decide (ends c.2 k = ends c.2 j))

theorem bad_sound {V : Type} (G : SimpleGraph V) {m : ℕ} {f : ℕ → V} (hT : IsTour G m f) {c : Cfg}
    (h : Sem m f c) (hc : bad c = true) : False := by
  obtain ⟨φ, Ls, hR, hne, hlab, hinj, hcl⟩ := h
  obtain ⟨hcyc, hadj, hinjE, -⟩ := hT
  obtain ⟨hend, hidx⟩ := real_index c.2 0 Ls hR
  rw [Nat.zero_add] at hend
  simp only [Nat.zero_add] at hidx
  simp only [bad, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hK : 0 < c.2.length := List.length_pos_iff.mpr hne
  have hmono : ∀ b ≤ c.2.length, ∀ a < b, posn Ls a < posn Ls b := by
    intro b
    induction b with
    | zero => intro _ a ha; omega
    | succ b ih =>
      intro hb a ha
      have h1 := (hidx b (by omega)).2.2.2
      have h2 := (hidx b (by omega)).2.1
      rcases Nat.lt_or_ge a b with h | h
      · have := ih (by omega) a h; omega
      · obtain rfl : a = b := by omega
        omega
  have hedge : ∀ k < c.2.length, tp c.2 k = 0 → posn Ls k < m ∧ f (posn Ls k) = φ (lb c.2 k) ∧
      f (posn Ls k + 1) = φ (lb c.2 (nx c.2 k)) := by
    intro k hk ht
    obtain ⟨h1, h2, h3, h4⟩ := hidx k hk
    refine ⟨hend ▸ hmono _ le_rfl k hk, h1, ?_⟩
    rw [← h3.1 ht, ← h4]
    unfold nx
    split_ifs with h
    · rw [h, hend, hcyc]
      have := (hidx 0 hK).1
      simpa [posn, lb] using this
    · exact (hidx (k + 1) (by omega)).1
  obtain ⟨k, hk, ht, h⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hedge k hk ht
  rcases h with h | ⟨j, hj, htj, h⟩
  · apply (hadj _ h1).ne
    rw [h2, h3, h]
  · obtain ⟨h4, h5, h6⟩ := hedge j (by omega) htj
    have h7 := hmono k hk.le j hj
    have h8 := hinjE _ h1 _ h4 (by
      rw [h2, h3, h5, h6, Sym2.eq_iff]
      unfold ends at h
      split_ifs at h <;> rw [Prod.mk.injEq] at h <;> obtain ⟨h8, h9⟩ := h <;> rw [h8, h9] <;> simp)
    omega

/-! ### The certificate checker -/

/-- Checks a certificate (a tree in prefix notation) and returns the unread rest:
`0` is a contradictory leaf, `1` a leaf with a colouring, `op + 2` an inner node. -/
def run : ℕ → Cfg → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | n + 1, c, x :: r =>
    if x = 0 then (if bad c then some r else none)
    else if x = 1 then (if leafOK c (r.take c.2.length) then some (r.drop c.2.length) else none)
    else if opOK c (x - 2) then (kids c (x - 2)).foldlM (fun r c' => run n c' r) r else none

theorem foldlM_all {α β : Type} (g : β → α → Option β) : ∀ (l : List α) (b b' : β),
    l.foldlM g b = some b' → ∀ x ∈ l, ∃ y z, g y x = some z
  | [], _, _, _, x, hx => by simp at hx
  | a :: l, b, b', h, x, hx => by
    rw [List.foldlM_cons] at h
    obtain ⟨z, hz, h'⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, z, hz⟩
    · exact foldlM_all g l z b' h' x hx

theorem run_sound {V : Type} [Fintype V] (G : SimpleGraph V) {m : ℕ} {f : ℕ → V} (hT : IsTour G m f) :
    ∀ (n : ℕ) (c : Cfg) (l r : List ℕ), run n c l = some r → Sem m f c →
      ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c
  | 0, _, _, _, h, _ => by simp [run] at h
  | _ + 1, _, [], _, h, _ => by simp [run] at h
  | n + 1, c, x :: l, r, h, hS => by
    rw [run] at h
    split_ifs at h with h1 h2 h3 h4 h5
    · exact (bad_sound G hT hS h2).elim
    · exact leaf_sound G hT hS _ h4
    · obtain ⟨c', hc', hS'⟩ := kids_sound hS _ h5
      obtain ⟨y, z, hyz⟩ := foldlM_all _ _ _ _ h c' hc'
      exact run_sound G hT n c' y z hyz hS'

end Swarm
