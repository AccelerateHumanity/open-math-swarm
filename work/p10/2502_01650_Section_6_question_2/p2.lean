
/-! ### Families of permutations of restricted cubes that can be realised simultaneously -/

instance : Fintype Axis := ⟨{.x, .y, .z}, fun a => by cases a <;> simp⟩

deriving instance Fintype for Layer
deriving instance Fintype for Point

theorem inv_mem_of_finite {J P : Type} [Group P] [Finite P] (S : Submonoid (J → P)) {κ : J → P}
    (h : κ ∈ S) : κ⁻¹ ∈ S := by
  have h1 : κ ^ Nat.card P = 1 := by
    funext j; simp [pow_card_eq_one']
  have h2 : κ⁻¹ = κ ^ (Nat.card P - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel Nat.card_pos, h1]
  rw [h2]; exact pow_mem h _

/-- The families `κ` of permutations of the small cubes `Q_M`, such that from every configuration
one can reach another one, not changing the cells in `U` on the way, for which the restriction along
each `p j` is changed by `κ j`; legal configurations stay legal. -/
def ClsM {L M J : Type} (p : J → M → L) (U : Set (Cell L)) :
    Submonoid (J → Equiv.Perm (Cell M)) where
  carrier := {κ | ∀ f, ∃ g, Run U f g ∧ (∀ j, pull (p j) g = act (κ j) (pull (p j) f)) ∧
    (IsLegal f → IsLegal g)}
  one_mem' f := ⟨f, Run.refl _ _, fun j => by simp, id⟩
  mul_mem' {a b} ha hb f := by
    obtain ⟨g, h1, h2, l1⟩ := hb f
    obtain ⟨h, h3, h4, l2⟩ := ha g
    exact ⟨h, h1.trans h3, fun j => by rw [h4, h2, Pi.mul_apply, act_mul],
      fun hl => l2 (l1 hl)⟩

/-- `ClsM` as a subgroup. -/
def Cls {L M J : Type} [Fintype M] (p : J → M → L) (U : Set (Cell L)) :
    Subgroup (J → Equiv.Perm (Cell M)) where
  toSubmonoid := ClsM p U
  inv_mem' h := inv_mem_of_finite _ h

theorem turn_mem_cls {L M J : Type} [Countable L] [Fintype M] (p : J → M → L)
    {U : Set (Cell L)} (i : Axis) (Y : Set (Layer L)) (hU : ∀ c ∈ U, c.coord i ∉ Y) :
    (fun j => turn i (Layer.map (p j) ⁻¹' Y)) ∈ Cls p U :=
  fun f => ⟨act (turn i Y) f, (run_turn i Y f).mono (fun c hc => hU c hc), fun _ => pull_turn _ _ _ _,
    fun hl _ => hl _⟩

open Classical in
/-- The family with value `r` on `E` and `1` elsewhere. -/
noncomputable def ind {J P : Type} [Group P] (E : Set J) (r : P) : J → P :=
  fun j => if j ∈ E then r else 1

theorem ind_mul {J P : Type} [Group P] (E : Set J) (r s : P) :
    ind E (r * s) = ind E r * ind E s := by
  funext j; by_cases h : j ∈ E <;> simp [ind, h]

theorem ind_inv {J P : Type} [Group P] (E : Set J) (r : P) : ind E r⁻¹ = (ind E r)⁻¹ := by
  funext j; by_cases h : j ∈ E <;> simp [ind, h]

/-- The elements which can be put on every subset of `S`. -/
def Rep {J P : Type} [Group P] (C : Subgroup (J → P)) (S : Set J) : Subgroup P where
  carrier := {r | ∀ E ⊆ S, ind E r ∈ C}
  one_mem' E _ := by
    have : ind E (1 : P) = 1 := by funext j; simp [ind]
    rw [this]; exact C.one_mem
  mul_mem' ha hb E hE := by rw [ind_mul]; exact C.mul_mem (ha E hE) (hb E hE)
  inv_mem' ha E hE := by rw [ind_inv]; exact C.inv_mem (ha E hE)

theorem rep_conj {J P : Type} [Group P] {C : Subgroup (J → P)} {S : Set J} {κ : J → P}
    (hκ : κ ∈ C) {τ : P} (hτ : ∀ j ∈ S, κ j = τ) {r : P} (hr : r ∈ Rep C S) :
    τ * r * τ⁻¹ ∈ Rep C S := by
  intro E hE
  have : ind E (τ * r * τ⁻¹) = κ * ind E r * κ⁻¹ := by
    funext j
    by_cases h : j ∈ E
    · simp [ind, h, hτ j (hE h)]
    · simp [ind, h]
  rw [this]; exact C.mul_mem (C.mul_mem hκ (hr E hE)) (C.inv_mem hκ)

theorem mem_of_values {J P : Type} [Group P] [Finite P] (C : Subgroup (J → P)) (S : Set J)
    (κ : J → P) (h1 : ∀ j ∈ S, κ j ∈ Rep C S) (h2 : ∀ j ∉ S, κ j = 1) : κ ∈ C := by
  classical
  have key : ∀ (s : Finset P) (S' : Set J), S' ⊆ S → ∀ κ : J → P,
      (∀ j ∈ S', κ j ∈ Rep C S ∧ κ j ∈ s) → (∀ j ∉ S', κ j = 1) → κ ∈ C := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro S' _ κ h1 h2
      have : κ = 1 := by
        funext j
        by_cases h : j ∈ S'
        · exact absurd (h1 j h).2 (Finset.notMem_empty _)
        · exact h2 j h
      rw [this]; exact C.one_mem
    | insert r s _ ih =>
      intro S' hS' κ h1 h2
      let E : Set J := {j | j ∈ S' ∧ κ j = r}
      have hE : ind E r ∈ C := by
        by_cases hne : ∃ j, j ∈ E
        · obtain ⟨j, hj⟩ := hne
          have := (h1 j hj.1).1
          rw [hj.2] at this
          exact this E (fun x hx => hS' hx.1)
        · have : ind E r = 1 := by
            funext j; exact ite_eq_right fun h => hne ⟨j, h⟩
          rw [this]; exact C.one_mem
      have hdec : κ = ind E r * (fun j => if j ∈ E then 1 else κ j) := by
        funext j
        by_cases h : j ∈ E
        · simp [ind, h, h.2]
        · simp [ind, h]
      rw [hdec]
      refine C.mul_mem hE (ih (S' \ E) (fun x hx => hS' hx.1) _ ?_ ?_)
      · intro j hj
        have h3 := h1 j hj.1
        have h4 : κ j ≠ r := fun h => hj.2 ⟨hj.1, h⟩
        simp only [hj.2, ite_false]
        exact ⟨h3.1, (Finset.mem_insert.1 h3.2).resolve_left h4⟩
      · intro j hj
        by_cases h : j ∈ E
        · simp [h]
        · simp only [h, ite_false]
          exact h2 j fun h5 => hj ⟨h5, h⟩
  have := Fintype.ofFinite P
  exact key Finset.univ S (fun _ h => h) κ (fun j hj => ⟨h1 j hj, Finset.mem_univ _⟩) h2

/-! ### Words and three-cycles -/

/-- One quarter turn acting on points. -/
def st {M : Type} [DecidableEq M] (l : Axis × Layer M) (p : Point M) : Point M :=
  if p.coord l.1 = l.2 then p.rot l.1 else p

/-- A word (first letter applied first) acting on points. -/
def ev {M : Type} [DecidableEq M] (w : List (Axis × Layer M)) (p : Point M) : Point M :=
  w.foldl (fun q l => st l q) p

/-- The permutation of the cells given by a word (first letter applied first). -/
noncomputable def wp {M : Type} : List (Axis × Layer M) → Equiv.Perm (Cell M)
  | [] => 1
  | l :: w => wp w * quarterTurn l.1 l.2

theorem quarterTurn_val {M : Type} [DecidableEq M] (l : Axis × Layer M) (c : Cell M) :
    (quarterTurn l.1 l.2 c).1 = st l c.1 := by
  by_cases h : c.coord l.1 = l.2
  · rw [quarterTurn, turn_apply_mem (by simpa using h)]
    have h' : c.1.coord l.1 = l.2 := h
    simp [st, h', Cell.rot]
  · rw [quarterTurn, turn_apply_not_mem (by simpa using h)]
    have h' : c.1.coord l.1 ≠ l.2 := h
    simp [st, h']

theorem wp_val {M : Type} [DecidableEq M] (w : List (Axis × Layer M)) (c : Cell M) :
    (wp w c).1 = ev w c.1 := by
  induction w generalizing c with
  | nil => rfl
  | cons l w ih =>
    simp only [wp, Equiv.Perm.mul_apply, ih, quarterTurn_val]; rfl

theorem wp_append {M : Type} (u v : List (Axis × Layer M)) : wp (u ++ v) = wp v * wp u := by
  induction u with
  | nil => simp [wp]
  | cons l u ih => simp [wp, ih, mul_assoc]

/-- The inverse word. -/
def iw {M : Type} : List (Axis × Layer M) → List (Axis × Layer M)
  | [] => []
  | l :: w => iw w ++ [l, l, l]

theorem wp_iw {M : Type} (w : List (Axis × Layer M)) : wp (iw w) = (wp w)⁻¹ := by
  induction w with
  | nil => simp [iw, wp]
  | cons l w ih =>
    rw [iw, wp_append, ih, show wp (l :: w) = wp w * quarterTurn l.1 l.2 from rfl, mul_inv_rev,
      quarterTurn, turn_inv]
    simp [wp, quarterTurn, pow_succ, mul_assoc]

/-- The word of the commutator `u v u⁻¹ v⁻¹`. -/
def commW {M : Type} (u v : List (Axis × Layer M)) : List (Axis × Layer M) :=
  iw v ++ iw u ++ v ++ u

/-- The word of the conjugate `h v h⁻¹`. -/
def conjW {M : Type} (h v : List (Axis × Layer M)) : List (Axis × Layer M) :=
  iw h ++ v ++ h

theorem wp_commW {M : Type} (u v : List (Axis × Layer M)) :
    wp (commW u v) = wp u * wp v * (wp u)⁻¹ * (wp v)⁻¹ := by
  simp [commW, wp_append, wp_iw, mul_assoc]

theorem wp_conjW {M : Type} (h v : List (Axis × Layer M)) :
    wp (conjW h v) = wp h * wp v * (wp h)⁻¹ := by
  simp [conjW, wp_append, wp_iw, mul_assoc]

theorem conj_wp_mem {M : Type} {G : Subgroup (Equiv.Perm (Cell M))}
    (S : Set (Axis × Layer M))
    (h : ∀ l ∈ S, ∀ r ∈ G, quarterTurn l.1 l.2 * r * (quarterTurn l.1 l.2)⁻¹ ∈ G)
    (w : List (Axis × Layer M)) (hw : ∀ l ∈ w, l ∈ S) :
    ∀ r ∈ G, wp w * r * (wp w)⁻¹ ∈ G := by
  induction w with
  | nil => intro r hr; simpa [wp] using hr
  | cons l w ih =>
    intro r hr
    have := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) _ (h l (hw l List.mem_cons_self) r hr)
    simpa [wp, mul_assoc] using this

open Classical in
/-- The three-cycle `x ↦ y ↦ z ↦ x`. -/
noncomputable def cyc3 {X : Type} (x y z : X) : Equiv.Perm X := Equiv.swap x y * Equiv.swap y z

theorem cyc3_inv {X : Type} (x y z : X) : (cyc3 x y z)⁻¹ = cyc3 z y x := by
  classical
  simp [cyc3, Equiv.swap_comm]

theorem cyc3_conj {X : Type} (σ : Equiv.Perm X) (x y z : X) :
    σ * cyc3 x y z * σ⁻¹ = cyc3 (σ x) (σ y) (σ z) := by
  classical
  have h : ∀ a b, σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b) := fun a b =>
    (Equiv.swap_apply_apply σ a b).symm
  rw [cyc3, cyc3, ← h x y, ← h y z]; group

open Classical in
theorem cyc3_apply {X : Type} {x y z : X} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) (a : X) :
    cyc3 x y z a = if a = x then y else if a = y then z else if a = z then x else a := by
  simp only [cyc3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem cyc3_rot {X : Type} {x y z : X} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) :
    cyc3 y z x = cyc3 x y z := by
  classical
  ext1 a
  rw [cyc3_apply h1 h2 h3, cyc3_apply h2 h3.symm h1.symm]
  split_ifs <;> simp_all

theorem cyc_all {X : Type} (R : Subgroup (Equiv.Perm X)) (C : Set X) {a b : X} (hab : a ≠ b)
    (hb : b ∈ C) (h : ∀ x ∈ C, x ≠ a → x ≠ b → cyc3 a b x ∈ R) :
    ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z → cyc3 x y z ∈ R := by
  classical
  have conj : ∀ {x y z : X} {σ : Equiv.Perm X}, σ ∈ R → cyc3 x y z ∈ R →
      cyc3 (σ x) (σ y) (σ z) ∈ R := by
    intro x y z σ h1 h2
    rw [← cyc3_conj]; exact R.mul_mem (R.mul_mem h1 h2) (R.inv_mem h1)
  have hinv : ∀ {x y z : X}, cyc3 x y z ∈ R → cyc3 z y x ∈ R := by
    intro x y z h1; rw [← cyc3_inv]; exact R.inv_mem h1
  have Q : ∀ x ∈ C, ∀ y ∈ C, x ≠ b → y ≠ b → x ≠ y → cyc3 b x y ∈ R := by
    intro x hx y hy hxb hyb hxy
    by_cases hxa : x = a
    · subst hxa
      have h1 := hinv (h y hy hxy.symm hyb)
      rwa [← cyc3_rot hyb hab.symm hxy.symm] at h1
    · by_cases hya : y = a
      · subst hya
        have h1 := h x hx hxa hxb
        rwa [← cyc3_rot hab hxb.symm (Ne.symm hxa)] at h1
      · have h1 := conj (h x hx hxa hxb) (h y hy hya hyb)
        have e := cyc3_apply hab hxb.symm (Ne.symm hxa)
        rw [e, e, e] at h1
        simpa [hab.symm, hya, hyb, hxy.symm] using h1
  intro x hx y hy z hz h1 h2 h3
  by_cases hxb : x = b
  · subst hxb; exact Q y hy z hz h1.symm h3.symm h2
  by_cases hyb : y = b
  · subst hyb
    have := Q z hz x hx h2.symm h1 h3.symm
    rwa [cyc3_rot h1 h2 h3] at this
  by_cases hzb : z = b
  · subst hzb
    have := Q x hx y hy h3 h2 h1
    rwa [← cyc3_rot h1 h2 h3, ← cyc3_rot h2 h3.symm h1.symm]
  · have h4 := conj (Q x hx y hy hxb hyb h1) (Q x hx z hz hxb hzb h3)
    have e := cyc3_apply (Ne.symm hxb) h1 (Ne.symm hyb)
    rw [e, e, e] at h4
    simpa [hxb, hyb, hzb, h1, h2, h3, h1.symm, h2.symm, h3.symm] using h4
