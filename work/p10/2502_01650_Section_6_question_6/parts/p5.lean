/-! ### The lower bound -/

section Lower

variable {L : Type}

theorem ltw_four (k i : Fin 3) (s : Bool) : ltw k i s ^ 4 = 1 := by
  revert k i s; decide +kernel

/-- `blk σ f i t` is the configuration `t` steps into the `i`-th block of length `ω`. -/
noncomputable def blk (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i t : ℕ) : Config L :=
  run σ f (ω * (i : Ordinal) + t)

/-- The twist at time `t` of block `i`. -/
noncomputable def btw (σ : Ordinal.{0} → BasicTwist L) (i t : ℕ) : BasicTwist L :=
  σ (ω * (i : Ordinal) + t)

theorem blk_succ (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i t : ℕ) :
    blk σ f i (t + 1) = (btw σ i t).act (blk σ f i t) := by
  unfold blk btw
  rw [← run_succ]
  push_cast
  rw [add_assoc]

theorem blk_limit (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (c : Cell L)
    (γ : Color) : blk σ f (i + 1) 0 c = some γ ↔ ∃ T, ∀ t, T ≤ t → blk σ f i t c = some γ := by
  unfold blk
  rw [← run_block]
  simp

/-- Accumulated inverse motion on the clusters of `a, c` during `t` steps of block `i`. -/
noncomputable def acc (tw : ℕ → BasicTwist L) (a c : L) : ℕ → Equiv.Perm LocCell
  | 0 => 1
  | t + 1 => acc tw a c t * (loc a c (tw t))⁻¹

theorem res_acc (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (a c : L) (hac : a ≠ c)
    (t : ℕ) : res a c (blk σ f i t) = res a c (blk σ f i 0) ∘ acc (btw σ i) a c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [blk_succ, res_act a c hac, ih]
    rfl

theorem acc_ori (tw : ℕ → BasicTwist L) (a c : L) (t : ℕ) (q : LocCell) :
    ori (acc tw a c t q) = ori q := by
  have h1 : ∀ i X q, ori (locQ a c i X q) = ori q := by
    intro i X q
    unfold locQ
    split
    · rfl
    · exact ori_ltw _ _ _ _
  have h2 : ∀ b q, ori (loc a c b q) = ori q := by
    intro b q
    unfold loc
    generalize b.pow.val + 1 = n
    induction n generalizing q with
    | zero => rfl
    | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, h1]
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [acc, Equiv.Perm.mul_apply, ih, ← h2 (tw t), perm_inv_self]

/-- The local configuration stabilises before a legal limit. -/
theorem stab (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (a c : L)
    (h : ∀ q, res a c (blk σ f (i + 1) 0) q ≠ none) :
    ∃ T, ∀ t, T ≤ t → res a c (blk σ f i t) = res a c (blk σ f (i + 1) 0) := by
  have h1 : ∀ q, ∃ T, ∀ t, T ≤ t → res a c (blk σ f i t) q = res a c (blk σ f (i + 1) 0) q := by
    intro q
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.1 (h q)
    obtain ⟨T, hT⟩ := (blk_limit σ f i _ γ).1 hγ
    exact ⟨T, fun t ht => (hT t ht).trans hγ.symm⟩
  choose T hT using h1
  exact ⟨Finset.univ.sup T, fun t ht => funext fun q =>
    hT q t ((Finset.le_sup (Finset.mem_univ q)).trans ht)⟩

theorem legal_back (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (a c : L) (hac : a ≠ c) (n : ℕ)
    (h : ∀ q, res a c (blk σ f n 0) q ≠ none) (i : ℕ) (hi : i ≤ n) :
    ∀ q, res a c (blk σ f i 0) q ≠ none := by
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ i _ ih =>
    obtain ⟨T, hT⟩ := stab σ f i a c ih
    intro q hq
    have h1 := hT T le_rfl
    rw [res_acc σ f i a c hac] at h1
    refine ih ((acc (btw σ i) a c T)⁻¹ q) ?_
    rw [← h1, Function.comp, perm_inv_self, hq]

/-- The layer `X` on axis `x` is twisted at time `t`. -/
def Hits (b : BasicTwist L) (x : Fin 3) (X : Coord L) : Prop := b.axis = x ∧ b.layer = X

/-- Twisted infinitely often. -/
def Unl (tw : ℕ → BasicTwist L) (x : Fin 3) (X : Coord L) : Prop :=
  {t | Hits (tw t) x X}.Infinite

/-- Twisted infinitely often by odd multiples of a quarter-turn. -/
def UnlO (tw : ℕ → BasicTwist L) (x : Fin 3) (X : Coord L) : Prop :=
  {t | Hits (tw t) x X ∧ (tw t).pow ≠ 1}.Infinite

theorem UnlO.unl {tw : ℕ → BasicTwist L} {x : Fin 3} {X : Coord L} (h : UnlO tw x X) :
    Unl tw x X := by
  unfold Unl; unfold UnlO at h; exact Set.Infinite.mono (fun _ ht => And.left ht) h

theorem inv_pow {β : Type} (e : LocCell → β) (μ : Equiv.Perm LocCell) (h : ∀ q, e (μ q) = e q)
    (n : ℕ) : ∀ q, e ((μ ^ n) q) = e q := by
  induction n with
  | zero => intro q; rfl
  | succ n ih => intro q; rw [pow_succ, Equiv.Perm.mul_apply, ih, h]

theorem limit_inv (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (i : ℕ) (a c : L) (hac : a ≠ c)
    (h : ∀ q, res a c (blk σ f (i + 1) 0) q ≠ none) (x : Fin 3) (X : Coord L) (k : Fin 3)
    (s : Bool) (hX : kindOf a c X = some (k, s)) :
    (Unl (btw σ i) x X → ∀ q, res a c (blk σ f (i + 1) 0) ((ltw k x s ^ 2) q) =
      res a c (blk σ f (i + 1) 0) q) ∧
    (UnlO (btw σ i) x X → ∀ q, res a c (blk σ f (i + 1) 0) (ltw k x s q) =
      res a c (blk σ f (i + 1) 0) q) := by
  obtain ⟨T, hT⟩ := stab σ f i a c h
  generalize hE : res a c (blk σ f (i + 1) 0) = E at *
  have key : ∀ t, T ≤ t → Hits (btw σ i t) x X → ∀ q,
      E ((ltw k x s ^ ((btw σ i t).pow.val + 1)) q) = E q := by
    rintro t ht ⟨h1, h2⟩ q
    have h3 := hT (t + 1) (by omega)
    rw [blk_succ, res_act a c hac, hT t ht] at h3
    have h4 : loc a c (btw σ i t) = ltw k x s ^ ((btw σ i t).pow.val + 1) := by
      unfold loc locQ; rw [h1, h2, hX]
    rw [← h4]
    have := congrFun h3 (loc a c (btw σ i t) q)
    simpa using this.symm
  have p6 : ltw k x s ^ 6 = ltw k x s ^ 2 := by
    rw [show 6 = 4 + 2 from rfl, pow_add, ltw_four, one_mul]
  have p9 : ltw k x s ^ 9 = ltw k x s := by
    rw [show 9 = 4 + 4 + 1 from rfl, pow_add, pow_add, ltw_four, one_mul, one_mul, pow_one]
  constructor
  · intro hU q
    obtain ⟨t, ht, ht'⟩ := hU.exists_gt T
    have h1 := key t ht'.le ht
    generalize (btw σ i t).pow = p at h1
    fin_cases p
    · exact inv_pow E (ltw k x s) (by simpa using h1) 2 q
    · simpa using h1 q
    · have := inv_pow E _ h1 2 q
      rw [← pow_mul] at this
      rw [← p6]; exact this
  · intro hU q
    obtain ⟨t, ⟨ht, hp⟩, ht'⟩ := hU.exists_gt T
    have h1 := key t ht'.le ht
    generalize (btw σ i t).pow = p at h1 hp
    fin_cases p
    · simpa using h1 q
    · exact absurd rfl hp
    · have := inv_pow E _ h1 3 q
      rw [← pow_mul] at this
      have h9 : ltw k x s ^ 9 = ltw k x s := p9
      nth_rewrite 1 [← h9]; exact this

/-- The late part of the accumulated motion. -/
theorem acc_tail (tw : ℕ → BasicTwist L) (a c : L) (T : ℕ) (H : Subgroup (Equiv.Perm LocCell))
    (h : ∀ t, T ≤ t → loc a c (tw t) ∈ H) (t : ℕ) (ht : T ≤ t) :
    ∃ ν ∈ H, acc tw a c t = acc tw a c T * ν := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨1, H.one_mem, by simp⟩
  | succ t ht ih =>
    obtain ⟨ν, h1, h2⟩ := ih
    exact ⟨ν * (loc a c (tw t))⁻¹, H.mul_mem h1 (H.inv_mem (h t ht)), by rw [acc, h2, mul_assoc]⟩

theorem kindOf_congr (a c c' : L) (X : Coord L) (h : ∀ s, X ≠ .lay s c) (h' : ∀ s, X ≠ .lay s c') :
    kindOf a c X = kindOf a c' X := by
  cases X with
  | inf s => rfl
  | mid => rfl
  | lay s l =>
    have h1 : l ≠ c := fun h1 => h s (by rw [h1])
    have h2 : l ≠ c' := fun h1 => h' s (by rw [h1])
    simp [kindOf, h1, h2]

theorem kindOf_congr' (a a' c : L) (X : Coord L) (h : ∀ s, X ≠ .lay s a)
    (h' : ∀ s, X ≠ .lay s a') : kindOf a c X = kindOf a' c X := by
  cases X with
  | inf s => rfl
  | mid => rfl
  | lay s l =>
    have h1 : l ≠ a := fun h1 => h s (by rw [h1])
    have h2 : l ≠ a' := fun h1 => h' s (by rw [h1])
    simp [kindOf, h1, h2]

/-- Before the row `c` is touched, the motion on the clusters of `a, c` does not depend on `c`. -/
theorem acc_early (tw : ℕ → BasicTwist L) (a c c' : L) (T : ℕ)
    (h : ∀ t < T, ∀ s, (tw t).layer ≠ .lay s c) (h' : ∀ t < T, ∀ s, (tw t).layer ≠ .lay s c') :
    acc tw a c T = acc tw a c' T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [acc, acc, ih (fun t ht => h t (by omega)) (fun t ht => h' t (by omega))]
    unfold loc locQ
    rw [kindOf_congr a c c' _ (h T (by omega)) (h' T (by omega))]

/-- Rows not twisted late move in parallel. -/
theorem acc_parallel (tw : ℕ → BasicTwist L) (a a' c : L) (T t : ℕ) (ht : T ≤ t)
    (h : ∀ t, T ≤ t → ∀ s, (tw t).layer ≠ .lay s a)
    (h' : ∀ t, T ≤ t → ∀ s, (tw t).layer ≠ .lay s a') :
    (acc tw a c T)⁻¹ * acc tw a c t = (acc tw a' c T)⁻¹ * acc tw a' c t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [acc, acc, ← mul_assoc, ← mul_assoc, ih]
    unfold loc locQ
    rw [kindOf_congr' a a' c _ (h t ht) (h' t ht)]

theorem not_infinite_bound {P : ℕ → Prop} (h : ¬ {t | P t}.Infinite) : ∃ T, ∀ t, T ≤ t → ¬ P t := by
  rw [Set.not_infinite] at h
  obtain ⟨T, hT⟩ := h.bddAbove
  exact ⟨T + 1, fun t ht hP => absurd (hT hP) (by omega)⟩

/-- After some time only layers which are twisted infinitely often are twisted. -/
theorem late (tw : ℕ → BasicTwist L) (A : Finset (Coord L)) :
    ∃ T, ∀ t, T ≤ t → (tw t).layer ∈ A →
      Unl tw (tw t).axis (tw t).layer ∧
        ((tw t).pow ≠ 1 → UnlO tw (tw t).axis (tw t).layer) := by
  classical
  have h1 : ∀ p : Fin 3 × Coord L, ∃ T, ∀ t, T ≤ t → Hits (tw t) p.1 p.2 →
      Unl tw p.1 p.2 ∧ ((tw t).pow ≠ 1 → UnlO tw p.1 p.2) := by
    intro p
    by_cases h : Unl tw p.1 p.2
    · by_cases h' : UnlO tw p.1 p.2
      · exact ⟨0, fun t _ _ => ⟨h, fun _ => h'⟩⟩
      · obtain ⟨T, hT⟩ := not_infinite_bound h'
        exact ⟨T, fun t ht hh => ⟨h, fun hp => absurd ⟨hh, hp⟩ (hT t ht)⟩⟩
    · obtain ⟨T, hT⟩ := not_infinite_bound h
      exact ⟨T, fun t ht hh => absurd hh (hT t ht)⟩
  choose T hT using h1
  refine ⟨((Finset.univ : Finset (Fin 3)) ×ˢ A).sup T, fun t ht hA => ?_⟩
  exact hT ((tw t).axis, (tw t).layer) t
    ((Finset.le_sup (f := T) (Finset.mem_product.2 ⟨Finset.mem_univ _, hA⟩)).trans ht) ⟨rfl, rfl⟩

/-- Far rows are not touched before a given time. -/
theorem untouched (e : ℕ ≃ L) (tw : ℕ → BasicTwist L) (T : ℕ) :
    ∃ N, ∀ c, N < c → ∀ t < T, ∀ s, (tw t).layer ≠ .lay s (e c) := by
  have h1 : ∀ t, ∃ N, ∀ c, N < c → ∀ s, (tw t).layer ≠ .lay s (e c) := by
    intro t
    cases h : (tw t).layer with
    | inf s => exact ⟨0, fun c _ s' h => by cases h⟩
    | mid => exact ⟨0, fun c _ s' h => by cases h⟩
    | lay s l =>
      refine ⟨e.symm l, fun c hc s' h => ?_⟩
      simp only [Coord.lay.injEq] at h
      rw [h.2] at hc
      simp at hc
  choose N hN using h1
  exact ⟨(Finset.range T).sup N, fun c hc t ht =>
    hN t c ((Finset.le_sup (f := N) (Finset.mem_range.2 ht)).trans_lt hc)⟩

/-- The type of good local colourings. -/
abbrev GoodSt : Type := {s : LocCell → Color // Good s}

/-- Every finite pattern of good colourings occurs in infinitely many columns. -/
def Rich (P : ℕ → ℕ → GoodSt) : Prop :=
  ∀ (K : Finset ℕ) (u : ℕ → GoodSt) (N : ℕ), ∃ c, N < c ∧ (∀ a ∈ K, a < c) ∧ ∀ a ∈ K, P a c = u a

/-- Indivisibility: one class of a finite partition of the rows is again rich. -/
theorem Rich.partition {P : ℕ → ℕ → GoodSt} (hP : Rich P) {κ : Type} [Finite κ] (χ : ℕ → κ) :
    ∃ k, ∀ (K : Finset ℕ), (∀ a ∈ K, χ a = k) → ∀ (u : ℕ → GoodSt) (N : ℕ),
      ∃ c, N < c ∧ χ c = k ∧ (∀ a ∈ K, a < c) ∧ ∀ a ∈ K, P a c = u a := by
  classical
  by_contra hcon
  push Not at hcon
  choose K hK u N hN using hcon
  have := Fintype.ofFinite κ
  obtain ⟨c, h1, h2, h3⟩ := hP (Finset.univ.biUnion K) (fun a => u (χ a) a) (Finset.univ.sup N)
  obtain ⟨a, ha, h4⟩ := hN (χ c) c ((Finset.le_sup (Finset.mem_univ _)).trans_lt h1) rfl
    (fun a ha => h2 a (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ha⟩))
  apply h4
  rw [h3 a (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ha⟩), hK _ a ha]

/-- Another good colouring. -/
def solQ' (q : LocCell) : Color := ((solQ q).1, !(solQ q).2)

theorem solQ'_good : Good solQ' := by
  constructor
  · unfold Balanced; decide +kernel
  · decide +kernel

theorem solQ_good : Good solQ := ⟨solQ_balanced, solQ_Rsq⟩

/-- In the part of the run where the rows of the class `k` are only twisted finitely often in every
block, they move in parallel. -/
theorem parallel (e : ℕ ≃ L) (σ : Ordinal.{0} → BasicTwist L) (f : Config L) (n : ℕ)
    (hleg : ∀ a c, a ≠ c → ∀ i ≤ n, ∀ q, res (e a) (e c) (blk σ f i 0) q ≠ none)
    (C : ℕ → Prop) (i : ℕ) (hin : i ≤ n)
    (hC : ∀ i' < i, ∀ a, C a → ∀ x s, ¬ Unl (btw σ i') x (.lay s (e a))) :
    ∃ E : Type, Finite E ∧ ∀ K : Finset ℕ, (∀ a ∈ K, C a) →
      ∃ (N : ℕ) (ρ : ℕ → E → Equiv.Perm LocCell), (∀ a η q, ori (ρ a η q) = ori q) ∧
        ∀ c, N < c → (∀ a ∈ K, a < c) → ∃ η, ∀ a ∈ K,
          res (e a) (e c) (blk σ f i 0) = res (e a) (e c) (blk σ f 0 0) ∘ ρ a η := by
  classical
  induction i with
  | zero =>
    exact ⟨Unit, inferInstance, fun K _ => ⟨0, fun _ _ => 1, fun _ _ _ => rfl,
      fun c _ _ => ⟨(), fun a _ => rfl⟩⟩⟩
  | succ i ih =>
    obtain ⟨E, hE, hK⟩ := ih (by omega) (fun i' hi' => hC i' (by omega))
    refine ⟨E × {h : Equiv.Perm LocCell // ∀ q, ori (h q) = ori q}, inferInstance, fun K hKC => ?_⟩
    obtain ⟨N, ρ, hρ, hN⟩ := hK K hKC
    obtain ⟨T, hT⟩ := late (btw σ i) (K.biUnion fun a => {.lay true (e a), .lay false (e a)})
    have hT' : ∀ a ∈ K, ∀ t, T ≤ t → ∀ s, (btw σ i t).layer ≠ .lay s (e a) := by
      intro a ha t ht s hs
      have h1 := hT t ht (by
        rw [hs]
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨a, ha, by cases s <;> simp⟩)
      rw [hs] at h1
      exact hC i (by omega) a (hKC a ha) _ _ h1.1
    obtain ⟨N', hN'⟩ := untouched e (btw σ i) T
    let c₀ := N' + 1
    refine ⟨max N N', fun a η => ρ a η.1 * (acc (btw σ i) (e a) (e c₀) T * η.2.1), ?_, ?_⟩
    · intro a η q
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hρ, acc_ori, η.2.2]
    · intro c hc hac
      obtain ⟨η, hη⟩ := hN c ((le_max_left _ _).trans_lt hc) hac
      have st : ∀ a, ∃ t₀, a ∈ K → ∀ t, t₀ ≤ t → res (e a) (e c) (blk σ f i t)
          = res (e a) (e c) (blk σ f (i + 1) 0) := by
        intro a
        by_cases ha : a ∈ K
        · obtain ⟨t₀, h⟩ := stab σ f i (e a) (e c) (hleg a c (hac a ha).ne (i + 1) hin)
          exact ⟨t₀, fun _ => h⟩
        · exact ⟨0, fun h => absurd h ha⟩
      choose t₀ ht₀ using st
      let t₁ := max T (K.sup t₀)
      have hpar : ∃ h : {h : Equiv.Perm LocCell // ∀ q, ori (h q) = ori q}, ∀ a ∈ K,
          acc (btw σ i) (e a) (e c) t₁ = acc (btw σ i) (e a) (e c) T * h.1 := by
        rcases K.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
        · exact ⟨⟨1, fun _ => rfl⟩, by simp⟩
        · refine ⟨⟨(acc (btw σ i) (e a₀) (e c) T)⁻¹ * acc (btw σ i) (e a₀) (e c) t₁, ?_⟩, ?_⟩
          · intro q
            rw [Equiv.Perm.mul_apply]
            conv_rhs => rw [← acc_ori (btw σ i) (e a₀) (e c) t₁ q]
            conv_rhs => rw [← perm_inv_self (acc (btw σ i) (e a₀) (e c) T)
              (acc (btw σ i) (e a₀) (e c) t₁ q)]
            rw [acc_ori]
          · intro a ha
            show acc (btw σ i) (e a) (e c) t₁ = acc (btw σ i) (e a) (e c) T *
              ((acc (btw σ i) (e a₀) (e c) T)⁻¹ * acc (btw σ i) (e a₀) (e c) t₁)
            rw [← acc_parallel (btw σ i) (e a) (e a₀) (e c) T t₁ (le_max_left _ _) (hT' a ha)
              (hT' a₀ ha₀)]
            simp
      obtain ⟨h, hh⟩ := hpar
      refine ⟨(η, h), fun a ha => ?_⟩
      have hne : e a ≠ e c := fun h => (hac a ha).ne (e.injective h)
      rw [← ht₀ a ha t₁ ((Finset.le_sup (f := t₀) ha).trans (le_max_right _ _)),
        res_acc σ f i _ _ hne, hη a ha, hh a ha,
        acc_early (btw σ i) (e a) (e c) (e c₀) T (hN' c ((le_max_right _ _).trans_lt hc))
          (hN' c₀ (Nat.lt_succ_self _))]
      rfl

/-- A rich configuration cannot be solved at a stage `ω * n`. -/
theorem no_short (e : ℕ ≃ L) (σ : Ordinal.{0} → BasicTwist L) (f : Config L)
    (P : ℕ → ℕ → GoodSt) (hP : Rich P)
    (hf : ∀ a c, a < c → res (e a) (e c) f = fun q => some ((P a c).1 q)) (n : ℕ)
    (hsol : run σ f (ω * (n : Ordinal)) = solved L) : False := by
  classical
  have hn : blk σ f n 0 = solved L := by unfold blk; simpa using hsol
  have h0 : blk σ f 0 0 = f := by unfold blk; simp [run_zero]
  have hleg : ∀ a c, a ≠ c → ∀ i ≤ n, ∀ q, res (e a) (e c) (blk σ f i 0) q ≠ none := by
    intro a c hac i hi
    refine legal_back σ f _ _ (fun h => hac (e.injective h)) n ?_ i hi
    intro q
    rw [hn, res_solved]
    simp
  -- types of rows
  let χ : ℕ → (Fin n → Color → Prop × Prop) := fun a i t =>
    (Unl (btw σ i) t.1 (.lay t.2 (e a)), UnlO (btw σ i) t.1 (.lay t.2 (e a)))
  obtain ⟨k, hk⟩ := hP.partition χ
  have hinf : ∀ m : ℕ, ∃ K : Finset ℕ, (∀ a ∈ K, χ a = k) ∧ K.card = m := by
    intro m
    have : {a | χ a = k}.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro N
      obtain ⟨c, h1, h2, -⟩ := hk ∅ (by simp) (fun _ => ⟨solQ, solQ_good⟩) N
      exact ⟨c, h2, h1⟩
    obtain ⟨K, h1, h2⟩ := this.exists_subset_card_eq m
    exact ⟨K, fun a ha => h1 ha, h2⟩
  -- the diagonal argument
  have diag : ∀ (E : Type) [Finite E] (K : Finset ℕ), (∀ a ∈ K, χ a = k) → K.card = Nat.card E →
      ∀ (N : ℕ) (R : ℕ → ℕ → E → Prop), (∀ c, N < c → (∀ a ∈ K, a < c) → ∃ η, ∀ a ∈ K, R c a η) →
      ∃ a ∈ K, ∃ η, ∀ s : GoodSt, ∃ c, a < c ∧ N < c ∧ χ c = k ∧ P a c = s ∧ R c a η := by
    intro E _ K hK hcard N R hR
    by_contra hcon
    push Not at hcon
    have := Fintype.ofFinite E
    have hc : Fintype.card K = Fintype.card E := by simp [hcard]
    let κ := Fintype.equivOfCardEq hc
    have h1 : ∀ a : K, ∃ s : GoodSt, ∀ c, a.1 < c → N < c → χ c = k → P a c = s → ¬ R c a (κ a) :=
      fun a => hcon a.1 a.2 (κ a)
    choose u hu using h1
    obtain ⟨c, c1, c2, c3, c4⟩ := hk K hK
      (fun a => if h : a ∈ K then u ⟨a, h⟩ else ⟨solQ, solQ_good⟩) N
    obtain ⟨η, hη⟩ := hR c c1 c3
    have h2 := (κ.symm η).2
    refine hu (κ.symm η) c (c3 _ h2) c1 c2 ?_ ?_
    · rw [c4 _ h2]; simp
    · rw [Equiv.apply_symm_apply]; exact hη _ h2
  have hSk : ∀ a, χ a = k → ∀ (i : ℕ) (hi : i < n) (x : Fin 3) (s : Bool),
      (Unl (btw σ i) x (.lay s (e a)) ↔ (k ⟨i, hi⟩ (x, s)).1) ∧
      (UnlO (btw σ i) x (.lay s (e a)) ↔ (k ⟨i, hi⟩ (x, s)).2) := by
    rintro a rfl i hi x s
    exact ⟨Iff.rfl, Iff.rfl⟩
  by_cases hall : ∃ i, ∃ hi : i < n, ∃ t, (k ⟨i, hi⟩ t).1
  · -- first block in which the rows of the class are twisted infinitely often
    let j := Nat.find hall
    obtain ⟨hj, t₀, ht₀⟩ : ∃ hi : j < n, ∃ t, (k ⟨j, hi⟩ t).1 := Nat.find_spec hall
    have hmin : ∀ i < j, ∀ hi : i < n, ∀ t, ¬ (k ⟨i, hi⟩ t).1 := by
      intro i hi hi' t ht
      exact Nat.find_min hall hi ⟨hi', t, ht⟩
    obtain ⟨E, hE, hpar⟩ := parallel e σ f n hleg (fun a => χ a = k) j hj.le (by
      intro i hi a ha x s hu
      exact hmin i hi (by omega) (x, s) (((hSk a ha i (by omega) x s).1).1 hu))
    obtain ⟨K, hK, hKc⟩ := hinf (Nat.card E)
    obtain ⟨N, ρ, hρ, hN⟩ := hpar K hK
    obtain ⟨T, hT⟩ := late (btw σ j) ((K.biUnion fun a => {.lay true (e a), .lay false (e a)}) ∪
      {.inf true, .inf false})
    obtain ⟨N', hN'⟩ := untouched e (btw σ j) T
    let c₀ := N' + 1
    obtain ⟨a, ha, η, hη⟩ := diag E K hK hKc (max N N')
      (fun c a η => res (e a) (e c) (blk σ f j 0) = res (e a) (e c) (blk σ f 0 0) ∘ ρ a η)
      (fun c hc h => hN c ((le_max_left _ _).trans_lt hc) h)
    let S : Color → Prop := fun t => (k ⟨j, hj⟩ t).1
    let O : Color → Prop := fun t => (k ⟨j, hj⟩ t).2
    let F : Color → Prop := fun t => Unl (btw σ j) t.1 (.inf t.2)
    let G : Color → Prop := fun t => UnlO (btw σ j) t.1 (.inf t.2)
    have hak := hSk a (hK a ha) j hj
    obtain ⟨s, hs, hno⟩ := obstruct S O F G t₀ ht₀
      (fun t ht => ((hak t.1 t.2).1).1 (((hak t.1 t.2).2).2 ht).unl)
      (ρ a η * acc (btw σ j) (e a) (e c₀) T)
      (fun q => by rw [Equiv.Perm.mul_apply, hρ, acc_ori])
    obtain ⟨c, hac, hcN, hck, hPs, hres⟩ := hη ⟨s, hs⟩
    have hne : e a ≠ e c := fun h => hac.ne (e.injective h)
    have hck' := hSk c hck j hj
    have hl := hleg a c hac.ne (j + 1) hj
    obtain ⟨t₁, ht₁⟩ := stab σ f j (e a) (e c) hl
    have kinda : ∀ s, kindOf (e a) (e c) (.lay s (e a)) = some (0, s) := by simp [kindOf]
    have kindc : ∀ s, kindOf (e a) (e c) (.lay s (e c)) = some (1, s) := by
      simp [kindOf, hac.ne']
    have kindi : ∀ s, kindOf (e a) (e c) (.inf s) = some (2, s) := by simp [kindOf]
    have hmem : ∀ t, T ≤ t →
        loc (e a) (e c) (btw σ j t) ∈ Subgroup.closure (gens S O F G) := by
      intro t ht
      have pw : ∀ (kk x : Fin 3) (s : Bool) (p : Fin 3),
          (p ≠ 1 → ltw kk x s ∈ Subgroup.closure (gens S O F G)) →
          ltw kk x s ^ 2 ∈ Subgroup.closure (gens S O F G) →
          ltw kk x s ^ (p.val + 1) ∈ Subgroup.closure (gens S O F G) := by
        intro kk x s p h1 h2
        by_cases hp : p = 1
        · subst hp; exact h2
        · exact Subgroup.pow_mem _ (h1 hp) _
      cases hX : (btw σ j t).layer with
      | mid =>
        have : loc (e a) (e c) (btw σ j t) = 1 := by
          unfold loc locQ; rw [hX]; simp [kindOf]
        rw [this]; exact Subgroup.one_mem _
      | inf b =>
        have hh := hT t ht (by rw [hX]; cases b <;> simp)
        rw [hX] at hh
        have : loc (e a) (e c) (btw σ j t)
            = ltw 2 (btw σ j t).axis b ^ ((btw σ j t).pow.val + 1) := by
          unfold loc locQ; rw [hX, kindi]
        rw [this]
        refine pw _ _ _ _ (fun hp => Subgroup.subset_closure ?_) (Subgroup.subset_closure ?_)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨((btw σ j t).axis, b), hh.2 hp, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨((btw σ j t).axis, b), hh.1, rfl⟩)))
      | lay b l =>
        by_cases hla : l = e a
        · subst hla
          have hh := hT t ht (by
            rw [hX]
            refine Finset.mem_union_left _ ?_
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨a, ha, by cases b <;> simp⟩)
          rw [hX] at hh
          have : loc (e a) (e c) (btw σ j t)
              = ltw 0 (btw σ j t).axis b ^ ((btw σ j t).pow.val + 1) := by
            unfold loc locQ; rw [hX, kinda]
          rw [this]
          refine pw _ _ _ _ (fun hp => Subgroup.subset_closure ?_) (Subgroup.subset_closure ?_)
          · exact Or.inr (Or.inl ⟨((btw σ j t).axis, b), ((hak _ _).2).1 (hh.2 hp), rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨((btw σ j t).axis, b), ((hak _ _).1).1 hh.1, rfl⟩))
        · by_cases hlc : l = e c
          · subst hlc
            have : loc (e a) (e c) (btw σ j t)
                = ltw 1 (btw σ j t).axis b ^ ((btw σ j t).pow.val + 1) := by
              unfold loc locQ; rw [hX, kindc]
            rw [this]
            exact Subgroup.pow_mem _ (Subgroup.subset_closure
              (Or.inl ⟨((btw σ j t).axis, b), rfl⟩)) _
          · have : loc (e a) (e c) (btw σ j t) = 1 := by
              unfold loc locQ; rw [hX]; simp [kindOf, hla, hlc]
            rw [this]; exact Subgroup.one_mem _
    obtain ⟨ν, hν, hν'⟩ := acc_tail (btw σ j) (e a) (e c) T _ hmem (max T t₁) (le_max_left _ _)
    have hfin : res (e a) (e c) (blk σ f (j + 1) 0) = fun q =>
        some (s ((ρ a η * acc (btw σ j) (e a) (e c₀) T) (ν q))) := by
      rw [← ht₁ (max T t₁) (le_max_right _ _), res_acc σ f j _ _ hne, hres, hν', h0, hf a c hac, hPs,
        acc_early (btw σ j) (e a) (e c) (e c₀) T (hN' c ((le_max_right _ _).trans_lt hcN))
          (hN' c₀ (Nat.lt_succ_self _))]
      rfl
    refine hno ν hν ?_
    have li := limit_inv σ f j (e a) (e c) hne hl
    rw [hfin] at li
    constructor
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 0 t.2 (kinda t.2)).1 (((hak t.1 t.2).1).2 ht) q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 1 t.2 (kindc t.2)).1 (((hck' t.1 t.2).1).2 ht) q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 0 t.2 (kinda t.2)).2 (((hak t.1 t.2).2).2 ht) q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 1 t.2 (kindc t.2)).2 (((hck' t.1 t.2).2).2 ht) q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 2 t.2 (kindi t.2)).1 ht q)
    · intro t ht q
      exact Option.some.inj ((li t.1 _ 2 t.2 (kindi t.2)).2 ht q)
  · obtain ⟨E, hE, hpar⟩ := parallel e σ f n hleg (fun a => χ a = k) n le_rfl (by
      intro i hi a ha x s hu
      exact hall ⟨i, hi, (x, s), ((hSk a ha i hi x s).1).1 hu⟩)
    obtain ⟨K, hK, hKc⟩ := hinf (Nat.card E)
    obtain ⟨N, ρ, hρ, hN⟩ := hpar K hK
    obtain ⟨a, ha, η, hη⟩ := diag E K hK hKc N
      (fun c a η => res (e a) (e c) (blk σ f n 0) = res (e a) (e c) (blk σ f 0 0) ∘ ρ a η) hN
    have key : ∀ s : GoodSt, ∀ q, solQ q = s.1 (ρ a η q) := by
      intro s q
      obtain ⟨c, hac, _, _, hPs, hres⟩ := hη s
      rw [hn, res_solved, h0, hf a c hac, hPs] at hres
      exact Option.some.inj (congrFun hres q)
    have q₀ : LocCell := ⟨((0, true), (1, true), (2, true)), by decide⟩
    have k1 := key ⟨solQ, solQ_good⟩ q₀
    have k2 := key ⟨solQ', solQ'_good⟩ q₀
    rw [k1] at k2
    simp only [solQ'] at k2
    have := congrArg Prod.snd k2
    simp at this

/-- Continuing with twists of a face keeps the cube solved. -/
theorem solved_face (x : Fin 3) (s : Bool) (p : Fin 3) :
    (BasicTwist.mk x (.inf s) p : BasicTwist L).act (solved L) = solved L := by
  have h1 : ∀ c : Cell L, solved L (quarterTwist x (.inf s) c) = solved L c := by
    intro c
    by_cases h : c.1 x = .inf s
    · have h2 : (quarterTwist x (.inf s) c).1 = rotate x c.1 := by simp [quarterTwist, h]
      have hu := c.2
      obtain ⟨j, hj, hj'⟩ := hu
      have hx : x = j := hj' x (by show (c.1 x).IsInf; rw [h]; trivial)
      subst hx
      have hn : ∀ y, y ≠ x → ∀ b, c.1 y ≠ .inf b := fun y hy b hb =>
        hy (hj' y (by show (c.1 y).IsInf; rw [hb]; trivial))
      have f1 : ∀ v : Fin 3 → Coord L, v x = .inf s → (∀ y, y ≠ x → ∀ b, v y ≠ .inf b) →
          faceOf v = (x, s) := by
        intro v hv hv'
        unfold faceOf
        fin_cases x
        · simp only [Fin.zero_eta] at hv; simp [hv]
        · have := hv' 0 (by decide)
          simp only [Fin.mk_one] at hv
          rcases h0 : v 0 with b | _ | ⟨b, l⟩
          · exact absurd h0 (this b)
          · simp [hv]
          · simp [hv]
        · have a0 := hv' 0 (by decide)
          have a1 := hv' 1 (by decide)
          simp only [Fin.reduceFinMk] at hv
          rcases h0 : v 0 with b | _ | ⟨b, l⟩
          · exact absurd h0 (a0 b)
          all_goals
            rcases h1 : v 1 with b' | _ | ⟨b', l'⟩
            · exact absurd h1 (a1 b')
            · simp [hv]
            · simp [hv]
      simp only [solved, h2]
      rw [f1 c.1 h hn, f1 (rotate x c.1) (by rw [rotate_same, h])]
      intro y hy b hb
      have hu2 := rotate_isInf x c.1 c.2
      obtain ⟨z, hz, hz'⟩ := hu2
      have e1 := hz' y (by show (rotate x c.1 y).IsInf; rw [hb]; trivial)
      have e2 := hz' x (by show (rotate x c.1 x).IsInf; rw [rotate_same, h]; trivial)
      exact hy (e1.trans e2.symm)
    · have h2 : quarterTwist x (.inf s) c = c := by simp [quarterTwist, h]
      rw [h2]
  have h3 : ∀ (n : ℕ) (c : Cell L), solved L ((quarterTwist x (.inf s) ^ n) c) = solved L c := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [pow_succ, Equiv.Perm.mul_apply, ih, h1]
  funext c
  unfold BasicTwist.act BasicTwist.perm
  rw [← h3 (p.val + 1), Equiv.apply_symm_apply]

theorem lower_bound (e : ℕ ≃ L) (f : Config L) (P : ℕ → ℕ → GoodSt) (hP : Rich P)
    (hf : ∀ a c, a < c → res (e a) (e c) f = fun q => some ((P a c).1 q))
    (θ : Ordinal.{0}) (h : SolvableIn f θ) : ω ^ 2 ≤ θ := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨i, t, rfl⟩ := lt_omega_sq hlt
  let τ : Ordinal.{0} → BasicTwist L := fun η =>
    if η < ω * (i : Ordinal) + t then σ η else ⟨0, .inf true, 0⟩
  have h1 : ∀ η, ω * (i : Ordinal.{0}) + t ≤ η → run τ f η = solved L := by
    intro η
    induction η using Ordinal.limitRecOn with
    | zero =>
      intro h
      have h0 : ω * (i : Ordinal.{0}) + t = 0 := le_antisymm h zero_le
      rw [← hσ, h0, run_zero, run_zero]
    | add_one o ih =>
      intro h
      rcases h.eq_or_lt with h | h
      · rw [← h, ← hσ]
        exact run_congr _ _ _ _ fun η hη => by simp [τ, hη]
      · have ho : ω * (i : Ordinal.{0}) + t ≤ o := Order.lt_add_one_iff.1 h
        rw [run_succ, ih ho]
        have : τ o = ⟨0, .inf true, 0⟩ := by simp [τ, not_lt.2 ho]
        rw [this, solved_face]
    | limit o ho ih =>
      intro h
      rcases h.eq_or_lt with h | h
      · rw [← h, ← hσ]
        exact run_congr _ _ _ _ fun η hη => by simp [τ, hη]
      · funext c
        exact (run_limit τ f o ho c _).2 ⟨_, h, fun η hη hb => by rw [ih η hη hb]; rfl⟩
  exact no_short e τ f P hP hf (i + 1) (h1 _ (block_lt i t).le)

end Lower

end Swarm
