import FormalConjectures.Books.OpenProblemsInTopologyII.Chapter20

/-!
Conditional analysis of `problem_419` at `κ = ℵ_ω`.  This file does NOT settle `problem_419`.
It shows that a splendid space of size at least `ℵ_ω` refutes the formal statement, because
no good space has size exactly `ℵ_ω` while cofinal Kurepa families restrict to subsets.
-/

namespace Swarm

open Set Filter Topology
open scoped Cardinal Ordinal
open OpenProblemsInTopologyII.Chapter20

/-- The right-hand side of `problem_419`. -/
def CofinalKurepa (κ : Cardinal.{0}) : Prop :=
  ∃ (Y : Type) (F : Set (Set Y)), #Y = κ ∧ (∀ s ∈ F, s.Countable) ∧
    ∀ a : Set Y, a.Countable →
      (∃ s ∈ F, a ⊆ s) ∧ ((fun s ↦ a ∩ s) '' F).Countable

theorem not_good_aleph_omega (X : Type) [TopologicalSpace X] (hX : Good X) : #X ≠ ℵ_ ω := by
  intro hcard
  obtain ⟨-, hcc, hloc⟩ := hX
  choose V hVo hxV hVc using hloc
  have hsum : ℵ_ ω ≤ Cardinal.sum (fun n : ℕ ↦ ℵ_ (n : Ordinal.{0})) := by
    rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
    refine ciSup_le' fun o ↦ ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 o.2
    rw [hn]
    exact Cardinal.le_sum (fun n : ℕ ↦ ℵ_ (n : Ordinal.{0})) n
  have hne : Nonempty X := by
    rw [← Cardinal.mk_ne_zero_iff, hcard]
    exact (Cardinal.aleph_pos _).ne'
  obtain ⟨g, hg⟩ : ∃ g : (Σ n : ℕ, (ℵ_ (n : Ordinal.{0})).out) → X, Function.Surjective g := by
    have h : #X ≤ #(Σ n : ℕ, (ℵ_ (n : Ordinal.{0})).out) := by
      rw [hcard, Cardinal.mk_sigma]
      simpa using hsum
    obtain ⟨f⟩ := h
    exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
  let W : ℕ → Set X := fun m ↦ ⋃ a : (ℵ_ (m : Ordinal.{0})).out, V (g ⟨m, a⟩)
  have hW : ∀ m, #(W m) ≤ ℵ_ (m : Ordinal.{0}) := by
    intro m
    refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
    refine (Cardinal.sum_le_sum _ (fun _ ↦ ℵ₀) fun a ↦ (hVc _).le_aleph0).trans ?_
    simp [Cardinal.aleph0_le_aleph]
  have hx : ∀ n : ℕ, ∃ x : X, ∀ m ≤ n, x ∉ W m := by
    intro n
    by_contra hcon
    push Not at hcon
    have hcov : (⋃ m : Fin (n + 1), W m) = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨m, hm, hxm⟩ := hcon x
      exact mem_iUnion.2 ⟨⟨m, by omega⟩, hxm⟩
    have h1 : #X ≤ ℵ_ (n : Ordinal.{0}) := by
      rw [← Cardinal.mk_univ, ← hcov]
      refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
      refine (Cardinal.sum_le_sum (fun m : Fin (n + 1) ↦ #(W m)) (fun _ ↦ ℵ_ (n : Ordinal.{0}))
        fun m ↦ (hW m).trans ?_).trans ?_
      · exact Cardinal.aleph_le_aleph.2 (by exact_mod_cast Nat.lt_succ_iff.1 m.2)
      · rw [Cardinal.sum_const']
        exact (mul_le_mul' ((Cardinal.mk_le_aleph0).trans
          (Cardinal.aleph0_le_aleph (n : Ordinal.{0}))) le_rfl).trans
          (Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)).le
    rw [hcard, Cardinal.aleph_le_aleph] at h1
    exact absurd h1 (not_le.2 (Ordinal.natCast_lt_omega0 n))
  choose x hx using hx
  obtain ⟨p, -, hp⟩ := isCountablyCompact_iff_seq_clusterPt.1 hcc.isCountablyCompact_univ x
    (Eventually.of_forall fun _ ↦ mem_univ _)
  obtain ⟨⟨m, a⟩, rfl⟩ := hg p
  have hfr := hp.frequently ((hVo _).mem_nhds (hxV (g ⟨m, a⟩)))
  obtain ⟨n, hmem, hn⟩ := (hfr.and_eventually (eventually_ge_atTop m)).exists
  exact hx n m hn (mem_iUnion.2 ⟨a, hmem⟩)

theorem compact_of_countable_closed {X : Type} [TopologicalSpace X] [hcc : CountablyCompactSpace X]
    {s : Set X} (hs : s.Countable) (hc : IsClosed s) : IsCompact s := by
  have hs' : IsCountablyCompact s := hcc.isCountablyCompact_univ.of_isClosed_subset hc (subset_univ _)
  refine isCompact_of_finite_subcover fun {ι} U hU hsU ↦ ?_
  have : ∀ x : s, ∃ i, (x : X) ∈ U i := fun x ↦ mem_iUnion.1 (hsU x.2)
  choose i hi using this
  have : Countable s := hs
  obtain ⟨t, ht⟩ := hs'.elim_finite_subcover (U := fun x : s ↦ U (i x)) (fun x ↦ hU _)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hi _⟩)
  classical
  refine ⟨t.image i, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact mem_iUnion₂.2 ⟨i y, Finset.mem_image_of_mem _ hy, hxy⟩

theorem exists_compact_open {X : Type} [TopologicalSpace X] (hX : Splendid X) (x : X)
    {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ K : Set X, IsOpen K ∧ IsCompact K ∧ K.Countable ∧ x ∈ K ∧ K ⊆ O := by
  obtain ⟨⟨h3, hcc, hloc⟩, hcl⟩ := hX
  have hwl : WeaklyLocallyCompactSpace X := ⟨fun y ↦ by
    obtain ⟨U, hU, hy, hUc⟩ := hloc y
    exact ⟨closure U, compact_of_countable_closed (hcl U hUc) isClosed_closure,
      mem_of_superset (hU.mem_nhds hy) subset_closure⟩⟩
  obtain ⟨U, hU, hxU, hUc⟩ := hloc x
  have hVo := hU.inter hO
  obtain ⟨f, hf1, hf0, -, hf⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) hVo.isClosed_compl
    (by simpa using ⟨hxU, hxO⟩)
  have hr : (range f).Countable := by
    refine ((hUc.image f).union (countable_singleton 0)).mono ?_
    rintro _ ⟨y, rfl⟩
    by_cases hy : y ∈ U ∩ O
    · exact Or.inl ⟨y, hy.1, rfl⟩
    · exact Or.inr (hf0 hy)
  obtain ⟨r, ⟨hr0, hr1⟩, hrf⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, r ∉ range f := by
    by_contra hcon
    push Not at hcon
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (by norm_num)) (hr.mono hcon)
  have hsub : {y | r < f y} ⊆ U ∩ O := by
    intro y hy
    by_contra hyn
    have : f y = 0 := hf0 hyn
    change r < f y at hy
    rw [this] at hy
    linarith
  have heq : {y | r < f y} = {y | r ≤ f y} := by
    ext y
    exact ⟨fun h ↦ le_of_lt (show r < f y from h), fun h ↦ lt_of_le_of_ne h fun h' ↦ hrf ⟨y, h'.symm⟩⟩
  have hKc : {y | r < f y}.Countable := hUc.mono (hsub.trans inter_subset_left)
  refine ⟨{y | r < f y}, isOpen_lt continuous_const f.continuous,
    compact_of_countable_closed hKc ?_, hKc, ?_, hsub.trans inter_subset_right⟩
  · rw [heq]
    exact isClosed_le continuous_const f.continuous
  · have : f x = 1 := hf1 rfl
    simpa [this] using hr1

theorem Splendid.kurepa {X : Type} [TopologicalSpace X] (hX : Splendid X) :
    CofinalKurepa #X := by
  have h3 : T3Space X := hX.1.1
  have hcc : CountablyCompactSpace X := hX.1.2.1
  refine ⟨X, {s | IsOpen s ∧ IsCompact s ∧ s.Countable}, rfl, fun s h ↦ h.2.2, fun a ha ↦ ?_⟩
  obtain ⟨K, hK, haK⟩ : ∃ K, (IsOpen K ∧ IsCompact K ∧ K.Countable) ∧ a ⊆ K := by
    have hac := compact_of_countable_closed (hX.2 a ha) isClosed_closure
    choose k hko hkc hkn hxk _ using fun x : X ↦ exists_compact_open hX x isOpen_univ (mem_univ x)
    obtain ⟨t, ht⟩ := hac.elim_finite_subcover k hko (fun x _ ↦ mem_iUnion.2 ⟨x, hxk x⟩)
    exact ⟨⋃ i ∈ t, k i, ⟨isOpen_biUnion fun i _ ↦ hko i, t.isCompact_biUnion fun i _ ↦ hkc i,
      t.countable_toSet.biUnion fun i _ ↦ hkn i⟩, subset_closure.trans ht⟩
  refine ⟨⟨K, hK, haK⟩, ?_⟩
  obtain ⟨hKo, hKc, hKn⟩ := hK
  have : Countable K := hKn
  have hsep : ∀ x y : K, ∃ C : Set X, IsOpen C ∧ IsClosed C ∧ (x : X) ∈ C ∧ (x ≠ y → (y : X) ∉ C) := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨univ, isOpen_univ, isClosed_univ, mem_univ _, fun h ↦ absurd hxy h⟩
    · obtain ⟨C, h1, h2, -, h4, h5⟩ := exists_compact_open hX (x : X)
        (isOpen_compl_singleton (x := (y : X))) (fun h ↦ hxy (Subtype.ext h))
      exact ⟨C, h1, h2.isClosed, h4, fun _ h ↦ h5 h rfl⟩
  choose C hCo hCc hxC hyC using hsep
  let B : K × Finset K → Set X := fun p ↦ K ∩ ⋂ y ∈ p.2, C p.1 y
  have hB : ∀ s : Set X, IsOpen s → IsCompact s →
      ∃ T : Finset (K × Finset K), K ∩ s = ⋃ p ∈ T, B p := by
    intro s hso hsc
    have hbase : ∀ x : K, (x : X) ∈ s → ∃ t : Finset K, B (x, t) ⊆ s := by
      intro x hxs
      obtain ⟨t, ht⟩ := (hKc.diff hso).elim_finite_subcover (fun y : K ↦ (C x y)ᶜ)
        (fun y ↦ (hCc x y).isOpen_compl) (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy.1⟩,
          hyC x ⟨y, hy.1⟩ (fun h ↦ hy.2 (by simpa [h] using hxs))⟩)
      refine ⟨t, fun z hz ↦ ?_⟩
      by_contra hzs
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht ⟨hz.1, hzs⟩)
      exact hzy (mem_iInter₂.1 hz.2 y hy)
    choose! t ht using hbase
    have hBo : ∀ p, IsOpen (B p) := fun p ↦
      hKo.inter (isOpen_biInter_finset fun y _ ↦ hCo p.1 y)
    have hmem : ∀ x : K, ∀ u, (x : X) ∈ B (x, u) := fun x u ↦
      ⟨x.2, mem_iInter₂.2 fun y _ ↦ hxC x y⟩
    obtain ⟨T, hT⟩ := (hKc.inter hsc).elim_finite_subcover
      (fun x : {x : K // (x : X) ∈ s} ↦ B (x.1, t x.1)) (fun x ↦ hBo _)
      (fun x hx ↦ mem_iUnion.2 ⟨⟨⟨x, hx.1⟩, hx.2⟩, hmem _ _⟩)
    classical
    refine ⟨T.image fun x ↦ (x.1, t x.1), Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hT hz)
      exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hx, hzx⟩
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨hzp.1, ht x.1 x.2 hzp⟩
  refine (countable_range fun T : Finset (K × Finset K) ↦ a ∩ ⋃ p ∈ T, B p).mono ?_
  rintro _ ⟨s, ⟨hso, hsc, -⟩, rfl⟩
  obtain ⟨T, hT⟩ := hB s hso hsc
  refine ⟨T, ?_⟩
  simp only [← hT]
  rw [← inter_assoc, inter_eq_self_of_subset_left haK]

/-- Cofinal Kurepa families pass to smaller underlying sets. -/
theorem CofinalKurepa.mono {κ μ : Cardinal.{0}} (h : CofinalKurepa κ) (hμ : μ ≤ κ) :
    CofinalKurepa μ := by
  obtain ⟨Y, F, rfl, hF, hK⟩ := h
  rw [← Cardinal.mk_out μ] at hμ
  obtain ⟨i⟩ := hμ
  refine ⟨μ.out, (fun s ↦ i ⁻¹' s) '' F, Cardinal.mk_out μ, ?_, fun a ha ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (hF s hs).preimage i.injective
  · obtain ⟨s, hs, has⟩ := (hK (i '' a) (ha.image i)).1
    exact ⟨_, ⟨s, hs, rfl⟩, image_subset_iff.1 has⟩
  · refine ((hK (i '' a) (ha.image i)).2.image fun s ↦ i ⁻¹' s).mono ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨i '' a ∩ s, ⟨s, hs, rfl⟩, ?_⟩
    simp [preimage_inter, preimage_image_eq _ i.injective]

/-- The left-to-right implication of `problem_419` holds for every `κ`. -/
theorem problem_419_forward (κ : Cardinal.{0})
    (h : ∃ (X : Type) (_ : TopologicalSpace X), Splendid X ∧ #X = κ) : CofinalKurepa κ := by
  obtain ⟨X, _, hX, rfl⟩ := h
  exact Splendid.kurepa hX

/-- `problem_419` implies that there is no cofinal Kurepa family on a set of size `ℵ_ω`. -/
theorem no_kurepa_of_419 (h : type_of% @problem_419) : ¬ CofinalKurepa (ℵ_ ω) := by
  intro hK
  obtain ⟨X, _, hX, hc⟩ := (h (ℵ_ ω) (Cardinal.aleph0_le_aleph _)).2 hK
  exact not_good_aleph_omega X hX.1 hc

/-- A splendid space of size at least `ℵ_ω` refutes `problem_419`. -/
theorem not_419_of_large_splendid
    (h : ∃ (X : Type) (_ : TopologicalSpace X), Splendid X ∧ ℵ_ ω ≤ #X) :
    ¬ (type_of% @problem_419) := by
  obtain ⟨X, _, hX, hc⟩ := h
  exact fun h ↦ no_kurepa_of_419 h ((Splendid.kurepa hX).mono hc)

/-- Given splendid spaces of every size `ℵ_n`, the formal statement says exactly that there is no
cofinal Kurepa family on a set of size `ℵ_ω`. -/
theorem problem_419_iff
    (hn : ∀ n : ℕ, ∃ (X : Type) (_ : TopologicalSpace X), Splendid X ∧ #X = ℵ_ (n : Ordinal.{0})) :
    (type_of% @problem_419) ↔ ¬ CofinalKurepa (ℵ_ ω) := by
  refine ⟨no_kurepa_of_419, fun h κ hκ ↦ ⟨problem_419_forward κ, fun hK ↦ ?_⟩⟩
  have hlt : κ < ℵ_ ω := lt_of_not_ge fun hle ↦ h (CofinalKurepa.mono hK hle)
  obtain ⟨o, rfl⟩ := Cardinal.mem_range_aleph_iff.2 hκ
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (Cardinal.aleph_lt_aleph.1 hlt)
  exact hn n

#print axioms problem_419_iff
#print axioms not_419_of_large_splendid

end Swarm
