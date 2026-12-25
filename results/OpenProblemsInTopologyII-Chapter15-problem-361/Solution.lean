import FormalConjectures.Books.OpenProblemsInTopologyII.Chapter15

/-!
# `C_k(X)` has weak approximation by points for every Polish space `X`

Let `A ⊆ C_k(X)` be nonclosed. We show that some `B ⊆ A` has exactly one closure point outside `A`.

Suppose not, and fix `f ∈ closure A \ A`. Call `F ⊆ A` *small* if `closure F ⊆ A`.

* `combine`: if `l m` are filters and `F m` are small sets that meet every member of `l m`, then a
  single small set `G` meets every member of `l (φ m)` for all `m`, for some strictly increasing
  `φ`. One shrinks the sets `F m` so that they converge to a single point of a metrizable
  compactification of a weaker topology. Then `G = ⋃ m, F (φ m)` has at most one closure point
  outside `A`, hence none.
* `exists_good`: for every `ε > 0` there is a small set `F` such that for every compact `K` some
  `g ∈ F` is `ε`-close to `f` on `K`. Otherwise `combine` produces closed sets
  `W 0 ⊇ W 1 ⊇ ...` such that `W (n + 1)` is covered by finitely many balls of radius `1 / (n + 1)`
  and no small set works for the compact subsets of `W n`. Now `K = ⋂ n, W n` is compact, some
  `a ∈ A` is `ε`-close to `f` on `K`, hence on some `W n`, so `{a}` works for `W n`.
* A last use of `combine` with `ε = 1 / (k + 1)` gives a small set `G` with `f ∈ closure G ⊆ A`.
-/

namespace Swarm

open Topology Filter Set TopologicalSpace

/-- Combination lemma. -/
theorem combine {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z] [CompactSpace Z]
    [MetrizableSpace Z] (j : E → Z) (hj : Continuous j) (hinj : Function.Injective j) (A : Set E)
    (H : ∀ B ⊆ A, ∀ g, closure B \ A ≠ {g})
    (l : ℕ → Filter E) (F : ℕ → Set E) (hF : ∀ m, closure (F m) ⊆ A)
    (hl : ∀ m, (l m ⊓ 𝓟 (F m)).NeBot) :
    ∃ G : Set E, closure G ⊆ A ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, (l (φ m) ⊓ 𝓟 G).NeBot := by
  letI : MetricSpace Z := metrizableSpaceMetric Z
  have hu : ∀ m, ∃ u : Ultrafilter E, (u : Filter E) ≤ l m ⊓ 𝓟 (F m) := fun m =>
    haveI := hl m
    Ultrafilter.exists_le (l m ⊓ 𝓟 (F m))
  choose u hu using hu
  have hul : ∀ m, (u m : Filter E) ≤ l m := fun m => (hu m).trans inf_le_left
  have huF : ∀ m, F m ∈ (u m : Filter E) := fun m =>
    le_principal_iff.1 ((hu m).trans inf_le_right)
  have hz : ∀ m, ∃ z : Z, Tendsto j (u m : Filter E) (𝓝 z) := by
    intro m
    obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds ((u m).map j) (by simp)
    exact ⟨z, hz⟩
  choose z hz using hz
  obtain ⟨g, φ, hφ, hg⟩ := CompactSpace.tendsto_subseq z
  let P : ℕ → Set E := fun m => F (φ m) ∩ j ⁻¹' Metric.ball (z (φ m)) (1 / ((m : ℝ) + 1))
  have hP : ∀ m, P m ∈ (u (φ m) : Filter E) := by
    intro m
    refine inter_mem (huF _) ?_
    exact tendsto_def.1 (hz (φ m)) _ (Metric.ball_mem_nhds _ (by positivity))
  have hGA : (⋃ m, P m) ⊆ A := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact hF _ (subset_closure (inter_subset_left hm))
  have key : ∀ y ∈ closure (⋃ m, P m), y ∉ A → j y = g := by
    intro y hy hyA
    obtain ⟨v, hvG, hvy⟩ := mem_closure_iff_ultrafilter.1 hy
    have hno : ∀ m, P m ∉ v := by
      intro m hm
      refine hyA (hF (φ m) (mem_closure_iff_ultrafilter.2 ⟨v, ?_, hvy⟩))
      exact Ultrafilter.mem_coe.1 (mem_of_superset (Ultrafilter.mem_coe.2 hm) inter_subset_left)
    have h1 : Tendsto j (v : Filter E) (𝓝 (j y)) := (hj.tendsto y).mono_left hvy
    have h2 : Tendsto j (v : Filter E) (𝓝 g) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have e1 : ∀ᶠ m in atTop, dist (z (φ m)) g < ε / 2 :=
        (Metric.tendsto_nhds.1 hg) (ε / 2) (by positivity)
      have e2 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < ε / 2 :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
      obtain ⟨m0, hm0⟩ := eventually_atTop.1 (e1.and e2)
      have hfin : (⋂ m ∈ Finset.range m0, (P m)ᶜ) ∈ (v : Filter E) :=
        (biInter_finset_mem _).2 fun m _ =>
          Ultrafilter.mem_coe.2 (Ultrafilter.compl_mem_iff_notMem.2 (hno m))
      filter_upwards [Ultrafilter.mem_coe.2 hvG, hfin] with x hxG hxfin
      obtain ⟨m, hm⟩ := mem_iUnion.1 hxG
      have hmm0 : m0 ≤ m := by
        by_contra hlt
        have hlt' : m < m0 := not_le.1 hlt
        exact (mem_iInter₂.1 hxfin m (Finset.mem_range.2 hlt')) hm
      have h3 : dist (j x) (z (φ m)) < 1 / ((m : ℝ) + 1) := Metric.mem_ball.1 (mem_preimage.1 hm.2)
      have h4 := hm0 m hmm0
      calc dist (j x) g ≤ dist (j x) (z (φ m)) + dist (z (φ m)) g := dist_triangle _ _ _
        _ < ε := by linarith [h4.1, h4.2]
    exact tendsto_nhds_unique h1 h2
  refine ⟨⋃ m, P m, ?_, φ, hφ, fun m => ?_⟩
  · intro y hy
    by_contra hyA
    refine H _ hGA y (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · exact mem_singleton_iff.2 (hinj ((key x hx.1 hx.2).trans (key y hy hyA).symm))
    · rw [mem_singleton_iff.1 hx]
      exact ⟨hy, hyA⟩
  · exact (u (φ m)).neBot.mono
      (le_inf (hul _) (le_principal_iff.2 (mem_of_superset (hP m) (subset_iUnion P m))))

/-- The functions that are `ε`-close to `f` on `K`. -/
def nb {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (ε : ℝ) (K : Set X) : Set C(X, ℝ) :=
  {g | ∀ x ∈ K, dist (g x) (f x) < ε}

theorem mem_nb {X : Type*} [TopologicalSpace X] {f : C(X, ℝ)} {ε : ℝ} {K : Set X} {g : C(X, ℝ)} :
    g ∈ nb f ε K ↔ ∀ x ∈ K, dist (g x) (f x) < ε := Iff.rfl

/-- The filter generated by the sets `nb f ε K` for compact `K ⊆ W`. -/
def lf {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (ε : ℝ) (W : Set X) : Filter C(X, ℝ) :=
  ⨅ K : {K : Set X // IsCompact K ∧ K ⊆ W}, 𝓟 (nb f ε K.1)

theorem lf_neBot_iff {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) (ε : ℝ) (W : Set X)
    (F : Set C(X, ℝ)) :
    (lf f ε W ⊓ 𝓟 F).NeBot ↔
      ∀ K, IsCompact K → K ⊆ W → ∃ g ∈ F, ∀ x ∈ K, dist (g x) (f x) < ε := by
  have hdir : Directed (· ≥ ·)
      (fun K : {K : Set X // IsCompact K ∧ K ⊆ W} => nb f ε K.1) := by
    rintro ⟨K, hK, hKW⟩ ⟨L, hL, hLW⟩
    refine ⟨⟨K ∪ L, hK.union hL, union_subset hKW hLW⟩, ?_, ?_⟩
    · intro g hg
      exact mem_nb.2 fun x hx => mem_nb.1 hg x (Or.inl hx)
    · intro g hg
      exact mem_nb.2 fun x hx => mem_nb.1 hg x (Or.inr hx)
  haveI : Nonempty {K : Set X // IsCompact K ∧ K ⊆ W} := ⟨⟨∅, isCompact_empty, empty_subset _⟩⟩
  have hb : (lf f ε W).HasBasis (fun _ => True)
      (fun K : {K : Set X // IsCompact K ∧ K ⊆ W} => nb f ε K.1) := hasBasis_iInf_principal hdir
  rw [hb.inf_principal_neBot_iff]
  constructor
  · intro h K hK hKW
    obtain ⟨g, hg, hgF⟩ := @h ⟨K, hK, hKW⟩ trivial
    exact ⟨g, hgF, mem_nb.1 hg⟩
  · rintro h ⟨K, hK, hKW⟩ -
    obtain ⟨g, hgF, hg⟩ := h K hK hKW
    exact ⟨g, mem_nb.2 hg, hgF⟩

theorem nhds_basis_ck {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) :
    (𝓝 f).HasBasis (fun p : Set X × ℝ => IsCompact p.1 ∧ 0 < p.2) (fun p => nb f p.2 p.1) := by
  have h := nhds_basis_uniformity (x := f)
    (Metric.uniformity_basis_dist (α := ℝ)).compactConvergenceUniformity
  exact h

/-- An ultrafilter that contains closed sets of arbitrarily small finite covers converges. -/
theorem ultra_conv {X : Type*} [MetricSpace X] [CompleteSpace X] (W : ℕ → Set X)
    (hWc : ∀ n, IsClosed (W n))
    (hcov : ∀ δ > 0, ∃ n, ∃ k : ℕ, ∃ c : ℕ → X, W n ⊆ ⋃ i ∈ Set.Iic k, Metric.closedBall (c i) δ)
    (u : Ultrafilter X) (hu : ∀ n, W n ∈ u) :
    ∃ y, (∀ n, y ∈ W n) ∧ (u : Filter X) ≤ 𝓝 y := by
  have hc : Cauchy (u : Filter X) := by
    rw [Metric.cauchy_iff]
    refine ⟨u.neBot, fun ε hε => ?_⟩
    obtain ⟨n, k, c, ht⟩ := hcov (ε / 3) (by positivity)
    have h1 : (⋃ i ∈ Set.Iic k, Metric.closedBall (c i) (ε / 3)) ∈ u :=
      Ultrafilter.mem_coe.1 (mem_of_superset (Ultrafilter.mem_coe.2 (hu n)) ht)
    obtain ⟨i, -, hiu⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_Iic k)).1 h1
    refine ⟨_, Ultrafilter.mem_coe.2 hiu, fun a ha b hb => ?_⟩
    have h2 := dist_triangle_right a b (c i)
    rw [Metric.mem_closedBall] at ha hb
    linarith
  obtain ⟨y, hy⟩ := CompleteSpace.complete hc
  exact ⟨y, fun n => isClosed_iff_ultrafilter.1 (hWc n) y u hy (hu n), hy⟩

theorem exists_good {X Z : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [Nonempty X]
    [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z] (j : C(X, ℝ) → Z)
    (hj : Continuous j) (hinj : Function.Injective j) (A : Set C(X, ℝ))
    (H : ∀ B ⊆ A, ∀ g, closure B \ A ≠ {g}) (f : C(X, ℝ)) (hf : f ∈ closure A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Set C(X, ℝ), closure F ⊆ A ∧ (lf f ε univ ⊓ 𝓟 F).NeBot := by
  by_contra hcon
  let Good : Set X → Prop := fun W =>
    ∃ F : Set C(X, ℝ), closure F ⊆ A ∧ (lf f ε W ⊓ 𝓟 F).NeBot
  let C : ℕ → ℕ → Set X := fun n m =>
    ⋃ i ∈ Set.Iic m, Metric.closedBall (denseSeq X i) (1 / ((n : ℝ) + 1))
  have step : ∀ (W : Set X) (n : ℕ), ¬ Good W → ∃ m, ¬ Good (W ∩ C n m) := by
    intro W n hW
    by_contra hno
    have hno' : ∀ m, ∃ F : Set C(X, ℝ), closure F ⊆ A ∧ (lf f ε (W ∩ C n m) ⊓ 𝓟 F).NeBot := by
      intro m
      by_contra h
      exact hno ⟨m, h⟩
    choose F hFA hFn using hno'
    obtain ⟨G, hGA, φ, hφ, hG⟩ :=
      combine j hj hinj A H (fun m => lf f ε (W ∩ C n m)) F hFA hFn
    refine hW ⟨G, hGA, (lf_neBot_iff f ε W G).2 fun K hK hKW => ?_⟩
    have hcov : K ⊆ ⋃ i, Metric.ball (denseSeq X i) (1 / ((n : ℝ) + 1)) := by
      intro x _
      obtain ⟨i, hi⟩ := (denseRange_denseSeq X).exists_dist_lt x
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      exact mem_iUnion.2 ⟨i, Metric.mem_ball.2 hi⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun i => Metric.isOpen_ball) hcov
    obtain ⟨M, hM⟩ := t.exists_nat_subset_range
    have hKM : K ⊆ W ∩ C n (φ M) := by
      intro x hx
      refine ⟨hKW hx, ?_⟩
      obtain ⟨i, hit, hi⟩ := mem_iUnion₂.1 (ht hx)
      refine mem_iUnion₂.2 ⟨i, ?_, Metric.ball_subset_closedBall hi⟩
      have h1 : i < M := Finset.mem_range.1 (hM hit)
      have h2 : M ≤ φ M := hφ.le_apply
      exact Set.mem_Iic.2 (by omega)
    exact (lf_neBot_iff f ε _ G).1 (hG M) K hK hKM
  choose! m hm using step
  let W : ℕ → Set X := fun n =>
    Nat.rec (motive := fun _ => Set X) univ (fun n W => W ∩ C n (m W n)) n
  have hWs : ∀ n, W (n + 1) = W n ∩ C n (m (W n) n) := fun n => rfl
  have hBad : ∀ n, ¬ Good (W n) := by
    intro n
    induction n with
    | zero => exact hcon
    | succ n ih =>
      rw [hWs]
      exact hm _ _ ih
  have hCcl : ∀ n k, IsClosed (C n k) := fun n k =>
    (Set.finite_Iic k).isClosed_biUnion fun i _ => Metric.isClosed_closedBall
  have hcl : ∀ n, IsClosed (W n) := by
    intro n
    induction n with
    | zero => exact isClosed_univ
    | succ n ih =>
      rw [hWs]
      exact ih.inter (hCcl _ _)
  have hanti : Antitone W := antitone_nat_of_succ_le fun n => by
    rw [hWs]
    exact inter_subset_left
  have hcov : ∀ δ > 0, ∃ n, ∃ k : ℕ, ∃ c : ℕ → X,
      W n ⊆ ⋃ i ∈ Set.Iic k, Metric.closedBall (c i) δ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n + 1, m (W n) n, denseSeq X, ?_⟩
    rw [hWs]
    refine inter_subset_right.trans ?_
    exact iUnion₂_mono fun i _ => Metric.closedBall_subset_closedBall hn.le
  have hK : IsCompact (⋂ n, W n) := by
    rw [isCompact_iff_ultrafilter_le_nhds']
    intro u hu
    obtain ⟨y, hy, huy⟩ := ultra_conv W hcl hcov u fun n =>
      Ultrafilter.mem_coe.1 (mem_of_superset (Ultrafilter.mem_coe.2 hu) (iInter_subset _ n))
    exact ⟨y, mem_iInter.2 hy, huy⟩
  obtain ⟨a, haA, haK⟩ :=
    (mem_closure_iff_nhds_basis (nhds_basis_ck f)).1 hf (⋂ n, W n, ε) ⟨hK, hε⟩
  have hex : ∃ n, ∀ x ∈ W n, dist (a x) (f x) < ε := by
    by_contra hne
    have hne' : ∀ n, ∃ x, x ∈ W n ∧ ε ≤ dist (a x) (f x) := by
      intro n
      by_contra h
      refine hne ⟨n, fun x hx => ?_⟩
      by_contra hlt
      exact h ⟨x, hx, not_lt.1 hlt⟩
    choose y hyW hyD using hne'
    have hD : IsClosed {x : X | ε ≤ dist (a x) (f x)} :=
      isClosed_le continuous_const (a.continuous.dist f.continuous)
    obtain ⟨u, hu⟩ := Ultrafilter.exists_le (map y atTop)
    have huW : ∀ n, W n ∈ u := by
      intro n
      refine Ultrafilter.mem_coe.1 (hu ?_)
      rw [mem_map]
      filter_upwards [eventually_ge_atTop n] with k hk
      exact hanti hk (hyW k)
    have huD : {x : X | ε ≤ dist (a x) (f x)} ∈ u := by
      refine Ultrafilter.mem_coe.1 (hu ?_)
      rw [mem_map]
      exact Filter.univ_mem' hyD
    obtain ⟨x, hxW, hux⟩ := ultra_conv W hcl hcov u huW
    have h1 : ε ≤ dist (a x) (f x) := isClosed_iff_ultrafilter.1 hD x u hux huD
    have h2 : dist (a x) (f x) < ε := mem_nb.1 haK x (mem_iInter.2 hxW)
    exact absurd h1 (not_le.2 h2)
  obtain ⟨n, hn⟩ := hex
  refine hBad n ⟨{a}, ?_, (lf_neBot_iff f ε _ _).2 fun K _ hKW =>
    ⟨a, mem_singleton a, fun x hx => hn x (hKW hx)⟩⟩
  rw [closure_singleton]
  exact singleton_subset_iff.2 haA

/-- Weak approximation by points for `C_k(X)`, with `X` a separable complete metric space. -/
theorem wap {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    (A : Set C(X, ℝ)) (hA : ¬ IsClosed A) : ∃ B ⊆ A, ∃ f, closure B \ A = {f} := by
  by_contra hcon
  have H : ∀ B ⊆ A, ∀ g, closure B \ A ≠ {g} := fun B hB g h => hcon ⟨B, hB, g, h⟩
  obtain ⟨f, hf, hfA⟩ : ∃ f ∈ closure A, f ∉ A := by
    by_contra h
    refine hA (closure_subset_iff_isClosed.1 fun f hf => ?_)
    by_contra hfA
    exact h ⟨f, hf, hfA⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · apply hfA
    obtain ⟨a, ha⟩ := closure_nonempty_iff.1 ⟨f, hf⟩
    have hfa : f = a := ContinuousMap.ext fun x => (hX.false x).elim
    rwa [hfa]
  · let j : C(X, ℝ) → (ℕ → unitInterval) := fun g n => unitInterval.sigmoid (g (denseSeq X n))
    have hj : Continuous j := by
      refine continuous_pi fun n => ?_
      exact unitInterval.continuous_sigmoid.comp (continuous_eval_const (denseSeq X n))
    have hinj : Function.Injective j := by
      intro g h hgh
      refine DFunLike.coe_injective ?_
      refine (denseRange_denseSeq X).equalizer g.continuous h.continuous ?_
      funext n
      exact unitInterval.sigmoid_injective (congrFun hgh n)
    choose F hFA hFn using fun k : ℕ =>
      exists_good j hj hinj A H f hf (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨G, hGA, φ, hφ, hG⟩ :=
      combine j hj hinj A H (fun k : ℕ => lf f (1 / ((k : ℝ) + 1)) univ) F hFA hFn
    apply hfA
    apply hGA
    rw [mem_closure_iff_nhds_basis (nhds_basis_ck f)]
    rintro ⟨K, δ⟩ ⟨hK, hδ⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨g, hgG, hg⟩ := (lf_neBot_iff f _ _ G).1 (hG k) K hK (subset_univ _)
    refine ⟨g, hgG, mem_nb.2 fun x hx => (hg x hx).trans_le ?_⟩
    have h1 : k ≤ φ k := hφ.le_apply
    have h3 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast h1
    have h2 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h2.trans hk.le

theorem solution : type_of% @OpenProblemsInTopologyII.Chapter15.problem_361 := by
  intro X _ hX A hA
  letI := upgradeIsCompletelyMetrizable X
  exact wap A hA

end Swarm
