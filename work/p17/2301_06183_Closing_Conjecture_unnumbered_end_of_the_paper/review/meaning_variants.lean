import Mathlib

namespace Swarm

open scoped ENNReal InnerProductSpace

/-- The sequence `(f k)` is a frame for the subspace `K` of the Hilbert space `H`
(Definition 1.1 of arXiv:2301.06183): all `f k` lie in `K`, and there are constants `A, B > 0` with
`A ‖x‖² ≤ ∑ₖ |⟨x, f k⟩|² ≤ B ‖x‖²` for all `x ∈ K`, the series being convergent.
A frame for the whole space `H` is the case `K = ⊤`. -/
def IsFrameFor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) (f : ℕ → H) : Prop :=
  (∀ k, f k ∈ K) ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x ∈ K,
    Summable (fun k => ‖⟪x, f k⟫_ℂ‖ ^ 2) ∧
    A * ‖x‖ ^ 2 ≤ ∑' k, ‖⟪x, f k⟫_ℂ‖ ^ 2 ∧ ∑' k, ‖⟪x, f k⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2

/-- `T ∈ E(H)`: the bounded operator `T` has an orbit `{T^k φ}_{k ≥ 0}` that is a frame for `H`. -/
def MemE {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Prop :=
  ∃ φ : H, IsFrameFor ⊤ (fun k => (T ^ k) φ)

/-- `H` is the Hilbert space direct sum of the closed subspaces `V n` (`n ∈ ℕ`), each `V n`
satisfies (i) `T (V n) ⊆ V n`, and (ii) some `φ ∈ V n` has an orbit `{T^k φ}` that is a frame for
`V n`. This is the conclusion of the conjecture; it does not say that any `V n` is nonzero. -/
def IsFrameDecomposition {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (V : ℕ → Submodule ℂ H) : Prop :=
  (∀ n, IsClosed (V n : Set H)) ∧
  IsHilbertSum ℂ (fun n => V n) (fun n => (V n).subtypeₗᵢ) ∧
  (∀ n, ∀ x ∈ V n, T x ∈ V n) ∧
  (∀ n, ∃ φ ∈ V n, IsFrameFor (V n) (fun k => (T ^ k) φ))

/-- Closing Conjecture of J. Cheshmavar, A. Dallaki, J. Baradaran, *On abstract results of operator
representation of frames in Hilbert spaces*, arXiv:2301.06183, in its weakest NON-DEGENERATE
reading: for every separable (infinite-dimensional) Hilbert space `H` and every `T ∈ E(H)`, `H` is a
direct sum of closed `T`-invariant subspaces `V n`, `n ∈ ℕ`, such that every `V n` has a frame of
the form `{T^k φ_n}`, and AT LEAST TWO of the `V n` are nonzero.

The printed text does not say whether summands may be zero. If they may, with no further condition,
the conjecture is trivially true (`literal_reading_trivial` below: take `V 0 = H` and `V n = 0`
otherwise). The clause "at least two are nonzero" is therefore an addition to the printed text; it
is implied by the reading in which all `V n` are nonzero. The restriction to infinite dimension
only makes the statement weaker, so that its negation is stronger. -/
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H, MemE T →
      ∃ V : ℕ → Submodule ℂ H, IsFrameDecomposition T V ∧ ∃ i j, i ≠ j ∧ V i ≠ ⊥ ∧ V j ≠ ⊥

/-- With zero summands allowed the conjecture is trivially true. -/
theorem literal_reading_trivial (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hT : MemE T) :
    ∃ V : ℕ → Submodule ℂ H, IsFrameDecomposition T V := by
  have hcl : ∀ n : ℕ, IsClosed (((if n = 0 then ⊤ else ⊥ : Submodule ℂ H)) : Set H) := by
    intro n
    by_cases h : n = 0 <;> simp [h]
  refine ⟨fun n => if n = 0 then ⊤ else ⊥, hcl, ?_, ?_, ?_⟩
  · have : ∀ n : ℕ, CompleteSpace ((if n = 0 then ⊤ else ⊥ : Submodule ℂ H)) :=
      fun n => (hcl n).completeSpace_coe
    refine IsHilbertSum.mkInternal (F := fun n : ℕ => (if n = 0 then ⊤ else ⊥ : Submodule ℂ H))
      ?_ ?_
    · intro i j hij x y
      obtain ⟨x, hx⟩ := x
      obtain ⟨y, hy⟩ := y
      change ⟪x, y⟫_ℂ = 0
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
        have : y = 0 := by simpa [hj] using hy
        simp [this]
      · have : x = 0 := by simpa [hi] using hx
        simp [this]
    · refine le_trans ?_ (Submodule.le_topologicalClosure _)
      exact le_iSup_of_le 0 (by simp)
  · intro n x hx
    by_cases h : n = 0
    · simp [h]
    · have : x = 0 := by simpa [h] using hx
      simp [this]
  · intro n
    by_cases h : n = 0
    · obtain ⟨φ, hφ⟩ := hT
      exact ⟨φ, by simp [h], by simpa [h] using hφ⟩
    · refine ⟨0, by simp, fun k => by simp, 1, 1, one_pos, one_pos, fun x hx => ?_⟩
      have : x = 0 := by simpa [h] using hx
      simp [this, summable_zero]

/-- The Hilbert space `ℓ²(ℕ)` of square-summable complex sequences. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

lemma summable_sq (x : L2) : Summable (fun n => ‖x n‖ ^ 2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp x)
  simpa using h

lemma norm_sq (x : L2) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa using h

lemma mem_of_summable (f : ℕ → ℂ) (h : Summable (fun n => ‖f n‖ ^ 2)) :
    Memℓp (E := fun _ : ℕ => ℂ) f 2 :=
  (memℓp_gen_iff (p := 2) (by norm_num)).2 (by simpa using h)

/-- The sequence `(0, x 0, x 1, ...)`. -/
def shiftFun (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

/-- The unilateral shift, as a linear map. -/
def shiftLin : L2 →ₗ[ℂ] L2 where
  toFun x := ⟨shiftFun x, mem_of_summable _
    ((summable_nat_add_iff 1).1 (by simpa [shiftFun] using summable_sq x))⟩
  map_add' x y := by
    ext n
    cases n with
    | zero => exact (add_zero (0 : ℂ)).symm
    | succ n => rfl
  map_smul' c x := by
    ext n
    cases n <;> simp [shiftFun]

lemma shiftLin_zero (x : L2) : shiftLin x 0 = 0 := rfl

lemma shiftLin_succ (x : L2) (n : ℕ) : shiftLin x (n + 1) = x n := rfl

lemma norm_shiftLin (x : L2) : ‖shiftLin x‖ = ‖x‖ := by
  have h : ‖shiftLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq, norm_sq, (summable_sq (shiftLin x)).tsum_eq_zero_add]
    simp [shiftLin_zero, shiftLin_succ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The unilateral shift `S (x 0, x 1, ...) = (0, x 0, x 1, ...)` on `ℓ²(ℕ)`. -/
noncomputable def S : L2 →L[ℂ] L2 :=
  shiftLin.mkContinuous 1 (fun x => by rw [norm_shiftLin, one_mul])

lemma S_zero (x : L2) : S x 0 = 0 := rfl

lemma S_succ (x : L2) (n : ℕ) : S x (n + 1) = x n := rfl

lemma S_eq_zero {x : L2} (h : S x = 0) : x = 0 := by
  ext n
  rw [← S_succ, h]
  rfl

lemma exists_S_eq {z : L2} (h : z 0 = 0) : ∃ w, S w = z := by
  refine ⟨⟨fun n => z (n + 1), mem_of_summable _
    ((summable_nat_add_iff (f := fun n => ‖z n‖ ^ 2) 1).2 (summable_sq z))⟩, ?_⟩
  ext n
  cases n with
  | zero => rw [S_zero, h]
  | succ n => rfl

lemma S_pow (k : ℕ) : (S ^ k) (lp.single 2 0 (1 : ℂ)) = lp.single 2 k (1 : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext n
    cases n with
    | zero => rw [S_zero]; simp [lp.single_apply, Pi.single_apply]
    | succ n => rw [S_succ]; simp [lp.single_apply, Pi.single_apply]

lemma S_memE : MemE S := by
  refine ⟨lp.single 2 0 (1 : ℂ), fun k => trivial, 1, 1, one_pos, one_pos, fun x _ => ?_⟩
  have h : (fun k => ‖⟪x, (S ^ k) (lp.single 2 0 (1 : ℂ))⟫_ℂ‖ ^ 2) = fun k => ‖x k‖ ^ 2 := by
    funext k
    rw [S_pow, lp.inner_single_right]
    simp
  simp only [h]
  rw [← norm_sq, one_mul]
  exact ⟨summable_sq x, le_rfl, le_rfl⟩

lemma not_finiteDimensional : ¬ FiniteDimensional ℂ L2 := by
  intro h
  have hinj : Function.Injective shiftLin :=
    (injective_iff_map_eq_zero shiftLin).2 (fun x hx => S_eq_zero hx)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj) (lp.single 2 0 (1 : ℂ))
  have h0 : shiftLin w 0 = (lp.single 2 0 (1 : ℂ) : L2) 0 := by rw [hw]
  rw [shiftLin_zero] at h0
  simp at h0

instance : TopologicalSpace.SeparableSpace L2 := by
  let b : HilbertBasis ℕ ℂ L2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ L2)
  have h : TopologicalSpace.IsSeparable
      ((Submodule.span ℂ (Set.range b)).topologicalClosure : Set L2) := by
    rw [Submodule.topologicalClosure_coe]
    exact ((Set.countable_range b).isSeparable.span).closure
  rw [b.dense_span] at h
  exact TopologicalSpace.isSeparable_univ_iff.1 (by simpa using h)

/-- If `M` has an `S`-invariant complement `N` and all elements of `M` vanish at `0`, `M = 0`. -/
lemma eq_bot_of_vanish {M N : Submodule ℂ L2} (hc : IsCompl M N)
    (hM : ∀ x ∈ M, S x ∈ M) (hN : ∀ x ∈ N, S x ∈ N) (h0 : ∀ x ∈ M, x 0 = 0) : M = ⊥ := by
  have key : ∀ n : ℕ, ∀ x ∈ M, x n = 0 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro x hx
      obtain ⟨y, rfl⟩ := exists_S_eq (h0 x hx)
      obtain ⟨m, hm, p, hp, rfl⟩ := Submodule.mem_sup.1
        (show y ∈ M ⊔ N by rw [hc.sup_eq_top]; trivial)
      have h1 : S p ∈ M := by
        have := M.sub_mem hx (hM m hm)
        simpa using this
      have h2 : p = 0 := S_eq_zero (Submodule.disjoint_def.1 hc.disjoint _ h1 (hN p hp))
      rw [S_succ, h2, add_zero]
      exact ih m hm
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext n
  exact key n x hx

/-- The shift is indecomposable: two complementary `S`-invariant subspaces (closed or not,
orthogonal or not) are trivial. -/
theorem shift_indecomposable {M N : Submodule ℂ L2} (hc : IsCompl M N)
    (hM : ∀ x ∈ M, S x ∈ M) (hN : ∀ x ∈ N, S x ∈ N) : M = ⊥ ∨ N = ⊥ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ M, x 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hcon.1 (eq_bot_of_vanish hc hM hN h)
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ N, y 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hcon.2 (eq_bot_of_vanish hc.symm hN hM h)
  obtain ⟨w, hw⟩ := exists_S_eq (z := y 0 • x - x 0 • y) (by
    change y 0 * x 0 - x 0 * y 0 = 0
    ring)
  obtain ⟨m, hm, p, hp, rfl⟩ := Submodule.mem_sup.1
    (show w ∈ M ⊔ N by rw [hc.sup_eq_top]; trivial)
  rw [map_add] at hw
  have e : y 0 • x - S m = S p + x 0 • y := by
    rw [sub_eq_iff_eq_add, add_right_comm, ← sub_eq_iff_eq_add, ← hw, add_comm]
  have h1 : y 0 • x - S m ∈ M := M.sub_mem (M.smul_mem _ hx) (hM m hm)
  have h2 : y 0 • x - S m ∈ N := by
    rw [e]
    exact N.add_mem (hN p hp) (N.smul_mem _ hy)
  have h3 := sub_eq_zero.1 (Submodule.disjoint_def.1 hc.disjoint _ h1 h2)
  have h4 : (y 0 • x) 0 = S m 0 := by rw [h3]
  rw [S_zero] at h4
  have h5 : y 0 * x 0 = 0 := h4
  exact (mul_ne_zero hy0 hx0) h5

/-- In a Hilbert sum of invariant subspaces, the orthogonal complement of a summand is invariant. -/
lemma orthogonal_invariant {V : ℕ → Submodule ℂ L2} (hV : IsFrameDecomposition S V) (i : ℕ) :
    ∀ y ∈ (V i)ᗮ, S y ∈ (V i)ᗮ := by
  obtain ⟨hcl, hsum, hinv, -⟩ := hV
  have : ∀ n, CompleteSpace (V n) := fun n => (hcl n).completeSpace_coe
  intro y hy
  have horth : ∀ k, k ≠ i → ∀ u ∈ V k, u ∈ (V i)ᗮ := by
    intro k hk u hu
    rw [Submodule.mem_orthogonal]
    intro v hv
    exact hsum.OrthogonalFamily hk.symm ⟨v, hv⟩ ⟨u, hu⟩
  have hs := hsum.hasSum_linearIsometryEquiv_symm (hsum.linearIsometryEquiv y)
  rw [LinearIsometryEquiv.symm_apply_apply] at hs
  set c := hsum.linearIsometryEquiv y with hc
  -- the `i`-th component of `y` vanishes
  have hci : ((c i : V i) : L2) = 0 := by
    have h1 := hs.mapL (innerSL ℂ ((c i : V i) : L2))
    have h2 : HasSum (fun k => ⟪((c i : V i) : L2), ((c k : V k) : L2)⟫_ℂ)
        ⟪((c i : V i) : L2), ((c i : V i) : L2)⟫_ℂ :=
      hasSum_single i (fun k hk => (Submodule.mem_orthogonal _ _).1
        (horth k hk _ (c k).2) _ (c i).2)
    have h3 := h1.unique h2
    have h4 : ⟪((c i : V i) : L2), y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hy _ (c i).2
    exact inner_self_eq_zero.1 (h3.symm.trans h4)
  have h5 := hs.mapL S
  refine (Submodule.isClosed_orthogonal (V i)).mem_of_tendsto h5
    (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ => ?_)
  by_cases hk : k = i
  · subst hk
    change S ((c k : V k) : L2) ∈ _
    rw [hci, map_zero]
    exact Submodule.zero_mem _
  · exact horth k hk _ (hinv k _ (c k).2)

/-- The non-degenerate reading of the conjecture is false: the unilateral shift on `ℓ²(ℕ)` is a
counterexample. -/
theorem solution : ¬ Statement := by
  intro hS
  obtain ⟨V, hV, i, j, hij, hi, hj⟩ := hS L2 not_finiteDimensional S S_memE
  have : CompleteSpace (V i) := (hV.1 i).completeSpace_coe
  rcases shift_indecomposable (Submodule.isCompl_orthogonal (K := V i))
    (hV.2.2.1 i) (orthogonal_invariant hV i) with h | h
  · exact hi h
  · apply hj
    rw [Submodule.eq_bot_iff]
    intro u hu
    have : u ∈ (V i)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      exact hV.2.1.OrthogonalFamily hij ⟨v, hv⟩ ⟨u, hu⟩
    rw [h] at this
    exact (Submodule.mem_bot ℂ).1 this

end Swarm

#print axioms Swarm.literal_reading_trivial
#print axioms Swarm.shift_indecomposable
#print axioms Swarm.solution

-- "all summands nonzero" implies the clause of Statement; it fails for the shift
example : ¬ ∃ V : ℕ → Submodule ℂ Swarm.L2, Swarm.IsFrameDecomposition Swarm.S V ∧ ∀ n, V n ≠ ⊥ := by
  rintro ⟨V, hV, h⟩
  have : CompleteSpace (V 0) := (hV.1 0).completeSpace_coe
  rcases Swarm.shift_indecomposable (Submodule.isCompl_orthogonal (K := V 0))
    (hV.2.2.1 0) (Swarm.orthogonal_invariant hV 0) with h0 | h0
  · exact h 0 h0
  · apply h 1
    rw [Submodule.eq_bot_iff]
    intro u hu
    have : u ∈ (V 0)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      exact hV.2.1.OrthogonalFamily (by norm_num : (0:ℕ) ≠ 1) ⟨v, hv⟩ ⟨u, hu⟩
    rw [h0] at this
    exact (Submodule.mem_bot ℂ).1 this

-- algebraic (not necessarily orthogonal) internal direct sums
example (V : ℕ → Submodule ℂ Swarm.L2) (hd : iSupIndep V) (ht : ⨆ n, V n = ⊤)
    (hi : ∀ n, ∀ x ∈ V n, Swarm.S x ∈ V n) (i j : ℕ) (hij : i ≠ j) : V i = ⊥ ∨ V j = ⊥ := by
  have hinv : ∀ x ∈ (⨆ k, ⨆ (_ : k ≠ i), V k), Swarm.S x ∈ (⨆ k, ⨆ (_ : k ≠ i), V k) := by
    have : (⨆ k, ⨆ (_ : k ≠ i), V k) ≤ (⨆ k, ⨆ (_ : k ≠ i), V k).comap Swarm.shiftLin :=
      iSup₂_le fun k hk x hx => (le_iSup₂_of_le (f := fun k (_ : k ≠ i) => V k) k hk le_rfl) (hi k x hx)
    exact this
  have hc : IsCompl (V i) (⨆ k, ⨆ (_ : k ≠ i), V k) := by
    refine ⟨hd i, codisjoint_iff.2 (top_le_iff.1 (ht ▸ iSup_le fun k => ?_))⟩
    by_cases hk : k = i
    · exact hk ▸ le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le (f := fun k (_ : k ≠ i) => V k) k hk le_rfl)
  rcases Swarm.shift_indecomposable hc (hi i) hinv with h | h
  · exact .inl h
  · exact .inr (le_bot_iff.1 (h ▸ le_iSup₂_of_le (f := fun k (_ : k ≠ i) => V k) j hij.symm le_rfl))
