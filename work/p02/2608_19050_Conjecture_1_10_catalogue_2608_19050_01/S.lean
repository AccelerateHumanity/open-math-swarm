
/-! ### The probabilistic model and the statement -/

open ProbabilityTheory
open scoped ENNReal

/-- The uniform law on `[0,1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The law of an i.i.d. stream of uniform random numbers. A sample `ω` is the stream; the number
read at time `t = 1, 2, 3, …` is `ω (t - 1)`. -/
noncomputable def streamLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => unif

instance : IsProbabilityMeasure streamLaw := by unfold streamLaw; infer_instance

/-- The information available at time `t`: the first `t` numbers `ω 0, …, ω (t-1)` of the stream. -/
def history : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) where
  seq t := MeasurableSpace.comap (fun (ω : ℕ → ℝ) (i : Fin t) => ω i) inferInstance
  mono' := by
    intro s t hst
    have : (fun (ω : ℕ → ℝ) (i : Fin s) => ω i) =
        (fun (x : Fin t → ℝ) (i : Fin s) => x (Fin.castLE hst i)) ∘ (fun (ω : ℕ → ℝ) (i : Fin t) => ω i) := rfl
    show MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  le' := fun t => Measurable.comap_le (by fun_prop)

/-- An online embedding algorithm for the permutation `σ` of `k` letters: stopping times
`τ 0 < τ 1 < ⋯` (the times at which numbers are irrevocably selected; the decision at time `t` depends only
on the numbers read up to time `t`) such that almost surely the selected numbers exist and form a sequence
order-isomorphic to `σ`. -/
structure OnlineEmbedding {k : ℕ} (σ : Equiv.Perm (Fin k)) where
  /-- the selection times -/
  τ : Fin k → (ℕ → ℝ) → WithTop ℕ
  stopping : ∀ i, IsStoppingTime history (τ i)
  embeds : ∀ᵐ ω ∂streamLaw, ∃ t : Fin k → ℕ, (∀ i, τ i ω = (t i : WithTop ℕ)) ∧ (∀ i, 1 ≤ t i) ∧
    StrictMono t ∧ ∀ i j, ω (t i - 1) < ω (t j - 1) ↔ σ i < σ j

/-- The expected run-time (time of the last selection) of an online embedding algorithm. -/
noncomputable def OnlineEmbedding.expectedTime {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (A : OnlineEmbedding σ) : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ i, ENat.toENNReal (A.τ i ω) ∂streamLaw

/-- `β(σ)`: the least expected time in which an online algorithm embeds `σ`. -/
noncomputable def beta {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℝ≥0∞ :=
  ⨅ A : OnlineEmbedding σ, A.expectedTime

/-- The map exchanging `0 ↔ 1`, `2 ↔ 3`, … on `Fin k`; if `k` is odd the last point is fixed. -/
def altFun (k : ℕ) (i : Fin k) : Fin k :=
  if i.1 % 2 = 0 then (if h : i.1 + 1 < k then ⟨i.1 + 1, h⟩ else i)
  else ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

lemma altFun_invol (k : ℕ) : Function.Involutive (altFun k) := by
  intro i
  apply Fin.ext
  unfold altFun
  split_ifs <;> simp_all <;> omega

/-- The alternating increasing permutation: `(2,1,4,3,…,2m,2m-1)` for `k = 2m` and
`(2,1,4,3,…,2m,2m-1,2m+1)` for `k = 2m+1` (written with values `0,…,k-1` instead of `1,…,k`). -/
def alt (k : ℕ) : Equiv.Perm (Fin k) := (altFun_invol k).toPerm

/-- Conjecture 1.10 of D. J. Altschuler, Q. Dubroff, K. Tikhomirov, *Online Permutation Embedding: Optimal
Stopping and Scaling Laws*, arXiv:2608.19050.
(1) `c_alt = lim β(Alt_n)/n²` exists and equals `min_{0<x<1} (1+x)(1-log x)/(8(1-x)) ≈ .4883`;
(2) `c_- = lim_k min_{σ ∈ Π_k} β(σ)/k²` is equal to `c_alt`;
(3) for every `k`, `Alt_k` minimises `β` over all permutations of `k` letters. -/
def Statement : Prop :=
  ∃ c : ℝ,
    (IsLeast ((fun x : ℝ => (1 + x) * (1 - Real.log x) / (8 * (1 - x))) '' Set.Ioo 0 1) c ∧
      |c - 0.4883| < 0.00005 ∧
      Filter.Tendsto (fun n : ℕ => beta (alt n) / (n : ℝ≥0∞) ^ 2) Filter.atTop (nhds (ENNReal.ofReal c))) ∧
    Filter.Tendsto (fun k : ℕ => (⨅ σ : Equiv.Perm (Fin k), beta σ) / (k : ℝ≥0∞) ^ 2) Filter.atTop
      (nhds (ENNReal.ofReal c)) ∧
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)), beta (alt k) ≤ beta σ

end Swarm
