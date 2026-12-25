import Mathlib

namespace Swarm

/-- `K` is a kernel of the subdigraph of `D` induced by the vertex set `S`: `K` is an independent
subset of `S`, and every vertex of `S` outside `K` has an out-neighbour in `K`. -/
def IsKernelOf {V : Type*} (D : Digraph V) (S K : Set V) : Prop :=
  K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, ¬ D.Adj u v) ∧ ∀ v ∈ S, v ∉ K → ∃ u ∈ K, D.Adj v u

/-- A vertex set `S` is kernel-perfect in `D` if every induced subdigraph of `D[S]` has a
kernel. -/
def KernelPerfect {V : Type*} (D : Digraph V) (S : Set V) : Prop :=
  ∀ T ⊆ S, ∃ K, IsKernelOf D T K

/-- `V(D)` can be partitioned into `k` (possibly empty) kernel-perfect sets, the classes
of a map `f : V → Fin k`. -/
def HasKPPartition {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, ∀ i, KernelPerfect D {v | f v = i}

/-- The kernel-perfect number `kp(D)`: the smallest `k` such that `V(D)` can be partitioned
into `k` kernel-perfect sets. -/
noncomputable def kp {V : Type*} (D : Digraph V) : ℕ := sInf {k | HasKPPartition D k}

/-- `D` has no loops (opposite arcs `u → v`, `v → u` are allowed). -/
def Loopless {V : Type*} (D : Digraph V) : Prop := ∀ v, ¬ D.Adj v v

/-- `D` is a tournament: no loops, and exactly one arc between any two distinct vertices. -/
def IsTournament {V : Type*} (D : Digraph V) : Prop :=
  Loopless D ∧ ∀ u v, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u)

/-- Answer to Question 1.13 of J. Ai, X. Liu, F. Peng, "A variable version of the quasi-kernel
conjecture" (arXiv:2406.04887): "Which graphs have the largest kp(D)? Can this number be linear
w.r.t. n?"
(1) Among the `n`-vertex digraphs, the largest value of `kp` is attained by tournaments: every
digraph `D` has a tournament `T` on the same vertices with `kp D ≤ kp T`.
(2) The largest value is of order `n / log n`: it is at most `C n / log n`, and at least
`c n / log n`, for absolute constants `c, C > 0` and all `n ≥ 2`.
(3) In particular it is not linear: for each `ε > 0`, all digraphs on `n ≥ n₀(ε)` vertices have
`kp D ≤ ε n`. -/
def Statement : Prop :=
  (∀ (n : ℕ) (D : Digraph (Fin n)), Loopless D →
    ∃ T : Digraph (Fin n), IsTournament T ∧ kp D ≤ kp T) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (∀ D : Digraph (Fin n), Loopless D → (kp D : ℝ) ≤ C * (n / Real.log n)) ∧
    ∃ D : Digraph (Fin n), Loopless D ∧ c * (n / Real.log n) ≤ (kp D : ℝ)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ D : Digraph (Fin n), Loopless D → (kp D : ℝ) ≤ ε * n)

/-- Every nonempty subset has a vertex `v` all of whose arcs inside the subset are answered. -/
def Good {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ U ⊆ S, U.Nonempty → ∃ v ∈ U, ∀ u ∈ U, D.Adj v u → D.Adj u v

lemma Good.exists_kernel {V : Type*} [DecidableEq V] {D : Digraph V} (hD : Loopless D)
    {S : Finset V} (h : Good D S) :
    ∀ m : ℕ, ∀ U ⊆ S, U.card ≤ m → ∃ K : Set V, IsKernelOf D (U : Set V) K := by
  classical
  intro m
  induction m with
  | zero =>
    intro U _ hU
    have : U = ∅ := by simpa using hU
    subst this
    exact ⟨∅, by simp [IsKernelOf]⟩
  | succ m ih =>
    intro U hUS hU
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp [IsKernelOf]⟩
    obtain ⟨v, hv, hvU⟩ := h U hUS hne
    obtain ⟨K, hK1, hK2, hK3⟩ := ih (U.filter fun u => u ≠ v ∧ ¬ D.Adj u v)
      ((Finset.filter_subset _ _).trans hUS) (by
        have : (U.filter fun u => u ≠ v ∧ ¬ D.Adj u v) ⊂ U := by
          refine Finset.filter_ssubset.2 ⟨v, hv, by simp⟩
        have := Finset.card_lt_card this
        omega)
    have key : ∀ u ∈ K, u ∈ U ∧ u ≠ v ∧ ¬ D.Adj u v := fun u hu => by
      simpa using hK1 hu
    refine ⟨insert v K, ?_, ?_, ?_⟩
    · intro u hu
      rcases hu with rfl | hu
      · exact hv
      · exact (key u hu).1
    · intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hD _ hab
      · exact (key b hb).2.2 (hvU b (key b hb).1 hab)
      · exact (key a ha).2.2 hab
      · exact hK2 a ha b hb hab
    · intro u hu huK
      by_cases huv : D.Adj u v
      · exact ⟨v, Or.inl rfl, huv⟩
      · have hne : u ≠ v := fun e => huK (Or.inl e)
        obtain ⟨w, hw, hw'⟩ := hK3 u (by simpa using ⟨by simpa using hu, hne, huv⟩)
          (fun e => huK (Or.inr e))
        exact ⟨w, Or.inr hw, hw'⟩

lemma Good.kernelPerfect {V : Type*} {D : Digraph V} (hD : Loopless D)
    {S : Finset V} (h : Good D S) : KernelPerfect D (S : Set V) := by
  classical
  intro T hT
  have hfin : T.Finite := S.finite_toSet.subset hT
  have := h.exists_kernel hD _ hfin.toFinset (by
    intro x hx; exact hT (by simpa using hx)) le_rfl
  simpa using this

/-- In a tournament, a nonempty finite set with a kernel has a vertex that all others point to. -/
lemma exists_sink {V : Type*} {T : Digraph V} (hT : IsTournament T) {U K : Set V}
    (hU : U.Nonempty) (hK : IsKernelOf T U K) : ∃ w ∈ U, ∀ u ∈ U, u ≠ w → T.Adj u w := by
  obtain ⟨h1, h2, h3⟩ := hK
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hU
    by_cases hxK : x ∈ K
    · exact ⟨x, hxK⟩
    · obtain ⟨u, hu, _⟩ := h3 x hx hxK
      exact ⟨u, hu⟩
  obtain ⟨w, hw⟩ := hKne
  have huniq : ∀ x ∈ K, x = w := by
    intro x hx
    by_contra hne
    exact h2 x hx w hw ((hT.2 x w hne).2 (h2 w hw x hx))
  refine ⟨w, h1 hw, fun u hu hne => ?_⟩
  obtain ⟨x, hx, hux⟩ := h3 u hu (fun h => hne (huniq u h))
  rwa [huniq x hx] at hux

lemma hasKPPartition_card {n : ℕ} (D : Digraph (Fin n)) (hD : Loopless D) :
    HasKPPartition D n := by
  classical
  refine ⟨id, fun i => ?_⟩
  have : Good D ({i} : Finset (Fin n)) := by
    intro U hU hne
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, hv, fun u hu h => ?_⟩
    have h1 := Finset.mem_singleton.1 (hU hv)
    have h2 := Finset.mem_singleton.1 (hU hu)
    subst h1; subst h2; exact h
  have := this.kernelPerfect hD
  simpa using this

lemma kp_spec {n : ℕ} (D : Digraph (Fin n)) (hD : Loopless D) : HasKPPartition D (kp D) :=
  Nat.sInf_mem (s := {k | HasKPPartition D k}) ⟨n, hasKPPartition_card D hD⟩

/-- Complete a digraph to a tournament. -/
def completion {n : ℕ} (D : Digraph (Fin n)) : Digraph (Fin n) where
  Adj u v := (D.Adj u v ∧ ¬ D.Adj v u) ∨ ((D.Adj u v ↔ D.Adj v u) ∧ u < v)

lemma completion_tournament {n : ℕ} (D : Digraph (Fin n)) : IsTournament (completion D) := by
  refine ⟨fun v => by simp [completion], fun u v hne => ?_⟩
  have := lt_or_gt_of_ne hne
  have h2 : ¬ (u < v ∧ v < u) := fun h => lt_asymm h.1 h.2
  simp only [completion]
  tauto

lemma part_one (n : ℕ) (D : Digraph (Fin n)) (hD : Loopless D) :
    ∃ T : Digraph (Fin n), IsTournament T ∧ kp D ≤ kp T := by
  classical
  have hT := completion_tournament D
  refine ⟨completion D, hT, Nat.sInf_le ?_⟩
  obtain ⟨f, hf⟩ := kp_spec (completion D) hT.1
  refine ⟨f, fun i => ?_⟩
  have hg : Good D (Finset.univ.filter fun v => f v = i) := by
    intro U hU hne
    obtain ⟨K, hK⟩ := hf i (U : Set (Fin n)) (fun x hx => by simpa using hU hx)
    obtain ⟨w, hw, hw'⟩ := exists_sink hT (by simpa using hne) hK
    refine ⟨w, by simpa using hw, fun u hu hwu => ?_⟩
    by_contra huw
    have hne' : u ≠ w := by
      rintro rfl; exact hD _ hwu
    have h1 := hw' u (by simpa using hu) hne'
    exact (hT.2 u w hne').1 h1 (Or.inl ⟨hwu, huw⟩)
  have := hg.kernelPerfect hD
  simpa using this

/-- Any `2 ^ k` vertices contain a good set of `k + 1` vertices. -/
lemma exists_good {V : Type*} [DecidableEq V] (D : Digraph V) :
    ∀ k : ℕ, ∀ S : Finset V, 2 ^ k ≤ S.card → ∃ T ⊆ S, T.card = k + 1 ∧ Good D T := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by simpa using hS)
    refine ⟨{v}, by simpa using hv, by simp, ?_⟩
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, fun u hu h => ?_⟩
    have h1 := Finset.mem_singleton.1 (hU hx)
    have h2 := Finset.mem_singleton.1 (hU hu)
    have h3 : x = u := h1.trans h2.symm
    subst h3; exact h
  | succ k ih =>
    intro S hS
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    set A := (S.erase v).filter fun u => D.Adj u v → D.Adj v u with hA
    set B := (S.erase v).filter fun u => D.Adj v u → D.Adj u v with hB
    have hcover : S.erase v ⊆ A ∪ B := by
      intro u hu
      simp only [hA, hB, Finset.mem_union, Finset.mem_filter]
      tauto
    have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le A B)
    rw [Finset.card_erase_of_mem hv] at hcard
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hor : 2 ^ k ≤ A.card ∨ 2 ^ k ≤ B.card := by omega
    rcases hor with h | h
    · obtain ⟨T, hTA, hTc, hTg⟩ := ih A h
      have hvT : v ∉ T := fun h => by simpa [hA] using hTA h
      refine ⟨insert v T, ?_, by rw [Finset.card_insert_of_notMem hvT, hTc], ?_⟩
      · refine Finset.insert_subset hv (hTA.trans ?_)
        exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      · intro U hU hne
        by_cases hUv : (U.erase v).Nonempty
        · obtain ⟨w, hw, hw'⟩ := hTg (U.erase v) (by
            intro x hx
            have := hU (Finset.mem_of_mem_erase hx)
            exact (Finset.mem_insert.1 this).resolve_left (Finset.ne_of_mem_erase hx)) hUv
          refine ⟨w, Finset.mem_of_mem_erase hw, fun u hu hwu => ?_⟩
          by_cases huv : u = v
          · subst huv
            have hwT : w ∈ T := (Finset.mem_insert.1 (hU (Finset.mem_of_mem_erase hw))).resolve_left
              (Finset.ne_of_mem_erase hw)
            exact (Finset.mem_filter.1 (hTA hwT)).2 hwu
          · exact hw' u (Finset.mem_erase.2 ⟨huv, hu⟩) hwu
        · obtain ⟨x, hx⟩ := hne
          have hall : ∀ y ∈ U, y = v := by
            intro y hy
            by_contra hyv
            exact hUv ⟨y, Finset.mem_erase.2 ⟨hyv, hy⟩⟩
          refine ⟨x, hx, fun u hu h => ?_⟩
          have h3 : x = u := (hall x hx).trans (hall u hu).symm
          subst h3; exact h
    · obtain ⟨T, hTB, hTc, hTg⟩ := ih B h
      have hvT : v ∉ T := fun h => by simpa [hB] using hTB h
      refine ⟨insert v T, ?_, by rw [Finset.card_insert_of_notMem hvT, hTc], ?_⟩
      · refine Finset.insert_subset hv (hTB.trans ?_)
        exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      · intro U hU hne
        by_cases hvU : v ∈ U
        · refine ⟨v, hvU, fun u hu h => ?_⟩
          rcases Finset.mem_insert.1 (hU hu) with rfl | huT
          · exact h
          · exact (Finset.mem_filter.1 (hTB huT)).2 h
        · refine hTg U (fun x hx => ?_) hne
          exact (Finset.mem_insert.1 (hU hx)).resolve_left (fun e => hvU (e ▸ hx))

/-- Greedy covering by good sets. -/
lemma greedy {V : Type*} [DecidableEq V] (D : Digraph V) (k : ℕ) :
    ∀ N : ℕ, ∀ S : Finset V, S.card ≤ N → ∃ (m : ℕ) (f : V → ℕ),
      (∀ v ∈ S, f v < m) ∧ (∀ i, Good D (S.filter fun v => f v = i)) ∧
      m * (k + 1) ≤ S.card + 2 ^ k * (k + 1) := by
  classical
  intro N
  induction N with
  | zero =>
    intro S hS
    have : S = ∅ := by simpa using hS
    subst this
    refine ⟨0, fun _ => 0, by simp, ?_, by simp⟩
    intro i U hU hne
    obtain ⟨x, hx⟩ := hne
    simpa using hU hx
  | succ N ih =>
    intro S hS
    by_cases hne : S.Nonempty
    swap
    · refine ih S ?_
      rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    -- the set to remove: a large good set, or a single vertex
    have step : ∀ T ⊆ S, T.Nonempty → Good D T → ∃ (m : ℕ) (f : V → ℕ),
        (∀ v ∈ S, f v < m + 1) ∧ (∀ i, Good D (S.filter fun v => f v = i)) ∧
        m * (k + 1) ≤ (S \ T).card + 2 ^ k * (k + 1) := by
      intro T hTS hTne hTg
      have hlt : (S \ T).card < S.card := by
        refine Finset.card_lt_card (Finset.sdiff_ssubset hTS hTne)
      obtain ⟨m, f, h1, h2, h3⟩ := ih (S \ T) (by omega)
      refine ⟨m, fun v => if v ∈ T then m else f v, ?_, ?_, h3⟩
      · intro v hv
        by_cases hvT : v ∈ T
        · simp [hvT]
        · have := h1 v (Finset.mem_sdiff.2 ⟨hv, hvT⟩)
          simp only [hvT, ite_false]; omega
      · intro i U hU hUne
        by_cases him : i = m
        · refine hTg U (fun x hx => ?_) hUne
          have hx' := Finset.mem_filter.1 (hU hx)
          by_contra hxT
          have := h1 x (Finset.mem_sdiff.2 ⟨hx'.1, hxT⟩)
          have h5 := hx'.2
          simp only [hxT, ite_false] at h5
          omega
        · refine h2 i U (fun x hx => ?_) hUne
          have hx' := Finset.mem_filter.1 (hU hx)
          have h5 := hx'.2
          by_cases hxT : x ∈ T
          · simp only [hxT, ite_true] at h5; omega
          · simp only [hxT, ite_false] at h5
            exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hx'.1, hxT⟩, h5⟩
    by_cases hbig : 2 ^ k ≤ S.card
    · obtain ⟨T, hTS, hTc, hTg⟩ := exists_good D k S hbig
      obtain ⟨m, f, h1, h2, h3⟩ := step T hTS (Finset.card_pos.1 (by omega)) hTg
      refine ⟨m + 1, f, h1, h2, ?_⟩
      have := Finset.card_sdiff_add_card_eq_card hTS
      rw [add_mul]; omega
    · -- few vertices: use singletons
      have hinj : ∃ g : V → ℕ, (∀ v ∈ S, g v < S.card) ∧ Set.InjOn g S := by
        refine ⟨fun v => if h : v ∈ S then (S.equivFin ⟨v, h⟩ : ℕ) else 0, ?_, ?_⟩
        · intro v hv; simp [hv]
        · intro a ha b hb hab
          have ha' : a ∈ S := ha
          have hb' : b ∈ S := hb
          simp only [ha', hb', dif_pos] at hab
          have := S.equivFin.injective (Fin.ext hab)
          simpa using this
      obtain ⟨g, hg1, hg2⟩ := hinj
      refine ⟨S.card, g, hg1, ?_, ?_⟩
      · intro i U hU hUne
        obtain ⟨x, hx⟩ := hUne
        refine ⟨x, hx, fun u hu h => ?_⟩
        have hx' := Finset.mem_filter.1 (hU hx)
        have hu' := Finset.mem_filter.1 (hU hu)
        have : x = u := hg2 hx'.1 hu'.1 (hx'.2.trans hu'.2.symm)
        subst this; exact h
      · have : S.card * (k + 1) ≤ 2 ^ k * (k + 1) := Nat.mul_le_mul_right _ (by omega)
        omega

lemma kp_upper_nat {n : ℕ} (D : Digraph (Fin n)) (hD : Loopless D) (k : ℕ) :
    kp D * (k + 1) ≤ n + 2 ^ k * (k + 1) := by
  classical
  obtain ⟨m, f, h1, h2, h3⟩ := greedy D k n Finset.univ (by simp)
  have : kp D ≤ m := by
    refine Nat.sInf_le ⟨fun v => ⟨f v, h1 v (Finset.mem_univ v)⟩, fun i => ?_⟩
    have := (h2 i).kernelPerfect hD
    simpa [Fin.ext_iff] using this
  have h4 := Nat.mul_le_mul_right (k + 1) this
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  omega

lemma upper (n : ℕ) (hn : 2 ≤ n) (D : Digraph (Fin n)) (hD : Loopless D) :
    (kp D : ℝ) ≤ 4 * (n / Real.log n) := by
  set L := Nat.log 2 n with hL
  set k := L / 2 with hk
  have h := kp_upper_nat D hD k
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- log n ≤ 2 (k+1)
  have h1 : Real.log n ≤ 2 * (k + 1) := by
    have h2 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h3 : (n : ℝ) ≤ 2 ^ (L + 1) := by exact_mod_cast h2.le
    have h4 := Real.log_le_log (by linarith) h3
    rw [Real.log_pow] at h4
    have h5 : ((L + 1 : ℕ) : ℝ) ≤ 2 * (k + 1) := by
      have : L + 1 ≤ 2 * (k + 1) := by omega
      exact_mod_cast this
    have h6 : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  -- 2^k ≤ √n
  have h2 : (2 : ℝ) ^ k ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have h3 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h4 : (2 ^ k) ^ 2 ≤ n := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h3
    exact_mod_cast h4
  have h3 : Real.log n ≤ 2 * Real.sqrt n := by
    have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < n))
    rw [Real.log_sqrt (by linarith)] at h4
    linarith
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hR : (kp D : ℝ) * (k + 1) ≤ n + 2 ^ k * (k + 1) := by exact_mod_cast h
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have h5 : (kp D : ℝ) - 2 ^ k ≤ n / (k + 1) := by
    rw [le_div_iff₀ hk0]; linarith
  have h6 : (n : ℝ) / (k + 1) ≤ 2 * (n / Real.log n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hk0 hlog]
    nlinarith
  have h7 : Real.sqrt n ≤ 2 * (n / Real.log n) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog]
    nlinarith
  linarith

/-- The tournament coded by a table of bits. -/
def tour {n : ℕ} (g : Fin n × Fin n → Bool) : Digraph (Fin n) where
  Adj u v := (u < v ∧ g (u, v) = true) ∨ (v < u ∧ g (v, u) = false)

lemma tour_tournament {n : ℕ} (g : Fin n × Fin n → Bool) : IsTournament (tour g) := by
  refine ⟨fun v => by simp [tour], fun u v hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · simp [tour, h, h.not_gt]
  · have h' : v < u := h
    simp [tour, h', h'.not_gt]

/-- A kernel-perfect set in a tournament contains long transitive sequences. -/
lemma exists_seq {n : ℕ} {T : Digraph (Fin n)} (hT : IsTournament T) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), k ≤ S.card → KernelPerfect T (S : Set (Fin n)) →
      ∃ l : List (Fin n), l.length = k ∧ (∀ x ∈ l, x ∈ S) ∧ l.Pairwise fun a b => T.Adj b a := by
  classical
  intro k
  induction k with
  | zero => intro S _ _; exact ⟨[], by simp⟩
  | succ k ih =>
    intro S hS hKP
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨K, hK⟩ := hKP _ subset_rfl
    obtain ⟨w, hw, hw'⟩ := exists_sink hT (by simpa using hne) hK
    have hwS : w ∈ S := by simpa using hw
    obtain ⟨l, hl1, hl2, hl3⟩ := ih (S.erase w)
      (by rw [Finset.card_erase_of_mem hwS]; omega)
      (fun U hU => hKP U (hU.trans (by
        intro x hx; exact Finset.mem_coe.2 (Finset.mem_of_mem_erase (Finset.mem_coe.1 hx)))))
    refine ⟨w :: l, by simp [hl1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hwS
      · exact Finset.mem_of_mem_erase (hl2 x hx)
    · refine List.pairwise_cons.2 ⟨fun a ha => ?_, hl3⟩
      have := Finset.mem_erase.1 (hl2 a ha)
      exact hw' a (by simpa using this.2) this.1

open Classical in
/-- The number of bit tables whose tournament makes a given sequence transitive. -/
lemma count_seq {n k : ℕ} (e : Fin k → Fin n) :
    (Finset.univ.filter fun g : Fin n × Fin n → Bool =>
      ∀ i j, i < j → (tour g).Adj (e j) (e i)).card * 2 ^ (k.choose 2) ≤ 2 ^ (n * n) := by
  classical
  set F := Finset.univ.filter fun g : Fin n × Fin n → Bool =>
      ∀ i j, i < j → (tour g).Adj (e j) (e i) with hF
  rcases F.eq_empty_or_nonempty with h0 | ⟨g₀, hg₀⟩
  · rw [h0]; simp
  have h₀ : ∀ i j, i < j → (tour g₀).Adj (e j) (e i) := by simpa [hF] using hg₀
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := h₀ i j h; rw [hij] at this; exact (tour_tournament g₀).1 _ this
    · have := h₀ j i h; rw [hij] at this; exact (tour_tournament g₀).1 _ this
  set Q : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2 with hQ
  have hQc : Q.card = k.choose 2 := by
    have := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin k))
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 < p.2 := by simpa [hQ] using hp
      simp [Finset.mem_powersetCard, Finset.card_pair hp'.ne]
    · intro p hp q hq h
      have hp' : p.1 < p.2 := by simpa [hQ] using hp
      have hq' : q.1 < q.2 := by simpa [hQ] using hq
      have a1 : p.1 ∈ ({q.1, q.2} : Finset (Fin k)) := by rw [← h]; simp
      have a2 : p.2 ∈ ({q.1, q.2} : Finset (Fin k)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at a1 a2
      have hp'' : (p.1 : ℕ) < p.2 := hp'
      have hq'' : (q.1 : ℕ) < q.2 := hq'
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), by simpa [hQ] using h, rfl⟩
      · exact ⟨(b, a), by simpa [hQ] using h, Finset.pair_comm _ _⟩
  set P := Q.image fun p => (min (e p.1) (e p.2), max (e p.1) (e p.2)) with hP
  have hPc : P.card = k.choose 2 := by
    rw [← hQc]
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq h
    have hp' : p.1 < p.2 := by simpa [hQ] using hp
    have hq' : q.1 < q.2 := by simpa [hQ] using hq
    simp only [Prod.mk.injEq] at h
    have h12 : (e p.1 = e q.1 ∧ e p.2 = e q.2) ∨ (e p.1 = e q.2 ∧ e p.2 = e q.1) := by
      rcases le_total (e p.1) (e p.2) with a | a <;> rcases le_total (e q.1) (e q.2) with b | b <;>
        simp only [min_eq_left a, min_eq_right a, max_eq_left a, max_eq_right a,
          min_eq_left b, min_eq_right b, max_eq_left b, max_eq_right b] at h <;> tauto
    rcases h12 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Prod.ext (hinj a) (hinj b)
    · have a' := hinj a
      have b' := hinj b
      rw [a', b'] at hp'
      exact absurd hp' hq'.not_gt
  have hsub : F ⊆ Fintype.piFinset fun p => if p ∈ P then {g₀ p} else Finset.univ := by
    intro g hg
    have h : ∀ i j, i < j → (tour g).Adj (e j) (e i) := by simpa [hF] using hg
    rw [Fintype.mem_piFinset]
    intro p
    by_cases hp : p ∈ P
    · rw [if_pos hp, Finset.mem_singleton]
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      have hq' : q.1 < q.2 := by simpa [hQ] using hq
      have a := h _ _ hq'
      have b := h₀ _ _ hq'
      rcases lt_or_gt_of_ne (fun h => hq'.ne (hinj h)) with c | c
      · rw [min_eq_left c.le, max_eq_right c.le]
        simp only [tour, c, c.not_gt, false_and, true_and, false_or] at a b
        rw [a, b]
      · have c' : e q.2 < e q.1 := c
        rw [min_eq_right c'.le, max_eq_left c'.le]
        simp only [tour, c', c'.not_gt, false_and, true_and, or_false] at a b
        rw [a, b]
    · simp [hp]
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  have hprod : (∏ p : Fin n × Fin n, (if p ∈ P then {g₀ p} else (Finset.univ : Finset Bool)).card)
      * 2 ^ P.card = 2 ^ (n * n) := by
    have h1 : ∀ p : Fin n × Fin n, (if p ∈ P then {g₀ p} else (Finset.univ : Finset Bool)).card
        * (if p ∈ P then 2 else 1) = 2 := by
      intro p; by_cases hp : p ∈ P <;> simp [hp]
    have h2 : (∏ p : Fin n × Fin n, if p ∈ P then 2 else 1) = 2 ^ P.card := by
      rw [Finset.prod_ite_mem]; simp
    rw [← h2, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun p _ => h1 p]
    simp
  rw [← hPc, ← hprod]
  exact Nat.mul_le_mul_right _ hcard

lemma exists_tournament {n k : ℕ} (h : n ^ k < 2 ^ (k.choose 2)) :
    ∃ T : Digraph (Fin n), IsTournament T ∧
      ∀ S : Finset (Fin n), KernelPerfect T (S : Set (Fin n)) → S.card < k := by
  classical
  by_contra hcon
  push Not at hcon
  have hcov : (Finset.univ : Finset (Fin n × Fin n → Bool)) ⊆
      (Finset.univ : Finset (Fin k → Fin n)).biUnion fun e =>
        Finset.univ.filter fun g => ∀ i j, i < j → (tour g).Adj (e j) (e i) := by
    intro g _
    obtain ⟨S, hS, hc⟩ := hcon (tour g) (tour_tournament g)
    obtain ⟨l, hl1, _, hl3⟩ := exists_seq (tour_tournament g) k S hc hS
    subst hl1
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨l.get, fun i j hij => List.pairwise_iff_get.1 hl3 i j hij⟩
  have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have h2 : (Finset.univ : Finset (Fin n × Fin n → Bool)).card = 2 ^ (n * n) := by simp
  rw [h2] at h1
  have h3 := Nat.mul_le_mul_right (2 ^ k.choose 2) h1
  rw [Finset.sum_mul] at h3
  have h4 := h3.trans (Finset.sum_le_sum fun e _ => count_seq e)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul] at h4
  have h5 : 0 < 2 ^ (n * n) := by positivity
  rw [mul_comm] at h4
  exact absurd (Nat.le_of_mul_le_mul_right h4 h5) (by omega)

lemma lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : Digraph (Fin n), Loopless D ∧ Real.log 2 / 4 * (n / Real.log n) ≤ (kp D : ℝ) := by
  classical
  set L := Nat.log 2 n with hL
  have hL1 : 1 ≤ L := Nat.log_pos (by norm_num) hn
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hch : (2 * L + 3).choose 2 = (L + 1) * (2 * L + 3) := by
    rw [Nat.choose_two_right]
    have : (2 * L + 3) * (2 * L + 3 - 1) = 2 * ((L + 1) * (2 * L + 3)) := by
      have : 2 * L + 3 - 1 = 2 * (L + 1) := by omega
      rw [this]; ring
    rw [this]; simp
  obtain ⟨T, hT, hS⟩ := exists_tournament (n := n) (k := 2 * L + 3) (by
    rw [hch, pow_mul]
    exact Nat.pow_lt_pow_left hlt (by omega))
  refine ⟨T, hT.1, ?_⟩
  obtain ⟨f, hf⟩ := kp_spec T hT.1
  have hc : n ≤ kp T * (2 * L + 2) := by
    have h1 : (Finset.univ : Finset (Fin n)).card ≤
        (2 * L + 2) * (Finset.univ : Finset (Fin (kp T))).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => Finset.mem_univ _) _ ?_
      intro i _
      have := hS (Finset.univ.filter fun v => f v = i) (by simpa using hf i)
      omega
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rwa [mul_comm]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have h1 : (L : ℝ) * Real.log 2 ≤ Real.log n := by
    have h3 : ((2 : ℝ)) ^ L ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow] at this
  have h2 : (n : ℝ) ≤ kp T * (4 * L) := by
    have : n ≤ kp T * (4 * L) := hc.trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast this
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk0 : (0 : ℝ) ≤ kp T := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  calc Real.log 2 / 4 * n ≤ Real.log 2 / 4 * (kp T * (4 * L)) := by gcongr
    _ = kp T * (L * Real.log 2) := by ring
    _ ≤ kp T * Real.log n := by gcongr

/-- Question 1.13 of arXiv:2406.04887: the maximum of `kp` is attained by tournaments and is of
order `n / log n`; so it is not linear. -/
theorem solution : Statement := by
  refine ⟨part_one, ⟨Real.log 2 / 4, 4, by have := Real.log_pos one_lt_two; positivity,
    by norm_num, fun n hn => ⟨upper n hn, lower n hn⟩⟩, ?_⟩
  intro ε hε
  refine ⟨max 2 (⌈Real.exp (4 / ε)⌉₊), fun n hn D hD => ?_⟩
  have h2 : 2 ≤ n := le_of_max_le_left hn
  have h3 : Real.exp (4 / ε) ≤ n := Nat.ceil_le.1 (le_of_max_le_right hn)
  have h4 : 4 / ε ≤ Real.log n := by
    rw [← Real.log_exp (4 / ε)]
    exact Real.log_le_log (Real.exp_pos _) h3
  have hlog : 0 < Real.log n := lt_of_lt_of_le (by positivity) h4
  refine (upper n h2 D hD).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  have h5 : 4 ≤ Real.log n * ε := (div_le_iff₀ hε).1 h4
  have h6 : (0 : ℝ) ≤ n := by positivity
  nlinarith

end Swarm
