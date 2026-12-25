import FormalConjectures.Arxiv.«2603.16004».PermutationAvoidanceGame

/-!
# The reverse strategy wins the permutation avoidance game (Conjecture 2.9 of arXiv:2603.16004)

Let `X` be the set of permutations of length `n` avoiding a reverse-closed set `P` of patterns of
length `k`, and suppose some `σ ∈ X` contains `p`. For `n` large we show that some `τ ∈ X` contains
exactly one of `p` and its reverse; by symmetry the reverse of `p` is then a legal reply to `p`.

* Fix an occurrence `A` of `p` in `σ`. By pigeonhole and Erdős–Szekeres there are `k` further
  points of `σ` which form a monotone sequence and lie in one cell of the grid cut out by `A`.
* For `S ⊆ A` let `τ_S` be the permutation of length `n` formed by the points of `S` and a long
  monotone run placed in that cell. Every pattern of length `k` in `τ_S` occurs in `σ`,
  so `τ_S ∈ X`.
* Take `S` of least size such that `τ_S` contains `p` or the reverse of `p`. Then every occurrence of
  either pattern in `τ_S` uses all of `S` and `k - |S|` points of the run, and this determines the
  pattern. Since `p` is not its own reverse, `τ_S` contains exactly one of the two.
-/

namespace Swarm

open Arxiv.«2603.16004»

/-! ### Reversal -/

lemma reversePattern_apply {k : ℕ} (p : Equiv.Perm (Fin k)) (t : Fin k) :
    reversePattern p t = p (Fin.rev t) := by
  simp [reversePattern]

lemma reversePattern_reversePattern {k : ℕ} (p : Equiv.Perm (Fin k)) :
    reversePattern (reversePattern p) = p := by
  apply Equiv.ext
  intro t
  rw [reversePattern_apply, reversePattern_apply, Fin.rev_rev]

lemma contains_reverse {n k : ℕ} {σ : Equiv.Perm (Fin n)} {q : Equiv.Perm (Fin k)}
    (h : Contains σ q) : Contains (reversePattern σ) (reversePattern q) := by
  obtain ⟨f, hf, hfq⟩ := h
  refine ⟨fun t => Fin.rev (f (Fin.rev t)), ?_, ?_⟩
  · intro t t' htt
    exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr htt))
  · intro t t'
    simp only [reversePattern_apply, Fin.rev_rev]
    exact hfq _ _

/-- A pattern of length at least two is not order-isomorphic to its reverse. -/
lemma not_same_order {k : ℕ} (hk : 2 ≤ k) (p : Equiv.Perm (Fin k))
    (h : ∀ t t', p t < p t' ↔ reversePattern p t < reversePattern p t') : False := by
  obtain ⟨z, hz⟩ : ∃ z : Fin k, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have h0 : z ≠ Fin.rev z := by
    intro h1
    have h2 := congrArg Fin.val h1
    rw [Fin.val_rev] at h2
    omega
  have h1 := h z (Fin.rev z)
  rw [reversePattern_apply, reversePattern_apply, Fin.rev_rev] at h1
  rcases lt_trichotomy (p z) (p (Fin.rev z)) with h2 | h2 | h2
  · exact lt_asymm h2 (h1.mp h2)
  · exact h0 (p.injective h2)
  · exact lt_asymm h2 (h1.mpr h2)

/-! ### Building a permutation of length `n` from points -/

lemma standardize {n : ℕ} {α : Type*} [LinearOrder α] (g : Fin n → α)
    (hg : Function.Injective g) :
    ∃ τ : Equiv.Perm (Fin n), ∀ x y, τ x < τ y ↔ g x < g y := by
  refine ⟨(Tuple.sort g).symm, fun x y => ?_⟩
  have hm : StrictMono (g ∘ Tuple.sort g) :=
    (Tuple.monotone_sort g).strictMono_of_injective (hg.comp (Tuple.sort g).injective)
  have h1 := hm.lt_iff_lt (a := (Tuple.sort g).symm x) (b := (Tuple.sort g).symm y)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- The positions of the points of `S` together with `L` points over `j`, listed from left to
right: the `t`-th point lies over `u t`, and `v t` is its index within the run over `j`. -/
lemma positions {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) (L : ℕ)
    (hL : S.card + L = n) :
    ∃ (u : Fin n → Fin n) (v : Fin n → ℕ),
      (∀ t t', t < t' ↔ u t < u t' ∨ (u t = u t' ∧ v t < v t')) ∧
      (∀ t, (u t ∈ S ∧ v t = 0) ∨ u t = j) ∧
      (∀ s ∈ S, ∃ t, u t = s ∧ v t = 0) ∧ (∀ i < L, ∃ t, u t = j ∧ v t = i) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin n ×ₗ ℕ),
      T = S.image (fun s => (toLex (s, 0) : Fin n ×ₗ ℕ)) ∪
        (Finset.range L).image (fun i => (toLex (j, i) : Fin n ×ₗ ℕ)) := ⟨_, rfl⟩
  have hcard : T.card = n := by
    have h1 : (S.image (fun s => (toLex (s, 0) : Fin n ×ₗ ℕ))).card = S.card := by
      apply Finset.card_image_of_injective
      intro a b hab
      exact congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).1) hab
    have h2 : ((Finset.range L).image (fun i => (toLex (j, i) : Fin n ×ₗ ℕ))).card = L := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro a b hab
      exact congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).2) hab
    have h3 : Disjoint (S.image (fun s => (toLex (s, 0) : Fin n ×ₗ ℕ)))
        ((Finset.range L).image (fun i => (toLex (j, i) : Fin n ×ₗ ℕ))) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_image] at hx hx'
      obtain ⟨s, hs, h4⟩ := hx
      obtain ⟨i, _, h5⟩ := hx'
      have h6 : j = s := congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).1) (h5.trans h4.symm)
      exact hj (by rw [h6]; exact hs)
    rw [hT, Finset.card_union_of_disjoint h3, h1, h2, hL]
  have hTmem : ∀ x ∈ T, (∃ s ∈ S, (toLex (s, 0) : Fin n ×ₗ ℕ) = x) ∨
      (∃ i ∈ Finset.range L, (toLex (j, i) : Fin n ×ₗ ℕ) = x) := by
    intro x hx
    rw [hT, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    exact hx
  have hTS : ∀ s ∈ S, (toLex (s, 0) : Fin n ×ₗ ℕ) ∈ T := by
    intro s hs
    rw [hT, Finset.mem_union]
    exact Or.inl (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
  have hTj : ∀ i < L, (toLex (j, i) : Fin n ×ₗ ℕ) ∈ T := by
    intro i hi
    rw [hT, Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have hsurj : ∀ x ∈ T, ∃ t, T.orderEmbOfFin hcard t = x := by
    intro x hx
    have h1 : x ∈ Set.range (T.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact h1
  refine ⟨fun t => (ofLex (T.orderEmbOfFin hcard t)).1,
    fun t => (ofLex (T.orderEmbOfFin hcard t)).2, ?_, ?_, ?_, ?_⟩
  · intro t t'
    exact (T.orderEmbOfFin hcard).lt_iff_lt.symm.trans Prod.Lex.lt_iff
  · intro t
    rcases hTmem _ (Finset.orderEmbOfFin_mem T hcard t) with ⟨s, hs, h1⟩ | ⟨i, _, h1⟩
    · left
      have h2 : s = (ofLex (T.orderEmbOfFin hcard t)).1 :=
        congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).1) h1
      have h3 : 0 = (ofLex (T.orderEmbOfFin hcard t)).2 :=
        congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).2) h1
      refine ⟨?_, h3.symm⟩
      show (ofLex (T.orderEmbOfFin hcard t)).1 ∈ S
      rw [← h2]
      exact hs
    · right
      exact (congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).1) h1).symm
  · intro s hs
    obtain ⟨t, ht⟩ := hsurj _ (hTS s hs)
    exact ⟨t, congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).1) ht,
      congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).2) ht⟩
  · intro i hi
    obtain ⟨t, ht⟩ := hsurj _ (hTj i hi)
    exact ⟨t, congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).1) ht,
      congrArg (fun x : Fin n ×ₗ ℕ => (ofLex x).2) ht⟩

/-- `Occ σ h j S q`: the pattern `q` occurs in the permutation formed by the points of `σ` over `S`
and a long monotone run in place of the point over `j`. The occurrence is recorded by the weakly
increasing map `a` sending each entry of `q` to the point of `S ∪ {j}` over which it lies. The run is
increasing for `h i = i` and decreasing for `h i = -i`. -/
def Occ {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : ℕ → ℤ) (j : Fin n) (S : Finset (Fin n))
    (q : Equiv.Perm (Fin k)) : Prop :=
  ∃ a : Fin k → Fin n, Monotone a ∧ (∀ t, a t ∈ S ∨ a t = j) ∧
    (∀ t t', a t = a t' → a t = j ∨ t = t') ∧
    ∀ t t', q t < q t' ↔ (σ (a t) < σ (a t') ∨ (a t = a t' ∧ h t < h t'))

/-- The permutation `τ_S` of length `n`. -/
lemma realize {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : ℕ → ℤ)
    (hh : (∀ i, h i = (i : ℤ)) ∨ (∀ i, h i = -(i : ℤ))) (j : Fin n) (S : Finset (Fin n))
    (hj : j ∉ S) (hS : S.card + k ≤ n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ q : Equiv.Perm (Fin k), Contains τ q ↔ Occ σ h j S q := by
  obtain ⟨u, v, hlt, hmem, hsS, hsj⟩ := positions S j hj (n - S.card) (by omega)
  have hinj : ∀ t t', u t = u t' → v t = v t' → t = t' := by
    intro t t' h1 h2
    rcases lt_trichotomy t t' with h3 | h3 | h3
    · rcases (hlt t t').mp h3 with h4 | h4
      · exact absurd h1 h4.ne
      · exact absurd h2 h4.2.ne
    · exact h3
    · rcases (hlt t' t).mp h3 with h4 | h4
      · exact absurd h1.symm h4.ne
      · exact absurd h2.symm h4.2.ne
  have hhinj : ∀ i i', h i = h i' → i = i' := by
    intro i i' h1
    rcases hh with hh | hh
    · rw [hh, hh] at h1
      omega
    · rw [hh, hh] at h1
      omega
  obtain ⟨τ, hτ⟩ := standardize (fun t => (toLex (σ (u t), h (v t)) : Fin n ×ₗ ℤ)) (by
    intro t t' htt
    have h1 : σ (u t) = σ (u t') := congrArg (fun x : Fin n ×ₗ ℤ => (ofLex x).1) htt
    have h2 : h (v t) = h (v t') := congrArg (fun x : Fin n ×ₗ ℤ => (ofLex x).2) htt
    exact hinj t t' (σ.injective h1) (hhinj _ _ h2))
  have hτ' : ∀ x y, τ x < τ y ↔ σ (u x) < σ (u y) ∨ (u x = u y ∧ h (v x) < h (v y)) := by
    intro x y
    refine (hτ x y).trans (Prod.Lex.toLex_lt_toLex.trans ?_)
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨σ.injective h1, h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨congrArg σ h1, h2⟩
  refine ⟨τ, fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, hfq⟩
    have hv : ∀ t t' : Fin k, u (f t) = u (f t') → (v (f t) < v (f t') ↔ t < t') := by
      intro t t' h1
      constructor
      · intro h2
        exact hf.lt_iff_lt.mp ((hlt _ _).mpr (Or.inr ⟨h1, h2⟩))
      · intro h2
        rcases (hlt _ _).mp (hf h2) with h3 | h3
        · exact absurd h1 h3.ne
        · exact h3.2
    have hcmp : ∀ t t' : Fin k, u (f t) = u (f t') →
        (h (v (f t)) < h (v (f t')) ↔ h t < h t') := by
      intro t t' h1
      have h2 := hv t t' h1
      have h3 := hv t' t h1.symm
      rw [Fin.lt_def] at h2 h3
      rcases hh with hh | hh
      · rw [hh, hh, hh, hh]
        omega
      · rw [hh, hh, hh, hh]
        omega
    refine ⟨fun t => u (f t), ?_, ?_, ?_, ?_⟩
    · intro t t' htt
      show u (f t) ≤ u (f t')
      rcases eq_or_lt_of_le (hf.monotone htt) with h1 | h1
      · exact le_of_eq (congrArg u h1)
      · rcases (hlt _ _).mp h1 with h2 | h2
        · exact h2.le
        · exact h2.1.le
    · intro t
      rcases hmem (f t) with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr h1
    · intro t t' htt
      by_cases h1 : u (f t) = j
      · exact Or.inl h1
      · right
        have htt' : u (f t) = u (f t') := htt
        have h2 := (hmem (f t)).resolve_right h1
        have h3 := (hmem (f t')).resolve_right (fun h4 => h1 (htt'.trans h4))
        exact hf.injective (hinj _ _ htt' (h2.2.trans h3.2.symm))
    · intro t t'
      refine (hfq t t').trans ((hτ' _ _).trans ?_)
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, (hcmp t t' h1).mp h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, (hcmp t t' h1).mpr h2⟩
  · rintro ⟨a, ham, haS, hai, haq⟩
    have hex : ∀ t : Fin k, ∃ x : Fin n, u x = a t ∧ (a t = j → v x = (t : ℕ)) := by
      intro t
      by_cases h1 : a t = j
      · obtain ⟨x, hx1, hx2⟩ := hsj (t : ℕ) (by have := t.isLt; omega)
        exact ⟨x, hx1.trans h1.symm, fun _ => hx2⟩
      · obtain ⟨x, hx1, _⟩ := hsS (a t) ((haS t).resolve_right h1)
        exact ⟨x, hx1, fun h2 => absurd h2 h1⟩
    choose f hfu hfv using hex
    refine ⟨f, ?_, ?_⟩
    · intro t t' htt
      refine (hlt _ _).mpr ?_
      rw [hfu, hfu]
      rcases eq_or_lt_of_le (ham htt.le) with h1 | h1
      · right
        have h2 : a t = j := (hai t t' h1).resolve_right htt.ne
        refine ⟨h1, ?_⟩
        rw [hfv t h2, hfv t' (h1.symm.trans h2)]
        exact Fin.lt_def.mp htt
      · exact Or.inl h1
    · intro t t'
      refine (haq t t').trans (Iff.trans ?_ (hτ' _ _).symm)
      rw [hfu, hfu]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · refine Or.inr ⟨h1, ?_⟩
          rcases hai t t' h1 with h3 | h3
          · rw [hfv t h3, hfv t' (h1.symm.trans h3)]
            exact h2
          · rw [h3] at h2
            exact absurd h2 (lt_irrefl _)
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · refine Or.inr ⟨h1, ?_⟩
          rcases hai t t' h1 with h3 | h3
          · rw [hfv t h3, hfv t' (h1.symm.trans h3)] at h2
            exact h2
          · rw [h3] at h2
            exact absurd h2 (lt_irrefl _)

/-- Patterns of `τ_S` occur in `σ`, provided `σ` has a monotone sequence `J` of `k` points in the
same cell as `j`. -/
lemma occ_contains {n k : ℕ} (σ : Equiv.Perm (Fin n)) (h : ℕ → ℤ) (j : Fin n)
    (A S : Finset (Fin n)) (hSA : S ⊆ A) (J : Fin k → Fin n) (hJ : StrictMono J)
    (hJA : ∀ t, J t ∉ A) (hJh : ∀ t t' : Fin k, σ (J t) < σ (J t') ↔ h t < h t')
    (hjA : j ∉ A) (hpos : ∀ s ∈ A, ∀ t, s < J t ↔ s < j)
    (hval : ∀ s ∈ A, ∀ t, σ s < σ (J t) ↔ σ s < σ j)
    (q : Equiv.Perm (Fin k)) (hq : Occ σ h j S q) : Contains σ q := by
  classical
  obtain ⟨a, ham, haS, hai, haq⟩ := hq
  have hneJ : ∀ s ∈ A, ∀ t, s ≠ J t := fun s hs t h1 => hJA t (h1 ▸ hs)
  have hnej : ∀ s ∈ A, s ≠ j := fun s hs h1 => hjA (h1 ▸ hs)
  have hpos' : ∀ s ∈ A, ∀ t, J t < s ↔ j < s := by
    intro s hs t
    have h1 := hpos s hs t
    have h2 := hneJ s hs t
    have h3 := hnej s hs
    constructor
    · intro h4
      rcases lt_trichotomy s j with h5 | h5 | h5
      · exact absurd (h1.mpr h5) (lt_asymm h4)
      · exact absurd h5 h3
      · exact h5
    · intro h4
      rcases lt_trichotomy s (J t) with h5 | h5 | h5
      · exact absurd (h1.mp h5) (lt_asymm h4)
      · exact absurd h5 h2
      · exact h5
  have hval' : ∀ s ∈ A, ∀ t, σ (J t) < σ s ↔ σ j < σ s := by
    intro s hs t
    have h1 := hval s hs t
    have h2 := hneJ s hs t
    have h3 := hnej s hs
    constructor
    · intro h4
      rcases lt_trichotomy (σ s) (σ j) with h5 | h5 | h5
      · exact absurd (h1.mpr h5) (lt_asymm h4)
      · exact absurd (σ.injective h5) h3
      · exact h5
    · intro h4
      rcases lt_trichotomy (σ s) (σ (J t)) with h5 | h5 | h5
      · exact absurd (h1.mp h5) (lt_asymm h4)
      · exact absurd (σ.injective h5) h2
      · exact h5
  have hf : ∀ t, ∃ x : Fin n, (a t = j → x = J t) ∧ (a t ≠ j → x = a t) := by
    intro t
    by_cases h1 : a t = j
    · exact ⟨J t, fun _ => rfl, fun h2 => absurd h1 h2⟩
    · exact ⟨a t, fun h2 => absurd h2 h1, fun _ => rfl⟩
  choose f hf1 hf2 using hf
  have hA : ∀ t, a t ≠ j → a t ∈ A := fun t h1 => hSA ((haS t).resolve_right h1)
  refine ⟨f, ?_, ?_⟩
  · intro t t' htt
    have h1 := ham htt.le
    by_cases h2 : a t = j
    · by_cases h3 : a t' = j
      · rw [hf1 t h2, hf1 t' h3]
        exact hJ htt
      · rw [hf1 t h2, hf2 t' h3, hpos' _ (hA t' h3)]
        rw [h2] at h1
        exact lt_of_le_of_ne h1 (Ne.symm h3)
    · by_cases h3 : a t' = j
      · rw [hf2 t h2, hf1 t' h3, hpos _ (hA t h2)]
        rw [h3] at h1
        exact lt_of_le_of_ne h1 h2
      · rw [hf2 t h2, hf2 t' h3]
        refine lt_of_le_of_ne h1 (fun h4 => ?_)
        rcases hai t t' h4 with h5 | h5
        · exact h2 h5
        · exact htt.ne h5
  · intro t t'
    refine (haq t t').trans ?_
    by_cases h2 : a t = j
    · by_cases h3 : a t' = j
      · rw [hf1 t h2, hf1 t' h3, hJh, h2, h3]
        constructor
        · rintro (h4 | h4)
          · exact absurd h4 (lt_irrefl _)
          · exact h4.2
        · intro h4
          exact Or.inr ⟨rfl, h4⟩
      · rw [hf1 t h2, hf2 t' h3, hval' _ (hA t' h3), h2]
        constructor
        · rintro (h4 | h4)
          · exact h4
          · exact absurd h4.1.symm h3
        · exact Or.inl
    · by_cases h3 : a t' = j
      · rw [hf2 t h2, hf1 t' h3, hval _ (hA t h2), h3]
        constructor
        · rintro (h4 | h4)
          · exact h4
          · exact absurd h4.1 h2
        · exact Or.inl
      · rw [hf2 t h2, hf2 t' h3]
        constructor
        · rintro (h4 | ⟨h4, h5⟩)
          · exact h4
          · rcases hai t t' h4 with h6 | h6
            · exact absurd h6 h2
            · rw [h6] at h5
              exact absurd h5 (lt_irrefl _)
        · exact Or.inl

/-- An occurrence which uses all points of `S` is determined by `S`. -/
lemma le_of_full {n k : ℕ} (S : Finset (Fin n)) (j : Fin n) (a b : Fin k → Fin n)
    (ha : Monotone a) (hb : Monotone b)
    (haS : ∀ t, a t ∈ S ∨ a t = j) (hbS : ∀ t, b t ∈ S ∨ b t = j)
    (hai : ∀ t t', a t = a t' → a t = j ∨ t = t') (hbi : ∀ t t', b t = b t' → b t = j ∨ t = t')
    (hSa : ∀ s ∈ S, ∃ t, a t = s) (hSb : ∀ s ∈ S, ∃ t, b t = s) (t : Fin k) : b t ≤ a t := by
  classical
  by_contra hcon
  have hlt : a t < b t := not_le.mp hcon
  have htk := t.isLt
  rcases le_or_gt j (a t) with hjx | hjx
  · have h1 : (Finset.Ici t).card ≤ (S.filter (fun s => a t < s)).card := by
      apply Finset.card_le_card_of_injOn b
      · intro t' ht'
        have h2 : b t ≤ b t' := hb (Finset.mem_Ici.mp (Finset.mem_coe.mp ht'))
        have h3 : a t < b t' := lt_of_lt_of_le hlt h2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hbS t').resolve_right ?_, h3⟩)
        intro h4
        rw [h4] at h3
        exact absurd h3 (not_lt.mpr hjx)
      · intro t1 ht1 t2 _ h12
        rcases hbi t1 t2 h12 with h4 | h4
        · exfalso
          have h2 : b t ≤ b t1 := hb (Finset.mem_Ici.mp (Finset.mem_coe.mp ht1))
          have h3 : a t < b t1 := lt_of_lt_of_le hlt h2
          rw [h4] at h3
          exact absurd h3 (not_lt.mpr hjx)
        · exact h4
    have h2 : (S.filter (fun s => a t < s)).card ≤ (Finset.Ioi t).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := a))
      intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨t', ht'⟩ := hSa s hs.1
      refine Finset.mem_image.mpr ⟨t', Finset.mem_Ioi.mpr ?_, ht'⟩
      by_contra h3
      have h4 := ha (not_lt.mp h3)
      rw [ht'] at h4
      exact absurd hs.2 (not_lt.mpr h4)
    rw [Fin.card_Ici] at h1
    rw [Fin.card_Ioi] at h2
    omega
  · have h1 : (Finset.Iic t).card ≤ (S.filter (fun s => s ≤ a t)).card := by
      apply Finset.card_le_card_of_injOn a
      · intro t' ht'
        have h2 : a t' ≤ a t := ha (Finset.mem_Iic.mp (Finset.mem_coe.mp ht'))
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(haS t').resolve_right ?_, h2⟩)
        intro h4
        rw [h4] at h2
        exact absurd hjx (not_lt.mpr h2)
      · intro t1 ht1 t2 _ h12
        rcases hai t1 t2 h12 with h4 | h4
        · exfalso
          have h2 : a t1 ≤ a t := ha (Finset.mem_Iic.mp (Finset.mem_coe.mp ht1))
          rw [h4] at h2
          exact absurd hjx (not_lt.mpr h2)
        · exact h4
    have h2 : (S.filter (fun s => s ≤ a t)).card ≤ (Finset.Iio t).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := b))
      intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨t', ht'⟩ := hSb s hs.1
      refine Finset.mem_image.mpr ⟨t', Finset.mem_Iio.mpr ?_, ht'⟩
      by_contra h3
      have h4 := hb (not_lt.mp h3)
      rw [ht'] at h4
      exact absurd (lt_of_lt_of_le hlt h4) (not_lt.mpr hs.2)
    rw [Fin.card_Iic] at h1
    rw [Fin.card_Iio] at h2
    omega

/-- The minimal choice of `S`: the permutation `τ_S` contains exactly one of `p` and its reverse. -/
lemma core {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (σ : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin k)) (h : ℕ → ℤ)
    (hh : (∀ i, h i = (i : ℤ)) ∨ (∀ i, h i = -(i : ℤ)))
    (A : Finset (Fin n)) (hAk : A.card ≤ k) (j : Fin n) (hjA : j ∉ A)
    (J : Fin k → Fin n) (hJ : StrictMono J) (hJA : ∀ t, J t ∉ A)
    (hJh : ∀ t t' : Fin k, σ (J t) < σ (J t') ↔ h t < h t')
    (hpos : ∀ s ∈ A, ∀ t, s < J t ↔ s < j)
    (hval : ∀ s ∈ A, ∀ t, σ s < σ (J t) ↔ σ s < σ j)
    (hA : Occ σ h j A p) :
    ∃ τ : Equiv.Perm (Fin n), (∀ q : Equiv.Perm (Fin k), Contains τ q → Contains σ q) ∧
      ((Contains τ p ∧ ¬ Contains τ (reversePattern p)) ∨
        (¬ Contains τ p ∧ Contains τ (reversePattern p))) := by
  classical
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image
    (A.powerset.filter (fun S => Occ σ h j S p ∨ Occ σ h j S (reversePattern p))) Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self A, Or.inl hA⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hSA, hSo⟩ := hS
  have hjS : j ∉ S := fun h1 => hjA (hSA h1)
  have hfull : ∀ q : Equiv.Perm (Fin k), (q = p ∨ q = reversePattern p) →
      ∀ a : Fin k → Fin n, Monotone a → (∀ t, a t ∈ S ∨ a t = j) →
      (∀ t t', a t = a t' → a t = j ∨ t = t') →
      (∀ t t', q t < q t' ↔ (σ (a t) < σ (a t') ∨ (a t = a t' ∧ h t < h t'))) →
      ∀ s ∈ S, ∃ t, a t = s := by
    intro q hq a h1 h2 h3 h4 s hs
    by_contra hne
    have hocc : Occ σ h j (S.erase s) q := by
      refine ⟨a, h1, fun t => ?_, h3, h4⟩
      rcases h2 t with h5 | h5
      · exact Or.inl (Finset.mem_erase.mpr ⟨fun h6 => hne ⟨t, h6⟩, h5⟩)
      · exact Or.inr h5
    have hor : Occ σ h j (S.erase s) p ∨ Occ σ h j (S.erase s) (reversePattern p) := by
      rcases hq with hq | hq
      · left
        rw [← hq]
        exact hocc
      · right
        rw [← hq]
        exact hocc
    have h5 := hmin (S.erase s) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset s S).trans hSA), hor⟩)
    have h6 := Finset.card_erase_lt_of_mem hs
    omega
  have hnot : ¬ (Occ σ h j S p ∧ Occ σ h j S (reversePattern p)) := by
    rintro ⟨⟨a, ha1, ha2, ha3, ha4⟩, ⟨b, hb1, hb2, hb3, hb4⟩⟩
    have haf := hfull p (Or.inl rfl) a ha1 ha2 ha3 ha4
    have hbf := hfull _ (Or.inr rfl) b hb1 hb2 hb3 hb4
    have hab : a = b := by
      funext t
      exact le_antisymm (le_of_full S j b a hb1 ha1 hb2 ha2 hb3 ha3 hbf haf t)
        (le_of_full S j a b ha1 hb1 ha2 hb2 ha3 hb3 haf hbf t)
    rw [← hab] at hb4
    exact not_same_order hk p (fun t t' => (ha4 t t').trans (hb4 t t').symm)
  obtain ⟨τ, hτ⟩ := realize (k := k) σ h hh j S hjS (by
    have := Finset.card_le_card hSA
    omega)
  refine ⟨τ, fun q hq =>
    occ_contains σ h j A S hSA J hJ hJA hJh hjA hpos hval q ((hτ q).mp hq), ?_⟩
  rw [hτ, hτ]
  tauto

/-! ### A long monotone sequence in one cell -/

/-- A weak form of the Erdős–Szekeres theorem. -/
lemma es {n : ℕ} (g : Fin n → Fin n) (hg : Function.Injective g) :
    ∀ (N a b : ℕ), a + b = N → ∀ F : Finset (Fin n), 2 ^ N ≤ F.card →
      (∃ t ⊆ F, t.card = a ∧ ∀ x ∈ t, ∀ y ∈ t, x < y → g x < g y) ∨
      (∃ t ⊆ F, t.card = b ∧ ∀ x ∈ t, ∀ y ∈ t, x < y → g y < g x) := by
  classical
  intro N
  induction N with
  | zero =>
    intro a b hab F _
    left
    refine ⟨∅, Finset.empty_subset F, ?_, ?_⟩
    · rw [Finset.card_empty]
      omega
    · intro x hx
      exact absurd hx (Finset.notMem_empty x)
  | succ N ih =>
    intro a b hab F hF
    rcases Nat.eq_zero_or_pos a with ha | ha
    · left
      refine ⟨∅, Finset.empty_subset F, ?_, ?_⟩
      · rw [Finset.card_empty, ha]
      · intro x hx
        exact absurd hx (Finset.notMem_empty x)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · right
      refine ⟨∅, Finset.empty_subset F, ?_, ?_⟩
      · rw [Finset.card_empty, hb]
      · intro x hx
        exact absurd hx (Finset.notMem_empty x)
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hpow : 0 < 2 ^ N := by positivity
    rw [pow_succ] at hF
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxF, hxmin⟩ := Finset.exists_min_image F id hne
    have h1 : ((F.erase x).filter (fun y => g x < g y)).card +
        ((F.erase x).filter (fun y => ¬ g x < g y)).card = (F.erase x).card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : (F.erase x).card = F.card - 1 := Finset.card_erase_of_mem hxF
    have h3 : 2 ^ N ≤ ((F.erase x).filter (fun y => g x < g y)).card ∨
        2 ^ N ≤ ((F.erase x).filter (fun y => ¬ g x < g y)).card := by
      omega
    have hgt : ∀ y ∈ F.erase x, x < y := by
      intro y hy
      have h4 := hxmin y (Finset.mem_of_mem_erase hy)
      exact lt_of_le_of_ne h4 (Finset.ne_of_mem_erase hy).symm
    rcases h3 with h3 | h3
    · rcases ih a (b + 1) (by omega) _ h3 with ⟨t, htF, htc, ht⟩ | ⟨t, htF, htc, ht⟩
      · left
        have hxt : ∀ y ∈ t, x < y ∧ g x < g y := fun y hy =>
          ⟨hgt y (Finset.mem_filter.mp (htF hy)).1, (Finset.mem_filter.mp (htF hy)).2⟩
        have hxt' : x ∉ t := fun h4 => absurd (hxt x h4).1 (lt_irrefl _)
        refine ⟨insert x t, ?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with h4 | h4
          · rw [h4]
            exact hxF
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (htF h4)).1
        · rw [Finset.card_insert_of_notMem hxt', htc]
        · intro y hy z hz hyz
          rcases Finset.mem_insert.mp hy with h4 | h4
          · rcases Finset.mem_insert.mp hz with h5 | h5
            · rw [h4, h5] at hyz
              exact absurd hyz (lt_irrefl _)
            · rw [h4]
              exact (hxt z h5).2
          · rcases Finset.mem_insert.mp hz with h5 | h5
            · rw [h5] at hyz
              exact absurd hyz (lt_asymm (hxt y h4).1)
            · exact ht y h4 z h5 hyz
      · right
        exact ⟨t, fun y hy => Finset.mem_of_mem_erase (Finset.mem_filter.mp (htF hy)).1, htc, ht⟩
    · rcases ih (a + 1) b (by omega) _ h3 with ⟨t, htF, htc, ht⟩ | ⟨t, htF, htc, ht⟩
      · left
        exact ⟨t, fun y hy => Finset.mem_of_mem_erase (Finset.mem_filter.mp (htF hy)).1, htc, ht⟩
      · right
        have hxt : ∀ y ∈ t, x < y ∧ g y < g x := by
          intro y hy
          have h4 := Finset.mem_filter.mp (htF hy)
          have h5 := hgt y h4.1
          exact ⟨h5, lt_of_le_of_ne (not_lt.mp h4.2) (fun h6 => h5.ne (hg h6).symm)⟩
        have hxt' : x ∉ t := fun h4 => absurd (hxt x h4).1 (lt_irrefl _)
        refine ⟨insert x t, ?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with h4 | h4
          · rw [h4]
            exact hxF
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (htF h4)).1
        · rw [Finset.card_insert_of_notMem hxt', htc]
        · intro y hy z hz hyz
          rcases Finset.mem_insert.mp hy with h4 | h4
          · rcases Finset.mem_insert.mp hz with h5 | h5
            · rw [h4, h5] at hyz
              exact absurd hyz (lt_irrefl _)
            · rw [h4]
              exact (hxt z h5).2
          · rcases Finset.mem_insert.mp hz with h5 | h5
            · rw [h5] at hyz
              exact absurd hyz (lt_asymm (hxt y h4).1)
            · exact ht y h4 z h5 hyz

/-- Many points of `σ` lie in one cell of the grid cut out by the points over `A`. -/
lemma exists_cell {n k : ℕ} (hn : k + 16 ^ k < n) (σ : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (hAk : A.card ≤ k) :
    ∃ F : Finset (Fin n), 4 ^ k < F.card ∧ ∃ Y Z : Finset (Fin n), ∀ x ∈ F, x ∉ A ∧
      (∀ s ∈ A, s < x ↔ s ∈ Y) ∧ (∀ s ∈ A, σ s < σ x ↔ s ∈ Z) := by
  classical
  have hcardt : (A.powerset ×ˢ A.powerset).card * 4 ^ k < (Aᶜ).card := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]
    have h1 : 2 ^ A.card ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hAk
    have h2 : 2 ^ A.card * 2 ^ A.card * 4 ^ k ≤ 2 ^ k * 2 ^ k * 4 ^ k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h1)
    have h3 : 2 ^ k * 2 ^ k * 4 ^ k = 16 ^ k := by
      have h4 : (16 : ℕ) = 2 * 2 * 4 := by norm_num
      rw [h4, mul_pow, mul_pow]
    calc 2 ^ A.card * 2 ^ A.card * 4 ^ k ≤ 2 ^ k * 2 ^ k * 4 ^ k := h2
      _ = 16 ^ k := h3
      _ < n - A.card := by omega
  obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun x => (A.filter (fun s => s < x), A.filter (fun s => σ s < σ x)))
    (s := Aᶜ) (t := A.powerset ×ˢ A.powerset) (n := 4 ^ k)
    (fun x _ => Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩) hcardt
  refine ⟨_, hy, y.1, y.2, ?_⟩
  intro x hx
  rw [Finset.mem_filter, Finset.mem_compl] at hx
  obtain ⟨hxA, hxy⟩ := hx
  have hY : A.filter (fun s => s < x) = y.1 := congrArg Prod.fst hxy
  have hZ : A.filter (fun s => σ s < σ x) = y.2 := congrArg Prod.snd hxy
  refine ⟨hxA, fun s hs => ?_, fun s hs => ?_⟩
  · rw [← hY, Finset.mem_filter]
    exact ⟨fun h1 => ⟨hs, h1⟩, fun h1 => h1.2⟩
  · rw [← hZ, Finset.mem_filter]
    exact ⟨fun h1 => ⟨hs, h1⟩, fun h1 => h1.2⟩

/-- A monotone sequence of `k` points of `σ` in one cell of the grid cut out by `A`. -/
lemma exists_run {n k : ℕ} (hk : 0 < k) (hn : k + 16 ^ k < n) (σ : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (hAk : A.card ≤ k) :
    ∃ (h : ℕ → ℤ) (j : Fin n) (J : Fin k → Fin n),
      ((∀ i, h i = (i : ℤ)) ∨ (∀ i, h i = -(i : ℤ))) ∧ j ∉ A ∧ StrictMono J ∧
      (∀ t, J t ∉ A) ∧ (∀ t t' : Fin k, σ (J t) < σ (J t') ↔ h t < h t') ∧
      (∀ s ∈ A, ∀ t, s < J t ↔ s < j) ∧ (∀ s ∈ A, ∀ t, σ s < σ (J t) ↔ σ s < σ j) := by
  obtain ⟨F, hF, Y, Z, hYZ⟩ := exists_cell hn σ A hAk
  have hpow : 2 ^ (2 * k) = 4 ^ k := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul]
  have hmain : ∀ (t : Finset (Fin n)) (htF : t ⊆ F) (htc : t.card = k) (h : ℕ → ℤ)
      (_ : (∀ i, h i = (i : ℤ)) ∨ (∀ i, h i = -(i : ℤ)))
      (_ : ∀ i i' : Fin k, σ (t.orderEmbOfFin htc i) < σ (t.orderEmbOfFin htc i') ↔ h i < h i'),
      ∃ (h : ℕ → ℤ) (j : Fin n) (J : Fin k → Fin n),
      ((∀ i, h i = (i : ℤ)) ∨ (∀ i, h i = -(i : ℤ))) ∧ j ∉ A ∧ StrictMono J ∧
      (∀ t, J t ∉ A) ∧ (∀ t t' : Fin k, σ (J t) < σ (J t') ↔ h t < h t') ∧
      (∀ s ∈ A, ∀ t, s < J t ↔ s < j) ∧ (∀ s ∈ A, ∀ t, σ s < σ (J t) ↔ σ s < σ j) := by
    intro t htF htc h hh hcmp
    have hJF : ∀ i, t.orderEmbOfFin htc i ∈ F := fun i => htF (Finset.orderEmbOfFin_mem t htc i)
    refine ⟨h, t.orderEmbOfFin htc ⟨0, hk⟩, fun i => t.orderEmbOfFin htc i, hh,
      (hYZ _ (hJF _)).1, (t.orderEmbOfFin htc).strictMono, fun i => (hYZ _ (hJF i)).1, hcmp, ?_, ?_⟩
    · intro s hs i
      exact ((hYZ _ (hJF i)).2.1 s hs).trans ((hYZ _ (hJF ⟨0, hk⟩)).2.1 s hs).symm
    · intro s hs i
      exact ((hYZ _ (hJF i)).2.2 s hs).trans ((hYZ _ (hJF ⟨0, hk⟩)).2.2 s hs).symm
  rcases es σ σ.injective (2 * k) k k (by omega) F (by rw [hpow]; exact hF.le) with
    ⟨t, htF, htc, ht⟩ | ⟨t, htF, htc, ht⟩
  · refine hmain t htF htc (fun i => (i : ℤ)) (Or.inl fun _ => rfl) ?_
    have hm : StrictMono (fun i => σ (t.orderEmbOfFin htc i)) := fun i i' hii =>
      ht _ (Finset.orderEmbOfFin_mem t htc i) _ (Finset.orderEmbOfFin_mem t htc i')
        ((t.orderEmbOfFin htc).strictMono hii)
    intro i i'
    refine hm.lt_iff_lt.trans ?_
    rw [Fin.lt_def]
    show (i : ℕ) < (i' : ℕ) ↔ ((i : ℕ) : ℤ) < ((i' : ℕ) : ℤ)
    omega
  · refine hmain t htF htc (fun i => -(i : ℤ)) (Or.inr fun _ => rfl) ?_
    have hm : StrictAnti (fun i => σ (t.orderEmbOfFin htc i)) := fun i i' hii =>
      ht _ (Finset.orderEmbOfFin_mem t htc i) _ (Finset.orderEmbOfFin_mem t htc i')
        ((t.orderEmbOfFin htc).strictMono hii)
    intro i i'
    refine hm.lt_iff_gt.trans ?_
    rw [Fin.lt_def]
    show (i' : ℕ) < (i : ℕ) ↔ -((i : ℕ) : ℤ) < -((i' : ℕ) : ℤ)
    omega

/-! ### The game -/

lemma mem_avoiding {n k : ℕ} {X : Set (Equiv.Perm (Fin n))} {p : Equiv.Perm (Fin k)}
    {σ : Equiv.Perm (Fin n)} : σ ∈ avoiding X p ↔ σ ∈ X ∧ ¬ Contains σ p := Iff.rfl

/-- If `p` is legal in the position given by a reverse-closed set `P`, then so is the reverse of `p`
after `p` has been played. -/
lemma key {n k : ℕ} (hk : 2 ≤ k) (hn : k + 16 ^ k < n) (P : Finset (Equiv.Perm (Fin k)))
    (hP : ∀ q ∈ P, reversePattern q ∈ P) (p : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ q ∈ P, ¬ Contains σ q) (hp : Contains σ p) :
    ∃ τ : Equiv.Perm (Fin n), (∀ q ∈ P, ¬ Contains τ q) ∧ ¬ Contains τ p ∧
      Contains τ (reversePattern p) := by
  classical
  obtain ⟨f, hf, hfp⟩ := hp
  have hAk : (Finset.univ.image f).card ≤ k := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨h, j, J, hh, hjA, hJ, hJA, hJh, hpos, hval⟩ :=
    exists_run (by omega) hn σ (Finset.univ.image f) hAk
  have hocc : Occ σ h j (Finset.univ.image f) p := by
    refine ⟨f, hf.monotone, fun t => Or.inl (Finset.mem_image_of_mem f (Finset.mem_univ t)),
      fun t t' htt => Or.inr (hf.injective htt), fun t t' => (hfp t t').trans ?_⟩
    constructor
    · exact Or.inl
    · rintro (h1 | ⟨h1, h2⟩)
      · exact h1
      · rw [hf.injective h1] at h2
        exact absurd h2 (lt_irrefl _)
  have h2k : 2 * k ≤ n := by
    have h1 : k < 16 ^ k := Nat.lt_pow_self (by norm_num)
    omega
  obtain ⟨τ, hτ1, hτ2⟩ := core hk h2k σ p h hh (Finset.univ.image f) hAk j hjA J hJ hJA hJh
    hpos hval hocc
  rcases hτ2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨reversePattern τ, fun q hq hc => ?_, fun hc => ?_, contains_reverse h1⟩
    · have h3 := contains_reverse hc
      rw [reversePattern_reversePattern] at h3
      exact hσ _ (hP q hq) (hτ1 _ h3)
    · have h3 := contains_reverse hc
      rw [reversePattern_reversePattern] at h3
      exact h2 h3
  · exact ⟨τ, fun q hq hc => hσ q hq (hτ1 q hc), h1, h2⟩

/-- The reverse strategy wins from every position given by a reverse-closed set of patterns. -/
lemma reverse_wins {n k : ℕ} (hk : 2 ≤ k) (hn : k + 16 ^ k < n) :
    ∀ (m : ℕ) (P : Finset (Equiv.Perm (Fin k))), (∀ q ∈ P, reversePattern q ∈ P) →
      Fintype.card (Equiv.Perm (Fin k)) - P.card = m →
      ReverseStrategyWins n k {σ | ∀ q ∈ P, ¬ Contains σ q} := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro P hP hm
    refine ReverseStrategyWins.intro _ ?_ ?_
    · rintro p ⟨σ, hσ, hp⟩
      obtain ⟨τ, h1, h2, h3⟩ := key hk hn P hP p σ (Set.mem_ofPred.mp hσ) hp
      exact ⟨τ, mem_avoiding.mpr ⟨Set.mem_ofPred.mpr h1, h2⟩, h3⟩
    · rintro p ⟨σ, hσ, hp⟩
      have hpP : p ∉ P := fun h1 => Set.mem_ofPred.mp hσ p h1 hp
      have heq : avoiding (avoiding {σ : Equiv.Perm (Fin n) | ∀ q ∈ P, ¬ Contains σ q} p)
          (reversePattern p) =
          {σ | ∀ q ∈ insert p (insert (reversePattern p) P), ¬ Contains σ q} := by
        ext τ
        rw [mem_avoiding, mem_avoiding, Set.mem_ofPred, Set.mem_ofPred]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩ q hq
          rcases Finset.mem_insert.mp hq with h4 | h4
          · rw [h4]
            exact h2
          · rcases Finset.mem_insert.mp h4 with h5 | h5
            · rw [h5]
              exact h3
            · exact h1 q h5
        · intro h1
          refine ⟨⟨fun q hq => h1 q ?_, h1 p ?_⟩, h1 _ ?_⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rw [heq]
      have hlt : P.card < (insert p (insert (reversePattern p) P)).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨fun q hq => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq), fun h1 => hpP ?_⟩
        rw [h1]
        exact Finset.mem_insert_self _ _
      have hle : (insert p (insert (reversePattern p) P)).card ≤
          Fintype.card (Equiv.Perm (Fin k)) := Finset.card_le_univ _
      refine ih _ ?_ (insert p (insert (reversePattern p) P)) ?_ rfl
      · omega
      · intro q hq
        rcases Finset.mem_insert.mp hq with h4 | h4
        · rw [h4]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp h4 with h5 | h5
          · rw [h5, reversePattern_reversePattern]
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hP q h5))

theorem reverse_strategy_wins_of_large {n k : ℕ} (hk : 2 ≤ k) (hn : k + 16 ^ k < n) :
    ReverseStrategyWins n k Set.univ := by
  have h := reverse_wins (n := n) (k := k) hk hn _ ∅
    (fun q hq => absurd hq (Finset.notMem_empty q)) rfl
  have huniv : {σ : Equiv.Perm (Fin n) |
      ∀ q ∈ (∅ : Finset (Equiv.Perm (Fin k))), ¬ Contains σ q} = Set.univ :=
    Set.eq_univ_of_forall fun _ =>
      Set.mem_ofPred.mpr fun q hq => absurd hq (Finset.notMem_empty q)
  rw [huniv] at h
  exact h

/-- A position from which the reverse strategy wins is a `P`-position. -/
theorem isPPosition_of_reverse {n k : ℕ} {X : Set (Equiv.Perm (Fin n))}
    (h : ReverseStrategyWins n k X) : IsPPosition n k X := by
  induction h with
  | intro X hlegal hrec ih =>
    refine IsPPosition.intro X ?_
    rintro Y ⟨p, hp, rfl⟩
    refine IsNPosition.intro _ (avoiding (avoiding X p) (reversePattern p)) ?_ (ih p hp)
    exact ⟨reversePattern p, hlegal p hp, rfl⟩

theorem second_player_wins_of_large (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ :=
  ⟨k + 16 ^ k + 1, fun _ hn =>
    isPPosition_of_reverse (reverse_strategy_wins_of_large (by omega) (by omega))⟩

theorem solution : type_of% @Arxiv.«2603.16004».reverse_strategy_wins := by
  intro k hk
  exact ⟨k + 16 ^ k + 1, fun n hn => reverse_strategy_wins_of_large (by omega) (by omega)⟩

end Swarm
