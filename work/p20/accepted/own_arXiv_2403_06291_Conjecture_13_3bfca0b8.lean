import Mathlib

namespace Swarm

open Finset

/-- The join `G ∨ H`: the disjoint union of `G` and `H` together with all edges between them. -/
def join {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ completeBipartiteGraph V W

/-- `G` is `m`-choosable: for every assignment `L` of lists (finite sets of colours) of size exactly
`m` to the vertices there is a proper colouring `f` with `f v ∈ L v` for every vertex `v`. -/
def IsChoosable {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = m) →
    ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v

/-- The list chromatic number: the smallest `m` such that `G` is `m`-choosable. -/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {m | IsChoosable G m}

/-- The graph `K_p ∨ K_{a,b}` (for `p = 0` this is `K_{a,b}`). -/
def joinGraph (p a b : ℕ) : SimpleGraph (Fin p ⊕ (Fin a ⊕ Fin b)) :=
  join (⊤ : SimpleGraph (Fin p)) (completeBipartiteGraph (Fin a) (Fin b))

/-- The generalized Ohba number `τ_s(a,b)` of `K_{a,b}`: the smallest integer `p ≥ 0` such that
`χ_ℓ(K_p ∨ K_{a,b}) - χ(K_p ∨ K_{a,b}) ≤ s` (difference taken in the integers). -/
noncomputable def tau (s a b : ℕ) : ℕ :=
  sInf {p : ℕ | (listChromaticNumber (joinGraph p a b) : ℤ)
    - ((joinGraph p a b).chromaticNumber.toNat : ℤ) ≤ (s : ℤ)}

/-- Conjecture 13 of Cano, Gutknecht, Kappaganthula, Miller, Mudrock and Thornburgh, "On the Ohba
Number and Generalized Ohba Numbers of Complete Bipartite Graphs" (arXiv:2403.06291): for every
natural number `l ≥ 1` and every nonnegative integer `s`, `τ_s(s+2,b) = l` if and only if
`C(l+s+1,l) (l+s+1)^(s+1) ≤ b ≤ C(l+s+2,l+1) (l+s+2)^(s+1) - 1`.
As in the paper, `τ_s(a,b)` is considered for `a ≤ b`, i.e. `s + 2 ≤ b`. -/
def Statement : Prop :=
  ∀ l s b : ℕ, 1 ≤ l → s + 2 ≤ b →
    (tau s (s + 2) b = l ↔
      (l + s + 1).choose l * (l + s + 1) ^ (s + 1) ≤ b ∧
        b ≤ (l + s + 2).choose (l + 1) * (l + s + 2) ^ (s + 1) - 1)

/-! ### Counting colour sets -/

lemma prod_bound {ι : Type*} [DecidableEq ι] (k : ℕ) (a r : ι → ℕ) (h : ∀ i, a i + r i = k)
    (S : Finset ι) : k ^ S.card * (k - ∑ i ∈ S, r i) ≤ (∏ i ∈ S, a i) * k := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi, sum_insert hi, prod_insert hi]
    have h1 : k * (k - (r i + ∑ j ∈ S, r j)) ≤ a i * (k - ∑ j ∈ S, r j) := by
      rcases le_total k (r i + ∑ j ∈ S, r j) with h2 | h2
      · simp [Nat.sub_eq_zero_of_le h2]
      · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h2
        have e1 : k - (r i + ∑ j ∈ S, r j) = c := by omega
        have e2 : k - ∑ j ∈ S, r j = r i + c := by omega
        have e3 : a i = (∑ j ∈ S, r j) + c := by have := h i; omega
        rw [e1, e2, e3]
        nth_rewrite 1 [hc]
        nlinarith [Nat.zero_le ((∑ j ∈ S, r j) * r i)]
    calc k ^ (S.card + 1) * (k - (r i + ∑ j ∈ S, r j))
        = k ^ S.card * (k * (k - (r i + ∑ j ∈ S, r j))) := by ring
      _ ≤ k ^ S.card * (a i * (k - ∑ j ∈ S, r j)) := Nat.mul_le_mul_left _ h1
      _ = a i * (k ^ S.card * (k - ∑ j ∈ S, r j)) := by ring
      _ ≤ a i * ((∏ i ∈ S, a i) * k) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- `B` is the set of colours of a system of distinct representatives of the `A i` and `C j`. -/
def IsImg {m n : ℕ} (A : Fin m → Finset ℕ) (C : Fin n → Finset ℕ) (B : Finset ℕ) : Prop :=
  B.card = m + n ∧ ∃ f : Fin m → ℕ, ∃ g : Fin n → ℕ, (∀ i, f i ∈ A i) ∧ (∀ j, g j ∈ C j) ∧
    B = univ.image f ∪ univ.image g

lemma count_base {m k : ℕ} (hk : 0 < k) (A : Fin (m + 1) → Finset ℕ) (hA : ∀ i, (A i).card = k)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (C : Fin 0 → Finset ℕ) (t : ℕ) (R : Finset ℕ)
    (hR : R.card + t = k) :
    ∃ F : Finset (Finset ℕ), k ^ m * t ≤ F.card ∧ ∀ B ∈ F, Disjoint B R ∧ IsImg A C B := by
  classical
  have key : ∀ f ∈ Fintype.piFinset (fun i => A i \ R), ∀ i, ∀ x, x ∈ univ.image f → x ∈ A i →
      x = f i := by
    intro f hf i x hx hxi
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    by_cases hij : j = i
    · rw [hij]
    · exact absurd hxi (disjoint_left.1 (hd j i hij)
        (mem_sdiff.1 (Fintype.mem_piFinset.1 hf j)).1)
  have hmem : ∀ f ∈ Fintype.piFinset (fun i => A i \ R), ∀ i, f i ∈ A i := fun f hf i =>
    (mem_sdiff.1 (Fintype.mem_piFinset.1 hf i)).1
  refine ⟨(Fintype.piFinset (fun i => A i \ R)).image (fun f => univ.image f), ?_, ?_⟩
  · rw [card_image_of_injOn, Fintype.card_piFinset]
    · have h1 := prod_bound k (fun i => (A i \ R).card) (fun i => (A i ∩ R).card)
        (fun i => by rw [card_sdiff_add_card_inter, hA]) univ
      have h2 : ∑ i, (A i ∩ R).card ≤ R.card := by
        rw [← card_biUnion]
        · exact card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)
        · intro i _ j _ hij
          exact (hd i j hij).mono inter_subset_left inter_subset_left
      rw [card_univ, Fintype.card_fin] at h1
      have h3 : k ^ (m + 1) * t ≤ (∏ i, (A i \ R).card) * k :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) h1
      refine le_of_mul_le_mul_right (a := k) ?_ hk
      calc k ^ m * t * k = k ^ (m + 1) * t := by ring
        _ ≤ _ := h3
    · intro f hf g hg hfg
      funext i
      refine key g hg i (f i) ?_ (hmem f hf i)
      have : univ.image f = univ.image g := hfg
      rw [← this]
      exact mem_image_of_mem _ (mem_univ _)
  · intro B hB
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hB
    refine ⟨?_, ?_, f, Fin.elim0, hmem f hf, fun j => j.elim0, by simp⟩
    · rw [disjoint_left]
      intro x hx
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx
      exact (mem_sdiff.1 (Fintype.mem_piFinset.1 hf j)).2
    · rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro i j hij
      by_contra hne
      exact disjoint_left.1 (hd i j hne) (hmem f hf i) (by rw [hij]; exact hmem f hf j)

/-- Main counting lemma: pairwise disjoint `k`-sets `A_0,...,A_m`, arbitrary `k`-sets
`C_1,...,C_n` and a set `R` of `k - t` forbidden colours leave at least `k^m * C(t,n+1)`
colour sets avoiding `R`. -/
lemma count {m k : ℕ} (hk : 0 < k) (A : Fin (m + 1) → Finset ℕ) (hA : ∀ i, (A i).card = k)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (n : ℕ) : ∀ (C : Fin n → Finset ℕ),
    (∀ j, (C j).card = k) → ∀ (t : ℕ) (R : Finset ℕ), R.card + t = k →
    ∃ F : Finset (Finset ℕ), k ^ m * t.choose (n + 1) ≤ F.card ∧
      ∀ B ∈ F, Disjoint B R ∧ IsImg A C B := by
  classical
  induction n with
  | zero =>
    intro C _ t R hR
    simpa using count_base hk A hA hd C t R hR
  | succ n ihn =>
    intro C hC t
    induction t with
    | zero => intro R _; exact ⟨∅, by simp, by simp⟩
    | succ t iht =>
      intro R hR
      obtain ⟨e, he, heR⟩ : ∃ e ∈ C 0, e ∉ R := by
        by_contra hcon
        push Not at hcon
        have := card_le_card (show C 0 ⊆ R from hcon)
        rw [hC] at this
        omega
      have hR' : (insert e R).card + t = k := by rw [card_insert_of_notMem heR]; omega
      obtain ⟨F1, h1, h1'⟩ := iht (insert e R) hR'
      obtain ⟨F2, h2, h2'⟩ := ihn (fun j => C j.succ) (fun j => hC _) t (insert e R) hR'
      have he1 : ∀ B ∈ F1, e ∉ B := fun B hB h =>
        disjoint_left.1 (h1' B hB).1 h (mem_insert_self _ _)
      have he2 : ∀ B ∈ F2, e ∉ B := fun B hB h =>
        disjoint_left.1 (h2' B hB).1 h (mem_insert_self _ _)
      refine ⟨F1 ∪ F2.image (insert e), ?_, ?_⟩
      · rw [card_union_of_disjoint, card_image_of_injOn, Nat.choose_succ_succ, mul_add, add_comm]
        · exact add_le_add h1 h2
        · intro B hB B' hB' h
          have h' : insert e B = insert e B' := h
          rw [← erase_insert (he2 B hB), h', erase_insert (he2 B' hB')]
        · rw [disjoint_left]
          intro B hB hB'
          obtain ⟨B', -, rfl⟩ := mem_image.1 hB'
          exact he1 _ hB (mem_insert_self _ _)
      · intro B hB
        rcases mem_union.1 hB with hB | hB
        · exact ⟨(h1' B hB).1.mono_right (subset_insert _ _), (h1' B hB).2⟩
        · obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
          obtain ⟨hdis, hcard, f, g, hf, hg, hfg⟩ := h2' B' hB'
          refine ⟨?_, ?_, f, Fin.cons e g, hf, ?_, ?_⟩
          · rw [disjoint_insert_left]
            exact ⟨heR, hdis.mono_right (subset_insert _ _)⟩
          · rw [card_insert_of_notMem (he2 B' hB'), hcard]; omega
          · intro j
            refine Fin.cases ?_ (fun j => ?_) j
            · simpa using he
            · simpa using hg j
          · rw [hfg]
            ext x
            simp only [mem_insert, mem_union, mem_image, mem_univ, true_and, Fin.exists_fin_succ,
              Fin.cons_zero, Fin.cons_succ]
            constructor
            · rintro (h | h | h)
              · exact Or.inr (Or.inl h.symm)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · rintro (h | h | h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr h)

lemma greedy (k n : ℕ) : ∀ (C : Fin n → Finset ℕ), (∀ j, (C j).card = k) → ∀ R : Finset ℕ,
    R.card + n ≤ k → ∃ g : Fin n → ℕ, (∀ j, g j ∈ C j) ∧ (∀ j, g j ∉ R) ∧ g.Injective := by
  classical
  induction n with
  | zero => intro C _ R _; exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ n ih =>
    intro C hC R hR
    obtain ⟨e, he, heR⟩ : ∃ e ∈ C 0, e ∉ R := by
      by_contra hcon
      push Not at hcon
      have := card_le_card (show C 0 ⊆ R from hcon)
      rw [hC] at this
      omega
    obtain ⟨g, hg, hgR, hinj⟩ := ih (fun j => C j.succ) (fun j => hC _) (insert e R)
      (by rw [card_insert_of_notMem heR]; omega)
    refine ⟨Fin.cons e g, ?_, ?_, ?_⟩
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simpa using he
      · simpa using hg j
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simpa using heR
      · simpa using fun h => hgR j (mem_insert_of_mem h)
    · rw [Fin.cons_injective_iff]
      refine ⟨?_, hinj⟩
      rintro ⟨j, hj⟩
      exact hgR j (by rw [hj]; exact mem_insert_self _ _)

/-! ### Choosability -/

lemma IsChoosable.mono {V : Type*} {G : SimpleGraph V} {m m' : ℕ} (h : IsChoosable G m)
    (hm : m ≤ m') : IsChoosable G m' := by
  intro L hL
  have : ∀ v, ∃ L' ⊆ L v, L'.card = m := fun v => exists_subset_card_eq (by rw [hL]; exact hm)
  choose L' h1 h2 using this
  obtain ⟨f, hf, hf'⟩ := h L' h2
  exact ⟨f, fun v => h1 v (hf v), hf'⟩

lemma exists_choosable {V : Type*} [Fintype V] (G : SimpleGraph V) : ∃ m, IsChoosable G m := by
  refine ⟨Fintype.card V, fun L hL => ?_⟩
  obtain ⟨g, h1, -, h3⟩ := greedy (Fintype.card V) (Fintype.card V)
    (fun j => L ((Fintype.equivFin V).symm j)) (fun j => hL _) ∅ (by simp)
  refine ⟨fun v => g (Fintype.equivFin V v), fun v => by simpa using h1 (Fintype.equivFin V v), ?_⟩
  intro u v huv h
  exact huv.ne ((Fintype.equivFin V).injective (h3 h))

lemma listChromaticNumber_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    listChromaticNumber G ≤ k ↔ IsChoosable G k :=
  ⟨fun h => IsChoosable.mono (Nat.sInf_mem (s := {m | IsChoosable G m}) (exists_choosable G)) h, fun h => Nat.sInf_le h⟩

lemma choosable_of_lt (p s b : ℕ) (hb : b < (p + s + 2).choose (p + 1) * (p + s + 2) ^ (s + 1)) :
    IsChoosable (joinGraph p (s + 2) b) (p + s + 2) := by
  classical
  intro L hL
  set k := p + s + 2 with hk
  set A : Fin (s + 1 + 1) → Finset ℕ := fun i => L (Sum.inr (Sum.inl i)) with hA
  set C : Fin p → Finset ℕ := fun j => L (Sum.inl j) with hC
  -- it suffices to colour the part `K_p` and the small side
  suffices H : ∃ f : Fin (s + 1 + 1) → ℕ, ∃ g : Fin p → ℕ, (∀ i, f i ∈ A i) ∧ (∀ j, g j ∈ C j) ∧
      g.Injective ∧ (∀ i j, f i ≠ g j) ∧
      ∀ y : Fin b, ∃ c ∈ L (Sum.inr (Sum.inr y)), c ∉ univ.image f ∪ univ.image g by
    obtain ⟨f, g, hf, hg, hinj, hfg, hy⟩ := H
    choose c hc hc' using hy
    have c1 : ∀ y i, f i ≠ c y := fun y i h => hc' y (by
      rw [← h]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    have c2 : ∀ y j, g j ≠ c y := fun y i h => hc' y (by
      rw [← h]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    refine ⟨Sum.elim g (Sum.elim f c), ?_, ?_⟩
    · rintro (j | i | y)
      · exact hg j
      · exact hf i
      · exact hc y
    · rintro (j | i | y) (j' | i' | y') h
      · simp only [Sum.elim_inl]
        intro h'
        have := hinj h'
        subst this
        exact h.ne rfl
      · exact (hfg _ _).symm
      · exact c2 _ _
      · exact hfg _ _
      · simp [joinGraph, join] at h
      · exact c1 _ _
      · exact (c2 _ _).symm
      · exact (c1 _ _).symm
      · simp [joinGraph, join] at h
  by_cases hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  · obtain ⟨F, hF, hF'⟩ := count (m := s + 1) (k := k) (by omega) A (fun i => hL _) hd p C
      (fun j => hL _) k ∅ (by simp)
    have hlt : (univ.image fun y : Fin b => L (Sum.inr (Sum.inr y))).card < F.card := by
      refine lt_of_le_of_lt card_image_le ?_
      rw [card_univ, Fintype.card_fin]
      refine lt_of_lt_of_le hb (le_of_eq_of_le ?_ hF)
      ring
    obtain ⟨B, hB, hB'⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨-, hcard, f, g, hf, hg, hfg⟩ := hF' B hB
    have hinj : Function.Injective (Sum.elim f g) := by
      rw [← Set.injOn_univ, ← coe_univ, ← card_image_iff]
      have : univ.image (Sum.elim f g) = B := by
        rw [hfg]; ext x; simp
      rw [this, hcard]; simp
    refine ⟨f, g, hf, hg, ?_, ?_, ?_⟩
    · intro j j' h
      have := @hinj (Sum.inr j) (Sum.inr j') h
      simpa using this
    · intro i j h
      have := @hinj (Sum.inl i) (Sum.inr j) h
      simp at this
    · intro y
      by_contra hcon
      push Not at hcon
      rw [← hfg] at hcon
      refine hB' (mem_image.2 ⟨y, mem_univ _, eq_of_subset_of_card_le hcon ?_⟩)
      rw [hcard, hL]; omega
  · push Not at hd
    obtain ⟨i, j, hij, hdis⟩ := hd
    obtain ⟨c, hci, hcj⟩ := not_disjoint_iff.1 hdis
    have hne : ∀ x, ∃ d, d ∈ A x ∧ (c ∈ A x → d = c) := by
      intro x
      by_cases hx : c ∈ A x
      · exact ⟨c, hx, fun _ => rfl⟩
      · obtain ⟨d, hd⟩ : (A x).Nonempty := card_pos.1 (by rw [hL]; omega)
        exact ⟨d, hd, fun h => absurd h hx⟩
    choose f hf hf' using hne
    have hfc : (univ.image f).card ≤ s + 1 := by
      have h1 : univ.image f = (univ.erase i).image f := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro ⟨a, rfl⟩
          by_cases ha : a = i
          · exact ⟨j, hij.symm, by rw [ha, hf' i hci, hf' j hcj]⟩
          · exact ⟨a, ha, rfl⟩
        · rintro ⟨a, -, h⟩; exact ⟨a, h⟩
      rw [h1]
      refine card_image_le.trans ?_
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨g, hg, hgR, hinj⟩ := greedy k p C (fun j => hL _) (univ.image f) (by omega)
    refine ⟨f, g, hf, hg, hinj, ?_, ?_⟩
    · intro a a' h
      exact hgR a' (by rw [← h]; exact mem_image_of_mem _ (mem_univ _))
    · intro y
      by_contra hcon
      push Not at hcon
      have h1 := card_le_card (show L (Sum.inr (Sum.inr y)) ⊆ _ from hcon)
      have h2 := card_union_le (univ.image f) (univ.image g)
      have h3 : (univ.image g).card ≤ p := card_image_le.trans (by simp)
      rw [hL] at h1
      omega

/-- The construction of Theorem 6 of the paper. -/
lemma not_choosable_of_le (p s b : ℕ)
    (hb : (p + s + 2).choose (p + 1) * (p + s + 2) ^ (s + 1) ≤ b) :
    ¬ IsChoosable (joinGraph p (s + 2) b) (p + s + 2) := by
  classical
  intro H
  set k := p + s + 2 with hk
  let A : ℕ → Finset ℕ := fun i => Ico (i * k) (i * k + k)
  have hA : ∀ i, (A i).card = k := fun i => by simp [A]
  have hd : ∀ i j x, x ∈ A i → x ∈ A j → i = j := by
    intro i j x hi hj
    have hkpos : 0 < k := by omega
    have e : ∀ i, x ∈ A i → x / k = i := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Ico.1 hi
      exact Nat.div_eq_of_lt_le h1 (by rw [add_mul, one_mul]; exact h2)
    rw [← e i hi, ← e j hj]
  let P := (powersetCard (p + 1) (A 0)) ×ˢ
    (Fintype.piFinset (fun i : Fin (s + 1) => A (i.val + 1)))
  let Φ : Finset ℕ × (Fin (s + 1) → ℕ) → Finset ℕ := fun q => q.1 ∪ univ.image q.2
  let F := P.image Φ
  have hFb : F.card ≤ b := by
    refine le_trans card_image_le (le_trans (le_of_eq ?_) hb)
    simp [P, card_product, Fintype.card_piFinset, hA]
  have hFk : ∀ B ∈ F, B.card = k := by
    intro B hB
    obtain ⟨⟨I, h⟩, hq, rfl⟩ := mem_image.1 hB
    obtain ⟨hI, hh⟩ := mem_product.1 hq
    obtain ⟨hI1, hI2⟩ := mem_powersetCard.1 hI
    have hh' := Fintype.mem_piFinset.1 hh
    simp only at hh' hI1 hI2
    change (I ∪ univ.image h).card = k
    rw [card_union_of_disjoint, card_image_of_injective, hI2, card_univ, Fintype.card_fin]
    · omega
    · intro i j hij
      have := hd _ _ _ (hh' i) (by rw [hij]; exact hh' j)
      exact Fin.ext (by omega)
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx'
      have := hd _ _ _ (hI1 hx) (hh' j)
      omega
  have hPne : P.Nonempty := by
    refine Nonempty.product (powersetCard_nonempty.2 (by rw [hA]; omega)) ?_
    exact Fintype.piFinset_nonempty.2 fun i => card_pos.1 (by rw [hA]; omega)
  have : Nonempty F := (hPne.image Φ).to_subtype
  obtain ⟨φ⟩ : Nonempty (F ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hFb)
  have hsurj := Function.invFun_surjective φ.injective
  let ψ : Fin b → F := Function.invFun φ
  obtain ⟨f, hf, hadj⟩ := H (Sum.elim (fun _ => A 0) (Sum.elim (fun i => A i.val)
    (fun y => (ψ y).1))) (by
      rintro (j | i | y)
      · exact hA _
      · exact hA _
      · exact hFk _ (ψ y).2)
  let w : Option (Fin p) → Fin p ⊕ (Fin (s + 2) ⊕ Fin b) := fun o =>
    o.elim (Sum.inr (Sum.inl 0)) Sum.inl
  have hw : Function.Injective (fun o => f (w o)) := by
    intro o o' h
    by_contra hne
    refine hadj (w o) (w o') ?_ h
    rcases o with _ | o <;> rcases o' with _ | o'
    · exact absurd rfl hne
    · simp [w, joinGraph, join]
    · simp [w, joinGraph, join]
    · have : o ≠ o' := fun h => hne (by rw [h])
      simpa [w, joinGraph, join] using this
  let I := univ.image (fun o => f (w o))
  let h : Fin (s + 1) → ℕ := fun i => f (Sum.inr (Sum.inl i.succ))
  have hmem : Φ (I, h) ∈ F := by
    refine mem_image_of_mem _ (mem_product.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩)
    · intro x hx
      obtain ⟨o, -, rfl⟩ := mem_image.1 hx
      rcases o with _ | o
      · simpa [w] using hf (Sum.inr (Sum.inl 0))
      · simpa [w] using hf (Sum.inl o)
    · change (univ.image (fun o => f (w o))).card = p + 1
      rw [card_image_of_injective _ hw]; simp
    · refine Fintype.mem_piFinset.2 fun i => ?_
      simpa using hf (Sum.inr (Sum.inl i.succ))
  obtain ⟨y, hy⟩ := hsurj ⟨_, hmem⟩
  have hy' : (ψ y).1 = I ∪ univ.image h := congrArg Subtype.val hy
  have h1 : f (Sum.inr (Sum.inr y)) ∈ I ∪ univ.image h := by
    rw [← hy']; exact hf (Sum.inr (Sum.inr y))
  rcases mem_union.1 h1 with h2 | h2
  · obtain ⟨o, -, ho⟩ := mem_image.1 h2
    refine hadj (w o) (Sum.inr (Sum.inr y)) ?_ ho
    rcases o with _ | o <;> simp [w, joinGraph, join]
  · obtain ⟨i, -, hi⟩ := mem_image.1 h2
    refine hadj (Sum.inr (Sum.inl i.succ)) (Sum.inr (Sum.inr y)) ?_ hi
    simp [joinGraph, join]

lemma chromaticNumber_joinGraph (p a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (joinGraph p a b).chromaticNumber = ((p + 2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · have c : (joinGraph p a b).Coloring (Fin p ⊕ Bool) :=
      SimpleGraph.Coloring.mk
        (Sum.elim Sum.inl (Sum.elim (fun _ => Sum.inr true) (fun _ => Sum.inr false))) (by
          rintro (j | i | y) (j' | i' | y') h <;> simp_all [joinGraph, join])
    have := c.colorable.chromaticNumber_le
    simpa using this
  · let φ : (⊤ : SimpleGraph (Fin p ⊕ Bool)) →g joinGraph p a b :=
      { toFun := Sum.elim Sum.inl (fun c => if c then Sum.inr (Sum.inl ⟨0, ha⟩)
          else Sum.inr (Sum.inr ⟨0, hb⟩))
        map_rel' := by
          rintro (j | c) (j' | c') h
          · simpa [joinGraph, join] using h
          · cases c' <;> simp [joinGraph, join]
          · cases c <;> simp [joinGraph, join]
          · cases c <;> cases c' <;> simp_all [joinGraph, join] }
    have := SimpleGraph.chromaticNumber_mono_of_hom φ
    rw [SimpleGraph.chromaticNumber_top] at this
    simpa using this

/-- The threshold: `K_p ∨ K_{s+2,b}` is `(p+s+2)`-choosable iff `b < T s p`. -/
def T (s p : ℕ) : ℕ := (p + s + 2).choose (p + 1) * (p + s + 2) ^ (s + 1)

lemma T_mono (s : ℕ) : Monotone (T s) := by
  refine monotone_nat_of_le_succ fun p => ?_
  unfold T
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) _)
  rw [show p + 1 + s + 2 = (p + s + 2) + 1 by omega, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

lemma gap_iff (s b p : ℕ) (hb : 0 < b) :
    ((listChromaticNumber (joinGraph p (s + 2) b) : ℤ)
      - ((joinGraph p (s + 2) b).chromaticNumber.toNat : ℤ) ≤ (s : ℤ)) ↔ b < T s p := by
  rw [chromaticNumber_joinGraph p (s + 2) b (by omega) hb, ENat.toNat_natCast]
  have h1 : ((listChromaticNumber (joinGraph p (s + 2) b) : ℤ) - ((p + 2 : ℕ) : ℤ) ≤ (s : ℤ)) ↔
      listChromaticNumber (joinGraph p (s + 2) b) ≤ p + s + 2 := by
    push_cast; omega
  rw [h1, listChromaticNumber_le_iff]
  constructor
  · intro h
    by_contra hlt
    exact not_choosable_of_le p s b (not_lt.1 hlt) h
  · exact choosable_of_lt p s b

theorem solution : Statement := by
  intro l s b hl hb
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
  have hset : tau s (s + 2) b = sInf {q | b < T s q} := by
    unfold tau
    congr 1
    ext q
    exact gap_iff s b q (by omega)
  have e1 : (p + 1 + s + 1).choose (p + 1) * (p + 1 + s + 1) ^ (s + 1) = T s p := by
    unfold T
    rw [show p + 1 + s + 1 = p + s + 2 by omega]
  have e2 : (p + 1 + s + 2).choose (p + 1 + 1) * (p + 1 + s + 2) ^ (s + 1) = T s (p + 1) := rfl
  have hpos : 0 < T s (p + 1) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos (by omega))
  rw [hset, e1, e2]
  constructor
  · intro h
    have hne : {q | b < T s q}.Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty.1 hcon, Nat.sInf_empty] at h
      omega
    have h1 : b < T s (p + 1) := by
      have := Nat.sInf_mem hne
      rw [h] at this
      exact this
    have h2 : ¬ b < T s p := fun h3 => by
      have : sInf {q | b < T s q} ≤ p := Nat.sInf_le h3
      omega
    omega
  · rintro ⟨h1, h2⟩
    have hm : b < T s (p + 1) := by omega
    apply le_antisymm (Nat.sInf_le hm)
    by_contra hcon
    have h3 : b < T s (sInf {q | b < T s q}) := Nat.sInf_mem (s := {q | b < T s q}) ⟨_, hm⟩
    have h4 := T_mono s (show sInf {q | b < T s q} ≤ p by omega)
    omega

end Swarm
