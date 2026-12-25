import Mathlib

namespace Swarm

open scoped Nat

/-- A class of finite labelled graphs: for each `n`, a set of graphs on `Fin n`. -/
abbrev GraphClass := ∀ n : ℕ, Set (SimpleGraph (Fin n))

/-- `C` is hereditary: closed under induced subgraphs and isomorphism, that is, under
pulling back along injections of the vertex sets. -/
def Hereditary (C : GraphClass) : Prop :=
  ∀ (m n : ℕ) (f : Fin m ↪ Fin n) (G : SimpleGraph (Fin n)), G ∈ C n → G.comap f ∈ C m

/-- `C` is small: `|C_n| ≤ n! c^n` for some constant `c` and all `n ≥ 1`. -/
def Small (C : GraphClass) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → (C n).ncard ≤ n ! * c ^ n

/-- The `r`-th power of `G`: distinct vertices are adjacent iff their distance is at most `r`
(`edist` is infinite between different components). -/
def power {V : Type*} (G : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ r
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `C^(r)`: the hereditary closure of the class of `r`-th powers of graphs in `C`. -/
def powerClass (C : GraphClass) (r : ℕ) : GraphClass := fun m =>
  {H | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n), G ∈ C n ∧ H = (power G r).comap f}

/-- Problem 8 of arXiv:2611.15299 (Sylvester, Zamaraev, Zhukovskii), answered affirmatively: for
every small hereditary class `C` and every `r`, the class `C^(r)` is small. -/
def Statement : Prop :=
  ∀ C : GraphClass, Hereditary C → Small C → ∀ r : ℕ, Small (powerClass C r)

/-- Theorem 1 of arXiv:2611.15299: every small hereditary class has linear neighbourhood
complexity. -/
def LinearNC : Prop :=
  ∀ C : GraphClass, Hereditary C → Small C → ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G ∈ C n → ∀ A : Finset (Fin n), A.Nonempty →
      (Set.range fun v : Fin n => {a | a ∈ A ∧ G.Adj v a}).ncard ≤ K * A.card

/-- Two binary relations on `Fin n`. -/
abbrev Q (n : ℕ) := Bool → Fin n → Fin n → Prop

/-- Induced substructure / relabelling. -/
def pull {m n : ℕ} (f : Fin m → Fin n) (p : Q n) : Q m := fun i a b => p i (f a) (f b)

/-- The orbit count. -/
lemma count {α T : Type*} [Finite α] [Fintype T] (n M c : ℕ) (E : Set α)
    (D : ∀ N, Set (Q N)) (hD : ∀ N, (D N).ncard ≤ N ! * c ^ N)
    (hDinv : ∀ N (σ : Equiv.Perm (Fin N)) p, p ∈ D N → pull σ p ∈ D N)
    (dec : ∀ N, (Fin n → Fin N) → T → Q N → α)
    (hdec : ∀ N (σ : Equiv.Perm (Fin N)) h t p, dec N (σ.symm ∘ h) t (pull σ p) = dec N h t p)
    (hE : ∀ H ∈ E, ∃ N ≤ M, ∃ h t, ∃ p ∈ D N,
      (∀ σ : Equiv.Perm (Fin N), σ ∘ h = h → pull σ p = p → σ = 1) ∧ dec N h t p = H) :
    E.ncard ≤ ∑ N ∈ Finset.range (M + 1), N ^ n * Fintype.card T * c ^ N := by
  classical
  let EN : ℕ → Set α := fun N => {H | ∃ h t, ∃ p ∈ D N,
      (∀ σ : Equiv.Perm (Fin N), σ ∘ h = h → pull σ p = p → σ = 1) ∧ dec N h t p = H}
  have hsub : E ⊆ ⋃ N ∈ Finset.range (M + 1), EN N := by
    intro H hH
    obtain ⟨N, hN, h⟩ := hE H hH
    simp only [Set.mem_iUnion]
    exact ⟨N, Finset.mem_range.2 (by omega), h⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun N _ => ?_))
  have key : (EN N).ncard * N ! ≤ (N ^ n * Fintype.card T * c ^ N) * N ! := by
    choose h t p hp hfree hH using fun H : EN N => H.2
    let Φ : EN N × Equiv.Perm (Fin N) → (Fin n → Fin N) × T × D N := fun x =>
      (x.2.symm ∘ h x.1, t x.1, ⟨pull x.2 (p x.1), hDinv N x.2 _ (hp x.1)⟩)
    have hΦ : Function.Injective Φ := by
      rintro ⟨H, σ⟩ ⟨H', τ⟩ hxy
      simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      have hHH : H = H' := by
        apply Subtype.ext
        rw [← hH H, ← hH H', ← hdec N σ (h H), ← hdec N τ (h H'), h1, h2, h3]
      subst hHH
      have hs : (τ * σ⁻¹ : Equiv.Perm (Fin N)) = 1 := by
        apply hfree H
        · funext a
          have := congrFun h1 a
          simp only [Function.comp] at this ⊢
          show τ (σ.symm (h H a)) = h H a
          rw [this]; simp
        · funext i a b
          have := congrFun (congrFun (congrFun h3 i) (σ.symm a)) (σ.symm b)
          simp only [pull, Equiv.apply_symm_apply] at this ⊢
          exact this.symm
      have : σ = τ := (mul_inv_eq_one.1 hs).symm
      rw [this]
    have hc := Nat.card_le_card_of_injective Φ hΦ
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_perm] at hc
    simp only [Nat.card_eq_fintype_card (α := T), Nat.card_eq_fintype_card (α := Fin N),
      Nat.card_eq_fintype_card (α := Fin n → Fin N), Fintype.card_fun, Fintype.card_fin] at hc
    have h2 : Nat.card (D N) ≤ N ! * c ^ N := hD N
    calc (EN N).ncard * N ! ≤ N ^ n * (Fintype.card T * Nat.card (D N)) := hc
      _ ≤ N ^ n * (Fintype.card T * (N ! * c ^ N)) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.factorial_pos N)

lemma pow_self_le (n : ℕ) : n ^ n ≤ n ! * 3 ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have h2 : Real.exp n ≤ 3 ^ n := by
    have : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; simp
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) n
  have h3 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have h4 := (div_le_iff₀ h3).1 (h1.trans h2)
  have : ((n ^ n : ℕ) : ℝ) ≤ ((n ! * 3 ^ n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

lemma sum_bound (n L t c : ℕ) (hn : 1 ≤ n) (hc : 1 ≤ c) :
    ∑ N ∈ Finset.range (L * n + 1), N ^ n * t ^ n * c ^ N
      ≤ n ! * (2 ^ L * 2 * L * 3 * t * c ^ L) ^ n := by
  have h1 : ∀ N ∈ Finset.range (L * n + 1),
      N ^ n * t ^ n * c ^ N ≤ (L * n) ^ n * t ^ n * c ^ (L * n) := by
    intro N hN
    have : N ≤ L * n := by have := Finset.mem_range.1 hN; omega
    gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : L * n + 1 ≤ 2 ^ (L * n) := Nat.lt_two_pow_self
  have h3 := pow_self_le n
  calc (L * n + 1) * ((L * n) ^ n * t ^ n * c ^ (L * n))
      ≤ 2 ^ (L * n) * ((L ^ n * (n ! * 3 ^ n)) * t ^ n * c ^ (L * n)) := by
        rw [mul_pow L n n]; gcongr
    _ ≤ 2 ^ (L * n) * ((L ^ n * (n ! * 3 ^ n)) * t ^ n * c ^ (L * n)) * 2 ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
    _ = _ := by simp only [mul_pow, pow_mul]; ring

/-- Smallness for classes of pairs of relations, for all `n`. -/
def SmallQ (D : ∀ N, Set (Q N)) : Prop := ∃ c : ℕ, 1 ≤ c ∧ ∀ N, (D N).ncard ≤ N ! * c ^ N

/-- The distance structure `(dist ≤ 1, dist ≤ m)` of a graph. -/
def S {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Q n :=
  fun i u v => G.edist u v ≤ ((if i then m else 1 : ℕ) : ℕ∞)

/-- Hereditary closure of the structures `(dist ≤ 1, dist ≤ m)`. -/
def D (C : GraphClass) (m : ℕ) : ∀ N, Set (Q N) := fun N =>
  {q | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (f : Fin N ↪ Fin n), G ∈ C n ∧ q = pull f (S G m)}

lemma D_pull {C : GraphClass} {m M N : ℕ} (f : Fin M ↪ Fin N) {p : Q N} (hp : p ∈ D C m N) :
    pull f p ∈ D C m M := by
  obtain ⟨n, G, g, hG, rfl⟩ := hp
  exact ⟨n, G, f.trans g, hG, rfl⟩

lemma S_symm {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (i : Bool) (u v : Fin n) :
    S G m i u v ↔ S G m i v u := by unfold S; rw [SimpleGraph.edist_comm]

/-- The doubling graph: a first-copy vertex sees the first copy by relation `false` and the
second copy by relation `true`. -/
def Gam {n N : ℕ} (p : Q N) (h : Fin n → Fin N) (t : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((t x = false ∧ p (t y) (h x) (h y)) ∨ (t y = false ∧ p (t x) (h y) (h x)))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The class of doubling graphs. -/
def E (C : GraphClass) (m : ℕ) : GraphClass := fun n =>
  {H | ∃ N, ∃ p ∈ D C m N, ∃ h t, H = Gam (n := n) p h t}

lemma E_her (C : GraphClass) (m : ℕ) : Hereditary (E C m) := by
  rintro a b f G ⟨N, p, hp, h, t, rfl⟩
  refine ⟨N, p, hp, h ∘ f, t ∘ f, ?_⟩
  ext x y
  simp [Gam]

lemma exists_enum {n : ℕ} (s : Set (Fin n)) :
    ∃ e : Fin s.ncard ↪ Fin n, Set.range e = s := by
  classical
  have e0 : Fin s.ncard ≃ s := (Finite.equivFinOfCardEq (α := s) rfl).symm
  exact ⟨e0.toEmbedding.trans (Function.Embedding.subtype _), by
    ext x; constructor
    · rintro ⟨a, rfl⟩; exact (e0 a).2
    · intro hx; exact ⟨e0.symm ⟨x, hx⟩, by simp⟩⟩

lemma E_small (C : GraphClass) (m : ℕ) (hD : SmallQ (D C m)) : Small (E C m) := by
  obtain ⟨c, hc, hD⟩ := hD
  refine ⟨2 ^ 1 * 2 * 1 * 3 * 2 * c ^ 1, fun n hn => ?_⟩
  have := count (T := Fin n → Bool) n (1 * n) c (E C m n) (D C m) hD
    (fun N σ p hp => D_pull σ.toEmbedding hp) (fun N h t p => Gam p h t)
    (by intro N σ h t p; ext x y; simp [Gam, pull]) (by
      rintro H ⟨N, p, hp, h, t, rfl⟩
      obtain ⟨e, he⟩ := exists_enum (Set.range h)
      have hx : ∀ x, ∃ y, e y = h x := fun x => by
        have : h x ∈ Set.range e := by rw [he]; exact ⟨x, rfl⟩
        exact this
      choose h' hh' using hx
      refine ⟨_, ?_, h', t, pull e p, D_pull e hp, ?_, ?_⟩
      · rw [← Set.image_univ, one_mul]
        refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
        simp [Set.ncard_univ]
      · intro σ hσ _
        ext y
        have : e y ∈ Set.range h := he.le ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := this
        have hy : h' x = y := e.injective (by rw [hh', hx])
        have := congrFun hσ x
        simp only [Function.comp, hy] at this
        simp [this]
      · ext x y; simp [Gam, pull, hh'])
  have h2 := sum_bound n 1 2 c hn hc
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact this.trans h2

/-- Splitting a distance bound. -/
lemma edist_succ {V : Type*} (G : SimpleGraph V) (m : ℕ) (a b : V) :
    G.edist a b ≤ ((m + 1 : ℕ) : ℕ∞) ↔ ∃ w, G.edist a w ≤ (m : ℕ∞) ∧ G.edist w b ≤ ((1 : ℕ) : ℕ∞) := by
  constructor
  · intro h
    have hr : G.Reachable a b := by
      apply SimpleGraph.reachable_of_edist_ne_top
      intro h'; rw [h'] at h; exact absurd h (by simp)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    have hl : p.length ≤ m + 1 := by rw [← hp] at h; exact_mod_cast h
    refine ⟨p.getVert m, ?_, ?_⟩
    · refine (SimpleGraph.edist_le (p.take m)).trans ?_
      have : (p.take m).length ≤ m := by simp [SimpleGraph.Walk.take_length]
      exact_mod_cast this
    · refine (SimpleGraph.edist_le (p.drop m)).trans ?_
      have : (p.drop m).length ≤ 1 := by simp [SimpleGraph.Walk.drop_length]; omega
      exact_mod_cast this
  · rintro ⟨w, h1, h2⟩
    refine (SimpleGraph.edist_triangle (v := w)).trans ?_
    push_cast
    exact add_le_add h1 (by simpa using h2)

/-- Decoding one more step of distance. -/
def dec (n N : ℕ) (h : Fin n → Fin N) (_ : Unit) (p : Q N) : Q n := fun i a b =>
  if i then ∃ w, p true (h a) w ∧ p false w (h b) else p false (h a) (h b)

lemma D_step (hNC : LinearNC) (C : GraphClass) (m : ℕ) (hD : SmallQ (D C m)) :
    SmallQ (D C (m + 1)) := by
  classical
  obtain ⟨K, hK⟩ := hNC (E C m) (E_her C m) (E_small C m hD)
  obtain ⟨c, hc, hD⟩ := hD
  refine ⟨2 ^ (2 * K + 1) * 2 * (2 * K + 1) * 3 * 1 * c ^ (2 * K + 1),
    Nat.succ_le_of_lt (by positivity), fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Q 0) := ⟨fun a b => by funext i x; exact x.elim0⟩
    simpa using Set.ncard_le_one_of_subsingleton (D C (m + 1) 0)
  have := count (T := Unit) n ((2 * K + 1) * n) c (D C (m + 1) n) (D C m) hD
    (fun N σ p hp => D_pull σ.toEmbedding hp) (dec n)
    (by
      intro N σ h t p; funext i a b
      cases i
      · simp [dec, pull]
      · simp only [dec, pull, ite_true, Function.comp, Equiv.apply_symm_apply]
        exact propext ⟨fun ⟨w, hw⟩ => ⟨σ w, hw⟩, fun ⟨w, hw⟩ => ⟨σ.symm w, by simpa using hw⟩⟩)
    (by
      rintro H ⟨N, G, f, hG, rfl⟩
      -- representatives of the joint traces
      let tr : Fin N → Bool → Fin n → Prop := fun w i a => S G m i w (f a)
      obtain ⟨W, hWs, hWb⟩ := (Set.surjOn_image tr (Set.range f)ᶜ).exists_bijOn_subset
      have hWcard : W.ncard ≤ 2 * K * n := by
        let e : Fin (N * 2) ≃ Fin N × Bool :=
          finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)
        let Γ := Gam (S G m) (fun x => (e x).1) (fun x => (e x).2)
        have hΓ : Γ ∈ E C m (N * 2) :=
          ⟨N, S G m, ⟨N, G, Function.Embedding.refl _, hG, rfl⟩, _, _, rfl⟩
        let A : Finset (Fin (N * 2)) :=
          Finset.univ.image fun x : Fin n × Bool => e.symm (f x.1, x.2)
        have hA : A.Nonempty := ⟨_, Finset.mem_image_of_mem _
          (Finset.mem_univ ((⟨0, hn⟩ : Fin n), true))⟩
        have hAc : A.card ≤ n * 2 := by
          refine Finset.card_image_le.trans ?_
          simp [Finset.card_univ]
        have h1 := hK _ Γ hΓ A hA
        have h2 : W.ncard ≤ (Set.range fun v => {a | a ∈ A ∧ Γ.Adj v a}).ncard := by
          refine Set.ncard_le_ncard_of_injOn (fun w => {a | a ∈ A ∧ Γ.Adj (e.symm (w, false)) a})
            (fun w _ => ⟨_, rfl⟩) ?_ (Set.toFinite _)
          intro w hw w' hw' hww
          apply hWb.injOn hw hw'
          have aux : ∀ w ∈ W, ∀ i a, tr w i a ↔
              e.symm (f a, i) ∈ {a | a ∈ A ∧ Γ.Adj (e.symm (w, false)) a} := by
            intro w hw i a
            have hne : w ≠ f a := fun h => hWs hw ⟨a, h.symm⟩
            have hmem : e.symm (f a, i) ∈ A :=
              Finset.mem_image_of_mem (fun x : Fin n × Bool => e.symm (f x.1, x.2))
                (Finset.mem_univ (a, i))
            simp only [Set.mem_ofPred_eq, hmem, true_and, Γ, Gam, Equiv.apply_symm_apply, tr, ne_eq,
              EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, hne, false_and, not_false_eq_true]
            constructor
            · exact Or.inl
            · rintro (h | ⟨h, h'⟩)
              · exact h
              · subst h; exact (S_symm _ _ _ _ _).1 h'
          funext i a
          have hww' : {a | a ∈ A ∧ Γ.Adj (e.symm (w, false)) a}
            = {a | a ∈ A ∧ Γ.Adj (e.symm (w', false)) a} := hww
          exact propext ((aux w hw i a).trans (by rw [hww']; exact (aux w' hw' i a).symm))
        calc W.ncard ≤ K * A.card := h2.trans h1
          _ ≤ K * (n * 2) := by gcongr
          _ = _ := by ring
      obtain ⟨e, he⟩ := exists_enum (Set.range f ∪ W)
      have hx : ∀ a, ∃ y, e y = f a := fun a => by
        have : f a ∈ Set.range e := by rw [he]; exact Or.inl ⟨a, rfl⟩
        exact this
      choose h hh using hx
      refine ⟨_, ?_, h, (), pull e (S G m), ⟨N, G, e, hG, rfl⟩, ?_, ?_⟩
      · refine (Set.ncard_union_le _ _).trans ?_
        have : (Set.range f).ncard ≤ n := by
          rw [← Set.image_univ]
          refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
          simp [Set.ncard_univ]
        calc _ ≤ n + 2 * K * n := by gcongr
          _ = _ := by ring
      · intro σ hσ hp
        have hfix : ∀ a, σ (h a) = h a := fun a => congrFun hσ a
        ext y
        by_cases hy : e y ∈ Set.range f
        · obtain ⟨a, ha⟩ := hy
          have : h a = y := e.injective (by rw [hh, ha])
          rw [← this, hfix]; rfl
        · have hyW : e y ∈ W := by
            have : e y ∈ Set.range f ∪ W := he.le ⟨y, rfl⟩
            exact this.resolve_left hy
          have hsy : e (σ y) ∉ Set.range f := by
            rintro ⟨a, ha⟩
            have h1 : h a = σ y := e.injective (by rw [hh, ha])
            have h2 : y = h a := σ.injective (by rw [hfix, h1])
            exact hy ⟨a, by rw [← hh, ← h2]⟩
          have hsW : e (σ y) ∈ W := by
            have : e (σ y) ∈ Set.range f ∪ W := he.le ⟨σ y, rfl⟩
            exact this.resolve_left hsy
          have : e (σ y) = e y := by
            apply hWb.injOn hsW hyW
            funext i a
            have h1 := congrFun (congrFun (congrFun hp i) y) (h a)
            simp only [pull, hfix, hh] at h1
            exact h1
          simp [e.injective this]
      · funext i a b
        cases i
        · simp [dec, pull, hh, S]
        · simp only [dec, pull, hh, ite_true, S]
          apply propext
          simp only [Bool.false_eq_true, ite_false]
          rw [edist_succ]
          constructor
          · rintro ⟨w, h1, h2⟩; exact ⟨e w, h1, h2⟩
          · rintro ⟨w, h1, h2⟩
            by_cases hw : w ∈ Set.range f
            · obtain ⟨x, rfl⟩ := hw
              exact ⟨h x, by rw [hh]; exact ⟨h1, h2⟩⟩
            · have : tr w ∈ tr '' (Set.range f)ᶜ := ⟨w, hw, rfl⟩
              rw [← hWb.image_eq] at this
              obtain ⟨w', hw', htr⟩ := this
              have : w' ∈ Set.range e := by rw [he]; exact Or.inr hw'
              obtain ⟨y, rfl⟩ := this
              have t1 := congrFun (congrFun htr true) a
              have t2 := congrFun (congrFun htr false) b
              simp only [tr, S, ite_true, Bool.false_eq_true, ite_false] at t1 t2
              refine ⟨y, ?_, ?_⟩
              · rw [SimpleGraph.edist_comm] at h1 ⊢; rw [t1]; exact h1
              · rw [t2]; exact h2)
  have h2 := sum_bound n (2 * K + 1) 1 c hn hc
  simp only [Fintype.card_unit, one_pow] at this h2
  exact this.trans h2

lemma edist_le_one {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.edist a b ≤ ((1 : ℕ) : ℕ∞) ↔ a = b ∨ G.Adj a b := by
  constructor
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      have h0 : G.edist a b ≠ 0 := by simpa [SimpleGraph.edist_eq_zero_iff] using hab
      apply SimpleGraph.edist_eq_one_iff_adj.1
      exact le_antisymm (by simpa using h) (Order.one_le_iff_ne_zero.2 h0)
  · rintro (rfl | h)
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.2 h).le

lemma D_zero (C : GraphClass) (hC : Hereditary C) (hs : Small C) : SmallQ (D C 0) := by
  obtain ⟨c, hc⟩ := hs
  refine ⟨c + 1, by omega, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Q 0) := ⟨fun a b => by funext i x; exact x.elim0⟩
    simpa using Set.ncard_le_one_of_subsingleton (D C 0 0)
  have hsub : D C 0 n ⊆ (fun G => S G 0) '' C n := by
    rintro q ⟨N, G, f, hG, rfl⟩
    refine ⟨G.comap f, hC _ _ f G hG, ?_⟩
    funext i a b
    cases i
    · simp only [S, pull, Bool.false_eq_true, ite_false]
      rw [edist_le_one, edist_le_one]; simp
    · simp [S, pull, SimpleGraph.edist_eq_zero_iff]
  calc _ ≤ ((fun G => S G 0) '' C n).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (C n).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ n ! * c ^ n := hc n hn
    _ ≤ _ := by gcongr; omega

lemma D_small (hNC : LinearNC) (C : GraphClass) (hC : Hereditary C) (hs : Small C) (m : ℕ) :
    SmallQ (D C m) := by
  induction m with
  | zero => exact D_zero C hC hs
  | succ m ih => exact D_step hNC C m ih

/-- Theorem 1 of the paper implies a positive answer to Problem 8. -/
theorem reduction (hNC : LinearNC) : Statement := by
  intro C hC hs r
  obtain ⟨c, -, hc⟩ := D_small hNC C hC hs r
  refine ⟨c, fun n _ => ?_⟩
  have hsub : powerClass C r n ⊆ (fun q : Q n => SimpleGraph.fromRel (q true)) '' D C r n := by
    rintro H ⟨N, G, f, hG, rfl⟩
    refine ⟨pull f (S G r), ⟨N, G, f, hG, rfl⟩, ?_⟩
    ext a b
    simp only [SimpleGraph.fromRel_adj, pull, S, ite_true, SimpleGraph.comap_adj, power]
    rw [G.edist_comm (u := f b)]
    simp
  exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))).trans (hc n)

end Swarm
