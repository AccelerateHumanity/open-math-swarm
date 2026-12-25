section main
variable {n m : ℕ}

/-- colours: `x_0 ↦ 0`, `y_0 ↦ 1`, other `x_i ↦ 2`, other `y_j ↦ 3` -/
def col (n m : ℕ) : Fin n ⊕ Fin m → Fin 4
  | .inl i => if i.val = 0 then 0 else 2
  | .inr j => if j.val = 0 then 1 else 3

lemma card_zero (hn : 1 ≤ n) : (univ.filter fun i : Fin n => i.val = 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨⟨0, hn⟩, ?_⟩
  ext i; simp [Fin.ext_iff]

lemma card_pos' (hn : 1 ≤ n) : (univ.filter fun i : Fin n => ¬ i.val = 0).card = n - 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i : Fin n => i.val = 0)
  rw [card_zero hn, Finset.card_univ, Fintype.card_fin] at h
  omega

lemma ty_univ (k : Fin 4) : ty (col n m) univ k =
    (univ.filter fun i : Fin n => col n m (.inl i) = k).card +
    (univ.filter fun j : Fin m => col n m (.inr j) = k).card := by
  unfold ty
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type]

lemma ite02 {P : Prop} [Decidable P] : ((if P then (0 : Fin 4) else 2) = 0 ↔ P) ∧
    ((if P then (0 : Fin 4) else 2) = 2 ↔ ¬ P) ∧ ((if P then (0 : Fin 4) else 2) = 1 ↔ False) ∧
    ((if P then (0 : Fin 4) else 2) = 3 ↔ False) := by
  by_cases h : P <;> simp [h]
lemma ite13 {P : Prop} [Decidable P] : ((if P then (1 : Fin 4) else 3) = 0 ↔ False) ∧
    ((if P then (1 : Fin 4) else 3) = 2 ↔ False) ∧ ((if P then (1 : Fin 4) else 3) = 1 ↔ P) ∧
    ((if P then (1 : Fin 4) else 3) = 3 ↔ ¬ P) := by
  by_cases h : P <;> simp [h]

lemma tu0 (hn : 1 ≤ n) : ty (col n m) univ 0 = 1 := by
  rw [ty_univ]; simp only [col, ite02, ite13, card_zero hn]; simp
lemma tu1 (hm : 1 ≤ m) : ty (col n m) univ 1 = 1 := by
  rw [ty_univ]; simp only [col, ite02, ite13, card_zero hm]; simp
lemma tu2 (hn : 1 ≤ n) : ty (col n m) univ 2 = n - 1 := by
  rw [ty_univ]; simp only [col, ite02, ite13, card_pos' hn]; simp
lemma tu3 (hm : 1 ≤ m) : ty (col n m) univ 3 = m - 1 := by
  rw [ty_univ]; simp only [col, ite02, ite13, card_pos' hm]; simp

lemma ty_single (c : Fin n ⊕ Fin m → Fin 4) (u) (k : Fin 4) :
    ty c {u} k = if c u = k then 1 else 0 := by
  unfold ty; rw [Finset.filter_singleton]; split_ifs <;> rfl

lemma ty_pair (c : Fin n ⊕ Fin m → Fin 4) {u v} (h : u ≠ v) (k : Fin 4) :
    ty c {u, v} k = (if c v = k then 1 else 0) + if c u = k then 1 else 0 := by
  rw [ty_insert c (by simpa using h), ty_single]

lemma adj_iff {u v : Fin n ⊕ Fin m} (h : u ≠ v) : (dumbbell n m).Adj u v ↔
    I0 (ty (col n m) {u, v} 0) (ty (col n m) {u, v} 1) (ty (col n m) {u, v} 2)
      (ty (col n m) {u, v} 3) := by
  rw [ty_pair _ h, ty_pair _ h, ty_pair _ h, ty_pair _ h]
  rcases u with i | i <;> rcases v with j | j <;>
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
    simp_all [dumbbell, SimpleGraph.fromRel_adj, col, I0]

lemma desc0 : Desc (col n m) I0 (graphComplex (dumbbell n m)) := by
  intro F
  change (F.card ≤ 2 ∧ (dumbbell n m).IsClique (F : Set _)) ↔ _
  by_cases hF : F.card ≤ 2
  · have h : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
    rcases h with h | h | h
    · rw [Finset.card_eq_zero] at h; subst h
      simp [ty, I0]
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h
      have := card_eq_ty (col n m) {u}
      rw [h] at this
      simp only [Finset.card_singleton, Finset.coe_singleton, SimpleGraph.isClique_singleton]
      unfold I0; constructor
      · intro _; omega
      · intro _; simp
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h
      rw [← adj_iff huv]
      simp [h, SimpleGraph.isClique_pair, huv]
  · have := card_eq_ty (col n m) F
    unfold I0; constructor
    · intro h; exact absurd h.1 hF
    · intro h; omega

/-- Closed form of all iterates in one period. -/
lemma orbit (hn : 2 ≤ n) (hm : 2 ≤ m) (h : 5 ≤ n + m) :
    let D := graphComplex (dumbbell n m)
    let c := col n m
    Desc c I1 (nfOperator^[1] D) ∧ Desc c I2 (nfOperator^[2] D) ∧
    Desc c (I3 (n-1) (m-1)) (nfOperator^[3] D) ∧ Desc c (I4 (n-1) (m-1)) (nfOperator^[4] D) ∧
    (∀ k, k + 5 ≤ n + m + 1 → Desc c (J (n-1) (m-1) (n + m + 2 - (k + 5))) (nfOperator^[k+5] D)) ∧
    Desc c I0 (nfOperator^[n+m+2] D) := by
  intro D c
  have hp : 1 ≤ n - 1 := by omega
  have hq : 1 ≤ m - 1 := by omega
  have st : ∀ {P P' : ℕ → ℕ → ℕ → ℕ → Prop} (k : ℕ), Desc c P (nfOperator^[k] D) →
      Step (n-1) (m-1) P P' → Desc c P' (nfOperator^[k+1] D) := by
    intro P P' k h1 h2
    rw [Function.iterate_succ_apply']
    exact desc_step (tu0 (by omega)) (tu1 (by omega)) (tu2 (by omega)) (tu3 (by omega)) h1 h2
  have d1 := st 0 desc0 (step01 hp hq)
  have d2 := st 1 d1 (step12 hp hq)
  have d3 := st 2 d2 (step23 hp hq)
  have d4 := st 3 d3 (step34 hp hq)
  have d5 := st 4 d4 (step45 hp hq (by omega))
  have dJ : ∀ k, k + 5 ≤ n + m + 1 →
      Desc c (J (n-1) (m-1) (n + m + 2 - (k + 5))) (nfOperator^[k+5] D) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : n + m + 2 - (0 + 5) = n - 1 + (m - 1) - 1 := by omega
      rw [e]; exact d5
    | succ k ih =>
      intro hk
      have i := ih (by omega)
      have e : n + m + 2 - (k + 5) = n + m + 2 - (k + 1 + 5) + 1 := by omega
      rw [e] at i
      have := st (k + 5) i (stepJ hp hq (r := n + m + 2 - (k + 1 + 5)) (by omega) (by omega))
      rw [show k + 1 + 5 = k + 5 + 1 by omega] at *
      exact this
  refine ⟨d1, d2, d3, d4, dJ, ?_⟩
  have l := dJ (n + m - 4) (by omega)
  rw [show n + m + 2 - (n + m - 4 + 5) = 1 by omega] at l
  have := st _ l (stepLast hp hq (by omega))
  rwa [show n + m - 4 + 5 + 1 = n + m + 2 by omega] at this

lemma not_iso_of_big {Δ : SComplex (Fin n ⊕ Fin m)} {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hd : Desc (col n m) P Δ)
    (h : ∃ a b i j, a ≤ 1 ∧ b ≤ 1 ∧ i ≤ n - 1 ∧ j ≤ m - 1 ∧ 3 ≤ a + b + i + j ∧ P a b i j) :
    ¬ Iso Δ (graphComplex (dumbbell n m)) := by
  rintro ⟨π, hπ⟩
  obtain ⟨a, b, i, j, ha, hb, hi, hj, hs, hP⟩ := h
  obtain ⟨G, -, hG⟩ := exists_sub (col n m) univ ![a, b, i, j] (by
    intro k
    fin_cases k
    · simpa [tu0 hn] using ha
    · simpa [tu1 hm] using hb
    · simpa [tu2 hn] using hi
    · simpa [tu3 hm] using hj)
  have h1 : G ∈ Δ := by
    rw [hd, hG, hG, hG, hG]; exact hP
  have h2 := ((hπ G).1 h1).1
  rw [Finset.card_map, card_eq_ty (col n m), hG, hG, hG, hG] at h2
  simp at h2
  omega

lemma side {Δ : SComplex (Fin n ⊕ Fin m)} (hd : Desc (col n m) I1 Δ) {u v : Fin n ⊕ Fin m}
    (huv : u ≠ v) (h : ({u, v} : Finset _) ∈ Δ) : u.isLeft = !v.isLeft := by
  rw [hd, ty_pair _ huv, ty_pair _ huv, ty_pair _ huv, ty_pair _ huv] at h
  rcases u with i | i <;> rcases v with j | j <;>
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
    simp_all [col, I1]

/-- The first iterate is bipartite, but a dumbbell on at least 5 vertices has a triangle. -/
lemma not_iso_one {Δ : SComplex (Fin n ⊕ Fin m)} (h : 3 ≤ n ∨ 3 ≤ m)
    (hd : Desc (col n m) I1 Δ) : ¬ Iso Δ (graphComplex (dumbbell n m)) := by
  rintro ⟨π, hπ⟩
  obtain ⟨u, v, w, huv, huw, hvw, a1, a2, a3⟩ : ∃ u v w : Fin n ⊕ Fin m, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (dumbbell n m).Adj u v ∧ (dumbbell n m).Adj u w ∧ (dumbbell n m).Adj v w := by
    rcases h with h | h
    · refine ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩, ?_⟩
      simp [dumbbell, SimpleGraph.fromRel_adj]
    · refine ⟨.inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩, .inr ⟨2, by omega⟩, ?_⟩
      simp [dumbbell, SimpleGraph.fromRel_adj]
  have key : ∀ x y, x ≠ y → (dumbbell n m).Adj x y →
      (π.symm x).isLeft = !(π.symm y).isLeft := by
    intro x y hxy ha
    refine side hd (fun e => hxy (π.symm.injective e)) ((hπ _).2 ?_)
    rw [Finset.map_insert, Finset.map_singleton]
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    exact ⟨Finset.card_le_two, by simp [SimpleGraph.isClique_pair, hxy, ha]⟩
  have k1 := key u v huv a1
  have k2 := key u w huw a2
  have k3 := key v w hvw a3
  revert k1 k2 k3
  cases (π.symm u).isLeft <;> cases (π.symm v).isLeft <;> cases (π.symm w).isLeft <;> simp

lemma iso_refl {V : Type*} (Δ : SComplex V) : Iso Δ Δ :=
  ⟨Equiv.refl V, fun F => by simp⟩

lemma not_iso (hn : 2 ≤ n) (hm : 2 ≤ m) (h : 5 ≤ n + m) (q : ℕ) (hq : 0 < q)
    (hq' : q < n + m + 2) :
    ¬ Iso (nfOperator^[q] (graphComplex (dumbbell n m))) (graphComplex (dumbbell n m)) := by
  obtain ⟨d1, d2, d3, d4, dJ, -⟩ := orbit hn hm h
  have hc : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ ∃ k, q = k + 5 := by
    by_cases h5 : 5 ≤ q
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q - 5, by omega⟩)))
    · omega
  rcases hc with rfl | rfl | rfl | rfl | ⟨k, rfl⟩
  · exact not_iso_one (by omega) d1
  · refine not_iso_of_big (by omega) (by omega) d2 ?_
    by_cases h3 : 3 ≤ n
    · exact ⟨1, 0, 2, 0, by omega, by omega, by omega, by omega, by omega, by unfold I2; omega⟩
    · exact ⟨0, 1, 0, 2, by omega, by omega, by omega, by omega, by omega, by unfold I2; omega⟩
  · exact not_iso_of_big (by omega) (by omega) d3
      ⟨0, 0, n - 1, m - 1, by omega, by omega, by omega, by omega, by omega, by unfold I3; omega⟩
  · exact not_iso_of_big (by omega) (by omega) d4
      ⟨0, 1, n - 2, m - 1, by omega, by omega, by omega, by omega, by omega, by unfold I4; omega⟩
  · refine not_iso_of_big (by omega) (by omega) (dJ k (by omega)) ?_
    have hr : 1 ≤ n + m + 2 - (k + 5) := by omega
    have hr' : n + m + 2 - (k + 5) + 3 ≤ n + m := by omega
    generalize n + m + 2 - (k + 5) = r at hr hr'
    by_cases h3 : 3 ≤ n
    · by_cases h4 : r = 2 ∧ n = 3
      · exact ⟨1, 0, 1, 1, by omega, by omega, by omega, by omega, by omega, by simp [J]; omega⟩
      · exact ⟨1, 0, 2, 0, by omega, by omega, by omega, by omega, by omega, by simp [J]; omega⟩
    · by_cases h4 : r = 2 ∧ m = 3
      · exact ⟨0, 1, 1, 1, by omega, by omega, by omega, by omega, by omega, by simp [J]; omega⟩
      · exact ⟨0, 1, 0, 2, by omega, by omega, by omega, by omega, by omega, by simp [J]; omega⟩

lemma sInf_eq {S : Set ℕ} {N : ℕ} (h : N ∈ S) (h' : ∀ q ∈ S, N ≤ q) : sInf S = N :=
  le_antisymm (Nat.sInf_le h) (h' _ (Nat.sInf_mem ⟨N, h⟩))

/-- The labelled orbit returns at the same time. -/
theorem labelled_general (hn : 2 ≤ n) (hm : 2 ≤ m) (h : (n, m) ≠ (2, 2)) :
    labelledNFNumber (graphComplex (dumbbell n m)) = n + m + 2 := by
  have h5 : 5 ≤ n + m := by
    by_contra hc; apply h; rw [Prod.mk.injEq]; omega
  refine sInf_eq ⟨by omega, desc_unique (orbit hn hm h5).2.2.2.2.2 desc0⟩ ?_
  rintro q ⟨hq, he⟩
  by_contra hlt
  exact not_iso hn hm h5 q hq (by omega) (he ▸ iso_refl _)

theorem general (hn : 2 ≤ n) (hm : 2 ≤ m) (h : (n, m) ≠ (2, 2)) :
    nfNumber (graphComplex (dumbbell n m)) = n + m + 2 := by
  have h5 : 5 ≤ n + m := by
    by_contra hc; apply h; rw [Prod.mk.injEq]; omega
  refine sInf_eq ⟨by omega, ?_⟩ ?_
  · rw [desc_unique (orbit hn hm h5).2.2.2.2.2 desc0]; exact iso_refl _
  · rintro q ⟨hq, he⟩
    by_contra hlt
    exact not_iso hn hm h5 q hq (by omega) he

lemma two_two_one : Desc (col 2 2) I1 (nfOperator (graphComplex (dumbbell 2 2))) :=
  desc_step (tu0 (by omega)) (tu1 (by omega)) (tu2 (by omega)) (tu3 (by omega)) desc0
    (step01 le_rfl le_rfl)

lemma two_two_two : nfOperator (nfOperator (graphComplex (dumbbell 2 2))) =
    graphComplex (dumbbell 2 2) := by
  apply SetLike.ext; intro F
  have h2 := desc_step (tu0 (by omega)) (tu1 (by omega)) (tu2 (by omega)) (tu3 (by omega))
    two_two_one (step12 le_rfl le_rfl)
  rw [h2 F, desc0 F]
  have hF := ty_mono (col 2 2) (Finset.subset_univ F)
  have h0 := hF 0
  have h1 := hF 1
  have h2 := hF 2
  have h3 := hF 3
  rw [tu0 (by omega)] at h0
  rw [tu1 (by omega)] at h1
  rw [tu2 (by omega)] at h2
  rw [tu3 (by omega)] at h3
  unfold I0 I2; omega

/-- On the fixed vertex set, `B_{2,2} = P_4` returns after exactly two steps. -/
theorem labelled_two_two : labelledNFNumber (graphComplex (dumbbell 2 2)) = 2 := by
  refine sInf_eq ⟨by omega, two_two_two⟩ ?_
  rintro q ⟨hq, he⟩
  by_contra hlt
  obtain rfl : q = 1 := by omega
  have e : nfOperator (graphComplex (dumbbell 2 2)) = graphComplex (dumbbell 2 2) := he
  have h1 := two_two_one {.inl 0, .inr 0}
  rw [e, desc0] at h1
  revert h1
  unfold I0 I1
  decide

/-- Up to isomorphism, `B_{2,2} = P_4` returns after one step (as the paper says after the
conjecture, quoting Hibi and Mahmood). -/
theorem nfNumber_two_two : nfNumber (graphComplex (dumbbell 2 2)) = 1 := by
  refine sInf_eq ⟨by omega, ?_⟩ (fun q hq => hq.1)
  let f : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 := fun
    | .inl 0 => .inr 1
    | .inl 1 => .inl 0
    | .inr 0 => .inl 1
    | .inr 1 => .inr 0
  let g : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 := fun
    | .inr 1 => .inl 0
    | .inl 0 => .inl 1
    | .inl 1 => .inr 0
    | .inr 0 => .inr 1
  refine ⟨⟨f, g, by decide, by decide⟩, fun F => ?_⟩
  change F ∈ nfOperator (graphComplex (dumbbell 2 2)) ↔ _
  rw [two_two_one F, desc0]
  revert F
  unfold I0 I1
  decide

/-- Conjecture 3.7 of "The NF-operator and the NF-Numbers of Simplicial Complexes"
(arXiv:2605.30781): for `n, m ≥ 2`, the NF-number of the dumbbell graph `B_{n,m}` is `n + m + 2`,
except for `(n, m) = (2, 2)`, where the value is `2`.

Convention. The paper defines the NF-number by the first return up to isomorphism, and the first
part uses that convention. The paper notes right after the conjecture that the exceptional graph
`B_{2,2} = P_4` has NF-number `1` up to isomorphism and that the value `2` is its period on the
fixed labelled vertex set, so the exceptional value is stated for the labelled number.
(`nfNumber_two_two` proves the value `1`, and `labelled_general` shows that for all other `(n, m)`
the two conventions agree.) -/
def Statement : Prop :=
  (∀ n m : ℕ, 2 ≤ n → 2 ≤ m → (n, m) ≠ (2, 2) →
    nfNumber (graphComplex (dumbbell n m)) = n + m + 2) ∧
  labelledNFNumber (graphComplex (dumbbell 2 2)) = 2

theorem solution : Statement :=
  ⟨fun _ _ hn hm h => general hn hm h, labelled_two_two⟩

end main
end Swarm
