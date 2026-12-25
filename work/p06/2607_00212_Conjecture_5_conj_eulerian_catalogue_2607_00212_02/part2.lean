
section euler
open Classical

lemma exists_max_trail [Fintype V] (G : SimpleGraph V) (hne : Nonempty V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧
      ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length ≤ p.length := by
  obtain ⟨w⟩ := hne
  let P : ℕ → Prop := fun n => ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n
  have h0 : P 0 := ⟨w, w, SimpleGraph.Walk.nil, by simp, rfl⟩
  obtain ⟨u, v, p, hp, hl⟩ : P (Nat.findGreatest P G.edgeFinset.card) :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨u, v, p, hp, fun a b q hq => ?_⟩
  rw [hl]
  exact Nat.le_findGreatest hq.length_le_card_edgeFinset ⟨a, b, q, hq, rfl⟩

lemma exists_tour [Fintype V] (G : SimpleGraph V) (hG : IsEulerianGraph G)
    (hne : ∃ u v, G.Adj u v) : ∃ (x : ℕ → V) (m : ℕ), 3 ≤ m ∧ Tour G x m := by
  obtain ⟨u, v, p, hp, hmax⟩ := exists_max_trail G hG.1.nonempty
  have hend : ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length = p.length →
      ∀ w, G.Adj b w → s(b, w) ∈ q.edges := by
    intro a b q hq hl w hw
    by_contra hcon
    have := hmax _ _ _ (hq.concat hw hcon)
    rw [SimpleGraph.Walk.length_concat] at this
    omega
  have huv : u = v := by
    by_contra huv
    have h1 := hp.even_countP_edges_iff v
    have h2 : ¬ Even (List.countP (fun e => decide (v ∈ e)) p.edges) := by
      rw [h1]; intro h; exact (h huv).2 rfl
    apply h2
    have h3 : List.countP (fun e => decide (v ∈ e)) p.edges = Set.ncard (G.neighborSet v) := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _), ← Set.ncard_coe_finset]
      symm
      apply Set.ncard_congr (fun w _ => s(v, w))
      · intro w hw
        simp only [List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq]
        exact ⟨hend _ _ p hp rfl w hw, by simp⟩
      · intro a b _ _ h
        simpa using h
      · intro e he
        simp only [List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq, decide_eq_true_eq] at he
        obtain ⟨he, w, rfl⟩ := he
        exact ⟨w, p.adj_of_mem_edges he, rfl⟩
    rw [h3]; exact hG.2 v
  subst huv
  have hall : ∀ y ∈ p.support, ∀ w, G.Adj y w → s(y, w) ∈ p.edges := by
    intro y hy w hw
    have := hend _ _ (p.rotate y hy) (hp.rotate hy) (by simp) w hw
    exact (p.rotate_edges y hy).mem_iff.1 this
  have hsupp : ∀ y, y ∈ p.support := by
    intro y
    by_contra hy
    obtain ⟨q⟩ := hG.1.preconnected u y
    obtain ⟨d, _, h1, h2⟩ := q.exists_boundary_dart {z | z ∈ p.support} p.start_mem_support hy
    exact h2 (p.snd_mem_support_of_mem_edges (hall _ h1 _ d.adj))
  have T : Tour G p.getVert p.length := by
    refine ⟨by simp, fun t ht => p.adj_getVert_succ ht, ?_, ?_⟩
    · intro s hs t ht h
      have hs' : s < p.edges.length := by simpa using hs
      have ht' : t < p.edges.length := by simpa using ht
      apply (hp.edges_nodup.getElem_inj_iff (hi := hs') (hj := ht')).1
      rw [p.getElem_edges, p.getElem_edges, h]
    · intro a b hab
      exact (p.mk_mem_edges_iff_exists).1 (hall a (hsupp a) b hab)
  refine ⟨_, _, ?_, T⟩
  obtain ⟨a, b, hab⟩ := hne
  obtain ⟨t, ht, _⟩ := T.surj a b hab
  by_contra hlt
  have hcase : p.length = 1 ∨ p.length = 2 := by omega
  rcases hcase with h | h
  · have h1 := T.adj 0 (by omega)
    have h2 := T.closed
    rw [h] at h2
    simp only [zero_add] at h1
    rw [h2] at h1
    exact h1.ne rfl
  · have h2 := T.closed
    rw [h] at h2
    have := T.inj 0 (by omega) 1 (by omega) (by
      show s(p.getVert 0, p.getVert 1) = s(p.getVert 1, p.getVert 2)
      rw [h2, Sym2.eq_swap])
    omega

end euler

section moves
variable {G : SimpleGraph V} {x : ℕ → V} {m : ℕ}

lemma Tour.transport (T : Tour G x m) (y : ℕ → V) (σ : ℕ → ℕ) (hcl : y m = y 0)
    (hσ : ∀ t < m, σ t < m) (hinj : ∀ s < m, ∀ t < m, σ s = σ t → s = t)
    (hsurj : ∀ t < m, ∃ s < m, σ s = t)
    (he : ∀ t < m, s(y t, y (t + 1)) = s(x (σ t), x (σ t + 1))) : Tour G y m := by
  refine ⟨hcl, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := T.adj _ (hσ t ht)
    rw [← SimpleGraph.mem_edgeSet] at h1 ⊢
    rw [he t ht]; exact h1
  · intro s hs t ht h
    rw [he s hs, he t ht] at h
    exact hinj s hs t ht (T.inj _ (hσ s hs) _ (hσ t ht) h)
  · intro u v huv
    obtain ⟨t, ht, h⟩ := T.surj u v huv
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact ⟨s, hs, (he s hs).trans h⟩

/-- rotation of a closed tour -/
def rot (x : ℕ → V) (m r : ℕ) : ℕ → V := fun t => if t + r < m then x (t + r) else x (t + r - m)

lemma Tour.rotate (T : Tour G x m) {r : ℕ} (hr : r < m) : Tour G (rot x m r) m := by
  apply T.transport _ (fun t => if t + r < m then t + r else t + r - m)
  · unfold rot
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · intro t ht; dsimp only; split_ifs <;> omega
  · intro s hs t ht h; dsimp only at h; split_ifs at h <;> omega
  · intro t ht
    by_cases h : r ≤ t
    · exact ⟨t - r, by omega, by dsimp only; rw [if_pos (by omega)]; omega⟩
    · exact ⟨t + m - r, by omega, by dsimp only; rw [if_neg (by omega)]; omega⟩
  · intro t ht
    unfold rot
    dsimp only
    by_cases h1 : t + r < m
    · by_cases h2 : t + 1 + r < m
      · rw [if_pos h1, if_pos h2, if_pos h1]
        congr 3; omega
      · rw [if_pos h1, if_neg h2, if_pos h1]
        have e1 : t + 1 + r - m = 0 := by omega
        have e2 : t + r + 1 = m := by omega
        rw [e1, e2, T.closed]
    · rw [if_neg h1, if_neg (by omega), if_neg h1]
      congr 3; omega

/-- reversal of the segment between the times `i` and `j` -/
def rev (x : ℕ → V) (i j : ℕ) : ℕ → V := fun t => if i ≤ t ∧ t ≤ j then x (i + j - t) else x t

lemma Tour.reverse (T : Tour G x m) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (h : x i = x j) :
    Tour G (rev x i j) m := by
  have hi : rev x i j i = x i := by
    unfold rev; rw [if_pos (by omega), h]; congr 1; omega
  have hj' : rev x i j j = x j := by
    unfold rev; rw [if_pos (by omega), ← h]; congr 1; omega
  have hout : ∀ t, (t ≤ i ∨ j ≤ t) → rev x i j t = x t := by
    intro t ht
    by_cases h1 : t = i
    · rw [h1, hi]
    by_cases h2 : t = j
    · rw [h2, hj']
    unfold rev; rw [if_neg (by omega)]
  apply T.transport _ (fun t => if i ≤ t ∧ t < j then i + j - 1 - t else t)
  · rw [hout m (by omega)]
    by_cases h0 : i = 0
    · rw [← h0, hi, h0, T.closed]
    · rw [hout 0 (by omega), T.closed]
  · intro t ht; dsimp only; split_ifs <;> omega
  · intro s hs t ht h; dsimp only at h; split_ifs at h <;> omega
  · intro t ht
    by_cases h : i ≤ t ∧ t < j
    · exact ⟨i + j - 1 - t, by omega, by dsimp only; rw [if_pos (by omega)]; omega⟩
    · exact ⟨t, by omega, by dsimp only; rw [if_neg h]⟩
  · intro t ht
    dsimp only
    by_cases h1 : i ≤ t ∧ t < j
    · rw [if_pos h1]
      unfold rev
      rw [if_pos (by omega), if_pos (by omega), Sym2.eq_swap]
      have e1 : i + j - (t + 1) = i + j - 1 - t := by omega
      have e2 : i + j - t = i + j - 1 - t + 1 := by omega
      rw [e1, e2]
    · rw [if_neg h1, hout t (by omega), hout (t + 1) (by omega)]

end moves
