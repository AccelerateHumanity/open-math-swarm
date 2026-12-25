
/-! ### The spider with legs 12, 30, 2, 1 (46 vertices) -/

/-- Parent of a vertex. The root is `12`; the legs are `11,…,0`, then `13,…,42`, then `43,44`, then `45`. -/
def par (v : Fin 46) : Fin 46 :=
  if v.val < 12 then Fin.ofNat 46 (v.val + 1) else if v.val = 12 then 12
  else if v.val = 13 then 12 else if v.val ≤ 42 then Fin.ofNat 46 (v.val - 1)
  else if v.val = 44 then 43 else 12

/-- The spider `S(30,12,2,1)`: every vertex other than `12` is joined to its parent. -/
def spider : SimpleGraph (Fin 46) := SimpleGraph.fromRel (fun v w => par v = w)

instance : DecidableRel spider.Adj := fun v w =>
  decidable_of_iff (v ≠ w ∧ (par v = w ∨ par w = v)) (by simp [spider, SimpleGraph.fromRel_adj])

/-- distance to the centre -/
def dep (v : Fin 46) : ℕ :=
  if v.val ≤ 12 then 12 - v.val else if v.val ≤ 42 then v.val - 12
  else if v.val = 44 then 2 else 1

/-- positions on the four legs, from the outer end; `99` off the leg -/
def g1 (v : Fin 46) : ℕ := if v.val < 12 then v.val else 99
@[inherit_doc g1] def g2 (v : Fin 46) : ℕ := if v.val = 44 then 0 else if v.val = 43 then 1 else 99
@[inherit_doc g1] def g3 (v : Fin 46) : ℕ := if v.val = 45 then 0 else 99
@[inherit_doc g1] def g4 (v : Fin 46) : ℕ :=
  if v.val ≤ 12 then 99 else if v.val ≤ 42 then 42 - v.val else 99

lemma par_adj : ∀ v : Fin 46, v ≠ 12 → spider.Adj v (par v) ∧ dep (par v) < dep v := by
  decide +kernel

lemma spider_conn : spider.Connected := by
  have h := conn_of_desc spider univ 12 (mem_univ _) dep
    (fun v _ hv => ⟨par v, mem_univ _, par_adj v hv⟩)
  have : Nonempty (Fin 46) := ⟨0⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have := h.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
  exact this.map (SimpleGraph.Embedding.induce _).toHom

lemma spider_edges : spider.edgeFinset.card = 45 := by decide +kernel

lemma spider_tree : spider.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨spider_conn, ?_⟩
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, spider_edges]
  simp

lemma spider_degrees : (∀ v, spider.degree v ≤ 4) ∧ spider.degree 12 = 4 ∧
    ∀ v, spider.degree v = 4 →
      ((spider.neighborFinset v).filter (fun w => spider.degree w = 1)).card < 2 := by
  decide +kernel

lemma spider_maxDegree : spider.maxDegree = 4 :=
  le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ spider_degrees.1)
    (spider_degrees.2.1 ▸ spider.degree_le_maxDegree 12)

/-- Fill the legs from outside; the rest is one connected block. -/
lemma spider_fill (A B C R : List ℕ) (s : ℕ) (hs : 0 < s)
    (pA : ∀ x ∈ A, 0 < x) (pB : ∀ x ∈ B, 0 < x) (pC : ∀ x ∈ C, 0 < x) (pR : ∀ x ∈ R, 0 < x)
    (hA : A.sum ≤ 12) (hB : B.sum ≤ 2) (hC : C.sum ≤ 1) (hR : R.sum ≤ 30)
    (htot : s + A.sum + B.sum + C.sum + R.sum = 46) :
    CP spider univ (s ::ₘ (0 + (A : Multiset ℕ) + B + C + R)) := by
  have c1 := cp_path spider g1 12 (by decide +kernel) (by decide +kernel) A pA 0 ∅ 0 (by omega)
    (cp_empty _) (by simp)
  have c2 := cp_path spider g2 2 (by decide +kernel) (by decide +kernel) B pB 0 _ _ (by omega) c1 (by
    intro v hv
    simp only [mem_union, notMem_empty, false_or, mem_filter, mem_univ, true_and] at hv
    simp only [g1] at hv
    simp only [g2]
    split_ifs at * <;> omega)
  have c3 := cp_path spider g3 1 (by decide +kernel) (by decide +kernel) C pC 0 _ _ (by omega) c2 (by
    intro v hv
    simp only [mem_union, notMem_empty, false_or, mem_filter, mem_univ, true_and] at hv
    simp only [g1, g2] at hv
    simp only [g3]
    split_ifs at * <;> omega)
  have c4 := cp_path spider g4 30 (by decide +kernel) (by decide +kernel) R pR 0 _ _ (by omega) c3 (by
    intro v hv
    simp only [mem_union, notMem_empty, false_or, mem_filter, mem_univ, true_and] at hv
    simp only [g1, g2, g3] at hv
    simp only [g4]
    split_ifs at * <;> omega)
  set S := _ ∪ univ.filter (fun v => 0 ≤ g4 v ∧ g4 v < 0 + R.sum) with hS
  have hcS := cp_card _ c4
  simp only [Multiset.sum_add, Multiset.sum_zero, Multiset.sum_coe] at hcS
  have hmem : ∀ v : Fin 46, v ∈ Sᶜ ↔ ¬ (g1 v < A.sum ∨ g2 v < B.sum ∨ g3 v < C.sum ∨ g4 v < R.sum) := by
    intro v
    simp only [hS, mem_compl, mem_union, notMem_empty, false_or, mem_filter, mem_univ, true_and,
      Nat.zero_le, Nat.zero_add, or_assoc]
  have hcc : Sᶜ.card = s := by
    rw [Finset.card_compl, hcS, Fintype.card_fin]; omega
  have h12 : (12 : Fin 46) ∈ Sᶜ := by
    rw [hmem]
    have e1 : g1 12 = 99 := by decide
    have e2 : g2 12 = 99 := by decide
    have e3 : g3 12 = 99 := by decide
    have e4 : g4 12 = 99 := by decide
    rw [e1, e2, e3, e4]; omega
  have hpar : ∀ v : Fin 46, v ≠ 12 →
      (g1 v ≤ g1 (par v) ∨ 12 ≤ g1 (par v)) ∧ (g2 v ≤ g2 (par v) ∨ 2 ≤ g2 (par v)) ∧
      (g3 v ≤ g3 (par v) ∨ 1 ≤ g3 (par v)) ∧ (g4 v ≤ g4 (par v) ∨ 30 ≤ g4 (par v)) := by
    decide +kernel
  have hcon : (spider.induce ((Sᶜ : Finset (Fin 46)) : Set (Fin 46))).Connected := by
    refine conn_of_desc spider Sᶜ 12 h12 dep ?_
    intro v hv hne
    refine ⟨par v, ?_, par_adj v hne⟩
    rw [hmem] at hv ⊢
    have := hpar v hne
    omega
  have c5 := cp_add _ c4 ⟨12, h12⟩ hcon disjoint_compl_right
  rwa [hcc, Finset.union_compl] at c5

/-- leaf test: exactly one part at the centre, the legs are not overfull, the long leg has room -/
def good46 (pre : List ℕ) (c : ℕ) : Bool :=
  match bk pre c 0 with
  | [s] => Nat.ble (bk pre c 1).sum 12 && Nat.ble (bk pre c 2).sum 2 && Nat.ble (bk pre c 3).sum 1 &&
      Nat.ble 16 (s + (bk pre c 1).sum + (bk pre c 2).sum + (bk pre c 3).sum)
  | _ => false

