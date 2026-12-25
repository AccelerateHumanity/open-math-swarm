import Mathlib
namespace Swarm
open Finset
open scoped Classical

/-- `N` is an abelian set of permutations normalised by `H` and closed under products/inverses. -/
structure AbNormal {α : Type} (H N : Subgroup (Equiv.Perm α)) : Prop where
  le : N ≤ H
  norm : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N
  comm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a

lemma exists_abNormal {α : Type} (H : Subgroup (Equiv.Perm α)) [hs : Group.IsSolvable H] (hne : H ≠ ⊥) :
    ∃ N, AbNormal H N ∧ N ≠ ⊥ := by
  have hnt : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hne
  obtain ⟨k, hk⟩ := hs.solvable
  have hex : ∃ k, Subgroup.derivedSeries H k = ⊥ := ⟨k, hk⟩
  have hf := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, Subgroup.derivedSeries_zero] at hf
    exact (top_ne_bot hf)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hjn : Subgroup.derivedSeries H j ≠ ⊥ := Nat.find_min hex (by omega)
  rw [hj, Nat.succ_eq_add_one, Subgroup.derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer] at hf
  refine ⟨(Subgroup.derivedSeries H j).map H.subtype, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rintro h hh _ ⟨x, hx, rfl⟩
    exact ⟨⟨h, hh⟩ * x * ⟨h, hh⟩⁻¹, (Subgroup.derivedSeries_normal H j).conj_mem x hx ⟨h, hh⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := Subgroup.mem_centralizer_iff.1 (hf hx) y hy
    exact (congrArg Subtype.val this).symm
  · intro h
    exact hjn ((Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).1 h)

section block
variable {α : Type} {H N : Subgroup (Equiv.Perm α)}

/-- the parallelogram lemma -/
lemma para (hN : AbNormal H N) {h n m : Equiv.Perm α} (hh : h ∈ H) (hn : n ∈ N) (hm : m ∈ N) {a : α}
    (h1 : h a = a) (h2 : h (n a) = n a) : h (m a) = m a ↔ h (m (n a)) = m (n a) := by
  set m' := h * m * h⁻¹ with hm'
  have hmN : m' ∈ N := hN.norm h hh m hm
  have e1 : h (m a) = m' a := by
    have : h⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq, h1]
    rw [hm', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, this]
  have e2 : h (m (n a)) = n (m' a) := by
    have : h⁻¹ (n a) = n a := by rw [Equiv.Perm.inv_eq_iff_eq, h2]
    have h3 : h (m (n a)) = m' (n a) := by rw [hm', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, this]
    rw [h3]
    have := hN.comm m' hmN n hn
    exact congrArg (fun p : Equiv.Perm α => p a) this
  have e3 : m (n a) = n (m a) := congrArg (fun p : Equiv.Perm α => p a) (hN.comm m hm n hn)
  rw [e1, e2, e3, n.injective.eq_iff]

/-- orbit setoid of `N` -/
def orb (N : Subgroup (Equiv.Perm α)) : Setoid α where
  r a b := ∃ n ∈ N, n a = b
  iseqv := ⟨fun a => ⟨1, N.one_mem, rfl⟩,
    fun {a b} ⟨n, hn, h⟩ => ⟨n⁻¹, N.inv_mem hn, by rw [← h]; simp⟩,
    fun {a b c} ⟨n, hn, h⟩ ⟨m, hm, h'⟩ => ⟨m * n, N.mul_mem hm hn, by rw [← h', ← h]; rfl⟩⟩

lemma orb_map (hN : AbNormal H N) {h : Equiv.Perm α} (hh : h ∈ H) {a b : α} (hab : orb N a b) :
    orb N (h a) (h b) := by
  obtain ⟨n, hn, rfl⟩ := hab
  exact ⟨h * n * h⁻¹, hN.norm h hh n hn, by simp⟩

lemma orb_map_iff (hN : AbNormal H N) {h : Equiv.Perm α} (hh : h ∈ H) {a b : α} :
    orb N (h a) (h b) ↔ orb N a b := by
  refine ⟨fun k => ?_, orb_map hN hh⟩
  simpa using orb_map hN (H.inv_mem hh) k

variable [Fintype α]

/-- the block of a point -/
noncomputable def blk (N : Subgroup (Equiv.Perm α)) (a : α) : Finset α := univ.filter (fun b => orb N a b)

lemma mem_blk {a b : α} : b ∈ blk N a ↔ orb N a b := by simp [blk]

/-- a non-identity action on a block fixes at most half of it -/
lemma fix_half (hN : AbNormal H N) {h : Equiv.Perm α} (hh : h ∈ H) (a c : α) (hac : orb N a c)
    (hc : h c ≠ c) : 2 * ((blk N a).filter (fun b => h b = b)).card ≤ (blk N a).card := by
  by_cases hem : ((blk N a).filter (fun b => h b = b)) = ∅
  · simp [hem]
  obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.2 hem
  rw [mem_filter, mem_blk] at ha0
  obtain ⟨n0, hn0, hn0c⟩ := (orb N).trans ((orb N).symm ha0.1) hac
  have h1 : ((blk N a).filter (fun b => h b = b)).card ≤ ((blk N a).filter (fun b => ¬ h b = b)).card := by
    refine Finset.card_le_card_of_injOn n0 ?_ n0.injective.injOn
    intro b hb
    simp only [coe_filter, Set.mem_ofPred_eq, mem_blk] at hb ⊢
    obtain ⟨n, hn, hnb⟩ := (orb N).trans ((orb N).symm ha0.1) hb.1
    refine ⟨(orb N).trans hb.1 ⟨n0, hn0, rfl⟩, ?_⟩
    rw [← hnb, ← para hN hh hn hn0 ha0.2 (by rw [hnb]; exact hb.2), hn0c]
    exact hc
  have h2 := Finset.card_filter_add_card_filter_not (s := blk N a) (fun b => h b = b)
  omega

/-- points of the block of `a` determined by `T` -/
noncomputable def cl (H N : Subgroup (Equiv.Perm α)) (a : α) (T : Finset α) : Finset α :=
  (blk N a).filter (fun b => ∀ h ∈ H, (∀ t ∈ T, h t = t) → h b = b)

lemma cl_double (hN : AbNormal H N) (a : α) (T : Finset α) (haT : a ∈ T) (c : α) (hac : orb N a c)
    (hc : c ∉ cl H N a T) : 2 * (cl H N a T).card ≤ (cl H N a (insert c T)).card := by
  obtain ⟨n0, hn0, rfl⟩ := hac
  have hdis : Disjoint (cl H N a T) ((cl H N a T).image n0) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_image] at hx'
    obtain ⟨b, hb, rfl⟩ := hx'
    apply hc
    simp only [cl, mem_filter, mem_blk] at hx hb ⊢
    refine ⟨⟨n0, hn0, rfl⟩, fun h hh hT => ?_⟩
    obtain ⟨n, hn, rfl⟩ := hb.1
    rw [para hN hh hn hn0 (hT a haT) (hb.2 h hh hT)]
    exact hx.2 h hh hT
  have hsub : (cl H N a T) ∪ ((cl H N a T).image n0) ⊆ cl H N a (insert (n0 a) T) := by
    intro x hx
    rw [mem_union, mem_image] at hx
    rcases hx with hx | ⟨b, hb, rfl⟩
    · simp only [cl, mem_filter] at hx ⊢
      exact ⟨hx.1, fun h hh hT => hx.2 h hh (fun t ht => hT t (mem_insert_of_mem ht))⟩
    · simp only [cl, mem_filter, mem_blk] at hb ⊢
      refine ⟨(orb N).trans hb.1 ⟨n0, hn0, rfl⟩, fun h hh hT => ?_⟩
      have hT' : ∀ t ∈ T, h t = t := fun t ht => hT t (mem_insert_of_mem ht)
      have hbf := hb.2 h hh hT'
      obtain ⟨n, hn, rfl⟩ := hb.1
      rw [← para hN hh hn hn0 (hT' a haT) hbf]
      exact hT _ (mem_insert_self _ _)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injective _ n0.injective] at this
  omega

lemma exists_det (hN : AbNormal H N) (a : α) (k : ℕ) : ∃ T : Finset α, a ∈ T ∧ T ⊆ blk N a ∧
    T.card ≤ k + 1 ∧ (cl H N a T = blk N a ∨ 2 ^ k ≤ (cl H N a T).card) := by
  induction k with
  | zero =>
    refine ⟨{a}, by simp, by simp [mem_blk], by simp, Or.inr ?_⟩
    rw [pow_zero, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    exact ⟨a, by simp [cl, mem_blk]⟩
  | succ k ih =>
    obtain ⟨T, haT, hTs, hTc, h⟩ := ih
    by_cases hcl : cl H N a T = blk N a
    · exact ⟨T, haT, hTs, by omega, Or.inl hcl⟩
    have h2 := h.resolve_left hcl
    have : ∃ c ∈ blk N a, c ∉ cl H N a T := by
      by_contra hcon
      push Not at hcon
      exact hcl (Finset.Subset.antisymm (filter_subset _ _) hcon)
    obtain ⟨c, hc, hc'⟩ := this
    refine ⟨insert c T, mem_insert_of_mem haT, insert_subset hc hTs, ?_, Or.inr ?_⟩
    · exact (card_insert_le _ _).trans (by omega)
    · have := cl_double hN a T haT c (mem_blk.1 hc) hc'
      rw [pow_succ]; omega

lemma pow_bound (l : ℕ) : (l+1) * (l + 2) ≤ 3 * 2 ^ l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rcases Nat.lt_or_ge l 2 with h | h
    · interval_cases l <;> norm_num
    · rw [pow_succ]; nlinarith

lemma count_bound {m : ℕ} (hm : m ≠ 0) : m ^ (Nat.log 2 m + 2) ≤ 8 ^ m := by
  have h1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have h2 : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 hm
  calc m ^ (Nat.log 2 m + 2) ≤ (2 ^ (Nat.log 2 m + 1)) ^ (Nat.log 2 m + 2) := Nat.pow_le_pow_left h1.le _
    _ = 2 ^ ((Nat.log 2 m + 1) * (Nat.log 2 m + 2)) := by rw [pow_mul]
    _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by norm_num) ((pow_bound _).trans (by omega))
    _ = 8 ^ m := by rw [pow_mul]; norm_num

/-- a small determining set for each block -/
lemma exists_det' (hN : AbNormal H N) (a : α) : ∃ T : Finset α, a ∈ T ∧ T ⊆ blk N a ∧
    (blk N a).card ^ T.card ≤ 8 ^ (blk N a).card ∧
    ∀ h ∈ H, (∀ t ∈ T, h t = t) → ∀ b ∈ blk N a, h b = b := by
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_det hN a (Nat.log 2 (blk N a).card + 1)
  have hne : (blk N a).card ≠ 0 := by
    rw [← Nat.pos_iff_ne_zero, card_pos]; exact ⟨a, by simp [mem_blk]⟩
  have hcl : cl H N a T = blk N a := by
    refine h4.resolve_right (fun h => ?_)
    have : (cl H N a T).card ≤ (blk N a).card := card_le_card (filter_subset _ _)
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (blk N a).card
    omega
  refine ⟨T, h1, h2, (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) h3).trans (count_bound hne), ?_⟩
  intro h hh hT b hb
  rw [← hcl, cl, mem_filter] at hb
  exact hb.2 h hh hT

/-- restriction to a block, extended by the identity -/
noncomputable def res (N : Subgroup (Equiv.Perm α)) (a : α) (g : Equiv.Perm α) : α → α :=
  fun b => if orb N a b then g b else b

/-- the possible restrictions to the block of `a` of elements of `H` mapping it to the block of `c`. -/
noncomputable def resSet (H N : Subgroup (Equiv.Perm α)) (a c : α) : Finset (α → α) :=
  (univ.filter (fun g : Equiv.Perm α => g ∈ H ∧ orb N c (g a))).image (res N a)

lemma card_resSet (hN : AbNormal H N) (a c : α) (hac : (blk N c).card = (blk N a).card) :
    (resSet H N a c).card ≤ 8 ^ (blk N a).card := by
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_det' hN a
  refine le_trans ?_ h3
  have : (Fintype.piFinset (fun _ : T => blk N c)).card = (blk N a).card ^ T.card := by
    simp [Fintype.card_piFinset, hac]
  rw [← this]
  refine Finset.card_le_card_of_injOn (fun f t => f t) ?_ ?_
  · intro f hf
    simp only [resSet, coe_image, Set.mem_image, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    obtain ⟨g, ⟨hg, hgc⟩, rfl⟩ := hf
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, forall_const, mem_coe, mem_blk]
    intro t
    have ht := mem_blk.1 (h2 t.2)
    simp only [res, ht, ite_true]
    exact (orb N).trans hgc (orb_map hN hg ht)
  · intro f hf f' hf' hff
    simp only [resSet, coe_image, Set.mem_image, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf hf'
    obtain ⟨g, ⟨hg, hgc⟩, rfl⟩ := hf
    obtain ⟨g', ⟨hg', hgc'⟩, rfl⟩ := hf'
    have key : ∀ b ∈ blk N a, (g'⁻¹ * g) b = b := by
      apply h4 _ (H.mul_mem (H.inv_mem hg') hg)
      intro t ht
      have := congrFun hff ⟨t, ht⟩
      simp only [res, mem_blk.1 (h2 ht), ite_true] at this
      simp [this]
    funext b
    by_cases hb : orb N a b
    · have := key b (mem_blk.2 hb)
      simp only [res, hb, ite_true]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at this
      exact this
    · simp [res, hb]

end block

/-! ### generating functions -/

/-- number of points moved by a map -/
noncomputable def mv {α : Type} [Fintype α] (g : α → α) : ℕ := (univ.filter (fun a => g a ≠ a)).card

lemma fsum_mono {ι : Type} [Fintype ι] (p q : ι → Prop) (_ : DecidablePred p) (_ : DecidablePred q)
    (h : ∀ i, p i → q i) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ univ.filter p, w i ≤ ∑ i ∈ univ.filter q, w i := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _)
  intro g hg
  rw [mem_filter] at hg ⊢
  exact ⟨hg.1, h g hg.2⟩

/-- sum over the elements of a permutation group having a property -/
noncomputable def gsum {α : Type} [Fintype α] (H : Subgroup (Equiv.Perm α)) (p : Equiv.Perm α → Prop)
    (F : Equiv.Perm α → ℝ) : ℝ := ∑ g ∈ (univ : Finset H).filter (fun g => p g.1), F g.1

lemma gsum_mono {α : Type} [Fintype α] {H : Subgroup (Equiv.Perm α)} {p : Equiv.Perm α → Prop}
    {F F' : Equiv.Perm α → ℝ} (h : ∀ g ∈ H, p g → F g ≤ F' g) : gsum H p F ≤ gsum H p F' :=
  Finset.sum_le_sum fun g hg => h g.1 g.2 (mem_filter.1 hg).2

lemma gsum_mono_pred {α : Type} [Fintype α] {H : Subgroup (Equiv.Perm α)} {p q : Equiv.Perm α → Prop}
    {F : Equiv.Perm α → ℝ} (h : ∀ g ∈ H, p g → q g) (hF : ∀ g, 0 ≤ F g) : gsum H p F ≤ gsum H q F := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hF _)
  intro g hg
  rw [mem_filter] at hg ⊢
  exact ⟨hg.1, h g.1 g.2 hg.2⟩

lemma gsum_mul {α : Type} [Fintype α] (H : Subgroup (Equiv.Perm α)) (p : Equiv.Perm α → Prop)
    (F : Equiv.Perm α → ℝ) (c : ℝ) : gsum H p (fun g => c * F g) = c * gsum H p F := by
  simp [gsum, mul_sum]

lemma gsum_ne_one {α : Type} [Fintype α] (H : Subgroup (Equiv.Perm α)) (F : Equiv.Perm α → ℝ) :
    gsum H (fun g => g ≠ 1) F = gsum H (fun _ => True) F - F 1 := by
  unfold gsum
  have e : ∀ (_ : DecidablePred (fun g : H => g.1 ≠ (1 : Equiv.Perm α))),
      ∑ g ∈ (univ : Finset H).filter (fun g => g.1 ≠ 1), F g.1 = ∑ g ∈ univ.erase (1 : H), F g.1 :=
    fun _ => Finset.sum_congr (by ext σ; simp) (fun _ _ => rfl)
  rw [e, filter_true, ← Finset.add_sum_erase univ _ (mem_univ (1 : H))]
  simp

lemma gsum_fiber {ι β : Type} [Fintype ι] [Fintype β] {P : Subgroup (Equiv.Perm β)} (φ : ι → Equiv.Perm β)
    (hφ : ∀ i, φ i ∈ P) (p : Equiv.Perm β → Prop) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ univ.filter (fun i => p (φ i)), w i ≤
      gsum P p (fun σ => ∑ i ∈ univ.filter (fun i => φ i = σ), w i) := by
  have hmaps : ∀ i ∈ univ.filter (fun i => p (φ i)),
      (⟨φ i, hφ i⟩ : P) ∈ (univ : Finset P).filter (fun σ => p σ.1) := by
    intro g hg
    simpa using hg
  unfold gsum
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun σ _ => ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _)
  intro g hg
  simp only [mem_filter, mem_univ, true_and] at hg ⊢
  exact congrArg Subtype.val hg.2

lemma gsum_zero {α : Type} [Fintype α] {H : Subgroup (Equiv.Perm α)} {p : Equiv.Perm α → Prop}
    {F : Equiv.Perm α → ℝ} (h : ∀ g ∈ H, ¬ p g) : gsum H p F = 0 := by
  unfold gsum
  rw [Finset.filter_false_of_mem (fun g _ => h g.1 g.2), sum_empty]

lemma gsum_prod_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {H : Subgroup (Equiv.Perm α)}
    {A : Subgroup (Equiv.Perm β)} {B : Subgroup (Equiv.Perm γ)} (φ : H → Equiv.Perm β) (ψ : H → Equiv.Perm γ)
    (hA : ∀ h, φ h ∈ A) (hB : ∀ h, ψ h ∈ B) (hinj : ∀ g g', φ g = φ g' → ψ g = ψ g' → g = g')
    (q : Equiv.Perm α → Prop) (qa : Equiv.Perm β → Prop) (qb : Equiv.Perm γ → Prop)
    (hq : ∀ h : H, q h.1 → qa (φ h) ∧ qb (ψ h)) (F : Equiv.Perm α → ℝ) (F1 : Equiv.Perm β → ℝ)
    (F2 : Equiv.Perm γ → ℝ) (hF : ∀ h : H, F h.1 ≤ F1 (φ h) * F2 (ψ h)) (h1 : ∀ g, 0 ≤ F1 g) (h2 : ∀ g, 0 ≤ F2 g) :
    gsum H q F ≤ gsum A qa F1 * gsum B qb F2 := by
  unfold gsum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_injOn (fun h : H => ((⟨_, hA h⟩ : A), (⟨_, hB h⟩ : B))) ?_ ?_ ?_ ?_
  · intro g _ g' _ h
    exact hinj g g' (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h))
  · intro f hf
    rw [mem_image] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [mem_filter] at hg
    rw [mem_product, mem_filter, mem_filter]
    exact ⟨⟨mem_univ _, (hq g hg.2).1⟩, ⟨mem_univ _, (hq g hg.2).2⟩⟩
  · intro g _
    exact hF g
  · intro f _ _
    exact mul_nonneg (h1 _) (h2 _)

lemma mv_eq_card {α β : Type} [Fintype β] (g : β → β) (s : Finset α) (e : β → α)
    (he : Function.Injective e) (h : ∀ a, a ∈ s ↔ ∃ x, g x ≠ x ∧ e x = a) : mv g = s.card := by
  unfold mv
  rw [← card_image_of_injective _ he]
  congr 1
  ext a
  rw [h, mem_image]
  simp only [mem_filter, mem_univ, true_and]

/-- generating function of supports of a group of permutations -/
noncomputable def GG {α : Type} [Fintype α] (H : Subgroup (Equiv.Perm α)) (z : ℝ) : ℝ :=
  gsum H (fun _ => True) (fun g => z ^ mv g)

/-- generating function of the supports of the elements not respecting a relation -/
noncomputable def BB {α : Type} [Fintype α] (H : Subgroup (Equiv.Perm α)) (R : Setoid α) (z : ℝ) : ℝ :=
  gsum H (fun g => ∃ a, ¬ R a (g a)) (fun g => z ^ mv g)

lemma mv_one {α : Type} [Fintype α] : mv (1 : Equiv.Perm α) = 0 := by simp [mv]

section fiber
variable {α : Type} {H N : Subgroup (Equiv.Perm α)}

/-- induced action on the blocks -/
noncomputable def bar (hN : AbNormal H N) : H →* Equiv.Perm (Quotient (orb N)) :=
  MonoidHom.mk' (fun h => Quotient.congr (h : Equiv.Perm α) (fun a b => (orb_map_iff hN h.2).symm)) (by
    intro a b
    ext x
    induction x using Quotient.inductionOn with
    | h x => rfl)

lemma bar_mk (hN : AbNormal H N) (h : H) (a : α) :
    bar hN h (Quotient.mk _ a) = Quotient.mk _ ((h : Equiv.Perm α) a) := rfl

variable [Fintype α]

omit [Fintype α] in
lemma mem_out (i : Quotient (orb N)) (a : α) : orb N i.out a ↔ Quotient.mk (orb N) a = i := by
  constructor
  · intro h
    rw [← Quotient.out_eq i]
    exact (Quotient.sound h).symm
  · intro h
    apply Quotient.exact
    rw [Quotient.out_eq, h]

lemma mv_eq_sum (g : Equiv.Perm α) : mv g = ∑ i : Quotient (orb N), mv (res N i.out g) := by
  unfold mv
  rw [Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (orb N)) (t := univ) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, res, mem_out]
  by_cases h : Quotient.mk (orb N) a = i <;> simp [h]

/-- local sums -/
noncomputable def SS (H N : Subgroup (Equiv.Perm α)) (z : ℝ) (i j : Quotient (orb N)) : ℝ :=
  ∑ f ∈ resSet H N i.out j.out, z ^ mv f

lemma fiber_le (hN : AbNormal H N) {z : ℝ} (hz : 0 ≤ z) (σ : Equiv.Perm (Quotient (orb N))) :
    ∑ g : H with bar hN g = σ, z ^ mv (g : Equiv.Perm α) ≤ ∏ i, SS H N z i (σ i) := by
  unfold SS
  rw [Finset.prod_univ_sum]
  refine Finset.sum_le_sum_of_injOn (fun (g : H) i => res N i.out (g : Equiv.Perm α)) ?_ ?_ ?_ ?_
  · intro g _ g' _ h
    ext a
    have := congrFun (congrFun h (Quotient.mk _ a)) a
    simp only [res, mem_out, ite_true] at this
    exact this
  · intro f hf
    rw [mem_image] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [mem_filter] at hg
    rw [Fintype.mem_piFinset]
    intro i
    refine mem_image.2 ⟨g, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨g.2, ?_⟩
    rw [mem_out, ← bar_mk hN, Quotient.out_eq, hg.2]
  · intro g _
    rw [Finset.prod_pow_eq_pow_sum, ← mv_eq_sum]
  · intro f _ _
    exact Finset.prod_nonneg fun i _ => pow_nonneg hz _

lemma total_le (hN : AbNormal H N) {P : Subgroup (Equiv.Perm (Quotient (orb N)))} (hP : ∀ g, bar hN g ∈ P)
    {z : ℝ} (hz : 0 ≤ z) (p : Equiv.Perm (Quotient (orb N)) → Prop) :
    ∑ g ∈ (univ : Finset H).filter (fun g => p (bar hN g)), z ^ mv g.1 ≤
      gsum P p (fun σ => ∏ i, SS H N z i (σ i)) :=
  (gsum_fiber (bar hN) hP p _ (fun _ => pow_nonneg hz _)).trans
    (gsum_mono fun σ _ _ => (fsum_mono _ _ _ _ (fun _ h => h) (fun _ => pow_nonneg hz _)).trans (fiber_le hN hz σ))

lemma SS_one (hN : AbNormal H N) {m : ℕ} (hm : ∀ a, (blk N a).card = m) (i j : Quotient (orb N)) :
    SS H N 1 i j ≤ 8 ^ m := by
  have := card_resSet hN i.out j.out (by rw [hm, hm])
  rw [hm] at this
  simp only [SS, one_pow, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast this

lemma SS_moved (hN : AbNormal H N) {m : ℕ} (hm : ∀ a, (blk N a).card = m) {z : ℝ} (hz : 0 ≤ z)
    (i j : Quotient (orb N)) (hij : j ≠ i) : SS H N z i j ≤ (8 * z) ^ m := by
  have := card_resSet hN i.out j.out (by rw [hm, hm])
  rw [hm] at this
  have h2 : ∀ f ∈ resSet H N i.out j.out, z ^ mv f = z ^ m := by
    intro f hf
    simp only [resSet, mem_image, mem_filter, mem_univ, true_and] at hf
    obtain ⟨g, ⟨hg, hgc⟩, rfl⟩ := hf
    congr 1
    rw [← hm i.out, mv]
    congr 1
    refine Finset.ext fun a => ?_
    rw [mem_filter, mem_blk]
    simp only [mem_univ, true_and, res]
    by_cases ha : orb N i.out a
    · simp only [ha, ite_true, iff_true]
      intro hga
      have h3 := orb_map hN hg ha
      rw [hga] at h3
      have h4 : orb N j.out a := (orb N).trans hgc h3
      rw [mem_out] at ha h4
      exact hij (h4.symm.trans ha)
    · simp [ha]
  rw [SS, Finset.sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (pow_nonneg hz _)

lemma res_moves (hN : AbNormal H N) {m : ℕ} (hm : ∀ a, (blk N a).card = m)
    (a : α) (f : α → α) (hf : f ∈ resSet H N a a) (hne : f ≠ id) : 2 ≤ mv f ∧ m ≤ 2 * mv f := by
  simp only [resSet, mem_image, mem_filter, mem_univ, true_and] at hf
  obtain ⟨g, ⟨hg, hgc⟩, rfl⟩ := hf
  have hex : ∃ b, orb N a b ∧ g b ≠ b := by
    by_contra hcon
    push Not at hcon
    apply hne
    funext b
    by_cases hb : orb N a b
    · simp [res, hb, hcon b hb]
    · simp [res, hb]
  obtain ⟨b, hb, hgb⟩ := hex
  have heq : (univ.filter (fun x => res N a g x ≠ x)) = (blk N a).filter (fun x => ¬ g x = x) := by
    ext x
    by_cases hx : orb N a x <;> simp [res, hx, mem_blk]
  have hgb' : orb N a (g b) := (orb N).trans hgc (orb_map hN hg hb)
  rw [mv, heq]
  constructor
  · rw [← Finset.card_pair (Ne.symm hgb)]
    apply card_le_card
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [mem_blk, hb, hgb]
    · simp [mem_blk, hgb', hgb]
  · have h1 := fix_half hN hg a b hb hgb
    have h2 := Finset.card_filter_add_card_filter_not (s := blk N a) (fun b => g b = b)
    rw [hm] at h1 h2
    omega

lemma SS_fixed (hN : AbNormal H N) {m : ℕ} (hm : ∀ a, (blk N a).card = m) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : 64 * z ≤ 1) (i : Quotient (orb N)) (e : ℕ) (he : e ≤ 2 ∨ (e ≤ 3 ∧ 5 ≤ m)) :
    SS H N z i i ≤ 1 + (64 * z) ^ e := by
  have hc := card_resSet hN i.out i.out rfl
  rw [hm] at hc
  have hid : id ∈ resSet H N i.out i.out := by
    refine mem_image.2 ⟨1, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨H.one_mem, (orb N).refl _⟩
    · funext b; simp [res]
  rw [SS, ← Finset.add_sum_erase _ _ hid]
  have h0 : z ^ mv (id : α → α) = 1 := by simp [mv]
  rw [h0]
  gcongr
  have h8 : (0:ℝ) < 8 ^ m := by positivity
  have hterm : ∀ f ∈ (resSet H N i.out i.out).erase id, z ^ mv f ≤ (64 * z) ^ e / 8 ^ m := by
    intro f hf
    rw [mem_erase] at hf
    obtain ⟨h2, h3⟩ := res_moves hN hm _ f hf.2 hf.1
    rw [le_div_iff₀ h8]
    have h64 : (8:ℝ) ^ m ≤ 64 ^ mv f := by
      calc (8:ℝ) ^ m ≤ 8 ^ (2 * mv f) := pow_le_pow_right₀ (by norm_num) h3
        _ = 64 ^ mv f := by rw [pow_mul]; norm_num
    calc z ^ mv f * 8 ^ m ≤ z ^ mv f * 64 ^ mv f := by gcongr
      _ = (64 * z) ^ mv f := by rw [mul_pow, mul_comm]
      _ ≤ (64 * z) ^ e := pow_le_pow_of_le_one (by positivity) hz1 (by omega)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ h8, mul_comm]
  gcongr
  exact_mod_cast (card_le_card (erase_subset _ _)).trans hc

lemma prod_SS_le (hN : AbNormal H N) {m : ℕ} (hm : ∀ a, (blk N a).card = m) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : 64 * z ≤ 1) (e : ℕ) (he : e ≤ 2 ∨ (e ≤ 3 ∧ 5 ≤ m)) (σ : Equiv.Perm (Quotient (orb N))) :
    ∏ i, SS H N z i (σ i) ≤
      (1 + (64 * z) ^ e) ^ Fintype.card (Quotient (orb N)) * ((8 * z) ^ m) ^ mv σ := by
  have h1 : ∀ i ∈ (univ : Finset (Quotient (orb N))), SS H N z i (σ i) ≤
      (1 + (64 * z) ^ e) * (if σ i ≠ i then (8 * z) ^ m else 1) := by
    intro i _
    by_cases h : σ i = i
    · simp only [h, ne_eq, not_true_eq_false, ite_false, mul_one]
      exact SS_fixed hN hm hz hz1 i e he
    · simp only [ne_eq, h, not_false_eq_true, ite_true]
      refine (SS_moved hN hm hz i (σ i) h).trans ?_
      refine le_mul_of_one_le_left (by positivity) ?_
      have : 0 ≤ (64 * z) ^ e := by positivity
      linarith
  refine (Finset.prod_le_prod₀ (fun i _ => ?_) h1).trans ?_
  · exact Finset.sum_nonneg fun _ _ => pow_nonneg hz _
  · rw [Finset.prod_mul_distrib, prod_const, Finset.prod_ite, prod_const, prod_const_one, mul_one, card_univ, mv]
    apply le_of_eq; congr!

lemma GG_trans (hN : AbNormal H N) {P : Subgroup (Equiv.Perm (Quotient (orb N)))} (hP : ∀ g, bar hN g ∈ P)
    {m : ℕ} (hm : ∀ a, (blk N a).card = m) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : 64 * z ≤ 1) (e : ℕ) (he : e ≤ 2 ∨ (e ≤ 3 ∧ 5 ≤ m)) :
    GG H z ≤ (1 + (64 * z) ^ e) ^ Fintype.card (Quotient (orb N)) * GG P ((8 * z) ^ m) := by
  rw [GG, GG, ← gsum_mul]
  exact (total_le hN hP hz (fun _ => True)).trans (gsum_mono fun σ _ _ => prod_SS_le hN hm hz hz1 e he σ)

lemma BB_trans (hN : AbNormal H N) {P : Subgroup (Equiv.Perm (Quotient (orb N)))} (hP : ∀ g, bar hN g ∈ P)
    {m : ℕ} (hm : ∀ a, (blk N a).card = m) {z : ℝ} (hz : 0 ≤ z) (hz1 : 64 * z ≤ 1) :
    BB H (orb N) z ≤ (1 + (64 * z) ^ 2) ^ Fintype.card (Quotient (orb N)) *
      (GG P ((8 * z) ^ m) - 1) := by
  have h0 : GG P ((8 * z) ^ m) - 1 = gsum P (fun g => g ≠ 1) (fun g => ((8 * z) ^ m) ^ mv g) := by
    rw [gsum_ne_one, mv_one, pow_zero, GG]
  rw [h0, ← gsum_mul]
  refine le_trans ?_ ((total_le hN hP hz (fun σ => σ ≠ 1)).trans
    (gsum_mono fun σ _ _ => prod_SS_le hN hm hz hz1 2 (Or.inl le_rfl) σ))
  unfold BB gsum
  refine fsum_mono _ _ _ _ ?_ (fun _ => pow_nonneg hz _)
  rintro g ⟨a, ha⟩ h
  apply ha
  have := bar_mk hN g a
  rw [h] at this
  exact Quotient.exact this

lemma card_eq_GG (H : Subgroup (Equiv.Perm α)) : (Nat.card H : ℝ) = GG H 1 := by
  simp [GG, gsum]

lemma card_trans (hN : AbNormal H N) {P : Subgroup (Equiv.Perm (Quotient (orb N)))} (hP : ∀ g, bar hN g ∈ P)
    {m : ℕ} (hm : ∀ a, (blk N a).card = m) :
    (Nat.card H : ℝ) ≤ (8 ^ m) ^ Fintype.card (Quotient (orb N)) * (Nat.card P : ℝ) := by
  rw [card_eq_GG, card_eq_GG, GG, GG, ← gsum_mul]
  refine (total_le hN hP zero_le_one (fun _ => True)).trans (gsum_mono fun σ _ _ => ?_)
  rw [one_pow, mul_one, ← card_univ, ← prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => SS_one hN hm _ _)
  exact Finset.sum_nonneg fun _ _ => pow_nonneg zero_le_one _

end fiber

/-! ### the main counting lemma -/

/-- The bounds proved by induction for soluble permutation groups. -/
def GoodGp {α : Type} [Fintype α] (H : Subgroup (Equiv.Perm α)) : Prop :=
  (Nat.card H : ℝ) ≤ 64 ^ Fintype.card α ∧
  (∀ z : ℝ, 0 ≤ z → GG H z ≤ Real.exp (30000 * Fintype.card α * z ^ 2)) ∧
  ∃ R : Setoid α, (∀ a, (univ.filter (fun b => R a b)).card ≤ 4) ∧
    ∀ z : ℝ, 0 ≤ z → BB H R z ≤
      2000000 * Fintype.card α * z ^ 3 * Real.exp (2000000 * Fintype.card α * z ^ 2)

section basic
variable {α : Type} [Fintype α]

lemma GG_nonneg (H : Subgroup (Equiv.Perm α)) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ GG H z :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hz _

lemma BB_nonneg (H : Subgroup (Equiv.Perm α)) (R : Setoid α) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ BB H R z :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hz _

lemma BB_le_GG (H : Subgroup (Equiv.Perm α)) (R : Setoid α) {z : ℝ} (hz : 0 ≤ z) : BB H R z ≤ GG H z :=
  gsum_mono_pred (fun _ _ _ => trivial) (fun _ => pow_nonneg hz _)

lemma BB_bot (H : Subgroup (Equiv.Perm α)) {z : ℝ} (hz : 0 ≤ z) : BB H ⊥ z ≤ GG H z - 1 := by
  have : GG H z - 1 = gsum H (fun g => g ≠ 1) (fun g => z ^ mv g) := by
    rw [gsum_ne_one, mv_one, pow_zero, GG]
  rw [this]
  refine gsum_mono_pred ?_ (fun _ => pow_nonneg hz _)
  rintro g _ ⟨a, ha⟩ h
  apply ha
  rw [h]
  exact (⊥ : Setoid α).refl a

lemma bot_class (a : α) : (univ.filter (fun b => (⊥ : Setoid α) a b)).card ≤ 4 := by
  have : (univ.filter (fun b => (⊥ : Setoid α) a b)) = {a} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => (h : a = b).symm, fun h => (h.symm : a = b)⟩
  rw [this]; simp

lemma mv_le (g : α → α) : mv g ≤ Fintype.card α := card_le_univ _

lemma GG_large (H : Subgroup (Equiv.Perm α)) (hc : (Nat.card H : ℝ) ≤ 64 ^ Fintype.card α) {z : ℝ}
    (hz : 1 / 64 ≤ z) : GG H z ≤ Real.exp (30000 * Fintype.card α * z ^ 2) := by
  have hz0 : 0 ≤ z := by linarith
  have h1 : ∀ g : Equiv.Perm α, z ^ mv g ≤ Real.exp (Fintype.card α * z ^ 2) := by
    intro g
    have h2 : z ≤ Real.exp (z ^ 2) := by
      have := Real.add_one_le_exp (z ^ 2)
      nlinarith [sq_nonneg (z - 1)]
    calc z ^ mv g ≤ Real.exp (z ^ 2) ^ mv g := by gcongr
      _ ≤ Real.exp (z ^ 2) ^ Fintype.card α :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (mv_le _)
      _ = _ := by rw [← Real.exp_nat_mul]
  have h3 : GG H z ≤ Nat.card H * Real.exp (Fintype.card α * z ^ 2) := by
    refine (gsum_mono fun g _ _ => h1 g).trans ?_
    simp [gsum]
  refine h3.trans ?_
  have h64 : (64 : ℝ) ≤ Real.exp 5 := by
    have h := Real.exp_one_gt_d9
    calc (64:ℝ) ≤ (2.7) ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  calc (Nat.card H : ℝ) * Real.exp (Fintype.card α * z ^ 2)
      ≤ Real.exp 5 ^ Fintype.card α * Real.exp (Fintype.card α * z ^ 2) := by
        gcongr
        exact hc.trans (by gcongr)
    _ = Real.exp (Fintype.card α * (5 + z ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have : 5 + z ^ 2 ≤ 30000 * z ^ 2 := by nlinarith
        calc (Fintype.card α : ℝ) * (5 + z ^ 2) ≤ Fintype.card α * (30000 * z ^ 2) := by gcongr
          _ = _ := by ring

lemma BB_large (H : Subgroup (Equiv.Perm α)) (R : Setoid α) (hn : 1 ≤ Fintype.card α)
    (hc : (Nat.card H : ℝ) ≤ 64 ^ Fintype.card α) {z : ℝ}
    (hz : 1 / 64 ≤ z) : BB H R z ≤
      2000000 * Fintype.card α * z ^ 3 * Real.exp (2000000 * Fintype.card α * z ^ 2) := by
  have hz0 : 0 ≤ z := by linarith
  have hn' : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
  refine (BB_le_GG H R hz0).trans ((GG_large H hc hz).trans ?_)
  have h1 : Real.exp (30000 * Fintype.card α * z ^ 2) ≤ Real.exp (2000000 * Fintype.card α * z ^ 2) := by
    apply Real.exp_le_exp.2; gcongr; norm_num
  have h2 : (1/64:ℝ)^3 ≤ z ^ 3 := by gcongr
  have h3 : (1:ℝ) ≤ 2000000 * Fintype.card α * z ^ 3 := by
    calc (1:ℝ) ≤ 2000000 * 1 * (1/64)^3 := by norm_num
      _ ≤ _ := by gcongr
  refine h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le h3)

lemma good_bot : GoodGp (⊥ : Subgroup (Equiv.Perm α)) := by
  have hGG : ∀ z, GG (⊥ : Subgroup (Equiv.Perm α)) z = 1 := by
    intro z
    have h1 := gsum_ne_one (⊥ : Subgroup (Equiv.Perm α)) (fun g => z ^ mv g)
    rw [gsum_zero (fun g hg => not_not.2 (Subgroup.mem_bot.1 hg)), mv_one, pow_zero] at h1
    unfold GG
    linarith
  refine ⟨?_, ?_, ⊥, bot_class, ?_⟩
  · rw [card_eq_GG, hGG]
    exact one_le_pow₀ (by norm_num)
  · intro z hz
    rw [hGG]
    exact Real.one_le_exp (by positivity)
  · intro z hz
    refine (BB_bot _ hz).trans ?_
    rw [hGG, sub_self]
    positivity

end basic

section trans
variable {α : Type} [Fintype α] {H N : Subgroup (Equiv.Perm α)}

lemma exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

lemma q_bound (y : ℝ) (hy : 0 ≤ y) (r : ℕ) : (1 + y) ^ r ≤ Real.exp (r * y) := by
  rw [Real.exp_nat_mul]
  gcongr
  have := Real.add_one_le_exp y
  linarith

lemma w_bounds {z : ℝ} (hz : 0 ≤ z) (hz1 : 64 * z ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    ((8 * z) ^ m) ^ 2 ≤ z ^ 2 ∧ ((8 * z) ^ m) ^ 2 ≤ 64 * z ^ 3 := by
  have h1 : (8 * z) ^ m ≤ (8 * z) ^ 2 := pow_le_pow_of_le_one (by positivity) (by linarith) hm
  have h2 : ((8 * z) ^ m) ^ 2 ≤ ((8 * z) ^ 2) ^ 2 := by gcongr
  have h3 : ((8 * z) ^ 2) ^ 2 = 64 * z ^ 3 * (64 * z) := by ring
  have h4 : 64 * z ^ 3 * (64 * z) ≤ 64 * z ^ 3 * 1 := by gcongr
  have h5 : 64 * z ^ 3 * (64 * z) = z ^ 2 * (64 * z) ^ 2 := by ring
  have h6 : z ^ 2 * (64 * z) ^ 2 ≤ z ^ 2 * 1 := by
    gcongr
    exact pow_le_one₀ (by positivity) hz1
  constructor <;> linarith

lemma real1 (r : ℕ) (n z w G : ℝ) (hw : w ^ 2 ≤ z ^ 2) (hrn : 2 * r ≤ n)
    (hG0 : 0 ≤ G) (hG : G ≤ Real.exp (30000 * r * w ^ 2)) :
    (1 + (64 * z) ^ 2) ^ r * G ≤ Real.exp (30000 * n * z ^ 2) := by
  have hq := q_bound ((64 * z) ^ 2) (by positivity) r
  calc _ ≤ Real.exp (r * (64 * z) ^ 2) * Real.exp (30000 * r * w ^ 2) :=
        mul_le_mul hq hG hG0 (Real.exp_pos _).le
    _ = Real.exp (r * (64 * z) ^ 2 + 30000 * r * w ^ 2) := by rw [Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.2
      calc r * (64 * z) ^ 2 + 30000 * r * w ^ 2 ≤ r * (64 * z) ^ 2 + 30000 * r * z ^ 2 := by gcongr
        _ = 17048 * (2 * r) * z ^ 2 := by ring
        _ ≤ 30000 * n * z ^ 2 := by gcongr; norm_num

lemma real2 (r : ℕ) (n z w G : ℝ) (hz : 0 ≤ z) (hw : w ^ 2 ≤ z ^ 2) (hw3 : w ^ 2 ≤ 64 * z ^ 3)
    (hrn : 2 * r ≤ n) (hG : G ≤ Real.exp (30000 * r * w ^ 2)) :
    (1 + (64 * z) ^ 2) ^ r * (G - 1) ≤ 2000000 * n * z ^ 3 * Real.exp (2000000 * n * z ^ 2) := by
  have hq := q_bound ((64 * z) ^ 2) (by positivity) r
  have hn : 0 ≤ n := le_trans (by positivity) hrn
  set x := 30000 * r * w ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : G - 1 ≤ x * Real.exp x := le_trans (by linarith) (exp_sub_one_le x)
  have h2 : x ≤ 2000000 * n * z ^ 3 := by
    calc x ≤ 30000 * r * (64 * z ^ 3) := by rw [hx]; gcongr
      _ = 960000 * (2 * r) * z ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h3 : r * (64 * z) ^ 2 + x ≤ 2000000 * n * z ^ 2 := by
    calc r * (64 * z) ^ 2 + x ≤ r * (64 * z) ^ 2 + 30000 * r * z ^ 2 := by rw [hx]; gcongr
      _ = 17048 * (2 * r) * z ^ 2 := by ring
      _ ≤ 2000000 * n * z ^ 2 := by gcongr; norm_num
  calc _ ≤ (1 + (64 * z) ^ 2) ^ r * (x * Real.exp x) := by gcongr
    _ ≤ Real.exp (r * (64 * z) ^ 2) * (x * Real.exp x) := by gcongr
    _ = x * Real.exp (r * (64 * z) ^ 2 + x) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

lemma real3 (r : ℕ) (n z w G GH : ℝ) (hz : 0 ≤ z) (hz1 : 64 * z ≤ 1) (hw3 : w ^ 2 ≤ 64 * z ^ 3)
    (hrn : 2 * r ≤ n) (hG0 : 0 ≤ G) (hG : G ≤ Real.exp (30000 * r * w ^ 2))
    (hGH : GH ≤ (1 + (64 * z) ^ 3) ^ r * G) :
    GH - 1 ≤ 2000000 * n * z ^ 3 * Real.exp (2000000 * n * z ^ 2) := by
  have hq := q_bound ((64 * z) ^ 3) (by positivity) r
  have hn : 0 ≤ n := le_trans (by positivity) hrn
  set y := r * (64 * z) ^ 3 + 30000 * r * w ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : GH ≤ Real.exp y := by
    refine hGH.trans ?_
    rw [hy, Real.exp_add]
    exact mul_le_mul hq hG hG0 (Real.exp_pos _).le
  have h2 : y ≤ 2000000 * n * z ^ 3 := by
    calc y ≤ r * (64 * z) ^ 3 + 30000 * r * (64 * z ^ 3) := by rw [hy]; gcongr
      _ = 1091072 * (2 * r) * z ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h3 : z ^ 3 ≤ z ^ 2 := pow_le_pow_of_le_one hz (by linarith) (by norm_num)
  have h4 : y ≤ 2000000 * n * z ^ 2 := h2.trans (by gcongr)
  calc GH - 1 ≤ Real.exp y - 1 := by linarith
    _ ≤ y * Real.exp y := exp_sub_one_le y
    _ ≤ _ := by gcongr

lemma good_trans (hN : AbNormal H N) (hNne : N ≠ ⊥) (hT : ∀ a b, ∃ h ∈ H, h a = b)
    (IH : Fintype.card (Quotient (orb N)) < Fintype.card α → GoodGp (bar hN).range) : GoodGp H := by
  -- a moved point
  have hex : ∃ n ∈ N, ∃ a, n a ≠ a := by
    by_contra hcon
    push Not at hcon
    exact hNne ((Subgroup.eq_bot_iff_forall N).2 fun n hn => Equiv.ext fun a => hcon n hn a)
  obtain ⟨n0, hn0, a0, ha0⟩ := hex
  obtain ⟨m, hmdef⟩ : ∃ m, m = (blk N a0).card := ⟨_, rfl⟩
  have hm : ∀ a, (blk N a).card = m := by
    intro a
    obtain ⟨h, hh, rfl⟩ := hT a0 a
    rw [hmdef, ← card_image_of_injective (blk N a0) h.injective]
    congr 1
    ext b
    simp only [mem_blk, mem_image]
    constructor
    · intro hb
      refine ⟨h⁻¹ b, ?_, by simp⟩
      rw [← orb_map_iff hN hh]; simpa using hb
    · rintro ⟨c, hc, rfl⟩
      exact orb_map hN hh hc
  have hm2 : 2 ≤ m := by
    rw [hmdef, ← Finset.card_pair (Ne.symm ha0)]
    apply card_le_card
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_blk]
    rcases hx with rfl | rfl
    · exact (orb N).refl _
    · exact ⟨n0, hn0, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card (Quotient (orb N)) := ⟨_, rfl⟩
  have hcard : Fintype.card α = r * m := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (orb N)) (t := univ) (fun _ _ => by simp)]
    rw [Finset.sum_congr rfl (fun i _ => ?_), sum_const, card_univ, ← hr, smul_eq_mul]
    rw [← hm i.out]
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_blk]
    exact (mem_out i a).symm
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Fintype.card_pos_iff.2 ⟨Quotient.mk _ a0⟩
  obtain ⟨g1, g2, -⟩ := IH (by rw [← hr, hcard]; nlinarith)
  rw [← hr] at g1 g2
  have hP : ∀ g, bar hN g ∈ (bar hN).range := fun g => ⟨g, rfl⟩
  have hc : (Nat.card H : ℝ) ≤ 64 ^ Fintype.card α := by
    refine (card_trans hN hP hm).trans ?_
    rw [← hr]
    calc ((8:ℝ) ^ m) ^ r * (Nat.card (bar hN).range : ℝ) ≤ (8 ^ m) ^ r * 64 ^ r := by gcongr
      _ = 8 ^ (m * r + 2 * r) := by
        rw [← pow_mul, pow_add, pow_mul 8 2 r]; norm_num
      _ ≤ 8 ^ (2 * (r * m)) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = _ := by rw [hcard, pow_mul]; norm_num
  have hn1 : 1 ≤ Fintype.card α := by rw [hcard]; nlinarith
  have hrn : (2:ℝ) * r ≤ Fintype.card α := by rw [hcard]; exact_mod_cast (by nlinarith : 2 * r ≤ r * m)
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  refine ⟨hc, ?_, ?_⟩
  · intro z hz
    rcases le_total (1/64) z with hzl | hzs
    · exact GG_large H hc hzl
    have hz1 : 64 * z ≤ 1 := by linarith
    refine (GG_trans hN hP hm hz hz1 2 (Or.inl le_rfl)).trans ?_
    rw [← hr]
    exact real1 r _ z _ _ (w_bounds hz hz1 hm2).1 hrn (GG_nonneg _ (by positivity)) (g2 _ (by positivity))
  · rcases Nat.lt_or_ge m 5 with hm5 | hm5
    · refine ⟨orb N, fun a => ?_, fun z hz => ?_⟩
      · have := hm a
        unfold blk at this
        omega
      rcases le_total (1/64) z with hzl | hzs
      · exact BB_large H _ hn1 hc hzl
      have hz1 : 64 * z ≤ 1 := by linarith
      refine (BB_trans hN hP hm hz hz1).trans ?_
      rw [← hr]
      obtain ⟨hw, hw3⟩ := w_bounds hz hz1 hm2
      exact real2 r _ z _ _ hz hw hw3 hrn (g2 _ (by positivity))
    · refine ⟨⊥, bot_class, fun z hz => ?_⟩
      rcases le_total (1/64) z with hzl | hzs
      · exact BB_large H _ hn1 hc hzl
      have hz1 : 64 * z ≤ 1 := by linarith
      refine (BB_bot H hz).trans ?_
      obtain ⟨hw, hw3⟩ := w_bounds hz hz1 hm2
      have h0 := GG_trans hN hP hm hz hz1 3 (Or.inr ⟨le_rfl, hm5⟩)
      rw [← hr] at h0
      exact real3 r _ z _ _ _ hz hz1 hw3 hrn (GG_nonneg _ (by positivity)) (g2 _ (by positivity)) h0

end trans

section intrans
variable {α : Type} [Fintype α] {H : Subgroup (Equiv.Perm α)}

/-- restriction to an invariant set -/
noncomputable def resP (H : Subgroup (Equiv.Perm α)) (p : α → Prop) (hp : ∀ h ∈ H, ∀ x, p (h x) ↔ p x) :
    H →* Equiv.Perm {x // p x} :=
  MonoidHom.mk' (fun h => (h : Equiv.Perm α).subtypePerm (hp h.1 h.2)) (by
    intro a b; ext x; rfl)

lemma mv_split (p : α → Prop) (hp : ∀ h ∈ H, ∀ x, p (h x) ↔ p x) (hp' : ∀ h ∈ H, ∀ x, ¬ p (h x) ↔ ¬ p x)
    (h : H) : mv h.1 = mv (resP H p hp h) + mv (resP H (fun x => ¬ p x) hp' h) := by
  have key : ∀ (q : α → Prop) (hq : ∀ h ∈ H, ∀ x, q (h x) ↔ q x) (_ : Fintype {x // q x}),
      mv (resP H q hq h) = ((univ.filter (fun a => h.1 a ≠ a)).filter q).card := by
    intro q hq _
    refine mv_eq_card _ _ Subtype.val Subtype.val_injective fun a => ?_
    rw [mem_filter, mem_filter]
    constructor
    · intro hb
      exact ⟨⟨a, hb.2⟩, fun h' => hb.1.2 (congrArg Subtype.val h'), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨mem_univ _, fun h' => hx (Subtype.ext h')⟩, x.2⟩
  rw [key p hp, key (fun x => ¬ p x) hp', Finset.card_filter_add_card_filter_not]
  rfl

lemma split_sum (p : α → Prop) (hp : ∀ h ∈ H, ∀ x, p (h x) ↔ p x) (hp' : ∀ h ∈ H, ∀ x, ¬ p (h x) ↔ ¬ p x)
    {A : Subgroup (Equiv.Perm {x // p x})} (hA : ∀ h, resP H p hp h ∈ A)
    {B : Subgroup (Equiv.Perm {x // ¬ p x})} (hB : ∀ h, resP H (fun x => ¬ p x) hp' h ∈ B)
    (q : Equiv.Perm α → Prop) (qa : Equiv.Perm {x // p x} → Prop) (qb : Equiv.Perm {x // ¬ p x} → Prop)
    (hq : ∀ h : H, q h.1 → qa (resP H p hp h) ∧ qb (resP H (fun x => ¬ p x) hp' h)) {z : ℝ} (hz : 0 ≤ z) :
    gsum H q (fun g => z ^ mv g) ≤ gsum A qa (fun g => z ^ mv g) * gsum B qb (fun g => z ^ mv g) := by
  refine gsum_prod_le _ _ hA hB ?_ q qa qb hq _ _ _ (fun h => ?_) (fun _ => pow_nonneg hz _) (fun _ => pow_nonneg hz _)
  · intro g g' h1 h2
    apply Subtype.ext
    ext x
    by_cases hx : p x
    · exact congrArg Subtype.val (Equiv.congr_fun h1 ⟨x, hx⟩)
    · exact congrArg Subtype.val (Equiv.congr_fun h2 ⟨x, hx⟩)
  · rw [mv_split p hp hp' h, pow_add]

/-- gluing two equivalence relations -/
def glue (p : α → Prop) (R : Setoid {x // p x}) (S : Setoid {x // ¬ p x}) : Setoid α where
  r a b := (∃ (ha : p a) (hb : p b), R ⟨a, ha⟩ ⟨b, hb⟩) ∨ (∃ (ha : ¬ p a) (hb : ¬ p b), S ⟨a, ha⟩ ⟨b, hb⟩)
  iseqv := ⟨by
      intro a
      by_cases ha : p a
      · exact Or.inl ⟨ha, ha, R.refl _⟩
      · exact Or.inr ⟨ha, ha, S.refl _⟩, by
      rintro a b (⟨h1, h2, h⟩ | ⟨h1, h2, h⟩)
      · exact Or.inl ⟨h2, h1, R.symm h⟩
      · exact Or.inr ⟨h2, h1, S.symm h⟩, by
      rintro a b c (⟨h1, h2, h⟩ | ⟨h1, h2, h⟩) (⟨h3, h4, h'⟩ | ⟨h3, h4, h'⟩)
      · exact Or.inl ⟨h1, h4, R.trans h h'⟩
      · exact absurd h2 h3
      · exact absurd h3 h2
      · exact Or.inr ⟨h1, h4, S.trans h h'⟩⟩

lemma glue_card (p : α → Prop) (R : Setoid {x // p x}) (S : Setoid {x // ¬ p x})
    (hR : ∀ a, (univ.filter (fun b => R a b)).card ≤ 4) (hS : ∀ a, (univ.filter (fun b => S a b)).card ≤ 4)
    (a : α) : (univ.filter (fun b => glue p R S a b)).card ≤ 4 := by
  by_cases ha : p a
  · refine le_trans (le_trans (card_le_card ?_) (card_image_le (f := Subtype.val))) (hR ⟨a, ha⟩)
    intro b hb
    rw [mem_filter] at hb
    rcases hb.2 with ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · exact mem_image.2 ⟨⟨b, h2⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
    · exact absurd ha h1
  · refine le_trans (le_trans (card_le_card ?_) (card_image_le (f := Subtype.val))) (hS ⟨a, ha⟩)
    intro b hb
    rw [mem_filter] at hb
    rcases hb.2 with ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · exact absurd h1 ha
    · exact mem_image.2 ⟨⟨b, h2⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

lemma gsum_or (q q' : Equiv.Perm α → Prop) {F : Equiv.Perm α → ℝ} (hF : ∀ g, 0 ≤ F g) :
    gsum H (fun g => q g ∨ q' g) F ≤ gsum H q F + gsum H q' F := by
  unfold gsum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  have := hF g.1
  by_cases h1 : q g.1 <;> by_cases h2 : q' g.1 <;> simp [h1, h2, this]

lemma good_intrans (p : α → Prop) (hp : ∀ h ∈ H, ∀ x, p (h x) ↔ p x)
    (hp' : ∀ h ∈ H, ∀ x, ¬ p (h x) ↔ ¬ p x) (hA : GoodGp (resP H p hp).range)
    (hB : GoodGp (resP H (fun x => ¬ p x) hp').range) : GoodGp H := by
  obtain ⟨a1, a2, R, a3, a4⟩ := hA
  obtain ⟨b1, b2, S, b3, b4⟩ := hB
  set A := (resP H p hp).range with hAdef
  set B := (resP H (fun x => ¬ p x) hp').range with hBdef
  have hA : ∀ h, resP H p hp h ∈ A := fun h => ⟨h, rfl⟩
  have hB : ∀ h, resP H (fun x => ¬ p x) hp' h ∈ B := fun h => ⟨h, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Fintype.card {x // p x} := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Fintype.card {x // ¬ p x} := ⟨_, rfl⟩
  have hcard : Fintype.card α = a + b := by
    rw [ha, hb]
    have := Fintype.card_subtype_compl p
    have h2 := Fintype.card_subtype_le p
    omega
  rw [← ha] at a1 a2 a4
  rw [← hb] at b1 b2 b4
  have hG : ∀ z : ℝ, 0 ≤ z → GG H z ≤ GG A z * GG B z := fun z hz =>
    split_sum p hp hp' hA hB _ _ _ (fun _ _ => ⟨trivial, trivial⟩) hz
  unfold GoodGp
  rw [hcard, Nat.cast_add]
  refine ⟨?_, ?_, glue p R S, glue_card p R S a3 b3, ?_⟩
  · rw [card_eq_GG, pow_add]
    refine (hG 1 zero_le_one).trans ?_
    rw [← card_eq_GG, ← card_eq_GG]
    gcongr
  · intro z hz
    refine (hG z hz).trans ?_
    rw [show (30000 * ((a:ℝ) + b) * z ^ 2) = 30000 * a * z ^ 2 + 30000 * b * z ^ 2 by ring, Real.exp_add]
    exact mul_le_mul (a2 z hz) (b2 z hz) (GG_nonneg _ hz) (Real.exp_pos _).le
  · intro z hz
    have h1 : BB H (glue p R S) z ≤ BB A R z * GG B z + GG A z * BB B S z := by
      have e1 := split_sum p hp hp' hA hB (fun g => ∃ x, ∃ hx : p x, ∃ hx' : p (g x), ¬ R ⟨x, hx⟩ ⟨g x, hx'⟩)
        (fun g => ∃ a, ¬ R a (g a)) (fun _ => True) (by
          rintro h ⟨x, hx, hx', hR⟩
          exact ⟨⟨⟨x, hx⟩, hR⟩, trivial⟩) hz
      have e2 := split_sum p hp hp' hA hB (fun g => ∃ x, ∃ hx : ¬ p x, ∃ hx' : ¬ p (g x), ¬ S ⟨x, hx⟩ ⟨g x, hx'⟩)
        (fun _ => True) (fun g => ∃ a, ¬ S a (g a)) (by
          rintro h ⟨x, hx, hx', hR⟩
          exact ⟨trivial, ⟨⟨x, hx⟩, hR⟩⟩) hz
      refine le_trans ?_ ((gsum_or _ _ (fun g => pow_nonneg hz _)).trans (add_le_add e1 e2))
      refine gsum_mono_pred ?_ (fun g => pow_nonneg hz _)
      rintro g hg ⟨x, hx⟩
      by_cases h : p x
      · have h' := (hp g hg x).2 h
        exact Or.inl ⟨x, h, h', fun hR => hx (Or.inl ⟨h, h', hR⟩)⟩
      · have h' := (hp' g hg x).2 h
        exact Or.inr ⟨x, h, h', fun hR => hx (Or.inr ⟨h, h', hR⟩)⟩
    refine h1.trans ?_
    have ea : GG A z ≤ Real.exp (2000000 * a * z ^ 2) :=
      (a2 z hz).trans (Real.exp_le_exp.2 (by gcongr; norm_num))
    have eb : GG B z ≤ Real.exp (2000000 * b * z ^ 2) :=
      (b2 z hz).trans (Real.exp_le_exp.2 (by gcongr; norm_num))
    rw [show (2000000 * ((a:ℝ) + b) * z ^ 2) = 2000000 * a * z ^ 2 + 2000000 * b * z ^ 2 by ring, Real.exp_add]
    have f1 := mul_le_mul (a4 z hz) eb (GG_nonneg _ hz) (by positivity)
    have f2 := mul_le_mul ea (b4 z hz) (BB_nonneg _ _ hz) (by positivity)
    refine (add_le_add f1 f2).trans (le_of_eq ?_)
    ring

end intrans

theorem good_all : ∀ (n : ℕ) (α : Type) [Fintype α], Fintype.card α = n → ∀ H : Subgroup (Equiv.Perm α),
    Group.IsSolvable H → GoodGp H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α _ hn H hs
  by_cases hbot : H = ⊥
  · rw [hbot]; exact good_bot
  by_cases hT : ∀ a b, ∃ h ∈ H, h a = b
  · obtain ⟨N, hN, hNne⟩ := exists_abNormal H hbot
    refine good_trans hN hNne hT fun hlt => ?_
    exact ih _ (hn ▸ hlt) _ rfl _ (Group.isSolvable_of_surjective (bar hN).rangeRestrict_surjective)
  · push Not at hT
    obtain ⟨a, b, hab⟩ := hT
    have hp : ∀ h ∈ H, ∀ x, orb H a (h x) ↔ orb H a x := by
      intro h hh x
      have hx : orb H x (h x) := ⟨h, hh, rfl⟩
      exact ⟨fun k => (orb H).trans k ((orb H).symm hx), fun k => (orb H).trans k hx⟩
    have hp' : ∀ h ∈ H, ∀ x, ¬ orb H a (h x) ↔ ¬ orb H a x := fun h hh x => not_congr (hp h hh x)
    refine good_intrans (fun x => orb H a x) hp hp' ?_ ?_
    · refine ih _ (hn ▸ ?_) _ rfl _ (Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _))
      exact Fintype.card_subtype_lt (x := b) (fun ⟨h, hh, hb⟩ => hab h hh hb)
    · refine ih _ (hn ▸ ?_) _ rfl _ (Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _))
      exact Fintype.card_subtype_lt (x := a) (fun h => h ((orb H).refl a))

/-! ### the conjecture (statement only; the final deduction is NOT formalised in this draft) -/

/-- A tuple of subgroups is regular if `G` has a regular orbit on the product of the coset spaces. -/
def IsRegularTuple {G : Type} [Group G] {k : ℕ} (H : Fin k → Subgroup G) : Prop :=
  ∃ ω : (∀ i, G ⧸ H i), MulAction.stabilizer G ω = ⊥

/-- `R_sol(G)`: the least positive `k` such that every `k`-tuple of core-free soluble subgroups is regular. -/
noncomputable def Rsol (G : Type) [Group G] : ℕ :=
  sInf {k | 0 < k ∧ ∀ H : Fin k → Subgroup G,
    (∀ i, Group.IsSolvable (H i) ∧ (H i).normalCore = ⊥) → IsRegularTuple H}

/-- arXiv:2405.15300, Conjecture 2: `R_sol(S_n) = R_sol(A_n) = 2` for all sufficiently large `n`. -/
def Statement : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, Rsol (Equiv.Perm (Fin n)) = 2 ∧ Rsol (alternatingGroup (Fin n)) = 2

end Swarm
