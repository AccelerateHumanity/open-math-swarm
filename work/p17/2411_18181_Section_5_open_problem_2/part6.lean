
/-! ### The seven relations -/

section seven

lemma mem_def {n : ℕ} {P : (Fin n → ℤ) → Prop} (x : Fin n → ℤ) : x ∈ {x | P x} ↔ P x := Iff.rfl

/-- Negation of all coordinates reverses a word. -/
lemma inv_neg {k : ℕ} {R : Set (Fin k → ℤ)} {m : ℤ} (hm : 0 ≤ m) (hR : Bd m R)
    (hn : ∀ x : Fin k → ℤ, x ∈ R ↔ (fun j => - x j) ∈ R) (u : W) : Inv R u (rv u) := by
  intro t ht
  obtain ⟨B, hB, hB'⟩ := exB t
  refine ⟨m + 2 * B, fun p s p' s' H H' => ?_⟩
  have h1 : Spell (m + 2 * B) (fun i => - p' i) (fun i => ! s' i) u := by
    constructor
    · have := H'.1
      rw [rv, List.pairwise_reverse, List.pairwise_map] at this
      refine this.imp ?_
      intro a b hab
      simp only at hab ⊢
      omega
    · intro a ha
      have := H'.2 (a.1, !a.2) (by
        rw [rv, List.mem_reverse]; exact List.mem_map_of_mem (f := fun a => (a.1, !a.2)) ha)
      simp only at this
      simp [this]
  rw [det hm hB hR hB' ht H h1, hn]
  have : (fun j => - pt (fun i => - p' i) (fun i => ! s' i) t j) = pt p' s' t := by
    funext j
    simp only [pt, sg_not]
    ring
  rw [this]

lemma Spell.sign_eq {D D' : ℤ} {p s p' s'} {u v : W} (huv : u.Perm v) (H : Spell D p s u)
    (H' : Spell D' p' s' v) {i : ℕ} (hi : i ∈ ks u) : s i = s' i := by
  obtain ⟨e, he⟩ := mem_ks.1 hi
  rw [H.2 _ he, H'.2 _ (huv.mem_iff.1 he)]

/-- Differences of two points, for two arrangements of the same letters with the same signs. -/
lemma diff_perm {k : ℕ} {t : Fin k → ℕ × ℤ} {B : ℤ} (hB' : ∀ j, |(t j).2| ≤ B)
    {u v : W} (huv : u.Perm v) (hu : ∀ j, (t j).1 ∈ ks u) {p s p' s'}
    (H : Spell (2 * B + 2) p s u) (H' : Spell (2 * B + 2) p' s' v) (i j : Fin k) :
    pt p s t i - pt p s t j = pt p' s' t i - pt p' s' t j ∨
      ((pt p s t i - pt p s t j < -2 ∨ 2 < pt p s t i - pt p s t j) ∧
       (pt p' s' t i - pt p' s' t j < -2 ∨ 2 < pt p' s' t i - pt p' s' t j)) := by
  have hk : (ks u).Perm (ks v) := huv.map _
  simp only [pt, H.sign_eq huv H' (hu i), H.sign_eq huv H' (hu j)]
  by_cases hij : (t i).1 = (t j).1
  · left; rw [hij]; ring
  · right
    have h1 := H.lt_or (hu i) (hu j) hij
    have h1' := H'.lt_or (hk.mem_iff.1 (hu i)) (hk.mem_iff.1 (hu j)) hij
    have h2 := sg_mul_bound (b := s' (t i).1) (hB' i)
    have h3 := sg_mul_bound (b := s' (t j).1) (hB' j)
    generalize sg (s' (t i).1) * (t i).2 = a at *
    generalize sg (s' (t j).1) * (t j).2 = b at *
    omega

lemma inv_succ {u v : W} (huv : u.Perm v) : Inv succRel u v := by
  intro t ht
  obtain ⟨B, hB, hB'⟩ := exB t
  refine ⟨2 * B + 2, fun p s p' s' H H' => ?_⟩
  have h := diff_perm hB' huv ht H H' 1 0
  simp only [succRel, mem_def]
  omega

lemma inv_cod {u v : W} (huv : u.Perm v) : Inv codRel u v := by
  intro t ht
  obtain ⟨B, hB, hB'⟩ := exB t
  refine ⟨2 * B + 2, fun p s p' s' H H' => ?_⟩
  have h := diff_perm hB' huv ht H H' 0 1
  have h' := diff_perm hB' huv ht H H' 2 3
  simp only [codRel, mem_def, abs_one]
  omega

lemma inv_nbhd {u v : W} (huv : (ks u).Perm (ks v)) : Inv nbhdRel u v := by
  intro t ht
  obtain ⟨B, hB, hB'⟩ := exB t
  refine ⟨2 * B + 2, fun p s p' s' H H' => ?_⟩
  simp only [nbhdRel, mem_def, pt, abs_one]
  by_cases hij : (t 0).1 = (t 1).1
  · rw [hij]
    rcases sg_cases (s (t 1).1) with h | h <;> rcases sg_cases (s' (t 1).1) with h' | h' <;>
      rw [h, h'] <;> omega
  · have h1 := H.lt_or (ht 0) (ht 1) hij
    have h1' := H'.lt_or (huv.mem_iff.1 (ht 0)) (huv.mem_iff.1 (ht 1)) hij
    have h2 := sg_mul_bound (b := s' (t 0).1) (hB' 0)
    have h3 := sg_mul_bound (b := s' (t 1).1) (hB' 1)
    have h4 := sg_mul_bound (b := s (t 0).1) (hB' 0)
    have h5 := sg_mul_bound (b := s (t 1).1) (hB' 1)
    generalize sg (s' (t 0).1) * (t 0).2 = a at *
    generalize sg (s' (t 1).1) * (t 1).2 = b at *
    generalize sg (s (t 0).1) * (t 0).2 = c at *
    generalize sg (s (t 1).1) * (t 1).2 = d at *
    omega

/-- Two tuples that differ by moving a final segment to the front. -/
def RotPts {k : ℕ} (x y : Fin k → ℤ) : Prop :=
  ∃ c : Fin k → Prop, (∀ i j, (c i ↔ c j) → (x i < x j ↔ y i < y j)) ∧
    ∀ i j, c i → ¬ c j → x i < x j ∧ y j < y i

lemma rot_pts {k : ℕ} (t : Fin k → ℕ × ℤ) {u v : W} (hu : Nd u) (huv : u.IsRotated v)
    (ht : ∀ j, (t j).1 ∈ ks u) : ∃ D : ℤ, ∀ p s p' s', Spell D p s u → Spell D p' s' v →
      RotPts (pt p s t) (pt p' s' t) := by
  obtain ⟨n, rfl⟩ := huv
  rw [List.rotate_eq_drop_append_take_mod]
  have huxy := (List.take_append_drop (n % u.length) u).symm
  generalize u.take (n % u.length) = x at *
  generalize u.drop (n % u.length) = y at *
  subst huxy
  obtain ⟨B, hB, hB'⟩ := exB t
  refine ⟨2 * B + 2, fun p s p' s' H H' => ⟨fun i => (t i).1 ∈ ks x, ?_, ?_⟩⟩
  · intro i j hij
    have hp : (x ++ y).Perm (y ++ x) := List.perm_append_comm
    simp only [pt, H.sign_eq hp H' (ht i), H.sign_eq hp H' (ht j)]
    by_cases h : (t i).1 = (t j).1
    · rw [h]; constructor <;> intro h <;> linarith
    · have h2 := sg_mul_bound (b := s' (t i).1) (hB' i)
      have h3 := sg_mul_bound (b := s' (t j).1) (hB' j)
      have hx : Spell (2 * B + 2) p s x := ⟨(List.pairwise_append.1 H.1).1,
        fun a ha => H.2 a (List.mem_append_left _ ha)⟩
      have hy : Spell (2 * B + 2) p s y := ⟨(List.pairwise_append.1 H.1).2.1,
        fun a ha => H.2 a (List.mem_append_right _ ha)⟩
      have hx' : Spell (2 * B + 2) p' s' x := ⟨(List.pairwise_append.1 H'.1).2.1,
        fun a ha => H'.2 a (List.mem_append_right _ ha)⟩
      have hy' : Spell (2 * B + 2) p' s' y := ⟨(List.pairwise_append.1 H'.1).1,
        fun a ha => H'.2 a (List.mem_append_left _ ha)⟩
      have key : (p (t i).1 + (2 * B + 2) < p (t j).1 ∧ p' (t i).1 + (2 * B + 2) < p' (t j).1) ∨
          (p (t j).1 + (2 * B + 2) < p (t i).1 ∧ p' (t j).1 + (2 * B + 2) < p' (t i).1) := by
        by_cases hi : (t i).1 ∈ ks x
        · exact hx.order hx' hi (hij.1 hi) h
        · have a := ht i
          have b := ht j
          rw [ks_append, List.mem_append] at a b
          exact hy.order hy' (a.resolve_left hi) (b.resolve_left fun hj => hi (hij.2 hj)) h
      generalize sg (s' (t i).1) * (t i).2 = a at *
      generalize sg (s' (t j).1) * (t j).2 = b at *
      omega
  · intro i j hi hj
    have b := ht j
    rw [ks_append, List.mem_append] at b
    have hj' := b.resolve_left hj
    obtain ⟨e, he⟩ := mem_ks.1 hi
    obtain ⟨f, hf⟩ := mem_ks.1 hj'
    have h1 := (List.pairwise_append.1 H.1).2.2 _ he _ hf
    have h1' := (List.pairwise_append.1 H'.1).2.2 _ hf _ he
    have h2 := sg_mul_bound (b := s' (t i).1) (hB' i)
    have h3 := sg_mul_bound (b := s' (t j).1) (hB' j)
    have h4 := sg_mul_bound (b := s (t i).1) (hB' i)
    have h5 := sg_mul_bound (b := s (t j).1) (hB' j)
    simp only [pt] at *
    generalize sg (s' (t i).1) * (t i).2 = a at *
    generalize sg (s' (t j).1) * (t j).2 = b at *
    generalize sg (s (t i).1) * (t i).2 = c at *
    generalize sg (s (t j).1) * (t j).2 = d at *
    omega

lemma cyc_rot {x y : Fin 3 → ℤ} (h : RotPts x y) : x ∈ cycRel ↔ y ∈ cycRel := by
  obtain ⟨c, h1, h2⟩ := h
  have a01 := h1 0 1
  have a12 := h1 1 2
  have a20 := h1 2 0
  have b01 := h2 0 1
  have b10 := h2 1 0
  have b12 := h2 1 2
  have b21 := h2 2 1
  have b20 := h2 2 0
  have b02 := h2 0 2
  clear h1 h2
  simp only [cycRel, mem_def]
  by_cases c0 : c 0 <;> by_cases c1 : c 1 <;> by_cases c2 : c 2 <;>
    simp only [c0, c1, c2, true_iff, iff_true, not_true, not_false_iff, false_imp_iff, true_imp_iff,
      iff_self, false_iff, iff_false] at a01 a12 a20 b01 b10 b12 b21 b20 b02 <;> omega

/-- Separation in terms of the order only. -/
lemma sep_iff (x : Fin 4 → ℤ) : x ∈ sepRel ↔
    (((x 0 < x 1 ∧ x 1 < x 2) ∨ (x 2 < x 1 ∧ x 1 < x 0)) ∨
      ((x 0 < x 3 ∧ x 3 < x 2) ∨ (x 2 < x 3 ∧ x 3 < x 0))) ∧
    (((x 1 < x 0 ∧ x 0 < x 3) ∨ (x 3 < x 0 ∧ x 0 < x 1)) ∨
      ((x 1 < x 2 ∧ x 2 < x 3) ∨ (x 3 < x 2 ∧ x 2 < x 1))) := by
  simp only [sepRel, betRel, mem_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

lemma sep_rot {x y : Fin 4 → ℤ} (h : RotPts x y) : x ∈ sepRel ↔ y ∈ sepRel := by
  obtain ⟨c, h1, h2⟩ := h
  have a01 := h1 0 1
  have a12 := h1 1 2
  have a23 := h1 2 3
  have a30 := h1 3 0
  have a10 := h1 1 0
  have a21 := h1 2 1
  have a32 := h1 3 2
  have a03 := h1 0 3
  have b01 := h2 0 1
  have b10 := h2 1 0
  have b12 := h2 1 2
  have b21 := h2 2 1
  have b23 := h2 2 3
  have b32 := h2 3 2
  have b30 := h2 3 0
  have b03 := h2 0 3
  clear h1 h2
  rw [sep_iff, sep_iff]
  by_cases c0 : c 0 <;> by_cases c1 : c 1 <;> by_cases c2 : c 2 <;> by_cases c3 : c 3 <;>
    simp only [c0, c1, c2, c3, true_iff, iff_true, not_true, not_false_iff, false_imp_iff,
      true_imp_iff, iff_self, false_iff, iff_false] at a01 a12 a23 a30 a10 a21 a32 a03 b01 b10 b12 b21 b23 b32 b30 b03 <;> omega

lemma inv_cyc {u v : W} (hu : Nd u) (huv : u.IsRotated v) : Inv cycRel u v := by
  intro t ht
  obtain ⟨D, hD⟩ := rot_pts t hu huv ht
  exact ⟨D, fun p s p' s' H H' => cyc_rot (hD p s p' s' H H')⟩

lemma inv_sep {u v : W} (hu : Nd u) (huv : u.IsRotated v) : Inv sepRel u v := by
  intro t ht
  obtain ⟨D, hD⟩ := rot_pts t hu huv ht
  exact ⟨D, fun p s p' s' H H' => sep_rot (hD p s p' s' H H')⟩

lemma bet_neg (x : Fin 3 → ℤ) : x ∈ betRel ↔ (fun j => - x j) ∈ betRel := by
  simp only [betRel, mem_def]; omega
lemma cod_neg (x : Fin 4 → ℤ) : x ∈ codRel ↔ (fun j => - x j) ∈ codRel := by
  simp only [codRel, mem_def, abs_one]; omega
lemma sep_neg (x : Fin 4 → ℤ) : x ∈ sepRel ↔ (fun j => - x j) ∈ sepRel := by
  rw [sep_iff, sep_iff]; omega

/-! Definability of the seven relations from `<`, and of the 1-neighborhood from each of them. -/

lemma df_single {k : ℕ} (X : Set (Fin k → ℤ)) {α : Type} (f : Fin k → α) :
    Df (single X) {z : α → ℤ | (fun i => z (f i)) ∈ X} := df_pre (df_atom (mem_single X)) f

lemma lt_df {α : Type} (i j : α) : Df (single ltRel) {z : α → ℤ | z i < z j} :=
  df_single ltRel ![i, j]

lemma lt_mem : ltRel ∈ span (single ltRel) 2 := le_span _ _ (mem_single _)

lemma bet_mem : betRel ∈ span (single ltRel) 3 :=
  df_or (df_and (lt_df 0 1) (lt_df 1 2)) (df_and (lt_df 1 0) (lt_df 2 1))

lemma cyc_mem : cycRel ∈ span (single ltRel) 3 :=
  df_or (df_and (lt_df 0 1) (lt_df 1 2)) (df_or (df_and (lt_df 1 2) (lt_df 2 0))
    (df_and (lt_df 2 0) (lt_df 0 1)))

lemma sep_mem : sepRel ∈ span (single ltRel) 4 := by
  have : Df (single ltRel) {x : Fin 4 → ℤ | (((x 0 < x 1 ∧ x 1 < x 2) ∨ (x 2 < x 1 ∧ x 1 < x 0)) ∨
      ((x 0 < x 3 ∧ x 3 < x 2) ∨ (x 2 < x 3 ∧ x 3 < x 0))) ∧
    (((x 1 < x 0 ∧ x 0 < x 3) ∨ (x 3 < x 0 ∧ x 0 < x 1)) ∨
      ((x 1 < x 2 ∧ x 2 < x 3) ∨ (x 3 < x 2 ∧ x 2 < x 1)))} := by
    refine df_and (df_or (df_or ?_ ?_) (df_or ?_ ?_)) (df_or (df_or ?_ ?_) (df_or ?_ ?_)) <;>
      exact df_and (lt_df _ _) (lt_df _ _)
  change Df _ _
  convert this using 1
  ext x
  exact sep_iff x

lemma succ_df {α : Type} (i j : α) : Df (single ltRel) {z : α → ℤ | z j = z i + 1} := by
  have := df_and (lt_df i j) (df_not (df_ex1 (V := single ltRel)
    (P := fun (z : α → ℤ) w => z i < w ∧ w < z j)
    (df_and (lt_df (Sum.inl i) (Sum.inr ())) (lt_df (Sum.inr ()) (Sum.inl j)))))
  convert this using 1
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨w, h1, h2⟩
    omega
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨z i + 1, by omega, by omega⟩

lemma succ_mem : succRel ∈ span (single ltRel) 2 := succ_df 0 1

lemma nb_mem : nbhdRel ∈ span (single ltRel) 2 := by
  change Df _ _
  convert df_or (succ_df (0 : Fin 2) 1) (succ_df (1 : Fin 2) 0) using 1
  ext z
  simp only [nbhdRel, Set.mem_ofPred_eq, abs_one]
  omega

lemma cod_mem : codRel ∈ span (single ltRel) 4 := by
  change Df _ _
  convert df_or (df_and (succ_df (0 : Fin 4) 1) (succ_df (2 : Fin 4) 3))
    (df_and (succ_df (1 : Fin 4) 0) (succ_df (3 : Fin 4) 2)) using 1
  ext z
  simp only [codRel, Set.mem_ofPred_eq, abs_one]
  omega

lemma nb_nb : nbhdRel ∈ span (single nbhdRel) 2 := le_span _ _ (mem_single _)

lemma nb_succ : nbhdRel ∈ span (single succRel) 2 := by
  change Df _ _
  convert df_or (df_single succRel ![(0 : Fin 2), 1]) (df_single succRel ![(1 : Fin 2), 0]) using 1
  ext z
  simp [nbhdRel, succRel, abs_one]
  omega

lemma nb_cod : nbhdRel ∈ span (single codRel) 2 := by
  change Df _ _
  convert df_single codRel ![(0 : Fin 2), 1, 0, 1] using 1
  ext z
  simp [nbhdRel, codRel]

lemma nb_bet : nbhdRel ∈ span (single betRel) 2 := by
  change Df _ _
  convert df_and (df_not (df_eq (V := single betRel) (0 : Fin 2) 1)) (df_not (df_ex1
    (V := single betRel) (P := fun (z : Fin 2 → ℤ) w => (z 0 < w ∧ w < z 1) ∨ (z 0 > w ∧ w > z 1))
    (df_single betRel ![Sum.inl (0 : Fin 2), Sum.inr (), Sum.inl 1]))) using 1
  ext z
  simp only [nbhdRel, Set.mem_ofPred_eq, abs_one]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨w, h1⟩
    omega
  · rintro ⟨h1, h2⟩
    by_contra h3
    rcases lt_or_gt_of_ne h1 with h | h
    · exact h2 ⟨z 0 + 1, by omega⟩
    · exact h2 ⟨z 1 + 1, by omega⟩

lemma nb_cyc : nbhdRel ∈ span (single cycRel) 2 := by
  change Df _ _
  have q : ∀ i j : Fin 2, Df (single cycRel) {z : Fin 2 → ℤ | ∃ w, (z i < w ∧ w < z j) ∨
      (w < z j ∧ z j < z i) ∨ (z j < z i ∧ z i < w)} := fun i j => df_ex1 (V := single cycRel)
    (P := fun (z : Fin 2 → ℤ) w => (z i < w ∧ w < z j) ∨
      (w < z j ∧ z j < z i) ∨ (z j < z i ∧ z i < w))
    (df_single cycRel ![Sum.inl i, Sum.inr (), Sum.inl j])
  convert df_and (df_not (df_eq (V := single cycRel) (0 : Fin 2) 1))
    (df_or (df_not (q 0 1)) (df_not (q 1 0))) using 1
  ext z
  simp only [nbhdRel, Set.mem_ofPred_eq, abs_one]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    rcases h with h | h
    · right; rintro ⟨w, h1⟩; omega
    · left; rintro ⟨w, h1⟩; omega
  · rintro ⟨h1, h2⟩
    by_contra h3
    rcases lt_or_gt_of_ne h1 with h | h
    · rcases h2 with h2 | h2
      · exact h2 ⟨z 0 + 1, by omega⟩
      · exact h2 ⟨z 1 + 1, by omega⟩
    · rcases h2 with h2 | h2
      · exact h2 ⟨z 0 + 1, by omega⟩
      · exact h2 ⟨z 1 + 1, by omega⟩

lemma nb_sep : nbhdRel ∈ span (single sepRel) 2 := by
  change Df _ _
  have q := df_ex (V := single sepRel) (β := Fin 2)
    (P := fun (z : Fin 2 → ℤ) (w : Fin 2 → ℤ) => (![z 0, w 0, z 1, w 1] : Fin 4 → ℤ) ∈ sepRel) (by
      convert df_single sepRel ![Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2), Sum.inl 1, Sum.inr 1]
        using 1
      ext z
      simp only [Set.mem_ofPred_eq]
      refine Iff.of_eq (congrArg (· ∈ sepRel) ?_)
      funext i; fin_cases i <;> rfl)
  convert df_and (df_not (df_eq (V := single sepRel) (0 : Fin 2) 1)) (df_not q) using 1
  ext z
  simp only [nbhdRel, Set.mem_ofPred_eq, abs_one, sep_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨w, h1⟩
    omega
  · rintro ⟨h1, h2⟩
    by_contra h3
    rcases lt_or_gt_of_ne h1 with h | h
    · refine h2 ⟨![z 0 + 1, z 1 + 1], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · refine h2 ⟨![z 1 + 1, z 0 + 1], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega

/-! What the seven relations distinguish. -/

lemma test {F : RelFamily} {u v : W} (h : E F u v) {k : ℕ} {R : Set (Fin k → ℤ)} (hR : R ∈ F k)
    (t : Fin k → ℕ × ℤ) (ht : ∀ j, (t j).1 ∈ ks u) : ∃ p s p' s', Spell 10 p s u ∧
      Spell 10 p' s' v ∧ (pt p s t ∈ R ↔ pt p' s' t ∈ R) := by
  obtain ⟨D, hD⟩ := h.2.2 k R hR t ht
  obtain ⟨p, s, hp⟩ := exSpell (max D 10) h.1
  obtain ⟨p', s', hp'⟩ := exSpell (max D 10) (h.2.1.nodup_iff.1 h.1)
  exact ⟨p, s, p', s', hp.mono (le_max_right _ _), hp'.mono (le_max_right _ _),
    hD _ _ _ _ (hp.mono (le_max_left _ _)) (hp'.mono (le_max_left _ _))⟩

lemma self_mem {k : ℕ} (X : Set (Fin k → ℤ)) : X ∈ span (single X) k := le_span _ _ (mem_single _)

lemma lt_ng : ¬ Ng (E (span (single ltRel))) := by
  intro h
  obtain ⟨p, s, p', s', H, H', h⟩ := test h (self_mem _) ![(0, 0), (0, 1)] (by
    intro j; fin_cases j <;> simp)
  simp [Spell] at H H'
  simp [ltRel, pt, H, H', sg] at h

lemma lt_rt : ¬ Rt (E (span (single ltRel))) := by
  intro h
  obtain ⟨p, s, p', s', H, H', h⟩ := test h (self_mem _) ![(0, 0), (1, 0)] (by
    intro j; fin_cases j <;> simp)
  simp [Spell] at H H'
  simp [ltRel, pt] at h
  omega

lemma bet_rt : ¬ Rt (E (span (single betRel))) := by
  intro h
  obtain ⟨p, s, p', s', H, H', h⟩ := test h (self_mem _) ![(0, 0), (0, 1), (1, 0)] (by
    intro j; fin_cases j <;> simp)
  simp [Spell] at H H'
  simp [betRel, pt, H, H', sg] at h
  omega

lemma cyc_ng : ¬ Ng (E (span (single cycRel))) := by
  intro h
  obtain ⟨p, s, p', s', H, H', h⟩ := test h (self_mem _) ![(0, 0), (0, 1), (0, 2)] (by
    intro j; fin_cases j <;> simp)
  simp [Spell] at H H'
  simp [cycRel, pt, H, H', sg] at h
  omega

lemma cyc_pm : ¬ Pm (E (span (single cycRel))) := by
  intro h
  obtain ⟨p, s, p', s', H, H', h⟩ := test h (self_mem _) ![(0, 0), (1, 0), (2, 0)] (by
    intro j; fin_cases j <;> simp)
  simp [Spell] at H H'
  simp [cycRel, pt] at h
  omega

lemma succ_ng : ¬ Ng (E (span (single succRel))) := by
  intro h
  obtain ⟨p, s, p', s', H, H', h⟩ := test h (self_mem _) ![(0, 0), (0, 1)] (by
    intro j; fin_cases j <;> simp)
  simp [Spell] at H H'
  simp [succRel, pt, H, H', sg] at h

lemma sep_pm : ¬ Pm (E (span (single sepRel))) := by
  intro h
  obtain ⟨p, s, p', s', H, H', h⟩ := test h (self_mem _) ![(0, 0), (1, 0), (1, 1), (2, 0)] (by
    intro j; fin_cases j <;> simp)
  simp [Spell] at H H'
  rw [sep_iff, sep_iff] at h
  simp [pt, H, H', sg] at h
  omega

lemma cod_mx : ¬ Mx (E (span (single codRel))) := by
  intro h
  obtain ⟨p, s, p', s', H, H', h⟩ := test h (self_mem _) ![(0, 1), (0, 0), (1, 1), (1, 0)] (by
    intro j; fin_cases j <;> simp)
  simp [Spell] at H H'
  simp [codRel, pt, H, H', sg] at h

theorem finish {V : RelFamily} (hV : IsSpace V) (hN : nbhdRel ∈ V 2)
    (hle : V ≤ span (single ltRel)) {k : ℕ} {X : Set (Fin k → ℤ)}
    (hX : X ∈ span (single ltRel) k) (hNX : nbhdRel ∈ span (single X) 2)
    (h1 : ∀ u v, E V u v → Inv X u v) (h2 : ∀ u v, E (span (single X)) u v → E V u v) :
    V = span (single X) := by
  apply le_antisymm
  · intro n R hR
    obtain ⟨m, hm, hb⟩ := exists_bd (hle n hR)
    exact upper (span_isSpace _) hNX (span_le (span_isSpace _) (single_le hX)) hm hb
      fun u v huv => (h2 u v huv).2.2 n R hR
  · obtain ⟨m, hm, hb⟩ := exists_bd hX
    exact span_le hV (single_le (upper hV hN hle hm hb h1))

lemma rot_of {F : W → W → Prop} (G : Good F) (hr : Rt F) {u v : W} (hu : Nd u)
    (h : u.IsRotated v) : F u v := rt_rot G hr hu h

/-- From `u.IsRotated (rv v)`-type statements back to `v`. -/
lemma rv_back {F : W → W → Prop} (G : Good F) (hn : Ng F) {u v : W} (h : F u (rv v)) : F u v := by
  have := ng_all G hn (nd2 G h)
  rw [rv_rv] at this
  exact G.trans h this

theorem solution : Statement := by
  intro V
  have good : ∀ {k : ℕ} {X : Set (Fin k → ℤ)}, X ∈ span (single ltRel) k →
      Good (E (span (single X))) := fun hX => good_E (span_le (span_isSpace _) (single_le hX))
  constructor
  · rintro ⟨hV, hN', hle⟩
    have hN : nbhdRel ∈ V 2 := hN' 2 nb_nb
    have G := good_E hle
    have invneg : ∀ {k : ℕ} {X : Set (Fin k → ℤ)}, X ∈ span (single ltRel) k →
        (∀ x : Fin k → ℤ, x ∈ X ↔ (fun j => - x j) ∈ X) → ∀ {u v : W}, E V u v →
        Inv X u (rv v) → Inv X u v := by
      intro k X hX hn u v huv h
      obtain ⟨m, hm, hb⟩ := exists_bd hX
      have h2 := inv_neg hm hb hn (rv v)
      rw [rv_rv] at h2
      have hnd : Nd (rv v) := by
        unfold Nd; rw [ks_rv, List.nodup_reverse]; exact nd2 G huv
      refine h.trans hnd ?_ h2
      rw [ks_rv]
      exact huv.2.1.trans (List.reverse_perm _).symm
    by_cases hm : Mx (E V)
    · left
      exact finish hV hN hle nb_mem nb_nb (fun u v h => inv_nbhd h.2.1)
        fun u v h => mx_total G hm h.1 h.2.1
    right
    by_cases hp : Pm (E V)
    · have up : ∀ {u v : W}, Nd u → u.Perm v → E V u v := fun hu h => by
        simpa using pm_perm G hp h [] (by simpa using hu)
      by_cases hn : Ng (E V)
      · left
        refine finish hV hN hle cod_mem nb_cod (fun u v h => ?_) fun u v h => ?_
        · rcases no_mx G hm h with h' | h'
          · exact inv_cod h'
          · exact invneg cod_mem cod_neg h (inv_cod h')
        · rcases no_mx (good cod_mem) cod_mx h with h' | h'
          · exact up h.1 h'
          · exact rv_back G hn (up h.1 h')
      · right; left
        exact finish hV hN hle succ_mem nb_succ (fun u v h => inv_succ (no_ng G hn h))
          fun u v h => up h.1 (no_ng (good succ_mem) succ_ng h)
    right; right
    -- in a flipped pair, the second word can be reversed
    have flip : ∀ {F : W → W → Prop}, Good F → ¬ Mx F → ∀ {u v : W}, F u v →
        (u.Perm v ∧ F u v) ∨ (Ng F ∧ u.Perm (rv v) ∧ F u (rv v)) := by
      intro F GF hmF u v h
      rcases no_mx GF hmF h with h' | h'
      · exact Or.inl ⟨h', h⟩
      · by_cases hn : Ng F
        · exact Or.inr ⟨hn, h', GF.trans h (ng_all GF hn (nd2 GF h))⟩
        · exact Or.inl ⟨no_ng GF hn h, h⟩
    by_cases hr : Rt (E V)
    · by_cases hn : Ng (E V)
      · left
        refine finish hV hN hle sep_mem nb_sep (fun u v h => ?_) fun u v h => ?_
        · rcases flip G hm h with ⟨h', h2⟩ | ⟨_, h', h2⟩
          · exact inv_sep h.1 (no_pm G hp h2 h')
          · exact invneg sep_mem sep_neg h (inv_sep h.1 (no_pm G hp h2 h'))
        · have GS := good sep_mem
          rcases flip GS (fun h => sep_pm (mx_pm GS h)) h with ⟨h', h2⟩ | ⟨_, h', h2⟩
          · exact rt_rot G hr h.1 (no_pm GS sep_pm h2 h')
          · exact rv_back G hn (rt_rot G hr h.1 (no_pm GS sep_pm h2 h'))
      · right; left
        have GS := good cyc_mem
        exact finish hV hN hle cyc_mem nb_cyc
          (fun u v h => inv_cyc h.1 (no_pm G hp h (no_ng G hn h)))
          fun u v h => rt_rot G hr h.1 (no_pm GS cyc_pm h (no_ng GS cyc_ng h))
    · right; right
      have self : ∀ {k : ℕ} {X : Set (Fin k → ℤ)}, X ∈ span (single ltRel) k → ∀ u, Inv X u u := by
        intro k X hX u
        obtain ⟨m, hm, hb⟩ := exists_bd hX
        exact Inv.refl hm hb u
      by_cases hn : Ng (E V)
      · left
        refine finish hV hN hle bet_mem nb_bet (fun u v h => ?_) fun u v h => ?_
        · rcases flip G hm h with ⟨h', h2⟩ | ⟨_, h', h2⟩
          · rw [no_rt G hr h2 h']; exact self bet_mem _
          · refine invneg bet_mem bet_neg h ?_
            rw [← no_rt G hr h2 h']; exact self bet_mem _
        · have GS := good bet_mem
          rcases flip GS (fun h => bet_rt (pm_rt GS (mx_pm GS h))) h with ⟨h', h2⟩ | ⟨_, h', h2⟩
          · rw [← no_rt GS bet_rt h2 h']; exact G.refl h.1
          · refine rv_back G hn ?_
            rw [← no_rt GS bet_rt h2 h']; exact G.refl h.1
      · right
        have GS := good lt_mem
        refine finish hV hN hle lt_mem nb_mem (fun u v h => ?_) fun u v h => ?_
        · rw [no_rt G hr h (no_ng G hn h)]; exact self lt_mem _
        · rw [← no_rt GS lt_rt h (no_ng GS lt_ng h)]; exact G.refl h.1
  · have back : ∀ {k : ℕ} {X : Set (Fin k → ℤ)}, X ∈ span (single ltRel) k →
        nbhdRel ∈ span (single X) 2 → V = span (single X) →
        IsSpace V ∧ span (single nbhdRel) ≤ V ∧ V ≤ span (single ltRel) := by
      rintro k X hX hNX rfl
      exact ⟨span_isSpace _, span_le (span_isSpace _) (single_le hNX),
        span_le (span_isSpace _) (single_le hX)⟩
    rintro (h | h | h | h | h | h | h)
    · exact back nb_mem nb_nb h
    · exact back cod_mem nb_cod h
    · exact back succ_mem nb_succ h
    · exact back sep_mem nb_sep h
    · exact back cyc_mem nb_cyc h
    · exact back bet_mem nb_bet h
    · exact back lt_mem nb_mem h

end seven

