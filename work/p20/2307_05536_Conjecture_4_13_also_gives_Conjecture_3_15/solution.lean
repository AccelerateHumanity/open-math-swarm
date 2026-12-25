import Mathlib

namespace Swarm

open Finset

/-- The sign attached to a Boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

lemma flip_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) (g : (ι → Bool) → ℝ)
    (hg : ∀ w, g (Function.update w p (!w p)) = - g w) : ∑ w, g w = 0 := by
  have hinv : Function.Involutive (fun w : ι → Bool => Function.update w p (!w p)) := by
    intro w; simp
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ hinv) g
  have h2 : ∑ w, g (Function.Involutive.toPerm _ hinv w) = ∑ w, - g w := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    exact hg w
  rw [h2, Finset.sum_neg_distrib] at h
  linarith

lemma second_moment {d : ℕ} (j l : Fin d) (hjl : j ≠ l) :
    ∑ w : Fin d × Fin d → Bool, (∑ i, sg (w (i, j)) * sg (w (i, l))) ^ 2
      = (Fintype.card (Fin d × Fin d → Bool) : ℝ) * d := by
  have h1 : ∀ w : Fin d × Fin d → Bool, (∑ i, sg (w (i, j)) * sg (w (i, l))) ^ 2 =
      ∑ i, ∑ i', (sg (w (i, j)) * sg (w (i, l))) * (sg (w (i', j)) * sg (w (i', l))) := by
    intro w; rw [sq, Finset.sum_mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin d, ∑ w : Fin d × Fin d → Bool, ∑ i',
      (sg (w (i, j)) * sg (w (i, l))) * (sg (w (i', j)) * sg (w (i', l)))
      = (Fintype.card (Fin d × Fin d → Bool) : ℝ) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have : ∀ w : Fin d × Fin d → Bool,
        (sg (w (i, j)) * sg (w (i, l))) * (sg (w (i, j)) * sg (w (i, l))) = 1 := by
        intro w
        calc _ = (sg (w (i, j)) * sg (w (i, j))) * (sg (w (i, l)) * sg (w (i, l))) := by ring
          _ = 1 := by rw [sg_sq, sg_sq]; ring
      simp [this]
    · intro i' _ hi
      apply flip_sum_zero (i, j)
      intro w
      have a1 : ((i, l) : Fin d × Fin d) ≠ (i, j) := by simp [hjl.symm]
      have a2 : ((i', l) : Fin d × Fin d) ≠ (i, j) := by simp [hi]
      have a3 : ((i', j) : Fin d × Fin d) ≠ (i, j) := by simp [hi]
      rw [Function.update_self, Function.update_of_ne a1, Function.update_of_ne a2,
        Function.update_of_ne a3, sg_not]
      ring
    · simp
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  simp [mul_comm]

/-- Sum of the squares of the entries of the Gram matrix. -/
noncomputable def gram {d : ℕ} (w : Fin d × Fin d → Bool) : ℝ :=
  ∑ j, ∑ l, (∑ i, sg (w (i, j)) * sg (w (i, l))) ^ 2

lemma gram_avg (d : ℕ) : ∑ w : Fin d × Fin d → Bool, gram w ≤
    (Fintype.card (Fin d × Fin d → Bool) : ℝ) * (2 * d ^ 3) := by
  unfold gram
  rw [Finset.sum_comm]
  have h : ∀ j : Fin d, ∑ w : Fin d × Fin d → Bool, ∑ l,
      (∑ i, sg (w (i, j)) * sg (w (i, l))) ^ 2 ≤
      (Fintype.card (Fin d × Fin d → Bool) : ℝ) * (2 * d ^ 2) := by
    intro j
    rw [Finset.sum_comm]
    have : ∀ l : Fin d, ∑ w : Fin d × Fin d → Bool, (∑ i, sg (w (i, j)) * sg (w (i, l))) ^ 2 ≤
        (Fintype.card (Fin d × Fin d → Bool) : ℝ) * (d + if l = j then (d:ℝ) ^ 2 else 0) := by
      intro l
      by_cases h : j = l
      · subst h
        simp only [sg_sq, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        gcongr
        have : (0:ℝ) ≤ d := by positivity
        linarith
      · rw [second_moment j l h]
        gcongr
        split_ifs <;> simp
    refine (Finset.sum_le_sum (fun l _ => this l)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp
    apply le_of_eq; ring
  refine (Finset.sum_le_sum (fun l _ => h l)).trans ?_
  simp
  apply le_of_eq; ring

lemma good_count (d : ℕ) (hd : 0 < d) : (Fintype.card (Fin d × Fin d → Bool) : ℝ) ≤
    2 * ((univ.filter (fun w : Fin d × Fin d → Bool => gram w ≤ 4 * d ^ 3)).card : ℝ) := by
  have h := gram_avg d
  have hdp : (0:ℝ) < d ^ 3 := by positivity
  have h1 : ((univ.filter (fun w : Fin d × Fin d → Bool => ¬ gram w ≤ 4 * d ^ 3)).card : ℝ)
      * (4 * d ^ 3) ≤ ∑ w : Fin d × Fin d → Bool, gram w := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ gram _ ?_).trans ?_
    · intro x hx
      simp only [Finset.mem_filter, not_le] at hx
      exact hx.2.le
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro w _ _
      unfold gram; positivity
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin d × Fin d → Bool)))
    (fun w => gram w ≤ 4 * d ^ 3)
  rw [Finset.card_univ] at h2
  have h2' : ((univ.filter (fun w : Fin d × Fin d → Bool => gram w ≤ 4 * d ^ 3)).card : ℝ) +
     ((univ.filter (fun w : Fin d × Fin d → Bool => ¬ gram w ≤ 4 * d ^ 3)).card : ℝ) =
     (Fintype.card (Fin d × Fin d → Bool) : ℝ) := by exact_mod_cast h2
  nlinarith

lemma op_bound {d : ℕ} (w : Fin d × Fin d → Bool) (Λ : ℝ) (hΛ : 0 ≤ Λ) (h : gram w ≤ Λ ^ 2)
    (x : Fin d → ℝ) : ∑ i, (∑ j, sg (w (i, j)) * x j) ^ 2 ≤ Λ * ∑ j, x j ^ 2 := by
  have e : ∑ i, (∑ j, sg (w (i, j)) * x j) ^ 2 =
      ∑ q : Fin d × Fin d, (x q.1 * x q.2) * (∑ i, sg (w (i, q.1)) * sg (w (i, q.2))) := by
    rw [Fintype.sum_prod_type]
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun i _ => by ring))
  have c := Finset.sum_mul_sq_le_sq_mul_sq univ (fun q : Fin d × Fin d => x q.1 * x q.2)
    (fun q => ∑ i, sg (w (i, q.1)) * sg (w (i, q.2)))
  rw [← e] at c
  have e2 : ∑ q : Fin d × Fin d, (x q.1 * x q.2) ^ 2 = (∑ j, x j ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, sq (∑ j, x j ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have e3 : ∑ q : Fin d × Fin d, (∑ i, sg (w (i, q.1)) * sg (w (i, q.2))) ^ 2 = gram w := by
    rw [Fintype.sum_prod_type]; rfl
  rw [e2, e3] at c
  have hx : 0 ≤ ∑ j, x j ^ 2 := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  calc _ ≤ _ := c
    _ ≤ (∑ j, x j ^ 2) ^ 2 * Λ ^ 2 := by gcongr
    _ = _ := by ring

lemma op_transpose {d : ℕ} (w : Fin d → Fin d → ℝ) (Λ : ℝ)
    (h : ∀ x : Fin d → ℝ, ∑ i, (∑ j, w i j * x j) ^ 2 ≤ Λ * ∑ j, x j ^ 2) (hΛ : 0 ≤ Λ)
    (y : Fin d → ℝ) : ∑ j, (∑ i, w i j * y i) ^ 2 ≤ Λ * ∑ i, y i ^ 2 := by
  set z : Fin d → ℝ := fun j => ∑ i, w i j * y i with hz
  have e : ∑ j, z j ^ 2 = ∑ i, y i * (∑ j, w i j * z j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [sq]
    nth_rewrite 1 [hz]
    simp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have c := Finset.sum_mul_sq_le_sq_mul_sq univ y (fun i => ∑ j, w i j * z j)
  rw [← e] at c
  have h1 := h z
  have hy : 0 ≤ ∑ i, y i ^ 2 := by positivity
  have hS : 0 ≤ ∑ j, z j ^ 2 := by positivity
  change ∑ j, z j ^ 2 ≤ _
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : (∑ j, z j ^ 2) * (∑ j, z j ^ 2) ≤ (Λ * ∑ i, y i ^ 2) * ∑ j, z j ^ 2 := by
      calc _ = (∑ j, z j ^ 2) ^ 2 := by ring
        _ ≤ _ := c
        _ ≤ (∑ i, y i ^ 2) * (Λ * ∑ j, z j ^ 2) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this h0

lemma ball_count {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (hq : Fintype.card ι = 16 * q)
    (v : ι → Bool) :
    ((univ.filter (fun w : ι → Bool => (univ.filter (fun p => w p ≠ v p)).card ≤ q)).card : ℝ)
      ≤ 2 ^ (7 * q) := by
  have tot : ∑ w : ι → Bool, ∏ p, (if w p = v p then (1:ℝ) else 1 / 8) = (9 / 8) ^ (16 * q) := by
    have := Finset.sum_prod_piFinset (univ : Finset Bool)
      (fun (p : ι) (b : Bool) => if b = v p then (1:ℝ) else 1 / 8)
    rw [Fintype.piFinset_univ] at this
    rw [this, ← hq, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    cases v p <;> simp <;> norm_num
  have h1 : ((univ.filter (fun w : ι → Bool =>
      (univ.filter (fun p => w p ≠ v p)).card ≤ q)).card : ℝ) * (1 / 8) ^ q ≤
      (9 / 8) ^ (16 * q) := by
    rw [← tot, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _
      (fun w : ι → Bool => ∏ p, (if w p = v p then (1:ℝ) else 1 / 8)) _ ?_).trans ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [Finset.prod_ite]
      simp only [Finset.prod_const, one_pow, one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
    · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro w _ _
      apply Finset.prod_nonneg
      intro p _
      split_ifs <;> norm_num
  have h2 : ((9:ℝ) / 8) ^ (16 * q) ≤ 2 ^ (4 * q) := by
    rw [pow_mul, pow_mul]
    gcongr
    norm_num
  have h3 : ((1:ℝ) / 8) ^ q * 2 ^ (3 * q) = 1 := by
    rw [pow_mul, ← mul_pow]; norm_num
  calc _ = _ * ((1:ℝ) / 8) ^ q * 2 ^ (3 * q) := by rw [mul_assoc, h3, mul_one]
    _ ≤ 2 ^ (4 * q) * 2 ^ (3 * q) := by gcongr; exact h1.trans h2
    _ = _ := by rw [← pow_add]; ring_nf

/-- Rounding of a real number towards zero. -/
noncomputable def tr (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

lemma tr_props (x : ℝ) : |(tr x : ℝ)| ≤ |x| ∧ (x - tr x) ^ 2 ≤ |x| ∧ (|x| < 1 → tr x = 0) := by
  unfold tr
  split_ifs with h
  · have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 : (0:ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.2 h
    rw [abs_of_nonneg h, abs_of_nonneg h3]
    refine ⟨h1, by nlinarith, fun h4 => ?_⟩
    exact Int.floor_eq_zero_iff.2 ⟨h, h4⟩
  · push Not at h
    have h1 := Int.le_ceil x
    have h2 := Int.ceil_lt_add_one x
    have h3 : (⌈x⌉:ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.2 (by simpa using h.le)
    rw [abs_of_neg h, abs_of_nonpos h3]
    refine ⟨by linarith, by nlinarith, fun h4 => ?_⟩
    rw [Int.ceil_eq_zero_iff]
    exact ⟨by linarith, by linarith⟩

lemma decode {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (N : ℕ) :
    ∀ f : X → ℤ, ∑ x, |f x| ≤ N →
      ∃ g : Fin N → X × SignType, ∀ x, f x = ∑ t, if (g t).1 = x then ((g t).2 : ℤ) else 0 := by
  induction N with
  | zero =>
    intro f hf
    refine ⟨Fin.elim0, fun x => ?_⟩
    have := Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    have h2 : |f x| ≤ 0 := by simpa using this.trans hf
    simpa using abs_nonpos_iff.1 h2
  | succ N ih =>
    intro f hf
    by_cases h0 : ∀ x, f x = 0
    · obtain ⟨g, hg⟩ := ih f (by simp [h0])
      refine ⟨Fin.cons (Classical.arbitrary X, 0) g, fun x => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hg x]; simp
    · push Not at h0
      obtain ⟨x0, hx0⟩ := h0
      have hred : |f x0 - (SignType.sign (f x0) : ℤ)| = |f x0| - 1 := by
        rcases lt_or_gt_of_ne hx0 with h | h
        · rw [sign_neg h, abs_of_neg h, SignType.coe_neg_one, abs_of_nonpos (by omega)]; ring
        · rw [sign_pos h, abs_of_pos h, SignType.coe_one, abs_of_nonneg (by omega)]
      obtain ⟨g, hg⟩ := ih (fun x => f x - if x0 = x then (SignType.sign (f x0) : ℤ) else 0) (by
        have : ∀ x, |f x - if x0 = x then (SignType.sign (f x0) : ℤ) else 0| =
            |f x| - if x0 = x then 1 else 0 := by
          intro x
          split_ifs with h
          · subst h; exact hred
          · simp
        simp_rw [this]
        rw [Finset.sum_sub_distrib]
        simp
        push_cast at hf
        linarith)
      refine ⟨Fin.cons (x0, SignType.sign (f x0)) g, fun x => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hg x]; ring

/-- The integer array described by a word. -/
def dec {ρ : Type*} [DecidableEq ρ] {N : ℕ} (c : Fin N → (ρ × Fin N) × SignType)
    (r : ρ) (k : ℕ) : ℤ :=
  if h : k < N then ∑ t, (if (c t).1 = (r, ⟨k, h⟩) then ((c t).2 : ℤ) else 0) else 0

lemma exists_perm (R : Finset ℕ) (N : ℕ) (h : R.card ≤ N) :
    ∃ π : Equiv.Perm ℕ, ∀ k, N ≤ k → π k ∉ R := by
  have e : {x // x < R.card} ≃ {x // x ∈ R} :=
    (Fin.equivSubtype.symm).trans R.equivFin.symm
  have i1 : Infinite {x : ℕ // ¬ x < R.card} := by
    have : ({x : ℕ | x < R.card}ᶜ).Infinite := (Set.finite_lt_nat _).infinite_compl
    exact this.to_subtype
  have i2 : Infinite {x : ℕ // ¬ x ∈ R} := by
    have : ((R : Set ℕ)ᶜ).Infinite := R.finite_toSet.infinite_compl
    exact this.to_subtype
  obtain ⟨e2⟩ : Nonempty ({x : ℕ // ¬ x < R.card} ≃ {x : ℕ // ¬ x ∈ R}) :=
    nonempty_equiv_of_countable
  refine ⟨Equiv.subtypeCongr e e2, fun k hk => ?_⟩
  have hk' : ¬ k < R.card := by omega
  have : Equiv.subtypeCongr e e2 k = e2 ⟨k, hk'⟩ := by
    simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg, hk']
  rw [this]
  exact (e2 ⟨k, hk'⟩).2

lemma encode {ρ : Type*} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] (N : ℕ) (hN : 0 < N)
    (y : ρ → ℕ → ℝ) (hs : ∀ r, Summable fun k => |y r k|)
    (hsum : ∑ r, ∑' k, |y r k| ≤ N) :
    ∃ π : Equiv.Perm ℕ, ∃ c : Fin N → (ρ × Fin N) × SignType,
      ∀ r k, tr (y r (π k)) = dec c r k := by
  have fin : ∀ r, {k | tr (y r k) ≠ 0}.Finite := by
    intro r
    have := (hs r).tendsto_cofinite_zero.eventually (gt_mem_nhds (zero_lt_one))
    rw [Filter.eventually_cofinite] at this
    refine this.subset (fun k hk hk2 => hk ((tr_props _).2.2 hk2))
  have fin2 : (⋃ r, {k | tr (y r k) ≠ 0}).Finite := Set.finite_iUnion fin
  set R := fin2.toFinset with hR
  have memR : ∀ k, k ∉ R → ∀ r, tr (y r k) = 0 := by
    intro k hk r
    by_contra h
    apply hk
    rw [hR, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact ⟨r, h⟩
  have total : ∀ T : Finset ℕ, ∑ k ∈ T, ∑ r, |tr (y r k)| ≤ N := by
    intro T
    have : ((∑ k ∈ T, ∑ r, |tr (y r k)| : ℤ) : ℝ) ≤ N := by
      push_cast
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum (fun r _ => ?_)) hsum
      refine le_trans (Finset.sum_le_sum (fun k _ => (tr_props (y r k)).1)) ?_
      exact (hs r).sum_le_tsum T (fun _ _ => abs_nonneg _)
    exact_mod_cast this
  have hcard : R.card ≤ N := by
    have h1 : ∑ k ∈ R, (1:ℤ) ≤ ∑ k ∈ R, ∑ r, |tr (y r k)| := by
      apply Finset.sum_le_sum
      intro k hk
      rw [hR, Set.Finite.mem_toFinset, Set.mem_iUnion] at hk
      obtain ⟨r, hr⟩ := hk
      have h2 := Finset.single_le_sum (f := fun r => |tr (y r k)|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ r)
      have h3 : 1 ≤ |tr (y r k)| := Int.one_le_abs hr
      exact h3.trans h2
    have h2 := h1.trans (total R)
    simp at h2
    exact h2
  obtain ⟨π, hπ⟩ := exists_perm R N hcard
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨c, hc⟩ := decode N (fun x : ρ × Fin N => tr (y x.1 (π x.2))) (by
    rw [Fintype.sum_prod_type_right]
    have := total ((univ : Finset (Fin N)).map (Fin.valEmbedding.trans π.toEmbedding))
    rw [Finset.sum_map] at this
    simpa using this)
  refine ⟨π, c, fun r k => ?_⟩
  unfold dec
  split_ifs with h
  · exact hc (r, ⟨k, h⟩)
  · exact memR _ (hπ k (by omega)) r


lemma summable_sq_of_abs {f : ℕ → ℝ} (h : Summable fun k => |f k|) :
    Summable fun k => f k ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (h.mul_left (∑' k, |f k|))
  rw [← sq_abs, sq]
  gcongr
  exact h.le_tsum k (fun _ _ => abs_nonneg _)

lemma summable_abs_sum {ι : Type*} [Fintype ι] {a : ι → ℕ → ℝ}
    (h : ∀ i, Summable fun k => |a i k|) (x : ι → ℝ) : Summable fun k => |∑ i, x i * a i k| := by
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_)
    (summable_sum (s := univ) (fun i _ => (h i).mul_left |x i|))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun i _ => abs_mul _ _)

/-- The coordinate rows `a i` of a system adapted to the sign matrix `w`. -/
def Sys {d : ℕ} (K L : ℝ) (w : Fin d × Fin d → Bool) (a : Fin d → ℕ → ℝ) : Prop :=
  (∀ i, Summable fun k => |a i k|) ∧ (∀ i, ∑' k, |a i k| ≤ K) ∧
  (∀ j, ∑' k, |∑ i, sg (w (i, j)) * a i k| ≤ K * L) ∧
  ∀ x : Fin d → ℝ, ∑ i, x i ^ 2 ≤ K ^ 2 * ∑' k, (∑ i, x i * a i k) ^ 2

lemma round_scaled (y σ : ℝ) (hσ : 0 < σ) : (y - σ * tr (y / σ)) ^ 2 ≤ σ * |y| := by
  have h := (tr_props (y / σ)).2.1
  have e : y - σ * tr (y / σ) = σ * (y / σ - tr (y / σ)) := by field_simp
  rw [e, mul_pow]
  rw [abs_div, abs_of_pos hσ] at h
  calc _ ≤ σ ^ 2 * (|y| / σ) := by gcongr
    _ = _ := by field_simp

lemma pair {d : ℕ} (K L τ : ℝ) (_hK : 0 ≤ K) (hL : 0 < L) (hτ : 0 < τ)
    (w v : Fin d × Fin d → Bool) (a b : Fin d → ℕ → ℝ) (ha : Sys K L w a) (hb : Sys K L v b)
    (hv : ∀ y : Fin d → ℝ, ∑ j, (∑ i, sg (v (i, j)) * y i) ^ 2 ≤ L ^ 2 * ∑ i, y i ^ 2)
    (h1 : ∀ i k, tr (a i k / τ) = tr (b i k / τ))
    (h2 : ∀ j k, tr ((∑ i, sg (w (i, j)) * a i k) / (τ * L)) =
      tr ((∑ i, sg (v (i, j)) * b i k) / (τ * L))) :
    ∑ j, ∑ i, (sg (w (i, j)) - sg (v (i, j))) ^ 2 ≤ 16 * d * τ * K ^ 3 * L ^ 2 := by
  obtain ⟨sa, ca, cwa, low⟩ := ha
  obtain ⟨sb, cb, cvb, _⟩ := hb
  set A : Fin d → ℕ → ℝ := fun j k => ∑ i, sg (w (i, j)) * a i k with hA
  set B : Fin d → ℕ → ℝ := fun j k => ∑ i, sg (v (i, j)) * b i k with hB
  have sA : ∀ j, Summable fun k => |A j k| := fun j => summable_abs_sum sa _
  have sB : ∀ j, Summable fun k => |B j k| := fun j => summable_abs_sum sb _
  have hσ : 0 < τ * L := by positivity
  have pt : ∀ k, ∑ j, (∑ i, (sg (w (i, j)) - sg (v (i, j))) * a i k) ^ 2 ≤
      4 * τ * (L * ∑ j, |A j k| + L * ∑ j, |B j k| + L ^ 2 * ∑ i, |b i k|
        + L ^ 2 * ∑ i, |a i k|) := by
    intro k
    set p : Fin d → ℝ := fun i => b i k - τ * tr (b i k / τ) with hp
    set q : Fin d → ℝ := fun i => a i k - τ * tr (a i k / τ) with hq
    set P : Fin d → ℝ := fun j => A j k - (τ * L) * tr (A j k / (τ * L)) with hP
    set Q : Fin d → ℝ := fun j => B j k - (τ * L) * tr (B j k / (τ * L)) with hQ
    have e : ∀ j, ∑ i, (sg (w (i, j)) - sg (v (i, j))) * a i k =
        P j - Q j + ∑ i, sg (v (i, j)) * p i - ∑ i, sg (v (i, j)) * q i := by
      intro j
      have e1 : ∑ i, sg (v (i, j)) * p i - ∑ i, sg (v (i, j)) * q i
          = B j k - ∑ i, sg (v (i, j)) * a i k := by
        rw [hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hp, hq, h1 i k]; ring
      have e2 : P j - Q j = A j k - B j k := by
        have := h2 j k
        simp only [hP, hQ, hA, hB, this]; ring
      rw [add_sub_assoc, e1, e2]
      simp only [hA, sub_mul, Finset.sum_sub_distrib]; ring
    have four : ∀ s t u z : ℝ, (s - t + u - z) ^ 2 ≤ 4 * (s ^ 2 + t ^ 2 + u ^ 2 + z ^ 2) := by
      intro s t u z
      nlinarith [sq_nonneg (s + t), sq_nonneg (s - u), sq_nonneg (s + z), sq_nonneg (t + u),
        sq_nonneg (t - z), sq_nonneg (u + z)]
    have b1 : ∑ j, P j ^ 2 ≤ τ * L * ∑ j, |A j k| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => round_scaled _ _ hσ)
    have b2 : ∑ j, Q j ^ 2 ≤ τ * L * ∑ j, |B j k| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => round_scaled _ _ hσ)
    have b3 : ∑ i, p i ^ 2 ≤ τ * ∑ i, |b i k| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => round_scaled _ _ hτ)
    have b4 : ∑ i, q i ^ 2 ≤ τ * ∑ i, |a i k| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => round_scaled _ _ hτ)
    calc _ ≤ ∑ j, 4 * (P j ^ 2 + Q j ^ 2 + (∑ i, sg (v (i, j)) * p i) ^ 2
            + (∑ i, sg (v (i, j)) * q i) ^ 2) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [e j]; exact four _ _ _ _
      _ = 4 * (∑ j, P j ^ 2 + ∑ j, Q j ^ 2 + ∑ j, (∑ i, sg (v (i, j)) * p i) ^ 2
            + ∑ j, (∑ i, sg (v (i, j)) * q i) ^ 2) := by
          rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]
      _ ≤ 4 * (τ * L * ∑ j, |A j k| + τ * L * ∑ j, |B j k| + L ^ 2 * (τ * ∑ i, |b i k|)
            + L ^ 2 * (τ * ∑ i, |a i k|)) := by
          gcongr
          · exact (hv p).trans (by gcongr)
          · exact (hv q).trans (by gcongr)
      _ = _ := by ring
  have sD : ∀ j, Summable fun k => (∑ i, (sg (w (i, j)) - sg (v (i, j))) * a i k) ^ 2 :=
    fun j => summable_sq_of_abs (summable_abs_sum sa _)
  have SA : Summable fun k => ∑ j, |A j k| := summable_sum (fun j _ => sA j)
  have SB : Summable fun k => ∑ j, |B j k| := summable_sum (fun j _ => sB j)
  have Sa : Summable fun k => ∑ j, |a j k| := summable_sum (fun j _ => sa j)
  have Sb : Summable fun k => ∑ j, |b j k| := summable_sum (fun j _ => sb j)
  have bd : ∀ (f : Fin d → ℕ → ℝ) (M : ℝ), (∀ j, Summable fun k => |f j k|) →
      (∀ j, ∑' k, |f j k| ≤ M) → ∑' k, ∑ j, |f j k| ≤ d * M := by
    intro f M hs hM
    rw [Summable.tsum_finsetSum (fun j _ => hs j)]
    refine (Finset.sum_le_sum (fun j _ => hM j)).trans ?_
    simp
  have key : ∑' k, ∑ j, (∑ i, (sg (w (i, j)) - sg (v (i, j))) * a i k) ^ 2 ≤
      4 * τ * (L * (d * (K * L)) + L * (d * (K * L)) + L ^ 2 * (d * K) + L ^ 2 * (d * K)) := by
    refine (Summable.tsum_le_tsum pt (summable_sum (fun j _ => sD j))
      ((((SA.mul_left L).add (SB.mul_left L)).add (Sb.mul_left (L^2))).add
        (Sa.mul_left (L^2)) |>.mul_left _)).trans ?_
    rw [tsum_mul_left, (((SA.mul_left L).add (SB.mul_left L)).add (Sb.mul_left (L^2))).tsum_add
        (Sa.mul_left (L^2)), ((SA.mul_left L).add (SB.mul_left L)).tsum_add (Sb.mul_left (L^2)),
        (SA.mul_left L).tsum_add (SB.mul_left L), tsum_mul_left, tsum_mul_left, tsum_mul_left,
        tsum_mul_left]
    have := bd A _ sA cwa
    have := bd B _ sB cvb
    have := bd a _ sa ca
    have := bd b _ sb cb
    gcongr
  calc _ ≤ ∑ j, K ^ 2 * ∑' k, (∑ i, (sg (w (i, j)) - sg (v (i, j))) * a i k) ^ 2 :=
        Finset.sum_le_sum (fun j _ => low (fun i => sg (w (i, j)) - sg (v (i, j))))
    _ = K ^ 2 * ∑' k, ∑ j, (∑ i, (sg (w (i, j)) - sg (v (i, j))) * a i k) ^ 2 := by
        rw [← Finset.mul_sum, Summable.tsum_finsetSum (fun j _ => sD j)]
    _ ≤ K ^ 2 * (4 * τ * (L * (d * (K * L)) + L * (d * (K * L)) + L ^ 2 * (d * K)
          + L ^ 2 * (d * K))) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

lemma sys_perm {d : ℕ} {K L : ℝ} {w : Fin d × Fin d → Bool} {a : Fin d → ℕ → ℝ}
    (h : Sys K L w a) (π : Equiv.Perm ℕ) : Sys K L w (fun i k => a i (π k)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (π.summable_iff (f := fun k => |a i k|)).2 (h1 i), fun i => ?_, fun j => ?_,
    fun x => ?_⟩
  · rw [π.tsum_eq (fun k => |a i k|)]; exact h2 i
  · rw [π.tsum_eq (fun k => |∑ i, sg (w (i, j)) * a i k|)]; exact h3 j
  · rw [π.tsum_eq (fun k => (∑ i, x i * a i k) ^ 2)]; exact h4 x

lemma coded {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (K L τ : ℝ) (hL : 0 < L) (hτ : 0 < τ)
    (hKN : 2 * d * (K / τ) ≤ N)
    (w : Fin d × Fin d → Bool) (a : Fin d → ℕ → ℝ) (ha : Sys K L w a) :
    ∃ b, Sys K L w b ∧ ∃ c : Fin N → ((Fin d ⊕ Fin d) × Fin N) × SignType,
      (∀ i k, tr (b i k / τ) = dec c (Sum.inl i) k) ∧
      (∀ j k, tr ((∑ i, sg (w (i, j)) * b i k) / (τ * L)) = dec c (Sum.inr j) k) := by
  obtain ⟨sa, ca, cwa, low⟩ := id ha
  have : Nonempty (Fin d ⊕ Fin d) := ⟨Sum.inl ⟨0, hd⟩⟩
  have hσ : 0 < τ * L := by positivity
  have sA : ∀ j, Summable fun k => |∑ i, sg (w (i, j)) * a i k| := fun j => summable_abs_sum sa _
  obtain ⟨π, c, hc⟩ := encode (ρ := Fin d ⊕ Fin d) N hN
    (Sum.elim (fun i k => a i k / τ) (fun j k => (∑ i, sg (w (i, j)) * a i k) / (τ * L)))
    (by
      rintro (i | j)
      · simp only [Sum.elim_inl, abs_div]; exact (sa i).div_const _
      · simp only [Sum.elim_inr, abs_div]; exact (sA j).div_const _)
    (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, abs_div, abs_of_pos hτ, abs_of_pos hσ, tsum_div_const]
      calc _ ≤ ∑ _i : Fin d, K / τ + ∑ _j : Fin d, (K * L) / (τ * L) := by
            gcongr with i _ j _
            · exact ca i
            · exact cwa j
        _ = 2 * d * (K / τ) := by
            simp
            field_simp
            ring
        _ ≤ N := hKN)
  exact ⟨_, sys_perm ha π, c, fun i k => hc (Sum.inl i) k, fun j k => hc (Sum.inr j) k⟩

lemma finite_bad (K : ℕ) (hK : 1 ≤ K) : ∃ d : ℕ, 0 < d ∧ ∃ w : Fin d × Fin d → Bool, ∃ L : ℝ,
    0 < L ∧ (∀ x : Fin d → ℝ, ∑ i, (∑ j, sg (w (i, j)) * x j) ^ 2 ≤ L ^ 2 * ∑ j, x j ^ 2) ∧
    ¬ ∃ a, Sys K L w a := by
  classical
  -- choice of parameters
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℕ, 0 < t ∧ 1536 * K ^ 4 * (1024 * K ^ 4 * t) ^ 5 < 2 ^ t := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 5 (r := (2:ℝ)) (by norm_num)
    have hpos : (0:ℝ) < 1 / (1536 * K ^ 4 * (1024 * K ^ 4) ^ 5) := by positivity
    obtain ⟨t, h1, h2⟩ := ((h.eventually (gt_mem_nhds hpos)).and
      (Filter.eventually_gt_atTop 0)).exists
    refine ⟨t, h2, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    have : (1536 * K ^ 4 * (1024 * K ^ 4 * t) ^ 5 : ℝ) < 2 ^ t := by
      calc _ = (t:ℝ) ^ 5 * (1536 * K ^ 4 * (1024 * K ^ 4) ^ 5) := by ring
        _ < _ := h1
        _ = _ := by ring
    exact_mod_cast this
  set m : ℕ := 1024 * K ^ 4 * t with hm
  have hKp : 0 < K := hK
  have hmp : 0 < m := by positivity
  set q : ℕ := 4096 * 1024 * 1024 * 16 * (K ^ 4 * t) ^ 4 with hq
  have hmq : m ^ 4 = 16 * q := by rw [hm, hq]; ring
  have hqp : 0 < q := by positivity
  set N : ℕ := 256 * K ^ 4 * m ^ 3 with hN
  have hNp : 0 < N := by positivity
  have htN : t * N = 4 * q := by
    have : 4 * (t * N) = m ^ 4 := by rw [hN, hm]; ring
    omega
  set d : ℕ := m ^ 2 with hd
  have hdp : 0 < d := by positivity
  set L : ℝ := Real.sqrt (2 * m ^ 3) with hL
  have hLp : 0 < L := by positivity
  have hL2 : L ^ 2 = 2 * m ^ 3 := Real.sq_sqrt (by positivity)
  set τ : ℝ := 1 / (128 * K ^ 3 * m) with hτ
  have hKr : (0:ℝ) < K := by exact_mod_cast hKp
  have hmr : (0:ℝ) < m := by exact_mod_cast hmp
  have hτp : 0 < τ := by positivity
  by_contra hcon
  push Not at hcon
  set F := univ.filter (fun w : Fin d × Fin d → Bool => gram w ≤ 4 * d ^ 3) with hF
  have opF : ∀ w ∈ F, ∀ x : Fin d → ℝ,
      ∑ i, (∑ j, sg (w (i, j)) * x j) ^ 2 ≤ L ^ 2 * ∑ j, x j ^ 2 := by
    intro w hw
    apply op_bound w _ (by positivity)
    rw [hL2]
    refine (Finset.mem_filter.1 hw).2.trans (le_of_eq ?_)
    rw [hd]; push_cast; ring
  have hdat : ∀ w : F, ∃ b, Sys K L w.1 b ∧ ∃ c : Fin N → ((Fin d ⊕ Fin d) × Fin N) × SignType,
      (∀ i k, tr (b i k / τ) = dec c (Sum.inl i) k) ∧
      (∀ j k, tr ((∑ i, sg (w.1 (i, j)) * b i k) / (τ * L)) = dec c (Sum.inr j) k) := by
    intro w
    obtain ⟨a, ha⟩ := hcon d hdp w.1 L hLp (opF w.1 w.2)
    refine coded hdp hNp K L τ hLp hτp (le_of_eq ?_) w.1 a ha
    rw [hτ, hd, hN]; push_cast; field_simp; ring
  choose b hb c hc1 hc2 using hdat
  have fib : ∀ y ∈ (univ : Finset (Fin N → ((Fin d ⊕ Fin d) × Fin N) × SignType)),
      ((univ : Finset F).filter (fun w => c w = y)).card ≤ 2 ^ (7 * q) := by
    intro y _
    rcases ((univ : Finset F).filter (fun w => c w = y)).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
    · rw [h0]; simp
    · rw [Finset.mem_filter] at hv
      have hcard : Fintype.card (Fin d × Fin d) = 16 * q := by
        rw [Fintype.card_prod, Fintype.card_fin, ← hmq, hd]; ring
      have hball := ball_count q hcard v.1
      have : ((univ : Finset F).filter (fun w => c w = y)).card ≤
          (univ.filter (fun w : Fin d × Fin d → Bool =>
            (univ.filter (fun p => w p ≠ v.1 p)).card ≤ q)).card := by
        apply Finset.card_le_card_of_injOn (fun w => w.1) _ (Subtype.val_injective.injOn)
        intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
        have hcw : c w = c v := hw.trans hv.2.symm
        have hp := pair K L τ hKr.le hLp hτp w.1 v.1 (b w) (b v) (hb w) (hb v)
          (op_transpose (fun i j => sg (v.1 (i, j))) _ (opF v.1 v.2) (by positivity))
          (fun i k => by rw [hc1, hc1, hcw]) (fun j k => by rw [hc2, hc2, hcw])
        have e : ∑ j, ∑ i, (sg (w.1 (i, j)) - sg (v.1 (i, j))) ^ 2 =
            4 * ((univ.filter (fun p => w.1 p ≠ v.1 p)).card : ℝ) := by
          rw [← Fintype.sum_prod_type_right (fun p : Fin d × Fin d => (sg (w.1 p) - sg (v.1 p)) ^ 2),
            Finset.card_filter]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          cases w.1 p <;> cases v.1 p <;> simp [sg] <;> norm_num
        rw [e, hL2] at hp
        have e3 : (16 * d * τ * K ^ 3 * (2 * m ^ 3) : ℝ) = 4 * q := by
          have : (m:ℝ) ^ 4 = 16 * q := by exact_mod_cast hmq
          rw [hτ, hd]; push_cast; field_simp; linarith
        rw [e3] at hp
        have : ((univ.filter (fun p => w.1 p ≠ v.1 p)).card : ℝ) ≤ q := by linarith
        exact_mod_cast this
      have h3 : ((univ.filter (fun w : Fin d × Fin d → Bool =>
            (univ.filter (fun p => w p ≠ v.1 p)).card ≤ q)).card) ≤ 2 ^ (7 * q) := by
        exact_mod_cast hball
      exact this.trans h3
  have hc := Finset.card_le_mul_card_image_of_maps_to (s := (univ : Finset F))
    (t := univ) (f := c) (fun _ _ => Finset.mem_univ _) (2 ^ (7 * q)) fib
  have hcodes : (univ : Finset (Fin N → ((Fin d ⊕ Fin d) × Fin N) × SignType)).card ≤
      2 ^ (4 * q) := by
    have h3 : Fintype.card SignType = 3 := rfl
    rw [Finset.card_univ, Fintype.card_fun]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, h3]
    rw [← htN, pow_mul 2 t N]
    apply Nat.pow_le_pow_left
    refine le_trans (le_of_eq ?_) ht.le
    rw [hd, hN]; ring
  have hg := good_count d hdp
  have hg' : 2 ^ (16 * q) ≤ 2 * F.card := by
    have : Fintype.card (Fin d × Fin d → Bool) = 2 ^ (16 * q) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hmq, hd]
      congr 1; ring
    rw [this] at hg
    have hg2 : (((2:ℕ) ^ (16 * q) : ℕ) : ℝ) ≤ ((2 * F.card : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact hg
    exact Nat.cast_le.1 hg2
  rw [Finset.card_univ, Fintype.card_coe] at hc
  have : 2 ^ (16 * q) ≤ 2 ^ (11 * q + 1) := by
    calc _ ≤ 2 * F.card := hg'
      _ ≤ 2 * (2 ^ (7 * q) * 2 ^ (4 * q)) := by gcongr; exact hc.trans (by gcongr)
      _ = _ := by rw [← pow_add]; ring
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
  omega


open scoped ENNReal NNReal Pointwise

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A Riesz basis of `H` is the image of an orthonormal basis (indexed by `ℕ`) under a bounded
invertible linear operator with bounded inverse. -/
def IsRieszBasis (e : ℕ → H) : Prop :=
  ∃ (b : HilbertBasis ℕ ℂ H) (T : H ≃L[ℂ] H), ∀ n, e n = T (b n)

/-- The `ℓ¹`-norm `∑ₙ |⟨x, eₙ⟩|` of `x` with respect to the sequence `e`, a number in `[0, ∞]`. -/
noncomputable def l1Norm (e : ℕ → H) (x : H) : ℝ≥0∞ := ∑' n, ‖inner ℂ x (e n)‖ₑ

/-- A set `M ⊆ H` is `ℓ¹`-bounded if there is a Riesz basis `e` of `H` such that
`sup_{x ∈ M} ∑ₙ |⟨x, eₙ⟩| < ∞`. -/
def IsL1Bounded (M : Set H) : Prop :=
  ∃ e : ℕ → H, IsRieszBasis e ∧ (⨆ x ∈ M, l1Norm e x) < ⊤

/-- The space `H_E` of all `x ∈ H` with `∑ₙ |⟨x, eₙ⟩| < ∞`. -/
def HE (e : ℕ → H) : Set H := {x | l1Norm e x < ⊤}

end Defs

section Top

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma exists_onb [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (HilbertBasis ℕ ℂ H) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  have ho := b.orthonormal
  have hc : w.Countable := by
    have hd : w.PairwiseDisjoint (fun x => Metric.ball x (1/2)) := by
      intro x hx y hy hxy
      apply Metric.ball_disjoint_ball
      have h1 : inner ℂ x y = (0:ℂ) := by
        have := ho.2 (i := ⟨x, hx⟩) (j := ⟨y, hy⟩) (by simpa using hxy)
        simpa [hb] using this
      have n1 : ‖x‖ = 1 := by simpa [hb] using ho.1 ⟨x, hx⟩
      have n2 : ‖y‖ = 1 := by simpa [hb] using ho.1 ⟨y, hy⟩
      have h2 := @norm_sub_sq ℂ H _ _ _ x y
      rw [h1, n1, n2] at h2
      simp at h2
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (x - y)]
    exact hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun x _ => ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  have hi : Infinite w := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    have := Fintype.ofFinite w
    exact hinf (b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite)
  have := hc.to_subtype
  obtain ⟨φ⟩ : Nonempty (ℕ ≃ w) := nonempty_equiv_of_countable
  refine ⟨HilbertBasis.mk (v := fun n => b (φ n)) (ho.comp φ φ.injective) ?_⟩
  have : Set.range (fun n => b (φ n)) = Set.range b := φ.surjective.range_comp b
  rw [this, b.dense_span]

/-- Splitting a complex sequence into its real and imaginary parts. -/
noncomputable def spl (f : ℕ → ℂ) (k : ℕ) : ℝ :=
  Sum.elim (fun n => (f n).re) (fun n => (f n).im) (Equiv.natSumNatEquivNat.symm k)

lemma spl_lin {ι : Type*} [Fintype ι] (x : ι → ℝ) (f : ι → ℕ → ℂ) (k : ℕ) :
    ∑ i, x i * spl (f i) k = spl (fun n => ∑ i, (x i : ℂ) * f i n) k := by
  unfold spl
  rcases Equiv.natSumNatEquivNat.symm k with n | n <;> simp

lemma spl_abs (f : ℕ → ℂ) (h : Summable fun n => ‖f n‖) :
    (Summable fun k => |spl f k|) ∧ ∑' k, |spl f k| ≤ 2 * ∑' n, ‖f n‖ := by
  have s1 : Summable fun n => |(f n).re| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => Complex.abs_re_le_norm _) h
  have s2 : Summable fun n => |(f n).im| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => Complex.abs_im_le_norm _) h
  set g : ℕ ⊕ ℕ → ℝ := fun s => |Sum.elim (fun n => (f n).re) (fun n => (f n).im) s| with hg
  have hs : HasSum g ((∑' n, |(f n).re|) + ∑' n, |(f n).im|) :=
    HasSum.sum (f := g) (by simpa [hg, Function.comp_def] using s1.hasSum)
      (by simpa [hg, Function.comp_def] using s2.hasSum)
  have hs' := (Equiv.natSumNatEquivNat.symm.hasSum_iff (f := g)).2 hs
  refine ⟨hs'.summable, ?_⟩
  have e : ∑' k, |spl f k| = _ := hs'.tsum_eq
  rw [e, two_mul]
  exact add_le_add (s1.tsum_le_tsum (fun n => Complex.abs_re_le_norm _) h)
    (s2.tsum_le_tsum (fun n => Complex.abs_im_le_norm _) h)

lemma spl_sq (f : ℕ → ℂ) (h : Summable fun n => ‖f n‖ ^ 2) :
    ∑' k, spl f k ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
  have e0 : ∀ n, ‖f n‖ ^ 2 = (f n).re ^ 2 + (f n).im ^ 2 := by
    intro n; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have s1 : Summable fun n => (f n).re ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by rw [e0]; nlinarith [sq_nonneg (f n).im]) h
  have s2 : Summable fun n => (f n).im ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by rw [e0]; nlinarith [sq_nonneg (f n).re]) h
  set g : ℕ ⊕ ℕ → ℝ := fun s => (Sum.elim (fun n => (f n).re) (fun n => (f n).im) s) ^ 2 with hg
  have hs : HasSum g ((∑' n, (f n).re ^ 2) + ∑' n, (f n).im ^ 2) :=
    HasSum.sum (f := g) (by simpa [hg, Function.comp_def] using s1.hasSum)
      (by simpa [hg, Function.comp_def] using s2.hasSum)
  have hs' := (Equiv.natSumNatEquivNat.symm.hasSum_iff (f := g)).2 hs
  have e : ∑' k, spl f k ^ 2 = _ := hs'.tsum_eq
  rw [e, ← s1.tsum_add s2]
  exact tsum_congr (fun n => (e0 n).symm)

omit [CompleteSpace H] in
lemma parseval (b : HilbertBasis ℕ ℂ H) (y : H) : HasSum (fun n => ‖inner ℂ y (b n)‖ ^ 2) (‖y‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner y y)
  have e : (inner ℂ y y : ℂ).re = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e] at h
  convert h using 2 with n
  rw [← inner_conj_symm (b n) y, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma riesz_low (G : ℕ → H) (hG : IsRieszBasis G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : H,
    (Summable fun n => ‖inner ℂ x (G n)‖ ^ 2) ∧
    ‖x‖ ^ 2 ≤ C ^ 2 * ∑' n, ‖inner ℂ x (G n)‖ ^ 2 := by
  obtain ⟨g, T, hT⟩ := hG
  refine ⟨‖(T.symm : H →L[ℂ] H)‖, norm_nonneg _, fun x => ?_⟩
  set y := ContinuousLinearMap.adjoint (T : H →L[ℂ] H) x with hy
  have e : ∀ n, inner ℂ x (G n) = inner ℂ y (g n) := by
    intro n
    rw [hT, hy, ContinuousLinearMap.adjoint_inner_left]; rfl
  simp_rw [e]
  refine ⟨(parseval g y).summable, ?_⟩
  rw [(parseval g y).tsum_eq]
  have h1 : ‖x‖ ^ 2 ≤ ‖y‖ * (‖(T.symm : H →L[ℂ] H)‖ * ‖x‖) := by
    have h2 : inner ℂ y (T.symm x) = inner ℂ x x := by
      rw [hy, ContinuousLinearMap.adjoint_inner_left]; simp
    have h3 : ‖(inner ℂ x x : ℂ)‖ = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← h3, ← h2]
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    exact (T.symm : H →L[ℂ] H).le_opNorm x
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]; positivity
  · have : ‖x‖ ≤ ‖(T.symm : H →L[ℂ] H)‖ * ‖y‖ := by
      apply le_of_mul_le_mul_right _ h0
      calc _ = ‖x‖ ^ 2 := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    calc _ ≤ (‖(T.symm : H →L[ℂ] H)‖ * ‖y‖) ^ 2 := by gcongr
      _ = _ := by ring

omit [CompleteSpace H] in
lemma l1Norm_real (G : ℕ → H) (x : H) (R : ℝ≥0) (h : l1Norm G x ≤ R) :
    (Summable fun n => ‖inner ℂ x (G n)‖) ∧ ∑' n, ‖inner ℂ x (G n)‖ ≤ R := by
  unfold l1Norm at h
  have hs : Summable fun n => ‖inner ℂ x (G n)‖₊ := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    exact (h.trans_lt ENNReal.coe_lt_top).ne
  refine ⟨NNReal.summable_coe.2 hs, ?_⟩
  have : ((∑' n, ‖inner ℂ x (G n)‖₊ : ℝ≥0) : ℝ≥0∞) ≤ R := by
    rw [ENNReal.coe_tsum hs]; exact h
  have h2 : (∑' n, ‖inner ℂ x (G n)‖₊ : ℝ≥0) ≤ R := by exact_mod_cast this
  have h3 : ((∑' n, ‖inner ℂ x (G n)‖₊ : ℝ≥0) : ℝ) ≤ R := by exact_mod_cast h2
  rw [NNReal.coe_tsum] at h3
  exact h3

/-- The finite rank operator attached to a sign matrix and a finite orthonormal family. -/
noncomputable def blk {d : ℕ} (u : Fin d → H) (w : Fin d × Fin d → Bool) (L : ℝ) : H →L[ℂ] H :=
  ∑ i, (∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) • innerSL ℂ (u j)).smulRight (u i)

omit [CompleteSpace H] in
lemma blk_apply {d : ℕ} (u : Fin d → H) (w : Fin d × Fin d → Bool) (L : ℝ) (x : H) :
    blk u w L x = ∑ i, (∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) * inner ℂ (u j) x) • u i := by
  simp [blk]

omit [CompleteSpace H] in
lemma blk_norm {d : ℕ} (u : Fin d → H) (hu : Orthonormal ℂ u) (w : Fin d × Fin d → Bool) (L : ℝ)
    (hL : 0 < L)
    (h : ∀ x : Fin d → ℝ, ∑ i, (∑ j, sg (w (i, j)) * x j) ^ 2 ≤ L ^ 2 * ∑ j, x j ^ 2) :
    ‖blk u w L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul, blk_apply]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  set z : Fin d → ℂ := fun j => inner ℂ (u j) x with hz
  have e1 : ‖∑ i, (∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) * z j) • u i‖ ^ 2 =
      ∑ i, ‖∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) * z j‖ ^ 2 := by
    have h1 := hu.inner_sum (fun i => ∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) * z j)
      (fun i => ∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) * z j) univ
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.re_sum] at h2
    convert h2 using 1
    · norm_cast
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have e2 : ∀ i, ‖∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) * z j‖ ^ 2 =
      ((∑ j, sg (w (i, j)) * (z j).re) ^ 2 + (∑ j, sg (w (i, j)) * (z j).im) ^ 2) / L ^ 2 := by
    intro i
    have r1 : (∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) * z j).re =
        (∑ j, sg (w (i, j)) * (z j).re) / L := by
      rw [Complex.re_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.re_ofReal_mul]; ring
    have r2 : (∑ j, ((sg (w (i, j)) / L : ℝ) : ℂ) * z j).im =
        (∑ j, sg (w (i, j)) * (z j).im) / L := by
      rw [Complex.im_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.im_ofReal_mul]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, r1, r2]
    field_simp
  rw [e1]
  simp_rw [e2]
  rw [← Finset.sum_div, Finset.sum_add_distrib, div_le_iff₀ (by positivity)]
  have b1 := h (fun j => (z j).re)
  have b2 := h (fun j => (z j).im)
  have b3 : ∑ j, ‖z j‖ ^ 2 ≤ ‖x‖ ^ 2 := hu.sum_inner_products_le x
  have b4 : ∑ j, ‖z j‖ ^ 2 = ∑ j, (z j).re ^ 2 + ∑ j, (z j).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [b4] at b3
  calc _ ≤ L ^ 2 * ∑ j, (z j).re ^ 2 + L ^ 2 * ∑ j, (z j).im ^ 2 := add_le_add b1 b2
    _ = L ^ 2 * (∑ j, (z j).re ^ 2 + ∑ j, (z j).im ^ 2) := by ring
    _ ≤ L ^ 2 * ‖x‖ ^ 2 := by gcongr
    _ = _ := by ring

lemma core [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (b : HilbertBasis ℕ ℂ H) (T : H ≃L[ℂ] H), ∀ G : ℕ → H, IsRieszBasis G → ∀ R : ℝ≥0,
      (∀ n, l1Norm G (b n) ≤ R) → (∀ n, l1Norm G (T (b n)) ≤ R) → False := by
  classical
  obtain ⟨b⟩ := exists_onb hinf
  have hfb := fun n : ℕ => finite_bad (4 ^ (n + 2)) (Nat.one_le_pow _ _ (by norm_num))
  choose d hd w L hL hop hbad using hfb
  have i1 : Infinite (Σ n, Fin (d n)) :=
    Infinite.of_injective (fun n => (⟨n, ⟨0, hd n⟩⟩ : Σ n, Fin (d n)))
      (fun a b h => congrArg Sigma.fst h)
  obtain ⟨φ⟩ : Nonempty ((Σ n, Fin (d n)) ≃ ℕ) := nonempty_equiv_of_countable
  set u : ∀ n, Fin (d n) → H := fun n i => b (φ ⟨n, i⟩) with hu
  have ho : ∀ n, Orthonormal ℂ (u n) := fun n =>
    b.orthonormal.comp (fun i => φ ⟨n, i⟩) (fun i j h => by simpa using φ.injective h)
  have hin : ∀ n m i j, inner ℂ (u n i) (u m j) =
      if (⟨n, i⟩ : Σ n, Fin (d n)) = ⟨m, j⟩ then (1:ℂ) else 0 := by
    intro n m i j
    rw [hu]
    simp only
    rw [orthonormal_iff_ite.1 b.orthonormal]
    simp only [φ.injective.eq_iff]
  set B : ℕ → H →L[ℂ] H := fun n => (((1/2 : ℝ) ^ (n + 2) : ℝ) : ℂ) • blk (u n) (w n) (L n) with hB
  have hBn : ∀ n, ‖B n‖ ≤ (1/4) * (1/2 : ℝ) ^ n := by
    intro n
    rw [hB]
    simp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (1/2 : ℝ) ^ (n + 2) * 1 := by
          gcongr; exact blk_norm _ (ho n) _ _ (hL n) (hop n)
      _ = _ := by ring
  have hg : Summable fun n : ℕ => (1/4) * (1/2 : ℝ) ^ n := summable_geometric_two.mul_left _
  have hBs : Summable B := Summable.of_norm_bounded hg hBn
  have hS : ‖∑' n, B n‖ < 1 := by
    refine (tsum_of_norm_bounded hg.hasSum hBn).trans_lt ?_
    rw [tsum_mul_left, tsum_geometric_two]; norm_num
  set T : H ≃L[ℂ] H := ContinuousLinearEquiv.unitsEquiv ℂ H (Units.oneSub (∑' n, B n) hS) with hT
  have hTx : ∀ x, T x = x - ∑' n, B n x := by
    intro x
    rw [hT, ContinuousLinearEquiv.unitsEquiv_apply, Units.val_oneSub]
    have : (∑' n, B n) x = ∑' n, B n x :=
      (ContinuousLinearMap.apply ℂ H x).map_tsum hBs
    simp [this]
  have hBu : ∀ n j, ∑' m, B m (u n j) =
      (((1/2 : ℝ) ^ (n + 2) : ℝ) : ℂ) • ∑ i, ((sg (w n (i, j)) / L n : ℝ) : ℂ) • u n i := by
    intro n j
    rw [tsum_eq_single n]
    · rw [hB]
      simp only [smul_apply, blk_apply, hin]
      simp
    · intro m hm
      rw [hB]
      simp only [smul_apply, blk_apply, hin]
      simp [hm]
  refine ⟨b, T, fun G hG R h1 h2 => ?_⟩
  obtain ⟨C, hC0, hC⟩ := riesz_low G hG
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (4 * (R:ℝ)) (max C 1)) (one_lt_two (α := ℝ))
  have hn1 : 4 * (R:ℝ) ≤ 2 ^ n := (le_max_left _ _).trans hn.le
  have hn2 : C ≤ 2 ^ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn.le
  have h2n : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hK : (((4 ^ (n + 2) : ℕ)) : ℝ) = 16 * 2 ^ n * 2 ^ n := by
    push_cast
    rw [pow_add, show (4:ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  have hKC : C ≤ ((4 ^ (n + 2) : ℕ) : ℝ) := by rw [hK]; nlinarith
  have hKR : 2 * (R:ℝ) ≤ ((4 ^ (n + 2) : ℕ) : ℝ) := by
    rw [hK]; have := R.2; nlinarith
  apply hbad n
  have comb : ∀ x : Fin (d n) → ℝ, ∀ k, ∑ i, (x i : ℂ) * inner ℂ (u n i) (G k) =
      inner ℂ (∑ i, (x i : ℂ) • u n i) (G k) := by
    intro x k
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [inner_smul_left, Complex.conj_ofReal]
  refine ⟨fun i => spl (fun k => inner ℂ (u n i) (G k)), fun i => ?_, fun i => ?_, fun j => ?_,
    fun x => ?_⟩
  · exact (spl_abs _ (l1Norm_real G _ R (h1 _)).1).1
  · have h3 := l1Norm_real G _ R (h1 (φ ⟨n, i⟩))
    refine (spl_abs _ h3.1).2.trans (le_trans ?_ hKR)
    gcongr
    exact h3.2
  · simp_rw [spl_lin, comb]
    have h3 := l1Norm_real G _ R (h1 (φ ⟨n, j⟩))
    have h4 := l1Norm_real G _ R (h2 (φ ⟨n, j⟩))
    set v : H := ∑ i, ((sg (w n (i, j)) : ℝ) : ℂ) • u n i with hv
    have hLc : (L n : ℂ) ≠ 0 := by exact_mod_cast (hL n).ne'
    have e : v = ((L n * 2 ^ (n + 2) : ℝ) : ℂ) • (u n j - T (u n j)) := by
      rw [hTx, hBu, sub_sub_cancel, smul_smul, Finset.smul_sum, hv]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul]
      congr 1
      push_cast
      field_simp
      rw [mul_assoc, ← mul_pow]; norm_num
    have bdd : ∀ k, ‖inner ℂ v (G k)‖ ≤ L n * 2 ^ (n + 2) *
        (‖inner ℂ (u n j) (G k)‖ + ‖inner ℂ (T (u n j)) (G k)‖) := by
      intro k
      have hp : 0 < L n * 2 ^ (n + 2) := mul_pos (hL n) (by positivity)
      rw [e, inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hp.le, inner_sub_left]
      gcongr
      exact norm_sub_le _ _
    have s0 := (h3.1.add h4.1).mul_left (L n * 2 ^ (n + 2))
    have s1 : Summable fun k => ‖inner ℂ v (G k)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bdd s0
    refine (spl_abs _ s1).2.trans ?_
    have t1 := s1.tsum_le_tsum bdd s0
    rw [tsum_mul_left, h3.1.tsum_add h4.1] at t1
    have hLn := hL n
    calc _ ≤ 2 * (L n * 2 ^ (n + 2) * (R + R)) := by
          gcongr
          refine t1.trans ?_
          gcongr
          · exact h3.2
          · exact h4.2
      _ = (4 * 2 ^ n * (4 * R)) * L n := by ring
      _ ≤ (4 * 2 ^ n * 2 ^ n) * L n := by gcongr
      _ ≤ _ := by rw [hK]; gcongr; nlinarith
  · simp_rw [spl_lin, comb]
    have h3 := hC (∑ i, (x i : ℂ) • u n i)
    rw [spl_sq _ h3.1]
    have e : ‖∑ i, (x i : ℂ) • u n i‖ ^ 2 = ∑ i, x i ^ 2 := by
      have h1 := (ho n).inner_sum (fun i => (x i : ℂ)) (fun i => (x i : ℂ)) univ
      rw [inner_self_eq_norm_sq_to_K] at h1
      have h2 : ((‖∑ i, (x i : ℂ) • u n i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, x i ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine h1.trans (Finset.sum_congr rfl (fun i _ => ?_))
        rw [Complex.conj_ofReal, sq]
      exact_mod_cast h2
    rw [← e]
    refine h3.2.trans ?_
    have : 0 ≤ ∑' k, ‖inner ℂ (∑ i, (x i : ℂ) • u n i) (G k)‖ ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
    gcongr

/-- The bounded operator `ℓ¹ → H`, `c ↦ ∑ₙ cₙ bₙ`. -/
lemma exists_synth (b : HilbertBasis ℕ ℂ H) : ∃ J : lp (fun _ : ℕ => ℂ) 1 →L[ℂ] H,
    ∀ c, HasSum (fun n => c n • b n) (J c) := by
  have nb : ∀ n, ‖b n‖ = 1 := b.orthonormal.1
  have hn : ∀ c : lp (fun _ : ℕ => ℂ) 1, HasSum (fun n => ‖c n‖) ‖c‖ := by
    intro c
    have := lp.hasSum_norm (p := 1) (by norm_num) c
    simpa using this
  have hs : ∀ c : lp (fun _ : ℕ => ℂ) 1, Summable fun n => c n • b n := by
    intro c
    apply Summable.of_norm
    simpa [norm_smul, nb] using (hn c).summable
  refine ⟨LinearMap.mkContinuous
    { toFun := fun c => ∑' n, c n • b n
      map_add' := fun c c' => by
        rw [← (hs c).tsum_add (hs c')]
        exact tsum_congr (fun n => by simp [add_smul])
      map_smul' := fun r c => by
        rw [RingHom.id_apply, ← (hs c).tsum_const_smul r]
        exact tsum_congr (fun n => by simp [mul_smul]) } 1 ?_, fun c => (hs c).hasSum⟩
  intro c
  rw [one_mul]
  exact tsum_of_norm_bounded (hn c) (fun n => by rw [norm_smul, nb, mul_one])

/-- Uniform boundedness: if `V (∑ cₙ bₙ)` has finite `ℓ¹`-norm for all `c ∈ ℓ¹`, then the vectors
`V bₙ` have uniformly bounded `ℓ¹`-norm. -/
lemma unif_bound (b : HilbertBasis ℕ ℂ H) (V : H →L[ℂ] H) (G : ℕ → H)
    (h : ∀ x : H, (Summable fun n => ‖inner ℂ x (b n)‖) → l1Norm G (V x) < ⊤) :
    ∃ R : ℝ≥0, ∀ n, l1Norm G (V (b n)) ≤ R := by
  classical
  obtain ⟨J, hJ⟩ := exists_synth b
  have hcoef : ∀ c n, inner ℂ (b n) (J c) = c n := by
    intro c n
    have h1 := (hJ c).mapL (innerSL ℂ (b n))
    have h2 : HasSum (fun k => innerSL ℂ (b n) (c k • b k)) (c n) := by
      convert hasSum_ite_eq n (c n) using 2 with k
      rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
      by_cases hk : k = n
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    simpa using h1.unique h2
  let g : (Finset ℕ × (ℕ → Metric.closedBall (0:ℂ) 1)) → (lp (fun _ : ℕ => ℂ) 1 →L[ℂ] ℂ) :=
    fun p => ∑ n ∈ p.1, (p.2 n : ℂ) • ((innerSL ℂ (G n)).comp (V.comp J))
  have hg : ∀ p c, g p c = ∑ n ∈ p.1, (p.2 n : ℂ) * inner ℂ (G n) (V (J c)) := by
    intro p c
    simp [g]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) (by
    intro c
    have hfin : l1Norm G (V (J c)) < ⊤ := by
      apply h
      have hc := lp.hasSum_norm (p := 1) (by norm_num) c
      have hc2 : Summable fun n => ‖c n‖ := by simpa using hc.summable
      refine hc2.congr (fun n => ?_)
      rw [← hcoef c n, norm_inner_symm]
    obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, l1Norm G (V (J c)) ≤ R :=
      ⟨(l1Norm G (V (J c))).toNNReal, (ENNReal.coe_toNNReal hfin.ne).ge⟩
    have h3 := l1Norm_real G _ R hR
    refine ⟨R, fun p => ?_⟩
    rw [hg]
    refine (norm_sum_le _ _).trans (le_trans ?_ h3.2)
    refine le_trans (Finset.sum_le_sum (fun n _ => ?_)) (h3.1.sum_le_tsum p.1 (fun _ _ => norm_nonneg _))
    rw [norm_mul, norm_inner_symm]
    have : ‖(p.2 n : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (p.2 n).2
    exact mul_le_of_le_one_left (norm_nonneg _) this)
  refine ⟨C.toNNReal, fun k => ?_⟩
  have hJk : J (lp.single 1 k (1:ℂ)) = b k := by
    refine (hJ _).unique ?_
    convert hasSum_ite_eq k (b k) using 2 with n
    by_cases hn : n = k
    · subst hn; simp
    · simp [hn]
  unfold l1Norm
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le (fun F => ?_)
  let s : ℕ → Metric.closedBall (0:ℂ) 1 := fun n =>
    ⟨(starRingEnd ℂ) (inner ℂ (G n) (V (b k))) / ‖(inner ℂ (G n) (V (b k)) : ℂ)‖, by
      rw [mem_closedBall_zero_iff, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
      exact div_self_le_one _⟩
  have h1 := (g (F, s)).le_opNorm (lp.single 1 k (1:ℂ))
  have hsn : ‖lp.single (E := fun _ : ℕ => ℂ) 1 k (1:ℂ)‖ = 1 := by
    rw [lp.norm_single (by norm_num)]; simp
  rw [hsn, mul_one, hg, hJk] at h1
  have h2 : ∑ n ∈ F, (s n : ℂ) * inner ℂ (G n) (V (b k)) =
      ((∑ n ∈ F, ‖(inner ℂ (V (b k)) (G n) : ℂ)‖ : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [norm_inner_symm (V (b k)) (G n)]
    simp only [s]
    by_cases h0 : (inner ℂ (G n) (V (b k)) : ℂ) = 0
    · simp [h0]
    · have h0' : ((‖(inner ℂ (G n) (V (b k)) : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by simpa using h0
      rw [div_mul_eq_mul_div, div_eq_iff h0', mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at h1
  have h3 := h1.trans (hC (F, s))
  calc ∑ n ∈ F, ‖(inner ℂ (V (b k)) (G n) : ℂ)‖ₑ
      = ENNReal.ofReal (∑ n ∈ F, ‖(inner ℂ (V (b k)) (G n) : ℂ)‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        simp
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal h3

omit [CompleteSpace H] in
lemma bounded_iff (e : ℕ → H) (M : Set H) :
    (⨆ x ∈ M, l1Norm e x) < ⊤ ↔ ∃ R : ℝ≥0, ∀ x ∈ M, l1Norm e x ≤ R := by
  constructor
  · intro h
    refine ⟨(⨆ x ∈ M, l1Norm e x).toNNReal, fun x hx => ?_⟩
    rw [ENNReal.coe_toNNReal h.ne]
    exact le_iSup₂ (f := fun x (_ : x ∈ M) => l1Norm e x) x hx
  · rintro ⟨R, hR⟩
    exact lt_of_le_of_lt (iSup₂_le hR) ENNReal.coe_lt_top

/-- The image of an orthonormal basis under an invertible operator is `ℓ¹`-bounded, with
respect to its dual basis. -/
lemma dual_basis (b : HilbertBasis ℕ ℂ H) (T : H ≃L[ℂ] H) : ∃ r : ℕ → H, IsRieszBasis r ∧
    ∀ x n, inner ℂ (T x) (r n) = inner ℂ x (b n) := by
  let A : H →L[ℂ] H := ContinuousLinearMap.adjoint (T : H →L[ℂ] H)
  let A' : H →L[ℂ] H := ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H)
  have h1 : ∀ x, A (A' x) = x := by
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    simp
  have h2 : ∀ x, A' (A x) = x := by
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    simp
  refine ⟨fun n => A' (b n), ⟨b, ContinuousLinearEquiv.equivOfInverse A' A h1 h2, fun n => rfl⟩,
    fun x n => ?_⟩
  change inner ℂ (T x) (ContinuousLinearMap.adjoint (T.symm : H →L[ℂ] H) (b n)) = _
  rw [ContinuousLinearMap.adjoint_inner_right]; simp

lemma basis_bounded (b : HilbertBasis ℕ ℂ H) (T : H ≃L[ℂ] H) :
    IsL1Bounded (insert 0 (Set.range fun n => T (b n))) := by
  obtain ⟨r, hr, hrb⟩ := dual_basis b T
  refine ⟨r, hr, (bounded_iff _ _).2 ⟨1, ?_⟩⟩
  rintro x (rfl | ⟨k, rfl⟩)
  · simp [l1Norm]
  · unfold l1Norm
    simp only [hrb]
    rw [tsum_eq_single k]
    · rw [orthonormal_iff_ite.1 b.orthonormal]; simp
    · intro n hn
      rw [orthonormal_iff_ite.1 b.orthonormal]; simp [Ne.symm hn]

end Top

/-- Conjectures 4.13 and 3.15 of C. Heil and P.-T. Yu, *ℓ¹-Bounded Sets*, arXiv:2307.05536.
`H` is any separable infinite-dimensional complex Hilbert space (all of them are isometric).
* Conjecture 4.13: the collection of `ℓ¹`-bounded subsets of `H` is not closed under finite unions
  (first clause) and not closed under finite sums `M + N = {x + y}` (second clause).
* Conjecture 3.15: the collection of `H_E` spaces, `E` a Riesz basis, is not closed under finite
  unions or finite sums, in the sense of Section 3.5 and Theorem 3.14 of the paper: there are Riesz
  bases `E`, `R` such that `H_E ∪ H_R` (third clause), respectively `H_E + H_R` (fourth clause), is
  not contained in `H_G` for any Riesz basis `G`; in particular it is not equal to any `H_G`. -/
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    (∃ M N : Set H, IsL1Bounded M ∧ IsL1Bounded N ∧ ¬ IsL1Bounded (M ∪ N)) ∧
    (∃ M N : Set H, IsL1Bounded M ∧ IsL1Bounded N ∧ ¬ IsL1Bounded (M + N)) ∧
    (∃ E R : ℕ → H, IsRieszBasis E ∧ IsRieszBasis R ∧
      ∀ G : ℕ → H, IsRieszBasis G → ¬ (HE E ∪ HE R ⊆ HE G)) ∧
    (∃ E R : ℕ → H, IsRieszBasis E ∧ IsRieszBasis R ∧
      ∀ G : ℕ → H, IsRieszBasis G → ¬ (HE E + HE R ⊆ HE G))

theorem solution : Statement := by
  intro H _ _ _ _ hinf
  obtain ⟨b, T, hcore⟩ := core hinf
  have hb1 : IsL1Bounded (insert 0 (Set.range fun n => b n)) := by
    simpa using basis_bounded b (ContinuousLinearEquiv.refl ℂ H)
  have hb2 := basis_bounded b T
  have hU : ¬ IsL1Bounded
      ((insert 0 (Set.range fun n => b n)) ∪ (insert 0 (Set.range fun n => T (b n)))) := by
    rintro ⟨G, hG, hR⟩
    obtain ⟨R, hR⟩ := (bounded_iff _ _).1 hR
    exact hcore G hG R (fun n => hR _ (Or.inl (Or.inr ⟨n, rfl⟩)))
      (fun n => hR _ (Or.inr (Or.inr ⟨n, rfl⟩)))
  obtain ⟨r, hr, hrb⟩ := dual_basis b T
  have hbR : IsRieszBasis (fun n => b n) := ⟨b, ContinuousLinearEquiv.refl ℂ H, fun _ => rfl⟩
  have hsub : ∀ G : ℕ → H, IsRieszBasis G → ¬ (HE (fun n => b n) ∪ HE r ⊆ HE G) := by
    intro G hG hs
    have fin : ∀ x : H, (Summable fun n => ‖inner ℂ x (b n)‖) →
        ∑' n, ‖(inner ℂ x (b n) : ℂ)‖ₑ < ⊤ := fun x hx => by
      have h : Summable fun n => ‖(inner ℂ x (b n) : ℂ)‖₊ := NNReal.summable_coe.1 hx
      exact lt_top_iff_ne_top.2 (ENNReal.tsum_coe_ne_top_iff_summable.2 h)
    obtain ⟨R1, h1⟩ := unif_bound b (ContinuousLinearMap.id ℂ H) G
      (fun x hx => hs (Or.inl (fin x hx)))
    obtain ⟨R2, h2⟩ := unif_bound b (T : H →L[ℂ] H) G (fun x hx => hs (Or.inr (by
      change l1Norm r (T x) < ⊤
      unfold l1Norm
      simp only [hrb]
      exact fin x hx)))
    refine hcore G hG (max R1 R2) (fun n => (h1 n).trans ?_) (fun n => (h2 n).trans ?_)
    · exact_mod_cast le_max_left _ _
    · exact_mod_cast le_max_right _ _
  refine ⟨⟨_, _, hb1, hb2, hU⟩, ⟨_, _, hb1, hb2, ?_⟩, ⟨_, r, hbR, hr, hsub⟩,
    ⟨_, r, hbR, hr, fun G hG hs => hsub G hG ?_⟩⟩
  · rintro ⟨G, hG, hR⟩
    refine hU ⟨G, hG, lt_of_le_of_lt (biSup_mono ?_) hR⟩
    rintro x (hx | hx)
    · exact Set.mem_add.2 ⟨x, hx, 0, Or.inl rfl, add_zero x⟩
    · exact Set.mem_add.2 ⟨0, Or.inl rfl, x, hx, zero_add x⟩
  · have z : ∀ e : ℕ → H, (0:H) ∈ HE e := fun e => by simp [HE, l1Norm]
    rintro x (hx | hx)
    · exact hs (Set.mem_add.2 ⟨x, hx, 0, z _, add_zero x⟩)
    · exact hs (Set.mem_add.2 ⟨0, z _, x, hx, zero_add x⟩)

end Swarm
