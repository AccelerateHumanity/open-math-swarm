import Mathlib

/-!
# Combinatorial wall-crossing for the sign representation of prime size

G. Dobrovolska, arXiv:2303.03291, Conjecture 2.2.

Partitions are multisets of positive natural numbers (the multiset of parts), so that the
concatenation `∪` of partitions is the sum of multisets.
-/

namespace Swarm

/-! ## Definitions -/

/-- The transpose (conjugate) of a partition: its parts are the lengths of the columns,
`#{x ∈ μ : x > j}` for `0 ≤ j < (largest part)`. -/
def transpose (μ : Multiset ℕ) : Multiset ℕ :=
  (Multiset.range μ.sup).map fun j => μ.countP (j < ·)

/-- The numbers of boxes of the `e`-rim in the successive rows of a partition, given as the weakly
decreasing list of its parts. The rim is walked from the end of the first row to the first box of
the last row; in the row of length `a` followed by a row of length `b` it has `a - b + 1` boxes, in
the last row `a` boxes. The `e`-rim consists of segments of `e` boxes: `t` is the number of boxes
still missing in the current segment, and as soon as a segment is complete the next one starts at
the end of the next row. (The last segment may be shorter.) The `e`-rim is `eRim e e l`. -/
def eRim (e : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | t, [a] => [min t a]
  | t, a :: b :: l =>
      min t (a - b + 1) :: eRim e (if t ≤ a - b + 1 then e else t - (a - b + 1)) (b :: l)

/-- The partition left after removing the `e`-rim (empty rows are dropped). -/
def removeRim (e : ℕ) (l : List ℕ) : List ℕ :=
  (List.zipWith (· - ·) l (eRim e e l)).filter (0 < ·)

/-- `MullineuxRel e l m`: the Mullineux symbols of `l` and `m` correspond to each other.
Remove the `e`-rim again and again. If at some stage the `e`-rim has `A` boxes and the partition has
`R` rows, then at the same stage the `e`-rim of the other partition has the same number `A` of boxes
and the other partition has `S = A - R + ε` rows, where `ε = 0` if `e ∣ A` and `ε = 1` otherwise. -/
inductive MullineuxRel (e : ℕ) : List ℕ → List ℕ → Prop
  | nil : MullineuxRel e [] []
  | step {l m : List ℕ} (hl : l ≠ []) (hm : m ≠ [])
      (hA : (eRim e e l).sum = (eRim e e m).sum)
      (hR : l.length + m.length = (eRim e e l).sum + if e ∣ (eRim e e l).sum then 0 else 1)
      (h : MullineuxRel e (removeRim e l) (removeRim e m)) : MullineuxRel e l m

/-- A partition is `e`-regular if each part is repeated at most `e - 1` times. -/
def IsRegular (e : ℕ) (μ : Multiset ℕ) : Prop := ∀ a ∈ μ, μ.count a < e

/-- The usual `e`-Mullineux involution on `e`-regular partitions (Mullineux 1979): the
`e`-regular partition whose Mullineux symbol corresponds to that of `ν`. -/
noncomputable def mullineux (e : ℕ) (ν : Multiset ℕ) : Multiset ℕ :=
  Classical.epsilon fun μ : Multiset ℕ =>
    0 ∉ μ ∧ IsRegular e μ ∧ MullineuxRel e (ν.sort (· ≥ ·)) (μ.sort (· ≥ ·))

/-- The `e`-regular part `ν` in the unique decomposition `μ = ν ∪ e * ρ`. -/
def regularPart (e : ℕ) (μ : Multiset ℕ) : Multiset ℕ :=
  ∑ a ∈ μ.toFinset, Multiset.replicate (μ.count a % e) a

/-- The partition `ρ` in the unique decomposition `μ = ν ∪ e * ρ`, where `e * ρ` repeats each part
of `ρ` exactly `e` times. -/
def repeatedPart (e : ℕ) (μ : Multiset ℕ) : Multiset ℕ :=
  ∑ a ∈ μ.toFinset, Multiset.replicate (μ.count a / e) a

/-- The generalized Mullineux involution `M_e(ν ∪ e * ρ) = M_e(ν) ∪ e * ρᵗ`. -/
noncomputable def genMullineux (e : ℕ) (μ : Multiset ℕ) : Multiset ℕ :=
  mullineux e (regularPart e μ) + e • transpose (repeatedPart e μ)

/-- Wall-crossing `M_eᵗ` across a wall of denominator `e`: `M_e` followed by the transpose. -/
noncomputable def cross (e : ℕ) (μ : Multiset ℕ) : Multiset ℕ := transpose (genMullineux e μ)

/-- The walls: the rational numbers in `(0, 1)` with denominator at most `p`, that is the terms
of the `p`-th Farey sequence other than `0` and `1`. -/
def walls (p : ℕ) : Finset ℚ :=
  ((Finset.Icc 1 p ×ˢ Finset.Icc 1 p).image fun q => (q.1 : ℚ) / q.2).filter (· < 1)

/-- The result just to the left of `x` of combinatorial wall-crossing, starting with the sign
representation `(1^p)`: the walls smaller than `x` are crossed in increasing order. -/
noncomputable def stateLeft (p : ℕ) (x : ℚ) : Multiset ℕ :=
  (((walls p).filter (· < x)).sort (· ≤ ·)).foldl (fun μ w => cross w.den μ)
    (Multiset.replicate p 1)

/-- The result just to the right of the wall `x`. -/
noncomputable def stateRight (p : ℕ) (x : ℚ) : Multiset ℕ := cross x.den (stateLeft p x)

/-- The data `a, c, b, d` of a two-step partition `(a^c, b^d)`. -/
structure TwoStep where
  a : ℕ
  c : ℕ
  b : ℕ
  d : ℕ

/-- The partition `(a^c, b^d)`; there are no parts `b` if `b = 0`. -/
def TwoStep.diagram (P : TwoStep) : Multiset ℕ :=
  Multiset.replicate P.c P.a + if P.b = 0 then 0 else Multiset.replicate P.d P.b

/-- The step of the algorithm: `(a^c, b^d) ↦ ((a-b)^(c(k+1)+dk), l^(c+d))`, where
`b = k(a-b) + l` is division with remainder. -/
def TwoStep.next (P : TwoStep) : TwoStep where
  a := P.a - P.b
  c := P.c * (P.b / (P.a - P.b) + 1) + P.d * (P.b / (P.a - P.b))
  b := P.b % (P.a - P.b)
  d := P.c + P.d

/-- The first partition of the algorithm: `((g-1)^x, y)`, where `p = (g-1)x + y` is division with
remainder. -/
def firstStep (p g : ℕ) : TwoStep := ⟨g - 1, p / (g - 1), p % (g - 1), 1⟩

/-- **Conjecture 2.2 of arXiv:2303.03291.** Let `p` be prime.

* For every wall `m/p` the partition just to the left is `(1^p)`, just to the right `(p)`.
* Between two such walls `m/p` and `(m+1)/p` there are walls `w 0 < w 1 < ... < w N` as follows.
  `w 0 = f/g` is the closest wall to the right of `m/p`. Let `P 0 = ((g-1)^x, y)` and let
  `P (i+1)` be obtained from `P i` by the step of the algorithm. The algorithm runs through genuine
  two-step partitions `P i` (`i < N`) and ends with `P N = (1^p)`. The partition `P i = (a^c, b^d)`
  appears at the wall `w i`, which has denominator `a + d`, disappears at the wall `w (i+1)`, which
  has denominator `c + d + a - b`, and the result of wall-crossing is constantly `P i` in between
  (just to the right of every wall `x` with `w i ≤ x < w (i+1)`); from `w N` on it is `(1^p)` up to
  `(m+1)/p`. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime →
    (∀ m : ℕ, 1 ≤ m → m < p →
      stateLeft p (m / p) = Multiset.replicate p 1 ∧ stateRight p (m / p) = {p}) ∧
    ∀ m : ℕ, 1 ≤ m → m + 1 < p →
      ∃ (N : ℕ) (w : ℕ → ℚ) (P : ℕ → TwoStep),
        IsLeast {x : ℚ | x ∈ walls p ∧ (m : ℚ) / p < x} (w 0) ∧
        P 0 = firstStep p (w 0).den ∧
        (∀ i, P (i + 1) = (P i).next) ∧
        (∀ i ≤ N, w i ∈ walls p ∧ w i < ((m + 1 : ℕ) : ℚ) / p ∧ (w i).den = (P i).a + (P i).d) ∧
        (∀ i < N, w i < w (i + 1) ∧
          (w (i + 1)).den = (P i).c + (P i).d + ((P i).a - (P i).b) ∧
          0 < (P i).b ∧ (P i).b < (P i).a ∧ (P i).diagram ≠ (P (i + 1)).diagram ∧
          ∀ x ∈ walls p, w i ≤ x → x < w (i + 1) → stateRight p x = (P i).diagram) ∧
        (P N).diagram = Multiset.replicate p 1 ∧
        ∀ x ∈ walls p, w N ≤ x → x < ((m + 1 : ℕ) : ℚ) / p → stateRight p x = (P N).diagram

/-! ## The Mullineux symbol determines the partition -/

/-- Number of boxes missing in the current segment after the last row. -/
def fin' (e : ℕ) : ℕ → List ℕ → ℕ
  | t, [] => t
  | t, [a] => if t ≤ a then e else t - a
  | t, a :: b :: l => fin' e (if t ≤ a - b + 1 then e else t - (a - b + 1)) (b :: l)

/-- Rows after removal of the rim, empty rows kept. -/
def res (e t : ℕ) (l : List ℕ) : List ℕ := List.zipWith (· - ·) l (eRim e t l)

lemma res_length (e : ℕ) : ∀ (l : List ℕ) (t : ℕ), (res e t l).length = l.length
  | [], t => by simp [res]
  | [a], t => by simp [res, eRim]
  | a :: b :: l, t => by
      have := res_length e (b :: l) (if t ≤ a - b + 1 then e else t - (a - b + 1))
      simp only [res, eRim, List.zipWith_cons_cons, List.length_cons] at this ⊢
      omega

lemma sum_fin (e : ℕ) (he : 1 ≤ e) : ∀ (l : List ℕ) (t : ℕ), l ≠ [] → 1 ≤ t → t ≤ e →
    (∀ x ∈ l, 0 < x) →
    1 ≤ fin' e t l ∧ fin' e t l ≤ e ∧ ∃ q, (eRim e t l).sum + fin' e t l = t + q * e
  | [], t => by simp
  | [a], t => by
      intro _ h1 h2 h3
      have := h3 a (by simp)
      simp only [fin', eRim, List.sum_cons, List.sum_nil]
      split_ifs with h
      · exact ⟨he, le_refl _, 1, by rw [min_eq_left h]; omega⟩
      · exact ⟨by omega, by omega, 0, by rw [min_eq_right (by omega)]; omega⟩
  | a :: b :: l, t => by
      intro _ h1 h2 h3
      have h3' : ∀ x ∈ b :: l, 0 < x := fun x hx => h3 x (List.mem_cons_of_mem _ hx)
      simp only [fin', eRim, List.sum_cons]
      split_ifs with h
      · obtain ⟨u, v, q, hq⟩ := sum_fin e he (b :: l) e (by simp) he (le_refl _) h3'
        exact ⟨u, v, q + 1, by rw [min_eq_left h, add_mul]; omega⟩
      · obtain ⟨u, v, q, hq⟩ := sum_fin e he (b :: l) (t - (a - b + 1)) (by simp) (by omega)
          (by omega) h3'
        exact ⟨u, v, q, by rw [min_eq_right (by omega)]; omega⟩

lemma res_inj (e : ℕ) (he : 1 ≤ e) : ∀ (l m : List ℕ) (a b t s : ℕ),
    (a :: l).Pairwise (· ≥ ·) → (b :: m).Pairwise (· ≥ ·) →
    (∀ x ∈ a :: l, 0 < x) → (∀ x ∈ b :: m, 0 < x) →
    1 ≤ t → t ≤ e → 1 ≤ s → s ≤ e →
    res e t (a :: l) = res e s (b :: m) → fin' e t (a :: l) = fin' e s (b :: m) →
    l = m ∧ a + s = b + t
  | [], [], a, b, t, s => by
      intro _ _ pa pb h1 h2 h3 h4 hr hf
      have := pa a (by simp)
      have := pb b (by simp)
      simp only [res, eRim, fin', List.zipWith_cons_cons, List.zipWith_nil_right, List.cons.injEq,
        and_true] at hr hf
      refine ⟨rfl, ?_⟩
      split_ifs at hf <;> omega
  | [], c :: m, a, b, t, s => by
      intro _ _ _ _ _ _ _ _ hr
      have := congrArg List.length hr
      simp [res_length] at this
  | c :: l, [], a, b, t, s => by
      intro _ _ _ _ _ _ _ _ hr
      have := congrArg List.length hr
      simp [res_length] at this
  | c :: l, d :: m, a, b, t, s => by
      intro sl sm pa pb h1 h2 h3 h4 hr hf
      have hac : c ≤ a := (List.pairwise_cons.1 sl).1 c (by simp)
      have hbd : d ≤ b := (List.pairwise_cons.1 sm).1 d (by simp)
      have hc := pa c (by simp)
      have hd := pb d (by simp)
      simp only [res, eRim, fin', List.zipWith_cons_cons, List.cons.injEq] at hr hf
      obtain ⟨hr1, hr2⟩ := hr
      have ih := res_inj e he l m c d (if t ≤ a - c + 1 then e else t - (a - c + 1))
        (if s ≤ b - d + 1 then e else s - (b - d + 1))
        (List.pairwise_cons.1 sl).2 (List.pairwise_cons.1 sm).2
        (fun x hx => pa x (List.mem_cons_of_mem _ hx))
        (fun x hx => pb x (List.mem_cons_of_mem _ hx))
        (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
        (by split_ifs <;> omega) hr2 hf
      obtain ⟨i1, i2⟩ := ih
      have : c = d ∧ a + s = b + t := by
        split_ifs at i2 <;> omega
      exact ⟨by rw [this.1, i1], this.2⟩

lemma res_le (e : ℕ) (he : 1 ≤ e) : ∀ (l : List ℕ) (a t : ℕ), (a :: l).Pairwise (· ≥ ·) →
    1 ≤ t → (∀ x ∈ res e t (a :: l), x ≤ a - 1) ∧ (res e t (a :: l)).Pairwise (· ≥ ·)
  | [], a, t => by
      intro _ h
      simp only [res, eRim, List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_singleton,
        forall_eq, List.pairwise_singleton, and_true]
      omega
  | b :: l, a, t => by
      intro hs h
      have hab : b ≤ a := (List.pairwise_cons.1 hs).1 b (by simp)
      obtain ⟨i1, i2⟩ := res_le e he l b (if t ≤ a - b + 1 then e else t - (a - b + 1))
        (List.pairwise_cons.1 hs).2 (by split_ifs <;> omega)
      have hu : res e t (a :: b :: l) = (a - min t (a - b + 1)) ::
        res e (if t ≤ a - b + 1 then e else t - (a - b + 1)) (b :: l) := by
        simp [res, eRim]
      rw [hu]
      refine ⟨?_, List.pairwise_cons.2 ⟨fun x hx => ?_, i2⟩⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := i1 x hx; omega
      · have := i1 x hx
        show x ≤ _
        omega

lemma filter_inj : ∀ (l m : List ℕ), l.Pairwise (· ≥ ·) → m.Pairwise (· ≥ ·) →
    l.length = m.length → l.filter (0 < ·) = m.filter (0 < ·) → l = m
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: l, b :: m, hl, hm, h, hf => by
      have hl' := List.pairwise_cons.1 hl
      have hm' := List.pairwise_cons.1 hm
      have key : ∀ (k : List ℕ), (∀ x ∈ k, 0 ≥ x) → k.filter (0 < ·) = [] := by
        intro k hk
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := hk x hx
        simp; omega
      have hlen : l.length = m.length := by simpa using h
      rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [filter_inj l m hl'.2 hm'.2 hlen (by simpa using hf)]
      · rw [key (0 :: l) (by simpa using hl'.1)] at hf
        simp [hb] at hf
      · rw [key (0 :: m) (by simpa using hm'.1)] at hf
        simp [ha] at hf
      · simp only [ha, hb, decide_true, List.filter_cons_of_pos, List.cons.injEq] at hf
        rw [hf.1, filter_inj l m hl'.2 hm'.2 hlen hf.2]

lemma removeRim_eq (e : ℕ) (l : List ℕ) : removeRim e l = (res e e l).filter (0 < ·) := rfl

/-- The relation determines the second partition. -/
lemma rel_unique (e : ℕ) (he : 1 ≤ e) {l m : List ℕ} (h : MullineuxRel e l m) :
    ∀ m' : List ℕ, MullineuxRel e l m' → m.Pairwise (· ≥ ·) → m'.Pairwise (· ≥ ·) →
      (∀ x ∈ m, 0 < x) → (∀ x ∈ m', 0 < x) → m = m' := by
  induction h with
  | nil =>
    intro m' h' _ _ _ _
    cases h' with
    | nil => rfl
    | step hl => exact absurd rfl hl
  | @step l m hl hm hA hR h ih =>
    intro m' h' s1 s2 p1 p2
    cases h' with
    | nil => exact absurd rfl hl
    | step _ hm' hA' hR' h'' =>
      obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hm
      obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hm'
      have r1 := (res_le e he u a e s1 he).2
      have r2 := (res_le e he v b e s2 he).2
      have hlen : (a :: u).length = (b :: v).length := by omega
      have e1 := ih _ h'' (r1.filter _) (r2.filter _)
        (by intro x hx; simpa using (List.mem_filter.1 hx).2)
        (by intro x hx; simpa using (List.mem_filter.1 hx).2)
      have e2 := filter_inj _ _ r1 r2 (by rw [res_length, res_length, hlen]) e1
      obtain ⟨x1, x2, q, hq⟩ := sum_fin e he (a :: u) e (by simp) he le_rfl p1
      obtain ⟨y1, y2, q', hq'⟩ := sum_fin e he (b :: v) e (by simp) he le_rfl p2
      rw [← hA] at hq
      rw [← hA'] at hq'
      have hf : fin' e e (a :: u) = fin' e e (b :: v) := by
        have h1 : (fin' e e (a :: u) : ℤ) - fin' e e (b :: v) = (q - q') * e := by
          push_cast [← @Nat.cast_inj ℤ] at hq hq'
          linear_combination hq - hq'
        have h2 : (q : ℤ) - q' = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h0 | h0
          · have : ((q : ℤ) - q') * e ≤ (-1) * e :=
              mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
          · have : 1 * (e : ℤ) ≤ ((q : ℤ) - q') * e :=
              mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        rw [h2, zero_mul] at h1
        omega
      obtain ⟨z1, z2⟩ := res_inj e he u v a b e e s1 s2 p1 p2 he le_rfl he le_rfl e2 hf
      rw [z1, show a = b by omega]

end Swarm
