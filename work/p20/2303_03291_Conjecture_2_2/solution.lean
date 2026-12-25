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
`e`-regular partition whose Mullineux symbol corresponds to that of `ν`. Such a partition is unique
(`rel_unique` below), and wherever this file evaluates `mullineux` it proves that it exists
(`mullineux_eq`), so the arbitrary value of `epsilon` in the other case plays no role. -/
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

/-- Wall-crossing `M_eᵗ` across a wall of denominator `e`: `M_e` followed by the transpose
(Dimakis-Yue, arXiv:1711.05006, Definition 2.15). For instance `M_pᵗ` takes `(1^p)` to `(p)`. -/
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
  `(m+1)/p`.

After the last wall `(p-1)/p` below `1` the partition is `(p)` by the first item. -/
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


/-! ## The Mullineux relation on two-step partitions -/

/-- `(a^c, b^d)` as a list, without zero parts. -/
def L (a c b d : ℕ) : List ℕ :=
  (List.replicate c a ++ List.replicate d b).filter (0 < ·)

lemma L_eq {a c b d : ℕ} (ha : 0 < a) (hb : 0 < b) :
    L a c b d = List.replicate c a ++ List.replicate d b := by
  simp [L, ha, hb]

lemma L_zero {a c d : ℕ} (ha : 0 < a) : L a c 0 d = List.replicate c a := by
  simp [L, ha]

lemma L_none {a c b : ℕ} : L a c b 0 = L a c 0 0 := by simp [L]

lemma L_left {a b d : ℕ} : L a 0 b d = L b d 0 0 := by simp [L]

lemma rim_block (e a : ℕ) (l : List ℕ) : ∀ (n t : ℕ), n < t →
    eRim e t (List.replicate n a ++ a :: l) = List.replicate n 1 ++ eRim e (t - n) (a :: l)
  | 0, t, _ => by simp
  | n + 1, t, h => by
      have ih := rim_block e a l n (t - 1) (by omega)
      have h1 : ¬ t ≤ a - a + 1 := by omega
      have h2 : min t (a - a + 1) = 1 := by omega
      have h3 : t - (a - a + 1) = t - 1 := by omega
      have h4 : t - 1 - n = t - (n + 1) := by omega
      rw [h4] at ih
      cases n with
      | zero =>
        simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append,
          eRim, h1, h2, h3, ite_false]
      | succ n =>
        simp only [List.replicate_succ, List.cons_append] at ih ⊢
        rw [eRim, ite_eq_right h1, h2, h3, ih]

/-- A block of `n+1` equal rows at the bottom, with enough boxes available. -/
lemma rim_last (e b n t : ℕ) (h : n < t) :
    eRim e t (List.replicate (n + 1) b) = List.replicate n 1 ++ [min (t - n) b] := by
  rw [List.replicate_succ', rim_block e b [] n t h]
  simp [eRim]

lemma zip_rep (n a b : ℕ) (l m : List ℕ) :
    List.zipWith (· - ·) (List.replicate n a ++ l) (List.replicate n b ++ m) =
      List.replicate n (a - b) ++ List.zipWith (· - ·) l m := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

/-- `e = a - b + c + d` with `c + 1` rows `a` and `d` rows `b`: the `e`-rim is one full segment. -/
lemma rim_jump (e a b c d : ℕ) (hb : 0 < b) (hab : b ≤ a) (he : e = a - b + (c + 1) + d) :
    eRim e e (List.replicate c a ++ a :: List.replicate d b) =
      List.replicate c 1 ++ (a - b + 1) :: List.replicate d 1 := by
  rw [rim_block e a _ c e (by omega)]
  congr 1
  cases d with
  | zero =>
    simp only [List.replicate_zero, eRim]
    congr 1; omega
  | succ d =>
    have h : ¬ e - c ≤ a - b + 1 := by omega
    have h2 : e - c - (a - b + 1) = d + 1 := by omega
    have h3 : min (e - c) (a - b + 1) = a - b + 1 := by omega
    have h4 : min (d + 1 - d) b = 1 := by omega
    have := rim_last e b d (d + 1) (by omega)
    rw [h4, ← List.replicate_succ'] at this
    rw [List.replicate_succ] at this ⊢
    rw [eRim, ite_eq_right h, h2, h3, this]

lemma removeRim_jump (e a b c d : ℕ) (hb : 0 < b) (hab : b ≤ a) (he : e = a - b + (c + 1) + d) :
    removeRim e (List.replicate c a ++ a :: List.replicate d b) = L (a - 1) c (b - 1) (d + 1) := by
  rw [removeRim, rim_jump e a b c d hb hab he, zip_rep, L]
  have := zip_rep d b 1 [] []
  simp only [List.append_nil, List.zipWith_nil_right] at this
  rw [List.zipWith_cons_cons, this, List.replicate_succ]
  congr 3
  omega

lemma sum_jump (e a b c d : ℕ) (hb : 0 < b) (hab : b ≤ a) (he : e = a - b + (c + 1) + d) :
    (eRim e e (List.replicate c a ++ a :: List.replicate d b)).sum = e := by
  rw [rim_jump e a b c d hb hab he]
  simp; omega

/-- Rectangles whose largest hook is smaller than `e`. -/
lemma rim_rect (e a c : ℕ) (he : a + c < e) :
    eRim e e (List.replicate (c + 1) a) = List.replicate c 1 ++ [a] := by
  rw [rim_last e a c e (by omega), min_eq_right (by omega)]

lemma removeRim_rect (e a c : ℕ) (he : a + c < e) :
    removeRim e (List.replicate (c + 1) a) = L (a - 1) c 0 0 := by
  rw [removeRim, rim_rect e a c he, List.replicate_succ', zip_rep, L]
  simp

lemma rel_rect (e : ℕ) : ∀ (a c : ℕ), a + c ≤ e → MullineuxRel e (L a c 0 0) (L c a 0 0)
  | 0, c, _ => by
      have h1 : L 0 c 0 0 = [] := by simp [L]
      have h2 : L c 0 0 0 = [] := by simp [L]
      rw [h1, h2]; exact .nil
  | a + 1, 0, _ => by
      have h1 : L 0 (a + 1) 0 0 = [] := by simp [L]
      have h2 : L (a + 1) 0 0 0 = [] := by simp [L]
      rw [h1, h2]; exact .nil
  | a + 1, c + 1, h => by
      have ih := rel_rect e a c (by omega)
      rw [L_zero (by omega), L_zero (by omega)]
      have s1 : (eRim e e (List.replicate (c + 1) (a + 1))).sum = a + c + 1 := by
        rw [rim_rect e _ _ (by omega)]; simp; omega
      have s2 : (eRim e e (List.replicate (a + 1) (c + 1))).sum = a + c + 1 := by
        rw [rim_rect e _ _ (by omega)]; simp; omega
      refine .step (by simp) (by simp) (by rw [s1, s2]) ?_ ?_
      · rw [s1, ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
        simp; omega
      · rw [removeRim_rect e _ _ (by omega), removeRim_rect e _ _ (by omega)]
        exact ih

lemma rim_hook (e a b c d : ℕ) (hab : b ≤ a) (he : a + c + (d + 1) < e) :
    eRim e e (List.replicate c a ++ a :: List.replicate (d + 1) b) =
      List.replicate c 1 ++ (a - b + 1) :: (List.replicate d 1 ++ [b]) := by
  rw [rim_block e a _ c e (by omega)]
  congr 1
  have h : ¬ e - c ≤ a - b + 1 := by omega
  have h3 : min (e - c) (a - b + 1) = a - b + 1 := by omega
  have h4 : min (e - c - (a - b + 1) - d) b = b := by omega
  have := rim_last e b d (e - c - (a - b + 1)) (by omega)
  rw [h4] at this
  rw [List.replicate_succ] at this ⊢
  rw [eRim, ite_eq_right h, h3, this]

lemma removeRim_hook (e a b c d : ℕ) (hb : 0 < b) (hab : b ≤ a) (he : a + c + (d + 1) < e) :
    removeRim e (List.replicate c a ++ a :: List.replicate (d + 1) b) =
      L (a - 1) c (b - 1) (d + 1) := by
  rw [removeRim, rim_hook e a b c d hab he, zip_rep, L, List.zipWith_cons_cons,
    List.replicate_succ', zip_rep]
  have : a - (a - b + 1) = b - 1 := by omega
  rw [this]
  rw [List.replicate_succ (n := d)]
  simp [List.filter_append, List.filter_cons]

/-- If the largest hook of `(a^c, b^d)` is smaller than `e`, then `M_e` is the transpose. -/
lemma rel_hook (e d : ℕ) : ∀ (a b c : ℕ), b < a → a + c + (d + 1) ≤ e →
    MullineuxRel e (L a c b (d + 1)) (L (c + (d + 1)) b c (a - b))
  | a, 0, c, _, h => by
      have h1 : L a c 0 (d + 1) = L a c 0 0 := by simp [L]
      rw [h1, L_left]
      exact rel_rect e a c (by omega)
  | a, b + 1, 0, _, h => by
      have h1 : L (0 + (d + 1)) (b + 1) 0 (a - (b + 1)) = L (d + 1) (b + 1) 0 0 := by simp [L]
      rw [h1, L_left]
      exact rel_rect e (b + 1) (d + 1) (by omega)
  | a, b + 1, c + 1, hab, h => by
      have ih := rel_hook e d (a - 1) b c (by omega) (by omega)
      obtain ⟨k, hk⟩ : ∃ k, a - (b + 1) = k + 1 := ⟨a - (b + 1) - 1, by omega⟩
      have hk' : a - 1 - b = k + 1 := by omega
      rw [hk'] at ih
      rw [hk, L_eq (by omega) (by omega), L_eq (by omega) (by omega), List.replicate_succ' (n := c),
        List.replicate_succ' (n := b), List.append_assoc, List.append_assoc,
        List.singleton_append, List.singleton_append]
      have s1 := rim_hook e a (b + 1) c d (by omega) (by omega)
      have s2 := rim_hook e (c + 1 + (d + 1)) (c + 1) b k (by omega) (by omega)
      have t1 : (eRim e e (List.replicate c a ++ a :: List.replicate (d + 1) (b + 1))).sum
          = a + c + d + 1 := by rw [s1]; simp; omega
      have t2 : (eRim e e (List.replicate b (c + 1 + (d + 1)) ++
          (c + 1 + (d + 1)) :: List.replicate (k + 1) (c + 1))).sum
          = a + c + d + 1 := by rw [s2]; simp; omega
      refine .step (by simp) (by simp) (by rw [t1, t2]) ?_ ?_
      · rw [t1, ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
        simp; omega
      · rw [removeRim_hook e _ _ _ _ (by omega) (by omega) (by omega),
          removeRim_hook e _ _ _ _ (by omega) (by omega) (by omega)]
        have : c + 1 + (d + 1) - 1 = c + (d + 1) := by omega
        rw [this]
        exact ih

/-- The jump. Here `a = b + A`, the partition is `(a^c, b^d)` with `c + d = D`, and `e = A + D`;
`b = k A + l`, `K = k D + c`. The partner of `(a^c, b^d)` is the transpose of `(A^K, l^D)`. -/
lemma rel_jump (A D : ℕ) (hA : 0 < A) : ∀ (n b c d k l : ℕ), b ≤ n → 0 < c → c + d = D →
    b = k * A + l → l < A →
    MullineuxRel (A + D) (L (b + A) c b d) (L (k * D + c + D) l (k * D + c) (A - l)) := by
  intro n
  induction n with
  | zero =>
    intro b c d k l hb hc hD hk hl
    have h0 : k * A = 0 := by omega
    have hk0 : k = 0 := by
      rcases Nat.mul_eq_zero.1 h0 with h | h
      · exact h
      · omega
    have hl0 : l = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hk0 hl0 hb0
    have h1 : L (0 + A) c 0 d = L A c 0 0 := by simp [L]
    have h2 : L (0 * D + c + D) 0 (0 * D + c) (A - 0) = L c A 0 0 := by simp [L]
    rw [h1, h2]
    exact rel_rect _ _ _ (by omega)
  | succ n ih =>
    intro b c d k l hb hc hD hk hl
    rcases Nat.eq_zero_or_pos b with hb0 | hbpos
    · exact ih b c d k l (by omega) hc hD hk hl
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    set e := A + D with he
    -- the first partition
    have e1 : L (b + A) (c + 1) b d =
        List.replicate c (b + A) ++ (b + A) :: List.replicate d b := by
      rw [L_eq (by omega) hbpos, List.replicate_succ' (n := c), List.append_assoc,
        List.singleton_append]
    have s1 := sum_jump e (b + A) b c d hbpos (by omega) (by omega)
    have r1 := removeRim_jump e (b + A) b c d hbpos (by omega) (by omega)
    -- it suffices to describe the second partition
    have main : ∀ m : List ℕ, m ≠ [] → m.length = A → (eRim e e m).sum = e →
        MullineuxRel e (L (b + A - 1) c (b - 1) (d + 1)) (removeRim e m) →
        MullineuxRel e (L (b + A) (c + 1) b d) m := by
      intro m hm hlen hs hr
      rw [e1]
      refine .step (by simp) hm (by rw [s1, hs]) ?_ (by rw [r1]; exact hr)
      rw [s1, ite_eq_left (dvd_refl _), hlen]
      simp; omega
    have hba : b + A - 1 = b - 1 + A := by omega
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · -- `l = 0`
      subst hl0
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
        refine ⟨k - 1, ?_⟩
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; omega
        · omega
      have hkA : (k + 1) * A = k * A + A := by ring
      have hkD : (k + 1) * D = k * D + D := by ring
      obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
      set K := (k + 1) * D + (c + 1) with hK
      have e2 : L (K + D) 0 K (A' + 1 - 0) =
          List.replicate A' K ++ K :: List.replicate 0 (K - D) := by
        rw [L_left, Nat.sub_zero, L_zero (by omega), List.replicate_succ']
        simp
      rw [e2]
      refine main _ (by simp) (by simp)
        (sum_jump e K (K - D) A' 0 (by omega) (by omega) (by omega)) ?_
      rw [removeRim_jump e K (K - D) A' 0 (by omega) (by omega) (by omega)]
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · subst hc0
        rw [L_left]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0
          have h1 : b - 1 = A' := by omega
          have h2 : K - D - 1 = 0 := by omega
          have h3 : K - 1 = D := by omega
          have h4 : L D A' 0 (0 + 1) = L D A' 0 0 := by simp [L]
          rw [h1, h2, h3, h4, show d + 1 = D by omega]
          exact rel_rect _ _ _ (by omega)
        · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hkA' : (k + 1) * (A' + 1) = k * (A' + 1) + (A' + 1) := by ring
          have hkD' : (k + 1) * D = k * D + D := by ring
          have := ih (b - 1 - (A' + 1)) D 0 k A' (by omega) (by omega) (by omega) (by omega)
            (by omega)
          rw [L_none] at this
          rw [show b - 1 - (A' + 1) + (A' + 1) = b - 1 by omega,
            show k * D + D + D = K - 1 by omega, show k * D + D = K - D - 1 by omega,
            show A' + 1 - A' = 0 + 1 by omega] at this
          rw [show d + 1 = D by omega]
          exact this
      · have := ih (b - 1) c (d + 1) k A' (by omega) hcpos (by omega) (by omega) (by omega)
        rw [show k * D + c + D = K - 1 by omega, show k * D + c = K - D - 1 by omega,
          show A' + 1 - A' = 0 + 1 by omega] at this
        rw [hba]
        exact this
    · -- `l > 0`
      obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      set K := k * D + (c + 1) with hK
      have e2 : L (K + D) (l + 1) K (A - (l + 1)) =
          List.replicate l (K + D) ++ (K + D) :: List.replicate (A - (l + 1)) K := by
        rw [L_eq (by omega) (by omega), List.replicate_succ' (n := l), List.append_assoc,
          List.singleton_append]
      rw [e2]
      refine main _ (by simp) (by simp; omega)
        (sum_jump e (K + D) K l (A - (l + 1)) (by omega) (by omega) (by omega)) ?_
      rw [removeRim_jump e (K + D) K l (A - (l + 1)) (by omega) (by omega) (by omega),
        show A - (l + 1) + 1 = A - l by omega]
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · subst hc0
        rw [L_left]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0
          have h1 : b - 1 = l := by omega
          have h2 : K - 1 = 0 := by omega
          have h3 : K + D - 1 = D := by omega
          have h4 : L D l 0 (A - l) = L D l 0 0 := by simp [L]
          rw [h1, h2, h3, h4, show d + 1 = D by omega]
          exact rel_rect _ _ _ (by omega)
        · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hkA' : (k + 1) * A = k * A + A := by ring
          have hkD' : (k + 1) * D = k * D + D := by ring
          have := ih (b - 1 - A) D 0 k l (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [L_none] at this
          rw [show b - 1 - A + A = b - 1 by omega,
            show k * D + D + D = K + D - 1 by omega, show k * D + D = K - 1 by omega] at this
          rw [show d + 1 = D by omega]
          exact this
      · have := ih (b - 1) c (d + 1) k l (by omega) hcpos (by omega) (by omega) (by omega)
        rw [show k * D + c + D = K + D - 1 by omega, show k * D + c = K - 1 by omega] at this
        rw [hba]
        exact this

/-! ## From lists to multisets -/

lemma L_sorted {a c b d : ℕ} (h : b ≤ a) : (L a c b d).Pairwise (· ≥ ·) := by
  apply List.Pairwise.filter
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), List.pairwise_replicate.2 (Or.inr le_rfl), ?_⟩
  intro x hx y hy
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact h

lemma L_pos {a c b d : ℕ} : ∀ x ∈ L a c b d, 0 < x := by
  intro x hx
  simpa using (List.mem_filter.1 hx).2

lemma L_regular {e a c b d : ℕ} (h : b < a) (hc : c < e) (hd : d < e) :
    IsRegular e (L a c b d : Multiset ℕ) := by
  intro x _
  rw [Multiset.coe_count]
  refine lt_of_le_of_lt (List.Sublist.count_le x List.filter_sublist) ?_
  rw [List.count_append, List.count_replicate, List.count_replicate]
  by_cases h1 : a = x
  · have : ¬ b = x := by omega
    simp [h1, this, hc]
  · by_cases h2 : b = x
    · simp [h1, h2, hd]
    · simp [h1, h2]; omega

lemma diagram_eq (P : TwoStep) (h : P.b < P.a) :
    P.diagram = (L P.a P.c P.b P.d : Multiset ℕ) := by
  unfold TwoStep.diagram
  split_ifs with hb
  · rw [hb, L_zero (by omega), Multiset.coe_replicate, add_zero]
  · rw [L_eq (by omega) (by omega), ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]

lemma sort_coe_of_sorted {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) h
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]

lemma mullineux_eq {e : ℕ} (he : 1 ≤ e) {l m : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (hm : m.Pairwise (· ≥ ·)) (hm0 : ∀ x ∈ m, 0 < x) (hr : IsRegular e (m : Multiset ℕ))
    (h : MullineuxRel e l m) : mullineux e (l : Multiset ℕ) = (m : Multiset ℕ) := by
  have hex : ∃ μ : Multiset ℕ, 0 ∉ μ ∧ IsRegular e μ ∧
      MullineuxRel e ((l : Multiset ℕ).sort (· ≥ ·)) (μ.sort (· ≥ ·)) := by
    refine ⟨m, ?_, hr, ?_⟩
    · intro h0
      exact absurd (hm0 0 (by simpa using h0)) (lt_irrefl _)
    · rw [sort_coe_of_sorted hl, sort_coe_of_sorted hm]; exact h
  have hs := Classical.epsilon_spec hex
  change 0 ∉ mullineux e (l : Multiset ℕ) ∧ _ ∧
    MullineuxRel e _ ((mullineux e (l : Multiset ℕ)).sort (· ≥ ·)) at hs
  obtain ⟨h0, _, h2⟩ := hs
  rw [sort_coe_of_sorted hl] at h2
  have := rel_unique e he h _ h2 hm (Multiset.pairwise_sort _ _) hm0 (by
    intro x hx
    rw [Multiset.mem_sort] at hx
    exact Nat.pos_of_ne_zero fun h => h0 (h ▸ hx))
  rw [this, Multiset.sort_eq]

lemma count_parts (μ : Multiset ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) (x : ℕ) :
    (∑ a ∈ μ.toFinset, Multiset.replicate (f (μ.count a)) a).count x = f (μ.count x) := by
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq' μ.toFinset x]
  split_ifs with h
  · rfl
  · rw [Multiset.mem_toFinset] at h
    rw [Multiset.count_eq_zero_of_notMem h, hf]

lemma count_lt {e : ℕ} (he : 1 ≤ e) {μ : Multiset ℕ} (h : IsRegular e μ) (x : ℕ) :
    μ.count x < e := by
  by_cases hx : x ∈ μ
  · exact h x hx
  · rw [Multiset.count_eq_zero_of_notMem hx]; omega

lemma regularPart_eq {e : ℕ} (he : 1 ≤ e) {μ : Multiset ℕ} (h : IsRegular e μ) :
    regularPart e μ = μ := by
  ext x
  rw [regularPart, count_parts μ (· % e) (by simp)]
  exact Nat.mod_eq_of_lt (count_lt he h x)

lemma repeatedPart_eq {e : ℕ} (he : 1 ≤ e) {μ : Multiset ℕ} (h : IsRegular e μ) :
    repeatedPart e μ = 0 := by
  ext x
  rw [repeatedPart, count_parts μ (· / e) (by simp)]
  simpa using Nat.div_eq_of_lt (count_lt he h x)

lemma transpose_zero : transpose 0 = 0 := by simp [transpose]

lemma cross_eq {e : ℕ} (he : 1 ≤ e) {l m : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (hm : m.Pairwise (· ≥ ·)) (hm0 : ∀ x ∈ m, 0 < x) (hrl : IsRegular e (l : Multiset ℕ))
    (hr : IsRegular e (m : Multiset ℕ)) (h : MullineuxRel e l m) :
    cross e (l : Multiset ℕ) = transpose (m : Multiset ℕ) := by
  rw [cross, genMullineux, regularPart_eq he hrl, repeatedPart_eq he hrl, transpose_zero,
    mullineux_eq he hl hm hm0 hr h]
  simp

/-- Transpose of `(h₁^n₁, h₂^n₂)`. -/
lemma transpose_two (h1 n1 h2 n2 : ℕ) (hn : 0 < n1) (hh : h2 ≤ h1) :
    transpose (Multiset.replicate n1 h1 + Multiset.replicate n2 h2) =
      Multiset.replicate h2 (n1 + n2) + Multiset.replicate (h1 - h2) n1 := by
  have hsup : (Multiset.replicate n1 h1 + Multiset.replicate n2 h2).sup = h1 := by
    apply le_antisymm
    · rw [Multiset.sup_le]
      intro b hb
      rcases Multiset.mem_add.1 hb with hb | hb
      · rw [Multiset.eq_of_mem_replicate hb]
      · rw [Multiset.eq_of_mem_replicate hb]; exact hh
    · apply Multiset.le_sup
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩))
  have hcount : ∀ n h j : ℕ, (Multiset.replicate n h).countP (j < ·) = if j < h then n else 0 := by
    intro n h j
    rw [← Multiset.coe_replicate, Multiset.coe_countP, List.countP_replicate]
    simp
  rw [transpose, hsup]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Multiset.range_add, Multiset.map_add, Multiset.map_map, Nat.add_sub_cancel_left]
  congr 1
  · rw [Multiset.eq_replicate]
    refine ⟨by simp, ?_⟩
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hb
    rw [Multiset.mem_range] at hj
    rw [Multiset.countP_add, hcount, hcount, ite_eq_left (by omega), ite_eq_left hj]
  · rw [Multiset.eq_replicate]
    refine ⟨by simp, ?_⟩
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hb
    rw [Multiset.mem_range] at hj
    simp only [Function.comp]
    rw [Multiset.countP_add, hcount, hcount, ite_eq_left (by omega), ite_eq_right (by omega)]
    rfl

/-- Walls whose denominator exceeds the largest hook do not change `(a^c, b^d)`. -/
lemma cross_fix (e : ℕ) (P : TwoStep) (hab : P.b < P.a) (hc : 0 < P.c) (hb : 0 < P.b)
    (hd : 0 < P.d) (he : P.a + P.c + P.d ≤ e) : cross e P.diagram = P.diagram := by
  rw [diagram_eq P hab]
  obtain ⟨a, c, b, d⟩ := P
  simp only at *
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [cross_eq (by omega) (L_sorted hab.le) (L_sorted (by omega)) L_pos
    (L_regular hab (by omega) (by omega)) (L_regular (by omega) (by omega) (by omega))
    (rel_hook e d a b c hab (by omega))]
  rw [L_eq (by omega) hc, L_eq (by omega) hb, ← Multiset.coe_add, ← Multiset.coe_add]
  simp only [Multiset.coe_replicate]
  rw [transpose_two _ _ _ _ hb (by omega)]
  congr 2 <;> omega

/-- The jump at the wall of denominator `a - b + c + d`. -/
lemma cross_jump (e : ℕ) (P : TwoStep) (hab : P.b < P.a) (hc : 0 < P.c)
    (he : e = P.c + P.d + (P.a - P.b)) : cross e P.diagram = P.next.diagram := by
  rw [diagram_eq P hab]
  obtain ⟨a, c, b, d⟩ := P
  simp only at *
  obtain ⟨A, rfl⟩ : ∃ A, a = b + A := ⟨a - b, by omega⟩
  have hA : 0 < A := by omega
  have hbA : b + A - b = A := by omega
  rw [hbA] at he
  have hl : b % A < A := Nat.mod_lt _ hA
  have hdiv : b = b / A * A + b % A := by rw [mul_comm]; exact (Nat.div_add_mod b A).symm
  have hrel := rel_jump A (c + d) hA b b c d (b / A) (b % A) le_rfl hc rfl hdiv hl
  rw [show A + (c + d) = e by omega] at hrel
  have hK : c * (b / A + 1) + d * (b / A) = b / A * (c + d) + c := by ring
  simp only [TwoStep.next, hbA, TwoStep.diagram, hK]
  generalize b / A = k at *
  generalize b % A = l at *
  rw [cross_eq (by omega) (L_sorted (by omega)) (L_sorted (by omega)) L_pos
    (L_regular (by omega) (by omega) (by omega)) (L_regular (by omega) (by omega) (by omega)) hrel]
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    rw [L_left, L_zero (by omega), Multiset.coe_replicate]
    have := transpose_two (k * (c + d) + c) A 0 0 hA (by omega)
    simp only [Multiset.replicate_zero, add_zero, Nat.sub_zero, zero_add] at this
    simpa using this
  · rw [L_eq (by omega) (by omega), ← Multiset.coe_add]
    simp only [Multiset.coe_replicate]
    rw [transpose_two _ _ _ _ hlpos (by omega), ite_eq_right (by omega)]
    congr 2 <;> omega

lemma cross_column (p : ℕ) (hp : 1 ≤ p) : cross p (Multiset.replicate p 1) = {p} := by
  have h1 : regularPart p (Multiset.replicate p 1) = 0 := by
    ext x
    rw [regularPart, count_parts _ (· % p) (by simp), Multiset.count_replicate]
    split_ifs <;> simp
  have h2 : repeatedPart p (Multiset.replicate p 1) = {1} := by
    ext x
    rw [repeatedPart, count_parts _ (· / p) (by simp), Multiset.count_replicate,
      Multiset.count_singleton]
    by_cases h : 1 = x
    · subst h; simp [Nat.div_self (show 0 < p by omega)]
    · have : ¬ x = 1 := fun h' => h h'.symm
      simp [h, this]
  have h3 : mullineux p 0 = 0 := by
    have := mullineux_eq (e := p) hp (l := []) (m := []) (by simp) (by simp) (by simp)
      (by intro x hx; simp at hx) .nil
    simpa using this
  have h4 : transpose {1} = {1} := by
    have := transpose_two 1 1 0 0 (by omega) (by omega)
    simpa using this
  have h5 : transpose (Multiset.replicate p 1) = {p} := by
    have := transpose_two 1 p 0 0 (by omega) (by omega)
    simpa using this
  rw [cross, genMullineux, h1, h2, h3, h4, zero_add, Multiset.nsmul_singleton, h5]

/-! ## Walls and states -/

lemma mem_walls {p : ℕ} {x : ℚ} : x ∈ walls p ↔ 0 < x ∧ x < 1 ∧ x.den ≤ p := by
  simp only [walls, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Prod.exists]
  constructor
  · rintro ⟨⟨r, s, ⟨⟨hr, _⟩, hs, hsp⟩, rfl⟩, h1⟩
    have hr' : (0 : ℚ) < r := by exact_mod_cast hr
    have hs' : (0 : ℚ) < s := by exact_mod_cast hs
    refine ⟨div_pos hr' hs', h1, ?_⟩
    have h := Rat.den_dvd (r : ℤ) (s : ℤ)
    have h2 : ((r : ℚ) / s).den ∣ s := by
      have h3 : (((r : ℚ) / s).den : ℤ) ∣ (s : ℤ) := by
        simpa [Rat.divInt_eq_div] using h
      exact_mod_cast h3
    exact (Nat.le_of_dvd hs h2).trans hsp
  · rintro ⟨h0, h1, hd⟩
    have hn : 0 < x.num := Rat.num_pos.2 h0
    have hlt : x.num < x.den := by
      have hdq : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
      rw [← Rat.num_div_den x, div_lt_one hdq] at h1
      exact_mod_cast h1
    have hx : ((x.num.toNat : ℕ) : ℚ) / x.den = x := by
      have h2 : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hn.le
      have h3 : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by exact_mod_cast h2
      rw [h3, Rat.num_div_den]
    have := x.den_pos
    exact ⟨⟨x.num.toNat, x.den, ⟨⟨by omega, by omega⟩, by omega, hd⟩, hx⟩, h1⟩

/-- If `v` is the last wall before `x`, the partition left of `x` is the one right of `v`. -/
lemma stateLeft_succ {p : ℕ} {v x : ℚ} (hv : v ∈ walls p) (hvx : v < x)
    (h : ∀ y ∈ walls p, y < x → y ≤ v) : stateLeft p x = stateRight p v := by
  have key : ((walls p).filter (· < x)).sort (· ≤ ·) =
      ((walls p).filter (· < v)).sort (· ≤ ·) ++ [v] := by
    apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _)
    · rw [List.pairwise_append]
      refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [Finset.mem_sort, Finset.mem_filter] at ha
      rw [List.mem_singleton.1 hb]
      exact ha.2.le
    · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
      · intro a
        rw [List.mem_append, Finset.mem_sort, Finset.mem_sort, Finset.mem_filter,
          Finset.mem_filter, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          rcases (h a h1 h2).lt_or_eq with h3 | h3
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr h3
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, h2.trans hvx⟩
          · exact ⟨hv, hvx⟩
      · rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _, List.nodup_singleton _, ?_⟩
        intro a ha b hb hab
        rw [Finset.mem_sort, Finset.mem_filter] at ha
        rw [List.mem_singleton.1 hb] at hab
        exact absurd ha.2 (by rw [hab]; exact lt_irrefl _)
  rw [stateLeft, key, List.foldl_append]
  rfl

/-- There is a last wall before `x`. -/
lemma exists_last {p : ℕ} {q x : ℚ} (hq : q ∈ walls p) (hqx : q < x) :
    ∃ v ∈ walls p, q ≤ v ∧ v < x ∧ ∀ y ∈ walls p, y < x → y ≤ v := by
  have hne : ((walls p).filter (· < x)).Nonempty := ⟨q, Finset.mem_filter.2 ⟨hq, hqx⟩⟩
  have hm := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  exact ⟨_, hm.1, Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hq, hqx⟩), hm.2,
    fun y hy hyx => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hy, hyx⟩)⟩

/-- The partition stays the same as long as the walls fix it. -/
lemma state_const {p : ℕ} {q x : ℚ} {S : Multiset ℕ} (hq : q ∈ walls p)
    (hS : stateRight p q = S) (hfix : ∀ v ∈ walls p, q < v → v < x → cross v.den S = S) :
    ∀ (n : ℕ) (y : ℚ), ((walls p).filter (· < y)).card ≤ n → q < y → y ≤ x →
      stateLeft p y = S := by
  intro n
  induction n with
  | zero =>
    intro y hn hqy _
    have : q ∈ (walls p).filter (· < y) := Finset.mem_filter.2 ⟨hq, hqy⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this
    simp at this
  | succ n ih =>
    intro y hn hqy hyx
    obtain ⟨v, hv, hqv, hvy, hmax⟩ := exists_last hq hqy
    rw [stateLeft_succ hv hvy hmax]
    rcases hqv.eq_or_lt with rfl | hlt
    · exact hS
    · have hcard : ((walls p).filter (· < v)).card < ((walls p).filter (· < y)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨v, Finset.mem_filter.2 ⟨hv, hvy⟩, by simp⟩
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.trans hvy⟩
      rw [stateRight, ih v (by omega) hlt (hvy.le.trans hyx)]
      exact hfix v hv hlt (hvy.trans_le hyx)

lemma stateLeft_const {p : ℕ} {q x : ℚ} {S : Multiset ℕ} (hq : q ∈ walls p) (hqx : q < x)
    (hS : stateRight p q = S) (hfix : ∀ v ∈ walls p, q < v → v < x → cross v.den S = S) :
    stateLeft p x = S :=
  state_const hq hS hfix _ x le_rfl hqx le_rfl

lemma stateRight_const {p : ℕ} {q x : ℚ} {S : Multiset ℕ} (hq : q ∈ walls p)
    (hS : stateRight p q = S) (hfix : ∀ v ∈ walls p, q < v → v < x → cross v.den S = S)
    {y : ℚ} (hy : y ∈ walls p) (hqy : q ≤ y) (hyx : y < x) : stateRight p y = S := by
  rcases hqy.eq_or_lt with rfl | hlt
  · exact hS
  · rw [stateRight, state_const hq hS hfix _ y le_rfl hlt hyx.le]
    exact hfix y hy hlt hyx

/-! ## Farey arithmetic -/

/-- A fraction strictly between two Farey neighbours has a large denominator. -/
lemma den_between {r s r' s' : ℤ} (hs : 0 < s) (hs' : 0 < s') (hdet : r' * s - r * s' = 1)
    {x : ℚ} (h1 : (r : ℚ) / s < x) (h2 : x < (r' : ℚ) / s') : s + s' ≤ x.den := by
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  have hsq' : (0 : ℚ) < s' := by exact_mod_cast hs'
  rw [← Rat.num_div_den x] at h1 h2
  rw [div_lt_div_iff₀ hsq hd] at h1
  rw [div_lt_div_iff₀ hd hsq'] at h2
  have h1' : r * x.den < x.num * s := by exact_mod_cast h1
  have h2' : x.num * s' < r' * x.den := by exact_mod_cast h2
  have e : (x.den : ℤ) = s * (r' * x.den - x.num * s') + s' * (x.num * s - r * x.den) := by
    linear_combination (-(x.den : ℤ)) * hdet
  have i1 : s * 1 ≤ s * (r' * x.den - x.num * s') := mul_le_mul_of_nonneg_left (by omega) hs.le
  have i2 : s' * 1 ≤ s' * (x.num * s - r * x.den) := mul_le_mul_of_nonneg_left (by omega) hs'.le
  omega

lemma den_eq {r s : ℤ} (hs : 0 < s) {u v : ℤ} (h : u * r + v * s = 1) :
    (((r : ℚ) / s).den : ℤ) = s := by
  apply Rat.den_div_eq_of_coprime hs
  exact Int.isCoprime_iff_gcd_eq_one.1 ⟨u, v, h⟩

/-- The conclusion for the walls from `w 0` to `(m+1)/p`. -/
def Chain (p m N : ℕ) (w : ℕ → ℚ) (P : ℕ → TwoStep) : Prop :=
  (∀ i, P (i + 1) = (P i).next) ∧
  (∀ i ≤ N, w i ∈ walls p ∧ w i < ((m + 1 : ℕ) : ℚ) / p ∧ (w i).den = (P i).a + (P i).d) ∧
  (∀ i < N, w i < w (i + 1) ∧
    (w (i + 1)).den = (P i).c + (P i).d + ((P i).a - (P i).b) ∧
    0 < (P i).b ∧ (P i).b < (P i).a ∧ (P i).diagram ≠ (P (i + 1)).diagram ∧
    ∀ x ∈ walls p, w i ≤ x → x < w (i + 1) → stateRight p x = (P i).diagram) ∧
  (P N).diagram = Multiset.replicate p 1 ∧
  ∀ x ∈ walls p, w N ≤ x → x < ((m + 1 : ℕ) : ℚ) / p → stateRight p x = (P N).diagram

lemma chain_exists (p m : ℕ) (hp : p.Prime) (hm : m + 1 < p) : ∀ (n : ℕ) (P : TwoStep) (r r' : ℤ)
    (q : ℚ), P.a ≤ n → P.b < P.a → 0 < P.c → 0 < P.d → P.a * P.c + P.b * P.d = p →
    P.a + P.d < p → p * r = m * (P.a + P.d) + P.d →
    p * r' = m * (P.a - P.b + P.c + P.d) + P.c + P.d →
    q = (r : ℚ) / ((P.a + P.d : ℤ) : ℚ) → stateRight p q = P.diagram →
    ∃ N w Q, w 0 = q ∧ Q 0 = P ∧ Chain p m N w Q := by
  intro n
  induction n with
  | zero => intro P r r' q h1 h2; omega
  | succ n ih =>
    intro P r r' q hn hab hc hd harea hlt hr hr' hq hS
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hp0q : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have hs : (0 : ℤ) < P.a + P.d := by omega
    have hsq : (0 : ℚ) < ((P.a + P.d : ℤ) : ℚ) := by exact_mod_cast hs
    have hareaZ : (P.a : ℤ) * P.c + P.b * P.d = p := by exact_mod_cast harea
    -- the two neighbours have determinant one
    have hdet : r' * (P.a + P.d) - r * (P.a - P.b + P.c + P.d) = 1 := by
      have : (p : ℤ) * (r' * (P.a + P.d) - r * (P.a - P.b + P.c + P.d)) = p * 1 := by
        linear_combination (P.a + P.d : ℤ) * hr' - (P.a - P.b + P.c + P.d : ℤ) * hr + hareaZ
      exact mul_left_cancel₀ hp0.ne' this
    have hqden : (q.den : ℤ) = P.a + P.d := by
      rw [hq]
      exact den_eq hs (u := -(P.a - P.b + P.c + P.d : ℤ)) (v := r') (by linear_combination hdet)
    have hrpos : 0 < r := by
      by_contra h
      have h1 : (p : ℤ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (by omega)
      have h2 : (0 : ℤ) ≤ m * (P.a + P.d) := by positivity
      omega
    have hqlt : q < ((m + 1 : ℕ) : ℚ) / p := by
      rw [hq, div_lt_div_iff₀ hsq hp0q]
      have : r * p < (m + 1 : ℕ) * (P.a + P.d : ℤ) := by
        push_cast
        have : (P.b : ℤ) < P.a := by exact_mod_cast hab
        nlinarith
      exact_mod_cast this
    have hm1 : ((m + 1 : ℕ) : ℚ) / p < 1 := by
      rw [div_lt_one hp0q]; exact_mod_cast hm
    have hqw : q ∈ walls p := by
      rw [mem_walls]
      refine ⟨?_, hqlt.trans hm1, by omega⟩
      rw [hq]; exact div_pos (by exact_mod_cast hrpos) hsq
    rcases Nat.eq_zero_or_pos P.b with hb | hb
    · -- the end of the algorithm
      have ha1 : P.a = 1 := by
        rw [hb, zero_mul, add_zero] at harea
        rcases (Nat.dvd_prime hp).1 ⟨P.c, harea.symm⟩ with h | h
        · exact h
        · omega
      have hcp : P.c = p := by rw [ha1, hb] at harea; omega
      have hdiag : P.diagram = Multiset.replicate p 1 := by
        simp [TwoStep.diagram, hb, ha1, hcp]
      refine ⟨0, fun _ => q, fun i => TwoStep.next^[i] P, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; exact Function.iterate_succ_apply' _ _ _
      · intro i hi
        obtain rfl : i = 0 := by omega
        exact ⟨hqw, hqlt, by simp only [Function.iterate_zero, id]; omega⟩
      · intro i hi; omega
      · exact hdiag
      · intro x hx h1 h2
        refine stateRight_const hqw hS ?_ hx h1 h2
        intro v hv h3 h4
        exfalso
        rw [hq] at h3
        have h5 := den_between (r := r) (s := P.a + P.d) (r' := (m + 1 : ℕ)) (s' := p) hs hp0
          (by rw [ha1] at hr ⊢; push_cast at hr ⊢; linear_combination -hr) h3
          (by simpa using h4)
        have := (mem_walls.1 hv).2.2
        omega
    · -- one step of the algorithm
      have hs' : (0 : ℤ) < P.a - P.b + P.c + P.d := by omega
      have hsq' : (0 : ℚ) < ((P.a - P.b + P.c + P.d : ℤ) : ℚ) := by exact_mod_cast hs'
      set q' : ℚ := (r' : ℚ) / ((P.a - P.b + P.c + P.d : ℤ) : ℚ) with hq'
      have hq'den : (q'.den : ℤ) = P.a - P.b + P.c + P.d := by
        rw [hq']
        exact den_eq hs' (u := (P.a + P.d : ℤ)) (v := -r) (by linear_combination hdet)
      have hq'den' : q'.den = P.c + P.d + (P.a - P.b) := by omega
      have hqq' : q < q' := by
        rw [hq, hq', div_lt_div_iff₀ hsq hsq']
        have : r * (P.a - P.b + P.c + P.d : ℤ) < r' * (P.a + P.d : ℤ) := by omega
        exact_mod_cast this
      have hfix : ∀ v ∈ walls p, q < v → v < q' → cross v.den P.diagram = P.diagram := by
        intro v hv h3 h4
        apply cross_fix _ _ hab hc hb hd
        rw [hq] at h3
        have := den_between hs hs' hdet h3 h4
        omega
      have hS' : stateRight p q' = P.next.diagram := by
        rw [stateRight, stateLeft_const hqw hqq' hS hfix]
        exact cross_jump _ _ hab hc hq'den'
      have hslt : P.a - P.b + P.c + P.d < p := by
        obtain ⟨a, c, b, d⟩ := P
        simp only at *
        obtain ⟨A, rfl⟩ : ∃ A, a = b + A := ⟨a - b, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨A, rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
        have h0 : b + 1 + (A + 1) - (b + 1) = A + 1 := by omega
        rw [h0]
        rcases Nat.eq_zero_or_pos b with hb0 | hb0
        · subst hb0
          rcases Nat.eq_zero_or_pos c with hc0 | hc0
          · subst hc0; omega
          · nlinarith [Nat.zero_le (A * c)]
        · nlinarith [Nat.zero_le (A * c), Nat.zero_le (b * c), Nat.zero_le (b * d)]
      have hdm : P.b = (P.a - P.b) * (P.b / (P.a - P.b)) + P.b % (P.a - P.b) :=
        (Nat.div_add_mod _ _).symm
      have hmod : P.b % (P.a - P.b) < P.a - P.b := Nat.mod_lt _ (by omega)
      have hsub : ((P.a - P.b : ℕ) : ℤ) = P.a - P.b := by omega
      have hdmZ : (P.b : ℤ) = (P.a - P.b) * ((P.b / (P.a - P.b) : ℕ) : ℤ)
          + ((P.b % (P.a - P.b) : ℕ) : ℤ) := by
        rw [← hsub]; exact_mod_cast hdm
      obtain ⟨N, w, Q, hw0, hQ0, c1, c2, c3, c4, c5⟩ := ih P.next r'
        (((P.b / (P.a - P.b) : ℕ) + 2 : ℤ) * r' - r) q'
        (by simp only [TwoStep.next]; omega) (by simpa only [TwoStep.next] using hmod)
        (by simp only [TwoStep.next]; positivity) (by simp only [TwoStep.next]; omega)
        (by
          simp only [TwoStep.next]
          generalize P.b / (P.a - P.b) = k at *
          generalize P.b % (P.a - P.b) = l at *
          have : (((P.a - P.b : ℕ) : ℤ) * (P.c * (k + 1) + P.d * k) + l * (P.c + P.d)) = p := by
            rw [hsub]
            linear_combination hareaZ - (P.c + P.d : ℤ) * hdmZ
          exact_mod_cast this)
        (by simp only [TwoStep.next]; omega)
        (by simp only [TwoStep.next]; rw [hsub]; push_cast; linear_combination hr')
        (by
          simp only [TwoStep.next]
          rw [hsub]
          generalize P.b / (P.a - P.b) = k at *
          generalize P.b % (P.a - P.b) = l at *
          push_cast
          linear_combination (k + 2 : ℤ) * hr' - hr - (m : ℤ) * hdmZ)
        (by
          rw [hq']
          congr 2
          simp only [TwoStep.next]
          push_cast [hsub]
          ring)
        hS'
      refine ⟨N + 1, fun i => Nat.casesOn i q w, fun i => Nat.casesOn i P Q, rfl, rfl,
        ?_, ?_, ?_, c4, c5⟩
      · rintro (_ | i)
        · exact hQ0
        · exact c1 i
      · rintro (_ | i) hi
        · exact ⟨hqw, hqlt, by show q.den = P.a + P.d; omega⟩
        · exact c2 i (by omega)
      · rintro (_ | i) hi
        · show q < w 0 ∧ (w 0).den = P.c + P.d + (P.a - P.b) ∧ 0 < P.b ∧ P.b < P.a ∧
            P.diagram ≠ (Q 0).diagram ∧
            ∀ x ∈ walls p, q ≤ x → x < w 0 → stateRight p x = P.diagram
          rw [hw0, hQ0]
          refine ⟨hqq', hq'den', hb, hab, ?_, ?_⟩
          · intro heq
            have h1 : P.a ∈ P.diagram := by
              rw [TwoStep.diagram, Multiset.mem_add]
              exact Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)
            rw [heq, TwoStep.diagram, Multiset.mem_add] at h1
            rcases h1 with h1 | h1
            · have := Multiset.eq_of_mem_replicate h1
              simp only [TwoStep.next] at this
              omega
            · split_ifs at h1 with h0
              · simp at h1
              · have := Multiset.eq_of_mem_replicate h1
                simp only [TwoStep.next] at this
                omega
          · intro x hx h1 h2
            exact stateRight_const hqw hS hfix hx h1 h2
        · exact c3 i (by omega)

/-- The walls strictly between `m/p` and `(m+1)/p`, given the partition `(p)` right of `m/p`. -/
lemma interval (p m : ℕ) (hp : p.Prime) (hm1 : 1 ≤ m) (hm : m + 1 < p)
    (hS : stateRight p ((m : ℚ) / p) = {p}) :
    ∃ N w Q, IsLeast {x : ℚ | x ∈ walls p ∧ (m : ℚ) / p < x} (w 0) ∧
      Q 0 = firstStep p (w 0).den ∧ Chain p m N w Q := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp0q : (0 : ℚ) < p := by exact_mod_cast hp.pos
  -- the right neighbour `f/g` of `m/p`
  obtain ⟨f, g, hg0, hgp, hfg⟩ : ∃ f g : ℤ, 0 ≤ g ∧ g < p ∧ (p : ℤ) * f = m * g + 1 := by
    have hcop : IsCoprime (m : ℤ) (p : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
        absurd (Nat.le_of_dvd (by omega) h) (by omega)).symm
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨v - m * ((-u) / p), (-u) % p, Int.emod_nonneg _ hp0.ne', Int.emod_lt_of_pos _ hp0, ?_⟩
    have := Int.emod_add_mul_ediv (-u) p
    linear_combination huv - (m : ℤ) * this
  have hg2 : 2 ≤ g := by
    by_contra h
    have hg : g = 0 ∨ g = 1 := by omega
    have hdvd : (p : ℤ) ∣ m * g + 1 := ⟨f, hfg.symm⟩
    rcases hg with rfl | rfl
    · have := Int.le_of_dvd (by omega) hdvd
      omega
    · have := Int.le_of_dvd (by omega) hdvd
      omega
  obtain ⟨g, rfl⟩ : ∃ g' : ℕ, g = (g' : ℤ) + 1 := ⟨(g - 1).toNat, by omega⟩
  have hg1 : 1 ≤ g := by omega
  have hgs : (0 : ℤ) < (g : ℤ) + 1 := by omega
  have hgsq : (0 : ℚ) < (((g : ℤ) + 1 : ℤ) : ℚ) := by exact_mod_cast hgs
  have hfpos : 0 < f := by
    by_contra h
    have h1 : (p : ℤ) * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (by omega)
    have h2 : (0 : ℤ) ≤ m * (g + 1) := by positivity
    omega
  set q : ℚ := (f : ℚ) / (((g : ℤ) + 1 : ℤ) : ℚ) with hq
  have hqden : (q.den : ℤ) = (g : ℤ) + 1 :=
    den_eq hgs (u := (p : ℤ)) (v := -(m : ℤ)) (by linear_combination hfg)
  have hqden' : q.den = g + 1 := by omega
  have hmq : (m : ℚ) / p < q := by
    rw [hq, div_lt_div_iff₀ hp0q hgsq]
    have : (m : ℤ) * ((g : ℤ) + 1) < f * p := by linarith [mul_comm (p : ℤ) f]
    exact_mod_cast this
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hgsq]
    have : f < (g : ℤ) + 1 := by
      by_contra h
      have h1 : (p : ℤ) * ((g : ℤ) + 1) ≤ p * f := mul_le_mul_of_nonneg_left (by omega) hp0.le
      have h2 : ((m : ℤ) + 1) * ((g : ℤ) + 1) < p * ((g : ℤ) + 1) :=
        mul_lt_mul_of_pos_right (by omega) hgs
      have h3 : ((m : ℤ) + 1) * ((g : ℤ) + 1) = m * (g + 1) + (g + 1) := by ring
      omega
    exact_mod_cast this
  have hqw : q ∈ walls p := by
    rw [mem_walls]
    exact ⟨div_pos (by exact_mod_cast hfpos) hgsq, hq1, by omega⟩
  have hmw : (m : ℚ) / p ∈ walls p := by
    rw [mem_walls]
    refine ⟨div_pos (by exact_mod_cast hm1) hp0q, ?_, ?_⟩
    · rw [div_lt_one hp0q]; exact_mod_cast (by omega : m < p)
    · have h := den_eq (r := (m : ℤ)) (s := (p : ℤ)) hp0 (u := -((g : ℤ) + 1)) (v := f)
        (by linear_combination hfg)
      have h' : (((m : ℚ) / p).den : ℤ) = p := by simpa using h
      omega
  have hleast : ∀ v ∈ walls p, (m : ℚ) / p < v → q ≤ v := by
    intro v hv h1
    by_contra h2
    push Not at h2
    have := den_between (r := (m : ℤ)) (s := (p : ℤ)) (r' := f) (s' := (g : ℤ) + 1) hp0 hgs
      (by linear_combination hfg) (by simpa using h1) h2
    have := (mem_walls.1 hv).2.2
    omega
  -- crossing `f/g`
  have hcross : stateRight p q = (firstStep p q.den).diagram := by
    have hl : stateLeft p q = {p} := by
      rw [stateLeft_succ hmw hmq, hS]
      intro y hy hyq
      by_contra h
      push Not at h
      exact absurd (hleast y hy h) (not_le.2 hyq)
    rw [stateRight, hl, hqden']
    have hb : p - g + g = p := by omega
    have := cross_jump (g + 1) ⟨p, 1, p - g, 0⟩ (by show p - g < p; omega) (by simp)
      (by show g + 1 = 1 + 0 + (p - (p - g)); omega)
    have e1 : (⟨p, 1, p - g, 0⟩ : TwoStep).diagram = {p} := by simp [TwoStep.diagram]
    rw [e1] at this
    rw [this]
    have e2 : p - (p - g) = g := by omega
    have e3 : p / g = (p - g) / g + 1 := by
      rw [← Nat.add_div_right _ (by omega : 0 < g), hb]
    have e4 : p % g = (p - g) % g := by
      rw [← Nat.add_mod_right (p - g) g, hb]
    simp [TwoStep.next, firstStep, e2, e3, e4]
  have hdm : (p : ℤ) = g * ((p / g : ℕ) : ℤ) + ((p % g : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod p g).symm
  have hfs : firstStep p q.den = ⟨g, p / g, p % g, 1⟩ := by
    rw [hqden']; simp [firstStep]
  have hmod : p % g < g := Nat.mod_lt _ (by omega)
  obtain ⟨N, w, Q, h0, h1, h2⟩ := chain_exists p m hp hm g (firstStep p q.den) f
    (((p / g : ℕ) + 1 : ℤ) * f - m) q
    (by rw [hfs]) (by rw [hfs]; exact hmod)
    (by rw [hfs]; exact Nat.div_pos (by omega) (by omega)) (by rw [hfs]; exact one_pos)
    (by
      rw [hfs]
      show g * (p / g) + p % g * 1 = p
      rw [mul_one]; exact Nat.div_add_mod p g)
    (by rw [hfs]; show g + 1 < p; omega)
    (by rw [hfs]; push_cast; linear_combination hfg)
    (by
      rw [hfs]
      simp only
      generalize p / g = x at *
      generalize p % g = y at *
      push_cast
      linear_combination (x + 1 : ℤ) * hfg - (m : ℤ) * hdm)
    (by rw [hfs, hq]; push_cast; rfl)
    hcross
  refine ⟨N, w, Q, ?_, by rw [h0, h1], h2⟩
  rw [h0]
  exact ⟨⟨hqw, hmq⟩, fun v hv => hleast v hv.1 hv.2⟩

lemma den_mp {p m : ℕ} (hp : p.Prime) (h1 : 1 ≤ m) (h2 : m < p) : ((m : ℚ) / p).den = p := by
  have hcop : IsCoprime (m : ℤ) (p : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
      absurd (Nat.le_of_dvd (by omega) h) (by omega)).symm
  obtain ⟨u, v, huv⟩ := hcop
  have h := den_eq (r := (m : ℤ)) (s := (p : ℤ)) (by exact_mod_cast hp.pos) huv
  have h' : (((m : ℚ) / p).den : ℤ) = p := by simpa using h
  exact_mod_cast h'

lemma at_mp (p : ℕ) (hp : p.Prime) : ∀ m : ℕ, 1 ≤ m → m < p →
    stateLeft p ((m : ℚ) / p) = Multiset.replicate p 1 ∧ stateRight p ((m : ℚ) / p) = {p} := by
  have hp0q : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have right : ∀ m : ℕ, 1 ≤ m → m < p → stateLeft p ((m : ℚ) / p) = Multiset.replicate p 1 →
      stateLeft p ((m : ℚ) / p) = Multiset.replicate p 1 ∧ stateRight p ((m : ℚ) / p) = {p} := by
    intro m h1 h2 h
    refine ⟨h, ?_⟩
    rw [stateRight, h, den_mp hp h1 h2]
    exact cross_column p hp.one_le
  intro m h1
  induction m, h1 using Nat.le_induction with
  | base =>
    intro h2
    refine right 1 le_rfl h2 ?_
    have : (walls p).filter (· < ((1 : ℕ) : ℚ) / p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hlt
      obtain ⟨h0, _, hd⟩ := mem_walls.1 hx
      have hdq : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
      rw [← Rat.num_div_den x, div_lt_div_iff₀ hdq hp0q] at hlt
      have h3 : x.num * p < (1 : ℕ) * (x.den : ℤ) := by exact_mod_cast hlt
      have h4 : 0 < x.num := Rat.num_pos.2 h0
      have h5 : 1 * (p : ℤ) ≤ x.num * p := mul_le_mul_of_nonneg_right (by omega) (by omega)
      push_cast at h3
      omega
    rw [stateLeft, this]
    simp
  | succ m h1 ih =>
    intro h2
    refine right (m + 1) (by omega) h2 ?_
    obtain ⟨N, w, Q, _, _, _, c2, _, c4, c5⟩ := interval p m hp h1 h2 (ih (by omega)).2
    obtain ⟨hw, hwlt, _⟩ := c2 N le_rfl
    obtain ⟨v, hv, hqv, hvx, hmax⟩ := exists_last hw hwlt
    rw [stateLeft_succ hv hvx hmax, c5 v hv hqv hvx, c4]

/-- Conjecture 2.2 of arXiv:2303.03291 holds. -/
theorem solution : Statement := by
  intro p hp
  refine ⟨at_mp p hp, ?_⟩
  intro m h1 h2
  obtain ⟨N, w, Q, a1, a2, a3, a4, a5, a6, a7⟩ := interval p m hp h1 h2 (at_mp p hp m h1 (by omega)).2
  exact ⟨N, w, Q, a1, a2, a3, a4, a5, a6, a7⟩

end Swarm
