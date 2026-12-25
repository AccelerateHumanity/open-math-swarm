import Mathlib

namespace Swarm

/-- `P` is a rectangular parallelotope in Euclidean `n`-space (any orientation): for some
orthonormal basis `b`, centre `c` and positive half-side lengths `r i`, it is the set of all `x`
with `|⟪b i, x - c⟫| ≤ r i` for every `i`. These sets form the class `K^n` of the paper. -/
def IsRectangularParallelotope {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ),
    (∀ i, 0 < r i) ∧ P = {x | ∀ i, |inner ℝ (b i) (x - c)| ≤ r i}

/-- The set of all `l > 0` for which there are a rectangular parallelotope `P` and a homothety
`h` of ratio `l` (with some centre `z`) such that `P ⊆ C ⊆ h(P)`. -/
def ratios {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {l | 0 < l ∧ ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)),
    IsRectangularParallelotope P ∧ P ⊆ C ∧ C ⊆ AffineMap.homothety z l '' P}

/-- `d^class_BM(C, K^n)`: the infimum of the ratios `l` such that `P ⊆ C ⊆ h_l(P)` for some
rectangular parallelotope `P` and some homothety `h_l` of ratio `l`
(arXiv:2611.21947, Definition 9 with the class `K^n`). -/
noncomputable def dClassBM {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (ratios C)

/-- arXiv:2611.21947, Problem 29, as an assertion: for every dimension `n ≥ 1` and every convex
body `C` (compact convex set with nonempty interior) in Euclidean `n`-space,
`d^class_BM(C, K^n) ≤ n`, where `K^n` is the class of rectangular parallelotopes. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ C : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ C → IsCompact C → (interior C).Nonempty → dClassBM C ≤ n

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The tetrahedron with vertices (0,0,0), (2,2,1), (0,-1,-1), (1,0,0), by its facets. -/
def T : Set E3 :=
  {v | 0 ≤ v 1 - v 2 ∧ 0 ≤ v 1 - 2 * v 2 ∧ 0 ≤ v 0 - 2 * v 1 + 2 * v 2 ∧ 0 ≤ 1 - v 0 + v 2}

/-- Twice the reciprocal of the longest chord of `T` in direction `v` (for unit `v`). -/
noncomputable def G (v : E3) : ℝ :=
  |v 1 - v 2| + |v 1 - 2 * v 2| + |v 0 - 2 * v 1 + 2 * v 2| + |-v 0 + v 2|

/-- Width of `T` in direction `v` (for unit `v`). -/
noncomputable def W (v : E3) : ℝ :=
  max (max 0 (2 * v 0 + 2 * v 1 + v 2)) (max (-v 1 - v 2) (v 0)) -
  min (min 0 (2 * v 0 + 2 * v 1 + v 2)) (min (-v 1 - v 2) (v 0))

lemma term_le {q p m h : ℝ} (h1 : p ≤ m + h) (h2 : m - h ≤ p) : q * (p - m) ≤ |q| * h := by
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]; nlinarith
  · rw [abs_of_nonpos hq]; nlinarith

lemma term_eq {q p m h : ℝ} (he : q * (p - m) = |q| * h) :
    q = 0 ∨ (0 < q ∧ p = m + h) ∨ (q < 0 ∧ p = m - h) := by
  rcases lt_trichotomy q 0 with hq | hq | hq
  · right; right
    rw [abs_of_neg hq] at he
    refine ⟨hq, ?_⟩
    have : q * (p - m + h) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · exact Or.inl hq
  · right; left
    rw [abs_of_pos hq] at he
    refine ⟨hq, ?_⟩
    have : q * (p - m - h) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith

/-- The three double-normal lines of `T`. -/
def LA (v : E3) : Prop := v 1 = v 2 ∧ v 0 = -2 * v 1
/-- Second line. -/
def LB (v : E3) : Prop := v 0 = 0 ∧ 3 * v 1 = -2 * v 2
/-- Third line. -/
def LC (v : E3) : Prop := v 0 = v 2 ∧ 3 * v 0 = 2 * v 1

lemma core (v : E3) : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ W v * G v ∧
    (2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = W v * G v → LA v ∨ LB v ∨ LC v) := by
  unfold W G LA LB LC
  generalize v 0 = x
  generalize v 1 = y
  generalize v 2 = z
  set M := max (max 0 (2 * x + 2 * y + z)) (max (-y - z) x) with hM
  set m := min (min 0 (2 * x + 2 * y + z)) (min (-y - z) x) with hm
  have a1 : 0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have a2 : 2 * x + 2 * y + z ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have a3 : -y - z ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have a4 : x ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have b1 : m ≤ 0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have b2 : m ≤ 2 * x + 2 * y + z := le_trans (min_le_left _ _) (min_le_right _ _)
  have b3 : m ≤ -y - z := le_trans (min_le_right _ _) (min_le_left _ _)
  have b4 : m ≤ x := le_trans (min_le_right _ _) (min_le_right _ _)
  clear_value M m
  have t1 := term_le (q := -x + z) (p := 0) (m := (M + m) / 2) (h := (M - m) / 2)
    (by linarith) (by linarith)
  have t2 := term_le (q := y - z) (p := 2 * x + 2 * y + z) (m := (M + m) / 2) (h := (M - m) / 2)
    (by linarith) (by linarith)
  have t3 := term_le (q := y - 2 * z) (p := -y - z) (m := (M + m) / 2) (h := (M - m) / 2)
    (by linarith) (by linarith)
  have t4 := term_le (q := x - 2 * y + 2 * z) (p := x) (m := (M + m) / 2) (h := (M - m) / 2)
    (by linarith) (by linarith)
  constructor
  · nlinarith
  · intro he
    have e1 := term_eq (le_antisymm t1 (by nlinarith))
    have e2 := term_eq (le_antisymm t2 (by nlinarith))
    have e3 := term_eq (le_antisymm t3 (by nlinarith))
    have e4 := term_eq (le_antisymm t4 (by nlinarith))
    clear t1 t2 t3 t4 he hM hm
    rcases e1 with e1 | ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
    rcases e3 with e3 | ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> rcases e4 with e4 | ⟨e4, f4⟩ | ⟨e4, f4⟩ <;>
    first
    | (exfalso; linarith)
    | (left; constructor <;> linarith)
    | (right; left; constructor <;> linarith)
    | (right; right; constructor <;> linarith)

lemma inner3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma pair (u v : E3) (hu : inner ℝ u u = (1 : ℝ)) (hv : inner ℝ v v = (1 : ℝ))
    (huv : inner ℝ u v = (0 : ℝ))
    (tu : LA u ∨ LB u ∨ LC u) (tv : LA v ∨ LB v ∨ LC v) :
    (LB u ∧ LC v) ∨ (LC u ∧ LB v) := by
  rw [inner3] at hu hv huv
  have key : ∀ (s t k : ℝ), k ≠ 0 → k * (s * t) = 0 → s ≠ 0 → t ≠ 0 → False := by
    intro s t k hk h hs ht
    simp_all
  have nA : ∀ w : E3, w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 1 → LA w →
      ∃ t, t ≠ 0 ∧ w 0 = 2 * t ∧ w 1 = -t ∧ w 2 = -t := by
    rintro w hw ⟨h1, h2⟩
    refine ⟨-w 1, ?_, by linarith, by linarith, by linarith⟩
    intro h
    have h3 : w 1 = 0 := by linarith
    have h4 : w 2 = 0 := by linarith
    have h5 : w 0 = 0 := by linarith
    rw [h3, h4, h5] at hw; norm_num at hw
  have nB : ∀ w : E3, w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 1 → LB w →
      ∃ t, t ≠ 0 ∧ w 0 = 0 ∧ w 1 = 2 * t ∧ w 2 = -3 * t := by
    rintro w hw ⟨h1, h2⟩
    refine ⟨w 1 / 2, ?_, by linarith, by linarith, by linarith⟩
    intro h
    have h3 : w 1 = 0 := by linarith
    have h4 : w 2 = 0 := by linarith
    rw [h3, h4, h1] at hw; norm_num at hw
  have nC : ∀ w : E3, w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 1 → LC w →
      ∃ t, t ≠ 0 ∧ w 0 = 2 * t ∧ w 1 = 3 * t ∧ w 2 = 2 * t := by
    rintro w hw ⟨h1, h2⟩
    refine ⟨w 0 / 2, ?_, by linarith, by linarith, by linarith⟩
    intro h
    have h3 : w 0 = 0 := by linarith
    have h4 : w 2 = 0 := by linarith
    have h5 : w 1 = 0 := by linarith
    rw [h3, h4, h5] at hw; norm_num at hw
  rcases tu with a | a | a <;> rcases tv with b | b | b
  · obtain ⟨s, hs, s0, s1, s2⟩ := nA u hu a
    obtain ⟨t, ht, t0, t1, t2⟩ := nA v hv b
    exact (key s t 6 (by norm_num) (by rw [s0, s1, s2, t0, t1, t2] at huv; linarith) hs ht).elim
  · obtain ⟨s, hs, s0, s1, s2⟩ := nA u hu a
    obtain ⟨t, ht, t0, t1, t2⟩ := nB v hv b
    exact (key s t 1 (by norm_num) (by rw [s0, s1, s2, t0, t1, t2] at huv; linarith) hs ht).elim
  · obtain ⟨s, hs, s0, s1, s2⟩ := nA u hu a
    obtain ⟨t, ht, t0, t1, t2⟩ := nC v hv b
    exact (key s t (-1) (by norm_num) (by rw [s0, s1, s2, t0, t1, t2] at huv; linarith) hs ht).elim
  · obtain ⟨s, hs, s0, s1, s2⟩ := nB u hu a
    obtain ⟨t, ht, t0, t1, t2⟩ := nA v hv b
    exact (key s t 1 (by norm_num) (by rw [s0, s1, s2, t0, t1, t2] at huv; linarith) hs ht).elim
  · obtain ⟨s, hs, s0, s1, s2⟩ := nB u hu a
    obtain ⟨t, ht, t0, t1, t2⟩ := nB v hv b
    exact (key s t 13 (by norm_num) (by rw [s0, s1, s2, t0, t1, t2] at huv; linarith) hs ht).elim
  · exact Or.inl ⟨a, b⟩
  · obtain ⟨s, hs, s0, s1, s2⟩ := nC u hu a
    obtain ⟨t, ht, t0, t1, t2⟩ := nA v hv b
    exact (key s t (-1) (by norm_num) (by rw [s0, s1, s2, t0, t1, t2] at huv; linarith) hs ht).elim
  · exact Or.inr ⟨a, b⟩
  · obtain ⟨s, hs, s0, s1, s2⟩ := nC u hu a
    obtain ⟨t, ht, t0, t1, t2⟩ := nC v hv b
    exact (key s t 17 (by norm_num) (by rw [s0, s1, s2, t0, t1, t2] at huv; linarith) hs ht).elim

lemma notBC (u : E3) (hu : inner ℝ u u = (1 : ℝ)) (hB : LB u) (hC : LC u) : False := by
  rw [inner3] at hu
  obtain ⟨h1, h2⟩ := hB
  obtain ⟨h3, h4⟩ := hC
  have h5 : u 2 = 0 := by linarith
  have h6 : u 1 = 0 := by linarith
  rw [h1, h5, h6] at hu; norm_num at hu

/-- The least ratio for the orthonormal frame `b`. -/
noncomputable def F (b : Fin 3 → E3) : ℝ := ∑ i, W (b i) * G (b i) / 2

lemma F_gt (b : Fin 3 → E3) (hb : Orthonormal ℝ b) : 3 < F b := by
  have h1 : ∀ i, inner ℝ (b i) (b i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hb.1 i]; norm_num
  have h0 : ∀ i j, i ≠ j → inner ℝ (b i) (b j) = (0 : ℝ) := fun i j hij => hb.2 hij
  have hs : ∀ i, b i 0 ^ 2 + b i 1 ^ 2 + b i 2 ^ 2 = 1 := fun i => by
    have := h1 i; rw [inner3] at this; linarith
  have hc : ∀ i, 2 ≤ W (b i) * G (b i) ∧
      (2 = W (b i) * G (b i) → LA (b i) ∨ LB (b i) ∨ LC (b i)) := fun i => by
    have := core (b i)
    rw [hs i, mul_one] at this
    exact this
  have hge : ∀ i, 1 ≤ W (b i) * G (b i) / 2 := fun i => by linarith [(hc i).1]
  unfold F
  rw [Fin.sum_univ_three]
  by_contra hcon
  have q0 := (hc 0).2 (by linarith [hge 0, hge 1, hge 2])
  have q1 := (hc 1).2 (by linarith [hge 0, hge 1, hge 2])
  have q2 := (hc 2).2 (by linarith [hge 0, hge 1, hge 2])
  have r01 := pair (b 0) (b 1) (h1 0) (h1 1) (h0 0 1 (by decide)) q0 q1
  have r02 := pair (b 0) (b 2) (h1 0) (h1 2) (h0 0 2 (by decide)) q0 q2
  have r12 := pair (b 1) (b 2) (h1 1) (h1 2) (h0 1 2 (by decide)) q1 q2
  have n0 := notBC (b 0) (h1 0)
  have n1 := notBC (b 1) (h1 1)
  have n2 := notBC (b 2) (h1 2)
  rcases r01 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases r12 with ⟨d, d'⟩ | ⟨d, d'⟩ <;>
    rcases r02 with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
    first
    | exact n1 d a'
    | exact n1 a' d
    | exact n2 e' d'
    | exact n2 d' e'
    | exact n0 a e
    | exact n0 e a

lemma F_cont : Continuous F := by
  unfold F W G
  fun_prop

/-- By compactness of the set of orthonormal frames, `F` is bounded away from 3. -/
lemma exists_bound : ∃ μ : ℝ, 3 < μ ∧ ∀ b : Fin 3 → E3, Orthonormal ℝ b → μ ≤ F b := by
  have hK : IsCompact {b : Fin 3 → E3 | Orthonormal ℝ b} := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun _ : Fin 3 => isCompact_closedBall (0 : E3) 1)) ?_ ?_
    · have : {b : Fin 3 → E3 | Orthonormal ℝ b} =
          ⋂ i, ⋂ j, {b | inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0} := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, orthonormal_iff_ite]
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq (by fun_prop) continuous_const
    · intro b hb i _
      simp [hb.1 i]
  obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn
    ⟨_, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal⟩ F_cont.continuousOn
  exact ⟨F b, F_gt b hb, fun c hc => hmin hc⟩

lemma memT_iff (v : E3) : v ∈ T ↔
    0 ≤ v 1 - v 2 ∧ 0 ≤ v 1 - 2 * v 2 ∧ 0 ≤ v 0 - 2 * v 1 + 2 * v 2 ∧ 0 ≤ 1 - v 0 + v 2 :=
  Iff.rfl

/-- If `P ⊆ C ⊆ h_l(P)` for a box `P` with frame `b`, then `F b ≤ l`. -/
lemma ratio_ge {l : ℝ} (hl : l ∈ ratios T) :
    ∃ b : Fin 3 → E3, Orthonormal ℝ b ∧ F b ≤ l := by
  obtain ⟨hl0, P, z, ⟨b, c, r, hr, rfl⟩, hPT, hTP⟩ := hl
  refine ⟨b, b.orthonormal, ?_⟩
  -- outer inclusion: widths
  have hwid : ∀ i, ∀ v ∈ T, ∀ v' ∈ T,
      inner ℝ (b i) v - inner ℝ (b i) v' ≤ 2 * l * r i := by
    intro i v hv v' hv'
    obtain ⟨p, hp, rfl⟩ := hTP hv
    obtain ⟨p', hp', rfl⟩ := hTP hv'
    have h1 := (abs_le.1 (hp i)).2
    have h2 := (abs_le.1 (hp' i)).1
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, inner_add_right,
      inner_smul_right, inner_sub_right] at h1 h2 ⊢
    nlinarith
  have hW : ∀ i, W (b i) ≤ 2 * l * r i := by
    intro i
    have mA : (!₂[0, 0, 0] : E3) ∈ T := by rw [memT_iff]; norm_num
    have mB : (!₂[2, 2, 1] : E3) ∈ T := by rw [memT_iff]; norm_num
    have mC : (!₂[0, -1, -1] : E3) ∈ T := by rw [memT_iff]; norm_num
    have mD : (!₂[1, 0, 0] : E3) ∈ T := by rw [memT_iff]; norm_num
    have key : ∀ s ∈ ({!₂[0, 0, 0], !₂[2, 2, 1], !₂[0, -1, -1], !₂[1, 0, 0]} : Set E3),
        ∀ t ∈ ({!₂[0, 0, 0], !₂[2, 2, 1], !₂[0, -1, -1], !₂[1, 0, 0]} : Set E3),
        inner ℝ (b i) s - inner ℝ (b i) t ≤ 2 * l * r i := by
      intro s hs t ht
      apply hwid i
      · rcases hs with rfl | rfl | rfl | rfl <;> assumption
      · rcases ht with rfl | rfl | rfl | rfl <;> assumption
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      inner3] at key
    simp at key
    obtain ⟨⟨k1, k2, k3, k4⟩, ⟨k5, k6, k7⟩, ⟨k8, k9, k10⟩, k11, k12, k13⟩ := key
    unfold W
    rw [sub_le_iff_le_add]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> rw [← sub_le_iff_le_add'] <;>
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> nlinarith [mul_pos hl0 (hr i)]
  -- inner inclusion: for every linear functional `u` some corner of the box is extreme
  have hcor : ∀ u : E3, ∃ x ∈ T,
      inner ℝ u x = inner ℝ u c - ∑ i, r i * |inner ℝ u (b i)| := by
    intro u
    refine ⟨c - ∑ i, (r i * SignType.sign (inner ℝ u (b i)) : ℝ) • b i, hPT ?_, ?_⟩
    · intro i
      have : inner ℝ (b i) (c - ∑ j, (r j * SignType.sign (inner ℝ u (b j)) : ℝ) • b j - c)
          = -(r i * SignType.sign (inner ℝ u (b i)) : ℝ) := by
        rw [sub_sub_cancel_left, inner_neg_right, b.orthonormal.inner_right_fintype]
      rw [this, abs_neg, abs_mul, abs_of_pos (hr i)]
      have : |((SignType.sign (inner ℝ u (b i)) : SignType) : ℝ)| ≤ 1 := by
        rcases SignType.sign (inner ℝ u (b i)) with _ | _ | _ <;> simp
      nlinarith [hr i]
    · rw [inner_sub_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, mul_assoc, sign_mul_self]
  have hG : ∑ i, r i * G (b i) ≤ 1 := by
    obtain ⟨x1, h1, e1⟩ := hcor !₂[0, 1, -1]
    obtain ⟨x2, h2, e2⟩ := hcor !₂[0, 1, -2]
    obtain ⟨x3, h3, e3⟩ := hcor !₂[1, -2, 2]
    obtain ⟨x4, h4, e4⟩ := hcor !₂[-1, 0, 1]
    have g1 := h1.1
    have g2 := h2.2.1
    have g3 := h3.2.2.1
    have g4 := h4.2.2.2
    simp only [inner3, Fin.sum_univ_three] at e1 e2 e3 e4
    simp at e1 e2 e3 e4
    simp only [Fin.sum_univ_three, G]
    ring_nf at *
    linarith
  have hGn : ∀ i, 0 ≤ G (b i) := fun i => by unfold G; positivity
  calc F b ≤ ∑ i, l * (r i * G (b i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := mul_le_mul_of_nonneg_right (hW i) (hGn i)
        linarith
    _ = l * ∑ i, r i * G (b i) := by rw [Finset.mul_sum]
    _ ≤ l := by nlinarith

lemma T_convex : Convex ℝ T := by
  rintro x ⟨a1, a2, a3, a4⟩ y ⟨b1, b2, b3, b4⟩ s t hs ht hst
  rw [memT_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ht' : t = 1 - s := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hs a1, mul_nonneg ht b1]
  · nlinarith [mul_nonneg hs a2, mul_nonneg ht b2]
  · nlinarith [mul_nonneg hs a3, mul_nonneg ht b3]
  · nlinarith [mul_nonneg hs a4, mul_nonneg ht b4]

lemma T_bounds {v : E3} (h : v ∈ T) : |v 0| ≤ 2 ∧ |v 1| ≤ 2 ∧ |v 2| ≤ 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

lemma T_compact : IsCompact T := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E3) 3) ?_ ?_
  · exact (isClosed_le (f := fun _ : E3 => (0 : ℝ)) (g := fun v : E3 => v 1 - v 2)
        continuous_const (by fun_prop)).inter
      ((isClosed_le (f := fun _ : E3 => (0 : ℝ)) (g := fun v : E3 => v 1 - 2 * v 2)
        continuous_const (by fun_prop)).inter
      ((isClosed_le (f := fun _ : E3 => (0 : ℝ)) (g := fun v : E3 => v 0 - 2 * v 1 + 2 * v 2)
        continuous_const (by fun_prop)).inter
      (isClosed_le (f := fun _ : E3 => (0 : ℝ)) (g := fun v : E3 => 1 - v 0 + v 2)
        continuous_const (by fun_prop))))
  · intro v hv
    obtain ⟨h0, h1, h2⟩ := T_bounds hv
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    apply Real.sqrt_le_iff.2
    refine ⟨by norm_num, ?_⟩
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]

lemma T_interior : (interior T).Nonempty := by
  refine ⟨!₂[3/4, 1/4, 0], mem_interior.2
    ⟨{v | 0 < v 1 - v 2 ∧ 0 < v 1 - 2 * v 2 ∧ 0 < v 0 - 2 * v 1 + 2 * v 2 ∧
      0 < 1 - v 0 + v 2}, ?_, ?_, ?_⟩⟩
  · rintro v ⟨a, b, c, d⟩
    exact ⟨a.le, b.le, c.le, d.le⟩
  · exact (isOpen_lt (f := fun _ : E3 => (0 : ℝ)) (g := fun v : E3 => v 1 - v 2)
        continuous_const (by fun_prop)).inter
      ((isOpen_lt (f := fun _ : E3 => (0 : ℝ)) (g := fun v : E3 => v 1 - 2 * v 2)
        continuous_const (by fun_prop)).inter
      ((isOpen_lt (f := fun _ : E3 => (0 : ℝ)) (g := fun v : E3 => v 0 - 2 * v 1 + 2 * v 2)
        continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun _ : E3 => (0 : ℝ)) (g := fun v : E3 => 1 - v 0 + v 2)
        continuous_const (by fun_prop))))
  · simp only [Set.mem_ofPred_eq]; norm_num

lemma ratios_nonempty : (ratios T).Nonempty := by
  refine ⟨200, by norm_num, _, !₂[3/4, 1/4, 0],
    ⟨EuclideanSpace.basisFun (Fin 3) ℝ, !₂[3/4, 1/4, 0], fun _ => 1/40, fun _ => by norm_num, rfl⟩,
    ?_, ?_⟩
  · intro v hv
    have h0 := abs_le.1 (hv 0)
    have h1 := abs_le.1 (hv 1)
    have h2 := abs_le.1 (hv 2)
    simp only [EuclideanSpace.basisFun_apply, inner3] at h0 h1 h2
    simp at h0 h1 h2
    rw [memT_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · intro v hv
    obtain ⟨h0, h1, h2⟩ := T_bounds hv
    rw [abs_le] at h0 h1 h2
    refine ⟨AffineMap.homothety !₂[3/4, 1/4, 0] (1/200 : ℝ) v, ?_, ?_⟩
    · intro i
      simp only [EuclideanSpace.basisFun_apply, inner3, AffineMap.homothety_apply]
      fin_cases i <;> simp <;> rw [← le_div_iff₀' (by norm_num), abs_le] <;> constructor <;> linarith
    · simp [AffineMap.homothety_apply, smul_smul]

/-- The answer to Problem 29 is negative, already for a tetrahedron in dimension 3. -/
theorem solution : ¬ Statement := by
  intro h
  have h3 := h 3 (by norm_num) T T_convex T_compact T_interior
  obtain ⟨μ, hμ, hb⟩ := exists_bound
  have : μ ≤ dClassBM T := le_csInf ratios_nonempty fun l hl => by
    obtain ⟨b, hbo, hF⟩ := ratio_ge hl
    exact (hb b hbo).trans hF
  norm_num at h3
  linarith

end Swarm
