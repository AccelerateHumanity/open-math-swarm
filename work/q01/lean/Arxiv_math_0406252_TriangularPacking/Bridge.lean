import FormalConjectures.Arxiv.«math.0406252».TriangularPacking

/-!
Conditional statement only: `bridge` shows that the unit-circle form of the Erdős–Oler lower bound
(the hypothesis `UnitCircleBound`, for k ≥ 3) implies the target `triangular_packing`.
It does not prove the target.
-/
namespace Swarm

open Arxiv.«math.0406252»

noncomputable def eqTriangle (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {!₂[0, 0], !₂[a, 0], !₂[a / 2, a * Real.sqrt 3 / 2]}

def Packs (m : ℕ) (a : ℝ) : Prop :=
  ∃ c : Fin m → EuclideanSpace ℝ (Fin 2), (∀ i, Metric.closedBall (c i) 1 ⊆ eqTriangle a) ∧
    ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

/-- For `k ≥ 3`, one unit circle fewer than the triangular number needs side `2 (k-1) + 2 √3`. -/
def UnitCircleBound : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ a : ℝ, 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a →
    2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ a

lemma dsq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma mem_tri {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2)} (h1 : 0 ≤ p 1)
    (h2 : p 1 ≤ Real.sqrt 3 * p 0) (h3 : p 1 ≤ Real.sqrt 3 * (a - p 0)) : p ∈ eqTriangle a := by
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : Real.sqrt 3 * a ≠ 0 := (mul_pos hr ha).ne'
  unfold eqTriangle
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
  have hp : p = ((Real.sqrt 3 * (a - p 0) - p 1) / (Real.sqrt 3 * a)) • (!₂[0, 0] : EuclideanSpace ℝ (Fin 2))
      + ((Real.sqrt 3 * p 0 - p 1) / (Real.sqrt 3 * a)) • (!₂[a, 0] : EuclideanSpace ℝ (Fin 2))
      + (2 * p 1 / (Real.sqrt 3 * a)) • (!₂[a / 2, a * Real.sqrt 3 / 2] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp
  have : p ∈ convexHull ℝ ({!₂[0, 0], !₂[a, 0], !₂[a / 2, a * Real.sqrt 3 / 2]} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    have hc := convex_convexHull ℝ ({!₂[0, 0], !₂[a, 0], !₂[a / 2, a * Real.sqrt 3 / 2]} :
      Set (EuclideanSpace ℝ (Fin 2)))
    rw [hp]
    have hs := hc.sum_mem (t := Finset.univ)
      (w := ![(Real.sqrt 3 * (a - p 0) - p 1) / (Real.sqrt 3 * a),
        (Real.sqrt 3 * p 0 - p 1) / (Real.sqrt 3 * a), 2 * p 1 / (Real.sqrt 3 * a)])
      (z := ![!₂[0, 0], !₂[a, 0], !₂[a / 2, a * Real.sqrt 3 / 2]])
      (by
        intro i _
        fin_cases i
        · exact div_nonneg (by linarith) (mul_pos hr ha).le
        · exact div_nonneg (by linarith) (mul_pos hr ha).le
        · exact div_nonneg (by linarith) (mul_pos hr ha).le)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val]; field_simp; ring)
      (by
        intro i _
        apply subset_convexHull
        fin_cases i <;> simp)
    simpa only [Fin.sum_univ_three, Matrix.cons_val] using hs
  rwa [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin] at this

lemma ball_sub {a : ℝ} (ha : 0 < a) {c : EuclideanSpace ℝ (Fin 2)} (h1 : 1 ≤ c 1)
    (h2 : c 1 + 2 ≤ Real.sqrt 3 * c 0) (h3 : c 1 + 2 ≤ Real.sqrt 3 * (a - c 0)) :
    Metric.closedBall c 1 ⊆ eqTriangle a := by
  intro p hp
  have hd : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ 1 := by
    rw [← dsq]
    have := Metric.mem_closedBall.mp hp
    have h0 : 0 ≤ dist p c := dist_nonneg
    nlinarith
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set r := Real.sqrt 3
  set x := p 0 - c 0 with hx
  set y := p 1 - c 1 with hy
  have e0 : p 0 = c 0 + x := by rw [hx]; ring
  have e1 : p 1 = c 1 + y := by rw [hy]; ring
  have k1 : -1 ≤ y := by nlinarith [sq_nonneg x]
  have k2 : y - r * x ≤ 2 := by
    have : (y - r * x) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (r * y + x)]
    nlinarith
  have k3 : y + r * x ≤ 2 := by
    have : (y + r * x) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (r * y - x)]
    nlinarith
  apply mem_tri ha
  · rw [e1]; linarith
  · rw [e0, e1]; linarith [mul_add r (c 0) x]
  · rw [e0, e1]; nlinarith

theorem bridge (H : UnitCircleBound) : type_of% @triangular_packing := by
  intro k hk P s hP h
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl : k = 2 := by omega
    have := h.one_le_side (by rw [hP]; decide)
    norm_num
    linarith
  have hcard : P.card = k * (k + 1) / 2 - 1 := by
    rw [hP]
    simp [Nat.triangular]
  obtain ⟨hsep, V, hV, hside, hsub⟩ := h
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hV
  have d1 : dist u v = s := hside (by simp) (by simp) huv
  have d2 : dist u w = s := hside (by simp) (by simp) huw
  have d3 : dist v w = s := hside (by simp) (by simp) hvw
  have hs : 0 < s := d1 ▸ dist_pos.mpr huv
  have q1 := dsq u v
  have q2 := dsq u w
  have q3 := dsq v w
  rw [d1] at q1; rw [d2] at q2; rw [d3] at q3
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw : ∀ p : P, ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ b + c ≤ 1 ∧
      ∀ i, (p : EuclideanSpace ℝ (Fin 2)) i = u i + b * (v i - u i) + c * (w i - u i) := by
    intro p
    have hp := hsub p.2
    have he : (({u, v, w} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
        = {u, v, w} := by simp
    rw [he, convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin] at hp
    obtain ⟨u', hu', z, hz, hpz⟩ := hp
    rw [Set.mem_singleton_iff] at hu'
    subst hu'
    obtain ⟨a1, b1, ha1, hb1, hab1, rfl⟩ := hz
    obtain ⟨a2, b2, ha2, hb2, hab2, hpe⟩ := hpz
    refine ⟨b2 * a1, b2 * b1, mul_nonneg hb2 ha1, mul_nonneg hb2 hb1, ?_, ?_⟩
    · rw [← mul_add, hab1]; linarith
    · intro i
      rw [← hpe]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      obtain rfl : a2 = 1 - b2 := by linarith
      obtain rfl : a1 = 1 - b1 := by linarith
      ring
  choose b c hb hc hbc hp using hw
  let e : Fin (k * (k + 1) / 2 - 1) ≃ P := (Fin.castOrderIso hcard.symm).toEquiv.trans P.equivFin.symm
  let f : P → EuclideanSpace ℝ (Fin 2) := fun p =>
    !₂[2 * s * (b p + c p / 2) + Real.sqrt 3, Real.sqrt 3 * s * c p + 1]
  have f0 : ∀ p, f p 0 = 2 * s * (b p + c p / 2) + Real.sqrt 3 := fun p => by simp [f]
  have f1 : ∀ p, f p 1 = Real.sqrt 3 * s * c p + 1 := fun p => by simp [f]
  have key := H k hk3 (2 * s + 2 * Real.sqrt 3) (by positivity) ⟨fun i => f (e i), ?_, ?_⟩
  · linarith
  · intro i
    have hB := mul_nonneg (mul_pos hr hs).le (hb (e i))
    have hC := mul_nonneg (mul_pos hr hs).le (hc (e i))
    have hE := mul_nonneg (mul_pos hr hs).le (sub_nonneg.mpr (hbc (e i)))
    apply ball_sub (by positivity)
    · rw [f1]; linarith
    · rw [f0, f1]; nlinarith
    · rw [f0, f1]; nlinarith
  · intro i j hij
    have hne : (e i : EuclideanSpace ℝ (Fin 2)) ≠ e j := fun hh => hij (e.injective (Subtype.ext hh))
    have hd := hsep (e i).2 (e j).2 hne
    have hq := dsq (e i : EuclideanSpace ℝ (Fin 2)) (e j)
    have hq' := dsq (f (e i)) (f (e j))
    rw [f0, f1, f0, f1] at hq'
    rw [hp (e i) 0, hp (e i) 1, hp (e j) 0, hp (e j) 1] at hq
    have hfour : dist (f (e i)) (f (e j)) ^ 2 =
        4 * dist (e i : EuclideanSpace ℝ (Fin 2)) (e j) ^ 2 := by
      rw [hq, hq']
      generalize b (e i) = B; generalize b (e j) = B'
      generalize c (e i) = C; generalize c (e j) = C'
      linear_combination (4 * ((B - B') ^ 2 + (B - B') * (C - C'))) * q1
        + (4 * ((C - C') ^ 2 + (B - B') * (C - C'))) * q2 - (4 * (B - B') * (C - C')) * q3
        + (s ^ 2 * (C - C') ^ 2) * h33
    have : 0 ≤ dist (f (e i)) (f (e j)) := dist_nonneg
    nlinarith

#print axioms bridge

end Swarm
