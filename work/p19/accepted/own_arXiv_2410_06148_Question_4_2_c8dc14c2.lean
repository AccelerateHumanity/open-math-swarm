import Mathlib
set_option autoImplicit false
set_option linter.all false
namespace Swarm
open Finset Equiv

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- twice the signed sum of the copy `g(H)` -/
def TT (A C : V → V → ℤ) (g : Perm V) : ℤ := ∑ i, ∑ j, A i j * C (g i) (g j)

structure Adj (A : V → V → ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0
  zo : ∀ i j, A i j = 0 ∨ A i j = 1

structure Col (C : V → V → ℤ) : Prop where
  symm : ∀ i j, C i j = C j i
  diag : ∀ i, C i i = 0
  pm : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1

lemma Col.neg {C : V → V → ℤ} (h : Col C) : Col (fun i j => - C i j) :=
  ⟨fun i j => by simp [h.symm i j], fun i => by simp [h.diag], fun i j hij => by
    rcases h.pm i j hij with h | h <;> simp [h]⟩

lemma Col.abs_le {C : V → V → ℤ} (h : Col C) (i j : V) : |C i j| ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp [h.diag]
  · rcases h.pm i j hij with h | h <;> simp [h]

lemma TT_neg (A C : V → V → ℤ) (g : Perm V) : TT A (fun i j => - C i j) g = - TT A C g := by
  simp [TT, Finset.sum_neg_distrib]

def dg (A : V → V → ℤ) (i : V) : ℤ := ∑ j, A i j

lemma sum_three {M : Type*} [AddCommMonoid M] {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (f : V → M) : ∑ i, f i = f u + (f v + (f w + ∑ i ∈ univ \ {u, v, w}, f i)) := by
  have h : (univ : Finset V) = insert u (insert v (insert w (univ \ {u, v, w}))) := by
    ext x; simp; tauto
  conv_lhs => rw [h]
  rw [sum_insert (by simp [huv, huw]), sum_insert (by simp [hvw]), sum_insert (by simp)]

lemma triple_aux {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) (g : Perm V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (g1 : Perm V)
    (h : ∀ y ∈ univ \ {u, v, w}, g1 y = g y) :
    TT A C g1 = (∑ i ∈ univ \ {u, v, w}, ∑ j ∈ univ \ {u, v, w}, A i j * C (g i) (g j))
      + 2 * ((∑ y ∈ univ \ {u, v, w}, A u y * C (g1 u) (g y))
        + (∑ y ∈ univ \ {u, v, w}, A v y * C (g1 v) (g y))
        + (∑ y ∈ univ \ {u, v, w}, A w y * C (g1 w) (g y)))
      + 2 * (A u v * C (g1 u) (g1 v) + A u w * C (g1 u) (g1 w) + A v w * C (g1 v) (g1 w)) := by
  have key : ∀ z p, (∑ y ∈ univ \ {u, v, w}, A y z * C (g y) p)
      = ∑ y ∈ univ \ {u, v, w}, A z y * C p (g y) := fun z p =>
    sum_congr rfl fun y _ => by rw [hA.symm, hC.symm]
  have e1 : ∀ z, (∑ y ∈ univ \ {u, v, w}, A z y * C (g1 z) (g1 y))
      = ∑ y ∈ univ \ {u, v, w}, A z y * C (g1 z) (g y) := fun z =>
    sum_congr rfl fun y hy => by rw [h y hy]
  have e2 : (∑ i ∈ univ \ {u, v, w}, (A i u * C (g1 i) (g1 u) + (A i v * C (g1 i) (g1 v) +
      (A i w * C (g1 i) (g1 w) + ∑ j ∈ univ \ {u, v, w}, A i j * C (g1 i) (g1 j)))))
      = ∑ i ∈ univ \ {u, v, w}, (A i u * C (g i) (g1 u) + (A i v * C (g i) (g1 v) +
      (A i w * C (g i) (g1 w) + ∑ j ∈ univ \ {u, v, w}, A i j * C (g i) (g j)))) :=
    sum_congr rfl fun i hi => by
      rw [h i hi]
      congr 3
      exact sum_congr rfl fun y hy => by rw [h y hy]
  unfold TT
  rw [sum_three huv huw hvw]
  simp only [sum_three huv huw hvw (fun j => A _ j * _)]
  rw [e2]
  simp only [sum_add_distrib, key, e1, hA.diag, hA.symm v u, hA.symm w u, hA.symm w v,
    hC.symm (g1 v) (g1 u), hC.symm (g1 w) (g1 u), hC.symm (g1 w) (g1 v)]
  ring

/-- six arrangements of the images of three vertices -/
lemma six {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) (g : Perm V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ (K : ℤ) (tu tv tw : V → ℤ),
      (∀ p, |tu p| ≤ dg A u - A u v - A u w) ∧ (∀ p, |tv p| ≤ dg A v - A u v - A v w) ∧
      (∀ p, |tw p| ≤ dg A w - A u w - A v w) ∧
      (∀ p, tu p = ∑ y ∈ univ \ {u, v, w}, A u y * C p (g y)) ∧
      (∀ p, tv p = ∑ y ∈ univ \ {u, v, w}, A v y * C p (g y)) ∧
      (∀ p, tw p = ∑ y ∈ univ \ {u, v, w}, A w y * C p (g y)) ∧
      TT A C g = K + 2 * (tu (g u) + tv (g v) + tw (g w)) +
        2 * (A u v * C (g u) (g v) + A u w * C (g u) (g w) + A v w * C (g v) (g w)) ∧
      TT A C (g * swap u v) = K + 2 * (tu (g v) + tv (g u) + tw (g w)) +
        2 * (A u v * C (g u) (g v) + A u w * C (g v) (g w) + A v w * C (g u) (g w)) ∧
      TT A C (g * swap v w) = K + 2 * (tu (g u) + tv (g w) + tw (g v)) +
        2 * (A u v * C (g u) (g w) + A u w * C (g u) (g v) + A v w * C (g v) (g w)) ∧
      TT A C (g * swap u w) = K + 2 * (tu (g w) + tv (g v) + tw (g u)) +
        2 * (A u v * C (g v) (g w) + A u w * C (g u) (g w) + A v w * C (g u) (g v)) ∧
      TT A C (g * swap u v * swap u w) = K + 2 * (tu (g w) + tv (g u) + tw (g v)) +
        2 * (A u v * C (g u) (g w) + A u w * C (g v) (g w) + A v w * C (g u) (g v)) ∧
      TT A C (g * swap u v * swap v w) = K + 2 * (tu (g v) + tv (g w) + tw (g u)) +
        2 * (A u v * C (g v) (g w) + A u w * C (g u) (g v) + A v w * C (g u) (g w)) := by
  have bd : ∀ z p, |∑ y ∈ univ \ {u, v, w}, A z y * C p (g y)| ≤ dg A z - A z u - A z v - A z w := by
    intro z p
    have : dg A z - A z u - A z v - A z w = ∑ y ∈ univ \ {u, v, w}, A z y := by
      rw [dg, sum_three huv huw hvw]; ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    have := hC.abs_le p (g y)
    rcases hA.zo z y with h | h <;> simp [h, this]
  refine ⟨∑ i ∈ univ \ {u, v, w}, ∑ j ∈ univ \ {u, v, w}, A i j * C (g i) (g j),
    fun p => ∑ y ∈ univ \ {u, v, w}, A u y * C p (g y),
    fun p => ∑ y ∈ univ \ {u, v, w}, A v y * C p (g y),
    fun p => ∑ y ∈ univ \ {u, v, w}, A w y * C p (g y),
    fun p => ?_, fun p => ?_, fun p => ?_, fun p => rfl, fun p => rfl, fun p => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hA.diag] using bd u p
  · simpa [hA.diag, hA.symm v u] using bd v p
  · simpa [hA.diag, hA.symm w u, hA.symm w v] using bd w p
  · exact triple_aux hA hC g huv huw hvw g fun y _ => rfl
  all_goals
    rw [triple_aux hA hC g huv huw hvw _ (fun y hy => by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hy
      simp [swap_apply_of_ne_of_ne, hy.1, hy.2.1, hy.2.2])]
    simp only [Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne huv huw, swap_apply_of_ne_of_ne huv.symm hvw,
      swap_apply_of_ne_of_ne huw.symm hvw.symm, swap_apply_of_ne_of_ne huv.symm hvw,
      swap_apply_of_ne_of_ne hvw huv.symm, hC.symm (g v) (g u), hC.symm (g w) (g u), hC.symm (g w) (g v)]
    try ring

lemma ext_pos {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) (g : Perm V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (z p : V)
    (h : ∑ y ∈ univ \ {u, v, w}, A z y * C p (g y) = dg A z - A z u - A z v - A z w) :
    ∀ y, y ≠ u → y ≠ v → y ≠ w → A z y = 1 → C p (g y) = 1 := by
  intro y h1 h2 h3 hy
  have : dg A z - A z u - A z v - A z w = ∑ y ∈ univ \ {u, v, w}, A z y := by
    rw [dg, sum_three huv huw hvw]; ring
  rw [this] at h
  have := (sum_eq_sum_iff_of_le (s := univ \ {u, v, w}) (f := fun y => A z y * C p (g y))
    (g := fun y => A z y) (fun i _ => by
      have := (abs_le.1 (hC.abs_le p (g i))).2
      rcases hA.zo z i with h | h <;> simp [h, this])).1 h y (by simp [h1, h2, h3])
  simpa [hy] using this

lemma ext_neg {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) (g : Perm V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (z p : V)
    (h : ∑ y ∈ univ \ {u, v, w}, A z y * C p (g y) = -(dg A z - A z u - A z v - A z w)) :
    ∀ y, y ≠ u → y ≠ v → y ≠ w → A z y = 1 → C p (g y) = -1 := by
  intro y h1 h2 h3 hy
  have := ext_pos hA hC.neg g huv huw hvw z p (by
    simp only [mul_neg, sum_neg_distrib, h, neg_neg]) y h1 h2 h3 hy
  linarith

def Crit (A C : V → V → ℤ) (g : Perm V) (u v : V) : Prop :=
  u ≠ v ∧ 0 < TT A C g ∧ TT A C (g * swap u v) < 0

lemma Crit.symm {A C : V → V → ℤ} {g : Perm V} {u v : V} (h : Crit A C g u v) : Crit A C g v u :=
  ⟨h.1.symm, h.2.1, by rw [swap_comm]; exact h.2.2⟩

lemma Crit.flip {A C : V → V → ℤ} {g : Perm V} {u v : V} (h : Crit A C g u v) :
    Crit A (fun i j => - C i j) (g * swap u v) u v :=
  ⟨h.1, by rw [TT_neg]; linarith [h.2.2], by
    rw [TT_neg, mul_assoc, swap_mul_self, mul_one]; linarith [h.2.1]⟩

lemma exists_crit {A C : V → V → ℤ} {g1 g2 : Perm V} (h1 : 0 < TT A C g1) (h2 : TT A C g2 < 0)
    (h0 : ∀ g, TT A C g ≠ 0) : ∃ g u v, Crit A C g u v := by
  by_contra hcon
  push Not at hcon
  have : ∀ σ : Perm V, 0 < TT A C (g1 * σ) := by
    intro σ
    refine Equiv.Perm.swap_induction_on' σ (by simpa using h1) fun f x y hxy ih => ?_
    rw [← mul_assoc]
    by_contra hneg
    exact hcon (g1 * f) x y ⟨hxy, ih, lt_of_le_of_ne (not_lt.1 hneg) (h0 _)⟩
  have := this (g1⁻¹ * g2)
  rw [mul_inv_cancel_left] at this
  linarith

/-- pair facts in the exact regime -/
lemma pairE {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D) (hD : 1 ≤ D)
    (hbig : ∀ g, 4 * D ≤ |TT A C g|) {g : Perm V} {u v : V} (h : Crit A C g u v)
    {w : V} (hu : w ≠ u) (hv : w ≠ v) :
    TT A C g = 4 * D ∧ A u v = 0 ∧ dg A u = D ∧ dg A v = D ∧
    (A u w = 1 → A v w = 0 ∧ C (g u) (g w) = 1 ∧ C (g v) (g w) = -1) ∧
    (A v w = 1 → A u w = 0 ∧ C (g v) (g w) = 1 ∧ C (g u) (g w) = -1) := by
  obtain ⟨huv, h1, h2⟩ := h
  obtain ⟨K, tu, tv, tw, bu, bv, bw, -, -, -, e0, e1, -⟩ := six hA hC g huv hu.symm hv.symm
  have H0 := hbig g
  have H1 := hbig (g * swap u v)
  rw [abs_of_pos h1] at H0
  rw [abs_of_neg h2] at H1
  have a1 := abs_le.1 (bu (g u)); have a2 := abs_le.1 (bu (g v))
  have a3 := abs_le.1 (bv (g u)); have a4 := abs_le.1 (bv (g v))
  have d1 := hd u; have d2 := hd v
  have c1 := hC.pm (g u) (g v) (g.injective.ne huv)
  have c2 := hC.pm (g u) (g w) (g.injective.ne hu.symm)
  have c3 := hC.pm (g v) (g w) (g.injective.ne hv.symm)
  rcases hA.zo u v with z1 | z1 <;> rcases hA.zo u w with z2 | z2 <;> rcases hA.zo v w with z3 | z3 <;>
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3 <;>
  simp only [z1, z2, z3, c1, c2, c3] at e0 e1 <;>
  exact ⟨by omega, by omega, by omega, by omega, fun _ => ⟨by omega, by omega, by omega⟩,
    fun _ => ⟨by omega, by omega, by omega⟩⟩

/-- the neighbours of `u` when the colour of `uv` is `-1` -/
lemma nbrE {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D) (hD : 1 ≤ D)
    (hbig : ∀ g, 4 * D ≤ |TT A C g|) {g : Perm V} {u v : V} (h : Crit A C g u v)
    (hc : C (g u) (g v) = -1) {w : V} (hv : w ≠ v) (hw : A u w = 1) :
    Crit A C g w v ∧ C (g w) (g v) = -1 ∧ dg A w = D ∧ ∀ y, A w y = 1 → C (g w) (g y) = 1 := by
  have hu : w ≠ u := by rintro rfl; simp [hA.diag] at hw
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := pairE hA hC hd hD hbig h hu hv
  obtain ⟨p5, p6, p7⟩ := p5 hw
  obtain ⟨huv, h1, h2⟩ := h
  obtain ⟨K, tu, tv, tw, bu, bv, bw, -, -, et, e0, e1, e2, e3, e4, e5⟩ := six hA hC g huv hu.symm hv.symm
  have H1 := hbig (g * swap u v)
  rw [abs_of_neg h2] at H1
  have H2 := le_abs.1 (hbig (g * swap v w))
  have H3 := le_abs.1 (hbig (g * swap u w))
  have H5 := le_abs.1 (hbig (g * swap u v * swap v w))
  have a1 := abs_le.1 (bu (g u)); have a2 := abs_le.1 (bu (g v)); have a5 := abs_le.1 (bu (g w))
  have a3 := abs_le.1 (bv (g u)); have a4 := abs_le.1 (bv (g v)); have a6 := abs_le.1 (bv (g w))
  have a7 := abs_le.1 (bw (g u)); have a8 := abs_le.1 (bw (g v)); have a9 := abs_le.1 (bw (g w))
  have d1 := hd w
  simp only [p2, p3, p4, p5, hw, hc, p6, p7] at e0 e1 e2 e3 e4 e5 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have k1 : TT A C (g * swap v w) < 0 := by omega
  have k2 : tw (g w) = dg A w - 1 := by omega
  have k3 : dg A w = D := by omega
  refine ⟨⟨hv, by omega, by rw [swap_comm]; exact k1⟩, by rw [hC.symm]; exact p7, k3, fun y hy => ?_⟩
  by_cases hyu : y = u
  · subst hyu; rw [hC.symm]; exact p6
  have hyv : y ≠ v := by rintro rfl; rw [hA.symm] at hy; omega
  have hyw : y ≠ w := by rintro rfl; simp [hA.diag] at hy
  refine ext_pos hA hC g huv hu.symm hv.symm w (g w) ?_ y hyu hyv hyw hy
  rw [← et, k2, hA.symm w u, hw, hA.symm w v, p5, hA.diag]; ring

/-- the other vertices are monochromatic -/
lemma farE {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D) (hD : 1 ≤ D)
    (hbig : ∀ g, 4 * D ≤ |TT A C g|) {g : Perm V} {u v : V} (h : Crit A C g u v)
    {w : V} (hu : w ≠ u) (hv : w ≠ v) (hw : A u w = 0) (hw' : A v w = 0) :
    dg A w = D ∧ ((∀ y, A w y = 1 → C (g w) (g y) = 1) ∨
      ((∀ y, A w y = 1 → C (g w) (g y) = -1) ∧
        (0 < TT A C (g * swap u v * swap u w) ∨ 0 < TT A C (g * swap u v * swap v w)))) := by
  obtain ⟨p1, p2, p3, p4, -⟩ := pairE hA hC hd hD hbig h hu hv
  obtain ⟨huv, h1, h2⟩ := h
  obtain ⟨K, tu, tv, tw, bu, bv, bw, -, -, et, e0, e1, e2, e3, e4, e5⟩ := six hA hC g huv hu.symm hv.symm
  have H1 := hbig (g * swap u v)
  rw [abs_of_neg h2] at H1
  have H2 := le_abs.1 (hbig (g * swap v w))
  have H3 := le_abs.1 (hbig (g * swap u w))
  have H4 := le_abs.1 (hbig (g * swap u v * swap u w))
  have H5 := le_abs.1 (hbig (g * swap u v * swap v w))
  have a1 := abs_le.1 (bu (g u)); have a2 := abs_le.1 (bu (g v)); have a5 := abs_le.1 (bu (g w))
  have a3 := abs_le.1 (bv (g u)); have a4 := abs_le.1 (bv (g v)); have a6 := abs_le.1 (bv (g w))
  have a7 := abs_le.1 (bw (g u)); have a8 := abs_le.1 (bw (g v)); have a9 := abs_le.1 (bw (g w))
  have d1 := hd w
  simp only [p2, p3, p4, hw, hw'] at e0 e1 e2 e3 e4 e5 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have hne : ∀ y, A w y = 1 → y ≠ u ∧ y ≠ v ∧ y ≠ w := fun y hy =>
    ⟨by rintro rfl; rw [hA.symm] at hy; omega, by rintro rfl; rw [hA.symm] at hy; omega,
      by rintro rfl; simp [hA.diag] at hy⟩
  have k : (tw (g w) = D ∨ tw (g w) = -D) ∧ dg A w = D := by omega
  obtain ⟨k | k, k'⟩ := k
  · refine ⟨k', Or.inl fun y hy => ?_⟩
    obtain ⟨n1, n2, n3⟩ := hne y hy
    refine ext_pos hA hC g huv hu.symm hv.symm w (g w) ?_ y n1 n2 n3 hy
    rw [← et, k, hA.symm w u, hw, hA.symm w v, hw', hA.diag]; omega
  · refine ⟨k', Or.inr ⟨fun y hy => ?_, by omega⟩⟩
    obtain ⟨n1, n2, n3⟩ := hne y hy
    refine ext_neg hA hC g huv hu.symm hv.symm w (g w) ?_ y n1 n2 n3 hy
    rw [← et, k, hA.symm w u, hw, hA.symm w v, hw', hA.diag]; omega

lemma exists_nbr {A : V → V → ℤ} (hA : Adj A) {u : V} (h : 1 ≤ dg A u) : ∃ y, A u y = 1 := by
  by_contra hcon
  push Not at hcon
  have : dg A u = 0 := sum_eq_zero fun y _ => (hA.zo u y).resolve_right (hcon y)
  omega

lemma exists_nbr2 {A : V → V → ℤ} (hA : Adj A) {u : V} (h : 2 ≤ dg A u) (w : V) :
    ∃ y, y ≠ w ∧ A u y = 1 := by
  by_contra hcon
  push Not at hcon
  have : dg A u = A u w := sum_eq_single w (fun y _ hy => (hA.zo u y).resolve_right (hcon y hy)) (by simp)
  rcases hA.zo u w with h | h <;> omega

/-- no blue vertex when `D ≥ 2`; one of the two symmetric halves -/
lemma noBlue_aux {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D) (hD : 2 ≤ D)
    (hbig : ∀ g, 4 * D ≤ |TT A C g|) {g : Perm V} {u v : V} (h : Crit A C g u v)
    (hc : C (g u) (g v) = -1)
    {w : V} (hu : w ≠ u) (hv : w ≠ v) (hw : A u w = 0) (hw' : A v w = 0)
    (hblue : ∀ y, A w y = 1 → C (g w) (g y) = -1) (hdw : dg A w = D)
    (hpos : 0 < TT A C (g * swap u v * swap u w)) : False := by
  have hD1 : 1 ≤ D := by omega
  have hc' : C (g v) (g u) = -1 := by rw [hC.symm]; exact hc
  have hbig' : ∀ g, 4 * D ≤ |TT A (fun i j => - C i j) g| := fun g => by rw [TT_neg, abs_neg]; exact hbig g
  obtain ⟨p1, p2, p3, p4, -⟩ := pairE hA hC hd hD1 hbig h hu hv
  have huv := h.1
  have h2 := h.2.2
  rcases hC.pm (g v) (g w) (g.injective.ne hv.symm) with hb | hb
  · obtain ⟨t, ht⟩ := exists_nbr hA (u := u) (by omega)
    have htv : t ≠ v := by rintro rfl; omega
    have htu : t ≠ u := by rintro rfl; simp [hA.diag] at ht
    have htw : t ≠ w := by rintro rfl; omega
    obtain ⟨-, -, q3, q4⟩ := nbrE hA hC hd hD1 hbig h hc htv ht
    obtain ⟨y, hyu, hy⟩ := exists_nbr2 hA (u := t) (by omega) u
    have hAv : A v t = 0 := ((pairE hA hC hd hD1 hbig h htu htv).2.2.2.2.1 ht).1
    have hyv : y ≠ v := by rintro rfl; rw [hA.symm] at hy; omega
    have hcr : Crit A (fun i j => - C i j) (g * swap u v) u w :=
      ⟨hu.symm, by rw [TT_neg]; linarith, by rw [TT_neg]; linarith⟩
    have := (nbrE hA hC.neg hd hD1 hbig' hcr (by
      simp [swap_apply_of_ne_of_ne hu hv, hb]) htw ht).2.2.2 y hy
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne htu htv, swap_apply_of_ne_of_ne hyu hyv] at this
    have := q4 y hy
    omega
  · obtain ⟨m, hm⟩ := exists_nbr hA (u := w) (by omega)
    have hbl := hblue m hm
    have hmu : m ≠ u := by rintro rfl; rw [hA.symm] at hm; omega
    have hmv : m ≠ v := by rintro rfl; rw [hA.symm] at hm; omega
    have hmw : m ≠ w := by rintro rfl; simp [hA.diag] at hm
    have hmu' : A u m = 0 := by
      refine (hA.zo u m).resolve_right fun hh => ?_
      have := (nbrE hA hC hd hD1 hbig h hc hmv hh).2.2.2 w (by rw [hA.symm]; exact hm)
      rw [hC.symm] at this; omega
    have hmv' : A v m = 0 := by
      refine (hA.zo v m).resolve_right fun hh => ?_
      have := (nbrE hA hC hd hD1 hbig h.symm hc' hmu hh).2.2.2 w (by rw [hA.symm]; exact hm)
      rw [hC.symm] at this; omega
    obtain ⟨m1, m2⟩ := farE hA hC hd hD1 hbig h hmu hmv hmu' hmv'
    obtain ⟨y, hyw, hy⟩ := exists_nbr2 hA (u := m) (by omega) w
    have hyu : y ≠ u := by rintro rfl; rw [hA.symm] at hy; omega
    have hyv : y ≠ v := by rintro rfl; rw [hA.symm] at hy; omega
    have hcr : Crit A C (g * swap u v * swap u w) w u :=
      ⟨hu, hpos, by rw [swap_comm w u, mul_assoc _ (swap u w), swap_mul_self, mul_one]; exact h2⟩
    have := (nbrE hA hC hd hD1 hbig hcr (by
      simp [swap_apply_of_ne_of_ne hu hv, swap_apply_of_ne_of_ne huv.symm hv.symm]
      simpa [swap_apply_of_ne_of_ne hu hv] using hb) hmu hm).2.2.2 y hy
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hmu hmw, swap_apply_of_ne_of_ne hyu hyw,
      swap_apply_of_ne_of_ne hmu hmv, swap_apply_of_ne_of_ne hyu hyv] at this
    have hw1 : A m w = 1 := by rw [hA.symm]; exact hm
    rw [hC.symm] at hbl
    rcases m2 with m2 | ⟨m2, -⟩
    · have := m2 w hw1; omega
    · have := m2 y hy; omega

/-- a critical pair with colour `-1` -/
lemma wlog_neg {A C : V → V → ℤ} (hC : Col C) {g : Perm V} {u v : V} (h : Crit A C g u v) :
    ∃ C' : V → V → ℤ, ∃ g' : Perm V, (C' = C ∨ C' = fun i j => - C i j) ∧ Crit A C' g' u v ∧
      C' (g' u) (g' v) = -1 := by
  rcases hC.pm (g u) (g v) (g.injective.ne h.1) with hb | hb
  · exact ⟨_, _, Or.inr rfl, h.flip, by simp [hC.symm (g v) (g u), hb]⟩
  · exact ⟨_, _, Or.inl rfl, h, hb⟩

lemma exactBig {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D) (hD : 2 ≤ D)
    (hn : 3 ≤ Fintype.card V)
    (hbig : ∀ g, 4 * D ≤ |TT A C g|) {g : Perm V} {u v : V} (h : Crit A C g u v)
    (hc : C (g u) (g v) = -1) : False := by
  have hD1 : 1 ≤ D := by omega
  have hc' : C (g v) (g u) = -1 := by rw [hC.symm]; exact hc
  have huv := h.1
  obtain ⟨w0, hw0⟩ : ∃ w, w ∉ ({u, v} : Finset V) := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (fun x _ => hcon x : (univ : Finset V) ⊆ {u, v})
    rw [card_univ] at this
    have := card_le_two (a := u) (b := v)
    omega
  simp only [mem_insert, mem_singleton, not_or] at hw0
  obtain ⟨p1, p2, p3, p4, -⟩ := pairE hA hC hd hD1 hbig h hw0.1 hw0.2
  have key : ∀ w, dg A w = D ∧ ∀ y, A w y = 1 → C (g w) (g y) = 1 := by
    intro w
    by_cases hu : w = u
    · subst hu
      refine ⟨p3, fun y hy => ?_⟩
      have hyv : y ≠ v := by rintro rfl; omega
      have hyu : y ≠ w := by rintro rfl; simp [hA.diag] at hy
      exact ((pairE hA hC hd hD1 hbig h hyu hyv).2.2.2.2.1 hy).2.1
    by_cases hv : w = v
    · subst hv
      refine ⟨p4, fun y hy => ?_⟩
      have hyu : y ≠ u := by rintro rfl; rw [hA.symm] at hy; omega
      have hyv : y ≠ w := by rintro rfl; simp [hA.diag] at hy
      exact ((pairE hA hC hd hD1 hbig h hyu hyv).2.2.2.2.2 hy).2.1
    rcases hA.zo u w with h1 | h1
    · rcases hA.zo v w with h2 | h2
      · obtain ⟨q1, q2 | ⟨q2, q3 | q3⟩⟩ := farE hA hC hd hD1 hbig h hu hv h1 h2
        · exact ⟨q1, q2⟩
        · exact (noBlue_aux hA hC hd hD hbig h hc hu hv h1 h2 q2 q1 q3).elim
        · exact (noBlue_aux hA hC hd hD hbig h.symm hc' hv hu h2 h1 q2 q1 (by rwa [swap_comm v u])).elim
      · exact (nbrE hA hC hd hD1 hbig h.symm hc' hu h2).2.2
    · exact (nbrE hA hC hd hD1 hbig h hc hv h1).2.2
  have hT : TT A C g = Fintype.card V * D := by
    have : TT A C g = ∑ i : V, D := by
      refine sum_congr rfl fun i _ => ?_
      rw [← (key i).1, dg]
      refine sum_congr rfl fun j _ => ?_
      rcases hA.zo i j with h | h
      · simp [h]
      · simp [h, (key i).2 j h]
    simpa using this
  have hn4 : (Fintype.card V : ℤ) = 4 := by
    rw [p1] at hT
    have : ((Fintype.card V : ℤ) - 4) * D = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> omega
  have h5 : dg A u + dg A v ≤ ∑ y : V, if y = u ∨ y = v then (0:ℤ) else 1 := by
    rw [dg, dg, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases hy1 : y = u
    · subst hy1; simp [hA.diag, hA.symm v y, p2]
    by_cases hy2 : y = v
    · subst hy2; simp [hA.diag, p2]
    simp only [hy1, hy2, or_self, if_false]
    have := (pairE hA hC hd hD1 hbig h hy1 hy2).2.2.2.2
    rcases hA.zo u y with h | h <;> rcases hA.zo v y with h' | h' <;> omega
  have h6 : (∑ y : V, if y = u ∨ y = v then (0:ℤ) else 1) = Fintype.card V - 2 := by
    have : ∀ y : V, (if y = u ∨ y = v then (0:ℤ) else 1)
        = 1 - (if y = u then 1 else 0) - (if y = v then 1 else 0) := by
      intro y
      by_cases hy1 : y = u
      · subst hy1; simp [huv]
      · by_cases hy2 : y = v <;> simp [hy1, hy2, huv.symm]
    simp only [this, sum_sub_distrib]
    simp; ring
  omega

/-! ### Degree one: perfect matchings, seen as involutions of the host vertices -/

def MM (C : V → V → ℤ) (μ : V → V) : ℤ := ∑ p, C p (μ p)

/-- a class of matchings closed under re-matching two edges, all with `|MM| ≥ 4` -/
structure Sys (C : V → V → ℤ) (P : (V → V) → Prop) : Prop where
  col : Col C
  inv : ∀ μ, P μ → ∀ z, μ (μ z) = z
  ne : ∀ μ, P μ → ∀ z, μ z ≠ z
  big : ∀ μ, P μ → 4 ≤ |MM C μ|
  re : ∀ μ, P μ → ∀ p q, p ≠ q → μ p ≠ q → ∃ μ', P μ' ∧ μ' p = q ∧ μ' q = p ∧ μ' (μ p) = μ q ∧
    μ' (μ q) = μ p ∧ (∀ z, z ≠ p → z ≠ q → z ≠ μ p → z ≠ μ q → μ' z = μ z) ∧
    MM C μ' = MM C μ + 2 * (C p q + C (μ p) (μ q) - C p (μ p) - C q (μ q))

lemma MM_re {C : V → V → ℤ} (hC : Col C) {μ μ' : V → V} (hi : ∀ z, μ (μ z) = z) (hne : ∀ z, μ z ≠ z)
    {p q : V} (hpq : p ≠ q) (hpq' : μ p ≠ q)
    (h1 : μ' p = q) (h2 : μ' q = p) (h3 : μ' (μ p) = μ q) (h4 : μ' (μ q) = μ p)
    (h5 : ∀ z, z ≠ p → z ≠ q → z ≠ μ p → z ≠ μ q → μ' z = μ z) :
    MM C μ' = MM C μ + 2 * (C p q + C (μ p) (μ q) - C p (μ p) - C q (μ q)) := by
  have e : MM C μ' - MM C μ = ∑ z ∈ {p, q, μ p, μ q}, (C z (μ' z) - C z (μ z)) := by
    rw [MM, MM, ← sum_sub_distrib]
    symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    simp only [mem_insert, mem_singleton, not_or] at hz
    rw [h5 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2, sub_self]
  have hq : p ≠ μ q := fun h => hpq' (by rw [h, hi])
  have hpq2 : μ p ≠ μ q := fun h => hpq (by rw [← hi p, h, hi])
  rw [sum_insert (by simp [hpq, (hne p).symm, hq]), sum_insert (by simp [hpq'.symm, (hne q).symm]),
    sum_insert (by simp [hpq2]), sum_singleton, h1, h2, h3, h4, hi, hi, hC.symm q p, hC.symm (μ q) (μ p),
    hC.symm (μ p) p, hC.symm (μ q) q] at e
  linarith

section
variable {C : V → V → ℤ} {P : (V → V) → Prop}

lemma Sys.inj (S : Sys C P) {μ : V → V} (h : P μ) {x y : V} (hxy : μ x = μ y) : x = y := by
  rw [← S.inv μ h x, hxy, S.inv μ h]

lemma Sys.f1 (S : Sys C P) {μ : V → V} (h : P μ) {z i : V} (h1 : z ≠ i) (h2 : μ z ≠ i) :
    4 ≤ |MM C μ + 2 * (C z i + C (μ z) (μ i) - C z (μ z) - C i (μ i))| := by
  obtain ⟨μ', hP, -, -, -, -, -, hM⟩ := S.re μ h z i h1 h2
  rw [← hM]; exact S.big _ hP

/-- three edges `i`, `j`, `z` become `i j`, `z i*`, `z* j*` -/
lemma Sys.f3 (S : Sys C P) {μ : V → V} (h : P μ) {z i j : V} (h1 : z ≠ i) (h2 : μ z ≠ i)
    (h3 : z ≠ j) (h4 : μ z ≠ j) (h5 : i ≠ j) (h6 : μ i ≠ j) :
    4 ≤ |MM C μ + 2 * (C i j + C z (μ i) + C (μ z) (μ j) - C z (μ z) - C i (μ i) - C j (μ j))| := by
  have hi := S.inv μ h
  obtain ⟨μ', hP, e1, e2, e3, e4, e5, hM⟩ := S.re μ h i j h5 h6
  have k1 : z ≠ μ i := fun h => h2 (by rw [h, hi])
  have k2 : z ≠ μ j := fun h => h4 (by rw [h, hi])
  have k3 : μ z ≠ μ i := fun hh => h1 (S.inj h hh)
  have k4 : μ z ≠ μ j := fun hh => h3 (S.inj h hh)
  have ez := e5 z h1 h3 k1 k2
  have := S.f1 hP (z := z) (i := μ i) k1 (by rw [ez]; exact k3)
  rw [ez, e3, hM] at this
  have hs := S.col.symm (μ i) (μ j)
  convert this using 2
  rw [hs]; ring

/-- `z i`, `z* i*`, `w j`, `w* j*` -/
lemma Sys.f2 (S : Sys C P) {μ : V → V} (h : P μ) {z i w j : V} (h1 : z ≠ i) (h2 : μ z ≠ i)
    (h3 : w ≠ j) (h4 : μ w ≠ j) (a1 : w ≠ z) (a2 : w ≠ μ z) (a3 : w ≠ i) (a4 : w ≠ μ i)
    (b1 : j ≠ z) (b2 : j ≠ μ z) (b3 : j ≠ i) (b4 : j ≠ μ i) :
    4 ≤ |MM C μ + 2 * (C z i + C (μ z) (μ i) + C w j + C (μ w) (μ j)
      - C z (μ z) - C i (μ i) - C w (μ w) - C j (μ j))| := by
  obtain ⟨μ', hP, e1, e2, e3, e4, e5, hM⟩ := S.re μ h z i h1 h2
  have ew := e5 w a1 a3 a2 a4
  have ej := e5 j b1 b3 b2 b4
  have := S.f1 hP (z := w) (i := j) h3 (by rw [ew]; exact h4)
  rw [ew, ej, hM] at this
  convert this using 2
  ring

/-- `z i`, `z* j`, `w i*`, `w* j*` -/
lemma Sys.f4 (S : Sys C P) {μ : V → V} (h : P μ) {z i w j : V} (h1 : z ≠ i) (h2 : μ z ≠ i)
    (h3 : w ≠ j) (h4 : μ w ≠ j) (a1 : w ≠ z) (a2 : w ≠ μ z) (a3 : w ≠ i) (a4 : w ≠ μ i)
    (b1 : j ≠ z) (b2 : j ≠ μ z) (b3 : j ≠ i) (b4 : j ≠ μ i) :
    4 ≤ |MM C μ + 2 * (C z i + C (μ z) j + C w (μ i) + C (μ w) (μ j)
      - C z (μ z) - C i (μ i) - C w (μ w) - C j (μ j))| := by
  have hi := S.inv μ h
  obtain ⟨μ', hP, e1, e2, e3, e4, e5, hM⟩ := S.re μ h z i h1 h2
  have ew := e5 w a1 a3 a2 a4
  have ej := e5 j b1 b3 b2 b4
  -- now the edges are `z i`, `z* i*`, `w w*`, `j j*`
  have c1 : w ≠ μ j := fun h => h4 (by rw [h, hi])
  have c2 : i ≠ μ w := fun hh => a4 (by rw [hh, hi])
  have := S.f3 hP (z := w) (i := μ z) (j := j) a2 (by rw [ew]; exact fun hh => a1 (S.inj h hh))
    h3 (by rw [ew]; exact h4) b2.symm (by rw [e3]; exact b4.symm)
  rw [ew, ej, e3, hM] at this
  convert this using 2
  ring

/-- the good configuration -/
structure Good (C : V → V → ℤ) (P : (V → V) → Prop) (μ : V → V) (a b : V) : Prop where
  p : P μ
  val : MM C μ = 4
  ne1 : a ≠ b
  ne2 : μ a ≠ b
  ra : C a (μ a) = 1
  rb : C b (μ b) = 1
  b1 : C a b = -1
  b2 : C a (μ b) = -1
  b3 : C (μ a) b = -1
  b4 : C (μ a) (μ b) = -1

lemma Good.star (S : Sys C P) {μ : V → V} {a b : V} (h : Good C P μ a b) : Good C P μ (μ a) b := by
  have hi := S.inv μ h.p
  exact ⟨h.p, h.val, h.ne2, by rw [hi]; exact h.ne1, by rw [hi, S.col.symm]; exact h.ra, h.rb, h.b3, h.b4,
    by rw [hi]; exact h.b1, by rw [hi]; exact h.b2⟩

lemma Good.symm (S : Sys C P) {μ : V → V} {a b : V} (h : Good C P μ a b) : Good C P μ b a := by
  have hi := S.inv μ h.p
  have hs := S.col.symm
  exact ⟨h.p, h.val, h.ne1.symm, fun hh => h.ne2 (by rw [← hh, hi]), h.rb, h.ra, by rw [hs]; exact h.b1,
    by rw [hs]; exact h.b3, by rw [hs]; exact h.b2, by rw [hs]; exact h.b4⟩

def Out (μ : V → V) (a b z : V) : Prop := z ≠ a ∧ z ≠ μ a ∧ z ≠ b ∧ z ≠ μ b

lemma Out.star (S : Sys C P) {μ : V → V} {a b z : V} (hp : P μ) (h : Out μ a b z) : Out μ (μ a) b z :=
  ⟨h.2.1, by rw [S.inv μ hp]; exact h.1, h.2.2⟩

lemma Out.symm {μ : V → V} {a b z : V} (h : Out μ a b z) : Out μ b a z :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

lemma Out.mu (S : Sys C P) {μ : V → V} {a b z : V} (hp : P μ) (h : Out μ a b z) : Out μ a b (μ z) := by
  have hi := S.inv μ hp
  exact ⟨fun hh => h.2.1 (by rw [← hh, hi]), fun hh => h.1 (S.inj hp hh),
    fun hh => h.2.2.2 (by rw [← hh, hi]), fun hh => h.2.2.1 (S.inj hp hh)⟩

lemma Good.rest (S : Sys C P) {μ : V → V} {a b : V} (h : Good C P μ a b) :
    ∑ z ∈ univ \ {a, μ a, b, μ b}, C z (μ z) = 0 := by
  have hi := S.inv μ h.p
  have hn := S.ne μ h.p
  have hs := S.col.symm
  have := h.val
  rw [MM, ← sum_sdiff (subset_univ {a, μ a, b, μ b})] at this
  have h2 := h.ne2
  have h3 : a ≠ μ b := fun hh => h2 (by rw [hh, hi])
  have h4 : μ a ≠ μ b := fun hh => h.ne1 (S.inj h.p hh)
  rw [sum_insert (by simp [h.ne1, (hn a).symm, h3]), sum_insert (by simp [h2, h4]),
    sum_insert (by simp [(hn b).symm]), sum_singleton, hi, hi, hs (μ a) a, hs (μ b) b, h.ra, h.rb] at this
  linarith

lemma Good.other (S : Sys C P) {μ : V → V} {a b z : V} (h : Good C P μ a b) (hz : Out μ a b z) :
    ∃ w, Out μ a b w ∧ C w (μ w) = - C z (μ z) := by
  have hpm := fun z => S.col.pm z (μ z) (S.ne μ h.p z).symm
  by_contra hcon
  push Not at hcon
  have : ∀ w ∈ univ \ {a, μ a, b, μ b}, C w (μ w) = C z (μ z) := by
    intro w hw
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hw
    have := hcon w hw
    rcases hpm w with h | h <;> rcases hpm z with h' | h' <;> omega
  have h0 := h.rest S
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul] at h0
  have hc : (univ \ {a, μ a, b, μ b} : Finset V).card ≠ 0 :=
    card_ne_zero_of_mem (a := z) (by simpa [Out] using hz)
  rcases mul_eq_zero.1 h0 with h | h
  · exact hc (by exact_mod_cast h)
  · rcases hpm z with h' | h' <;> omega

lemma Good.blue0 (S : Sys C P) {μ : V → V} {a b z : V} (h : Good C P μ a b) (hz : Out μ a b z)
    (hc : C z (μ z) = -1) : C z (μ a) = C (μ z) (μ b) := by
  have hm := hz.mu S h.p
  have := S.f3 h.p (z := z) (i := a) (j := b) hz.1 hm.1 hz.2.2.1 hm.2.2.1 h.ne1 h.ne2
  rw [h.val, h.b1, hc, h.ra, h.rb] at this
  have h1 := S.col.pm z (μ a) hz.2.1
  have h2 := S.col.pm (μ z) (μ b) hm.2.2.2
  rw [le_abs] at this
  omega

lemma Good.blue1 (S : Sys C P) {μ : V → V} {a b z : V} (h : Good C P μ a b) (hz : Out μ a b z)
    (hc : C z (μ z) = -1) : C z a = C z (μ a) ∧ C z b = C z (μ b) ∧ C (μ z) b = C z a ∧ C (μ z) (μ b) = C z a ∧
      C (μ z) a = C z b ∧ C (μ z) (μ a) = C z b ∧ (C z a = 1 ∨ C z b = 1) := by
  have hi := S.inv μ h.p
  have hm := hz.mu S h.p
  have hc' : C (μ z) (μ (μ z)) = -1 := by rw [hi, S.col.symm]; exact hc
  have e1 := h.blue0 S hz hc
  have e2 := (h.star S).blue0 S (hz.star S h.p) hc
  have e3 := (((h.symm S).star S).symm S).blue0 S (hz.symm.star S h.p).symm hc
  have e4 := ((((h.symm S).star S).symm S).star S).blue0 S ((hz.symm.star S h.p).symm.star S h.p) hc
  have e1' := h.blue0 S hm hc'
  have e2' := (h.star S).blue0 S (hm.star S h.p) hc'
  have e3' := (((h.symm S).star S).symm S).blue0 S (hm.symm.star S h.p).symm hc'
  have e4' := ((((h.symm S).star S).symm S).star S).blue0 S ((hm.symm.star S h.p).symm.star S h.p) hc'
  simp only [hi] at e1 e2 e3 e4 e1' e2' e3' e4'
  have := S.f1 h.p (z := z) (i := a) hz.1 hm.1
  rw [h.val, hc, h.ra, le_abs] at this
  have h1 := S.col.pm z a hz.1
  have h2 := S.col.pm z b hz.2.2.1
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma Good.red1 (S : Sys C P) {μ : V → V} {a b w : V} (h : Good C P μ a b) (hw : Out μ a b w)
    (hc : C w (μ w) = 1) : C w a = C (μ w) (μ a) := by
  have hm := hw.mu S h.p
  have := S.f1 h.p (z := w) (i := a) hw.1 hm.1
  rw [h.val, hc, h.ra, le_abs] at this
  have h1 := S.col.pm w a hw.1
  have h2 := S.col.pm (μ w) (μ a) hm.2.1
  omega

lemma Good.red3 (S : Sys C P) {μ : V → V} {a b w : V} (h : Good C P μ a b) (hw : Out μ a b w)
    (hc : C w (μ w) = 1) : C w (μ a) = -1 ∨ C (μ w) (μ b) = -1 := by
  have hm := hw.mu S h.p
  have := S.f3 h.p (z := w) (i := a) (j := b) hw.1 hm.1 hw.2.2.1 hm.2.2.1 h.ne1 h.ne2
  rw [h.val, h.b1, hc, h.ra, h.rb, le_abs] at this
  have h1 := S.col.pm w (μ a) hw.2.1
  have h2 := S.col.pm (μ w) (μ b) hm.2.2.2
  omega

lemma ne_of_colour (S : Sys C P) {μ : V → V} (hp : P μ) {z w : V} (hz : C z (μ z) = -1) (hw : C w (μ w) = 1) :
    w ≠ z ∧ w ≠ μ z := by
  constructor
  · rintro rfl; omega
  · rintro rfl; rw [S.inv μ hp, S.col.symm] at hw; omega

/-- if `z` is blue then its two colours are opposite -/
lemma Good.blue2 (S : Sys C P) {μ : V → V} {a b z : V} (h : Good C P μ a b) (hz : Out μ a b z)
    (hc : C z (μ z) = -1) : C z b = - C z a := by
  have hm := hz.mu S h.p
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.blue1 S hz hc
  obtain ⟨w, hw, hwc⟩ := h.other S hz
  rw [hc, neg_neg] at hwc
  have hwm := hw.mu S h.p
  obtain ⟨n1, n2⟩ := ne_of_colour S h.p hc hwc
  have h1 := S.col.pm z a hz.1
  have h2 := S.col.pm z b hz.2.2.1
  by_contra hcon
  have hx : C z a = 1 := by omega
  have hy : C z b = 1 := by omega
  -- all edges from `w` to `a`-side and `b`-side red
  have key : ∀ {a b : V}, Good C P μ a b → Out μ a b z → Out μ a b w → C z a = 1 → C (μ z) (μ a) = 1 →
      C w b = 1 := by
    intro a b h hz hw e1 e2
    have hm := hz.mu S h.p
    have hwm := hw.mu S h.p
    have k1 := (h.symm S).red1 S hw.symm hwc
    have := S.f2 h.p (z := z) (i := a) (w := w) (j := b) hz.1 hm.1 hw.2.2.1 hwm.2.2.1 n1 n2 hw.1 hw.2.1
      hz.2.2.1.symm hm.2.2.1.symm h.ne1.symm h.ne2.symm
    rw [h.val, hc, h.ra, h.rb, hwc, e1, e2, ← k1, le_abs] at this
    have h2 := S.col.pm w b hw.2.2.1
    omega
  have q1 := key h hz hw hx (by omega)
  have q2 := key (((h.symm S).star S).symm S) (hz.symm.star S h.p).symm (hw.symm.star S h.p).symm hx (by omega)
  have q3 := key ((h.symm S).star S) (hz.symm.star S h.p) (hw.symm.star S h.p) (by omega)
    (by rw [S.inv μ h.p]; omega)
  have q4 := key ((h.star S).symm S) (hz.star S h.p).symm (hw.star S h.p).symm (by omega) (by omega)
  have q5 := h.red3 S hw hwc
  have q6 := ((h.symm S).star S).red1 S (hw.symm.star S h.p) hwc
  have q7 := (h.symm S).red1 S hw.symm hwc
  omega

lemma Good.red4 (S : Sys C P) {μ : V → V} {a b z w : V} (h : Good C P μ a b) (hz : Out μ a b z)
    (hw : Out μ a b w) (hc : C z (μ z) = -1) (hwc : C w (μ w) = 1) (e1 : C z a = 1) (e2 : C (μ z) b = 1) :
    C w (μ a) = 1 ∨ C (μ w) (μ b) = 1 := by
  have hm := hz.mu S h.p
  have hwm := hw.mu S h.p
  obtain ⟨n1, n2⟩ := ne_of_colour S h.p hc hwc
  have := S.f4 h.p (z := z) (i := a) (w := w) (j := b) hz.1 hm.1 hw.2.2.1 hwm.2.2.1 n1 n2 hw.1 hw.2.1
    hz.2.2.1.symm hm.2.2.1.symm h.ne1.symm h.ne2.symm
  rw [h.val, hc, h.ra, h.rb, hwc, e1, e2, le_abs] at this
  have h1 := S.col.pm w (μ a) hw.2.1
  have h2 := S.col.pm (μ w) (μ b) hwm.2.2.2
  omega

lemma Good.B1 (S : Sys C P) {μ : V → V} {a b z : V} (h : Good C P μ a b) (hz : Out μ a b z) :
    C z (μ a) = C z a ∧ C z b = - C z a ∧ C z (μ b) = - C z a ∧ C z (μ z) = C z a * C (μ z) a := by
  have hi := S.inv μ h.p
  have hm := hz.mu S h.p
  rcases S.col.pm z (μ z) (S.ne μ h.p z).symm with hc | hc
  · -- red
    obtain ⟨x, hx, hxc⟩ := h.other S hz
    rw [hc] at hxc
    -- choose the end of the blue edge which is red to `a`
    obtain ⟨y, hy, hyc, y1, y2⟩ : ∃ y, Out μ a b y ∧ C y (μ y) = -1 ∧ C y a = 1 ∧ C y b = -1 := by
      have e := h.blue2 S hx hxc
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.blue1 S hx hxc
      rcases S.col.pm x a hx.1 with q | q
      · exact ⟨x, hx, hxc, q, by omega⟩
      · exact ⟨μ x, hx.mu S h.p, by rw [hi, S.col.symm]; exact hxc, by omega, by omega⟩
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.blue1 S hy hyc
    -- the four good variants
    have gg : ∀ {a b : V}, Good C P μ a b → Out μ a b z → Out μ a b y → C y a = 1 → C (μ y) b = 1 →
        C (μ z) (μ b) = - C z (μ a) := by
      intro a b h hz hy e1 e2
      have k1 := h.red4 S hy hz hyc hc e1 e2
      have k2 := h.red3 S hz hc
      have hm := hz.mu S h.p
      have h1 := S.col.pm z (μ a) hz.2.1
      have h2 := S.col.pm (μ z) (μ b) hm.2.2.2
      omega
    have g1 := gg h hz hy y1 (by omega)
    have g2 := gg (h.star S) (hz.star S h.p) (hy.star S h.p) (by omega) (by omega)
    have g3 := gg (((h.symm S).star S).symm S) (hz.symm.star S h.p).symm (hy.symm.star S h.p).symm y1 (by omega)
    have r1 := h.red1 S hz hc
    have r2 := (h.star S).red1 S (hz.star S h.p) hc
    have r3 := (h.symm S).red1 S hz.symm hc
    have r4 := ((h.symm S).star S).red1 S (hz.symm.star S h.p) hc
    simp only [hi] at g1 g2 g3 r1 r2 r3 r4
    have h1 := S.col.pm z a hz.1
    refine ⟨by omega, by omega, by omega, ?_⟩
    have : C (μ z) a = C z a := by omega
    rw [hc, this]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.blue1 S hz hc
    have e := h.blue2 S hz hc
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hc, p5, e]
    rcases S.col.pm z a hz.1 with h1 | h1 <;> rw [h1] <;> norm_num
end

section
variable {C : V → V → ℤ} {P : (V → V) → Prop}

lemma Good.blueStep (S : Sys C P) {μ : V → V} {a b z z' : V} (h : Good C P μ a b) (hz : Out μ a b z)
    (hz' : Out μ a b z') (h1 : z' ≠ z) (hc : C z (μ z) = -1) (ha : C z a = 1) :
    C z' z = C z' a := by
  have hs := S.col.symm
  obtain ⟨q1, q2, q3, q4⟩ := h.B1 S hz
  obtain ⟨r1, -, -, -⟩ := h.B1 S (hz.mu S h.p)
  rw [hc, ha, one_mul] at q4
  obtain ⟨μ', hP, e1, e2, e3, e4, e5, hM⟩ := S.re μ h.p a z hz.1.symm hz.2.1.symm
  have eb : μ' b = μ b := e5 b h.ne1.symm hz.2.2.1.symm h.ne2.symm (hz.mu S h.p).2.2.1.symm
  have hg : Good C P μ' a b := by
    refine ⟨hP, ?_, h.ne1, by rw [e1]; exact hz.2.2.1, by rw [e1, hs]; exact ha, by rw [eb]; exact h.rb,
      h.b1, by rw [eb]; exact h.b2, by rw [e1]; omega, by rw [e1, eb]; omega⟩
    rw [hM, h.val, hs a z, ha, h.ra, hc, hs (μ a) (μ z), r1, ← q4]; norm_num
  have := (hg.B1 S (z := z') ⟨hz'.1, by rw [e1]; exact h1, hz'.2.2.1, by rw [eb]; exact hz'.2.2.2⟩).1
  rwa [e1] at this

lemma Good.B2 (S : Sys C P) {μ : V → V} {a b z z' : V} (h : Good C P μ a b) (hz : Out μ a b z)
    (hz' : Out μ a b z') (h1 : z' ≠ z) (h2 : z' ≠ μ z) :
    C z' z = C z a * C z' a := by
  have hs := S.col.symm
  have hi := S.inv μ h.p
  obtain ⟨q1, q2, q3, q4⟩ := h.B1 S hz
  obtain ⟨r1, r2, r3, -⟩ := h.B1 S (hz.mu S h.p)
  obtain ⟨t1, t2, t3, -⟩ := h.B1 S hz'
  rcases S.col.pm z (μ z) (S.ne μ h.p z).symm with hc | hc <;>
    rcases S.col.pm z a hz.1 with ha | ha <;> rw [hc, ha] at q4
  · have hg : Good C P μ b z := ⟨h.p, h.val, hz.2.2.1.symm, hz.2.2.2.symm, h.rb, hc, by rw [hs]; omega,
      by rw [hs]; omega, by rw [hs]; omega, by rw [hs]; omega⟩
    have := (hg.B1 S (z := z') ⟨hz'.2.2.1, hz'.2.2.2, h1, h2⟩).2.1
    rw [this, ha, t2]; ring
  · have hg : Good C P μ a z := ⟨h.p, h.val, hz.1.symm, hz.2.1.symm, h.ra, hc, by rw [hs]; omega,
      by rw [hs]; omega, by rw [hs]; omega, by rw [hs]; omega⟩
    have := (hg.B1 S (z := z') ⟨hz'.1, hz'.2.1, h1, h2⟩).2.1
    rw [this, ha]; ring
  · rw [h.blueStep S hz hz' h1 hc ha, ha, one_mul]
  · rw [(h.symm S).blueStep S hz.symm hz'.symm h1 hc (by omega), t2, ha]; ring

/-- the colouring is a product -/
lemma Good.prod (S : Sys C P) {μ : V → V} {a b : V} (h : Good C P μ a b) (z z' : V) (hzz : z ≠ z') :
    C z z' = (if z = a then 1 else C z a) * (if z' = a then 1 else C z' a) := by
  have hs := S.col.symm
  have hi := S.inv μ h.p
  have hn := S.ne μ h.p
  have sm : ∀ {z z' : V}, z ≠ z' → (C z' z = (if z' = a then 1 else C z' a) * (if z = a then 1 else C z a)) →
     C z z' = (if z = a then 1 else C z a) * (if z' = a then 1 else C z' a) := by
    intro z z' _ hh; rw [hs, hh, mul_comm]
  have ha' : μ a ≠ a := hn a
  -- first index `a`
  have k1 : ∀ z', a ≠ z' → C a z' = (if a = a then 1 else C a a) * (if z' = a then 1 else C z' a) := by
    intro z' hz'
    rw [if_pos rfl, if_neg hz'.symm, one_mul, hs]
  by_cases e1 : z = a
  · subst e1; exact k1 z' hzz
  by_cases e1' : z' = a
  · subst e1'; exact sm hzz (k1 z hzz.symm)
  rw [if_neg e1, if_neg e1']
  have ca : C (μ a) a = 1 := by rw [hs]; exact h.ra
  have cb : C b a = -1 := by rw [hs]; exact h.b1
  have cb' : C (μ b) a = -1 := by rw [hs]; exact h.b2
  -- one index in the four special vertices
  have k2 : ∀ {z z' : V}, z ≠ z' → z ≠ a → z' ≠ a → (z' = μ a ∨ z' = b ∨ z' = μ b) → C z z' = C z a * C z' a := by
    intro z z' hzz e1 e1' hsp
    by_cases o : Out μ a b z
    · obtain ⟨q1, q2, q3, -⟩ := h.B1 S o
      rcases hsp with rfl | rfl | rfl
      · rw [q1, ca, mul_one]
      · rw [q2, cb]; ring
      · rw [q3, cb']; ring
    · have : z = μ a ∨ z = b ∨ z = μ b := by
        unfold Out at o; tauto
      rcases hsp with h1 | h1 | h1 <;> rcases this with h2 | h2 | h2 <;>
        first
        | exact absurd (h2.trans h1.symm) hzz
        | (rw [h1, h2]; simp only [ca, cb, cb', hs b (μ a), hs (μ b) (μ a), hs (μ b) b, h.b3, h.b4, h.rb]; norm_num)
  by_cases o' : z' = μ a ∨ z' = b ∨ z' = μ b
  · exact k2 hzz e1 e1' o'
  by_cases o : z = μ a ∨ z = b ∨ z = μ b
  · rw [hs, k2 hzz.symm e1' e1 o, mul_comm]
  have hz : Out μ a b z := by unfold Out; tauto
  have hz' : Out μ a b z' := by unfold Out; tauto
  by_cases e2 : z' = μ z
  · subst e2; exact (h.B1 S hz).2.2.2
  · rw [hs, h.B2 S hz hz' hzz.symm e2]

lemma Good.false (S : Sys C P) {μ : V → V} {a b : V} (h : Good C P μ a b)
    (hbal : ∑ i, ∑ j, C i j = 0) : False := by
  have hi := S.inv μ h.p
  have hn := S.ne μ h.p
  obtain ⟨s, hs⟩ : ∃ s : V → ℤ, s = fun z => if z = a then 1 else C z a := ⟨_, rfl⟩
  have hprod : ∀ z z', z ≠ z' → C z z' = s z * s z' := by
    intro z z' hz; rw [hs]; exact h.prod S z z' hz
  have hpm : ∀ z, s z = 1 ∨ s z = -1 := by
    intro z
    rw [hs]
    by_cases hz : z = a
    · simp [hz]
    · simpa [hz] using S.col.pm z a hz
  obtain ⟨i, hidef⟩ : ∃ i : V → ℤ, i = fun z => if s z = -1 then 1 else 0 := ⟨_, rfl⟩
  have hsi : ∀ z, s z = 1 - 2 * i z := by
    intro z; rw [hidef]; rcases hpm z with h | h <;> simp [h]
  have hpq : ∑ z, i (μ z) = ∑ z, i z :=
    sum_bijective μ (Function.Involutive.bijective hi) (by simp) (by simp)
  have hsum : ∑ z, s z = Fintype.card V - 2 * ∑ z, i z := by
    simp only [hsi, sum_sub_distrib, ← mul_sum]; simp
  have hsq : (∑ z, s z) * ∑ z, s z = Fintype.card V := by
    rw [sum_mul_sum]
    have : ∀ x : V, ∑ y, s x * s y = 1 + ∑ y, C x y := by
      intro x
      have : ∀ y, s x * s y = (if y = x then 1 else 0) + C x y := by
        intro y
        by_cases hy : y = x
        · subst hy
          rw [S.col.diag, if_pos rfl]
          rcases hpm y with h | h <;> rw [h] <;> norm_num
        · rw [if_neg hy, hprod x y (Ne.symm hy), zero_add]
      simp only [this, sum_add_distrib]
      simp
    simp only [this, sum_add_distrib, hbal]
    simp
  have hM : (4 : ℤ) = Fintype.card V - 4 * ∑ z, i z + 4 * ∑ z, i z * i (μ z) := by
    have h4 := h.val
    have : ∀ z, C z (μ z) = 1 - 2 * i z - 2 * i (μ z) + 4 * (i z * i (μ z)) := by
      intro z; rw [hprod z _ (hn z).symm, hsi, hsi]; ring
    simp only [MM, this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hpq] at h4
    simp at h4
    linarith
  have hq : Even (∑ z, i z * i (μ z)) := by
    have e : ∑ z, i z * i (μ z) = ((univ.filter fun z => s z = -1 ∧ s (μ z) = -1).card : ℤ) := by
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun z _ => ?_
      rw [hidef]
      by_cases h1 : s z = -1 <;> by_cases h2 : s (μ z) = -1 <;> simp [h1, h2]
    rw [e, Int.even_coe_nat, ← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum]
    refine sum_involution (fun z _ => μ z) (fun z _ => by decide) (fun z _ _ => hn z) (fun z hz => ?_) (fun z _ => hi z)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hi]; exact hz.symm
  obtain ⟨r, hr⟩ := hq
  rw [hsum] at hsq
  generalize ∑ z, i z = p at *
  generalize ∑ z, i z * i (μ z) = q at *
  have hnn : (Fintype.card V : ℤ) = 4 + 4 * p - 4 * q := by linarith
  rw [hnn, hr] at hsq
  have h7 : (2 + p - 4 * r) * (2 + p - 4 * r) = 1 + p - 2 * r := by linarith
  have h8 : p * (p - 1) = 2 * (-1 - 8 * r * r - r - 2 * p + 4 * p * r + 8 * r) - 1 := by linarith
  have h9 : Even (p * (p - 1)) := Int.even_mul_pred_self p
  obtain ⟨t, ht⟩ := h9
  omega
end

lemma exactOne {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ 1)
    (hbal : ∑ i, ∑ j, C i j = 0)
    (hbig : ∀ g, 4 * 1 ≤ |TT A C g|) {g : Perm V} {u v : V} (h : Crit A C g u v)
    (hc : C (g u) (g v) = -1) (hdeg : ∀ i, dg A i = 1) : False := by
  have hex : ∀ i, ∃ j, A i j = 1 := fun i => exists_nbr hA (hdeg i).ge
  choose m hm using hex
  have huniq : ∀ i j, A i j = 1 → j = m i := by
    intro i j hj
    by_contra hne
    have := hdeg i
    rw [dg, ← sum_sdiff (subset_univ {j, m i}), sum_pair hne, hj, hm] at this
    have : 0 ≤ ∑ x ∈ univ \ {j, m i}, A i x := sum_nonneg fun x _ => by
      rcases hA.zo i x with h | h <;> omega
    omega
  have hmm : ∀ i, m (m i) = i := fun i => (huniq _ _ (by rw [hA.symm]; exact hm i)).symm
  have hmn : ∀ i, m i ≠ i := fun i hh => by have := hm i; rw [hh, hA.diag] at this; omega
  have hminj : ∀ {i j}, m i = m j → i = j := fun {i j} hh => by rw [← hmm i, hh, hmm]
  have hTT : ∀ g : Perm V, TT A C g = ∑ i, C (g i) (g (m i)) := by
    intro g
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (m i)]
    · rw [hm, one_mul]
    · intro j _ hj
      rw [(hA.zo i j).resolve_right fun hh => hj (huniq i j hh), zero_mul]
    · simp
  have hMM : ∀ (g : Perm V) (μ : V → V), (∀ i, μ (g i) = g (m i)) → MM C μ = TT A C g := by
    intro g μ hμ
    rw [hTT, MM, ← Equiv.sum_comp g]
    exact sum_congr rfl fun i _ => by rw [hμ]
  have S : Sys C (fun μ => ∃ g : Perm V, ∀ i, μ (g i) = g (m i)) := by
    have hinv : ∀ μ : V → V, (∃ g : Perm V, ∀ i, μ (g i) = g (m i)) → ∀ z, μ (μ z) = z := by
      rintro μ ⟨g, hg⟩ z
      obtain ⟨i, rfl⟩ := g.surjective z
      rw [hg, hg, hmm]
    have hne : ∀ μ : V → V, (∃ g : Perm V, ∀ i, μ (g i) = g (m i)) → ∀ z, μ z ≠ z := by
      rintro μ ⟨g, hg⟩ z
      obtain ⟨i, rfl⟩ := g.surjective z
      rw [hg]; exact g.injective.ne (hmn i)
    refine ⟨hC, hinv, hne, ?_, ?_⟩
    · rintro μ ⟨g, hg⟩
      rw [hMM g μ hg]; simpa using hbig g
    · rintro μ ⟨g, hg⟩ p q hpq hpq'
      obtain ⟨i, rfl⟩ := g.surjective p
      obtain ⟨j, rfl⟩ := g.surjective q
      have hij : i ≠ j := fun hh => hpq (by rw [hh])
      have hij' : m i ≠ j := fun hh => hpq' (by rw [hg, hh])
      have hij2 : i ≠ m j := fun hh => hij' (by rw [hh, hmm])
      have w1 : ∀ k, (g * swap (m i) j) (m ((g * swap (m i) j)⁻¹ ((g * swap (m i) j) k)))
          = (g * swap (m i) j) (m k) := fun k => by simp
      have g1 : (g * swap (m i) j) i = g i := by
        simp [swap_apply_of_ne_of_ne (hmn i).symm hij]
      have g2 : (g * swap (m i) j) (m i) = g j := by simp
      have g3 : (g * swap (m i) j) j = g (m i) := by simp
      have g4 : (g * swap (m i) j) (m j) = g (m j) := by
        simp [swap_apply_of_ne_of_ne (fun hh => hij (hminj hh).symm : m j ≠ m i) (hmn j)]
      have r1 := w1 i
      have r2 := w1 (m i)
      have r3 := w1 j
      have r4 := w1 (m j)
      rw [g1, g2] at r1
      rw [g2, hmm, g1] at r2
      rw [g3, g4] at r3
      rw [g4, hmm, g3] at r4
      have r5 : ∀ z, z ≠ g i → z ≠ g j → z ≠ μ (g i) → z ≠ μ (g j) →
          (g * swap (m i) j) (m ((g * swap (m i) j)⁻¹ z)) = μ z := by
        intro z z1 z2 z3 z4
        obtain ⟨k, rfl⟩ := g.surjective z
        rw [hg] at z3 z4
        have k1 : k ≠ i := fun hh => z1 (by rw [hh])
        have k2 : k ≠ j := fun hh => z2 (by rw [hh])
        have k3 : k ≠ m i := fun hh => z3 (by rw [hh])
        have k4 : k ≠ m j := fun hh => z4 (by rw [hh])
        have := w1 k
        rw [show (g * swap (m i) j) k = g k by simp [swap_apply_of_ne_of_ne k3 k2]] at this
        rw [this, hg]
        simp [swap_apply_of_ne_of_ne (fun hh => k1 (hminj hh) : m k ≠ m i)
          (fun hh => k4 (by rw [← hh, hmm]) : m k ≠ j)]
      refine ⟨fun z => (g * swap (m i) j) (m ((g * swap (m i) j)⁻¹ z)), ⟨g * swap (m i) j, w1⟩,
        r1, r2, ?_, ?_, r5, ?_⟩
      · rw [hg, hg]; exact r3
      · rw [hg, hg]; exact r4
      · exact MM_re hC (hinv μ ⟨g, hg⟩) (hne μ ⟨g, hg⟩) hpq hpq' r1 r2 (by rw [hg, hg]; exact r3)
          (by rw [hg, hg]; exact r4) r5
  have huv := h.1
  have hmu : m u ≠ v := by
    intro hh
    by_cases hc3 : ∃ w, w ≠ u ∧ w ≠ v
    · obtain ⟨w, w1, w2⟩ := hc3
      have := (pairE hA hC hd le_rfl hbig h w1 w2).2.1
      rw [← hh, hm] at this; omega
    · push Not at hc3
      have hh2 : m v = u := by rw [← hh, hmm]
      have : ∀ g : Perm V, TT A C g = ∑ i : V, C (g u) (g v) := by
        intro g
        rw [hTT]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i = u
        · rw [hi, hh]
        · rw [hc3 i hi, hh2, hC.symm]
      have h1 := h.2.1
      have h2 := h.2.2
      rw [this] at h1 h2
      simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at h2
      rw [hC.symm] at h2
      omega
  have hmv : m v ≠ u := fun hh => hmu (by rw [← hh, hmm])
  obtain ⟨p1, -, -, -, p5, -⟩ := pairE hA hC hd le_rfl hbig h (hmn u) hmu
  obtain ⟨-, p6, p7⟩ := p5 (hm u)
  obtain ⟨-, -, -, -, -, p8⟩ := pairE hA hC hd le_rfl hbig h hmv (hmn v)
  obtain ⟨-, p8, p9⟩ := p8 (hm v)
  obtain ⟨n1, n2, -⟩ := nbrE hA hC hd le_rfl hbig h hc hmu (hm u)
  obtain ⟨-, n3, -⟩ := nbrE hA hC hd le_rfl hbig n1.symm (by rw [hC.symm]; exact n2)
    (fun hh => huv (hminj hh).symm) (hm v)
  have w1 : ∀ k, (fun z => g (m (g⁻¹ z))) (g k) = g (m k) := fun k => by simp
  have w2 : ∀ k, g (m (g⁻¹ (g k))) = g (m k) := fun k => by simp
  refine Good.false S (μ := fun z => g (m (g⁻¹ z))) (a := g u) (b := g v) ⟨⟨g, w1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hbal
  · rw [hMM g _ w1, p1]; norm_num
  · exact g.injective.ne huv
  · rw [w2]; exact g.injective.ne hmu
  · rw [w2]; exact p6
  · rw [w2]; exact p8
  · exact hc
  · rw [w2]; exact p9
  · rw [w2]; exact n2
  · rw [w2, w2, hC.symm]; exact n3

/-! ### Large degree -/

def Sw (A C : V → V → ℤ) (g : Perm V) (w : V) : ℤ := ∑ y, A w y * C (g w) (g y)

lemma Sw_eq {A C : V → V → ℤ} (hA : Adj A) (g : Perm V) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Sw A C g w = A w u * C (g w) (g u) + A w v * C (g w) (g v)
      + ∑ y ∈ univ \ {u, v, w}, A w y * C (g w) (g y) := by
  rw [Sw, sum_three huv huw hvw, hA.diag]; ring

lemma AC_bd {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) (i j p q : V) :
    -1 ≤ A i j * C p q ∧ A i j * C p q ≤ 1 := by
  have := abs_le.1 (hC.abs_le p q)
  rcases hA.zo i j with h | h <;> rw [h] <;> constructor <;> linarith

lemma largeCrit {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D)
    (hD : 5000 ≤ D) (hbig : ∀ g, 19999 * D < 5000 * |TT A C g|) {g : Perm V} {u v : V}
    (h : Crit A C g u v) {w : V} (hu : w ≠ u) (hv : w ≠ v) :
    15 * D ≤ 16 * |Sw A C g w| ∧ 15 * D ≤ 16 * |Sw A C g u| ∧ 15 * D ≤ 16 * |Sw A C g v| ∧
      19 * D ≤ 10 * Fintype.card V := by
  obtain ⟨huv, h1, h2⟩ := h
  have su := Sw_eq (C := C) hA g hv.symm huv.symm hu
  have sv := Sw_eq (C := C) hA g hu.symm huv hv
  have sw := Sw_eq (C := C) hA g huv hu.symm hv.symm
  rw [show ({v, w, u} : Finset V) = {u, v, w} by ext; simp; tauto] at su
  rw [show ({u, w, v} : Finset V) = {u, v, w} by ext; simp; tauto] at sv
  obtain ⟨K, tu, tv, tw, bu, bv, bw, eu, ev, et, e0, e1, e2, e3, -, e5⟩ := six hA hC g huv hu.symm hv.symm
  rw [← eu] at su
  rw [← ev] at sv
  rw [← et] at sw
  have H0 := hbig g
  rw [abs_of_pos h1] at H0
  have H1 := hbig (g * swap u v)
  rw [abs_of_neg h2] at H1
  have H2 := hbig (g * swap v w)
  have H3 := hbig (g * swap u w)
  have H5 := hbig (g * swap u v * swap v w)
  have bd : ∀ {x y t : ℤ} {i : V}, |t| ≤ dg A i - x - y → 0 ≤ x → 0 ≤ y → -D ≤ t ∧ t ≤ D := by
    intro x y t i h hx hy
    have := abs_le.1 h
    have := hd i
    constructor <;> omega
  have zo : ∀ i j, 0 ≤ A i j := fun i j => by rcases hA.zo i j with h | h <;> omega
  have a1 := bd (bu (g u)) (zo _ _) (zo _ _); have a2 := bd (bu (g v)) (zo _ _) (zo _ _)
  have a3 := bd (bu (g w)) (zo _ _) (zo _ _)
  have b1 := bd (bv (g u)) (zo _ _) (zo _ _); have b2 := bd (bv (g v)) (zo _ _) (zo _ _)
  have b3 := bd (bv (g w)) (zo _ _) (zo _ _)
  have c1 := bd (bw (g u)) (zo _ _) (zo _ _); have c2 := bd (bw (g v)) (zo _ _) (zo _ _)
  have c3 := bd (bw (g w)) (zo _ _) (zo _ _)
  have z := AC_bd hA hC
  have z01 := z u v (g u) (g v); have z02 := z u w (g u) (g w); have z03 := z v w (g v) (g w)
  have z12 := z u w (g v) (g w); have z13 := z v w (g u) (g w)
  have z21 := z u v (g u) (g w); have z22 := z u w (g u) (g v)
  have z31 := z u v (g v) (g w); have z33 := z v w (g u) (g v)
  have y1 := z u v (g u) (g v); have y2 := z u w (g u) (g w)
  have y3 := z v u (g v) (g u); have y4 := z v w (g v) (g w)
  have y5 := z w u (g w) (g u); have y6 := z w v (g w) (g v)
  -- stage 1
  have s1 : 10000 * tu (g u) ≥ 9986 * D := by omega
  have s2 : 10000 * tv (g v) ≥ 9986 * D := by omega
  have s3 : 10000 * tu (g v) ≤ -9986 * D := by omega
  have s4 : 10000 * tv (g u) ≤ -9986 * D := by omega
  have s5 : -14 * D ≤ 10000 * (K + 2 * tw (g w)) ∧ 10000 * (K + 2 * tw (g w)) ≤ 14 * D := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hcon
    have hcon' := abs_lt.1 (show |Sw A C g w| < 19 * D by
      have := abs_nonneg (Sw A C g w); omega)
    rcases abs_cases (Sw A C g w) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] at hcon <;>
    · have p3 : 0 ≤ TT A C (g * swap u w) := by
        by_contra hh
        rw [abs_of_neg (not_le.1 hh)] at H3; omega
      rw [abs_of_nonneg p3] at H3
      have p5 : TT A C (g * swap u v * swap v w) ≤ 0 := by
        by_contra hh
        rw [abs_of_pos (not_le.1 hh)] at H5; omega
      rw [abs_of_nonpos p5] at H5
      rcases abs_cases (TT A C (g * swap v w)) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] at H2 <;> omega
  · have := le_abs_self (Sw A C g u); omega
  · have := le_abs_self (Sw A C g v); omega
  · have r1 : tu (g u) ≤ ∑ p : V, (if C (g u) p = 1 then 1 else 0) := by
      rw [eu, ← Equiv.sum_comp g]
      refine (sum_le_sum fun y _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => ?_)
      · have := (AC_bd hA hC u y (g u) (g y)).2
        by_cases q : C (g u) (g y) = 1
        · simpa [q] using this
        · rw [if_neg q]
          by_cases q2 : g u = g y
          · rw [q2, hC.diag]; simp
          · rcases hC.pm _ _ q2 with q3 | q3
            · exact absurd q3 q
            · rw [q3]; have := zo u y; omega
      · split_ifs <;> norm_num
    have r2 : -tv (g u) ≤ ∑ p : V, (if C (g u) p = -1 then 1 else 0) := by
      rw [ev, ← Equiv.sum_comp g, ← sum_neg_distrib]
      refine (sum_le_sum fun y _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => ?_)
      · have := (AC_bd hA hC v y (g u) (g y)).1
        by_cases q : C (g u) (g y) = -1
        · rw [if_pos q]; linarith
        · rw [if_neg q]
          by_cases q2 : g u = g y
          · rw [q2, hC.diag]; simp
          · rcases hC.pm _ _ q2 with q3 | q3
            · rw [q3]; have := zo v y; omega
            · exact absurd q3 q
      · split_ifs <;> norm_num
    have r3 : (∑ p : V, (if C (g u) p = 1 then (1:ℤ) else 0)) + ∑ p : V, (if C (g u) p = -1 then (1:ℤ) else 0)
        ≤ Fintype.card V := by
      rw [← sum_add_distrib]
      have : (Fintype.card V : ℤ) = ∑ p : V, 1 := by simp
      rw [this]
      refine sum_le_sum fun p _ => ?_
      by_cases q : C (g u) p = 1
      · simp [q]
      · simp only [if_neg q]; split_ifs <;> norm_num
    omega

/-- number of red `H`-edges at `x`, where `a` is the image of `x` -/
def rr (A C : V → V → ℤ) (x a : V) (g : Perm V) : ℤ := ∑ y, A x y * (if C a (g y) = 1 then 1 else 0)

lemma Sw_rr {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) {x a : V} {g : Perm V} (hg : g x = a) :
    Sw A C g x = 2 * rr A C x a g - dg A x := by
  rw [Sw, rr, dg, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y = x
  · subst h; simp [hA.diag]
  · rcases hC.pm (g x) (g y) (g.injective.ne (Ne.symm h)) with h | h <;> rw [hg] at h ⊢ <;> simp [h] <;> ring

lemma rr_swap {A C : V → V → ℤ} {x a : V} (g : Perm V) {y z : V} (hyz : y ≠ z) :
    rr A C x a (g * swap y z) = rr A C x a g + (A x y - A x z) *
      ((if C a (g z) = 1 then 1 else 0) - (if C a (g y) = 1 then 1 else 0)) := by
  have : rr A C x a (g * swap y z) - rr A C x a g = ∑ t ∈ {y, z},
      (A x t * (if C a ((g * swap y z) t) = 1 then 1 else 0) - A x t * (if C a (g t) = 1 then 1 else 0)) := by
    rw [rr, rr, ← sum_sub_distrib]
    symm
    refine sum_subset (subset_univ _) fun t _ ht => ?_
    simp only [mem_insert, mem_singleton, not_or] at ht
    simp [swap_apply_of_ne_of_ne ht.1 ht.2]
  rw [sum_pair hyz] at this
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at this
  linarith

/-- all embeddings in the middle range have the same sign -/
lemma sameSign {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D)
    (hD : 5000 ≤ D) (hn : 3 ≤ Fintype.card V) (hbig : ∀ g, 19999 * D < 5000 * |TT A C g|) {x a : V} (g2 : Perm V)
    (h2 : g2 x = a) (l2 : D + 32 < 32 * rr A C x a g2) (u2 : D + 32 < 32 * (dg A x - rr A C x a g2)) :
    ∀ (n : ℕ) (g1 : Perm V), (univ.filter fun y => g1 y ≠ g2 y).card = n → g1 x = a →
      D < 32 * rr A C x a g1 → D < 32 * (dg A x - rr A C x a g1) → 0 < TT A C g1 → 0 < TT A C g2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g1 hcard h1 l1 u1 pos
  by_cases heq : g1 = g2
  · rwa [← heq]
  have hs : ∃ y, g1 y ≠ g2 y ∧ (rr A C x a g1 < rr A C x a g2 → A x y = 1 ∧ C a (g2 y) = 1 ∧ C a (g1 y) ≠ 1) ∧
      (rr A C x a g2 < rr A C x a g1 → A x y = 1 ∧ C a (g1 y) = 1 ∧ C a (g2 y) ≠ 1) := by
    rcases lt_trichotomy (rr A C x a g1) (rr A C x a g2) with h | h | h
    · obtain ⟨y, -, hy⟩ := exists_lt_of_sum_lt h
      have : A x y = 1 ∧ C a (g2 y) = 1 ∧ C a (g1 y) ≠ 1 := by
        rcases hA.zo x y with q | q <;> by_cases q1 : C a (g1 y) = 1 <;> by_cases q2 : C a (g2 y) = 1 <;>
          simp [q, q1, q2] at hy ⊢
      exact ⟨y, fun hh => this.2.2 (by rw [hh]; exact this.2.1), fun _ => this, fun h' => absurd h (by omega)⟩
    · obtain ⟨y, hy⟩ : ∃ y, g1 y ≠ g2 y := by
        by_contra hh; push Not at hh; exact heq (Equiv.ext hh)
      exact ⟨y, hy, fun h' => absurd h (by omega), fun h' => absurd h (by omega)⟩
    · obtain ⟨y, -, hy⟩ := exists_lt_of_sum_lt h
      have : A x y = 1 ∧ C a (g1 y) = 1 ∧ C a (g2 y) ≠ 1 := by
        rcases hA.zo x y with q | q <;> by_cases q1 : C a (g1 y) = 1 <;> by_cases q2 : C a (g2 y) = 1 <;>
          simp [q, q1, q2] at hy ⊢
      exact ⟨y, fun hh => this.2.2 (by rw [← hh]; exact this.2.1), fun h' => absurd h (by omega), fun _ => this⟩
  obtain ⟨y, hy, hlt, hgt⟩ := hs
  obtain ⟨y', hy'⟩ := g1.surjective (g2 y)
  have hyy : y ≠ y' := by rintro rfl; exact hy hy'
  have hxy : x ≠ y := by rintro rfl; exact hy (by rw [h1, h2])
  have hxy' : x ≠ y' := by rintro rfl; exact hxy (g2.injective (by rw [h2, ← h1, hy']))
  have hr := rr_swap (A := A) (C := C) (x := x) (a := a) g1 hyy
  rw [hy'] at hr
  have pos' : 0 < TT A C (g1 * swap y y') := by
    by_contra hneg
    have hne : TT A C (g1 * swap y y') ≠ 0 := by
      intro h0; have := hbig (g1 * swap y y'); rw [h0] at this; simp at this; omega
    have hcr : Crit A C g1 y y' := ⟨hyy, pos, lt_of_le_of_ne (not_lt.1 hneg) hne⟩
    have := (largeCrit hA hC hd hD hbig hcr hxy hxy').1
    rw [Sw_rr hA hC h1] at this
    have hk := hd x
    rcases abs_cases (2 * rr A C x a g1 - dg A x) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] at this <;> omega
  refine ih _ ?_ (g1 * swap y y') rfl ?_ ?_ ?_ pos'
  · rw [← hcard]
    refine card_lt_card ⟨fun z hz => ?_, fun hh => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      by_cases q1 : z = y
      · subst q1; exact hy
      by_cases q2 : z = y'
      · subst q2; rw [hy']; exact g2.injective.ne hyy
      simpa [swap_apply_of_ne_of_ne q1 q2] using hz
    · exact (mem_filter.1 (hh (mem_filter.2 ⟨mem_univ y, hy⟩))).2 (by simp [hy'])
  · simp [swap_apply_of_ne_of_ne hxy hxy', h1]
  · rcases lt_trichotomy (rr A C x a g1) (rr A C x a g2) with h | h | h
    · obtain ⟨q1, q2, q3⟩ := hlt h
      rw [q1, if_pos q2, if_neg q3] at hr
      rcases hA.zo x y' with q | q <;> rw [q] at hr <;> omega
    · rcases hA.zo x y with q1 | q1 <;> rcases hA.zo x y' with q | q <;> rw [q, q1] at hr <;> split_ifs at hr <;> omega
    · obtain ⟨q1, q2, q3⟩ := hgt h
      rw [q1, if_pos q2, if_neg q3] at hr
      rcases hA.zo x y' with q | q <;> rw [q] at hr <;> omega
  · rcases lt_trichotomy (rr A C x a g1) (rr A C x a g2) with h | h | h
    · obtain ⟨q1, q2, q3⟩ := hlt h
      rw [q1, if_pos q2, if_neg q3] at hr
      rcases hA.zo x y' with q | q <;> rw [q] at hr <;> omega
    · rcases hA.zo x y with q1 | q1 <;> rcases hA.zo x y' with q | q <;> rw [q, q1] at hr <;> split_ifs at hr <;> omega
    · obtain ⟨q1, q2, q3⟩ := hgt h
      rw [q1, if_pos q2, if_neg q3] at hr
      rcases hA.zo x y' with q | q <;> rw [q] at hr <;> omega

/-- every feasible number of red edges is attained -/
lemma attain {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) {x a : V} {r : ℤ} (h0 : 0 ≤ r) (hk : r ≤ dg A x)
    (hR : 2 * r ≤ Fintype.card V - 1 + ∑ p, C a p) (hB : 2 * (dg A x - r) ≤ Fintype.card V - 1 - ∑ p, C a p) :
    ∃ g : Perm V, g x = a ∧ rr A C x a g = r := by
  have step : ∀ (n : ℕ) (g : Perm V), g x = a → (rr A C x a g - r).natAbs = n →
      ∃ g : Perm V, g x = a ∧ rr A C x a g = r := by
    intro n
    induction n with
    | zero => exact fun g hg h => ⟨g, hg, by omega⟩
    | succ n ih =>
      intro g hg h
      have hSum : ∑ p, C a p = ∑ y, C a (g y) := (Equiv.sum_comp g _).symm
      have hcard : (Fintype.card V : ℤ) - 1 = ∑ y, (if y = x then (0:ℤ) else 1) := by
        have : ∀ y : V, (if y = x then (0:ℤ) else 1) = 1 - (if y = x then 1 else 0) := by
          intro y; split_ifs <;> rfl
        simp only [this, sum_sub_distrib]; simp
      rw [hSum, hcard] at hR hB
      have hpm : ∀ y, y ≠ x → C a (g y) = 1 ∨ C a (g y) = -1 := fun y hy => by
        have := hC.pm (g x) (g y) (g.injective.ne hy.symm)
        rwa [hg] at this
      have hx0 : C a (g x) = 0 := by rw [hg, hC.diag]
      by_cases hlt : rr A C x a g < r
      · have e1 : ∃ y, A x y = 1 ∧ C a (g y) ≠ 1 := by
          have : rr A C x a g < dg A x := by omega
          obtain ⟨y, -, hy⟩ := exists_lt_of_sum_lt this
          refine ⟨y, ?_, ?_⟩
          · rcases hA.zo x y with q | q
            · simp [q] at hy
            · exact q
          · intro q; simp [q] at hy
        have e2 : ∃ z, z ≠ x ∧ A x z = 0 ∧ C a (g z) = 1 := by
          have : ∑ y, 2 * (A x y * (if C a (g y) = 1 then 1 else 0)) <
              ∑ y, ((if y = x then (0:ℤ) else 1) + C a (g y)) := by
            rw [sum_add_distrib, ← mul_sum]; unfold rr at hlt; omega
          obtain ⟨z, -, hz⟩ := exists_lt_of_sum_lt this
          have hzx : z ≠ x := by rintro rfl; simp [hx0, hA.diag] at hz
          refine ⟨z, hzx, ?_⟩
          rcases hA.zo x z with q | q <;> rcases hpm z hzx with q' | q' <;> simp [q, q', hzx] at hz ⊢
        obtain ⟨y, y1, y2⟩ := e1
        obtain ⟨z, z0, z1, z2⟩ := e2
        have hyz : y ≠ z := by rintro rfl; omega
        have hyx : y ≠ x := by rintro rfl; rw [hA.diag] at y1; omega
        have hr := rr_swap (A := A) (C := C) (x := x) (a := a) g hyz
        rw [y1, z1, if_pos z2, if_neg y2] at hr
        exact ih (g * swap y z) (by simp [swap_apply_of_ne_of_ne hyx.symm z0.symm, hg]) (by omega)
      · have hgt : r < rr A C x a g := by omega
        have e1 : ∃ y, A x y = 1 ∧ C a (g y) = 1 := by
          have : ∑ y : V, (0:ℤ) < rr A C x a g := by simp; omega
          obtain ⟨y, -, hy⟩ := exists_lt_of_sum_lt this
          refine ⟨y, ?_, ?_⟩
          · rcases hA.zo x y with q | q
            · simp [q] at hy
            · exact q
          · by_contra q; simp [q] at hy
        have e2 : ∃ z, z ≠ x ∧ A x z = 0 ∧ C a (g z) ≠ 1 := by
          have : ∑ y, 2 * (A x y - A x y * (if C a (g y) = 1 then 1 else 0)) <
              ∑ y, ((if y = x then (0:ℤ) else 1) - C a (g y)) := by
            rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]; unfold rr at hgt; unfold dg at hB; omega
          obtain ⟨z, -, hz⟩ := exists_lt_of_sum_lt this
          have hzx : z ≠ x := by rintro rfl; simp [hx0, hA.diag] at hz
          refine ⟨z, hzx, ?_⟩
          rcases hA.zo x z with q | q <;> rcases hpm z hzx with q' | q' <;> simp [q, q', hzx] at hz ⊢
        obtain ⟨y, y1, y2⟩ := e1
        obtain ⟨z, z0, z1, z2⟩ := e2
        have hyz : y ≠ z := by rintro rfl; omega
        have hyx : y ≠ x := by rintro rfl; rw [hA.diag] at y1; omega
        have hr := rr_swap (A := A) (C := C) (x := x) (a := a) g hyz
        rw [y1, z1, if_neg z2, if_pos y2] at hr
        exact ih (g * swap y z) (by simp [swap_apply_of_ne_of_ne hyx.symm z0.symm, hg]) (by omega)
  by_cases hxa : x = a
  · exact step _ 1 (by simp [hxa]) rfl
  · exact step _ (swap x a) (by simp) rfl

/-- some vertex sees both colours at least `(n-1)/6` times -/
lemma balancedVertex {C : V → V → ℤ} (hC : Col C) (hbal : ∑ i, ∑ j, C i j = 0) (hn : 2 ≤ Fintype.card V) :
    ∃ a, |3 * ∑ p, C a p| ≤ 2 * ((Fintype.card V : ℤ) - 1) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ C : V → V → ℤ, Col C → ∑ i, ∑ j, C i j = 0 →
      (∀ a, 2 * ((Fintype.card V : ℤ) - 1) < |3 * ∑ p, C a p|) →
      (univ.filter fun a => ¬ 0 < ∑ p, C a p).card ≤ (univ.filter fun a => 0 < ∑ p, C a p).card → False := by
    intro C hC hbal hcon hle
    set P := univ.filter fun a => 0 < ∑ p, C a p with hP
    set Q := univ.filter fun a => ¬ 0 < ∑ p, C a p with hQ
    have hPQ : P.card + Q.card = Fintype.card V := by
      rw [hP, hQ, card_filter_add_card_filter_not, card_univ]
    have rP : ∀ p ∈ P, 2 * ((Fintype.card V : ℤ) - 1) ≤ 3 * ∑ q, C p q := by
      intro p hp
      have h1 := (mem_filter.1 hp).2
      have := hcon p
      rw [abs_of_pos (by omega)] at this; omega
    have rQ : ∀ p ∈ Q, 3 * ∑ q, C p q ≤ - (2 * ((Fintype.card V : ℤ) - 1)) := by
      intro p hp
      have h1 := (mem_filter.1 hp).2
      have := hcon p
      rw [abs_of_nonpos (by omega)] at this; omega
    have off : ∀ p : V, ∑ q, (if q = p then (0:ℤ) else 1) = Fintype.card V - 1 := by
      intro p
      have : ∀ y : V, (if y = p then (0:ℤ) else 1) = 1 - (if y = p then 1 else 0) := by
        intro y; split_ifs <;> rfl
      simp only [this, sum_sub_distrib]; simp
    have bd : ∀ p q : V, 0 ≤ (if q = p then (0:ℤ) else 1) - C p q ∧ 0 ≤ (if q = p then (0:ℤ) else 1) + C p q := by
      intro p q
      by_cases h : q = p
      · subst h; simp [hC.diag]
      · rcases hC.pm p q (Ne.symm h) with h' | h' <;> simp [h, h']
    have low : ∀ p, -((Fintype.card V : ℤ) - 1) ≤ ∑ q, C p q := by
      intro p
      have := sum_nonneg fun q (_ : q ∈ univ) => (bd p q).2
      rw [sum_add_distrib, off] at this; linarith
    have c1 : ∑ p ∈ P, ∑ q ∈ Q, (1 - C p q) ≤ ∑ p ∈ P, ((Fintype.card V : ℤ) - 1 - ∑ q, C p q) := by
      refine sum_le_sum fun p hp => ?_
      rw [← off p, ← sum_sub_distrib]
      refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_))
        (sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun q _ _ => (bd p q).1)
      have : q ≠ p := by
        rintro rfl; exact (mem_filter.1 hq).2 (mem_filter.1 hp).2
      rw [if_neg this]
    have c2 : ∑ q ∈ Q, ∑ p ∈ P, (1 + C q p) ≤ ∑ q ∈ Q, ((Fintype.card V : ℤ) - 1 + ∑ p, C q p) := by
      refine sum_le_sum fun q hq => ?_
      rw [← off q, ← sum_add_distrib]
      refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_))
        (sum_le_sum_of_subset_of_nonneg (subset_univ P) fun p _ _ => (bd q p).2)
      have : p ≠ q := by
        rintro rfl; exact (mem_filter.1 hq).2 (mem_filter.1 hp).2
      rw [if_neg this]
    have c3 : ∑ p ∈ P, ∑ q ∈ Q, (1 - C p q) + ∑ q ∈ Q, ∑ p ∈ P, (1 + C q p) = 2 * (P.card * Q.card) := by
      rw [sum_comm (s := Q), ← sum_add_distrib]
      have : ∀ p ∈ P, ∑ q ∈ Q, (1 - C p q) + ∑ q ∈ Q, (1 + C q p) = 2 * Q.card := by
        intro p _
        rw [← sum_add_distrib]
        rw [sum_congr rfl fun q _ => show 1 - C p q + (1 + C q p) = 2 by rw [hC.symm p q]; ring]
        simp; ring
      rw [sum_congr rfl this]; simp; ring
    have c4 : 3 * ∑ p ∈ P, ((Fintype.card V : ℤ) - 1 - ∑ q, C p q) ≤ P.card * ((Fintype.card V : ℤ) - 1) := by
      rw [mul_sum, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp => by have := rP p hp; linarith
    have c5 : 3 * ∑ q ∈ Q, ((Fintype.card V : ℤ) - 1 + ∑ p, C q p) ≤ Q.card * ((Fintype.card V : ℤ) - 1) := by
      rw [mul_sum, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp => by have := rQ p hp; linarith
    have c6 : (P.card : ℤ) * (2 * ((Fintype.card V : ℤ) - 1)) ≤ ∑ p ∈ P, 3 * ∑ q, C p q := by
      rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ rP
    have c7 : (Q.card : ℤ) * (-(3 * ((Fintype.card V : ℤ) - 1))) ≤ ∑ p ∈ Q, 3 * ∑ q, C p q := by
      rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun p _ => by have := low p; linarith
    have c8 : ∑ p ∈ P, 3 * ∑ q, C p q + ∑ p ∈ Q, 3 * ∑ q, C p q = 0 := by
      rw [hP, hQ, sum_filter_add_sum_filter_not, ← mul_sum, hbal, mul_zero]
    have hn' : (2:ℤ) ≤ Fintype.card V := by exact_mod_cast hn
    have hPQ' : (Fintype.card V : ℤ) = P.card + Q.card := by exact_mod_cast hPQ.symm
    have hle' : (Q.card : ℤ) ≤ P.card := by exact_mod_cast hle
    have d1 : 6 * ((P.card : ℤ) * Q.card) ≤ (P.card + Q.card) * ((Fintype.card V : ℤ) - 1) := by linarith
    have d2 : ((Fintype.card V : ℤ) - 1) * (2 * P.card - 3 * Q.card) ≤ 0 := by linarith
    rw [hPQ'] at d1 d2 hn'
    clear c1 c2 c3 c4 c5 c6 c7 c8
    generalize (P.card : ℤ) = p at *
    generalize (Q.card : ℤ) = q at *
    have d3 : 2 * p ≤ 3 * q := by
      by_contra hh; push Not at hh
      have := mul_pos (show 0 < p + q - 1 by omega) (show 0 < 2 * p - 3 * q by omega)
      linarith
    nlinarith [mul_nonneg (show 0 ≤ p - q by omega) (show 0 ≤ 3 * q - 2 * p by omega)]
  rcases le_total (univ.filter fun a => ¬ 0 < ∑ p, C a p).card (univ.filter fun a => 0 < ∑ p, C a p).card with h | h
  · exact key C hC hbal hcon h
  · refine key (fun i j => - C i j) hC.neg (by simp [hbal]) (fun a => by
      have := hcon a; simpa [sum_neg_distrib, abs_mul] using this) ?_
    have hne : ∀ a, ∑ p, C a p ≠ 0 := by
      intro a h0; have := hcon a; rw [h0] at this; simp at this; omega
    have e1 : (univ.filter fun a => ¬ 0 < ∑ p, -C a p) = univ.filter fun a => 0 < ∑ p, C a p := by
      ext a; have := hne a; simp only [mem_filter, mem_univ, true_and, sum_neg_distrib]; omega
    have e2 : (univ.filter fun a => 0 < ∑ p, -C a p) = univ.filter fun a => ¬ 0 < ∑ p, C a p := by
      ext a; have := hne a; simp only [mem_filter, mem_univ, true_and, sum_neg_distrib]; omega
    rw [e1, e2]; exact h

/-! ### Averaging over the symmetries that preserve a labelling -/

section avg
variable {ι : Type*} [DecidableEq ι]

def Gam (κ : V → ι) : Finset (Perm V) := univ.filter fun σ => ∀ i, κ (σ i) = κ i

def PP (κ : V → ι) (s t : ι) : Finset (V × V) := univ.filter fun p => p.1 ≠ p.2 ∧ κ p.1 = s ∧ κ p.2 = t

def FF (κ : V → ι) (φ : V → V → ℚ) (s t : ι) : ℚ := (∑ p ∈ PP κ s t, φ p.1 p.2) / (PP κ s t).card

lemma mem_Gam {κ : V → ι} {σ : Perm V} : σ ∈ Gam κ ↔ ∀ i, κ (σ i) = κ i := by simp [Gam]

lemma one_mem_Gam (κ : V → ι) : (1 : Perm V) ∈ Gam κ := by simp [Gam]

lemma swap_mem_Gam {κ : V → ι} {p q : V} (h : κ p = κ q) : swap p q ∈ Gam κ := by
  rw [mem_Gam]; intro i
  by_cases h1 : i = p
  · subst h1; simp [h]
  by_cases h2 : i = q
  · subst h2; simp [h]
  rw [swap_apply_of_ne_of_ne h1 h2]

lemma mul_mem_Gam {κ : V → ι} {σ τ : Perm V} (h1 : σ ∈ Gam κ) (h2 : τ ∈ Gam κ) : σ * τ ∈ Gam κ := by
  rw [mem_Gam] at *; intro i; rw [Perm.mul_apply, h1, h2]

lemma inv_mem_Gam {κ : V → ι} {σ : Perm V} (h1 : σ ∈ Gam κ) : σ⁻¹ ∈ Gam κ := by
  rw [mem_Gam] at *; intro i
  have := h1 (σ⁻¹ i)
  simpa using this.symm

lemma orbit {κ : V → ι} {p q p' q' : V} (hpq : p ≠ q) (h' : p' ≠ q') (h1 : κ p' = κ p) (h2 : κ q' = κ q) :
    ∃ σ ∈ Gam κ, σ p = p' ∧ σ q = q' := by
  have k1 : swap p p' ∈ Gam κ := swap_mem_Gam h1.symm
  refine ⟨swap (swap p p' q) q' * swap p p', mul_mem_Gam (swap_mem_Gam ?_) k1, ?_, ?_⟩
  · rw [mem_Gam.1 k1, h2]
  · rw [Perm.mul_apply, swap_apply_left]
    refine swap_apply_of_ne_of_ne (fun hh => hpq ?_) h'
    apply (swap p p').injective
    rw [swap_apply_left]; exact hh
  · simp

lemma avg1 (κ : V → ι) (φ : V → V → ℚ) {p q : V} (hpq : p ≠ q) :
    ∑ σ ∈ Gam κ, φ (σ p) (σ q) = (Gam κ).card * FF κ φ (κ p) (κ q) := by
  have hne : (p, q) ∈ PP κ (κ p) (κ q) := by simp [PP, hpq]
  have hc : ((PP κ (κ p) (κ q)).card : ℚ) ≠ 0 := by
    exact_mod_cast card_ne_zero_of_mem hne
  have e1 : ∀ z ∈ PP κ (κ p) (κ q), ∑ σ ∈ Gam κ, φ (σ z.1) (σ z.2) = ∑ σ ∈ Gam κ, φ (σ p) (σ q) := by
    intro z hz
    simp only [PP, mem_filter, mem_univ, true_and] at hz
    obtain ⟨σ0, h0, h1, h2⟩ := orbit hpq hz.1 hz.2.1 hz.2.2
    refine sum_nbij' (fun σ => σ * σ0) (fun σ => σ * σ0⁻¹) (fun σ h => mul_mem_Gam h h0)
      (fun σ h => mul_mem_Gam h (inv_mem_Gam h0)) (by simp) (by simp) fun σ _ => ?_
    simp [h1, h2]
  have e2 : ∀ σ ∈ Gam κ, ∑ z ∈ PP κ (κ p) (κ q), φ (σ z.1) (σ z.2) = ∑ z ∈ PP κ (κ p) (κ q), φ z.1 z.2 := by
    intro σ hσ
    have hσ' := mem_Gam.1 (inv_mem_Gam hσ)
    rw [mem_Gam] at hσ
    refine sum_nbij' (fun z => (σ z.1, σ z.2)) (fun z => (σ⁻¹ z.1, σ⁻¹ z.2)) ?_ ?_ (by simp) (by simp) (by simp)
    · intro z hz
      simp only [PP, mem_filter, mem_univ, true_and, hσ] at hz ⊢
      exact ⟨σ.injective.ne hz.1, hz.2⟩
    · intro z hz
      simp only [PP, mem_filter, mem_univ, true_and, hσ'] at hz ⊢
      exact ⟨(σ⁻¹).injective.ne hz.1, hz.2⟩
  have e3 := sum_comm (s := PP κ (κ p) (κ q)) (t := Gam κ) (f := fun z σ => φ (σ z.1) (σ z.2))
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at e3
  rw [FF, mul_div_assoc', eq_div_iff hc, ← e3]; ring

lemma avg2 (κ : V → ι) (φ w : V → V → ℚ) (hw : ∀ i, w i i = 0) (f : V → V) (hf : Function.Injective f) :
    ∑ σ ∈ Gam κ, ∑ i, ∑ j, w i j * φ (σ (f i)) (σ (f j))
      = (Gam κ).card * ∑ i, ∑ j, w i j * FF κ φ (κ (f i)) (κ (f j)) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp [hw]
  · rw [← mul_sum, avg1 κ φ (hf.ne h)]; ring

lemma avg_lt (κ : V → ι) (φ w : V → V → ℚ) (hw : ∀ i, w i i = 0) (f : V → V) (hf : Function.Injective f) (L : ℚ)
    (h : ∀ σ ∈ Gam κ, L < ∑ i, ∑ j, w i j * φ (σ (f i)) (σ (f j))) :
    L < ∑ i, ∑ j, w i j * FF κ φ (κ (f i)) (κ (f j)) := by
  have h1 := sum_lt_sum_of_nonempty ⟨1, one_mem_Gam κ⟩ h
  rw [avg2 κ φ w hw f hf, sum_const, nsmul_eq_mul] at h1
  have hc : (0:ℚ) < (Gam κ).card := by exact_mod_cast card_pos.2 ⟨1, one_mem_Gam κ⟩
  exact lt_of_mul_lt_mul_left h1 hc.le

lemma FF_symm (κ : V → ι) (φ : V → V → ℚ) (hφ : ∀ i j, φ i j = φ j i) (s t : ι) : FF κ φ s t = FF κ φ t s := by
  have h1 : ∀ ψ : V → V → ℚ, (∀ i j, ψ i j = ψ j i) → ∑ p ∈ PP κ s t, ψ p.1 p.2 = ∑ p ∈ PP κ t s, ψ p.1 p.2 := by
    intro ψ hψ
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) (fun z _ => hψ _ _)
    · intro z hz; simp only [PP, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hz ⊢
      exact ⟨hz.1.symm, hz.2.2, hz.2.1⟩
    · intro z hz; simp only [PP, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hz ⊢
      exact ⟨hz.1.symm, hz.2.2, hz.2.1⟩
  have h2 := h1 (fun _ _ => 1) (fun _ _ => rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h2
  rw [FF, FF, h1 φ hφ, h2]
end avg

lemma bil (e : V → ℚ) (β δ ω : ℚ) (X Y : Finset V) :
    ∑ p ∈ X ×ˢ Y, (β + δ * (e p.1 + e p.2) + ω * (e p.1 * e p.2)) =
      β * (X.card * Y.card) + δ * ((∑ i ∈ X, e i) * Y.card + X.card * ∑ i ∈ Y, e i)
        + ω * ((∑ i ∈ X, e i) * ∑ i ∈ Y, e i) := by
  rw [sum_product]
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_mul]
  ring

lemma bilOff (e : V → ℚ) (he : ∀ i, e i * e i = e i) (β δ ω : ℚ) (X : Finset V) :
    ∑ p ∈ X.offDiag, (β + δ * (e p.1 + e p.2) + ω * (e p.1 * e p.2)) =
      β * (X.card * (X.card - 1)) + 2 * δ * ((∑ i ∈ X, e i) * (X.card - 1))
        + ω * ((∑ i ∈ X, e i) * ((∑ i ∈ X, e i) - 1)) := by
  have h := bil e β δ ω X X
  rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag X), sum_diag] at h
  simp only [he, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h ⊢
  linarith

/-- indicator of a red edge at `a` -/
def Er (C : V → V → ℤ) (a p : V) : ℚ := if C a p = 1 then 1 else 0

lemma Er_sq (C : V → V → ℤ) (a p : V) : Er C a p * Er C a p = Er C a p := by
  unfold Er; split_ifs <;> norm_num

/-- two-class structure of the averaged colouring -/
lemma hostAvg {C : V → V → ℤ} (hC : Col C) (hbal : ∑ i, ∑ j, C i j = 0) (a : V) :
    ∃ β δ ω : ℚ, (∀ p q, p ≠ q → p ≠ a → q ≠ a →
        FF (C a) (fun i j => (C i j : ℚ)) (C a p) (C a q)
          = β + δ * (Er C a p + Er C a q) + ω * (Er C a p * Er C a q)) ∧
      (let N : ℚ := Fintype.card V - 1
       let R : ℚ := ∑ p, Er C a p
       β * (N * (N - 1)) + 2 * δ * (R * (N - 1)) + ω * (R * (R - 1)) = - 2 * (2 * R - N)) := by
  set F := FF (C a) (fun i j => (C i j : ℚ)) with hF
  have hsym : F 1 (-1) = F (-1) 1 := FF_symm _ _ (fun i j => by rw [hC.symm]) _ _
  have key : ∀ p q, p ≠ q → p ≠ a → q ≠ a → F (C a p) (C a q)
          = F (-1) (-1) + (F 1 (-1) - F (-1) (-1)) * (Er C a p + Er C a q) +
            (F 1 1 - 2 * F 1 (-1) + F (-1) (-1)) * (Er C a p * Er C a q) := by
    intro p q _ hp hq
    unfold Er
    rcases hC.pm a p hp.symm with h1 | h1 <;> rcases hC.pm a q hq.symm with h2 | h2 <;>
      simp [h1, h2] <;> linarith
  refine ⟨F (-1) (-1), F 1 (-1) - F (-1) (-1), F 1 1 - 2 * F 1 (-1) + F (-1) (-1), key, ?_⟩
  intro N R
  have hN : ((univ.erase a).card : ℚ) = N := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨a⟩)]; simp [N]
  have hR : ∑ p ∈ univ.erase a, Er C a p = R := by
    rw [← add_sum_erase univ _ (mem_univ a)] at *
    simp [R, ← add_sum_erase univ (Er C a) (mem_univ a), Er, hC.diag]
  have h1 := bilOff (Er C a) (Er_sq C a) (F (-1) (-1)) (F 1 (-1) - F (-1) (-1))
    (F 1 1 - 2 * F 1 (-1) + F (-1) (-1)) (univ.erase a)
  rw [hN, hR] at h1
  rw [← h1]
  let w : V → V → ℚ := fun p q => if p ≠ q ∧ p ≠ a ∧ q ≠ a then 1 else 0
  have h2 := avg2 (C a) (fun i j => (C i j : ℚ)) w (by simp [w]) id Function.injective_id
  have h3 : ∑ i, ∑ j, w i j * F (C a (id i)) (C a (id j)) = ∑ p ∈ (univ.erase a).offDiag,
      (F (-1) (-1) + (F 1 (-1) - F (-1) (-1)) * (Er C a p.1 + Er C a p.2) +
            (F 1 1 - 2 * F 1 (-1) + F (-1) (-1)) * (Er C a p.1 * Er C a p.2)) := by
    rw [← sum_product', univ_product_univ, ← sum_subset (subset_univ (univ.erase a).offDiag)]
    · refine sum_congr rfl fun p hp => ?_
      simp only [mem_offDiag, mem_erase, mem_univ, and_true] at hp
      simp only [w, id]
      rw [if_pos ⟨hp.2.2, hp.1, hp.2.1⟩, one_mul, key _ _ hp.2.2 hp.1 hp.2.1]
    · intro p _ hp
      simp only [mem_offDiag, mem_erase, mem_univ, and_true] at hp
      simp only [w]
      rw [if_neg (by tauto), zero_mul]
  rw [← h3]
  have hrow : ((∑ p, C a p : ℤ) : ℚ) = 2 * R - N := by
    have : ∀ p, (C a p : ℚ) = 2 * Er C a p - (if p = a then 0 else 1) := by
      intro p
      unfold Er
      by_cases h : p = a
      · subst h; simp [hC.diag]
      · rcases hC.pm a p (Ne.symm h) with h' | h' <;> simp [h', h] <;> norm_num
    push_cast
    simp only [this, sum_sub_distrib, ← mul_sum]
    have : ∑ p : V, (if p = a then (0:ℚ) else 1) = N := by
      have : ∀ y : V, (if y = a then (0:ℚ) else 1) = 1 - (if y = a then 1 else 0) := by
        intro y; split_ifs <;> norm_num
      simp only [this, sum_sub_distrib]; simp [N]
    rw [this]
  have h4 : ∀ σ ∈ Gam (C a), ∑ i, ∑ j, w i j * (C (σ (id i)) (σ (id j)) : ℚ) = - 2 * (2 * R - N) := by
    intro σ hσ
    have hσa : σ a = a := by
      by_contra hh
      have := mem_Gam.1 hσ a
      rw [hC.diag] at this
      rcases hC.pm a (σ a) (Ne.symm hh) with h | h <;> omega
    have hw : ∀ i j, w i j = w (σ i) (σ j) := by
      intro i j
      have e : ∀ i, σ i = a ↔ i = a := fun i =>
        ⟨fun h => σ.injective (by rw [h, hσa]), fun h => by rw [h, hσa]⟩
      have e1 := e i
      have e2 := e j
      simp only [w, ne_eq, e1, e2, σ.injective.eq_iff]
    simp only [id]
    rw [show ∑ i, ∑ j, w i j * (C (σ i) (σ j) : ℚ) = ∑ i, ∑ j, w i j * (C i j : ℚ) by
      rw [← Equiv.sum_comp σ (fun i => ∑ j, w i j * (C i j : ℚ))]
      refine sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp σ (fun j => w (σ i) j * (C (σ i) j : ℚ))]
      exact sum_congr rfl fun j _ => by rw [hw i j]]
    have : ∀ i j, w i j * (C i j : ℚ) = C i j - (if i = a then (C a j : ℚ) else 0) - (if j = a then (C a i : ℚ) else 0) := by
      intro i j
      by_cases h1 : i = a
      · subst h1
        by_cases h2 : j = i
        · subst h2; simp [w, hC.diag]
        · simp [w, h2]
      · by_cases h2 : j = a
        · subst h2; simp [w, h1, hC.symm i j]
        · by_cases h3 : i = j
          · subst h3; simp [w, h1, hC.diag]
          · simp [w, h1, h2, h3]
    simp only [this, sum_sub_distrib]
    have hb : ∑ i, ∑ j, (C i j : ℚ) = 0 := by exact_mod_cast hbal
    rw [hb]
    push_cast at hrow
    simp [hrow]
    ring
  rw [sum_congr rfl h4, sum_const, nsmul_eq_mul] at h2
  have hc : (0:ℚ) < (Gam (C a)).card := by exact_mod_cast card_pos.2 ⟨1, one_mem_Gam _⟩
  exact (mul_left_cancel₀ hc.ne' h2).symm

/-- weights of the edges of `H - x` -/
def wx (A : V → V → ℤ) (x i j : V) : ℚ := if i = x ∨ j = x then 0 else A i j

def Wg (A C : V → V → ℤ) (x : V) (g : Perm V) : ℚ := ∑ i, ∑ j, wx A x i j * (C (g i) (g j) : ℚ)

lemma TT_split {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) (x : V) (g : Perm V) :
    (TT A C g : ℚ) = 2 * Sw A C g x + Wg A C x g := by
  have : ∀ i j, ((A i j * C (g i) (g j) : ℤ) : ℚ) = wx A x i j * (C (g i) (g j) : ℚ)
      + (if i = x then ((A x j * C (g x) (g j) : ℤ) : ℚ) else 0)
      + (if j = x then ((A x i * C (g x) (g i) : ℤ) : ℚ) else 0) := by
    intro i j
    unfold wx
    by_cases h1 : i = x
    · subst h1
      by_cases h2 : j = i
      · subst h2; simp [hA.diag]
      · simp [h2]
    · by_cases h2 : j = x
      · subst h2; simp [h1, hA.symm i j, hC.symm (g i) (g j)]
      · simp [h1, h2]
  have h0 : (TT A C g : ℚ) = ∑ i, ∑ j, ((A i j * C (g i) (g j) : ℤ) : ℚ) := by unfold TT; push_cast; rfl
  have h1 : (Sw A C g x : ℚ) = ∑ j, ((A x j * C (g x) (g j) : ℤ) : ℚ) := by unfold Sw; push_cast; rfl
  have h2 : ∀ f : V → ℚ, ∑ i : V, ∑ j, (if i = x then f j else 0) = ∑ j, f j := fun f => by
    rw [sum_comm]; simp
  have h3 : ∀ f : V → ℚ, ∑ i, ∑ j : V, (if j = x then f i else 0) = ∑ j, f j := fun f => by simp
  rw [h0, h1, Wg, sum_congr rfl fun i _ => sum_congr rfl fun j _ => this i j]
  simp only [sum_add_distrib]
  rw [h2 (fun j => ((A x j * C (g x) (g j) : ℤ) : ℚ)), h3 (fun j => ((A x j * C (g x) (g j) : ℤ) : ℚ))]
  ring

lemma rr_cast (A C : V → V → ℤ) (x a : V) (g : Perm V) :
    (rr A C x a g : ℚ) = ∑ y, (A x y : ℚ) * Er C a (g y) := by
  unfold rr Er; push_cast; rfl

/-- averaged inequality -/
lemma guestAvg {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) {x a : V} {β δ ω : ℚ}
    (hF : ∀ p q, p ≠ q → p ≠ a → q ≠ a →
        FF (C a) (fun i j => (C i j : ℚ)) (C a p) (C a q)
          = β + δ * (Er C a p + Er C a q) + ω * (Er C a p * Er C a q))
    {g0 : Perm V} (hg0 : g0 x = a) {L k M R r : ℚ} (hr : (rr A C x a g0 : ℚ) = r)
    (hk : k = dg A x) (hM : M = Fintype.card V - 1 - k) (hR : R = ∑ p, Er C a p) (hk1 : 1 < k) (hM1 : 1 < M)
    (hL : ∀ g : Perm V, g x = a → (rr A C x a g : ℚ) = r → L < TT A C g) :
    L < 2 * (2 * r - k)
      + (∑ i, ∑ j, wx A x i j * (A x i * A x j)) * (β + 2 * δ * (r / k) + ω * (r * (r - 1) / (k * (k - 1))))
      + (∑ i, ∑ j, wx A x i j * (A x i * (1 - A x j) + (1 - A x i) * A x j)) *
          (β + δ * (r / k + (R - r) / M) + ω * (r * (R - r) / (k * M)))
      + (∑ i, ∑ j, wx A x i j * ((1 - A x i) * (1 - A x j))) *
          (β + 2 * δ * ((R - r) / M) + ω * ((R - r) * (R - r - 1) / (M * (M - 1)))) := by
  have hwd : ∀ i, wx A x i i = 0 := by intro i; simp [wx, hA.diag]
  -- first average
  have s1 : ∀ g : Perm V, g x = a → (rr A C x a g : ℚ) = r →
      L - 2 * (2 * r - k) < ∑ i, ∑ j, wx A x i j *
        (β + δ * (Er C a (g i) + Er C a (g j)) + ω * (Er C a (g i) * Er C a (g j))) := by
    intro g hg hgr
    have h1 := avg_lt (C a) (fun i j => (C i j : ℚ)) (wx A x) hwd g g.injective (L - 2 * (2 * r - k)) (by
      intro σ hσ
      have hσ' := mem_Gam.1 hσ
      have hσa : σ a = a := by
        by_contra hh
        have := hσ' a
        rw [hC.diag] at this
        rcases hC.pm a (σ a) (Ne.symm hh) with h | h <;> omega
      have e1 : (σ * g) x = a := by simp [hg, hσa]
      have e2 : (rr A C x a (σ * g) : ℚ) = r := by
        rw [← hgr, rr_cast, rr_cast]
        exact sum_congr rfl fun y _ => by simp [Er, hσ']
      have := hL _ e1 e2
      rw [TT_split hA hC x, Sw_rr hA hC e1] at this
      push_cast at this
      rw [e2, ← hk] at this
      have h3 : Wg A C x (σ * g) = ∑ i, ∑ j, wx A x i j * (C (σ (g i)) (σ (g j)) : ℚ) := rfl
      rw [← h3]; linarith)
    refine lt_of_lt_of_eq h1 (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    by_cases h : i = x ∨ j = x
    · simp [wx, h]
    · push Not at h
      by_cases hij : i = j
      · subst hij; simp [hwd]
      · rw [hF _ _ (g.injective.ne hij) (by rw [← hg]; exact g.injective.ne h.1)
          (by rw [← hg]; exact g.injective.ne h.2)]
  -- second average
  let κ : V → ℤ := fun y => if y = x then 2 else A x y
  let φ : V → V → ℚ := fun i j => β + δ * (Er C a (g0 i) + Er C a (g0 j)) + ω * (Er C a (g0 i) * Er C a (g0 j))
  have s2 := avg_lt κ φ (wx A x) hwd id Function.injective_id (L - 2 * (2 * r - k)) (by
    intro τ hτ
    have hτ' := mem_Gam.1 hτ
    have hτx : τ x = x := by
      by_contra hh
      have := hτ' x
      simp only [κ, if_neg hh, if_pos rfl] at this
      rcases hA.zo x (τ x) with h | h <;> simp [h] at this
    have hAx : ∀ y, A x (τ y) = A x y := by
      intro y
      by_cases hy : y = x
      · rw [hy, hτx]
      · have := hτ' y
        have hy' : τ y ≠ x := fun h => hy (τ.injective (by rw [h, hτx]))
        simpa only [κ, if_neg hy, if_neg hy'] using this
    refine s1 (g0 * τ) (by simp [hτx, hg0]) ?_
    rw [← hr, rr_cast, rr_cast, ← Equiv.sum_comp τ (fun y => (A x y : ℚ) * Er C a (g0 y))]
    exact sum_congr rfl fun y _ => by simp [hAx])
  -- evaluation of the averages
  let X : Finset V := univ.filter fun y => A x y = 1
  let Y : Finset V := univ.filter fun y => y ≠ x ∧ A x y = 0
  let e : V → ℚ := fun y => Er C a (g0 y)
  have he : ∀ i, e i * e i = e i := fun i => Er_sq C a _
  have hind : ∀ y, (A x y : ℚ) = if A x y = 1 then 1 else 0 := by
    intro y; rcases hA.zo x y with h | h <;> simp [h]
  have hXc : (X.card : ℚ) = k := by
    rw [hk, dg, card_filter]; push_cast
    exact sum_congr rfl fun y _ => (hind y).symm
  have hXe : ∑ i ∈ X, e i = r := by
    rw [← hr, rr_cast, sum_filter]
    exact sum_congr rfl fun y _ => by rw [hind y]; split_ifs <;> simp [e]
  have hindY : ∀ y, (if y ≠ x ∧ A x y = 0 then (1:ℚ) else 0) = 1 - (A x y : ℚ) - (if y = x then 1 else 0) := by
    intro y
    by_cases h : y = x
    · subst h; simp [hA.diag]
    · rcases hA.zo x y with h' | h' <;> simp [h, h']
  have hYc : (Y.card : ℚ) = M := by
    rw [hM, hk, dg, card_filter]; push_cast
    rw [show (Fintype.card V : ℚ) = ∑ y : V, 1 by simp]
    simp only [hindY, sum_sub_distrib]; simp; ring
  have hYe : ∑ i ∈ Y, e i = R - r := by
    have h0 : Er C a (g0 x) = 0 := by simp [Er, hg0, hC.diag]
    rw [← hr, rr_cast, hR, ← Equiv.sum_comp g0, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    have := hindY y
    by_cases h : y = x
    · subst h; simp [h0]
    · rcases hA.zo x y with h' | h' <;> simp [h, h', e]
  have hXY : Disjoint X Y := by
    rw [disjoint_left]; intro y h1 h2
    have h1 := (mem_filter.1 h1).2; have h2 := (mem_filter.1 h2).2.2; omega
  have p11 : PP κ 1 1 = X.offDiag := by
    ext p; simp only [PP, mem_filter, mem_univ, true_and, mem_offDiag, X, κ]
    by_cases h1 : p.1 = x <;> by_cases h2 : p.2 = x <;> simp [h1, h2, hA.diag] <;> tauto
  have p00 : PP κ 0 0 = Y.offDiag := by
    ext p; simp only [PP, mem_filter, mem_univ, true_and, mem_offDiag, Y, κ]
    by_cases h1 : p.1 = x <;> by_cases h2 : p.2 = x <;> simp [h1, h2] <;> tauto
  have p10 : PP κ 1 0 = X ×ˢ Y := by
    ext p; simp only [PP, mem_filter, mem_univ, true_and, mem_product, X, Y, κ]
    by_cases h1 : p.1 = x <;> by_cases h2 : p.2 = x <;> simp [h1, h2, hA.diag]
    intro h3 h4 h5; rw [h5] at h3; omega
  have cOff : ∀ Z : Finset V, ((Z.offDiag).card : ℚ) = Z.card * (Z.card - 1) := by
    intro Z
    have := bilOff (fun _ => 0) (by simp) 1 0 0 Z
    simpa using this
  have hk0 : k ≠ 0 := by linarith
  have hk0' : k - 1 ≠ 0 := by linarith
  have hM0 : M ≠ 0 := by linarith
  have hM0' : M - 1 ≠ 0 := by linarith
  have f11 : FF κ φ 1 1 = β + 2 * δ * (r / k) + ω * (r * (r - 1) / (k * (k - 1))) := by
    rw [FF, p11, cOff, bilOff e he β δ ω X, hXc, hXe]; field_simp
  have f00 : FF κ φ 0 0 = β + 2 * δ * ((R - r) / M) + ω * ((R - r) * (R - r - 1) / (M * (M - 1))) := by
    rw [FF, p00, cOff, bilOff e he β δ ω Y, hYc, hYe]; field_simp
  have f10 : FF κ φ 1 0 = β + δ * (r / k + (R - r) / M) + ω * (r * (R - r) / (k * M)) := by
    rw [FF, p10, card_product, bil e β δ ω X Y]; push_cast; rw [hXc, hXe, hYc, hYe]; field_simp
  have f01 : FF κ φ 0 1 = β + δ * (r / k + (R - r) / M) + ω * (r * (R - r) / (k * M)) := by
    rw [← f10]; exact FF_symm _ _ (fun i j => by simp only [φ]; ring) _ _
  rw [← f11, ← f10, ← f00]
  simp only [sum_mul]
  rw [add_assoc, add_assoc, ← sub_lt_iff_lt_add']
  simp only [← sum_add_distrib]
  refine lt_of_lt_of_eq s2 (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  by_cases h : i = x ∨ j = x
  · simp [wx, h]
  · push Not at h
    rw [show κ (id i) = A x i from if_neg h.1, show κ (id j) = A x j from if_neg h.2]
    rcases hA.zo x i with h1 | h1 <;> rcases hA.zo x j with h2 | h2 <;> rw [h1, h2]
    · push_cast; ring
    · rw [f01, f10]; push_cast; ring
    · push_cast; ring
    · push_cast; ring

lemma algQ {k M R β δ ω e1 e2 e3 p0 p1 p2 : ℚ} (hk0 : k ≠ 0) (hk1 : k - 1 ≠ 0) (hM0 : M ≠ 0) (hM1 : M - 1 ≠ 0)
    (hp0 : p0 = -2 * k + e1 * β + e2 * (β + δ * (R / M))
      + e3 * (β + 2 * δ * (R / M) + ω * (R * (R - 1) / (M * (M - 1)))))
    (hp1 : p1 = 4 + e1 * (2 * δ / k) + e2 * (δ * (1 / k - 1 / M) + ω * ((R - 1) / (k * M)))
      + e3 * (-(2 * δ / M) - 2 * ω * ((R - 1) / (M * (M - 1)))))
    (hp2 : p2 = e1 * (ω / (k * (k - 1))) - e2 * (ω / (k * M)) + e3 * (ω / (M * (M - 1)))) (z y : ℚ) :
    2 * (2 * z - k) + e1 * (β + 2 * δ * (z / k) + ω * (y / (k * (k - 1))))
        + e2 * (β + δ * (z / k + (R - z) / M) + ω * (((R - 1) * z - y) / (k * M)))
        + e3 * (β + 2 * δ * ((R - z) / M) + ω * ((R * (R - 1) - 2 * (R - 1) * z + y) / (M * (M - 1))))
        = p0 + p1 * z + p2 * y := by
  have a1 : (R - z) / M = R / M - z / M := sub_div _ _ _
  have a2 : ((R - 1) * z - y) / (k * M) = (R - 1) / (k * M) * z - y / (k * M) := by ring
  have a3 : (R * (R - 1) - 2 * (R - 1) * z + y) / (M * (M - 1))
      = R * (R - 1) / (M * (M - 1)) - 2 * ((R - 1) / (M * (M - 1))) * z + y / (M * (M - 1)) := by ring
  rw [hp0, hp1, hp2, a1, a2, a3]; ring

/-- the expected value -/
lemma algE {k M N R β δ ω : ℚ} (hN : N = k + M) (hk0 : k ≠ 0) (hk1 : k - 1 ≠ 0) (hM0 : M ≠ 0) (hM1 : M - 1 ≠ 0)
    (hN0 : N ≠ 0) (hN1 : N - 1 ≠ 0) {m m2 qb : ℚ} (hm : m * N = k * R)
    (hm2 : m2 * (N * (N - 1)) = k * (k - 1) * (R * (R - 1)))
    (hqb : qb = β + 2 * δ * (R / N) + ω * (R * (R - 1) / (N * (N - 1)))) :
    β + 2 * δ * (m / k) + ω * (m2 / (k * (k - 1))) = qb ∧
    β + δ * (m / k + (R - m) / M) + ω * (((R - 1) * m - m2) / (k * M)) = qb ∧
    β + 2 * δ * ((R - m) / M) + ω * ((R * (R - 1) - 2 * (R - 1) * m + m2) / (M * (M - 1))) = qb := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R * (R - 1) / (N * (N - 1)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = R / N := ⟨_, rfl⟩
  have hR : R = N * u := by rw [hu]; field_simp
  have hRR : R * (R - 1) = N * (N - 1) * ρ := by rw [hρ]; field_simp
  have hRu : (R - 1) * u = (N - 1) * ρ := by
    apply mul_left_cancel₀ hN0
    linear_combination hRR - (R - 1) * hR
  have hmu : m = k * u := by
    apply mul_right_cancel₀ hN0
    rw [hm, hR]; ring
  have hm2r : m2 = k * (k - 1) * ρ := by
    apply mul_right_cancel₀ (mul_ne_zero hN0 hN1)
    rw [hm2, hRR]; ring
  have e1 : m / k = u := by rw [hmu]; field_simp
  have e2 : (R - m) / M = u := by
    rw [div_eq_iff hM0, hmu, hR, hN]; ring
  have e3 : m2 / (k * (k - 1)) = ρ := by rw [hm2r]; field_simp
  have e4 : ((R - 1) * m - m2) / (k * M) = ρ := by
    rw [div_eq_iff (mul_ne_zero hk0 hM0), hm2r, hmu]
    linear_combination k * hRu + k * ρ * hN
  have e5 : (R * (R - 1) - 2 * (R - 1) * m + m2) / (M * (M - 1)) = ρ := by
    rw [div_eq_iff (mul_ne_zero hM0 hM1), hm2r, hmu, hRR]
    have : M = N - k := by rw [hN]; ring
    rw [this]
    linear_combination (-2 * k) * hRu
  rw [e1, e2, e3, e4, e5, hqb, ← hρ, ← hu]
  refine ⟨rfl, by ring, rfl⟩

lemma momU {D k N R es qb m : ℚ} (hD : 5000 ≤ D) (hkD : k ≤ D) (hk : 0 ≤ k) (hN3 : 3 ≤ N)
    (hR1 : N ≤ 6 * R) (hR2 : 6 * R ≤ 5 * N) (he0 : 0 ≤ es) (he : es ≤ N * D) (hmN : m * N = k * R)
    (hqb' : qb * (N * (N - 1)) = - 2 * (2 * R - N)) : 2 * (2 * m - k) + es * qb ≤ 3 * D := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have h1 : 2 * (2 * m - k) * N = 2 * k * (2 * R - N) := by linear_combination 4 * hmN
  have h2 : es * qb * (N * (N - 1)) = - 2 * (2 * R - N) * es := by
    linear_combination es * hqb'
  have hpos : 0 < N * (N - 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have h3 : (2 * (2 * m - k) + es * qb) * (N * (N - 1)) = 2 * (2 * R - N) * (k * (N - 1) - es) := by
    linear_combination (N - 1) * h1 + h2
  rw [h3]
  have hD0 : 0 < D := by linarith
  rcases le_total 0 (2 * R - N) with h | h
  · have a1 : 2 * (2 * R - N) * (k * (N - 1) - es) ≤ 2 * (2 * R - N) * (D * (N - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have := mul_le_mul_of_nonneg_right hkD hN1.le
      linarith
    have a2 : 2 * (2 * R - N) * (D * (N - 1)) ≤ 2 * N * (D * (N - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a3 : 0 ≤ D * (N * (N - 1)) := by positivity
    linarith
  · have a1 : 2 * (2 * R - N) * (k * (N - 1) - es) ≤ 2 * (N - 2 * R) * (N * D) := by
      have b1 : 0 ≤ (N - 2 * R) * (k * (N - 1)) := by
        apply mul_nonneg (by linarith); positivity
      have b2 := mul_le_mul_of_nonneg_left he (show 0 ≤ N - 2 * R by linarith)
      linarith
    have a2 : 2 * (N - 2 * R) * (N * D) ≤ 2 * N * (N * D) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a3 : 0 ≤ D * N * (N - 3) := mul_nonneg (by positivity) (by linarith)
    linarith

lemma varBd {k M N R m m2 va : ℚ} (hk5 : 4687 ≤ k) (hM5 : 4400 ≤ M) (hN : N = k + M)
    (hR1 : N ≤ 6 * R) (hR2 : 6 * R ≤ 5 * N) (hmN : m * N = k * R)
    (hm2N : m2 * (N * (N - 1)) = k * (k - 1) * (R * (R - 1))) (hva : va = m2 + m - m * m) :
    va ≤ k ∧ 1 ≤ 4 * va := by
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hM' : 0 < M := by linarith
  have hk' : 0 < k := by linarith
  have hvaN : va * (N * N * (N - 1)) = k * M * (R * (N - R)) := by
    have e1 : va * (N * N * (N - 1)) = N * (m2 * (N * (N - 1))) + (m * N) * (N * (N - 1)) - (m * N) * (m * N) * (N - 1) := by
      rw [hva]; ring
    rw [e1, hm2N, hmN, hN]; ring
  have hp : 0 < N * N * (N - 1) := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ hp
    rw [hvaN]
    have a1 : 4 * (R * (N - R)) ≤ N * N := by linarith [sq_nonneg (N - 2 * R)]
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ k * M by positivity)
    have a3 : M ≤ N - 1 := by linarith
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ k * (N * N) by positivity)
    have a5 : 0 ≤ k * M * (N * N) := by positivity
    linarith
  · refine le_of_mul_le_mul_right ?_ hp
    rw [mul_assoc 4, hvaN]
    have a1 : 5 * (N * N) ≤ 36 * (R * (N - R)) := by
      linarith [mul_nonneg (show 0 ≤ 6 * R - N by linarith) (show 0 ≤ 5 * N - 6 * R by linarith)]
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ k * M by positivity)
    have a3 : 9 * (N - 1) ≤ 5 * (k * M) := by
      have := mul_le_mul_of_nonneg_right hk5 (show 0 ≤ M by linarith)
      have := mul_le_mul_of_nonneg_left hM5 (show 0 ≤ k by linarith)
      linarith
    have a4 := mul_le_mul_of_nonneg_right a3 (show 0 ≤ N * N by positivity)
    linarith

/-- a quadratic above `L` at four points -/
lemma fourPts {p0 p1 p2 L m m2 va : ℚ} {l t : ℤ} (ht : 0 < t) (h1 : (l:ℚ) ≤ m) (h2 : m ≤ l + 1)
    (hva : va = m2 + m - m * m) (hvU : va ≤ t * t) (hvL : 1 ≤ 4 * va)
    (q1 : L < p0 + p1 * (l:ℚ) + p2 * ((l:ℚ) * (l - 1)))
    (q2 : L < p0 + p1 * ((l:ℚ) + 1) + p2 * (((l:ℚ) + 1) * (l + 1 - 1)))
    (q3 : L < p0 + p1 * ((l:ℚ) - t) + p2 * (((l:ℚ) - t) * (l - t - 1)))
    (q4 : L < p0 + p1 * ((l:ℚ) + 1 + t) + p2 * (((l:ℚ) + 1 + t) * (l + 1 + t - 1))) :
    L < p0 + p1 * m + p2 * m2 := by
  have ht' : (0:ℚ) < t := by exact_mod_cast ht
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = m - l := ⟨_, rfl⟩
  have hm : m = l + θ := by rw [hθ]; ring
  have t0 : 0 ≤ θ := by linarith
  have t1 : θ ≤ 1 := by linarith
  obtain ⟨W, hW⟩ : ∃ W, W = va + θ * θ - θ := ⟨_, rfl⟩
  have hm2 : m2 = W + (l * (l - 1) + 2 * l * θ) := by
    rw [hW, hva, hm]; ring
  have W0 : 0 ≤ W := by rw [hW]; linarith [sq_nonneg (2 * θ - 1)]
  have W1 : W ≤ t * (t + 1) := by
    rw [hW]; have := mul_nonneg t0 (sub_nonneg.2 t1); linarith
  have hA : L < p0 + p1 * m + p2 * (l * (l - 1) + 2 * l * θ) := by
    rcases eq_or_lt_of_le t0 with h | h
    · rw [hm, ← h]; linarith
    · have := mul_lt_mul_of_pos_left q2 h
      have := mul_le_mul_of_nonneg_left q1.le (sub_nonneg.2 t1)
      rw [hm]; linarith
  have hB : L < p0 + p1 * m + p2 * (l * (l - 1) + 2 * l * θ) + p2 * (t * (t + 1)) := by
    have a := mul_lt_mul_of_pos_left q4 (show 0 < θ + t by linarith)
    have b := mul_lt_mul_of_pos_left q3 (show 0 < 1 - θ + t by linarith)
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ 2 * (t:ℚ) + 1 by linarith)
    rw [hm]
    linarith
  rw [hm2]
  rcases le_total 0 p2 with h | h
  · have := mul_nonneg h W0; linarith
  · have := mul_le_mul_of_nonpos_left W1 h; linarith

/-- the numerical end of the argument -/
lemma finishing {D k M N R β δ ω e1 e2 e3 L : ℚ} (hD : 5000 ≤ D) (hk : 15 * D ≤ 16 * k) (hkD : k ≤ D)
    (hN : N = k + M) (hnD : 19 * D ≤ 10 * (N + 1))
    (hR1 : N ≤ 6 * R) (hR2 : 6 * R ≤ 5 * N)
    (hrel : β * (N * (N - 1)) + 2 * δ * (R * (N - 1)) + ω * (R * (R - 1)) = - 2 * (2 * R - N))
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (he3 : 0 ≤ e3) (he : e1 + e2 + e3 ≤ N * D)
    (hL : 5000 * L ≥ 19999 * D)
    (hval : ∀ z : ℤ, D + 32 < 32 * (z:ℚ) → D + 32 < 32 * (k - z) → (z:ℚ) ≤ R → k - z ≤ N - R →
      L < 2 * (2 * z - k) + e1 * (β + 2 * δ * (z / k) + ω * (z * (z - 1) / (k * (k - 1))))
        + e2 * (β + δ * (z / k + (R - z) / M) + ω * (z * (R - z) / (k * M)))
        + e3 * (β + 2 * δ * ((R - z) / M) + ω * ((R - z) * (R - z - 1) / (M * (M - 1))))) : False := by
  have hk5 : 4687 ≤ k := by linarith
  have hM5 : 4400 ≤ M := by linarith
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  have hM0 : M ≠ 0 := by linarith
  have hM1 : M - 1 ≠ 0 := by linarith
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  obtain ⟨p0, hp0⟩ : ∃ p, p = -2 * k + e1 * β + e2 * (β + δ * (R / M))
      + e3 * (β + 2 * δ * (R / M) + ω * (R * (R - 1) / (M * (M - 1)))) := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p, p = 4 + e1 * (2 * δ / k) + e2 * (δ * (1 / k - 1 / M) + ω * ((R - 1) / (k * M)))
      + e3 * (-(2 * δ / M) - 2 * ω * ((R - 1) / (M * (M - 1)))) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p, p = e1 * (ω / (k * (k - 1))) - e2 * (ω / (k * M)) + e3 * (ω / (M * (M - 1))) := ⟨_, rfl⟩
  have hq : ∀ z : ℚ, 2 * (2 * z - k) + e1 * (β + 2 * δ * (z / k) + ω * (z * (z - 1) / (k * (k - 1))))
        + e2 * (β + δ * (z / k + (R - z) / M) + ω * (z * (R - z) / (k * M)))
        + e3 * (β + 2 * δ * ((R - z) / M) + ω * ((R - z) * (R - z - 1) / (M * (M - 1))))
        = p0 + p1 * z + p2 * (z * (z - 1)) := by
    intro z
    rw [← algQ hk0 hk1 hM0 hM1 hp0 hp1 hp2 z (z * (z - 1)), show z * (R - z) = (R - 1) * z - z * (z - 1) by ring,
      show (R - z) * (R - z - 1) = R * (R - 1) - 2 * (R - 1) * z + z * (z - 1) by ring]
  simp only [hq] at hval
  -- the first two factorial moments
  obtain ⟨m, hm⟩ : ∃ m, m = k * R / N := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = k * (k - 1) * (R * (R - 1)) / (N * (N - 1)) := ⟨_, rfl⟩
  have hmN : m * N = k * R := by rw [hm]; field_simp
  have hm2N : m2 * (N * (N - 1)) = k * (k - 1) * (R * (R - 1)) := by rw [hm2]; field_simp
  obtain ⟨qb, hqb⟩ : ∃ q, q = - 2 * (2 * R - N) / (N * (N - 1)) := ⟨_, rfl⟩
  have hqb' : qb * (N * (N - 1)) = - 2 * (2 * R - N) := by rw [hqb]; field_simp
  have hqb2 : qb = β + 2 * δ * (R / N) + ω * (R * (R - 1) / (N * (N - 1))) := by
    rw [hqb, ← hrel]; field_simp
  obtain ⟨E1, E2, E3⟩ := algE (β := β) (δ := δ) (ω := ω) hN hk0 hk1 hM0 hM1 hN0.ne' hN1.ne' hmN hm2N hqb2
  have hE : p0 + p1 * m + p2 * m2 = 2 * (2 * m - k) + (e1 + e2 + e3) * qb := by
    rw [← algQ hk0 hk1 hM0 hM1 hp0 hp1 hp2 m m2, E1, E2, E3]; ring
  have hEup : p0 + p1 * m + p2 * m2 ≤ 3 * D := by
    rw [hE]
    exact momU hD hkD (by linarith) (by linarith) hR1 hR2 (by linarith) he hmN hqb'
  -- bounds for `m`
  have hm6 : k ≤ 6 * m := by
    have : k * N ≤ 6 * m * N := by
      have := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ k by linarith); linarith
    exact le_of_mul_le_mul_right this hN0
  have hm56 : 6 * m ≤ 5 * k := by
    have : 6 * m * N ≤ 5 * k * N := by
      have := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ k by linarith); linarith
    exact le_of_mul_le_mul_right this hN0
  have hMk : 8 * k ≤ 9 * M := by linarith
  have hRm : 2 * k ≤ 15 * (R - m) := by
    have h1 : (R - m) * N = R * M := by rw [sub_mul, hmN, hN]; ring
    have h2 : N * M ≤ 6 * R * M := mul_le_mul_of_nonneg_right hR1 (by linarith)
    have h3 : N * M ≤ 6 * (R - m) * N := by linarith
    have h4 : M ≤ 6 * (R - m) := le_of_mul_le_mul_right (by linarith) hN0
    linarith
  have hBm : 2 * k ≤ 15 * (N - R - (k - m)) := by
    have h1 : (N - R - (k - m)) * N = (N - R) * M := by
      have : (k - m) * N = k * (N - R) := by rw [sub_mul, hmN]; ring
      rw [sub_mul, this, hN]; ring
    have h2 : N * M ≤ 6 * (N - R) * M := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : N * M ≤ 6 * (N - R - (k - m)) * N := by linarith
    have h4 : M ≤ 6 * (N - R - (k - m)) := le_of_mul_le_mul_right (by linarith) hN0
    linarith
  -- the variance
  obtain ⟨va, hva⟩ : ∃ va, va = m2 + m - m * m := ⟨_, rfl⟩
  obtain ⟨hvaU, hvaL⟩ := varBd hk5 hM5 hN hR1 hR2 hmN hm2N hva
  -- the four integer points
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℤ, 0 < t ∧ k ≤ t * t ∧ 60 * (t : ℚ) ≤ k := by
    obtain ⟨t0, h0⟩ : ∃ t0 : ℕ, t0 = Nat.sqrt ⌈k⌉₊ := ⟨_, rfl⟩
    have h1 := Nat.sqrt_le' ⌈k⌉₊
    have h2 := Nat.lt_succ_sqrt' ⌈k⌉₊
    rw [← h0] at h1 h2
    have h3 : ((t0:ℚ)) ^ 2 ≤ ⌈k⌉₊ := by exact_mod_cast h1
    have h4 : (⌈k⌉₊ : ℚ) < ((t0:ℚ) + 1) ^ 2 := by exact_mod_cast h2
    have h5 := Nat.le_ceil k
    have h6 := Nat.ceil_lt_add_one (show 0 ≤ k by linarith)
    refine ⟨t0 + 1, by positivity, by push_cast; linarith, ?_⟩
    push_cast
    have h7 : (0:ℚ) ≤ t0 := by positivity
    have h8 : (68:ℚ) ≤ t0 := by
      by_contra hh
      push Not at hh
      have : t0 < 68 := by exact_mod_cast hh
      have : (t0:ℚ) + 1 ≤ 68 := by exact_mod_cast this
      have := mul_le_mul this this (by linarith) (by norm_num)
      linarith
    by_contra hh
    push Not at hh
    have := mul_nonneg (sub_nonneg.2 h8) h7
    linarith
  have fl1 := Int.floor_le m
  have fl2 := (Int.lt_floor_add_one m).le
  have pt : ∀ z : ℤ, m - 1 - t ≤ z → (z:ℚ) ≤ m + 1 + t → L < p0 + p1 * z + p2 * (z * (z - 1)) := by
    intro z z1 z2
    exact hval z (by linarith) (by linarith) (by linarith) (by linarith)
  have ht' : (0:ℚ) < t := by exact_mod_cast ht0
  have := fourPts (p0 := p0) (p1 := p1) (p2 := p2) (L := L) ht0 fl1 fl2 hva (by linarith) hvaL
    (pt _ (by linarith) (by linarith))
    (by have := pt (⌊m⌋ + 1) (by push_cast; linarith) (by push_cast; linarith); push_cast at this; exact this)
    (by have := pt (⌊m⌋ - t) (by push_cast; linarith) (by push_cast; linarith); push_cast at this; exact this)
    (by have := pt (⌊m⌋ + 1 + t) (by push_cast; linarith) (by push_cast; linarith); push_cast at this; exact this)
  linarith

lemma row_Er {C : V → V → ℤ} (hC : Col C) (a : V) :
    ((∑ p, C a p : ℤ) : ℚ) = 2 * (∑ p, Er C a p) - ((Fintype.card V : ℚ) - 1) := by
  have : ∀ p, (C a p : ℚ) = 2 * Er C a p - (if p = a then 0 else 1) := by
    intro p
    unfold Er
    by_cases h : p = a
    · subst h; simp [hC.diag]
    · rcases hC.pm a p (Ne.symm h) with h' | h' <;> simp [h', h] <;> norm_num
  push_cast
  simp only [this, sum_sub_distrib, ← mul_sum]
  have : ∑ p : V, (if p = a then (0:ℚ) else 1) = (Fintype.card V : ℚ) - 1 := by
    have : ∀ y : V, (if y = a then (0:ℚ) else 1) = 1 - (if y = a then 1 else 0) := by
      intro y; split_ifs <;> norm_num
    simp only [this, sum_sub_distrib]; simp
  rw [this]

lemma largeFinish {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D)
    (hD : 5000 ≤ D) (hbal : ∑ i, ∑ j, C i j = 0) (hbig : ∀ g, 19999 * D < 5000 * |TT A C g|)
    (hn : 19 * D ≤ 10 * Fintype.card V) {x a : V} (hk : 15 * D ≤ 16 * dg A x)
    (ha : |3 * ∑ p, C a p| ≤ 2 * ((Fintype.card V : ℤ) - 1))
    (hpos : ∀ g : Perm V, g x = a → D + 32 < 32 * rr A C x a g → D + 32 < 32 * (dg A x - rr A C x a g) →
      0 < TT A C g) : False := by
  obtain ⟨β, δ, ω, hF, hrel⟩ := hostAvg hC hbal a
  have hrow := row_Er hC a
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ p, Er C a p := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℚ, N = (Fintype.card V : ℚ) - 1 := ⟨_, rfl⟩
  simp only [← hR, ← hN] at hrel hrow
  have hkD := hd x
  have hDq : (5000:ℚ) ≤ D := by exact_mod_cast hD
  have hkq : (15:ℚ) * D ≤ 16 * (dg A x : ℤ) := by exact_mod_cast hk
  have hkDq : ((dg A x : ℤ) : ℚ) ≤ D := by exact_mod_cast hkD
  have hnq : (19:ℚ) * D ≤ 10 * (Fintype.card V : ℚ) := by exact_mod_cast hn
  have haq := abs_le.1 ha
  have ha1 : -(2 * N) ≤ 3 * (2 * R - N) := by
    rw [← hrow, hN]; exact_mod_cast haq.1
  have ha2 : 3 * (2 * R - N) ≤ 2 * N := by
    rw [← hrow, hN]; exact_mod_cast haq.2
  have w0 : ∀ i j, 0 ≤ wx A x i j := by
    intro i j; unfold wx
    split_ifs
    · exact le_rfl
    · rcases hA.zo i j with h | h <;> simp [h]
  have a0 : ∀ i, (0:ℚ) ≤ A x i ∧ (0:ℚ) ≤ 1 - A x i := by
    intro i; rcases hA.zo x i with h | h <;> simp [h]
  refine finishing (D := D) (k := (dg A x : ℤ)) (M := N - (dg A x : ℤ)) (N := N) (R := R) (β := β) (δ := δ) (ω := ω)
    (e1 := ∑ i, ∑ j, wx A x i j * (A x i * A x j))
    (e2 := ∑ i, ∑ j, wx A x i j * (A x i * (1 - A x j) + (1 - A x i) * A x j))
    (e3 := ∑ i, ∑ j, wx A x i j * ((1 - A x i) * (1 - A x j)))
    (L := 19999 * D / 5000) hDq hkq hkDq (by ring) (by rw [hN]; linarith) (by linarith) (by linarith) hrel
    ?_ ?_ ?_ ?_ (by linarith) ?_
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (w0 i j) (mul_nonneg (a0 i).1 (a0 j).1)
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (w0 i j)
      (add_nonneg (mul_nonneg (a0 i).1 (a0 j).2) (mul_nonneg (a0 i).2 (a0 j).1))
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (w0 i j) (mul_nonneg (a0 i).2 (a0 j).2)
  · simp only [← sum_add_distrib]
    have e : ∀ i j, wx A x i j * (A x i * A x j) + wx A x i j * (A x i * (1 - A x j) + (1 - A x i) * A x j)
        + wx A x i j * ((1 - A x i) * (1 - A x j)) = wx A x i j := by intro i j; ring
    simp only [e]
    have e2 : N * D = ∑ i : V, (if i = x then (0:ℚ) else D) := by
      have : ∀ y : V, (if y = x then (0:ℚ) else D) = D - (if y = x then (D:ℚ) else 0) := by
        intro y; split_ifs <;> ring
      simp only [this, sum_sub_distrib]; simp [hN]; ring
    rw [e2]
    refine sum_le_sum fun i _ => ?_
    by_cases h : i = x
    · simp [h, wx]
    · rw [if_neg h]
      have h1 : ((dg A i : ℤ) : ℚ) ≤ D := by exact_mod_cast hd i
      refine le_trans ?_ h1
      unfold dg; push_cast
      refine sum_le_sum fun j _ => ?_
      unfold wx
      split_ifs
      · rcases hA.zo i j with h | h <;> simp [h]
      · exact le_rfl
  · intro z z1 z2 z3 z4
    have z1' : D + 32 < 32 * z := by exact_mod_cast z1
    have z2' : D + 32 < 32 * (dg A x - z) := by exact_mod_cast z2
    have z3' : 2 * z ≤ (Fintype.card V : ℤ) - 1 + ∑ p, C a p := by
      have : (2:ℚ) * z ≤ (Fintype.card V : ℚ) - 1 + ((∑ p, C a p : ℤ) : ℚ) := by rw [hrow, ← hN]; linarith
      exact_mod_cast this
    have z4' : 2 * (dg A x - z) ≤ (Fintype.card V : ℤ) - 1 - ∑ p, C a p := by
      have : (2:ℚ) * ((dg A x : ℤ) - z) ≤ (Fintype.card V : ℚ) - 1 - ((∑ p, C a p : ℤ) : ℚ) := by
        rw [hrow, ← hN]; linarith
      exact_mod_cast this
    obtain ⟨g0, g1, g2⟩ := attain hA hC (x := x) (a := a) (r := z) (by omega) (by omega) z3' z4'
    refine guestAvg hA hC hF g1 (by rw [g2]) rfl (by rw [hN]) hR (by linarith) (by rw [hN]; linarith) ?_
    intro g hg hr
    have hr' : rr A C x a g = z := by exact_mod_cast hr
    have hp := hpos g hg (by omega) (by omega)
    have hb := hbig g
    rw [abs_of_pos hp] at hb
    have hb' : (19999:ℚ) * D < 5000 * (TT A C g : ℤ) := by exact_mod_cast hb
    linarith

lemma sum_TT {A C : V → V → ℤ} (hA : Adj A) (hC : Col C) (hbal : ∑ i, ∑ j, C i j = 0) :
    ∑ g : Perm V, TT A C g = 0 := by
  have h := avg2 (fun _ : V => ()) (fun i j => (C i j : ℚ)) (fun i j => (A i j : ℚ)) (by simp [hA.diag]) id
    Function.injective_id
  have h0 : FF (fun _ : V => ()) (fun i j => (C i j : ℚ)) () () = 0 := by
    have : ∑ p ∈ PP (fun _ : V => ()) () (), (C p.1 p.2 : ℚ) = 0 := by
      have e : ∑ p : V × V, (C p.1 p.2 : ℚ) = 0 := by
        rw [Fintype.sum_prod_type]; exact_mod_cast hbal
      rw [← e]
      refine sum_subset (subset_univ _) fun p _ hp => ?_
      simp only [PP, mem_filter, mem_univ, true_and, and_true, not_not] at hp
      simp [hp, hC.diag]
    rw [FF, this, zero_div]
  have hG : Gam (fun _ : V => ()) = univ := by ext; simp [Gam]
  rw [hG] at h
  simp only [id, h0, mul_zero, sum_const_zero] at h
  have : ((∑ g : Perm V, TT A C g : ℤ) : ℚ) = 0 := by
    rw [← h]; unfold TT; push_cast; rfl
  exact_mod_cast this

theorem core {A C : V → V → ℤ} {D : ℤ} (hA : Adj A) (hC : Col C) (hd : ∀ i, dg A i ≤ D)
    (hD : 1 ≤ D) (hbal : ∑ i, ∑ j, C i j = 0) : ∃ g, 5000 * |TT A C g| ≤ 19999 * D := by
  by_contra hcon
  push Not at hcon
  have hbig := hcon
  have h0 : ∀ g, TT A C g ≠ 0 := by
    intro g h; have := hbig g; rw [h] at this; simp at this; omega
  have hs := sum_TT hA hC hbal
  obtain ⟨g1, -, h1⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hs ⟨1, mem_univ _, h0 1⟩
  obtain ⟨g2, -, h2⟩ := exists_pos_of_sum_zero_of_exists_nonzero (s := univ) (fun g => - TT A C g)
    (by rw [sum_neg_distrib, hs, neg_zero]) ⟨1, mem_univ _, neg_ne_zero.2 (h0 1)⟩
  obtain ⟨g, u, v, hcr⟩ := exists_crit h1 (by linarith : TT A C g2 < 0) h0
  have huv := hcr.1
  obtain ⟨w, hwu, hwv⟩ : ∃ w, w ≠ u ∧ w ≠ v := by
    by_contra hh
    push Not at hh
    have hun : (univ : Finset V) = {u, v} := by
      ext y; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      by_cases hy : y = u
      · exact Or.inl hy
      · exact Or.inr (hh y hy)
    rw [hun, sum_pair huv, sum_pair huv, sum_pair huv, hC.diag, hC.diag, hC.symm v u] at hbal
    have := hC.pm u v huv
    omega
  have hn3 : 3 ≤ Fintype.card V := by
    have : ({u, v, w} : Finset V).card = 3 := card_eq_three.2 ⟨u, v, w, huv, hwu.symm, hwv.symm, rfl⟩
    rw [← this]; exact card_le_univ _
  rcases lt_or_ge D 5000 with hDs | hDl
  · have hbig4 : ∀ g, 4 * D ≤ |TT A C g| := fun g => by have := hbig g; omega
    obtain ⟨C', g', hC', hcr', hc'⟩ := wlog_neg hC hcr
    have hbig' : ∀ g, 4 * D ≤ |TT A C' g| := by
      rcases hC' with rfl | rfl
      · exact hbig4
      · intro g; rw [TT_neg, abs_neg]; exact hbig4 g
    have hbal' : ∑ i, ∑ j, C' i j = 0 := by
      rcases hC' with rfl | rfl
      · exact hbal
      · simp [hbal]
    have hCC : Col C' := by
      rcases hC' with rfl | rfl
      · exact hC
      · exact hC.neg
    rcases lt_or_ge D 2 with hD2 | hD2
    · have hD1 : D = 1 := by omega
      subst hD1
      have hc'' : C' (g' v) (g' u) = -1 := by rw [hCC.symm]; exact hc'
      obtain ⟨-, -, p3, p4, -⟩ := pairE hA hCC hd le_rfl hbig' hcr' hwu hwv
      refine exactOne hA hCC hd hbal' hbig' hcr' hc' fun i => ?_
      by_cases hi : i = u
      · rw [hi]; exact p3
      by_cases hj : i = v
      · rw [hj]; exact p4
      rcases hA.zo u i with q1 | q1
      · rcases hA.zo v i with q2 | q2
        · exact (farE hA hCC hd le_rfl hbig' hcr' hi hj q1 q2).1
        · exact (nbrE hA hCC hd le_rfl hbig' hcr'.symm hc'' hi q2).2.2.1
      · exact (nbrE hA hCC hd le_rfl hbig' hcr' hc' hj q1).2.2.1
    · exact exactBig hA hCC hd hD2 hn3 hbig' hcr' hc'
  · obtain ⟨-, q1, -, q2⟩ := largeCrit hA hC hd hDl hbig hcr hwu hwv
    obtain ⟨a, ha⟩ := balancedVertex hC hbal (by omega)
    have hk : 15 * D ≤ 16 * dg A u := by
      have : |Sw A C g u| ≤ dg A u := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        have := hC.abs_le (g u) (g y)
        rw [abs_mul]
        rcases hA.zo u y with h | h <;> simp [h, this]
      omega
    by_cases hex : ∃ g1 : Perm V, g1 u = a ∧ D + 32 < 32 * rr A C u a g1 ∧
        D + 32 < 32 * (dg A u - rr A C u a g1) ∧ 0 < TT A C g1
    · obtain ⟨g1, r1, r2, r3, r4⟩ := hex
      exact largeFinish hA hC hd hDl hbal hbig q2 hk ha fun g2 s1 s2 s3 =>
        sameSign hA hC hd hDl hn3 hbig g2 s1 s2 s3 _ g1 rfl r1 (by omega) (by omega) r4
    · push Not at hex
      refine largeFinish (C := fun i j => - C i j) hA hC.neg hd hDl (by simp [hbal])
        (fun g => by rw [TT_neg, abs_neg]; exact hbig g) q2 hk (x := u) (a := a)
        (by rw [sum_neg_distrib, mul_neg, abs_neg]; exact ha) fun g2 s1 s2 s3 => ?_
      have t1 := Sw_rr hA hC s1
      have t2 := Sw_rr hA hC.neg s1
      have t3 : Sw A (fun i j => - C i j) g2 u = - Sw A C g2 u := by simp [Sw]
      have := hex g2 s1 (by omega) (by omega)
      rw [TT_neg]
      have := h0 g2
      omega
end

/-! ### The statement -/

open Classical in
/-- The sum `c(G)` of the colours of the edges of a graph `G` on the vertices of `K_n`. -/
noncomputable def colourSum {n : ℕ} (c : Sym2 (Fin n) → ℤ) (G : SimpleGraph (Fin n)) : ℤ :=
  ∑ e ∈ G.edgeFinset, c e

/-- `c` is a balanced colouring of the edges of `K_n` with the colours `-1` and `+1`: every edge of `K_n`
gets the colour `-1` or `+1`, and the colours of all edges of `K_n` sum to `0`.
(Values of `c` on the diagonal of `Sym2 (Fin n)`, which are not edges, are irrelevant.) -/
def IsBalancedColouring {n : ℕ} (c : Sym2 (Fin n) → ℤ) : Prop :=
  (∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet, c e = -1 ∨ c e = 1) ∧ colourSum c (⊤ : SimpleGraph (Fin n)) = 0

open Classical in
/-- Question 4.2 of L. Hollom, A. Mond, J. Portier, "Almost colour-balanced spanning forests in complete graphs"
(arXiv:2410.06148), answered in the affirmative: there is a universal constant `α < 2` such that for every graph `H`
on `n` vertices with maximum degree `Δ` and every balanced colouring `c : E(K_n) → {-1, +1}` there is a copy `H'` of
`H` in `K_n` with `|c(H')| ≤ α Δ`. (The paper prints `c(F') ≤ α Δ`; the absolute value is what is meant, and
it gives the stronger statement.) -/
def Statement : Prop :=
  ∃ α : ℝ, α < 2 ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → ℤ), IsBalancedColouring c →
    ∃ H' : SimpleGraph (Fin n), Nonempty (H ≃g H') ∧ |(colourSum c H' : ℝ)| ≤ α * H.maxDegree

open Classical in
lemma two_colourSum {n : ℕ} (c : Sym2 (Fin n) → ℤ) (G : SimpleGraph (Fin n)) :
    ∑ i, ∑ j, (if G.Adj i j then c s(i, j) else 0) = 2 * colourSum c G := by
  have h1 : ∑ d : G.Dart, c d.edge = 2 * colourSum c G := by
    rw [colourSum, mul_sum, ← sum_fiberwise_of_maps_to (s := univ) (t := G.edgeFinset) (g := fun d : G.Dart => d.edge)
      (fun d _ => by simpa using d.edge_mem)]
    refine sum_congr rfl fun e he => ?_
    rw [sum_congr rfl (g := fun _ => c e) fun d hd => by rw [(mem_filter.1 hd).2], sum_const,
      G.dart_edge_fiber_card e (by simpa using he)]
    simp
  rw [← h1, ← sum_product', univ_product_univ, ← sum_filter]
  symm
  refine sum_bij (fun (d : G.Dart) _ => d.toProd) (fun d _ => by simpa using d.adj)
    (fun d _ d' _ h => SimpleGraph.Dart.ext _ _ h) (fun p hp => ⟨⟨p, by simpa using hp⟩, mem_univ _, rfl⟩) (fun d _ => rfl)

/-- The answer is yes; the proof gives `α = 2 - 1/10000`. -/
theorem solution : Statement := by
  classical
  refine ⟨19999 / 10000, by norm_num, fun n H c hc => ?_⟩
  obtain ⟨hc1, hc2⟩ := hc
  let A : Fin n → Fin n → ℤ := fun i j => if H.Adj i j then 1 else 0
  let C : Fin n → Fin n → ℤ := fun i j => if (⊤ : SimpleGraph (Fin n)).Adj i j then c s(i, j) else 0
  have hA : Adj A := ⟨fun i j => by simp [A, H.adj_comm], fun i => by simp [A], fun i j => by
    by_cases h : H.Adj i j <;> simp [A, h]⟩
  have hC : Col C := by
    refine ⟨fun i j => ?_, fun i => by simp [C], fun i j hij => ?_⟩
    · simp only [C, SimpleGraph.adj_comm _ i j, Sym2.eq_swap (a := i) (b := j)]
    · have h : (⊤ : SimpleGraph (Fin n)).Adj i j := by simpa using hij
      have := hc1 s(i, j) h
      simp only [C, if_pos h]
      exact this.symm
  have hbal : ∑ i, ∑ j, C i j = 0 := by
    have h := two_colourSum c (⊤ : SimpleGraph (Fin n))
    rw [hc2, mul_zero] at h
    convert h
  have hdeg : ∀ i, dg A i = H.degree i := by
    intro i
    simp only [dg, A]
    rw [← sum_filter, sum_const, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp
  have hTT : ∀ g : Perm (Fin n), TT A C g = 2 * colourSum c (H.map g.toEmbedding) := by
    intro g
    rw [← two_colourSum]
    symm
    refine (Equiv.sum_comp g _).symm.trans ?_
    refine sum_congr rfl fun i _ => ?_
    refine (Equiv.sum_comp g _).symm.trans ?_
    refine sum_congr rfl fun j _ => ?_
    have h1 : (H.map g.toEmbedding).Adj (g i) (g j) ↔ H.Adj i j :=
      SimpleGraph.map_adj_apply (f := g.toEmbedding)
    by_cases h : H.Adj i j
    · have hne : g i ≠ g j := g.injective.ne h.ne
      rw [if_pos (h1.2 h)]
      simp [A, C, h, hne]
    · rw [if_neg (fun hh => h (h1.1 hh))]
      simp [A, h]
  rcases Nat.eq_zero_or_pos H.maxDegree with h0 | h0
  · refine ⟨H, ⟨SimpleGraph.Iso.refl⟩, ?_⟩
    have hz : TT A C 1 = 0 := by
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      have : ¬ H.Adj i j := by
        intro h
        have h2 := H.degree_le_maxDegree i
        have h3 : 0 < H.degree i := (H.degree_pos_iff_exists_adj i).2 ⟨j, h⟩
        omega
      simp [A, this]
    have hb : colourSum c H = 0 := by
      have := two_colourSum c H
      have h4 : ∑ i, ∑ j, (if H.Adj i j then c s(i, j) else 0) = 0 := by
        refine Eq.trans ?_ hz
        unfold TT
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : H.Adj i j
        · simp [A, C, h, h.ne]
        · simp [A, h]
      omega
    rw [hb, h0]; simp
  · obtain ⟨g, hg⟩ := core hA hC (D := H.maxDegree)
      (fun i => by rw [hdeg]; exact_mod_cast H.degree_le_maxDegree i) (by exact_mod_cast h0) hbal
    refine ⟨H.map g.toEmbedding, ⟨SimpleGraph.Iso.map g H⟩, ?_⟩
    rw [hTT, abs_mul] at hg
    have hg' : (5000:ℝ) * (|(2:ℝ)| * |(colourSum c (H.map g.toEmbedding) : ℝ)|) ≤ 19999 * H.maxDegree := by
      exact_mod_cast hg
    rw [abs_two] at hg'
    linarith

end Swarm
