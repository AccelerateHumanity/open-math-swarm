-- UNFINISHED: does not compile (3 errors left). Stopped because the conjecture was already proved; see result.json.
import Mathlib

open Finset Pointwise

namespace Swarm

/-- The polar preorder polytope `R^∨_τ` of a finite preorder `τ` on the ground set `E`: the convex
hull in `ℝ^E` of the negative standard basis vectors `-e_i`, `i ∈ E`, and the indicator vectors
`1_I` of the nonempty order ideals `I` of `τ`. An order ideal is a subset `I` such that `j ∈ I` and
`i ≤ j` imply `i ∈ I`, that is, a lower set. -/
def polarPolytope (E : Type) [Fintype E] [DecidableEq E] [Preorder E] : Set (E → ℝ) :=
  convexHull ℝ
    ({v | ∃ i : E, v = -Pi.single i (1 : ℝ)} ∪
      {v | ∃ I : Set E, I.Nonempty ∧ IsLowerSet I ∧ v = I.indicator (fun _ => (1 : ℝ))})

/-- The number of lattice points `#(m R^∨_τ ∩ ℤ^E)` of the `m`-th dilate of `R^∨_τ`. -/
noncomputable def latticeCount (E : Type) [Fintype E] [DecidableEq E] [Preorder E] (m : ℕ) : ℕ :=
  Set.ncard {x : E → ℤ | (fun i => (x i : ℝ)) ∈ (m : ℝ) • polarPolytope E}

/-- The Ehrhart series `∑_{m ≥ 0} #(m R^∨_τ ∩ ℤ^E) t^m`, a formal power series. -/
noncomputable def ehrhartSeries (E : Type) [Fintype E] [DecidableEq E] [Preorder E] :
    PowerSeries ℤ :=
  PowerSeries.mk fun m => (latticeCount E m : ℤ)

/-- The `h^*`-polynomial `h^*_τ(t)` of `R^∨_τ`, defined by
`∑_{m ≥ 0} #(m R^∨_τ ∩ ℤ^E) t^m = h^*_τ(t) / (1 - t)^(|E| + 1)`, i.e. the product of the Ehrhart
series with `(1 - t)^(|E| + 1)`. It is recorded as a formal power series; that only finitely many
of its coefficients are nonzero is Ehrhart's theorem and is not needed. -/
noncomputable def hStar (E : Type) [Fintype E] [DecidableEq E] [Preorder E] : PowerSeries ℤ :=
  (1 - PowerSeries.X) ^ (Fintype.card E + 1) * ehrhartSeries E

/-- **Conjecture 6.2 of C. A. Athanasiadis and F. Chapoton, "Polytopes and posets associated to
preorders", arXiv:2605.26916** (Conjecture 5.1 of C. Luo, arXiv:2609.28507). For every finite
preorder `τ`, the polytopes `R^∨_τ` and `R^∨_{τ^op}` have the same `h^*`-polynomial, where `τ^op`
is the opposite preorder (`i ≤ j` in `τ^op` if and only if `j ≤ i` in `τ`), here the order dual
`Eᵒᵈ`. -/
def Statement : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] [Preorder E], hStar E = hStar Eᵒᵈ

section Combinatorics

variable {E : Type} [Fintype E] (r : E → E → Prop)

open Classical in
/-- The least nonnegative order-reversing majorant of an integer vector. -/
noncomputable def hat (x : E → ℤ) (i : E) : ℕ :=
  (univ.filter fun j => r i j).sup fun j => (x j).toNat

/-- The difference between the majorant and the vector. -/
noncomputable def gap (x : E → ℤ) (i : E) : ℕ := ((hat r x i : ℤ) - x i).toNat

/-- The largest positive coordinate (or zero). -/
def top (x : E → ℤ) : ℕ := univ.sup fun j => (x j).toNat

/-- The gauge of `R^∨_τ` on integer vectors. -/
noncomputable def gauge (x : E → ℤ) : ℕ := top x + ∑ i, gap r x i

open Classical in
/-- The majorant of the image vector. -/
noncomputable def newHat (m : ℕ) (x : E → ℤ) (i : E) : ℕ :=
  (univ.filter fun j => r j i ∧ gap r x j = 0).sup
    fun j => (m - ∑ a, gap r x a) - (x j).toNat

/-- The bijection from the lattice points of `m R^∨_τ` to those of `m R^∨_{τ^op}`. -/
noncomputable def psi (m : ℕ) (x : E → ℤ) (i : E) : ℤ := (newHat r m x i : ℤ) - gap r x i

variable {r}

lemma toNat_le_hat {x : E → ℤ} {i j : E} (h : r i j) : (x j).toNat ≤ hat r x i := by
  classical
  exact Finset.le_sup (f := fun j => (x j).toNat) (by simp [h])

lemma hat_le {x : E → ℤ} {i : E} {n : ℕ} (h : ∀ j, r i j → (x j).toNat ≤ n) : hat r x i ≤ n := by
  classical
  exact Finset.sup_le (by simpa using h)

lemma toNat_le_top (x : E → ℤ) (j : E) : (x j).toNat ≤ top x :=
  Finset.le_sup (f := fun j => (x j).toNat) (mem_univ j)

lemma top_le {x : E → ℤ} {n : ℕ} (h : ∀ j, (x j).toNat ≤ n) : top x ≤ n :=
  Finset.sup_le (by simpa using h)

lemma cast_gap (hr : ∀ a, r a a) (x : E → ℤ) (i : E) : (gap r x i : ℤ) = hat r x i - x i := by
  have h := toNat_le_hat (x := x) (hr i)
  unfold gap; omega

lemma hat_anti (ht : ∀ a b c, r a b → r b c → r a c) (x : E → ℤ) {i j : E} (h : r i j) :
    hat r x j ≤ hat r x i :=
  hat_le fun k hk => toNat_le_hat (ht _ _ _ h hk)

lemma le_newHat {m : ℕ} {x : E → ℤ} {i j : E} (h : r j i) (hj : gap r x j = 0) :
    (m - ∑ a, gap r x a) - (x j).toNat ≤ newHat r m x i := by
  classical
  exact Finset.le_sup (f := fun j => (m - ∑ a, gap r x a) - (x j).toNat) (by simp [h, hj])

lemma newHat_le {m : ℕ} {x : E → ℤ} {i : E} {n : ℕ}
    (h : ∀ j, r j i → gap r x j = 0 → (m - ∑ a, gap r x a) - (x j).toNat ≤ n) :
    newHat r m x i ≤ n := by
  classical
  exact Finset.sup_le (by simpa using h)

/-- At a point where the gap vanishes, the new majorant is the reflected coordinate. -/
lemma newHat_eq (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) (m : ℕ) (x : E → ℤ)
    {i : E} (hi : gap r x i = 0) :
    newHat r m x i = (m - ∑ a, gap r x a) - (x i).toNat := by
  refine le_antisymm (newHat_le fun j hj hj0 => ?_) (le_newHat (hr i) hi)
  have h1 := cast_gap hr x i
  have h2 := cast_gap hr x j
  have h3 := hat_anti ht x hj
  omega

/-- `newHat` is the majorant of `psi` for the opposite relation. -/
lemma hat_psi (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) (m : ℕ) (x : E → ℤ) (i : E) :
    hat (fun a b => r b a) (psi r m x) i = newHat r m x i := by
  apply le_antisymm
  · refine hat_le fun j hj => ?_
    have h1 : newHat r m x j ≤ newHat r m x i :=
      newHat_le fun k hk hk0 => le_newHat (ht _ _ _ hk hj) hk0
    unfold psi; omega
  · refine newHat_le fun j hj hj0 => ?_
    have h1 : (psi r m x j).toNat ≤ hat (fun a b => r b a) (psi r m x) i := toNat_le_hat hj
    have h2 := newHat_eq hr ht m x hj0
    unfold psi at h1 ⊢
    rw [hj0, h2] at h1
    simpa using h1

lemma gap_psi (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) (m : ℕ) (x : E → ℤ) :
    gap (fun a b => r b a) (psi r m x) = gap r x := by
  funext i
  have h := cast_gap (r := fun a b => r b a) hr (psi r m x) i
  rw [hat_psi hr ht] at h
  unfold psi at h ⊢
  omega

lemma gauge_psi (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) {m : ℕ} {x : E → ℤ}
    (hx : gauge r x ≤ m) : gauge (fun a b => r b a) (psi r m x) ≤ m := by
  have h1 : top (psi r m x) ≤ m - ∑ a, gap r x a := by
    refine top_le fun j => ?_
    have : newHat r m x j ≤ m - ∑ a, gap r x a := newHat_le fun _ _ _ => Nat.sub_le _ _
    unfold psi; omega
  unfold gauge at hx ⊢
  rw [gap_psi hr ht]
  omega

lemma psi_psi (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) {m : ℕ} {x : E → ℤ}
    (hx : gauge r x ≤ m) : psi (fun a b => r b a) m (psi r m x) = x := by
  have hg := gap_psi hr ht m x
  have key : ∀ j, gap r x j = 0 →
      (m - ∑ a, gap r x a) - (psi r m x j).toNat = (x j).toNat := by
    intro j hj
    have h1 := newHat_eq hr ht m x hj
    have h2 := toNat_le_top x j
    unfold gauge at hx
    unfold psi
    rw [hj, h1]
    omega
  funext i
  have hN : newHat (fun a b => r b a) m (psi r m x) i = hat r x i := by
    apply le_antisymm
    · refine newHat_le fun j hj hj0 => ?_
      rw [hg] at hj0 ⊢
      rw [key j hj0]
      exact toNat_le_hat hj
    · refine hat_le fun j hj => ?_
      -- choose an element above `i` with largest coordinate
      classical
      obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (univ.filter fun k => r i k)
        (fun k => x k) ⟨i, by simp [hr i]⟩
      simp only [mem_filter, mem_univ, true_and] at hk hmax
      by_cases hpos : x k ≤ 0
      · have := hmax j hj
        omega
      · have hhat : hat r x k ≤ (x k).toNat := hat_le fun l hl => by
          have := hmax l (ht _ _ _ hk hl)
          omega
        have hk0 : gap r x k = 0 := by unfold gap; omega
        have h3 := le_newHat (r := fun a b => r b a) (m := m) (x := psi r m x) (i := i) (j := k)
          hk (by rw [hg]; exact hk0)
        rw [hg, key k hk0] at h3
        have := hmax j hj
        omega
  have h := cast_gap hr x i
  show (newHat (fun a b => r b a) m (psi r m x) i : ℤ) - gap (fun a b => r b a) (psi r m x) i = x i
  rw [hN, hg]
  omega

/-- The two sets of integer vectors of gauge at most `m` are equinumerous. -/
lemma ncard_gauge (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) (m : ℕ) :
    Set.ncard {x : E → ℤ | gauge r x ≤ m} =
      Set.ncard {x : E → ℤ | gauge (fun a b => r b a) x ≤ m} := by
  have ht' : ∀ a b c, r b a → r c b → r c a := fun a b c h1 h2 => ht _ _ _ h2 h1
  refine Set.ncard_congr (fun x _ => psi r m x) (fun x hx => gauge_psi hr ht hx) ?_ ?_
  · intro x y hx hy hxy
    rw [← psi_psi hr ht hx, ← psi_psi hr ht hy]
    exact congrArg _ hxy
  · intro y hy
    exact ⟨psi (fun a b => r b a) m y, gauge_psi (r := fun a b => r b a) hr ht' hy,
      psi_psi (r := fun a b => r b a) hr ht' hy⟩

end Combinatorics

section Geometry

variable {E : Type} [Fintype E] [DecidableEq E] [Preorder E]

/-- An outer description of the polytope. -/
lemma outer {z : E → ℝ} (hz : z ∈ polarPolytope E) :
    ∃ (p : E → ℝ) (l : ℝ), Antitone p ∧ 0 ≤ l ∧ (∀ i, 0 ≤ p i) ∧ (∀ i, p i ≤ l) ∧
      (∀ i, z i ≤ p i) ∧ l + ∑ i, (p i - z i) ≤ 1 := by
  have hc : Convex ℝ {z : E → ℝ | ∃ (p : E → ℝ) (l : ℝ), Antitone p ∧ 0 ≤ l ∧ (∀ i, 0 ≤ p i) ∧
      (∀ i, p i ≤ l) ∧ (∀ i, z i ≤ p i) ∧ l + ∑ i, (p i - z i) ≤ 1} := by
    rintro z ⟨p, l, h1, h2, h3, h4, h5, h6⟩ w ⟨q, k, g1, g2, g3, g4, g5, g6⟩ a b ha hb hab
    refine ⟨fun i => a * p i + b * q i, a * l + b * k, ?_, by positivity, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have := mul_le_mul_of_nonneg_left (h1 hij) ha
      have := mul_le_mul_of_nonneg_left (g1 hij) hb
      show a * p j + b * q j ≤ a * p i + b * q i
      linarith
    · intro i
      have := h3 i
      have := g3 i
      positivity
    · intro i
      have := mul_le_mul_of_nonneg_left (h4 i) ha
      have := mul_le_mul_of_nonneg_left (g4 i) hb
      show a * p i + b * q i ≤ _
      linarith
    · intro i
      have := mul_le_mul_of_nonneg_left (h5 i) ha
      have := mul_le_mul_of_nonneg_left (g5 i) hb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · have e : ∑ i, (a * p i + b * q i - (a • z + b • w) i) =
          a * ∑ i, (p i - z i) + b * ∑ i, (q i - w i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h6 ha
      have := mul_le_mul_of_nonneg_left g6 hb
      linarith
  refine convexHull_min ?_ hc hz
  rintro v (⟨i, rfl⟩ | ⟨I, -, hI, rfl⟩)
  · refine ⟨0, 0, fun _ _ _ => le_rfl, le_rfl, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    · simp
  · classical
    refine ⟨I.indicator fun _ => 1, 1, ?_, zero_le_one, ?_, ?_, fun _ => le_rfl, by simp⟩
    · intro i j hij
      by_cases hj : j ∈ I
      · simp [hj, hI hij hj]
      · simp only [Set.indicator_of_notMem hj]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · intro i
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · intro i
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) _

lemma convex_polar : Convex ℝ (polarPolytope E) := convex_convexHull ℝ _

lemma neg_mem (i : E) : -Pi.single i (1 : ℝ) ∈ polarPolytope E :=
  subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)

lemma ind_mem {I : Set E} (h : I.Nonempty) (hI : IsLowerSet I) :
    I.indicator (fun _ => (1 : ℝ)) ∈ polarPolytope E :=
  subset_convexHull ℝ _ (Or.inr ⟨I, h, hI, rfl⟩)

lemma add_mem_smul {a b : ℕ} {u v : E → ℝ} (hu : u ∈ (a : ℝ) • polarPolytope E)
    (hv : v ∈ (b : ℝ) • polarPolytope E) : u + v ∈ ((a + b : ℕ) : ℝ) • polarPolytope E := by
  rw [Nat.cast_add, convex_polar.add_smul (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  exact Set.add_mem_add hu hv

lemma sum_mem_smul [Nonempty E] {ι : Type} (s : Finset ι) (c : ι → ℕ) (v : ι → E → ℝ)
    (h : ∀ i ∈ s, v i ∈ (c i : ℝ) • polarPolytope E) :
    ∑ i ∈ s, v i ∈ ((∑ i ∈ s, c i : ℕ) : ℝ) • polarPolytope E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty E›
    exact ⟨_, neg_mem i, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_mem_smul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma zero_mem_polar [Nonempty E] : (0 : E → ℝ) ∈ polarPolytope E := by
  have h1 : (Set.univ : Set E).indicator (fun _ => (1 : ℝ)) ∈
      ((1 : ℕ) : ℝ) • polarPolytope E := by
    simpa using ind_mem (E := E) Set.univ_nonempty isLowerSet_univ
  have h2 := sum_mem_smul (E := E) univ (fun _ : E => 1) (fun i => -Pi.single i (1 : ℝ))
    (fun i _ => by simpa using neg_mem i)
  have h3 := add_mem_smul h1 h2
  have h4 : (Set.univ : Set E).indicator (fun _ => (1 : ℝ)) + ∑ i, -Pi.single i (1 : ℝ) = 0 := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h4] at h3
  obtain ⟨w, hw, hw0⟩ := h3
  have hne : ((1 + ∑ _i : E, 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have : w = 0 := by
    have := (smul_eq_zero.mp hw0)
    tauto
  exact this ▸ hw

/-- Integer points of the dilates are described by the gauge. -/
lemma mem_iff [Nonempty E] (m : ℕ) (x : E → ℤ) :
    (fun i => (x i : ℝ)) ∈ (m : ℝ) • polarPolytope E ↔ gauge (fun a b : E => a ≤ b) x ≤ m := by
  have hg := cast_gap (r := fun a b : E => a ≤ b) (fun a => le_refl a) x
  have hgR : ∀ i, (gap (fun a b : E => a ≤ b) x i : ℝ) = hat (fun a b : E => a ≤ b) x i - x i := by
    intro i; exact_mod_cast hg i
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨p, l, h1, h2, h3, h4, h5, h6⟩ := outer hz
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hx : ∀ i, (x i : ℝ) = m * z i := fun i => (congrFun hzx i).symm
    have hpos : ∀ i, (((x i).toNat : ℕ) : ℝ) ≤ m * p i := by
      intro i
      rcases le_total (x i) 0 with h | h
      · rw [Int.toNat_of_nonpos h]
        have := mul_nonneg hm (h3 i)
        simpa using this
      · have e : (((x i).toNat : ℕ) : ℝ) = x i := by exact_mod_cast Int.toNat_of_nonneg h
        rw [e, hx i]
        exact mul_le_mul_of_nonneg_left (h5 i) hm
    have hhat : ∀ i, (hat (fun a b : E => a ≤ b) x i : ℝ) ≤ m * p i := by
      intro i
      obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup (univ.filter fun j : E => i ≤ j)
        ⟨i, by simp⟩ (fun j => (x j).toNat)
      have e' : hat (fun a b : E => a ≤ b) x i = (x j).toNat := by
        rw [← e]; unfold hat; congr
      rw [e']
      exact (hpos j).trans (mul_le_mul_of_nonneg_left (h1 (by simpa using hj)) hm)
    have htop : (top x : ℝ) ≤ m * l := by
      obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup (univ : Finset E) univ_nonempty
        (fun j => (x j).toNat)
      unfold top
      rw [e]
      exact (hpos j).trans (mul_le_mul_of_nonneg_left (h4 j) hm)
    have hsum : ∑ i, (gap (fun a b : E => a ≤ b) x i : ℝ) ≤ m * ∑ i, (p i - z i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hgR, hx i]
      have := hhat i
      linarith
    have : ((gauge (fun a b : E => a ≤ b) x : ℕ) : ℝ) ≤ m := by
      unfold gauge
      push_cast
      have := mul_le_mul_of_nonneg_left h6 hm
      linarith
    exact_mod_cast this
  · intro h
    set y := hat (fun a b : E => a ≤ b) x with hy
    have hyt : ∀ i, y i ≤ top x := fun i => hat_le fun j _ => toNat_le_top x j
    have hanti : ∀ {i j : E}, i ≤ j → y j ≤ y i := fun hij =>
      hat_anti (r := fun a b : E => a ≤ b) (fun _ _ _ => le_trans) x hij
    have h1 := sum_mem_smul (E := E) (range (top x)) (fun _ => 1)
      (fun k => ({i | k < y i} : Set E).indicator (fun _ => (1 : ℝ))) (by
        intro k hk
        have hk' : k < top x := by simpa using hk
        have hne : ({i | k < y i} : Set E).Nonempty := by
          obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup (univ : Finset E) univ_nonempty
            (fun j => (x j).toNat)
          refine ⟨j, ?_⟩
          have h2 : (x j).toNat ≤ y j :=
            toNat_le_hat (r := fun a b : E => a ≤ b) (le_refl j)
          have h3 : top x = (x j).toNat := e
          show k < y j
          omega
        have hlow : IsLowerSet ({i | k < y i} : Set E) := fun a b hba ha =>
          lt_of_lt_of_le ha (hanti hba)
        simpa using ind_mem hne hlow)
    have h2 := sum_mem_smul (E := E) univ (gap (fun a b : E => a ≤ b) x)
      (fun i => (gap (fun a b : E => a ≤ b) x i : ℝ) • (-Pi.single i (1 : ℝ)))
      (fun i _ => Set.smul_mem_smul_set (neg_mem i))
    have h3 := add_mem_smul h1 h2
    have e : (∑ k ∈ range (top x), ({i | k < y i} : Set E).indicator (fun _ => (1 : ℝ))) +
        ∑ i, (gap (fun a b : E => a ≤ b) x i : ℝ) • (-Pi.single i (1 : ℝ)) =
        fun i => (x i : ℝ) := by
      funext j
      have e1 : ∑ k ∈ range (top x), ({i | k < y i} : Set E).indicator (fun _ => (1 : ℝ)) j =
          y j := by
        have : ∀ k, ({i | k < y i} : Set E).indicator (fun _ => (1 : ℝ)) j =
            if k < y j then 1 else 0 := fun k => by
          simp [Set.indicator_apply]
        simp only [this]
        rw [Finset.sum_boole]
        congr 1
        have : (range (top x)).filter (fun k => k < y j) = range (y j) := by
          ext k
          have := hyt j
          simp only [mem_filter, mem_range]
          omega
        rw [this, card_range]
      have e2 : ∑ i, ((gap (fun a b : E => a ≤ b) x i : ℝ) • (-Pi.single i (1 : ℝ) : E → ℝ)) j =
          -(gap (fun a b : E => a ≤ b) x j : ℝ) := by
        simp [Pi.single_apply]
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply, e1, e2, hgR]
      ring
    rw [e] at h3
    have hle : ((∑ _k ∈ range (top x), 1 + ∑ i, gap (fun a b : E => a ≤ b) x i : ℕ) : ℝ) ≤ m := by
      have : ∑ _k ∈ range (top x), 1 + ∑ i, gap (fun a b : E => a ≤ b) x i ≤ m := by
        unfold gauge at h
        simpa using h
      exact_mod_cast this
    exact convex_polar.smul_mono_of_zero_mem zero_mem_polar h3 hle

lemma count_dual (m : ℕ) : latticeCount E m = latticeCount Eᵒᵈ m := by
  rcases isEmpty_or_nonempty E with hE | hE
  · have h1 : polarPolytope E = ∅ := by
      unfold polarPolytope
      rw [convexHull_eq_empty, Set.eq_empty_iff_forall_notMem]
      rintro v (⟨i, -⟩ | ⟨I, ⟨i, -⟩, -⟩) <;> exact hE.elim i
    have h2 : polarPolytope Eᵒᵈ = ∅ := by
      unfold polarPolytope
      rw [convexHull_eq_empty, Set.eq_empty_iff_forall_notMem]
      rintro v (⟨i, -⟩ | ⟨I, ⟨i, -⟩, -⟩) <;> exact hE.elim (OrderDual.ofDual i)
    simp [latticeCount, h1, h2]
  · have h1 : {x : E → ℤ | (fun i => (x i : ℝ)) ∈ (m : ℝ) • polarPolytope E} =
        {x | gauge (fun a b : E => a ≤ b) x ≤ m} := Set.ext fun x => mem_iff m x
    have h2 : {x : Eᵒᵈ → ℤ | (fun i => (x i : ℝ)) ∈ (m : ℝ) • polarPolytope Eᵒᵈ} =
        {x | gauge (fun a b : Eᵒᵈ => a ≤ b) x ≤ m} := Set.ext fun x => mem_iff m x
    unfold latticeCount
    rw [h1, h2]
    exact ncard_gauge (r := fun a b : E => a ≤ b) (fun a => le_refl a) (fun _ _ _ => le_trans) m

/-- The lattice point sets that are counted are finite, so the cardinalities are genuine. -/
lemma finite_points (m : ℕ) :
    {x : E → ℤ | (fun i => (x i : ℝ)) ∈ (m : ℝ) • polarPolytope E}.Finite := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact Set.toFinite _
  · refine (Set.finite_Icc (fun _ : E => -(m : ℤ)) (fun _ => (m : ℤ))).subset fun x hx => ?_
    have h := (mem_iff m x).1 hx
    unfold gauge at h
    have hb : ∀ i, -(m : ℤ) ≤ x i ∧ x i ≤ m := fun i => by
      have h1 := cast_gap (r := fun a b : E => a ≤ b) (fun a => le_refl a) x i
      have h2 := toNat_le_top x i
      have h3 : gap (fun a b : E => a ≤ b) x i ≤ ∑ i, gap (fun a b : E => a ≤ b) x i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩

end Geometry

theorem solution : Statement := by
  intro E _ _ _
  have h : ehrhartSeries E = ehrhartSeries Eᵒᵈ := by
    unfold ehrhartSeries
    congr 1
    funext m
    rw [count_dual m]
  unfold hStar
  rw [h, Fintype.card_orderDual]

end Swarm
