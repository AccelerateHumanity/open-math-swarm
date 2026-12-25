import Mathlib

/-!
Problem 43 of M. Lassak and S. J. Szarek, "Banach-Mazur distance and related methods of
comparing convex bodies", arXiv:2611.21947: for centrally symmetric convex bodies `C, D`, is the
projective Banach-Mazur distance `d_π(C, D)` equal to the Banach-Mazur distance `d_BM(C, D)`?

The answer is no, already in the plane. For the square `D = [-1,1]²` and the affine regular
hexagon `C = {|x₀| ≤ 1, |x₁| ≤ 1, |x₀ - x₁| ≤ 1}` we show `d_π(C, D) ≤ 1.21 < √2 ≤ d_BM(C, D)`.
Both bodies are symmetric about the origin.
-/

namespace Swarm

/-- The Euclidean space `E^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Banach-Mazur distance, formula (1) of the paper:
`d_BM(C, D) = inf {l : D ⊆ a(C) ⊆ h_l(D)}`, where `a` runs over the (invertible) affine
transformations and `h_l` over the homotheties of positive ratio `l` (with any centre `p`). -/
noncomputable def dBM {n : ℕ} (C D : Set (E n)) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (p : E n),
    D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety p l '' D}

/-- A projective transformation as in formula (81) of the paper: it is given by
`u ∈ GL(n+1)`, acting on `ℝ^{n+1} = ℝ × ℝ^n`, with `⟨u e₀, e₀⟩ = 1`, where `e₀ = (1, 0)`.
The space `E^n` is identified with the hyperplane `{1} × ℝ^n`. -/
structure ProjTransf (n : ℕ) where
  /-- the invertible linear map `u` of `ℝ × ℝ^n` -/
  u : (ℝ × E n) ≃ₗ[ℝ] (ℝ × E n)
  /-- the normalisation `⟨u e₀, e₀⟩ = 1` -/
  normalized : (u (1, 0)).1 = 1

/-- The denominator `⟨u x, e₀⟩` in formula (81), at the point `(1, x)`. -/
def ProjTransf.denom {n : ℕ} (P : ProjTransf n) (x : E n) : ℝ := (P.u (1, x)).1

/-- The map `x ↦ u x / ⟨u x, e₀⟩` of formula (81), read in `E^n`; it is meaningful at the points
where the denominator is not zero, the other points being sent to infinity. -/
noncomputable def ProjTransf.map {n : ℕ} (P : ProjTransf n) (x : E n) : E n :=
  (P.denom x)⁻¹ • (P.u (1, x)).2

/-- No point of `S` is sent to infinity, that is, the image of `S` is contained in `E^n`. -/
def ProjTransf.DefinedOn {n : ℕ} (P : ProjTransf n) (S : Set (E n)) : Prop :=
  ∀ x ∈ S, P.denom x ≠ 0

/-- The projective Banach-Mazur distance, formula (82) of the paper:
`d_π(C, D) = inf {l : Φ(D) ⊆ Ψ(C) ⊆ h_l(Φ(D))}`, where `Φ, Ψ` run over the projective
transformations with `Φ(D) ⊆ E^n` (and `Ψ(C) ⊆ E^n`) and `h_l` over the homotheties of positive
ratio `l`. -/
noncomputable def dPi {n : ℕ} (C D : Set (E n)) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ ∃ (Φ Ψ : ProjTransf n) (p : E n),
    Φ.DefinedOn D ∧ Ψ.DefinedOn C ∧
    Φ.map '' D ⊆ Ψ.map '' C ∧ Ψ.map '' C ⊆ AffineMap.homothety p l '' (Φ.map '' D)}

/-- `K` is centrally symmetric: it is symmetric about some point `c`. -/
def CentrallySymmetric {n : ℕ} (K : Set (E n)) : Prop :=
  ∃ c : E n, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K

/-- Problem 43 of arXiv:2611.21947, read as an assertion: for all convex bodies `C, D` in `E^n`
(compact convex sets with nonempty interior) which are centrally symmetric,
`d_π(C, D) = d_BM(C, D)`. -/
def Statement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C D : ConvexBody (E n),
    (interior (C : Set (E n))).Nonempty → (interior (D : Set (E n))).Nonempty →
    CentrallySymmetric (C : Set (E n)) → CentrallySymmetric (D : Set (E n)) →
    dPi (C : Set (E n)) (D : Set (E n)) = dBM (C : Set (E n)) (D : Set (E n))

/-- The square `[-1,1]²`. -/
def sq : Set (E 2) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}

/-- An affine regular hexagon. -/
def hex : Set (E 2) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 - x 1| ≤ 1}

lemma cont (i : Fin 2) : Continuous (fun x : E 2 => x i) := by fun_prop

lemma sq_closed : IsClosed sq :=
  (isClosed_le (cont 0).abs continuous_const).inter (isClosed_le (cont 1).abs continuous_const)

lemma hex_closed : IsClosed hex :=
  (isClosed_le (cont 0).abs continuous_const).inter
    ((isClosed_le (cont 1).abs continuous_const).inter
      (isClosed_le ((cont 0).sub (cont 1)).abs continuous_const))

lemma sq_compact : IsCompact sq := by
  refine Metric.isCompact_of_isClosed_isBounded sq_closed
    ((Metric.isBounded_closedBall (x := (0 : E 2)) (r := 2)).subset ?_)
  rintro x ⟨h0, h1⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

lemma hex_sub_sq : hex ⊆ sq := fun _ h => ⟨h.1, h.2.1⟩

lemma hex_compact : IsCompact hex := sq_compact.of_isClosed_subset hex_closed hex_sub_sq

lemma sq_convex : Convex ℝ sq := by
  rintro x ⟨h0, h1⟩ y ⟨k0, k1⟩ a b ha hb hab
  simp only [abs_le] at *
  simp only [sq, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

lemma hex_convex : Convex ℝ hex := by
  rintro x ⟨h0, h1, h2⟩ y ⟨k0, k1, k2⟩ a b ha hb hab
  simp only [abs_le] at *
  simp only [hex, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The square as a convex body. -/
def sqB : ConvexBody (E 2) := ⟨sq, sq_convex, sq_compact, ⟨0, by simp [sq]⟩⟩

/-- The hexagon as a convex body. -/
def hexB : ConvexBody (E 2) := ⟨hex, hex_convex, hex_compact, ⟨0, by simp [hex]⟩⟩

lemma hex_int : (interior hex).Nonempty := by
  refine ⟨0, mem_interior.2 ⟨{x | |x 0| < 1/2 ∧ |x 1| < 1/2}, ?_, ?_, ?_⟩⟩
  · rintro x ⟨h0, h1⟩
    rw [abs_lt] at h0 h1
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · exact (isOpen_lt (cont 0).abs continuous_const).inter
      (isOpen_lt (cont 1).abs continuous_const)
  · simp

lemma sq_int : (interior sq).Nonempty := hex_int.mono (interior_mono hex_sub_sq)

lemma sq_symm : CentrallySymmetric sq := by
  refine ⟨0, ?_⟩
  rintro x ⟨h0, h1⟩
  simpa [sq] using And.intro h0 h1

lemma hex_symm : CentrallySymmetric hex := by
  refine ⟨0, ?_⟩
  rintro x ⟨h0, h1, h2⟩
  refine ⟨by simpa using h0, by simpa using h1, ?_⟩
  rw [abs_sub_comm] at h2
  have : ((2 : ℝ) • (0 : E 2) - x) 0 - ((2 : ℝ) • (0 : E 2) - x) 1 = x 1 - x 0 := by
    simp; ring
  rwa [this]

/-! ### The projective maps -/

/-- The linear map `(t, x) ↦ (t + k (x₀ + x₁), c (x + t (1,1)))`. -/
noncomputable def lin (k c : ℝ) : (ℝ × E 2) →ₗ[ℝ] (ℝ × E 2) where
  toFun q := (q.1 + k * (q.2 0 + q.2 1), !₂[c * (q.2 0 + q.1), c * (q.2 1 + q.1)])
  map_add' p q := by
    refine Prod.ext ?_ ?_
    · simp; ring
    · ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by
    refine Prod.ext ?_ ?_
    · simp; ring
    · ext i; fin_cases i <;> simp <;> ring

lemma lin_inj (k c : ℝ) (hk : 2 * k ≠ 1) (hc : c ≠ 0) : Function.Injective (lin k c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨t, x⟩ h
  have h1 : t + k * (x 0 + x 1) = 0 := congrArg Prod.fst h
  have h2 : c * (x 0 + t) = 0 := congrArg (fun q : ℝ × E 2 => q.2 0) h
  have h3 : c * (x 1 + t) = 0 := congrArg (fun q : ℝ × E 2 => q.2 1) h
  have h2' : x 0 = -t := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hc
    · linarith
  have h3' : x 1 = -t := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hc
    · linarith
  have ht : t = 0 := by
    rw [h2', h3'] at h1
    have : (1 - 2 * k) * t = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith) hk
    · exact h
  refine Prod.ext ht ?_
  ext i
  fin_cases i
  · simpa [ht] using h2'
  · simpa [ht] using h3'

/-- The projective transformation `x ↦ c (x + (1,1)) / (1 + k (x₀ + x₁))`. -/
noncomputable def proj (k c : ℝ) (hk : 2 * k ≠ 1) (hc : c ≠ 0) : ProjTransf 2 where
  u := LinearEquiv.ofInjectiveEndo (lin k c) (lin_inj k c hk hc)
  normalized := by simp [lin]

lemma proj_denom (k c : ℝ) (hk : 2 * k ≠ 1) (hc : c ≠ 0) (x : E 2) :
    (proj k c hk hc).denom x = 1 + k * (x 0 + x 1) := by
  simp [proj, ProjTransf.denom, lin]

lemma proj_map0 (k c : ℝ) (hk : 2 * k ≠ 1) (hc : c ≠ 0) (x : E 2) :
    (proj k c hk hc).map x 0 = c * (x 0 + 1) / (1 + k * (x 0 + x 1)) := by
  rw [ProjTransf.map, proj_denom]
  simp [proj, lin]
  ring

lemma proj_map1 (k c : ℝ) (hk : 2 * k ≠ 1) (hc : c ≠ 0) (x : E 2) :
    (proj k c hk hc).map x 1 = c * (x 1 + 1) / (1 + k * (x 0 + x 1)) := by
  rw [ProjTransf.map, proj_denom]
  simp [proj, lin]
  ring

/-- The map applied to the square. -/
noncomputable def Phi : ProjTransf 2 := proj (5/11) 1 (by norm_num) (by norm_num)

/-- The map applied to the hexagon. -/
noncomputable def Psi : ProjTransf 2 := proj (10/21) (121/105) (by norm_num) (by norm_num)

/-- The triangle with vertices `0`, `(t,0)`, `(0,t)`. -/
def tri (t : ℝ) : Set (E 2) := {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ t}

lemma Phi_pos {x : E 2} (hx : x ∈ sq) : 0 < 1 + (5/11 : ℝ) * (x 0 + x 1) := by
  obtain ⟨h0, h1⟩ := hx
  rw [abs_le] at h0 h1
  linarith [h0.1, h1.1]

lemma Psi_pos {x : E 2} (hx : x ∈ hex) : 0 < 1 + (10/21 : ℝ) * (x 0 + x 1) := by
  obtain ⟨h0, h1, -⟩ := hx
  rw [abs_le] at h0 h1
  linarith [h0.1, h1.1]

lemma Phi_sub : Phi.map '' sq ⊆ tri (11/5) := by
  rintro _ ⟨x, hx, rfl⟩
  have hp := Phi_pos hx
  obtain ⟨h0, h1⟩ := hx
  rw [abs_le] at h0 h1
  refine ⟨?_, ?_, ?_⟩
  · rw [Phi, proj_map0]; exact div_nonneg (by linarith [h0.1]) hp.le
  · rw [Phi, proj_map1]; exact div_nonneg (by linarith [h1.1]) hp.le
  · rw [Phi, proj_map0, proj_map1, ← add_div, div_le_iff₀ hp]; linarith

lemma Psi_sub : Psi.map '' hex ⊆ tri (121/50) := by
  rintro _ ⟨x, hx, rfl⟩
  have hp := Psi_pos hx
  obtain ⟨h0, h1, -⟩ := hx
  rw [abs_le] at h0 h1
  refine ⟨?_, ?_, ?_⟩
  · rw [Psi, proj_map0]; exact div_nonneg (by linarith [h0.1]) hp.le
  · rw [Psi, proj_map1]; exact div_nonneg (by linarith [h1.1]) hp.le
  · rw [Psi, proj_map0, proj_map1, ← add_div, div_le_iff₀ hp]; linarith

lemma tri_sub_Phi : tri 2 ⊆ Phi.map '' sq := by
  rintro z ⟨h0, h1, h2⟩
  have hd : 0 < 11/5 - (z 0 + z 1) := by linarith
  set r : ℝ := (1/5) / (11/5 - (z 0 + z 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hd]; linarith
  have hre : r * (11/5 - (z 0 + z 1)) = 1/5 := by rw [hr]; exact div_mul_cancel₀ _ hd.ne'
  have hD : 1 + (5/11 : ℝ) * ((r * z 0 - 1) + (r * z 1 - 1)) = r := by linarith
  refine ⟨!₂[r * z 0 - 1, r * z 1 - 1], ⟨?_, ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero, abs_le]
    constructor <;> nlinarith [mul_nonneg hr0.le h0]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
    constructor <;> nlinarith [mul_nonneg hr0.le h1]
  · ext i
    fin_cases i
    · change Phi.map _ 0 = z 0
      rw [Phi, proj_map0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hD]; field_simp; ring
    · change Phi.map _ 1 = z 1
      rw [Phi, proj_map1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hD]; field_simp; ring

lemma tri_sub_Psi : tri (11/5) ⊆ Psi.map '' hex := by
  rintro z ⟨h0, h1, h2⟩
  have hd : 0 < 121/50 - (z 0 + z 1) := by linarith
  set r : ℝ := (1/10) / (121/50 - (z 0 + z 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 5/11 := by rw [hr, div_le_iff₀ hd]; linarith
  have hre : r * (121/50 - (z 0 + z 1)) = 1/10 := by rw [hr]; exact div_mul_cancel₀ _ hd.ne'
  have hD : 1 + (10/21 : ℝ) * ((r * z 0 - 1) + (r * z 1 - 1)) = 121/105 * r := by linarith
  have a0 := mul_nonneg hr0.le h0
  have a1 := mul_nonneg hr0.le h1
  have a2 : r * z 0 + r * z 1 ≤ 1 := by nlinarith
  refine ⟨!₂[r * z 0 - 1, r * z 1 - 1], ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero, abs_le]
    constructor <;> linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
    constructor <;> linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
    constructor <;> linarith
  · ext i
    fin_cases i
    · change Psi.map _ 0 = z 0
      rw [Psi, proj_map0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hD]; field_simp; ring
    · change Psi.map _ 1 = z 1
      rw [Psi, proj_map1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hD]; field_simp; ring

/-- `d_π(hexagon, square) ≤ 1.21`. -/
theorem dPi_le : dPi hex sq ≤ 121/100 := by
  refine csInf_le ⟨0, fun l hl => hl.1.le⟩ ⟨by norm_num, Phi, Psi, 0, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Phi, proj_denom]; exact (Phi_pos hx).ne'
  · intro x hx
    rw [Psi, proj_denom]; exact (Psi_pos hx).ne'
  · exact Phi_sub.trans tri_sub_Psi
  · intro z hz
    obtain ⟨h0, h1, h2⟩ := Psi_sub hz
    refine ⟨(100/121 : ℝ) • z, tri_sub_Phi ⟨?_, ?_, ?_⟩, ?_⟩
    · simp; linarith
    · simp; linarith
    · simp; linarith
    · ext i
      simp [AffineMap.homothety_apply]
      ring

/-! ### The lower bound for the Banach-Mazur distance -/

/-- Two points of the hexagon `|a|, |b|, |a+b| ≤ l` span a determinant of size at most `l²`. -/
lemma det_le {a b c d l : ℝ} (hl : 0 < l) (ha : |a| ≤ l) (hb : |b| ≤ l) (hab : |a + b| ≤ l)
    (hc : |c| ≤ l) (hd : |d| ≤ l) (hcd : |c + d| ≤ l) : |a * d - b * c| ≤ l ^ 2 := by
  rw [abs_le] at *
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨s1, s2⟩ := hab
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨d1, d2⟩ := hd
  obtain ⟨t1, t2⟩ := hcd
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · constructor <;> nlinarith
  · rcases le_total 0 (a + b) with hs | hs <;> constructor <;> nlinarith
  · rcases le_total 0 (a + b) with hs | hs <;> constructor <;> nlinarith
  · constructor <;> nlinarith

lemma dBM_mem {l : ℝ} (hl : 0 < l) (a : E 2 ≃ᵃ[ℝ] E 2) (p : E 2)
    (h1 : sq ⊆ a '' hex) (h2 : a '' hex ⊆ AffineMap.homothety p l '' sq) : 2 ≤ l ^ 2 := by
  -- coordinates of `a`
  have key : ∀ x : E 2, ∀ i, a x i = x 0 * a.linear !₂[1, 0] i + x 1 * a.linear !₂[0, 1] i
      + a 0 i := by
    intro x i
    have e1 : a x = a.linear x + a 0 := by
      have := a.map_vadd 0 x
      simpa using this
    have e2 : x = x 0 • (!₂[1, 0] : E 2) + x 1 • (!₂[0, 1] : E 2) := by
      ext j; fin_cases j <;> simp
    have e3 : a.linear x = x 0 • a.linear !₂[1, 0] + x 1 • a.linear !₂[0, 1] := by
      conv_lhs => rw [e2]
      rw [map_add, map_smul, map_smul]
    rw [e1, e3]
    simp
  -- differences of coordinates on the image of the hexagon
  have bd : ∀ x ∈ hex, ∀ x' ∈ hex, ∀ i, |a x i - a x' i| ≤ 2 * l := by
    have co : ∀ x ∈ hex, ∀ i, ∃ s : ℝ, |s| ≤ 1 ∧ a x i = l * (s - p i) + p i := by
      intro x hx i
      obtain ⟨y, hy, hyx⟩ := h2 ⟨x, hx, rfl⟩
      refine ⟨y i, ?_, ?_⟩
      · fin_cases i
        · exact hy.1
        · exact hy.2
      · rw [← hyx]; simp [AffineMap.homothety_apply]
    intro x hx x' hx' i
    obtain ⟨s, hs, e⟩ := co x hx i
    obtain ⟨s', hs', e'⟩ := co x' hx' i
    rw [e, e']
    rw [abs_le] at *
    constructor <;> nlinarith [hs.1, hs.2, hs'.1, hs'.2]
  set u := a.linear !₂[1, 0] with hu
  set v := a.linear !₂[0, 1] with hv
  have bu : ∀ i, |u i| ≤ l := by
    intro i
    have := bd !₂[1, 0] (by simp [hex]) !₂[-1, 0] (by simp [hex]) i
    rw [key, key !₂[-1, 0]] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2]
  have bv : ∀ i, |v i| ≤ l := by
    intro i
    have := bd !₂[0, 1] (by simp [hex]) !₂[0, -1] (by simp [hex]) i
    rw [key, key !₂[0, -1]] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2]
  have buv : ∀ i, |u i + v i| ≤ l := by
    intro i
    have := bd !₂[1, 1] (by simp [hex]) !₂[-1, -1] (by simp [hex]) i
    rw [key, key !₂[-1, -1]] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2]
  have D1 := det_le hl (bu 0) (bv 0) (buv 0) (bu 1) (bv 1) (buv 1)
  -- the diagonals of the square
  obtain ⟨q1, hq1, e1⟩ := h1 (show (!₂[1, 1] : E 2) ∈ sq by simp [sq])
  obtain ⟨q2, hq2, e2⟩ := h1 (show (!₂[-1, -1] : E 2) ∈ sq by simp [sq])
  obtain ⟨q3, hq3, e3⟩ := h1 (show (!₂[1, -1] : E 2) ∈ sq by simp [sq])
  obtain ⟨q4, hq4, e4⟩ := h1 (show (!₂[-1, 1] : E 2) ∈ sq by simp [sq])
  have half : ∀ x ∈ hex, ∀ y ∈ hex, |(x 0 - y 0) / 2| ≤ 1 ∧ |-((x 1 - y 1) / 2)| ≤ 1 ∧
      |(x 0 - y 0) / 2 + -((x 1 - y 1) / 2)| ≤ 1 := by
    rintro x ⟨x0, x1, x2⟩ y ⟨y0, y1, y2⟩
    simp only [abs_le] at *
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [x0.1, x0.2, x1.1, x1.2, x2.1, x2.2, y0.1, y0.2, y1.1, y1.2, y2.1, y2.2]
  obtain ⟨f0, f1, f2⟩ := half q1 hq1 q2 hq2
  obtain ⟨g0, g1, g2⟩ := half q3 hq3 q4 hq4
  have D2 := det_le one_pos f0 f1 f2 g0 g1 g2
  have co : ∀ q w : E 2, a q = w → ∀ i, q 0 * u i + q 1 * v i + a 0 i = w i := by
    intro q w h i
    rw [← h]; exact (key q i).symm
  have e10 := co _ _ e1 0
  have e11 := co _ _ e1 1
  have e20 := co _ _ e2 0
  have e21 := co _ _ e2 1
  have e30 := co _ _ e3 0
  have e31 := co _ _ e3 1
  have e40 := co _ _ e4 0
  have e41 := co _ _ e4 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e10 e11 e20 e21 e30 e31 e40 e41
  set f := (q1 0 - q2 0) / 2 with hf
  set f' := (q1 1 - q2 1) / 2 with hf'
  set g := (q3 0 - q4 0) / 2 with hg
  set g' := (q3 1 - q4 1) / 2 with hg'
  have F0 : f * u 0 + f' * v 0 = 1 := by rw [hf, hf']; linarith
  have F1 : f * u 1 + f' * v 1 = 1 := by rw [hf, hf']; linarith
  have G0 : g * u 0 + g' * v 0 = 1 := by rw [hg, hg']; linarith
  have G1 : g * u 1 + g' * v 1 = -1 := by rw [hg, hg']; linarith
  have prod : (f * -g' - -f' * g) * (u 0 * v 1 - v 0 * u 1) = 2 := by
    have : (f * -g' - -f' * g) * (u 0 * v 1 - v 0 * u 1)
        = (f * u 1 + f' * v 1) * (g * u 0 + g' * v 0)
          - (f * u 0 + f' * v 0) * (g * u 1 + g' * v 1) := by ring
    rw [this, F0, F1, G0, G1]; norm_num
  have : |(f * -g' - -f' * g) * (u 0 * v 1 - v 0 * u 1)| ≤ 1 ^ 2 * l ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul D2 D1 (abs_nonneg _) (by norm_num)
  rw [prod] at this
  norm_num at this
  exact this

/-- The set in the definition of `d_BM(hexagon, square)` is not empty: it contains `2`. -/
lemma dBM_nonempty : {l : ℝ | 0 < l ∧ ∃ (a : E 2 ≃ᵃ[ℝ] E 2) (p : E 2),
    sq ⊆ a '' hex ∧ a '' hex ⊆ AffineMap.homothety p l '' sq}.Nonempty := by
  let a : E 2 ≃ᵃ[ℝ] E 2 := (LinearEquiv.smulOfNeZero ℝ (E 2) (2 : ℝ) two_ne_zero).toAffineEquiv
  have ha : ∀ x, a x = (2 : ℝ) • x := fun x => rfl
  refine ⟨2, two_pos, a, 0, ?_, ?_⟩
  · rintro x ⟨h0, h1⟩
    refine ⟨(1/2 : ℝ) • x, ?_, ?_⟩
    · simp only [abs_le] at h0 h1
      simp only [hex, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2]
    · rw [ha, smul_smul]; norm_num
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, hex_sub_sq hx, ?_⟩
    rw [ha]; simp [AffineMap.homothety_apply]

/-- `√2 ≤ d_BM(hexagon, square)`. -/
theorem le_dBM : √2 ≤ dBM hex sq := by
  refine le_csInf dBM_nonempty ?_
  rintro l ⟨hl, a, p, h1, h2⟩
  exact Real.sqrt_le_iff.2 ⟨hl.le, dBM_mem hl a p h1 h2⟩

/-- The projective distance of the hexagon and the square is strictly smaller than their
Banach-Mazur distance. -/
theorem dPi_lt_dBM : dPi hex sq < dBM hex sq := by
  refine dPi_le.trans_lt (lt_of_lt_of_le ?_ le_dBM)
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Problem 43 of arXiv:2611.21947 has a negative answer. -/
theorem solution : ¬ Statement := fun h =>
  dPi_lt_dBM.ne (h 2 two_pos hexB sqB hex_int sq_int hex_symm sq_symm)

end Swarm
