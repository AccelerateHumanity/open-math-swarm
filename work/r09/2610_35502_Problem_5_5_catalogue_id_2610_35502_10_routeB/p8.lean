/-! ### Digit sets -/

/-- product of the first `n` terms -/
def pr (K : ℕ → ℕ) (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, K i

lemma S_card (K : ℕ → ℕ) (n : ℕ) : (S K n).card ≤ pr K n := by
  induction n with
  | zero => simp [S, pr]
  | succ n ih =>
    rw [pr, Finset.prod_range_succ, S]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ ih

lemma S_tail (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (i q : ℕ) : ∀ A ∈ S K (i + q),
    A / (pr (fun j => K (i + j)) q) ^ 2 ∈ S K i ∧
    A % (pr (fun j => K (i + j)) q) ^ 2 ∈ S (fun j => K (i + j)) q := by
  induction q with
  | zero => intro A hA; simpa [pr, S, Nat.mod_one] using hA
  | succ q ih =>
    intro A hA
    rw [← add_assoc, S] at hA
    obtain ⟨⟨A', a⟩, h1, rfl⟩ := Finset.mem_image.1 hA
    rw [Finset.mem_product, Finset.mem_range] at h1
    obtain ⟨h2, h3⟩ := h1
    simp only at h2 h3 ⊢
    obtain ⟨i1, i2⟩ := ih A' h2
    set k := K (i + q) with hk
    have hk0 : 0 < k := by have := hK (i + q); omega
    have e : pr (fun j => K (i + j)) (q + 1) ^ 2 = k ^ 2 * (pr (fun j => K (i + j)) q) ^ 2 := by
      rw [pr, Finset.prod_range_succ, pr]; ring
    have hlt : k * a < k ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left h3 hk0
    have d1 : (k ^ 2 * A' + k * a) / k ^ 2 = A' := by
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero]
    have d2 : (k ^ 2 * A' + k * a) % k ^ 2 = k * a := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [e]
    constructor
    · rw [← Nat.div_div_eq_div_mul, d1]; exact i1
    · rw [Nat.mod_mul, d1, d2, S]
      refine Finset.mem_image.2 ⟨(A' % (pr (fun j => K (i + j)) q) ^ 2, a),
        Finset.mem_product.2 ⟨i2, Finset.mem_range.2 h3⟩, ?_⟩
      simp only [← hk]; ring

lemma S_lt (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) : ∀ A ∈ S K n, A < pr K n ^ 2 := by
  intro A hA
  have := (S_tail K hK 0 n A (by simpa using hA)).1
  simp only [zero_add, S, Finset.mem_singleton] at this
  have hp : 0 < pr K n ^ 2 := by
    have : 0 < pr K n := Finset.prod_pos fun i _ => by have := hK i; omega
    positivity
  rcases Nat.div_eq_zero_iff.1 this with h | h
  · exact absurd h hp.ne'
  · exact h

lemma pr_add (K : ℕ → ℕ) (i q : ℕ) : pr K (i + q) = pr K i * pr (fun j => K (i + j)) q := by
  unfold pr; exact Finset.prod_range_add _ _ _

lemma blk (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (ν : ℕ) (hν : 2 ≤ ν) (n : ℕ) (hn : ν ≤ pr K n) :
    ∃ (T0 L : Finset ℕ) (k l : ℕ), Blk (S K n) T0 L k l ν ∧ k ^ 2 * l ^ 2 * T0.card ^ 2 ≤ pr K n ^ 2 := by
  have hpos : ∀ (K : ℕ → ℕ), (∀ j, 2 ≤ K j) → ∀ m, 0 < pr K m := fun K hK m =>
    Finset.prod_pos fun i _ => by have := hK i; omega
  -- the least `q` such that the last `q` factors have product at least `ν`
  have hex : ∃ q, q ≤ n ∧ ν ≤ pr (fun j => K (n - q + j)) q := ⟨n, le_refl _, by simpa using hn⟩
  classical
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  set q := Nat.find hex with hq
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at h2; simp [pr] at h2; omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hq0
  have h3 := hmin r (by omega)
  obtain ⟨i, hi⟩ : ∃ i, n = i + 1 + r := ⟨n - q, by omega⟩
  have e1 : n - q = i := by omega
  have e2 : n - r = i + 1 := by omega
  rw [e2] at h3
  rw [e1, hr] at h2
  set K' : ℕ → ℕ := fun j => K (i + 1 + j) with hK'
  have hK2 : ∀ j, 2 ≤ K' j := fun j => hK _
  set l := pr K' r with hl
  have hl0 : 0 < l := hpos K' hK2 r
  have hlν : l ≤ ν := by
    by_contra h; exact h3 ⟨by omega, by omega⟩
  have hkl : pr (fun j => K (i + j)) (r + 1) = K i * l := by
    rw [hl, pr, Finset.prod_range_succ', pr, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hK']; congr 1; ring
  have hki := hK i
  have hdig : ∀ A ∈ S K n, A % (K i * l ^ 2) ∈ S K' r ∧ A / (K i ^ 2 * l ^ 2) ∈ S K i := by
    intro A hA
    rw [hi] at hA
    obtain ⟨t1, t2⟩ := S_tail K hK (i + 1) r A hA
    rw [← hK', ← hl] at t1 t2
    have t3 := S_tail K hK i 1 _ t1
    have e3 : pr (fun j => K (i + j)) 1 = K i := by simp [pr]
    rw [e3] at t3
    constructor
    · -- the middle digit is a multiple of `K i`
      rw [S] at t1
      obtain ⟨⟨A', a⟩, -, ha⟩ := Finset.mem_image.1 t1
      simp only at ha
      have : A / l ^ 2 % K i = 0 := by
        rw [← ha, show K i ^ 2 * A' + K i * a = K i * (K i * A' + a) by ring]; exact Nat.mul_mod_right _ _
      rw [mul_comm (K i), Nat.mod_mul, this, mul_zero, add_zero]; exact t2
    · rw [mul_comm, ← Nat.div_div_eq_div_mul]; exact t3.1
  refine ⟨S K i, S K' r, K i, l, ⟨hki, hl0, fun A hA => (hdig A hA).1, fun A hA => (hdig A hA).2,
    S_card K' r, S_lt K' hK2 r, hlν, by rw [← hkl]; exact h2⟩, ?_⟩
  have e4 : pr K n = K i * l * pr K i := by
    rw [show n = i + (r + 1) by omega, pr_add, hkl]; ring
  rw [e4, mul_pow, mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (S_card K i) 2)

/-! ### The iterated grid -/

/-- The side length `(k_1 ⋯ k_n)^{-2}` of the squares of generation `n`
(`K j` is the paper's `k_{j+1}`). -/
noncomputable def side (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((K j : ℝ) ^ 2)⁻¹

/-- The lower left corners of the squares of generation `n`: in generation `n + 1` each corner `p`
is replaced by the points `p + side K n • (a / k, b / k)`, `0 ≤ a, b ≤ k - 1`, `k = K n`. -/
noncomputable def corners (K : ℕ → ℕ) : ℕ → Set (ℝ × ℝ)
  | 0 => {(0, 0)}
  | n + 1 => {q | ∃ p ∈ corners K n, ∃ a < K n, ∃ b < K n,
      q = (p.1 + side K n * ((a : ℝ) / K n), p.2 + side K n * ((b : ℝ) / K n))}

/-- The iterated grid `G_n(K)`: the union of the closed squares of side `side K n` whose lower left
corners are the points of `corners K n`. So `G_0(K) = [0,1]^2`, and `G_{n+1}(K)` arises by putting
into each square of `G_n(K)` the copy, scaled by `side K n`, of
`G(k) = ⋃_{0 ≤ a, b ≤ k - 1} ([0, k⁻²]^2 + (a / k, b / k))`, where `k = K n`. -/
noncomputable def grid (K : ℕ → ℕ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ p ∈ corners K n, Set.Icc p.1 (p.1 + side K n) ×ˢ Set.Icc p.2 (p.2 + side K n)

/-- Favard length: the average over the directions `θ ∈ [0, π]` of the length of the orthogonal
projection to the line spanned by `(cos θ, sin θ)`. -/
noncomputable def favard (E : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ θ in Set.Icc 0 Real.pi,
    volume ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' E)

/-- Problem 5.5 of the survey "Favard length and rectifiability" (arXiv:2610.35502): "Is it possible
to estimate from above `Fav(G_n(K))` in terms of `n`?", simultaneously for all choices of `K`.
The affirmative answer: there is a function `f` with `f n → 0` such that
`Fav (G_n(K)) ≤ f n` for every sequence `K` of integers `≥ 2` and every `n`. -/
def Statement : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
    ∀ K : ℕ → ℕ, (∀ j, 2 ≤ K j) → ∀ n, favard (grid K n) ≤ ENNReal.ofReal (f n)

lemma side_eq (K : ℕ → ℕ) (n : ℕ) : side K n = ((pr K n : ℝ) ^ 2)⁻¹ := by
  unfold side pr; push_cast; rw [Finset.prod_inv_distrib, Finset.prod_pow]

lemma pr_pos {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) : 0 < pr K n :=
  Finset.prod_pos fun i _ => by have := hK i; omega

lemma side_pos {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) : 0 < side K n := by
  rw [side_eq]; have : (0 : ℝ) < pr K n := by exact_mod_cast pr_pos hK n
  positivity

lemma corner_mem {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) : ∀ p ∈ corners K n,
    ∃ A ∈ S K n, ∃ B ∈ S K n, p = (side K n * A, side K n * B) := by
  induction n with
  | zero => intro p hp; exact ⟨0, by simp [S], 0, by simp [S], by simpa [corners] using hp⟩
  | succ n ih =>
    rintro q ⟨p, hp, a, ha, b, hb, rfl⟩
    obtain ⟨A, hA, B, hB, rfl⟩ := ih p hp
    refine ⟨K n ^ 2 * A + K n * a, Finset.mem_image.2 ⟨(A, a), Finset.mem_product.2
      ⟨hA, Finset.mem_range.2 ha⟩, rfl⟩, K n ^ 2 * B + K n * b, Finset.mem_image.2 ⟨(B, b),
      Finset.mem_product.2 ⟨hB, Finset.mem_range.2 hb⟩, rfl⟩, ?_⟩
    have e : side K (n + 1) = side K n * ((K n : ℝ) ^ 2)⁻¹ := by
      unfold side; rw [Finset.prod_range_succ]
    have hk : (K n : ℝ) ≠ 0 := by have := hK n; exact_mod_cast (by omega : K n ≠ 0)
    rw [e]
    ext <;> push_cast <;> field_simp

lemma grid_anti {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) : Antitone (grid K) := by
  refine antitone_nat_of_succ_le fun n => ?_
  intro z hz
  simp only [grid, Set.mem_iUnion] at hz ⊢
  obtain ⟨q, ⟨p, hp, a, ha, b, hb, rfl⟩, h1, h2⟩ := hz
  refine ⟨p, hp, ?_⟩
  have e : side K (n + 1) = side K n * ((K n : ℝ) ^ 2)⁻¹ := by
    unfold side; rw [Finset.prod_range_succ]
  have hs := side_pos hK n
  have hk : (2 : ℝ) ≤ K n := by exact_mod_cast hK n
  have aux : ∀ a : ℕ, a < K n → 0 ≤ side K n * ((a : ℝ) / K n) ∧
      side K n * ((a : ℝ) / K n) + side K (n + 1) ≤ side K n := by
    intro a ha
    have ha' : (a : ℝ) + 1 ≤ K n := by exact_mod_cast ha
    refine ⟨by positivity, ?_⟩
    rw [e, ← mul_add]
    refine mul_le_of_le_one_right hs.le ?_
    have h3 : ((K n : ℝ) ^ 2)⁻¹ ≤ 1 / K n := by
      rw [one_div]; refine inv_anti₀ (by positivity) ?_; nlinarith
    calc (a : ℝ) / K n + ((K n : ℝ) ^ 2)⁻¹ ≤ a / K n + 1 / K n := by gcongr
      _ = (a + 1) / K n := by ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact ha'
  obtain ⟨a1, a2⟩ := aux a ha
  obtain ⟨b1, b2⟩ := aux b hb
  simp only [Set.mem_Icc] at h1 h2
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- the length of the projection -/
noncomputable def ph (K : ℕ → ℕ) (n : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  volume ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' grid K n)

lemma ph_le {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) (θ : ℝ) : ph K n θ ≤ ENNReal.ofReal (side K n) *
    volume {x : ℝ | ∃ p ∈ S K n ×ˢ S K n, |vl (Real.cos θ) (Real.sin θ) p - x| ≤ 2} := by
  have hs := side_pos hK n
  have hc := Real.abs_cos_le_one θ
  have hs' := Real.abs_sin_le_one θ
  have hsub : (fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' grid K n ⊆
      (fun x => x * (side K n)⁻¹) ⁻¹'
        {x : ℝ | ∃ p ∈ S K n ×ˢ S K n, |vl (Real.cos θ) (Real.sin θ) p - x| ≤ 2} := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [grid, Set.mem_iUnion] at hz
    obtain ⟨q, hq, h1, h2⟩ := hz
    obtain ⟨A, hA, B, hB, rfl⟩ := corner_mem hK n q hq
    refine ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, ?_⟩
    simp only [Set.mem_Icc] at h1 h2
    have u1 : |z.1 * (side K n)⁻¹ - A| ≤ 1 := by
      rw [show z.1 * (side K n)⁻¹ - A = (z.1 - side K n * A) / side K n by field_simp, abs_div,
        abs_of_pos hs, div_le_one hs, abs_le]
      constructor <;> linarith
    have u2 : |z.2 * (side K n)⁻¹ - B| ≤ 1 := by
      rw [show z.2 * (side K n)⁻¹ - B = (z.2 - side K n * B) / side K n by field_simp, abs_div,
        abs_of_pos hs, div_le_one hs, abs_le]
      constructor <;> linarith
    unfold vl
    simp only
    rw [show Real.cos θ * A + Real.sin θ * B - (z.1 * Real.cos θ + z.2 * Real.sin θ) * (side K n)⁻¹
      = -(Real.cos θ * (z.1 * (side K n)⁻¹ - A) + Real.sin θ * (z.2 * (side K n)⁻¹ - B)) by ring,
      abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ),
      abs_nonneg (z.1 * (side K n)⁻¹ - A), abs_nonneg (z.2 * (side K n)⁻¹ - B)]
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Real.volume_preimage_mul_right (by positivity), inv_inv, abs_of_pos hs]

/-- normalised energy -/
noncomputable def En (K : ℕ → ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  side K n * ∫ y, (1 - Ef (Real.cos θ) (Real.sin θ) (S K n) y ^ 2)

lemma En_nonneg {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (θ : ℝ) (n : ℕ) : 0 ≤ En K θ n := by
  refine mul_nonneg (side_pos hK n).le (integral_nonneg fun y => ?_)
  have h1 := Ef_pos (Real.cos θ) (Real.sin θ) (S K n) y
  have h2 := Ef_le (Real.cos θ) (Real.sin θ) (S K n) y
  simp only [Pi.zero_apply]; nlinarith

lemma En_step {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (θ : ℝ) (n : ℕ) :
    side K (n + 1) * ∫ y, (Ef (Real.cos θ) (Real.sin θ) (S K (n + 1)) y
      - Ef (Real.cos θ) (Real.sin θ) (S K (n + 1)) (y + Real.cos θ)) ^ 2 ≤
    8 * (En K θ n - En K θ (n + 1)) := by
  have h := energy K hK n (Real.cos θ) (Real.sin θ) (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
  have hs := side_pos hK (n + 1)
  have e : side K n = side K (n + 1) * (K n : ℝ) ^ 2 := by
    have hk : (K n : ℝ) ≠ 0 := by have := hK n; exact_mod_cast (by omega : K n ≠ 0)
    unfold side; rw [Finset.prod_range_succ]; field_simp
  refine (mul_le_mul_of_nonneg_left h hs.le).trans (le_of_eq ?_)
  unfold En; rw [e]; ring

lemma En_zero (K : ℕ → ℕ) (θ : ℝ) : En K θ 0 ≤ 4 := by
  have hc := Real.abs_cos_le_one θ
  have hs := Real.abs_sin_le_one θ
  have h0 : side K 0 = 1 := by simp [side]
  rw [En, h0, one_mul]
  have : ∫ y, (1 - Ef (Real.cos θ) (Real.sin θ) (S K 0) y ^ 2) ≤
      ∫ y, (Set.Icc (-2 : ℝ) 2).indicator (fun _ => (1 : ℝ)) y := by
    refine integral_mono (Ef_int _ _ hc hs _)
      ((integrable_indicator_iff measurableSet_Icc).2 (by simp)) fun y => ?_
    by_cases hy : y ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem hy]
      have := sq_nonneg (Ef (Real.cos θ) (Real.sin θ) (S K 0) y); simp only; linarith
    · rw [Set.indicator_of_notMem hy]
      have h2 : 2 ≤ |y| := by
        by_contra h; exact hy (Set.mem_Icc.2 (abs_le.1 (not_le.1 h).le))
      have : G (Real.cos θ) (Real.sin θ) (S K 0) y = 0 := by
        simp [G, S, P_zero _ _ _ hc hs h2]
      simp [Ef, this]
  refine this.trans ?_
  rw [integral_indicator measurableSet_Icc]
  simp; norm_num

lemma En_anti {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (θ : ℝ) : Antitone (En K θ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have := En_step hK θ n
  have h2 : 0 ≤ side K (n + 1) * ∫ y, (Ef (Real.cos θ) (Real.sin θ) (S K (n + 1)) y
      - Ef (Real.cos θ) (Real.sin θ) (S K (n + 1)) (y + Real.cos θ)) ^ 2 :=
    mul_nonneg (side_pos hK _).le (integral_nonneg fun y => sq_nonneg _)
  linarith

lemma ph_anti {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (θ : ℝ) : Antitone fun n => ph K n θ :=
  fun _ _ h => measure_mono (Set.image_mono (grid_anti hK h))

lemma ph_four {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) (θ : ℝ) : ph K n θ ≤ ENNReal.ofReal 4 := by
  refine (ph_anti hK θ (Nat.zero_le n)).trans ((ph_le hK 0 θ).trans ?_)
  have h0 : side K 0 = 1 := by simp [side]
  rw [h0, ENNReal.ofReal_one, one_mul]
  have : {x : ℝ | ∃ p ∈ S K 0 ×ˢ S K 0, |vl (Real.cos θ) (Real.sin θ) p - x| ≤ 2} ⊆ Set.Icc (-2) 2 := by
    rintro x ⟨p, hp, hx⟩
    simp only [S, Finset.mem_product, Finset.mem_singleton] at hp
    simp only [vl, hp.1, hp.2] at hx
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub, abs_neg] at hx
    exact Set.mem_Icc.2 (abs_le.1 hx)
  refine (measure_mono this).trans ?_
  rw [Real.volume_Icc]; norm_num

lemma uniform (M0 : ℕ) (hM : 1 ≤ M0) : ∃ m : ℕ, ∀ K : ℕ → ℕ, (∀ j, 2 ≤ K j) →
    favard (grid K m) ≤ ENNReal.ofReal (36 / M0) := by
  have hπ := Real.pi_pos
  set ν := 7 * M0 with hν
  have hM0r : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
  have hCb : 0 < Cb ν := by unfold Cb; positivity
  set η : ℝ := min 1 (1 / (Cb ν * M0)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηC : Cb ν * η ≤ 1 / M0 := by
    calc Cb ν * η ≤ Cb ν * (1 / (Cb ν * M0)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨C, hC, hglob⟩ := glob M0 hM η hη0 hη1
  set q : ℕ := ⌈64 * C * M0⌉₊ + 1 with hq
  have hqr : 64 * C * M0 ≤ q := (Nat.le_ceil _).trans (by rw [hq]; push_cast; linarith)
  have hq0 : (0 : ℝ) < q := by rw [hq]; positivity
  refine ⟨ν + q, fun K hK => ?_⟩
  -- the block at every level
  have hlev : ∀ j, ν ≤ pr K (ν + j + 1) := by
    intro j
    have h1 : 2 ^ (ν + j + 1) ≤ pr K (ν + j + 1) := by
      have := Finset.prod_le_prod (s := Finset.range (ν + j + 1)) (f := fun _ => 2) (g := K)
        fun i _ => hK i
      simpa [pr] using this
    have h2 : ν + j + 1 < 2 ^ (ν + j + 1) := Nat.lt_two_pow_self
    omega
  choose T0 L k l hB hR using fun j => blk K hK ν (by omega) (ν + j + 1) (hlev j)
  let B : ℕ → Set ℝ := fun j => toMeasurable volume
    {θ ∈ Set.Icc 0 Real.pi | ¬ Gen (k j) (l j) ν η (Real.cos θ) (Real.sin θ)}
  have hBm : ∀ j, MeasurableSet (B j) := fun j => measurableSet_toMeasurable _ _
  have hBv : ∀ j, volume (B j) ≤ ENNReal.ofReal (1 / M0) := fun j => by
    rw [measure_toMeasurable]
    exact (bad _ _ ν (hB j).hk (hB j).hl (by omega) η hη0).trans (ENNReal.ofReal_le_ofReal hηC)
  let h : ℝ → ℝ≥0∞ := fun θ => ∑ j ∈ Finset.range q, (B j).indicator (fun _ => 1) θ
  have hhm : Measurable h := Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.indicator (hBm j)
  set Z : Set ℝ := {θ | ENNReal.ofReal (q / 2) ≤ h θ} with hZ
  have hZm : MeasurableSet Z := measurableSet_le measurable_const hhm
  have hZv : volume Z ≤ ENNReal.ofReal (2 / M0) := by
    have h1 := mul_meas_ge_le_lintegral (μ := volume) hhm (ENNReal.ofReal (q / 2))
    have h2 : ∫⁻ θ, h θ ≤ ENNReal.ofReal (q * (1 / M0)) := by
      simp only [h]
      rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hBm j)]
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (1 / M0)) fun j _ => ?_).trans ?_
      · rw [lintegral_indicator (hBm j), setLIntegral_const, one_mul]; exact hBv j
      · rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    have h3 := h1.trans h2
    have h4 : ENNReal.ofReal (q / 2 : ℝ) ≠ 0 := by simpa using hq0
    rw [show (2 : ℝ) / M0 = (q * (1 / M0)) / (q / 2) by field_simp,
      ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.le_div_iff_mul_le (Or.inl h4) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3
  have key : ∀ θ ∈ Set.Icc 0 Real.pi, ph K (ν + q) θ ≤
      ENNReal.ofReal (33 / M0) + Z.indicator (fun _ => ENNReal.ofReal 4) θ := by
    intro θ hθ
    by_cases hz : θ ∈ Z
    · rw [Set.indicator_of_mem hz]; exact (ph_four hK _ θ).trans le_add_self
    rw [Set.indicator_of_notMem hz, add_zero]
    by_contra hph
    rw [not_le] at hph
    apply hz
    -- generic levels have a definite energy drop
    have drop : ∀ j ∈ Finset.range q, θ ∉ B j →
        1 / (8 * C * M0) ≤ En K θ (ν + j) - En K θ (ν + (j + 1)) := by
      intro j hj hjB
      have hg : Gen (k j) (l j) ν η (Real.cos θ) (Real.sin θ) := by
        by_contra hg; exact hjB (subset_toMeasurable _ _ ⟨hθ, hg⟩)
      have g1 := hglob (S K (ν + j + 1)) (T0 j) (L j) (k j) (l j) (hB j) (Real.cos θ) (Real.sin θ)
        (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) hg
      have g2 := ph_anti hK θ (show ν + j + 1 ≤ ν + q by have := Finset.mem_range.1 hj; omega)
      have g3 := ph_le hK (ν + j + 1) θ
      have hsp := side_pos hK (ν + j + 1)
      have g4 := (hph.trans_le g2).trans_le (g3.trans (mul_le_mul_right g1 _))
      rw [← ENNReal.ofReal_mul hsp.le] at g4
      have g5 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 g4
      have g6 := En_step hK θ (ν + j)
      set Dc := ∫ y, (Ef (Real.cos θ) (Real.sin θ) (S K (ν + j + 1)) y
        - Ef (Real.cos θ) (Real.sin θ) (S K (ν + j + 1)) (y + Real.cos θ)) ^ 2
      have g7 : side K (ν + j + 1) * (32 * ((k j : ℝ) ^ 2 * (l j) ^ 2 * (T0 j).card ^ 2) / M0) ≤ 32 / M0 := by
        have : ((k j : ℝ) ^ 2 * (l j) ^ 2 * (T0 j).card ^ 2) ≤ (pr K (ν + j + 1) : ℝ) ^ 2 := by
          exact_mod_cast hR j
        have hp : (0 : ℝ) < pr K (ν + j + 1) := by exact_mod_cast pr_pos hK _
        rw [side_eq]
        calc ((pr K (ν + j + 1) : ℝ) ^ 2)⁻¹ * (32 * ((k j : ℝ) ^ 2 * (l j) ^ 2 * (T0 j).card ^ 2) / M0)
            ≤ ((pr K (ν + j + 1) : ℝ) ^ 2)⁻¹ * (32 * (pr K (ν + j + 1) : ℝ) ^ 2 / M0) := by gcongr
          _ = _ := by field_simp
      have g8 : (33 : ℝ) / M0 = 32 / M0 + 1 / M0 := by ring
      have g9 : 1 / M0 ≤ C * (8 * (En K θ (ν + j) - En K θ (ν + (j + 1)))) := by
        have : C * (side K (ν + j + 1) * Dc) ≤ C * (8 * (En K θ (ν + j) - En K θ (ν + (j + 1)))) :=
          mul_le_mul_of_nonneg_left g6 hC.le
        nlinarith
      rw [div_le_iff₀ (by positivity)] at g9 ⊢
      linarith
    have tele := Finset.sum_range_sub' (fun j => En K θ (ν + j)) q
    have hE4 : En K θ (ν + 0) ≤ 4 := (En_anti hK θ (Nat.zero_le _)).trans (En_zero K θ)
    have hEq := En_nonneg hK θ (ν + q)
    classical
    have hcnt : (((Finset.range q).filter fun j => θ ∉ B j).card : ℝ) * (1 / (8 * C * M0)) ≤ 4 := by
      calc _ = ∑ j ∈ (Finset.range q).filter (fun j => θ ∉ B j), 1 / (8 * C * M0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ (Finset.range q).filter (fun j => θ ∉ B j),
            (En K θ (ν + j) - En K θ (ν + (j + 1))) := Finset.sum_le_sum fun j hj =>
              drop j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
        _ ≤ ∑ j ∈ Finset.range q, (En K θ (ν + j) - En K θ (ν + (j + 1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              sub_nonneg.2 (En_anti hK θ (by omega))
        _ ≤ 4 := by rw [tele]; linarith
    have hcnt2 : (((Finset.range q).filter fun j => θ ∉ B j).card : ℝ) ≤ q / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)] at hcnt
      linarith
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range q) (fun j => θ ∈ B j)
    rw [Finset.card_range] at hsplit
    have hsplitr : (((Finset.range q).filter fun j => θ ∈ B j).card : ℝ) +
      ((Finset.range q).filter fun j => θ ∉ B j).card = q := by exact_mod_cast hsplit
    have hval : h θ = (((Finset.range q).filter fun j => θ ∈ B j).card : ℝ≥0∞) := by
      simp only [h, Set.indicator_apply]
      rw [Finset.sum_ite]; simp
    show ENNReal.ofReal (q / 2) ≤ h θ
    rw [hval, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint : ∫⁻ θ in Set.Icc 0 Real.pi, ph K (ν + q) θ ≤ ENNReal.ofReal (33 / M0 * Real.pi + 4 * (2 / M0)) := by
    refine (setLIntegral_mono' measurableSet_Icc key).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_indicator hZm, setLIntegral_const]
    gcongr
  unfold favard
  refine (mul_le_mul_right hint _).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hπ, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hπ]
  have : (0 : ℝ) < M0 := by linarith
  have h3 := Real.pi_gt_three
  rw [show Real.pi * (36 / M0) = 33 / M0 * Real.pi + 3 * Real.pi / M0 by ring,
    show (4 : ℝ) * (2 / M0) = 8 / M0 by ring]
  gcongr
  linarith

theorem solution : Statement := by
  let g : ℕ → ℝ≥0∞ := fun n => ⨆ (K : ℕ → ℕ) (_ : ∀ j, 2 ≤ K j), favard (grid K n)
  have mono : ∀ (K : ℕ → ℕ), (∀ j, 2 ≤ K j) → Antitone fun n => favard (grid K n) := by
    intro K hK m n hmn
    unfold favard
    exact mul_le_mul_right (lintegral_mono fun θ => ph_anti hK θ hmn) _
  have g4 : ∀ n, g n ≤ ENNReal.ofReal 4 := by
    intro n
    refine iSup₂_le fun K hK => ?_
    unfold favard
    refine (mul_le_mul_right (lintegral_mono fun θ => ph_four hK n θ) _).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top, mul_one]
  have gfin : ∀ n, g n ≠ ∞ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (g4 n)
  refine ⟨fun n => (g n).toReal, ?_, fun K hK n => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M0, hM0⟩ := exists_nat_gt (36 / ε)
    have hpos : (0 : ℝ) < M0 := lt_trans (by positivity) hM0
    obtain ⟨m, hm⟩ := uniform M0 (by exact_mod_cast hpos)
    refine ⟨m, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have h1 : g n ≤ ENNReal.ofReal (36 / M0) :=
      iSup₂_le fun K hK => (mono K hK hn).trans (hm K hK)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans_lt ?_
    rw [div_lt_iff₀ hpos]; rw [div_lt_iff₀ hε] at hM0; linarith
  · rw [ENNReal.ofReal_toReal (gfin n)]
    exact le_iSup₂ (f := fun (K : ℕ → ℕ) (_ : ∀ j, 2 ≤ K j) => favard (grid K n)) K hK
