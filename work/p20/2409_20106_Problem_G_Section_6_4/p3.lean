/-! ### Part 4: the characteristic polynomial of the Burau matrix -/

section burau
variable {K : Type*} [Field K]

/-- Add a fixed strand at the end. -/
def emb {m : ℕ} (M : Matrix (Fin m) (Fin m) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  fun a b => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) b)
    (fun i => Fin.lastCases 0 (fun j => M i j) b) a

@[simp] lemma emb_ll {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    emb M (Fin.last m) (Fin.last m) = 1 := by simp [emb]
@[simp] lemma emb_lc {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (j : Fin m) :
    emb M (Fin.last m) j.castSucc = 0 := by simp [emb]
@[simp] lemma emb_cl {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (i : Fin m) :
    emb M i.castSucc (Fin.last m) = 0 := by simp [emb]
@[simp] lemma emb_cc {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    emb M i.castSucc j.castSucc = M i j := by simp [emb]

lemma emb_mul {m : ℕ} (M N : Matrix (Fin m) (Fin m) K) : emb (M * N) = emb M * emb N := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
    simp [Matrix.mul_apply]

lemma emb_one {m : ℕ} : emb (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext a b
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
  · simp
  · simp [(Fin.castSucc_lt_last j).ne']
  · simp [(Fin.castSucc_lt_last i).ne]
  · simp [Matrix.one_apply]

lemma emb_gen {m : ℕ} (t s : K) (i : ℕ) (pos : Bool) (hi : i + 1 < m) :
    emb (burauGen m t s i pos) = burauGen (m + 1) t s i pos := by
  ext a b
  refine Fin.lastCases ?_ (fun i' => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
  · rw [emb_ll, burauGen]
    simp only [Fin.val_last]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp
  · rw [emb_lc, burauGen]
    simp only [Fin.val_last]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (Fin.castSucc_lt_last j).ne']
  · rw [emb_cl, burauGen]
    simp only [Fin.val_last]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (Fin.castSucc_lt_last i').ne]
  · rw [emb_cc]; simp [burauGen]

/-- the matrix of `σ₁ σ₂⁻¹ ⋯` with `m` letters on `m+1` strands -/
def Cm (t s : K) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  ((List.range m).map fun i => burauGen (m + 1) t s i (decide (i % 2 = 0))).prod

lemma emb_prod {m : ℕ} (t s : K) (l : List ℕ) (hl : ∀ i ∈ l, i + 1 < m) :
    emb ((l.map fun i => burauGen m t s i (decide (i % 2 = 0))).prod) =
      (l.map fun i => burauGen (m + 1) t s i (decide (i % 2 = 0))).prod := by
  induction l with
  | nil => simp [emb_one]
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, emb_mul,
      ih fun i hi => hl i (List.mem_cons_of_mem _ hi), emb_gen _ _ _ _ (hl a List.mem_cons_self)]

lemma Cm_succ (t s : K) (m : ℕ) : Cm t s (m + 1) =
    emb (Cm t s m) * burauGen (m + 2) t s m (decide (m % 2 = 0)) := by
  rw [Cm, List.range_succ, List.map_append, List.prod_append, Cm, emb_prod]
  · simp
  · intro i hi; have := List.mem_range.1 hi; omega

/-- `det (x - M)` with the last column replaced by `w`. -/
def Dn {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (x : K) (w : Fin (m + 1) → K) : K :=
  ((x • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - M).updateCol (Fin.last m) w).det

lemma Dn_lin {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (x α β : K)
    (v w : Fin (m + 1) → K) : Dn M x (α • v + β • w) = α * Dn M x v + β * Dn M x w := by
  rw [Dn, det_updateCol_add, det_updateCol_smul, det_updateCol_smul]; rfl

/-- One more letter, acting on the last old strand and the new strand. -/
lemma Dn_step {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (M' : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (x a b c d : K)
    (h1 : ∀ i j : Fin (m + 1), M' i.castSucc j.castSucc =
      if j = Fin.last m then a * M i (Fin.last m) else M i j)
    (_h2 : ∀ i : Fin (m + 1), M' i.castSucc (Fin.last _) = b * M i (Fin.last m))
    (h3 : ∀ j : Fin (m + 1), M' (Fin.last _) j.castSucc = if j = Fin.last m then c else 0)
    (_h4 : M' (Fin.last _) (Fin.last _) = d) (w : Fin (m + 2) → K) :
    Dn M' x w = w (Fin.last _) * (x * Dn M x (Pi.single (Fin.last m) 1)
        - a * Dn M x (fun i => M i (Fin.last m))) + c * Dn M x (fun i => w i.castSucc) := by
  have hcol : x * Dn M x (Pi.single (Fin.last m) 1) - a * Dn M x (fun i => M i (Fin.last m)) =
      Dn M x (x • Pi.single (Fin.last m) 1 + (-a) • fun i => M i (Fin.last m)) := by
    rw [Dn_lin]; ring
  rw [hcol, Dn, det_succ_row _ (Fin.last (m + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hz : ∀ j : Fin m, (x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) - M').updateCol
      (Fin.last (m + 1)) w (Fin.last (m + 1)) j.castSucc.castSucc = 0 := fun j => by
    rw [updateCol_ne (Fin.castSucc_lt_last _).ne, Matrix.sub_apply, h3,
      ite_eq_right (Fin.castSucc_lt_last j).ne, Matrix.smul_apply,
      Matrix.one_apply_ne (Fin.castSucc_lt_last _).ne']
    simp
  have hc : (x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) - M').updateCol
      (Fin.last (m + 1)) w (Fin.last (m + 1)) (Fin.last m).castSucc = -c := by
    rw [updateCol_ne (Fin.castSucc_lt_last _).ne, Matrix.sub_apply, h3, ite_eq_left rfl,
      Matrix.smul_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last _).ne']
    simp
  have hs0 : ∑ i : Fin m, (-1 : K) ^ ((Fin.last (m + 1) : Fin (m + 2)).val + i.castSucc.castSucc.val) *
      (x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) - M').updateCol
        (Fin.last (m + 1)) w (Fin.last (m + 1)) i.castSucc.castSucc *
      (((x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) - M').updateCol
        (Fin.last (m + 1)) w).submatrix (Fin.last (m + 1)).succAbove
          i.castSucc.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hz]; ring
  rw [hs0, hc, updateCol_self]
  have m1 : ((x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) - M').updateCol
      (Fin.last (m + 1)) w).submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
      (x • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - M).updateCol (Fin.last m)
        (x • Pi.single (Fin.last m) 1 + (-a) • fun i => M i (Fin.last m)) := by
    ext i j
    rw [submatrix_apply, Fin.succAbove_last, updateCol_ne (Fin.castSucc_lt_last _).ne,
      Matrix.sub_apply, h1, Matrix.smul_apply, updateCol_apply]
    by_cases hj : j = Fin.last m
    · subst hj
      simp only [ite_true, Matrix.one_apply, Fin.castSucc_inj, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      ring
    · simp only [hj, ite_false, Matrix.one_apply, Fin.castSucc_inj, Matrix.sub_apply,
        Matrix.smul_apply]
  have m2 : ((x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) K) - M').updateCol
      (Fin.last (m + 1)) w).submatrix (Fin.last (m + 1)).succAbove
        (Fin.last m).castSucc.succAbove =
      (x • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - M).updateCol (Fin.last m)
        (fun i => w i.castSucc) := by
    ext i j
    rw [submatrix_apply, Fin.succAbove_last]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [updateCol_self, Fin.succAbove_castSucc_self, Fin.succ_last, updateCol_self]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by
          rw [Fin.castSucc_lt_castSucc_iff]; exact Fin.castSucc_lt_last j),
        updateCol_ne (Fin.castSucc_lt_last _).ne, updateCol_ne (Fin.castSucc_lt_last _).ne,
        Matrix.sub_apply, Matrix.sub_apply, h1, ite_eq_right (Fin.castSucc_lt_last j).ne]
      simp only [Matrix.smul_apply, Matrix.one_apply, Fin.castSucc_inj]
  rw [m1, m2]
  simp only [Fin.val_last, Fin.val_castSucc, Dn]
  have s1 : (-1 : K) ^ (m + 1 + m) = -1 := Odd.neg_one_pow ⟨m, by ring⟩
  have s2 : (-1 : K) ^ (m + 1 + (m + 1)) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
  rw [s1, s2]; ring

/-- `H_m(x)`: the minor of `x - C_m` without last row and column. -/
def Hn (t s x : K) (m : ℕ) : K := Dn (Cm t s m) x (Pi.single (Fin.last m) 1)
/-- `G_m(x)`: `x - C_m` with last column replaced by that of `C_m`. -/
def Gn (t s x : K) (m : ℕ) : K := Dn (Cm t s m) x (fun i => Cm t s m i (Fin.last m))

lemma HG_step (t s x : K) (m : ℕ) (a b c d : K)
    (ha : a = if m % 2 = 0 then 1 - t else 0) (hb : b = if m % 2 = 0 then t else 1)
    (hc : c = if m % 2 = 0 then 1 else s) (hd : d = if m % 2 = 0 then 0 else 1 - s) :
    Hn t s x (m + 1) = x * Hn t s x m - a * Gn t s x m ∧
    Gn t s x (m + 1) = d * (x * Hn t s x m - a * Gn t s x m) + c * b * Gn t s x m := by
  have g1 : ∀ i j : Fin (m + 1), Cm t s (m + 1) i.castSucc j.castSucc =
      if j = Fin.last m then a * Cm t s m i (Fin.last m) else Cm t s m i j := fun i j => by
    rw [Cm_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, emb_cl, zero_mul, add_zero]
    simp only [emb_cc]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [ite_eq_left rfl, Finset.sum_eq_single (Fin.last m)]
      · rw [ha]; simp [burauGen, mul_comm]
      · intro b _ hb
        have : b.val ≠ m := fun h => hb (Fin.ext h)
        have h2 := b.isLt
        rw [burauGen]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by simpa using hb), mul_zero]
      · simp
    · rw [ite_eq_right (Fin.castSucc_lt_last j).ne, Finset.sum_eq_single j.castSucc]
      · have h2 := j.isLt
        rw [burauGen]
        simp only [Fin.val_castSucc]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        simp
      · intro b _ hb
        have h2 := j.isLt
        have h3 := b.isLt
        rw [burauGen]
        simp only [Fin.val_castSucc]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by simpa using hb), mul_zero]
      · simp
  have g2 : ∀ i : Fin (m + 1), Cm t s (m + 1) i.castSucc (Fin.last _) =
      b * Cm t s m i (Fin.last m) := fun i => by
    rw [Cm_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, emb_cl, zero_mul, add_zero]
    simp only [emb_cc]
    rw [Finset.sum_eq_single (Fin.last m)]
    · rw [hb]; simp [burauGen, mul_comm]
    · intro b _ hb
      have : b.val ≠ m := fun h => hb (Fin.ext h)
      have h2 := b.isLt
      rw [burauGen]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (Fin.castSucc_lt_last _).ne, mul_zero]
    · simp
  have g3 : ∀ j : Fin (m + 1), Cm t s (m + 1) (Fin.last _) j.castSucc =
      if j = Fin.last m then c else 0 := fun j => by
    rw [Cm_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, emb_ll, one_mul]
    simp only [emb_lc, zero_mul, Finset.sum_const_zero, zero_add]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [ite_eq_left rfl, hc]; simp [burauGen]
    · have h2 := j.isLt
      rw [burauGen]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (Fin.castSucc_lt_last _).ne',
        ite_eq_right (Fin.castSucc_lt_last _).ne]
  have g4 : Cm t s (m + 1) (Fin.last _) (Fin.last _) = d := by
    rw [Cm_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, emb_ll, one_mul]
    simp only [emb_lc, zero_mul, Finset.sum_const_zero, zero_add]
    rw [hd]; simp [burauGen]
  constructor
  · rw [Hn, Dn_step _ _ x a b c d g1 g2 g3 g4]
    have : (fun i : Fin (m + 1) => (Pi.single (Fin.last (m + 1)) 1 : Fin (m + 2) → K) i.castSucc)
        = (0 : K) • (0 : Fin (m + 1) → K) + (0 : K) • 0 := by
      ext i; simp [(Fin.castSucc_lt_last i).ne]
    rw [this, Dn_lin]; simp [Hn, Gn]
  · rw [Gn, Dn_step _ _ x a b c d g1 g2 g3 g4, g4]
    have : (fun i : Fin (m + 1) => Cm t s (m + 1) i.castSucc (Fin.last (m + 1)))
        = b • (fun i => Cm t s m i (Fin.last m)) + (0 : K) • 0 := by
      ext i; simp [g2]
    rw [this, Dn_lin]; simp [Hn, Gn]; ring

lemma HG_zero (t s x : K) : Hn t s x 0 = 1 ∧ Gn t s x 0 = 1 := by
  constructor <;> simp [Hn, Gn, Dn, Cm]

lemma char_eq (t s x : K) (m : ℕ) :
    (x • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - Cm t s m).det =
      x * Hn t s x m - Gn t s x m := by
  have h1 : x * Hn t s x m - Gn t s x m = Dn (Cm t s m) x
      (x • Pi.single (Fin.last m) 1 + (-1 : K) • fun i => Cm t s m i (Fin.last m)) := by
    rw [Dn_lin, Hn, Gn]; ring
  rw [h1, Dn]
  congr 1
  conv_lhs => rw [← updateCol_eq_self (x • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - Cm t s m)
    (Fin.last m)]
  congr 1
  ext i
  simp [Matrix.one_apply, Pi.single_apply, sub_eq_add_neg]

lemma HG_two (t s x : K) (k : ℕ) :
    (Hn t s x (2 * k + 1) = x * Hn t s x (2 * k) - (1 - t) * Gn t s x (2 * k) ∧
     Gn t s x (2 * k + 1) = t * Gn t s x (2 * k)) ∧
    (Hn t s x (2 * k + 2) = x * Hn t s x (2 * k + 1) ∧
     Gn t s x (2 * k + 2) = (1 - s) * (x * Hn t s x (2 * k + 1)) + s * Gn t s x (2 * k + 1)) := by
  have h1 := HG_step t s x (2 * k) _ _ _ _ rfl rfl rfl rfl
  have h2 := HG_step t s x (2 * k + 1) _ _ _ _ rfl rfl rfl rfl
  have e1 : (2 * k) % 2 = 0 := by omega
  have e2 : ¬ (2 * k + 1) % 2 = 0 := by omega
  simp only [e1, e2, ite_true, ite_false] at h1 h2
  refine ⟨⟨h1.1, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h1.2]; ring
  · rw [h2.1]; ring
  · rw [h2.2]; ring

/-- The minor of `1 - C_m` is a unit. -/
lemma HG_one (t s : K) (k : ℕ) :
    Hn t s 1 (2 * k) = t ^ k ∧ Gn t s 1 (2 * k) = t ^ k := by
  induction k with
  | zero => simpa using HG_zero t s 1
  | succ k ih =>
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := HG_two t s 1 k
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, a4, a3, a1, a2, ih.1, ih.2]
    constructor
    · ring
    · ring

/-- Characteristic polynomial, by the two-step recurrence. -/
lemma char_rec (t s x y : K) (hts : t * s = 1) (hxy : x * y = 1) (e : K) (P : ℕ → K)
    (h0 : P 0 = 1) (h1 : P 1 = x + y + t + s - 2 + e)
    (hP : ∀ n, P (n + 2) = (x + y + t + s - 2) * P (n + 1) - P n) (δ : ℕ) (r : K)
    (hd : (δ = 0 ∧ e = 1 ∧ r = 1) ∨ (δ = 1 ∧ e = 0 ∧ r = x + t)) (k : ℕ) :
    (x * Hn t s x (2 * k + δ) - Gn t s x (2 * k + δ) = (x - 1) * r * x ^ k * P k) ∧
    (x * Hn t s x (2 * (k + 1) + δ) - Gn t s x (2 * (k + 1) + δ) =
      (x - 1) * r * x ^ (k + 1) * P (k + 1)) := by
  obtain ⟨z1, z2⟩ := HG_zero t s x
  have ht : t ≠ 0 := left_ne_zero_of_mul_eq_one hts
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  obtain rfl : s = t⁻¹ := eq_inv_of_mul_eq_one_right hts
  obtain rfl : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  induction k with
  | zero =>
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := HG_two t t⁻¹ x 0
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := HG_two t t⁻¹ x 1
    simp only [mul_zero, zero_add, mul_one] at *
    rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [add_zero]
      rw [z1, z2, h0, h1, a4, a3, a1, a2, z1, z2]
      constructor
      · ring
      · field_simp; ring
    · rw [h0, h1, a1, a2, z1, z2]
      constructor
      · ring
      · rw [show 2 + 1 = 3 by rfl] at *
        rw [b2, b1, a4, a3, a1, a2, z1, z2]
        field_simp; ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [hP]
    have hrec : ∀ m, x * Hn t t⁻¹ x (m + 4) - Gn t t⁻¹ x (m + 4) =
        x * (x + x⁻¹ + t + t⁻¹ - 2) * (x * Hn t t⁻¹ x (m + 2) - Gn t t⁻¹ x (m + 2))
          - x ^ 2 * (x * Hn t t⁻¹ x m - Gn t t⁻¹ x m) := by
      intro m
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := HG_two t t⁻¹ x j
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := HG_two t t⁻¹ x (j + 1)
        rw [show 2 * (j + 1) = 2 * j + 2 by ring] at b1 b2 b3 b4
        rw [show 2 * j + 4 = 2 * j + 2 + 2 by ring, b4, b3, b1, b2, a4, a3, a1, a2]
        field_simp; ring
      · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := HG_two t t⁻¹ x j
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := HG_two t t⁻¹ x (j + 1)
        obtain ⟨⟨c1, c2⟩, -⟩ := HG_two t t⁻¹ x (j + 2)
        rw [show 2 * (j + 1) = 2 * j + 2 by ring] at b1 b2 b3 b4
        rw [show 2 * (j + 2) = 2 * j + 2 + 2 by ring] at c1 c2
        rw [show 2 * j + 1 + 4 = 2 * j + 2 + 2 + 1 by ring,
          show 2 * j + 1 + 2 = 2 * j + 2 + 1 by ring, c1, c2, b4, b3, b1, b2, a4, a3]
        field_simp; ring
    have := hrec (2 * k + δ)
    rw [show 2 * k + δ + 4 = 2 * (k + 1 + 1) + δ by ring,
      show 2 * k + δ + 2 = 2 * (k + 1) + δ by ring, ih.1, ih.2] at this
    rw [this]; ring
end burau

