import Mathlib

namespace Swarm

open scoped InnerProductSpace ENNReal

/-- The Hilbert space `ℓ²(ℕ)`; the paper's `ℕ = {1, 2, …}` is shifted to `{0, 1, …}`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The standard orthonormal basis `E` of `ℓ²(ℕ)`. -/
noncomputable def e (n : ℕ) : L2 := lp.single 2 n (1 : ℂ)

/-- The sequence `(0, w 0 * f 0, w 1 * f 1, …)`. -/
def shiftSeq (w : ℕ → ℂ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => w n * f n

lemma memℓp_two_iff {α : Type*} {F : α → Type*} [∀ i, NormedAddCommGroup (F i)]
    {f : ∀ i, F i} : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by simp)]
  simp

lemma memℓp_shiftSeq_iff (w f : ℕ → ℂ) :
    Memℓp (shiftSeq w f) 2 ↔ Memℓp (fun n => w n * f n) 2 := by
  rw [memℓp_two_iff, memℓp_two_iff, ← summable_nat_add_iff 1]
  rfl

/-- The unilateral weighted shift `W_w` with weights `w`, on its maximal domain
`{f ∈ ℓ²(ℕ) : ∑ |w n * f n|² < ∞}`; it acts by `W_w (e n) = w n • e (n + 1)`. -/
def weightedShift (w : ℕ → ℂ) : L2 →ₗ.[ℂ] L2 where
  domain :=
    { carrier := {f | Memℓp (fun n => w n * f n) 2}
      zero_mem' := by
        change Memℓp (fun n => w n * (0 : ℂ)) 2
        simp only [mul_zero]
        exact zero_memℓp
      add_mem' := by
        intro f g hf hg
        have := Memℓp.add hf hg
        change Memℓp (fun n => w n * (f n + g n)) 2
        simp only [mul_add]
        exact this
      smul_mem' := by
        intro c f hf
        have := Memℓp.const_smul hf c
        change Memℓp (fun n => w n * (c * f n)) 2
        convert this using 2 with n
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  toFun :=
    { toFun := fun f => ⟨shiftSeq w f.1, (memℓp_shiftSeq_iff w _).2 f.2⟩
      map_add' := by
        intro f g
        ext n
        cases n with
        | zero => exact (add_zero (0 : ℂ)).symm
        | succ n => exact mul_add (w n) (f.1 n) (g.1 n)
      map_smul' := by
        intro c f
        ext n
        cases n with
        | zero => exact (mul_zero c).symm
        | succ n => exact mul_left_comm (w n) c (f.1 n) }

/-- A conjugation on a complex Hilbert space: an antilinear map `C` with `C² = I` and
`⟪C f, C g⟫ = ⟪g, f⟫`. -/
def IsConjugation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : H →ₗ⋆[ℂ] H) : Prop :=
  (∀ f, C (C f) = f) ∧ ∀ f g, ⟪C f, C g⟫_ℂ = ⟪g, f⟫_ℂ

/-- A densely defined operator `T` is `C`-symmetric if `T ⊆ C T* C`: every `f` in the domain of
`T` satisfies `C f ∈ D(T*)` and `T f = C (T* (C f))`. -/
def IsCSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : H →ₗ⋆[ℂ] H) (T : H →ₗ.[ℂ] H) : Prop :=
  Dense (T.domain : Set H) ∧
    ∀ f : T.domain, ∃ h : C f ∈ T.adjoint.domain, T f = C (T.adjoint ⟨C f, h⟩)

/-- The truncated weighted shift `J_μ` on `ℂ^(m+1)` with weights `μ 0, …, μ (m-1)`:
`J_μ e_k = μ k • e_(k+1)` for `k < m` and `J_μ e_m = 0`. -/
noncomputable def truncatedShift {m : ℕ} (μ : Fin m → ℂ) :
    EuclideanSpace ℂ (Fin (m + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (m + 1)) where
  toFun f := WithLp.toLp 2 (Fin.cons 0 fun k => μ k * f k.castSucc)
  map_add' f g := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [mul_add]
  map_smul' c f := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [mul_left_comm]

/-- The orthogonal sum `⨁ A i` of everywhere defined operators `A i` on `G i`: the operator on
the Hilbert sum of the `G i` with domain `{f : ∑ ‖A i (f i)‖² < ∞}` acting coordinatewise. -/
def orthogonalSum {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] (A : ∀ i, G i →ₗ[ℂ] G i) : lp G 2 →ₗ.[ℂ] lp G 2 where
  domain :=
    { carrier := {f | Memℓp (fun i => A i (f i)) 2}
      zero_mem' := by
        change Memℓp (fun i => A i 0) 2
        simp only [map_zero]
        exact zero_memℓp
      add_mem' := by
        intro f g hf hg
        have := Memℓp.add hf hg
        change Memℓp (fun i => A i (f i + g i)) 2
        simp only [map_add]
        exact this
      smul_mem' := by
        intro c f hf
        have := Memℓp.const_smul hf c
        change Memℓp (fun i => A i (c • f i)) 2
        simp only [map_smul]
        exact this }
  toFun :=
    { toFun := fun f => ⟨fun i => A i (f.1 i), f.2⟩
      map_add' := by
        intro f g
        ext i : 2
        exact map_add (A i) (f.1 i) (g.1 i)
      map_smul' := by
        intro c f
        ext i : 2
        exact map_smul (A i) c (f.1 i) }

/-- The conclusion of Theorem 28 of the paper for the operator `T` on `ℓ²(ℕ)`: `T` is an
orthogonal sum of truncated weighted shifts `J_{μ i}` on `ℂ^(m i + 1)` whose weights satisfy
`|μ_k| = |μ_{n-k}|`, `1 ≤ k ≤ n - 1`, `n = m i + 1` (with indices from `0`: `‖μ k‖ = ‖μ (m-1-k)‖`).
The identification `U` of `ℓ²(ℕ)` with `⨁ ℂ^(m i + 1)` is a mere relabelling `σ` of the standard
basis vectors, and it carries `T` to the orthogonal sum, domains included. -/
def IsSumOfSymmetricTruncatedShifts (T : L2 →ₗ.[ℂ] L2) : Prop :=
  ∃ (ι : Type) (m : ι → ℕ) (μ : ∀ i, Fin (m i) → ℂ)
    (U : L2 ≃ₗᵢ[ℂ] lp (fun i => EuclideanSpace ℂ (Fin (m i + 1))) 2),
    (∀ i k, ‖μ i k‖ = ‖μ i k.rev‖) ∧
    (∃ σ : (Σ i, Fin (m i + 1)) ≃ ℕ, ∀ f i j, U f i j = f (σ ⟨i, j⟩)) ∧
    (∀ f, f ∈ T.domain ↔ U f ∈ (orthogonalSum fun i => truncatedShift (μ i)).domain) ∧
    ∀ (f : T.domain) (h : U f ∈ (orthogonalSum fun i => truncatedShift (μ i)).domain),
      U (T f) = (orthogonalSum fun i => truncatedShift (μ i)) ⟨U f, h⟩

/-- Problem 29 of C. Benhida and P. Budzyński, "On complex symmetric weighted shifts"
(arXiv:2411.17664), answered affirmatively: if the unilateral weighted shift `W_w` is `C`-symmetric
for a conjugation `C` that maps the standard basis `E` into `D(W_w)`, then `W_w` can be decomposed
as in Theorem 28, i.e. it is an orthogonal sum of truncated weighted shifts with symmetric moduli
of weights. -/
def Statement : Prop :=
  ∀ (w : ℕ → ℂ) (C : L2 →ₗ⋆[ℂ] L2), IsConjugation C → IsCSymmetric C (weightedShift w) →
    (∀ n, C (e n) ∈ (weightedShift w).domain) →
      IsSumOfSymmetricTruncatedShifts (weightedShift w)


/-! ### Combinatorics of the zero pattern -/

/-- The two relations satisfied by the matrix `a j k = ⟪e j, C (e k)⟫`. -/
structure Rel (w : ℕ → ℂ) (a : ℕ → ℕ → ℂ) : Prop where
  symm : ∀ j k, a j k = a k j
  r1 : ∀ j k, w j * a j (k + 1) = w k * a (j + 1) k
  r2 : ∀ j k, star (w j) * a (j + 1) k = star (w k) * a j (k + 1)
  r0 : ∀ k, w k * a 0 k = 0
  ne : ∀ j, ∃ k, a j k ≠ 0

/-- `s` is the first index of a block. -/
def IsStart (w : ℕ → ℂ) (s : ℕ) : Prop := s = 0 ∨ ∃ r, s = r + 1 ∧ w r = 0

/-- The number of weights of the block that starts at `s`. -/
noncomputable def len (w : ℕ → ℂ) (s : ℕ) : ℕ := sInf {n | w (s + n) = 0}

/-- The list of the moduli of the weights of the block that starts at `s`. -/
noncomputable def word (w : ℕ → ℂ) (s : ℕ) : List ℝ :=
  List.ofFn (fun k : Fin (len w s) => ‖w (s + k)‖)

variable {w : ℕ → ℂ} {a : ℕ → ℕ → ℂ}

lemma Rel.step (h : Rel w a) {j k : ℕ} (hne : a (j + 1) k ≠ 0) :
    ‖w j‖ = ‖w k‖ ∧ (w k ≠ 0 → a j (k + 1) ≠ 0) := by
  have h1 := congrArg norm (h.r1 j k)
  have h2 := congrArg norm (h.r2 j k)
  simp only [norm_mul, norm_star] at h1 h2
  have hp : 0 < ‖a (j + 1) k‖ := norm_pos_iff.mpr hne
  constructor
  · have : ‖w j‖ ^ 2 * ‖a (j + 1) k‖ = ‖w k‖ ^ 2 * ‖a (j + 1) k‖ := by
      calc _ = ‖w j‖ * (‖w j‖ * ‖a (j + 1) k‖) := by ring
        _ = ‖w k‖ * (‖w j‖ * ‖a j (k + 1)‖) := by rw [h2]; ring
        _ = _ := by rw [h1]; ring
    have := mul_right_cancel₀ hp.ne' this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  · intro hw h0
    have := h.r1 j k
    rw [h0, mul_zero] at this
    exact mul_ne_zero hw hne this.symm

lemma Rel.step' (h : Rel w a) {j k : ℕ} (hne : a j (k + 1) ≠ 0) :
    ‖w j‖ = ‖w k‖ ∧ (w j ≠ 0 → a (j + 1) k ≠ 0) := by
  rw [h.symm] at hne
  obtain ⟨h1, h2⟩ := h.step hne
  exact ⟨h1.symm, fun hw => by rw [h.symm]; exact h2 hw⟩

lemma Rel.start (h : Rel w a) {s k : ℕ} (hs : IsStart w s) (hne : a s k ≠ 0) : w k = 0 := by
  rcases hs with rfl | ⟨r, rfl, hr⟩
  · exact (mul_eq_zero.mp (h.r0 k)).resolve_right hne
  · have := (h.step hne).1
    rw [hr, norm_zero] at this
    exact norm_eq_zero.mp this.symm

lemma exists_block (w : ℕ → ℂ) (k : ℕ) :
    ∃ s L, IsStart w s ∧ k = s + L ∧ ∀ i < L, w (s + i) ≠ 0 := by
  induction k with
  | zero => exact ⟨0, 0, Or.inl rfl, rfl, by simp⟩
  | succ k ih =>
    by_cases hk : w k = 0
    · exact ⟨k + 1, 0, Or.inr ⟨k, rfl, hk⟩, rfl, by simp⟩
    · obtain ⟨s, L, hs, rfl, hL⟩ := ih
      refine ⟨s, L + 1, hs, by ring, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hL i h
      · exact hk

lemma Rel.descend (h : Rel w a) {s s' L : ℕ} (hne : a s (s' + L) ≠ 0)
    (hL : ∀ i < L, w (s' + i) ≠ 0) : ∀ d ≤ L, a (s + d) (s' + (L - d)) ≠ 0 ∧
      ∀ i < d, ‖w (s + i)‖ = ‖w (s' + (L - 1 - i))‖ := by
  intro d
  induction d with
  | zero => intro _; exact ⟨by simpa using hne, by simp⟩
  | succ d ih =>
    intro hd
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : s' + (L - d) = s' + (L - (d + 1)) + 1 := by omega
    rw [e] at h1
    obtain ⟨h3, h4⟩ := h.step' h1
    have hw : w (s' + (L - (d + 1))) ≠ 0 := hL _ (by omega)
    have hw' : w (s + d) ≠ 0 := by
      rw [← norm_ne_zero_iff, h3]; exact norm_ne_zero_iff.mpr hw
    refine ⟨h4 hw', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact h2 i h
    · rw [h3]; congr 3; omega

lemma Rel.finite (h : Rel w a) (s : ℕ) : ∃ n, w (s + n) = 0 := by
  obtain ⟨k, hk⟩ := h.ne s
  obtain ⟨s', L, hs', rfl, hL⟩ := exists_block w k
  have h1 := (h.descend hk hL L le_rfl).1
  rw [Nat.sub_self, add_zero, h.symm] at h1
  exact ⟨L, h.start hs' h1⟩

lemma Rel.w_len (h : Rel w a) {s : ℕ} (hs : IsStart w s) : w (s + len w s) = 0 :=
  Nat.sInf_mem (s := {n | w (s + n) = 0}) (h.finite s)

lemma w_ne {s i : ℕ} (hi : i < len w s) : w (s + i) ≠ 0 :=
  fun h => Nat.notMem_of_lt_sInf hi h

lemma len_eq {s L : ℕ} (h0 : w (s + L) = 0) (hL : ∀ i < L, w (s + i) ≠ 0) : len w s = L := by
  apply le_antisymm
  · exact Nat.sInf_le h0
  · by_contra hlt
    exact hL _ (not_le.mp hlt) (Nat.sInf_mem (s := {n | w (s + n) = 0}) ⟨L, h0⟩)

lemma word_rev_iff {s s' : ℕ} : word w s = (word w s').reverse ↔
    len w s = len w s' ∧ ∀ i < len w s, ‖w (s + i)‖ = ‖w (s' + (len w s' - 1 - i))‖ := by
  constructor
  · intro h
    have hl : len w s = len w s' := by simpa [word] using congrArg List.length h
    refine ⟨hl, fun i hi => ?_⟩
    have := congrArg (fun l => l[i]?) h
    simpa [word, List.getElem?_reverse, hi, hl ▸ hi, List.getElem?_ofFn,
      show len w s' - 1 - i < len w s' by omega] using this
  · rintro ⟨hl, h⟩
    apply List.ext_getElem
    · simp [word, hl]
    · intro i h1 h2
      have hi : i < len w s := by simpa [word] using h1
      simpa [word] using h i hi

/-- A nonzero entry in the row of a block start sits in the column of the end of a block with
the reversed list of moduli. -/
lemma Rel.match (h : Rel w a) {s k : ℕ} (hs : IsStart w s) (hne : a s k ≠ 0) :
    ∃ s', IsStart w s' ∧ k = s' + len w s' ∧ word w s' = (word w s).reverse := by
  obtain ⟨s', L, hs', rfl, hL⟩ := exists_block w k
  have hk0 := h.start hs hne
  have hl' : len w s' = L := len_eq hk0 hL
  obtain ⟨h1, h2⟩ := h.descend hne hL L le_rfl
  rw [Nat.sub_self, add_zero, h.symm] at h1
  have hl : len w s = L := len_eq (h.start hs' h1) (fun i hi => by
    rw [← norm_ne_zero_iff, h2 i hi]; exact norm_ne_zero_iff.mpr (hL _ (by omega)))
  refine ⟨s', hs', by rw [hl'], ?_⟩
  exact word_rev_iff.mpr ⟨by rw [hl, hl'], fun i hi => by
    rw [hl'] at hi
    rw [hl, h2 _ (by omega)]; congr 3; omega⟩

/-- The starts of the blocks with a given list of moduli. -/
def Cls (w : ℕ → ℂ) (l : List ℝ) : Set ℕ := {s | IsStart w s ∧ word w s = l}

lemma start_unique {s j s' j' : ℕ} (hs : IsStart w s) (hs' : IsStart w s')
    (hj : j ≤ len w s) (hj' : j' ≤ len w s') (h : s + j = s' + j') : s = s' ∧ j = j' := by
  have key : ∀ {s j s' j' : ℕ}, IsStart w s' → j ≤ len w s → s + j = s' + j' → ¬ s < s' := by
    intro s j s' j' hs' hj h hlt
    rcases hs' with rfl | ⟨r, rfl, hr⟩
    · omega
    · exact w_ne (w := w) (s := s) (i := r - s) (by omega) (by rw [show s + (r - s) = r by omega]; exact hr)
  have h1 := key hs' hj h
  have h2 := key hs hj' h.symm
  omega

/-- A pairing of the blocks whose list of moduli is smaller than its reverse with those whose
list is larger. -/
lemma exists_pairing (hc : ∀ l, Nonempty (Cls w l ≃ Cls w l.reverse)) :
    ∃ τ : ℕ → ℕ, (∀ s, IsStart w s → IsStart w (τ s) ∧ word w (τ s) = (word w s).reverse) ∧
      (∀ s s', IsStart w s → IsStart w s' → τ s = τ s' → s = s') ∧
      (∀ t, IsStart w t → ∃ s, IsStart w s ∧ τ s = t) := by
  classical
  have φ : ∀ l, Cls w l ≃ Cls w l.reverse := fun l => (hc l).some
  refine ⟨fun s => if h : IsStart w s then (φ (word w s) ⟨s, h, rfl⟩ : ℕ) else 0, ?_, ?_, ?_⟩
  · intro s hs
    simp only [hs, dite_eq_left]
    exact (φ (word w s) ⟨s, hs, rfl⟩).2
  · intro s s' hs hs' h
    simp only [hs, hs', dite_eq_left] at h
    have gen : ∀ l l' (x : Cls w l) (y : Cls w l'), ((φ l x : ℕ) = φ l' y) → (x : ℕ) = y := by
      intro l l' x y hxy
      have hl : l = l' := by
        have h1 := (φ l x).2.2
        have h2 := (φ l' y).2.2
        rw [hxy, h2] at h1
        exact (List.reverse_injective h1).symm
      subst hl
      rw [(φ l).injective (Subtype.ext hxy)]
    exact gen _ _ _ _ h
  · intro t ht
    have : t ∈ Cls w (word w t).reverse.reverse := ⟨ht, by simp⟩
    obtain ⟨x, hx⟩ := (φ (word w t).reverse).surjective ⟨t, this⟩
    refine ⟨x, x.2.1, ?_⟩
    simp only [x.2.1, dite_eq_left]
    have gen : ∀ l (h : word w (x : ℕ) = l), (φ (word w x) ⟨x, x.2.1, rfl⟩ : ℕ) = φ l ⟨x, x.2.1, h⟩ := by
      rintro l rfl; rfl
    rw [gen _ x.2.2]
    exact congrArg Subtype.val hx

/-- The combinatorial form of the decomposition. -/
lemma exists_sigma (hfin : ∀ s, IsStart w s → w (s + len w s) = 0)
    (hc : ∀ l, Nonempty (Cls w l ≃ Cls w l.reverse)) :
    ∃ (ι : Type) (m : ι → ℕ) (σ : (Σ i, Fin (m i + 1)) ≃ ℕ),
      (∀ i (k : Fin (m i)), ‖w (σ ⟨i, k.castSucc⟩)‖ = ‖w (σ ⟨i, k.rev.castSucc⟩)‖) ∧
      (∀ i (k : Fin (m i)), w (σ ⟨i, k.castSucc⟩) ≠ 0 →
        σ ⟨i, k.succ⟩ = σ ⟨i, k.castSucc⟩ + 1) ∧
      (∀ i, w (σ ⟨i, Fin.last _⟩) = 0) := by
  classical
  obtain ⟨τ, hτ, hinj, hsurj⟩ := exists_pairing hc
  let P := {s : ℕ // IsStart w s ∧ word w s = (word w s).reverse}
  let Q := {s : ℕ // IsStart w s ∧ word w s < (word w s).reverse}
  let m : P ⊕ Q → ℕ := Sum.elim (fun s => len w s.1) (fun s => 2 * len w s.1 + 1)
  let f : (Σ i, Fin (m i + 1)) → ℕ := fun x => match x with
    | ⟨Sum.inl s, j⟩ => s.1 + j
    | ⟨Sum.inr s, j⟩ => if (j : ℕ) ≤ len w s.1 then s.1 + j else τ s.1 + (j - (len w s.1 + 1))
  have hlenτ : ∀ s, IsStart w s → len w (τ s) = len w s :=
    fun s hs => (word_rev_iff.mp (hτ s hs).2).1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨s | s, j⟩ ⟨s' | s', j'⟩ h
      · have hj : (j : ℕ) < len w s.1 + 1 := j.2
        have hj' : (j' : ℕ) < len w s'.1 + 1 := j'.2
        obtain ⟨h1, h2⟩ := start_unique s.2.1 s'.2.1 (by omega) (by omega) h
        obtain rfl : s = s' := Subtype.ext h1
        obtain rfl : j = j' := Fin.ext h2
        rfl
      · exfalso
        have hj : (j : ℕ) < len w s.1 + 1 := j.2
        have hj' : (j' : ℕ) < 2 * len w s'.1 + 1 + 1 := j'.2
        have e := hlenτ _ s'.2.1
        simp only [f] at h
        split_ifs at h with c
        · obtain ⟨h1, -⟩ := start_unique s.2.1 s'.2.1 (by omega) c h
          have := s'.2.2; rw [← h1] at this; exact this.ne s.2.2
        · obtain ⟨h1, -⟩ := start_unique s.2.1 (hτ _ s'.2.1).1 (by omega) (by omega) h
          have := s.2.2; rw [h1, (hτ _ s'.2.1).2, List.reverse_reverse] at this
          exact s'.2.2.ne this.symm
      · exfalso
        have hj : (j : ℕ) < 2 * len w s.1 + 1 + 1 := j.2
        have hj' : (j' : ℕ) < len w s'.1 + 1 := j'.2
        have e := hlenτ _ s.2.1
        simp only [f] at h
        split_ifs at h with c
        · obtain ⟨h1, -⟩ := start_unique s.2.1 s'.2.1 c (by omega) h
          have := s.2.2; rw [h1] at this; exact this.ne s'.2.2
        · obtain ⟨h1, -⟩ := start_unique (hτ _ s.2.1).1 s'.2.1 (by omega) (by omega) h
          have := s'.2.2; rw [← h1, (hτ _ s.2.1).2, List.reverse_reverse] at this
          exact s.2.2.ne this.symm
      · have hj : (j : ℕ) < 2 * len w s.1 + 1 + 1 := j.2
        have hj' : (j' : ℕ) < 2 * len w s'.1 + 1 + 1 := j'.2
        have e := hlenτ _ s.2.1
        have e' := hlenτ _ s'.2.1
        simp only [f] at h
        split_ifs at h with c c' c'
        · obtain ⟨h1, h2⟩ := start_unique s.2.1 s'.2.1 c c' h
          obtain rfl : s = s' := Subtype.ext h1
          obtain rfl : j = j' := Fin.ext h2
          rfl
        · exfalso
          obtain ⟨h1, -⟩ := start_unique s.2.1 (hτ _ s'.2.1).1 c (by omega) h
          have := s.2.2; rw [h1, (hτ _ s'.2.1).2, List.reverse_reverse] at this
          exact lt_asymm this s'.2.2
        · exfalso
          obtain ⟨h1, -⟩ := start_unique (hτ _ s.2.1).1 s'.2.1 (by omega) c' h
          have := s'.2.2; rw [← h1, (hτ _ s.2.1).2, List.reverse_reverse] at this
          exact lt_asymm this s.2.2
        · obtain ⟨h1, h2⟩ := start_unique (hτ _ s.2.1).1 (hτ _ s'.2.1).1 (by omega) (by omega) h
          obtain rfl : s = s' := Subtype.ext (hinj _ _ s.2.1 s'.2.1 h1)
          obtain rfl : j = j' := Fin.ext (by omega)
          rfl
    · intro n
      obtain ⟨s, L, hs, rfl, hL⟩ := exists_block w n
      have hLl : L ≤ len w s := by
        by_contra hlt
        exact hL _ (not_le.mp hlt) (hfin s hs)
      rcases lt_trichotomy (word w s) (word w s).reverse with h | h | h
      · refine ⟨⟨Sum.inr ⟨s, hs, h⟩, ⟨L, show L < 2 * len w s + 1 + 1 by omega⟩⟩, ?_⟩
        simp [f, hLl]
      · exact ⟨⟨Sum.inl ⟨s, hs, h⟩, ⟨L, show L < len w s + 1 by omega⟩⟩, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := hsurj s hs
        have e := hlenτ _ ht
        rw [(hτ t ht).2, List.reverse_reverse] at h
        refine ⟨⟨Sum.inr ⟨t, ht, h⟩, ⟨len w t + 1 + L,
          show len w t + 1 + L < 2 * len w t + 1 + 1 by omega⟩⟩, ?_⟩
        simp only [f]
        rw [ite_eq_right (by omega)]
        omega
  refine ⟨P ⊕ Q, m, Equiv.ofBijective f hf, ?_, ?_, ?_⟩
  · rintro (s | s) k
    · have hk : (k : ℕ) < len w s.1 := k.2
      have := (word_rev_iff.mp s.2.2).2 k hk
      change ‖w (s.1 + k)‖ = ‖w (s.1 + (k.rev : ℕ))‖
      rw [this, Fin.val_rev]
      congr 3
      change _ = len w s.1 - (k + 1)
      omega
    · have hk : (k : ℕ) < 2 * len w s.1 + 1 := k.2
      have hr : (k.rev : ℕ) = 2 * len w s.1 + 1 - (k + 1) := Fin.val_rev k
      obtain ⟨e, hw⟩ := word_rev_iff.mp (hτ _ s.2.1).2
      change ‖w (if (k : ℕ) ≤ len w s.1 then s.1 + k else τ s.1 + (k - (len w s.1 + 1)))‖ =
        ‖w (if (k.rev : ℕ) ≤ len w s.1 then s.1 + (k.rev : ℕ)
          else τ s.1 + ((k.rev : ℕ) - (len w s.1 + 1)))‖
      rcases lt_trichotomy (k : ℕ) (len w s.1) with h | h | h
      · rw [ite_eq_left h.le, ite_eq_right (by omega), hw _ (by omega)]
        congr 3; omega
      · rw [ite_eq_left h.le, ite_eq_left (by omega)]
        congr 3; omega
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), hw _ (by omega)]
        congr 3; omega
  · rintro (s | s) k hne
    · change s.1 + ((k : ℕ) + 1) = s.1 + k + 1
      ring
    · have e := hlenτ _ s.2.1
      have h0 := hfin _ s.2.1
      change w (if (k : ℕ) ≤ len w s.1 then s.1 + k else τ s.1 + (k - (len w s.1 + 1))) ≠ 0 at hne
      change (if (k : ℕ) + 1 ≤ len w s.1 then s.1 + ((k : ℕ) + 1)
          else τ s.1 + ((k : ℕ) + 1 - (len w s.1 + 1))) =
        (if (k : ℕ) ≤ len w s.1 then s.1 + k else τ s.1 + (k - (len w s.1 + 1))) + 1
      rcases lt_trichotomy (k : ℕ) (len w s.1) with h | h | h
      · rw [ite_eq_left h.le, ite_eq_left (by omega)]; ring
      · rw [ite_eq_left h.le, h] at hne; exact absurd h0 hne
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · rintro (s | s)
    · exact hfin _ s.2.1
    · have e := hlenτ _ s.2.1
      have h0 := hfin _ (hτ _ s.2.1).1
      change w (if 2 * len w s.1 + 1 ≤ len w s.1 then s.1 + (2 * len w s.1 + 1)
        else τ s.1 + (2 * len w s.1 + 1 - (len w s.1 + 1))) = 0
      rw [ite_eq_right (by omega), show 2 * len w s.1 + 1 - (len w s.1 + 1) = len w (τ s.1) by omega]
      exact h0

/-! ### The matrix of the conjugation -/

lemma e_apply (n k : ℕ) : e n k = if k = n then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

lemma inner_e (n : ℕ) (f : L2) : ⟪e n, f⟫_ℂ = f n := by
  rw [e, lp.inner_single_left]; simp

lemma e_mem (w : ℕ → ℂ) (n : ℕ) : e n ∈ (weightedShift w).domain := by
  change Memℓp (fun k => w k * e n k) 2
  have := (lp.memℓp (w n • e n))
  convert this using 2 with k
  simp only [lp.coeFn_smul, Pi.smul_apply, e_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

lemma shift_zero (w : ℕ → ℂ) (f : (weightedShift w).domain) : (weightedShift w f) 0 = 0 := rfl

lemma shift_succ (w : ℕ → ℂ) (f : (weightedShift w).domain) (n : ℕ) :
    (weightedShift w f) (n + 1) = w n * f.1 n := rfl

lemma shift_e (w : ℕ → ℂ) (n : ℕ) : weightedShift w ⟨e n, e_mem w n⟩ = w n • e (n + 1) := by
  ext k
  cases k with
  | zero => rw [shift_zero]; simp [e_apply]
  | succ k =>
    rw [shift_succ]
    simp only [lp.coeFn_smul, Pi.smul_apply, e_apply, smul_eq_mul, Nat.succ_inj]
    split_ifs with h
    · rw [h]
    · simp

lemma adjoint_apply {w : ℕ → ℂ} (hd : Dense ((weightedShift w).domain : Set L2))
    (g : (weightedShift w).adjoint.domain) (n : ℕ) :
    ((weightedShift w).adjoint g) n = star (w n) * g.1 (n + 1) := by
  have h := LinearPMap.adjoint_isFormalAdjoint hd g ⟨e n, e_mem w n⟩
  rw [shift_e, inner_smul_right] at h
  have h' := congrArg star h
  simp only [star_mul'] at h'
  rw [← inner_e, ← inner_e (n + 1)]
  simpa using h'

lemma rel_of_symmetric {w : ℕ → ℂ} {C : L2 →ₗ⋆[ℂ] L2} (hC : IsConjugation C)
    (hS : IsCSymmetric C (weightedShift w)) (hE : ∀ n, C (e n) ∈ (weightedShift w).domain) :
    Rel w (fun j k => C (e k) j) := by
  obtain ⟨hC2, hCi⟩ := hC
  obtain ⟨hd, hS⟩ := hS
  have symm : ∀ j k, C (e k) j = C (e j) k := by
    intro j k
    rw [← inner_e, ← inner_e k, ← hCi (C (e j)) (e k), hC2]
  -- `W (C e_k) = C (W* e_k)`
  have hW : ∀ k, ∃ g : L2, (∀ n, g n = star (w n) * e k (n + 1)) ∧
      weightedShift w ⟨C (e k), hE k⟩ = C g := by
    intro k
    obtain ⟨h, h'⟩ := hS ⟨C (e k), hE k⟩
    refine ⟨_, fun n => ?_, h'⟩
    rw [adjoint_apply hd]
    simp only [hC2]
  have hW0 : weightedShift w ⟨C (e 0), hE 0⟩ = 0 := by
    obtain ⟨g, hg, h⟩ := hW 0
    have : g = 0 := by ext n; rw [hg]; simp [e_apply]
    rw [h, this, map_zero]
  have hW1 : ∀ k, weightedShift w ⟨C (e (k + 1)), hE _⟩ = w k • C (e k) := by
    intro k
    obtain ⟨g, hg, h⟩ := hW (k + 1)
    have : g = star (w k) • e k := by
      ext n; rw [hg]
      simp only [lp.coeFn_smul, Pi.smul_apply, e_apply, smul_eq_mul, Nat.succ_inj]
      split_ifs with h
      · rw [h]
      · simp
    rw [h, this, LinearMap.map_smulₛₗ]
    simp
  refine ⟨symm, ?_, ?_, ?_, ?_⟩
  · intro j k
    have := congrArg (fun f : L2 => f (j + 1)) (hW1 k)
    simpa [shift_succ] using this
  · intro j k
    obtain ⟨h, h'⟩ := hS ⟨e k, e_mem w k⟩
    have h1 : (weightedShift w).adjoint ⟨C (e k), h⟩ = star (w k) • C (e (k + 1)) := by
      rw [← hC2 ((weightedShift w).adjoint ⟨C (e k), h⟩), ← h', shift_e, LinearMap.map_smulₛₗ]
      simp
    have := congrArg (fun f : L2 => f j) h1
    simp only [adjoint_apply hd] at this
    simpa using this
  · intro k
    have := congrArg (fun f : L2 => f 0) (hW1 k)
    simp only [shift_zero] at this
    simpa using this.symm
  · intro j
    by_contra hne
    push Not at hne
    have h0 : C (e j) = 0 := by
      ext k; rw [← symm]; exact hne k
    have := hC2 (e j)
    rw [h0, map_zero] at this
    have := congrArg (fun f : L2 => f j) this
    simp [e_apply] at this

/-! ### Counting blocks -/

lemma orthonormal_C {C : L2 →ₗ⋆[ℂ] L2} (hC : IsConjugation C) :
    Orthonormal ℂ (fun k => C (e k)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [hC.2, inner_e, e_apply]
  simp only [eq_comm]

/-- If there are finitely many blocks with list `l`, there are at most as many with the
reversed list. -/
lemma card_le {w : ℕ → ℂ} {C : L2 →ₗ⋆[ℂ] L2} (hC : IsConjugation C)
    (h : Rel w (fun j k => C (e k) j)) (l : List ℝ) (hf : (Cls w l).Finite) :
    (Cls w l.reverse).Finite ∧ (Cls w l.reverse).ncard ≤ (Cls w l).ncard := by
  classical
  let v : Cls w l.reverse → L2 := fun s => C (e (s.1 + len w s.1))
  have hinj : Function.Injective (fun s : Cls w l.reverse => s.1 + len w s.1) := by
    intro s s' hs
    exact Subtype.ext (start_unique s.2.1 s'.2.1 le_rfl le_rfl hs).1
  have hv : LinearIndependent ℂ v := ((orthonormal_C hC).comp _ hinj).linearIndependent
  have hspan : ∀ s, v s ∈ Submodule.span ℂ (e '' (Cls w l)) := by
    intro s
    -- the column of a block end is supported on starts of blocks with the reversed list
    have hsupp : ∀ j, v s j ≠ 0 → j ∈ Cls w l := by
      intro j hj
      -- go to the start of the block of `j`
      obtain ⟨t, L, ht, rfl, hL⟩ := exists_block w j
      have hj' : C (e (t + L)) (s.1 + len w s.1) ≠ 0 := by
        rw [h.symm (s.1 + len w s.1) (t + L)]; exact hj
      cases L with
      | zero =>
        obtain ⟨s', hs', he, hw⟩ := h.match ht (k := s.1 + len w s.1) hj
        obtain ⟨h1, -⟩ := start_unique s.2.1 hs' le_rfl le_rfl he
        refine ⟨ht, ?_⟩
        rw [← h1, s.2.2] at hw
        exact (List.reverse_injective hw).symm
      | succ L =>
        exfalso
        have h1 := (h.step (j := t + L) (k := s.1 + len w s.1) hj).1
        rw [h.w_len s.2.1, norm_zero] at h1
        exact hL L (by omega) (norm_eq_zero.mp h1)
    have : v s = ∑ j ∈ hf.toFinset, v s j • e j := by
      ext k
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, e_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hk
      · rfl
      · by_contra hne
        exact hk (hf.mem_toFinset.mpr (hsupp k hne))
    rw [this]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨j, hf.mem_toFinset.mp hj, rfl⟩
  have hfin : (e '' (Cls w l)).Finite := hf.image e
  have : Fintype (e '' (Cls w l)) := hfin.fintype
  have hr : Set.range v ≤ Submodule.span ℂ (e '' (Cls w l)) := by
    rintro _ ⟨s, rfl⟩; exact hspan s
  have : Finite (Cls w l.reverse) := hv.finite_of_le_span_finite v (e '' (Cls w l)) hr
  have : Fintype (Cls w l.reverse) := Fintype.ofFinite _
  have hle := linearIndependent_le_span' v hv (e '' (Cls w l)) hr
  refine ⟨Set.toFinite _, ?_⟩
  rw [Cardinal.mk_fintype, Nat.cast_le, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
  exact hle.trans (Set.ncard_image_le hf)

lemma cls_equiv {w : ℕ → ℂ} {C : L2 →ₗ⋆[ℂ] L2} (hC : IsConjugation C)
    (h : Rel w (fun j k => C (e k) j)) (l : List ℝ) :
    Nonempty (Cls w l ≃ Cls w l.reverse) := by
  by_cases hf : (Cls w l).Finite
  · obtain ⟨h1, h2⟩ := card_le hC h l hf
    have h3 := (card_le hC h l.reverse h1).2
    rw [List.reverse_reverse] at h3
    have := hf.to_subtype
    have := h1.to_subtype
    refine Finite.card_eq.mp ?_
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact le_antisymm h3 h2
  · have hf' : ¬ (Cls w l.reverse).Finite := fun h1 => by
      have := (card_le hC h l.reverse h1).1
      rw [List.reverse_reverse] at this
      exact hf this
    have : Infinite (Cls w l) := Set.infinite_coe_iff.mpr hf
    have : Infinite (Cls w l.reverse) := Set.infinite_coe_iff.mpr hf'
    exact nonempty_equiv_of_countable

/-! ### The unitary map given by a relabelling of the basis -/

section Relabel

variable {ι : Type} {m : ι → ℕ} (σ : (Σ i, Fin (m i + 1)) ≃ ℕ)

lemma summable_relabel (g : (Σ i, Fin (m i + 1)) → ℂ) :
    (Summable fun i => ‖(WithLp.toLp 2 (fun j => g ⟨i, j⟩) : EuclideanSpace ℂ (Fin (m i + 1)))‖ ^ 2)
      ↔ Summable fun x => ‖g x‖ ^ 2 := by
  rw [summable_sigma_of_nonneg (fun x => by positivity)]
  simp only [EuclideanSpace.norm_sq_eq, tsum_fintype]
  exact ⟨fun h => ⟨fun i => (hasSum_fintype _).summable, h⟩, fun h => h.2⟩

lemma summable_comp (f : L2) : Summable fun x => ‖f (σ x)‖ ^ 2 :=
  (memℓp_two_iff.mp (lp.memℓp f)).comp_injective σ.injective

lemma lp_norm_sq {α : Type} {F : α → Type} [∀ i, NormedAddCommGroup (F i)] (x : lp F 2) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by simp) x
  simpa using this

/-- The unitary map `ℓ²(ℕ) → ⨁ ℂ^(m i + 1)` that relabels the coordinates by `σ`. -/
noncomputable def relabel : L2 ≃ₗᵢ[ℂ] lp (fun i => EuclideanSpace ℂ (Fin (m i + 1))) 2 where
  toFun f := ⟨fun i => WithLp.toLp 2 (fun j => f (σ ⟨i, j⟩)), by
    exact memℓp_two_iff.mpr ((summable_relabel fun x => f (σ x)).mpr (summable_comp σ f))⟩
  invFun g := ⟨fun n => g (σ.symm n).1 (σ.symm n).2, by
    have h := (summable_relabel fun x => g x.1 x.2).mp (memℓp_two_iff.mp (lp.memℓp g))
    exact memℓp_two_iff.mpr (h.comp_injective σ.symm.injective)⟩
  map_add' f g := by ext i j; rfl
  map_smul' c f := by ext i j; rfl
  left_inv f := by
    ext n
    change f (σ ⟨(σ.symm n).1, (σ.symm n).2⟩) = f n
    rw [Sigma.eta, σ.apply_symm_apply]
  right_inv g := by
    ext i j
    change g (σ.symm (σ ⟨i, j⟩)).1 (σ.symm (σ ⟨i, j⟩)).2 = g i j
    rw [σ.symm_apply_apply]
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [lp_norm_sq, lp_norm_sq, ← σ.tsum_eq (fun n => ‖f n‖ ^ 2),
      (summable_comp σ f).tsum_sigma' (fun i => (hasSum_fintype _).summable)]
    refine tsum_congr fun i => ?_
    rw [tsum_fintype]
    exact EuclideanSpace.norm_sq_eq _

lemma relabel_apply (f : L2) (i : ι) (j : Fin (m i + 1)) : relabel σ f i j = f (σ ⟨i, j⟩) := rfl

end Relabel

lemma decomposition {w : ℕ → ℂ} {ι : Type} {m : ι → ℕ} (σ : (Σ i, Fin (m i + 1)) ≃ ℕ)
    (h1 : ∀ i (k : Fin (m i)), ‖w (σ ⟨i, k.castSucc⟩)‖ = ‖w (σ ⟨i, k.rev.castSucc⟩)‖)
    (h2 : ∀ i (k : Fin (m i)), w (σ ⟨i, k.castSucc⟩) ≠ 0 →
        σ ⟨i, k.succ⟩ = σ ⟨i, k.castSucc⟩ + 1)
    (h3 : ∀ i, w (σ ⟨i, Fin.last _⟩) = 0) :
    IsSumOfSymmetricTruncatedShifts (weightedShift w) := by
  classical
  -- the only way to enter a vertex is from the previous vertex of the same block
  have enter : ∀ n, w n ≠ 0 → ∃ i, ∃ k : Fin (m i), n = σ ⟨i, k.castSucc⟩ ∧ n + 1 = σ ⟨i, k.succ⟩ := by
    intro n hn
    obtain ⟨⟨i, j⟩, rfl⟩ := σ.surjective n
    induction j using Fin.lastCases with
    | last => exact absurd (h3 i) hn
    | cast k => exact ⟨i, k, rfl, (h2 i k hn).symm⟩
  let μ : ∀ i, Fin (m i) → ℂ := fun i k => w (σ ⟨i, k.castSucc⟩)
  refine ⟨ι, m, μ, relabel σ, h1, ⟨σ, relabel_apply σ⟩, ?_, ?_⟩
  · intro f
    change Memℓp (fun n => w n * f n) 2 ↔
      Memℓp (fun i => truncatedShift (μ i) (relabel σ f i)) 2
    rw [memℓp_two_iff, memℓp_two_iff]
    refine ((σ.summable_iff (f := fun n => ‖w n * f n‖ ^ 2)).symm.trans
      (summable_relabel (fun x => w (σ x) * f (σ x))).symm).trans ?_
    refine summable_congr fun i => ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_succ]
    simp [truncatedShift, relabel_apply, h3, μ]
  · intro f h
    ext i j
    change (weightedShift w f) (σ ⟨i, j⟩) = truncatedShift (μ i) (relabel σ f.1 i) j
    induction j using Fin.cases with
    | zero =>
      change _ = (0 : ℂ)
      cases hn : σ ⟨i, 0⟩ with
      | zero => rfl
      | succ n =>
        rw [shift_succ]
        by_cases hw : w n = 0
        · rw [hw, zero_mul]
        · obtain ⟨i', k, -, h5⟩ := enter n hw
          rw [← hn] at h5
          have := σ.injective h5
          rw [Sigma.mk.injEq] at this
          obtain ⟨rfl, h6⟩ := this
          exact absurd (eq_of_heq h6).symm (Fin.succ_ne_zero k)
    | succ k =>
      change _ = w (σ ⟨i, k.castSucc⟩) * f.1 (σ ⟨i, k.castSucc⟩)
      by_cases hk : w (σ ⟨i, k.castSucc⟩) = 0
      · rw [hk, zero_mul]
        cases hn : σ ⟨i, k.succ⟩ with
        | zero => rfl
        | succ n =>
          rw [shift_succ]
          by_cases hw : w n = 0
          · rw [hw, zero_mul]
          · obtain ⟨i', k', h4, h5⟩ := enter n hw
            rw [← hn] at h5
            have := σ.injective h5
            rw [Sigma.mk.injEq] at this
            obtain ⟨rfl, h6⟩ := this
            obtain rfl := Fin.succ_injective _ (eq_of_heq h6)
            exact absurd (h4 ▸ hk) hw
      · rw [h2 i k hk, shift_succ]

/-- The answer to Problem 29 is yes. -/
theorem solution : Statement := by
  intro w C hC hS hE
  have h := rel_of_symmetric hC hS hE
  obtain ⟨ι, m, σ, h1, h2, h3⟩ := exists_sigma (fun s hs => h.w_len hs) (cls_equiv hC h)
  exact decomposition σ h1 h2 h3


/-! Review probes (meaning) -/

/-- The inner product used in `IsConjugation` is the Hilbert space one. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : H →ₗ⋆[ℂ] H) :
    IsConjugation C ↔ (∀ f, C (C f) = f) ∧
      ∀ f g, @inner ℂ H InnerProductSpace.toInner (C f) (C g)
        = @inner ℂ H InnerProductSpace.toInner g f := Iff.rfl

/-- `J_μ e_k = μ_k e_{k+1}`. -/
example {m : ℕ} (μ : Fin m → ℂ) (k : Fin m) :
    truncatedShift μ (EuclideanSpace.single k.castSucc 1) = μ k • EuclideanSpace.single k.succ 1 := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [truncatedShift, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · by_cases h : i = k
    · subst h; simp [truncatedShift]
    · simp [truncatedShift, h]

/-- `J_μ e_m = 0`. -/
example {m : ℕ} (μ : Fin m → ℂ) :
    truncatedShift μ (EuclideanSpace.single (Fin.last m) 1) = 0 := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [truncatedShift]
  · simp [truncatedShift, Fin.castSucc_ne_last]

/-- The conclusion is a real restriction: a shift with no zero weight does not satisfy it. -/
example (w : ℕ → ℂ) (hw : ∀ n, w n ≠ 0) :
    ¬ IsSumOfSymmetricTruncatedShifts (weightedShift w) := by
  rintro ⟨ι, m, μ, U, -, ⟨σ, hσ⟩, h1, h2⟩
  obtain ⟨⟨i, -⟩, -⟩ := σ.surjective 0
  set n := σ ⟨i, Fin.last (m i)⟩ with hn
  have hU : ∀ i' j, U (e n) i' j = if σ ⟨i', j⟩ = n then 1 else 0 := by
    intro i' j; rw [hσ, e_apply]
  have hz : U (weightedShift w ⟨e n, e_mem w n⟩) = 0 := by
    rw [h2 ⟨e n, e_mem w n⟩ ((h1 _).1 (e_mem w n))]
    ext i' j
    change (Fin.cons 0 fun k => μ i' k * U (e n) i' k.castSucc : Fin (m i' + 1) → ℂ) j = 0
    refine Fin.cases rfl (fun k => ?_) j
    rw [Fin.cons_succ, hU, if_neg, mul_zero]
    intro h
    have := σ.injective (h.trans hn)
    rw [Sigma.mk.injEq] at this
    obtain ⟨rfl, h6⟩ := this
    exact Fin.castSucc_ne_last k (eq_of_heq h6)
  have h3 : weightedShift w ⟨e n, e_mem w n⟩ = 0 := by simpa using hz
  rw [shift_e] at h3
  have h4 := congrArg (fun f : L2 => f (n + 1)) h3
  change w n * e (n + 1) (n + 1) = 0 at h4
  rw [e_apply, if_pos rfl, mul_one] at h4
  exact hw n h4

end Swarm
