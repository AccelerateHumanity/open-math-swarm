import Mathlib

namespace Swarm

open Filter Asymptotics

/-- A crease is a mountain (`M`) or a valley (`V`). -/
inductive Crease
  | M
  | V
  deriving DecidableEq

/-- `p < q < r < s` or one of the circular permutations of this inequality. -/
def CircLt (p q r s : ℕ) : Prop :=
  (p < q ∧ q < r ∧ r < s) ∨ (q < r ∧ r < s ∧ s < p) ∨
  (r < s ∧ s < p ∧ p < q) ∨ (s < p ∧ p < q ∧ q < r)

/-- Definition 2.1 of the paper (valid layer ordering). The strip has the `n + 1` faces `0, …, n`
and `n` creases, crease `i` joining the faces `i` and `i + 1`; `σ i` is the position of face `i`.
Even faces face right and odd faces face left.
(1) If crease `i` is `M` and `i` is even, or it is `V` and `i` is odd, then `σ i > σ (i+1)`;
otherwise `σ i < σ (i+1)`.
(2) For two creases `i`, `j` that fold onto the same side, i.e. `i ≡ j (mod 2)`, neither
`σ i < σ j < σ (i+1) < σ (j+1)` nor any circular permutation of this inequality holds. -/
def IsValid {n : ℕ} (μ : Fin n → Crease) (σ : Equiv.Perm (Fin (n + 1))) : Prop :=
  (∀ i : Fin n,
    if (μ i = Crease.M ∧ Even (i : ℕ)) ∨ (μ i = Crease.V ∧ Odd (i : ℕ))
      then σ i.succ < σ i.castSucc else σ i.castSucc < σ i.succ) ∧
  (∀ i j : Fin n, (i : ℕ) % 2 = (j : ℕ) % 2 →
    ¬ CircLt (σ i.castSucc) (σ j.castSucc) (σ i.succ) (σ j.succ))

/-- Definition 2.2 of the paper: `c μ` is the number of valid layer orderings with respect to the
mountain-valley assignment `μ`. -/
noncomputable def c {n : ℕ} (μ : Fin n → Crease) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin (n + 1)) // IsValid μ σ}

/-- `S m k = M^k V^k M^k ⋯`, the assignment with `m` alternating blocks, each of size `k`; the
first block consists of mountains. -/
def S (m k : ℕ) : Fin (m * k) → Crease :=
  fun i => if Even ((i : ℕ) / k) then Crease.M else Crease.V

/-- Conjecture 4.1 of arXiv:2503.23661 (Hull, Ibrahim, Paltrowitz, Ter-Saakov, Wang, "The stamp
folding problem from a mountain-valley perspective"): for any fixed number `m ≥ 1` of blocks,
`c (S m k) ∼ (e^m / √(2πm)) k^m` as `k → ∞`. -/
def Statement : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (fun k : ℕ => (c (S m k) : ℝ)) ~[atTop]
      (fun k : ℕ => Real.exp m / √(2 * Real.pi * m) * (k : ℝ) ^ m)

/-- The order type of a folding of `M^n` which spirals outwards up to face `t` and inwards after
it, on the faces `0, …, m`. -/
def Desc (a : ℕ → ℕ) (t m : ℕ) : Prop :=
  ∀ i j, j < i → i ≤ m → (a i < a j ↔
    ((i ≤ t ∧ i % 2 = 1) ∨ (t < i ∧ j < t ∧ t % 2 = 1) ∨ (t < i ∧ t ≤ j ∧ j % 2 = 0)))

/-- Inward spiral: the new face `z` lies between the last two faces `x`, `y`. -/
lemma btw_aux {w x y z p : ℕ} (d1 : y < x ↔ p % 2 = 1) (d2 : y < w ↔ p % 2 = 0)
    (d3 : x < w ↔ p % 2 = 0) (e0 : p % 2 = 0 → z < y) (e1 : p % 2 = 1 → y < z)
    (n1 : z ≠ x) (i1 : y ≠ x) (i2 : y ≠ w) (i3 : x ≠ w)
    (c1 : ¬ CircLt w y x z) (c2 : ¬ CircLt y w z x) :
    (x < z ∧ z < y) ∨ (y < z ∧ z < x) := by
  simp only [CircLt] at c1 c2
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · have := e0 hp
    have := d1.not.2 (by omega)
    have := d2.2 hp
    have := d3.2 hp
    clear d1 d2 d3 e0 e1
    omega
  · have := e1 hp
    have := d1.2 hp
    have := d2.not.2 (by omega)
    have := d3.not.2 (by omega)
    clear d1 d2 d3 e0 e1
    omega

/-- Outward spiral: if the new face `z` is not outermost, it lies between `w` and `y`. -/
lemma turn_aux {w x y z p : ℕ} (d1 : y < x ↔ p % 2 = 1) (d2 : y < w ↔ p % 2 = 1)
    (d3 : x < w ↔ p % 2 = 0) (e0 : p % 2 = 0 → z < y) (e1 : p % 2 = 1 → y < z)
    (n0 : z ≠ w) (n1 : z ≠ x) (i1 : y ≠ x) (i2 : y ≠ w) (i3 : x ≠ w)
    (c1 : ¬ CircLt w y x z) (c2 : ¬ CircLt y w z x) (hout : ¬ (z < x ↔ p % 2 = 0)) :
    (z < w ↔ p % 2 = 1) := by
  simp only [CircLt] at c1 c2
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · have := e0 hp
    have := d1.not.2 (by omega)
    have := d2.not.2 (by omega)
    have := d3.2 hp
    have : ¬ z < x := fun h => hout ⟨fun _ => hp, fun _ => h⟩
    clear d1 d2 d3 e0 e1 hout
    omega
  · have := e1 hp
    have := d1.2 hp
    have := d2.2 hp
    have := d3.not.2 (by omega)
    have : z < x := by
      by_contra h
      exact hout ⟨fun h' => absurd h' h, fun h' => by omega⟩
    clear d1 d2 d3 e0 e1 hout
    omega

set_option maxHeartbeats 4000000 in
/-- Every folding of `M^n` has one of the `n` order types `Desc a t n`, `1 ≤ t ≤ n`. -/
lemma exists_desc (a : ℕ → ℕ) (n : ℕ) (inj : ∀ i j, i ≤ n → j ≤ n → a i = a j → i = j)
    (h0 : ∀ i, i < n → i % 2 = 0 → a (i + 1) < a i)
    (h1 : ∀ i, i < n → i % 2 = 1 → a i < a (i + 1))
    (hc : ∀ i j, i < n → j < n → i % 2 = j % 2 → ¬ CircLt (a i) (a j) (a (i + 1)) (a (j + 1))) :
    ∀ m, 1 ≤ m → m ≤ n → ∃ t, 1 ≤ t ∧ t ≤ m ∧ Desc a t m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hn
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    intro i j hji hi
    obtain rfl : i = 1 := by omega
    obtain rfl : j = 0 := by omega
    have := h0 0 (by omega) rfl
    simp only [zero_add] at this
    omega
  | succ m hm ih =>
    intro hn
    obtain ⟨t, ht1, htm, hD⟩ := ih (by omega)
    -- it is enough to describe the position of the new face `m + 1`
    have key : ∀ t', (∀ i j, j < i → i ≤ m → (
          ((i ≤ t ∧ i % 2 = 1) ∨ (t < i ∧ j < t ∧ t % 2 = 1) ∨ (t < i ∧ t ≤ j ∧ j % 2 = 0)) ↔
          ((i ≤ t' ∧ i % 2 = 1) ∨ (t' < i ∧ j < t' ∧ t' % 2 = 1) ∨
            (t' < i ∧ t' ≤ j ∧ j % 2 = 0)))) →
        (∀ j, j ≤ m → (a (m + 1) < a j ↔ ((m + 1 ≤ t' ∧ (m + 1) % 2 = 1) ∨
          (t' < m + 1 ∧ j < t' ∧ t' % 2 = 1) ∨ (t' < m + 1 ∧ t' ≤ j ∧ j % 2 = 0)))) →
        Desc a t' (m + 1) := by
      intro t' hold hnew i j hji hi
      rcases Nat.lt_or_ge m i with h | h
      · obtain rfl : i = m + 1 := by omega
        exact hnew j (by omega)
      · exact (hD i j hji h).trans (hold i j hji h)
    have e0 := h0 m (by omega)
    have e1 := h1 m (by omega)
    have ne : ∀ j, j ≤ m → a (m + 1) ≠ a j := fun j hj h => by
      have := inj _ _ (by omega) (by omega) h
      omega
    rcases Nat.lt_or_ge 1 m with hm2 | hm2
    · -- `m ≥ 2`: use the crease `m - 2`
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
      have c1 := hc p (p + 2) (by omega) (by omega) (by omega)
      have c2 := hc (p + 2) p (by omega) (by omega) (by omega)
      have d1 := hD (p + 2) (p + 1) (by omega) (by omega)
      have d2 := hD (p + 2) p (by omega) (by omega)
      have d3 := hD (p + 1) p (by omega) (by omega)
      have n0 := ne p (by omega)
      have n1 := ne (p + 1) (by omega)
      have n2 := ne (p + 2) (by omega)
      have i1 : a (p + 2) ≠ a (p + 1) := fun h => by
        have := inj _ _ (by omega) (by omega) h
        omega
      have i2 : a (p + 2) ≠ a p := fun h => by
        have := inj _ _ (by omega) (by omega) h
        omega
      have i3 : a (p + 1) ≠ a p := fun h => by
        have := inj _ _ (by omega) (by omega) h
        omega
      have d1' : a (p + 2) < a (p + 1) ↔ p % 2 = 1 := by clear c1 c2; omega
      have d3' : a (p + 1) < a p ↔ p % 2 = 0 := by clear c1 c2; omega
      have e0' : p % 2 = 0 → a (p + 2 + 1) < a (p + 2) := fun h => e0 (by omega)
      have e1' : p % 2 = 1 → a (p + 2) < a (p + 2 + 1) := fun h => e1 (by omega)
      have g2 : ∀ j, j < p + 2 → a (p + 2) ≠ a j := fun j hj h => by
        have := inj _ _ (by omega) (by omega) h
        omega
      have g1 : ∀ j, j < p + 1 → a (p + 1) ≠ a j := fun j hj h => by
        have := inj _ _ (by omega) (by omega) h
        omega
      rcases Nat.lt_or_ge t (p + 2) with htlt | htge
      · -- the spiral already goes inwards
        refine ⟨t, ht1, by omega, key t (fun _ _ _ _ => Iff.rfl) ?_⟩
        have btw : (a (p + 1) < a (p + 2 + 1) ∧ a (p + 2 + 1) < a (p + 2)) ∨
            (a (p + 2) < a (p + 2 + 1) ∧ a (p + 2 + 1) < a (p + 1)) :=
          btw_aux d1' (by clear c1 c2; omega) d3' e0' e1' n1 i1 i2 i3 c1 c2
        clear c1 c2
        intro j hj
        rcases Nat.lt_or_ge j (p + 1) with h | h
        · have x1 := hD (p + 2) j (by omega) (by omega)
          have x2 := hD (p + 1) j (by omega) (by omega)
          have x3 := g2 j (by omega)
          have x4 := g1 j (by omega)
          omega
        · obtain rfl | rfl : j = p + 1 ∨ j = p + 2 := by omega
          · omega
          · omega
      · obtain rfl : t = p + 2 := by omega
        by_cases hout : (a (p + 2 + 1) < a (p + 1) ↔ p % 2 = 0)
        · -- the new face is again on the outside
          clear c1 c2
          refine ⟨p + 2 + 1, by omega, le_rfl, key _ (fun i j _ _ => by omega) ?_⟩
          intro j hj
          rcases Nat.lt_or_ge j (p + 1) with h | h
          · have x1 := hD (p + 2) j (by omega) (by omega)
            have x2 := hD (p + 1) j (by omega) (by omega)
            have x3 := g2 j (by omega)
            have x4 := g1 j (by omega)
            omega
          · obtain rfl | rfl : j = p + 1 ∨ j = p + 2 := by omega
            · omega
            · omega
        · -- the spiral turns inwards
          refine ⟨p + 2, by omega, by omega, key _ (fun _ _ _ _ => Iff.rfl) ?_⟩
          have hp2 : (a (p + 2 + 1) < a p ↔ p % 2 = 1) :=
            turn_aux d1' (by clear c1 c2; omega) d3' e0' e1' n0 n1 i1 i2 i3 c1 c2 hout
          clear c1 c2
          intro j hj
          rcases Nat.lt_or_ge j p with h | h
          · have x1 := hD p j (by omega) (by omega)
            have x2 := hD (p + 1) j (by omega) (by omega)
            have x3 : a p ≠ a j := fun h' => by
              have := inj _ _ (by omega) (by omega) h'
              omega
            have x4 := g1 j (by omega)
            omega
          · obtain rfl | rfl | rfl : j = p ∨ j = p + 1 ∨ j = p + 2 := by omega
            · omega
            · omega
            · omega
    · -- `m = 1`
      obtain rfl : m = 1 := by omega
      obtain rfl : t = 1 := by omega
      have d := hD 1 0 (by omega) (by omega)
      have n0 := ne 0 (by omega)
      have e1' := e1 rfl
      by_cases hout : a (1 + 1) < a 0
      · refine ⟨1, le_rfl, by omega, key _ (fun _ _ _ _ => Iff.rfl) ?_⟩
        intro j hj
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · omega
        · omega
      · refine ⟨2, by omega, by omega, key _ (fun i j _ _ => by omega) ?_⟩
        intro j hj
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · omega
        · omega

/-- The positions of the faces, as a function on `ℕ`. -/
def pos {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : ℕ) : ℕ :=
  if h : i < n + 1 then (σ ⟨i, h⟩ : ℕ) else 0

lemma pos_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    pos σ i = σ i := by
  have h := i.2
  simp only [pos, h, dite_true, Fin.eta]

/-- Two orderings with the same order type are equal. -/
lemma eq_of_lt_iff {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i j, σ i < σ j ↔ τ i < τ j) : σ = τ := by
  have hm : StrictMono (fun x => τ (σ.symm x)) := by
    intro x y hxy
    have := (h (σ.symm x) (σ.symm y)).1 (by simpa using hxy)
    exact this
  let e : Fin (n + 1) ≃o Fin (n + 1) :=
    StrictMono.orderIsoOfSurjective _ hm (σ.symm.trans τ).surjective
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  ext i
  have h2 : e (σ i) = σ i := by rw [he]; rfl
  have h3 : e (σ i) = τ i := by
    change τ (σ.symm (σ i)) = τ i
    simp
  rw [← h2, h3]

/-- The upper bound in Theorem 2.1 of the paper: `M^n` has at most `n` foldings. -/
lemma c_le {n : ℕ} (hn : 1 ≤ n) (μ : Fin n → Crease) (hμ : ∀ i, μ i = Crease.M) : c μ ≤ n := by
  have ex : ∀ σ : {σ : Equiv.Perm (Fin (n + 1)) // IsValid μ σ},
      ∃ t : Fin n, Desc (pos σ.1) (t + 1) n := by
    rintro ⟨σ, h1, h2⟩
    have hs : ∀ i (h : i < n), pos σ (i + 1) = σ (Fin.succ ⟨i, h⟩) :=
      fun i h => pos_eq σ (Fin.succ ⟨i, h⟩)
    have hcs : ∀ i (h : i < n), pos σ i = σ (Fin.castSucc ⟨i, h⟩) :=
      fun i h => pos_eq σ (Fin.castSucc ⟨i, h⟩)
    obtain ⟨t, ht1, htn, hD⟩ := exists_desc (pos σ) n
      (by
        intro i j hi hj hij
        have e1 := pos_eq σ ⟨i, by omega⟩
        have e2 := pos_eq σ ⟨j, by omega⟩
        simp only at e1 e2
        rw [e1, e2] at hij
        simpa using σ.injective (Fin.ext hij))
      (by
        intro i hi hp
        have := h1 ⟨i, hi⟩
        rw [ite_eq_left (Or.inl ⟨hμ _, Nat.even_iff.2 hp⟩)] at this
        rw [hs i hi, hcs i hi]
        exact this)
      (by
        intro i hi hp
        have := h1 ⟨i, hi⟩
        rw [ite_eq_right (by simp [hμ, Nat.odd_iff.2 hp])] at this
        rw [hs i hi, hcs i hi]
        exact this)
      (by
        intro i j hi hj hp
        rw [hs i hi, hcs i hi, hs j hj, hcs j hj]
        exact h2 ⟨i, hi⟩ ⟨j, hj⟩ hp) n hn le_rfl
    refine ⟨⟨t - 1, by omega⟩, ?_⟩
    have : t - 1 + 1 = t := by omega
    simpa [this] using hD
  choose f hf using ex
  have hinj : Function.Injective f := by
    intro σ τ hστ
    have a1 := hf σ
    have a2 := hf τ
    rw [hστ] at a1
    apply Subtype.ext
    apply eq_of_lt_iff
    intro i j
    rw [Fin.lt_def, Fin.lt_def, ← pos_eq, ← pos_eq, ← pos_eq, ← pos_eq]
    have ne1 : ∀ ρ : Equiv.Perm (Fin (n + 1)), (i : ℕ) ≠ j → pos ρ i ≠ pos ρ j := by
      intro ρ hij h
      rw [pos_eq, pos_eq] at h
      exact hij (congrArg _ (ρ.injective (Fin.ext h)))
    have hi := i.2
    have hj := j.2
    rcases Nat.lt_trichotomy (i : ℕ) j with h | h | h
    · have b1 := a1 j i h (by omega)
      have b2 := a2 j i h (by omega)
      have b3 := ne1 σ.1 (by omega)
      have b4 := ne1 τ.1 (by omega)
      have b5 := b1.trans b2.symm
      omega
    · rw [h]; simp
    · exact (a1 i j h (by omega)).trans (a2 i j h (by omega)).symm
  have := Nat.card_le_card_of_injective f hinj
  simpa [c] using this

lemma S_one (k : ℕ) (i : Fin (1 * k)) : S 1 k i = Crease.M := by
  have h : (i : ℕ) < k := by simpa using i.2
  simp [S, Nat.div_eq_of_lt h]

lemma const_gt_one : 1 < Real.exp 1 / √(2 * Real.pi * 1) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.pi_lt_d2
  rw [lt_div_iff₀ (by positivity), one_mul, Real.sqrt_lt' (by positivity)]
  nlinarith

/-- Conjecture 4.1 is false: it already fails for `m = 1`, where `c (S 1 k) ≤ k` while
`e / √(2π) > 1`. -/
theorem solution : ¬ Statement := by
  intro hS
  have h := hS 1 le_rfl
  simp only [Nat.cast_one, pow_one] at h
  set C : ℝ := Real.exp 1 / √(2 * Real.pi * 1) with hC
  have hC1 : 1 < C := const_gt_one
  have hε : 0 < (C - 1) / (2 * C) := by
    apply div_pos <;> linarith
  have h2 := (h.isLittleO.def hε)
  obtain ⟨k, hk, hk1⟩ := (h2.and (eventually_ge_atTop 1)).exists
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hle : (c (S 1 k) : ℝ) ≤ k := by
    have := c_le (n := 1 * k) (by omega) (S 1 k) (S_one k)
    have h3 : c (S 1 k) ≤ k := by simpa using this
    exact_mod_cast h3
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hk
  rw [abs_of_pos (mul_pos (by linarith) hk0)] at hk
  have h4 := neg_abs_le ((c (S 1 k) : ℝ) - C * k)
  have h5 : (C - 1) / (2 * C) * (C * k) = (C - 1) / 2 * k := by
    field_simp
  rw [h5] at hk
  nlinarith [mul_pos (sub_pos.2 hC1) hk0]

end Swarm
