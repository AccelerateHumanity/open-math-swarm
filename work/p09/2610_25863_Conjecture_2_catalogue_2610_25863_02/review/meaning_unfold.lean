import Mathlib

namespace Swarm

/-- An `(m, k)`-radio labeling of a graph `G`: every vertex `x` receives a set `f x` of `m`
nonnegative integers (labels) such that `|a - b| ≥ k + 1 - d(x, y)` for all (possibly equal)
vertices `x, y` and all `a ∈ f x`, `b ∈ f y` with `(x, a) ≠ (y, b)`, where `d` is the graph
distance. -/
structure IsRadioLabeling {V : Type*} (G : SimpleGraph V) (m k : ℕ) (f : V → Finset ℕ) : Prop where
  card_eq : ∀ x, (f x).card = m
  separated : ∀ x y, ∀ a ∈ f x, ∀ b ∈ f y, (x, a) ≠ (y, b) →
    (k : ℤ) + 1 - (G.dist x y : ℤ) ≤ |(a : ℤ) - (b : ℤ)|

/-- The set of all labels used by `f`. -/
def usedLabels {V : Type*} (f : V → Finset ℕ) : Set ℕ := {a | ∃ x, a ∈ f x}

/-- The span of `f`: the largest label used minus the smallest label used. -/
noncomputable def span {V : Type*} (f : V → Finset ℕ) : ℕ :=
  sSup (usedLabels f) - sInf (usedLabels f)

/-- The `(m, k)`-radio number `λ_k^m(G)`: the minimum span over all `(m, k)`-radio labelings
of `G`. It takes values in `ℕ∞`, so that it would be `⊤` if there were no labeling. -/
noncomputable def radioNumber {V : Type*} (G : SimpleGraph V) (m k : ℕ) : ℕ∞ :=
  ⨅ f : {f : V → Finset ℕ // IsRadioLabeling G m k f}, (span f.1 : ℕ∞)

/-- Conjecture 2 of "On Multi-label radio Labelings of Graphs" (arXiv:2610.25863): for any
`k, m ≥ 1` there is an integer `n₀` such that for every `n ≥ n₀` the cycle `C_n` satisfies
`λ_k^m(C_n) ≤ ⌈(k+1)^2 / 2⌉ m`. -/
def Statement : Prop :=
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    radioNumber (SimpleGraph.cycleGraph n) m k ≤ ((⌈((k : ℚ) + 1) ^ 2 / 2⌉₊ * m : ℕ) : ℕ∞)

/-- The sheared lattice: the label with index `j` in column `x`, on row `j * R - x`,
raised by the slip function `h`. -/
def lab (r R : ℤ) (h : ℤ → ℤ) (x j : ℤ) : ℤ :=
  (2 * r + 1) * (j * R - x) - j * r + h (j * R - x)

/-- Two distinct points of the sheared lattice, on rows `i < i'`, are far apart. -/
lemma sep_lt {r R : ℤ} (hr : 0 ≤ r) (h1 : r ≤ R) (h2 : R ≤ r + 1) {h : ℤ → ℤ}
    (hm : Monotone h) {x j x' j' : ℤ} (hlt : j * R - x < j' * R - x') :
    r + R ≤ |x - x'| + |lab r R h x j - lab r R h x' j'| := by
  have hh := hm hlt.le
  unfold lab
  obtain ⟨i, hi⟩ : ∃ i, i = j * R - x := ⟨_, rfl⟩
  obtain ⟨i', hi'⟩ : ∃ i', i' = j' * R - x' := ⟨_, rfl⟩
  rw [← hi, ← hi'] at hh hlt ⊢
  have hx : x = j * R - i := by linarith
  have hx' : x' = j' * R - i' := by linarith
  have a1 := neg_abs_le (x - x')
  have a2 := le_abs_self (x - x')
  have a3 := neg_abs_le ((2 * r + 1) * i - j * r + h i - ((2 * r + 1) * i' - j' * r + h i'))
  have hd : 1 ≤ i' - i := by linarith
  rcases le_or_gt j' j with hj | hj
  · have e1 : 0 ≤ (j - j') * (r + R) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (2 * r + 2) * (i' - i - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have e1 : 0 ≤ (j' - j - 1) * (R - r) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (2 * r) * (i' - i - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- Any two distinct points of the sheared lattice have `ℓ¹`-distance at least `r + R`. -/
lemma sep {r R : ℤ} (hr : 0 ≤ r) (h1 : r ≤ R) (h2 : R ≤ r + 1) {h : ℤ → ℤ}
    (hm : Monotone h) {x j x' j' : ℤ} (hne : ¬ (x = x' ∧ j = j')) :
    r + R ≤ |x - x'| + |lab r R h x j - lab r R h x' j'| := by
  rcases lt_trichotomy (j * R - x) (j' * R - x') with hlt | heq | hlt
  · exact sep_lt hr h1 h2 hm hlt
  · have hx : x - x' = (j - j') * R := by linarith
    have hl : lab r R h x j - lab r R h x' j' = -((j - j') * r) := by
      unfold lab; rw [heq]; ring
    have hj : j ≠ j' := by
      rintro rfl
      exact hne ⟨by linarith, rfl⟩
    have h3 : 1 ≤ |j - j'| := Int.one_le_abs (sub_ne_zero.mpr hj)
    rw [hx, hl, abs_neg, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (hr.trans h1)]
    nlinarith
  · rw [abs_sub_comm x x', abs_sub_comm (lab r R h x j)]
    exact sep_lt hr h1 h2 hm hlt

/-- A strictly increasing integer sequence changes sign somewhere. -/
lemma exists_start {g : ℤ → ℤ} (hg : StrictMono g) : ∃ j, 0 ≤ g j ∧ g (j - 1) < 0 := by
  have hmono : Monotone (fun j => g j - j) := by
    apply monotone_int_of_le_succ
    intro j
    have := hg (show j < j + 1 by omega)
    show g j - j ≤ g (j + 1) - (j + 1)
    omega
  have hex : ∃ j, 0 ≤ g j := by
    refine ⟨|g 0|, ?_⟩
    have := hmono (abs_nonneg (g 0))
    have h2 := neg_abs_le (g 0)
    simp only at this
    omega
  have hbd : ∃ b, ∀ z, 0 ≤ g z → b ≤ z := by
    refine ⟨-|g 0|, fun z hz => ?_⟩
    by_contra hlt
    push Not at hlt
    have h0 := abs_nonneg (g 0)
    have := hmono (show z ≤ 0 by omega)
    have h2 := le_abs_self (g 0)
    simp only at this
    omega
  obtain ⟨j, hj, hmin⟩ := Int.exists_least_of_bdd hbd hex
  refine ⟨j, hj, ?_⟩
  by_contra hlt
  push Not at hlt
  have := hmin _ hlt
  omega

/-- A walk of length `ℓ` in the cycle lifts to the integers. -/
lemma walk_lift {n : ℕ} {u v : Fin n} (p : (SimpleGraph.cycleGraph n).Walk u v) :
    ∃ z : ℤ, |(u.val : ℤ) - (v.val + z * n)| ≤ p.length := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons u w v hadj p ih =>
    obtain ⟨z, hz⟩ := ih
    have key : ∃ t : ℤ, |(u.val : ℤ) - (w.val + t * n)| ≤ 1 := by
      have hu := u.isLt
      have hw := w.isLt
      rcases SimpleGraph.cycleGraph_adj'.mp hadj with h | h
      · rw [Fin.sub_def] at h
        simp only at h
        rcases lt_or_ge (n - w.val + u.val) n with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h
          refine ⟨-1, ?_⟩
          rw [abs_le]; constructor <;> omega
        · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h
          refine ⟨0, ?_⟩
          rw [abs_le]; constructor <;> omega
      · rw [Fin.sub_def] at h
        simp only at h
        rcases lt_or_ge (n - u.val + w.val) n with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h
          refine ⟨1, ?_⟩
          rw [abs_le]; constructor <;> omega
        · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h
          refine ⟨0, ?_⟩
          rw [abs_le]; constructor <;> omega
    obtain ⟨t, ht⟩ := key
    refine ⟨z + t, ?_⟩
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    have e : (u.val : ℤ) - (v.val + (z + t) * n)
        = ((u.val : ℤ) - (w.val + t * n)) + ((w.val : ℤ) - (v.val + z * n)) := by ring
    rw [e]
    have := abs_add_le ((u.val : ℤ) - (w.val + t * n)) ((w.val : ℤ) - (v.val + z * n))
    linarith

/-- The construction, given the arithmetic data `s, Q, T`. -/
lemma construct {k m n : ℕ} {r R s Q T : ℤ} (hr : 0 ≤ r) (h1 : r ≤ R)
    (h2 : R ≤ r + 1) (hR : 1 ≤ R) (hk : r + R = k + 1)
    (hT : T = s * R - n) (hQ : Q = (2 * r + 1) * n - ((2 * r + 1) * R - r) * s)
    (hT0 : 0 < T) (hQ0 : 0 ≤ Q) (hslow : Q * (R * m) ≤ T) :
    ∃ f : Fin n → Finset ℕ, IsRadioLabeling (SimpleGraph.cycleGraph n) m k f ∧
      ∀ x, ∀ a ∈ f x, (a : ℤ) ≤ ((2 * r + 1) * R - r) * m := by
  obtain ⟨h, hh⟩ : ∃ h : ℤ → ℤ, h = fun y => y * Q / T := ⟨_, rfl⟩
  have hm : Monotone h := by
    intro a b hab
    rw [hh]
    exact Int.ediv_le_ediv hT0 (mul_le_mul_of_nonneg_right hab hQ0)
  have hper : ∀ y z, h (y + z * T) = h y + z * Q := by
    intro y z
    rw [hh]
    show (y + z * T) * Q / T = y * Q / T + z * Q
    rw [show (y + z * T) * Q = y * Q + z * Q * T by ring, Int.add_mul_ediv_right _ _ hT0.ne']
  have hstep : ∀ y, h (y + R * m) ≤ h y + 1 := by
    intro y
    rw [hh]
    show (y + R * m) * Q / T ≤ y * Q / T + 1
    calc (y + R * m) * Q / T ≤ (y * Q + 1 * T) / T := Int.ediv_le_ediv hT0 (by nlinarith)
      _ = y * Q / T + 1 := Int.add_mul_ediv_right _ _ hT0.ne'
  have hc : 0 < (2 * r + 1) * R - r := by nlinarith
  have hsm : ∀ x, StrictMono (lab r R h x) := by
    intro x
    apply strictMono_int_of_lt_succ
    intro j
    have := hm (show j * R - x ≤ (j + 1) * R - x by nlinarith)
    unfold lab
    nlinarith
  have hlabper : ∀ x j z, lab r R h (x + z * n) (j + z * s) = lab r R h x j := by
    intro x j z
    unfold lab
    rw [show (j + z * s) * R - (x + z * n) = (j * R - x) + z * T by rw [hT]; ring, hper, hQ, hT]
    ring
  choose j0 hj0 hj1 using fun x => exists_start (hsm x)
  have hlow : ∀ x j, j0 x ≤ j → 0 ≤ lab r R h x j := fun x j hj =>
    (hj0 x).trans ((hsm x).monotone hj)
  have hup : ∀ x j, j < j0 x + m → lab r R h x j ≤ ((2 * r + 1) * R - r) * m := by
    intro x j hj
    have a1 := (hsm x).monotone (show j ≤ (j0 x - 1) + m by omega)
    have a2 := hj1 x
    have a3 := hstep ((j0 x - 1) * R - x)
    unfold lab at a1 a2 ⊢
    rw [show ((j0 x - 1) + (m : ℤ)) * R - x = (j0 x - 1) * R - x + R * m by ring] at a1
    nlinarith
  refine ⟨fun x => (Finset.Ico (j0 x.val) (j0 x.val + m)).image
    (fun j => (lab r R h x.val j).toNat), ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      have e1 := hlow x.val a ha.1
      have e2 := hlow x.val b hb.1
      simp only at hab
      exact (hsm x.val).injective (by omega)
  · intro x y a ha b hb hne
    simp only [Finset.mem_image, Finset.mem_Ico] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    rw [Int.toNat_of_nonneg (hlow _ _ hi.1), Int.toNat_of_nonneg (hlow _ _ hj.1)]
    obtain ⟨p, hp⟩ := (SimpleGraph.preconnected_cycleGraph x y).exists_walk_length_eq_dist
    obtain ⟨z, hz⟩ := walk_lift p
    rw [hp] at hz
    have hs := sep hr h1 h2 hm (x := x.val) (j := i) (x' := y.val + z * n) (j' := j + z * s) (by
      rintro ⟨e1, e2⟩
      have hxl := x.isLt
      have hyl := y.isLt
      have hz0 : z = 0 := by
        have b1 : z < 1 := by
          by_contra hcon
          push Not at hcon
          nlinarith
        have b2 : -1 < z := by
          by_contra hcon
          push Not at hcon
          nlinarith
        omega
      subst hz0
      have hxy : x = y := by
        apply Fin.ext
        have : (x.val : ℤ) = y.val := by simpa using e1
        exact_mod_cast this
      have hij : i = j := by simpa using e2
      subst hxy
      subst hij
      exact hne rfl)
    rw [hlabper] at hs
    linarith
  · intro x a ha
    simp only [Finset.mem_image, Finset.mem_Ico] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [Int.toNat_of_nonneg (hlow _ _ hi.1)]
    exact hup _ _ hi.2

/-- `⌈D^2/2⌉ = (2r+1)R - r` for `r = ⌊D/2⌋`, `R = D - r`. -/
lemma ceil_eq {k : ℕ} {r R : ℤ} (hk : r + R = k + 1) (h1 : r ≤ R) (h2 : R ≤ r + 1) :
    ((⌈((k : ℚ) + 1) ^ 2 / 2⌉₊ : ℕ) : ℤ) = (2 * r + 1) * R - r := by
  have hkq : (k : ℚ) + 1 = r + R := by exact_mod_cast hk.symm
  rw [Int.natCast_ceil_eq_ceil (by positivity), Int.ceil_eq_iff, hkq]
  rcases (show R = r ∨ R = r + 1 by omega) with e | e
  · subst e
    push_cast
    constructor <;> nlinarith
  · subst e
    push_cast
    constructor <;> nlinarith

theorem solution : Statement := by
  intro k m hk1 hm1
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = ((k : ℤ) + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = (k : ℤ) + 1 - r := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by omega
  have h1 : r ≤ R := by omega
  have h2 : R ≤ r + 1 := by omega
  have hk : r + R = k + 1 := by omega
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (2 * r + 1) * R - r := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by nlinarith
  refine ⟨(c ^ 2 * R * (m + 1)).toNat + 1, fun n hn => ?_⟩
  have hnZ : c ^ 2 * R * (m + 1) ≤ n := by omega
  have hdm := Int.emod_add_mul_ediv ((2 * r + 1) * n) c
  have hQ0 := Int.emod_nonneg ((2 * r + 1) * (n : ℤ)) (show c ≠ 0 by omega)
  have hQ1 := Int.emod_lt_of_pos ((2 * r + 1) * (n : ℤ)) (show 0 < c by omega)
  obtain ⟨s, hs⟩ : ∃ s, s = (2 * r + 1) * (n : ℤ) / c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (2 * r + 1) * (n : ℤ) % c := ⟨_, rfl⟩
  rw [← hs, ← hQ] at hdm
  rw [← hQ] at hQ0 hQ1
  have hmZ : (1 : ℤ) ≤ m := by exact_mod_cast hm1
  have hcT : c * (s * R - n) = r * n - R * Q := by
    have : c * (s * R - n) = R * (c * s) - c * n := by ring
    rw [this, show c * s = (2 * r + 1) * n - Q by linarith, hc]
    ring
  have hrn : (n : ℤ) ≤ r * n := by nlinarith [Int.natCast_nonneg n]
  have hRpos : 1 ≤ R := by omega
  have hbig : R * Q * (1 + c * m) ≤ R * (c - 1) * (1 + c * m) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcm : 1 ≤ c * m := by nlinarith
  have hcc : c ≤ c ^ 2 := by nlinarith
  have hbig2 : R * (c - 1) * (1 + c * m) < c ^ 2 * R * (m + 1) := by
    have e : c ^ 2 * R * (m + 1) - R * (c - 1) * (1 + c * m) = R * (c ^ 2 - c + 1 + c * m) := by
      ring
    have : 0 < R * (c ^ 2 - c + 1 + c * m) := mul_pos (by linarith) (by linarith)
    linarith
  have hmain : 0 < c * (s * R - n - Q * (R * m)) := by
    have e : c * (s * R - n - Q * (R * m)) = r * n - R * Q * (1 + c * m) := by
      rw [mul_sub, hcT]; ring
    rw [e]; linarith
  have hslow : 0 < s * R - n - Q * (R * m) := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hQRm : 0 ≤ Q * (R * m) := by positivity
  obtain ⟨f, hf, hfb⟩ := construct (k := k) (m := m) (n := n) (by omega) h1 h2 hRpos hk
    (T := s * R - n) (s := s) (Q := Q) rfl (by rw [← hc]; linarith) (by linarith) hQ0 (by linarith)
  refine (iInf_le _ ⟨f, hf⟩).trans ?_
  have hsp : span f ≤ ⌈((k : ℚ) + 1) ^ 2 / 2⌉₊ * m := by
    refine (Nat.sub_le _ _).trans ?_
    apply csSup_le'
    rintro a ⟨x, hx⟩
    have := hfb x a hx
    rw [← ceil_eq hk h1 h2] at this
    exact_mod_cast this
  exact_mod_cast hsp

end Swarm

/-- Unfolded meaning: for every fixed cycle on n ≥ 1 vertices the inequality on radioNumber is
equivalent to existence of an honest labeling all of whose labels lie pairwise within B. -/
theorem unfold_meaning (n m k B : ℕ) :
    Swarm.radioNumber (SimpleGraph.cycleGraph n) m k ≤ (B : ℕ∞) ↔
    ∃ f : Fin n → Finset ℕ, Swarm.IsRadioLabeling (SimpleGraph.cycleGraph n) m k f ∧
      ∀ x y, ∀ a ∈ f x, ∀ b ∈ f y, a ≤ b + B := by
  have fin : ∀ f : Fin n → Finset ℕ, (Swarm.usedLabels f).Finite := by
    intro f
    have : Swarm.usedLabels f = ⋃ x, (f x : Set ℕ) := by ext a; simp [Swarm.usedLabels]
    rw [this]; exact Set.finite_iUnion fun x => (f x).finite_toSet
  constructor
  · intro h
    have hlt : Swarm.radioNumber (SimpleGraph.cycleGraph n) m k < ((B + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self B)
    unfold Swarm.radioNumber at hlt
    obtain ⟨⟨f, hf⟩, hs⟩ := iInf_lt_iff.mp hlt
    refine ⟨f, hf, fun x y a ha b hb => ?_⟩
    have hs' : Swarm.span f < B + 1 := by exact_mod_cast hs
    have h1 := le_csSup (fin f).bddAbove (show a ∈ Swarm.usedLabels f from ⟨x, ha⟩)
    have h2 := Nat.sInf_le (show b ∈ Swarm.usedLabels f from ⟨y, hb⟩)
    unfold Swarm.span at hs'
    omega
  · rintro ⟨f, hf, hB⟩
    refine (iInf_le _ ⟨f, hf⟩).trans ?_
    have : Swarm.span f ≤ B := by
      unfold Swarm.span
      rcases (Swarm.usedLabels f).eq_empty_or_nonempty with he | hne
      · rw [he]; simp
      · obtain ⟨x, hx⟩ := Nat.sSup_mem hne (fin f).bddAbove
        obtain ⟨y, hy⟩ := Nat.sInf_mem hne
        have := hB x y _ hx _ hy
        omega
    exact_mod_cast this

/-- Mathlib's cycle is the usual cycle. -/
example (n : ℕ) (u v : Fin (n+3)) : (SimpleGraph.cycleGraph (n+3)).Adj u v ↔ u = v + 1 ∨ v = u + 1 := by
  rw [SimpleGraph.cycleGraph_adj]
  constructor <;> rintro (h | h)
  · left; rw [← h]; abel
  · right; rw [← h]; abel
  · left; rw [h]; abel
  · right; rw [h]; abel
#print axioms unfold_meaning
