import Mathlib

/-!
# Optimal exponents for commutators of somewhere-to-below shuffles

Darij Grinberg, "Commutator nilpotency for somewhere-to-below shuffles", arXiv:2309.05340,
Question 10.6 and the conjectured answer.

Upper bound: the two exponents are Corollaries 8.18 and 9.11 of the paper; the proof used here
(section `Core`, valid for a Hecke parameter `q`) comes from the work in this project on
Conjecture 10.7 of the same paper, and is used with `q = 1`.
Lower bound (new): an explicit chain of functionals on the group ring, see `comm_F`.
-/

namespace Swarm

/-- The somewhere-to-below shuffle `t_l = cyc_l + cyc_{l,l+1} + ... + cyc_{l,l+1,...,n}` in the
integral group ring `ℤ[S_n]`. The set `[n] = {1,...,n}` is `Fin n`, so the paper's index `l` is
the element of `Fin n` with value `l - 1`. `Fin.cycleIcc l k` is the cycle
`l ↦ l+1 ↦ ... ↦ k ↦ l`, and the product of permutations is composition, as in the paper. -/
noncomputable def shuffle {n : ℕ} (l : Fin n) : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
  ∑ k ∈ Finset.Ici l, MonoidAlgebra.of ℤ (Equiv.Perm (Fin n)) (Fin.cycleIcc l k)

/-- arXiv:2309.05340, Question 10.6 with the conjectured answer: for `1 ≤ i < j ≤ n`, the smallest
`m ∈ ℕ` with `[t_i, t_j]^m = 0` in `ℤ[S_n]` is `min {j - i + 1, ⌈(n - j)/2⌉ + 1}`.
The paper's indices `i, j` are `(i : ℕ) + 1` and `(j : ℕ) + 1` here. -/
def Statement : Prop :=
  ∀ (n : ℕ) (i j : Fin n), i < j →
    IsLeast {m : ℕ | (shuffle i * shuffle j - shuffle j * shuffle i) ^ m = 0}
      (min (((j : ℕ) + 1) - ((i : ℕ) + 1) + 1) (⌈((n : ℚ) - (((j : ℕ) + 1 : ℕ) : ℚ)) / 2⌉₊ + 1))



/-- Working hypotheses: generators `T 0, ..., T (N-1)` of a type-A Hecke algebra inside a ring,
and elements `t 0, ..., t N` with `t N = 1`, `t i = 1 + T i * t (i+1)`. -/
structure Core {A : Type*} [Ring A] (N : ℕ) (q : A) (T t : ℕ → A) : Prop where
  central : ∀ a, q * a = a * q
  quad : ∀ i, i < N → T i * T i = (q - 1) * T i + q
  braid : ∀ i, i + 1 < N → T i * T (i+1) * T i = T (i+1) * T i * T (i+1)
  comm : ∀ i j, i + 1 < j → j < N → T i * T j = T j * T i
  last : t N = 1
  step : ∀ i, i < N → t i = 1 + T i * t (i+1)

namespace Core

variable {A : Type*} [Ring A] {N : ℕ} {q : A} {T t : ℕ → A}

lemma comm_t (h : Core N q T t) {j : ℕ} (hj : j ≤ N) :
    ∀ i, i + 1 < j → T i * t j = t j * T i := by
  induction hj using Nat.decreasingInduction with
  | self => intro i _; rw [h.last]; simp
  | of_succ j hj ih =>
    intro i hi
    rw [h.step j hj, mul_add, add_mul, ← mul_assoc, h.comm i j hi hj, mul_assoc,
      ih i (by omega)]
    noncomm_ring

/-- `T_i` acts as `q` on `t_{i+1} t_i`. -/
lemma fix (h : Core N q T t) {i : ℕ} (hi : i < N) :
    T i * (t (i+1) * t i) = q * (t (i+1) * t i) := by
  have key : ∀ m, m + 1 ≤ N → T m * (t (m+1) * t m) = q * (t (m+1) * t m) := by
    intro m hm
    obtain ⟨d, hd⟩ : ∃ d, m + 1 + d = N := ⟨N - (m+1), by omega⟩
    induction d generalizing m with
    | zero =>
      have e : m + 1 = N := by omega
      rw [h.step m (by omega), e, h.last]
      have := h.quad m (by omega)
      simp only [mul_one, one_mul, mul_add, this]
      noncomm_ring
    | succ d ih =>
      have ih' := ih (m+1) (by omega) (by omega)
      have hx := h.quad m (by omega)
      have hb := h.braid m (by omega)
      have hc := h.comm_t (j := m+2) (by omega) m (by omega)
      have s0 := h.step m (by omega)
      have s1 := h.step (m+1) (by omega)
      have qx := h.central (T m)
      have qy := h.central (T (m+1))
      change T (m+1) * (t (m+2) * t (m+1)) = q * (t (m+2) * t (m+1)) at ih'
      change t (m+1) = 1 + T (m+1) * t (m+2) at s1
      set x := T m
      set y := T (m+1)
      set c := t (m+2)
      set b := t (m+1)
      -- b * t m = (1 + x) * b + y * x * (c * b)
      have e : b * t m = (1 + x) * b + y * x * (c * b) := by
        have : b * t m = b + (1 + y * c) * x * b := by rw [s0, ← s1]; noncomm_ring
        rw [this]
        have : (1 + y * c) * x * b = x * b + y * (c * x) * b := by noncomm_ring
        rw [this, ← hc]; noncomm_ring
      have e2 : x * (y * x * (c * b)) = q * (y * x * (c * b)) := by
        calc x * (y * x * (c * b)) = (x * y * x) * (c * b) := by noncomm_ring
          _ = y * x * (y * (c * b)) := by rw [hb]; noncomm_ring
          _ = y * (x * q) * (c * b) := by rw [ih']; noncomm_ring
          _ = (y * q) * x * (c * b) := by rw [← qx]; noncomm_ring
          _ = _ := by rw [← qy]; noncomm_ring
      have e3 : x * ((1 + x) * b) = q * ((1 + x) * b) := by
        calc x * ((1 + x) * b) = (x + x * x) * b := by noncomm_ring
          _ = _ := by rw [hx]; noncomm_ring
      rw [e, mul_add, e2, e3, ← mul_add]
  exact key i hi

lemma bracket_adj (h : Core N q T t) {i : ℕ} (hi : i + 1 < N) :
    t i * t (i+1) - t (i+1) * t i
      = (T i * T (i+1) - T (i+1) * T i) * (t (i+2) * t (i+1)) := by
  have hc := h.comm_t (j := i+2) (by omega) i (by omega)
  have s0 := h.step i (by omega)
  have s1 := h.step (i+1) (by omega)
  change t (i+1) = 1 + T (i+1) * t (i+2) at s1
  set x := T i
  set y := T (i+1)
  set c := t (i+2)
  set b := t (i+1)
  have e1 : b * b = b + y * c * b := by nth_rw 1 [s1]; noncomm_ring
  have e2 : b * x * b = x * b + y * (c * x) * b := by nth_rw 1 [s1]; noncomm_ring
  calc t i * b - b * t i = x * (b * b) - b * x * b := by rw [s0]; noncomm_ring
    _ = _ := by rw [e1, e2, ← hc]; noncomm_ring

/-- When `T_J` and `T_{J+1}` both act as `q` on `u`. -/
lemma bracket_adj' (h : Core N q T t) {i : ℕ} (hi : i + 1 < N) :
    t i * t (i+1) - t (i+1) * t i = (q - T (i+1)) * T i * (t (i+2) * t (i+1)) := by
  rw [h.bracket_adj hi]
  have f := h.fix (i := i+1) hi
  have qx := h.central (T i)
  calc _ = T i * (T (i+1) * (t (i+2) * t (i+1))) - T (i+1) * T i * (t (i+2) * t (i+1)) := by
        noncomm_ring
    _ = _ := by
        change T (i+1) * (t (i+2) * t (i+1)) = q * (t (i+2) * t (i+1)) at f
        rw [f, ← mul_assoc, ← qx]; noncomm_ring

lemma bracket_step (h : Core N q T t) {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ N) :
    t i * t j - t j * t i = T i * (t (i+1) * t j - t j * t (i+1)) := by
  have hc := h.comm_t hj i hij
  rw [h.step i (by omega)]
  have : (1 + T i * t (i+1)) * t j - t j * (1 + T i * t (i+1))
      = T i * t (i+1) * t j - (t j * T i) * t (i+1) := by noncomm_ring
  rw [this, ← hc]; noncomm_ring

/-! ### First exponent: `j - i + 1` -/

/-- The product `T a * T (a+1) * ... * T (a+m-1)`. -/
def P (T : ℕ → A) (a : ℕ) : ℕ → A
  | 0 => 1
  | m+1 => P T a m * T (a+m)

lemma P_left (a m : ℕ) : P T a (m+1) = T a * P T (a+1) m := by
  induction m with
  | zero => simp [P]
  | succ m ih => rw [P, ih, P, mul_assoc]; congr 3; omega

lemma P_comm {z : A} (a m : ℕ) (hz : ∀ i, a ≤ i → i < a + m → T i * z = z * T i) :
    P T a m * z = z * P T a m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [P, mul_assoc, hz _ (by omega) (by omega), ← mul_assoc, ih (fun i h1 h2 => hz i h1 (by omega)),
      mul_assoc]

lemma bracket_P (h : Core N q T t) (m : ℕ) : ∀ {i j : ℕ}, i + m + 1 = j → j ≤ N →
    t i * t j - t j * t i = P T i m * (t (i+m) * t j - t j * t (i+m)) := by
  induction m with
  | zero => intro i j _ _; simp [P]
  | succ m ih =>
    intro i j hij hj
    rw [h.bracket_step (by omega) hj, ih (i := i+1) (by omega) hj, P_left, mul_assoc]
    rw [show i + 1 + m = i + (m+1) by omega]

/-- `T_{u+1} (T_i ... T_{i+m-1}) = (T_i ... T_{i+m-1}) T_u`. -/
lemma shift (h : Core N q T t) (i m u : ℕ) (hu : i ≤ u) (hm : u + 1 < i + m) (hN : i + m ≤ N) :
    T (u+1) * P T i m = P T i m * T u := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hc : u + 1 < i + m
    · rw [P, ← mul_assoc, ih hc (by omega), mul_assoc, h.comm u (i+m) hc (by omega), mul_assoc]
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      have e : u = i + p := by omega
      subst e
      have c : P T i p * T (i+p+1) = T (i+p+1) * P T i p :=
        P_comm i p (fun r h1 h2 => h.comm r (i+p+1) (by omega) (by omega))
      have b := h.braid (i+p) (by omega)
      simp only [P]
      rw [← add_assoc]
      calc T (i+p+1) * (P T i p * T (i+p) * T (i+p+1))
          = (T (i+p+1) * P T i p) * T (i+p) * T (i+p+1) := by noncomm_ring
        _ = P T i p * (T (i+p+1) * T (i+p) * T (i+p+1)) := by rw [← c]; noncomm_ring
        _ = _ := by rw [← b]; noncomm_ring

lemma shiftP (h : Core N q T t) (i m : ℕ) (hN : i + m ≤ N) (r : ℕ) : ∀ k, i ≤ k → k + r < i + m →
    P T (k+1) r * P T i m = P T i m * P T k r := by
  induction r with
  | zero => intro k _ _; simp [P]
  | succ r ih =>
    intro k hk hr
    rw [P, P, mul_assoc, show k + 1 + r = (k + r) + 1 by omega,
      h.shift i m (k+r) (by omega) (by omega) hN, ← mul_assoc, ih k hk (by omega), mul_assoc]

/-- The set `K = {w : (T_J - q) t_{J+1} w = 0}`, a right ideal. -/
def K (q : A) (T t : ℕ → A) (J : ℕ) (w : A) : Prop :=
  T J * (t (J+1) * w) = q * (t (J+1) * w)

lemma K_t (h : Core N q T t) {J : ℕ} (hJ : J < N) (z : A) : K q T t J (t J * z) := by
  have f := h.fix hJ
  unfold K
  calc _ = (T J * (t (J+1) * t J)) * z := by noncomm_ring
    _ = _ := by rw [f]; noncomm_ring

lemma tt (h : Core N q T t) {J : ℕ} (hJ : J < N) :
    t J * t J = t J + q * (t (J+1) * t J) := by
  have f := h.fix hJ
  nth_rw 1 [h.step J hJ]
  rw [← f]; noncomm_ring

lemma K_bracket (h : Core N q T t) {J : ℕ} (hJ : J + 1 < N) :
    K q T t J (t J * t (J+1) - t (J+1) * t J) := by
  have f := h.fix (i := J) (by omega)
  have hb := h.tt (J := J+1) hJ
  have hc := h.comm_t (j := J+2) (by omega) J (by omega)
  have qx := h.central (T J)
  have qc := h.central (t (J+2))
  change t (J+1) * t (J+1) = t (J+1) + q * (t (J+2) * t (J+1)) at hb
  unfold K
  set x := T J
  set c := t (J+2)
  set b := t (J+1)
  set a := t J
  have e : b * (b * a) = b * a + q * c * (b * a) := by
    rw [← mul_assoc, hb]; noncomm_ring
  have e2 : x * (b * (b * a)) = q * (b * (b * a)) := by
    rw [e]
    calc x * (b * a + q * c * (b * a)) = x * (b * a) + (x * q) * c * (b * a) := by noncomm_ring
      _ = x * (b * a) + q * (x * c) * (b * a) := by rw [← qx]; noncomm_ring
      _ = x * (b * a) + q * c * (x * (b * a)) := by rw [hc]; noncomm_ring
      _ = q * (b * a) + q * (c * q) * (b * a) := by rw [f]; noncomm_ring
      _ = _ := by rw [← qc]; noncomm_ring
  calc x * (b * (a * b - b * a)) = x * (b * a) * b - x * (b * (b * a)) := by noncomm_ring
    _ = _ := by rw [f, e2]; noncomm_ring

/-- the vector `u = t_{J+2} t_{J+1} w` is a `q`-eigenvector of `T_J` and `T_{J+1}`. -/
lemma K_u (h : Core N q T t) {J : ℕ} (hJ : J + 1 < N) {w : A} (hw : K q T t J w) :
    T J * (t (J+2) * t (J+1) * w) = q * (t (J+2) * t (J+1) * w) ∧
    T (J+1) * (t (J+2) * t (J+1) * w) = q * (t (J+2) * t (J+1) * w) := by
  have hc := h.comm_t (j := J+2) (by omega) J (by omega)
  have qc := h.central (t (J+2))
  have f := h.fix (i := J+1) hJ
  unfold K at hw
  constructor
  · calc _ = (T J * t (J+2)) * (t (J+1) * w) := by noncomm_ring
      _ = t (J+2) * (T J * (t (J+1) * w)) := by rw [hc]; noncomm_ring
      _ = (t (J+2) * q) * (t (J+1) * w) := by rw [hw]; noncomm_ring
      _ = _ := by rw [← qc]; noncomm_ring
  · calc _ = (T (J+1) * (t (J+1+1) * t (J+1))) * w := by noncomm_ring
      _ = _ := by rw [f]; noncomm_ring

lemma bracket_K (h : Core N q T t) {J : ℕ} (hJ : J + 1 < N) {w : A} (hw : K q T t J w) :
    (t J * t (J+1) - t (J+1) * t J) * w = 0 := by
  obtain ⟨h1, h2⟩ := h.K_u hJ hw
  have qy := h.central (T (J+1))
  rw [h.bracket_adj' hJ]
  calc _ = (q - T (J+1)) * (T J * (t (J+2) * t (J+1) * w)) := by noncomm_ring
    _ = q * (q * (t (J+2) * t (J+1) * w)) - (T (J+1) * q) * (t (J+2) * t (J+1) * w) := by
      rw [h1]; noncomm_ring
    _ = q * (q * (t (J+2) * t (J+1) * w)) - q * (T (J+1) * (t (J+2) * t (J+1) * w)) := by
      rw [← qy]; noncomm_ring
    _ = 0 := by rw [h2]; noncomm_ring

/-- The replacement for Lemma 3.6 / Lemma 9.5 of the paper. -/
lemma sandwich (h : Core N q T t) {J : ℕ} (hJ : J + 2 < N) {w : A} (hw : K q T t (J+1) w) :
    T J * (t (J+1) * t (J+2) - t (J+2) * t (J+1)) * T J * w
      = t (J+1) * ((q - T (J+1)) * T J * (t (J+2) * w)) := by
  obtain ⟨h1, h2⟩ := h.K_u (J := J+1) (by omega) hw
  have hv : T (J+1) * (t (J+2) * w) = q * (t (J+2) * w) := hw
  change T (J+1) * (t (J+3) * t (J+2) * w) = q * (t (J+3) * t (J+2) * w) at h1
  change T (J+2) * (t (J+3) * t (J+2) * w) = q * (t (J+3) * t (J+2) * w) at h2
  have hb := h.bracket_adj' (i := J+1) (by omega)
  change t (J+1) * t (J+2) - t (J+2) * t (J+1)
    = (q - T (J+2)) * T (J+1) * (t (J+3) * t (J+2)) at hb
  have sa := h.step (J+1) (by omega)
  have sb := h.step (J+2) (by omega)
  change t (J+1) = 1 + T (J+1) * t (J+2) at sa
  change t (J+2) = 1 + T (J+2) * t (J+3) at sb
  have sc := h.comm_t (j := J+3) (by omega) J (by omega)
  have sb' := h.comm_t (j := J+2) (by omega) J (by omega)
  have xc := h.comm_t (j := J+3) (by omega) (J+1) (by omega)
  have sy := h.comm J (J+2) (by omega) (by omega)
  have br := h.braid J (by omega)
  have br2 := h.braid (J+1) (by omega)
  change T (J+1) * T (J+2) * T (J+1) = T (J+2) * T (J+1) * T (J+2) at br2
  have qx2 := h.quad (J+1) (by omega)
  have qs := h.central (T J)
  have qx := h.central (T (J+1))
  have qy := h.central (T (J+2))
  have qc := h.central (t (J+3))
  rw [hb]
  set s := T J
  set x := T (J+1)
  set y := T (J+2)
  set c := t (J+3)
  set b := t (J+2)
  set a := t (J+1)
  have hu : c * (b * w) = c * b * w := by noncomm_ring
  -- left side
  have L : s * ((q - y) * x * (c * b)) * s * w = q * ((q - y) * x * s * (c * b * w)) := by
    calc s * ((q - y) * x * (c * b)) * s * w
        = s * ((q - y) * x * (c * (b * s))) * w := by noncomm_ring
      _ = s * ((q - y) * x * ((c * s) * b)) * w := by rw [← sb']; noncomm_ring
      _ = (s * q - s * y) * (x * s * (c * b * w)) := by rw [← sc]; noncomm_ring
      _ = (q - y) * ((s * x * s) * (c * b * w)) := by rw [← qs, sy]; noncomm_ring
      _ = (q - y) * x * s * (x * (c * b * w)) := by rw [br]; noncomm_ring
      _ = (q - y) * x * (s * q) * (c * b * w) := by rw [h1]; noncomm_ring
      _ = (q - y) * (x * q) * s * (c * b * w) := by rw [← qs]; noncomm_ring
      _ = (q * q - y * q) * x * s * (c * b * w) := by rw [← qx]; noncomm_ring
      _ = _ := by rw [← qy]; noncomm_ring
  have R0 : c * ((q - x) * s * (b * w)) = (q - x) * s * (c * b * w) := by
    calc c * ((q - x) * s * (b * w)) = (c * q - c * x) * s * (b * w) := by noncomm_ring
      _ = (q - x) * (c * s) * (b * w) := by rw [← qc, ← xc]; noncomm_ring
      _ = _ := by rw [← sc]; noncomm_ring
  have R1 : a * ((q - x) * s * (b * w)) = x * y * ((q - x) * s * (c * b * w)) := by
    calc a * ((q - x) * s * (b * w))
        = (1 + x * (1 + y * c)) * ((q - x) * s * (b * w)) := by rw [← sb, ← sa]
      _ = (q + x * q - x - x * x) * (s * (b * w)) + x * y * (c * ((q - x) * s * (b * w))) := by
          noncomm_ring
      _ = _ := by rw [R0, qx2, ← qx]; noncomm_ring
  have R2 : y * (s * (c * b * w)) = q * (s * (c * b * w)) := by
    calc y * (s * (c * b * w)) = (y * s) * (c * b * w) := by noncomm_ring
      _ = s * (y * (c * b * w)) := by rw [← sy]; noncomm_ring
      _ = (s * q) * (c * b * w) := by rw [h2]; noncomm_ring
      _ = _ := by rw [← qs]; noncomm_ring
  rw [L, R1]
  symm
  calc x * y * ((q - x) * s * (c * b * w))
      = x * (y * q) * (s * (c * b * w)) - (x * y * x) * (s * (c * b * w)) := by noncomm_ring
    _ = (x * q) * (y * (s * (c * b * w))) - y * x * (y * (s * (c * b * w))) := by
        rw [← qy, br2]; noncomm_ring
    _ = (x * q) * q * (s * (c * b * w)) - y * (x * q) * (s * (c * b * w)) := by
        rw [R2]; noncomm_ring
    _ = q * q * x * (s * (c * b * w)) - (y * q) * x * (s * (c * b * w)) := by
        have E1 : x * q * q = q * q * x := by rw [← qx, mul_assoc, ← qx, mul_assoc]
        rw [E1, ← qx]; noncomm_ring
    _ = _ := by rw [← qy]; noncomm_ring

/-- One step of the chain (`j = J+1`): for `i ≤ k < J`,
`[t_i,t_j] (T_k ⋯ T_{J-1}) K ⊆ (T_{k+1} ⋯ T_{J-1}) K`. -/
lemma chain (h : Core N q T t) {i k r : ℕ} (hik : i ≤ k) (hJ : k + r + 1 + 1 < N) {w : A}
    (hw : K q T t (k+r+1) w) :
    ∃ w', K q T t (k+r+1) w' ∧
      (t i * t (k+r+2) - t (k+r+2) * t i) * (P T k (r+1) * w) = P T (k+1) r * w' := by
  obtain ⟨m, rfl⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
  have hs := h.sandwich (J := i+m+r) (by omega) hw
  have hb := h.bracket_P (m+r+1) (i := i) (j := i+m+r+2) (by omega) (by omega)
  rw [show i + (m+r+1) = i+m+r+1 by omega] at hb
  set C := t (i+m+r+1) * t (i+m+r+2) - t (i+m+r+2) * t (i+m+r+1) with hC
  have c1 : P T (i+m) r * C = C * P T (i+m) r := by
    apply P_comm
    intro p _ hp
    have e1 := h.comm_t (j := i+m+r+1) (by omega) p (by omega)
    have e2 := h.comm_t (j := i+m+r+2) (by omega) p (by omega)
    rw [hC]
    exact (Commute.mul_right e1 e2).sub_right (Commute.mul_right e2 e1)
  have c2 : P T i (m+r) * t (i+m+r+1) = t (i+m+r+1) * P T i (m+r) :=
    P_comm _ _ fun p _ hp => h.comm_t (by omega) p (by omega)
  have c3 := h.shiftP i (m+r+1) (by omega) r (i+m) (by omega) (by omega)
  refine ⟨t (i+m+r+1) * (P T i (m+r) *
    ((q - T (i+m+r+1)) * T (i+m+r) * (t (i+m+r+2) * w))), h.K_t (by omega) _, ?_⟩
  rw [hb]
  calc P T i (m+r+1) * C * (P T (i+m) (r+1) * w)
      = P T i (m+r+1) * (C * P T (i+m) r) * T (i+m+r) * w := by simp only [P]; noncomm_ring
    _ = (P T i (m+r+1) * P T (i+m) r) * C * T (i+m+r) * w := by rw [← c1]; noncomm_ring
    _ = P T (i+m+1) r * P T i (m+r) * (T (i+m+r) * C * T (i+m+r) * w) := by
        rw [← c3, P, ← add_assoc]; noncomm_ring
    _ = P T (i+m+1) r * (P T i (m+r) * t (i+m+r+1)) *
          ((q - T (i+m+r+1)) * T (i+m+r) * (t (i+m+r+2) * w)) := by rw [hs]; noncomm_ring
    _ = _ := by rw [c2]; noncomm_ring

lemma chain_pow (h : Core N q T t) (i : ℕ) (r : ℕ) : ∀ (k : ℕ) (w : A), i ≤ k → k + r + 1 < N →
    K q T t (k+r) w →
    (t i * t (k+r+1) - t (k+r+1) * t i) ^ (r+1) * (P T k r * w) = 0 := by
  induction r with
  | zero =>
    intro k w hik hN hw
    obtain ⟨m, rfl⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
    have hb := h.bracket_P m (i := i) (j := i+m+1) (by omega) (by omega)
    have := h.bracket_K (J := i+m) (by omega) hw
    simp only [P, add_zero, one_mul, zero_add, pow_one] at *
    rw [hb, mul_assoc, this, mul_zero]
  | succ r ih =>
    intro k w hik hN hw
    obtain ⟨w', hw', e⟩ := h.chain (i := i) (k := k) (r := r) hik (by omega) hw
    have := ih (k+1) w' (by omega) (by omega) (by rwa [show k + 1 + r = k + r + 1 by omega])
    rw [show k + 1 + r + 1 = k + r + 2 by omega] at this
    rw [show k + (r+1) + 1 = k + r + 2 by omega, pow_succ, mul_assoc, e, this]

theorem pow_first (h : Core N q T t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    (t i * t j - t j * t i) ^ (j - i + 1) = 0 := by
  rcases hij.eq_or_lt with rfl | hlt
  · simp
  rcases hj.eq_or_lt with rfl | hjN
  · simp [h.last]
  obtain ⟨r, rfl⟩ : ∃ r, j = i + r + 1 := ⟨j - i - 1, by omega⟩
  have hb := h.bracket_P r (i := i) (j := i+r+1) rfl (by omega)
  have := h.chain_pow i r i _ le_rfl (by omega) (h.K_bracket (J := i+r) (by omega))
  rw [← hb, ← pow_succ] at this
  rwa [show i + r + 1 - i + 1 = r + 1 + 1 by omega]

/-! ### Second exponent: `⌈(n-j)/2⌉ + 1` -/

/-- `T_u + 1`, replaced by `1` for `u ≥ N`. -/
def sp (N : ℕ) (T : ℕ → A) (u : ℕ) : A := if u < N then T u + 1 else 1

/-- The left ideal generated by `T_j + 1, T_{j+2} + 1, ..., T_{j+2(m-1)} + 1`. -/
def G (N : ℕ) (T : ℕ → A) (j m : ℕ) : Submodule A A :=
  Submodule.span A {x | ∃ r, r < m ∧ x = sp N T (j + 2 * r)}

lemma sp_mem {j m r : ℕ} (hr : r < m) : sp N T (j + 2 * r) ∈ G N T j m :=
  Submodule.subset_span ⟨r, hr, rfl⟩

lemma mulG {j m : ℕ} (z : A) {x : A} (hx : x ∈ G N T j m) : z * x ∈ G N T j m :=
  Submodule.smul_mem _ z hx

lemma G_mono {j m m' : ℕ} (hm : m ≤ m') : G N T j m ≤ G N T j m' :=
  Submodule.span_mono fun _ ⟨r, hr, e⟩ => ⟨r, by omega, e⟩

lemma G_top {j m r : ℕ} (hr : r < m) (hN : N ≤ j + 2 * r) (x : A) : x ∈ G N T j m := by
  have := mulG x (sp_mem (N := N) (T := T) (j := j) hr)
  rwa [sp, ite_eq_right (by omega), mul_one] at this

lemma sp_comm {u : ℕ} {z : A} (hz : u < N → T u * z = z * T u) :
    sp N T u * z = z * sp N T u := by
  unfold sp
  split_ifs with hu
  · rw [add_mul, mul_add, hz hu]; simp
  · simp

/-- Lemma 8.10 (a) of the paper, for the Hecke algebra. -/
lemma fuse (h : Core N q T t) (r : ℕ) : ∀ j, sp N T (j + 2 * r + 1) * t j ∈ G N T j (r+1) := by
  induction r with
  | zero =>
    intro j
    by_cases hN : N ≤ j
    · exact G_top (r := 0) (by omega) (by omega) _
    have hx : T j + 1 ∈ G N T j 1 := by
      have := sp_mem (N := N) (T := T) (j := j) (r := 0) (m := 1) (by omega)
      rwa [sp, ite_eq_left (by omega)] at this
    simp only [mul_zero, add_zero, zero_add]
    by_cases hN' : j + 1 = N
    · have : t j = T j + 1 := by rw [h.step j (by omega), hN', h.last]; noncomm_ring
      rw [this]; exact mulG _ hx
    have hc := h.comm_t (j := j+2) (by omega) j (by omega)
    have br := h.braid j (by omega)
    have s0 := h.step j (by omega)
    have s1 := h.step (j+1) (by omega)
    change t (j+1) = 1 + T (j+1) * t (j+2) at s1
    rw [sp, ite_eq_left (by omega)]
    have : (T (j+1) + 1) * t j
        = ((T (j+1) + 1) + T j * T (j+1) * t (j+2)) * (T j + 1) := by
      rw [s0, s1]
      calc _ = (T (j+1) + 1) * (T j + 1) + T j * T (j+1) * t (j+2)
              + (T (j+1) * T j * T (j+1)) * t (j+2) := by noncomm_ring
        _ = (T (j+1) + 1) * (T j + 1) + T j * T (j+1) * t (j+2)
              + T j * T (j+1) * (T j * t (j+2)) := by rw [← br]; noncomm_ring
        _ = _ := by rw [hc]; noncomm_ring
    rw [this]; exact mulG _ hx
  | succ r ih =>
    intro j
    by_cases hN : N ≤ j + 2 * r + 2
    · exact G_top (r := r+1) (by omega) (by omega) _
    have hx : T j + 1 ∈ G N T j (r+1+1) := by
      have := sp_mem (N := N) (T := T) (j := j) (r := 0) (m := r+1+1) (by omega)
      rwa [sp, ite_eq_left (by omega)] at this
    have s0 := h.step j (by omega)
    have s1 := h.step (j+1) (by omega)
    change t (j+1) = 1 + T (j+1) * t (j+2) at s1
    have ih' := ih (j+2)
    have hle : G N T (j+2) (r+1) ≤ G N T j (r+1+1) :=
      Submodule.span_mono fun _ ⟨p, hp, e⟩ => ⟨p+1, by omega, by rw [e]; congr 1; omega⟩
    rw [show j + 2 + 2 * r + 1 = j + 2 * (r+1) + 1 by omega] at ih'
    set S := sp N T (j + 2 * (r+1) + 1) with hS
    have c : S * (T j * T (j+1)) = T j * T (j+1) * S := by
      apply sp_comm
      intro hu
      rw [← mul_assoc, ← h.comm j _ (by omega) hu, mul_assoc, ← h.comm (j+1) _ (by omega) hu,
        mul_assoc]
    have : S * t j = S * (T j + 1) + T j * T (j+1) * (S * t (j+2)) := by
      rw [s0, s1]
      calc _ = S * (T j + 1) + S * (T j * T (j+1)) * t (j+2) := by noncomm_ring
        _ = _ := by rw [c]; noncomm_ring
    rw [this]
    exact add_mem (mulG _ hx) (mulG _ (hle ih'))

/-- Lemma 8.12 for adjacent indices. -/
lemma fuse_adj (h : Core N q T t) {i : ℕ} (hi : i + 1 < N) (r : ℕ) :
    sp N T (i + 1 + 2 * r) * (t i * t (i+1) - t (i+1) * t i) ∈ G N T (i+1) r := by
  cases r with
  | zero =>
    have : sp N T (i + 1 + 2 * 0) * (t i * t (i+1) - t (i+1) * t i) = 0 := by
      have qy2 := h.quad (i+1) hi
      have qy := h.central (T (i+1))
      rw [h.bracket_adj' hi, sp, ite_eq_left (by omega)]
      simp only [mul_zero, add_zero]
      calc _ = (q + T (i+1) * q - T (i+1) - T (i+1) * T (i+1)) * T i * (t (i+2) * t (i+1)) := by
            noncomm_ring
        _ = 0 := by rw [qy2, ← qy]; noncomm_ring
    rw [this]; exact zero_mem _
  | succ r =>
    set S := sp N T (i + 1 + 2 * (r+1)) with hS
    have c : S * (T i * T (i+1) - T (i+1) * T i) = (T i * T (i+1) - T (i+1) * T i) * S := by
      apply sp_comm
      intro hu
      have e1 := h.comm i _ (show i + 1 < i + 1 + 2 * (r+1) by omega) hu
      have e2 := h.comm (i+1) _ (show i + 1 + 1 < i + 1 + 2 * (r+1) by omega) hu
      exact (Commute.mul_right e1.symm e2.symm).sub_right (Commute.mul_right e2.symm e1.symm)
    have f1 := h.fuse r (i+2)
    rw [show i + 2 + 2 * r + 1 = i + 1 + 2 * (r+1) by omega, ← hS] at f1
    have f2 : ∀ x ∈ G N T (i+2) (r+1), x * t (i+1) ∈ G N T (i+1) (r+1) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, rfl⟩ := hx
        have := h.fuse p (i+1)
        rw [show i + 1 + 2 * p + 1 = i + 2 + 2 * p by omega] at this
        exact G_mono (by omega) this
      | zero => rw [zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul z x _ hx => rw [smul_eq_mul, mul_assoc]; exact mulG _ hx
    have : S * (t i * t (i+1) - t (i+1) * t i)
        = (T i * T (i+1) - T (i+1) * T i) * (S * t (i+2) * t (i+1)) := by
      rw [h.bracket_adj hi, ← mul_assoc, c]; noncomm_ring
    rw [this]
    exact mulG _ (f2 _ f1)

lemma fuse_step (h : Core N q T t) {i j m : ℕ} (hij : i < j) (hj : j < N) {x : A}
    (hx : x ∈ G N T j (m+1)) : x * (t i * t j - t j * t i) ∈ G N T j m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    obtain ⟨p, rfl⟩ : ∃ p, j = i + p + 1 := ⟨j - i - 1, by omega⟩
    rw [h.bracket_P p (i := i) (j := i+p+1) rfl (by omega), ← mul_assoc]
    have c : sp N T (i + p + 1 + 2 * r) * P T i p = P T i p * sp N T (i + p + 1 + 2 * r) := by
      apply sp_comm
      intro hu
      exact (P_comm i p fun l _ hl => h.comm l _ (by omega) hu).symm
    rw [c, mul_assoc]
    exact mulG _ (G_mono (by omega) (h.fuse_adj hj r))
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul z x _ hx => rw [smul_eq_mul, mul_assoc]; exact mulG _ hx

theorem pow_second_lt (h : Core N q T t) {i j m : ℕ} (hij : i < j) (hj : j < N)
    (hm : N ≤ j + 2 * m) : (t i * t j - t j * t i) ^ (m+1) = 0 := by
  have key : ∀ p l, p + l = m + 1 → (t i * t j - t j * t i) ^ p ∈ G N T j l := by
    intro p
    induction p with
    | zero => intro l hl; exact G_top (r := m) (by omega) hm _
    | succ p ih => intro l hl; rw [pow_succ]; exact h.fuse_step hij hj (ih (l+1) (by omega))
  have := key (m+1) 0 rfl
  simpa [G] using this

theorem pow_second (h : Core N q T t) {i j m : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hm : N ≤ j + 2 * m) : (t i * t j - t j * t i) ^ (m+1) = 0 := by
  rcases hj.eq_or_lt with rfl | hj
  · simp [h.last]
  rcases hi.eq_or_lt with rfl | hi
  · simp [h.last]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h.pow_second_lt hij hj hm
  · simp
  · rw [← neg_sub, neg_pow, h.pow_second_lt hij hi (by omega), mul_zero]

end Core


/-! ### The shuffles satisfy `Core` with `q = 1` -/

section Bridge

open Equiv

lemma cyc_val {n : ℕ} {l k : Fin n} (h : l ≤ k) (x : Fin n) :
    ((Fin.cycleIcc l k x : Fin n) : ℕ) =
      if (x : ℕ) < l then (x : ℕ) else if (x : ℕ) < k then x + 1 else if (x : ℕ) = k then l
        else x := by
  have : NeZero n := ⟨by have := x.2; omega⟩
  have hlk : (l : ℕ) ≤ k := h
  by_cases h1 : (x : ℕ) < l
  · rw [Fin.cycleIcc_of_lt (show x < l from h1)]; simp [h1]
  by_cases h2 : (x : ℕ) < k
  · rw [Fin.cycleIcc_of_ge_of_lt (show l ≤ x from not_lt.mp h1) (show x < k from h2)]
    have : ((x + 1 : Fin n) : ℕ) = x + 1 := Fin.val_add_one_of_lt' (by have := k.2; omega)
    simp [h1, h2, this]
  by_cases h3 : (x : ℕ) = k
  · have : x = k := Fin.ext h3
    subst this
    rw [Fin.cycleIcc_of_last h]; simp [h1]
  · rw [Fin.cycleIcc_of_gt (show k < x from by omega)]; simp [h1, h2, h3]

/-- The simple transposition `s_i` (and `1` out of range). -/
def S (n i : ℕ) : Perm (Fin n) :=
  if h : i + 1 < n then swap ⟨i, by omega⟩ ⟨i + 1, h⟩ else 1

lemma S_val {n i : ℕ} (h : i + 1 < n) (x : Fin n) :
    ((S n i x : Fin n) : ℕ) = if (x : ℕ) = i then i + 1 else if (x : ℕ) = i + 1 then i else x := by
  rw [S, dite_eq_left h, swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- `s_i` in the group ring. -/
noncomputable def TT (n i : ℕ) : MonoidAlgebra ℤ (Perm (Fin n)) := MonoidAlgebra.of ℤ _ (S n i)

/-- `t_i` indexed by natural numbers. -/
noncomputable def tt (n i : ℕ) : MonoidAlgebra ℤ (Perm (Fin n)) := if h : i < n then shuffle ⟨i, h⟩ else 1

lemma core (n : ℕ) (hn : 0 < n) : Core (n - 1) (1 : MonoidAlgebra ℤ (Perm (Fin n))) (TT n) (tt n) where
  central a := by simp
  quad i hi := by
    have : S n i * S n i = 1 := by
      rw [S, dite_eq_left (by omega)]; exact swap_mul_self _ _
    rw [TT, ← map_mul, this, map_one]; simp
  braid i hi := by
    simp only [TT, ← map_mul]
    congr 1
    ext x
    simp only [Perm.mul_apply, S_val (show i + 1 < n by omega), S_val (show i + 1 + 1 < n by omega)]
    split_ifs <;> omega
  comm i j hij hj := by
    simp only [TT, ← map_mul]
    congr 1
    ext x
    simp only [Perm.mul_apply, S_val (show i + 1 < n by omega), S_val (show j + 1 < n by omega)]
    split_ifs <;> omega
  last := by
    have : NeZero n := ⟨by omega⟩
    rw [tt, dite_eq_left (by omega), shuffle]
    have : Finset.Ici (⟨n - 1, by omega⟩ : Fin n) = {⟨n - 1, by omega⟩} := by
      ext x; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    rw [this, Finset.sum_singleton, Fin.cycleIcc_eq, map_one]
  step i hi := by
    have : NeZero n := ⟨by omega⟩
    rw [tt, dite_eq_left (by omega), tt, dite_eq_left (by omega), shuffle, shuffle, Finset.mul_sum]
    have : Finset.Ici (⟨i, by omega⟩ : Fin n)
        = insert ⟨i, by omega⟩ (Finset.Ici (⟨i + 1, by omega⟩ : Fin n)) := by
      ext x; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
    rw [this, Finset.sum_insert (by simp [Fin.le_def]), Fin.cycleIcc_eq, map_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : i + 1 ≤ (k : ℕ) := by simpa [Fin.le_def] using hk
    rw [TT, ← map_mul]
    congr 1
    ext x
    rw [cyc_val (show (⟨i, by omega⟩ : Fin n) ≤ k from by rw [Fin.le_def]; simp only; omega),
      Perm.mul_apply, S_val (by omega), cyc_val (show (⟨i + 1, by omega⟩ : Fin n) ≤ k from hk')]
    simp only
    split_ifs <;> omega

end Bridge

/-! ### The lower bound -/

section Lower

open Finset

/-- Take the card at position `l` of the word `v` and insert it at position `k ≥ l`. -/
def mv (l k : ℕ) (v : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x < l then v x else if x < k then v (x + 1) else if x = k then v l else v x

/-- The alternating product `∏_{m<s} (v(o+2m) - v(o+2m+1))`. -/
def P2 (o s : ℕ) (v : ℕ → ℤ) : ℤ := ∏ m ∈ range s, (v (o + 2 * m) - v (o + 2 * m + 1))

lemma P2_congr {o o' s : ℕ} {v v' : ℕ → ℤ} (h : ∀ x, x < 2 * s → v (o + x) = v' (o' + x)) :
    P2 o s v = P2 o' s v' := by
  refine prod_congr rfl fun m hm => ?_
  have := mem_range.mp hm
  rw [h (2 * m) (by omega), add_assoc, h (2 * m + 1) (by omega), add_assoc]

/-- Inserting a card inside the pairs contributes `0`: the two places of a pair cancel. -/
lemma cancel (l o : ℕ) (hlo : l ≤ o) (v : ℕ → ℤ) (s : ℕ) :
    ∑ k ∈ Ico o (o + 2 * s), P2 o s (mv l k v) = 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show o + 2 * (s + 1) = o + 2 * s + 1 + 1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega)]
    have h1 : ∑ k ∈ Ico o (o + 2 * s), P2 o (s + 1) (mv l k v)
        = (∑ k ∈ Ico o (o + 2 * s), P2 o s (mv l k v)) * (v (o + 2 * s) - v (o + 2 * s + 1)) := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have := mem_Ico.mp hk
      rw [P2, prod_range_succ, ← P2]
      congr 2 <;> · unfold mv; split_ifs <;> first | rfl | omega
    have h2 : P2 o s (mv l (o + 2 * s) v) = P2 o s (mv l (o + 2 * s + 1) v) := by
      refine P2_congr fun x hx => ?_
      unfold mv; split_ifs <;> first | rfl | omega
    have a1 : mv l (o + 2 * s) v (o + 2 * s) = v l := by
      unfold mv; split_ifs <;> first | rfl | omega
    have a2 : mv l (o + 2 * s) v (o + 2 * s + 1) = v (o + 2 * s + 1) := by
      unfold mv; split_ifs <;> first | rfl | omega
    have a3 : mv l (o + 2 * s + 1) v (o + 2 * s) = v (o + 2 * s + 1) := by
      unfold mv; split_ifs <;> first | rfl | omega
    have a4 : mv l (o + 2 * s + 1) v (o + 2 * s + 1) = v l := by
      unfold mv; split_ifs <;> first | rfl | omega
    have h3 : ∀ u : ℕ → ℤ, P2 o (s + 1) u = P2 o s u * (u (o + 2 * s) - u (o + 2 * s + 1)) :=
      fun u => prod_range_succ _ _
    rw [h1, ih, h3, h3, h2, a1, a2, a3, a4]
    ring

lemma insert_sum (n l o s : ℕ) (hlo : l ≤ o) (hn : o + 2 * s ≤ n) (v : ℕ → ℤ) :
    ∑ k ∈ Ico o n, P2 o s (mv l k v) = ((n - (o + 2 * s) : ℕ) : ℤ) * P2 (o + 1) s v := by
  rw [← sum_Ico_consecutive _ (show o ≤ o + 2 * s by omega) hn, cancel l o hlo, zero_add]
  rw [sum_congr rfl (g := fun _ => P2 (o + 1) s v), sum_const, Nat.card_Ico, nsmul_eq_mul]
  intro k hk
  have := mem_Ico.mp hk
  refine P2_congr fun x hx => ?_
  unfold mv
  split_ifs <;> first | omega | (congr 1; omega)

/-- `(R l F)(v) = ∑_{k ≥ l} F(v with card l moved to position k)`: right multiplication by `t_l`. -/
def R (n l : ℕ) (F : (ℕ → ℤ) → ℤ) (v : ℕ → ℤ) : ℤ := ∑ k ∈ Ico l n, F (mv l k v)

/-- The chain of functionals. -/
def F (J r s : ℕ) (v : ℕ → ℤ) : ℤ := (∏ l ∈ Ico (J - r + s) J, v l) * P2 J s v

/-- `F` with the pairs shifted by one position. -/
def G (J r s : ℕ) (v : ℕ → ℤ) : ℤ := (∏ l ∈ Ico (J - r + s) J, v l) * P2 (J + 1) s v

lemma R_F (n J r s : ℕ) (hn : J + 2 * s ≤ n) (v : ℕ → ℤ) :
    R n J (F J r s) v = ((n - (J + 2 * s) : ℕ) : ℤ) * G J r s v := by
  rw [R, G, mul_left_comm, ← insert_sum n J J s le_rfl hn, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [F]
  congr 1
  refine prod_congr rfl fun l hl => ?_
  have := mem_Ico.mp hl
  unfold mv; split_ifs <;> first | rfl | omega

lemma mv_comm (a J k k' : ℕ) (h1 : a ≤ k) (h2 : k < J) (h3 : J ≤ k') (v : ℕ → ℤ) :
    mv J k' (mv a k v) = mv a k (mv J k' v) := by
  funext x; unfold mv; split_ifs <;> first | rfl | omega

lemma mv_split (a J k : ℕ) (h1 : a ≤ J) (h3 : J ≤ k) (v : ℕ → ℤ) :
    mv a k v = mv J k (mv a J v) := by
  funext x; unfold mv; split_ifs <;> first | rfl | omega

lemma R_split (n a J : ℕ) (h1 : a ≤ J) (hJ : J ≤ n) (H : (ℕ → ℤ) → ℤ) (v : ℕ → ℤ) :
    R n a H v = ∑ k ∈ Ico a J, H (mv a k v) + R n J H (mv a J v) := by
  rw [R, ← sum_Ico_consecutive _ h1 hJ]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mv_split a J k h1 (mem_Ico.mp hk).1]

lemma comm_G (n a J : ℕ) (h1 : a ≤ J) (hJ : J ≤ n) (H : (ℕ → ℤ) → ℤ) (v : ℕ → ℤ) :
    R n a (R n J H) v - R n J (R n a H) v
      = R n J (R n J H) (mv a J v) - ∑ k' ∈ Ico J n, R n J H (mv a J (mv J k' v)) := by
  have e1 := R_split n a J h1 hJ (R n J H) v
  have e2 : R n J (R n a H) v = ∑ k ∈ Ico a J, R n J H (mv a k v)
      + ∑ k' ∈ Ico J n, R n J H (mv a J (mv J k' v)) := by
    rw [R, sum_congr rfl fun k' _ => R_split n a J h1 hJ H (mv J k' v), sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [R]
    refine sum_congr rfl fun k' hk' => ?_
    rw [mv_comm a J k k' (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 (mem_Ico.mp hk').1]
  rw [e1, e2]; ring

lemma G_mv (a J r s : ℕ) (hr : a + r ≤ J) (hs : s < r) (y : ℕ → ℤ) :
    G J r s (mv a J y) = (∏ l ∈ Ico (J - r + (s + 1)) J, y l) * y J * P2 (J + 1) s y := by
  rw [G]
  congr 1
  · rw [← prod_Ico_succ_top (by omega), ← add_assoc, ← prod_Ico_add' y _ _ 1]
    refine prod_congr rfl fun l hl => ?_
    have := mem_Ico.mp hl
    unfold mv; split_ifs <;> first | rfl | omega
  · refine P2_congr fun x _ => ?_
    unfold mv; split_ifs <;> first | rfl | omega

/-- One step of the chain. -/
lemma comm_F (n a J r s : ℕ) (hr : a + r ≤ J) (hs : s < r) (hn : J + 2 * r ≤ n) (v : ℕ → ℤ) :
    R n a (R n J (F J r s)) v - R n J (R n a (F J r s)) v
      = ((n - (J + 2 * s) : ℕ) : ℤ) * ((n - (J + 1 + 2 * s) : ℕ) : ℤ) * F J r (s + 1) v := by
  rw [comm_G n a J (by omega) (by omega)]
  set c : ℤ := ((n - (J + 2 * s) : ℕ) : ℤ)
  set d : ℤ := ((n - (J + 1 + 2 * s) : ℕ) : ℤ) with hd
  have hRF : R n J (F J r s) = fun v => c * G J r s v :=
    funext fun v => R_F n J r s (by omega) v
  rw [hRF]
  set U := ∏ l ∈ Ico (J - r + (s + 1)) J, v l with hU
  have mv0 : mv J J v = v := by
    funext x; unfold mv; split_ifs <;> first | rfl | omega | (congr 1; omega)
  -- first term
  have A : R n J (fun v => c * G J r s v) (mv a J v)
      = c * (U * v J * (P2 (J + 1) s v + d * P2 (J + 2) s v)) := by
    rw [R, ← mul_sum]
    congr 1
    have hz : ∀ k ∈ Ico J n, G J r s (mv J k (mv a J v))
        = U * v J * P2 (J + 1) s (mv J k (mv a J v)) := by
      intro k hk
      have hk := mem_Ico.mp hk
      rw [G]
      congr 1
      rw [hU, ← prod_Ico_succ_top (by omega), ← add_assoc, ← prod_Ico_add' v _ _ 1]
      refine prod_congr rfl fun l hl => ?_
      have := mem_Ico.mp hl
      unfold mv; split_ifs <;> first | rfl | omega
    rw [sum_congr rfl hz, ← mul_sum, sum_eq_sum_Ico_succ_bot (by omega),
      insert_sum n J (J + 1) s (by omega) (by omega)]
    congr 2
    · refine P2_congr fun x _ => ?_
      unfold mv; split_ifs <;> first | rfl | omega
    · congr 1
      refine P2_congr fun x _ => ?_
      unfold mv; split_ifs <;> first | rfl | omega
  -- second term
  have B : ∑ k' ∈ Ico J n, (fun v => c * G J r s v) (mv a J (mv J k' v))
      = c * (U * (v J * P2 (J + 1) s v + v (J + 1) * (d * P2 (J + 2) s v))) := by
    simp only
    rw [← mul_sum]
    congr 1
    have hz : ∀ k ∈ Ico J n, G J r s (mv a J (mv J k v))
        = U * (mv J k v J * P2 (J + 1) s (mv J k v)) := by
      intro k hk
      rw [G_mv a J r s hr hs, mul_assoc]
      congr 1
      refine prod_congr rfl fun l hl => ?_
      have := mem_Ico.mp hl
      unfold mv; split_ifs <;> first | rfl | omega
    rw [sum_congr rfl hz, ← mul_sum, sum_eq_sum_Ico_succ_bot (by omega), mv0,
      ← insert_sum n J (J + 1) s (by omega) (by omega), mul_sum]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    have := mem_Ico.mp hk
    congr 1
    unfold mv; split_ifs <;> first | rfl | omega
  rw [A, B, F, ← hU]
  have hP : P2 J (s + 1) v = (v J - v (J + 1)) * P2 (J + 2) s v := by
    rw [P2, prod_range_succ', mul_comm]
    congr 1
    refine prod_congr rfl fun m _ => ?_
    congr 2 <;> ring
  rw [hP]; ring

open Equiv

/-- The word of a permutation, for the letters `w`. -/
def word (n : ℕ) (w : ℕ → ℤ) (σ : Perm (Fin n)) (x : ℕ) : ℤ :=
  if h : x < n then w (σ ⟨x, h⟩) else 0

lemma word_mul (n : ℕ) (w : ℕ → ℤ) (σ : Perm (Fin n)) {l k : Fin n} (h : l ≤ k) :
    word n w (σ * Fin.cycleIcc l k) = mv l k (word n w σ) := by
  have hlk : (l : ℕ) ≤ k := h
  have hk := k.2
  funext x
  by_cases hx : x < n
  · have hv := cyc_val h ⟨x, hx⟩
    have key : ∀ y (hy : y < n), ((Fin.cycleIcc l k ⟨x, hx⟩ : Fin n) : ℕ) = y →
        word n w (σ * Fin.cycleIcc l k) x = word n w σ y := by
      intro y hy e
      have : Fin.cycleIcc l k ⟨x, hx⟩ = ⟨y, hy⟩ := Fin.ext e
      rw [word, dite_eq_left hx, word, dite_eq_left hy, Perm.mul_apply, this]
    simp only at hv
    unfold mv
    split_ifs at hv ⊢ <;> exact key _ (by omega) hv
  · unfold mv
    split_ifs <;> first | omega | (rw [word, word, dite_eq_right hx, dite_eq_right hx])

/-- Linear extension to the group ring of `σ ↦ H (word σ)`. -/
noncomputable def E (n : ℕ) (w : ℕ → ℤ) (H : (ℕ → ℤ) → ℤ)
    (x : MonoidAlgebra ℤ (Perm (Fin n))) : ℤ :=
  ∑ σ, x.coeff σ * H (word n w σ)

lemma E_sub (n : ℕ) (w : ℕ → ℤ) (H : (ℕ → ℤ) → ℤ) (x y : MonoidAlgebra ℤ (Perm (Fin n))) :
    E n w H (x - y) = E n w H x - E n w H y := by
  simp [E, sub_mul, sum_sub_distrib]

lemma E_mul_of (n : ℕ) (w : ℕ → ℤ) (H : (ℕ → ℤ) → ℤ) (x : MonoidAlgebra ℤ (Perm (Fin n)))
    (g : Perm (Fin n)) :
    E n w H (x * MonoidAlgebra.of ℤ _ g) = ∑ σ, x.coeff σ * H (word n w (σ * g)) := by
  rw [E, ← Equiv.sum_comp (Equiv.mulRight g)]
  refine sum_congr rfl fun σ _ => ?_
  simp [MonoidAlgebra.of_apply]

lemma E_shuffle (n : ℕ) (w : ℕ → ℤ) (H : (ℕ → ℤ) → ℤ) (x : MonoidAlgebra ℤ (Perm (Fin n)))
    (l : Fin n) : E n w H (x * shuffle l) = E n w (R n l H) x := by
  have h1 : E n w H (x * shuffle l)
      = ∑ k ∈ Ici l, E n w H (x * MonoidAlgebra.of ℤ _ (Fin.cycleIcc l k)) := by
    rw [shuffle, mul_sum]
    simp only [E, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sum_mul]
    rw [sum_comm]
  rw [h1]
  simp only [E_mul_of]
  rw [sum_comm, E]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_sum, R]
  congr 1
  rw [show Ico (l : ℕ) n = (Ici l).map Fin.valEmbedding by
    ext x; simp only [mem_Ico, mem_map, mem_Ici, Fin.valEmbedding_apply]
    exact ⟨fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩⟩, sum_map]
  refine sum_congr rfl fun k hk => ?_
  rw [word_mul n w σ (mem_Ici.mp hk)]; rfl

lemma E_step (n : ℕ) (w : ℕ → ℤ) (i j : Fin n) (r s : ℕ) (hr : (i : ℕ) + r ≤ j) (hs : s < r)
    (hn : (j : ℕ) + 2 * r ≤ n) (x : MonoidAlgebra ℤ (Perm (Fin n))) :
    E n w (F j r s) (x * (shuffle i * shuffle j - shuffle j * shuffle i))
      = ((n - (j + 2 * s) : ℕ) : ℤ) * ((n - (j + 1 + 2 * s) : ℕ) : ℤ) * E n w (F j r (s + 1)) x := by
  rw [mul_sub, E_sub, ← mul_assoc, ← mul_assoc, E_shuffle, E_shuffle, E_shuffle, E_shuffle, E, E, E,
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_sub, comm_F n i j r s hr hs hn]; ring

lemma E_pow (n : ℕ) (w : ℕ → ℤ) (i j : Fin n) (r : ℕ) (hr : (i : ℕ) + r ≤ j)
    (hn : (j : ℕ) + 2 * r ≤ n) (m : ℕ) : ∀ s, s + m = r → ∃ c : ℤ, c ≠ 0 ∧
    E n w (F j r s) ((shuffle i * shuffle j - shuffle j * shuffle i) ^ m)
      = c * E n w (F j r r) 1 := by
  induction m with
  | zero => intro s hs; exact ⟨1, one_ne_zero, by rw [show s = r by omega]; simp⟩
  | succ m ih =>
    intro s hs
    obtain ⟨c, hc, e⟩ := ih (s + 1) (by omega)
    refine ⟨((n - (j + 2 * s) : ℕ) : ℤ) * ((n - (j + 1 + 2 * s) : ℕ) : ℤ) * c, ?_, ?_⟩
    · refine mul_ne_zero (mul_ne_zero ?_ ?_) hc <;> · rw [Nat.cast_ne_zero]; omega
    · rw [pow_succ, E_step n w i j r s hr (by omega) hn, e]; ring

theorem lower (n : ℕ) (i j : Fin n) (r : ℕ) (hr : (i : ℕ) + r ≤ j) (hn : (j : ℕ) + 2 * r ≤ n) :
    (shuffle i * shuffle j - shuffle j * shuffle i) ^ r ≠ 0 := by
  intro h0
  let w : ℕ → ℤ := fun x => if (x - j) % 2 = 0 then 1 else 0
  obtain ⟨c, hc, e⟩ := E_pow n w i j r hr hn r 0 (by omega)
  have h1 : E n w (F j r r) 1 = 1 := by
    have hF : F j r r (word n w 1) = 1 := by
      rw [F, show (j : ℕ) - r + r = j by omega, Ico_self, prod_empty, one_mul, P2]
      refine prod_eq_one fun m hm => ?_
      have := mem_range.mp hm
      rw [word, dite_eq_left (by omega), word, dite_eq_left (by omega)]
      simp only [Perm.one_apply, w]
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
    rw [E, sum_eq_single 1]
    · rw [hF]; simp [MonoidAlgebra.one_def]
    · intro σ _ hσ; simp [MonoidAlgebra.one_def, Ne.symm hσ]
    · simp
  rw [h0, h1] at e
  simp [E] at e
  exact hc e.symm

end Lower

theorem solution : Statement := by
  intro n i j hij
  have hij' : (i : ℕ) < j := hij
  have hj := j.2
  have hceil : ⌈((n : ℚ) - (((j : ℕ) + 1 : ℕ) : ℚ)) / 2⌉₊ = (n - j) / 2 := by
    rw [show (n : ℚ) - (((j : ℕ) + 1 : ℕ) : ℚ) = ((n - (j + 1) : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega)]]
    have hd := Nat.div_add_mod (n - j) 2
    apply le_antisymm
    · rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : n - (j + 1) ≤ (n - j) / 2 * 2)
    · by_contra hlt
      have h2 := Nat.le_ceil (((n - ((j : ℕ) + 1) : ℕ) : ℚ) / 2)
      rw [div_le_iff₀ (by norm_num)] at h2
      have h3 : n - ((j : ℕ) + 1) ≤ ⌈((n - ((j : ℕ) + 1) : ℕ) : ℚ) / 2⌉₊ * 2 := by exact_mod_cast h2
      omega
  rw [hceil]
  have hc := core n (by omega)
  have ei : tt n i = shuffle i := by rw [tt, dite_eq_left i.2]
  have ej : tt n j = shuffle j := by rw [tt, dite_eq_left j.2]
  constructor
  · rw [Set.mem_ofPred_eq]
    rcases min_choice ((j : ℕ) + 1 - ((i : ℕ) + 1) + 1) ((n - j) / 2 + 1) with h | h
    · have := hc.pow_first (i := i) (j := j) (by omega) (by omega)
      rw [ei, ej] at this
      rw [h, show (j : ℕ) + 1 - (i + 1) = j - i by omega, this]
    · have := hc.pow_second (i := i) (j := j) (m := (n - j) / 2) (by omega) (by omega) (by omega)
      rw [ei, ej] at this
      rw [h, this]
  · intro m hm
    by_contra hlt
    rw [not_le] at hlt
    have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
    exact lower n i j m (by omega) (by omega) hm

end Swarm
