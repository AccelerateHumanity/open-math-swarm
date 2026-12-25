import Mathlib

namespace Swarm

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

end Swarm
