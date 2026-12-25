import Mathlib

namespace Swarm

universe u v

/-- The number of inversions of a permutation `w` of `{0, ..., n-1}`: the pairs `x < y` with
`w y < w x`. This is the Coxeter length of `w` with respect to the simple transpositions. -/
def inversions {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- `H` is the type-A Hecke algebra `H_q(S_n)` over `k` with standard basis `(T_w)_{w ∈ S_n}`:
the `T_w` form a `k`-basis of the associative unital `k`-algebra `H`, with `T_u T_v = T_{uv}`
whenever the lengths of `u` and `v` add up to the length of `uv`, and with
`(T_s - q)(T_s + 1) = 0` for each simple transposition `s = (a, a+1)`. (These rules determine the
multiplication completely. That such an algebra exists for all `k`, `q`, `n` is the theorem
`exists_isHeckeBasis` below.) Permutations are multiplied as functions, `(uv)(x) = u(v(x))`. -/
structure IsHeckeBasis {k : Type u} [CommRing k] (q : k) {n : ℕ} {H : Type v} [Ring H]
    [Algebra k H] (T : Module.Basis (Equiv.Perm (Fin n)) k H) : Prop where
  mul_of_length : ∀ u v : Equiv.Perm (Fin n),
    inversions (u * v) = inversions u + inversions v → T u * T v = T (u * v)
  quadratic : ∀ a b : Fin n, (b : ℕ) = a + 1 →
    (T (Equiv.swap a b) - algebraMap k H q) * (T (Equiv.swap a b) + 1) = 0

/-- The `q`-deformed somewhere-to-below shuffle
`t_l = T_{cyc_l} + T_{cyc_{l,l+1}} + ... + T_{cyc_{l,l+1,...,n}}`. Here `Fin.cycleIcc l w` is
Mathlib's cycle `l ↦ l+1 ↦ ... ↦ w ↦ l` (the identity for `w = l`). Indices start at `0`, so the
paper's `t_l` is `shuffle T (l-1)`. -/
noncomputable def shuffle {k : Type u} [CommRing k] {n : ℕ} {H : Type v} [Ring H] [Algebra k H]
    (T : Module.Basis (Equiv.Perm (Fin n)) k H) (l : Fin n) : H :=
  ∑ w ∈ Finset.Ici l, T (Fin.cycleIcc l w)

/-- **Conjecture 10.7** of D. Grinberg, "Commutator nilpotency for somewhere-to-below shuffles",
arXiv:2309.05340: Corollaries 9.11 and 8.18 hold in the Hecke algebra `H = H_q(S_n)` over any
commutative ring `k` and for any `q ∈ k`, that is,
`[t_i, t_j]^(j-i+1) = 0` for all `1 ≤ i ≤ j ≤ n`, and
`[t_i, t_j]^(⌈(n-j)/2⌉+1) = 0` for all `i, j ∈ {1, ..., n}`.
Indices in `Fin n` start at `0`, so the paper's `j` is `(j : ℕ) + 1`; `⁅a, b⁆ = a * b - b * a`. -/
def Statement : Prop :=
  ∀ (k : Type u) [CommRing k] (q : k) (n : ℕ) (H : Type v) [Ring H] [Algebra k H]
    (T : Module.Basis (Equiv.Perm (Fin n)) k H), IsHeckeBasis q T →
    (∀ i j : Fin n, i ≤ j → ⁅shuffle T i, shuffle T j⁆ ^ ((j : ℕ) - (i : ℕ) + 1) = 0) ∧
    (∀ i j : Fin n,
      ⁅shuffle T i, shuffle T j⁆ ^ (⌈((n : ℚ) - ((j : ℕ) + 1)) / 2⌉₊ + 1) = 0)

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


/-! ### The Hecke algebra -/

open Equiv

lemma swap_lt_iff {n : ℕ} {a b : Fin n} (hab : (b : ℕ) = a + 1) (x y : Fin n) :
    swap a b x < swap a b y ↔ (x < y ∧ ¬ (x = a ∧ y = b)) ∨ (x = b ∧ y = a) := by
  simp only [swap_apply_def, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> omega

lemma inversions_mul_swap {n : ℕ} (w : Perm (Fin n)) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    (hw : w a < w b) : inversions (w * swap a b) = inversions w + 1 := by
  classical
  unfold inversions
  have hne : ((b, a) : Fin n × Fin n) ∉
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) := by
    simp only [Finset.mem_filter, Fin.lt_def]; omega
  have ss : ∀ z, swap a b (swap a b z) = z := fun z => by simp
  rw [← Finset.card_insert_of_notMem hne]
  refine Finset.card_bij' (fun p _ => (swap a b p.1, swap a b p.2))
    (fun p _ => (swap a b p.1, swap a b p.2)) ?_ ?_ (by simp) (by simp)
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Perm.mul_apply, Prod.mk.injEq] at hp ⊢
    obtain ⟨h1, h2⟩ := hp
    by_cases h : x = a ∧ y = b
    · left; obtain ⟨rfl, rfl⟩ := h; simp
    · right; exact ⟨(swap_lt_iff hab x y).2 (Or.inl ⟨h1, h⟩), h2⟩
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_insert, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Perm.mul_apply, Prod.mk.injEq, ss] at hp ⊢
    rcases hp with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · simp only [swap_apply_left, swap_apply_right]
      exact ⟨by rw [Fin.lt_def]; omega, hw⟩
    · refine ⟨(swap_lt_iff hab x y).2 (Or.inl ⟨h1, ?_⟩), h2⟩
      rintro ⟨rfl, rfl⟩; exact absurd h2 (not_lt.2 hw.le)

lemma inversions_inv {n : ℕ} (w : Perm (Fin n)) : inversions w⁻¹ = inversions w := by
  unfold inversions
  refine Finset.card_bij' (fun p _ => (w⁻¹ p.2, w⁻¹ p.1)) (fun p _ => (w p.2, w p.1))
    ?_ ?_ (by simp) (by simp)
  · rintro ⟨x, y⟩ hp; simpa [and_comm] using hp
  · rintro ⟨x, y⟩ hp; simpa [and_comm] using hp

lemma inversions_swap_mul {n : ℕ} (w : Perm (Fin n)) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    (hw : w⁻¹ a < w⁻¹ b) : inversions (swap a b * w) = inversions w + 1 := by
  rw [← inversions_inv, mul_inv_rev, swap_inv, inversions_mul_swap _ hab hw, inversions_inv]

lemma inversions_one {n : ℕ} : inversions (1 : Perm (Fin n)) = 0 := by
  unfold inversions
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ _ ⟨h1, h2⟩
  exact absurd h1 (not_lt.2 (le_of_lt h2))

lemma inversions_swap {n : ℕ} {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    inversions (swap a b) = 1 := by
  have := inversions_mul_swap (1 : Perm (Fin n)) hab (by rw [Perm.one_apply, Perm.one_apply, Fin.lt_def]; omega)
  rwa [one_mul, inversions_one] at this

lemma cycleIcc_succ {n : ℕ} {a b w : Fin n} (hab : (b : ℕ) = a + 1) (hw : a < w) :
    Fin.cycleIcc a w = swap a b * Fin.cycleIcc b w := by
  have hn : NeZero n := ⟨by have := a.2; omega⟩
  have hbw : b ≤ w := by rw [Fin.le_def]; rw [Fin.lt_def] at hw; omega
  have hv : ∀ (c x : Fin n), c ≤ x → x < w → ((Fin.cycleIcc c w x : Fin n) : ℕ) = x + 1 := by
    intro c x h1 h2
    rw [Fin.cycleIcc_of_ge_of_lt h1 h2, Fin.val_add_one_of_lt' (by rw [Fin.lt_def] at h2; omega)]
  ext x
  rw [Perm.mul_apply]
  rcases lt_trichotomy x w with hx | rfl | hx
  · rcases lt_trichotomy x a with hxa | rfl | hxa
    · rw [Fin.cycleIcc_of_lt hxa, Fin.cycleIcc_of_lt (by rw [Fin.lt_def] at *; omega),
        swap_apply_of_ne_of_ne hxa.ne (by rw [Fin.lt_def] at hxa; rw [Ne, Fin.ext_iff]; omega)]
    · rw [hv _ _ le_rfl hx, Fin.cycleIcc_of_lt (by rw [Fin.lt_def]; omega), swap_apply_left, hab]
    · have hbx : b ≤ x := by rw [Fin.lt_def] at hxa; rw [Fin.le_def]; omega
      have h1 := hv _ _ hbx hx
      rw [hv _ _ hxa.le hx, swap_apply_of_ne_of_ne, h1]
      · rw [Ne, Fin.ext_iff, h1]; rw [Fin.lt_def] at hxa; omega
      · rw [Ne, Fin.ext_iff, h1]; rw [Fin.lt_def] at hxa; omega
  · rw [Fin.cycleIcc_of_last hw.le, Fin.cycleIcc_of_last hbw, swap_apply_right]
  · rw [Fin.cycleIcc_of_gt hx, Fin.cycleIcc_of_gt hx,
      swap_apply_of_ne_of_ne (hw.trans hx).ne' (hbw.trans_lt hx).ne']

section assemble

variable {k : Type*} [CommRing k] {q : k} {n : ℕ} {H : Type*} [Ring H] [Algebra k H]
  {T : Module.Basis (Perm (Fin n)) k H}

lemma IsHeckeBasis.map_one (h : IsHeckeBasis q T) : T 1 = 1 := by
  have key : LinearMap.mulLeft k (T 1) = LinearMap.id := by
    refine T.ext fun w => ?_
    rw [LinearMap.mulLeft_apply, LinearMap.id_apply,
      h.mul_of_length 1 w (by rw [one_mul, inversions_one, zero_add]), one_mul]
  simpa using LinearMap.congr_fun key 1

lemma IsHeckeBasis.swap_mul (h : IsHeckeBasis q T) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    {w : Perm (Fin n)} (hw : w⁻¹ a < w⁻¹ b) : T (swap a b) * T w = T (swap a b * w) :=
  h.mul_of_length _ _ (by rw [inversions_swap_mul w hab hw, inversions_swap hab, add_comm])

lemma shuffle_step (h : IsHeckeBasis q T) {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    shuffle T a = 1 + T (swap a b) * shuffle T b := by
  have hn : NeZero n := ⟨by have := a.2; omega⟩
  have e : Finset.Ici a = insert a (Finset.Ici b) := by
    ext x; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
  unfold shuffle
  rw [e, Finset.sum_insert (by simp only [Finset.mem_Ici, Fin.le_def]; omega), Fin.cycleIcc_eq,
    h.map_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.mem_Ici] at hw
  have ha : a < b := by rw [Fin.lt_def]; omega
  rw [h.swap_mul hab, ← cycleIcc_succ hab (ha.trans_le hw)]
  have e1 : (Fin.cycleIcc b w)⁻¹ a = a := by
    rw [Perm.inv_eq_iff_eq, Fin.cycleIcc_of_lt ha]
  have e2 : (Fin.cycleIcc b w)⁻¹ b = w := by
    rw [Perm.inv_eq_iff_eq, Fin.cycleIcc_of_last hw]
  rw [e1, e2]; exact ha.trans_le hw

lemma shuffle_last (h : IsHeckeBasis q T) {a : Fin n} (ha : (a : ℕ) + 1 = n) :
    shuffle T a = 1 := by
  have hn : NeZero n := ⟨by omega⟩
  have e : Finset.Ici a = {a} := by
    ext x; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [shuffle, e, Finset.sum_singleton, Fin.cycleIcc_eq, h.map_one]

/-- The generators indexed by natural numbers. -/
noncomputable def gen (T : Module.Basis (Perm (Fin n)) k H) (i : ℕ) : H :=
  if h : i + 1 < n then T (swap ⟨i, by omega⟩ ⟨i+1, h⟩) else 0

/-- The shuffles indexed by natural numbers. -/
noncomputable def shuf (T : Module.Basis (Perm (Fin n)) k H) (i : ℕ) : H :=
  if h : i < n then shuffle T ⟨i, h⟩ else 0

lemma swap_braid {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swap a b * swap b c * swap a b = swap b c * swap a b * swap b c := by
  ext x
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp_all

lemma core (h : IsHeckeBasis q T) (hn : 0 < n) :
    Core (n-1) (algebraMap k H q) (gen T) (shuf T) where
  central a := Algebra.commutes q a
  quad i hi := by
    have := h.quadratic ⟨i, by omega⟩ ⟨i+1, by omega⟩ rfl
    simp only [gen, dite_eq_left (show i + 1 < n by omega)]
    set x := T (swap (⟨i, by omega⟩ : Fin n) ⟨i+1, by omega⟩)
    rw [← sub_eq_zero, ← this]; noncomm_ring
  braid i hi := by
    have h1 : i + 1 < n := by omega
    have h2 : i + 1 + 1 < n := by omega
    simp only [gen, h1, h2, dite_true]
    set a : Fin n := ⟨i, by omega⟩
    set b : Fin n := ⟨i+1, by omega⟩
    set c : Fin n := ⟨i+1+1, by omega⟩
    have hab : (b : ℕ) = a + 1 := rfl
    have hbc : (c : ℕ) = b + 1 := rfl
    have nab : a ≠ b := by rw [Ne, Fin.ext_iff]; omega
    have nac : a ≠ c := by rw [Ne, Fin.ext_iff]; omega
    have nbc : b ≠ c := by rw [Ne, Fin.ext_iff]; omega
    have lab : a < b := by rw [Fin.lt_def]; omega
    have lbc : b < c := by rw [Fin.lt_def]; omega
    rw [mul_assoc, mul_assoc, h.swap_mul hbc (w := swap a b), h.swap_mul hab (w := swap b c),
      h.swap_mul hab, h.swap_mul hbc, ← mul_assoc, ← mul_assoc, swap_braid nab nac nbc]
    · simp [mul_inv_rev, swap_apply_of_ne_of_ne nab nac, swap_apply_of_ne_of_ne nac.symm nbc.symm, lab]
    · simp [mul_inv_rev, swap_apply_of_ne_of_ne nab nac, swap_apply_of_ne_of_ne nac.symm nbc.symm, lbc]
    · simp [swap_apply_of_ne_of_ne nab nac, lab.trans lbc]
    · simp [swap_apply_of_ne_of_ne nac.symm nbc.symm, lab.trans lbc]
  comm i j hij hj := by
    have h1 : i + 1 < n := by omega
    have h2 : j + 1 < n := by omega
    simp only [gen, h1, h2, dite_true]
    set a : Fin n := ⟨i, by omega⟩ with ha
    set b : Fin n := ⟨i+1, by omega⟩ with hb
    set c : Fin n := ⟨j, by omega⟩ with hc
    set d : Fin n := ⟨j+1, by omega⟩ with hd
    have nac : a ≠ c := by simp only [ha, hc, Ne, Fin.ext_iff]; omega
    have nad : a ≠ d := by simp only [ha, hd, Ne, Fin.ext_iff]; omega
    have nbc : b ≠ c := by simp only [hb, hc, Ne, Fin.ext_iff]; omega
    have nbd : b ≠ d := by simp only [hb, hd, Ne, Fin.ext_iff]; omega
    have lab : a < b := by rw [Fin.lt_def]; simp only [ha, hb]; omega
    have lcd : c < d := by rw [Fin.lt_def]; simp only [hc, hd]; omega
    rw [h.swap_mul rfl, h.swap_mul rfl]
    · congr 1
      ext x
      simp only [Perm.mul_apply, swap_apply_def]
      split_ifs <;> simp_all
    · rwa [swap_inv, swap_apply_of_ne_of_ne nac.symm nbc.symm,
        swap_apply_of_ne_of_ne nad.symm nbd.symm]
    · rwa [swap_inv, swap_apply_of_ne_of_ne nac nad, swap_apply_of_ne_of_ne nbc nbd]
  last := by
    rw [shuf, dite_eq_left (by omega), shuffle_last h (by simp only; omega)]
  step i hi := by
    have h1 : i + 1 < n := by omega
    have h2 : i < n := by omega
    simp only [gen, shuf, h1, h2, dite_true]
    exact shuffle_step h rfl

end assemble

/-! ### Existence of the Hecke algebra

The hypotheses of `Statement` are satisfiable for every `k`, `q`, `n`: we construct `H_q(S_n)` as the
algebra generated by the usual left multiplication operators on the free module on `S_n`. -/

section existence

variable {k : Type u} [CommRing k] {n : ℕ}

lemma inversions_swap_mul' {n : ℕ} (w : Perm (Fin n)) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    (hw : w⁻¹ b < w⁻¹ a) : inversions w = inversions (swap a b * w) + 1 := by
  have := inversions_swap_mul (swap a b * w) hab (by simpa [mul_inv_rev] using hw)
  rwa [← mul_assoc, swap_mul_self, one_mul] at this

lemma inversions_mul_swap' {n : ℕ} (w : Perm (Fin n)) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    (hw : w b < w a) : inversions w = inversions (w * swap a b) + 1 := by
  have := inversions_mul_swap (w * swap a b) hab (by simpa using hw)
  rwa [mul_assoc, swap_mul_self, mul_one] at this

lemma exists_descent {n : ℕ} {w : Perm (Fin n)} (hw : w ≠ 1) :
    ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ w b < w a := by
  by_contra hc
  push Not at hc
  apply hw
  have mono : StrictMono w := by
    rcases n with _ | n
    · intro a; exact a.elim0
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      refine lt_of_le_of_ne (hc i.castSucc i.succ (by simp)) fun e => ?_
      have := w.injective e
      simp [Fin.ext_iff] at this
  have e := Subsingleton.elim (mono.orderIsoOfSurjective _ w.surjective) (OrderIso.refl _)
  ext x
  have := congrArg (fun f : Fin n ≃o Fin n => f x) e
  simpa using congrArg Fin.val this

/-- Left multiplication by `T_{(a b)}` on the free module on `S_n`. -/
noncomputable def Lop (q : k) (a b : Fin n) : (Perm (Fin n) →₀ k) →ₗ[k] (Perm (Fin n) →₀ k) :=
  Finsupp.basisSingleOne.constr k fun w =>
    if w⁻¹ a < w⁻¹ b then Finsupp.single (swap a b * w) 1
    else (q - 1) • Finsupp.single w 1 + q • Finsupp.single (swap a b * w) 1

/-- Right multiplication by `T_{(a b)}` on the free module on `S_n`. -/
noncomputable def Rop (q : k) (a b : Fin n) : (Perm (Fin n) →₀ k) →ₗ[k] (Perm (Fin n) →₀ k) :=
  Finsupp.basisSingleOne.constr k fun w =>
    if w a < w b then Finsupp.single (w * swap a b) 1
    else (q - 1) • Finsupp.single w 1 + q • Finsupp.single (w * swap a b) 1

lemma Lop_single (q : k) (a b : Fin n) (w : Perm (Fin n)) :
    Lop q a b (Finsupp.single w 1) = if w⁻¹ a < w⁻¹ b then Finsupp.single (swap a b * w) 1
    else (q - 1) • Finsupp.single w 1 + q • Finsupp.single (swap a b * w) 1 := by
  have := Finsupp.basisSingleOne.constr_basis (R := k) k (fun w : Perm (Fin n) =>
    if w⁻¹ a < w⁻¹ b then Finsupp.single (swap a b * w) (1 : k)
    else (q - 1) • Finsupp.single w 1 + q • Finsupp.single (swap a b * w) 1) w
  simpa only [Lop, Finsupp.coe_basisSingleOne] using this

lemma Rop_single (q : k) (a b : Fin n) (w : Perm (Fin n)) :
    Rop q a b (Finsupp.single w 1) = if w a < w b then Finsupp.single (w * swap a b) 1
    else (q - 1) • Finsupp.single w 1 + q • Finsupp.single (w * swap a b) 1 := by
  have := Finsupp.basisSingleOne.constr_basis (R := k) k (fun w : Perm (Fin n) =>
    if w a < w b then Finsupp.single (w * swap a b) (1 : k)
    else (q - 1) • Finsupp.single w 1 + q • Finsupp.single (w * swap a b) 1) w
  simpa only [Rop, Finsupp.coe_basisSingleOne] using this

lemma Lop_quad (q : k) {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    (Lop q a b - algebraMap k (Module.End k (Perm (Fin n) →₀ k)) q) * (Lop q a b + 1) = 0 := by
  refine Finsupp.basisSingleOne.ext fun w => ?_
  have ne : w⁻¹ a ≠ w⁻¹ b := by
    intro e; have := (w⁻¹).injective e; rw [Fin.ext_iff] at this; omega
  have e2 : swap a b * (swap a b * w) = w := by rw [← mul_assoc, swap_mul_self, one_mul]
  simp only [Finsupp.coe_basisSingleOne, mul_apply_eq_comp, LinearMap.sub_apply,
    LinearMap.add_apply, one_apply_eq_self, Module.algebraMap_end_apply, LinearMap.zero_apply,
    map_add, Lop_single]
  rcases lt_or_gt_of_ne ne with h | h
  · rw [ite_eq_left h, Lop_single, ite_eq_right (by simpa [mul_inv_rev] using h.le), e2]
    module
  · rw [ite_eq_right h.asymm, map_add, map_smul, map_smul, Lop_single, Lop_single,
      ite_eq_right h.asymm, ite_eq_left (by simpa [mul_inv_rev] using h), e2]
    module

lemma quad_expand {R : Type*} [Ring R] (x c : R) :
    (x - c) * (x + 1) = x * x + x - (c * x + c) := by noncomm_ring

lemma LR_comm (q : k) {a b c d : Fin n} (hab : (b : ℕ) = a + 1) (hcd : (d : ℕ) = c + 1) :
    Commute (Lop q a b) (Rop q c d) := by
  refine Finsupp.basisSingleOne.ext fun w => ?_
  have hL : ∀ v : Perm (Fin n), (v * swap c d)⁻¹ a < (v * swap c d)⁻¹ b ↔
      (v⁻¹ a < v⁻¹ b ∧ ¬ (v⁻¹ a = c ∧ v⁻¹ b = d)) ∨ (v⁻¹ a = d ∧ v⁻¹ b = c) := fun v => by
    rw [mul_inv_rev, swap_inv, Perm.mul_apply, Perm.mul_apply, swap_lt_iff hcd]
  have hR : (swap a b * w) c < (swap a b * w) d ↔
      (w c < w d ∧ ¬ (w c = a ∧ w d = b)) ∨ (w c = b ∧ w d = a) := by
    rw [Perm.mul_apply, Perm.mul_apply, swap_lt_iff hab]
  have as : swap a b * (w * swap c d) = swap a b * w * swap c d := (mul_assoc _ _ _).symm
  simp only [Finsupp.coe_basisSingleOne, mul_apply_eq_comp, Lop_single, Rop_single]
  have hlab : a < b := by rw [Fin.lt_def]; omega
  have hlcd : c < d := by rw [Fin.lt_def]; omega
  by_cases h1 : w c = a ∧ w d = b
  · obtain ⟨h1, h2⟩ := h1
    have i1 : w⁻¹ a = c := by rw [Perm.inv_eq_iff_eq, h1]
    have i2 : w⁻¹ b = d := by rw [Perm.inv_eq_iff_eq, h2]
    have sw : swap a b * w = w * swap c d := by
      rw [← h1, ← h2, Equiv.mul_swap_eq_swap_mul]
    have p1 : w⁻¹ a < w⁻¹ b := by rw [i1, i2]; exact hlcd
    have p2 : w c < w d := by rw [h1, h2]; exact hlab
    have p3 : ¬ (w * swap c d)⁻¹ a < (w * swap c d)⁻¹ b := by
      rw [hL, i1, i2]; simp [hlcd.ne]
    have p4 : ¬ (w * swap c d) c < (w * swap c d) d := by
      rw [← sw, hR, h1, h2]; simp [hlab.ne]
    simp only [p1, p2, p3, p4, ite_true, ite_false, sw, Lop_single, Rop_single, as]
  by_cases h2 : w c = b ∧ w d = a
  · obtain ⟨h1, h2⟩ := h2
    have i1 : w⁻¹ b = c := by rw [Perm.inv_eq_iff_eq, h1]
    have i2 : w⁻¹ a = d := by rw [Perm.inv_eq_iff_eq, h2]
    have sw : swap a b * w = w * swap c d := by
      rw [swap_comm a b, ← h1, ← h2, Equiv.mul_swap_eq_swap_mul]
    have p1 : ¬ w⁻¹ a < w⁻¹ b := by rw [i1, i2]; exact hlcd.asymm
    have p2 : ¬ w c < w d := by rw [h1, h2]; exact hlab.asymm
    have p3 : (w * swap c d)⁻¹ a < (w * swap c d)⁻¹ b := (hL w).2 (Or.inr ⟨i2, i1⟩)
    have p4 : (w * swap c d) c < (w * swap c d) d := by
      rw [← sw]; exact hR.2 (Or.inr ⟨h1, h2⟩)
    simp only [p1, p2, p3, p4, ite_true, ite_false, sw, Lop_single, Rop_single, as, map_add, map_smul]
  have hR' : (swap a b * w) c < (swap a b * w) d ↔ w c < w d := by
    rw [hR]; simp only [h1, h2, not_false_iff, and_true, or_false]
  have hL' : (w * swap c d)⁻¹ a < (w * swap c d)⁻¹ b ↔ w⁻¹ a < w⁻¹ b := by
    rw [hL]
    have e1 : (w⁻¹ a = c ∧ w⁻¹ b = d) ↔ (w c = a ∧ w d = b) := by
      rw [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]
      exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    have e2 : (w⁻¹ a = d ∧ w⁻¹ b = c) ↔ (w c = b ∧ w d = a) := by
      rw [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]
      exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
    rw [e1, e2]; simp only [h1, h2, not_false_iff, and_true, or_false]
  clear hL hR h1 h2
  by_cases p1 : w⁻¹ a < w⁻¹ b <;> by_cases p2 : w c < w d
  · rw [ite_eq_left p2, ite_eq_left p1, Lop_single, Rop_single, ite_eq_left (hL'.2 p1),
      ite_eq_left (hR'.2 p2), as]
  · rw [ite_eq_right p2, ite_eq_left p1, map_add, map_smul, map_smul, Lop_single, Lop_single,
      Rop_single, ite_eq_left (hL'.2 p1), ite_eq_left p1, ite_eq_right (mt hR'.1 p2), as]
  · rw [ite_eq_left p2, ite_eq_right p1, map_add, map_smul, map_smul, Lop_single, Rop_single,
      Rop_single, ite_eq_right (mt hL'.1 p1), ite_eq_left p2, ite_eq_left (hR'.2 p2), as]
  · rw [ite_eq_right p2, ite_eq_right p1, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      Lop_single, Lop_single, Rop_single, Rop_single, ite_eq_right (mt hL'.1 p1), ite_eq_right p1,
      ite_eq_right p2, ite_eq_right (mt hR'.1 p2), as]
    module

/-- The algebra generated by the left multiplication operators. -/
noncomputable def heckeAlg (k : Type u) [CommRing k] (q : k) (n : ℕ) :
    Subalgebra k (Module.End k (Perm (Fin n) →₀ k)) :=
  Algebra.adjoin k {f | ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ f = Lop q a b}

noncomputable instance (q : k) : Ring (heckeAlg k q n) := Algebra.semiringToRing k

/-- Evaluation at the identity permutation. -/
noncomputable def ev (k : Type u) [CommRing k] (q : k) (n : ℕ) :
    heckeAlg k q n →ₗ[k] (Perm (Fin n) →₀ k) :=
  (LinearMap.applyₗ (Finsupp.single (1 : Perm (Fin n)) (1 : k))).comp (heckeAlg k q n).val.toLinearMap

lemma ev_apply (q : k) (x : heckeAlg k q n) :
    ev k q n x = (x : Module.End k (Perm (Fin n) →₀ k)) (Finsupp.single 1 1) := rfl

lemma ev_injective (q : k) : Function.Injective (ev k q n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [ev_apply] at hx
  have comm : ∀ c d : Fin n, (d : ℕ) = c + 1 →
      Commute (x : Module.End k (Perm (Fin n) →₀ k)) (Rop q c d) := by
    intro c d hcd
    have hle : heckeAlg k q n ≤ Subalgebra.centralizer k {Rop q c d} := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, b, hab, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact (LR_comm q hab hcd).symm
    exact ((Subalgebra.mem_centralizer_iff k).1 (hle x.2) _ rfl).symm
  have key : ∀ m, ∀ w : Perm (Fin n), inversions w = m →
      (x : Module.End k (Perm (Fin n) →₀ k)) (Finsupp.single w 1) = 0 := by
    intro m
    induction m with
    | zero =>
      intro w hw
      by_cases h1 : w = 1
      · rw [h1, hx]
      · obtain ⟨a, b, hab, hd⟩ := exists_descent h1
        have := inversions_mul_swap' w hab hd
        omega
    | succ m ih =>
      intro w hw
      have h1 : w ≠ 1 := by rintro rfl; rw [inversions_one] at hw; omega
      obtain ⟨a, b, hab, hd⟩ := exists_descent h1
      have h2 := inversions_mul_swap' w hab hd
      have h3 := ih (w * swap a b) (by omega)
      have h4 : Rop q a b (Finsupp.single (w * swap a b) 1) = Finsupp.single w 1 := by
        rw [Rop_single, ite_eq_left (by simpa using hd), mul_assoc, swap_mul_self, mul_one]
      rw [← h4, ← mul_apply_eq_comp, (comm a b hab).eq, mul_apply_eq_comp, h3, map_zero]
  apply Subtype.ext
  refine Finsupp.basisSingleOne.ext fun w => ?_
  rw [Finsupp.coe_basisSingleOne]
  exact (key _ w rfl).trans (LinearMap.zero_apply _).symm

/-- The operator `T_{(a b)}` as an element of the algebra. -/
noncomputable def Lel (q : k) {a b : Fin n} (hab : (b : ℕ) = a + 1) : heckeAlg k q n :=
  ⟨Lop q a b, Algebra.subset_adjoin ⟨a, b, hab, rfl⟩⟩

lemma ev_Lel_mul (q : k) {a b : Fin n} (hab : (b : ℕ) = a + 1) (x : heckeAlg k q n) :
    ev k q n (Lel q hab * x) = Lop q a b (ev k q n x) := rfl

lemma exists_left_descent {w : Perm (Fin n)} (hw : w ≠ 1) :
    ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ w⁻¹ b < w⁻¹ a :=
  exists_descent (w := w⁻¹) (by simpa using hw)

lemma ev_surjective (q : k) : Function.Surjective (ev k q n) := by
  have key : ∀ m, ∀ w : Perm (Fin n), inversions w = m →
      Finsupp.single w (1 : k) ∈ LinearMap.range (ev k q n) := by
    intro m
    induction m with
    | zero =>
      intro w hw
      by_cases h1 : w = 1
      · exact ⟨1, by rw [h1, ev_apply]; rfl⟩
      · obtain ⟨a, b, hab, hd⟩ := exists_descent h1
        have := inversions_mul_swap' w hab hd
        omega
    | succ m ih =>
      intro w hw
      have h1 : w ≠ 1 := by rintro rfl; rw [inversions_one] at hw; omega
      obtain ⟨a, b, hab, hd⟩ := exists_left_descent h1
      have h2 := inversions_swap_mul' w hab hd
      obtain ⟨x, hx⟩ := ih (swap a b * w) (by omega)
      refine ⟨Lel q hab * x, ?_⟩
      rw [ev_Lel_mul, hx, Lop_single, ite_eq_left (by simpa [mul_inv_rev] using hd), ← mul_assoc,
        swap_mul_self, one_mul]
  rw [← LinearMap.range_eq_top, eq_top_iff, ← Finsupp.basisSingleOne.span_eq, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  rw [Finsupp.coe_basisSingleOne]
  exact key _ w rfl

/-- The standard basis `T_w` of the constructed algebra. -/
noncomputable def stdBasis (k : Type u) [CommRing k] (q : k) (n : ℕ) :
    Module.Basis (Perm (Fin n)) k (heckeAlg k q n) :=
  Finsupp.basisSingleOne.map (LinearEquiv.ofBijective (ev k q n)
    ⟨ev_injective q, ev_surjective q⟩).symm

lemma ev_stdBasis (q : k) (w : Perm (Fin n)) :
    ev k q n (stdBasis k q n w) = Finsupp.single w 1 := by
  have := (LinearEquiv.ofBijective (ev k q n)
    ⟨ev_injective q, ev_surjective q⟩).apply_symm_apply (Finsupp.single w 1)
  rw [stdBasis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  exact this

lemma stdBasis_swap (q : k) {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    stdBasis k q n (swap a b) = Lel q hab := by
  apply ev_injective q
  rw [ev_stdBasis, ← mul_one (Lel q hab), ev_Lel_mul]
  have : ev k q n 1 = Finsupp.single 1 1 := rfl
  rw [this, Lop_single, ite_eq_left (by simp only [inv_one, Perm.one_apply, Fin.lt_def]; omega),
    mul_one]

lemma stdBasis_swap_mul (q : k) {a b : Fin n} (hab : (b : ℕ) = a + 1) {w : Perm (Fin n)}
    (hw : w⁻¹ a < w⁻¹ b) :
    stdBasis k q n (swap a b) * stdBasis k q n w = stdBasis k q n (swap a b * w) := by
  apply ev_injective q
  rw [stdBasis_swap q hab, ev_Lel_mul, ev_stdBasis, ev_stdBasis, Lop_single, ite_eq_left hw]

lemma inversions_swap_mul_le {w : Perm (Fin n)} {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    inversions (swap a b * w) ≤ inversions w + 1 := by
  rcases lt_trichotomy (w⁻¹ a) (w⁻¹ b) with h | h | h
  · exact (inversions_swap_mul w hab h).le
  · have := (w⁻¹).injective h
    rw [Fin.ext_iff] at this; omega
  · have := inversions_swap_mul' w hab h; omega

lemma inversions_mul_le (m : ℕ) : ∀ u v : Perm (Fin n), inversions u = m →
    inversions (u * v) ≤ inversions u + inversions v := by
  induction m with
  | zero =>
    intro u v hu
    by_cases h1 : u = 1
    · simp [h1]
    · obtain ⟨a, b, hab, hd⟩ := exists_descent h1
      have := inversions_mul_swap' u hab hd
      omega
  | succ m ih =>
    intro u v hu
    have h1 : u ≠ 1 := by rintro rfl; rw [inversions_one] at hu; omega
    obtain ⟨a, b, hab, hd⟩ := exists_left_descent h1
    have h2 := inversions_swap_mul' u hab hd
    have h3 := ih (swap a b * u) v (by omega)
    have h4 := inversions_swap_mul_le (w := swap a b * u * v) hab
    rw [show swap a b * (swap a b * u * v) = u * v by
      rw [← mul_assoc, ← mul_assoc, swap_mul_self, one_mul]] at h4
    omega

lemma stdBasis_mul (q : k) (m : ℕ) : ∀ u v : Perm (Fin n), inversions u = m →
    inversions (u * v) = inversions u + inversions v →
    stdBasis k q n u * stdBasis k q n v = stdBasis k q n (u * v) := by
  induction m with
  | zero =>
    intro u v hu _
    by_cases h1 : u = 1
    · have : stdBasis k q n 1 = 1 := by apply ev_injective q; rw [ev_stdBasis]; rfl
      rw [h1, this, one_mul, one_mul]
    · obtain ⟨a, b, hab, hd⟩ := exists_descent h1
      have := inversions_mul_swap' u hab hd
      omega
  | succ m ih =>
    intro u v hu huv
    have h1 : u ≠ 1 := by rintro rfl; rw [inversions_one] at hu; omega
    obtain ⟨a, b, hab, hd⟩ := exists_left_descent h1
    have h2 := inversions_swap_mul' u hab hd
    have e1 : swap a b * (swap a b * u) = u := by rw [← mul_assoc, swap_mul_self, one_mul]
    have e2 : swap a b * (swap a b * u * v) = u * v := by rw [← mul_assoc, e1]
    have h3 := inversions_mul_le _ (swap a b * u) v rfl
    have h4 := inversions_swap_mul_le (w := swap a b * u * v) hab
    rw [e2] at h4
    have h5 := ih (swap a b * u) v (by omega) (by omega)
    have h6 : (swap a b * u * v)⁻¹ a < (swap a b * u * v)⁻¹ b := by
      rcases lt_trichotomy ((swap a b * u * v)⁻¹ a) ((swap a b * u * v)⁻¹ b) with h | h | h
      · exact h
      · have := ((swap a b * u * v)⁻¹).injective h
        rw [Fin.ext_iff] at this; omega
      · have := inversions_swap_mul' _ hab h
        rw [e2] at this; omega
    have h7 := stdBasis_swap_mul q hab (w := swap a b * u) (by simpa [mul_inv_rev] using hd)
    rw [e1] at h7
    rw [← h7, mul_assoc, h5, stdBasis_swap_mul q hab h6, e2]

/-- For every commutative ring `k`, every `q ∈ k` and every `n`, the Hecke algebra `H_q(S_n)`
exists, so `Statement` is not vacuous. -/
theorem exists_isHeckeBasis (k : Type u) [CommRing k] (q : k) (n : ℕ) :
    ∃ (H : Type u) (_ : Ring H) (_ : Algebra k H) (T : Module.Basis (Perm (Fin n)) k H),
      IsHeckeBasis q T := by
  refine ⟨heckeAlg k q n, inferInstance, inferInstance, stdBasis k q n, ?_, ?_⟩
  · intro u v huv
    exact stdBasis_mul q _ u v rfl huv
  · intro a b hab
    rw [stdBasis_swap q hab]
    have e0 : Lop q a b * Lop q a b + Lop q a b
        = algebraMap k (Module.End k (Perm (Fin n) →₀ k)) q * Lop q a b
          + algebraMap k (Module.End k (Perm (Fin n) →₀ k)) q := by
      refine LinearMap.ext fun v => ?_
      have := LinearMap.congr_fun (Lop_quad q hab) v
      simp only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.zero_apply, map_add] at this ⊢
      rw [← sub_eq_zero, ← this]; abel
    have e : Lel q hab * Lel q hab + Lel q hab
        = algebraMap k (heckeAlg k q n) q * Lel q hab + algebraMap k (heckeAlg k q n) q :=
      Subtype.ext e0
    rw [quad_expand, e, sub_self]

end existence

theorem solution : Statement := by
  intro k _ q n H _ _ T h
  have hs : ∀ i : Fin n, shuffle T i = shuf T i := fun i => by simp [shuf]
  constructor
  · intro i j hij
    rw [Ring.lie_def, hs, hs]
    have := j.2
    exact (core h (by omega)).pow_first hij (by omega)
  · intro i j
    rw [Ring.lie_def, hs, hs]
    have h1 := i.2
    have h2 := j.2
    refine (core h (by omega)).pow_second (by omega) (by omega) ?_
    have := Nat.le_ceil (((n : ℚ) - ((j : ℕ) + 1)) / 2)
    have h3 : (n : ℚ) ≤ (j : ℕ) + 1 + 2 * (⌈((n : ℚ) - ((j : ℕ) + 1)) / 2⌉₊ : ℚ) := by linarith
    have h4 : n ≤ j + 1 + 2 * ⌈((n : ℚ) - ((j : ℕ) + 1)) / 2⌉₊ := by exact_mod_cast h3
    omega

end Swarm
