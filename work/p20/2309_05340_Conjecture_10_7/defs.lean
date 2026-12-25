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

