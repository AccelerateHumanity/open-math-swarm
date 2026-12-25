import Mathlib

namespace Swarm

/-- `a` (indexed from `0`, so `a 0, a 1, a 2, ...` are the paper's `a₁, a₂, a₃, ...`) is the greedy
3-subsumfree sequence `S_{x,y,z}`: it starts with `x, y, z`, and every later term is the least
integer exceeding the preceding term that is not a sum `a i + a j + a k` of three earlier terms
with `i < j < k`. -/
def IsGreedy3Subsumfree (x y z : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = x ∧ a 1 = y ∧ a 2 = z ∧
    ∀ n, 3 ≤ n → IsLeast {m : ℕ | a (n - 1) < m ∧
      ¬ ∃ i j k, i < j ∧ j < k ∧ k < n ∧ m = a i + a j + a k} (a n)

/-- Conjecture 6 of Bosma, Bruin, Fokkink, Grube, Reuijl, Tromp, "Using Walnut to solve problems
from the OEIS", arXiv:2503.04122, with one misprint corrected.
Let `d ≥ 2` and `g ≥ d + 1`. The greedy 3-subsumfree sequence `S_{1,g,g+d}` exists, and a positive
integer `z` lies in it iff `z ∈ {1, g, 2g+d-1, 2g+d}`, or `z ≥ g+d` and
`z mod (5g+2d) ∈ {g+d-2, ..., 2g+d-2}`. In particular, after the first `g+3` entries the sequence
modulo `5g+2d` is periodic with period `g+1`.
The paper prints `z > g+d` where we write `z ≥ g+d`. Read literally that is false for the starting
value `z = g+d` itself (see `printed_version_fails`); the paper's own Walnut code for `S_{1,4,8}`
uses `z >= 8`, that is `z ≥ g+d`. -/
def Statement : Prop :=
  ∀ d g : ℕ, 2 ≤ d → d + 1 ≤ g →
    (∃ a, IsGreedy3Subsumfree 1 g (g + d) a) ∧
    ∀ a, IsGreedy3Subsumfree 1 g (g + d) a →
      (∀ z : ℕ, 0 < z → (z ∈ Set.range a ↔
        z ∈ ({1, g, 2 * g + d - 1, 2 * g + d} : Set ℕ) ∨
          (g + d ≤ z ∧ z % (5 * g + 2 * d) ∈ Set.Icc (g + d - 2) (2 * g + d - 2)))) ∧
      (∀ n, g + 3 ≤ n → a (n + (g + 1)) ≡ a n [MOD 5 * g + 2 * d])

/-- The claimed set of values, written with blocks; `M` stands for `5g+2d`. -/
def InA (d g M z : ℕ) : Prop :=
  z = 1 ∨ z = g ∨ (g + d ≤ z ∧ z ≤ 2 * g + d) ∨
    ∃ k, 1 ≤ k ∧ k * M + (g + d - 2) ≤ z ∧ z ≤ k * M + (2 * g + d - 2)

/-- Explicit formula for the sequence. -/
def b (d g n : ℕ) : ℕ :=
  if n = 0 then 1 else if n = 1 then g else if n < g + 3 then g + d + (n - 2) else
    ((n - (g + 3)) / (g + 1) + 1) * (5 * g + 2 * d) + (g + d - 2) + (n - (g + 3)) % (g + 1)

lemma pair (L U t : ℕ) (h1 : 2 * L + 1 ≤ t) (h2 : t + 1 ≤ 2 * U) :
    ∃ u v, L ≤ u ∧ u < v ∧ v ≤ U ∧ t = u + v := by
  by_cases h : t ≤ L + U
  · exact ⟨L, t - L, by omega, by omega, by omega, by omega⟩
  · exact ⟨t - U, U, by omega, by omega, by omega, by omega⟩

lemma split (L U I J t : ℕ) (hL : L ≤ U) (hI : I ≤ J) (h1 : L + I ≤ t) (h2 : t ≤ U + J) :
    ∃ u v, L ≤ u ∧ u ≤ U ∧ I ≤ v ∧ v ≤ J ∧ t = u + v := by
  by_cases h : t ≤ L + J
  · exact ⟨L, t - L, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨t - J, J, by omega, by omega, by omega, by omega, by omega⟩

/-- Every omitted integer above `g+d` is a sum of three distinct elements. -/
lemma forced {d g M z : ℕ} (hd : 2 ≤ d) (hg : d + 1 ≤ g) (hM : M = 5 * g + 2 * d)
    (hz : g + d < z) (hA : ¬ InA d g M z) :
    ∃ x y w, x < y ∧ y < w ∧ InA d g M x ∧ InA d g M y ∧ InA d g M w ∧ z = x + y + w := by
  have key : ∃ K s, z = K * M + s ∧ g + d - 2 ≤ s ∧ s ≤ 6 * g + 3 * d - 3 := by
    have h1 := Nat.div_add_mod z M
    have h2 := Nat.mod_lt z (show 0 < M by omega)
    rw [mul_comm] at h1
    by_cases hr : g + d - 2 ≤ z % M
    · exact ⟨z / M, z % M, h1.symm, hr, by omega⟩
    · obtain hk | ⟨k, hk⟩ : z / M = 0 ∨ ∃ k, z / M = k + 1 := by
        rcases Nat.eq_zero_or_pos (z / M) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨z / M - 1, by omega⟩
      · rw [hk] at h1; omega
      · rw [hk, Nat.succ_mul] at h1
        exact ⟨k, M + z % M, by omega, by omega, by omega⟩
  obtain ⟨K, s, hzs, hs1, hs2⟩ := key
  have inB : ∀ u, g + d ≤ u → u ≤ 2 * g + d → InA d g M u :=
    fun u h1 h2 => Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  have in1 : InA d g M 1 := Or.inl rfl
  have ing : InA d g M g := Or.inr (Or.inl rfl)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have hzs : z = s := by omega
    subst hzs
    have h3 : 2 * g + d < z := by
      by_contra h
      exact hA (inB z (by omega) (by omega))
    by_cases c1 : z ≤ 3 * g + d + 1
    · exact ⟨1, g, z - 1 - g, by omega, by omega, in1, ing, inB _ (by omega) (by omega), by omega⟩
    by_cases c2 : z ≤ 4 * g + 2 * d
    · obtain ⟨u, v, h1, h2, h4, h5⟩ := pair (g + d) (2 * g + d) (z - 1) (by omega) (by omega)
      exact ⟨1, u, v, by omega, h2, in1, inB _ (by omega) (by omega), inB _ (by omega) (by omega),
        by omega⟩
    by_cases c3 : z ≤ 5 * g + 2 * d - 1
    · obtain ⟨u, v, h1, h2, h4, h5⟩ := pair (g + d) (2 * g + d) (z - g) (by omega) (by omega)
      exact ⟨g, u, v, by omega, h2, ing, inB _ (by omega) (by omega), inB _ (by omega) (by omega),
        by omega⟩
    · obtain ⟨u, v, h1, h2, h4, h5⟩ :=
        pair (g + d) (2 * g + d - 1) (z - (2 * g + d)) (by omega) (by omega)
      exact ⟨u, v, 2 * g + d, h2, by omega, inB _ (by omega) (by omega),
        inB _ (by omega) (by omega), inB _ (by omega) (by omega), by omega⟩
  · have hKM : M ≤ K * M := Nat.le_mul_of_pos_left M hK
    have inI : ∀ i, g + d - 2 ≤ i → i ≤ 2 * g + d - 2 → InA d g M (K * M + i) :=
      fun i h1 h2 => Or.inr (Or.inr (Or.inr ⟨K, hK, by omega, by omega⟩))
    have h3 : 2 * g + d - 2 < s := by
      by_contra h
      exact hA (hzs ▸ inI s hs1 (by omega))
    by_cases c1 : s ≤ 3 * g + d - 1
    · exact ⟨1, g, K * M + (s - 1 - g), by omega, by omega, in1, ing,
        inI _ (by omega) (by omega), by omega⟩
    by_cases c2 : s ≤ 4 * g + 2 * d - 1
    · obtain ⟨u, v, h1, h2, h4, h5, h6⟩ := split (g + d) (2 * g + d) (g + d - 2) (2 * g + d - 2)
        (s - 1) (by omega) (by omega) (by omega) (by omega)
      exact ⟨1, u, K * M + v, by omega, by omega, in1, inB _ h1 h2, inI _ h4 h5, by omega⟩
    by_cases c3 : s ≤ 5 * g + 2 * d - 2
    · obtain ⟨u, v, h1, h2, h4, h5, h6⟩ := split (g + d) (2 * g + d) (g + d - 2) (2 * g + d - 2)
        (s - g) (by omega) (by omega) (by omega) (by omega)
      exact ⟨g, u, K * M + v, by omega, by omega, ing, inB _ h1 h2, inI _ h4 h5, by omega⟩
    · obtain ⟨u, v, h1, h2, h4, h5⟩ :=
        pair (g + d) (2 * g + d) (s - (2 * g + d - 2)) (by omega) (by omega)
      exact ⟨u, v, K * M + (2 * g + d - 2), h2, by omega, inB _ (by omega) (by omega),
        inB _ (by omega) (by omega), inI _ (by omega) (by omega), by omega⟩

/-- Coarse location of an element: `1`, `g`, or block `k` with an offset. -/
lemma loc {d g M x : ℕ} (hd : 2 ≤ d) (h : InA d g M x) :
    x = 1 ∨ x = g ∨ ∃ k r, x = k * M + r ∧
      ((k = 0 ∧ g + d ≤ r ∧ r ≤ 2 * g + d) ∨ (1 ≤ k ∧ g + d - 2 ≤ r ∧ r ≤ 2 * g + d - 2)) := by
  rcases h with h | h | h | ⟨k, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨0, x, by omega, Or.inl ⟨rfl, h⟩⟩)
  · exact Or.inr (Or.inr ⟨k, x - k * M, by omega, Or.inr ⟨h1, by omega, by omega⟩⟩)

/-- A number in the gap after block `K` is not in the set. -/
lemma gap {d g M K s : ℕ} (hd : 2 ≤ d) (hg : d + 1 ≤ g) (hM : M = 5 * g + 2 * d)
    (h0 : K = 0 → 2 * g + d + 1 ≤ s) (h1 : 2 * g + d - 1 ≤ s) (h2 : s ≤ 6 * g + 3 * d - 3) :
    ¬ InA d g M (K * M + s) := by
  have hK : K = 0 ∨ M ≤ K * M := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.le_mul_of_pos_left M h)
  rintro (h | h | h | ⟨k, h3, h4, h5⟩)
  · omega
  · omega
  · rcases hK with rfl | hK
    · have := h0 rfl; omega
    · omega
  · rcases Nat.lt_or_ge K k with h | h
    · have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right M h
      omega

/-- No sum of three distinct elements is an element. -/
lemma not_forced {d g M x y w : ℕ} (hd : 2 ≤ d) (hg : d + 1 ≤ g) (hM : M = 5 * g + 2 * d)
    (hxy : x < y) (hyw : y < w) (hx : InA d g M x) (hy : InA d g M y) (hw : InA d g M w) :
    ¬ InA d g M (x + y + w) := by
  rcases loc hd hw with h | h | ⟨k, r, h, hr⟩
  · rcases loc hd hx with h' | h' | ⟨k', r', h', hr'⟩ <;> omega
  · rcases loc hd hx with h' | h' | ⟨k', r', h', hr'⟩ <;>
    rcases loc hd hy with h'' | h'' | ⟨k'', r'', h'', hr''⟩ <;> omega
  rcases loc hd hy with h' | h' | ⟨k', r', h', hr'⟩
  · have : 0 < x := by
      rcases loc hd hx with h | h | ⟨k'', r'', h'', hr''⟩ <;> omega
    omega
  · rcases loc hd hx with h'' | h'' | ⟨k'', r'', h'', hr''⟩
    · have e : x + y + w = k * M + (1 + g + r) := by omega
      rw [e]; exact gap hd hg hM (by omega) (by omega) (by omega)
    · omega
    · rcases hr'' with hr'' | hr''
      · omega
      · have := Nat.le_mul_of_pos_left M hr''.1; omega
  · rcases loc hd hx with h'' | h'' | ⟨k'', r'', h'', hr''⟩
    · have e : x + y + w = (k + k') * M + (1 + r + r') := by rw [Nat.add_mul]; omega
      rw [e]; exact gap hd hg hM (by omega) (by omega) (by omega)
    · have e : x + y + w = (k + k') * M + (g + r + r') := by rw [Nat.add_mul]; omega
      rw [e]; exact gap hd hg hM (by omega) (by omega) (by omega)
    · have e : x + y + w = (k + k' + k'') * M + (r + r' + r'') := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      have hs : r + r' + r'' ≤ 6 * g + 3 * d - 3 := by
        rcases hr with hr | hr
        · rcases hr' with hr' | hr'
          · rcases hr'' with hr'' | hr''
            · obtain ⟨rfl, _⟩ := hr
              obtain ⟨rfl, _⟩ := hr'
              obtain ⟨rfl, _⟩ := hr''
              omega
            · obtain ⟨rfl, _⟩ := hr
              obtain ⟨rfl, _⟩ := hr'
              omega
          · obtain ⟨rfl, _⟩ := hr
            have := Nat.le_mul_of_pos_left M hr'.1
            omega
        · rcases hr' with hr' | hr'
          · rcases hr'' with hr'' | hr''
            · obtain ⟨rfl, _⟩ := hr'
              obtain ⟨rfl, _⟩ := hr''
              omega
            · omega
          · omega
      rw [e]; exact gap hd hg hM (by omega) (by omega) hs

lemma b_big {d g q r : ℕ} (hr : r ≤ g) :
    b d g (g + 3 + (q * (g + 1) + r)) = (q + 1) * (5 * g + 2 * d) + (g + d - 2) + r := by
  have h1 : g + 3 + (q * (g + 1) + r) - (g + 3) = r + (g + 1) * q := by
    rw [Nat.add_sub_cancel_left]; ring
  unfold b
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h1,
    Nat.add_mul_div_left _ _ (Nat.succ_pos g), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.zero_add]

lemma big_index {g n : ℕ} (h : g + 3 ≤ n) :
    ∃ q r, r ≤ g ∧ n = g + 3 + (q * (g + 1) + r) := by
  refine ⟨(n - (g + 3)) / (g + 1), (n - (g + 3)) % (g + 1), ?_, ?_⟩
  · exact Nat.le_of_lt_succ (Nat.mod_lt (n - (g + 3)) (Nat.succ_pos g))
  · have := Nat.div_add_mod (n - (g + 3)) (g + 1)
    rw [mul_comm] at this
    omega

lemma b_small {d g n : ℕ} (h1 : 2 ≤ n) (h2 : n < g + 3) : b d g n = g + d + (n - 2) := by
  unfold b
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

lemma b_mono {d g : ℕ} (hd : 2 ≤ d) (hg : d + 1 ≤ g) : StrictMono (b d g) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have e0 : b d g 0 = 1 := by simp [b]
  have e1 : b d g 1 = g := by simp [b]
  rcases Nat.lt_or_ge n (g + 2) with h | h
  · rcases Nat.lt_or_ge n 2 with h' | h'
    · interval_cases n
      · rw [e0, e1]; omega
      · rw [e1, b_small (by omega) (by omega)]; omega
    · rw [b_small h' (by omega), b_small (by omega) (by omega)]; omega
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h
    have := b_big (d := d) (g := g) (q := 0) (r := 0) (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] at this
    rw [b_small (by omega) (by omega), show g + 2 + 1 = g + 3 from rfl, this]
    omega
  · obtain ⟨q, r, hr, rfl⟩ := big_index (g := g) (n := n) h
    rw [b_big hr]
    rcases Nat.lt_or_ge r g with h' | h'
    · rw [show g + 3 + (q * (g + 1) + r) + 1 = g + 3 + (q * (g + 1) + (r + 1)) by omega,
        b_big (by omega)]
      omega
    · have : g + 3 + (q * (g + 1) + r) + 1 = g + 3 + ((q + 1) * (g + 1) + 0) := by
        rw [Nat.succ_mul]; omega
      rw [this, b_big (by omega), Nat.succ_mul (q + 1)]
      omega

lemma mem_b {d g z : ℕ} (hd : 2 ≤ d) :
    InA d g (5 * g + 2 * d) z ↔ ∃ n, b d g n = z := by
  have e0 : b d g 0 = 1 := by simp [b]
  have e1 : b d g 1 = g := by simp [b]
  constructor
  · rintro (h | h | h | ⟨k, h1, h2, h3⟩)
    · exact ⟨0, by rw [e0, h]⟩
    · exact ⟨1, by rw [e1, h]⟩
    · exact ⟨z - (g + d) + 2, by rw [b_small (by omega) (by omega)]; omega⟩
    · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
      refine ⟨g + 3 + (q * (g + 1) + (z - ((q + 1) * (5 * g + 2 * d) + (g + d - 2)))), ?_⟩
      rw [b_big (by omega)]
      omega
  · rintro ⟨n, rfl⟩
    rcases Nat.lt_or_ge n (g + 3) with h | h
    · rcases Nat.lt_or_ge n 2 with h' | h'
      · interval_cases n
        · exact Or.inl e0
        · exact Or.inr (Or.inl e1)
      · rw [b_small h' h]
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · obtain ⟨q, r, hr, rfl⟩ := big_index h
      rw [b_big hr]
      exact Or.inr (Or.inr (Or.inr ⟨q + 1, by omega, by omega, by omega⟩))

lemma b_greedy {d g : ℕ} (hd : 2 ≤ d) (hg : d + 1 ≤ g) :
    IsGreedy3Subsumfree 1 g (g + d) (b d g) := by
  have mono := b_mono hd hg
  have e2 : b d g 2 = g + d := by rw [b_small (by omega) (by omega)]; omega
  refine ⟨by simp [b], by simp [b], e2, fun n hn => ⟨⟨mono (by omega), ?_⟩, ?_⟩⟩
  · rintro ⟨i, j, k, hij, hjk, -, h⟩
    refine not_forced hd hg rfl (mono hij) (mono hjk) ((mem_b hd).2 ⟨i, rfl⟩)
      ((mem_b hd).2 ⟨j, rfl⟩) ((mem_b hd).2 ⟨k, rfl⟩) ?_
    rw [← h]
    exact (mem_b hd).2 ⟨n, rfl⟩
  · rintro m ⟨h1, h2⟩
    by_contra hlt
    have hlt : m < b d g n := by omega
    have hA : ¬ InA d g (5 * g + 2 * d) m := by
      intro h
      obtain ⟨p, rfl⟩ := (mem_b hd).1 h
      have := mono.lt_iff_lt.1 h1
      have := mono.lt_iff_lt.1 hlt
      omega
    have h3 : g + d < m := by
      have := mono.monotone (show 2 ≤ n - 1 by omega)
      omega
    obtain ⟨x, y, w, hxy, hyw, hx, hy, hw, hs⟩ := forced hd hg rfl h3 hA
    obtain ⟨i, rfl⟩ := (mem_b hd).1 hx
    obtain ⟨j, rfl⟩ := (mem_b hd).1 hy
    obtain ⟨k, rfl⟩ := (mem_b hd).1 hw
    exact h2 ⟨i, j, k, mono.lt_iff_lt.1 hxy, mono.lt_iff_lt.1 hyw,
      mono.lt_iff_lt.1 (by omega), hs⟩

lemma greedy_unique {x y z : ℕ} {a c : ℕ → ℕ} (ha : IsGreedy3Subsumfree x y z a)
    (hc : IsGreedy3Subsumfree x y z c) : a = c := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨a0, a1, a2, a3⟩ := ha
    obtain ⟨c0, c1, c2, c3⟩ := hc
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [a0, c0]
      · rw [a1, c1]
      · rw [a2, c2]
    · have h1 := a3 n h
      have h2 := c3 n h
      have e : {m : ℕ | a (n - 1) < m ∧
          ¬ ∃ i j k, i < j ∧ j < k ∧ k < n ∧ m = a i + a j + a k} =
          {m : ℕ | c (n - 1) < m ∧
          ¬ ∃ i j k, i < j ∧ j < k ∧ k < n ∧ m = c i + c j + c k} := by
        ext m
        simp only [Set.mem_ofPred_eq]
        rw [ih (n - 1) (by omega)]
        refine and_congr_right fun _ => not_congr ?_
        constructor
        · rintro ⟨i, j, k, hi, hj, hk, hm⟩
          exact ⟨i, j, k, hi, hj, hk, by
            rw [hm, ih i (by omega), ih j (by omega), ih k (by omega)]⟩
        · rintro ⟨i, j, k, hi, hj, hk, hm⟩
          exact ⟨i, j, k, hi, hj, hk, by
            rw [hm, ih i (by omega), ih j (by omega), ih k (by omega)]⟩
      rw [e] at h1
      exact h1.unique h2

lemma inA_iff {d g z : ℕ} (hd : 2 ≤ d) (hg : d + 1 ≤ g) :
    InA d g (5 * g + 2 * d) z ↔ z ∈ ({1, g, 2 * g + d - 1, 2 * g + d} : Set ℕ) ∨
      (g + d ≤ z ∧ z % (5 * g + 2 * d) ∈ Set.Icc (g + d - 2) (2 * g + d - 2)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro (h | h | h | ⟨k, h1, h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · by_cases h' : z ≤ 2 * g + d - 2
      · refine Or.inr ⟨h.1, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · left; omega
    · have h4 := Nat.le_mul_of_pos_left (5 * g + 2 * d) h1
      obtain ⟨r, rfl⟩ : ∃ r, z = r + k * (5 * g + 2 * d) :=
        ⟨z - k * (5 * g + 2 * d), by omega⟩
      refine Or.inr ⟨by omega, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro ((h | h | h | h) | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · have h4 := Nat.div_add_mod z (5 * g + 2 * d)
      rw [mul_comm] at h4
      rcases Nat.eq_zero_or_pos (z / (5 * g + 2 * d)) with h | h
      · rw [h] at h4
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, h, by omega, by omega⟩))

/-- Read literally, with `z > g+d`, the printed characterization fails for every admissible `d, g`:
the starting value `z = g+d` is in the sequence but does not satisfy the right-hand side. -/
theorem printed_version_fails (d g : ℕ) (hd : 2 ≤ d) (hg : d + 1 ≤ g) (a : ℕ → ℕ)
    (ha : IsGreedy3Subsumfree 1 g (g + d) a) :
    ¬ ∀ z : ℕ, 0 < z → (z ∈ Set.range a ↔
        z ∈ ({1, g, 2 * g + d - 1, 2 * g + d} : Set ℕ) ∨
          (g + d < z ∧ z % (5 * g + 2 * d) ∈ Set.Icc (g + d - 2) (2 * g + d - 2))) := by
  intro h
  have := (h (g + d) (by omega)).1 ⟨2, ha.2.2.1⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  omega

theorem solution : Statement := by
  intro d g hd hg
  refine ⟨⟨b d g, b_greedy hd hg⟩, fun a ha => ?_⟩
  obtain rfl := greedy_unique ha (b_greedy hd hg)
  refine ⟨fun z _ => ?_, fun n hn => ?_⟩
  · rw [← inA_iff hd hg, mem_b hd]
    rfl
  · obtain ⟨q, r, hr, rfl⟩ := big_index hn
    have : g + 3 + (q * (g + 1) + r) + (g + 1) = g + 3 + ((q + 1) * (g + 1) + r) := by
      rw [Nat.succ_mul]; omega
    rw [this, b_big hr, b_big hr, Nat.succ_mul (q + 1)]
    have e : (q + 1) * (5 * g + 2 * d) + (5 * g + 2 * d) + (g + d - 2) + r =
        ((q + 1) * (5 * g + 2 * d) + (g + d - 2) + r) + (5 * g + 2 * d) := by omega
    rw [e]
    exact Nat.add_modEq_right

end Swarm
