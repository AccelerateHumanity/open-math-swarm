import Mathlib

open Finset Filter Topology

namespace Swarm

/-- The one-line notation of `w ∈ S_n`, with positions and values shifted to start at `0`,
extended by fixed points to all of `ℕ` (so `S_n` sits inside the infinite symmetric group). -/
def val {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (w ⟨i, h⟩ : ℕ) else i

/-- Position `j` is a record (left-to-right maximum) of `w`: `w(i) < w(j)` for all `i < j`. -/
def IsRecord {n : ℕ} (w : Equiv.Perm (Fin n)) (j : ℕ) : Prop :=
  ∀ i < j, val w i < val w j

/-- `Λ_i(w)`: the number of positions `j ≥ i` that are not records of `w` (positions from `0`). -/
noncomputable def Lam {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  {j : ℕ | i ≤ j ∧ ¬ IsRecord w j}.ncard

/-- `FS(w) = min {m ≥ 1 : w ∈ S_m}`, where `w ∈ S_m` means that `w` fixes every position after
the first `m`. -/
noncomputable def FSperm {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∀ i, m ≤ i → val w i = i}

/-- The forward stability of the Schubert product `S_u S_v`, by the formula of Hardt and Wallach
(formula (1.2) of arXiv:2604.02964):
`FS(u,v) = max_{1 ≤ i ≤ 1 + max(FS(u),FS(v))} (Λ_i(u) + Λ_i(v) + i - 1)`.
Positions start at `0` here, so `i` below is the `i - 1` of the paper. -/
noncomputable def FS {n : ℕ} (u v : Equiv.Perm (Fin n)) : ℕ :=
  (range (1 + max (FSperm u) (FSperm v))).sup fun i => Lam u i + Lam v i + i

open Classical in
/-- `Av_n(231)`: no positions `i < j < k` with `w(k) < w(i) < w(j)`. -/
noncomputable def Av231 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun w => ¬ ∃ i j k, i < j ∧ j < k ∧ w k < w i ∧ w i < w j

open Classical in
/-- `Av_n(132)`: no positions `i < j < k` with `w(i) < w(k) < w(j)`. -/
noncomputable def Av132 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun w => ¬ ∃ i j k, i < j ∧ j < k ∧ w i < w k ∧ w k < w j

/-- `E[FS(u,v)]` for `u, v` independent and uniformly distributed on the finite set `W`. -/
noncomputable def meanFS {n : ℕ} (W : Finset (Equiv.Perm (Fin n))) : ℝ :=
  (∑ u ∈ W, ∑ v ∈ W, (FS u v : ℝ)) / ((#W : ℝ) * (#W : ℝ))

/-- Conjecture 7.9 (a) of arXiv:2604.02964: `E[FS(u,v)] = 2n - 5 + o(1)` for `u, v` independent
and uniform in `Av_n(231)`. -/
def PartA : Prop :=
  Tendsto (fun n : ℕ => meanFS (Av231 n) - (2 * (n : ℝ) - 5)) atTop (𝓝 0)

/-- Conjecture 7.9 (b) of arXiv:2604.02964: `E[FS(u,v)] = 2n - 5 + o(1)` for `u, v` independent
and uniform in `Av_n(132)`. -/
def PartB : Prop :=
  Tendsto (fun n : ℕ => meanFS (Av132 n) - (2 * (n : ℝ) - 5)) atTop (𝓝 0)

/-- Conjecture 7.9 (a) and (b) (record-sparse regime) of A. Hardt, R. Hodges and H. Yin,
"The record statistic and forward stability of Schubert products", arXiv:2604.02964:
as `n → ∞`, `E[FS(u,v)] = 2n - 5 + o(1)` for `u, v` uniform in `Av_n(231)`, and the same for
`u, v` uniform in `Av_n(132)`. -/
def Statement : Prop := PartA ∧ PartB

/-! ### Permutations as words -/

/-- The word of a permutation. -/
def toL {n : ℕ} (w : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (w i : ℕ)

/-- Words of length `n` with distinct letters below `n`. -/
def IsPermWord (n : ℕ) (l : List ℕ) : Prop := l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x < n

/-- The word avoids 231. -/
def LA (l : List ℕ) : Prop := l.Triplewise fun a b c => ¬ (c < a ∧ a < b)

/-- The word avoids 132. -/
def LB (l : List ℕ) : Prop := l.Triplewise fun a b c => ¬ (a < c ∧ c < b)

lemma toL_inj {n : ℕ} : Function.Injective (toL (n := n)) := by
  intro u v h
  have := List.ofFn_injective h
  ext i
  exact congrFun this i

lemma toL_word {n : ℕ} (w : Equiv.Perm (Fin n)) : IsPermWord n (toL w) := by
  refine ⟨by simp [toL], ?_, ?_⟩
  · rw [toL, List.nodup_ofFn]
    intro a b h
    exact w.injective (Fin.ext h)
  · intro x hx
    simp only [toL, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (w i).2

lemma exists_toL {n : ℕ} {l : List ℕ} (h : IsPermWord n l) :
    ∃ w : Equiv.Perm (Fin n), toL w = l := by
  obtain ⟨h1, h2, h3⟩ := h
  subst h1
  let f : Fin l.length → Fin l.length := fun i => ⟨l[i], h3 _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have : l[a] = l[b] := congrArg Fin.val hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff h2).1 this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  simp [toL, f]

lemma getElem_toL {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) (h : i < (toL w).length) :
    (toL w)[i] = w ⟨i, by simpa [toL] using h⟩ := by
  simp [toL]

lemma mem231 {n : ℕ} (w : Equiv.Perm (Fin n)) : w ∈ Av231 n ↔ LA (toL w) := by
  simp only [Av231, mem_filter, mem_univ, true_and, LA, List.triplewise_iff_getElem, getElem_toL]
  constructor
  · intro h i j k hij hjk hk hc
    exact h ⟨⟨i, _⟩, ⟨j, _⟩, ⟨k, _⟩, hij, hjk, hc⟩
  · rintro h ⟨i, j, k, hij, hjk, hc⟩
    exact h i j k hij hjk (by simp [toL]) hc

lemma mem132 {n : ℕ} (w : Equiv.Perm (Fin n)) : w ∈ Av132 n ↔ LB (toL w) := by
  simp only [Av132, mem_filter, mem_univ, true_and, LB, List.triplewise_iff_getElem, getElem_toL]
  constructor
  · intro h i j k hij hjk hk hc
    exact h ⟨⟨i, _⟩, ⟨j, _⟩, ⟨k, _⟩, hij, hjk, hc⟩
  · rintro h ⟨i, j, k, hij, hjk, hc⟩
    exact h i j k hij hjk (by simp [toL]) hc

lemma mem_image231 {n : ℕ} (l : List ℕ) :
    l ∈ (Av231 n).image toL ↔ IsPermWord n l ∧ LA l := by
  simp only [mem_image, mem231]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨toL_word w, hw⟩
  · rintro ⟨h, h'⟩
    obtain ⟨w, rfl⟩ := exists_toL h
    exact ⟨w, h', rfl⟩

lemma mem_image132 {n : ℕ} (l : List ℕ) :
    l ∈ (Av132 n).image toL ↔ IsPermWord n l ∧ LB l := by
  simp only [mem_image, mem132]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨toL_word w, hw⟩
  · rintro ⟨h, h'⟩
    obtain ⟨w, rfl⟩ := exists_toL h
    exact ⟨w, h', rfl⟩

/-! ### Decomposition at the maximum -/

/-- `u`, shifted by `s`, then the maximum `n`, then `v`, shifted by `t`. -/
def glue (n s t : ℕ) (u v : List ℕ) : List ℕ := u.map (· + s) ++ n :: v.map (· + t)

lemma glue_word {a b s t : ℕ} {u v : List ℕ} (hu : IsPermWord a u) (hv : IsPermWord b v)
    (h : (s = 0 ∧ t = a) ∨ (s = b ∧ t = 0)) : IsPermWord (a + b + 1) (glue (a + b) s t u v) := by
  obtain ⟨u1, u2, u3⟩ := hu
  obtain ⟨v1, v2, v3⟩ := hv
  refine ⟨by simp [glue]; omega, ?_, ?_⟩
  · rw [glue, List.nodup_append]
    refine ⟨u2.map (add_left_injective s), ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, v2.map (add_left_injective t)⟩
      simp only [List.mem_map, not_exists, not_and]
      intro x hx; have := v3 x hx; omega
    · intro x hx y hy
      simp only [List.mem_map, List.mem_cons] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      have := u3 x' hx'
      rcases hy with rfl | ⟨y', hy', rfl⟩
      · omega
      · have := v3 y' hy'; omega
  · intro x hx
    simp only [glue, List.mem_append, List.mem_map, List.mem_cons] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl | ⟨y, hy, rfl⟩
    · have := u3 y hy; omega
    · omega
    · have := v3 y hy; omega

lemma glue_inj {a b s t a' b' s' t' : ℕ} {u v u' v' : List ℕ}
    (hu : IsPermWord a u) (hu' : IsPermWord a' u')
    (hab : a + b = a' + b') (hs : a + s ≤ a + b)
    (hs' : a' + s' ≤ a' + b')
    (hst : a = a' → s = s' ∧ t = t')
    (h : glue (a + b) s t u v = glue (a' + b') s' t' u' v') :
    a = a' ∧ u = u' ∧ v = v' := by
  obtain ⟨u1, u2, u3⟩ := hu
  obtain ⟨u1', u2', u3'⟩ := hu'
  have key : u.map (· + s) = u'.map (· + s') ∧ v.map (· + t) = v'.map (· + t') := by
    rw [glue, glue, ← hab] at h
    have n1 : a + b ∉ u.map (· + s) := by
      simp only [List.mem_map, not_exists, not_and]; intro x hx; have := u3 x hx; omega
    have n2 : a + b ∉ u'.map (· + s') := by
      simp only [List.mem_map, not_exists, not_and]; intro x hx; have := u3' x hx; omega
    have e : (u.map (· + s)).length = (u'.map (· + s')).length := by
      have := congrArg (List.idxOf (a + b)) h
      rw [List.idxOf_append_of_notMem n1, List.idxOf_append_of_notMem n2] at this
      simpa using this
    have := List.append_inj h e
    exact ⟨this.1, (List.cons.inj this.2).2⟩
  have e : a = a' := by
    have := congrArg List.length key.1
    simp at this; omega
  obtain ⟨rfl, rfl⟩ := hst e
  exact ⟨e, (List.map_injective_iff.2 (add_left_injective s)) key.1,
    (List.map_injective_iff.2 (add_left_injective t)) key.2⟩

/-- Every word of a permutation of size `n+1` splits at its maximum. -/
lemma split_max {n : ℕ} {l : List ℕ} (h : IsPermWord (n + 1) l) :
    ∃ U V, l = U ++ n :: V ∧ U.length + V.length = n ∧ U.Nodup ∧ V.Nodup ∧
      (∀ x ∈ U, x < n) ∧ (∀ x ∈ V, x < n) ∧ (∀ x ∈ U, x ∉ V) ∧ (∀ x < n, x ∈ U ∨ x ∈ V) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hall : ∀ x < n + 1, x ∈ l := by
    have hs : l.toFinset ⊆ range (n + 1) := by
      intro x hx; exact mem_range.2 (h3 x (List.mem_toFinset.1 hx))
    have := Finset.eq_of_subset_of_card_le hs (by
      rw [List.toFinset_card_of_nodup h2, h1]; simp)
    intro x hx
    have hx' : x ∈ l.toFinset := by rw [this]; exact mem_range.2 hx
    exact List.mem_toFinset.1 hx'
  obtain ⟨U, V, rfl⟩ := List.append_of_mem (hall n (by omega))
  rw [List.nodup_append, List.nodup_cons] at h2
  obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := h2
  refine ⟨U, V, rfl, by simp at h1; omega, a1, a3, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have := h3 x (by simp [hx]); have := a4 x hx n (by simp); omega
  · intro x hx
    have := h3 x (by simp [hx]); have : x ≠ n := by rintro rfl; exact a2 hx
    omega
  · intro x hx hx'
    exact a4 x hx x (by simp [hx']) rfl
  · intro x hx
    have := hall x (by omega)
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h | h | h
    · exact .inl h
    · omega
    · exact .inr h

/-- If the letters of `A` are all smaller than those of `B` and together they are `0, …, n-1`,
then `A` consists of `0, …, |A|-1` and `B` of the rest. -/
lemma low_high {n : ℕ} {A B : List ℕ} (hn : A.length + B.length = n) (hA : A.Nodup)
    (hB' : ∀ x ∈ B, x < n)
    (hB : B.Nodup) (hc : ∀ x < n, x ∈ A ∨ x ∈ B) (hA' : ∀ x ∈ A, x < n)
    (hlt : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    IsPermWord A.length A ∧ ∃ B', IsPermWord B.length B' ∧ B = B'.map (· + A.length) := by
  have h1 : ∀ x ∈ A, x < A.length := by
    intro x hx
    have hs : range (x + 1) ⊆ A.toFinset := by
      intro y hy
      have hy := mem_range.1 hy
      rcases hc y (by have := hA' x hx; omega) with h | h
      · exact List.mem_toFinset.2 h
      · have := hlt x hx y h; omega
    have := card_le_card hs
    rw [List.toFinset_card_of_nodup hA] at this
    simpa using this
  have h2 : ∀ y ∈ B, A.length ≤ y := by
    intro y hy
    have hs : A.toFinset ⊆ range y := by
      intro x hx; exact mem_range.2 (hlt x (List.mem_toFinset.1 hx) y hy)
    have := card_le_card hs
    rw [List.toFinset_card_of_nodup hA] at this
    simpa using this
  refine ⟨⟨rfl, hA, h1⟩, B.map (· - A.length), ⟨by simp, ?_, ?_⟩, ?_⟩
  · refine List.Nodup.map_on ?_ hB
    intro x hx y hy hxy
    have := h2 x hx; have := h2 y hy; omega
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := h2 y hy; have := hB' y hy; omega
  · rw [List.map_map]
    conv_lhs => rw [← List.map_id B]
    refine List.map_congr_left ?_
    intro y hy
    have := h2 y hy
    simp only [id, Function.comp]; omega

lemma LA_glue {a b : ℕ} {u v : List ℕ} (hu : IsPermWord a u) (hv : IsPermWord b v) :
    LA (glue (a + b) 0 a u v) ↔ LA u ∧ LA v := by
  have hu3 := hu.2.2
  have hv3 := hv.2.2
  simp only [LA, glue, List.triplewise_append, List.triplewise_cons, List.triplewise_map,
    List.pairwise_map, List.pairwise_cons, List.mem_map, List.mem_cons, add_zero,
    Nat.add_lt_add_iff_right]
  constructor
  · rintro ⟨h1, ⟨-, h2⟩, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ⟨?_, h2⟩, ?_, ?_⟩
    · refine List.pairwise_of_forall_mem_list ?_
      intro x hx y hy; have := hv3 x hx; omega
    · rintro x ⟨x', hx', rfl⟩
      have := hu3 x' hx'
      refine ⟨?_, ?_⟩
      · rintro y ⟨y', hy', rfl⟩; omega
      · refine List.pairwise_of_forall_mem_list ?_
        intro y hy z hz; omega
    · intro z hz
      refine List.pairwise_of_forall_mem_list ?_
      intro x hx y hy
      have := hu3 x hx; have := hu3 y hy
      rcases hz with rfl | ⟨z', hz', rfl⟩ <;> omega

lemma LB_glue {a b : ℕ} {u v : List ℕ} (hu : IsPermWord a u) (hv : IsPermWord b v) :
    LB (glue (a + b) b 0 u v) ↔ LB u ∧ LB v := by
  have hu3 := hu.2.2
  have hv3 := hv.2.2
  simp only [LB, glue, List.triplewise_append, List.triplewise_cons, List.triplewise_map,
    List.pairwise_map, List.pairwise_cons, List.mem_map, List.mem_cons, add_zero,
    Nat.add_lt_add_iff_right]
  constructor
  · rintro ⟨h1, ⟨-, h2⟩, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ⟨?_, h2⟩, ?_, ?_⟩
    · refine List.pairwise_of_forall_mem_list ?_
      intro x hx y hy; have := hv3 x hx; have := hv3 y hy; omega
    · rintro x ⟨x', hx', rfl⟩
      refine ⟨?_, ?_⟩
      · rintro y ⟨y', hy', rfl⟩; have := hv3 y' hy'; omega
      · refine List.pairwise_of_forall_mem_list ?_
        intro y hy z hz; have := hv3 z hz; omega
    · intro z hz
      refine List.pairwise_of_forall_mem_list ?_
      intro x hx y hy
      have := hu3 x hx; have := hu3 y hy
      rcases hz with rfl | ⟨z', hz', rfl⟩
      · omega
      · have := hv3 z' hz'; omega

lemma LA_split {n : ℕ} {l : List ℕ} (h : IsPermWord (n + 1) l) (hl : LA l) :
    ∃ a b u v, a + b = n ∧ (IsPermWord a u ∧ LA u) ∧ (IsPermWord b v ∧ LA v) ∧
      glue n 0 a u v = l := by
  obtain ⟨U, V, rfl, hlen, hU, hV, hU', hV', hd, hc⟩ := split_max h
  have hlt : ∀ x ∈ U, ∀ y ∈ V, x < y := by
    intro x hx y hy
    have h1 := (List.triplewise_append.1 hl).2.2.1 x hx
    have h2 := (List.pairwise_cons.1 h1).1 y hy
    have := hU' x hx
    have : x ≠ y := by rintro rfl; exact hd x hx hy
    omega
  obtain ⟨hA, B', hB, hBe⟩ := low_high hlen hU hV' hV hc hU' hlt
  have hg : glue n 0 U.length U B' = U ++ n :: V := by simp [glue, ← hBe]
  subst hlen
  rw [← hg] at hl
  have := (LA_glue hA hB).1 hl
  exact ⟨U.length, V.length, U, B', rfl, ⟨hA, this.1⟩, ⟨hB, this.2⟩, hg⟩

lemma LB_split {n : ℕ} {l : List ℕ} (h : IsPermWord (n + 1) l) (hl : LB l) :
    ∃ a b u v, a + b = n ∧ (IsPermWord a u ∧ LB u) ∧ (IsPermWord b v ∧ LB v) ∧
      glue n b 0 u v = l := by
  obtain ⟨U, V, rfl, hlen, hU, hV, hU', hV', hd, hc⟩ := split_max h
  have hlt : ∀ y ∈ V, ∀ x ∈ U, y < x := by
    intro y hy x hx
    have h1 := (List.triplewise_append.1 hl).2.2.1 x hx
    have h2 := (List.pairwise_cons.1 h1).1 y hy
    have := hV' y hy
    have : x ≠ y := by rintro rfl; exact hd x hx hy
    omega
  obtain ⟨hA, B', hB, hBe⟩ := low_high (by omega) hV hU' hU (fun x hx => (hc x hx).symm) hV' hlt
  have hg : glue n V.length 0 B' V = U ++ n :: V := by simp [glue, ← hBe]
  subst hlen
  rw [← hg] at hl
  have := (LB_glue hB hA).1 hl
  exact ⟨U.length, V.length, B', V, rfl, ⟨hB, this.1⟩, ⟨hA, this.2⟩, hg⟩

/-- What is used of the two families: words of permutations, one empty word, and the unique
decomposition at the maximum, in the form of a summation formula. -/
structure Good (L : ℕ → Finset (List ℕ)) : Prop where
  word : ∀ n, ∀ l ∈ L n, IsPermWord n l
  zero : L 0 = {[]}
  succ : ∃ s t : ℕ × ℕ → ℕ, ∀ n (F : List ℕ → ℕ), ∑ l ∈ L (n + 1), F l =
    ∑ p ∈ antidiagonal n, ∑ u ∈ L p.1, ∑ v ∈ L p.2, F (glue n (s p) (t p) u v)

lemma good_of {L : ℕ → Finset (List ℕ)} (P : List ℕ → Prop) (hP : P [])
    (hL : ∀ n l, l ∈ L n ↔ IsPermWord n l ∧ P l) (s t : ℕ × ℕ → ℕ)
    (hst : ∀ p, (s p = 0 ∧ t p = p.1) ∨ (s p = p.2 ∧ t p = 0))
    (hglue : ∀ a b u v, IsPermWord a u → IsPermWord b v →
      (P (glue (a + b) (s (a, b)) (t (a, b)) u v) ↔ P u ∧ P v))
    (hsplit : ∀ n l, IsPermWord (n + 1) l → P l → ∃ a b u v, a + b = n ∧
      (IsPermWord a u ∧ P u) ∧ (IsPermWord b v ∧ P v) ∧ glue n (s (a, b)) (t (a, b)) u v = l) :
    Good L := by
  refine ⟨fun n l h => ((hL n l).1 h).1, ?_, s, t, ?_⟩
  · ext l
    rw [hL, mem_singleton]
    constructor
    · rintro ⟨⟨h, -⟩, -⟩; exact List.length_eq_zero_iff.1 h
    · rintro rfl; exact ⟨⟨rfl, by simp, by simp⟩, hP⟩
  · intro n F
    simp_rw [← sum_product']
    rw [sum_sigma']
    symm
    refine sum_bij (fun x _ => glue n (s x.1) (t x.1) x.2.1 x.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, u, v⟩ hx
      simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_product, hL] at hx
      obtain ⟨rfl, ⟨hu, hu'⟩, hv, hv'⟩ := hx
      rw [hL]
      exact ⟨glue_word hu hv (hst (a, b)), (hglue a b u v hu hv).2 ⟨hu', hv'⟩⟩
    · rintro ⟨⟨a, b⟩, u, v⟩ hx ⟨⟨a', b'⟩, u', v'⟩ hx' h
      simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_product, hL] at hx hx'
      obtain ⟨rfl, ⟨hu, -⟩, hv, -⟩ := hx
      obtain ⟨he, ⟨hu', -⟩, hv', -⟩ := hx'
      simp only at h
      have q1 := hst (a, b)
      have q2 := hst (a', b')
      simp only at q1 q2
      obtain ⟨rfl, rfl, rfl⟩ := glue_inj (b := b) (b' := b')
        (s := s (a, b)) (s' := s (a', b')) (t := t (a, b)) (t' := t (a', b')) hu hu' he.symm
        (by omega) (by omega)
        (fun haa => by
          have hbb : b = b' := by omega
          rw [haa, hbb]
          exact ⟨rfl, rfl⟩) (by rw [he]; exact h)
      obtain rfl : b = b' := by omega
      rfl
    · intro l hl
      obtain ⟨h1, h2⟩ := (hL _ _).1 hl
      obtain ⟨a, b, u, v, hab, hu, hv, hg⟩ := hsplit n l h1 h2
      refine ⟨⟨(a, b), u, v⟩, ?_, hg⟩
      simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_product, hL]
      exact ⟨hab, hu, hv⟩
    · intros; rfl

lemma good231 : Good fun n => (Av231 n).image toL :=
  good_of LA (by simp [LA]) (fun _ l => mem_image231 l) (fun _ => 0) (fun p => p.1)
    (fun _ => .inl ⟨rfl, rfl⟩) (fun _ _ _ _ hu hv => LA_glue hu hv) (fun _ _ => LA_split)

lemma good132 : Good fun n => (Av132 n).image toL :=
  good_of LB (by simp [LB]) (fun _ l => mem_image132 l) (fun p => p.2) (fun _ => 0)
    (fun _ => .inr ⟨rfl, rfl⟩) (fun _ _ _ _ hu hv => LB_glue hu hv) (fun _ _ => LB_split)

/-! ### Two record statistics of words -/

/-- Records of words. -/
def LRec (l : List ℕ) (j : ℕ) : Prop := ∀ i < j, l.getD i 0 < l.getD j 0

open Classical in
/-- Number of records. -/
noncomputable def R (l : List ℕ) : ℕ := #{j ∈ range l.length | LRec l j}

open Classical in
/-- `1` if the second position exists and is a record. -/
noncomputable def q (l : List ℕ) : ℕ := if 2 ≤ l.length ∧ LRec l 1 then 1 else 0

lemma LRec_glue_lt {n s t : ℕ} {u v : List ℕ} {j : ℕ} (hj : j < u.length) :
    LRec (glue n s t u v) j ↔ LRec u j := by
  have e : ∀ i < u.length, (glue n s t u v).getD i 0 = u.getD i 0 + s := by
    intro i hi
    rw [glue, List.getD_append _ _ _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, hi]
  constructor
  · intro h i hi
    have := h i hi
    rw [e i (by omega), e j hj] at this; omega
  · intro h i hi
    rw [e i (by omega), e j hj]; have := h i hi; omega

lemma glue_getD_max {n s t : ℕ} {u v : List ℕ} : (glue n s t u v).getD u.length 0 = n := by
  rw [glue, List.getD_append_right _ _ _ _ (by simp)]; simp

lemma getD_lt {n : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < n) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 < n := by
  rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem _)

lemma LRec_glue_eq {n s t : ℕ} {u v : List ℕ} (hu : ∀ x ∈ u, x + s < n) :
    LRec (glue n s t u v) u.length := by
  intro i hi
  rw [glue_getD_max, glue, List.getD_append _ _ _ _ (by simpa using hi)]
  refine getD_lt ?_ (by simpa using hi)
  simpa using hu

lemma LRec_glue_gt {n s t : ℕ} {u v : List ℕ} (hg : ∀ x ∈ glue n s t u v, x < n + 1) {j : ℕ}
    (hj : u.length < j) (hj' : j < (glue n s t u v).length) :
    ¬ LRec (glue n s t u v) j := by
  intro h
  have h1 := h _ hj
  rw [glue_getD_max] at h1
  have := getD_lt hg hj'
  omega

lemma glue_len {n s t : ℕ} {u v : List ℕ} :
    (glue n s t u v).length = u.length + v.length + 1 := by simp [glue]; omega

/-- letters of `u` stay below the maximum -/
lemma left_lt {n s t : ℕ} {u v : List ℕ} (h : IsPermWord (n + 1) (glue n s t u v)) :
    ∀ x ∈ u, x + s < n := by
  intro x hx
  have h1 := h.2.2 (x + s) (by simp only [glue, List.mem_append, List.mem_map]
                               exact .inl ⟨x, hx, rfl⟩)
  have h2 := (List.nodup_append.1 h.2.1).2.2 (x + s) (List.mem_map.2 ⟨x, hx, rfl⟩) n (by simp)
  omega

lemma R_glue {n s t : ℕ} {u v : List ℕ} (h : IsPermWord (n + 1) (glue n s t u v)) :
    R (glue n s t u v) = R u + 1 := by
  classical
  have : ({j ∈ range (glue n s t u v).length | LRec (glue n s t u v) j} : Finset ℕ) =
      insert u.length {j ∈ range u.length | LRec u j} := by
    ext j
    simp only [mem_filter, mem_range, mem_insert]
    rcases lt_trichotomy j u.length with hj | hj | hj
    · rw [LRec_glue_lt hj, glue_len]; constructor
      · rintro ⟨-, h⟩; exact .inr ⟨hj, h⟩
      · rintro (h | h)
        · omega
        · exact ⟨by omega, h.2⟩
    · subst hj
      simp only [true_or, iff_true]
      exact ⟨by rw [glue_len]; omega, LRec_glue_eq (left_lt h)⟩
    · constructor
      · rintro ⟨h1, h2⟩; exact absurd h2 (LRec_glue_gt h.2.2 hj h1)
      · rintro (h | h) <;> omega
  rw [R, R, this, card_insert_of_notMem (by simp)]

lemma q_glue {n s t : ℕ} {u v : List ℕ} (h : IsPermWord (n + 1) (glue n s t u v)) :
    q (glue n s t u v) = if u.length = 0 then 0 else if u.length = 1 then 1 else q u := by
  unfold q
  have hl := glue_len (n := n) (s := s) (t := t) (u := u) (v := v)
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals try rfl
  all_goals exfalso
  · exact LRec_glue_gt h.2.2 (by omega) (by omega) h1.2
  · exact h4 ⟨by omega, (LRec_glue_lt (by omega)).1 h1.2⟩
  · apply h1; refine ⟨by omega, ?_⟩
    have := LRec_glue_eq (t := t) (v := v) (left_lt h); rwa [h6] at this
  · exact h1 ⟨by omega, (LRec_glue_lt (by omega)).2 h7.2⟩


/-! ### Enumeration -/

variable {L : ℕ → Finset (List ℕ)}

lemma Good.card (h : Good L) (n : ℕ) : #(L n) = catalan n := by
  obtain ⟨-, h0, s, t, hs⟩ := h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with - | n
    · simp [h0]
    · have := hs n (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one] at this
      rw [this, catalan_succ']
      refine sum_congr rfl fun p hp => ?_
      have := HasAntidiagonal.mem_antidiagonal.1 hp
      rw [ih _ (by omega), ih _ (by omega)]

lemma Good.glue_word (h : Good L) {s t : ℕ × ℕ → ℕ} (hs : ∀ n (F : List ℕ → ℕ),
    ∑ l ∈ L (n + 1), F l =
      ∑ p ∈ antidiagonal n, ∑ u ∈ L p.1, ∑ v ∈ L p.2, F (glue n (s p) (t p) u v))
    {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal n) {u v : List ℕ} (hu : u ∈ L p.1)
    (hv : v ∈ L p.2) : IsPermWord (n + 1) (glue n (s p) (t p) u v) := by
  classical
  have := hs n (fun l => if IsPermWord (n + 1) l then 0 else 1)
  rw [sum_eq_zero (fun l hl => ite_eq_left (h.word _ l hl))] at this
  have h1 := (sum_eq_zero_iff.1 this.symm) p hp
  have h2 := (sum_eq_zero_iff.1 h1) u hu
  have h3 := (sum_eq_zero_iff.1 h2) v hv
  by_contra hc
  simp [hc] at h3

/-- Total number of records: `∑ R = C_{n+1} - C_n`. -/
lemma Good.sum_R (h : Good L) (n : ℕ) : ∑ l ∈ L n, R l + catalan n = catalan (n + 1) := by
  obtain ⟨s, t, hs⟩ := h.succ
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with - | n
    · simp [h.zero, R]
    · rw [catalan_succ' (n + 1), Finset.Nat.sum_antidiagonal_succ, hs n R, catalan_zero, one_mul,
        add_comm]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      have hp' := HasAntidiagonal.mem_antidiagonal.1 hp
      have e : ∀ u ∈ L p.1, ∑ v ∈ L p.2, R (glue n (s p) (t p) u v) =
          (R u + 1) * catalan p.2 := by
        intro u hu
        rw [sum_congr rfl fun v hv => R_glue (h.glue_word hs hp hu hv), sum_const, h.card,
          smul_eq_mul, mul_comm]
      rw [sum_congr rfl e, ← sum_mul, sum_add_distrib, sum_const, h.card, smul_eq_mul, mul_one,
        ih p.1 (by omega)]

/-- Number of words whose second position is a record: `C_{n-1}`. -/
lemma Good.sum_q (h : Good L) (n : ℕ) : ∑ l ∈ L (n + 2), q l = catalan (n + 1) := by
  obtain ⟨s, t, hs⟩ := h.succ
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ p ∈ antidiagonal (n + 1), ∑ u ∈ L p.1, ∑ v ∈ L p.2,
        q (glue (n + 1) (s p) (t p) u v) =
        (if p.1 = 0 then 0 else catalan (p.1 - 1)) * catalan p.2 := by
      intro p hp
      have hp' := HasAntidiagonal.mem_antidiagonal.1 hp
      have e : ∀ u ∈ L p.1, ∑ v ∈ L p.2, q (glue (n + 1) (s p) (t p) u v) =
          (if p.1 = 0 then 0 else if p.1 = 1 then 1 else q u) * catalan p.2 := by
        intro u hu
        rw [sum_congr rfl fun v hv => q_glue (h.glue_word hs hp hu hv), (h.word _ u hu).1,
          sum_const, h.card, smul_eq_mul, mul_comm]
      rw [sum_congr rfl e, ← sum_mul]
      congr 1
      rcases h1 : p.1 with - | - | k
      · simp
      · simp [h.card]
      · simpa using ih k (by omega)
    rw [hs (n + 1) q, sum_congr rfl key, Finset.Nat.sum_antidiagonal_succ, catalan_succ']
    simp

/-! ### Forward stability of a pair -/

lemma val_toL {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    (toL w).getD i 0 = val w i := by
  rw [List.getD_eq_getElem _ _ (by simpa [toL] using hi), getElem_toL]
  simp [val, hi]

lemma LRec_toL {n : ℕ} (w : Equiv.Perm (Fin n)) {j : ℕ} (hj : j < n) :
    LRec (toL w) j ↔ IsRecord w j := by
  unfold LRec IsRecord
  refine forall₂_congr fun i hi => ?_
  rw [val_toL w hj, val_toL w (by omega)]

lemma isRecord_of_le {n : ℕ} (w : Equiv.Perm (Fin n)) {j : ℕ} (hj : n ≤ j) : IsRecord w j := by
  intro i hi
  have : val w j = j := by simp [val, not_lt.2 hj]
  rw [this]
  unfold val
  split_ifs with h
  · have := (w ⟨i, h⟩).2; omega
  · exact hi

lemma isRecord_zero {n : ℕ} (w : Equiv.Perm (Fin n)) : IsRecord w 0 := by
  intro i hi; omega

lemma Lam_zero {n : ℕ} (w : Equiv.Perm (Fin n)) : Lam w 0 + R (toL w) = n := by
  classical
  have hl : (toL w).length = n := (toL_word w).1
  have e : {j : ℕ | 0 ≤ j ∧ ¬ IsRecord w j} =
      (({j ∈ range n | ¬ LRec (toL w) j} : Finset ℕ) : Set ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, coe_filter, mem_range, zero_le, true_and]
    constructor
    · intro h
      have hj : j < n := by by_contra hc; exact h (isRecord_of_le w (not_lt.1 hc))
      exact ⟨hj, by rwa [LRec_toL w hj]⟩
    · rintro ⟨hj, h⟩; rwa [LRec_toL w hj] at h
  rw [Lam, e, Set.ncard_coe_finset, R, hl, add_comm]
  convert card_filter_add_card_filter_not (s := range n) (fun j => LRec (toL w) j) using 1
  simp

lemma Lam_one {n : ℕ} (w : Equiv.Perm (Fin n)) : Lam w 1 = Lam w 0 := by
  unfold Lam
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, zero_le, true_and, and_iff_right_iff_imp]
  intro h
  by_contra hc
  obtain rfl : j = 0 := by omega
  exact h (isRecord_zero w)

lemma Lam_two {n : ℕ} (w : Equiv.Perm (Fin n)) (h1 : IsRecord w 1) : Lam w 2 = Lam w 0 := by
  unfold Lam
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, zero_le, true_and, and_iff_right_iff_imp]
  intro h
  by_contra hc
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact h (isRecord_zero w)
  · exact h h1

lemma FSperm_mem {n : ℕ} (w : Equiv.Perm (Fin n)) :
    1 ≤ FSperm w ∧ ∀ i, FSperm w ≤ i → val w i = i :=
  Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ ∀ i, m ≤ i → val w i = i})
    ⟨n + 1, by omega, fun i hi => by simp [val, not_lt.2 (show n ≤ i by omega)]⟩

lemma eq_one_of_FSperm {n : ℕ} (w : Equiv.Perm (Fin n)) (h : FSperm w ≤ 1) : w = 1 := by
  have hf := (FSperm_mem w).2
  have h1 : ∀ i : Fin n, 1 ≤ (i : ℕ) → w i = i := by
    intro i hi
    have := hf i (by omega)
    simp only [val, i.2, dite_true] at this
    exact Fin.ext this
  ext i
  simp only [Equiv.Perm.coe_one, id]
  by_cases hi : 1 ≤ (i : ℕ)
  · rw [h1 i hi]
  · by_contra hc
    have h2 := h1 (w i) (by omega)
    have := w.injective h2
    rw [this] at hc; exact hc rfl

open Classical in
/-- The pointwise lower bound. -/
lemma FS_lower {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    2 * n + 1 + q (toL u) * q (toL v) ≤
      FS u v + R (toL u) + R (toL v) + if u = 1 ∧ v = 1 then 1 else 0 := by
  have hu := Lam_zero u
  have hv := Lam_zero v
  have hle : ∀ i, i < 1 + max (FSperm u) (FSperm v) → Lam u i + Lam v i + i ≤ FS u v :=
    fun i hi => le_sup (f := fun i => Lam u i + Lam v i + i) (mem_range.2 hi)
  have h1 := hle 1 (by have := (FSperm_mem u).1; omega)
  rw [Lam_one, Lam_one] at h1
  by_cases hq : (2 ≤ (toL u).length ∧ LRec (toL u) 1) ∧ (2 ≤ (toL v).length ∧ LRec (toL v) 1)
  · have e : q (toL u) * q (toL v) = 1 := by simp [q, hq.1, hq.2]
    rw [e]
    split_ifs with hid
    · omega
    · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
      rw [(toL_word u).1] at a1
      have h2 := hle 2 (by
        by_contra hc
        exact hid ⟨eq_one_of_FSperm u (by omega), eq_one_of_FSperm v (by omega)⟩)
      rw [Lam_two u ((LRec_toL u (by omega)).1 a2), Lam_two v ((LRec_toL v (by omega)).1 b2)] at h2
      omega
  · have e : q (toL u) * q (toL v) = 0 := by
      rw [not_and_or] at hq
      rcases hq with h | h <;> simp only [q, ite_eq_right h, zero_mul, mul_zero]
    omega

/-! ### The mean -/

lemma sum_FS_lower {n : ℕ} (W : Finset (Equiv.Perm (Fin n))) :
    #W * #W * (2 * n + 1) + (∑ u ∈ W, q (toL u)) * (∑ u ∈ W, q (toL u)) ≤
      ∑ u ∈ W, ∑ v ∈ W, FS u v + 2 * #W * ∑ u ∈ W, R (toL u) + 1 := by
  classical
  have h := sum_le_sum fun u (_ : u ∈ W) => sum_le_sum fun v (_ : v ∈ W) => FS_lower u v
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← sum_mul] at h
  have h1 : ∑ u ∈ W, ∑ v ∈ W, (if u = 1 ∧ v = 1 then 1 else 0) ≤ 1 := by
    simp only [ite_and, sum_ite_eq', sum_ite_irrel, sum_const_zero]
    split_ifs <;> simp
  nlinarith [h, h1]

lemma catalan_ratio (n : ℕ) : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h3 := Nat.succ_mul_centralBinom_succ n
  rw [← h1, ← h2] at h3
  have : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

lemma catalan_ge (n : ℕ) : 14 ≤ catalan (n + 4) := by
  induction n with
  | zero =>
    have h : (3 + 2) * catalan 4 = 2 * (2 * 3 + 1) * catalan 3 := catalan_ratio 3
    rw [catalan_three] at h
    change 14 ≤ catalan 4
    omega
  | succ n ih =>
    have := catalan_ratio (n + 4)
    rw [show n + 1 + 4 = n + 4 + 1 by ring]
    nlinarith

/-- For `n ≥ 4` the mean exceeds `2n - 5 + 1/32`. -/
lemma mean_lower {A : ∀ n, Finset (Equiv.Perm (Fin n))}
    (h : Good fun n => (A n).image toL) (m : ℕ) :
    2 * ((m + 4 : ℕ) : ℝ) - 5 + 1 / 32 ≤ meanFS (A (m + 4)) := by
  have hc : #(A (m + 4)) = catalan (m + 4) := by
    rw [← h.card (m + 4), card_image_of_injective _ toL_inj]
  have hR := h.sum_R (m + 4)
  have hq : ∑ l ∈ (A (m + 4)).image toL, q l = catalan (m + 3) := h.sum_q (m + 2)
  rw [sum_image fun _ _ _ _ e => toL_inj e] at hR hq
  have hl := sum_FS_lower (A (m + 4))
  rw [hc, hq] at hl
  have r1 := catalan_ratio (m + 4)
  have r2 : (m + 3 + 2) * catalan (m + 4) = 2 * (2 * (m + 3) + 1) * catalan (m + 3) :=
    catalan_ratio (m + 3)
  have hge := catalan_ge m
  unfold meanFS
  rw [hc]
  generalize catalan (m + 4) = a at *
  generalize catalan (m + 4 + 1) = b at *
  generalize catalan (m + 3) = c at *
  generalize ∑ u ∈ A (m + 4), R (toL u) = S at *
  have h1 : S ≤ 3 * a := by nlinarith
  have h2 : a ≤ 4 * c := by nlinarith
  have hl' : (a : ℝ) * a * (2 * ((m + 4 : ℕ) : ℝ) + 1) + c * c ≤
      ∑ u ∈ A (m + 4), ∑ v ∈ A (m + 4), (FS u v : ℝ) + 2 * a * S + 1 := by exact_mod_cast hl
  have h1' : (S : ℝ) ≤ 3 * a := by exact_mod_cast h1
  have h2' : (a : ℝ) ≤ 4 * c := by exact_mod_cast h2
  have h3' : (14 : ℝ) ≤ a := by exact_mod_cast hge
  rw [le_div_iff₀ (by positivity)]
  have k1 : (a : ℝ) * S ≤ a * (3 * a) := by gcongr
  have k2 : (a : ℝ) * a ≤ (4 * c) * (4 * c) := by gcongr
  have k3 : (14 : ℝ) * 14 ≤ a * a := by gcongr
  nlinarith

lemma not_tendsto {A : ∀ n, Finset (Equiv.Perm (Fin n))}
    (h : Good fun n => (A n).image toL) :
    ¬ Tendsto (fun n : ℕ => meanFS (A n) - (2 * (n : ℝ) - 5)) atTop (𝓝 0) := by
  intro ht
  have h1 := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  have h2 := hN (N + 4) (by omega)
  have h3 := mean_lower h N
  linarith

/-- Part (a) is false. -/
theorem not_partA : ¬ PartA := not_tendsto good231

/-- Part (b) is false. -/
theorem not_partB : ¬ PartB := not_tendsto good132

/-- Conjecture 7.9 (a), (b) is false; in fact both parts are. -/
theorem solution : ¬ Statement := fun h => not_partA h.1

end Swarm
