import Mathlib

namespace Swarm

/-- The translate `S + t` of a set of integers. -/
def translate (S : Set ℤ) (t : ℤ) : Set ℤ := {x | x - t ∈ S}

/-- The reflection `-S` of a set of integers. -/
def reflect (S : Set ℤ) : Set ℤ := {x | -x ∈ S}

/-- `C` is a copy of `A`: a translate of `A` or a translate of its reflection `-A`. -/
def IsCopy (A C : Set ℤ) : Prop :=
  ∃ t : ℤ, C = translate A t ∨ C = translate (reflect A) t

/-- The family `T` of sets tiles the set `X`: its members are subsets of `X` and every point of
`X` lies in exactly one member. -/
def Tiles (T : Set (Set ℤ)) (X : Set ℤ) : Prop :=
  (∀ C ∈ T, C ⊆ X) ∧ ∀ x ∈ X, ∃! C : Set ℤ, C ∈ T ∧ x ∈ C

/-- `T` is a tiling of `ℤ` by translations and reflections of `A`. -/
def IsTiling (A : Set ℤ) (T : Set (Set ℤ)) : Prop :=
  (∀ C ∈ T, IsCopy A C) ∧ Tiles T Set.univ

/-- `A'` tiles `ℤ` by translations, with set of translates `B'`: every integer is `a + b` with
`a ∈ A'`, `b ∈ B'` in exactly one way. -/
def TranslationTiling (A' B' : Set ℤ) : Prop :=
  ∀ x : ℤ, ∃! p : ℤ × ℤ, p.1 ∈ A' ∧ p.2 ∈ B' ∧ p.1 + p.2 = x

/-- Property S of a tiling `T`: there is a finite translational tile `A'` of `ℤ`, tiling `ℤ` by a
set of translates `B'`, such that every translate `A' + b'`, `b' ∈ B'`, is tiled by copies that
belong to `T`. -/
def PropertyS (T : Set (Set ℤ)) : Prop :=
  ∃ A' B' : Set ℤ, A'.Finite ∧ TranslationTiling A' B' ∧
    ∀ b ∈ B', ∃ T' ⊆ T, Tiles T' (translate A' b)

/-- Question 1, version (1) "Every tiling has structure", of M. Kolountzakis, "Orthogonal Fourier
Analysis on Domains", arXiv:2408.15361, Section 2.6.1, as an affirmative statement: every tiling
of `ℤ` by translations and reflections of a finite set `A` has Property S. -/
def Statement : Prop :=
  ∀ A : Set ℤ, A.Finite → ∀ T : Set (Set ℤ), IsTiling A T → PropertyS T

/-- The tile `{0, 1, 5}`. -/
def A0 : Set ℤ := {0, 1, 5}

/-- The representative position of the copy covering `x` in the counterexample, with its
orientation (`true` for the reflected copy `{0, 4, 5} + t`).  Blocks `[0,9) + 9i` for `i < 0`,
one block `[0,12)`, then blocks `[0,9) + 12 + 9i`, `i ≥ 0`. -/
def Pos (t : ℤ) (r : Bool) : Prop :=
  match r with
  | false => (t < 0 ∧ (t % 9 = 0 ∨ t % 9 = 3)) ∨ t = 0 ∨ t = 2 ∨
      (12 ≤ t ∧ (t % 9 = 3 ∨ t % 9 = 6))
  | true => (t < 0 ∧ t % 9 = 2) ∨ t = 4 ∨ t = 6 ∨ (12 ≤ t ∧ t % 9 = 5)

/-- The copy of `A0` with least element `t` and orientation `r`. -/
def Cp (t : ℤ) (r : Bool) : Set ℤ :=
  match r with
  | false => {x | x = t ∨ x = t + 1 ∨ x = t + 5}
  | true => {x | x = t ∨ x = t + 4 ∨ x = t + 5}

/-- The counterexample tiling. -/
def T0 : Set (Set ℤ) := {C | ∃ t r, Pos t r ∧ C = Cp t r}

lemma T0_tiling : IsTiling A0 T0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro C ⟨t, r, -, rfl⟩
    cases r
    · refine ⟨t, Or.inl ?_⟩
      ext x
      simp only [Cp, translate, A0, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · refine ⟨t + 5, Or.inr ?_⟩
      ext x
      simp only [Cp, translate, reflect, A0, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      omega
  · intro C _ x _
    trivial
  · intro x _
    have ex : ∃ t r, Pos t r ∧ x ∈ Cp t r := by
      have h : (∃ d : ℤ, (d = 0 ∨ d = 1 ∨ d = 5) ∧ Pos (x - d) false) ∨
          (∃ d : ℤ, (d = 0 ∨ d = 4 ∨ d = 5) ∧ Pos (x - d) true) := by
        have h9 : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
            x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
        rcases lt_or_ge x 0 with hx | hx
        · rcases h9 with h | h | h | h | h | h | h | h | h
          · exact Or.inl ⟨0, by norm_num, by simp only [Pos]; omega⟩
          · exact Or.inl ⟨1, by norm_num, by simp only [Pos]; omega⟩
          · exact Or.inr ⟨0, by norm_num, by simp only [Pos]; omega⟩
          · exact Or.inl ⟨0, by norm_num, by simp only [Pos]; omega⟩
          · exact Or.inl ⟨1, by norm_num, by simp only [Pos]; omega⟩
          · exact Or.inl ⟨5, by norm_num, by simp only [Pos]; omega⟩
          · exact Or.inr ⟨4, by norm_num, by simp only [Pos]; omega⟩
          · exact Or.inr ⟨5, by norm_num, by simp only [Pos]; omega⟩
          · exact Or.inl ⟨5, by norm_num, by simp only [Pos]; omega⟩
        · rcases lt_or_ge x 12 with hx' | hx'
          · clear h9
            interval_cases x
            · exact Or.inl ⟨0, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨1, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨0, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨1, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inr ⟨0, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨5, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inr ⟨0, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨5, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inr ⟨4, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inr ⟨5, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inr ⟨4, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inr ⟨5, by norm_num, by simp only [Pos]; omega⟩
          · rcases h9 with h | h | h | h | h | h | h | h | h
            · exact Or.inr ⟨4, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inr ⟨5, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨5, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨0, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨1, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inr ⟨0, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨0, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨1, by norm_num, by simp only [Pos]; omega⟩
            · exact Or.inl ⟨5, by norm_num, by simp only [Pos]; omega⟩
      rcases h with ⟨d, hd, h⟩ | ⟨d, hd, h⟩
      · exact ⟨_, _, h, by simp only [Cp, Set.mem_ofPred_eq]; omega⟩
      · exact ⟨_, _, h, by simp only [Cp, Set.mem_ofPred_eq]; omega⟩
    obtain ⟨t, r, hp, hx⟩ := ex
    refine ⟨Cp t r, ⟨⟨t, r, hp, rfl⟩, hx⟩, ?_⟩
    rintro C ⟨⟨t', r', hp', rfl⟩, hx'⟩
    have : t' = t ∧ r' = r := by
      cases r <;> cases r' <;> simp only [Pos, Cp, Set.mem_ofPred_eq] at hp hp' hx hx' <;>
        simp only [and_true, reduceCtorEq, and_false] <;>
        rcases hx with hx | hx | hx <;> rcases hx' with hx' | hx' | hx' <;> omega
    rw [this.1, this.2]

/-- A set tiled by copies from `T0` contains every copy of `T0` that it meets. -/
lemma closed {X : Set ℤ} {T' : Set (Set ℤ)} (hT : T' ⊆ T0) (hX : Tiles T' X) {t : ℤ} {r : Bool}
    (hp : Pos t r) {x : ℤ} (hx : x ∈ X) (hxC : x ∈ Cp t r) : Cp t r ⊆ X := by
  obtain ⟨C, ⟨hC, hxC'⟩, -⟩ := hX.2 x hx
  have := (T0_tiling.2.2 x trivial).unique ⟨hT hC, hxC'⟩ ⟨⟨t, r, hp, rfl⟩, hxC⟩
  rw [← this]
  exact hX.1 C hC

/-- Forward periodicity of the translates, starting arbitrarily far to the left. -/
lemma periodic {A' B' : Set ℤ} (h : TranslationTiling A' B') {l u : ℤ} (hl : l ∈ A')
    (hA : ∀ a ∈ A', l ≤ a ∧ a ≤ u) (M : ℤ) :
    ∃ n p : ℤ, n ≤ M ∧ 0 < p ∧ ∀ m, n ≤ m → (m ∈ B' ↔ m + p ∈ B') := by
  classical
  have key : ∀ m, m ∈ B' ↔ ¬ ∃ b ∈ B', m - (u - l) ≤ b ∧ b < m ∧ m + l - b ∈ A' := by
    intro m
    constructor
    · rintro hm ⟨b, hb, -, hlt, ha⟩
      have := (h (m + l)).unique (y₁ := (l, m)) (y₂ := (m + l - b, b))
        ⟨hl, hm, by simp; ring⟩ ⟨ha, hb, by simp⟩
      have := congrArg Prod.snd this
      simp at this
      omega
    · intro hn
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, -⟩ := h (m + l)
      simp only at ha hb hab
      have := hA a ha
      by_cases hbm : b = m
      · rwa [← hbm]
      · exact absurd ⟨b, hb, by omega, by omega, by
          have : m + l - b = a := by omega
          rwa [this]⟩ hn
  let W : ℕ → Set (Fin (u - l).toNat) := fun j => {i | M - j + (i : ℕ) ∈ B'}
  obtain ⟨j1, j2, hne, hW⟩ := Finite.exists_ne_map_eq_of_infinite W
  wlog hlt : j2 < j1 generalizing j1 j2
  · exact this j2 j1 hne.symm hW.symm (by omega)
  refine ⟨M - j1, j1 - j2, by omega, by omega, ?_⟩
  have main : ∀ k : ℕ, (M - j1 + k ∈ B' ↔ M - j1 + k + (j1 - j2) ∈ B') := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < (u - l).toNat
      · have := Set.ext_iff.1 hW ⟨k, hk⟩
        simp only [W, Set.mem_ofPred_eq] at this
        rw [this]
        have e : M - (j1 : ℤ) + k + (j1 - j2) = M - j2 + k := by ring
        rw [e]
      · rw [key, key (M - j1 + k + (j1 - j2))]
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨b, hb, h1, h2, h3⟩
          have := ih (b - (M - j1)).toNat (by omega)
          have e : M - (j1 : ℤ) + ((b - (M - j1)).toNat : ℤ) = b := by omega
          rw [e] at this
          refine ⟨b + (j1 - j2), this.1 hb, by omega, by omega, ?_⟩
          have e2 : M - (j1 : ℤ) + k + (j1 - j2) + l - (b + (j1 - j2)) = M - j1 + k + l - b := by
            ring
          rwa [e2]
        · rintro ⟨b, hb, h1, h2, h3⟩
          have := ih (b - (j1 - j2) - (M - j1)).toNat (by omega)
          have e : M - (j1 : ℤ) + ((b - (j1 - j2) - (M - j1)).toNat : ℤ) = b - (j1 - j2) := by
            omega
          rw [e, sub_add_cancel] at this
          refine ⟨b - (j1 - j2), this.2 hb, by omega, by omega, ?_⟩
          have e2 : M - (j1 : ℤ) + k + l - (b - (j1 - j2)) = M - j1 + k + (j1 - j2) + l - b := by
            ring
          rwa [e2]
  intro m hm
  have := main (m - (M - j1)).toNat
  have e : M - (j1 : ℤ) + ((m - (M - j1)).toNat : ℤ) = m := by omega
  rwa [e] at this

lemma T0_not_S : ¬ PropertyS T0 := by
  rintro ⟨A', B', hfin, htile, hS⟩
  have hne : A'.Nonempty := by
    obtain ⟨p, hp, -⟩ := htile 0
    exact ⟨p.1, hp.1⟩
  obtain ⟨l, hl, hl'⟩ := Set.exists_min_image A' id hfin hne
  obtain ⟨u, hu, hu'⟩ := Set.exists_max_image A' id hfin hne
  simp only [id] at hl' hu'
  have hlu := hl' u hu
  obtain ⟨n, p, hn, hp, hper⟩ := periodic htile hl (fun a ha => ⟨hl' a ha, hu' a ha⟩)
    (-(2 * (u - l) + 40) - |u|)
  have hau := le_abs_self u
  -- a point congruent to 2 modulo 9 covered by a translate far on the left
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : ℤ, n + u ≤ x ∧ x ≤ n + u + 9 ∧ x % 9 = 2 :=
    ⟨n + u + (2 - (n + u)) % 9, by omega, by omega, by omega⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, -⟩ := htile x
  simp only at ha hb hab
  have hla := hl' a ha
  have hua := hu' a ha
  -- all further translates by multiples of the period
  have hmul : ∀ k : ℕ, b + k * p ∈ B' := by
    intro k
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      have h0 : 0 ≤ (k : ℤ) * p := by positivity
      have := (hper (b + k * p) (by omega)).1 ih
      have e : b + ((k + 1 : ℕ) : ℤ) * p = b + k * p + p := by push_cast; ring
      rwa [e]
  set K : ℕ := (|b| + |l| + 40).toNat with hK
  have hKv : (K : ℤ) = |b| + |l| + 40 := by
    rw [hK]; exact Int.toNat_of_nonneg (by positivity)
  obtain ⟨q, hq, hq'⟩ : ∃ q : ℤ, b + 9 * q ∈ B' ∧ |b| + |l| + 40 ≤ q := by
    refine ⟨K * p, ?_, ?_⟩
    · have := hmul (9 * K)
      have e : b + ((9 * K : ℕ) : ℤ) * p = b + 9 * (K * p) := by push_cast; ring
      rwa [e] at this
    · rw [← hKv]; nlinarith
  have hb' := neg_abs_le b
  have hl'' := neg_abs_le l
  have hb0 := abs_nonneg b
  have hl0 := abs_nonneg l
  obtain ⟨T1, hT1, hX1⟩ := hS b hb
  obtain ⟨T2, hT2, hX2⟩ := hS _ hq
  -- the class of 2 modulo 9 is closed under adding 9
  have step : ∀ y, y % 9 = 2 → y - b ∈ A' → y + 9 - b ∈ A' := by
    intro y hy hyA
    have h1 := hl' _ hyA
    have h2 := hu' _ hyA
    have c1 : y + 4 - b ∈ A' :=
      closed hT1 hX1 (t := y) (r := true) (by simp only [Pos]; omega) (x := y) hyA
        (by simp [Cp]) (show y + 4 ∈ Cp y true by simp [Cp])
    have c2 : y + 4 + 9 * q ∈ translate A' (b + 9 * q) := by
      have e : y + 4 + 9 * q - (b + 9 * q) = y + 4 - b := by ring
      simp only [translate, Set.mem_ofPred_eq, e]
      exact c1
    have c3 := closed hT2 hX2 (t := y + 4 + 9 * q) (r := false)
      (by simp only [Pos]; omega) c2 (by simp [Cp])
      (show y + 4 + 9 * q + 5 ∈ Cp (y + 4 + 9 * q) false by simp [Cp])
    have e : y + 4 + 9 * q + 5 - (b + 9 * q) = y + 9 - b := by ring
    simp only [translate, Set.mem_ofPred_eq, e] at c3
    exact c3
  have all : ∀ k : ℕ, x + 9 * k - b ∈ A' := by
    intro k
    induction k with
    | zero =>
      have e : x + 9 * ((0 : ℕ) : ℤ) - b = a := by push_cast; omega
      rwa [e]
    | succ k ih =>
      have := step (x + 9 * k) (by omega) ih
      have e : x + 9 * ((k + 1 : ℕ) : ℤ) - b = x + 9 * k + 9 - b := by push_cast; ring
      rwa [e]
  have := hu' _ (all (u - l + 1).toNat)
  omega

theorem solution : ¬ Statement := fun h =>
  T0_not_S (h A0 (by unfold A0; exact Set.toFinite _) T0 T0_tiling)

end Swarm
