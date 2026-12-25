import Mathlib

namespace Swarm

/-- A latin square of order `n`, indexed by `Fin n`: every symbol occurs exactly once in each row
and exactly once in each column. -/
def IsLatinSquare {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r, Function.Bijective (fun c => L r c)) ∧ ∀ c, Function.Bijective (fun r => L r c)

/-- The entries of `L`: the triples `(r, c, s)` such that `s` is the symbol in cell `(r, c)`. -/
def entries {n : ℕ} (L : Fin n → Fin n → Fin n) : Set (Fin n × Fin n × Fin n) :=
  {e | L e.1 e.2.1 = e.2.2}

/-- A transversal of `L`: a set of entries containing exactly one entry from each row, exactly one
from each column and exactly one of each symbol. -/
def IsTransversal {n : ℕ} (L : Fin n → Fin n → Fin n) (T : Set (Fin n × Fin n × Fin n)) : Prop :=
  T ⊆ entries L ∧ (∀ r, ∃! e, e ∈ T ∧ e.1 = r) ∧ (∀ c, ∃! e, e ∈ T ∧ e.2.1 = c) ∧
    ∀ s, ∃! e, e ∈ T ∧ e.2.2 = s

/-- An entry of `L` is pinned if `L` has at least one transversal and the entry is contained in
every transversal of `L`. -/
def IsPinned {n : ℕ} (L : Fin n → Fin n → Fin n) (e : Fin n × Fin n × Fin n) : Prop :=
  e ∈ entries L ∧ (∃ T, IsTransversal L T) ∧ ∀ T, IsTransversal L T → e ∈ T

/-- Conjecture 3 of A. Ghafari and I. M. Wanless, "Latin squares whose transversals intersect in
unusual ways" (arXiv:2607.17547): for every even integer `n ≥ 28` there is a latin square of
order `n` that has no two disjoint transversals, but also has no pinned entry.
A square without any transversal would satisfy the printed sentence for a trivial reason, so we
also demand (as the authors intend) that the square has a transversal. -/
def Statement : Prop :=
  ∀ n : ℕ, 28 ≤ n → Even n → ∃ L : Fin n → Fin n → Fin n, IsLatinSquare L ∧
    (∃ T, IsTransversal L T) ∧
    (∀ T₁ T₂, IsTransversal L T₁ → IsTransversal L T₂ → ¬ Disjoint T₁ T₂) ∧
    ¬ ∃ e, IsPinned L e

/-! ### The abstract criterion -/

/-- The square `(r + c + δ r c) mod n`. -/
def sq (δ : ℕ → ℕ → ℤ) (n : ℕ) (hn : 0 < n) (r c : Fin n) : Fin n :=
  ⟨(((r : ℕ) + (c : ℕ) + δ r c) % (n : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (((r : ℕ) : ℤ) + (c : ℕ) + δ r c) (b := (n : ℤ)) (by omega)
    have h2 := Int.emod_lt_of_pos (((r : ℕ) : ℤ) + (c : ℕ) + δ r c) (b := (n : ℤ)) (by omega)
    omega⟩

theorem sq_val (δ : ℕ → ℕ → ℤ) (n : ℕ) (hn : 0 < n) (r c : Fin n) :
    ((sq δ n hn r c : ℕ) : ℤ) = ((r : ℕ) + (c : ℕ) + δ r c) % (n : ℤ) := by
  have h1 := Int.emod_nonneg (((r : ℕ) : ℤ) + (c : ℕ) + δ r c) (b := (n : ℤ)) (by omega)
  simp only [sq]
  omega

theorem sq_eq (δ : ℕ → ℕ → ℤ) (n : ℕ) (hn : 0 < n) (r c r' c' : Fin n)
    (h : sq δ n hn r c = sq δ n hn r' c') :
    (n : ℤ) ∣ ((r : ℕ) + (c : ℕ) + δ r c) - ((r' : ℕ) + (c' : ℕ) + δ r' c') := by
  have h1 := sq_val δ n hn r c
  have h2 := sq_val δ n hn r' c'
  rw [h, h2] at h1
  exact Int.ModEq.dvd h1

/-- A column function whose cells and symbols are all different gives a transversal. -/
theorem transversal_of_fun {n : ℕ} (L : Fin n → Fin n → Fin n) (f : Fin n → Fin n)
    (hf : Function.Injective f) (hs : Function.Injective (fun r => L r (f r))) :
    IsTransversal L (Set.range fun r => (r, f r, L r (f r))) := by
  have hf' := Finite.surjective_of_injective hf
  have hs' := Finite.surjective_of_injective hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩; rfl
  · intro r
    refine ⟨(r, f r, L r (f r)), ⟨⟨r, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨r', rfl⟩, h⟩
    simp only at h; subst h; rfl
  · intro c
    obtain ⟨r, rfl⟩ := hf' c
    refine ⟨(r, f r, L r (f r)), ⟨⟨r, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨r', rfl⟩, h⟩
    have := hf h; subst this; rfl
  · intro s
    obtain ⟨r, rfl⟩ := hs' s
    refine ⟨(r, f r, L r (f r)), ⟨⟨r, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨r', rfl⟩, h⟩
    have := hs h; subst this; rfl

/-- Every transversal comes from a column function. -/
theorem fun_of_transversal {n : ℕ} (L : Fin n → Fin n → Fin n) (T : Set (Fin n × Fin n × Fin n))
    (hT : IsTransversal L T) : ∃ f : Fin n → Fin n, Function.Bijective f ∧
      Function.Bijective (fun r => L r (f r)) ∧ ∀ r, (r, f r, L r (f r)) ∈ T := by
  obtain ⟨h0, h1, h2, h3⟩ := hT
  have key : ∀ r, ∃ c, (r, c, L r c) ∈ T := by
    intro r
    obtain ⟨⟨a, b, s⟩, ⟨h, hr⟩, -⟩ := h1 r
    simp only at hr; subst hr
    have := h0 h
    simp only [entries, Set.mem_ofPred_eq] at this
    subst this
    exact ⟨b, h⟩
  choose f hf using key
  refine ⟨f, ?_, ?_, hf⟩
  · apply Finite.injective_iff_bijective.mp
    intro a b hab
    have := (h2 (f a)).unique ⟨hf a, rfl⟩ ⟨hf b, hab.symm⟩
    exact congrArg Prod.fst this
  · apply Finite.injective_iff_bijective.mp
    intro a b hab
    have := (h3 (L a (f a))).unique ⟨hf a, rfl⟩ ⟨hf b, hab.symm⟩
    exact congrArg Prod.fst this

/-- The Delta-lemma together with the bounds: the sum of the deltas over a transversal is `h`. -/
theorem delta_sum (δ : ℕ → ℕ → ℤ) (n h : ℕ) (hn : 0 < n) (hh : n = 2 * h) (h2 : 2 ≤ h)
    (ub lb : ℕ → ℤ)
    (hub : ∀ r < n, ∀ c < n, δ r c ≤ ub r) (hlb : ∀ r < n, ∀ c < n, lb r ≤ δ r c)
    (hU : ∑ r ∈ Finset.range n, ub r = h + 1) (hLo : -(h : ℤ) < ∑ r ∈ Finset.range n, lb r)
    (f : Fin n → Fin n) (hf : Function.Bijective f)
    (hs : Function.Bijective (fun r => sq δ n hn r (f r))) :
    ∑ r : Fin n, (ub r - δ r (f r)) = 1 := by
  have e1 : ∑ r : Fin n, ((f r : ℕ) : ℤ) = ∑ r : Fin n, ((r : ℕ) : ℤ) :=
    hf.sum_comp (fun x : Fin n => ((x : ℕ) : ℤ))
  have e2 : ∑ r : Fin n, ((sq δ n hn r (f r) : ℕ) : ℤ) = ∑ r : Fin n, ((r : ℕ) : ℤ) :=
    hs.sum_comp (fun x : Fin n => ((x : ℕ) : ℤ))
  have e3 : (n : ℤ) ∣ ∑ r : Fin n, ((((r : ℕ) : ℤ) + (f r : ℕ) + δ r (f r))
      - ((sq δ n hn r (f r) : ℕ) : ℤ)) := by
    apply Finset.dvd_sum
    intro r _
    rw [sq_val]
    exact Int.dvd_self_sub_emod
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2] at e3
  have e4 : ∑ r : Fin n, ((r : ℕ) : ℤ) = (h : ℤ) * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) n]
    have := Finset.sum_range_id_mul_two n
    have h5 : ((∑ i ∈ Finset.range n, i : ℕ) : ℤ) * 2 = (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h5
    have h6 : (n : ℤ) = 2 * h := by exact_mod_cast hh
    rw [h6] at h5 ⊢
    linarith
  rw [e4] at e3
  have b1 : ∑ r : Fin n, δ r (f r) ≤ h + 1 := by
    rw [← hU, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun r _ => hub r r.2 _ (f r).2
  have b2 : -(h : ℤ) < ∑ r : Fin n, δ r (f r) := by
    refine lt_of_lt_of_le hLo ?_
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum fun r _ => hlb r r.2 _ (f r).2
  have b3 : ∑ r : Fin n, δ r (f r) = h := by
    obtain ⟨k, hk⟩ := e3
    have h6 : (n : ℤ) = 2 * h := by exact_mod_cast hh
    generalize ∑ r : Fin n, δ r (f r) = S at *
    have h7 : S - h = 2 * h * (k - h) := by rw [h6] at hk; linear_combination hk
    have h8 : k - h = 0 := by
      have hp : (0 : ℤ) < 2 * h := by omega
      have a1 : 2 * (h : ℤ) * (k - h) < 2 * h * 1 := by rw [← h7]; omega
      have a2 : 2 * (h : ℤ) * (-1) < 2 * h * (k - h) := by rw [← h7]; omega
      have := lt_of_mul_lt_mul_left a1 hp.le
      have := lt_of_mul_lt_mul_left a2 hp.le
      omega
    rw [h8] at h7
    linarith
  rw [Finset.sum_sub_distrib, b3, Fin.sum_univ_eq_sum_range, hU]
  ring

theorem two_le_sum {n : ℕ} (g : Fin n → ℤ) (h0 : ∀ r, 0 ≤ g r) (a b : Fin n) (hab : a ≠ b)
    (ha : 1 ≤ g a) (hb : 1 ≤ g b) : 2 ≤ ∑ r, g r := by
  have : ∑ r ∈ ({a, b} : Finset (Fin n)), g r ≤ ∑ r, g r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => h0 r
  rw [Finset.sum_pair hab] at this
  linarith

/-- The criterion: three special entries, each the only one of its row with maximal delta. -/
theorem criterion (δ : ℕ → ℕ → ℤ) (n h : ℕ) (hh : n = 2 * h) (h2 : 2 ≤ h)
    (hrow : ∀ r < n, ∀ c < n, ∀ c' < n, (n : ℤ) ∣ (c + δ r c) - (c' + δ r c') → c = c')
    (hcol : ∀ c < n, ∀ r < n, ∀ r' < n, (n : ℤ) ∣ (r + δ r c) - (r' + δ r' c) → r = r')
    (ub lb : ℕ → ℤ)
    (hub : ∀ r < n, ∀ c < n, δ r c ≤ ub r) (hlb : ∀ r < n, ∀ c < n, lb r ≤ δ r c)
    (hU : ∑ r ∈ Finset.range n, ub r = h + 1) (hLo : -(h : ℤ) < ∑ r ∈ Finset.range n, lb r)
    (R C : Fin 3 → ℕ) (hR : ∀ i, R i < n) (hRi : Function.Injective R)
    (hsp : ∀ i, ∀ c < n, δ (R i) c = ub (R i) → c = C i)
    (σ : Fin 4 → ℕ → ℕ) (hσ : ∀ j, ∀ r < n, σ j r < n)
    (hσi : ∀ j, ∀ r < n, ∀ r' < n, σ j r = σ j r' → r = r')
    (hσs : ∀ j, ∀ r < n, ∀ r' < n,
      (n : ℤ) ∣ (r + σ j r + δ r (σ j r)) - (r' + σ j r' + δ r' (σ j r')) → r = r')
    (hne : ∀ r < n, ¬ (σ 0 r = σ 1 r ∧ σ 0 r = σ 2 r ∧ σ 0 r = σ 3 r)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatinSquare L ∧ (∃ T, IsTransversal L T) ∧
      (∀ T₁ T₂, IsTransversal L T₁ → IsTransversal L T₂ → ¬ Disjoint T₁ T₂) ∧
      ¬ ∃ e, IsPinned L e := by
  have hn : 0 < n := by omega
  set f : Fin 4 → Fin n → Fin n := fun j r => ⟨σ j r, hσ j r r.2⟩ with hfdef
  have hT : ∀ j, IsTransversal (sq δ n hn)
      (Set.range fun r => (r, f j r, sq δ n hn r (f j r))) := by
    intro j
    apply transversal_of_fun
    · intro a b hab
      exact Fin.ext (hσi j a a.2 b b.2 (congrArg Fin.val hab))
    · intro a b hab
      exact Fin.ext (hσs j a a.2 b b.2 (sq_eq δ n hn _ _ _ _ hab))
  refine ⟨sq δ n hn, ⟨?_, ?_⟩, ⟨_, hT 0⟩, ?_, ?_⟩
  · intro r
    apply Finite.injective_iff_bijective.mp
    intro c c' hc
    apply Fin.ext
    apply hrow r r.2 c c.2 c' c'.2
    have := sq_eq δ n hn _ _ _ _ hc
    convert this using 1; ring
  · intro c
    apply Finite.injective_iff_bijective.mp
    intro r r' hc
    apply Fin.ext
    apply hcol c c.2 r r.2 r' r'.2
    have := sq_eq δ n hn _ _ _ _ hc
    convert this using 1; ring
  · intro T₁ T₂ h1 h2' hd
    have key : ∀ T, IsTransversal (sq δ n hn) T → ∃ g : Fin n → Fin n,
        (∀ r, (r, g r, sq δ n hn r (g r)) ∈ T) ∧
        ∀ i j, i ≠ j → (g ⟨R i, hR i⟩ : ℕ) = C i ∨ (g ⟨R j, hR j⟩ : ℕ) = C j := by
      intro T hT
      obtain ⟨g, g1, g2, g3⟩ := fun_of_transversal _ T hT
      refine ⟨g, g3, ?_⟩
      intro i j hij
      by_contra hcon
      push Not at hcon
      have hs := delta_sum δ n h hn hh h2 ub lb hub hlb hU hLo g g1 g2
      have := two_le_sum (fun r : Fin n => ub r - δ r (g r))
        (fun r => sub_nonneg.mpr (hub r r.2 _ (g r).2)) ⟨R i, hR i⟩ ⟨R j, hR j⟩
        (fun he => hij (hRi (congrArg Fin.val he)))
        (by
          have a1 := hub _ (hR i) _ (g ⟨R i, hR i⟩).2
          have a2 : δ (R i) (g ⟨R i, hR i⟩) ≠ ub (R i) := fun he =>
            hcon.1 (hsp i _ (g ⟨R i, hR i⟩).2 he)
          show 1 ≤ ub (R i) - δ (R i) (g ⟨R i, hR i⟩)
          omega)
        (by
          have a1 := hub _ (hR j) _ (g ⟨R j, hR j⟩).2
          have a2 : δ (R j) (g ⟨R j, hR j⟩) ≠ ub (R j) := fun he =>
            hcon.2 (hsp j _ (g ⟨R j, hR j⟩).2 he)
          show 1 ≤ ub (R j) - δ (R j) (g ⟨R j, hR j⟩)
          omega)
      linarith
    obtain ⟨g, g1, g2⟩ := key T₁ h1
    obtain ⟨k, k1, k2⟩ := key T₂ h2'
    have : ∃ i, (g ⟨R i, hR i⟩ : ℕ) = C i ∧ (k ⟨R i, hR i⟩ : ℕ) = C i := by
      have a := g2 0 1 (by decide)
      have b := g2 0 2 (by decide)
      have c := g2 1 2 (by decide)
      have a' := k2 0 1 (by decide)
      have b' := k2 0 2 (by decide)
      have c' := k2 1 2 (by decide)
      by_contra hcon
      push Not at hcon
      have x0 := hcon 0
      have x1 := hcon 1
      have x2 := hcon 2
      tauto
    obtain ⟨i, i1, i2⟩ := this
    have e : g ⟨R i, hR i⟩ = k ⟨R i, hR i⟩ := Fin.ext (i1.trans i2.symm)
    have m1 := g1 ⟨R i, hR i⟩
    have m2 := k1 ⟨R i, hR i⟩
    rw [← e] at m2
    exact Set.disjoint_left.mp hd m1 m2
  · rintro ⟨⟨r, c, s⟩, -, -, hp⟩
    have key : ∀ j, σ j r = c := by
      intro j
      obtain ⟨r', hr'⟩ := hp _ (hT j)
      simp only [Prod.mk.injEq] at hr'
      obtain ⟨rfl, h3, -⟩ := hr'
      exact congrArg Fin.val h3
    exact hne r r.2 ⟨by rw [key, key], by rw [key, key], by rw [key, key]⟩

/-! ### The family

The square of order `n = n0 + 4 m` has cell `(r, c)` equal to `r + c + δ r c mod n`. In the first
`n0` rows `δ` is given by a finite table with `K` columns (`K` even), and to the right of the table
its last two columns are repeated. The remaining rows come in blocks of four; in odd columns
`δ = 2, 0, -2, 0` there, and `δ = 0` in even columns. -/

/-- The finite data of a family: number `n0` of head rows, width `K` of the table, the two places
`C1 < C2` where new columns are inserted, the table `D` of deltas (an empty row means zeros),
the four base transversals `T` (column in each row), and rows and columns of the special entries. -/
structure Data where
  n0 : ℕ
  K : ℕ
  C1 : ℕ
  C2 : ℕ
  D : List (List ℤ)
  T : List (List ℕ)
  R : List ℕ
  C : List ℕ

/-- Position in the table that column `c` refers to. -/
def Data.col (d : Data) (c : ℕ) : ℕ := if c < d.K then c else d.K - 2 + c % 2

/-- Delta in the head rows. -/
def Data.hd (d : Data) (r c : ℕ) : ℤ := (d.D.getD r []).getD (d.col c) 0

/-- Delta in the block rows; `q` is the row number counted from the first block row. -/
def bk (q c : ℕ) : ℤ :=
  if c % 2 = 1 then (if q % 4 = 0 then 2 else if q % 4 = 2 then -2 else 0) else 0

/-- Delta. -/
def Data.del (d : Data) (r c : ℕ) : ℤ := if r < d.n0 then d.hd r c else bk (r - d.n0) c

/-- Largest delta in row `r`. -/
def Data.ub (d : Data) (r : ℕ) : ℤ :=
  if r < d.n0 then (d.D.getD r []).foldl max 0 else if (r - d.n0) % 4 = 0 then 2 else 0

/-- Smallest delta in row `r`. -/
def Data.lb (d : Data) (r : ℕ) : ℤ :=
  if r < d.n0 then (d.D.getD r []).foldl min 0 else if (r - d.n0) % 4 = 2 then -2 else 0

/-- Column of the base transversal `j` in row `r`. -/
def Data.t (d : Data) (j r : ℕ) : ℕ := (d.T.getD j []).getD r 0

/-- Lifted symbol of the base transversal `j` in row `r`. -/
def Data.u (d : Data) (j r : ℕ) : ℤ :=
  r + d.t j r + d.hd r (d.t j r) + if d.t j r < d.C1 then (d.n0 : ℤ) else 0

/-- Column in row `r` of the extended transversal `j`. -/
def Data.sig (d : Data) (m j r : ℕ) : ℕ :=
  if r < d.n0 then
    d.t j r + (if d.C1 ≤ d.t j r then 2 * m else 0) + (if d.C2 ≤ d.t j r then 2 * m else 0)
  else
    (if (r - d.n0) % 2 = 0 then
      (if j = 3 then d.C2 + 2 * m + (d.C2 + (r - d.n0) % 4 / 2 + 1) % 2
        else d.C1 + (d.C1 + (r - d.n0) % 4 / 2 + 1) % 2)
      else (if j = 3 then d.C1 else d.C2 + 2 * m) + (if (r - d.n0) % 4 = 1 then 1 else 0))
    + 2 * (m - 1 - (r - d.n0) / 4)

/-- The finitely many facts about the data that are checked by computation. -/
structure Data.Good (d : Data) : Prop where
  b0 : d.K % 2 = 0 ∧ 2 ≤ d.K ∧ d.K + 6 ≤ d.n0 ∧ d.C1 < d.C2 ∧ d.C2 < d.n0 ∧ 28 ≤ d.n0 ∧
    d.n0 % 2 = 0 ∧ d.C2 = d.C1 + d.n0 / 2
  gen : ∀ r < d.n0, d.hd r d.K = 0 ∧
    (d.hd r (d.K + 1) = 0 ∨ d.hd r (d.K + 1) = 2 ∨ d.hd r (d.K + 1) = -2)
  bd : ∀ r < d.n0, ∀ c < d.K, d.lb r ≤ d.hd r c ∧ d.hd r c ≤ d.ub r ∧
    -3 ≤ d.hd r c ∧ d.hd r c ≤ 3
  row : ∀ r < d.n0, ∀ c < d.K + 8, ∀ c' < d.K + 8, (c : ℤ) + d.hd r c = c' + d.hd r c' → c = c'
  wrap : ∀ r < d.n0, ∀ c < 7, ∀ e < 7, e ≠ 0 → d.hd r (d.K + e % 2) - e ≠ c + d.hd r c
  colr : ∀ c < d.K, ∀ r < d.n0, 0 ≤ r + d.hd r c ∧ r + d.hd r c < d.n0 ∧
    ∀ r' < d.n0, (r : ℤ) + d.hd r c = r' + d.hd r' c → r = r'
  su : ∑ r ∈ Finset.range d.n0, d.ub r = (d.n0 / 2 : ℕ) + 1
  sl : -((d.n0 / 2 : ℕ) : ℤ) < ∑ r ∈ Finset.range d.n0, d.lb r
  sR : ∀ i < 3, d.R.getD i 0 < d.n0 ∧ ∀ i' < 3, d.R.getD i 0 = d.R.getD i' 0 → i = i'
  sC : ∀ i < 3, d.C.getD i 0 + 2 < d.K ∧
    ∀ c < d.K, d.hd (d.R.getD i 0) c = d.ub (d.R.getD i 0) → c = d.C.getD i 0
  tr : ∀ j < 4, ∀ r < d.n0, d.t j r < d.n0 ∧ d.C2 ≤ d.u j r ∧ d.u j r < d.C2 + d.n0 ∧
    ((d.C1 ≤ d.t j r ∧ d.t j r < d.C2) ↔ d.u j r < d.C1 + d.n0) ∧
    (∀ r' < d.n0, d.t j r = d.t j r' → r = r') ∧ (∀ r' < d.n0, d.u j r = d.u j r' → r = r')
  per : ∀ j < 4, ∀ r < d.n0, ∀ c < d.K + 2,
    d.C1 ≤ d.t j r ∧ d.t j r ≤ c ∧ c % 2 = d.t j r % 2 → d.hd r c = d.hd r (d.t j r)
  ne : ∀ r < d.n0, ¬ (d.t 0 r = d.t 1 r ∧ d.t 0 r = d.t 2 r ∧ d.t 0 r = d.t 3 r)

variable {d : Data}

theorem hd_red (g : d.Good) (r c : ℕ) (hc : d.K ≤ c) : d.hd r c = d.hd r (d.K + c % 2) := by
  have h : d.col c = d.col (d.K + c % 2) := by
    have := g.b0
    unfold Data.col
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  unfold Data.hd
  rw [h]

theorem hd_col (g : d.Good) (r c : ℕ) : ∃ c' < d.K, d.hd r c = d.hd r c' ∧
    (∀ r', d.hd r' c = d.hd r' c') ∧ (c < d.K ∧ c' = c ∨ d.K ≤ c ∧ d.K ≤ c' + 2) := by
  have := g.b0
  have h : ∀ r', d.hd r' c = d.hd r' (d.col c) := by
    intro r'
    have : d.col (d.col c) = d.col c := by unfold Data.col; split_ifs <;> omega
    unfold Data.hd
    rw [this]
  refine ⟨d.col c, ?_, h r, h, ?_⟩
  · unfold Data.col; split_ifs <;> omega
  · unfold Data.col; split_ifs <;> omega

theorem hd_even (g : d.Good) (r c : ℕ) (hr : r < d.n0) (hc : d.K ≤ c) :
    c % 2 = 0 ∧ d.hd r c = 0 ∨
    c % 2 = 1 ∧ (d.hd r c = 0 ∨ d.hd r c = 2 ∨ d.hd r c = -2) := by
  have h := hd_red g r c hc
  have g1 := g.gen r hr
  rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;> rw [h2] at h
  · left; exact ⟨h2, by rw [h]; exact g1.1⟩
  · right; refine ⟨h2, ?_⟩; rw [h]; exact g1.2

theorem hd_bd (g : d.Good) (r c : ℕ) (hr : r < d.n0) : d.lb r ≤ d.hd r c ∧ d.hd r c ≤ d.ub r ∧
    -3 ≤ d.hd r c ∧ d.hd r c ≤ 3 := by
  obtain ⟨c', h1, h2, -⟩ := hd_col g r c
  rw [h2]; exact g.bd r hr c' h1

/-- A multiple of `n` that is smaller than `2 n` in absolute value. -/
theorem dvd_small (n x : ℤ) (h : n ∣ x) (h1 : x < 2 * n) (h2 : -(2 * n) < x) :
    x = 0 ∨ x = n ∨ x = -n := by
  obtain ⟨k, rfl⟩ := h
  have hn : 0 < n := by linarith
  have a1 : k < 2 := by
    by_contra hk; push Not at hk; nlinarith
  have a2 : -2 < k := by
    by_contra hk; push Not at hk; nlinarith
  have : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases this with rfl | rfl | rfl <;> simp

theorem row_le (g : d.Good) (m r c c' : ℕ) (hr : r < d.n0) (hc : c < d.n0 + 4 * m)
    (hc' : c' < d.n0 + 4 * m) (h : ((d.n0 + 4 * m : ℕ) : ℤ) ∣ (c + d.hd r c) - (c' + d.hd r c')) :
    c = c' := by
  have g0 := g.b0
  have b1 := (hd_bd g r c hr).2.2
  have b2 := (hd_bd g r c' hr).2.2
  have wr : ∀ a b : ℕ, a < d.n0 + 4 * m → b < d.n0 + 4 * m →
      (a : ℤ) + d.hd r a = b + d.hd r b + (d.n0 + 4 * m : ℕ) → False := by
    intro a b ha hb hab
    have b1 := (hd_bd g r a hr).2.2
    have b2 := (hd_bd g r b hr).2.2
    have h1 := hd_red g r a (by omega)
    obtain ⟨e, he⟩ : ∃ e, a + e = d.n0 + 4 * m := ⟨d.n0 + 4 * m - a, by omega⟩
    have h2 : a % 2 = e % 2 := by omega
    rw [h2] at h1
    exact g.wrap r hr b (by omega) e (by omega) (by omega) (by omega)
  rcases dvd_small _ _ h (by push_cast; omega) (by push_cast; omega) with h | h | h
  · by_cases h1 : c < d.K + 8 ∧ c' < d.K + 8
    · exact g.row r hr c h1.1 c' h1.2 (by omega)
    · have e1 := hd_even g r c hr (by omega)
      have e2 := hd_even g r c' hr (by omega)
      have a1 := hd_red g r c (by omega)
      have a2 := hd_red g r c' (by omega)
      have h3 : c % 2 = c' % 2 := by omega
      rw [h3, ← a2] at a1
      omega
  · exact (wr c c' hc hc' (by omega)).elim
  · exact (wr c' c hc' hc (by omega)).elim

theorem row_bk (n q c c' : ℕ) (hn : 28 ≤ n) (hn2 : n % 2 = 0) (hc : c < n) (hc' : c' < n)
    (h : (n : ℤ) ∣ (c + bk q c) - (c' + bk q c')) : c = c' := by
  have b : ∀ x, x % 2 = 0 ∧ bk q x = 0 ∨ x % 2 = 1 ∧ bk q x = bk q 1 := by
    intro x
    unfold bk
    split_ifs <;> omega
  have b3 : bk q 1 = 0 ∨ bk q 1 = 2 ∨ bk q 1 = -2 := by
    unfold bk; split_ifs <;> omega
  have b1 := b c
  have b2 := b c'
  rcases dvd_small _ _ h (by omega) (by omega) with h | h | h <;> omega

theorem bk_row (q c : ℕ) : ∃ x : ℕ, (q : ℤ) + bk q c = x ∧ x / 4 = q / 4 ∧
    ∀ q' : ℕ, (q' : ℤ) + bk q' c = x → q' = q := by
  have b : ∀ q, c % 2 = 1 ∧ (q % 4 = 0 ∧ bk q c = 2 ∨ q % 4 = 1 ∧ bk q c = 0 ∨
      q % 4 = 2 ∧ bk q c = -2 ∨ q % 4 = 3 ∧ bk q c = 0) ∨ c % 2 = 0 ∧ bk q c = 0 := by
    intro q; unfold bk; split_ifs <;> omega
  have b1 := b q
  refine ⟨((q : ℤ) + bk q c).toNat, by omega, by omega, ?_⟩
  intro q' h
  have b2 := b q'
  omega

theorem col_inj (g : d.Good) (m c r r' : ℕ) (hr : r < d.n0 + 4 * m) (hr' : r' < d.n0 + 4 * m)
    (h : ((d.n0 + 4 * m : ℕ) : ℤ) ∣ (r + d.del r c) - (r' + d.del r' c)) : r = r' := by
  have key : ∀ r < d.n0 + 4 * m, 0 ≤ (r : ℤ) + d.del r c ∧ (r : ℤ) + d.del r c < d.n0 + 4 * m ∧
      (r < d.n0 ↔ (r : ℤ) + d.del r c < d.n0) := by
    intro r hr
    unfold Data.del
    split_ifs with h1
    · obtain ⟨c', h2, h3, -⟩ := hd_col g r c
      have := g.colr c' h2 r h1
      rw [h3]; omega
    · obtain ⟨x, h2, h3, -⟩ := bk_row (r - d.n0) c
      omega
  have k1 := key r hr
  have k2 := key r' hr'
  have h0 : (r : ℤ) + d.del r c = r' + d.del r' c := by
    rcases dvd_small _ _ h (by push_cast; omega) (by push_cast; omega) with h | h | h <;>
      push_cast at h <;> omega
  unfold Data.del at h0 k1 k2
  by_cases h1 : r < d.n0
  · have h2 : r' < d.n0 := by unfold Data.del at key; rw [ite_eq_left h1] at h0 k1; omega
    rw [ite_eq_left h1, ite_eq_left h2] at h0
    obtain ⟨c', h3, -, h4, -⟩ := hd_col g r c
    rw [h4 r, h4 r'] at h0
    exact (g.colr c' h3 r h1).2.2 r' h2 h0
  · have h2 : ¬ r' < d.n0 := by rw [ite_eq_right h1] at h0 k1; omega
    rw [ite_eq_right h1, ite_eq_right h2] at h0
    obtain ⟨x, h3, -, h4⟩ := bk_row (r' - d.n0) c
    have := h4 (r - d.n0) (by omega)
    omega

theorem sum_ub (g : d.Good) (m : ℕ) :
    ∑ r ∈ Finset.range (d.n0 + 4 * m), d.ub r = (d.n0 / 2 + 2 * m : ℕ) + 1 := by
  induction m with
  | zero => simpa using g.su
  | succ m ih =>
    have e : d.n0 + 4 * (m + 1) = d.n0 + 4 * m + 1 + 1 + 1 + 1 := by ring
    have a : ∀ i < 4, d.ub (d.n0 + 4 * m + i) = if i = 0 then 2 else 0 := by
      intro i hi
      unfold Data.ub
      rw [ite_eq_right (by omega)]
      split_ifs <;> omega
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have a0 := a 0 (by omega)
    have a1 := a 1 (by omega)
    have a2 := a 2 (by omega)
    have a3 := a 3 (by omega)
    simp only [add_zero] at a0 a1 a2 a3 ⊢
    rw [a0, a1, a2, a3]
    push_cast
    ring

theorem sum_lb (g : d.Good) (m : ℕ) :
    -((d.n0 / 2 + 2 * m : ℕ) : ℤ) < ∑ r ∈ Finset.range (d.n0 + 4 * m), d.lb r := by
  induction m with
  | zero => simpa using g.sl
  | succ m ih =>
    have e : d.n0 + 4 * (m + 1) = d.n0 + 4 * m + 1 + 1 + 1 + 1 := by ring
    have a : ∀ i < 4, d.lb (d.n0 + 4 * m + i) = if i = 2 then -2 else 0 := by
      intro i hi
      unfold Data.lb
      rw [ite_eq_right (by omega)]
      split_ifs <;> omega
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have a0 := a 0 (by omega)
    have a1 := a 1 (by omega)
    have a2 := a 2 (by omega)
    have a3 := a 3 (by omega)
    simp only [add_zero] at a0 a1 a2 a3 ih ⊢
    rw [a0, a1, a2, a3]
    push_cast at ih ⊢
    linarith

/-- The data of the extended transversals in the head rows. -/
theorem sig_head (g : d.Good) (m j r : ℕ) (hj : j < 4) (hr : r < d.n0) :
    d.del r (d.sig m j r) = d.hd r (d.t j r) := by
  have g0 := g.b0
  unfold Data.del
  rw [ite_eq_left hr]
  have hs : d.t j r ≤ d.sig m j r ∧ d.sig m j r % 2 = d.t j r % 2 ∧
      (d.t j r < d.C1 → d.sig m j r = d.t j r) := by
    unfold Data.sig
    rw [ite_eq_left hr]
    split_ifs <;> omega
  obtain ⟨h1, h2, h3⟩ := hs
  by_cases h4 : d.t j r < d.C1
  · rw [h3 h4]
  · by_cases h5 : d.sig m j r < d.K
    · exact g.per j hj r hr _ (by omega) ⟨by omega, h1, h2⟩
    · by_cases h6 : d.t j r < d.K
      · rw [hd_red g r _ (by omega)]
        exact g.per j hj r hr _ (by omega) ⟨by omega, by omega, by omega⟩
      · rw [hd_red g r _ (by omega), hd_red g r (d.t j r) (by omega), h2]

/-- Lifted symbols of the extended transversals: congruent to the symbol modulo `n`, and lying in
an interval of length `n`. -/
def Data.lift (d : Data) (m j r : ℕ) : ℤ :=
  if r < d.n0 then d.u j r + (if d.u j r < d.C1 + d.n0 then 2 * (m : ℤ) else 4 * m)
  else (if (j = 3 ↔ (r - d.n0) % 2 = 0) then (d.C2 : ℤ) else d.C1 + d.n0 + 2 * m)
    + 2 * ((r - d.n0) / 4 : ℕ)
    + (if (r - d.n0) % 2 = 0 then
        (((if j = 3 then d.C2 else d.C1) + (r - d.n0) % 4 / 2 + 1) % 2 : ℕ)
        else ((r - d.n0) % 4 / 2 : ℕ))

theorem lift_block (g : d.Good) (m j r : ℕ) (hr : r < d.n0 + 4 * m) (hr0 : ¬ r < d.n0) :
    d.sig m j r < d.n0 + 4 * m ∧
    ((d.n0 + 4 * m : ℕ) : ℤ) ∣ (r + d.sig m j r + d.del r (d.sig m j r)) - d.lift m j r := by
  have g0 := g.b0
  obtain ⟨q, rfl⟩ : ∃ q, r = d.n0 + q := ⟨r - d.n0, by omega⟩
  obtain ⟨i, k, rfl, hk⟩ : ∃ i k, q = 4 * i + k ∧ k < 4 := ⟨q / 4, q % 4, by omega, by omega⟩
  have e1 : (4 * i + k) / 4 = i := by omega
  have e2 : (4 * i + k) % 4 = k := by omega
  have e3 : (4 * i + k) % 2 = k % 2 := by omega
  have hc : d.sig m j (d.n0 + (4 * i + k)) = (if k % 2 = 0 then
      (if j = 3 then d.C2 + 2 * m + (d.C2 + k / 2 + 1) % 2
        else d.C1 + (d.C1 + k / 2 + 1) % 2)
      else (if j = 3 then d.C1 else d.C2 + 2 * m) + (if k = 1 then 1 else 0))
    + 2 * (m - 1 - i) := by
    unfold Data.sig
    rw [ite_eq_right hr0, Nat.add_sub_cancel_left, e1, e2, e3]
  have hl : d.lift m j (d.n0 + (4 * i + k)) =
      (if (j = 3 ↔ k % 2 = 0) then (d.C2 : ℤ) else d.C1 + d.n0 + 2 * m)
    + 2 * (i : ℕ)
    + (if k % 2 = 0 then (((if j = 3 then d.C2 else d.C1) + k / 2 + 1) % 2 : ℕ)
        else (k / 2 : ℕ)) := by
    unfold Data.lift
    rw [ite_eq_right hr0, Nat.add_sub_cancel_left, e1, e2, e3]
  have hd : ∀ c, d.del (d.n0 + (4 * i + k)) c =
      if c % 2 = 1 then (if k = 0 then 2 else if k = 2 then -2 else 0) else 0 := by
    intro c
    unfold Data.del bk
    rw [ite_eq_right hr0, Nat.add_sub_cancel_left, e2]
  rw [hl, hd]
  generalize d.sig m j (d.n0 + (4 * i + k)) = c at *
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  by_cases hj : j = 3
  · rcases hk' with rfl | rfl | rfl | rfl <;> simp [hj] at hc ⊢
    · refine ⟨by omega, 1, ?_⟩
      rw [ite_eq_left (by omega)]; omega
    · refine ⟨by omega, 0, ?_⟩
      omega
    · refine ⟨by omega, 1, ?_⟩
      rw [ite_eq_right (by omega)]; omega
    · refine ⟨by omega, 0, ?_⟩
      omega
  · rcases hk' with rfl | rfl | rfl | rfl <;> simp [hj] at hc ⊢
    · refine ⟨by omega, 0, ?_⟩
      rw [ite_eq_left (by omega)]; omega
    · refine ⟨by omega, 1, ?_⟩
      omega
    · refine ⟨by omega, 0, ?_⟩
      rw [ite_eq_right (by omega)]; omega
    · refine ⟨by omega, 1, ?_⟩
      omega

theorem lift_head (g : d.Good) (m j r : ℕ) (hj : j < 4) (hr0 : r < d.n0) :
    d.sig m j r < d.n0 + 4 * m ∧
    ((d.n0 + 4 * m : ℕ) : ℤ) ∣ (r + d.sig m j r + d.del r (d.sig m j r)) - d.lift m j r := by
  have g0 := g.b0
  obtain ⟨t1, t2, t3, t4, -⟩ := g.tr j hj r hr0
  rw [sig_head g m j r hj hr0]
  have hu : d.u j r = r + d.t j r + d.hd r (d.t j r) +
      if d.t j r < d.C1 then (d.n0 : ℤ) else 0 := rfl
  unfold Data.lift Data.sig
  rw [ite_eq_left hr0, ite_eq_left hr0]
  generalize d.u j r = u at *
  generalize d.hd r (d.t j r) = x at *
  generalize d.t j r = t at *
  refine ⟨by split_ifs <;> omega, ?_⟩
  by_cases h1 : t < d.C1
  · rw [ite_eq_left h1] at hu
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨-1, by push_cast; omega⟩
  · rw [ite_eq_right h1] at hu
    refine ⟨0, ?_⟩
    by_cases h2 : t < d.C2
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; omega
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; omega

theorem lift_window (g : d.Good) (m j r : ℕ) (hj : j < 4) (hr : r < d.n0 + 4 * m) :
    d.C2 ≤ d.lift m j r ∧ d.lift m j r < d.C2 + d.n0 + 4 * m := by
  have g0 := g.b0
  by_cases hr0 : r < d.n0
  · obtain ⟨t1, t2, t3, -⟩ := g.tr j hj r hr0
    unfold Data.lift
    rw [ite_eq_left hr0]
    split_ifs <;> omega
  · unfold Data.lift
    rw [ite_eq_right hr0]
    split_ifs <;> omega

theorem lift_inj (g : d.Good) (m j r r' : ℕ) (hj : j < 4) (hr : r < d.n0 + 4 * m)
    (hr' : r' < d.n0 + 4 * m) (h : d.lift m j r = d.lift m j r') : r = r' := by
  have g0 := g.b0
  have hb : ∀ s, s < d.n0 + 4 * m → ¬ s < d.n0 →
      ((d.C2 : ℤ) ≤ d.lift m j s ∧ d.lift m j s < d.C2 + 2 * m) ∨
      ((d.C1 + d.n0 + 2 * m : ℤ) ≤ d.lift m j s ∧ d.lift m j s < d.C1 + d.n0 + 4 * m) := by
    intro s hs hs0
    unfold Data.lift
    rw [ite_eq_right hs0]
    split_ifs <;> omega
  have hh : ∀ s, s < d.n0 →
      ((d.C2 + 2 * m : ℤ) ≤ d.lift m j s ∧ d.lift m j s < d.C1 + d.n0 + 2 * m ∧
        d.lift m j s = d.u j s + 2 * m) ∨
      ((d.C1 + d.n0 + 4 * m : ℤ) ≤ d.lift m j s ∧ d.lift m j s = d.u j s + 4 * m) := by
    intro s hs0
    obtain ⟨t1, t2, t3, -⟩ := g.tr j hj s hs0
    unfold Data.lift
    rw [ite_eq_left hs0]
    split_ifs <;> omega
  by_cases h1 : r < d.n0 <;> by_cases h2 : r' < d.n0
  · have a1 := hh r h1
    have a2 := hh r' h2
    exact (g.tr j hj r h1).2.2.2.2.2 r' h2 (by omega)
  · have a1 := hh r h1
    have a2 := hb r' hr' h2
    omega
  · have a1 := hb r hr h1
    have a2 := hh r' h2
    omega
  · unfold Data.lift at h
    rw [ite_eq_right h1, ite_eq_right h2] at h
    by_cases hj3 : j = 3
    · simp only [hj3, true_iff, ite_true] at h
      split_ifs at h <;> omega
    · simp only [hj3, false_iff, ite_false] at h
      split_ifs at h <;> omega

theorem sig_inj (g : d.Good) (m j r r' : ℕ) (hj : j < 4) (hr : r < d.n0 + 4 * m)
    (hr' : r' < d.n0 + 4 * m) (h : d.sig m j r = d.sig m j r') : r = r' := by
  have g0 := g.b0
  have hb : ∀ s, s < d.n0 + 4 * m → ¬ s < d.n0 →
      (d.C1 ≤ d.sig m j s ∧ d.sig m j s < d.C1 + 2 * m) ∨
      (d.C2 + 2 * m ≤ d.sig m j s ∧ d.sig m j s < d.C2 + 4 * m) := by
    intro s hs hs0
    unfold Data.sig
    rw [ite_eq_right hs0]
    split_ifs <;> omega
  have hh : ∀ s, s < d.n0 →
      (d.sig m j s < d.C1 ∧ d.sig m j s = d.t j s) ∨
      (d.C1 + 2 * m ≤ d.sig m j s ∧ d.sig m j s < d.C2 + 2 * m ∧
        d.sig m j s = d.t j s + 2 * m) ∨
      (d.C2 + 4 * m ≤ d.sig m j s ∧ d.sig m j s = d.t j s + 4 * m) := by
    intro s hs0
    unfold Data.sig
    rw [ite_eq_left hs0]
    split_ifs <;> omega
  by_cases h1 : r < d.n0 <;> by_cases h2 : r' < d.n0
  · have a1 := hh r h1
    have a2 := hh r' h2
    exact (g.tr j hj r h1).2.2.2.2.1 r' h2 (by omega)
  · have a1 := hh r h1
    have a2 := hb r' hr' h2
    omega
  · have a1 := hb r hr h1
    have a2 := hh r' h2
    omega
  · unfold Data.sig at h
    rw [ite_eq_right h1, ite_eq_right h2] at h
    by_cases hj3 : j = 3
    · simp only [hj3, ite_true] at h
      split_ifs at h <;> omega
    · simp only [hj3, ite_false] at h
      split_ifs at h <;> omega

/-- Good data give a square for every order `n0 + 4 m`. -/
theorem family (g : d.Good) (m : ℕ) :
    ∃ L : Fin (d.n0 + 4 * m) → Fin (d.n0 + 4 * m) → Fin (d.n0 + 4 * m),
      IsLatinSquare L ∧ (∃ T, IsTransversal L T) ∧
      (∀ T₁ T₂, IsTransversal L T₁ → IsTransversal L T₂ → ¬ Disjoint T₁ T₂) ∧
      ¬ ∃ e, IsPinned L e := by
  have g0 := g.b0
  have bkb : ∀ r c, ¬ r < d.n0 → d.lb r ≤ bk (r - d.n0) c ∧ bk (r - d.n0) c ≤ d.ub r := by
    intro r c h
    unfold Data.lb Data.ub bk
    rw [ite_eq_right h, ite_eq_right h]
    split_ifs <;> omega
  refine criterion d.del (d.n0 + 4 * m) (d.n0 / 2 + 2 * m) (by omega) (by omega) ?_ ?_
    d.ub d.lb ?_ ?_ (sum_ub g m) (sum_lb g m)
    (fun i => d.R.getD i 0) (fun i => d.C.getD i 0) ?_ ?_ ?_
    (fun j r => d.sig m j r) ?_ ?_ ?_ ?_
  · intro r hr c hc c' hc' h
    by_cases h1 : r < d.n0
    · unfold Data.del at h
      rw [ite_eq_left h1, ite_eq_left h1] at h
      exact row_le g m r c c' h1 hc hc' h
    · unfold Data.del at h
      rw [ite_eq_right h1, ite_eq_right h1] at h
      exact row_bk _ _ c c' (by omega) (by omega) hc hc' h
  · intro c _ r hr r' hr' h
    exact col_inj g m c r r' hr hr' h
  · intro r _ c _
    unfold Data.del
    split_ifs with h1
    · exact (hd_bd g r c h1).2.1
    · exact (bkb r c h1).2
  · intro r _ c _
    unfold Data.del
    split_ifs with h1
    · exact (hd_bd g r c h1).1
    · exact (bkb r c h1).1
  · intro i
    have := (g.sR i i.2).1
    show d.R.getD i 0 < _
    omega
  · intro i i' h
    exact Fin.ext ((g.sR i i.2).2 i' i'.2 h)
  · intro i c _ h
    have h1 := (g.sR i i.2).1
    unfold Data.del at h
    simp only [ite_eq_left h1] at h
    obtain ⟨c', h2, h3, -, h4⟩ := hd_col g (d.R.getD i 0) c
    obtain ⟨h5, h6⟩ := g.sC i i.2
    have := h6 c' h2 (by rw [← h3]; exact h)
    show c = d.C.getD i 0
    omega
  · intro j r hr
    by_cases h : r < d.n0
    · exact (lift_head g m j r j.2 h).1
    · exact (lift_block g m j r hr h).1
  · intro j r hr r' hr' h
    exact sig_inj g m j r r' j.2 hr hr' h
  · intro j r hr r' hr' h
    apply lift_inj g m j r r' j.2 hr hr'
    have e : ∀ r, r < d.n0 + 4 * m → ((d.n0 + 4 * m : ℕ) : ℤ) ∣
        (r + d.sig m j r + d.del r (d.sig m j r)) - d.lift m j r := by
      intro r hr
      by_cases h : r < d.n0
      · exact (lift_head g m j r j.2 h).2
      · exact (lift_block g m j r hr h).2
    have h3 : ((d.n0 + 4 * m : ℕ) : ℤ) ∣ d.lift m j r - d.lift m j r' := by
      have := dvd_add (dvd_sub h (e r hr)) (e r' hr')
      convert this using 1
      ring
    have w1 := lift_window g m j r j.2 hr
    have w2 := lift_window g m j r' j.2 hr'
    rcases dvd_small _ _ h3 (by push_cast; omega) (by push_cast; omega) with h | h | h <;>
      push_cast at h <;> omega
  · intro r hr
    show ¬ (d.sig m 0 r = d.sig m 1 r ∧ d.sig m 0 r = d.sig m 2 r ∧ d.sig m 0 r = d.sig m 3 r)
    by_cases h : r < d.n0
    · rintro ⟨h1, h2, h3⟩
      have key : ∀ j, d.sig m 0 r = d.sig m j r → d.t 0 r = d.t j r := by
        intro j hj
        unfold Data.sig at hj
        rw [ite_eq_left h, ite_eq_left h] at hj
        split_ifs at hj <;> omega
      exact g.ne r h ⟨key 1 h1, key 2 h2, key 3 h3⟩
    · rintro ⟨-, -, h3⟩
      unfold Data.sig at h3
      rw [ite_eq_right h, ite_eq_right h] at h3
      simp only [ite_true, show ¬ (0 = 3) by omega, ite_false] at h3
      split_ifs at h3 <;> omega

/-- The data for the orders `28 + 4 m`. -/
def data28 : Data where
  n0 := 28
  K := 18
  C1 := 10
  C2 := 24
  D := [
    [0, 2, 0, 2, 0, 2, 0, 3, 0, 0, 1, 3, 0, 0, 3, 0, 0, 2],
    [0, 2, 0, 2, 0, 2, 0, 1, 1, 1, 2, 0, 1, 2, 0, 2, 0, 2],
    [0, -2, 0, -2, 0, -2, 0, -2, -1, 1, -2, -2, -1, 0, -2, -1, 0, -2],
    [0, -2, 0, -2, 0, -2, 0, -2, 0, -2, -1, -1, 0, -2, -1, -1, 0, -2],
    [],
    [],
    [],
    [0, 2, 0, 2, 0, 1, 1, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2],
    [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2],
    [],
    [0, 3, 0, 0, 1, 3, 0, 0, 3, 0, 0, 2, 0, 2, 0, 2, 0, 2],
    [0, 1, 1, 1, 2, 0, 1, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2],
    [0, -2, -1, 1, -2, -2, -1, 0, -2, -1, 0, -2, 0, -2, 0, -2, 0, -2],
    [0, -2, 0, -2, -1, -1, 0, -2, -1, -1, 0, -2, 0, -2, 0, -2, 0, -2],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  T := [
    [7, 23, 22, 8, 9, 20, 6, 21, 5, 18, 19, 1, 17, 3, 14, 4, 2, 16, 26, 13, 15, 27, 12, 0, 25, 11, 24, 10],
    [7, 23, 9, 22, 20, 6, 8, 21, 19, 4, 18, 5, 15, 3, 2, 16, 17, 26, 14, 27, 1, 13, 0, 25, 11, 12, 10, 24],
    [7, 21, 9, 22, 23, 6, 20, 19, 5, 8, 3, 1, 15, 18, 16, 4, 17, 27, 14, 2, 26, 13, 0, 25, 11, 12, 10, 24],
    [23, 21, 9, 8, 6, 22, 7, 17, 5, 20, 18, 1, 19, 3, 16, 4, 15, 27, 14, 2, 26, 13, 0, 25, 11, 12, 10, 24]]
  R := [2, 8, 13]
  C := [9, 5, 3]

/-- The data for the orders `30 + 4 m`. -/
def data30 : Data where
  n0 := 30
  K := 16
  C1 := 12
  C2 := 27
  D := [
    [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2],
    [],
    [0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2],
    [],
    [0, 2, 0, 2, 0, 3, 0, 0, 1, 3, 0, 0, 3, 0, 0, 2],
    [0, 2, 0, 2, 0, 1, 1, 1, 2, 0, 1, 2, 0, 2, 0, 2],
    [0, -2, 0, -2, 0, -2, -1, 1, -2, -2, -1, 0, -2, -1, 0, -2],
    [0, -2, 0, -2, 0, -2, 0, -2, -1, -1, 0, -2, -1, -1, 0, -2],
    [],
    [],
    [],
    [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2],
    [],
    [0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2],
    [],
    [0, 2, 0, 1, 1, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2],
    [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2],
    [0, 1, 1, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2],
    [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  T := [
    [25, 11, 26, 10, 9, 8, 24, 22, 6, 23, 7, 21, 19, 20, 4, 5, 3, 2, 15, 1, 18, 16, 17, 0, 12, 29, 14, 28, 13, 27],
    [25, 11, 26, 10, 9, 8, 7, 22, 23, 24, 20, 19, 5, 6, 4, 17, 21, 18, 3, 1, 16, 29, 2, 15, 28, 0, 13, 14, 12, 27],
    [11, 26, 10, 25, 9, 23, 7, 24, 21, 6, 8, 19, 5, 20, 22, 17, 3, 4, 29, 16, 18, 2, 15, 1, 28, 0, 13, 14, 12, 27],
    [25, 11, 26, 10, 23, 8, 7, 24, 9, 21, 6, 19, 22, 20, 4, 5, 3, 18, 29, 1, 16, 2, 17, 15, 13, 0, 14, 27, 28, 12]]
  R := [6, 16, 19]
  C := [7, 3, 1]

theorem good28 : data28.Good := by
  constructor <;> decide +kernel

theorem good30 : data30.Good := by
  constructor <;> decide +kernel

theorem solution : Statement := by
  intro n hn he
  obtain ⟨k, rfl⟩ := he
  rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩
  · obtain ⟨m, hm⟩ : ∃ m, 2 * a + 2 * a = 28 + 4 * m := ⟨a - 7, by omega⟩
    rw [hm]; exact family good28 m
  · obtain ⟨m, hm⟩ : ∃ m, 2 * a + 1 + (2 * a + 1) = 30 + 4 * m := ⟨a - 7, by omega⟩
    rw [hm]; exact family good30 m

end Swarm
