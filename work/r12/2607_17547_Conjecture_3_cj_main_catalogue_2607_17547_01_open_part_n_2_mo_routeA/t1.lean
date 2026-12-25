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
    simp only [entries, Set.mem_setOf_eq] at this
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
    rw [← hh] at h5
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

end Swarm
