import Mathlib

namespace Swarm

open Finset

/-- The set of symbols occurring in row `i` of an `r × c` array `A` on the symbol set `Fin v`. -/
def rowSet {r c v : ℕ} (A : Fin r → Fin c → Fin v) (i : Fin r) : Finset (Fin v) :=
  univ.image (fun j => A i j)

/-- The set of symbols occurring in column `j` of an `r × c` array `A`. -/
def colSet {r c v : ℕ} (A : Fin r → Fin c → Fin v) (j : Fin c) : Finset (Fin v) :=
  univ.image (fun i => A i j)

/-- The transpose of an `r × c` array: the `c × r` array with rows and columns exchanged. -/
def transpose {r c v : ℕ} (A : Fin r → Fin c → Fin v) : Fin c → Fin r → Fin v :=
  fun j i => A i j

/-- Definition 2.5: an `(r × c, v)`-triple array is an `r × c` array on `v` symbols that is
binary (no symbol is repeated in a row or in a column), equireplicate (every symbol occurs the
same number `e` of times), and such that, for some integers `lrc`, `lrr`, `lcc`,
(RC) any row and column have `lrc` common symbols,
(RR) any two distinct rows have `lrr` common symbols,
(CC) any two distinct columns have `lcc` common symbols. -/
structure IsTripleArray {r c v : ℕ} (A : Fin r → Fin c → Fin v) : Prop where
  row_binary : ∀ i, Function.Injective (fun j => A i j)
  col_binary : ∀ j, Function.Injective (fun i => A i j)
  equireplicate : ∃ e : ℕ, ∀ x : Fin v,
    (univ.filter (fun p : Fin r × Fin c => A p.1 p.2 = x)).card = e
  rc : ∃ lrc : ℕ, ∀ i j, (rowSet A i ∩ colSet A j).card = lrc
  rr : ∃ lrr : ℕ, ∀ i s, i ≠ s → (rowSet A i ∩ rowSet A s).card = lrr
  cc : ∃ lcc : ℕ, ∀ j t, j ≠ t → (colSet A j ∩ colSet A t).card = lcc

/-- Definition 5.8: an `(r × c, v)`-quad array is an `(r × c, v)`-triple array such that, for some
integer `lrrc`, (RRC) any triple of two distinct rows and a column shares `lrrc` common symbols. -/
structure IsQuadArray {r c v : ℕ} (A : Fin r → Fin c → Fin v) : Prop
    extends IsTripleArray A where
  rrc : ∃ lrrc : ℕ, ∀ i s j, i ≠ s →
    (rowSet A i ∩ rowSet A s ∩ colSet A j).card = lrrc

/-- Question 9.6 of "Resolvable Triple Arrays" (arXiv:2512.08681) asks: "Can the transpose of a
quad array also be a quad array?" This is the negative answer. As in the paper (Section 2.3),
arrays are non-trivial, that is `max(r, c) < v < rc`: no non-trivial quad array has a transpose
that is also a quad array. -/
def Statement : Prop :=
  ∀ (r c v : ℕ) (A : Fin r → Fin c → Fin v), max r c < v → v < r * c →
    IsQuadArray A → ¬ IsQuadArray (transpose A)

/-- One orientation: the two divisibility conditions force `gcd(r, e) < gcd(c, e)`. -/
theorem gcd_lt {r c e : ℕ} (he : 2 ≤ e) (hr : e < r)
    (h1 : (r - 1) ∣ c * (e - 1)) (h2 : (r - 1) ∣ e * (e - 1)) :
    Nat.gcd r e < Nat.gcd c e := by
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2
  have hg : a ∣ Nat.gcd c (d + 1) * d := by
    rw [← Nat.gcd_mul_right]; exact Nat.dvd_gcd h1 h2
  obtain ⟨k, hk⟩ := hg
  have hgpos : 0 < Nat.gcd c (d + 1) := Nat.gcd_pos_of_pos_right _ (by omega)
  set g := Nat.gcd c (d + 1) with hgdef
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      have : 0 < g * d := Nat.mul_pos hgpos (by omega)
      omega
    · exact h
  have hkg : k < g := by
    by_contra hcon
    push Not at hcon
    have : a * g ≤ a * k := Nat.mul_le_mul_left _ hcon
    have h3 : (d + 1) * g ≤ a * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hd1 : ((Nat.gcd (a + 1) (d + 1) : ℕ) : ℤ) ∣ (a : ℤ) + 1 := by
    exact_mod_cast Nat.gcd_dvd_left (a + 1) (d + 1)
  have hd2 : ((Nat.gcd (a + 1) (d + 1) : ℕ) : ℤ) ∣ (d : ℤ) + 1 := by
    exact_mod_cast Nat.gcd_dvd_right (a + 1) (d + 1)
  have hkZ : (g : ℤ) * d = a * k := by exact_mod_cast hk
  have hdiv : ((Nat.gcd (a + 1) (d + 1) : ℕ) : ℤ) ∣ (g : ℤ) - k := by
    have : (g : ℤ) - k = g * ((d : ℤ) + 1) - k * ((a : ℤ) + 1) := by linarith
    rw [this]
    exact dvd_sub (Dvd.dvd.mul_left hd2 _) (Dvd.dvd.mul_left hd1 _)
  have := Int.le_of_dvd (by omega) hdiv
  omega

/-- The arithmetic form suggested in the paper: no parameter set with `2 ≤ e < r, c` is
admissible for quad arrays in both orientations. -/
theorem no_params {r c e : ℕ} (he : 2 ≤ e) (hr : e < r) (hc : e < c)
    (h1 : (r - 1) ∣ c * (e - 1)) (h2 : (r - 1) ∣ e * (e - 1))
    (h3 : (c - 1) ∣ r * (e - 1)) (h4 : (c - 1) ∣ e * (e - 1)) : False :=
  lt_asymm (gcd_lt he hr h1 h2) (gcd_lt he hc h3 h4)

section counting

variable {r c v : ℕ} {A : Fin r → Fin c → Fin v}

theorem card_rowSet (h : ∀ i, Function.Injective (fun j => A i j)) (i : Fin r) :
    (rowSet A i).card = c := by
  unfold rowSet
  rw [card_image_of_injective _ (h i)]; simp

/-- A symbol occurring `e` times in a row-binary array lies in exactly `e` rows. -/
theorem card_rows {e : ℕ} (h : ∀ i, Function.Injective (fun j => A i j))
    (he : ∀ x : Fin v, (univ.filter (fun p : Fin r × Fin c => A p.1 p.2 = x)).card = e)
    (x : Fin v) : (univ.filter (fun i => x ∈ rowSet A i)).card = e := by
  rw [← he x]
  symm
  apply card_bij (fun p _ => p.1)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact mem_image.2 ⟨p.2, mem_univ _, hp⟩
  · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq hij
    simp only [mem_filter, mem_univ, true_and] at hp hq hij
    subst hij
    have := h i (show A i j = A i j' by rw [hp, hq])
    rw [this]
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨j, -, hj⟩ := mem_image.1 hi
    exact ⟨(i, j), by simpa using hj, rfl⟩

/-- Double counting of pairs (symbol of `S`, row containing it). -/
theorem sum_inter {e : ℕ} (hrow : ∀ x : Fin v, (univ.filter (fun i => x ∈ rowSet A i)).card = e)
    (S : Finset (Fin v)) : ∑ s : Fin r, (S ∩ rowSet A s).card = S.card * e := by
  have h1 : ∀ s : Fin r, (S ∩ rowSet A s).card = ∑ x ∈ S, if x ∈ rowSet A s then 1 else 0 := by
    intro s
    rw [← filter_mem_eq_inter, card_filter]
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ x ∈ S, (∑ s : Fin r, if x ∈ rowSet A s then 1 else 0) = e := by
    intro x _
    rw [← card_filter, hrow x]
  rw [sum_congr rfl h2]; simp

/-- If `S` lies in row `i` and meets every other row in `l` symbols, then
`(r - 1) l = |S| (e - 1)`. -/
theorem row_count {e l : ℕ} (he : 1 ≤ e)
    (hrow : ∀ x : Fin v, (univ.filter (fun i => x ∈ rowSet A i)).card = e)
    (S : Finset (Fin v)) (i : Fin r) (hS : S ⊆ rowSet A i)
    (hl : ∀ s, i ≠ s → (S ∩ rowSet A s).card = l) :
    (r - 1) * l = S.card * (e - 1) := by
  have h := sum_inter hrow S
  rw [← add_sum_erase _ _ (mem_univ i), inter_eq_left.2 hS,
    sum_congr rfl (fun s hs => hl s (ne_of_mem_erase hs).symm)] at h
  simp only [Finset.sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [Nat.mul_sub, mul_one]
  omega

/-- The divisibility conditions satisfied by the parameters of a quad array. -/
theorem quad_dvd {e : ℕ} (hr : 0 < r) (hc : 0 < c) (he : 1 ≤ e) (hA : IsQuadArray A)
    (hrep : ∀ x : Fin v, (univ.filter (fun p : Fin r × Fin c => A p.1 p.2 = x)).card = e) :
    (r - 1) ∣ c * (e - 1) ∧ (r - 1) ∣ e * (e - 1) := by
  have hrow := card_rows hA.row_binary hrep
  let i : Fin r := ⟨0, hr⟩
  let j : Fin c := ⟨0, hc⟩
  obtain ⟨lrc, hrc⟩ := hA.rc
  obtain ⟨lrr, hrr⟩ := hA.rr
  obtain ⟨m, hm⟩ := hA.rrc
  have hcol : (colSet A j).card = r := by
    unfold colSet
    rw [card_image_of_injective _ (hA.col_binary j)]; simp
  have hlrc : lrc = e := by
    have h := sum_inter hrow (colSet A j)
    simp_rw [inter_comm (colSet A j), hrc, hcol] at h
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact Nat.eq_of_mul_eq_mul_left hr h
  constructor
  · refine ⟨lrr, ?_⟩
    rw [row_count he hrow (rowSet A i) i (Subset.refl _) (hrr i), card_rowSet hA.row_binary]
  · refine ⟨m, ?_⟩
    rw [row_count he hrow (rowSet A i ∩ colSet A j) i inter_subset_left
      (fun s hs => by rw [inter_right_comm]; exact hm i s j hs), hrc, hlrc]

/-- Counting cells: `v e = r c`. -/
theorem cells {e : ℕ}
    (hrep : ∀ x : Fin v, (univ.filter (fun p : Fin r × Fin c => A p.1 p.2 = x)).card = e) :
    v * e = r * c := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin r × Fin c)))
    (t := (univ : Finset (Fin v))) (f := fun p => A p.1 p.2) (fun _ _ => by simp)
  simp only [hrep] at h
  simpa using h.symm

end counting

theorem solution : Statement := by
  intro r c v A hmax hv hA hT
  have hrv : r < v := lt_of_le_of_lt (le_max_left _ _) hmax
  have hcv : c < v := lt_of_le_of_lt (le_max_right _ _) hmax
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; omega
    · exact h
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  obtain ⟨e, hrep⟩ := hA.equireplicate
  have hcells := cells hrep
  have hrepT : ∀ x : Fin v,
      (univ.filter (fun p : Fin c × Fin r => transpose A p.1 p.2 = x)).card = e := by
    intro x
    rw [← hrep x]
    apply card_bij (fun p _ => (p.2, p.1))
    · intro p hp; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
    · rintro ⟨a, b⟩ h
      exact ⟨(b, a), mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩, rfl⟩
  have he : 2 ≤ e := by
    by_contra hcon
    have : e ≤ 1 := by omega
    have := Nat.mul_le_mul_left v this
    omega
  have her : e < r := by
    by_contra hcon
    push Not at hcon
    have h1 : c * r < v * r := Nat.mul_lt_mul_of_pos_right hcv hr
    have h2 : v * r ≤ v * e := Nat.mul_le_mul_left v hcon
    have h3 : c * r = r * c := Nat.mul_comm _ _
    omega
  have hec : e < c := by
    by_contra hcon
    push Not at hcon
    have h1 : r * c < v * c := Nat.mul_lt_mul_of_pos_right hrv hc
    have h2 : v * c ≤ v * e := Nat.mul_le_mul_left v hcon
    omega
  obtain ⟨h1, h2⟩ := quad_dvd hr hc (by omega) hA hrep
  obtain ⟨h3, h4⟩ := quad_dvd hc hr (by omega) hT hrepT
  exact no_params he her hec h1 h2 h3 h4

end Swarm
