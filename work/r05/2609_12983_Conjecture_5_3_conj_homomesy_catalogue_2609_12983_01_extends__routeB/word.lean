import Mathlib

namespace Swarm

set_option linter.deprecated false

/-! ### Heights of rational Dyck paths and promotion -/

/-- Height function of a path with `a` north steps (`+b`) and `b` east steps (`-a`),
`a + b = N + 1`, that stays weakly above the diagonal. -/
structure IsH (a b N : ℕ) (h : ℕ → ℤ) : Prop where
  zero : h 0 = 0
  step : ∀ i < N + 1, h (i + 1) = h i + b ∨ h (i + 1) = h i - a
  nonneg : ∀ i ≤ N + 1, 0 ≤ h i
  last : h (N + 1) = 0

/-- Place of the east step that promotion turns into a north step. -/
noncomputable def tt (h : ℕ → ℤ) : ℕ := sInf {t | 1 ≤ t ∧ h (t + 1) < h 1}

/-- Promotion on height functions. -/
noncomputable def pr (a b N : ℕ) (h : ℕ → ℤ) (m : ℕ) : ℤ :=
  if m < tt h then h (m + 1) - b else if m < N + 1 then h (m + 1) + a else 0

/-- Colour of place `j`: the last `i ≤ j` with `h i < h (j+1)`. -/
def co (h : ℕ → ℤ) (j : ℕ) : ℕ := Nat.findGreatest (fun i => h i < h (j + 1)) j

section
variable {a b N : ℕ} {h : ℕ → ℤ}

theorem IsH.dvd (H : IsH a b N h) (hN : a + b = N + 1) :
    ∀ i ≤ N + 1, ((N + 1 : ℕ) : ℤ) ∣ h i + a * i := by
  intro i
  induction i with
  | zero => intro _; simp [H.zero]
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    rcases H.step i (by omega) with e | e
    · refine ⟨c + 1, ?_⟩
      rw [e]; push_cast at hc ⊢
      have : (a : ℤ) + b = N + 1 := by exact_mod_cast hN
      linear_combination hc + this
    · refine ⟨c, ?_⟩
      rw [e]; push_cast at hc ⊢
      linear_combination hc

theorem IsH.ne (H : IsH a b N h) (hN : a + b = N + 1) (hc : Nat.Coprime a b)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N + 1) (hd : j - i < N + 1) : h i ≠ h j := by
  intro e
  have h1 := H.dvd hN i (by omega)
  have h2 := H.dvd hN j hj
  have h3 := dvd_sub h2 h1
  rw [e] at h3
  have h4 : ((N + 1 : ℕ) : ℤ) ∣ ((a * (j - i) : ℕ) : ℤ) := by
    convert h3 using 1
    push_cast [Nat.cast_sub hij.le]; ring
  have h5 := Int.natCast_dvd_natCast.mp h4
  have h6 : Nat.Coprime (N + 1) a := by
    rw [← hN]; simpa [Nat.coprime_add_self_left, Nat.coprime_comm] using hc
  have := Nat.le_of_dvd (by omega) (h6.dvd_of_dvd_mul_left h5)
  omega

theorem IsH.pos (H : IsH a b N h) (hN : a + b = N + 1) (hc : Nat.Coprime a b)
    {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ N) : 0 < h i := by
  have := H.ne hN hc (show 0 < i by omega) (by omega) (by omega)
  have := H.nonneg i (by omega)
  rw [H.zero] at *
  omega

theorem IsH.one (H : IsH a b N h) (ha : 0 < a) : h 1 = b := by
  have h1 := H.step 0 (by omega)
  have h2 := H.nonneg 1 (by omega)
  have := H.zero
  simp only [Nat.zero_add] at h1
  omega

variable (ha : 0 < a) (hb : 0 < b) (hN : a + b = N + 1) (hc : Nat.Coprime a b)
include ha hb hN

theorem IsH.tt_mem (H : IsH a b N h) : 1 ≤ tt h ∧ h (tt h + 1) < h 1 := by
  have : (N : ℕ) ∈ {t | 1 ≤ t ∧ h (t + 1) < h 1} :=
    ⟨by omega, by rw [H.last, H.one ha]; exact_mod_cast hb⟩
  exact Nat.sInf_mem ⟨_, this⟩

theorem IsH.tt_le (H : IsH a b N h) : tt h ≤ N :=
  Nat.sInf_le ⟨by omega, by rw [H.last, H.one ha]; exact_mod_cast hb⟩

omit ha hb hN in
theorem tt_min {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ tt h) : h 1 ≤ h m := by
  rcases h1.eq_or_lt with rfl | h1
  · exact le_rfl
  by_contra! hh
  have : tt h ≤ m - 1 := Nat.sInf_le ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  omega

theorem IsH.tt_east (H : IsH a b N h) : h (tt h + 1) = h (tt h) - a := by
  have h1 := H.tt_mem ha hb hN
  have h2 := H.tt_le ha hb hN
  have h3 := tt_min (h := h) h1.1 le_rfl
  rcases H.step (tt h) (by omega) with e | e
  · omega
  · exact e

theorem IsH.pr (H : IsH a b N h) : IsH a b N (pr a b N h) := by
  obtain ⟨h1, h1'⟩ := H.tt_mem ha hb hN
  have h2 := H.tt_le ha hb hN
  have h3 := H.tt_east ha hb hN
  have ho := H.one ha
  constructor
  · simp only [Swarm.pr, if_pos (show 0 < tt h by omega), Nat.zero_add]; omega
  · intro i hi
    simp only [Swarm.pr]
    by_cases c1 : i + 1 < tt h
    · rw [if_pos c1, if_pos (show i < tt h by omega)]
      rcases H.step (i + 1) (by omega) with e | e <;> omega
    · rw [if_neg c1]
      by_cases c2 : i < tt h
      · rw [if_pos c2, if_pos (by omega)]
        have : i + 1 = tt h := by omega
        rw [this]; omega
      · rw [if_neg c2, if_pos hi]
        by_cases c3 : i + 1 < N + 1
        · rw [if_pos c3]
          rcases H.step (i + 1) (by omega) with e | e <;> omega
        · rw [if_neg c3, show i + 1 = N + 1 by omega, H.last]; right; omega
  · intro i hi
    simp only [Swarm.pr]
    split_ifs with c1 c2
    · have := tt_min (h := h) (m := i + 1) (by omega) (by omega)
      omega
    · have := H.nonneg (i + 1) (by omega); omega
    · exact le_rfl
  · simp only [Swarm.pr]
    rw [if_neg (by omega), if_neg (by omega)]

omit ha hb in
theorem IsH.co_iff (H : IsH a b N h) (hc : Nat.Coprime a b) {i j : ℕ} (hj : j < N) :
    co h j = i ↔ i ≤ j ∧ h i < h (j + 1) ∧ ∀ m, i < m → m ≤ j → h (j + 1) < h m := by
  have hp := H.pos hN hc (show 1 ≤ j + 1 by omega) (by omega)
  have h0 := H.zero
  unfold co
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun m hm hm' => ?_⟩
    · by_cases e : i = 0
      · subst e; omega
      · exact h2 e
    · have := h3 hm hm'
      have := H.ne hN hc (show m < j + 1 by omega) (by omega) (by omega)
      omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun _ => h2, fun m hm hm' => by have := h3 m hm hm'; omega⟩

/-- The colours of the promoted path are, up to renaming, the rotated colours. -/
theorem IsH.rot (H : IsH a b N h) (hc : Nat.Coprime a b) {j : ℕ} (hj : j < N) :
    co (Swarm.pr a b N h) j =
      if co h ((j + 1) % N) = 0 then tt h - 1 else co h ((j + 1) % N) - 1 := by
  obtain ⟨h1, h1'⟩ := H.tt_mem ha hb hN
  have h2 := H.tt_le ha hb hN
  have h3 := H.tt_east ha hb hN
  have ho := H.one ha
  have P : ∀ m < tt h, Swarm.pr a b N h m = h (m + 1) - b := fun m hm => by
    simp only [Swarm.pr, if_pos hm]
  have Q : ∀ m, tt h ≤ m → m ≤ N → Swarm.pr a b N h m = h (m + 1) + a := fun m hm hm' => by
    simp only [Swarm.pr, if_neg (not_lt.mpr hm), if_pos (show m < N + 1 by omega)]
  rw [(H.pr ha hb hN).co_iff hN hc hj]
  -- the colour `tt h - 1`
  have key : tt h ≤ j + 1 → (∀ m, tt h < m → m ≤ j + 1 → h (j + 1 + 1) < h m) →
      tt h - 1 ≤ j ∧ Swarm.pr a b N h (tt h - 1) < Swarm.pr a b N h (j + 1) ∧
      ∀ m, tt h - 1 < m → m ≤ j → Swarm.pr a b N h (j + 1) < Swarm.pr a b N h m := by
    intro k1 k2
    have k3 := H.nonneg (j + 1 + 1) (by omega)
    refine ⟨by omega, ?_, fun m hm hm' => ?_⟩
    · rw [P _ (by omega), Q _ k1 (by omega), Nat.sub_add_cancel h1]; omega
    · rw [Q _ k1 (by omega), Q m (by omega) (by omega)]
      have := k2 (m + 1) (by omega) (by omega); omega
  by_cases hjN : j + 1 = N
  · have e0 : co h ((j + 1) % N) = 0 := by
      rw [hjN, Nat.mod_self]; simp [co]
    rw [if_pos e0]
    apply key (by omega)
    intro m hm hm'
    rw [show j + 1 + 1 = N + 1 by omega, H.last]
    exact H.pos hN hc (by omega) (by omega)
  · rw [Nat.mod_eq_of_lt (by omega)]
    obtain ⟨c1, c2, c3⟩ := (H.co_iff hN hc (show j + 1 < N by omega)).mp rfl
    set i := co h (j + 1) with hi
    by_cases ht : j + 1 < tt h
    · have hi0 : i ≠ 0 := by
        intro e
        have := c3 1 (by omega) (by omega)
        have := tt_min (h := h) (m := j + 1 + 1) (by omega) (by omega)
        omega
      rw [if_neg hi0]
      refine ⟨by omega, ?_, fun m hm hm' => ?_⟩
      · rw [P _ (by omega), P _ ht, Nat.sub_add_cancel (by omega)]; omega
      · rw [P _ ht, P _ (by omega)]
        have := c3 (m + 1) (by omega) (by omega); omega
    · by_cases e : i = 0
      · rw [if_pos e]
        exact key (by omega) (fun m hm hm' => c3 m (by omega) hm')
      · rw [if_neg e]
        have hti : tt h < i := by
          by_contra! hle
          rcases hle.eq_or_lt with hh | hh
          · rcases (show tt h ≤ j + 1 by omega).eq_or_lt with g | g
            · rw [hh] at c2; rw [← g] at c2; omega
            · have := c3 (tt h + 1) (by omega) (by omega); rw [hh] at c2; omega
          · have := tt_min (h := h) (m := i) (by omega) (by omega)
            rcases (show tt h ≤ j + 1 by omega).eq_or_lt with g | g
            · rw [← g] at c2; omega
            · have := c3 (tt h + 1) (by omega) (by omega); omega
        refine ⟨by omega, ?_, fun m hm hm' => ?_⟩
        · rw [Q _ (by omega) (by omega), Q _ (by omega) (by omega), Nat.sub_add_cancel (by omega)]
          omega
        · rw [Q _ (by omega) (by omega), Q _ (by omega) (by omega)]
          have := c3 (m + 1) (by omega) (by omega); omega

theorem IsH.co_ne_tt (H : IsH a b N h) (hc : Nat.Coprime a b) {j : ℕ} (hj : j < N) :
    co h j ≠ tt h := by
  intro e
  obtain ⟨c1, c2, c3⟩ := (H.co_iff hN hc hj).mp e
  have h3 := H.tt_east ha hb hN
  rcases c1.eq_or_lt with g | g
  · rw [← g] at c2; omega
  · have := c3 (tt h + 1) (by omega) (by omega); omega

theorem IsH.rot_rel (H : IsH a b N h) (hc : Nat.Coprime a b) {j l : ℕ} (hj : j < N) (hl : l < N) :
    co (Swarm.pr a b N h) j = co (Swarm.pr a b N h) l ↔
      co h ((j + 1) % N) = co h ((l + 1) % N) := by
  rw [H.rot ha hb hN hc hj, H.rot ha hb hN hc hl]
  have q1 := H.co_ne_tt ha hb hN hc (Nat.mod_lt (j + 1) (by omega : 0 < N))
  have q2 := H.co_ne_tt ha hb hN hc (Nat.mod_lt (l + 1) (by omega : 0 < N))
  have := (H.tt_mem ha hb hN).1
  split_ifs <;> omega

theorem IsH.iter (H : IsH a b N h) (k : ℕ) : IsH a b N ((Swarm.pr a b N)^[k] h) := by
  induction k with
  | zero => exact H
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.pr ha hb hN

theorem IsH.iter_rel (H : IsH a b N h) (hc : Nat.Coprime a b) (k : ℕ) {j l : ℕ}
    (hj : j < N) (hl : l < N) :
    co ((Swarm.pr a b N)^[k] h) j = co ((Swarm.pr a b N)^[k] h) l ↔
      co h ((k + j) % N) = co h ((k + l) % N) := by
  induction k generalizing j l with
  | zero => simp [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hl]
  | succ k ih =>
    have hN0 : 0 < N := by omega
    rw [Function.iterate_succ_apply', (H.iter ha hb hN k).rot_rel ha hb hN hc hj hl,
      ih (Nat.mod_lt _ hN0) (Nat.mod_lt _ hN0)]
    simp only [Nat.add_mod_mod]
    rw [show k + (j + 1) = k + 1 + j by ring, show k + (l + 1) = k + 1 + l by ring]

omit ha hb in
theorem IsH.nc (H : IsH a b N h) (hc : Nat.Coprime a b) {x y x' y' : ℕ} (h1 : x < y) (h2 : y < x')
    (h3 : x' < y') (h4 : y' < N) (e : co h x = co h x') (e' : co h y = co h y') :
    co h x = co h y := by
  obtain ⟨a1, a2, a3⟩ := (H.co_iff hN hc (show x < N by omega)).mp rfl
  obtain ⟨b1, b2, b3⟩ := (H.co_iff hN hc (show y < N by omega)).mp rfl
  obtain ⟨c1, c2, c3⟩ := (H.co_iff hN hc (show x' < N by omega)).mp e.symm
  obtain ⟨d1, d2, d3⟩ := (H.co_iff hN hc (show y' < N by omega)).mp e'.symm
  rcases lt_trichotomy (co h x) (co h y) with g | g | g
  · have := c3 (co h y) g (by omega)
    have := d3 (x' + 1) (by omega) (by omega)
    omega
  · exact g
  · have := b3 (co h x) g (by omega)
    have := c3 (y + 1) (by omega) (by omega)
    omega

omit ha hb in
/-- Place `i` carries a north step iff it is the first of its colour. -/
theorem IsH.north_iff (H : IsH a b N h) (hc : Nat.Coprime a b) {i : ℕ} (hi : i < N) :
    h i < h (i + 1) ↔ ∀ m < i, co h m ≠ co h i := by
  obtain ⟨a1, a2, a3⟩ := (H.co_iff hN hc hi).mp rfl
  constructor
  · intro hh m hm e
    have h1 : co h i = i := (H.co_iff hN hc hi).mpr ⟨le_rfl, hh, fun m _ _ => by omega⟩
    have := ((H.co_iff hN hc (show m < N by omega)).mp e).1
    omega
  · intro hh
    by_contra hn
    have hlt : co h i < i := by
      rcases a1.eq_or_lt with g | g
      · rw [g] at a2; exact absurd a2 hn
      · exact g
    apply hh _ hlt
    refine (H.co_iff hN hc (show co h i < N by omega)).mpr ⟨le_rfl, ?_, fun m _ _ => by omega⟩
    rcases (show co h i + 1 ≤ i by omega).eq_or_lt with g | g
    · have := a3 (co h i + 1) (by omega) (by omega); omega
    · have := a3 (co h i + 1) (by omega) (by omega); omega

theorem IsH.period (H : IsH a b N h) (hc : Nat.Coprime a b) :
    ∀ i ≤ N + 1, (Swarm.pr a b N)^[N] h i = h i := by
  have H' := H.iter ha hb hN N
  set f := (Swarm.pr a b N)^[N] h with hf
  have hn : ∀ i < N, (f i < f (i + 1) ↔ h i < h (i + 1)) := by
    intro i hi
    rw [H'.north_iff hN hc hi, H.north_iff hN hc hi]
    refine forall_congr' fun m => forall_congr' fun hm => not_congr ?_
    rw [hf, H.iter_rel ha hb hN hc N (by omega) hi]
    simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (hm.trans hi)]
  intro i
  induction i with
  | zero => intro _; rw [H'.zero, H.zero]
  | succ i ih =>
    intro hi
    have := ih (by omega)
    rcases (show i ≤ N by omega).eq_or_lt with g | g
    · rw [g, H'.last, H.last]
    · have := hn i g
      rcases H'.step i (by omega) with e | e <;> rcases H.step i (by omega) with e' | e' <;> omega

omit ha hb in
/-- Counting north steps among the first `m` steps. -/
theorem IsH.cnt (H : IsH a b N h) (hb : 0 < b) : ∀ m ≤ N + 1,
    ((N + 1 : ℕ) : ℤ) * (((Finset.range m).filter fun i => h i < h (i + 1)).card : ℤ) = h m + a * m := by
  intro m
  induction m with
  | zero => intro _; simp [H.zero]
  | succ m ih =>
    intro hm
    have := ih (by omega)
    rw [Finset.range_add_one, Finset.filter_insert]
    have hN' : (a : ℤ) + b = ((N + 1 : ℕ) : ℤ) := by exact_mod_cast hN
    rcases H.step m (by omega) with e | e
    · rw [if_pos (by omega), Finset.card_insert_of_notMem (by simp)]
      push_cast at *
      rw [e]; linear_combination this - hN'
    · rw [if_neg (by omega), e]
      push_cast at *
      linear_combination this

end

/-! ### A cyclic count for noncrossing colourings -/

/-- `y` is the first place of its colour after `k`, and the colour of `k` does not
occur between. -/
def Fst (c : ℕ → ℕ) (k y : ℕ) : Prop :=
  (∀ m, 1 ≤ m → m ≤ y → c (k + m) ≠ c k) ∧ ∀ m, 1 ≤ m → m < y → c (k + m) ≠ c (k + y)

open Classical in
theorem nc_count (N : ℕ) (hN : 0 < N) (c : ℕ → ℕ) (hp : ∀ i, c (i + N) = c i)
    (nc : ∀ x y x' y', x < y → y < x' → x' < y' → y' < N → c x = c x' → c y = c y' → c x = c y) :
    ∑ k ∈ Finset.range N, ((Finset.Ico 1 N).filter fun y => Fst c k y).card =
      ((Finset.range N).image c).card * ((Finset.range N).image c).card
        - ((Finset.range N).image c).card := by
  have hm : ∀ i, c (i % N) = c i := fun i => (show Function.Periodic c N from hp).map_mod_nat i
  -- cyclic form of the noncrossing condition
  have cyc : ∀ k y e z, k < N → 0 < y → y < e → e < z → z < N → c k = c (k + e) →
      c (k + y) = c (k + z) → c k = c (k + y) := by
    intro k y e z hk h1 h2 h3 h4 e1 e2
    have sub : ∀ m, N ≤ m → c m = c (m - N) := fun m hm => by
      rw [← hp (m - N), Nat.sub_add_cancel hm]
    by_cases w1 : k + y < N
    · by_cases w2 : k + e < N
      · by_cases w3 : k + z < N
        · exact nc k (k + y) (k + e) (k + z) (by omega) (by omega) (by omega) w3 e1 e2
        · rw [sub (k + z) (by omega)] at e2
          have := nc (k + z - N) k (k + y) (k + e) (by omega) (by omega) (by omega) w2 e2.symm e1
          rw [← this, e2]
      · rw [sub (k + e) (by omega)] at e1
        rw [sub (k + z) (by omega)] at e2
        have := nc (k + e - N) (k + z - N) k (k + y) (by omega) (by omega) (by omega) w1 e1.symm e2.symm
        rw [e1, this, e2]
    · rw [sub (k + e) (by omega)] at e1
      rw [sub (k + y) (by omega), sub (k + z) (by omega)] at e2
      have := nc (k + y - N) (k + e - N) (k + z - N) k (by omega) (by omega) (by omega) hk e2 e1.symm
      rw [sub (k + y) (by omega), this, e1]
  rw [← Finset.offDiag_card, ← Finset.card_sigma]
  apply Finset.card_bij (fun p _ => (c p.1, c (p.1 + p.2)))
  · rintro ⟨k, y⟩ hky
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hky
    obtain ⟨hk, ⟨hy1, hy2⟩, hf1, hf2⟩ := hky
    simp only [Finset.mem_offDiag, Finset.mem_image, Finset.mem_range]
    exact ⟨⟨k, hk, rfl⟩, ⟨(k + y) % N, Nat.mod_lt _ hN, hm _⟩, (hf1 y hy1 le_rfl).symm⟩
  · have aux : ∀ k y k' y', k < k' → k' < N → 1 ≤ y → y < N → 1 ≤ y' → y' < N → Fst c k y →
        Fst c k' y' → c k = c k' → c (k + y) = c (k' + y') → False := by
      intro k y k' y' hkk hk' y1 y2 y1' y2' F F' e1 e2
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hkk
      have he : y < e + 1 := by
        by_contra! hh
        exact F.1 (e + 1) (by omega) hh e1.symm
      have he' : e + 1 + y' < N := by
        by_contra! hh
        apply F'.1 (N - (e + 1)) (by omega) (by omega)
        rw [show k + e + 1 + (N - (e + 1)) = k + N by omega, hp, e1]
      have := cyc k y (e + 1) (e + 1 + y') (by omega) (by omega) he (by omega) he' e1
        (by rw [e2]; congr 1; ring)
      exact F.1 y y1 le_rfl this.symm
    rintro ⟨k, y⟩ hky ⟨k', y'⟩ hky' he
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hky hky'
    obtain ⟨hk, ⟨hy1, hy2⟩, F⟩ := hky
    obtain ⟨hk', ⟨hy1', hy2'⟩, F'⟩ := hky'
    simp only [Prod.mk.injEq] at he
    rcases lt_trichotomy k k' with g | g | g
    · exact (aux k y k' y' g hk' hy1 hy2 hy1' hy2' F F' he.1 he.2).elim
    · subst g
      have : y = y' := by
        rcases lt_trichotomy y y' with g | g | g
        · exact (F'.2 y hy1 g he.2).elim
        · exact g
        · exact (F.2 y' hy1' g he.2.symm).elim
      rw [this]
    · exact (aux k' y' k y g hk hy1' hy2' hy1 hy2 F' F he.1.symm he.2.symm).elim
  · rintro ⟨u', v'⟩ huv
    simp only [Finset.mem_offDiag, Finset.mem_image, Finset.mem_range] at huv
    obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hne⟩ := huv
    have ex : ∃ e, 1 ≤ e ∧ e < N ∧ c (v + N - e) = c u := by
      rcases lt_trichotomy u v with g | g | g
      · exact ⟨v - u, by omega, by omega, by rw [show v + N - (v - u) = u + N by omega, hp]⟩
      · exact absurd (by rw [g]) hne
      · exact ⟨v + N - u, by omega, by omega, by rw [show v + N - (v + N - u) = u by omega]⟩
    let e := Nat.find ex
    obtain ⟨e1, e2, e3⟩ : 1 ≤ e ∧ e < N ∧ c (v + N - e) = c u := Nat.find_spec ex
    have emin : ∀ m, 1 ≤ m → m < e → c (v + N - m) ≠ c u := fun m h1 h2 h3 =>
      Nat.find_min ex h2 ⟨h1, by omega, h3⟩
    let k := (v + N - e) % N
    have hkc : ∀ m, c (k + m) = c (v + N - e + m) := fun m => by
      rw [← hm (k + m), ← hm (v + N - e + m)]; simp [k]
    have ey : ∃ y, 1 ≤ y ∧ c (k + y) = c v :=
      ⟨e, e1, by rw [hkc, show v + N - e + e = v + N by omega, hp]⟩
    let y := Nat.find ey
    obtain ⟨y1, y2⟩ : 1 ≤ y ∧ c (k + y) = c v := Nat.find_spec ey
    have ymin : ∀ m, 1 ≤ m → m < y → c (k + m) ≠ c v := fun m h1 h2 h3 =>
      Nat.find_min ey h2 ⟨h1, h3⟩
    have hye : y ≤ e := Nat.find_min' ey
      ⟨e1, by rw [hkc, show v + N - e + e = v + N by omega, hp]⟩
    have hk0 : c k = c u := by have := hkc 0; simp only [Nat.add_zero] at this; rw [this, e3]
    refine ⟨⟨k, y⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨Nat.mod_lt _ hN, ⟨y1, by omega⟩, fun m m1 m2 => ?_, fun m m1 m2 => ?_⟩
      · rw [hk0]
        rcases (show m ≤ e by omega).eq_or_lt with g | g
        · rw [g, hkc, show v + N - e + e = v + N by omega, hp]; exact hne.symm
        · rw [hkc, show v + N - e + m = v + N - (e - m) by omega]
          exact emin _ (by omega) (by omega)
      · rw [y2]; exact ymin m m1 m2
    · simp only [Prod.mk.injEq]; exact ⟨hk0, y2⟩

section
variable {a b N : ℕ} {h : ℕ → ℤ}

/-- Number of north steps strictly between place `0` and place `tt h`. -/
noncomputable def nn (h : ℕ → ℤ) : ℕ :=
  ((Finset.Ico 1 (tt h)).filter fun i => h i < h (i + 1)).card

open Classical in
theorem IsH.nn_eq (ha : 0 < a) (hb : 0 < b) (hN : a + b = N + 1) (hc : Nat.Coprime a b)
    (H : IsH a b N h) : nn h = ((Finset.Ico 1 N).filter fun y => Fst (co h) 0 y).card := by
  obtain ⟨h1, h1'⟩ := H.tt_mem ha hb hN
  have h2 := H.tt_le ha hb hN
  have z : co h 0 = 0 := by simp [co]
  have big : ∀ m, 1 ≤ m → m < tt h → co h m ≠ 0 := by
    intro m m1 m2 e
    obtain ⟨-, -, c3⟩ := (H.co_iff hN hc (show m < N by omega)).mp e
    have := c3 1 (by omega) (by omega)
    have := tt_min (h := h) (m := m + 1) (by omega) (by omega)
    omega
  have tz : tt h < N → co h (tt h) = 0 := by
    intro g
    refine (H.co_iff hN hc g).mpr ⟨by omega, ?_, fun m m1 m2 => ?_⟩
    · rw [H.zero]; exact H.pos hN hc (by omega) (by omega)
    · exact h1'.trans_le (tt_min (by omega) m2)
  unfold nn
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_Ico, Fst, Nat.zero_add, z]
  constructor
  · rintro ⟨⟨y1, y2⟩, y3⟩
    refine ⟨⟨y1, by omega⟩, fun m m1 m2 => big m m1 (by omega), fun m _ m2 => ?_⟩
    exact (H.north_iff hN hc (by omega)).mp y3 m m2
  · rintro ⟨⟨y1, y2⟩, y3, y4⟩
    have yt : y < tt h := by
      by_contra! g
      exact y3 (tt h) h1 g (tz (by omega))
    refine ⟨⟨y1, yt⟩, (H.north_iff hN hc y2).mpr fun m m2 => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | m1
    · rw [z]; exact (big y y1 yt).symm
    · exact y4 m m1 m2

theorem IsH.sum_nn (ha : 0 < a) (hb : 0 < b) (hN : a + b = N + 1) (hc : Nat.Coprime a b)
    (H : IsH a b N h) : ∑ k ∈ Finset.range N, nn ((Swarm.pr a b N)^[k] h) = a * a - a := by
  classical
  have hN0 : 0 < N := by omega
  let c : ℕ → ℕ := fun i => co h (i % N)
  have key := nc_count N hN0 c (fun i => by simp [c]) (by
    intro x y x' y' h1 h2 h3 h4 e e'
    simp only [c, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt (h3.trans h4),
      Nat.mod_eq_of_lt (h2.trans (h3.trans h4)), Nat.mod_eq_of_lt (h1.trans (h2.trans (h3.trans h4)))] at *
    exact H.nc hN hc h1 h2 h3 h4 e e')
  have card : ((Finset.range N).image c).card = a := by
    have e1 : (Finset.range N).image c = (Finset.range N).filter fun i => h i < h (i + 1) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨j, hj, rfl⟩
        simp only [c, Nat.mod_eq_of_lt hj]
        obtain ⟨c1, c2, c3⟩ := (H.co_iff hN hc hj).mp rfl
        refine ⟨by omega, ?_⟩
        rcases c1.eq_or_lt with g | g
        · rwa [g] at c2 ⊢
        · have := c3 (co h j + 1) (by omega) (by omega); omega
      · rintro ⟨hi, hh⟩
        refine ⟨i, hi, ?_⟩
        simp only [c, Nat.mod_eq_of_lt hi]
        exact (H.co_iff hN hc hi).mpr ⟨le_rfl, hh, fun m _ _ => by omega⟩
    have e2 := H.cnt hN hb N (by omega)
    have e3 : h N = a := by
      have := H.last
      have := H.nonneg N (by omega)
      rcases H.step N (by omega) with e | e <;> omega
    rw [e1]
    have : ((N + 1 : ℕ) : ℤ) * (((Finset.range N).filter fun i => h i < h (i + 1)).card : ℤ)
        = ((N + 1 : ℕ) : ℤ) * (a : ℤ) := by rw [e2, e3]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ (by positivity) this
  rw [card] at key
  rw [← key]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(H.iter ha hb hN k).nn_eq ha hb hN hc]
  congr 1
  refine Finset.filter_congr fun y hy => ?_
  rw [Finset.mem_Ico] at hy
  have rel : ∀ i < N, ∀ j < N, (co ((Swarm.pr a b N)^[k] h) i = co ((Swarm.pr a b N)^[k] h) j ↔
      c (k + i) = c (k + j)) := fun i hi j hj => H.iter_rel ha hb hN hc k hi hj
  unfold Fst
  refine and_congr (forall_congr' fun m => forall_congr' fun m1 => forall_congr' fun m2 => not_congr ?_)
    (forall_congr' fun m => forall_congr' fun m1 => forall_congr' fun m2 => not_congr ?_)
  · simpa using rel m (by omega) 0 (by omega)
  · simpa using rel m (by omega) y (by omega)

end
end Swarm
