
/-! ## From commuting involutions to the cocycle -/

section Involutions

variable {α : Type*} [DecidableEq α] [Fintype α] {G : Type*} [Group G]

/-- Even permutations of order at most two. -/
def EvInv (σ : Perm α) : Prop := σ ∈ alternatingGroup α ∧ σ * σ = 1

/-- What is used of the solution group: a map `X` on even involutions, multiplicative on commuting
pairs. -/
structure Comm2 (X : Perm α → G) : Prop where
  one : X 1 = 1
  mul : ∀ σ τ, EvInv σ → EvInv τ → σ * τ = τ * σ → X σ * X τ = X (σ * τ)

theorem swap_sq {u : Perm α} (hu : u.IsSwap) : u * u = 1 := by
  obtain ⟨i, j, _, rfl⟩ := hu; exact swap_mul_self i j

theorem evInv_mul {u v : Perm α} (hu : u.IsSwap) (hv : v.IsSwap) (h : Perm.Disjoint u v) :
    EvInv (u * v) := by
  refine ⟨?_, ?_⟩
  · rw [Perm.mem_alternatingGroup, Perm.sign_mul, hu.sign_eq, hv.sign_eq]; rfl
  · have c : u * v = v * u := h.commute
    calc u * v * (u * v) = u * v * (v * u) := by rw [← c]
      _ = u * (v * v) * u := by group
      _ = 1 := by rw [swap_sq hv, mul_one, swap_sq hu]

theorem supp_two {u : Perm α} (hu : u.IsSwap) : u.support.card = 2 :=
  Perm.card_support_eq_two.mpr hu

/-- A transposition avoiding a given set of at most six points. -/
theorem exists_swap (h8 : 8 ≤ Fintype.card α) (S : Finset α) (hS : S.card ≤ 6) :
    ∃ z : Perm α, z.IsSwap ∧ ∀ u : Perm α, u.support ⊆ S → Perm.Disjoint z u := by
  have h : 1 < Sᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  refine ⟨swap a b, ⟨a, b, hab, rfl⟩, fun u hu => ?_⟩
  rw [Perm.disjoint_iff_disjoint_support, Perm.support_swap hab, Finset.disjoint_left]
  intro x hx hx'
  have := hu hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (Finset.mem_compl.mp ha) this
  · exact (Finset.mem_compl.mp hb) this

/-- Two transpositions are disjoint or move at most three points together. -/
theorem disj_or {u v : Perm α} (hu : u.IsSwap) (hv : v.IsSwap) :
    Perm.Disjoint u v ∨ (u.support ∪ v.support).card ≤ 3 := by
  by_cases h : Perm.Disjoint u v
  · exact Or.inl h
  · right
    rw [Perm.disjoint_iff_disjoint_support, Finset.not_disjoint_iff_nonempty_inter,
      ← Finset.card_pos] at h
    have := Finset.card_union_add_card_inter u.support v.support
    rw [supp_two hu, supp_two hv] at this
    omega

variable {X : Perm α → G}

/-- `X (u z) X (z v) = X (u v)` for pairwise disjoint transpositions. -/
theorem tri (hX : Comm2 X) {u v z : Perm α} (hu : u.IsSwap) (hv : v.IsSwap) (hz : z.IsSwap)
    (huz : Perm.Disjoint z u) (hvz : Perm.Disjoint z v) (huv : Perm.Disjoint u v) :
    X (u * z) * X (z * v) = X (u * v) := by
  have c1 : z * u = u * z := huz.commute
  have c2 : z * v = v * z := hvz.commute
  have c3 : u * v = v * u := huv.commute
  have e : u * z * (z * v) = u * v := by
    rw [mul_assoc, ← mul_assoc z, swap_sq hz, one_mul]
  rw [hX.mul _ _ (evInv_mul hu hz huz.symm) (evInv_mul hz hv hvz), e]
  rw [e, c2, ← c1, mul_assoc, ← mul_assoc z, swap_sq hz, one_mul, c3]

/-- Changing `z` to a disjoint `z'`. -/
theorem indep1 (hX : Comm2 X) {u v z z' : Perm α} (hu : u.IsSwap) (hv : v.IsSwap) (hz : z.IsSwap)
    (hz' : z'.IsSwap) (hzu : Perm.Disjoint z u) (hzv : Perm.Disjoint z v)
    (hzu' : Perm.Disjoint z' u) (hzv' : Perm.Disjoint z' v) (hzz : Perm.Disjoint z z') :
    X (u * z) * X (z * v) = X (u * z') * X (z' * v) := by
  have c : z * z' = z' * z := hzz.commute
  have e1 := tri hX hu hz hz' hzu' hzz.symm hzu.symm
  have e2 := tri hX hz hv hz' hzz.symm hzv' hzv
  have e3 : X (z' * z) * X (z * z') = 1 := by
    rw [c, hX.mul _ _ (evInv_mul hz' hz hzz.symm) (evInv_mul hz' hz hzz.symm) rfl,
      (evInv_mul hz' hz hzz.symm).2, hX.one]
  rw [← e1, ← e2, mul_assoc, ← mul_assoc (X (z' * z)), e3, one_mul]

/-- `X (u z) X (z v)` does not depend on `z`. -/
theorem indep (h8 : 8 ≤ Fintype.card α) (hX : Comm2 X) {u v z z' : Perm α} (hu : u.IsSwap)
    (hv : v.IsSwap) (hz : z.IsSwap)
    (hz' : z'.IsSwap) (hzu : Perm.Disjoint z u) (hzv : Perm.Disjoint z v)
    (hzu' : Perm.Disjoint z' u) (hzv' : Perm.Disjoint z' v) :
    X (u * z) * X (z * v) = X (u * z') * X (z' * v) := by
  rcases disj_or hu hv with h | h
  · rw [tri hX hu hv hz hzu hzv h, tri hX hu hv hz' hzu' hzv' h]
  rcases disj_or hz hz' with k | k
  · exact indep1 hX hu hv hz hz' hzu hzv hzu' hzv' k
  · obtain ⟨y, hy, hy'⟩ := exists_swap h8 ((u.support ∪ v.support) ∪ (z.support ∪ z'.support))
      ((Finset.card_union_le _ _).trans (by omega))
    have yu := hy' u (fun x hx => by simp only [Finset.mem_union]; tauto)
    have yv := hy' v (fun x hx => by simp only [Finset.mem_union]; tauto)
    have yz := hy' z (fun x hx => by simp only [Finset.mem_union]; tauto)
    have yz' := hy' z' (fun x hx => by simp only [Finset.mem_union]; tauto)
    rw [indep1 hX hu hv hz hy hzu hzv yu yv yz.symm,
      indep1 hX hu hv hy hz' yu yv hzu' hzv' yz']

open Classical in
/-- The element `X (u z) X (z v)` for any transposition `z` disjoint from `u` and `v`. -/
noncomputable def cocyc (X : Perm α → G) (u v : Perm α) : G :=
  if h : ∃ z : Perm α, z.IsSwap ∧ Perm.Disjoint z u ∧ Perm.Disjoint z v then
    X (u * h.choose) * X (h.choose * v) else 1

theorem cocyc_eq (h8 : 8 ≤ Fintype.card α) (hX : Comm2 X) {u v z : Perm α} (hu : u.IsSwap)
    (hv : v.IsSwap) (hz : z.IsSwap) (hzu : Perm.Disjoint z u) (hzv : Perm.Disjoint z v) :
    cocyc X u v = X (u * z) * X (z * v) := by
  have h : ∃ z : Perm α, z.IsSwap ∧ Perm.Disjoint z u ∧ Perm.Disjoint z v := ⟨z, hz, hzu, hzv⟩
  rw [cocyc, dite_eq_left h]
  exact indep h8 hX hu hv h.choose_spec.1 hz h.choose_spec.2.1 h.choose_spec.2.2 hzu hzv

theorem exists_three (h8 : 8 ≤ Fintype.card α) {u v w : Perm α} (hu : u.IsSwap) (hv : v.IsSwap)
    (hw : w.IsSwap) : ∃ z : Perm α, z.IsSwap ∧ Perm.Disjoint z u ∧ Perm.Disjoint z v ∧
      Perm.Disjoint z w := by
  obtain ⟨z, hz, h⟩ := exists_swap h8 (u.support ∪ v.support ∪ w.support) (by
    have h1 := Finset.card_union_le (u.support ∪ v.support) w.support
    have h2 := Finset.card_union_le u.support v.support
    rw [supp_two hu, supp_two hv] at h2
    rw [supp_two hw] at h1
    omega)
  exact ⟨z, hz, h u (fun x hx => by simp only [Finset.mem_union]; tauto),
    h v (fun x hx => by simp only [Finset.mem_union]; tauto),
    h w (fun x hx => by simp only [Finset.mem_union]; tauto)⟩

theorem X_sq (hX : Comm2 X) {σ : Perm α} (h : EvInv σ) : X σ * X σ = 1 := by
  rw [hX.mul _ _ h h rfl, h.2, hX.one]

/-- Six distinct points and a disjoint transposition give the hypotheses of `braid`. -/
theorem six_of (hX : Comm2 X) (p : ℕ → α) (hp : ∀ i j, i < 6 → j < 6 → p i = p j → i = j)
    (z : Perm α) (hz : z.IsSwap) (hd : ∀ i, i < 6 → z (p i) = p i) :
    Six (fun a b => X (swap (p a) (p b) * z)) := by
  have hsw : ∀ a b, a < 6 → b < 6 → a ≠ b → (swap (p a) (p b)).IsSwap := fun a b ha hb h =>
    ⟨p a, p b, fun e => h (hp a b ha hb e), rfl⟩
  have dj : ∀ a b c d, a < 6 → b < 6 → c < 6 → d < 6 → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Perm.Disjoint (swap (p a) (p b)) (swap (p c) (p d)) := by
    intro a b c d ha hb hc hd h1 h2 h3 h4 x
    by_cases hx : x = p a ∨ x = p b
    · right
      apply swap_apply_of_ne_of_ne
      · rintro rfl
        rcases hx with e | e
        · exact h1 (hp _ _ hc ha e).symm
        · exact h3 (hp _ _ hc hb e).symm
      · rintro rfl
        rcases hx with e | e
        · exact h2 (hp _ _ hd ha e).symm
        · exact h4 (hp _ _ hd hb e).symm
    · push Not at hx
      exact Or.inl (swap_apply_of_ne_of_ne hx.1 hx.2)
  have dz : ∀ a b, a < 6 → b < 6 → Perm.Disjoint z (swap (p a) (p b)) := by
    intro a b ha hb x
    by_cases hx : x = p a ∨ x = p b
    · left; rcases hx with rfl | rfl
      · exact hd a ha
      · exact hd b hb
    · push Not at hx
      exact Or.inr (swap_apply_of_ne_of_ne hx.1 hx.2)
  have ev : ∀ a b, a < 6 → b < 6 → a ≠ b → EvInv (swap (p a) (p b) * z) := fun a b ha hb h =>
    evInv_mul (hsw a b ha hb h) hz (dz a b ha hb).symm
  have pr : ∀ a b c d, a < 6 → b < 6 → c < 6 → d < 6 → a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c →
      b ≠ d → X (swap (p a) (p b) * z) * X (swap (p c) (p d) * z)
        = X (swap (p a) (p b) * swap (p c) (p d)) := by
    intro a b c d ha hb hc hd hab hcd h1 h2 h3 h4
    have := tri hX (hsw a b ha hb hab) (hsw c d hc hd hcd) hz (dz a b ha hb) (dz c d hc hd)
      (dj a b c d ha hb hc hd h1 h2 h3 h4)
    rwa [show z * swap (p c) (p d) = swap (p c) (p d) * z from (dz c d hc hd).commute] at this
  constructor
  · intro a b hab hb
    exact X_sq hX (ev a b (by omega) hb (by omega))
  · intro a b c d hab hcd hb hd h1 h2 h3 h4
    show X _ * X _ = X _ * X _
    rw [pr a b c d (by omega) hb (by omega) hd (by omega) (by omega) h1 h2 h3 h4,
      pr c d a b (by omega) hd (by omega) hb (by omega) (by omega) h1.symm h3.symm h2.symm h4.symm,
      show swap (p a) (p b) * swap (p c) (p d) = swap (p c) (p d) * swap (p a) (p b) from
        (dj a b c d (by omega) hb (by omega) hd h1 h2 h3 h4).commute]
  · intro a b c d hab hbc hcd hd
    show X _ * X _ * (X _ * X _) * (X _ * X _) = 1
    have la : a < 6 := by omega
    have lb : b < 6 := by omega
    have lc : c < 6 := by omega
    have nab : a ≠ b := by omega
    have nac : a ≠ c := by omega
    have nad : a ≠ d := by omega
    have nbc : b ≠ c := by omega
    have nbd : b ≠ d := by omega
    have ncd : c ≠ d := by omega
    have qab : p a ≠ p b := fun e => nab (hp _ _ la lb e)
    have qac : p a ≠ p c := fun e => nac (hp _ _ la lc e)
    have qad : p a ≠ p d := fun e => nad (hp _ _ la hd e)
    have qbc : p b ≠ p c := fun e => nbc (hp _ _ lb lc e)
    have qbd : p b ≠ p d := fun e => nbd (hp _ _ lb hd e)
    have qcd : p c ≠ p d := fun e => ncd (hp _ _ lc hd e)
    rw [pr a b c d la lb lc hd nab ncd nac nad nbc nbd,
      pr a c b d la lc lb hd nac nbd nab nad nbc.symm ncd,
      pr a d b c la hd lb lc nad nbc nab nac nbd.symm ncd.symm]
    have k1 : swap (p a) (p b) * swap (p c) (p d) * (swap (p a) (p c) * swap (p b) (p d))
        = swap (p a) (p d) * swap (p b) (p c) := by
      ext x
      simp only [Perm.mul_apply, swap_apply_def]
      split_ifs <;> simp_all
    have k2 : swap (p a) (p c) * swap (p b) (p d) * (swap (p a) (p b) * swap (p c) (p d))
        = swap (p a) (p d) * swap (p b) (p c) := by
      ext x
      simp only [Perm.mul_apply, swap_apply_def]
      split_ifs <;> simp_all
    have e1 := evInv_mul (hsw a b la lb nab) (hsw c d lc hd ncd)
      (dj a b c d la lb lc hd nac nad nbc nbd)
    have e2 := evInv_mul (hsw a c la lc nac) (hsw b d lb hd nbd)
      (dj a c b d la lc lb hd nab nad nbc.symm ncd)
    have e3 := evInv_mul (hsw a d la hd nad) (hsw b c lb lc nbc)
      (dj a d b c la hd lb lc nab nac nbd.symm ncd.symm)
    rw [hX.mul _ _ e1 e2 (k1.trans k2.symm), k1, X_sq hX e3]

/-- The conjugation rule for two transpositions sharing one point. -/
theorem conj_adj (h8 : 8 ≤ Fintype.card α) (hX : Comm2 X) {i j k : α} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : cocyc X (swap i j) (swap i k) = cocyc X (swap j k) (swap i j) := by
  -- three more points and a disjoint transposition
  have hc : ∃ T : Finset α, T ⊆ ({i, j, k} : Finset α)ᶜ ∧ T.card = 3 := by
    apply Finset.exists_subset_card_eq
    rw [Finset.card_compl]
    have := Finset.card_le_three (a := i) (b := j) (c := k)
    omega
  obtain ⟨T, hT, hT3⟩ := hc
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
  have ha := hT (show a ∈ ({a, b, c} : Finset α) by simp)
  have hb := hT (show b ∈ ({a, b, c} : Finset α) by simp)
  have hc := hT (show c ∈ ({a, b, c} : Finset α) by simp)
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
  obtain ⟨z, hz, hz'⟩ := exists_swap h8 ({i, j, k, a, b, c} : Finset α) Finset.card_le_six
  have fx : ∀ x ∈ ({i, j, k, a, b, c} : Finset α), z x = x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ ({i, j, k, a, b, c} : Finset α), x ≠ y := by
      by_cases h : x = i
      · exact ⟨j, by simp, h ▸ hij⟩
      · exact ⟨i, by simp, h⟩
    rcases hz' (swap x y) (by
      rw [Perm.support_swap hxy]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption) x with h | h
    · exact h
    · rw [swap_apply_left] at h; exact absurd h.symm hxy
  let p : ℕ → α := fun m => if m = 0 then i else if m = 1 then j else if m = 2 then k
    else if m = 3 then a else if m = 4 then b else c
  have S := six_of hX p (by
      intro x y hx hy
      interval_cases x <;> interval_cases y <;> simp [p] <;> tauto)
    z hz (by
      intro x hx
      apply fx
      interval_cases x <;> simp [p])
  have B := braid S
  have q1 := S.sq 0 1 (by omega) (by omega)
  change X (swap i j * z) * X (swap i k * z) * X (swap i j * z) = X (swap j k * z) at B
  change X (swap i j * z) * X (swap i j * z) = 1 at q1
  have dd : ∀ x ∈ ({i, j, k, a, b, c} : Finset α), ∀ y ∈ ({i, j, k, a, b, c} : Finset α),
      Perm.Disjoint z (swap x y) := by
    intro x hx y hy w
    by_cases hw : w = x ∨ w = y
    · left; rcases hw with rfl | rfl
      · exact fx _ hx
      · exact fx _ hy
    · push Not at hw
      exact Or.inr (swap_apply_of_ne_of_ne hw.1 hw.2)
  have d1 := dd i (by simp) j (by simp)
  have d2 := dd i (by simp) k (by simp)
  have d3 := dd j (by simp) k (by simp)
  rw [cocyc_eq h8 hX ⟨i, j, hij, rfl⟩ ⟨i, k, hik, rfl⟩ hz d1 d2,
    cocyc_eq h8 hX ⟨j, k, hjk, rfl⟩ ⟨i, j, hij, rfl⟩ hz d3 d1,
    show z * swap i k = swap i k * z from d2.commute,
    show z * swap i j = swap i j * z from d1.commute, ← B, mul_assoc _ _ (X (swap i j * z)), q1,
    mul_one]

/-- The abstract form of the theorem. -/
theorem main_inj (h8 : 8 ≤ Fintype.card α) (hX : Comm2 X) (φ : G →* Perm α)
    (hφ : ∀ σ, EvInv σ → φ (X σ) = σ)
    (hgen : ∀ y : G, y ∈ Subgroup.closure {y | ∃ σ, EvInv σ ∧ y = X σ}) :
    Function.Injective φ := by
  have W1 : ∀ u : Perm α, u.IsSwap → cocyc X u u = 1 := by
    intro u hu
    obtain ⟨z, hz, h1, -, -⟩ := exists_three h8 hu hu hu
    rw [cocyc_eq h8 hX hu hu hz h1 h1, show z * u = u * z from h1.commute]
    exact X_sq hX (evInv_mul hu hz h1.symm)
  have Wd : ∀ u v : Perm α, u.IsSwap → v.IsSwap → Perm.Disjoint u v → cocyc X u v = X (u * v) := by
    intro u v hu hv h
    obtain ⟨z, hz, h1, h2, -⟩ := exists_three h8 hu hv hv
    rw [cocyc_eq h8 hX hu hv hz h1 h2, tri hX hu hv hz h1 h2 h]
  obtain ⟨w, hw, -⟩ := exists_swap h8 (∅ : Finset α) (by simp)
  refine cocycle_inj φ (cocyc X) w hw ?_ W1 ?_ ?_ ?_
  · intro u v hu hv
    obtain ⟨z, hz, h1, h2, -⟩ := exists_three h8 hu hv hv
    rw [cocyc_eq h8 hX hu hv hz h1 h2, map_mul, hφ _ (evInv_mul hu hz h1.symm),
      hφ _ (evInv_mul hz hv h2), mul_assoc, ← mul_assoc z, swap_sq hz, one_mul]
  · intro u v x hu hv hx
    obtain ⟨z, hz, h1, h2, h3⟩ := exists_three h8 hu hv hx
    rw [cocyc_eq h8 hX hu hv hz h1 h2, cocyc_eq h8 hX hv hx hz h2 h3,
      cocyc_eq h8 hX hu hx hz h1 h3, show z * v = v * z from h2.commute, mul_assoc,
      ← mul_assoc (X (v * z)), X_sq hX (evInv_mul hv hz h2.symm), one_mul]
  · intro u v hu hv
    by_cases h : Perm.Disjoint u v
    · have c : u * v = v * u := h.commute
      rw [show u * v * u = v by rw [c, mul_assoc, swap_sq hu, mul_one], Wd u v hu hv h,
        Wd v u hv hu h.symm, c]
    · obtain ⟨i, j, hij, rfl⟩ := hu
      obtain ⟨k, l, hkl, rfl⟩ := hv
      -- the general adjacent case
      have adj : ∀ i j k : α, i ≠ j → i ≠ k → cocyc X (swap i j) (swap i k)
          = cocyc X (swap i j * swap i k * swap i j) (swap i j) := by
        intro i j k hij hik
        by_cases hjk : j = k
        · subst hjk
          rw [swap_mul_self, one_mul]
        · rw [conj_adj h8 hX hij hik hjk]
          congr 1
          have e := Equiv.swap_apply_apply (swap i j) i k
          rw [swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk), swap_inv] at e
          exact e
      by_cases h1 : i = k
      · subst h1; exact adj i j l hij hkl
      by_cases h2 : i = l
      · subst h2; rw [swap_comm k i]; exact adj i j k hij (Ne.symm hkl)
      by_cases h3 : j = k
      · subst h3; rw [swap_comm i j]; exact adj j i l (Ne.symm hij) hkl
      by_cases h4 : j = l
      · subst h4; rw [swap_comm i j, swap_comm k j]; exact adj j i k (Ne.symm hij) (Ne.symm hkl)
      exfalso
      apply h
      intro x
      by_cases hx : x = i ∨ x = j
      · right
        rcases hx with rfl | rfl
        · exact swap_apply_of_ne_of_ne h1 h2
        · exact swap_apply_of_ne_of_ne h3 h4
      · push Not at hx
        exact Or.inl (swap_apply_of_ne_of_ne hx.1 hx.2)
  · -- generation by products of two disjoint transpositions
    set K := Subgroup.closure {y | ∃ u v : Perm α, u.IsSwap ∧ v.IsSwap ∧ y = cocyc X u v} with hK
    -- splitting a transposition off an involution
    have split : ∀ σ : Perm α, σ * σ = 1 → σ ≠ 1 → ∃ s ρ : Perm α, s.IsSwap ∧ σ = s * ρ ∧
        ρ * ρ = 1 ∧ Perm.Disjoint s ρ ∧ ρ.support.card < σ.support.card := by
      intro σ hσ h1
      obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
        by_contra hh; push Not at hh; exact h1 (Equiv.ext hh)
      have hs : ∀ x, σ (σ x) = x := fun x => by
        have := congrArg (fun p : Perm α => p x) hσ
        simpa using this
      have hd : Perm.Disjoint (swap a (σ a)) (swap a (σ a) * σ) := by
        intro x
        by_cases hx : x = a ∨ x = σ a
        · right
          rcases hx with rfl | rfl
          · simp
          · simp [hs]
        · push Not at hx
          exact Or.inl (swap_apply_of_ne_of_ne hx.1 hx.2)
      have e : σ = swap a (σ a) * (swap a (σ a) * σ) := by
        rw [← mul_assoc, swap_mul_self, one_mul]
      have hsw : (swap a (σ a)).IsSwap := ⟨a, σ a, ha.symm, rfl⟩
      refine ⟨swap a (σ a), swap a (σ a) * σ, hsw, e, ?_, hd, ?_⟩
      · have c : swap a (σ a) * (swap a (σ a) * σ) = swap a (σ a) * σ * swap a (σ a) := hd.commute
        have : swap a (σ a) * σ * (swap a (σ a) * σ) = σ * σ := by
          rw [← mul_assoc, ← c, ← e]
        rw [this, hσ]
      · have h5 := hd.card_support_mul
        rw [← e, supp_two hsw] at h5
        omega
    have all : ∀ N : ℕ, ∀ σ : Perm α, σ.support.card ≤ N → EvInv σ → X σ ∈ K := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
      intro σ hN hσ
      by_cases h1 : σ = 1
      · rw [h1, hX.one]; exact K.one_mem
      obtain ⟨s, ρ, hs, rfl, hρ, hd, hlt⟩ := split σ hσ.2 h1
      have sg : Perm.sign ρ = -1 := by
        have := Perm.mem_alternatingGroup.mp hσ.1
        rw [Perm.sign_mul, hs.sign_eq] at this
        have h := congrArg (fun t => -1 * t) this
        simpa using h
      have h2 : ρ ≠ 1 := by
        rintro rfl
        rw [Perm.sign_one] at sg
        exact absurd sg (by decide)
      obtain ⟨s', ρ', hs', rfl, hρ', hd', hlt'⟩ := split ρ hρ h2
      have dss : Perm.Disjoint s s' := by
        rw [Perm.disjoint_iff_disjoint_support] at hd ⊢
        rw [hd'.support_mul] at hd
        exact hd.mono_right Finset.subset_union_left
      have dsr : Perm.Disjoint s ρ' := by
        rw [Perm.disjoint_iff_disjoint_support] at hd ⊢
        rw [hd'.support_mul] at hd
        exact hd.mono_right Finset.subset_union_right
      have er : EvInv ρ' := by
        refine ⟨?_, hρ'⟩
        rw [Perm.mem_alternatingGroup]
        rw [Perm.sign_mul, hs'.sign_eq] at sg
        simpa using sg
      have es := evInv_mul hs hs' dss
      have c : s * s' * ρ' = ρ' * (s * s') := (dsr.mul_left hd').commute
      rw [← mul_assoc, ← hX.mul _ _ es er c, ← Wd s s' hs hs' dss]
      exact K.mul_mem (Subgroup.subset_closure ⟨s, s', hs, hs', rfl⟩)
        (ih _ (lt_of_lt_of_le (hlt'.trans hlt) hN) ρ' le_rfl er)
    intro y
    refine (Subgroup.closure_le K).mpr ?_ (hgen y)
    rintro _ ⟨σ, hσ, rfl⟩
    exact all _ σ le_rfl hσ

end Involutions

/-! ## The solution group of `M_H` -/

section Solution

variable (H : Type*) [Group H]

theorem matrixOf_eq_one (T : T2 H) (h : O2 H) : matrixOf H T h = 1 ↔ h ∈ T.1 := by
  classical
  unfold matrixOf
  split_ifs with hh <;> simp [hh]

theorem o2_sq (a : O2 H) : (a : H) * a = 1 := by
  have := pow_orderOf_eq_one (a : H)
  rwa [a.2, pow_two] at this

theorem o2_ne (a : O2 H) : (a : H) ≠ 1 := by
  intro h
  have := a.2
  rw [h, orderOf_one] at this
  omega

theorem rel_lift : ∀ r ∈ {r | SolRel (matrixOf H) r},
    FreeGroup.lift (fun h : O2 H => (h : H)) r = 1 := by
  classical
  intro r hr
  cases hr with
  | sq i => rw [map_pow, FreeGroup.lift_apply_of, pow_two, o2_sq]
  | comm k i j hi hj =>
    rw [matrixOf_eq_one] at hi hj
    obtain ⟨T, a, b, c, hT, h1, h2, h3, h4⟩ := k
    subst hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have : Commute (i : H) (j : H) := by
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first | exact Commute.refl _ | assumption | (apply Commute.symm; assumption)
    rw [this.eq]; group
  | row k L hL hk =>
    simp only [matrixOf_eq_one] at hk
    obtain ⟨T, a, b, c, hT, h1, h2, h3, h4⟩ := k
    subst hT
    have hab : a ≠ b := by
      rintro rfl; rw [o2_sq, one_mul] at h4; exact o2_ne H c h4
    have hbc : b ≠ c := by
      rintro rfl; rw [mul_assoc, o2_sq, mul_one] at h4; exact o2_ne H a h4
    have hac : a ≠ c := by
      rintro rfl
      rw [h1.eq, mul_assoc, o2_sq, mul_one] at h4; exact o2_ne H b h4
    have hp : List.Perm [a, b, c] L := by
      rw [List.perm_ext_iff_of_nodup (by simp [hab, hbc, hac]) hL]
      intro x; rw [hk]; simp
    rw [map_list_prod, List.map_map]
    have hp' := hp.map (fun h : O2 H => (h : H))
    have := hp'.prod_eq' (by simp [h1, h2, h3])
    have e : (FreeGroup.lift (fun h : O2 H => (h : H))) ∘ FreeGroup.of = fun h : O2 H => (h : H) := by
      ext x; simp
    rw [e, ← this]
    simpa [mul_assoc] using h4

/-- The canonical homomorphism `Γ(M_H, 0) → H`, `x_h ↦ h` (Corollary 6.3 of the paper). -/
def canon : SolutionGroup (matrixOf H) →* H := PresentedGroup.toGroup (rel_lift H)

theorem canon_of (h : O2 H) : canon H (PresentedGroup.of h) = h := PresentedGroup.toGroup.of _

variable {H}

theorem x_sq (a : O2 H) :
    (PresentedGroup.of a * PresentedGroup.of a : SolutionGroup (matrixOf H)) = 1 := by
  have := PresentedGroup.one_of_mem (rels := {r | SolRel (matrixOf H) r}) (SolRel.sq a)
  rwa [map_pow, pow_two] at this

theorem x_row (a b c : O2 H) (h1 : Commute (a : H) b) (h : (a : H) * b = c) :
    (PresentedGroup.of a * PresentedGroup.of b : SolutionGroup (matrixOf H))
      = PresentedGroup.of c := by
  classical
  have hab : a ≠ b := by
    rintro rfl; rw [o2_sq] at h; exact o2_ne H c h.symm
  have hbc : b ≠ c := by
    rintro rfl; exact o2_ne H a (mul_eq_right.mp h)
  have hac : a ≠ c := by
    rintro rfl; exact o2_ne H b (mul_eq_left.mp h)
  have k1 : Commute (a : H) (c : H) := h ▸ (Commute.refl _).mul_right h1
  have k2 : Commute (b : H) (c : H) := h ▸ h1.symm.mul_right (Commute.refl _)
  let T : T2 H := ⟨{a, b, c}, a, b, c, rfl, h1, k1, k2, by rw [h, o2_sq]⟩
  have := PresentedGroup.one_of_mem (rels := {r | SolRel (matrixOf H) r})
    (SolRel.row T [a, b, c] (by simp [hab, hbc, hac]) (by
      intro x; rw [matrixOf_eq_one]; simp [T]))
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul] at this
  have e := x_sq c
  rw [← mul_assoc] at this
  exact mul_right_cancel (this.trans e.symm)

end Solution

section Final

variable {n : ℕ}

theorem evInv_order {σ : Perm (Fin n)} (h : EvInv σ) (h1 : σ ≠ 1) :
    orderOf (⟨σ, h.1⟩ : alternatingGroup (Fin n)) = 2 := by
  apply orderOf_eq_prime
  · rw [pow_two]; exact Subtype.ext h.2
  · intro e; exact h1 (congrArg Subtype.val e)

open Classical in
/-- `x_σ` for an even involution `σ`, and `1` for all other permutations. -/
noncomputable def xx (σ : Perm (Fin n)) : SolutionGroup (matrixOf (alternatingGroup (Fin n))) :=
  if h : EvInv σ ∧ σ ≠ 1 then PresentedGroup.of ⟨⟨σ, h.1.1⟩, evInv_order h.1 h.2⟩ else 1

theorem xx_comm2 : Comm2 (xx (n := n)) := by
  have one : xx (1 : Perm (Fin n)) = 1 := by simp [xx]
  refine ⟨one, fun σ τ hσ hτ hc => ?_⟩
  by_cases h1 : σ = 1
  · rw [h1, one, one_mul, one_mul]
  by_cases h2 : τ = 1
  · rw [h2, one, mul_one, mul_one]
  have eσ : xx σ = PresentedGroup.of ⟨⟨σ, hσ.1⟩, evInv_order hσ h1⟩ := dite_eq_left ⟨hσ, h1⟩
  have eτ : xx τ = PresentedGroup.of ⟨⟨τ, hτ.1⟩, evInv_order hτ h2⟩ := dite_eq_left ⟨hτ, h2⟩
  by_cases h3 : σ * τ = 1
  · have : σ = τ := by
      rw [eq_inv_of_mul_eq_one_left h3, inv_eq_of_mul_eq_one_left hτ.2]
    subst this
    rw [h3, one, eσ, x_sq]
  · have hm : EvInv (σ * τ) := ⟨(alternatingGroup (Fin n)).mul_mem hσ.1 hτ.1, by
      calc σ * τ * (σ * τ) = σ * τ * (τ * σ) := by rw [← hc]
        _ = σ * (τ * τ) * σ := by group
        _ = 1 := by rw [hτ.2, mul_one, hσ.2]⟩
    have em : xx (σ * τ) = PresentedGroup.of ⟨⟨σ * τ, hm.1⟩, evInv_order hm h3⟩ :=
      dite_eq_left ⟨hm, h3⟩
    rw [eσ, eτ, em]
    exact x_row _ _ _ (Subtype.ext hc) (Subtype.ext rfl)

theorem of_eq_xx (a : O2 (alternatingGroup (Fin n))) :
    EvInv (a.1 : Perm (Fin n)) ∧ (PresentedGroup.of a :
      SolutionGroup (matrixOf (alternatingGroup (Fin n)))) = xx (a.1 : Perm (Fin n)) := by
  have h : EvInv (a.1 : Perm (Fin n)) := ⟨a.1.2, congrArg Subtype.val (o2_sq _ a)⟩
  have h1 : (a.1 : Perm (Fin n)) ≠ 1 := fun e => o2_ne _ a (Subtype.ext e)
  exact ⟨h, (dite_eq_left (c := EvInv (a.1 : Perm (Fin n)) ∧ (a.1 : Perm (Fin n)) ≠ 1)
    ⟨h, h1⟩).symm⟩

/-- For `n ≥ 8` the canonical map `x_h ↦ h` is an isomorphism from `Γ(M_{A_n}, 0)` to `A_n`. -/
theorem canon_bijective (hn : 8 ≤ n) :
    Function.Bijective (canon (alternatingGroup (Fin n))) := by
  have hφ : ∀ σ : Perm (Fin n), EvInv σ →
      ((alternatingGroup (Fin n)).subtype.comp (canon _)) (xx σ) = σ := by
    intro σ hσ
    by_cases h1 : σ = 1
    · rw [h1, xx_comm2.one, map_one]
    · rw [show xx σ = PresentedGroup.of ⟨⟨σ, hσ.1⟩, evInv_order hσ h1⟩ from
        dite_eq_left ⟨hσ, h1⟩, MonoidHom.comp_apply, canon_of]
      rfl
  have inj := main_inj (by simpa using hn) (xx_comm2 (n := n))
    ((alternatingGroup (Fin n)).subtype.comp (canon _)) hφ (by
      intro y
      have hy : y ∈ Subgroup.closure (Set.range (PresentedGroup.of
          (rels := {r | SolRel (matrixOf (alternatingGroup (Fin n))) r}))) := by
        rw [PresentedGroup.closure_range_of]; exact Subgroup.mem_top y
      refine (Subgroup.closure_mono ?_) hy
      rintro _ ⟨a, rfl⟩
      exact ⟨_, (of_eq_xx a).1, (of_eq_xx a).2⟩)
  refine ⟨fun x y h => inj (by simp only [MonoidHom.comp_apply, h]), ?_⟩
  -- surjectivity: `A_n` is generated by products of two disjoint transpositions, hence the range,
  -- a normal subgroup containing one of them, is everything
  rw [← MonoidHom.range_eq_top]
  have h5 : 5 ≤ Nat.card (Fin n) := by simp; omega
  have nrm : (canon (alternatingGroup (Fin n))).range.Normal := by
    have hr : (canon (alternatingGroup (Fin n))).range
        = Subgroup.closure (Set.range fun a : O2 (alternatingGroup (Fin n)) => a.1) := by
      rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
        ← Set.range_comp]
      congr 1
      ext x
      simp [canon_of]
    rw [hr]
    apply Subgroup.closure_normal_of_conj_mem
    sorry
  sorry

/-- Remark 6.9 of arXiv:2311.04889 is correct: `Γ(M_{A_n}, 0) ≅ A_n` for all `n ≥ 8`. -/
theorem solution : Statement := fun _ hn =>
  ⟨MulEquiv.ofBijective _ (canon_bijective hn)⟩

end Final

end Swarm
