
/-! ### generic independence -/
section core
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {B γ δ : Type}

/-- `R u` and `R v` agree outside `s` points -/
def Ap (R : (B → ℤ) → (γ → ℤ) → Prop) (s : ℕ) (u v : B → ℤ) : Prop :=
  ∃ P : Fin s → ℤ, ∀ w : γ → ℤ, (∀ j i, w j ≠ P i) → (R u w ↔ R v w)

variable {R : (B → ℤ) → (γ → ℤ) → Prop}

lemma Ap.symm {s : ℕ} {u v : B → ℤ} (h : Ap R s u v) : Ap R s v u := by
  obtain ⟨P, h⟩ := h; exact ⟨P, fun w hw => (h w hw).symm⟩

lemma Ap.trans {s t : ℕ} {u v x : B → ℤ} (h : Ap R s u v) (h' : Ap R t v x) :
    Ap R (s + t) u x := by
  obtain ⟨P, h⟩ := h; obtain ⟨Q, h'⟩ := h'
  refine ⟨Fin.append P Q, fun w hw => (h w fun j i => ?_).trans (h' w fun j i => ?_)⟩
  · simpa using hw j (Fin.castAdd t i)
  · simpa using hw j (Fin.natAdd s i)

lemma Ap.df [Finite B] [Finite γ]
    (hR : Df L (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j)))) (s : ℕ)
    (f g : B → δ) [Finite δ] :
    Df L (fun x : δ → ℤ => Ap R s (fun e => x (f e)) (fun e => x (g e))) := by
  refine Df.exF (Df.allF (.imp (Df.allι fun j => Df.allι fun i => ?_) (.iff ?_ ?_)))
  · exact (Df.eq (α := (δ ⊕ Fin s) ⊕ γ) (.inr j) (.inl (.inr i))).not
  · exact hR.re (β := (δ ⊕ Fin s) ⊕ γ) (Sum.elim (fun e => .inl (.inl (f e))) .inr)
  · exact hR.re (β := (δ ⊕ Fin s) ⊕ γ) (Sum.elim (fun e => .inl (.inl (g e))) .inr)

lemma ap_near [Finite B] {m : ℤ} (hm0 : 0 ≤ m)
    (hm : Bd (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))) m)
    (o : B → ℤ) : ∃ s, Ap R s o (fun e => 1 + o e) := by
  obtain ⟨s, P, hP⟩ := cover (Set.finite_iUnion fun e : B => Set.finite_Icc (o e - m - 1) (o e + m + 1))
  refine ⟨s, P, fun w hw => hm (Sum.elim o w) (Sum.elim (fun e => 1 + o e) w) ?_⟩
  have hw' : ∀ e j, w j < o e - m - 1 ∨ o e + m + 1 < w j := by
    intro e j
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := hP (w j) (Set.mem_iUnion.2 ⟨e, hc.1, hc.2⟩)
    exact hw j i hi
  rintro (i | i) (j | j) <;> try exact ⟨Iff.rfl, fun _ => rfl⟩
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, abs_le]
  · exact ⟨by omega, fun _ => by omega⟩
  · have := hw' i j; exact ⟨by omega, by omega⟩
  · have := hw' j i; exact ⟨by omega, by omega⟩

lemma ap_all (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite B] [Finite γ]
    (hR : Df L (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))))
    (h1 : ¬ D0 L 1) {F : Set ℤ} (hF : F.Finite) (hT : T2 L F) {o : B → ℤ} (ho : ∀ e, o e ∈ F) :
    ∃ s, ∀ x y : ℤ, Ap R s (fun e => x + o e) (fun e => y + o e) := by
  obtain ⟨m, hm0, hm⟩ := (hL hR).bd
  obtain ⟨s₁, hs₁⟩ := ap_near hm0 hm o
  have hsh : ∀ s (u v : B → ℤ) c, Ap R s (fun e => u e + c) (fun e => v e + c) ↔ Ap R s u v := by
    intro s u v c
    obtain ⟨m, _, hm⟩ := (hL (Ap.df (δ := B ⊕ B) hR s .inl .inr)).bd
    exact bd_shift hm (Sum.elim u v) c
  let A : (B → ℤ) → ℤ → Prop := fun u y => ∃ v : B → ℤ, (∀ e, v e - y ∈ F) ∧ Ap R s₁ u v
  have hA1 : A o 1 := ⟨_, fun e => by simpa using ho e, hs₁⟩
  have hAdf : ∀ {δ : Type} [Finite δ] (f : B → δ) (g : δ),
      Df L (fun x : δ → ℤ => A (fun e => x (f e)) (x g)) := by
    intro δ _ f g
    refine Df.exF (.and (Df.allι fun e => ?_) ?_)
    · exact hT.df (α := δ ⊕ B) (.inl g) (.inr e)
    · exact Ap.df (δ := δ ⊕ B) hR s₁ (fun e => .inl (f e)) .inr
  have hAsh : ∀ u y c, A (fun e => u e + c) (y + c) ↔ A u y := by
    intro u y c
    obtain ⟨m, _, hm⟩ := (hL (hAdf (δ := B ⊕ Unit) .inl (.inr ()))).bd
    exact bd_shift hm (Sum.elim u fun _ => y) c
  have hFB : {v : B → ℤ | ∀ e, v e ∈ F}.Finite := Set.Finite.pi' fun _ => hF
  -- infinitely many
  have hinf : {d | A o d}.Infinite := by
    by_contra hc
    rw [Set.not_infinite] at hc
    obtain ⟨t, Q, hQ⟩ := cover hc
    let E : ℤ → ℤ → Prop := fun x y => ∃ u : B → ℤ, (∀ e, u e - x ∈ F) ∧ A u y ∧
      ∃ Q : Fin t → ℤ, ∀ z, A u z → ∃ i, z = Q i
    have hE : Df L (fun v : Fin 2 → ℤ => E (v 0) (v 1)) := by
      refine Df.exF (.and (Df.allι fun e => ?_) (.and ?_ (Df.exF (Df.all1 (.imp ?_ (Df.exι fun i => ?_))))))
      · exact hT.df (α := Fin 2 ⊕ B) (.inl 0) (.inr e)
      · exact hAdf (δ := Fin 2 ⊕ B) .inr (.inl 1)
      · exact hAdf (δ := ((Fin 2 ⊕ B) ⊕ Fin t) ⊕ Unit) (fun e => .inl (.inl (.inr e))) (.inr ())
      · exact Df.eq (α := ((Fin 2 ⊕ B) ⊕ Fin t) ⊕ Unit) (.inr ()) (.inl (.inr i))
    refine h1 ⟨{d | E 0 d}, ?_, ⟨o, fun e => by simpa using ho e, hA1, Q, hQ⟩, ?_⟩
    · refine (hFB.biUnion (t := fun u => {y | A u y ∧
        ∃ Q : Fin t → ℤ, ∀ z, A u z → ∃ i, z = Q i}) fun u _ => ?_).subset ?_
      · by_cases hQ : ∃ Q : Fin t → ℤ, ∀ z, A u z → ∃ i, z = Q i
        · obtain ⟨Q, hQ⟩ := hQ
          refine (Set.finite_range Q).subset ?_
          rintro y ⟨hy, _⟩
          obtain ⟨i, hi⟩ := hQ y hy
          exact ⟨i, hi.symm⟩
        · refine Set.finite_empty.subset ?_
          rintro y ⟨_, hy⟩; exact hQ hy
      · rintro y ⟨u, h1, h2, h3⟩
        simp only [Set.mem_iUnion]
        exact ⟨u, fun e => by simpa using h1 e, h2, h3⟩
    · refine hE.congr fun v => ?_
      obtain ⟨m, _, hm⟩ := (hL hE).bd
      have := bd_shift hm ![0, v 1 - v 0] (v 0)
      simpa using this
  -- pigeonhole
  obtain ⟨o', ho', hinf'⟩ : ∃ o' ∈ {v : B → ℤ | ∀ e, v e ∈ F},
      {d | Ap R s₁ o (fun e => d + o' e)}.Infinite := by
    by_contra hc
    push Not at hc
    refine hinf ((hFB.biUnion fun v hv => hc v hv).subset ?_)
    rintro d ⟨v, hv, hv'⟩
    simp only [Set.mem_iUnion]
    refine ⟨fun e => v e - d, hv, ?_⟩
    simpa using hv'
  obtain ⟨m', hm0', hm'⟩ := (hL (Ap.df (δ := B ⊕ B) hR (s₁ + s₁) .inl .inr)).bd
  obtain ⟨S, hS0, hS⟩ := bdd_abs hF
  obtain ⟨d, hd, d', hd', hdd⟩ := infinite_gap hinf' (m' + 2 * S)
  have hk : Ap R (s₁ + s₁) (fun e => o e + -(d' - d)) o := by
    have h2 : Ap R s₁ (fun e => o e + -(d'-d)) (fun e => d + o' e) := by
      have := (hsh s₁ _ _ (-(d'-d))).2 hd'
      convert this using 2; ring
    exact h2.trans hd.symm
  have hfar : ∀ x k, m' + 2 * S < k →
      Ap R (s₁ + s₁) (fun e => x + o e) (fun e => x + k + o e) := by
    intro x k hk'
    refine (hm' (Sum.elim (fun e => o e + -(d' - d)) o)
      (Sum.elim (fun e => x + o e) (fun e => x + k + o e)) ?_).1 hk
    have hSo := fun e => hS _ (ho e)
    rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, abs_le]
    · exact ⟨by omega, fun _ => by omega⟩
    · have h1 := hSo i; have h2 := hSo j; exact ⟨by omega, by omega⟩
    · have h1 := hSo i; have h2 := hSo j; exact ⟨by omega, by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
  refine ⟨(s₁ + s₁) + (s₁ + s₁), fun x y => ?_⟩
  have e1 := hfar x (max x y + (m' + 2 * S) + 1 - x) (by omega)
  have e2 := hfar y (max x y + (m' + 2 * S) + 1 - y) (by omega)
  rw [show x + (max x y + (m' + 2 * S) + 1 - x) = max x y + (m' + 2 * S) + 1 by ring] at e1
  rw [show y + (max x y + (m' + 2 * S) + 1 - y) = max x y + (m' + 2 * S) + 1 by ring] at e2
  exact e1.trans e2.symm

/-- translation trick -/
lemma generic_eq [Finite γ] {m S : ℤ} (hm0 : 0 ≤ m)
    (hm : Bd (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))) m)
    (hS0 : 0 ≤ S) (s : ℕ) : ∃ N : ℤ, ∀ (o₁ o₂ : B → ℤ), (∀ e, -S ≤ o₁ e ∧ o₁ e ≤ S) →
      (∀ e, -S ≤ o₂ e ∧ o₂ e ≤ S) → ∀ (x y : ℤ) (w : γ → ℤ), (∀ j, ¬ |x - w j| ≤ m + 2 * S) →
      (∀ j, w j + N < y) → x + N < y →
      Ap R s (fun e => x + o₁ e) (fun e => y + o₂ e) →
      (R (fun e => x + o₁ e) w ↔ R (fun e => y + o₂ e) w) := by
  classical
  have := Fintype.ofFinite γ
  let n := Fintype.card (γ × Fin s)
  refine ⟨n + m + 2 * S + 1, ?_⟩
  intro o₁ o₂ h1 h2 x y w hx hy hxy ⟨P, hP⟩
  let W : Fin (n + 1) → γ → ℤ := fun i j => if w j < x then w j - i else w j + i
  obtain ⟨i, hi⟩ : ∃ i, ∀ j k, W i j ≠ P k := by
    by_contra hc
    push Not at hc
    choose f g hfg using hc
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (f i, g i))
      (by simp [n])
    simp only [Prod.mk.injEq] at he
    have e1 := hfg a; have e2 := hfg b
    rw [he.1, he.2, ← e2] at e1
    apply hab
    ext
    simp only [W] at e1
    split_ifs at e1 <;> omega
  have hile : (i : ℤ) ≤ n := by have := i.2; omega
  have hx' : ∀ j, x - w j < -(m + 2*S) ∨ m + 2*S < x - w j := fun j => by
    have := hx j; rw [abs_le] at this; omega
  have k1 : R (fun e => x + o₁ e) w ↔ R (fun e => x + o₁ e) (W i) := by
    refine hm (Sum.elim (fun e => x + o₁ e) w) (Sum.elim (fun e => x + o₁ e) (W i)) ?_
    rintro (a | a) (b | b) <;> try exact ⟨Iff.rfl, fun _ => rfl⟩
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, abs_le, W]
    · have := h1 a; have := hx' b; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := h1 b; have := hx' a; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := hx' a; have := hx' b; split_ifs <;> exact ⟨by omega, by omega⟩
  have k2 : R (fun e => y + o₂ e) w ↔ R (fun e => y + o₂ e) (W i) := by
    refine hm (Sum.elim (fun e => y + o₂ e) w) (Sum.elim (fun e => y + o₂ e) (W i)) ?_
    rintro (a | a) (b | b) <;> try exact ⟨Iff.rfl, fun _ => rfl⟩
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, abs_le, W]
    · have := h2 a; have := hy b; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := h2 b; have := hy a; split_ifs <;> exact ⟨by omega, by omega⟩
    · have := hx' a; have := hx' b; split_ifs <;> exact ⟨by omega, by omega⟩
  rw [k1, k2]
  exact hP _ hi

/-- moving one block -/
lemma move (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite B] [Finite γ]
    (hR : Df L (fun v : B ⊕ γ → ℤ => R (fun e => v (.inl e)) (fun j => v (.inr j))))
    (h1 : ¬ D0 L 1) {o : B → ℤ} (ho : ∀ e, D0 L (o e)) :
    ∃ F : Set ℤ, F.Finite ∧ (∀ k ∈ F, D0 L k) ∧ ∀ (x x' : ℤ) (w : γ → ℤ),
      (∀ j, w j - x ∉ F) → (∀ j, w j - x' ∉ F) →
      (R (fun e => x + o e) w ↔ R (fun e => x' + o e) w) := by
  classical
  obtain ⟨F, hF, hT, hoF⟩ := common_F ho
  obtain ⟨m, hm0, hm⟩ := (hL hR).bd
  obtain ⟨S, hS0, hS⟩ := bdd_abs hF
  obtain ⟨s, hs⟩ := ap_all hL hR h1 hF hT hoF
  let C := m + 2 * S
  let ι := γ × Set.Icc (-C) C
  let H : ℤ → (γ → ℤ) → Prop := fun x w => ∃ u : B → ℤ, (∀ e, u e - x ∈ F) ∧
    ∀ Q : ι → ℤ, ∃ y, (∀ i, y ≠ Q i) ∧ ∃ v : B → ℤ, (∀ e, v e - y ∈ F) ∧ Ap R s u v ∧
      ¬ (R u w ↔ R v w)
  have hH : Df L (fun v : Unit ⊕ γ → ℤ => H (v (.inl ())) (fun j => v (.inr j))) := by
    refine Df.exF (.and (Df.allι fun e => ?_) (Df.allF (Df.ex1 (.and (Df.allι fun i => ?_)
      (Df.exF (.and (Df.allι fun e => ?_) (.and ?_ (.not (.iff ?_ ?_)))))))))
    · exact hT.df (α := (Unit ⊕ γ) ⊕ B) (.inl (.inl ())) (.inr e)
    · exact (Df.eq (α := (((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) (.inr ()) (.inl (.inr i))).not
    · exact hT.df (α := ((((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) ⊕ B) (.inl (.inr ())) (.inr e)
    · exact Ap.df (δ := ((((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) ⊕ B) hR s
        (fun e => .inl (.inl (.inl (.inr e)))) .inr
    · exact hR.re (β := ((((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) ⊕ B)
        (Sum.elim (fun e => .inl (.inl (.inl (.inr e)))) (fun j => .inl (.inl (.inl (.inl (.inr j))))))
    · exact hR.re (β := ((((Unit ⊕ γ) ⊕ B) ⊕ ι) ⊕ Unit) ⊕ B)
        (Sum.elim .inr (fun j => .inl (.inl (.inl (.inl (.inr j))))))
  have hC : ∀ x w, H x w → ∃ j, |x - w j| ≤ C := by
    rintro x w ⟨u, hu, hQ⟩
    by_contra hc
    push Not at hc
    obtain ⟨y, hy, v, hv, huv, hne⟩ := hQ (fun i => w i.1 + i.2)
    have hy' : ∀ j, ¬ |y - w j| ≤ C := fun j hj =>
      hy (j, ⟨y - w j, abs_le.1 hj⟩) (by simp)
    obtain ⟨s', hs'⟩ := ap_all hL hR h1 hF hT hv
    obtain ⟨N₁, hN₁⟩ := generic_eq (R := R) hm0 hm hS0 (s + s')
    obtain ⟨N₂, hN₂⟩ := generic_eq (R := R) hm0 hm hS0 s'
    obtain ⟨M, hM0, hM⟩ := bdd_abs (Set.finite_range w)
    let z := M + |x| + |y| + |N₁| + |N₂| + 1
    have a1 := le_abs_self x; have a2 := le_abs_self y
    have a3 := le_abs_self N₁; have a4 := le_abs_self N₂
    have b1 := abs_nonneg x; have b2 := abs_nonneg y
    have b3 := abs_nonneg N₁; have b4 := abs_nonneg N₂
    have hw : ∀ j, w j ≤ M := fun j => (hM _ ⟨j, rfl⟩).2
    have eu : (fun e => x + (u e - x)) = u := by funext e; ring
    have ev : (fun e => y + (v e - y)) = v := by funext e; ring
    have ap1 := hs' y z
    have r1 := hN₁ (fun e => u e - x) (fun e => v e - y) (fun e => hS _ (hu e))
      (fun e => hS _ (hv e)) x z w (fun j => not_le.2 (hc j)) (fun j => by have := hw j; omega)
      (by omega) (by rw [eu]; refine huv.trans ?_; rw [ev] at ap1; exact ap1)
    have r2 := hN₂ (fun e => v e - y) (fun e => v e - y) (fun e => hS _ (hv e))
      (fun e => hS _ (hv e)) y z w hy' (fun j => by have := hw j; omega)
      (by omega) ap1
    rw [eu] at r1; rw [ev] at r2
    exact hne (r1.trans r2.symm)
  obtain ⟨F', hF', hD, hhit⟩ := hitting hL hH hC
  refine ⟨F', hF', hD, fun x x' w hx hx' => ?_⟩
  have key : ∀ x, (∀ j, w j - x ∉ F') → ∃ Q : ι → ℤ, ∀ y, (∀ i, y ≠ Q i) →
      (R (fun e => x + o e) w ↔ R (fun e => y + o e) w) := by
    intro x hx
    by_contra hc
    push Not at hc
    have : H x w := by
      refine ⟨fun e => x + o e, fun e => by simpa using hoF e, fun Q => ?_⟩
      obtain ⟨y, hy, hne⟩ := hc Q
      exact ⟨y, hy, fun e => y + o e, fun e => by simpa using hoF e, hs x y, by tauto⟩
    obtain ⟨j, hj⟩ := hhit x w this
    exact hx j hj
  obtain ⟨Q, hQ⟩ := key x hx
  obtain ⟨Q', hQ'⟩ := key x' hx'
  obtain ⟨y, hy⟩ := ((Set.finite_range Q).union (Set.finite_range Q')).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_range, not_or, not_exists] at hy
  exact (hQ y fun i e => hy.1 i e.symm).trans (hQ' y fun i e => hy.2 i e.symm).symm
end core
