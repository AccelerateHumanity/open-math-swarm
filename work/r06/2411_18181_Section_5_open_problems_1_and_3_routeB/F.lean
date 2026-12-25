
/-! ### spaces in which 1 is not a bounded difference -/
section classify
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {α : Type}

lemma exact_inv (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df (relLang lt) P)
    [Finite α] {P : (α → ℤ) → Prop} (hP : Df L P) (h1 : ¬ D0 L 1) (a b : α → ℤ)
    (hab : ∀ i j, D0 L (a i - a j) ∨ D0 L (b i - b j) → a i - a j = b i - b j) : P a ↔ P b := by
  classical
  let σ : Setoid α :=
    { r := fun i j => D0 L (a i - a j)
      iseqv := ⟨fun i => by simpa using D0.zero,
        fun h => by have := h.neg; rwa [neg_sub] at this,
        fun h h' => by have := h.add h'; rwa [sub_add_sub_cancel] at this⟩ }
  let ρ : α → α := fun i => (Quotient.mk σ i).out
  have hρ : ∀ i, D0 L (a i - a (ρ i)) := fun i => σ.symm (Quotient.mk_out (s := σ) i)
  have hne : ∀ i k, ρ i ≠ ρ k → ¬ D0 L (a i - a (ρ k)) := by
    intro i k hik h
    apply hik
    have e : σ i k := σ.trans (show σ i (ρ k) from h) (Quotient.mk_out (s := σ) k)
    simp only [ρ]; rw [Quotient.sound e]
  let o : α → ℤ := fun i => a i - a (ρ i)
  obtain ⟨K, hK⟩ := move_all hL hP h1 ρ (o := o) hρ
  have e1 : ∀ i, a (ρ i) + o i = a i := fun i => by simp only [o]; ring
  have e2 : ∀ i, b (ρ i) + o i = b i := fun i => by
    have := hab _ _ (.inl (hρ i)); simp only [o]; omega
  have := hK a b (fun i k hik => .inl (by rw [e1]; exact hne i k hik))
    (fun i k hik => .inl (by
      rw [e2]; intro h
      have := hab _ _ (.inr h)
      exact hne i k hik (this ▸ h)))
  simp only [e1, e2] at this
  exact this

/-- close and congruent mod `n` -/
def Nr (n : ℕ) (m : ℤ) (a : α → ℤ) (i j : α) : Prop := (n : ℤ) ∣ a i - a j ∧ |a i - a j| ≤ m

lemma Nr.symm {n : ℕ} {m : ℤ} {a : α → ℤ} {i j : α} (h : Nr n m a i j) : Nr n m a j i :=
  ⟨by have := h.1.neg_right; rwa [neg_sub] at this, by rw [abs_sub_comm]; exact h.2⟩

def NPat (n : ℕ) (m : ℤ) (a b : α → ℤ) : Prop :=
  ∀ i j, Nr n m a i j ∨ Nr n m b i j → a i - a j = b i - b j

lemma spreadN [Finite α] {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : 0 ≤ m) (a : α → ℤ) :
    ∃ b : α → ℤ, ∀ i j, ((n : ℤ) ∣ a i - a j → b i - b j = a i - a j) ∧
      (¬ (n : ℤ) ∣ a i - a j → ¬ (n : ℤ) ∣ b i - b j ∧ m < |b i - b j|) := by
  classical
  have := Fintype.ofFinite α
  let σ : Setoid α :=
    { r := fun i j => (n : ℤ) ∣ a i - a j
      iseqv := ⟨fun i => by simp,
        fun h => by have := h.neg_right; rwa [neg_sub] at this,
        fun h h' => by have := dvd_add h h'; rwa [sub_add_sub_cancel] at this⟩ }
  let ρ : α → α := fun i => (Quotient.mk σ i).out
  let e := Fintype.equivFin α
  obtain ⟨M, hM0, hM⟩ := bdd_abs (Set.finite_range a)
  have hM' : ∀ i, -M ≤ a i ∧ a i ≤ M := fun i => hM _ ⟨i, rfl⟩
  let K := m + 2 * M + 1
  let c : α → ℤ := fun i => ((e (ρ i) : ℕ) : ℤ)
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  refine ⟨fun i => a i + n * (K * c i), fun i j => ⟨fun h => ?_, fun h => ⟨fun h' => h ?_, ?_⟩⟩⟩
  · have : ρ i = ρ j := by simp only [ρ]; rw [Quotient.sound (show σ i j from h)]
    simp only [c, this]; ring
  · have e1 : a i - a j = (a i + n * (K * c i) - (a j + n * (K * c j))) - n * (K * (c i - c j)) := by
      ring
    rw [e1]; exact dvd_sub h' (dvd_mul_right _ _)
  · have hc : c i ≠ c j := by
      intro hc
      have h3 : ρ i = ρ j := e.injective (Fin.ext (by simpa [c] using hc))
      exact h (Quotient.exact ((Quotient.out_injective h3)) : σ i j)
    have h1 := hM' i; have h2 := hM' j
    have hK : 1 ≤ K := by omega
    have hKn : K ≤ n * K := by nlinarith
    dsimp only
    rw [lt_abs]
    rcases lt_or_gt_of_ne hc with h3 | h3
    · right
      have : n * K * 1 ≤ n * K * (c j - c i) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have e1 : -(a i + n * (K * c i) - (a j + n * (K * c j))) = n * K * (c j - c i) - a i + a j := by
        ring
      rw [e1]; omega
    · left
      have : n * K * 1 ≤ n * K * (c i - c j) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have e1 : (a i + n * (K * c i) - (a j + n * (K * c j))) = n * K * (c i - c j) + a i - a j := by
        ring
      rw [e1]; omega

lemma trunc_inv (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df (relLang lt) P)
    [Finite α] {P : (α → ℤ) → Prop} (hP : Df L P) (h1 : ¬ D0 L 1) {n : ℕ} (hn : 0 < n)
    (hD : ∀ k, D0 L k ↔ (n : ℤ) ∣ k) :
    ∃ m : ℤ, 0 ≤ m ∧ ∀ a b, NPat n m a b → (P a ↔ P b) := by
  obtain ⟨m', hm⟩ := order_free hL hP h1
  refine ⟨max m' 0, by omega, fun a b hab => ?_⟩
  obtain ⟨a', ha⟩ := spreadN hn (le_max_right m' 0) a
  obtain ⟨b', hb⟩ := spreadN hn (le_max_right m' 0) b
  have ex : ∀ (a a' : α → ℤ), (∀ i j, ((n : ℤ) ∣ a i - a j → a' i - a' j = a i - a j) ∧
      (¬ (n : ℤ) ∣ a i - a j → ¬ (n : ℤ) ∣ a' i - a' j ∧ max m' 0 < |a' i - a' j|)) → (P a ↔ P a') := by
    intro a a' h
    refine exact_inv hL hP h1 a a' fun i j hij => ?_
    rw [hD, hD] at hij
    by_cases hc : (n : ℤ) ∣ a i - a j
    · exact ((h i j).1 hc).symm
    · exact (hij.elim hc ((h i j).2 hc).1).elim
  rw [ex a a' ha, ex b b' hb]
  refine hm a' b' fun i j hij => ?_
  rcases hij with hij | hij
  · have hc : (n : ℤ) ∣ a i - a j := by
      by_contra hc; have := ((ha i j).2 hc).2; omega
    have e1 := (ha i j).1 hc
    have e2 := hab i j (.inl ⟨hc, by rw [← e1]; omega⟩)
    rw [e1, e2, (hb i j).1 (e2 ▸ hc)]
  · have hc : (n : ℤ) ∣ b i - b j := by
      by_contra hc; have := ((hb i j).2 hc).2; omega
    have e1 := (hb i j).1 hc
    have e2 := hab i j (.inr ⟨hc, by rw [← e1]; omega⟩)
    rw [e1, ← e2, (ha i j).1 (e2 ▸ hc)]

lemma nr_mul {n : ℕ} (hn : 0 < n) {m : ℤ} {a : α → ℤ} {i j : α} (h : Nr n m a i j) :
    ∃ k : Set.Icc (-m) m, a i - a j = k * n := by
  obtain ⟨⟨k, hk⟩, h2⟩ := h
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have : |k| ≤ |a i - a j| := by
    rw [hk, abs_mul, Nat.abs_cast]; nlinarith [abs_nonneg k]
  exact ⟨⟨k, abs_le.1 (this.trans h2)⟩, by rw [hk]; ring⟩

lemma npat_of {n : ℕ} (hn : 0 < n) {m : ℤ} {a b : α → ℤ}
    (h : ∀ i j, ∀ k : Set.Icc (-m) m, a i - a j = k * n ↔ b i - b j = k * n) : NPat n m a b := by
  rintro i j (h1 | h1)
  · obtain ⟨k, hk⟩ := nr_mul hn h1
    rw [hk, (h i j k).1 hk]
  · obtain ⟨k, hk⟩ := nr_mul hn h1
    rw [hk, (h i j k).2 hk]

lemma triv_all (h : ∀ k, D0 L k → k = 0)
    (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df (relLang lt) P)
    [Finite α] {P : (α → ℤ) → Prop} (hP : Df L P)
    (L' : FirstOrder.Language.{0,0}) [L'.Structure ℤ] : Df L' P := by
  have h1 : ¬ D0 L 1 := fun hc => by have := h 1 hc; omega
  have : Df L' (fun v => ∃ t : α × α → Prop, (∃ a, P a ∧ ∀ x, t x ↔ a x.1 = a x.2) ∧
      ∀ x, t x ↔ v x.1 = v x.2) :=
    Df.exι fun t => .and (.const _) (Df.allι fun x => .iff (.const _) (Df.eq _ _))
  refine this.congr fun v => ⟨?_, fun hv => ⟨_, ⟨v, hv, fun x => Iff.rfl⟩, fun x => Iff.rfl⟩⟩
  rintro ⟨t, ⟨a, ha, h2⟩, h3⟩
  refine (exact_inv hL hP h1 a v fun i j hij => ?_).1 ha
  have := (h2 (i, j)).symm.trans (h3 (i, j))
  dsimp only at this
  rcases hij with hij | hij
  · have := h _ hij; omega
  · have := h _ hij; omega

lemma plus_all {n : ℕ} (hn : 0 < n) (hd : Df L (fun v : Fin 2 → ℤ => v 1 = v 0 + n)) [Finite α]
    {P : (α → ℤ) → Prop} {m : ℤ} (hm : ∀ a b, NPat n m a b → (P a ↔ P b)) : Df L P := by
  have : Df L (fun v => ∃ t : α × α × Set.Icc (-m) m → Prop,
      (∃ a, P a ∧ ∀ x, t x ↔ a x.1 - a x.2.1 = x.2.2 * n) ∧ ∀ x, t x ↔ v x.1 - v x.2.1 = x.2.2 * n) :=
    Df.exι fun t => .and (.const _) (Df.allι fun x => .iff (.const _) (plus_diff hd _ _ _))
  refine this.congr fun v => ⟨?_, fun hv => ⟨_, ⟨v, hv, fun x => Iff.rfl⟩, fun x => Iff.rfl⟩⟩
  rintro ⟨t, ⟨a, ha, h2⟩, h3⟩
  exact (hm a v (npat_of hn fun i j k => (h2 (i, j, k)).symm.trans (h3 (i, j, k)))).1 ha

lemma codir_all {n : ℕ} (hn : 0 < n)
    (hd : Df L (fun v : Fin 4 → ℤ => v 0 - v 1 = v 2 - v 3 ∧ |v 0 - v 1| = n)) [Finite α]
    {P : (α → ℤ) → Prop} {m : ℤ} (hm : ∀ a b, NPat n m a b → (P a ↔ P b))
    (hneg : ∀ a, P a → P (fun i => - a i)) : Df L P := by
  have h1 : Df L (fun v => ∃ w : Fin 2 → ℤ, ∃ t : α × α × Set.Icc (-m) m → Prop,
      (∃ a, P a ∧ ∀ x, t x ↔ a x.1 - a x.2.1 = x.2.2 * n) ∧ |w 0 - w 1| = n ∧
      ∀ x, t x ↔ G n x.2.2 (w 0) (w 1) (v x.1) (v x.2.1)) := by
    refine Df.exF (Df.exι fun t => .and (.const _) (.and ?_
      (Df.allι fun x => .iff (.const _) ?_)))
    · refine (hd.re (β := α ⊕ Fin 2) ![.inr 0, .inr 1, .inr 0, .inr 1]).congr fun v => ?_
      simp
    · exact G_df (α := α ⊕ Fin 2) hd _ (.inr 0) (.inr 1) (.inl _) (.inl _)
  refine h1.congr fun v => ⟨?_, fun hv => ?_⟩
  · rintro ⟨w, t, ⟨a, ha, h2⟩, h4, h3⟩
    simp only [G, h4, true_and] at h3
    rw [abs_n] at h4
    rcases h4 with h4 | h4 <;> rw [h4] at h3
    · refine (hm a v (npat_of hn fun i j k => (h2 (i, j, k)).symm.trans ((h3 (i, j, k)).trans ?_))).1 ha
      rw [add_sub_cancel_left]
    · have := hneg _ ((hm a (fun i => - v i)
        (npat_of hn fun i j k => (h2 (i, j, k)).symm.trans ((h3 (i, j, k)).trans ?_))).1 ha)
      · simpa using this
      · constructor <;> intro h <;> dsimp only at h ⊢ <;> linarith
  · refine ⟨![0, n], _, ⟨v, hv, fun x => Iff.rfl⟩, by simp, fun x => ?_⟩
    simp [G]

lemma plus_of {n : ℕ} (hn : 0 < n)
    (hd : Df L (fun v : Fin 4 → ℤ => v 0 - v 1 = v 2 - v 3 ∧ |v 0 - v 1| = n)) [Finite α]
    {P : (α → ℤ) → Prop} (hP : Df L P) {m : ℤ} (hm : ∀ a b, NPat n m a b → (P a ↔ P b))
    {a : α → ℤ} (ha : P a) (ha' : ¬ P (fun i => - a i)) :
    Df L (fun v : Fin 2 → ℤ => v 1 = v 0 + n) := by
  have h1 : Df L (fun v : Fin 2 → ℤ => |v 0 - v 1| = n ∧ ∃ w : α → ℤ, P w ∧
      ∀ x : α × α × Set.Icc (-m) m, (a x.1 - a x.2.1 = x.2.2 * n) ↔
        G n x.2.2 (v 0) (v 1) (w x.1) (w x.2.1)) := by
    refine .and ?_ (Df.exF (.and (hP.re (β := Fin 2 ⊕ α) .inr) (Df.allι fun x => .iff (.const _)
      (G_df (α := Fin 2 ⊕ α) hd _ (.inl 0) (.inl 1) (.inr _) (.inr _)))))
    refine (hd.re (β := Fin 2) ![0, 1, 0, 1]).congr fun v => ?_
    simp
  refine h1.congr fun v => ⟨?_, fun hv => ?_⟩
  · rintro ⟨h4, w, hw, h3⟩
    simp only [G, h4, true_and] at h3
    rw [abs_n] at h4
    rcases h4 with h4 | h4
    · exact h4
    · exfalso; apply ha'
      rw [h4] at h3
      refine (hm (fun i => - a i) w (npat_of hn fun i j k => ?_)).2 hw
      constructor
      · intro h
        have hk := k.2
        have := (h3 (i, j, ⟨-k, by constructor <;> have := hk.1 <;> have := hk.2 <;> omega⟩)).1 (by
          dsimp only at h ⊢; linarith)
        dsimp only at this; linarith
      · intro h
        have hk := k.2
        have := (h3 (i, j, ⟨-k, by constructor <;> have := hk.1 <;> have := hk.2 <;> omega⟩)).2 (by
          dsimp only at h ⊢; linarith)
        dsimp only at this ⊢; linarith
  · refine ⟨by rw [hv]; simp, a, ha, fun x => ?_⟩
    simp [G, hv]

/-- `b` arises from `a` by reflecting some clusters -/
def SE (n : ℕ) (m : ℤ) (ε : α → ℤ) (a b : α → ℤ) : Prop :=
  (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, Nr n m a i j ∨ Nr n m b i j →
    b i - b j = ε i * (a i - a j) ∧ ε i = ε j

lemma dist_all {n : ℕ} (hn : 0 < n)
    (hd : Df L (fun v : Fin 2 → ℤ => |v 0 - v 1| = n)) [Finite α]
    {P : (α → ℤ) → Prop} {m : ℤ} (hm : ∀ ε a b, SE n m ε a b → (P a ↔ P b)) : Df L P := by
  have h1 : Df L (fun v => ∃ w : α → ℤ, ∃ t : α × α × Set.Icc (-m) m → Prop,
      (∃ a, P a ∧ ∀ x, t x ↔ a x.2.1 - a x.1 = x.2.2 * n) ∧ (∀ i, |v i - w i| = n) ∧
      ∀ x, (t x ↔ ∃ y, J n x.2.2 (v x.1) (w x.1) (v x.2.1) y) ∧
        (t x → J n x.2.2 (v x.1) (w x.1) (v x.2.1) (w x.2.1))) := by
    refine Df.exF (Df.exι fun t => .and (.const _) (.and (Df.allι fun i =>
      hd.re (β := α ⊕ α) ![.inl i, .inr i]) (Df.allι fun x => .and (.iff (.const _) (Df.ex1 ?_))
        (.imp (.const _) ?_))))
    · exact J_df (α := (α ⊕ α) ⊕ Unit) hn hd _ (.inl (.inl _)) (.inl (.inr _)) (.inl (.inl _)) (.inr ())
    · exact J_df (α := α ⊕ α) hn hd _ (.inl _) (.inr _) (.inl _) (.inr _)
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  refine h1.congr fun v => ⟨?_, fun hv => ?_⟩
  · rintro ⟨w, t, ⟨a, ha, h2⟩, h4, h3⟩
    have hε : ∀ i, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ w i - v i = e * n := by
      intro i
      rcases abs_n.1 (h4 i) with h | h
      · exact ⟨1, .inl rfl, by rw [h]; ring⟩
      · exact ⟨-1, .inr rfl, by rw [h]; ring⟩
    choose ε hε1 hε2 using hε
    refine (hm ε a v ⟨hε1, fun i j hij => ?_⟩).1 ha
    have main : ∃ k : Set.Icc (-m) m, t (i, j, k) := by
      rcases hij with hij | hij
      · obtain ⟨k, hk⟩ := nr_mul hn hij.symm
        exact ⟨k, (h2 (i, j, k)).2 hk⟩
      · obtain ⟨k, hk⟩ := nr_mul hn hij.symm
        have hk2 := k.2
        refine ⟨⟨ε i * k, by rcases hε1 i with e | e <;> rw [e] <;> constructor <;>
          have := hk2.1 <;> have := hk2.2 <;> omega⟩, (h3 _).1.2 ⟨v j + (w i - v i), h4 i, ?_, by ring⟩⟩
        dsimp only
        rw [hk, hε2]
        rcases hε1 i with e | e <;> rw [e] <;> ring
    obtain ⟨k, hk⟩ := main
    have e1 := (h2 _).1 hk
    obtain ⟨-, e2, e3⟩ := (h3 _).2 hk
    dsimp only at e1 e2 e3
    rw [hε2] at e2
    rw [hε2, hε2] at e3
    refine ⟨by linear_combination (-1) * e2 + ε i * e1, (mul_right_cancel₀ hn0 e3).symm⟩
  · refine ⟨fun i => v i + n, _, ⟨v, hv, fun x => Iff.rfl⟩, fun i => by simp, fun x => ?_⟩
    simp only [J, abs_n]
    constructor
    · constructor
      · intro h; exact ⟨v x.2.1 + n, .inl rfl, by rw [h]; ring, by ring⟩
      · rintro ⟨y, -, h, -⟩; rw [h]; ring
    · intro h; exact ⟨.inl rfl, by rw [h]; ring, by ring⟩

/-- reduce to one reflected cluster -/
lemma one_flip [Finite α] {n : ℕ} {m : ℤ} (hm0 : 0 ≤ m) {P : (α → ℤ) → Prop}
    (hm : ∀ a b, NPat n m a b → (P a ↔ P b)) :
    ∀ (N : ℕ) (ε a b : α → ℤ), SE n m ε a b → {i | ε i = -1}.ncard ≤ N → ¬ (P a ↔ P b) →
      ∃ (C : Set α) (r : α) (a c : α → ℤ), (∀ i ∈ C, (n : ℤ) ∣ a i - a r) ∧
        (∀ i ∈ C, ∀ j ∈ C, c i - c j = - (a i - a j)) ∧ (∀ i ∉ C, ∀ j ∉ C, c i - c j = a i - a j) ∧
        (∀ i ∈ C, ∀ j ∉ C, ¬ Nr n m a i j ∧ ¬ Nr n m c i j) ∧ ¬ (P a ↔ P c) := by
  classical
  intro N
  induction N with
  | zero =>
    intro ε a b h hN hne
    have h0 : ∀ i, ε i = 1 := fun i => (h.1 i).resolve_right fun hi => by
      have : {i | ε i = -1}.ncard = 0 := by omega
      rw [Set.ncard_eq_zero (Set.toFinite _)] at this
      have h2 : i ∈ {i | ε i = -1} := hi
      rw [this] at h2; exact h2
    exact (hne (hm a b fun i j hij => by rw [(h.2 i j hij).1, h0]; ring)).elim
  | succ N ih =>
    intro ε a b h hN hne
    by_cases hr : ∃ r, ε r = -1
    · obtain ⟨r, hr⟩ := hr
      let C : Set α := {i | Relation.EqvGen (Nr n m a) i r}
      have hrC : r ∈ C := .refl _
      have hCε : ∀ i j, Relation.EqvGen (Nr n m a) i j → ε i = ε j := by
        intro i j hij
        induction hij with
        | rel i j h' => exact (h.2 i j (.inl h')).2
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      have hCd : ∀ i j, Relation.EqvGen (Nr n m a) i j → (n : ℤ) ∣ a i - a j := by
        intro i j hij
        induction hij with
        | rel i j h' => exact h'.1
        | refl => simp
        | symm _ _ _ ih => have := ih.neg_right; rwa [neg_sub] at this
        | trans _ _ _ _ _ ih ih' => have := dvd_add ih ih'; rwa [sub_add_sub_cancel] at this
      have hCn : ∀ i ∈ C, ∀ j, Nr n m a i j → j ∈ C := fun i hi j hij =>
        .trans _ _ _ (.symm _ _ (.rel _ _ hij)) hi
      obtain ⟨M, hM0, hM⟩ := bdd_abs (Set.finite_range a)
      have hM' : ∀ i, -M ≤ a i ∧ a i ≤ M := fun i => hM _ ⟨i, rfl⟩
      let c : α → ℤ := fun i => if i ∈ C then (3 * M + m + 1) - (a i - a r) else a i
      have c1 : ∀ i ∈ C, c i = (3 * M + m + 1) - (a i - a r) := fun i hi => by simp [c, hi]
      have c2 : ∀ i ∉ C, c i = a i := fun i hi => by simp [c, hi]
      have hfar : ∀ i ∈ C, ∀ j ∉ C, ¬ Nr n m c i j := by
        intro i hi j hj hc
        have := hc.2
        rw [c1 i hi, c2 j hj, abs_le] at this
        have := hM' i; have := hM' j; have := hM' r; omega
      have d1 : ∀ i ∈ C, ∀ j ∈ C, c i - c j = - (a i - a j) := fun i hi j hj => by
        rw [c1 i hi, c1 j hj]; ring
      have d2 : ∀ i ∉ C, ∀ j ∉ C, c i - c j = a i - a j := fun i hi j hj => by
        rw [c2 i hi, c2 j hj]
      by_cases hac : P a ↔ P c
      · have hcb : ¬ (P c ↔ P b) := fun hh => hne (hac.trans hh)
        refine ih (fun i => if i ∈ C then 1 else ε i) c b ⟨fun i => ?_, fun i j hij => ?_⟩ ?_ hcb
        · by_cases hi : i ∈ C <;> simp [hi, h.1 i]
        · have hbC : ∀ i j, Nr n m b i j → i ∈ C → j ∈ C := by
            intro i j hb hi
            obtain ⟨e1, e2⟩ := h.2 i j (.inr hb)
            refine hCn i hi j ?_
            have : ε i = -1 := (hCε _ _ hi).trans hr
            rw [this] at e1
            have e3 : a i - a j = -(b i - b j) := by rw [e1]; ring
            exact ⟨by rw [e3]; exact hb.1.neg_right, by rw [e3, abs_neg]; exact hb.2⟩
          by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
          · have hij' : Nr n m a i j ∨ Nr n m b i j := by
              refine hij.imp_left fun hh => ?_
              have := d1 i hi j hj
              unfold Nr at hh ⊢
              rw [this, abs_neg, dvd_neg] at hh; exact hh
            have := (h.2 i j hij').1
            have e : ε i = -1 := (hCε _ _ hi).trans hr
            simp only [hi, hj, if_true, d1 i hi j hj, this, e]
            exact ⟨by ring, trivial⟩
          · rcases hij with hij | hij
            · exact (hfar i hi j hj hij).elim
            · exact (hj (hbC i j hij hi)).elim
          · rcases hij with hij | hij
            · exact (hfar j hj i hi hij.symm).elim
            · exact (hi (hbC j i hij.symm hj)).elim
          · simp only [hi, hj, if_false, d2 i hi j hj]
            refine h.2 i j (hij.imp_left fun hh => ?_)
            unfold Nr at hh ⊢
            rwa [d2 i hi j hj] at hh
        · have hss : {i | (if i ∈ C then 1 else ε i) = -1} ⊂ {i | ε i = -1} := by
            refine ⟨fun i hi => ?_, fun hh => ?_⟩
            · simp only [Set.mem_ofPred_eq] at hi ⊢
              split_ifs at hi
              · omega
              · exact hi
            · have := hh (show r ∈ {i | ε i = -1} from hr)
              simp [hrC] at this
          have := Set.ncard_lt_ncard hss (Set.toFinite _)
          omega
      · exact ⟨C, r, a, c, fun i hi => hCd _ _ hi, d1, d2,
          fun i hi j hj => ⟨fun hh => hj (hCn i hi j hh), hfar i hi j hj⟩, hac⟩
    · push Not at hr
      exact (hne (hm a b fun i j hij => by
        rw [(h.2 i j hij).1, (h.1 i).resolve_right (hr i)]; ring)).elim
end classify
