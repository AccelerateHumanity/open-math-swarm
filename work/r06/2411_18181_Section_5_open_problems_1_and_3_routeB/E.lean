
/-! ### definability between spaces -/
section spaces
variable {α : Type}

lemma df_rel {S : Set Rel} {k : ℕ} {R : Set (Fin k → ℤ)} (h : (⟨k, R⟩ : Rel) ∈ S) :
    Df (relLang S) (fun v => v ∈ R) := by
  refine Set.empty_definable_iff.2 ⟨Relations.formula (L := relLang S) ⟨R, h⟩ Term.var, ?_⟩
  ext v
  exact Iff.rfl

lemma df_trans {S : Set Rel} {L : FirstOrder.Language.{0,0}} [L.Structure ℤ]
    (h : ∀ R ∈ S, Df L (fun v => v ∈ R.2)) [Finite α] {P : (α → ℤ) → Prop}
    (hP : Df (relLang S) P) : Df L P := by
  have key : ∀ {n : ℕ} (φ : (relLang S).BoundedFormula α n),
      Df L (fun v : α ⊕ Fin n → ℤ => φ.Realize (fun i => v (.inl i)) (fun i => v (.inr i))) := by
    have hterm : ∀ {k : ℕ} (t : (relLang S).Term (α ⊕ Fin k)), ∃ i, t = Term.var i := by
      intro k t
      cases t with
      | var i => exact ⟨i, rfl⟩
      | func f _ => exact nomatch f
    have hel : ∀ {k : ℕ} (v : α ⊕ Fin k → ℤ) (i : α ⊕ Fin k),
        (Sum.elim (fun i => v (.inl i)) (fun i => v (.inr i)) : α ⊕ Fin k → ℤ) i = v i := by
      rintro k v (i | i) <;> rfl
    intro n φ
    induction φ with
    | falsum => exact Df.const False
    | equal t₁ t₂ =>
      obtain ⟨i, rfl⟩ := hterm t₁
      obtain ⟨j, rfl⟩ := hterm t₂
      refine (Df.eq i j).congr fun v => ?_
      simp only [BoundedFormula.Realize, Term.realize_var, hel]
    | rel R ts =>
      choose f hf using fun i => hterm (ts i)
      refine ((h ⟨_, R.1⟩ R.2).re f).congr fun v => ?_
      simp only [BoundedFormula.Realize, hf, Term.realize_var, hel]
      exact Iff.rfl
    | imp f g hf hg => exact hf.imp hg
    | @all k f hf =>
      refine (Df.all1 (P := fun (v : α ⊕ Fin k → ℤ) z =>
        f.Realize (fun i => v (.inl i)) (Fin.snoc (fun i => v (.inr i)) z)) ?_)
      refine (hf.re (β := (α ⊕ Fin k) ⊕ Unit) (Sum.elim (fun i => .inl (.inl i))
        (Fin.lastCases (.inr ()) (fun j => .inl (.inr j))))).congr fun v => ?_
      refine Iff.of_eq (congrArg (f.Realize _) (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 hP
  refine Df.congr ((key φ).re (Sum.elim id Fin.elim0)) fun v => ?_
  have e : P v ↔ φ.Realize v := Iff.of_eq (congrArg (fun s : Set (α → ℤ) => v ∈ s) hφ)
  rw [e, Formula.Realize]
  exact Iff.of_eq (congrArg (BoundedFormula.Realize φ _) (Subsingleton.elim _ _))

lemma Defines.df {S T : Set Rel} (h : Defines S T) [Finite α] {P : (α → ℤ) → Prop}
    (hP : Df (relLang T) P) : Df (relLang S) P := df_trans h hP

lemma Defines.trans {S T U : Set Rel} (h : Defines S T) (h' : Defines T U) : Defines S U :=
  fun R hR => h.df (P := fun v => v ∈ R.2) (h' R hR)

lemma defines_self (S : Set Rel) : Defines S S := fun _ hR => df_rel hR

lemma defines_of {S T : Set Rel}
    (h : ∀ (k : ℕ) (P : (Fin k → ℤ) → Prop), Df (relLang T) P → Df (relLang S) P) : Defines S T :=
  fun R hR => h _ _ (df_rel hR)

lemma dist_iff {S : Set Rel} {n : ℕ} :
    Defines S (dist n) ↔ Df (relLang S) (fun v : Fin 2 → ℤ => |v 0 - v 1| = n) :=
  ⟨fun h => h _ rfl, fun h R hR => by obtain rfl := Set.mem_singleton_iff.1 hR; exact h⟩
lemma plus_iff {S : Set Rel} {n : ℕ} :
    Defines S (plus n) ↔ Df (relLang S) (fun v : Fin 2 → ℤ => v 1 = v 0 + n) :=
  ⟨fun h => h _ rfl, fun h R hR => by obtain rfl := Set.mem_singleton_iff.1 hR; exact h⟩
lemma codir_iff {S : Set Rel} {n : ℕ} : Defines S (codir n) ↔
    Df (relLang S) (fun v : Fin 4 → ℤ => v 0 - v 1 = v 2 - v 3 ∧ |v 0 - v 1| = n) :=
  ⟨fun h => h _ rfl, fun h R hR => by obtain rfl := Set.mem_singleton_iff.1 hR; exact h⟩

/-- automorphisms preserve definable relations -/
lemma auto {S : Set Rel} (f : ℤ ≃ ℤ) (hf : ∀ R ∈ S, ∀ v, v ∈ R.2 ↔ (fun i => f (v i)) ∈ R.2)
    [Finite α] {P : (α → ℤ) → Prop} (hP : Df (relLang S) P) (v : α → ℤ) :
    P v ↔ P (fun i => f (v i)) := by
  let F : ℤ ≃[relLang S] ℤ :=
    { f with
      map_fun' := fun g _ => nomatch g
      map_rel' := fun R x => (hf ⟨_, R.1⟩ R.2 x).symm }
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 hP
  have e : ∀ v, P v ↔ φ.Realize v := fun v =>
    Iff.of_eq (congrArg (fun s : Set (α → ℤ) => v ∈ s) hφ)
  rw [e, e]
  exact (StrongHomClass.realize_formula F φ (v := v)).symm
end spaces

section diffs
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {α : Type} {n : ℕ}

/-- `y - x = k (x' - x)` with `|x' - x| = n`, and `y' - y = x' - x`. -/
def J (n : ℕ) (k : ℤ) (x x' y y' : ℤ) : Prop :=
  |x - x'| = n ∧ y - x = k * (x' - x) ∧ y' - y = x' - x

lemma abs_n {x y : ℤ} : |x - y| = n ↔ (y = x + n ∨ y = x - n) := by
  rw [abs_eq (by positivity)]; omega

lemma J_df (hn : 0 < n) (hd : Df L (fun v : Fin 2 → ℤ => |v 0 - v 1| = n)) (k : ℤ) (i i' j j' : α) :
    Df L (fun v : α → ℤ => J n k (v i) (v i') (v j) (v j')) := by
  have nat : ∀ (k : ℕ) (α : Type) (i i' j j' : α),
      Df L (fun v : α → ℤ => J n k (v i) (v i') (v j) (v j')) := by
    intro k
    induction k with
    | zero =>
      intro α i i' j j'
      refine ((hd.re ![i, i']).and ((Df.eq i j).and (Df.eq i' j'))).congr fun v => ?_
      simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_mul]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
    | succ k ih =>
      intro α i i' j j'
      refine (Df.ex1 (P := fun v z => J n k (v i) (v i') z (v j) ∧ |v j - v j'| = n ∧ ¬ v j' = z)
        (.and (ih (α ⊕ Unit) (.inl i) (.inl i') (.inr ()) (.inl j)) (.and
          (hd.re (β := α ⊕ Unit) ![.inl j, .inl j'])
          (Df.eq (α := α ⊕ Unit) (.inl j') (.inr ())).not))).congr fun v => ?_
      simp only [J, abs_n]
      push_cast
      constructor
      · rintro ⟨z, ⟨h1, h2, h3⟩, h4, h5⟩
        refine ⟨h1, by linarith, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨v j - (v i' - v i), ⟨h1, by linarith, by omega⟩, by omega, by omega⟩
  rcases Int.eq_nat_or_neg k with ⟨k, rfl | rfl⟩
  · exact nat k α i i' j j'
  · refine (nat k α j j' i i').congr fun v => ?_
    simp only [J]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [abs_n] at h1 ⊢; omega, by rw [h3]; linarith, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [abs_n] at h1 ⊢; omega, by rw [h3]; linarith, h3.symm⟩

/-- `p - q = k (x' - x)` with `|x' - x| = n`. -/
def G (n : ℕ) (k : ℤ) (x x' p q : ℤ) : Prop := |x - x'| = n ∧ p - q = k * (x' - x)

lemma G_df (hd : Df L (fun v : Fin 4 → ℤ => v 0 - v 1 = v 2 - v 3 ∧ |v 0 - v 1| = n)) (k : ℤ)
    (i i' p q : α) : Df L (fun v : α → ℤ => G n k (v i) (v i') (v p) (v q)) := by
  have nat : ∀ (k : ℕ) (α : Type) (i i' p q : α),
      Df L (fun v : α → ℤ => G n k (v i) (v i') (v p) (v q)) := by
    intro k
    induction k with
    | zero =>
      intro α i i' p q
      refine ((hd.re ![i, i', i, i']).and (Df.eq p q)).congr fun v => ?_
      simp only [G, Matrix.cons_val, Nat.cast_zero, zero_mul]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.2, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨trivial, h1⟩, by omega⟩
    | succ k ih =>
      intro α i i' p q
      refine (Df.ex1 (P := fun v z => G n k (v i) (v i') z (v q) ∧
          (v i' - v i = v p - z ∧ |v i' - v i| = n))
        (.and (ih (α ⊕ Unit) (.inl i) (.inl i') (.inr ()) (.inl q))
          (hd.re (β := α ⊕ Unit) ![.inl i', .inl i, .inl p, .inr ()]))).congr fun v => ?_
      simp only [G]
      push_cast
      constructor
      · rintro ⟨z, ⟨h1, h2⟩, h4, h5⟩
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨v p - (v i' - v i), ⟨h1, by linarith⟩, by omega, by rw [abs_sub_comm]; exact h1⟩
  rcases Int.eq_nat_or_neg k with ⟨k, rfl | rfl⟩
  · exact nat k α i i' p q
  · refine (nat k α i i' q p).congr fun v => ?_
    simp only [G]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

lemma plus_diff (hd : Df L (fun v : Fin 2 → ℤ => v 1 = v 0 + n)) (k : ℤ) (p q : α) :
    Df L (fun v : α → ℤ => v p - v q = k * n) := by
  have nat : ∀ (k : ℕ) (α : Type) (p q : α), Df L (fun v : α → ℤ => v p - v q = k * n) := by
    intro k
    induction k with
    | zero =>
      intro α p q
      refine (Df.eq p q).congr fun v => ?_
      simp only [Nat.cast_zero, zero_mul]; omega
    | succ k ih =>
      intro α p q
      refine (Df.ex1 (P := fun v z => z - v q = k * n ∧ v p = z + n)
        (.and (ih (α ⊕ Unit) (.inr ()) (.inl q))
          (hd.re (β := α ⊕ Unit) ![.inr (), .inl p]))).congr fun v => ?_
      push_cast
      constructor
      · rintro ⟨z, h1, h2⟩; linarith
      · intro h; exact ⟨v p - n, by linarith, by omega⟩
  rcases Int.eq_nat_or_neg k with ⟨k, rfl | rfl⟩
  · exact nat k α p q
  · refine (nat k α q p).congr fun v => ?_
    constructor <;> intro h <;> linarith
end diffs

/-! ### easy inclusions -/
lemma plus_codir (n : ℕ) : Defines (plus n) (codir n) := by
  rw [codir_iff]
  have hd := plus_iff.1 (defines_self (plus n))
  refine (Df.or (.and (plus_diff hd 1 (0 : Fin 4) 1) (plus_diff hd 1 (2 : Fin 4) 3))
    (.and (plus_diff hd (-1) (0 : Fin 4) 1) (plus_diff hd (-1) (2 : Fin 4) 3))).congr fun v => ?_
  rw [abs_n]; omega

lemma codir_dist (n : ℕ) : Defines (codir n) (dist n) := by
  rw [dist_iff]
  refine ((codir_iff.1 (defines_self (codir n))).re ![(0 : Fin 2), 1, 0, 1]).congr fun v => ?_
  simp

lemma codir_mul (d k : ℕ) : Defines (codir d) (codir (k * d)) := by
  rw [codir_iff]
  have hd := codir_iff.1 (defines_self (codir d))
  have h2 : Df (relLang (codir d)) (fun v : Fin 4 → ℤ => ∃ w : Fin 2 → ℤ,
      G d k (w 0) (w 1) (v 0) (v 1) ∧ G d k (w 0) (w 1) (v 2) (v 3)) :=
    Df.exF (.and (G_df (α := Fin 4 ⊕ Fin 2) hd k (.inr 0) (.inr 1) (.inl 0) (.inl 1))
      (G_df (α := Fin 4 ⊕ Fin 2) hd k (.inr 0) (.inr 1) (.inl 2) (.inl 3)))
  refine h2.congr fun v => ?_
  simp only [G, abs_n]
  push_cast
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, -, h3⟩
    refine ⟨by omega, ?_⟩
    rcases h1 with h1 | h1 <;> rw [h1] at h2
    · right; linarith
    · left; linarith
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨![0, -d], ⟨by simp, by simp [h2]⟩, by simp, by simp [← h1, h2]⟩
    · exact ⟨![0, d], ⟨by simp, by simp [h2]⟩, by simp, by simp [← h1, h2]⟩

lemma dist_mul (d k : ℕ) (hd : 0 < d) : Defines (dist d) (dist (k * d)) := by
  rw [dist_iff]
  have h := dist_iff.1 (defines_self (dist d))
  have h2 : Df (relLang (dist d)) (fun v : Fin 2 → ℤ => ∃ w : Fin 2 → ℤ,
      J d k (v 0) (w 0) (v 1) (w 1)) :=
    Df.exF (J_df (α := Fin 2 ⊕ Fin 2) hd h k (.inl 0) (.inr 0) (.inl 1) (.inr 1))
  refine h2.congr fun v => ?_
  simp only [J, abs_n]
  push_cast
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    rcases h1 with h1 | h1
    · left; rw [h1] at h2; linarith
    · right; rw [h1] at h2; linarith
  · rintro (h1 | h1)
    · refine ⟨![v 0 + d, v 1 + d], ?_, ?_, ?_⟩ <;> simp <;> linarith
    · refine ⟨![v 0 - d, v 1 - d], ?_, ?_, ?_⟩ <;> simp <;> linarith

lemma codir_one {S : Set Rel} {n : ℕ} (hn : 0 < n) (h1 : Defines S (dist 1)) (h : Defines S (codir n)) :
    Defines S (codir 1) := by
  rw [codir_iff] at h ⊢
  have hd := dist_iff.1 h1
  refine (Df.exF (β := Fin 4) (P := fun (v : Fin 4 → ℤ) w => J 1 n (v 0) (v 1) (w 0) (w 1) ∧
    J 1 n (v 2) (v 3) (w 2) (w 3) ∧ (w 0 - v 0 = w 2 - v 2 ∧ |w 0 - v 0| = n))
    (.and (J_df (α := Fin 4 ⊕ Fin 4) one_pos hd n (.inl 0) (.inl 1) (.inr 0) (.inr 1)) (.and
      (J_df (α := Fin 4 ⊕ Fin 4) one_pos hd n (.inl 2) (.inl 3) (.inr 2) (.inr 3))
      (h.re (β := Fin 4 ⊕ Fin 4) ![.inr 0, .inl 0, .inr 2, .inl 2])))).congr fun v => ?_
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · rintro ⟨w, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2⟩
    have : v 1 - v 0 = v 3 - v 2 := by
      apply mul_left_cancel₀ hn'; linarith
    exact ⟨by omega, a1⟩
  · rintro ⟨a, b⟩
    have e : v 3 - v 2 = v 1 - v 0 := by omega
    refine ⟨![v 0 + n * (v 1 - v 0), v 0 + n * (v 1 - v 0) + (v 1 - v 0),
      v 2 + n * (v 1 - v 0), v 2 + n * (v 1 - v 0) + (v 1 - v 0)], ?_, ?_, ?_, ?_⟩
    · exact ⟨b, by simp, by simp⟩
    · exact ⟨by rw [← a]; exact b, by simp [e], by simp [e]⟩
    · simp
    · simp only [Matrix.cons_val, add_sub_cancel_left]
      rw [abs_mul, abs_sub_comm (v 1), b]; simp
