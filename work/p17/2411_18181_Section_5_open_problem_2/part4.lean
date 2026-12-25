
/-! ### A space is determined by its indistinguishability relation on words -/

/-- Every tuple splits into clusters that are small compared with the distances between them. -/
lemma scale (f : ℤ → ℤ) (hf : ∀ D, 0 ≤ D → 0 ≤ f D) {n : ℕ} : ∀ r : ℕ, ∀ D₀ : ℤ, 0 ≤ D₀ →
    ∃ B : ℤ, ∀ (x : Fin n → ℤ) (c : Fin n → Fin n), (Finset.univ.image c).card ≤ r →
      (∀ j, c (c j) = c j) → (∀ j, |x j - x (c j)| ≤ D₀) →
      ∃ (c' : Fin n → Fin n) (D : ℤ), 0 ≤ D ∧ D ≤ B ∧ (∀ j, c' (c' j) = c' j) ∧
        (∀ j, |x j - x (c' j)| ≤ D) ∧ ∀ i j, c' i ≠ c' j → f D < |x (c' i) - x (c' j)| := by
  classical
  intro r
  induction r with
  | zero =>
    intro D₀ h0
    refine ⟨D₀, fun x c hc h1 h2 => ⟨c, D₀, h0, le_rfl, h1, h2, fun i j _ => ?_⟩⟩
    have h : c i ∈ Finset.univ.image c := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at h
    simp at h
  | succ r ih =>
    intro D₀ h0
    have h0' := hf D₀ h0
    obtain ⟨B, hB⟩ := ih (D₀ + f D₀) (by omega)
    refine ⟨max D₀ B, fun x c hc h1 h2 => ?_⟩
    by_cases hfar : ∀ i j, c i ≠ c j → f D₀ < |x (c i) - x (c j)|
    · exact ⟨c, D₀, h0, le_max_left _ _, h1, h2, hfar⟩
    · push Not at hfar
      obtain ⟨a, b, hab, hd⟩ := hfar
      let c₁ : Fin n → Fin n := fun j => if c j = c b then c a else c j
      obtain ⟨c', D, q1, q2, q3⟩ := hB x c₁ (by
          have hsub : Finset.univ.image c₁ ⊆ (Finset.univ.image c).erase (c b) := by
            intro z hz
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
            rw [Finset.mem_erase]
            by_cases h : c j = c b
            · simp only [c₁, h, ite_true]
              exact ⟨hab, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            · simp only [c₁, h, ite_false]
              exact ⟨h, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          have h3 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))] at h3
          omega) (by
          intro j
          by_cases h : c j = c b
          · simp only [c₁, h, ite_true, h1, hab, ite_false]
          · simp only [c₁, h, ite_false, h1]) (by
          intro j
          have := h2 j
          by_cases h : c j = c b
          · simp only [c₁, h, ite_true]
            rw [h] at this
            rw [abs_le] at *
            omega
          · simp only [c₁, h, ite_false]
            omega)
      exact ⟨c', D, q1, le_trans q2 (le_max_right _ _), q3⟩

/-- Sort finitely many far apart points. -/
lemma sort_far {n : ℕ} (g : Fin n → ℤ) (F : ℤ) (hF : 0 ≤ F) (A : Finset (Fin n))
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → F < |g i - g j|) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ A) ∧ l.Pairwise (fun a b => g a + F < g b) := by
  classical
  let r : Fin n → Fin n → Prop := fun a b => g a ≤ g b
  have : Std.Total r := ⟨fun a b => le_total (g a) (g b)⟩
  have : IsTrans (Fin n) r := ⟨fun a b c h h' => le_trans h h'⟩
  let l := A.toList.insertionSort r
  have hp : l.Perm A.toList := List.perm_insertionSort r _
  have hnd : l.Nodup := hp.nodup_iff.2 A.nodup_toList
  have hm : ∀ i, i ∈ l ↔ i ∈ A := fun i => hp.mem_iff.trans Finset.mem_toList
  refine ⟨l, hnd, hm, ?_⟩
  have h1 : l.Pairwise r := List.pairwise_insertionSort r _
  refine List.Pairwise.imp_of_mem ?_ (h1.and hnd)
  rintro a b ha hb ⟨hab, hne⟩
  have := h a ((hm a).1 ha) b ((hm b).1 hb) hne
  have h2 : g a ≤ g b := hab
  rcases lt_abs.1 this with h | h <;> omega

/-- Natural number letters from `Fin n` letters. -/
def toW {n : ℕ} (l : List (Fin n × Bool)) : W := l.map (fun a => (a.1.val, a.2))

/-- Extend a function on `Fin n` to `ℕ`. -/
def ext0 {n : ℕ} {β : Type} (d : β) (x : Fin n → β) : ℕ → β :=
  fun i => if h : i < n then x ⟨i, h⟩ else d

lemma ext0_val {n : ℕ} {β : Type} (d : β) (x : Fin n → β) (i : Fin n) : ext0 d x i.val = x i := by
  simp [ext0]

theorem upper {V : RelFamily} (hV : IsSpace V) (hN : nbhdRel ∈ V 2)
    (hle : V ≤ span (single ltRel)) {n : ℕ} {R : Set (Fin n → ℤ)} {m : ℤ} (hm : 0 ≤ m)
    (hR : Bd m R) (hinv : ∀ u v, E V u v → Inv R u v) : R ∈ V n := by
  classical
  rw [mem_iff hV]
  let Idx := {l : List (Fin n × Bool) // l.length ≤ n} × {l : List (Fin n × Bool) // l.length ≤ n}
  have : Finite {l : List (Fin n × Bool) // l.length ≤ n} :=
    (List.finite_length_le (Fin n × Bool) n).to_subtype
  -- separating relations for all pairs of distinguishable words
  have sep : ∀ q : Idx, ∃ (k : ℕ) (S : Set (Fin k → ℤ)) (t : Fin k → Fin n × ℤ) (D : ℤ),
      S ∈ V k ∧ 0 ≤ D ∧ (Nd (toW q.1.1) → (ks (toW q.1.1)).Perm (ks (toW q.2.1)) →
        ¬ E V (toW q.1.1) (toW q.2.1) → ∀ p s p' s', Spell D p s (toW q.1.1) →
        Spell D p' s' (toW q.2.1) → ¬ (pt p s (fun j => ((t j).1.val, (t j).2)) ∈ S ↔
          pt p' s' (fun j => ((t j).1.val, (t j).2)) ∈ S)) := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    by_cases h : Nd (toW u) ∧ (ks (toW u)).Perm (ks (toW v)) ∧ ¬ E V (toW u) (toW v)
    · obtain ⟨h1, h2, h3⟩ := h
      have h4 : ∃ k, ∃ S ∈ V k, ¬ Inv S (toW u) (toW v) := by
        by_contra hc
        push Not at hc
        exact h3 ⟨h1, h2, hc⟩
      obtain ⟨k, S, hS, h5⟩ := h4
      unfold Inv at h5
      push Not at h5
      obtain ⟨t, ht, h6⟩ := h5
      obtain ⟨m', hm', hb⟩ := exists_bd (hle k hS)
      obtain ⟨B, hB, hB'⟩ := exB t
      have hlt : ∀ j, (t j).1 < n := by
        intro j
        obtain ⟨e, he⟩ := mem_ks.1 (ht j)
        obtain ⟨a, _, ha⟩ := List.mem_map.1 he
        have := a.1.2
        have h7 : a.1.val = (t j).1 := congrArg Prod.fst ha
        omega
      refine ⟨k, S, fun j => (⟨(t j).1, hlt j⟩, (t j).2), m' + 2 * B, hS, by omega, ?_⟩
      intro _ _ _ p s p' s' H H' hiff
      obtain ⟨q, r, q', r', w1, w2, w3⟩ := h6 (m' + 2 * B)
      have e1 := det hm' hB hb hB' ht H w1
      have e2 := det hm' hB hb hB' (fun j => h2.mem_iff.1 (ht j)) H' w2
      have hiff' : pt p s t ∈ S ↔ pt p' s' t ∈ S := hiff
      tauto
    · refine ⟨0, Set.univ, fun j => j.elim0, 0, ?_, le_rfl, fun a b c => absurd ⟨a, b, c⟩ h⟩
      rw [mem_iff hV]
      exact Set.definable_univ
  choose k S t D₀ hS hD₀ hsep using sep
  have : Fintype Idx := Fintype.ofFinite _
  let Dm : ℤ := ∑ q, D₀ q
  have hDm : ∀ q, D₀ q ≤ Dm := fun q =>
    Finset.single_le_sum (f := D₀) (fun q _ => hD₀ q) (Finset.mem_univ q)
  have hDm0 : 0 ≤ Dm := Finset.sum_nonneg fun q _ => hD₀ q
  let f : ℤ → ℤ := fun D => Dm + m + 2 * D
  obtain ⟨B, hB⟩ := scale f (fun D hD => by simp only [f]; omega) (n := n) n 0 le_rfl
  -- the finite definable partition
  let κ := (Fin n → Fin n) × (Fin n → Set.Icc (-B) B) × (Idx → Bool) × Fin (B.toNat + 1)
  let Q : κ → Set (Fin n → ℤ) := fun a => {x | ∃ y : Fin n → ℤ,
    (∀ j, |y (a.1 j) - x (a.1 j)| = 1 ∧
      x j = x (a.1 j) + (y (a.1 j) - x (a.1 j)) * (a.2.1 j).1) ∧
    (∀ i, |y i - x i| = 1) ∧
    (∀ q, ((∀ i, |y i - x i| = 1) ∧ (fun j => x (t q j).1 +
        (y (t q j).1 - x (t q j).1) * (t q j).2) ∈ S q) ↔ a.2.2.1 q = true) ∧
    ∀ i j, a.1 i = a.1 j ∨ ∀ d : Fin ((f a.2.2.2.val).toNat + 1),
      ¬ |x (a.1 i) - x (a.1 j)| = ((d.val : ℕ) : ℤ)}
  have hQ : ∀ a, Df V (Q a) := by
    intro a
    refine df_ex (df_and (df_all fun j => df_Gz hN _ (Sum.inl (a.1 j)) (Sum.inr (a.1 j)) (Sum.inl j))
      (df_and (df_all fun i => df_nb hN (Sum.inr i) (Sum.inl i))
        (df_and (df_all fun q => df_iff (df_place hN (hS q) (t q)) (df_const _))
          (df_all fun i => df_all fun j => df_or (df_const _) (df_all fun d => df_not
            (df_dist hN d.val (Sum.inl (a.1 i)) (Sum.inl (a.1 j))))))))
  refine df_partition Q hQ R ?_
  intro x y hxy hxR
  obtain ⟨c, D, hD0, hDB, hc, hoff, hfar⟩ := hB x id (by simp)
    (fun _ => rfl) (by simp)
  let off : Fin n → ℤ := fun j => x j - x (c j)
  have hoff' : ∀ j, |off j| ≤ D := hoff
  let P : Idx → Bool := fun q => decide ((fun j => x (t q j).1 +
        ((x (t q j).1 + 1) - x (t q j).1) * (t q j).2) ∈ S q)
  let a : κ := (c, fun j => ⟨off j, by
      have := abs_le.1 (hoff' j); constructor <;> omega⟩, P, ⟨D.toNat, by omega⟩)
  have hDn : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD0
  have hf0 : 0 ≤ f D := by simp only [f]; omega
  have hxQ : x ∈ Q a := by
    refine ⟨fun i => x i + 1, fun j => ⟨by simp, by simp [a, off]⟩, fun i => by simp, ?_, ?_⟩
    · intro q
      simp [a, P]
    · intro i j
      by_cases h : c i = c j
      · exact Or.inl h
      · refine Or.inr fun d hd => ?_
        have h1 := hfar i j h
        have h2 := d.2
        simp only [a, hDn] at h2 hd
        omega
  obtain ⟨y', hy1, hy2, hy3, hy4⟩ := (hxy a).1 hxQ
  have hyfar : ∀ i j, c i ≠ c j → f D < |y (c i) - y (c j)| := by
    intro i j h
    rcases hy4 i j with h' | h'
    · exact absurd h' h
    · by_contra hcon
      have h1 := abs_nonneg (y (c i) - y (c j))
      refine h' ⟨(|y (c i) - y (c j)|).toNat, ?_⟩ ?_
      · simp only [a, hDn]; omega
      · simp only [a]; omega
  -- the two words
  let A : Finset (Fin n) := Finset.univ.image c
  have hA : ∀ g : Fin n → ℤ, (∀ i j, c i ≠ c j → f D < |g (c i) - g (c j)|) →
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → f D < |g i - g j| := by
    intro g hg i hi j hj hij
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hj
    exact hg _ _ hij
  obtain ⟨l, l1, l2, l3⟩ := sort_far x (f D) hf0 A (hA x hfar)
  obtain ⟨l', l1', l2', l3'⟩ := sort_far y (f D) hf0 A (hA y hyfar)
  let sy : Fin n → Bool := fun i => decide (y' i = y i + 1)
  have hsy : ∀ i, sg (sy i) = y' i - y i := by
    intro i
    have := abs_one.1 (hy2 i)
    by_cases h : y' i = y i + 1
    · simp [sy, h, sg]
    · simp only [sy, h, decide_false, sg]
      simp
      omega
  have word : ∀ (g : Fin n → ℤ) (s : Fin n → Bool) (l : List (Fin n)), l.Nodup →
      l.Pairwise (fun a b => g a + f D < g b) →
      Spell (f D) (ext0 0 g) (ext0 true s) (toW (l.map fun i => (i, s i))) := by
    intro g s l _ h
    constructor
    · simp only [toW, List.map_map, List.pairwise_map, Function.comp_def, ext0_val]
      exact h
    · intro b hb
      simp only [toW, List.map_map, List.mem_map, Function.comp_def] at hb
      obtain ⟨i, _, rfl⟩ := hb
      simp [ext0_val]
  have ksw : ∀ (s : Fin n → Bool) (l : List (Fin n)),
      ks (toW (l.map fun i => (i, s i))) = l.map Fin.val := by
    intro s l; simp [ks, toW, Function.comp_def]
  have wx := word x (fun _ => true) l l1 l3
  have wy := word y sy l' l1' l3'
  let q : Idx := (⟨l.map fun i => (i, true), by simpa using l1.length_le_card⟩,
    ⟨l'.map fun i => (i, sy i), by simpa using l1'.length_le_card⟩)
  have hnd : Nd (toW q.1.1) := by
    change (ks (toW (l.map fun i => (i, true)))).Nodup
    rw [ksw (fun _ => true) l]
    exact l1.map Fin.val_injective
  have hperm : (ks (toW q.1.1)).Perm (ks (toW q.2.1)) := by
    change (ks (toW (l.map fun i => (i, true)))).Perm (ks (toW (l'.map fun i => (i, sy i))))
    rw [ksw (fun _ => true) l, ksw sy l']
    exact ((List.perm_ext_iff_of_nodup l1 l1').2 fun i => (l2 i).trans (l2' i).symm).map _
  have hE : E V (toW q.1.1) (toW q.2.1) := by
    by_contra hcon
    refine hsep q hnd hperm hcon _ _ _ _
      (wx.mono (by have := hDm q; simp only [f]; omega))
      (wy.mono (by have := hDm q; simp only [f]; omega)) ?_
    have h1 := hy3 q
    have h2 : (pt (ext0 0 x) (ext0 true fun _ : Fin n => true) fun j => ((t q j).1.val, (t q j).2)) =
        (fun j => x (t q j).1 + ((x (t q j).1 + 1) - x (t q j).1) * (t q j).2) := by
      funext j; simp [pt, ext0_val, sg]
    have h3 : (pt (ext0 0 y) (ext0 true sy) fun j => ((t q j).1.val, (t q j).2)) =
        (fun j => y (t q j).1 + (y' (t q j).1 - y (t q j).1) * (t q j).2) := by
      funext j; simp [pt, ext0_val, hsy]
    rw [h2, h3]
    have h4 : a.2.2.1 q = true ↔ (fun j => x (t q j).1 +
        ((x (t q j).1 + 1) - x (t q j).1) * (t q j).2) ∈ S q := by
      simp only [a, P, decide_eq_true_eq]
    rw [← h4, ← h1]
    exact ⟨fun h => h.2, fun h => ⟨hy2, h⟩⟩
  let T : Fin n → ℕ × ℤ := fun j => ((c j).val, off j)
  have hT : ∀ j, (T j).1 ∈ ks (toW q.1.1) := by
    intro j
    change (c j).val ∈ ks (toW (l.map fun i => (i, true)))
    rw [ksw (fun _ => true) l]
    exact List.mem_map_of_mem ((l2 _).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  obtain ⟨D₁, hD₁⟩ := hinv _ _ hE T hT
  obtain ⟨p, s, hp⟩ := exSpell (max D₁ (m + 2 * D)) hnd
  obtain ⟨p', s', hp'⟩ := exSpell (max D₁ (m + 2 * D)) (hperm.nodup_iff.1 hnd)
  have g1 := det hm hD0 hR (t := T) hoff' hT (wx.mono (by simp only [f]; omega))
    (hp.mono (le_max_right _ _))
  have g2 := hD₁ _ _ _ _ (hp.mono (le_max_left _ _)) (hp'.mono (le_max_left _ _))
  have g3 := det hm hD0 hR (t := T) hoff' (fun j => hperm.mem_iff.1 (hT j))
    (wy.mono (by simp only [f]; omega)) (hp'.mono (le_max_right _ _))
  have h2 : pt (ext0 0 x) (ext0 true fun _ : Fin n => true) T = x := by
    funext j; simp [pt, T, ext0_val, sg, off]
  have h3 : pt (ext0 0 y) (ext0 true sy) T = y := by
    funext j
    have := (hy1 j).2
    simp only [a] at this
    simp only [pt, T, ext0_val, hsy]
    exact this.symm
  rw [h2] at g1
  rw [h3] at g3
  exact g3.2 (g2.1 (g1.1 hxR))
