import Mathlib
namespace Swarm
open scoped ENNReal
open Classical in
/-- Size of the fibre of `p` over `some i`. -/
noncomputable def fib {V I : Type} [Fintype V] (p : V → Option I) (i : I) : ℕ :=
  ∑ v, if p v = some i then 1 else 0

/-- `p` attaches each `v` to a block `i` (owned by the vertex `β i`) or to no block;
acyclic means that a rank strictly increases along `v ↦ β i`. -/
def Acyc {V I : Type} (β : I → V) (p : V → Option I) : Prop :=
  ∃ h : V → ℕ, ∀ v i, p v = some i → h v < h (β i)

/-- Acyclic attachments with prescribed block sizes. -/
def Good {V I : Type} [Fintype V] (β : I → V) (r : I → ℕ) (p : V → Option I) : Prop :=
  (∀ i, fib p i = r i) ∧ Acyc β p

lemma exists_root {V I : Type} [Fintype V] [Nonempty V] (β : I → V) (p : V → Option I)
    (h : Acyc β p) : ∃ v, p v = none := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨v, hv⟩ := Finite.exists_max h
  refine ⟨v, ?_⟩
  cases hp : p v with
  | none => rfl
  | some i => exact absurd (hh v i hp) (not_lt.mpr (hv _))

open Classical in
lemma sum_fib {V I : Type} [Fintype V] [Fintype I] (p : V → Option I) :
    ∑ i, fib p i + (∑ v, if p v = none then 1 else 0) = Fintype.card V := by
  unfold fib
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hp : p v with
  | none => simp
  | some i => simp

open Classical in
lemma fib_split {V I : Type} [Fintype V] (p : V → Option I) (z : V) (i : I) :
    fib p i = (if p z = some i then 1 else 0) + fib (fun v : {v // v ≠ z} => p v) i := by
  unfold fib
  exact Fintype.sum_eq_add_sum_subtype_ne _ z

/-- Reduced block sizes after removing a vertex attached to `o`. -/
noncomputable def red {I : Type} (r : I → ℕ) (o : Option I) : I → ℕ := by
  classical exact fun i => if o = some i then r i - 1 else r i

lemma good_split {V I : Type} [Fintype V] (β : I → V) (r : I → ℕ) (z : V)
    (hz : ∀ i, r i ≠ 0 → β i ≠ z) (β' : I → {v // v ≠ z})
    (hβ : ∀ i, r i ≠ 0 → (β' i : V) = β i) (p : V → Option I) :
    Good β r p ↔ (∀ i, p z = some i → r i ≠ 0) ∧
      Good β' (red r (p z)) (fun v : {v // v ≠ z} => p v) := by
  classical
  have key : (∀ i, fib p i = r i) ↔ (∀ i, p z = some i → r i ≠ 0) ∧
      ∀ i, fib (fun v : {v // v ≠ z} => p v) i = red r (p z) i := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i => ?_⟩
      · have := h i
        rw [fib_split p z i, if_pos hi] at this
        omega
      · have := h i
        rw [fib_split p z i] at this
        unfold red
        split_ifs at this ⊢ <;> omega
    · rintro ⟨h1, h2⟩ i
      have h1 := h1 i
      have := h2 i
      rw [fib_split p z i, this]
      unfold red
      split_ifs with hh
      · have := h1 hh; omega
      · omega
  have hne : (∀ i, fib p i = r i) → ∀ v i, p v = some i → r i ≠ 0 := by
    intro h v i hv
    rw [← h i]
    unfold fib
    intro h0
    rw [Finset.sum_eq_zero_iff] at h0
    simpa [hv] using h0 v (Finset.mem_univ _)
  constructor
  · rintro ⟨h1, h, hh⟩
    obtain ⟨h2, h3⟩ := key.1 h1
    refine ⟨h2, h3, fun v => h v, fun v i hv => ?_⟩
    rw [hβ i (hne h1 v i hv)]
    exact hh v i hv
  · rintro ⟨h2, h3, h, hh⟩
    have h1 := key.2 ⟨h2, h3⟩
    refine ⟨h1, fun v => if hv : v = z then 0 else h ⟨v, hv⟩ + 1, fun v i hv => ?_⟩
    have hr := hne h1 v i hv
    have hb := hz i hr
    simp only [hb, dif_neg, not_false_eq_true]
    by_cases hvz : v = z
    · simp [hvz]
    · simp only [hvz, dif_neg, not_false_eq_true]
      have := hh ⟨v, hvz⟩ i hv
      have e : β' i = ⟨β i, hb⟩ := Subtype.ext (hβ i hr)
      rw [e] at this
      omega

lemma card_split {V I : Type} [Fintype V] [Fintype I] (β : I → V) (r : I → ℕ) (z : V)
    (hz : ∀ i, r i ≠ 0 → β i ≠ z) (β' : I → {v // v ≠ z})
    (hβ : ∀ i, r i ≠ 0 → (β' i : V) = β i) :
    Nat.card {p // Good β r p} = ∑ o : Option I, Nat.card {p' : {v // v ≠ z} → Option I //
      (∀ i, o = some i → r i ≠ 0) ∧ Good β' (red r o) p'} := by
  classical
  rw [← Nat.card_sigma]
  refine Nat.card_congr (Equiv.trans (Equiv.subtypeEquiv (Equiv.funSplitAt z (Option I)) ?_)
    (Equiv.subtypeProdEquivSigmaSubtype (fun (o : Option I) (p' : {v // v ≠ z} → Option I) =>
      (∀ i, o = some i → r i ≠ 0) ∧ Good β' (red r o) p')))
  intro p
  exact good_split β r z hz β' hβ p

theorem count (N : ℕ) : ∀ (V I : Type) [Fintype V] [Fintype I] (β : I → V) (r : I → ℕ) (s : ℕ),
    Fintype.card V = N + 1 → ∑ i, r i + s = N + 1 →
    Nat.card {p // Good β r p} * (s.factorial * ∏ i, (r i).factorial) = s * N.factorial := by
  classical
  induction N with
  | zero =>
    intro V I _ _ β r s hV hs
    haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      have : IsEmpty {p // Good β r p} := ⟨fun ⟨p, hp⟩ => by
        obtain ⟨v, hv⟩ := exists_root β p hp.2
        have h1 := sum_fib p
        rw [Finset.sum_congr rfl (fun i _ => hp.1 i), hV] at h1
        have : (∑ v, if p v = none then 1 else 0) = 0 := by omega
        rw [Finset.sum_eq_zero_iff] at this
        simpa [hv] using this v (Finset.mem_univ _)⟩
      simp
    · have hs1 : s = 1 := by omega
      have hr : ∑ i, r i = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at hr
      have hr' : r = fun _ => 0 := funext fun i => hr i (Finset.mem_univ _)
      subst hs1 hr'
      have : Nat.card {p // Good β (fun _ => 0) p} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_⟩, ⟨⟨fun _ => none, by simp [fib], fun _ => 0, by simp⟩⟩⟩
        obtain ⟨v, hv⟩ := exists_root β p hp.2
        obtain ⟨w, hw⟩ := exists_root β q hq.2
        apply Subtype.ext
        funext x
        change p x = q x
        rw [Subsingleton.elim x v, hv, Subsingleton.elim v w, hw]
      rw [this]; simp
  | succ N ih =>
    intro V I _ _ β r s hV hs
    haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      have : IsEmpty {p // Good β r p} := ⟨fun ⟨p, hp⟩ => by
        obtain ⟨v, hv⟩ := exists_root β p hp.2
        have h1 := sum_fib p
        rw [Finset.sum_congr rfl (fun i _ => hp.1 i), hV] at h1
        have : (∑ v, if p v = none then 1 else 0) = 0 := by omega
        rw [Finset.sum_eq_zero_iff] at this
        simpa [hv] using this v (Finset.mem_univ _)⟩
      simp
    · obtain ⟨z, hz⟩ : ∃ z, ∀ i, r i ≠ 0 → β i ≠ z := by
        by_contra hcon
        push Not at hcon
        choose f hf1 hf2 using hcon
        have hinj : Function.Injective f := fun a b hab => by rw [← hf2 a, ← hf2 b, hab]
        have h1 : Fintype.card V ≤ ∑ i, r i := by
          calc Fintype.card V = ∑ v : V, 1 := by simp
            _ ≤ ∑ v : V, r (f v) := Finset.sum_le_sum fun v _ => Nat.one_le_iff_ne_zero.2 (hf1 v)
            _ = ∑ i ∈ Finset.univ.image f, r i := by
              rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            _ ≤ ∑ i, r i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      have hcard : Fintype.card {v // v ≠ z} = N + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      haveI : Nonempty {v // v ≠ z} := Fintype.card_pos_iff.1 (by omega)
      let β' : I → {v // v ≠ z} := fun i =>
        if h : β i = z then Classical.arbitrary _ else ⟨β i, h⟩
      have hβ : ∀ i, r i ≠ 0 → (β' i : V) = β i := fun i hi => by
        simp only [β', dif_neg (hz i hi)]
      rw [card_split β r z hz β' hβ, Fintype.sum_option, add_mul, Finset.sum_mul]
      have e0 : Nat.card {p' : {v // v ≠ z} → Option I //
          (∀ i, none = some i → r i ≠ 0) ∧ Good β' (red r none) p'} *
          (s.factorial * ∏ i, (r i).factorial) = s * ((s - 1) * N.factorial) := by
        have hred : red r none = r := by funext i; simp [red]
        have := ih {v // v ≠ z} I β' r (s - 1) hcard (by omega)
        simp only [hred, reduceCtorEq, false_imp_iff, implies_true, true_and]
        rw [← this]
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.factorial_succ, Nat.add_sub_cancel]
        ring
      have ei : ∀ i, Nat.card {p' : {v // v ≠ z} → Option I //
          (∀ j, some i = some j → r j ≠ 0) ∧ Good β' (red r (some i)) p'} *
          (s.factorial * ∏ i, (r i).factorial) = r i * (s * N.factorial) := by
        intro i
        by_cases hi : r i = 0
        · have : IsEmpty {p' : {v // v ≠ z} → Option I //
              (∀ j, some i = some j → r j ≠ 0) ∧ Good β' (red r (some i)) p'} :=
            ⟨fun p => p.2.1 i rfl hi⟩
          simp [hi]
        · have hT : ∀ j, some i = some j → r j ≠ 0 := by
            intro j hj; cases hj; exact hi
          have hrest : ∀ j ∈ Finset.univ.erase i, red r (some i) j = r j := by
            intro j hj
            have : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [red, this]
          have hii : red r (some i) i = r i - 1 := by simp [red]
          have hsum : ∑ j, red r (some i) j + s = N + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl hrest, hii]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
            omega
          have := ih {v // v ≠ z} I β' (red r (some i)) s hcard hsum
          have hc : Nat.card {p' : {v // v ≠ z} → Option I //
              (∀ j, some i = some j → r j ≠ 0) ∧ Good β' (red r (some i)) p'} =
              Nat.card {p' // Good β' (red r (some i)) p'} :=
            Nat.card_congr (Equiv.subtypeEquivRight fun p => by simp only [hT, implies_true, true_and]; tauto)
          rw [hc, ← this, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun j => (red r (some i) j).factorial) (Finset.mem_univ i),
            Finset.prod_congr rfl (fun j hj => by rw [hrest j hj]), hii,
            ← Nat.mul_factorial_pred hi]
          ring
      rw [e0, Finset.sum_congr rfl (fun i _ => ei i), ← Finset.sum_mul, Nat.factorial_succ]
      have : s - 1 + ∑ i, r i = N + 1 := by omega
      rw [← this]; ring
end Swarm
