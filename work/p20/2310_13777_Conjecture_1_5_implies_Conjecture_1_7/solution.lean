import Mathlib
namespace Swarm
open scoped ENNReal

/-- What the players have seen so far: the list of (query, box of the revealed treasure). -/
abbrev History (n : ℕ) := List (Finset (Fin n) × Fin n)

/-- A pure strategy of the searcher: after every history she queries at most `k` boxes. -/
structure Searcher (n k : ℕ) where
  /-- the next query, as a function of the history -/
  query : History n → Finset (Fin n)
  card_le : ∀ H, (query H).card ≤ k

/-- A rule telling the hider which treasure to reveal: given the history, the current query `Q`
and the nonempty set `C` of queried boxes that still contain a treasure, he picks a box of `C`. -/
structure RevealRule (n : ℕ) where
  /-- the box from which a treasure is revealed and removed -/
  reveal : History n → (Q C : Finset (Fin n)) → C.Nonempty → Fin n
  reveal_mem : ∀ H Q C hC, reveal H Q C hC ∈ C

/-- A pure strategy of the hider: a multiset of `d` boxes (where the `d` treasures are hidden,
several treasures may share a box) and a rule for revealing. -/
structure Hider (n d : ℕ) where
  /-- the positions of the `d` treasures -/
  hide : Sym (Fin n) d
  /-- the reveal rule -/
  rule : RevealRule n

/-- The queried boxes that contain a treasure, when the remaining treasures are `r`. -/
def occupied {n : ℕ} (Q : Finset (Fin n)) (r : Multiset (Fin n)) : Finset (Fin n) :=
  Q.filter (· ∈ r)

/-- The searcher finds a treasure with each of her next `t` queries, starting from history `H`
and remaining treasures `r`: some queried box contains a treasure, the hider reveals and removes
one treasure from a queried box of his choice, and the game goes on. -/
def Succeeds {n k : ℕ} (s : Searcher n k) (ρ : RevealRule n) :
    ℕ → History n → Multiset (Fin n) → Prop
  | 0, _, _ => True
  | t + 1, H, r => ∃ hC : (occupied (s.query H) r).Nonempty,
      Succeeds s ρ t (H ++ [(s.query H, ρ.reveal H (s.query H) (occupied (s.query H) r) hC)])
        (r.erase (ρ.reveal H (s.query H) (occupied (s.query H) r) hC))

/-- The searcher wins iff she finds all `d` treasures. -/
def Wins {n d k : ℕ} (s : Searcher n k) (h : Hider n d) : Prop :=
  Succeeds s h.rule d [] (h.hide : Multiset (Fin n))

open Classical in
/-- Probability that the searcher wins under mixed strategies `σ`, `τ`. -/
noncomputable def winProb {n d k : ℕ} (σ : PMF (Searcher n k)) (τ : PMF (Hider n d)) : ℝ≥0∞ :=
  ∑' s, ∑' h, σ s * τ h * (if Wins s h then 1 else 0)

/-- What the searcher can guarantee. -/
noncomputable def lowerValue (n d k : ℕ) : ℝ≥0∞ :=
  ⨆ σ : PMF (Searcher n k), ⨅ τ : PMF (Hider n d), winProb σ τ

/-- What the hider can guarantee. -/
noncomputable def upperValue (n d k : ℕ) : ℝ≥0∞ :=
  ⨅ τ : PMF (Hider n d), ⨆ σ : PMF (Searcher n k), winProb σ τ

/-- `v` is the value `v_M(n,d,k)` of the Multiple Caching Game. -/
def HasValue (n d k : ℕ) (v : ℝ≥0∞) : Prop := lowerValue n d k = v ∧ upperValue n d k = v

/-- The triplet `(n,d,k)` is accurate: `v_M(n,d,k) = k^d / binom(n+d-1,d)`.
(Definition 1.3 of the paper writes `v_M = v_A = k^d / binom(n+d-1,d)`, where `v_A` is the value of
Alpern's continuous game. Theorem 2.7 and Remark 2.6 of the paper give
`v_M ≤ v_A ≤ k^d / binom(n+d-1,d)` for integers `k`, so the condition on `v_M` stated here implies
the one on `v_A`. The continuous game is not formalized in this file.) -/
def Accurate (n d k : ℕ) : Prop := HasValue n d k ((k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ))

/-- Conjecture 1.5 of Á. Jánosik, C. Miklós, D. G. Simon, K. Zólomy, *Caching and Accumulation
Games* (arXiv:2310.13777), for the Multiple Caching Game: if `n, d, k` are integers and
`n ≥ d(k-1)+1`, then `(n,d,k)` is accurate. Here `n ≥ 1` is the number of boxes, `d ≥ 0` the number
of treasures, `k ≥ 0` the query size; the inequality is one between integers. -/
def Statement : Prop :=
  ∀ n d k : ℕ, 0 < n → (n : ℤ) ≥ d * ((k : ℤ) - 1) + 1 → Accurate n d k

/-! ### Counting acyclic attachments -/
open Classical in
/-- Size of the fibre of `p` over `some i`. -/
noncomputable def fib {V I : Type} [Fintype V] (p : V → Option I) (i : I) : ℕ :=
  ∑ v, if p v = some i then 1 else 0

lemma fib_eq {V I : Type} [Fintype V] [DecidableEq I] (p : V → Option I) (i : I) :
    fib p i = ∑ v, if p v = some i then 1 else 0 := by
  unfold fib
  exact Finset.sum_congr rfl fun _ _ => by congr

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

open Classical in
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
        rw [fib_split p z i, ite_eq_left hi] at this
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
      · simp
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
    change h v < h (β' i)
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

open Classical in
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
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      have : IsEmpty {p // Good β r p} := ⟨fun ⟨p, hp⟩ => by
        obtain ⟨v, hv⟩ := exists_root β p hp.2
        have h1 := sum_fib p
        have h2 : ∑ i, fib p i = ∑ i, r i := Finset.sum_congr rfl (fun i _ => hp.1 i)
        rw [h2, hV] at h1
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
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      have : IsEmpty {p // Good β r p} := ⟨fun ⟨p, hp⟩ => by
        obtain ⟨v, hv⟩ := exists_root β p hp.2
        have h1 := sum_fib p
        have h2 : ∑ i, fib p i = ∑ i, r i := Finset.sum_congr rfl (fun i _ => hp.1 i)
        rw [h2, hV] at h1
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
      have : Nonempty {v // v ≠ z} := Fintype.card_pos_iff.1 (by omega)
      let β' : I → {v // v ≠ z} := fun i =>
        if h : β i = z then Classical.arbitrary _ else ⟨β i, h⟩
      have hβ : ∀ i, r i ≠ 0 → (β' i : V) = β i := fun i hi => by
        simp only [β', dite_eq_right (hz i hi)]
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
            have h1 := Finset.add_sum_erase _ (fun j => red r (some i) j) (Finset.mem_univ i)
            have h2 := Finset.add_sum_erase _ (fun j => r j) (Finset.mem_univ i)
            have h3 : ∑ j ∈ Finset.univ.erase i, red r (some i) j =
              ∑ j ∈ Finset.univ.erase i, r j := Finset.sum_congr rfl hrest
            omega
          have := ih {v // v ≠ z} I β' (red r (some i)) s hcard hsum
          have hc : Nat.card {p' : {v // v ≠ z} → Option I //
              (∀ j, some i = some j → r j ≠ 0) ∧ Good β' (red r (some i)) p'} =
              Nat.card {p' // Good β' (red r (some i)) p'} :=
            Nat.card_congr (Equiv.subtypeEquivRight fun p => ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩)
          have hprod : ∏ j ∈ Finset.univ.erase i, (red r (some i) j).factorial =
              ∏ j ∈ Finset.univ.erase i, (r j).factorial :=
            Finset.prod_congr rfl (fun j hj => by rw [hrest j hj])
          rw [hc, ← this, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun j => (red r (some i) j).factorial) (Finset.mem_univ i),
            hprod, hii,
            ← Nat.mul_factorial_pred hi]
          ring
      rw [e0, Finset.sum_congr rfl (fun i _ => ei i), ← Finset.sum_mul, Nat.factorial_succ]
      have : s - 1 + ∑ i, r i = N + 1 := by omega
      rw [← this]; ring

/-! ### Upper bound -/

lemma cover {n k : ℕ} (s : Searcher n k) (ρ : RevealRule n) : ∀ (t : ℕ) (H : History n),
    ∃ F : Finset (Multiset (Fin n)), F.card ≤ k ^ t ∧
      ∀ r : Multiset (Fin n), r.card = t → Succeeds s ρ t H r → r ∈ F := by
  intro t
  induction t with
  | zero =>
    intro H
    exact ⟨{0}, by simp, fun r hr _ => by simpa using hr⟩
  | succ t ih =>
    intro H
    choose F hF1 hF2 using fun b => ih (H ++ [(s.query H, b)])
    refine ⟨(s.query H).biUnion fun b => (F b).image (b ::ₘ ·), ?_, ?_⟩
    · calc _ ≤ (s.query H).card * k ^ t :=
            Finset.card_biUnion_le_card_mul _ _ _ fun b _ => Finset.card_image_le.trans (hF1 b)
        _ ≤ k * k ^ t := Nat.mul_le_mul_right _ (s.card_le H)
        _ = k ^ (t + 1) := by ring
    · rintro r hr ⟨hC, hs⟩
      have hb := ρ.reveal_mem H (s.query H) _ hC
      set b := ρ.reveal H (s.query H) (occupied (s.query H) r) hC
      unfold occupied at hb
      rw [Finset.mem_filter] at hb
      rw [Finset.mem_biUnion]
      refine ⟨b, hb.1, Finset.mem_image.2 ⟨r.erase b, hF2 b _ ?_ hs, Multiset.cons_erase hb.2⟩⟩
      rw [Multiset.card_erase_of_mem hb.2, hr]; rfl

lemma tsum_map {α β : Type} (u : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    ∑' y, (u.map f) y * g y = ∑' x, u x * g (f x) := by
  classical
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x)]
  · simp
  · intro b hb; simp [hb]

/-- Reveal from the box of least index. -/
def minRule (n : ℕ) : RevealRule n := ⟨fun _ _ C hC => C.min' hC, fun _ _ C hC => C.min'_mem hC⟩

/-- The uniform distribution on a nonempty finite type. -/
noncomputable def unif (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _))

lemma tsum_uniform {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P] :
    ∑' x, unif α x * (if P x then 1 else 0) =
      (Nat.card {x // P x} : ℝ≥0∞) / (Nat.card α : ℝ≥0∞) := by
  simp only [unif, PMF.ofFintype_apply, tsum_fintype]
  rw [← Finset.mul_sum, Finset.sum_boole, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, ENNReal.div_eq_inv_mul]

lemma upper (n d k : ℕ) (hn : 0 < n) :
    upperValue n d k ≤ (k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ) := by
  classical
  have : Nonempty (Sym (Fin n) d) := ⟨Sym.replicate d ⟨0, hn⟩⟩
  let τ : PMF (Hider n d) :=
    (unif (Sym (Fin n) d)).map fun m => ⟨m, minRule n⟩
  refine (iInf_le _ τ).trans (iSup_le fun σ => ?_)
  have key : ∀ s : Searcher n k, ∑' h, τ h * (if Wins s h then 1 else 0) ≤
      (k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ) := by
    intro s
    rw [tsum_map, tsum_uniform (fun m : Sym (Fin n) d => Wins s ⟨m, minRule n⟩),
      Nat.card_eq_fintype_card (α := Sym (Fin n) d), Sym.card_sym_eq_choose, Fintype.card_fin]
    refine ENNReal.div_le_div_right ?_ _
    obtain ⟨F, hF, hF2⟩ := cover s (minRule n) d []
    have : Nat.card {m : Sym (Fin n) d // Wins s ⟨m, minRule n⟩} ≤ F.card := by
      have hc : Nat.card {x // x ∈ F} = F.card := by simp
      rw [← hc]
      exact Nat.card_le_card_of_injective
        (fun m => (⟨(m.1 : Multiset (Fin n)), hF2 _ m.1.2 m.2⟩ : {x // x ∈ F}))
        (fun a b hab => Subtype.ext (Subtype.ext (by simpa using hab)))
    exact_mod_cast this.trans hF
  unfold winProb
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  calc _ ≤ ∑' s, σ s * ((k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ)) :=
        ENNReal.tsum_le_tsum fun s => mul_le_mul_right (key s) _
    _ = _ := by rw [ENNReal.tsum_mul_right, σ.tsum_coe, one_mul]

/-! ### The searcher's strategy attached to a merge forest -/

/-- Merge forests: `d` markers (queries), each with exactly `k` children among boxes and markers. -/
abbrev Forest (n d k : ℕ) : Type :=
  {q : Fin n ⊕ Fin d → Option (Fin d) // Good Sum.inr (fun _ => k) q}

/-- An order of play in which children come before parents. -/
noncomputable def ord {n d k : ℕ} (q : Forest n d k) : Equiv.Perm (Fin d) :=
  Tuple.sort fun i => q.2.2.choose (Sum.inr i)

lemma ord_lt {n d k : ℕ} (q : Forest n d k) (i j : Fin d) (h : q.1 (Sum.inr i) = some j) :
    (ord q).symm i < (ord q).symm j := by
  by_contra hc
  have h1 := Tuple.monotone_sort (fun i => q.2.2.choose (Sum.inr i)) (not_lt.1 hc)
  have h2 := q.2.2.choose_spec (Sum.inr i) j h
  change (fun i => q.2.2.choose (Sum.inr i)) ((ord q) ((ord q).symm j)) ≤
    (fun i => q.2.2.choose (Sum.inr i)) ((ord q) ((ord q).symm i)) at h1
  simp only [Equiv.apply_symm_apply] at h1
  omega

/-- The box represented by an item: a box itself, or the box in which a marker found its treasure. -/
noncomputable def rep {n d k : ℕ} (b0 : Fin n) (q : Forest n d k) (H : History n) :
    Fin n ⊕ Fin d → Fin n
  | Sum.inl b => b
  | Sum.inr i => (H.getD ((ord q).symm i) (∅, b0)).2

open Classical in
/-- Play the markers in the order `ord`, querying the boxes represented by the children. -/
noncomputable def strat {n d k : ℕ} (b0 : Fin n) (q : Forest n d k) : Searcher n k where
  query H := if ht : H.length < d then
    (Finset.univ.filter fun x => q.1 x = some (ord q ⟨H.length, ht⟩)).image (rep b0 q H) else ∅
  card_le H := by
    split_ifs with ht
    · refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_filter, ← fib_eq]
      exact q.2.1 (ord q ⟨H.length, ht⟩)
    · simp

/-- The individual treasures of a multiset. -/
abbrev Slot {n : ℕ} (m : Multiset (Fin n)) : Type := (b : Fin n) × Fin (m.count b)

lemma card_slot {n : ℕ} (m : Multiset (Fin n)) : Fintype.card (Slot m) = m.card := by
  rw [← Multiset.card_coe m]
  exact Fintype.card_congr (Equiv.refl _)

lemma map_slot {n : ℕ} (m : Multiset (Fin n)) :
    (Finset.univ : Finset (Slot m)).val.map (fun x => x.1) = m := by
  have h : @Finset.univ (Slot m) _ = @Finset.univ m.ToType _ := by
    ext x
    exact iff_of_true (Finset.mem_univ _) (@Finset.mem_univ m.ToType _ _)
  rw [h]
  exact Multiset.map_univ_coe m

lemma strat_wins {n d k : ℕ} (b0 : Fin n) (q : Forest n d k) (m : Multiset (Fin n))
    (e : Slot m ≃ Fin d) (ρ : RevealRule n)
    (h1 : ∀ μ : Slot m, ∃ x, q.1 x = some (e μ) ∧
      (x = Sum.inl μ.1 ∨ ∃ ν : Slot m, ν.1 = μ.1 ∧ x = Sum.inr (e ν)))
    (h2 : ∀ x (μ : Slot m), q.1 x = some (e μ) →
      (∃ c, (x = Sum.inl c ∨ ∃ ν : Slot m, ν.1 = c ∧ x = Sum.inr (e ν)) ∧
        (c = μ.1 ∨ ∀ ν : Slot m, ν.1 = c → (ord q).symm (e ν) < (ord q).symm (e μ)))) :
    ∀ (t' t : ℕ), t + t' = d → ∀ H : History n, H.length = t →
      (∀ ν : Slot m, ((ord q).symm (e ν) : ℕ) < t → rep b0 q H (Sum.inr (e ν)) = ν.1) →
      Succeeds (strat b0 q) ρ t' H
        ((Finset.univ.filter fun ν : Slot m => t ≤ ((ord q).symm (e ν) : ℕ)).val.map
          fun ν => ν.1) := by
  classical
  intro t'
  induction t' with
  | zero => intros; trivial
  | succ t' ih =>
    intro t ht H hH hrep
    have htd : t < d := by omega
    obtain ⟨μ, hμ⟩ : ∃ μ, e μ = ord q ⟨t, htd⟩ := e.surjective _
    have hμt : ((ord q).symm (e μ) : ℕ) = t := by rw [hμ]; simp
    have hrep' : ∀ x c, q.1 x = some (e μ) →
        (x = Sum.inl c ∨ ∃ ν : Slot m, ν.1 = c ∧ x = Sum.inr (e ν)) → rep b0 q H x = c := by
      rintro x c hx (rfl | ⟨ν, rfl, rfl⟩)
      · rfl
      · apply hrep
        have := ord_lt q _ _ hx
        rw [Fin.lt_def] at this
        omega
    have hQ : ∀ c, c ∈ (strat b0 q).query H ↔ ∃ x, q.1 x = some (e μ) ∧ rep b0 q H x = c := by
      intro c
      subst hH
      simp only [strat, htd, ↓reduceDIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, hμ]
    set r := (Finset.univ.filter fun ν : Slot m => t ≤ ((ord q).symm (e ν) : ℕ)).val.map
          (fun ν => ν.1) with hr
    have hmr : ∀ c, c ∈ r ↔ ∃ ν : Slot m, t ≤ ((ord q).symm (e ν) : ℕ) ∧ ν.1 = c := by
      intro c; simp [hr]
    have hocc : ∀ c, c ∈ occupied ((strat b0 q).query H) r ↔ c = μ.1 := by
      intro c
      unfold occupied
      rw [Finset.mem_filter, hQ, hmr]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ν, hν, hνc⟩
        obtain ⟨c, hc, hc'⟩ := h2 x μ hx
        rw [hrep' x c hx hc] at hνc ⊢
        rcases hc' with h | h
        · exact h
        · have := h ν hνc
          rw [Fin.lt_def] at this
          omega
      · rintro rfl
        obtain ⟨x, hx, hx'⟩ := h1 μ
        exact ⟨⟨x, hx, hrep' x _ hx hx'⟩, μ, hμt.ge, rfl⟩
    have hC : (occupied ((strat b0 q).query H) r).Nonempty := ⟨μ.1, (hocc _).2 rfl⟩
    refine ⟨hC, ?_⟩
    have hb := (hocc _).1 (ρ.reveal_mem H ((strat b0 q).query H) _ hC)
    rw [hb]
    have hins : (Finset.univ.filter fun ν : Slot m => t ≤ ((ord q).symm (e ν) : ℕ)) =
        Finset.cons μ (Finset.univ.filter fun ν : Slot m => t + 1 ≤ ((ord q).symm (e ν) : ℕ))
          (by simp [hμt]) := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_cons]
      constructor
      · intro h
        rcases h.eq_or_lt with h | h
        · left
          apply e.injective
          apply (ord q).symm.injective
          apply Fin.ext
          omega
        · right; omega
      · rintro (rfl | h) <;> omega
    have hre : r.erase μ.1 = (Finset.univ.filter fun ν : Slot m =>
        t + 1 ≤ ((ord q).symm (e ν) : ℕ)).val.map (fun ν => ν.1) := by
      rw [hr, hins, Finset.cons_val, Multiset.map_cons, Multiset.erase_cons_head]
    rw [hre]
    apply ih (t + 1) (by omega)
    · simp [hH]
    · intro ν hν
      change ((H ++ [_]).getD _ _).2 = _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hν with h | h
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hrep ν h
      · have : ν = μ := by
          apply e.injective
          apply (ord q).symm.injective
          apply Fin.ext
          omega
        subst this
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [h, hH]

/-! ### Winning forests from attachments -/

section build
variable {n k : ℕ} (m : Multiset (Fin n))

/-- box and height of an item: a box has height `0`, the `j`-th treasure (from `0`) height `j+1` -/
def code : Fin n ⊕ Slot m → Fin n × ℕ
  | Sum.inl b => (b, 0)
  | Sum.inr μ => (μ.1, μ.2 + 1)

lemma code_inj : Function.Injective (code m) := by
  rintro (b | ⟨b, j⟩) (c | ⟨c, i⟩) h
  · simpa [code] using h
  · simp [code] at h
  · simp [code] at h
  · simp only [code, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [Fin.ext h]

/-- The forest (with markers named by the treasures they find) built from an attachment `p`. -/
def q0 (p : Fin n → Option (Slot m)) (x : Fin n ⊕ Slot m) : Option (Slot m) :=
  if h : (code m x).2 < m.count (code m x).1 then some ⟨(code m x).1, ⟨(code m x).2, h⟩⟩
  else p (code m x).1

/-- the last item sitting on box `c` -/
def top (c : Fin n) : Fin n ⊕ Slot m :=
  if h : 0 < m.count c then Sum.inr ⟨c, ⟨m.count c - 1, by omega⟩⟩ else Sum.inl c

/-- the item just below the treasure `μ` -/
def pred (μ : Slot m) : Fin n ⊕ Slot m :=
  if h : (μ.2 : ℕ) = 0 then Sum.inl μ.1 else Sum.inr ⟨μ.1, ⟨μ.2 - 1, by have := μ.2.2; omega⟩⟩

lemma code_top (c : Fin n) : code m (top m c) = (c, m.count c) := by
  unfold top
  split_ifs with h
  · simp only [code, Prod.mk.injEq, true_and]; omega
  · simp only [code, Prod.mk.injEq, true_and]; omega

lemma code_pred (μ : Slot m) : code m (pred m μ) = (μ.1, (μ.2 : ℕ)) := by
  unfold pred
  split_ifs with h
  · simp only [code, Prod.mk.injEq, true_and]; omega
  · simp only [code, Prod.mk.injEq, true_and]; omega

lemma q0_top (p) (c : Fin n) : q0 m p (top m c) = p c := by
  unfold q0; simp [code_top]

lemma q0_pred (p) (μ : Slot m) : q0 m p (pred m μ) = some μ := by
  unfold q0
  rw [dite_eq_left (by rw [code_pred]; exact μ.2.2)]
  congr 1
  apply Sum.inr_injective (α := Fin n)
  apply code_inj
  change ((code m (pred m μ)).1, (code m (pred m μ)).2 + 1) = (μ.1, (μ.2 : ℕ) + 1)
  rw [code_pred]

lemma tp_bij : Function.Bijective (Sum.elim (top m) (pred m)) := by
  rw [← Finite.injective_iff_bijective]
  rintro (c | μ) (c' | ν) h
  · have := congrArg (code m) h
    simp only [Sum.elim_inl, code_top, Prod.mk.injEq] at this
    rw [this.1]
  · have := congrArg (code m) h
    simp only [Sum.elim_inl, Sum.elim_inr, code_top, code_pred, Prod.mk.injEq] at this
    obtain ⟨rfl, h⟩ := this
    have := ν.2.2
    omega
  · have := congrArg (code m) h
    simp only [Sum.elim_inl, Sum.elim_inr, code_top, code_pred, Prod.mk.injEq] at this
    obtain ⟨rfl, h⟩ := this
    have := μ.2.2
    omega
  · have := congrArg (code m) h
    simp only [Sum.elim_inr, code_pred, Prod.mk.injEq] at this
    congr 1
    apply Sum.inr_injective (α := Fin n)
    apply code_inj
    simp [code, this.1, this.2]

lemma q0_fib (p : Fin n → Option (Slot m)) (μ : Slot m) :
    fib (q0 m p) μ = fib p μ + 1 := by
  simp only [fib_eq]
  rw [← Function.Bijective.sum_comp (tp_bij m) (fun x => if q0 m p x = some μ then 1 else 0),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, q0_top, q0_pred, Option.some.injEq]
  congr 1
  simp

lemma q0_acyc (p : Fin n → Option (Slot m)) (h : Acyc (fun μ : Slot m => μ.1) p) :
    Acyc (Sum.inr : Slot m → Fin n ⊕ Slot m) (q0 m p) := by
  obtain ⟨h, hh⟩ := h
  have hle : ∀ x, (code m x).2 ≤ m.card := by
    rintro (b | μ)
    · simp [code]
    · have := μ.2.2
      have := m.count_le_card μ.1
      simp only [code]; omega
  refine ⟨fun x => h (code m x).1 * (m.card + 1) + (code m x).2, fun x μ hx => ?_⟩
  unfold q0 at hx
  split_ifs at hx with hc
  · rw [Option.some.injEq] at hx
    subst hx
    simp [code]
  · have h1 := hh _ _ hx
    have h2 := hle x
    have h3 : (h (code m x).1 + 1) * (m.card + 1) ≤ h μ.1 * (m.card + 1) :=
      Nat.mul_le_mul_right _ h1
    simp only [code] at *
    nlinarith

variable {m}

/-- Rename the markers. -/
def ren {d : ℕ} (e : Slot m ≃ Fin d) (q : Fin n ⊕ Slot m → Option (Slot m)) :
    Fin n ⊕ Fin d → Option (Fin d) := fun x => (q (x.map id e.symm)).map e

lemma ren_iff {d : ℕ} (e : Slot m ≃ Fin d) (q : Fin n ⊕ Slot m → Option (Slot m)) (x) (μ) :
    ren e q x = some (e μ) ↔ q (x.map id e.symm) = some μ := by
  unfold ren
  cases q (x.map id e.symm) <;> simp

lemma ren_apply {d : ℕ} (e : Slot m ≃ Fin d) (q : Fin n ⊕ Slot m → Option (Slot m)) (x) :
    ren e q (x.map id e) = (q x).map e := by
  unfold ren
  congr 2
  cases x <;> simp

lemma q0_zero (p : Fin n → Option (Slot m)) (b : Fin n) (h : 0 < m.count b) :
    q0 m p (Sum.inl b) = some ⟨b, ⟨0, h⟩⟩ := dite_eq_left h

lemma q0_succ (p : Fin n → Option (Slot m)) (b : Fin n) (j : ℕ) (h : j + 1 < m.count b) :
    q0 m p (Sum.inr ⟨b, ⟨j, by omega⟩⟩) = some ⟨b, ⟨j + 1, h⟩⟩ := dite_eq_left h

lemma ren_good {d : ℕ} (hk : 0 < k) (e : Slot m ≃ Fin d) (p : Fin n → Option (Slot m))
    (hp : Good (fun μ : Slot m => μ.1) (fun _ => k - 1) p) :
    Good Sum.inr (fun _ => k) (ren e (q0 m p)) := by
  classical
  constructor
  · intro i
    obtain ⟨μ, rfl⟩ := e.surjective i
    have h1 : fib (q0 m p) μ = k - 1 + 1 :=
      (q0_fib m p μ).trans (congrArg (· + 1) (hp.1 μ))
    have h2 : fib (ren e (q0 m p)) (e μ) = fib (q0 m p) μ := by
      simp only [fib_eq, ren_iff]
      exact Equiv.sum_comp (Equiv.sumCongr (Equiv.refl (Fin n)) e.symm)
        (fun x => if q0 m p x = some μ then 1 else 0)
    rw [h2, h1]
    exact Nat.sub_add_cancel hk
  · obtain ⟨h, hh⟩ := q0_acyc m p hp.2
    refine ⟨fun x => h (x.map id e.symm), fun x i hx => ?_⟩
    obtain ⟨μ, rfl⟩ := e.surjective i
    rw [ren_iff] at hx
    simpa using hh _ _ hx

/-- The winning forest attached to a naming `e` and an attachment `p`. -/
def build {d : ℕ} (hk : 0 < k) (e : Slot m ≃ Fin d)
    (p : {p // Good (fun μ : Slot m => μ.1) (fun _ => k - 1) p}) : Forest n d k :=
  ⟨ren e (q0 m p.1), ren_good hk e p.1 p.2⟩

lemma build_inj {d : ℕ} (hk : 0 < k) (e e' : Slot m ≃ Fin d)
    (p p' : {p // Good (fun μ : Slot m => μ.1) (fun _ => k - 1) p})
    (h : build hk e p = build hk e' p') : e = e' ∧ p = p' := by
  have hq : ∀ x, ren e (q0 m p.1) x = ren e' (q0 m p'.1) x := congrFun (congrArg Subtype.val h)
  have he : ∀ (j : ℕ) (b : Fin n) (hj : j < m.count b), e ⟨b, ⟨j, hj⟩⟩ = e' ⟨b, ⟨j, hj⟩⟩ := by
    intro j
    induction j with
    | zero =>
      intro b hj
      have h1 := ren_apply e (q0 m p.1) (Sum.inl b)
      have h2 := ren_apply e' (q0 m p'.1) (Sum.inl b)
      rw [q0_zero _ _ hj] at h1 h2
      exact Option.some_injective _ (h1.symm.trans ((hq _).trans h2))
    | succ j ih =>
      intro b hj
      have h0 := ih b (by omega)
      have h1 := ren_apply e (q0 m p.1) (Sum.inr ⟨b, ⟨j, by omega⟩⟩)
      have h2 := ren_apply e' (q0 m p'.1) (Sum.inr ⟨b, ⟨j, by omega⟩⟩)
      rw [q0_succ _ _ _ hj] at h1 h2
      simp only [Sum.map_inr] at h1 h2
      rw [← h0] at h2
      exact Option.some_injective _ (h1.symm.trans ((hq _).trans h2))
  have hee : e = e' := Equiv.ext fun ⟨b, j⟩ => he j b j.2
  subst hee
  refine ⟨rfl, Subtype.ext (funext fun c => ?_)⟩
  have := hq ((top m c).map id e)
  unfold ren at this
  have h3 : ((top m c).map id e).map id e.symm = top m c := by
    cases top m c <;> simp
  rw [h3, q0_top, q0_top] at this
  exact Option.map_injective e.injective this

lemma build_wins {d : ℕ} (hk : 0 < k) (b0 : Fin n) (e : Slot m ≃ Fin d)
    (p : {p // Good (fun μ : Slot m => μ.1) (fun _ => k - 1) p}) (ρ : RevealRule n) :
    Succeeds (strat b0 (build hk e p)) ρ d [] m := by
  have hmono : ∀ (b : Fin n) (j : ℕ) (hj : j < m.count b) (i : ℕ) (hi : i ≤ j),
      (ord (build hk e p)).symm (e ⟨b, ⟨i, by omega⟩⟩) ≤
        (ord (build hk e p)).symm (e ⟨b, ⟨j, hj⟩⟩) := by
    intro b j
    induction j with
    | zero => intro hj i hi; obtain rfl : i = 0 := by omega
              exact le_rfl
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · refine (ih (by omega) i (by omega)).trans (le_of_lt (ord_lt _ _ _ ?_))
        change ren e (q0 m p.1) _ = _
        exact (ren_apply e (q0 m p.1) (Sum.inr ⟨b, ⟨j, by omega⟩⟩)).trans
          (congrArg (Option.map e) (q0_succ p.1 b j hj))
      · subst h; exact le_rfl
  have hback : ∀ x : Fin n ⊕ Fin d, ∃ c, (x = Sum.inl c ∨
      ∃ ν : Slot m, ν.1 = c ∧ x = Sum.inr (e ν)) ∧ (code m (x.map id e.symm)).1 = c := by
    rintro (c | i)
    · exact ⟨c, Or.inl rfl, rfl⟩
    · exact ⟨(e.symm i).1, Or.inr ⟨e.symm i, rfl, by simp⟩, rfl⟩
  have main := strat_wins b0 (build hk e p) m e ρ ?_ ?_ d 0 (by omega) [] rfl (by simp)
  · simpa [map_slot] using main
  · intro μ
    refine ⟨(pred m μ).map id e, ?_, ?_⟩
    · change ren e (q0 m p.1) _ = _
      rw [ren_iff]
      have h3 : ((pred m μ).map id e).map id e.symm = pred m μ := by
        cases pred m μ <;> simp
      rw [h3, q0_pred]
    · unfold pred
      split_ifs with h
      · left; rfl
      · right; exact ⟨⟨μ.1, ⟨μ.2 - 1, by have := μ.2.2; omega⟩⟩, rfl, rfl⟩
  · intro x μ hx
    obtain ⟨c, hc, hc'⟩ := hback x
    refine ⟨c, hc, ?_⟩
    have hx0 := hx
    change ren e (q0 m p.1) _ = _ at hx
    rw [ren_iff] at hx
    unfold q0 at hx
    split_ifs at hx with hlt
    · left
      rw [Option.some.injEq] at hx
      exact hc'.symm.trans (congrArg Sigma.fst hx)
    · right
      rintro ⟨b, j⟩ rfl
      rcases hc with rfl | ⟨⟨b', i⟩, hν, rfl⟩
      · have := j.2
        simp only [Sum.map_inl, id, code] at hlt
        omega
      · simp only at hν
        subst hν
        refine lt_of_le_of_lt ?_ (ord_lt _ _ _ hx0)
        simp only [Sum.map_inr, Equiv.symm_apply_apply, code] at hlt
        exact hmono b' i i.2 j (by have := j.2; omega)

end build

/-! ### Lower bound -/

instance (n d k : ℕ) : Finite (Forest n d k) := Subtype.finite

/-- The key count: at least the right proportion of all forests win. -/
lemma key_count {n d k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : d * (k - 1) + 1 ≤ n) (b0 : Fin n)
    (x : Hider n d) :
    0 < Nat.card (Forest n d k) ∧ k ^ d * Nat.card (Forest n d k) ≤
      Nat.card {q : Forest n d k // Wins (strat b0 q) x} * (n + d - 1).choose d := by
  classical
  obtain ⟨⟨m, hm⟩, ρ⟩ := x
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, d * k + s = N + 1 := ⟨N + 1 - d * k, by simp at h; omega⟩
  have hs0 : 0 < s := by simp at h; omega
  have hcs : Fintype.card (Slot m) = d := (card_slot m).trans hm
  have c1 := count (N + d) (Fin (N + 1) ⊕ Fin d) (Fin d) Sum.inr (fun _ => k + 1) s
    (by simp; omega) (by simp; linarith [Nat.mul_succ d k])
  have c2 := count N (Fin (N + 1)) (Slot m) (fun μ => μ.1) (fun _ => k) s (by simp)
    (by simp [hcs, hs])
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcs] at c1 c2
  have hW : d.factorial * Nat.card {p // Good (fun μ : Slot m => μ.1) (fun _ => k) p} ≤
      Nat.card {q : Forest (N + 1) d (k + 1) // Wins (strat b0 q) ⟨⟨m, hm⟩, ρ⟩} := by
    have e0 : Slot m ≃ Fin d := Fintype.equivFinOfCardEq hcs
    have : Nat.card (Slot m ≃ Fin d) = d.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_equiv e0, hcs]
    rw [← this, ← Nat.card_prod]
    refine Nat.card_le_card_of_injective
      (fun ep : (Slot m ≃ Fin d) × {p // Good (fun μ : Slot m => μ.1) (fun _ => k) p} =>
        (⟨build hk ep.1 ep.2, build_wins hk b0 ep.1 ep.2 ρ⟩ :
          {q : Forest (N + 1) d (k + 1) // Wins (strat b0 q) ⟨⟨m, hm⟩, ρ⟩})) ?_
    rintro ⟨e, p⟩ ⟨e', p'⟩ hh
    obtain ⟨h1, h2⟩ := build_inj hk e e' p p' (congrArg Subtype.val hh)
    rw [h1, h2]
  have hch : (N + 1 + d - 1).choose d * d.factorial * N.factorial = (N + d).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := N + d) (k := d) (by omega)
    rw [show N + 1 + d - 1 = N + d by omega]
    rwa [Nat.add_sub_cancel] at this
  set T := Nat.card (Forest (N + 1) d (k + 1))
  set P := Nat.card {p // Good (fun μ : Slot m => μ.1) (fun _ => k) p}
  change T * _ = _ at c1
  constructor
  · rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, zero_mul] at c1
      have := Nat.mul_pos hs0 (Nat.factorial_pos (N + d))
      omega
    · exact h0
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ hW)
    have hpos : 0 < s.factorial * k.factorial ^ d :=
      Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (k + 1) ^ d * T * (s.factorial * k.factorial ^ d)
        = T * (s.factorial * (k + 1).factorial ^ d) := by
          rw [Nat.factorial_succ, mul_pow]; ring
      _ = s * (N + d).factorial := c1
      _ = (N + 1 + d - 1).choose d * d.factorial * (s * N.factorial) := by rw [← hch]; ring
      _ = _ := by rw [← c2]; ring

lemma lower (n d k : ℕ) (hn : 0 < n) (hk : 0 < k) (h : d * (k - 1) + 1 ≤ n) :
    (k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ) ≤ lowerValue n d k := by
  classical
  let b0 : Fin n := ⟨0, hn⟩
  have hx0 := (key_count hn hk h b0 ⟨Sym.replicate d b0, minRule n⟩).1
  have : Nonempty (Forest n d k) := (Nat.card_pos_iff.1 hx0).1
  let _ : Fintype (Forest n d k) := Fintype.ofFinite _
  let σ : PMF (Searcher n k) := (unif (Forest n d k)).map (strat b0)
  refine le_trans (le_iInf fun τ => ?_) 
    (le_iSup (fun σ : PMF (Searcher n k) => ⨅ τ : PMF (Hider n d), winProb σ τ) σ)
  have key : ∀ x : Hider n d, (k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ) ≤
      ∑' s, σ s * (if Wins s x then 1 else 0) := by
    intro x
    rw [tsum_map, tsum_uniform (fun q : Forest n d k => Wins (strat b0 q) x)]
    have h1 := (key_count hn hk h b0 x).2
    have hc : 0 < (n + d - 1).choose d := Nat.choose_pos (by omega)
    rw [ENNReal.div_le_iff (by exact_mod_cast hc.ne') (ENNReal.natCast_ne_top _),
      ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hx0.ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast h1
  unfold winProb
  rw [ENNReal.tsum_comm]
  calc _ = ∑' x, τ x * ((k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ)) := by
        rw [ENNReal.tsum_mul_right, τ.tsum_coe, one_mul]
    _ ≤ ∑' x, τ x * ∑' s, σ s * (if Wins s x then 1 else 0) :=
        ENNReal.tsum_le_tsum fun x => mul_le_mul_right (key x) _
    _ = _ := by
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun s => by ring

/-- With no treasures the searcher wins. -/
lemma lower_zero (n k : ℕ) (hn : 0 < n) : 1 ≤ lowerValue n 0 k := by
  let s0 : Searcher n k := ⟨fun _ => ∅, fun _ => by simp⟩
  refine le_trans (le_iInf fun τ => ?_)
    (le_iSup (fun σ : PMF (Searcher n k) => ⨅ τ : PMF (Hider n 0), winProb σ τ) (PMF.pure s0))
  have hw : ∀ (s : Searcher n k) (x : Hider n 0), Wins s x := fun _ _ => trivial
  unfold winProb
  simp only [hw, if_true, mul_one, ENNReal.tsum_mul_left, PMF.tsum_coe, le_refl]

lemma lower_le_upper (n d k : ℕ) : lowerValue n d k ≤ upperValue n d k :=
  iSup_iInf_le_iInf_iSup _

theorem solution : Statement := by
  intro n d k hn h
  have h1 : (k : ℝ≥0∞) ^ d / ((n + d - 1).choose d : ℕ) ≤ lowerValue n d k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        simpa using lower_zero n 0 hn
      · simp [hd.ne']
    · refine lower n d k hn hk ?_
      zify [hk]
      exact h
  have h2 := upper n d k hn
  have h3 := lower_le_upper n d k
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩

end Swarm
