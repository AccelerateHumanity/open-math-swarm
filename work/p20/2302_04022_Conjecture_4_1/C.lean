import Mathlib
namespace Swarm
open Equiv Finset

/-! ### Counting relabellings with prescribed patterns -/

section Count

variable {n : ℕ}

lemma inj2 (a b : Fin n) : Function.Injective ![a, b] ↔ a ≠ b := by
  rw [← List.nodup_ofFn]; simp
lemma inj3 (a b c : Fin n) : Function.Injective ![a, b, c] ↔ (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by
  rw [← List.nodup_ofFn]; simp
lemma inj4 (a b c d : Fin n) : Function.Injective ![a, b, c, d] ↔
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
  rw [← List.nodup_ofFn]; simp
lemma inj5 (a b c d e : Fin n) : Function.Injective ![a, b, c, d, e] ↔
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e) ∧ (c ≠ d ∧ c ≠ e) ∧ d ≠ e := by
  rw [← List.nodup_ofFn]; simp

/-- The number of permutations with `m` prescribed values. -/
noncomputable def W (n m : ℕ) : ℂ := (Fintype.card (Perm (Fin n)) : ℂ) / (n.descFactorial m : ℂ)

lemma card_ext {m : ℕ} (hm : m ≤ n) (ι : Fin m → Fin n) (hι : Function.Injective ι)
    (v : Fin m → Fin n) (hv : Function.Injective v) :
    ((univ.filter fun x : Perm (Fin n) => (fun i => x (ι i)) = v).card : ℂ) = W n m := by
  classical
  have key : ∀ v' : Fin m ↪ Fin n,
      (univ.filter fun x : Perm (Fin n) => (fun i => x (ι i)) = v').card
      = (univ.filter fun x : Perm (Fin n) => (fun i => x (ι i)) = v).card := by
    intro v'
    obtain ⟨g, hg⟩ := Perm.exists_smul_eq_embedding v' ⟨v, hv⟩
    have hg' : ∀ i, g (v' i) = v i := fun i => DFunLike.congr_fun hg i
    refine Finset.card_bij' (fun x _ => g * x) (fun x _ => g⁻¹ * x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      funext i; rw [← hg', ← hx]; rfl
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      funext i
      have hh : x (ι i) = v i := congrFun hx i
      rw [Perm.mul_apply, hh, ← hg']; simp
    · intro x _; simp
    · intro x _; simp
  have tot : (Fintype.card (Perm (Fin n))) = ∑ v' : Fin m ↪ Fin n,
      (univ.filter fun x : Perm (Fin n) => (fun i => x (ι i)) = v').card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun x : Perm (Fin n) => (⟨fun i => x (ι i), x.injective.comp hι⟩ : Fin m ↪ Fin n))
      (t := univ) (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    constructor
    · intro h; rw [← h]; rfl
    · intro h; ext i; exact congrArg Fin.val (congrFun h i)
  simp only [key, sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    smul_eq_mul] at tot
  have hd : (n.descFactorial m : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)).ne'
  rw [W, eq_div_iff hd, tot]; push_cast; ring

/-- Relabellings with a pattern `A`, parametrised by `β`. -/
lemma pattern {m : ℕ} (hm : m ≤ n) (ι : Fin m → Fin n) (hι : Function.Injective ι)
    {β : Type*} [Fintype β] [DecidableEq β] (A : Perm (Fin n) → Prop) [DecidablePred A]
    (f : β → Fin m → Fin n) (π : Perm (Fin n) → β) (G : β → Prop) [DecidablePred G]
    [DecidablePred fun b => Function.Injective (f b)]
    (h1 : ∀ x, A x → (fun i => x (ι i)) = f (π x) ∧ G (π x))
    (h2 : ∀ x b, (fun i => x (ι i)) = f b → G b → A x ∧ π x = b) :
    ∑ x : Perm (Fin n), (if A x then (1:ℂ) else 0)
      = W n m * ((univ.filter fun b => Function.Injective (f b) ∧ G b).card : ℂ) := by
  classical
  rw [Finset.sum_boole, Finset.card_eq_sum_card_fiberwise (f := π)
    (t := univ.filter fun b => Function.Injective (f b) ∧ G b)]
  · push_cast
    rw [Finset.sum_congr rfl (g := fun _ => W n m), Finset.sum_const, nsmul_eq_mul, mul_comm]
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    rw [← card_ext hm ι hι (f b) hb.1]
    congr 2; ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact (h1 x a).1
    · intro h; exact h2 x b h hb.2
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    have := h1 x hx
    exact ⟨this.1 ▸ x.injective.comp hι, this.2⟩

lemma card_prod_const {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : α → Prop) (Q : α → β → Prop) [DecidablePred P] [∀ a, DecidablePred (Q a)] (m : ℕ)
    (h : ∀ a, P a → (univ.filter (Q a)).card = m) :
    (univ.filter fun b : α × β => P b.1 ∧ Q b.1 b.2).card = (univ.filter P).card * m := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ.filter P)]
  · rw [Finset.sum_congr rfl (g := fun _ => m), Finset.sum_const, smul_eq_mul]
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    rw [← h a ha]
    refine Finset.card_bij' (fun b _ => b.2) (fun b _ => (a, b)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hb; simp at hb ⊢; obtain ⟨⟨_, h2⟩, rfl⟩ := hb; exact h2
    · intro y hy; simp at hy ⊢; exact ⟨ha, hy⟩
    · rintro ⟨x, y⟩ hb; simp at hb ⊢; exact hb.2.symm
    · intro y _; rfl
  · intro b hb; simp at hb ⊢; exact hb.1

/-- The indicator that `τ` sends the label of cell `p` to the label of cell `q`. -/
noncomputable def D (τ x : Perm (Fin n)) (p q : Fin n) : ℂ := if τ (x p) = x q then 1 else 0

lemma D_mul_zero (τ x : Perm (Fin n)) {p p' q : Fin n} (h : p ≠ p') :
    D τ x p q * D τ x p' q = 0 := by
  unfold D
  split_ifs with h1 h2
  · exact absurd (x.injective (τ.injective (h1.trans h2.symm))) h
  all_goals simp

lemma D2 (τ x : Perm (Fin n)) (p q p' q' : Fin n) : D τ x p q * D τ x p' q' =
    if τ (x p) = x q ∧ τ (x p') = x q' then 1 else 0 := by
  unfold D; split_ifs <;> simp_all
lemma D3 (τ x : Perm (Fin n)) (p q p' q' p'' q'' : Fin n) :
    D τ x p q * D τ x p' q' * D τ x p'' q'' =
    if τ (x p) = x q ∧ τ (x p') = x q' ∧ τ (x p'') = x q'' then 1 else 0 := by
  unfold D; split_ifs <;> simp_all

variable (τ : Perm (Fin n))

/-- pattern types: `F` fixed points, `P` paths, `C` closed cycles -/
noncomputable def cF1 : ℂ := ((univ.filter fun b : Fin n =>
  Function.Injective ![b] ∧ τ b = b).card : ℂ)
noncomputable def cF2 : ℂ := ((univ.filter fun b : Fin n × Fin n =>
  Function.Injective ![b.1, b.2] ∧ (τ b.1 = b.1 ∧ τ b.2 = b.2)).card : ℂ)
noncomputable def cF3 : ℂ := ((univ.filter fun b : (Fin n × Fin n) × Fin n =>
  Function.Injective ![b.1.1, b.1.2, b.2] ∧ (τ b.1.1 = b.1.1 ∧ τ b.1.2 = b.1.2 ∧ τ b.2 = b.2)).card : ℂ)
noncomputable def cP1 : ℂ := ((univ.filter fun b : Fin n =>
  Function.Injective ![b, τ b] ∧ True).card : ℂ)
noncomputable def cC2 : ℂ := ((univ.filter fun b : Fin n =>
  Function.Injective ![b, τ b] ∧ τ (τ b) = b).card : ℂ)
noncomputable def cP2 : ℂ := ((univ.filter fun b : Fin n =>
  Function.Injective ![b, τ b, τ (τ b)] ∧ True).card : ℂ)
noncomputable def cC3 : ℂ := ((univ.filter fun b : Fin n =>
  Function.Injective ![b, τ b, τ (τ b)] ∧ τ (τ (τ b)) = b).card : ℂ)
noncomputable def cP3 : ℂ := ((univ.filter fun b : Fin n =>
  Function.Injective ![b, τ b, τ (τ b), τ (τ (τ b))] ∧ True).card : ℂ)
noncomputable def cPF : ℂ := ((univ.filter fun b : Fin n × Fin n =>
  Function.Injective ![b.1, τ b.1, b.2] ∧ τ b.2 = b.2).card : ℂ)
noncomputable def cPP : ℂ := ((univ.filter fun b : Fin n × Fin n =>
  Function.Injective ![b.1, τ b.1, b.2, τ b.2] ∧ True).card : ℂ)
noncomputable def cPFF : ℂ := ((univ.filter fun b : (Fin n × Fin n) × Fin n =>
  Function.Injective ![b.1.1, τ b.1.1, b.1.2, b.2] ∧ (τ b.1.2 = b.1.2 ∧ τ b.2 = b.2)).card : ℂ)
noncomputable def cCF : ℂ := ((univ.filter fun b : Fin n × Fin n =>
  Function.Injective ![b.1, τ b.1, b.2] ∧ (τ (τ b.1) = b.1 ∧ τ b.2 = b.2)).card : ℂ)
noncomputable def cP2F : ℂ := ((univ.filter fun b : Fin n × Fin n =>
  Function.Injective ![b.1, τ b.1, τ (τ b.1), b.2] ∧ τ b.2 = b.2).card : ℂ)
noncomputable def cPPF : ℂ := ((univ.filter fun b : (Fin n × Fin n) × Fin n =>
  Function.Injective ![b.1.1, τ b.1.1, b.1.2, τ b.1.2, b.2] ∧ τ b.2 = b.2).card : ℂ)
noncomputable def cCP : ℂ := ((univ.filter fun b : Fin n × Fin n =>
  Function.Injective ![b.1, τ b.1, b.2, τ b.2] ∧ τ (τ b.1) = b.1).card : ℂ)
noncomputable def cP2P : ℂ := ((univ.filter fun b : Fin n × Fin n =>
  Function.Injective ![b.1, τ b.1, τ (τ b.1), b.2, τ b.2] ∧ True).card : ℂ)

lemma sF1 (hn : 7 ≤ n) (p : Fin n) : ∑ x, D τ x p p = W n 1 * cF1 τ := by
  unfold D cF1
  refine pattern (by omega) ![p] (Function.injective_of_subsingleton _) _ (fun b => ![b])
    (fun x => x p) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i; rfl, h⟩
  · intro x b h hG; have h0 := congrFun h 0; simp at h0; subst h0; exact ⟨hG, rfl⟩

lemma sP1 (hn : 7 ≤ n) {p q : Fin n} (h : Function.Injective ![p, q]) :
    ∑ x, D τ x p q = W n 2 * cP1 τ := by
  unfold D cP1
  refine pattern (by omega) ![p, q] h _ (fun b => ![b, τ b]) (fun x => x p) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h], trivial⟩
  · intro x b h hG; have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1
    subst h0; simp [h1]

lemma sF2 (hn : 7 ≤ n) {p q : Fin n} (h : Function.Injective ![p, q]) :
    ∑ x, D τ x p p * D τ x q q = W n 2 * cF2 τ := by
  simp only [D2]; unfold cF2
  refine pattern (by omega) ![p, q] h _ (fun b : Fin n × Fin n => ![b.1, b.2])
    (fun x => (x p, x q)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp, h⟩
  · rintro x ⟨a, b⟩ h hG; have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1
    subst h0 h1; exact ⟨hG, rfl⟩

lemma sC2 (hn : 7 ≤ n) {p q : Fin n} (h : Function.Injective ![p, q]) :
    ∑ x, D τ x p q * D τ x q p = W n 2 * cC2 τ := by
  simp only [D2]; unfold cC2
  refine pattern (by omega) ![p, q] h _ (fun b => ![b, τ b]) (fun x => x p) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1], by simp [h.1, h.2]⟩
  · intro x b h hG; have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1
    subst h0; simp [h1, hG]

lemma sPF (hn : 7 ≤ n) {p q s : Fin n} (h : Function.Injective ![p, q, s]) :
    ∑ x, D τ x p q * D τ x s s = W n 3 * cPF τ := by
  simp only [D2]; unfold cPF
  refine pattern (by omega) ![p, q, s] h _ (fun b : Fin n × Fin n => ![b.1, τ b.1, b.2])
    (fun x => (x p, x s)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1], h.2⟩
  · rintro x ⟨a, b⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp at h0 h1 h2 hG
    subst h0 h2; simp [h1, hG]

lemma sP2 (hn : 7 ≤ n) {p q s : Fin n} (h : Function.Injective ![p, q, s]) :
    ∑ x, D τ x p q * D τ x q s = W n 3 * cP2 τ := by
  simp only [D2]; unfold cP2
  refine pattern (by omega) ![p, q, s] h _ (fun b : Fin n => ![b, τ b, τ (τ b)])
    (fun x => x p) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1, h.2], trivial⟩
  · rintro x b h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp at h0 h1 h2
    subst h0; simp [h1, h2]

lemma sPP (hn : 7 ≤ n) {p q s t : Fin n} (h : Function.Injective ![p, q, s, t]) :
    ∑ x, D τ x p q * D τ x s t = W n 4 * cPP τ := by
  simp only [D2]; unfold cPP
  refine pattern (by omega) ![p, q, s, t] h _ (fun b : Fin n × Fin n => ![b.1, τ b.1, b.2, τ b.2])
    (fun x => (x p, x s)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1, h.2], trivial⟩
  · rintro x ⟨a, b⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3
    subst h0 h2; simp [h1, h3]

lemma sF3 (hn : 7 ≤ n) {p q s : Fin n} (h : Function.Injective ![p, q, s]) :
    ∑ x, D τ x p p * D τ x q q * D τ x s s = W n 3 * cF3 τ := by
  simp only [D3]; unfold cF3
  refine pattern (by omega) ![p, q, s] h _ (fun b : (Fin n × Fin n) × Fin n => ![b.1.1, b.1.2, b.2])
    (fun x => ((x p, x q), x s)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp, h⟩
  · rintro x ⟨⟨a, b⟩, c⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp at h0 h1 h2
    subst h0 h1 h2; exact ⟨hG, rfl⟩

lemma sCF (hn : 7 ≤ n) {p q s : Fin n} (h : Function.Injective ![p, q, s]) :
    ∑ x, D τ x p q * D τ x q p * D τ x s s = W n 3 * cCF τ := by
  simp only [D3]; unfold cCF
  refine pattern (by omega) ![p, q, s] h _ (fun b : Fin n × Fin n => ![b.1, τ b.1, b.2])
    (fun x => (x p, x s)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1], by simp [h.1, h.2]⟩
  · rintro x ⟨a, b⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp at h0 h1 h2 hG
    subst h0 h2; simp [h1, hG]

lemma sC3 (hn : 7 ≤ n) {p q s : Fin n} (h : Function.Injective ![p, q, s]) :
    ∑ x, D τ x p q * D τ x q s * D τ x s p = W n 3 * cC3 τ := by
  simp only [D3]; unfold cC3
  refine pattern (by omega) ![p, q, s] h _ (fun b : Fin n => ![b, τ b, τ (τ b)])
    (fun x => x p) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1, h.2], by simp [h.1, h.2]⟩
  · rintro x b h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp at h0 h1 h2
    subst h0; simp [h1, h2, hG]

lemma sPFF (hn : 7 ≤ n) {p q s t : Fin n} (h : Function.Injective ![p, q, s, t]) :
    ∑ x, D τ x p q * D τ x s s * D τ x t t = W n 4 * cPFF τ := by
  simp only [D3]; unfold cPFF
  refine pattern (by omega) ![p, q, s, t] h _
    (fun b : (Fin n × Fin n) × Fin n => ![b.1.1, τ b.1.1, b.1.2, b.2])
    (fun x => ((x p, x s), x t)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1], h.2⟩
  · rintro x ⟨⟨a, b⟩, c⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3 hG
    subst h0 h2 h3; simp [h1, hG]

lemma sP2F (hn : 7 ≤ n) {p q s t : Fin n} (h : Function.Injective ![p, q, s, t]) :
    ∑ x, D τ x p q * D τ x q s * D τ x t t = W n 4 * cP2F τ := by
  simp only [D3]; unfold cP2F
  refine pattern (by omega) ![p, q, s, t] h _
    (fun b : Fin n × Fin n => ![b.1, τ b.1, τ (τ b.1), b.2])
    (fun x => (x p, x t)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1, h.2], h.2.2⟩
  · rintro x ⟨a, b⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3 hG
    subst h0 h3; simp [h1, h2, hG]

lemma sCP (hn : 7 ≤ n) {p q s t : Fin n} (h : Function.Injective ![p, q, s, t]) :
    ∑ x, D τ x p q * D τ x q p * D τ x s t = W n 4 * cCP τ := by
  simp only [D3]; unfold cCP
  refine pattern (by omega) ![p, q, s, t] h _
    (fun b : Fin n × Fin n => ![b.1, τ b.1, b.2, τ b.2])
    (fun x => (x p, x s)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1, h.2], by simp [h.1, h.2]⟩
  · rintro x ⟨a, b⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3 hG
    subst h0 h2; simp [h1, h3, hG]

lemma sP3 (hn : 7 ≤ n) {p q s t : Fin n} (h : Function.Injective ![p, q, s, t]) :
    ∑ x, D τ x p q * D τ x q s * D τ x s t = W n 4 * cP3 τ := by
  simp only [D3]; unfold cP3
  refine pattern (by omega) ![p, q, s, t] h _
    (fun b : Fin n => ![b, τ b, τ (τ b), τ (τ (τ b))])
    (fun x => x p) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1, h.2], trivial⟩
  · rintro x b h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3
    subst h0; simp [h1, h2, h3]

lemma sPPF (hn : 7 ≤ n) {p q s t u : Fin n} (h : Function.Injective ![p, q, s, t, u]) :
    ∑ x, D τ x p q * D τ x s t * D τ x u u = W n 5 * cPPF τ := by
  simp only [D3]; unfold cPPF
  refine pattern (by omega) ![p, q, s, t, u] h _
    (fun b : (Fin n × Fin n) × Fin n => ![b.1.1, τ b.1.1, b.1.2, τ b.1.2, b.2])
    (fun x => ((x p, x s), x u)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1, h.2], h.2.2⟩
  · rintro x ⟨⟨a, b⟩, c⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3; have h4 := congrFun h 4
    simp at h0 h1 h2 h3 h4 hG
    subst h0 h2 h4; simp [h1, h3, hG]

lemma sP2P (hn : 7 ≤ n) {p q s t u : Fin n} (h : Function.Injective ![p, q, s, t, u]) :
    ∑ x, D τ x p q * D τ x q s * D τ x t u = W n 5 * cP2P τ := by
  simp only [D3]; unfold cP2P
  refine pattern (by omega) ![p, q, s, t, u] h _
    (fun b : Fin n × Fin n => ![b.1, τ b.1, τ (τ b.1), b.2, τ b.2])
    (fun x => (x p, x t)) _ ?_ ?_
  · intro x h; exact ⟨by funext i; fin_cases i <;> simp [h.1, h.2], trivial⟩
  · rintro x ⟨a, b⟩ h hG
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3; have h4 := congrFun h 4
    simp at h0 h1 h2 h3 h4
    subst h0 h3; simp [h1, h2, h4]


lemma cyc_two {τ : Perm (Fin n)} (h : τ.IsCycle) {b : Fin n} (hb : τ b ≠ b) :
    τ (τ b) = b ↔ τ.support.card = 2 := by
  have h1 := h.pow_eq_one_iff' (n := 2) hb
  rw [← orderOf_dvd_iff_pow_eq_one, h.orderOf] at h1
  have h2 : (τ ^ 2) b = τ (τ b) := by simp [pow_two]
  rw [h2] at h1
  rw [← h1]
  constructor
  · intro hd; have := Nat.le_of_dvd (by norm_num) hd; have := h.two_le_card_support; omega
  · intro e; rw [e]

lemma cyc_three {τ : Perm (Fin n)} (h : τ.IsCycle) {b : Fin n} (hb : τ b ≠ b) :
    τ (τ (τ b)) = b ↔ τ.support.card = 3 := by
  have h1 := h.pow_eq_one_iff' (n := 3) hb
  rw [← orderOf_dvd_iff_pow_eq_one, h.orderOf] at h1
  have h2 : (τ ^ 3) b = τ (τ (τ b)) := by simp [pow_succ]
  rw [h2] at h1
  rw [← h1]
  constructor
  · intro hd; exact ((Nat.dvd_prime Nat.prime_three).1 hd).resolve_left
      (by have := h.two_le_card_support; omega)
  · intro e; rw [e]

lemma card_supp (τ : Perm (Fin n)) : (univ.filter fun b => τ b ≠ b).card = τ.support.card := by
  congr 1

lemma card_fixed (τ : Perm (Fin n)) : (univ.filter fun b => τ b = b).card = n - τ.support.card := by
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun b => τ b = b)
  have h2 := card_supp τ
  simp only [card_univ, Fintype.card_fin] at this
  simp only [Ne] at h2
  omega

variable {τ}

/-- values of the pattern counts on a `k`-cycle with `c ≥ 1` fixed points -/
lemma vF1 {c k : ℕ} (hk : τ.support.card = k) (hn : n = c + k) : cF1 τ = c := by
  unfold cF1
  have : (univ.filter fun b : Fin n => Function.Injective ![b] ∧ τ b = b)
      = univ.filter fun b => τ b = b := by
    ext b; simp [Function.injective_of_subsingleton]
  rw [this, card_fixed, hk]; congr 1; omega

lemma vP1 {k : ℕ} (hk : τ.support.card = k) : cP1 τ = k := by
  unfold cP1
  have : (univ.filter fun b : Fin n => Function.Injective ![b, τ b] ∧ True)
      = univ.filter fun b => τ b ≠ b := by
    ext b; simp [inj2, eq_comm]
  rw [this, card_supp, hk]

lemma vF2 {c k : ℕ} (hk : τ.support.card = k) (hn : n = c + k) (hc : 1 ≤ c) :
    cF2 τ = c * (c - 1) := by
  unfold cF2
  have e : (univ.filter fun b : Fin n × Fin n =>
      Function.Injective ![b.1, b.2] ∧ (τ b.1 = b.1 ∧ τ b.2 = b.2))
      = univ.filter fun b : Fin n × Fin n => τ b.1 = b.1 ∧ (b.1 ≠ b.2 ∧ τ b.2 = b.2) := by
    ext b; simp only [inj2, mem_filter, mem_univ, true_and]; tauto
  have hf := card_fixed τ
  rw [e, card_prod_const (fun a => τ a = a) (fun a b => a ≠ b ∧ τ b = b) (c - 1), hf, hk]
  · rw [show n - k = c by omega]; push_cast [Nat.cast_sub hc]; ring
  · intro a ha
    rw [show (univ.filter fun b => a ≠ b ∧ τ b = b) = (univ.filter fun b => τ b = b).erase a by
      ext b; simp [eq_comm]]
    rw [Finset.card_erase_of_mem (by simp [ha]), hf]; omega

lemma vF3 {c k : ℕ} (hk : τ.support.card = k) (hn : n = c + k) (hc : 1 ≤ c) :
    cF3 τ = c * (c - 1) * (c - 2) := by
  have h2 := vF2 hk hn hc
  unfold cF2 at h2
  unfold cF3
  have e : (univ.filter fun b : (Fin n × Fin n) × Fin n =>
      Function.Injective ![b.1.1, b.1.2, b.2] ∧ (τ b.1.1 = b.1.1 ∧ τ b.1.2 = b.1.2 ∧ τ b.2 = b.2))
      = univ.filter fun b : (Fin n × Fin n) × Fin n =>
        (Function.Injective ![b.1.1, b.1.2] ∧ (τ b.1.1 = b.1.1 ∧ τ b.1.2 = b.1.2)) ∧
        ((b.1.1 ≠ b.2 ∧ b.1.2 ≠ b.2) ∧ τ b.2 = b.2) := by
    ext b; simp only [inj3, inj2, mem_filter, mem_univ, true_and]; tauto
  have hf := card_fixed τ
  rw [e, card_prod_const (fun a : Fin n × Fin n => Function.Injective ![a.1, a.2] ∧
    (τ a.1 = a.1 ∧ τ a.2 = a.2)) (fun a b => (a.1 ≠ b ∧ a.2 ≠ b) ∧ τ b = b) (c - 2)]
  · rw [Nat.cast_mul, h2]
    rcases Nat.lt_or_ge c 2 with h | h
    · have : c = 1 := by omega
      subst this; simp
    · push_cast [Nat.cast_sub h]; ring
  · rintro ⟨a, a'⟩ ⟨h1, h3, h4⟩
    simp only [inj2] at h1 h3 h4 ⊢
    rw [show (univ.filter fun b => (a ≠ b ∧ a' ≠ b) ∧ τ b = b)
      = ((univ.filter fun b => τ b = b).erase a).erase a' by
      ext b; simp only [mem_filter, mem_univ, true_and, mem_erase]; grind]
    rw [Finset.card_erase_of_mem (by simp [h4, h1.symm]), Finset.card_erase_of_mem (by simp [h3]), hf]
    omega

lemma vC2 (h : τ.IsCycle) {k : ℕ} (hk : τ.support.card = k) : cC2 τ = if k = 2 then 2 else 0 := by
  unfold cC2
  have : (univ.filter fun b : Fin n => Function.Injective ![b, τ b] ∧ τ (τ b) = b)
      = univ.filter fun b => τ b ≠ b ∧ k = 2 := by
    ext b; simp only [inj2, mem_filter, mem_univ, true_and]
    by_cases hb : τ b = b
    · simp [hb]
    · rw [cyc_two h hb, hk]; simp [hb, Ne.symm hb]
  rw [this]
  split_ifs with h2
  · simp only [h2, and_true]; rw [card_supp, hk, h2]; norm_num
  · simp [h2]

lemma vP2 (h : τ.IsCycle) {k : ℕ} (hk : τ.support.card = k) : cP2 τ = if k = 2 then 0 else (k:ℂ) := by
  unfold cP2
  have : (univ.filter fun b : Fin n => Function.Injective ![b, τ b, τ (τ b)] ∧ True)
      = univ.filter fun b => τ b ≠ b ∧ k ≠ 2 := by
    ext b; simp only [inj3, mem_filter, mem_univ, true_and]
    by_cases hb : τ b = b
    · simp [hb]
    · have := cyc_two h hb
      rw [hk] at this
      have h3 : τ b ≠ τ (τ b) := fun e => hb (τ.injective e).symm
      grind
  rw [this]
  split_ifs with h2
  · simp [h2]
  · simp only [Ne, h2, not_false_eq_true, and_true]; rw [← hk, ← card_supp τ]

lemma vC3 (h : τ.IsCycle) {k : ℕ} (hk : τ.support.card = k) : cC3 τ = if k = 3 then 3 else 0 := by
  unfold cC3
  have : (univ.filter fun b : Fin n => Function.Injective ![b, τ b, τ (τ b)] ∧ τ (τ (τ b)) = b)
      = univ.filter fun b => τ b ≠ b ∧ k = 3 := by
    ext b; simp only [inj3, mem_filter, mem_univ, true_and]
    by_cases hb : τ b = b
    · simp [hb]
    · have h2 := cyc_two h hb
      have h3 := cyc_three h hb
      rw [hk] at h2 h3
      have h4 : τ b ≠ τ (τ b) := fun e => hb (τ.injective e).symm
      grind
  rw [this]
  split_ifs with h2
  · simp only [h2, and_true]; rw [card_supp, hk, h2]; norm_num
  · simp [h2]

lemma vP3 (h : τ.IsCycle) {k : ℕ} (hk : τ.support.card = k) :
    cP3 τ = if k = 2 ∨ k = 3 then 0 else (k:ℂ) := by
  unfold cP3
  have : (univ.filter fun b : Fin n =>
      Function.Injective ![b, τ b, τ (τ b), τ (τ (τ b))] ∧ True)
      = univ.filter fun b => τ b ≠ b ∧ ¬ (k = 2 ∨ k = 3) := by
    ext b; simp only [inj4, mem_filter, mem_univ, true_and]
    by_cases hb : τ b = b
    · simp [hb]
    · have h2 := cyc_two h hb
      have h3 := cyc_three h hb
      rw [hk] at h2 h3
      have h4 : τ b ≠ τ (τ b) := fun e => hb (τ.injective e).symm
      have h5 : τ (τ b) ≠ τ (τ (τ b)) := fun e => h4 (τ.injective e)
      have h6 : τ b = τ (τ (τ b)) ↔ b = τ (τ b) := τ.injective.eq_iff
      grind
  rw [this]
  split_ifs with h2
  · simp [h2]
  · simp only [h2, not_false_eq_true, and_true]; rw [← hk, ← card_supp τ]

lemma vPF {c k : ℕ} (hk : τ.support.card = k) (hn : n = c + k) : cPF τ = k * c := by
  unfold cPF
  have e : (univ.filter fun b : Fin n × Fin n =>
      Function.Injective ![b.1, τ b.1, b.2] ∧ τ b.2 = b.2)
      = univ.filter fun b : Fin n × Fin n => τ b.1 ≠ b.1 ∧ τ b.2 = b.2 := by
    ext ⟨a, b⟩; simp only [inj3, mem_filter, mem_univ, true_and]
    have : τ a = τ b ↔ a = b := τ.injective.eq_iff
    grind
  rw [e, card_prod_const (fun a => τ a ≠ a) (fun _ b => τ b = b) c, card_supp, hk]
  · push_cast; ring
  · intro a _; rw [card_fixed, hk]; omega

lemma vPFF {c k : ℕ} (hk : τ.support.card = k) (hn : n = c + k) (hc : 1 ≤ c) :
    cPFF τ = k * c * (c - 1) := by
  have h1 := vPF hk hn
  unfold cPF at h1
  unfold cPFF
  have e : (univ.filter fun b : (Fin n × Fin n) × Fin n =>
      Function.Injective ![b.1.1, τ b.1.1, b.1.2, b.2] ∧ (τ b.1.2 = b.1.2 ∧ τ b.2 = b.2))
      = univ.filter fun b : (Fin n × Fin n) × Fin n =>
        (Function.Injective ![b.1.1, τ b.1.1, b.1.2] ∧ τ b.1.2 = b.1.2) ∧
        (b.1.2 ≠ b.2 ∧ τ b.2 = b.2) := by
    ext ⟨⟨a, b⟩, d⟩; simp only [inj4, inj3, mem_filter, mem_univ, true_and]
    have : τ a = τ d ↔ a = d := τ.injective.eq_iff
    grind
  rw [e, card_prod_const (fun a : Fin n × Fin n => Function.Injective ![a.1, τ a.1, a.2] ∧
    τ a.2 = a.2) (fun a b => a.2 ≠ b ∧ τ b = b) (c - 1), Nat.cast_mul, h1]
  · push_cast [Nat.cast_sub hc]; ring
  · rintro ⟨a, a'⟩ ⟨_, h4⟩
    simp only at h4 ⊢
    rw [show (univ.filter fun b => a' ≠ b ∧ τ b = b) = (univ.filter fun b => τ b = b).erase a' by
      ext b; simp [eq_comm]]
    rw [Finset.card_erase_of_mem (by simp [h4]), card_fixed]; omega

lemma vPP (h : τ.IsCycle) {k : ℕ} (hk : τ.support.card = k) :
    cPP τ = if k = 2 then 0 else (k:ℂ) * (k - 3) := by
  unfold cPP
  have e : (univ.filter fun b : Fin n × Fin n =>
      Function.Injective ![b.1, τ b.1, b.2, τ b.2] ∧ True)
      = univ.filter fun b : Fin n × Fin n => τ b.1 ≠ b.1 ∧
        (τ b.2 ≠ b.2 ∧ b.2 ≠ b.1 ∧ b.2 ≠ τ b.1 ∧ b.2 ≠ τ.symm b.1) := by
    ext ⟨a, b⟩; simp only [inj4, mem_filter, mem_univ, true_and]
    have h1 : τ a = τ b ↔ a = b := τ.injective.eq_iff
    have h2 : b = τ.symm a ↔ τ b = a := τ.eq_symm_apply
    grind
  rw [e, card_prod_const (fun a => τ a ≠ a) (fun a b => τ b ≠ b ∧ b ≠ a ∧ b ≠ τ a ∧ b ≠ τ.symm a)
    (k - 3), card_supp, hk]
  · have := h.two_le_card_support
    rw [hk] at this
    split_ifs with h2
    · subst h2; simp
    · push_cast [Nat.cast_sub (show 3 ≤ k by omega)]; ring
  · intro a ha
    have hb : τ.symm a ≠ a := fun e => ha (by rw [Equiv.symm_apply_eq] at e; exact e.symm)
    have h2 := cyc_two h ha
    have h7 : τ a = τ.symm a ↔ τ (τ a) = a := τ.eq_symm_apply
    have e1 : (univ.filter fun b => τ b ≠ b ∧ b ≠ a ∧ b ≠ τ a ∧ b ≠ τ.symm a)
      = (((univ.filter fun b => τ b ≠ b).erase a).erase (τ a)).erase (τ.symm a) := by
      ext b; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
    rw [e1]
    have m1 : a ∈ (univ.filter fun b => τ b ≠ b) := by simp [ha]
    have m2 : τ a ∈ (univ.filter fun b => τ b ≠ b).erase a := by simp [ha]
    rw [hk] at h2
    by_cases k2 : k = 2
    · have : τ.symm a = τ a := (h7.2 (h2.2 k2)).symm
      rw [this, Finset.erase_eq_of_notMem (Finset.notMem_erase _ _),
        Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, card_supp, hk]; omega
    · have h8 : τ.symm a ≠ τ a := fun e => k2 (h2.1 (h7.1 e.symm))
      have m3 : τ.symm a ∈ ((univ.filter fun b => τ b ≠ b).erase a).erase (τ a) := by
        simp [hb, h8, hb.symm]
      rw [Finset.card_erase_of_mem m3,
        Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, card_supp, hk]; omega

lemma vPPF (h : τ.IsCycle) {c k : ℕ} (hk : τ.support.card = k) (hn : n = c + k) :
    cPPF τ = (if k = 2 then 0 else (k:ℂ) * (k - 3)) * c := by
  have h1 := vPP h hk
  unfold cPP at h1
  unfold cPPF
  have e : (univ.filter fun b : (Fin n × Fin n) × Fin n =>
      Function.Injective ![b.1.1, τ b.1.1, b.1.2, τ b.1.2, b.2] ∧ τ b.2 = b.2)
      = univ.filter fun b : (Fin n × Fin n) × Fin n =>
        (Function.Injective ![b.1.1, τ b.1.1, b.1.2, τ b.1.2] ∧ True) ∧ τ b.2 = b.2 := by
    ext ⟨⟨a, b⟩, d⟩; simp only [inj5, inj4, mem_filter, mem_univ, true_and]
    have h1 : τ a = τ d ↔ a = d := τ.injective.eq_iff
    have h2 : τ b = τ d ↔ b = d := τ.injective.eq_iff
    grind
  rw [e, card_prod_const (fun a : Fin n × Fin n => Function.Injective ![a.1, τ a.1, a.2, τ a.2] ∧
    True) (fun _ b => τ b = b) c, Nat.cast_mul, h1]
  intro a _; rw [card_fixed, hk]; omega

lemma vP2P (h : τ.IsCycle) {k : ℕ} (hk : τ.support.card = k) :
    cP2P τ = if k = 2 ∨ k = 3 then 0 else (k:ℂ) * (k - 4) := by
  unfold cP2P
  have e : (univ.filter fun b : Fin n × Fin n =>
      Function.Injective ![b.1, τ b.1, τ (τ b.1), b.2, τ b.2] ∧ True)
      = univ.filter fun b : Fin n × Fin n => (τ b.1 ≠ b.1 ∧ ¬ (k = 2 ∨ k = 3)) ∧
        (τ b.2 ≠ b.2 ∧ b.2 ≠ b.1 ∧ b.2 ≠ τ b.1 ∧ b.2 ≠ τ (τ b.1) ∧ b.2 ≠ τ.symm b.1) := by
    ext ⟨a, b⟩; simp only [inj5, mem_filter, mem_univ, true_and]
    by_cases ha : τ a = a
    · simp [ha]
    have h1 : τ a = τ b ↔ a = b := τ.injective.eq_iff
    have h1' : τ (τ a) = τ b ↔ τ a = b := τ.injective.eq_iff
    have h2 : b = τ.symm a ↔ τ b = a := τ.eq_symm_apply
    have h3 := cyc_two h ha
    have h4 := cyc_three h ha
    have h5 : τ a = τ (τ a) ↔ a = τ a := τ.injective.eq_iff
    have h6 : k = 3 → τ (τ (τ a)) = a := fun e => h4.2 (hk.trans e)
    have h7 : k = 2 → τ (τ a) = a := fun e => h3.2 (hk.trans e)
    rw [hk] at h3 h4
    constructor
    · rintro ⟨⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, a10⟩, _⟩
      refine ⟨⟨ha, ?_⟩, Ne.symm a10, Ne.symm a3, Ne.symm a6, Ne.symm a8, fun e => a4 (h2.1 e).symm⟩
      rintro (e | e)
      · exact a2 (h7 e).symm
      · -- `k = 3`: the support has only three points
        have hs : ({a, τ a, τ (τ a), b} : Finset (Fin n)) ⊆ τ.support := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rw [Perm.mem_support]
          rcases hz with e | e | e | e <;> rw [e]
          · exact ha
          · exact Ne.symm a5
          · exact fun e' => a5 (τ.injective e').symm
          · exact Ne.symm a10
        have := Finset.card_le_card hs
        rw [hk, e, Finset.card_insert_of_notMem (by simp [a1, a2, a3]),
          Finset.card_insert_of_notMem (by simp [a5, a6]),
          Finset.card_insert_of_notMem (by simp [a8]), Finset.card_singleton] at this
        omega
    · rintro ⟨⟨_, b1⟩, b2, b3, b4, b5, b6⟩
      grind
  rw [e, card_prod_const (fun a => τ a ≠ a ∧ ¬ (k = 2 ∨ k = 3))
    (fun a b => τ b ≠ b ∧ b ≠ a ∧ b ≠ τ a ∧ b ≠ τ (τ a) ∧ b ≠ τ.symm a) (k - 4)]
  · split_ifs with h2
    · simp [h2]
    · simp only [h2, not_false_eq_true, and_true]
      have := h.two_le_card_support
      rw [hk] at this
      rw [card_supp, hk]
      push_cast [Nat.cast_sub (show 4 ≤ k by omega)]; ring
  · rintro a ⟨ha, hk'⟩
    have h2 := cyc_two h ha
    have h3 := cyc_three h ha
    rw [hk] at h2 h3
    have h7 : τ a = τ.symm a ↔ τ (τ a) = a := τ.eq_symm_apply
    have h8 : τ (τ a) = τ.symm a ↔ τ (τ (τ a)) = a := τ.eq_symm_apply
    have hb : τ.symm a ≠ a := fun e => ha (by rw [Equiv.symm_apply_eq] at e; exact e.symm)
    have e1 : (univ.filter fun b => τ b ≠ b ∧ b ≠ a ∧ b ≠ τ a ∧ b ≠ τ (τ a) ∧ b ≠ τ.symm a)
      = ((((univ.filter fun b => τ b ≠ b).erase a).erase (τ a)).erase (τ (τ a))).erase (τ.symm a) := by
      ext b; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
    have k2 : τ (τ a) ≠ a := fun e => hk' (Or.inl (h2.1 e))
    have k3 : τ (τ (τ a)) ≠ a := fun e => hk' (Or.inr (h3.1 e))
    have m1 : a ∈ (univ.filter fun b => τ b ≠ b) := by simp [ha]
    have m2 : τ a ∈ (univ.filter fun b => τ b ≠ b).erase a := by simp [ha]
    have m3 : τ (τ a) ∈ ((univ.filter fun b => τ b ≠ b).erase a).erase (τ a) := by simp [ha, k2]
    have m4 : τ.symm a ∈ (((univ.filter fun b => τ b ≠ b).erase a).erase (τ a)).erase (τ (τ a)) := by
      simp only [mem_filter, mem_univ, true_and, mem_erase, Equiv.apply_symm_apply]
      exact ⟨fun e => k3 (h8.1 e.symm), fun e => k2 (h7.1 e.symm), hb, hb.symm⟩
    rw [e1, Finset.card_erase_of_mem m4, Finset.card_erase_of_mem m3,
        Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, card_supp, hk]; omega

end Count
end Swarm
