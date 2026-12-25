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
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and]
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

end Count
end Swarm
