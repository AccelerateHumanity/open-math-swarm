import Mathlib

namespace Swarm

open Matrix Equiv

universe u

/-- Conjecture 2 of Nikseresht, Namazi and Beygi Khormaei, "Linear Complementary Equi-Dual
Codes" (arXiv:2408.05509). Every field `F` satisfies condition `Π_k` for every positive
integer `k`: for every symmetric `k × k` matrix `M` over `F`, if `P M` has `-1` as an eigenvalue
for every permutation matrix `P`, then the sum of all entries of `M` is `-k`. More generally,
the same holds for every (not necessarily symmetric) `k × k` matrix `M`.
(The statement below is for all `k : ℕ`; the case `k = 0` is trivially true.) -/
def Statement : Prop :=
  (∀ (F : Type u) [Field F] (k : ℕ) (M : Matrix (Fin k) (Fin k) F), M.IsSymm →
    (∀ P : Equiv.Perm (Fin k),
      Module.End.HasEigenvalue (Matrix.toLin' (P.permMatrix F * M)) (-1)) →
    ∑ i, ∑ j, M i j = -(k : F)) ∧
  (∀ (F : Type u) [Field F] (k : ℕ) (M : Matrix (Fin k) (Fin k) F),
    (∀ P : Equiv.Perm (Fin k),
      Module.End.HasEigenvalue (Matrix.toLin' (P.permMatrix F * M)) (-1)) →
    ∑ i, ∑ j, M i j = -(k : F))

variable {F : Type u} [Field F]

/-- Kernel form of the hypothesis: for every permutation `τ`, the linear map
`z ↦ N z + z ∘ τ` (i.e. the matrix `N + permMatrix τ`) has a nonzero kernel vector. -/
def Hyp {ι : Type} [Fintype ι] (N : Matrix ι ι F) : Prop :=
  ∀ τ : Perm ι, ∃ z : ι → F, z ≠ 0 ∧ N *ᵥ z + z ∘ τ = 0

/-- The kernel of `z ↦ N z + z ∘ τ` is spanned by the nonzero vector `x`. -/
def OD {ι : Type} [Fintype ι] (N : Matrix ι ι F) (τ : Perm ι) (x : ι → F) : Prop :=
  x ≠ 0 ∧ N *ᵥ x + x ∘ τ = 0 ∧ ∀ z : ι → F, N *ᵥ z + z ∘ τ = 0 → ∃ t : F, z = t • x

lemma dot_ker {ι : Type} [Fintype ι] (N : Matrix ι ι F) (τ : Perm ι) (y z : ι → F) :
    y ⬝ᵥ (N *ᵥ z + z ∘ τ) = (y ᵥ* N + y ∘ τ.symm) ⬝ᵥ z := by
  rw [dotProduct_add, dotProduct_mulVec, add_dotProduct]
  congr 1
  simp only [dotProduct, Function.comp]
  rw [← Equiv.sum_comp τ (fun s => y (τ.symm s) * z s)]
  simp

lemma leftker {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (τ : Perm ι)
    (x : ι → F) (hx0 : x ≠ 0) (hx : N *ᵥ x + x ∘ τ = 0) :
    ∃ y : ι → F, y ≠ 0 ∧ y ᵥ* N + y ∘ τ.symm = 0 := by
  have h1 : (N + τ.permMatrix F) *ᵥ x = 0 := by
    rw [add_mulVec, permMatrix_mulVec]; exact hx
  have hdet : (N + τ.permMatrix F).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨x, hx0, h1⟩
  obtain ⟨y, hy0, hy⟩ := exists_vecMul_eq_zero_iff.mpr hdet
  refine ⟨y, hy0, ?_⟩
  rw [vecMul_add, vecMul_permMatrix] at hy
  exact hy

lemma core {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (hH : Hyp N)
    (τ : Perm ι) (x : ι → F) (hOD : OD N τ x) (y : ι → F) (hy : y ᵥ* N + y ∘ τ.symm = 0)
    (i j : ι) : (x i - x j) * (y (τ.symm i) - y (τ.symm j)) = 0 := by
  obtain ⟨_, _, hspan⟩ := hOD
  by_cases hij : i = j
  · simp [hij]
  obtain ⟨z, hz0, hz⟩ := hH (swap i j * τ)
  have h1 : y ⬝ᵥ (N *ᵥ z + z ∘ τ) = 0 := by rw [dot_ker, hy, zero_dotProduct]
  have h2 : N *ᵥ z + z ∘ τ = fun r => z (τ r) - z (swap i j (τ r)) := by
    ext r
    have := congrFun hz r
    simp only [Pi.add_apply, Function.comp, Perm.mul_apply, Pi.zero_apply] at this ⊢
    linear_combination this
  rw [h2] at h1
  have h3 : (z i - z j) * (y (τ.symm i) - y (τ.symm j)) = 0 := by
    have e : y ⬝ᵥ (fun r => z (τ r) - z (swap i j (τ r)))
        = ∑ s, y (τ.symm s) * (z s - z (swap i j s)) := by
      simp only [dotProduct]
      rw [← Equiv.sum_comp τ (fun s => y (τ.symm s) * (z s - z (swap i j s)))]
      simp
    rw [e, Fintype.sum_eq_add i j hij] at h1
    · simp only [swap_apply_left, swap_apply_right] at h1
      linear_combination h1
    · intro s hs
      rw [swap_apply_of_ne_of_ne hs.1 hs.2, sub_self, mul_zero]
  rcases mul_eq_zero.mp h3 with h | h
  · -- z i = z j, so z is also in the kernel for τ
    have hzij : z i = z j := sub_eq_zero.mp h
    have hk : N *ᵥ z + z ∘ τ = 0 := by
      rw [h2]; ext r
      simp only [Pi.zero_apply]
      by_cases hr1 : τ r = i
      · rw [hr1, swap_apply_left, hzij, sub_self]
      by_cases hr2 : τ r = j
      · rw [hr2, swap_apply_right, hzij, sub_self]
      rw [swap_apply_of_ne_of_ne hr1 hr2, sub_self]
    obtain ⟨t, ht⟩ := hspan z hk
    have ht0 : t ≠ 0 := by
      rintro rfl; apply hz0; rw [ht, zero_smul]
    have : t * (x i - x j) = 0 := by
      have := hzij; rw [ht] at this; simp only [Pi.smul_apply, smul_eq_mul] at this
      linear_combination this
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' ht0
    · rw [h', zero_mul]
  · rw [h, mul_zero]

lemma const_or {ι : Type} (f g : ι → F) (h : ∀ i j, (f i - f j) * (g i - g j) = 0) :
    (∀ i j, f i = f j) ∨ (∀ i j, g i = g j) := by
  by_contra hc
  push_neg at hc
  obtain ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩ := hc
  have hg : ∀ i j, f i ≠ f j → g i = g j := by
    intro i j hne
    rcases mul_eq_zero.mp (h i j) with h' | h'
    · exact absurd (sub_eq_zero.mp h') hne
    · exact sub_eq_zero.mp h'
  have gab := hg a b hab
  have key : ∀ l, g l = g a := by
    intro l
    by_cases hl : f l = f a
    · have : f l ≠ f b := by rw [hl]; exact hab
      rw [hg l b this, gab]
    · exact hg l a hl
  exact hcd (by rw [key c, key d])

lemma degen {ι : Type} [Fintype ι] (N : Matrix ι ι F) (hH : Hyp N)
    (hno : ∀ τ x, ¬ OD N τ x) (τ : Perm ι) (c : ι) :
    ∃ z : ι → F, z ≠ 0 ∧ N *ᵥ z + z ∘ τ = 0 ∧ z c = 0 := by
  obtain ⟨x, hx0, hx⟩ := hH τ
  by_cases hxc : x c = 0
  · exact ⟨x, hx0, hx, hxc⟩
  have hn := hno τ x
  simp only [OD, not_and, not_forall, not_exists] at hn
  obtain ⟨z, hz, hzt⟩ := hn hx0 hx
  refine ⟨z - (z c / x c) • x, ?_, ?_, ?_⟩
  · intro h; exact hzt (z c / x c) (sub_eq_zero.mp h)
  · ext r
    have h1 := congrFun hz r
    have h2 := congrFun hx r
    simp only [Pi.add_apply, Pi.zero_apply, Function.comp, mulVec_sub, mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 - (z c / x c) * h2
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

lemma restrict {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (i0 : ι)
    (z : ι → F) (hz : z i0 = 0) (a : {i // i ≠ i0}) :
    (N *ᵥ z) a = ((N.submatrix Subtype.val Subtype.val) *ᵥ (fun b : {i // i ≠ i0} => z b)) a := by
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i0, hz, mul_zero, zero_add]

lemma restrict_ne {ι : Type} (i0 : ι) (z : ι → F) (hz0 : z ≠ 0) (hz : z i0 = 0) :
    (fun b : {i // i ≠ i0} => z b) ≠ 0 := by
  intro h; apply hz0; ext l
  by_cases hl : l = i0
  · rw [hl, hz]; rfl
  · have := congrFun h ⟨l, hl⟩; simpa using this

theorem exists_OD : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ N : Matrix ι ι F, Hyp N → ∃ τ x, OD N τ x := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ hc N hH
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc
    obtain ⟨z, hz0, _⟩ := hH 1
    exact absurd (Subsingleton.elim z 0) hz0
  | succ n ih =>
    intro ι _ _ hc N hH
    by_contra hno
    push_neg at hno
    obtain i0 : ι := Classical.choice (Fintype.card_pos_iff.mp (by omega))
    have hD := degen N hH hno
    let ι' := {i // i ≠ i0}
    have hc' : Fintype.card ι' = n := by
      have := Fintype.card_congr (Equiv.optionSubtypeNe i0)
      rw [Fintype.card_option] at this
      have h2 : Fintype.card ι' = Fintype.card {b // b ≠ i0} := Fintype.card_congr (Equiv.refl _)
      omega
    let N' : Matrix ι' ι' F := N.submatrix Subtype.val Subtype.val
    have hH' : Hyp N' := by
      intro τ'
      obtain ⟨z, hz0, hz, hzi0⟩ := hD (Perm.ofSubtype τ') i0
      refine ⟨fun b => z b, restrict_ne i0 z hz0 hzi0, ?_⟩
      ext a
      have := congrFun hz a
      simp only [Pi.add_apply, Pi.zero_apply, Function.comp] at this ⊢
      rw [restrict N i0 z hzi0 a, Perm.ofSubtype_apply_coe] at this
      exact this
    obtain ⟨τ', x', hOD⟩ := ih ι' hc' N' hH'
    obtain ⟨y', hy0, hy⟩ := leftker N' τ' x' hOD.1 hOD.2.1
    have hcst := const_or x' (y' ∘ τ'.symm) (fun i j => core N' hH' τ' x' hOD y' hy i j)
    -- the partial condition
    have hpart : ∀ a : ι', ∃ z' : ι' → F, z' ≠ 0 ∧ y' a * z' (τ' a) = 0 ∧
        (z' (τ' a) = 0 → N' *ᵥ z' + z' ∘ τ' = 0) := by
      intro a
      obtain ⟨z, hz0, hz, hzi0⟩ := hD (swap i0 (τ' a : ι) * Perm.ofSubtype τ') i0
      set z' : ι' → F := fun b => z b with hz'
      have hw : ∀ a2 : ι', (N' *ᵥ z' + z' ∘ τ') a2 = if a2 = a then z' (τ' a) else 0 := by
        intro a2
        have := congrFun hz a2
        simp only [Pi.add_apply, Pi.zero_apply, Function.comp, Perm.mul_apply] at this ⊢
        rw [restrict N i0 z hzi0 a2, Perm.ofSubtype_apply_coe] at this
        by_cases h2 : a2 = a
        · subst h2
          rw [swap_apply_right, hzi0, add_zero] at this
          rw [if_pos rfl, this, zero_add]
        · have hne1 : (τ' a2 : ι) ≠ i0 := (τ' a2).2
          have hne2 : (τ' a2 : ι) ≠ (τ' a : ι) := by
            intro h; apply h2; exact τ'.injective (Subtype.ext h)
          rw [swap_apply_of_ne_of_ne hne1 hne2] at this
          rw [if_neg h2]; exact this
      refine ⟨z', restrict_ne i0 z hz0 hzi0, ?_, ?_⟩
      · have h1 : y' ⬝ᵥ (N' *ᵥ z' + z' ∘ τ') = 0 := by rw [dot_ker, hy, zero_dotProduct]
        have h2 : y' ⬝ᵥ (N' *ᵥ z' + z' ∘ τ') = y' a * z' (τ' a) := by
          simp only [dotProduct]
          rw [Fintype.sum_eq_single a]
          · rw [hw a, if_pos rfl]
          · intro a2 ha2; rw [hw a2, if_neg ha2, mul_zero]
        rw [← h2, h1]
      · intro h0; ext a2; rw [hw a2]; split_ifs <;> simp [h0]
    obtain ⟨hx0, _, hspan⟩ := hOD
    rcases hcst with hx | hyc
    · -- x' constant and nonzero: every coordinate nonzero
      have hxnz : ∀ b, x' b ≠ 0 := by
        intro b hb; apply hx0; ext l; rw [hx l b, hb]; rfl
      apply hy0; ext a
      obtain ⟨z', hz0, h1, h2⟩ := hpart a
      have : z' (τ' a) ≠ 0 := by
        intro h0
        obtain ⟨t, ht⟩ := hspan z' (h2 h0)
        have : t * x' (τ' a) = 0 := by
          have := h0; rw [ht] at this; simpa using this
        rcases mul_eq_zero.mp this with h' | h'
        · apply hz0; rw [ht, h', zero_smul]
        · exact hxnz _ h'
      rcases mul_eq_zero.mp h1 with h' | h'
      · exact h'
      · exact absurd h' this
    · have hynz : ∀ a, y' a ≠ 0 := by
        intro a ha; apply hy0; ext l
        have := hyc (τ' l) (τ' a)
        simp only [Function.comp, Equiv.symm_apply_apply] at this
        rw [this, ha]; rfl
      apply hx0; ext b
      obtain ⟨z', hz0, h1, h2⟩ := hpart (τ'.symm b)
      simp only [Equiv.apply_symm_apply] at h1 h2
      have h0 : z' b = 0 := by
        rcases mul_eq_zero.mp h1 with h' | h'
        · exact absurd h' (hynz _)
        · exact h'
      obtain ⟨t, ht⟩ := hspan z' (h2 h0)
      have : t * x' b = 0 := by
        have := h0; rw [ht] at this; simpa using this
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (by rw [ht, h', zero_smul]) hz0
      · exact h'

theorem sum_eq {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι F) (hH : Hyp N) :
    ∑ i, ∑ j, N i j = -(Fintype.card ι : F) := by
  obtain ⟨τ, x, hOD⟩ := exists_OD _ ι rfl N hH
  obtain ⟨y, hy0, hy⟩ := leftker N τ x hOD.1 hOD.2.1
  have hcst := const_or x (y ∘ τ.symm) (fun i j => core N hH τ x hOD y hy i j)
  obtain ⟨hx0, hx, _⟩ := hOD
  rcases hcst with hxc | hyc
  · have hrow : ∀ i, ∑ j, N i j = -1 := by
      intro i
      have hxi : x i ≠ 0 := by
        intro hb; apply hx0; ext l; rw [hxc l i, hb]; rfl
      have := congrFun hx i
      simp only [Pi.add_apply, Pi.zero_apply, Function.comp, mulVec, dotProduct] at this
      have e : ∑ j, N i j * x j = (∑ j, N i j) * x i := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun j _ => by rw [hxc j i])
      rw [e, hxc (τ i) i] at this
      have : (∑ j, N i j + 1) * x i = 0 := by linear_combination this
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exact absurd h hxi
    simp [hrow]
  · have hyc' : ∀ a b, y a = y b := by
      intro a b
      have := hyc (τ a) (τ b)
      simpa using this
    have hcol : ∀ j, ∑ i, N i j = -1 := by
      intro j
      have hyj : y j ≠ 0 := by
        intro hb; apply hy0; ext l; rw [hyc' l j, hb]; rfl
      have := congrFun hy j
      simp only [Pi.add_apply, Pi.zero_apply, Function.comp, vecMul, dotProduct] at this
      have e : ∑ i, y i * N i j = (∑ i, N i j) * y j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by rw [hyc' i j, mul_comm])
      rw [e, hyc' (τ.symm j) j] at this
      have : (∑ i, N i j + 1) * y j = 0 := by linear_combination this
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exact absurd h hyj
    have hcomm : ∑ i, ∑ j, N i j = ∑ j, ∑ i, N i j := Finset.sum_comm
    rw [hcomm]
    simp [hcol]

theorem hyp_of_eig (k : ℕ) (M : Matrix (Fin k) (Fin k) F)
    (h : ∀ P : Equiv.Perm (Fin k),
      Module.End.HasEigenvalue (Matrix.toLin' (P.permMatrix F * M)) (-1)) : Hyp M := by
  intro τ
  obtain ⟨v, hv⟩ := (h τ.symm).exists_hasEigenvector
  refine ⟨v, hv.2, ?_⟩
  have hv' := hv.apply_eq_smul
  rw [toLin'_apply, ← mulVec_mulVec, permMatrix_mulVec] at hv'
  ext r
  have := congrFun hv' (τ r)
  simp only [Function.comp, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Pi.add_apply, Pi.zero_apply, Function.comp]
  rw [this]; ring

theorem solution : Statement.{u} := by
  refine ⟨fun F _ k M _ h => ?_, fun F _ k M h => ?_⟩
  · have := sum_eq M (hyp_of_eig k M h); simpa using this
  · have := sum_eq M (hyp_of_eig k M h); simpa using this

end Swarm
