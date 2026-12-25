/-! ### The generic rigidity matroid, in terms of equilibrium stresses -/

section Generic

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Fintype V] {κ : Type} [DecidableEq κ] [Fintype κ]

/-- `c` is an equilibrium stress of the points `p` (homogeneous coordinates, indexed by `κ`),
supported on `F` (and on loops). -/
def IsStress (p : V → κ → ℚ) (F : Set (Sym2 V)) (c : Sym2 V → ℚ) : Prop :=
  (∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag) ∧ ∀ x k, ∑ y, c s(x, y) * p y k = 0

/-- `F` is stress-free (independent) at `p`. -/
def PI (p : V → κ → ℚ) (F : Set (Sym2 V)) : Prop := ∀ c, IsStress p F c → c = 0

lemma PI.mono {p : V → κ → ℚ} {F G : Set (Sym2 V)} (h : PI p G) (hFG : F ⊆ G) : PI p F :=
  fun c hc => h c ⟨fun e he => (hc.1 e he).imp_left (fun h => hFG h), hc.2⟩

/-- The row vector of an edge (or loop). -/
def vec (p : V → κ → ℚ) (e : Sym2 V) : V × κ → ℚ :=
  fun xk => ∑ y, if s(xk.1, y) = e then p y xk.2 else 0

lemma sum_vec (p : V → κ → ℚ) (c : Sym2 V → ℚ) (x : V) (k : κ) :
    ∑ e, c e * vec p e (x, k) = ∑ y, c s(x, y) * p y k := by
  simp only [vec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

lemma PI_iff_linearIndepOn (p : V → κ → ℚ) (F : Set (Sym2 V)) :
    PI p F ↔ LinearIndepOn ℚ (vec p) (F ∪ {e | e.IsDiag}) := by
  rw [linearIndepOn_iff]
  have key : ∀ l : Sym2 V →₀ ℚ, Finsupp.linearCombination ℚ (vec p) l = 0 ↔
      ∀ x k, ∑ y, l s(x, y) * p y k = 0 := by
    intro l
    rw [funext_iff, Prod.forall]
    refine forall_congr' fun x => forall_congr' fun k => ?_
    rw [← sum_vec p l x k, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  constructor
  · intro h l hl h0
    have := h l ⟨fun e he => (Finsupp.mem_supported ℚ l).1 hl (by simpa using he), (key l).1 h0⟩
    ext e; simp [this]
  · intro h c hc
    have := h (Finsupp.equivFunOnFinite.symm c)
      ((Finsupp.mem_supported ℚ _).2 fun e he => hc.1 e (by simpa using he))
      ((key _).2 (by simpa using hc.2))
    ext e
    have := DFunLike.congr_fun this e
    simpa using this

/-- augmentation -/
lemma PI.aug {p : V → κ → ℚ} {I J : Set (Sym2 V)} (hI : PI p I) (hJ : PI p J)
    (hId : ∀ e ∈ I, ¬ e.IsDiag) (hJd : ∀ e ∈ J, ¬ e.IsDiag) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ PI p (insert e I) := by
  classical
  by_contra hcon
  push Not at hcon
  rw [PI_iff_linearIndepOn] at hI hJ
  have h1 : (vec p '' (J ∪ {e | e.IsDiag})) ⊆
      (Submodule.span ℚ (vec p '' (I ∪ {e | e.IsDiag})) : Set _) := by
    rintro _ ⟨e, he, rfl⟩
    by_cases heI : e ∈ I ∪ {e | e.IsDiag}
    · exact Submodule.subset_span ⟨e, heI, rfl⟩
    · have heJ : e ∈ J := he.resolve_right fun h => heI (Or.inr h)
      have h2 := hcon e heJ fun h => heI (Or.inl h)
      rw [PI_iff_linearIndepOn, Set.insert_union, linearIndepOn_insert heI] at h2
      push Not at h2
      exact h2 hI
  have h2 : ∀ s : Set (Sym2 V), LinearIndepOn ℚ (vec p) s →
      Module.finrank ℚ (Submodule.span ℚ (vec p '' s)) = s.ncard := by
    intro s hs
    have := finrank_span_eq_card (R := ℚ) (b := fun e : s => vec p e) hs
    rw [Set.image_eq_range, this, ← Nat.card_eq_fintype_card]
    rfl
  have h3 := Submodule.finrank_mono (Submodule.span_le.2 h1)
  rw [h2 _ hI, h2 _ hJ] at h3
  rw [Set.ncard_union_eq (Set.disjoint_left.2 fun e he => hId e he), Set.ncard_union_eq (Set.disjoint_left.2 fun e he => hJd e he)]
    at h3
  omega

/-- Generic independence: independent for some position of the points. -/
def GI (κ : Type) [Fintype κ] (F : Set (Sym2 V)) : Prop := ∃ p : V → κ → ℚ, PI p F

lemma GI.mono {F G : Set (Sym2 V)} (h : GI κ G) (hFG : F ⊆ G) : GI κ F := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.mono hFG⟩

open Matrix in
/-- There is one position of the points at which everything generically independent is
independent. -/
lemma exists_generic : ∃ p : V → κ → ℚ, ∀ F : Set (Sym2 V), GI κ F → PI p F := by
  classical
  -- a Gram matrix over any commutative ring
  let A : ∀ (R : Type) [CommRing R], (V × κ → R) → Set (Sym2 V) →
      Matrix (Sym2 V) (V × κ) R := fun R _ X F e xk =>
    if e ∈ F ∪ {e | e.IsDiag} then ∑ y, if s(xk.1, y) = e then X (y, xk.2) else 0 else 0
  let G : ∀ (R : Type) [CommRing R], (V × κ → R) → Set (Sym2 V) →
      Matrix (Sym2 V) (Sym2 V) R := fun R _ X F =>
    A R X F * (A R X F)ᵀ + Matrix.diagonal fun e => if e ∈ F ∪ {e | e.IsDiag} then 0 else 1
  have hA : ∀ (p : V → κ → ℚ) F e xk, A ℚ (fun yk => p yk.1 yk.2) F e xk =
      if e ∈ F ∪ {e | e.IsDiag} then vec p e xk else 0 := fun p F e xk => rfl
  have h1 : ∀ (p : V → κ → ℚ) F, PI p F ↔ (G ℚ (fun yk => p yk.1 yk.2) F).det ≠ 0 := by
    intro p F
    have hvA : ∀ c : Sym2 V → ℚ, (∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag) → ∀ x k,
        (c ᵥ* A ℚ (fun yk => p yk.1 yk.2) F) (x, k) = ∑ y, c s(x, y) * p y k := by
      intro c hc x k
      rw [← sum_vec]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hA]
      by_cases he : c e = 0
      · simp [he]
      · rw [ite_eq_left (show e ∈ F ∪ {e | e.IsDiag} from hc e he)]
    rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff, not_exists]
    constructor
    · rintro h c ⟨hc0, hc⟩
      apply hc0
      set B := A ℚ (fun yk => p yk.1 yk.2) F with hB
      have e1 : (c ᵥ* B) ⬝ᵥ (c ᵥ* B) +
          ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then 0 else 1) * (c e * c e) = 0 := by
        have : (c ᵥ* G ℚ (fun yk => p yk.1 yk.2) F) ⬝ᵥ c = (c ᵥ* B) ⬝ᵥ (c ᵥ* B) +
            ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then 0 else 1) * (c e * c e) := by
          simp only [G, ← hB, Matrix.vecMul_add, add_dotProduct]
          congr 1
          · rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          · simp only [Matrix.vecMul_diagonal, dotProduct]
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
        rw [← this, hc]; simp
      have n1 : 0 ≤ (c ᵥ* B) ⬝ᵥ (c ᵥ* B) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have n2 : ∀ e ∈ Finset.univ, 0 ≤
          (if e ∈ F ∪ {e | e.IsDiag} then (0 : ℚ) else 1) * (c e * c e) := by
        intro e _
        split_ifs
        · simp
        · simpa using mul_self_nonneg (c e)
      have n3 := Finset.sum_nonneg n2
      have z1 : (c ᵥ* B) ⬝ᵥ (c ᵥ* B) = 0 := by linarith
      have z2 : ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then (0 : ℚ) else 1) * (c e * c e) = 0 := by
        linarith
      rw [dotProduct_self_eq_zero] at z1
      rw [Finset.sum_eq_zero_iff_of_nonneg n2] at z2
      have hs : ∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag := by
        intro e he
        by_contra hcon
        have := z2 e (Finset.mem_univ e)
        rw [ite_eq_right (show ¬ e ∈ F ∪ {e | e.IsDiag} from hcon)] at this
        apply he; simpa using this
      apply h c ⟨hs, fun x k => ?_⟩
      rw [← hvA c hs, z1]; rfl
    · intro h c hc
      by_contra hc0
      apply h c ⟨hc0, ?_⟩
      have z1 : c ᵥ* A ℚ (fun yk => p yk.1 yk.2) F = 0 := by
        ext ⟨x, k⟩; rw [hvA c hc.1, hc.2]; rfl
      simp only [G, Matrix.vecMul_add]
      rw [← Matrix.vecMul_vecMul, z1]
      ext e
      simp only [Matrix.zero_vecMul, Pi.add_apply, Pi.zero_apply, Matrix.vecMul_diagonal, zero_add]
      by_cases he : c e = 0
      · simp [he]
      · rw [ite_eq_left (show e ∈ F ∪ {e | e.IsDiag} from hc.1 e he)]; simp
  -- the polynomial
  let P : Set (Sym2 V) → MvPolynomial (V × κ) ℚ := fun F =>
    (G (MvPolynomial (V × κ) ℚ) MvPolynomial.X F).det
  have hP : ∀ (p : V → κ → ℚ) F, MvPolynomial.eval (fun yk => p yk.1 yk.2) (P F) =
      (G ℚ (fun yk => p yk.1 yk.2) F).det := by
    intro p F
    have hAA : (A (MvPolynomial (V × κ) ℚ) MvPolynomial.X F).map
        (MvPolynomial.eval (fun yk : V × κ => p yk.1 yk.2)) = A ℚ (fun yk => p yk.1 yk.2) F := by
      ext e xk
      rw [Matrix.map_apply]
      change (MvPolynomial.eval _) (if _ then _ else _) = if _ then _ else _
      split_ifs
      · rw [map_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      · exact map_zero _
    simp only [P, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    simp only [G]
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.transpose_map, hAA]
    congr 1
    ext e f
    simp only [Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  let S : Finset (Set (Sym2 V)) := Finset.univ.filter fun F => GI κ F
  have hS : ∏ F ∈ S, P F ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun F hF h0 => ?_
    obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hF).2
    apply (h1 p F).1 hp
    rw [← hP, h0, map_zero]
  obtain ⟨q, hq⟩ : ∃ q : V × κ → ℚ, MvPolynomial.eval q (∏ F ∈ S, P F) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hS (MvPolynomial.funext fun q => by rw [hcon q, map_zero])
  refine ⟨fun y k => q (y, k), fun F hF => ?_⟩
  rw [h1]
  refine (hP (fun y k => q (y, k)) F) ▸ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hq
  exact hq F (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩)



