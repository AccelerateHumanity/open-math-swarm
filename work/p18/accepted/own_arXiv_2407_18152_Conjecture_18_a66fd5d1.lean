import Mathlib

namespace Swarm

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

/-- The cubic form `f = ∑ g_{ijk} x_i x_j x_k` attached to a table `g` of multiplicities. -/
def cubicForm (K : Type) [CommRing K] {s : ℕ} (g : Fin s → Fin s → Fin s → ℕ) :
    MvPolynomial (Fin s) K :=
  ∑ i, ∑ j, ∑ k, MvPolynomial.C (g i j k : K) * MvPolynomial.X i * MvPolynomial.X j *
    MvPolynomial.X k

/-- The Hessian matrix `(∂²f / ∂x_i ∂x_j)` of a polynomial `f`. -/
def hessian {K : Type} [CommRing K] {s : ℕ} (f : MvPolynomial (Fin s) K) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i j => MvPolynomial.pderiv i (MvPolynomial.pderiv j f)

/-- The Harrison centre `Z(f) = {X ∈ K^{s × s} | H X = Xᵀ H}`, where `H` is the Hessian matrix
of `f` (the matrix `X` has constant entries). -/
def harrisonCentre {K : Type} [CommRing K] {s : ℕ} (f : MvPolynomial (Fin s) K) :
    Set (Matrix (Fin s) (Fin s) K) :=
  {X | hessian f * X.map MvPolynomial.C = (X.map MvPolynomial.C).transpose * hessian f}

section algebra

variable {K : Type} {A : Type*} [CommRing K] [CommRing A] [Algebra K A] {s : ℕ}
  (c : Fin s → Fin s → Fin s → ℕ)

open MvPolynomial in
lemma hessian_cubicForm (h1 : ∀ i j k, c i j k = c j i k) (h2 : ∀ i j k, c i j k = c i k j)
    (i j : Fin s) :
    hessian (cubicForm K c) i j = ∑ k, C (6 * (c i j k : K)) * X k := by
  have h3 : ∀ i j k, c i j k = c j k i := fun i j k => by rw [h1, h2]
  have e1 : pderiv j (cubicForm K c) = ∑ a, ∑ b, C (3 * (c j a b : K)) * X a * X b := by
    have e : ∀ x y z : Fin s, pderiv j (C (c x y z : K) * X x * X y * X z) =
        (if x = j then C (c x y z : K) * X y * X z else 0) +
        (if y = j then C (c x y z : K) * X x * X z else 0) +
        (if z = j then C (c x y z : K) * X x * X y else 0) := by
      intro x y z
      simp only [Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [cubicForm, map_sum, e, Finset.sum_add_distrib]
    have t1 : (∑ x, ∑ y, ∑ z, if x = j then C (c x y z : K) * X y * X z else 0) =
        ∑ a, ∑ b, C (c j a b : K) * X a * X b := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have t2 : (∑ x, ∑ y, ∑ z, if y = j then C (c x y z : K) * X x * X z else 0) =
        ∑ a, ∑ b, C (c j a b : K) * X a * X b := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [h1 x j]
      · intro b _ hb; simp [hb]
      · simp
    have t3 : (∑ x, ∑ y, ∑ z, if z = j then C (c x y z : K) * X x * X y else 0) =
        ∑ a, ∑ b, C (c j a b : K) * X a * X b := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [← h3 j x y]
    rw [t1, t2, t3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [map_mul, map_ofNat]
    ring
  have e : ∀ x y : Fin s, pderiv i (C (3 * (c j x y : K)) * X x * X y) =
      (if x = i then C (3 * (c j x y : K)) * X y else 0) +
      (if y = i then C (3 * (c j x y : K)) * X x else 0) := by
    intro x y
    simp only [Derivation.leibniz, pderiv_X, pderiv_C, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring
  simp only [hessian, Matrix.of_apply, e1, map_sum, e, Finset.sum_add_distrib]
  have t1 : (∑ x, ∑ y, if x = i then C (3 * (c j x y : K)) * X y else 0) =
      ∑ k, C (3 * (c i j k : K)) * X k := by
    rw [Finset.sum_eq_single i]
    · simp [h1 j i]
    · intro b _ hb; simp [hb]
    · simp
  have t2 : (∑ x, ∑ y, if y = i then C (3 * (c j x y : K)) * X x else 0) =
      ∑ k, C (3 * (c i j k : K)) * X k := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [h3 i j x]
  rw [t1, t2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul, map_ofNat]
  ring

open MvPolynomial in
lemma mem_harrisonCentre_iff (h1 : ∀ i j k, c i j k = c j i k) (h2 : ∀ i j k, c i j k = c i k j)
    (h6 : ∀ a : K, 6 * a = 0 → a = 0) (M : Matrix (Fin s) (Fin s) K) :
    M ∈ harrisonCentre (cubicForm K c) ↔
      ∀ i j k, ∑ l, (c i l k : K) * M l j = ∑ l, M l i * (c l j k : K) := by
  have key : ∀ i j k, ((hessian (cubicForm K c) * M.map C : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K))
        i j).coeff (Finsupp.single k 1) = 6 * ∑ l, (c i l k : K) * M l j := by
    intro i j k
    simp only [Matrix.mul_apply, hessian_cubicForm c h1 h2, Matrix.map_apply, coeff_sum,
      Finset.mul_sum, mul_comm _ (C (M _ j)), coeff_C_mul, coeff_X]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Finsupp.single_left_inj]
    ring
  have key2 : ∀ i j k, (((M.map C).transpose * hessian (cubicForm K c) :
        Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K)) i j).coeff (Finsupp.single k 1) =
        6 * ∑ l, M l i * (c l j k : K) := by
    intro i j k
    simp only [Matrix.mul_apply, hessian_cubicForm c h1 h2, Matrix.map_apply, coeff_sum,
      Finset.mul_sum, Matrix.transpose_apply, coeff_C_mul, coeff_X]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Finsupp.single_left_inj]
    ring
  constructor
  · intro h i j k
    have h' := congrArg (fun N : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) =>
      (N i j).coeff (Finsupp.single k 1)) h
    simp only [key, key2] at h'
    exact sub_eq_zero.mp (h6 _ (by rw [mul_sub, h', sub_self]))
  · intro h
    change _ = _
    ext1 i j
    simp only [Matrix.mul_apply, hessian_cubicForm c h1 h2, Matrix.map_apply,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x k => C (M x i) * (C (6 * (c x j k : K)) * X k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := congrArg (fun t => C (6 * t) * X (R := K) k) (h i j k)
    simp only [Finset.mul_sum, map_sum, Finset.sum_mul] at this
    refine Eq.trans ?_ (this.trans ?_)
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [map_mul]; ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [map_mul]; ring

/-- Main algebraic step: if a commutative algebra has a basis whose structure constants are totally
symmetric, then the Harrison centre of the associated cubic form is exactly the set of matrices of
multiplication operators. -/
theorem range_leftMulMatrix (b : Module.Basis (Fin s) K A)
    (hc : ∀ i j, b i * b j = ∑ k, (c i j k : K) • b k)
    (h1 : ∀ i j k, c i j k = c j i k) (h2 : ∀ i j k, c i j k = c i k j)
    (h6 : ∀ a : K, 6 * a = 0 → a = 0) :
    Set.range (Algebra.leftMulMatrix b) = harrisonCentre (cubicForm K c) := by
  classical
  -- the symmetric bilinear form for which `b` is orthonormal
  let B : A →ₗ[K] A →ₗ[K] K := b.constr K fun i => b.coord i
  have hB : ∀ i x, B (b i) x = b.repr x i := fun i x => by
    simp [B, Module.Basis.constr_basis]
  have hBb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := fun i j => by
    rw [hB, Module.Basis.repr_self, Finsupp.single_apply]; simp [eq_comm]
  have hBc : ∀ i j k, B (b i * b j) (b k) = (c i j k : K) := fun i j k => by
    simp [hc, map_sum, hBb]
  have hBc' : ∀ i j k, B (b k) (b i * b j) = (c i j k : K) := fun i j k => by
    simp [hc, map_sum, hBb]
  have inv : ∀ x y z, B (x * y) z = B y (x * z) := by
    have i1 : ∀ i j z, B (b i * b j) z = B (b j) (b i * z) := by
      intro i j z
      rw [← b.sum_repr z]
      simp only [map_sum, Finset.mul_sum, map_smul, mul_smul_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hBc, hBc', h2]
    have i2 : ∀ i y z, B (b i * y) z = B y (b i * z) := by
      intro i y z
      rw [← b.sum_repr y]
      simp only [map_sum, Finset.mul_sum, map_smul, mul_smul_comm, LinearMap.sum_apply,
        LinearMap.smul_apply, i1]
    intro x y z
    rw [← b.sum_repr x]
    simp only [map_sum, Finset.sum_mul, map_smul, smul_mul_assoc, LinearMap.sum_apply,
      LinearMap.smul_apply, i2]
  have nondeg : ∀ x y, (∀ z, B x z = B y z) → x = y := by
    intro x y h
    have hs : ∀ x k, B x (b k) = b.repr x k := by
      intro x k
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hBb, smul_eq_mul]
      simp
    refine b.repr.injective (Finsupp.ext fun k => ?_)
    rw [← hs, ← hs, h]
  -- translation of membership in the centre
  have mem : ∀ T : A →ₗ[K] A, LinearMap.toMatrix b b T ∈ harrisonCentre (cubicForm K c) ↔
      ∀ i j k, B (b k * b i) (T (b j)) = B (T (b i)) (b k * b j) := by
    intro T
    rw [mem_harrisonCentre_iff c h1 h2 h6]
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k => ?_
    have l1 : B (b k * b i) (T (b j)) =
        ∑ l, (c i l k : K) * LinearMap.toMatrix b b T l j := by
      conv_lhs => rw [← b.sum_repr (T (b j))]
      simp only [map_sum, map_smul, hBc, LinearMap.toMatrix_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h1 k i l, h2 i k l, mul_comm]
    have l2 : B (T (b i)) (b k * b j) =
        ∑ l, LinearMap.toMatrix b b T l i * (c l j k : K) := by
      conv_lhs => rw [← b.sum_repr (T (b i))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hBc',
        LinearMap.toMatrix_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h2 k j l, h1 k l j, h2 l k j]
    rw [l1, l2]
  ext M
  constructor
  · rintro ⟨a, rfl⟩
    rw [Algebra.leftMulMatrix_apply, mem]
    intro i j k
    simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
    rw [inv a (b i), inv (b k) (b i)]
    congr 1; ring
  · intro hM
    obtain ⟨T, rfl⟩ := (LinearMap.toMatrix b b).surjective M
    rw [mem] at hM
    have g1 : ∀ i j x, B (x * b i) (T (b j)) = B (T (b i)) (x * b j) := by
      intro i j x
      rw [← b.sum_repr x]
      simp only [map_sum, Finset.sum_mul, map_smul, smul_mul_assoc, LinearMap.sum_apply,
        LinearMap.smul_apply, hM]
    have g2 : ∀ i x v, B (x * b i) (T v) = B (T (b i)) (x * v) := by
      intro i x v
      rw [← b.sum_repr v]
      simp only [map_sum, Finset.mul_sum, map_smul, mul_smul_comm, g1]
    have g3 : ∀ u x v, B (x * u) (T v) = B (T u) (x * v) := by
      intro u x v
      rw [← b.sum_repr u]
      simp only [map_sum, Finset.mul_sum, map_smul, mul_smul_comm, LinearMap.sum_apply,
        LinearMap.smul_apply, g2]
    have g4 : ∀ x u, T (x * u) = x * T u := by
      intro x u
      refine nondeg _ _ fun v => ?_
      have := g3 (x * u) 1 v
      rw [one_mul, one_mul] at this
      rw [← this, g3, inv]
    refine ⟨T 1, ?_⟩
    rw [Algebra.leftMulMatrix_apply]
    congr 1
    ext x
    have := g4 x 1
    rw [mul_one] at this
    simp [this, mul_comm]

end algebra

section rep

variable (G : Type) [Group G]

/-- The direct sum `V ⊕ W` of two finite-dimensional complex representations. -/
abbrev dirSum {G : Type} [Group G] (V W : FDRep ℂ G) : FDRep ℂ G := FDRep.of (Representation.prod V.ρ W.ρ)

/-- The ideal generated by the relations `[V ⊕ W] = [V] + [W]` in the monoid ring over `ℤ` of the
commutative monoid of isomorphism classes of finite-dimensional complex representations of `G`
under the tensor product (`Skeleton C` is Mathlib's quotient of the objects of `C` by isomorphism,
and its multiplication is the tensor product). -/
abbrev relIdeal : Ideal (MonoidAlgebra ℤ (Skeleton (FDRep ℂ G))) :=
  Ideal.span {x | ∃ V W : FDRep ℂ G,
    x = MonoidAlgebra.of ℤ _ (toSkeleton (dirSum V W)) -
      (MonoidAlgebra.of ℤ _ (toSkeleton V) + MonoidAlgebra.of ℤ _ (toSkeleton W))}

/-- The representation ring `R(G)`: the free abelian group on the isomorphism classes `[V]` of
finite-dimensional complex representations of `G`, modulo `[V ⊕ W] = [V] + [W]`, with the product
`[V] · [W] = [V ⊗ W]`. That it has the `ℤ`-basis of the classes of the irreducible representations
is proved below (`irrBasis`). -/
abbrev RepRing : Type 1 := MonoidAlgebra ℤ (Skeleton (FDRep ℂ G)) ⧸ relIdeal G

variable {G}

/-- The class `[V]` of a representation `V` in the representation ring. -/
def cls (V : FDRep ℂ G) : RepRing G :=
  Ideal.Quotient.mk _ (MonoidAlgebra.of ℤ _ (toSkeleton V))

/-- `V_1, …, V_s` is a complete set of mutually inequivalent irreducible complex representations
of `G`: each `V_i` is irreducible, distinct ones are not isomorphic, and every irreducible
representation is isomorphic to one of them. -/
structure IsCompleteIrreps {s : ℕ} (V : Fin s → FDRep ℂ G) : Prop where
  simple : ∀ i, Simple (V i)
  inj : ∀ i j, Nonempty (V i ≅ V j) → i = j
  complete : ∀ W : FDRep ℂ G, Simple W → ∃ i, Nonempty (W ≅ V i)

/-- The multiplicity of the irreducible representation `W` in `V`, as `dim Hom_G(W, V)`. -/
def mult (W V : FDRep ℂ G) : ℕ := Module.finrank ℂ (W ⟶ V)

/-- The Kronecker coefficient `g_{ijk}`: the multiplicity of `V_k` in `V_i ⊗ V_j`. -/
def kron {s : ℕ} (V : Fin s → FDRep ℂ G) (i j k : Fin s) : ℕ := mult (V k) (V i ⊗ V j)

lemma cls_dirSum (V W : FDRep ℂ G) : cls (dirSum V W) = cls V + cls W := by
  unfold cls
  rw [← map_add, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨V, W, rfl⟩

lemma cls_tensor (V W : FDRep ℂ G) : cls (V ⊗ W) = cls V * cls W := by
  unfold cls
  rw [← map_mul, ← map_mul, Skeleton.toSkeleton_tensorObj]

lemma cls_iso {V W : FDRep ℂ G} (e : V ≅ W) : cls V = cls W := by
  unfold cls
  rw [congr_toSkeleton_of_iso e]

lemma char_dirSum (V W : FDRep ℂ G) :
    (dirSum V W).character = V.character + W.character := by
  ext g
  exact LinearMap.trace_prodMap' (V.ρ g) (W.ρ g)

lemma char_unit : (𝟙_ (FDRep ℂ G)).character = 1 := by
  ext g
  have : (𝟙_ (FDRep ℂ G)).ρ g = LinearMap.id := by
    ext; rfl
  rw [FDRep.character, this, LinearMap.trace_id]
  change ((Module.finrank ℂ ℂ : ℕ) : ℂ) = 1
  simp

/-- The character of an isomorphism class. -/
def charHomAux : Skeleton (FDRep ℂ G) →* (G → ℂ) where
  toFun := Quotient.lift (fun V : FDRep ℂ G => V.character) fun _ _ ⟨e⟩ => FDRep.char_iso e
  map_one' := char_unit
  map_mul' x y := by
    induction x using Quotient.inductionOn with | _ x => ?_
    induction y using Quotient.inductionOn with | _ y => ?_
    change Quotient.lift _ _ (toSkeleton x * toSkeleton y) = _
    rw [← Skeleton.toSkeleton_tensorObj]
    exact FDRep.char_tensor x y

/-- The character homomorphism on the representation ring. -/
def charHom : RepRing G →+* (G → ℂ) :=
  Ideal.Quotient.lift _ (MonoidAlgebra.lift ℤ (G → ℂ) _ charHomAux).toRingHom (by
    intro a ha
    rw [← RingHom.mem_ker]
    revert a
    change relIdeal G ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨V, W, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_add]
    change MonoidAlgebra.lift ℤ (G → ℂ) _ charHomAux _ - (MonoidAlgebra.lift ℤ (G → ℂ) _ charHomAux _
      + MonoidAlgebra.lift ℤ (G → ℂ) _ charHomAux _) = 0
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
    exact sub_eq_zero.mpr (char_dirSum V W))

lemma charHom_cls (V : FDRep ℂ G) : charHom (cls V) = V.character := by
  change MonoidAlgebra.lift ℤ (G → ℂ) _ charHomAux _ = _
  rw [MonoidAlgebra.lift_of]
  rfl

variable [Finite G]

/-- An equivariant linear equivalence gives an isomorphism of representations. -/
def isoOfEquiv {X Y : Type} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [Module.Finite ℂ Y] {ρ : Representation ℂ G X}
    {σ : Representation ℂ G Y} (e : X ≃ₗ[ℂ] Y) (h : ∀ g x, e (ρ g x) = σ g (e x)) :
    FDRep.of ρ ≅ FDRep.of σ :=
  Action.mkIso (LinearEquiv.toFGModuleCatIso e) (fun g => by
    ext x
    exact h g x)

lemma simple_of_irreducible (V : FDRep ℂ G) (h : Representation.IsIrreducible V.ρ) : Simple V := by
  have := Fintype.ofFinite G
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have := invertibleOfNonzero hG
  rw [FDRep.simple_iff_char_is_norm_one]
  have := Representation.char_orthonormal V.ρ V.ρ
  rw [if_pos ⟨Representation.Equiv.refl _⟩, inv_mul_eq_one₀ hG] at this
  exact this.symm

lemma cls_mem_span {s : ℕ} {V : Fin s → FDRep ℂ G} (hV : IsCompleteIrreps V) :
    ∀ (n : ℕ) (W : FDRep ℂ G), Module.finrank ℂ W = n →
      cls W ∈ Submodule.span ℤ (Set.range fun i => cls (V i)) := by
  have hG : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn
  by_cases hirr : Representation.IsIrreducible W.ρ
  · obtain ⟨i, ⟨e⟩⟩ := hV.complete W (simple_of_irreducible W hirr)
    rw [cls_iso e]
    exact Submodule.subset_span ⟨i, rfl⟩
  by_cases h0 : Subsingleton W
  · -- the zero representation has class zero
    have e : W ≅ dirSum W W := isoOfEquiv (ρ := W.ρ) (σ := Representation.prod W.ρ W.ρ)
      { toFun := fun x => (x, x)
        invFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => Subsingleton.elim _ _ } (fun _ _ => Subsingleton.elim _ _)
    have h := cls_iso e
    rw [cls_dirSum, left_eq_add] at h
    rw [h]
    exact Submodule.zero_mem _
  rw [not_subsingleton_iff_nontrivial] at h0
  have hnt : Nontrivial (Subrepresentation W.ρ) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : W)
    have : x ∈ (⊥ : Subrepresentation W.ρ) := by rw [h]; trivial
    exact hx this
  have : ∃ U : Subrepresentation W.ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra hc
    push_neg at hc
    exact hirr ⟨fun U => or_iff_not_imp_left.mpr (hc U)⟩
  obtain ⟨U, hU0, hU1⟩ := this
  have hss : Representation.IsSemisimpleRepresentation W.ρ := inferInstance
  obtain ⟨U', hU'⟩ := hss.exists_isCompl U
  have hc : IsCompl U.toSubmodule U'.toSubmodule := by
    constructor
    · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, hU'.inf_eq_bot]; rfl
    · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, hU'.sup_eq_top]; rfl
  have e : dirSum (FDRep.of U.toRepresentation) (FDRep.of U'.toRepresentation) ≅ W :=
    isoOfEquiv (ρ := Representation.prod U.toRepresentation U'.toRepresentation) (σ := W.ρ)
      (Submodule.prodEquivOfIsCompl _ _ hc) (fun g x => by
        simp [Submodule.coe_prodEquivOfIsCompl']
        rfl)
  rw [← cls_iso e, cls_dirSum]
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  have p1 : Module.finrank ℂ U.toSubmodule ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    exact fun h => hU0 (Subrepresentation.toSubmodule_injective h)
  have p2 : Module.finrank ℂ U'.toSubmodule ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    intro h
    have : U' = ⊥ := Subrepresentation.toSubmodule_injective h
    rw [this] at hU'
    exact hU1 (by simpa using hU'.sup_eq_top)
  have hn' : Module.finrank ℂ U.toSubmodule + Module.finrank ℂ U'.toSubmodule = n :=
    hsum.trans hn
  exact Submodule.add_mem _
    (ih (Module.finrank ℂ U.toSubmodule) (by omega) (FDRep.of U.toRepresentation) rfl)
    (ih (Module.finrank ℂ U'.toSubmodule) (by omega) (FDRep.of U'.toRepresentation) rfl)

/-- The scalar product with the character of `W`. -/
def pairing (W : FDRep ℂ G) : (G → ℂ) →ₗ[ℂ] ℂ :=
  letI := Fintype.ofFinite G
  (Nat.card G : ℂ)⁻¹ • ∑ g : G, W.character g⁻¹ • LinearMap.proj g

lemma pairing_char (W V : FDRep ℂ G) : pairing W V.character = mult W V := by
  letI := Fintype.ofFinite G
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have := invertibleOfNonzero hG
  rw [mult, ← FDRep.scalar_product_char_eq_finrank_equivariant]
  simp [pairing, LinearMap.sum_apply, mul_comm]

lemma mult_irr {s : ℕ} {V : Fin s → FDRep ℂ G} (hV : IsCompleteIrreps V) (i j : Fin s) :
    mult (V i) (V j) = if i = j then 1 else 0 := by
  classical
  have := hV.simple i
  have := hV.simple j
  rw [mult, FDRep.finrank_hom_simple_simple]
  refine if_congr ⟨hV.inj i j, fun h => h ▸ ⟨Iso.refl _⟩⟩ rfl rfl

lemma cls_linearIndependent {s : ℕ} {V : Fin s → FDRep ℂ G} (hV : IsCompleteIrreps V) :
    LinearIndependent ℤ fun i => cls (V i) := by
  rw [Fintype.linearIndependent_iff]
  intro m hm i
  have h := congrArg (fun x => pairing (V i) (charHom x)) hm
  simp only [map_sum, map_zsmul, charHom_cls, map_zero, pairing_char, mult_irr hV] at h
  simpa using h

lemma span_cls {s : ℕ} {V : Fin s → FDRep ℂ G} (hV : IsCompleteIrreps V) :
    ⊤ ≤ Submodule.span ℤ (Set.range fun i => cls (V i)) := by
  intro x _
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using MonoidAlgebra.induction_on with
  | of y =>
    induction y using Quotient.inductionOn with | _ y => ?_
    exact cls_mem_span hV _ y rfl
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ (ha trivial) (hb trivial)
  | smul r a ha =>
    have : Ideal.Quotient.mk (relIdeal G) (r • a) = r • Ideal.Quotient.mk (relIdeal G) a :=
      map_zsmul _ _ _
    rw [this]; exact Submodule.smul_mem _ _ (ha trivial)

/-- The classes of the irreducible representations form a `ℤ`-basis of the representation ring. -/
def irrBasis {s : ℕ} {V : Fin s → FDRep ℂ G} (hV : IsCompleteIrreps V) :
    Module.Basis (Fin s) ℤ (RepRing G) :=
  Module.Basis.mk (cls_linearIndependent hV) (span_cls hV)

lemma cls_eq_sum {s : ℕ} {V : Fin s → FDRep ℂ G} (hV : IsCompleteIrreps V) (W : FDRep ℂ G) :
    cls W = ∑ k, (mult (V k) W : ℤ) • cls (V k) := by
  have h1 : cls W = ∑ k, (irrBasis hV).repr (cls W) k • cls (V k) := by
    conv_lhs => rw [← (irrBasis hV).sum_repr (cls W)]
    simp [irrBasis]
  have h2 : ∀ i, ((irrBasis hV).repr (cls W) i) = mult (V i) W := by
    intro i
    have h := congrArg (fun x => pairing (V i) (charHom x)) h1
    simp only [map_sum, map_zsmul, charHom_cls, pairing_char, mult_irr hV] at h
    have h' : ((mult (V i) W : ℤ) : ℂ) = (((irrBasis hV).repr (cls W) i : ℤ) : ℂ) := by
      simpa using h
    exact_mod_cast h'.symm
  simpa only [h2] using h1

lemma cls_mul {s : ℕ} {V : Fin s → FDRep ℂ G} (hV : IsCompleteIrreps V) (i j : Fin s) :
    cls (V i) * cls (V j) = ∑ k, (kron V i j k : ℤ) • cls (V k) := by
  rw [← cls_tensor, cls_eq_sum hV]; rfl

lemma kron_eq {s : ℕ} (V : Fin s → FDRep ℂ G) (i j k : Fin s) :
    (kron V i j k : ℂ) = pairing (V k) ((V i).character * (V j).character) := by
  rw [kron, ← pairing_char, FDRep.char_tensor]

lemma kron_symm1 {s : ℕ} (V : Fin s → FDRep ℂ G) (i j k : Fin s) :
    kron V i j k = kron V j i k := by
  have : (kron V i j k : ℂ) = kron V j i k := by rw [kron_eq, kron_eq, mul_comm]
  exact_mod_cast this

lemma kron_symm2 (hreal : ∀ (W : FDRep ℂ G) (g : G), W.character g⁻¹ = W.character g)
    {s : ℕ} (V : Fin s → FDRep ℂ G) (i j k : Fin s) :
    kron V i j k = kron V i k j := by
  have : (kron V i j k : ℂ) = kron V i k j := by
    rw [kron_eq, kron_eq]
    simp only [pairing, hreal, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      Pi.mul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  exact_mod_cast this

lemma perm_char_inv {n : ℕ} (W : FDRep ℂ (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) :
    W.character g⁻¹ = W.character g := by
  have : IsConj g g⁻¹ := Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm
  obtain ⟨c, hc⟩ := isConj_iff.mp this
  rw [← hc, FDRep.char_conj]

/-- Every finite group has a complete system of irreducible representations. -/
theorem exists_isCompleteIrreps (G : Type) [Group G] [Finite G] :
    ∃ (s : ℕ) (V : Fin s → FDRep ℂ G), IsCompleteIrreps V := by
  classical
  let I := {x : Skeleton (FDRep ℂ G) // Simple (Quotient.out x : FDRep ℂ G)}
  let U : I → FDRep ℂ G := fun x => Quotient.out x.1
  have hinj : ∀ x y : I, Nonempty (U x ≅ U y) → x = y := by
    intro x y h
    apply Subtype.ext
    rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
    exact Quotient.sound h
  have hm : ∀ x y : I, mult (U x) (U y) = if x = y then 1 else 0 := by
    intro x y
    have := x.2
    have := y.2
    rw [mult, FDRep.finrank_hom_simple_simple]
    refine if_congr ⟨hinj x y, fun h => h ▸ ⟨Iso.refl _⟩⟩ rfl rfl
  have hli : LinearIndependent ℂ fun x : I => (U x).character := by
    rw [linearIndependent_iff']
    intro t m h x hx
    have h := congrArg (pairing (U x)) h
    simp only [map_sum, map_smul, pairing_char, hm, map_zero] at h
    simpa [hx] using h
  have hfin : Finite I := by
    have := Fintype.ofFinite G
    exact hli.finite
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  refine ⟨s, fun i => U (e.symm i), fun i => (e.symm i).2, fun i j h => ?_, fun W hW => ?_⟩
  · exact e.symm.injective (hinj _ _ h)
  · have iso : Nonempty ((Quotient.out (toSkeleton W) : FDRep ℂ G) ≅ W) :=
      Quotient.mk_out (s := isIsomorphicSetoid (FDRep ℂ G)) W
    obtain ⟨f⟩ := iso
    refine ⟨e ⟨toSkeleton W, Simple.of_iso f⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨f.symm⟩

end rep

/-- The complex and the integral Harrison centre of a cubic form given by the structure constants of
a commutative ring with a finite `ℤ`-basis, when these constants are totally symmetric. -/
lemma centre_of_basis {R : Type*} [CommRing R] {s : ℕ} (b : Module.Basis (Fin s) ℤ R)
    (c : Fin s → Fin s → Fin s → ℕ) (hc : ∀ i j, b i * b j = ∑ k, (c i j k : ℤ) • b k)
    (h1 : ∀ i j k, c i j k = c j i k) (h2 : ∀ i j k, c i j k = c i k j) :
    (∃ Z : Subalgebra ℂ (Matrix (Fin s) (Fin s) ℂ),
      (Z : Set (Matrix (Fin s) (Fin s) ℂ)) = harrisonCentre (cubicForm ℂ c) ∧
      Nonempty ((ℂ ⊗[ℤ] R) ≃ₐ[ℂ] Z)) ∧
    (∃ Z : Subring (Matrix (Fin s) (Fin s) ℤ),
      (Z : Set (Matrix (Fin s) (Fin s) ℤ)) = harrisonCentre (cubicForm ℤ c) ∧
      Nonempty (R ≃+* Z)) := by
  constructor
  · refine ⟨(Algebra.leftMulMatrix (b.baseChange ℂ)).range, ?_,
      ⟨AlgEquiv.ofInjective _ (Algebra.leftMulMatrix_injective (b.baseChange ℂ))⟩⟩
    rw [AlgHom.coe_range]
    refine range_leftMulMatrix c (b.baseChange ℂ) (fun i j => ?_) h1 h2
      (fun a h => by simpa using h)
    simp only [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hc, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℂ]
    simp
  · refine ⟨(Algebra.leftMulMatrix b).toRingHom.range, ?_,
      ⟨RingEquiv.ofBijective (Algebra.leftMulMatrix b).toRingHom.rangeRestrict
        ⟨fun x y h => Algebra.leftMulMatrix_injective b (congrArg Subtype.val h),
          (Algebra.leftMulMatrix b).toRingHom.rangeRestrict_surjective⟩⟩⟩
    rw [RingHom.coe_range]
    exact range_leftMulMatrix c b (fun i j => by simpa using hc i j) h1 h2
      (fun a h => by simpa using h)

/-- **Conjecture 18** of J. Sun, C. Zhang, H. Zhu, *Kronecker coefficients and Harrison centers of
the representation ring of the symmetric group* (arXiv:2407.18152v4): `R(S_n)` is isomorphic to the
Harrison centre `Z(f_{S_n})` for every natural number `n`.

Here `f_{S_n} = ∑ g_{ijk} x_i x_j x_k`, where `g_{ijk}` is the multiplicity of `V_k` in `V_i ⊗ V_j`
and `V_1, …, V_s` is a complete set of irreducible complex representations of `S_n` (the statement
says that such a set exists, and the conclusion holds for every choice of it). The paper defines
`R(S_n)` with a `ℤ`-basis but takes the centre `Z(f)` over a field, in its computations over `ℂ`.
For the two sides to be comparable they need the same coefficients, so both versions are stated:
* over `ℂ`: the set `Z(f)` of complex matrices is a `ℂ`-subalgebra of the matrix algebra, isomorphic
  to `ℂ ⊗ R(S_n)` as a `ℂ`-algebra;
* over `ℤ`: the set `Z(f)` of integral matrices is a subring of the matrix ring, isomorphic to
  `R(S_n)` as a ring.
That `Z(f)` is closed under matrix multiplication is part of the claim. -/
def Statement : Prop :=
  ∀ n : ℕ,
    (∃ (s : ℕ) (V : Fin s → FDRep ℂ (Equiv.Perm (Fin n))), IsCompleteIrreps V) ∧
    ∀ (s : ℕ) (V : Fin s → FDRep ℂ (Equiv.Perm (Fin n))), IsCompleteIrreps V →
      (∃ Z : Subalgebra ℂ (Matrix (Fin s) (Fin s) ℂ),
        (Z : Set (Matrix (Fin s) (Fin s) ℂ)) = harrisonCentre (cubicForm ℂ (kron V)) ∧
        Nonempty ((ℂ ⊗[ℤ] RepRing (Equiv.Perm (Fin n))) ≃ₐ[ℂ] Z)) ∧
      (∃ Z : Subring (Matrix (Fin s) (Fin s) ℤ),
        (Z : Set (Matrix (Fin s) (Fin s) ℤ)) = harrisonCentre (cubicForm ℤ (kron V)) ∧
        Nonempty (RepRing (Equiv.Perm (Fin n)) ≃+* Z))

/-- Conjecture 18 holds for every `n`. -/
theorem solution : Statement := by
  intro n
  refine ⟨exists_isCompleteIrreps _, fun s V hV => ?_⟩
  refine centre_of_basis (irrBasis hV) (kron V) (fun i j => ?_) (kron_symm1 V)
    (kron_symm2 perm_char_inv V)
  simp only [irrBasis, Module.Basis.mk_apply]
  exact cls_mul hV i j

end
end Swarm
