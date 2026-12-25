import Mathlib

namespace Swarm

open scoped InnerProductSpace ComplexConjugate ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A conjugation on a complex Hilbert space: an antilinear map `C` with `C² = I` and
`⟨C f, C g⟩ = ⟨g, f⟩` for all `f, g`. (The last condition reads the same whichever variable of
the inner product is the linear one.) -/
def IsConjugation (C : H →ₗ⋆[ℂ] H) : Prop :=
  (∀ f, C (C f) = f) ∧ ∀ f g, ⟪C f, C g⟫_ℂ = ⟪g, f⟫_ℂ

/-- The operator `C S C`, with its natural domain `{f | C f ∈ D(S)}`, for an antilinear map `C`
and a partially defined linear operator `S`. -/
def conjBy (C : H →ₗ⋆[ℂ] H) (S : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain := S.domain.comap C
  toFun :=
    { toFun := fun f => C (S ⟨C f, f.2⟩)
      map_add' := fun f g => by
        rw [← map_add, ← LinearPMap.map_add]
        congr 2
        exact Subtype.ext (map_add C _ _)
      map_smul' := fun a f => by
        have h : (⟨C ((a • f : S.domain.comap C) : H), (a • f).2⟩ : S.domain)
            = (starRingEnd ℂ a) • ⟨C f, f.2⟩ := Subtype.ext (by simp)
        rw [h, LinearPMap.map_smul]
        simp }

/-- The product `A B` of partially defined operators, with its natural domain
`{f ∈ D(B) | B f ∈ D(A)}`. -/
def opMul (A B : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H where
  domain := (A.domain.comap B.toFun).map B.domain.subtype
  toFun :=
    { toFun := fun f => A ⟨B ⟨f, by obtain ⟨x, -, hx⟩ := f.2; rw [← hx]; exact x.2⟩, by
        obtain ⟨f, x, hx, rfl⟩ := f
        exact hx⟩
      map_add' := fun f g => by
        rw [← LinearPMap.map_add]
        congr 1
        apply Subtype.ext
        exact LinearPMap.map_add B ⟨f, _⟩ ⟨g, _⟩
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← LinearPMap.map_smul]
        congr 1
        apply Subtype.ext
        exact LinearPMap.map_smul B a ⟨f, _⟩ }

/-- The powers `T^k` of a partially defined operator, each with its natural (maximal) domain:
`T^0 = I` on the whole space and `T^(k+1) = T T^k`. -/
def opPow (T : H →ₗ.[ℂ] H) : ℕ → (H →ₗ.[ℂ] H)
  | 0 => LinearMap.toPMap LinearMap.id ⊤
  | k + 1 => opMul T (opPow T k)

/-- `T` is complex selfadjoint: it is densely defined and `T = C T* C` for some conjugation `C`. -/
def IsComplexSelfadjoint [CompleteSpace H] (T : H →ₗ.[ℂ] H) : Prop :=
  Dense (T.domain : Set H) ∧
    ∃ C : H →ₗ⋆[ℂ] H, IsConjugation C ∧ T = conjBy C T.adjoint

/-- Problem 6 of C. Benhida and P. Budzynski, "On complex symmetric weighted shifts"
(arXiv:2411.17664), answered in the affirmative: there exists a complex selfadjoint operator `T`
in a complex separable Hilbert space such that `T^3` is complex selfadjoint while `T^2` is not. -/
def Statement : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (_ : TopologicalSpace.SeparableSpace H) (T : H →ₗ.[ℂ] H),
    IsComplexSelfadjoint T ∧ IsComplexSelfadjoint (opPow T 3) ∧ ¬ IsComplexSelfadjoint (opPow T 2)

/-! ### Products of partially defined operators -/

theorem mem_opMul {A B : H →ₗ.[ℂ] H} {f : H} :
    f ∈ (opMul A B).domain ↔ ∃ h : f ∈ B.domain, B ⟨f, h⟩ ∈ A.domain := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨f, h⟩, h', rfl⟩

theorem opMul_apply {A B : H →ₗ.[ℂ] H} (f : (opMul A B).domain) (h : (f : H) ∈ B.domain)
    (h' : B ⟨f, h⟩ ∈ A.domain) : opMul A B f = A ⟨B ⟨f, h⟩, h'⟩ := rfl

/-! ### The example -/

/-- The Hilbert space `ℓ²(ℤ)`. -/
abbrev L : Type := lp (fun _ : ℤ => ℂ) 2

/-- The weight: `w i = i` for `i > 0`, `w i = 1/|i|` for `i < 0`, `w 0 = 1`. -/
noncomputable def w (i : ℤ) : ℝ := if 0 < i then i else if i < 0 then (-(i : ℝ))⁻¹ else 1

theorem w_mul (i : ℤ) : w i * w (-i) = 1 := by
  unfold w
  rcases lt_trichotomy i 0 with h | h | h
  · have : (i : ℝ) ≠ 0 := by exact_mod_cast h.ne
    have h1 : ¬ (0 < i) := by omega
    have h2 : 0 < -i := by omega
    simp only [h1, h, h2, ite_true, ite_false]
    push_cast
    field_simp
  · subst h; simp
  · have : (i : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    have h1 : ¬ (0 < -i) := by omega
    have h2 : -i < 0 := by omega
    simp only [h1, h, h2, ite_true, ite_false]
    push_cast
    field_simp

theorem w_mul' (i : ℤ) : (w i : ℂ) * (w (-i) : ℂ) = 1 := by exact_mod_cast w_mul i

/-- The operator `(T f)(i) = w i * f (-i)` on its maximal domain; it is the orthogonal sum of `1`
and the matrices `[[0, n], [1/n, 0]]`. -/
noncomputable def T : L →ₗ.[ℂ] L where
  domain :=
    { carrier := {f | Memℓp (fun i => (w i : ℂ) * f (-i)) 2}
      zero_mem' := by
        have : (fun i => (w i : ℂ) * (0 : L) (-i)) = 0 := by ext i; simp
        change Memℓp _ 2
        rw [this]; exact zero_memℓp
      add_mem' := fun {f g} hf hg => by
        have : (fun i => (w i : ℂ) * (f + g : L) (-i)) =
          (fun i => (w i : ℂ) * f (-i)) + (fun i => (w i : ℂ) * g (-i)) := by
            ext i; simp [mul_add]
        change Memℓp _ 2
        rw [this]; exact Memℓp.add hf hg
      smul_mem' := fun a f hf => by
        have : (fun i => (w i : ℂ) * (a • f : L) (-i)) =
          a • (fun i => (w i : ℂ) * f (-i)) := by
            ext i; simp; ring
        change Memℓp _ 2
        rw [this]; exact Memℓp.const_smul hf a }
  toFun :=
    { toFun := fun f => ⟨fun i => (w i : ℂ) * (f : L) (-i), f.2⟩
      map_add' := fun f g => by
        ext i
        change (w i : ℂ) * ((f : L) (-i) + (g : L) (-i)) = _ * _ + _ * _
        ring
      map_smul' := fun a f => by ext i; simp; ring }

theorem mem_T {f : L} : f ∈ T.domain ↔ Memℓp (fun i => (w i : ℂ) * f (-i)) 2 := Iff.rfl

theorem T_apply (f : T.domain) (i : ℤ) : (T f : L) i = (w i : ℂ) * (f : L) (-i) := rfl

theorem single_mem (j : ℤ) (a : ℂ) : (lp.single 2 j a : L) ∈ T.domain := by
  rw [mem_T]
  have : (fun i => (w i : ℂ) * (lp.single 2 j a : L) (-i))
      = ((lp.single 2 (-j) ((w (-j) : ℂ) * a) : L) : ℤ → ℂ) := by
    ext i
    by_cases h : i = -j
    · subst h; simp
    · have h' : -i ≠ j := fun e => h (by omega)
      rw [lp.single_apply_ne _ _ _ h', lp.single_apply_ne _ _ _ h, mul_zero]
  rw [this]
  exact lp.memℓp _

theorem T_dense : Dense (T.domain : Set L) := by
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp) f) (Filter.Eventually.of_forall ?_)
  intro s
  exact Submodule.sum_mem _ fun j _ => single_mem j _

theorem T_single (j : ℤ) (h : (lp.single 2 j (1 : ℂ) : L) ∈ T.domain) :
    T ⟨_, h⟩ = (lp.single 2 (-j) (w (-j) : ℂ) : L) := by
  ext i
  rw [T_apply]
  by_cases h : i = -j
  · subst h; simp
  · have h' : -i ≠ j := fun e => h (by omega)
    rw [lp.single_apply_ne _ _ _ h', lp.single_apply_ne _ _ _ h, mul_zero]

theorem adj_apply (g : T.adjoint.domain) (j : ℤ) :
    (T.adjoint g : L) j = (w (-j) : ℂ) * (g : L) (-j) := by
  have h := LinearPMap.adjoint_isFormalAdjoint T_dense g ⟨_, single_mem j 1⟩
  rw [T_single, lp.inner_single_right, lp.inner_single_right] at h
  have h2 := congrArg (starRingEnd ℂ) h
  simpa using h2

theorem mem_adj {g : L} :
    g ∈ T.adjoint.domain ↔ Memℓp (fun i => (w (-i) : ℂ) * g (-i)) 2 := by
  constructor
  · intro hg
    have : (fun i => (w (-i) : ℂ) * g (-i)) = ((T.adjoint ⟨g, hg⟩ : L) : ℤ → ℂ) := by
      ext i; rw [adj_apply]
    rw [this]; exact lp.memℓp _
  · intro hg
    refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨⟨_, hg⟩, fun x => ?_⟩
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [T_apply]
    simp
    ring

/-- The conjugation `(C f)(i) = conj (f (-i))`. -/
noncomputable def C : L →ₗ⋆[ℂ] L where
  toFun := fun f => ⟨fun i => conj (f (-i)), by
    have h := lp.memℓp f
    change Memℓp (fun i : ℤ => conj (f (-i))) 2
    rw [memℓp_gen_iff (by norm_num)] at h ⊢
    have h' := (Equiv.neg ℤ).summable_iff.mpr h
    simpa [Function.comp_def] using h'⟩
  map_add' := fun f g => by
    ext i
    change conj (f (-i) + g (-i)) = conj (f (-i)) + conj (g (-i))
    exact map_add _ _ _
  map_smul' := fun a f => by ext i; simp

theorem C_apply (f : L) (i : ℤ) : C f i = conj (f (-i)) := rfl

theorem C_conj : IsConjugation C := by
  constructor
  · intro f; ext i; simp [C_apply]
  · intro f g
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun i => ?_
    simp [C_apply]
    ring

theorem T_csa : IsComplexSelfadjoint T := by
  refine ⟨T_dense, C, C_conj, ?_⟩
  refine LinearPMap.ext ?_ ?_
  · ext f
    change f ∈ T.domain ↔ C f ∈ T.adjoint.domain
    rw [mem_adj, mem_T, memℓp_gen_iff (by norm_num), memℓp_gen_iff (by norm_num),
      ← (Equiv.neg ℤ).summable_iff]
    simp [Function.comp_def, C_apply]
  · intro f hf hf'
    ext i
    change _ = C (T.adjoint ⟨C f, hf'⟩) i
    rw [C_apply, adj_apply, T_apply]
    simp [C_apply]

theorem T_mem (f : T.domain) : T f ∈ T.domain := by
  rw [mem_T]
  have : (fun i => (w i : ℂ) * (T f : L) (-i)) = ((f : L) : ℤ → ℂ) := by
    ext i
    rw [T_apply, ← mul_assoc, w_mul', one_mul, neg_neg]
  rw [this]; exact lp.memℓp _

theorem T_T (f : T.domain) : T ⟨T f, T_mem f⟩ = f := by
  ext i
  rw [T_apply]
  change (w i : ℂ) * (T f : L) (-i) = _
  rw [T_apply, ← mul_assoc, w_mul', one_mul, neg_neg]

theorem pow_one' : opPow T 1 = T := by
  refine LinearPMap.ext ?_ ?_
  · ext f
    change f ∈ (opMul _ _).domain ↔ _
    rw [mem_opMul]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩
  · intro f hf hf'
    rfl

theorem mem_sq {f : L} : f ∈ (opPow T 2).domain ↔ f ∈ T.domain := by
  change f ∈ (opMul T (opPow T 1)).domain ↔ _
  rw [pow_one', mem_opMul]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, T_mem ⟨f, h⟩⟩⟩

theorem sq_apply (f : (opPow T 2).domain) : opPow T 2 f = f := by
  have key : ∀ S : L →ₗ.[ℂ] L, S = T → ∀ g : (opMul T S).domain, opMul T S g = g := by
    rintro S rfl g
    obtain ⟨h, h'⟩ := mem_opMul.mp g.2
    rw [opMul_apply g h h']
    exact T_T ⟨g, h⟩
  exact key _ pow_one' f

theorem cube : opPow T 3 = T := by
  have hm : ∀ f, f ∈ (opMul T (opPow T 2)).domain ↔ f ∈ T.domain := by
    intro f
    rw [mem_opMul]
    constructor
    · rintro ⟨h, _⟩; exact mem_sq.mp h
    · intro h
      refine ⟨mem_sq.mpr h, ?_⟩
      rw [sq_apply]; exact h
  refine LinearPMap.ext (Submodule.ext hm) ?_
  intro f hf hf'
  obtain ⟨h, h'⟩ := mem_opMul.mp hf
  change opMul T (opPow T 2) ⟨f, hf⟩ = _
  rw [opMul_apply ⟨f, hf⟩ h h']
  congr 1
  exact Subtype.ext (sq_apply ⟨f, h⟩)

/-- A vector of `ℓ²(ℤ)` outside the domain of `T`. -/
theorem exists_not_mem : ∃ f : L, f ∉ T.domain := by
  have hs : Memℓp (fun i : ℤ => ((i : ℂ))⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    have := (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
    refine this.congr fun i => ?_
    simp
  refine ⟨⟨_, hs⟩, fun h => ?_⟩
  rw [mem_T, memℓp_gen_iff (by norm_num)] at h
  have h1 : Summable (fun n : ℕ => (1 : ℝ)) := by
    have h2 := h.comp_injective (i := fun n : ℕ => (n : ℤ) + 1) (fun a b h => by simpa using h)
    refine h2.congr fun n => ?_
    have hn : (0 : ℤ) < (n : ℤ) + 1 := by omega
    have hn' : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have : (w ((n : ℤ) + 1) : ℂ) * (((-((n : ℤ) + 1) : ℤ) : ℂ))⁻¹ = -1 := by
      simp only [w, hn, ite_true]
      push_cast
      rw [inv_neg, mul_neg, mul_inv_cancel₀ hn']
    change ‖(w ((n : ℤ) + 1) : ℂ) * (((-((n : ℤ) + 1) : ℤ) : ℂ))⁻¹‖ ^ _ = _
    rw [this]; simp
  have h3 := h1.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

theorem sq_not_csa : ¬ IsComplexSelfadjoint (opPow T 2) := by
  rintro ⟨-, K, -, hK⟩
  obtain ⟨f, hf⟩ := exists_not_mem
  apply hf
  rw [← mem_sq, hK]
  change K f ∈ (opPow T 2).adjoint.domain
  exact LinearPMap.mem_adjoint_domain_of_exists _ ⟨K f, fun x => by rw [sq_apply]⟩

theorem L_separable : TopologicalSpace.SeparableSpace L := by
  let S : Set L := Set.range fun j : ℤ => (lp.single 2 j (1 : ℂ) : L)
  have hS : TopologicalSpace.IsSeparable S := (Set.countable_range _).isSeparable
  have h2 : TopologicalSpace.IsSeparable (closure (Submodule.span ℂ S : Set L)) :=
    (hS.span (R := ℂ)).closure
  have h3 : closure (Submodule.span ℂ S : Set L) = Set.univ := by
    refine Set.eq_univ_of_forall fun f => ?_
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) f) (Filter.Eventually.of_forall ?_)
    intro s
    refine Submodule.sum_mem _ fun j _ => ?_
    have : (lp.single 2 j (f j) : L) = f j • (lp.single 2 j (1 : ℂ) : L) := by
      rw [← lp.single_smul]; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [h3] at h2
  exact TopologicalSpace.isSeparable_univ_iff.mp h2

theorem solution : Statement :=
  ⟨L, inferInstance, inferInstance, inferInstance, L_separable, T, T_csa,
    by rw [cube]; exact T_csa, sq_not_csa⟩

end Swarm
