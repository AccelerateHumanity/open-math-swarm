import Mathlib

set_option linter.unusedSectionVars false

namespace Swarm

open FirstOrder FirstOrder.Language Finset

universe u

/-! ## Coordinate geometries and their concepts -/

/-- The relational first-order language having one `n`-ary relation symbol for each `n`-ary
relation in the family `𝓡` of relations on `M`, and no function or constant symbols. -/
def lang {M : Type u} (𝓡 : Set (Σ n : ℕ, Set (Fin n → M))) : FirstOrder.Language.{0, u} :=
  ⟨fun _ => Empty, fun n => {R : Set (Fin n → M) // (⟨n, R⟩ : Σ n : ℕ, Set (Fin n → M)) ∈ 𝓡}⟩

/-- The model `⟨M, 𝓡⟩`: every symbol of `lang 𝓡` is interpreted as the relation it stands for. -/
instance langStructure {M : Type u} (𝓡 : Set (Σ n : ℕ, Set (Fin n → M))) :
    (lang 𝓡).Structure M where
  funMap := fun f _ => Empty.elim f
  RelMap := fun R x => x ∈ R.1

/-- `Conc 𝓡` is the set of all concepts of the model `⟨M, 𝓡⟩`: all relations (of any finite arity)
on `M` that are first-order definable, without parameters, in `⟨M, 𝓡⟩`. -/
def Conc {M : Type u} (𝓡 : Set (Σ n : ℕ, Set (Fin n → M))) : Set (Σ n : ℕ, Set (Fin n → M)) :=
  {R | (∅ : Set M).Definable (lang 𝓡) R.2}

section Defs
variable (F : Type u) [Field F] [LinearOrder F] (d : ℕ)

/-- Betweenness on `F^d`: `Bw(p,q,r)` iff `q = p + t (r - p)` for some `t ∈ [0,1]`. -/
def Bw : Set (Fin 3 → (Fin d → F)) :=
  {v | ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ v 1 = v 0 + t • (v 2 - v 0)}

/-- Squared Euclidean distance on `F^d`. -/
def sqDist {F : Type u} [Field F] {d : ℕ} (p q : Fin d → F) : F := ∑ i, (p i - q i) ^ 2

/-- (Euclidean) congruence: `(p,q) ≅ (r,s)` iff `p,q` and `r,s` have equal squared distance. -/
def Cong : Set (Fin 4 → (Fin d → F)) :=
  {v | sqDist (v 0) (v 1) = sqDist (v 2) (v 3)}

variable [NeZero d]

/-- Congruence on simultaneity: `(p,q) ≅_S (r,s)` iff `(p,q) ≅ (r,s)`, `p S q` and `r S s`, where
`p S q` means that the time components (coordinate number `0` here) of `p`, `q` are equal. -/
def CongS : Set (Fin 4 → (Fin d → F)) :=
  {v | sqDist (v 0) (v 1) = sqDist (v 2) (v 3) ∧ v 0 0 = v 1 0 ∧ v 2 0 = v 3 0}

/-- `p Rest q` iff `p` and `q` have the same spatial components. -/
def Rest : Set (Fin 2 → (Fin d → F)) :=
  {v | ∀ i : Fin d, i ≠ 0 → v 0 i = v 1 i}

/-- Lightlike relatedness: `(p₁-q₁)² = (p₂-q₂)² + ... + (p_d-q_d)²` (time is coordinate `0`). -/
def Light : Set (Fin 2 → (Fin d → F)) :=
  {v | (v 0 0 - v 1 0) ^ 2 = ∑ i ∈ univ.erase (0 : Fin d), (v 0 i - v 1 i) ^ 2}

omit [NeZero d] in
/-- Ordered affine geometry `⟨F^d, Bw⟩`. -/
def OAff : Set (Σ n : ℕ, Set (Fin n → (Fin d → F))) := {⟨3, Bw F d⟩}

omit [NeZero d] in
/-- Euclidean geometry `⟨F^d, ≅, Bw⟩`. -/
def Eucl : Set (Σ n : ℕ, Set (Fin n → (Fin d → F))) := {⟨4, Cong F d⟩, ⟨3, Bw F d⟩}

/-- Relativistic spacetime `⟨F^d, λ, Bw⟩`. -/
def Rel : Set (Σ n : ℕ, Set (Fin n → (Fin d → F))) := {⟨2, Light F d⟩, ⟨3, Bw F d⟩}

/-- Galilean spacetime `⟨F^d, ≅_S, Bw⟩`. -/
def Gal : Set (Σ n : ℕ, Set (Fin n → (Fin d → F))) := {⟨4, CongS F d⟩, ⟨3, Bw F d⟩}

/-- Newtonian spacetime `⟨F^d, ≅_S, Bw, Rest⟩`. -/
def Newt : Set (Σ n : ℕ, Set (Fin n → (Fin d → F))) :=
  {⟨4, CongS F d⟩, ⟨3, Bw F d⟩, ⟨2, Rest F d⟩}

end Defs

/-- Problems 1-4 in Section 4 of J. Madarász, M. Stannett, G. Székely, *Definable coordinate
geometries over fields, part 2: applications*, arXiv:2507.10289, ask whether `Conc OAff` is a
proper subset of `Conc Newt ∩ Conc Rel`, of `Conc Gal ∩ Conc Rel`, of `Conc Eucl ∩ Conc Gal`, and of
`Conc Eucl ∩ Conc Newt`. The statement is that all four answers are negative, over every ordered
field `F` and in every dimension `d ≥ 2`. (Below, `conc_eq` shows moreover that all four
intersections are equal to `Conc OAff`.) -/
def Statement : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) [NeZero d], 2 ≤ d →
    ¬ (Conc (OAff F d) ⊂ Conc (Newt F d) ∩ Conc (Rel F d)) ∧
    ¬ (Conc (OAff F d) ⊂ Conc (Gal F d) ∩ Conc (Rel F d)) ∧
    ¬ (Conc (OAff F d) ⊂ Conc (Eucl F d) ∩ Conc (Gal F d)) ∧
    ¬ (Conc (OAff F d) ⊂ Conc (Eucl F d) ∩ Conc (Newt F d))

/-! ## General definability lemmas -/

section Gen
variable {M : Type u} {L : FirstOrder.Language.{0, u}} [L.Structure M] {A : Set M} {α : Type*}

theorem dAnd {P Q : (α → M) → Prop} (h : A.Definable L {v | P v}) (k : A.Definable L {v | Q v}) :
    A.Definable L {v | P v ∧ Q v} := h.inter k
theorem dOr {P Q : (α → M) → Prop} (h : A.Definable L {v | P v}) (k : A.Definable L {v | Q v}) :
    A.Definable L {v | P v ∨ Q v} := h.union k
theorem dNot {P : (α → M) → Prop} (h : A.Definable L {v | P v}) :
    A.Definable L {v | ¬ P v} := h.compl
theorem dEq (i j : α) : A.Definable L {v : α → M | v i = v j} :=
  ⟨(Term.var i).equal (Term.var j), by ext; simp⟩
theorem dConst (i : α) {a : M} (ha : a ∈ A) : A.Definable L {v : α → M | v i = a} :=
  (Set.Definable.singleton_of_mem L ha).preimage_comp (fun _ => i)
theorem dForallFin {ι : Type*} [Finite ι] {P : ι → (α → M) → Prop}
    (h : ∀ i, A.Definable L {v | P i v}) : A.Definable L {v | ∀ i, P i v} := by
  have := Set.definable_iInter_of_finite h
  convert this using 1; ext; simp
theorem dExistsFin {ι : Type*} [Finite ι] {P : ι → (α → M) → Prop}
    (h : ∀ i, A.Definable L {v | P i v}) : A.Definable L {v | ∃ i, P i v} := by
  have := Set.definable_iUnion_of_finite h
  convert this using 1; ext; simp
theorem dExs {β : Type} [Finite β] {P : (α → M) → (β → M) → Prop}
    (h : A.Definable L {v : α ⊕ β → M | P (fun a => v (.inl a)) (fun b => v (.inr b))}) :
    A.Definable L {v | ∃ x, P v x} := h.exists_of_finite
theorem dEx {P : (α → M) → M → Prop}
    (h : A.Definable L {v : α ⊕ Unit → M | P (fun a => v (.inl a)) (v (.inr ()))}) :
    A.Definable L {v | ∃ x, P v x} := by
  have := dExs (P := fun v (x : Unit → M) => P v (x ())) h
  convert this using 1
  ext v
  exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩, fun ⟨x, hx⟩ => ⟨x (), hx⟩⟩
theorem dAll {P : (α → M) → M → Prop}
    (h : A.Definable L {v : α ⊕ Unit → M | P (fun a => v (.inl a)) (v (.inr ()))}) :
    A.Definable L {v | ∀ x, P v x} := by
  have := dNot (dEx (P := fun v x => ¬ P v x) (dNot h))
  convert this using 1
  ext v; simp

end Gen

section Lang
variable {M : Type u}

/-- If the basic relations of `𝓡` are definable in `L`, so are all relations definable in `𝓡`. -/
theorem definable_trans {𝓡 : Set (Σ n : ℕ, Set (Fin n → M))} {L : FirstOrder.Language.{0, u}} [L.Structure M]
    {A : Set M} (h : ∀ Q ∈ 𝓡, A.Definable L Q.2) {n : ℕ} {R : Set (Fin n → M)}
    (hR : (∅ : Set M).Definable (lang 𝓡) R) : A.Definable L R := by
  rw [Set.empty_definable_iff] at hR
  obtain ⟨φ, rfl⟩ := hR
  have tv : ∀ {β : Type} (t : (lang 𝓡).Term β), ∃ x, t = Term.var x := by
    intro β t
    cases t with
    | var x => exact ⟨x, rfl⟩
    | func f _ => exact Empty.elim f
  have key : ∀ (m : ℕ) (ψ : (lang 𝓡).BoundedFormula (Fin n) m),
      A.Definable L {v : Fin n ⊕ Fin m → M | ψ.Realize (fun a => v (.inl a)) (fun b => v (.inr b))} := by
    intro m ψ
    induction ψ with
    | falsum => exact Set.definable_empty
    | equal t₁ t₂ =>
      obtain ⟨x, rfl⟩ := tv t₁
      obtain ⟨y, rfl⟩ := tv t₂
      have := dEq (M := M) (L := L) (A := A) x y
      convert this using 1
      ext v
      rcases x with x | x <;> rcases y with y | y <;> simp [BoundedFormula.Realize]
    | rel Q ts =>
      choose f hf using fun i => tv (ts i)
      have := (h _ Q.2).preimage_comp f
      convert this using 1
      ext v
      have : (fun i => (ts i).realize (Sum.elim (fun a => v (.inl a)) (fun b => v (.inr b)))) = v ∘ f := by
        funext i
        rw [hf i]
        rcases hx : f i with x | x <;> simp [hx]
      simp only [Set.mem_ofPred_eq, BoundedFormula.Realize, this]
      rfl
    | imp f₁ f₂ h₁ h₂ =>
      have := dOr (dNot h₁) h₂
      convert this using 1
      ext v
      simp only [Set.mem_ofPred_eq, BoundedFormula.realize_imp]
      tauto
    | @all k f ih =>
      have := dAll (P := fun (v : Fin n ⊕ Fin k → M) x =>
        f.Realize (fun a => v (.inl a)) (Fin.snoc (fun b => v (.inr b)) x)) (A := A) (L := L) (by
          have := ih.preimage_comp (Sum.elim (fun a => .inl (.inl a))
            (Fin.lastCases (.inr ()) (fun b => .inl (.inr b))) :
              Fin n ⊕ Fin (k+1) → (Fin n ⊕ Fin k) ⊕ Unit)
          convert this using 1
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          apply iff_of_eq
          congr 1
          funext b
          refine Fin.lastCases ?_ (fun b => ?_) b <;> simp)
      exact this
  have := (key 0 φ).preimage_comp (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n)
  convert this using 1
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Formula.Realize]
  apply iff_of_eq
  congr 1
  funext b; exact b.elim0

/-- Formulas are preserved by permutations that respect the basic relations. -/
theorem realize_auto {𝓡 : Set (Σ n : ℕ, Set (Fin n → M))} (g : M ≃ M)
    (h : ∀ Q ∈ 𝓡, ∀ v : Fin Q.1 → M, (fun i => g (v i)) ∈ Q.2 ↔ v ∈ Q.2) {α : Type*}
    (φ : (lang 𝓡).Formula α) (v : α → M) : φ.Realize (fun i => g (v i)) ↔ φ.Realize v := by
  let e : M ≃[lang 𝓡] M :=
    { g with
      map_fun' := fun f _ => Empty.elim f
      map_rel' := fun Q x => h _ Q.2 x }
  exact StrongHomClass.realize_formula e φ

/-- The basic relations of a model are definable in it. -/
theorem def_basic {𝓡 : Set (Σ n : ℕ, Set (Fin n → M))} {Q : Σ n : ℕ, Set (Fin n → M)}
    (hQ : Q ∈ 𝓡) : (∅ : Set M).Definable (lang 𝓡) Q.2 := by
  rw [Set.empty_definable_iff]
  let r : (lang 𝓡).Relations Q.1 := ⟨Q.2, hQ⟩
  refine ⟨r.formula (fun i => Term.var i), ?_⟩
  ext v
  exact (Formula.realize_rel (L := lang 𝓡) (M := M) (R := r) (ts := fun i => Term.var i)
    (v := v)).symm

theorem conc_mono {𝓡 𝓢 : Set (Σ n : ℕ, Set (Fin n → M))} (h : 𝓡 ⊆ 𝓢) : Conc 𝓡 ⊆ Conc 𝓢 :=
  fun _ hR => definable_trans (fun _ hQ => def_basic (h hQ)) hR

end Lang
/-! ## Affine geometry defined from betweenness -/

section Geo
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}

/-- `z` lies on the line through the distinct points `a`, `b`. -/
def Ln (a b z : Fin d → F) : Prop := a ≠ b ∧ ∃ t : F, z = a + t • (b - a)

theorem ln_iff (a b z : Fin d → F) : Ln a b z ↔
    a ≠ b ∧ (![a, b, z] ∈ Bw F d ∨ ![a, z, b] ∈ Bw F d ∨ ![z, a, b] ∈ Bw F d) := by
  unfold Ln
  refine and_congr_right fun hab => ?_
  simp only [Bw, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨t, rfl⟩
    rcases lt_or_ge t 0 with h | h
    · right; right
      have h1 : (1 - t) ≠ 0 := by linarith
      refine ⟨-t / (1 - t), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    · rcases le_or_gt t 1 with h' | h'
      · exact Or.inr (Or.inl ⟨t, h, h', rfl⟩)
      · left
        have h1 : t ≠ 0 := by linarith
        refine ⟨1 / t, by positivity, (div_le_one (by linarith)).2 (by linarith), ?_⟩
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
        ring
  · rintro (⟨t, -, -, h⟩ | ⟨t, -, -, h⟩ | ⟨t, -, -, h⟩)
    · have h1 : t ≠ 0 := by rintro rfl; apply hab; simp [h]
      refine ⟨1 / t, ?_⟩
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      field_simp
      linear_combination -this
    · exact ⟨t, h⟩
    · have h1 : 1 - t ≠ 0 := by
        intro h0
        obtain rfl : t = 1 := by linarith
        apply hab; simp [h]
      refine ⟨-t / (1 - t), ?_⟩
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      field_simp
      linear_combination -this

/-- `a, b, c, e` are the vertices of a nondegenerate parallelogram (first-order description). -/
def Par (a b c e : Fin d → F) : Prop :=
  a ≠ b ∧ ¬ Ln a b c ∧ c ≠ e ∧ b ≠ e ∧ (¬ ∃ z, Ln a b z ∧ Ln c e z) ∧ (¬ ∃ z, Ln a c z ∧ Ln b e z) ∧
    ∃ g, Ln a e g ∧ Ln b c g

theorem par_iff (a b c e : Fin d → F) : Par a b c e ↔ a ≠ b ∧ ¬ Ln a b c ∧ e = b + c - a := by
  constructor
  · rintro ⟨hab, hc, hce, hbe, h1, h2, g, ⟨hae, u, hu⟩, hbc, w, hw⟩
    refine ⟨hab, hc, ?_⟩
    have hac : a ≠ c := by rintro rfl; exact hc ⟨hab, 0, by simp⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      have hw0 : w ≠ 0 := by
        rintro rfl
        apply hab
        have := hu.symm.trans hw
        simpa using this
      apply hc
      refine ⟨hab, 1 - 1 / w, ?_⟩
      funext i
      have := congrFun (hu.symm.trans hw) i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      field_simp
      linear_combination -this
    have he : e = a + ((1 - w) / u) • (b - a) + (w / u) • (c - a) := by
      funext i
      have := congrFun (hu.symm.trans hw) i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      field_simp
      linear_combination this
    generalize (1 - w) / u = s at he
    generalize w / u = r at he
    have hr : r = 1 := by
      by_contra hr
      have hr' : 1 - r ≠ 0 := fun h => hr (by linarith)
      apply h1
      refine ⟨a + (s / (1 - r)) • (b - a), ⟨hab, _, rfl⟩, hce, 1 / (1 - r), ?_⟩
      rw [he]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    have hs : s = 1 := by
      by_contra hs
      have hs' : 1 - s ≠ 0 := fun h => hs (by linarith)
      apply h2
      refine ⟨a + (r / (1 - s)) • (c - a), ⟨hac, _, rfl⟩, hbe, 1 / (1 - s), ?_⟩
      rw [he]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [he, hr, hs]
    module
  · rintro ⟨hab, hc, rfl⟩
    have hac : a ≠ c := by rintro rfl; exact hc ⟨hab, 0, by simp⟩
    have hbc : b ≠ c := by rintro rfl; exact hc ⟨hab, 1, by simp⟩
    have hv : ∀ s r : F, s • (b - a) + r • (c - a) = 0 → r = 0 := by
      intro s r h
      by_contra hr
      apply hc
      refine ⟨hab, -s / r, ?_⟩
      funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      field_simp
      linear_combination this
    have hv' : ∀ s r : F, s • (b - a) + r • (c - a) = 0 → s = 0 := by
      intro s r h
      have := hv s r h
      subst this
      simp only [zero_smul, add_zero, smul_eq_zero, sub_eq_zero] at h
      exact h.resolve_right (Ne.symm hab)
    refine ⟨hab, hc, ?_, ?_, ?_, ?_, a + (1 / 2 : F) • (b + c - a - a), ⟨?_, _, rfl⟩, hbc, 1 / 2, ?_⟩
    · intro h
      apply hab
      have : b - a = 0 := by
        have := sub_eq_zero.2 h.symm
        rw [← this]; abel
      exact (sub_eq_zero.1 this).symm
    · intro h
      apply hac
      have : c - a = 0 := by
        have := sub_eq_zero.2 h.symm
        rw [← this]; abel
      exact (sub_eq_zero.1 this).symm
    · rintro ⟨z, ⟨-, t, h⟩, -, t', h'⟩
      have := hv (t - t') (-1) (by
        have := sub_eq_zero.2 (h.symm.trans h')
        rw [← this]; module)
      norm_num at this
    · rintro ⟨z, ⟨-, t, h⟩, -, t', h'⟩
      have := hv' (-1) (t - t') (by
        have := sub_eq_zero.2 (h.symm.trans h')
        rw [← this]; module)
      norm_num at this
    · intro h
      have := hv 1 1 (by
        have := sub_eq_zero.2 h.symm
        rw [← this]; module)
      norm_num at this
    · funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring

theorem exists_off [NeZero d] (hd : 2 ≤ d) (a c w : Fin d → F) :
    ∃ p, (∀ t : F, p ≠ a + t • w) ∧ ∀ t : F, p ≠ c + t • w := by
  obtain ⟨x, hx⟩ : ∃ x : Fin d → F, ∀ t : F, x ≠ t • w := by
    by_contra hcon
    push Not at hcon
    let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    obtain ⟨s, hs⟩ := hcon (Pi.single i 1)
    obtain ⟨t, ht⟩ := hcon (Pi.single j 1)
    have e1 := congrFun hs i
    have e2 := congrFun hs j
    have e3 := congrFun ht i
    have e4 := congrFun ht j
    simp [hij, hij.symm] at e1 e2 e3 e4
    rcases e2 with h | h <;> simp [h] at e1 e4
  have hx' : ∀ r t : F, r ≠ 0 → r • x ≠ t • w := by
    intro r t hr h
    apply hx (r⁻¹ * t)
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hr, one_smul]
  by_cases h1 : ∃ t : F, a + x = c + t • w
  · obtain ⟨t, ht⟩ := h1
    refine ⟨a + (2 : F) • x, fun s h => hx' 2 s two_ne_zero (add_left_cancel h), fun s h => ?_⟩
    apply hx (s - t)
    have := congrArg₂ (· - ·) h ht
    calc x = a + (2 : F) • x - (a + x) := by module
      _ = _ := this
      _ = _ := by module
  · push Not at h1
    exact ⟨a + x, fun s h => hx s (add_left_cancel h), h1⟩

theorem eqv_iff [NeZero d] (hd : 2 ≤ d) (a b c e : Fin d → F) : e - c = b - a ↔
    (a = b ∧ c = e) ∨ ∃ p q, Par a b p q ∧ Par c e p q := by
  constructor
  · intro h
    by_cases hab : a = b
    · left
      refine ⟨hab, ?_⟩
      rw [hab, sub_self, sub_eq_zero] at h
      exact h.symm
    · right
      obtain ⟨p, h1, h2⟩ := exists_off hd a c (b - a)
      have hce : c ≠ e := by
        rintro rfl
        rw [sub_self] at h
        exact hab (sub_eq_zero.1 h.symm).symm
      refine ⟨p, b + p - a, (par_iff _ _ _ _).2 ⟨hab, fun h => ?_, rfl⟩,
        (par_iff _ _ _ _).2 ⟨hce, fun h' => ?_, ?_⟩⟩
      · obtain ⟨-, t, ht⟩ := h
        exact h1 t ht
      · obtain ⟨-, t, ht⟩ := h'
        rw [h] at ht
        exact h2 t ht
      · have : e = c + (b - a) := by rw [← h]; abel
        rw [this]; abel
  · rintro (⟨rfl, rfl⟩ | ⟨p, q, h1, h2⟩)
    · simp
    · have h1 := ((par_iff _ _ _ _).1 h1).2.2
      have h2 := ((par_iff _ _ _ _).1 h2).2.2
      have := h1.symm.trans h2
      rw [add_sub_right_comm, add_sub_right_comm] at this
      exact (add_right_cancel this).symm

/-- The standard basis vector. -/
def e (i : Fin d) : Fin d → F := Pi.single i 1

theorem e_apply (i j : Fin d) : (e i : Fin d → F) j = if j = i then 1 else 0 := by
  simp [e, Pi.single_apply]

theorem e_smul_inj (i : Fin d) {s t : F} (h : s • (e i : Fin d → F) = t • e i) : s = t := by
  have := congrFun h i
  simpa [e_apply] using this

theorem e_ne (i : Fin d) : (0 : Fin d → F) ≠ e i := by
  intro h
  have := congrFun h i
  simp [e_apply] at this

theorem ln_e (i : Fin d) (z : Fin d → F) : Ln 0 (e i) z ↔ ∃ t : F, z = t • e i := by
  simp [Ln, e_ne]

/-- Multiplication: `w = s e₀`, `x = t eᵢ`, `z = (s t) eᵢ`. -/
def MulRel [NeZero d] (i : Fin d) (w x z : Fin d → F) : Prop :=
  ∃ s t : F, w = s • e 0 ∧ x = t • e i ∧ z = (s * t) • e i

theorem mulRel_iff [NeZero d] {i : Fin d} (hi : i ≠ 0) (w x z : Fin d → F) : MulRel i w x z ↔
    Ln 0 (e 0) w ∧ Ln 0 (e i) x ∧ Ln 0 (e i) z ∧ ∃ q, q - w = x - e 0 ∧ Ln w q z := by
  simp only [ln_e]
  constructor
  · rintro ⟨s, t, rfl, rfl, rfl⟩
    refine ⟨⟨s, rfl⟩, ⟨t, rfl⟩, ⟨_, rfl⟩, s • e 0 + (t • e i - e 0), by abel, ?_, s, ?_⟩
    · intro h
      have := congrFun h 0
      simp [e_apply, hi.symm] at this
    · module
  · rintro ⟨⟨s, rfl⟩, ⟨t, rfl⟩, ⟨r, rfl⟩, q, hq, -, ρ, h⟩
    refine ⟨s, t, rfl, rfl, ?_⟩
    rw [hq] at h
    have h0 := congrFun h 0
    have h1 := congrFun h i
    simp [e_apply, hi, hi.symm] at h0 h1
    have : ρ = s := by linear_combination h0
    rw [h1, this]

/-! ## Definability over `⟨F^d, Bw⟩` -/

local notation "LB" => lang (OAff F d)

variable {α : Type} {A : Set (Fin d → F)}

theorem dBw (i j k : α) : A.Definable LB {v | ![v i, v j, v k] ∈ Bw F d} := by
  have : (∅ : Set (Fin d → F)).Definable LB (Bw F d) :=
    def_basic (Q := ⟨3, Bw F d⟩) (Set.mem_singleton _)
  have := (this.mono (Set.empty_subset A)).preimage_comp ![i, j, k]
  convert this using 1
  ext v
  have h : v ∘ ![i, j, k] = ![v i, v j, v k] := by
    funext x; fin_cases x <;> rfl
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, h]

theorem dLn (i j k : α) : A.Definable LB {v | Ln (v i) (v j) (v k)} := by
  simp only [ln_iff]
  exact dAnd (dNot (dEq _ _)) (dOr (dBw _ _ _) (dOr (dBw _ _ _) (dBw _ _ _)))

theorem dPar (i j k l : α) : A.Definable LB {v | Par (v i) (v j) (v k) (v l)} := by
  unfold Par
  exact dAnd (dNot (dEq _ _)) (dAnd (dNot (dLn _ _ _)) (dAnd (dNot (dEq _ _)) (dAnd (dNot (dEq _ _))
    (dAnd (dNot (dEx (dAnd (dLn _ _ _) (dLn _ _ _)))) (dAnd (dNot (dEx (dAnd (dLn _ _ _) (dLn _ _ _))))
      (dEx (dAnd (dLn _ _ _) (dLn _ _ _))))))))

variable [NeZero d]

theorem dEqv (hd : 2 ≤ d) (i j k l : α) : A.Definable LB {v | v l - v k = v j - v i} := by
  simp only [eqv_iff hd]
  exact dOr (dAnd (dEq _ _) (dEq _ _)) (dEx (dEx (dAnd (dPar _ _ _ _) (dPar _ _ _ _))))

/-- The points of the standard frame. -/
def S : Set (Fin d → F) := insert 0 (Set.range e)

theorem zero_mem_S : (0 : Fin d → F) ∈ (S : Set (Fin d → F)) := Set.mem_insert _ _
theorem e_mem_S (i : Fin d) : (e i : Fin d → F) ∈ (S : Set (Fin d → F)) :=
  Set.mem_insert_of_mem _ ⟨i, rfl⟩

local notation "Def" => Set.Definable (S : Set (Fin d → F)) LB

theorem dLnE (i : Fin d) (a : α) : Def {v | Ln 0 (e i) (v a)} := by
  have : Def {v : α → Fin d → F | ∃ o x, o = 0 ∧ x = e i ∧ Ln o x (v a)} :=
    dEx (dEx (dAnd (dConst _ zero_mem_S) (dAnd (dConst _ (e_mem_S i)) (dLn _ _ _))))
  simpa using this

theorem dMulRel (hd : 2 ≤ d) {i : Fin d} (hi : i ≠ 0) (a b c : α) :
    Def {v | MulRel i (v a) (v b) (v c)} := by
  simp only [mulRel_iff hi]
  refine dAnd (dLnE _ _) (dAnd (dLnE _ _) (dAnd (dLnE _ _) (dEx (dAnd ?_ (dLn _ _ _)))))
  have : Def {v : α ⊕ Unit → Fin d → F | ∃ x, x = e 0 ∧ v (.inr ()) - v (.inl a) = v (.inl b) - x} :=
    dEx (dAnd (dConst _ (e_mem_S 0)) (dEqv hd _ _ _ _))
  simpa using this

theorem dAdd (hd : 2 ≤ d) (a b c : α) : Def {v | v c = v a + v b} := by
  have : Def {v : α → Fin d → F | ∃ o, o = 0 ∧ v c - v a = v b - o} :=
    dEx (dAnd (dConst _ zero_mem_S) (dEqv hd _ _ _ _))
  convert this using 1
  ext v
  simp [sub_eq_iff_eq_add, add_comm]

theorem dSum (hd : 2 ≤ d) (s : Finset (Fin d)) :
    Def {v : Fin d ⊕ Unit → Fin d → F | v (.inr ()) = ∑ j ∈ s, v (.inl j)} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dConst (Sum.inr () : Fin d ⊕ Unit) zero_mem_S
  | insert j s hj ih =>
    have : Def {v : Fin d ⊕ Unit → Fin d → F | ∃ x, x = ∑ j ∈ s, v (.inl j) ∧
        v (.inr ()) = v (.inl j) + x} :=
      dEx (dAnd (ih.preimage_comp (Sum.elim (fun j => .inl (.inl j)) (fun _ => .inr ()) :
          Fin d ⊕ Unit → (Fin d ⊕ Unit) ⊕ Unit))
        (dAdd hd _ _ _))
    simpa [Finset.sum_insert hj] using this

/-- `g` is a definable `F`-valued function of tuples of points. -/
def DS (g : (α → Fin d → F) → F) : Prop :=
  Def {v : α ⊕ Unit → Fin d → F | v (.inr ()) = g (fun a => v (.inl a)) • e 0}

theorem DS.lift {g : (α → Fin d → F) → F} (h : DS g) {β : Type} (f : α → β) (b : β) :
    Def {v : β → Fin d → F | v b = g (fun a => v (f a)) • e 0} :=
  h.preimage_comp (Sum.elim f (fun _ => b))

theorem DS.eq {g h : (α → Fin d → F) → F} (hg : DS g) (hh : DS h) : Def {v | g v = h v} := by
  have : Def {v : α → Fin d → F | ∃ x, x = g v • e 0 ∧ x = h v • e 0} := dEx (dAnd hg hh)
  convert this using 1
  ext v
  simp only [Set.mem_ofPred_eq, exists_eq_left]
  exact ⟨fun h => by rw [h], e_smul_inj 0⟩

theorem DS.zero : DS (F := F) (d := d) (α := α) (fun _ => 0) := by
  unfold DS
  simpa using dConst (Sum.inr () : α ⊕ Unit) zero_mem_S

theorem DS.add (hd : 2 ≤ d) {g h : (α → Fin d → F) → F} (hg : DS g) (hh : DS h) :
    DS (fun v => g v + h v) := by
  have : Def {v : α ⊕ Unit → Fin d → F | ∃ x y, x = g (fun a => v (.inl a)) • e 0 ∧
      y = h (fun a => v (.inl a)) • e 0 ∧ v (.inr ()) = x + y} :=
    dEx (dEx (dAnd (hg.lift _ _) (dAnd (hh.lift _ _) (dAdd hd _ _ _))))
  unfold DS
  simpa [add_smul] using this

theorem DS.sub (hd : 2 ≤ d) {g h : (α → Fin d → F) → F} (hg : DS g) (hh : DS h) :
    DS (fun v => g v - h v) := by
  have : Def {v : α ⊕ Unit → Fin d → F | ∃ x y, x = g (fun a => v (.inl a)) • e 0 ∧
      y = h (fun a => v (.inl a)) • e 0 ∧ x = v (.inr ()) + y} :=
    dEx (dEx (dAnd (hg.lift _ _) (dAnd (hh.lift _ _) (dAdd hd _ _ _))))
  unfold DS
  convert this using 1
  ext v
  simp [sub_smul, eq_sub_iff_add_eq, eq_comm]

theorem mulRel_smul {i : Fin d} (s t : F) (z : Fin d → F) :
    MulRel i (s • e 0) (t • e i) z ↔ z = (s * t) • e i := by
  constructor
  · rintro ⟨s', t', h1, h2, rfl⟩
    rw [e_smul_inj 0 h1, e_smul_inj i h2]
  · rintro rfl
    exact ⟨s, t, rfl, rfl, rfl⟩

theorem mulRel_e {i : Fin d} (s : F) (w : Fin d → F) :
    MulRel i w (e i) (s • e i) ↔ w = s • e 0 := by
  constructor
  · rintro ⟨s', t', rfl, h2, h3⟩
    have h2 : (1 : F) • (e i : Fin d → F) = t' • e i := by rw [one_smul]; exact h2
    rw [e_smul_inj i h3, ← e_smul_inj i h2, mul_one]
  · rintro rfl
    exact ⟨s, 1, rfl, by simp, by simp⟩

theorem DS.mul (hd : 2 ≤ d) {g h : (α → Fin d → F) → F} (hg : DS g) (hh : DS h) :
    DS (fun v => g v * h v) := by
  let i : Fin d := ⟨1, by omega⟩
  have hi : i ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [i] at this
  have : Def {v : α ⊕ Unit → Fin d → F | ∃ x y b y' z, x = g (fun a => v (.inl a)) • e 0 ∧
      y = h (fun a => v (.inl a)) • e 0 ∧ b = e i ∧ MulRel i y b y' ∧ MulRel i x y' z ∧
      MulRel i (v (.inr ())) b z} :=
    dEx (dEx (dEx (dEx (dEx (dAnd (hg.lift _ _) (dAnd (hh.lift _ _) (dAnd (dConst _ (e_mem_S i))
      (dAnd (dMulRel hd hi _ _ _) (dAnd (dMulRel hd hi _ _ _) (dMulRel hd hi _ _ _))))))))))
  unfold DS
  convert this using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    exact ⟨_, _, _, h (fun a => v (.inl a)) • e i, _, rfl, rfl, rfl,
      ⟨_, 1, rfl, by simp, by simp⟩, (mulRel_smul _ _ _).2 rfl, (mulRel_e _ _).2 hv⟩
  · rintro ⟨x, y, b, y', z, rfl, rfl, rfl, h1, h2, h3⟩
    have h1 : y' = h (fun a => v (.inl a)) • e i := by
      have := (mulRel_smul (i := i) (h (fun a => v (.inl a))) 1 y').1 (by rwa [one_smul])
      rwa [mul_one] at this
    subst h1
    rw [mulRel_smul] at h2
    subst h2
    exact (mulRel_e _ _).1 h3

theorem DS.sum (hd : 2 ≤ d) {ι : Type*} (s : Finset ι) {g : ι → (α → Fin d → F) → F}
    (hg : ∀ i, DS (g i)) : DS (fun v => ∑ i ∈ s, g i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DS.zero
  | insert j s hj ih => simpa [Finset.sum_insert hj] using (hg j).add hd ih

theorem DS.coord (hd : 2 ≤ d) (a : α) (i : Fin d) :
    DS (F := F) (d := d) (fun v : α → Fin d → F => v a i) := by
  have key : ∀ x : Fin d → F, x = ∑ j, x j • e j := by
    intro x; funext k; simp [e_apply]
  have key2 : ∀ (x : Fin d → F) (w : Fin d → Fin d → F), (∀ j, Ln 0 (e j) (w j)) → x = ∑ j, w j →
      ∀ j, w j = x j • e j := by
    intro x w hw hx j
    choose t ht using fun j => (ln_e j _).1 (hw j)
    have : x j = t j := by
      rw [hx]; simp [ht, e_apply]
    rw [this, ht]
  have base : Def {v : (α ⊕ Unit) ⊕ Fin d → Fin d → F | (∀ j, Ln 0 (e j) (v (.inr j))) ∧
      v (.inl (.inl a)) = ∑ j, v (.inr j)} :=
    dAnd (dForallFin fun j => dLnE _ _)
      ((dSum hd univ).preimage_comp (Sum.elim (fun j => .inr j) (fun _ => .inl (.inl a)) :
        Fin d ⊕ Unit → (α ⊕ Unit) ⊕ Fin d))
  by_cases hi : i = 0
  · subst hi
    have : Def {v : α ⊕ Unit → Fin d → F | ∃ w : Fin d → Fin d → F, ((∀ j, Ln 0 (e j) (w j)) ∧
        v (.inl a) = ∑ j, w j) ∧ v (.inr ()) = w 0} := dExs (dAnd base (dEq _ _))
    unfold DS
    convert this using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun j => v (.inl a) j • e j, ⟨fun j => (ln_e _ _).2 ⟨_, rfl⟩, key _⟩, h⟩
    · rintro ⟨w, ⟨h1, h2⟩, h3⟩
      rw [h3, key2 _ w h1 h2]
  · have : Def {v : α ⊕ Unit → Fin d → F | ∃ w : Fin d → Fin d → F, ((∀ j, Ln 0 (e j) (w j)) ∧
        v (.inl a) = ∑ j, w j) ∧ ∃ x, x = e i ∧ MulRel i (v (.inr ())) x (w i)} :=
      dExs (dAnd base (dEx (dAnd (dConst _ (e_mem_S i)) (dMulRel hd hi _ _ _))))
    unfold DS
    convert this using 1
    ext v
    simp only [Set.mem_ofPred_eq, exists_eq_left]
    constructor
    · intro h
      exact ⟨fun j => v (.inl a) j • e j, ⟨fun j => (ln_e _ _).2 ⟨_, rfl⟩, key _⟩,
        (mulRel_e _ _).2 h⟩
    · rintro ⟨w, ⟨h1, h2⟩, h3⟩
      rw [key2 _ w h1 h2] at h3
      exact (mulRel_e _ _).1 h3

theorem dSq (hd : 2 ≤ d) (a b : α) (i : Fin d) :
    DS (F := F) (d := d) (fun v : α → Fin d → F => (v a i - v b i) ^ 2) := by
  simp only [pow_two]
  exact ((DS.coord hd a i).sub hd (DS.coord hd b i)).mul hd ((DS.coord hd a i).sub hd (DS.coord hd b i))

theorem def_Cong (hd : 2 ≤ d) : Def (Cong F d) :=
  (DS.sum hd _ fun i => dSq hd 0 1 i).eq (DS.sum hd _ fun i => dSq hd 2 3 i)

theorem def_CongS (hd : 2 ≤ d) : Def (CongS F d) :=
  dAnd (def_Cong hd) (dAnd ((DS.coord hd 0 0).eq (DS.coord hd 1 0))
    ((DS.coord hd 2 0).eq (DS.coord hd 3 0)))

theorem def_Rest (hd : 2 ≤ d) : Def (Rest F d) := by
  have : Def {v : Fin 2 → Fin d → F | ∀ i : {i : Fin d // i ≠ 0}, v 0 i = v 1 i} :=
    dForallFin fun i => (DS.coord hd 0 _).eq (DS.coord hd 1 _)
  convert this using 1
  ext v
  simp [Rest]

theorem def_Light (hd : 2 ≤ d) : Def (Light F d) :=
  (dSq hd 0 1 0).eq (DS.sum hd _ fun i => dSq hd 0 1 i)

theorem def_Bw : Def (Bw F d) := by
  have := dBw (F := F) (d := d) (A := S) (0 : Fin 3) 1 2
  convert this using 1
  ext v
  have h : v = ![v 0, v 1, v 2] := by
    funext x; fin_cases x <;> rfl
  change v ∈ Bw F d ↔ ![v 0, v 1, v 2] ∈ Bw F d
  rw [← h]

/-! ## Eliminating the parameters by quantifying over all affine frames -/

/-- Affine transformations. -/
def IsAff (g : (Fin d → F) → (Fin d → F)) : Prop :=
  ∃ (T : (Fin d → F) →ₗ[F] (Fin d → F)) (c : Fin d → F), Function.Bijective T ∧ ∀ x, g x = T x + c

theorem IsAff.bij {g : (Fin d → F) → (Fin d → F)} (h : IsAff g) : Function.Bijective g := by
  obtain ⟨T, c, hT, hg⟩ := h
  have : g = (Equiv.addRight c) ∘ T := by funext x; simp [hg]
  rw [this]
  exact (Equiv.addRight c).bijective.comp hT

theorem bw_aff {g : (Fin d → F) → (Fin d → F)} (h : IsAff g) (v : Fin 3 → Fin d → F) :
    (fun i => g (v i)) ∈ Bw F d ↔ v ∈ Bw F d := by
  obtain ⟨T, c, hT, hg⟩ := h
  simp only [Bw, Set.mem_ofPred_eq, hg]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  have : T (v 0) + c + t • (T (v 2) + c - (T (v 0) + c)) = T (v 0 + t • (v 2 - v 0)) + c := by
    simp only [map_add, map_smul, map_sub]; module
  rw [this, add_left_inj, hT.1.eq_iff]

/-- Points obtained from the family `y` by at most `k` steps of drawing lines. -/
def X {ι : Type*} : ℕ → (ι → Fin d → F) → (Fin d → F) → Prop
  | 0, y, z => ∃ s, z = y s
  | k + 1, y, z => ∃ a b, X k y a ∧ X k y b ∧ (z = a ∨ Ln a b z)

theorem dX {ι : Type} [Finite ι] (k : ℕ) :
    A.Definable LB {v : ι ⊕ Unit → Fin d → F | X k (fun s => v (.inl s)) (v (.inr ()))} := by
  induction k with
  | zero => exact dExistsFin fun s => dEq _ _
  | succ k ih =>
    unfold X
    refine dEx (dEx (dAnd ?_ (dAnd ?_ (dOr (dEq _ _) (dLn _ _ _)))))
    · exact ih.preimage_comp (Sum.elim (fun s => .inl (.inl (.inl s))) (fun _ => .inl (.inr ())) :
        ι ⊕ Unit → ((ι ⊕ Unit) ⊕ Unit) ⊕ Unit)
    · exact ih.preimage_comp (Sum.elim (fun s => .inl (.inl (.inl s))) (fun _ => .inr ()) :
        ι ⊕ Unit → ((ι ⊕ Unit) ⊕ Unit) ⊕ Unit)

theorem X_succ {ι : Type*} {k : ℕ} {y : ι → Fin d → F} {z : Fin d → F} (h : X k y z) :
    X (k + 1) y z := ⟨z, z, h, h, Or.inl rfl⟩

/-- The standard frame, as a family of points indexed by `Option (Fin d)`. -/
def std : Option (Fin d) → Fin d → F := fun o => o.elim 0 e

theorem X_std_aux (s : Finset (Fin d)) : ∀ c : Fin d → F,
    X (s.card + 1) (std (F := F) (d := d)) (∑ i ∈ s, c i • e i) := by
  classical
  have h0 : ∀ k, X k (std (F := F) (d := d)) 0 := by
    intro k
    induction k with
    | zero => exact ⟨none, rfl⟩
    | succ k ih => exact X_succ ih
  have h1 : ∀ k (j : Fin d) (t : F), X (k + 1) (std (F := F) (d := d)) (t • e j) := by
    intro k j t
    induction k with
    | zero => exact ⟨0, e j, ⟨none, rfl⟩, ⟨some j, rfl⟩, Or.inr ((ln_e _ _).2 ⟨t, rfl⟩)⟩
    | succ k ih => exact X_succ ih
  induction s using Finset.induction_on with
  | empty => intro c; simpa using h0 _
  | insert j s hj ih =>
    intro c
    rw [Finset.card_insert_of_notMem hj, Finset.sum_insert hj]
    refine ⟨_, _, ih (fun i => 2 * c i), h1 _ j (2 * c j), ?_⟩
    have e1 : ∑ i ∈ s, (2 * c i) • (e i : Fin d → F) = (2 : F) • ∑ i ∈ s, c i • e i := by
      rw [Finset.smul_sum]; simp only [mul_smul]
    rw [e1]
    by_cases h : (2 : F) • ∑ i ∈ s, c i • e i = (2 * c j) • (e j : Fin d → F)
    · left
      rw [mul_smul] at h
      have := smul_right_injective (Fin d → F) (two_ne_zero (α := F)) h
      rw [← this, two_smul]
    · right
      refine ⟨h, 1 / 2, ?_⟩
      module

theorem X_std (z : Fin d → F) : X (d + 1) (std (F := F) (d := d)) z := by
  have := X_std_aux (univ : Finset (Fin d)) z
  rw [Finset.card_univ, Fintype.card_fin] at this
  convert this using 1
  funext k; simp [e_apply]

/-- A family satisfying the first-order frame condition is an affine image of the standard one. -/
theorem frame {y : Option (Fin d) → Fin d → F} (h : ∀ z, X (d + 1) y z) :
    ∃ g, IsAff g ∧ y = fun o => g (std o) := by
  let T : (Fin d → F) →ₗ[F] (Fin d → F) :=
    ∑ i, (LinearMap.proj i : (Fin d → F) →ₗ[F] F).smulRight (y (some i) - y none)
  have hTe : ∀ i, T (e i) = y (some i) - y none := by
    intro i
    simp [T, LinearMap.sum_apply, e_apply]
  have hy : ∀ o, y o = T (std o) + y none := by
    rintro (_ | i)
    · simp [std]
    · simp [std, hTe]
  have hX : ∀ k z, X k y z → ∃ x, z = T x + y none := by
    intro k
    induction k with
    | zero => rintro z ⟨s, rfl⟩; exact ⟨_, hy s⟩
    | succ k ih =>
      rintro z ⟨a, b, ha, hb, h⟩
      obtain ⟨x, rfl⟩ := ih a ha
      obtain ⟨x', rfl⟩ := ih b hb
      rcases h with rfl | ⟨-, t, rfl⟩
      · exact ⟨x, rfl⟩
      · refine ⟨x + t • (x' - x), ?_⟩
        simp only [map_add, map_smul, map_sub]; module
  have hs : Function.Surjective T := by
    intro z
    obtain ⟨x, hx⟩ := hX _ _ (h (z + y none))
    exact ⟨x, (add_right_cancel hx).symm⟩
  exact ⟨fun x => T x + y none, ⟨T, y none, ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩,
    fun _ => rfl⟩, funext hy⟩

/-- A relation definable over `⟨F^d, Bw⟩` with the standard frame as parameters, and invariant under
all affine transformations, is definable without parameters. -/
theorem no_params {n : ℕ} {R : Set (Fin n → Fin d → F)} (hR : Def R)
    (hinv : ∀ g, IsAff g → ∀ v, (fun i => g (v i)) ∈ R ↔ v ∈ R) : (∅ : Set _).Definable LB R := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (lang (OAff F d)).Formula (Option (Fin d) ⊕ Fin n),
      R = {v | ψ.Realize (Sum.elim std v)} := by
    rw [Set.definable_iff_exists_formula_sum] at hR
    obtain ⟨φ, hφ⟩ := hR
    have : ∀ s : (S : Set (Fin d → F)), ∃ o, (s : Fin d → F) = std o := by
      rintro ⟨s, rfl | ⟨i, rfl⟩⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
    choose f hf using this
    refine ⟨φ.relabel (Sum.map f id), ?_⟩
    rw [hφ]
    ext v
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext x
    rcases x with x | x
    · simp [hf]
    · simp
  have hD : (∅ : Set (Fin d → F)).Definable LB {v : Fin n → Fin d → F |
      ∃ y : Option (Fin d) → Fin d → F, (∀ z, X (d + 1) y z) ∧ ψ.Realize (Sum.elim y v)} := by
    refine dExs (dAnd (dAll ?_) ?_)
    · exact (dX (d + 1)).preimage_comp (Sum.elim (fun s => .inl (.inr s)) (fun _ => .inr ()) :
        Option (Fin d) ⊕ Unit → (Fin n ⊕ Option (Fin d)) ⊕ Unit)
    · rw [Set.empty_definable_iff]
      refine ⟨ψ.relabel Sum.swap, ?_⟩
      ext v
      change _ ↔ Formula.Realize _ v
      rw [Formula.realize_relabel]
      change ψ.Realize _ ↔ ψ.Realize _
      apply iff_of_eq
      congr 1
      funext x
      rcases x with x | x <;> rfl
  convert hD using 1
  ext v
  constructor
  · intro hv
    rw [hψ] at hv
    exact ⟨std, X_std, hv⟩
  · rintro ⟨y, hy, hv⟩
    obtain ⟨g, hg, rfl⟩ := frame hy
    let G := Equiv.ofBijective g hg.bij
    have hv' : v = fun i => g (G.symm (v i)) := by
      funext i; exact (G.apply_symm_apply (v i)).symm
    rw [hv', hinv g hg, hψ]
    have := (realize_auto (𝓡 := OAff F d) G (by
      rintro Q rfl v
      exact bw_aff hg v) ψ (Sum.elim std (fun i => G.symm (v i)))).1 (by
        convert hv using 1
        funext x
        rcases x with x | x
        · rfl
        · simp)
    exact this

/-! ## Generating the affine group -/

/-- `g` respects `R`. -/
def Good {n : ℕ} (R : Set (Fin n → Fin d → F)) (g : (Fin d → F) → (Fin d → F)) : Prop :=
  ∀ v, (fun i => g (v i)) ∈ R ↔ v ∈ R

section Group
variable {n : ℕ} {R : Set (Fin n → Fin d → F)}

theorem Good.comp {f g : (Fin d → F) → (Fin d → F)} (hf : Good R f) (hg : Good R g) :
    Good R (fun x => f (g x)) := fun v => (hf fun i => g (v i)).trans (hg v)

/-- The linear map with matrix `(p q; r s)` on coordinates `0, i`, and identity elsewhere. -/
def G2 (i : Fin d) (p q r s : F) (x : Fin d → F) : Fin d → F :=
  fun j => if j = 0 then p * x 0 + q * x i else if j = i then r * x 0 + s * x i else x j

theorem G2_comp {i : Fin d} (hi : i ≠ 0) (p q r s p' q' r' s' : F) (x : Fin d → F) :
    G2 i p q r s (G2 i p' q' r' s' x) =
      G2 i (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') x := by
  funext j
  by_cases h0 : j = 0
  · subst h0; simp [G2, hi]; ring
  · by_cases h1 : j = i
    · subst h1; simp [G2, hi]; ring
    · simp [G2, h0, h1]

theorem G2_id (i : Fin d) (x : Fin d → F) : G2 i 1 0 0 1 x = x := by
  funext j
  by_cases h0 : j = 0
  · subst h0; simp [G2]
  · by_cases h1 : j = i
    · subst h1; simp [G2, h0]
    · simp [G2, h0, h1]

theorem isAff_G2 {i : Fin d} (hi : i ≠ 0) {p q r s : F} (h : p * s - q * r ≠ 0) :
    IsAff (G2 i p q r s) := by
  refine ⟨{ toFun := G2 i p q r s, map_add' := ?_, map_smul' := ?_ }, 0, ?_,
    fun x => (add_zero _).symm⟩
  · intro x y; funext k; simp only [G2, Pi.add_apply]; split_ifs <;> ring
  · intro x y; funext k; simp only [G2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  · obtain ⟨u, hu⟩ : ∃ u, u * (p * s - q * r) = 1 := ⟨_, inv_mul_cancel₀ h⟩
    refine Function.bijective_iff_has_inverse.2 ⟨G2 i (s * u) (-q * u) (-r * u) (p * u),
      fun x => ?_, fun x => ?_⟩
    · change G2 i _ _ _ _ (G2 i _ _ _ _ x) = x
      rw [G2_comp hi]
      convert G2_id i x using 2 <;> first | ring1 | linear_combination hu
    · change G2 i _ _ _ _ (G2 i _ _ _ _ x) = x
      rw [G2_comp hi]
      convert G2_id i x using 2 <;> first | ring1 | linear_combination hu

theorem Good.mul2 {i : Fin d} (hi : i ≠ 0) {p q r s p' q' r' s' : F} (h : Good R (G2 i p q r s))
    (h' : Good R (G2 i p' q' r' s')) :
    Good R (G2 i (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s')) := by
  have := h.comp h'
  simpa only [G2_comp hi] using this

/-- Right cancellation. -/
theorem Good.cancel {f g : (Fin d → F) → (Fin d → F)} (hg : Good R g) (hs : Function.Surjective g)
    (h : Good R (fun x => f (g x))) : Good R f := by
  intro v
  choose w hw using fun i => hs (v i)
  have hv : v = fun i => g (w i) := funext fun i => (hw i).symm
  rw [hv]
  exact (h w).trans (hg w).symm

/-- `T a = diag (a, 1)` respects `R` for all `a ≠ 0`. -/
def Temporal (R : Set (Fin n → Fin d → F)) (i : Fin d) : Prop :=
  ∀ a : F, a ≠ 0 → Good R (G2 i a 0 0 1)

theorem upper_of {i : Fin d} (hi : i ≠ 0) (hT : Temporal R i) {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (h : Good R (G2 i x y 0 z)) (t : F) : Good R (G2 i 1 t 0 1) := by
  have main : ∀ t : F, 1 + t * z / y ≠ 0 → Good R (G2 i 1 t 0 1) := by
    intro t ha
    have h1 := h.mul2 hi (hT _ ha)
    have h2 := (hT _ ha).mul2 hi h
    refine h1.cancel ?_ ?_
    · refine (isAff_G2 hi ?_).bij.2
      have : x * (1 + t * z / y) * z ≠ 0 := mul_ne_zero (mul_ne_zero hx ha) hz
      intro h'
      apply this
      linear_combination h'
    · simp only [G2_comp hi]
      convert h2 using 2 <;> field_simp <;> ring
  by_cases ht : 1 + t * z / y = 0
  · have h2 : 1 + (t / 2) * z / y ≠ 0 := by
      intro h'
      have : (1 : F) = 0 := by linear_combination 2 * h' - ht
      exact one_ne_zero this
    have := (main _ h2).mul2 hi (main _ h2)
    convert this using 2 <;> ring
  · exact main t ht

theorem lower_of {i : Fin d} (hi : i ≠ 0) (hT : Temporal R i) {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (h : Good R (G2 i x 0 y z)) (t : F) : Good R (G2 i 1 0 t 1) := by
  have main : ∀ t : F, y - t * x ≠ 0 → Good R (G2 i 1 0 t 1) := by
    intro t ha'
    have ha : y / (y - t * x) ≠ 0 := div_ne_zero hy ha'
    have h1 := h.mul2 hi (hT _ ha)
    have h2 := (hT _ ha).mul2 hi h
    refine h2.cancel ?_ ?_
    · refine (isAff_G2 hi ?_).bij.2
      have : y / (y - t * x) * x * z ≠ 0 := mul_ne_zero (mul_ne_zero ha hx) hz
      intro h'
      apply this
      linear_combination h'
    · simp only [G2_comp hi]
      convert h1 using 2 <;> field_simp <;> ring
  by_cases ht : y - t * x = 0
  · have h2 : y - (t / 2) * x ≠ 0 := by
      intro h'
      apply hy
      linear_combination 2 * h' - ht
    have := (main _ h2).mul2 hi (main _ h2)
    convert this using 2 <;> ring
  · exact main t ht

/-- Scaling of one coordinate. -/
def Sc (j : Fin d) (a : F) (x : Fin d → F) : Fin d → F := fun k => if k = j then a * x k else x k

/-- Transvection: add `c` times coordinate `j` to coordinate `i`. -/
def Tv (i j : Fin d) (c : F) (x : Fin d → F) : Fin d → F :=
  fun k => if k = i then x i + c * x j else x k

theorem affine_good (hd : 2 ≤ d) (htr : ∀ c, Good R (fun x => x + c))
    (hT : ∀ i, i ≠ 0 → Temporal R i)
    (hU : ∀ i, i ≠ 0 → ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ Good R (G2 i x y 0 z))
    (hL : ∀ i, i ≠ 0 → ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ Good R (G2 i x 0 y z)) :
    ∀ g, IsAff g → Good R g := by
  have up : ∀ i, i ≠ 0 → ∀ t, Good R (G2 i 1 t 0 1) := by
    intro i hi t
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := hU i hi
    exact upper_of hi (hT i hi) hx hy hz h t
  have lo : ∀ i, i ≠ 0 → ∀ t, Good R (G2 i 1 0 t 1) := by
    intro i hi t
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := hL i hi
    exact lower_of hi (hT i hi) hx hy hz h t
  have sc : ∀ j a, a ≠ 0 → Good R (Sc j a) := by
    intro j a ha
    by_cases hj : j = 0
    · subst hj
      let i : Fin d := ⟨1, by omega⟩
      have hi : i ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp [i] at this
      convert hT i hi a ha using 1
      funext x k
      by_cases h0 : k = 0
      · subst h0; simp [Sc, G2]
      · by_cases h1 : k = i
        · subst h1; simp [Sc, G2, h0]
        · simp [Sc, G2, h0, h1]
    · have w := ((up j hj 1).mul2 hj (lo j hj (-1))).mul2 hj (up j hj 1)
      have := (hT j hj (-1) (by norm_num)).mul2 hj
        ((w.mul2 hj (hT j hj (-a) (neg_ne_zero.2 ha))).mul2 hj w)
      convert this using 1
      funext x k
      by_cases h0 : k = 0
      · subst h0; simp [Sc, G2, Ne.symm hj]
      · by_cases h1 : k = j
        · subst h1; simp [Sc, G2, h0]
        · simp [Sc, G2, h0, h1]
  have tv : ∀ i j c, i ≠ j → Good R (Tv i j c) := by
    have tv0 : ∀ j c, j ≠ 0 → Good R (Tv 0 j c) := by
      intro j c hj
      convert up j hj c using 1
      funext x k
      by_cases h0 : k = 0
      · subst h0; simp [Tv, G2]
      · by_cases h1 : k = j
        · subst h1; simp [Tv, G2, h0]
        · simp [Tv, G2, h0, h1]
    have tv1 : ∀ i c, i ≠ 0 → Good R (Tv i 0 c) := by
      intro j c hj
      convert lo j hj c using 1
      funext x k
      by_cases h0 : k = 0
      · subst h0; simp [Tv, G2, Ne.symm hj]
      · by_cases h1 : k = j
        · subst h1; simp [Tv, G2, h0]; ring
        · simp [Tv, G2, h0, h1]
    intro i j c hij
    by_cases hi : i = 0
    · subst hi; exact tv0 j c hij.symm
    · by_cases hj : j = 0
      · subst hj; exact tv1 i c hi
      · have := (tv1 i (-c) hi).comp ((tv0 j (-1) hj).comp ((tv1 i c hi).comp (tv0 j 1 hj)))
        convert this using 1
        funext x k
        by_cases h0 : k = 0
        · subst h0; simp [Tv, Ne.symm hi, hj, hij.symm]
        · by_cases h1 : k = i
          · subst h1; simp [Tv, hi, Ne.symm hi, hj, hij.symm]; ring
          · simp [Tv, h0, h1]
  have mat : ∀ M : Matrix (Fin d) (Fin d) F, M.det ≠ 0 → Good R (fun x => M.mulVec x) := by
    intro M hM
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M => Good R (fun x => M.mulVec x)) M hM ?_ ?_ ?_
    · intro D hD
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
      have key : ∀ s : Finset (Fin d), Good R (fun x k => if k ∈ s then D k * x k else x k) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => intro v; simp
        | insert j s hj ih =>
          convert (sc j (D j) (hD j (mem_univ _))).comp ih using 1
          funext x k
          by_cases h : k = j
          · subst h; simp [Sc, hj]
          · simp [Sc, h]
      convert key univ using 1
      funext x k
      simp [Matrix.mulVec_diagonal]
    · intro t
      convert tv t.i t.j t.c t.hij using 1
      funext x k
      simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_mulVec,
        Matrix.one_mulVec, Matrix.single_mulVec, Tv, Pi.add_apply]
      by_cases h : k = t.i
      · subst h; simp
      · simp [h]
    · intro A B _ _ hA hB
      convert hA.comp hB using 1
      funext x
      simp [Matrix.mulVec_mulVec]
  rintro g ⟨T, c, hT', hg⟩
  have hdet : (LinearMap.toMatrix' T).det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective T hT')).ne_zero
  convert (htr c).comp (mat _ hdet) using 1
  funext x
  rw [hg, LinearMap.toMatrix'_mulVec]

end Group

/-! ## The automorphisms used -/

theorem conc_good {𝓡 : Set (Σ n : ℕ, Set (Fin n → Fin d → F))} {n : ℕ}
    {R : Set (Fin n → Fin d → F)} (hR : (⟨n, R⟩ : Σ n : ℕ, Set (Fin n → Fin d → F)) ∈ Conc 𝓡)
    {g : (Fin d → F) → (Fin d → F)} (hg : IsAff g) (h : ∀ Q ∈ 𝓡, Good Q.2 g) : Good R g := by
  intro v
  have hR' : (∅ : Set (Fin d → F)).Definable (lang 𝓡) R := hR
  rw [Set.empty_definable_iff] at hR'
  obtain ⟨φ, rfl⟩ := hR'
  exact realize_auto (Equiv.ofBijective g hg.bij) h φ v

theorem isAff_add (c : Fin d → F) : IsAff (fun x => x + c) :=
  ⟨LinearMap.id, c, Function.bijective_id, fun _ => rfl⟩

theorem sum_split {i : Fin d} (hi : i ≠ 0) (f : Fin d → F) :
    ∑ j, f j = f 0 + (f i + ∑ j ∈ (univ.erase 0).erase i, f j) := by
  rw [Finset.add_sum_erase _ _ (mem_erase.2 ⟨hi, mem_univ _⟩), Finset.add_sum_erase _ _ (mem_univ _)]

theorem rest_sum {i : Fin d} (p q r s : F) (x y : Fin d → F) :
    ∑ j ∈ (univ.erase (0 : Fin d)).erase i, (G2 i p q r s x j - G2 i p q r s y j) ^ 2 =
    ∑ j ∈ (univ.erase (0 : Fin d)).erase i, (x j - y j) ^ 2 := by
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mem_erase, mem_univ, and_true] at hj
  simp [G2, hj.1, hj.2]

theorem G2_zero {i : Fin d} (p q r s : F) (x : Fin d → F) :
    G2 i p q r s x 0 = p * x 0 + q * x i := by simp [G2]
theorem G2_i {i : Fin d} (hi : i ≠ 0) (p q r s : F) (x : Fin d → F) :
    G2 i p q r s x i = r * x 0 + s * x i := by simp [G2, hi]

theorem sqDist_rot {i : Fin d} (hi : i ≠ 0) {p q r s : F} (h1 : p ^ 2 + r ^ 2 = 1)
    (h2 : q ^ 2 + s ^ 2 = 1) (h3 : p * q + r * s = 0) (x y : Fin d → F) :
    sqDist (G2 i p q r s x) (G2 i p q r s y) = sqDist x y := by
  unfold sqDist
  rw [sum_split hi, sum_split hi, rest_sum, G2_zero, G2_zero, G2_i hi, G2_i hi]
  linear_combination (x 0 - y 0) ^ 2 * h1 + (x i - y i) ^ 2 * h2 +
    2 * (x 0 - y 0) * (x i - y i) * h3

theorem light_split {i : Fin d} (hi : i ≠ 0) (v : Fin 2 → Fin d → F) : v ∈ Light F d ↔
    (v 0 0 - v 1 0) ^ 2 - (v 0 i - v 1 i) ^ 2 =
      ∑ j ∈ (univ.erase (0 : Fin d)).erase i, (v 0 j - v 1 j) ^ 2 := by
  simp only [Light, Set.mem_ofPred_eq]
  rw [← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hi, mem_univ i⟩), sub_eq_iff_eq_add']

theorem light_boost {i : Fin d} (hi : i ≠ 0) {p q : F} (h : p ^ 2 - q ^ 2 = 1) :
    Good (Light F d) (G2 i p q q p) := by
  intro v
  rw [light_split hi, light_split hi, rest_sum, G2_zero, G2_zero, G2_i hi, G2_i hi]
  apply iff_of_eq
  congr 1
  linear_combination ((v 0 0 - v 1 0) ^ 2 - (v 0 i - v 1 i) ^ 2) * h

theorem congS_T {i : Fin d} (hi : i ≠ 0) {a : F} (ha : a ≠ 0) : Good (CongS F d) (G2 i a 0 0 1) := by
  intro v
  simp only [CongS, Set.mem_ofPred_eq, G2_zero, zero_mul, add_zero, mul_right_inj' ha]
  have key : ∀ x y : Fin d → F, x 0 = y 0 → sqDist (G2 i a 0 0 1 x) (G2 i a 0 0 1 y) = sqDist x y := by
    intro x y h
    unfold sqDist
    rw [sum_split hi, sum_split hi, rest_sum, G2_zero, G2_zero, G2_i hi, G2_i hi, h]
    ring
  constructor
  · rintro ⟨h, h1, h2⟩
    rw [key _ _ h1, key _ _ h2] at h
    exact ⟨h, h1, h2⟩
  · rintro ⟨h, h1, h2⟩
    rw [key _ _ h1, key _ _ h2]
    exact ⟨h, h1, h2⟩

theorem rest_T {i : Fin d} {a : F} : Good (Rest F d) (G2 i a 0 0 1) := by
  intro v
  simp only [Rest, Set.mem_ofPred_eq]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  by_cases h1 : j = i
  · subst h1; simp [G2, hj]
  · simp [G2, hj, h1]

theorem newt_T {i : Fin d} (hi : i ≠ 0) {a : F} (ha : a ≠ 0) :
    ∀ Q ∈ Newt F d, Good Q.2 (G2 i a 0 0 1) := by
  rintro Q (rfl | rfl | rfl)
  · exact congS_T hi ha
  · exact bw_aff (isAff_G2 hi (by simpa using ha))
  · exact rest_T

theorem newt_add (c : Fin d → F) : ∀ Q ∈ Newt F d, Good Q.2 (fun x => x + c) := by
  rintro Q (rfl | rfl | rfl)
  · intro v; simp [CongS, sqDist]
  · exact bw_aff (isAff_add c)
  · intro v; simp [Rest]

theorem rel_boost {i : Fin d} (hi : i ≠ 0) :
    ∀ Q ∈ Rel F d, Good Q.2 (G2 i (5 / 4 : F) (3 / 4) (3 / 4) (5 / 4)) := by
  rintro Q (rfl | rfl)
  · exact light_boost hi (by norm_num)
  · exact bw_aff (isAff_G2 hi (by norm_num))

theorem eucl_rot {i : Fin d} (hi : i ≠ 0) {p q r s : F} (h1 : p ^ 2 + r ^ 2 = 1)
    (h2 : q ^ 2 + s ^ 2 = 1) (h3 : p * q + r * s = 0) (h : p * s - q * r ≠ 0) :
    ∀ Q ∈ Eucl F d, Good Q.2 (G2 i p q r s) := by
  rintro Q (rfl | rfl)
  · intro v; simp only [Cong, Set.mem_ofPred_eq, sqDist_rot hi h1 h2 h3]
  · exact bw_aff (isAff_G2 hi h)

/-- All the basic relations are definable over `⟨F^d, Bw⟩` from the standard frame. -/
theorem def_Newt (hd : 2 ≤ d) : ∀ Q ∈ Newt F d, Def Q.2 := by
  rintro Q (rfl | rfl | rfl)
  · exact def_CongS hd
  · exact def_Bw
  · exact def_Rest hd

theorem newt_rel (hd : 2 ≤ d) : Conc (Newt F d) ∩ Conc (Rel F d) ⊆ Conc (OAff F d) := by
  rintro ⟨n, R⟩ ⟨h1, h2⟩
  have hT : ∀ i, i ≠ 0 → Temporal R i := fun i hi a ha =>
    conc_good h1 (isAff_G2 hi (by simpa using ha)) (newt_T hi ha)
  have hB : ∀ i : Fin d, i ≠ 0 → Good R (G2 i (5 / 4 : F) (3 / 4) (3 / 4) (5 / 4)) := fun i hi =>
    conc_good h2 (isAff_G2 hi (by norm_num)) (rel_boost hi)
  refine no_params (definable_trans (def_Newt hd) h1) (affine_good hd
    (fun c => conc_good h1 (isAff_add c) (newt_add c)) hT (fun i hi => ?_) (fun i hi => ?_))
  · refine ⟨-2 / 5, 63 / 50, 17 / 10, by norm_num, by norm_num, by norm_num, ?_⟩
    have := (((hB i hi).mul2 hi (hB i hi)).mul2 hi (hT i hi (-17 / 25) (by norm_num))).mul2 hi (hB i hi)
    convert this using 2 <;> norm_num
  · refine ⟨-2 / 5, 63 / 50, 17 / 10, by norm_num, by norm_num, by norm_num, ?_⟩
    have := (((hB i hi).mul2 hi (hT i hi (-17 / 25) (by norm_num))).mul2 hi (hB i hi)).mul2 hi (hB i hi)
    convert this using 2 <;> norm_num

theorem eucl_newt (hd : 2 ≤ d) : Conc (Eucl F d) ∩ Conc (Newt F d) ⊆ Conc (OAff F d) := by
  rintro ⟨n, R⟩ ⟨h2, h1⟩
  have hT : ∀ i, i ≠ 0 → Temporal R i := fun i hi a ha =>
    conc_good h1 (isAff_G2 hi (by simpa using ha)) (newt_T hi ha)
  have hB : ∀ i : Fin d, i ≠ 0 → Good R (G2 i (3 / 5 : F) (-4 / 5) (4 / 5) (3 / 5)) := fun i hi =>
    conc_good h2 (isAff_G2 hi (by norm_num))
      (eucl_rot hi (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hB' : ∀ i : Fin d, i ≠ 0 → Good R (G2 i (3 / 5 : F) (4 / 5) (-4 / 5) (3 / 5)) := fun i hi =>
    conc_good h2 (isAff_G2 hi (by norm_num))
      (eucl_rot hi (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  refine no_params (definable_trans (def_Newt hd) h1) (affine_good hd
    (fun c => conc_good h1 (isAff_add c) (newt_add c)) hT (fun i hi => ?_) (fun i hi => ?_))
  · refine ⟨-5 / 6, -22 / 45, -7 / 15, by norm_num, by norm_num, by norm_num, ?_⟩
    have := (((hB i hi).mul2 hi (hB i hi)).mul2 hi (hT i hi (7 / 18) (by norm_num))).mul2 hi (hB i hi)
    convert this using 2 <;> norm_num
  · refine ⟨-5 / 6, -22 / 45, -7 / 15, by norm_num, by norm_num, by norm_num, ?_⟩
    have := (((hB' i hi).mul2 hi (hT i hi (7 / 18) (by norm_num))).mul2 hi (hB' i hi)).mul2 hi (hB' i hi)
    convert this using 2 <;> norm_num

/-- All four intersections coincide with the set of concepts of ordered affine geometry. -/
theorem conc_eq (hd : 2 ≤ d) :
    Conc (Newt F d) ∩ Conc (Rel F d) = Conc (OAff F d) ∧
    Conc (Gal F d) ∩ Conc (Rel F d) = Conc (OAff F d) ∧
    Conc (Eucl F d) ∩ Conc (Gal F d) = Conc (OAff F d) ∧
    Conc (Eucl F d) ∩ Conc (Newt F d) = Conc (OAff F d) := by
  have oN : Conc (OAff F d) ⊆ Conc (Newt F d) := conc_mono (by rintro Q rfl; simp [Newt])
  have oG : Conc (OAff F d) ⊆ Conc (Gal F d) := conc_mono (by rintro Q rfl; simp [Gal])
  have oR : Conc (OAff F d) ⊆ Conc (Rel F d) := conc_mono (by rintro Q rfl; simp [Rel])
  have oE : Conc (OAff F d) ⊆ Conc (Eucl F d) := conc_mono (by rintro Q rfl; simp [Eucl])
  have gN : Conc (Gal F d) ⊆ Conc (Newt F d) :=
    conc_mono (by rintro Q (rfl | rfl) <;> simp [Newt])
  exact ⟨(newt_rel hd).antisymm (Set.subset_inter oN oR),
    ((Set.inter_subset_inter_left _ gN).trans (newt_rel hd)).antisymm (Set.subset_inter oG oR),
    ((Set.inter_subset_inter_right _ gN).trans (eucl_newt hd)).antisymm (Set.subset_inter oE oG),
    (eucl_newt hd).antisymm (Set.subset_inter oE oN)⟩

end Geo

/-- The answers to Problems 1, 2, 3 and 4 are all negative. -/
theorem solution : Statement.{u} := by
  intro F _ _ _ d _ hd
  obtain ⟨h1, h2, h3, h4⟩ := conc_eq (F := F) hd
  rw [h1, h2, h3, h4]
  exact ⟨ssubset_irrefl _, ssubset_irrefl _, ssubset_irrefl _, ssubset_irrefl _⟩

end Swarm
