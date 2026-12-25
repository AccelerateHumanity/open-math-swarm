import Mathlib

/-!
# The number of bars of a filtered flag complex (arXiv:2502.21294, Conjecture 1)

For every filtration of graphs on `n` vertices, the barcode of the reduced homology of its flag
complexes in degree `k` has at most `β_k(T(n,k+1))` intervals, where `T(n,k+1)` is the Turán graph.
The proof is a Zykov symmetrization of the whole filtration.
-/

set_option linter.all false
set_option autoImplicit false

namespace Swarm
open Module

section Subquotient
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- The quotient `Z / (B ∩ Z)` of two subspaces of a vector space (used with `B ≤ Z`). -/
abbrev SubQuot (Z B : Submodule F W) : Type _ := ↥Z ⧸ B.submoduleOf Z

/-- The class of an element of `Z` in `Z / (B ∩ Z)`. -/
abbrev SubQuot.mk {Z : Submodule F W} (B : Submodule F W) : ↥Z →ₗ[F] SubQuot Z B :=
  (B.submoduleOf Z).mkQ

/-- The map `Z / (B ∩ Z) → Z' / (B' ∩ Z')` induced by inclusions `Z ≤ Z'` and `B ≤ B'`. -/
abbrev SubQuot.map {Z B Z' B' : Submodule F W} (hZ : Z ≤ Z') (hB : B ≤ B') :
    SubQuot Z B →ₗ[F] SubQuot Z' B' :=
  Submodule.mapQ _ _ (Submodule.inclusion hZ) (fun _ hx => hB hx)

lemma SubQuot.mk_surj {Z : Submodule F W} (B : Submodule F W) (x : SubQuot Z B) :
    ∃ z : Z, SubQuot.mk B z = x := Submodule.mkQ_surjective _ x

lemma SubQuot.mk_eq_zero {Z : Submodule F W} (B : Submodule F W) (z : Z) :
    SubQuot.mk B z = 0 ↔ (z : W) ∈ B := by
  rw [SubQuot.mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl

lemma SubQuot.map_mk {Z B Z' B' : Submodule F W} (hZ : Z ≤ Z') (hB : B ≤ B') (z : Z) :
    SubQuot.map hZ hB (SubQuot.mk B z) = SubQuot.mk B' (Submodule.inclusion hZ z) := rfl

lemma SubQuot.finrank_eq (Z B : Submodule F W) (h : B = ⊥) :
    finrank F (SubQuot Z B) = finrank F Z := by
  subst h
  have : (⊥ : Submodule F W).submoduleOf Z = ⊥ := by simp [Submodule.submoduleOf]
  exact (Submodule.quotEquivOfEqBot _ this).finrank_eq
end Subquotient

section Definitions
variable (F : Type*) [Field F] {V : Type*} [Fintype V] [LinearOrder V]

/-- The augmented simplicial boundary. A simplex is a finite set of vertices, a chain is a finite
linear combination of simplices, and
`∂ {v₀ < ... < v_d} = ∑ i, (-1)^i {v₀, ..., v_d} \ {v_i}`
(the exponent is the number of vertices of the simplex that are smaller than the omitted one). The
boundary of a vertex is the empty simplex, so the homology below is reduced homology. -/
noncomputable def boundary : (Finset V →₀ F) →ₗ[F] (Finset V →₀ F) :=
  Finsupp.lsum F fun s => ∑ v ∈ s,
    ((-1 : F) ^ (s.filter (· < v)).card) • Finsupp.lsingle (s.erase v)

/-- The chains supported on the simplices with exactly `j` vertices (that is, of dimension `j - 1`)
of a family `K` of finite sets. -/
noncomputable def chains (K : Set (Finset V)) (j : ℕ) : Submodule F (Finset V →₀ F) :=
  Finsupp.supported F F {s | s ∈ K ∧ s.card = j}

/-- The cycles among the chains on simplices with `j` vertices. -/
noncomputable def cycles (K : Set (Finset V)) (j : ℕ) : Submodule F (Finset V →₀ F) :=
  chains F K j ⊓ LinearMap.ker (boundary F)

/-- The boundaries among the chains on simplices with `j` vertices. -/
noncomputable def boundaries (K : Set (Finset V)) (j : ℕ) : Submodule F (Finset V →₀ F) :=
  (chains F K (j + 1)).map (boundary F)

variable {F} in
lemma chains_mono {K K' : Set (Finset V)} (h : K ⊆ K') (j : ℕ) : chains F K j ≤ chains F K' j :=
  Finsupp.supported_mono fun s hs => ⟨h hs.1, hs.2⟩
variable {F} in
lemma cycles_mono {K K' : Set (Finset V)} (h : K ⊆ K') (j : ℕ) : cycles F K j ≤ cycles F K' j :=
  inf_le_inf_right _ (chains_mono h j)
variable {F} in
lemma boundaries_mono {K K' : Set (Finset V)} (h : K ⊆ K') (j : ℕ) :
    boundaries F K j ≤ boundaries F K' j :=
  Submodule.map_mono (chains_mono h (j + 1))

/-- Reduced simplicial homology `H̃_k(K; F)` in degree `k` of a simplicial complex `K`, given by its
set of simplices (including the empty one): cycles modulo boundaries. A `k`-simplex has `k + 1`
vertices. -/
abbrev Homology (K : Set (Finset V)) (k : ℕ) : Type _ :=
  SubQuot (cycles F K (k + 1)) (boundaries F K (k + 1))

noncomputable instance (K : Set (Finset V)) (k : ℕ) : AddCommMonoid (Homology F K k) :=
  Submodule.Quotient.addCommMonoid _
noncomputable instance (K : Set (Finset V)) (k : ℕ) : Module F (Homology F K k) :=
  Submodule.Quotient.module _

/-- The map in homology induced by an inclusion `K ⊆ K'` of simplicial complexes. -/
noncomputable def homologyMap {K K' : Set (Finset V)} (h : K ⊆ K') (k : ℕ) :
    Homology F K k →ₗ[F] Homology F K' k :=
  SubQuot.map (cycles_mono h (k + 1)) (boundaries_mono h (k + 1))

/-- The Betti number `β_k(K)`: the dimension of the reduced homology in degree `k`. -/
noncomputable def betti (K : Set (Finset V)) (k : ℕ) : ℕ := finrank F (Homology F K k)

/-- The flag complex of a graph `G` whose vertex set is a subset of `V`: its simplices are the
cliques of `G`, that is, the finite sets of vertices of `G` that are pairwise adjacent. -/
def flag {V : Type*} (G : (⊤ : SimpleGraph V).Subgraph) : Set (Finset V) :=
  {s | (∀ a ∈ s, a ∈ G.verts) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b}

lemma flag_mono {V : Type*} {G G' : (⊤ : SimpleGraph V).Subgraph} (h : G ≤ G') :
    flag G ⊆ flag G' :=
  fun _ hs => ⟨fun a ha => h.1 (hs.1 a ha), fun a ha b hb hab => h.2 (hs.2 a ha b hb hab)⟩

/-- A barcode of a persistence module `M 0 → M 1 → ... → M (m-1)` with structure maps `φ`: a finite
family of nonempty half-open intervals `[birth i, death i)` in `{0, ..., m-1}` together with an
isomorphism from the persistence module to the direct sum of the corresponding interval modules.
In the interval module of `[b, d)` the space at `t` is `F` if `b ≤ t < d` and `0` otherwise, and the
maps between nonzero spaces are identities. Note that `card ι` is the number of intervals, counted
with multiplicity. -/
structure Barcode {m : ℕ} (M : Fin m → Type*) [∀ t, AddCommMonoid (M t)] [∀ t, Module F (M t)]
    (φ : ∀ s t : Fin m, s ≤ t → (M s →ₗ[F] M t)) where
  /-- the index set of the intervals -/
  ι : Type
  [fin : Fintype ι]
  /-- left endpoint (included) -/
  birth : ι → ℕ
  /-- right endpoint (excluded) -/
  death : ι → ℕ
  birth_lt_death : ∀ i, birth i < death i
  death_le : ∀ i, death i ≤ m
  /-- the isomorphism at index `t` -/
  iso : ∀ t : Fin m, M t ≃ₗ[F] ({i : ι // birth i ≤ t.1 ∧ t.1 < death i} → F)
  /-- compatibility of the isomorphisms with the structure maps -/
  compat : ∀ (s t : Fin m) (h : s ≤ t) (x : M s) (i : {i : ι // birth i ≤ t.1 ∧ t.1 < death i}),
    iso t (φ s t h x) i =
      if hs : birth i.1 ≤ s.1 then iso s x ⟨i.1, hs, lt_of_le_of_lt h i.2.2⟩ else 0

attribute [instance] Barcode.fin

/-- **Conjecture 1 of Beers and Botnan, arXiv:2502.21294.** If `G 0 ⊆ G 1 ⊆ ... ⊆ G (m-1)` is a
filtration of graphs on `n` vertices, then the number of intervals in the barcode of the reduced
homology of its flag complexes in degree `k`, with coefficients in a field `F`, is at most the Betti
number `β_k(T(n,k+1))` of the flag complex of the Turán graph.
The graphs are subgraphs of the complete graph on `Fin n`, so vertices may also be added along the
filtration; the filtrations on a fixed vertex set, and among them the edgewise ones, are special
cases. -/
def Statement : Prop :=
  ∀ (F : Type) [Field F] (n k m : ℕ) (G : Fin m → (⊤ : SimpleGraph (Fin n)).Subgraph)
    (hG : Monotone G)
    (B : Barcode F (fun t => Homology F (flag (G t)) k)
      (fun s t h => homologyMap F (flag_mono (hG h)) k)),
    Fintype.card B.ι ≤
      betti F (flag (SimpleGraph.toSubgraph (SimpleGraph.turanGraph n (k + 1)) le_top)) k

end Definitions

section Abstract
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- Dimension of the kernel of the shift `x` on the subquotient `Z / B`. -/
noncomputable def gq (x : W →ₗ[F] W) (Z B : Submodule F W) : ℕ :=
  finrank F ↥((Z ⊓ B.comap x).map B.mkQ)

lemma finrank_map_mkQ (D B : Submodule F W) (h : B ≤ D) :
    finrank F ↥(D.map B.mkQ) + finrank F B = finrank F D := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (B.mkQ.domRestrict D)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h1
  rw [← h1]
  congr 1
  exact (LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe h)).symm

lemma gq_add (x : W →ₗ[F] W) (Z B : Submodule F W) (hB : B ≤ Z) (hx : B ≤ B.comap x) :
    gq x Z B + finrank F B = finrank F ↥(Z ⊓ B.comap x) :=
  finrank_map_mkQ _ _ (le_inf hB hx)

lemma gq_coker (x : W →ₗ[F] W) (Z B : Submodule F W) (hB : B ≤ Z) (hx : B ≤ B.comap x) :
    gq x Z B + finrank F ↥(Z.map x ⊔ B) = finrank F Z := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((B.mkQ ∘ₗ x).domRestrict Z)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, LinearMap.ker_comp,
    Submodule.ker_mkQ, Submodule.map_comp] at h1
  have h2 := finrank_map_mkQ (Z.map x ⊔ B) B le_sup_right
  rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq] at h2
  have h3 := gq_add x Z B hB hx
  have h4 : finrank F ↥((B.comap x).submoduleOf Z) = finrank F ↥(Z ⊓ B.comap x) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]; rfl
  have h5 : finrank F ↥(Submodule.comap Z.subtype (B.comap x)) = finrank F ↥(Z ⊓ B.comap x) := h4
  omega

/-- Deletion inequality, abstract form. -/
lemma gq_le {W' : Type*} [AddCommGroup W'] [Module F W'] [FiniteDimensional F W']
    (x : W →ₗ[F] W) (x' : W' →ₗ[F] W') (l : W →ₗ[F] W')
    (ZA BA ZX BX : Submodule F W) (ZL BL : Submodule F W')
    (hlx : ∀ w, l (x w) = x' (l w))
    (hBA : BA ≤ ZA) (hBX : BX ≤ ZX)
    (hxZA : ZA ≤ ZA.comap x)
    (hxBA : BA ≤ BA.comap x) (hxBX : BX ≤ BX.comap x)
    (hZ : ZA ≤ ZX) (hB : BA ≤ BX) (hlZ : ZX ≤ ZL.comap l) (hlB : BX ≤ BL.comap l)
    (hex : ∀ z ∈ ZX, l z ∈ BL → z ∈ ZA ⊔ BX) :
    gq x ZX BX ≤ gq x ZA BA + gq x' ZL BL := by
  have e1 := gq_add x ZX BX hBX hxBX
  set DX := ZX ⊓ BX.comap x with hDX
  have h1 := LinearMap.finrank_range_add_finrank_ker ((BL.mkQ ∘ₗ l).domRestrict DX)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, LinearMap.ker_comp,
    Submodule.ker_mkQ, Submodule.map_comp] at h1
  have h2 : finrank F ↥((DX.map l).map BL.mkQ) ≤ gq x' ZL BL := by
    apply Submodule.finrank_mono
    apply Submodule.map_mono
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hlZ hz.1, ?_⟩
    show x' (l z) ∈ BL
    rw [← hlx]; exact hlB hz.2
  -- the kernel part
  have hxZ' : BX ≤ ZA ⊔ BX := le_sup_right
  have h3 := gq_add x (ZA ⊔ BX) BX hxZ' hxBX
  have h4 : finrank F ↥(Submodule.comap DX.subtype (BL.comap l))
      ≤ finrank F ↥((ZA ⊔ BX) ⊓ BX.comap x) := by
    rw [← LinearMap.finrank_range_of_inj (f := (DX.subtype.domRestrict (Submodule.comap DX.subtype (BL.comap l))))
      (by intro a b hab; exact Subtype.ext (Subtype.ext hab))]
    apply Submodule.finrank_mono
    rintro _ ⟨⟨⟨z, hz⟩, hz'⟩, rfl⟩
    exact ⟨hex z hz.1 hz', hz.2⟩
  have h5 := gq_coker x (ZA ⊔ BX) BX hxZ' hxBX
  have h6 := gq_coker x ZA BA hBA hxBA
  set Q := ZA.map x ⊔ BX with hQ
  have h7 : (ZA ⊔ BX).map x ⊔ BX = Q := by
    rw [Submodule.map_sup, sup_assoc, sup_eq_right.mpr (Submodule.map_le_iff_le_comap.mpr hxBX)]
  have h8 : ZA ⊔ Q = ZA ⊔ BX := by
    rw [hQ, ← sup_assoc, sup_eq_left.mpr (Submodule.map_le_iff_le_comap.mpr hxZA)]
  have h9 := Submodule.finrank_sup_add_finrank_inf_eq ZA Q
  have h10 : finrank F ↥(ZA.map x ⊔ BA) ≤ finrank F ↥(ZA ⊓ Q) := by
    apply Submodule.finrank_mono
    refine sup_le (le_inf (Submodule.map_le_iff_le_comap.mpr hxZA) le_sup_left)
      (le_inf hBA (hB.trans le_sup_right))
  rw [h7] at h5
  rw [h8] at h9
  omega

/-- Splitting inequality, abstract form. -/
lemma le_gq (x l : W →ₗ[F] W) (ZA BA ZX BX ZL BL : Submodule F W)
    (hlx : ∀ w, l (x w) = x (l w))
    (hZ : ZA ≤ ZX) (hB : BA ≤ BX) (hlZ : ZL ≤ ZX.comap l) (hlB : BL ≤ BX.comap l)
    (hinj : ∀ a ∈ ZA, ∀ z ∈ ZL, a + l z ∈ BX → a ∈ BA ∧ z ∈ BL) :
    gq x ZA BA + gq x ZL BL ≤ gq x ZX BX := by
  let Ψ : ((W ⧸ BA) × (W ⧸ BL)) →ₗ[F] (W ⧸ BX) :=
    LinearMap.coprod (Submodule.mapQ BA BX LinearMap.id hB) (Submodule.mapQ BL BX l hlB)
  let P := (((ZA ⊓ BA.comap x).map BA.mkQ).prod ((ZL ⊓ BL.comap x).map BL.mkQ))
  have h1 : finrank F P = gq x ZA BA + gq x ZL BL := by
    have e : P ≃ₗ[F] ↥((ZA ⊓ BA.comap x).map BA.mkQ) × ↥((ZL ⊓ BL.comap x).map BL.mkQ) :=
      { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod]; rfl
  rw [← h1]
  have hmap : ∀ p ∈ P, Ψ p ∈ (ZX ⊓ BX.comap x).map BX.mkQ := by
    rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨z, hz, rfl⟩⟩
    refine ⟨a + l z, ⟨add_mem (hZ ha.1) (hlZ hz.1), ?_⟩, by simp [Ψ]⟩
    show x (a + l z) ∈ BX
    rw [map_add, ← hlx]
    exact add_mem (hB ha.2) (hlB hz.2)
  refine LinearMap.finrank_le_finrank_of_injective (f := Ψ.restrict hmap) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨⟨p, q⟩, hpq⟩ h
  obtain ⟨⟨a, ha, h5⟩, ⟨z, hz, h6⟩⟩ := id hpq
  dsimp only at h5 h6
  have h' : Ψ (BA.mkQ a, BL.mkQ z) = 0 := by rw [h5, h6]; exact congrArg Subtype.val h
  have h2 : a + l z ∈ BX := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa [Ψ] using h'
  obtain ⟨h3, h4⟩ := hinj a ha.1 z hz.1 h2
  apply Subtype.ext
  exact Prod.ext (h5.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr h3))
    (h6.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr h4))
end Abstract

section CAR
variable (F : Type*) [Field F] {V : Type*} [Fintype V] [LinearOrder V]

noncomputable def ann (v : V) : (Finset V →₀ F) →ₗ[F] (Finset V →₀ F) :=
  Finsupp.lsum F fun s => if v ∈ s then
    ((-1 : F) ^ (s.filter (· < v)).card) • Finsupp.lsingle (s.erase v) else 0

noncomputable def cone (v : V) : (Finset V →₀ F) →ₗ[F] (Finset V →₀ F) :=
  Finsupp.lsum F fun s => if v ∈ s then 0 else
    ((-1 : F) ^ (s.filter (· < v)).card) • Finsupp.lsingle (insert v s)

variable {F}
lemma ann_single (v : V) (s : Finset V) (a : F) : ann F v (Finsupp.single s a) =
    if v ∈ s then Finsupp.single (s.erase v) ((-1 : F) ^ (s.filter (· < v)).card * a) else 0 := by
  unfold ann; split_ifs with h <;> simp [h]

lemma cone_single (v : V) (s : Finset V) (a : F) : cone F v (Finsupp.single s a) =
    if v ∈ s then 0 else Finsupp.single (insert v s) ((-1 : F) ^ (s.filter (· < v)).card * a) := by
  unfold cone; split_ifs with h <;> simp [h]

lemma boundary_eq : boundary F (V := V) = ∑ v, ann F v := by
  ext s : 2
  simp only [boundary, ann, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.lsum_single,
    Finsupp.lsingle_apply]
  ext1
  simp [Finset.sum_ite_mem, LinearMap.sum_apply, apply_ite, ite_apply]

lemma sgn_insert_self (v : V) (s : Finset V) :
    ((insert v s).filter (· < v)) = s.filter (· < v) := by
  ext a; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
  · rintro ⟨rfl | h, h'⟩; exacts [absurd h' (lt_irrefl _), ⟨h, h'⟩]
  · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩

lemma sgn_erase_self (v : V) (s : Finset V) :
    ((s.erase v).filter (· < v)) = s.filter (· < v) := by
  ext a; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
  · rintro ⟨h, h'⟩; exact ⟨h.2, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨h'.ne, h⟩, h'⟩

lemma sgn_insert (v w : V) (s : Finset V) (h : w ∉ s) :
    ((-1 : F) ^ ((insert w s).filter (· < v)).card) =
      (if w < v then -1 else 1) * (-1 : F) ^ (s.filter (· < v)).card := by
  rw [Finset.filter_insert]; split_ifs with h1
  · rw [Finset.card_insert_of_notMem (by simp [h]), pow_succ]; ring
  · simp

lemma sgn_erase (v w : V) (s : Finset V) (h : w ∈ s) :
    ((-1 : F) ^ ((s.erase w).filter (· < v)).card) =
      (if w < v then -1 else 1) * (-1 : F) ^ (s.filter (· < v)).card := by
  have := sgn_insert (F := F) v w (s.erase w) (Finset.notMem_erase w s)
  rw [Finset.insert_erase h] at this
  rw [this]; split_ifs <;> ring

lemma sgn_sq (k : ℕ) (a : F) : (-1 : F) ^ k * ((-1) ^ k * a) = a := by
  rw [← mul_assoc, ← mul_pow]; simp

lemma ann_cone_self (v : V) (c : Finset V →₀ F) : ann F v (cone F v c) + cone F v (ann F v c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add]; nth_rewrite 3 [← hf]; nth_rewrite 3 [← hg]; abel
  | single s a =>
    by_cases h : v ∈ s
    · simp [-Finsupp.single_mul, cone_single, ann_single, h, sgn_erase_self, sgn_sq, Finset.insert_erase h]
    · simp [-Finsupp.single_mul, cone_single, ann_single, h, sgn_insert_self, sgn_sq, Finset.erase_insert h]

lemma ann_cone (v w : V) (hvw : v ≠ w) (c : Finset V →₀ F) :
    ann F v (cone F w c) = - cone F w (ann F v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single s a =>
    by_cases h : v ∈ s <;> by_cases h' : w ∈ s
    · simp [-Finsupp.single_mul, cone_single, ann_single, h, h', hvw.symm]
    · simp only [cone_single, ann_single, h, h', ite_true, ite_false, Finset.mem_insert, or_true,
        Finset.mem_erase, and_false, sgn_insert v w s h', sgn_erase w v s h,
        Finset.erase_insert_of_ne hvw.symm, ← Finsupp.single_neg]
      congr 1
      rcases lt_or_gt_of_ne hvw with h1 | h1
      · simp [h1, h1.not_gt]; ring
      · simp [h1, h1.not_gt]; ring
    · simp [-Finsupp.single_mul, cone_single, ann_single, h, h']
    · simp [-Finsupp.single_mul, cone_single, ann_single, h, h', hvw]

lemma ann_ann_self (v : V) (c : Finset V →₀ F) : ann F v (ann F v c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single s a => by_cases h : v ∈ s <;> simp [-Finsupp.single_mul, ann_single, h]

lemma ann_ann (v w : V) (hvw : v ≠ w) (c : Finset V →₀ F) :
    ann F v (ann F w c) = - ann F w (ann F v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single s a =>
    by_cases h : v ∈ s <;> by_cases h' : w ∈ s
    · simp only [ann_single, h, h', ite_true, Finset.mem_erase, ne_eq, hvw, hvw.symm,
        not_false_eq_true, and_self, sgn_erase v w s h', sgn_erase w v s h, ← Finsupp.single_neg,
        Finset.erase_right_comm (a := v) (b := w)]
      congr 1
      rcases lt_or_gt_of_ne hvw with h1 | h1
      · simp [h1, h1.not_gt]; ring
      · simp [h1, h1.not_gt]; ring
    · simp [-Finsupp.single_mul, ann_single, h, h']
    · simp [-Finsupp.single_mul, ann_single, h, h']
    · simp [-Finsupp.single_mul, ann_single, h, h']

lemma boundary_apply (c : Finset V →₀ F) : boundary F c = ∑ v, ann F v c := by
  rw [boundary_eq, LinearMap.sum_apply]

lemma boundary_cone (v : V) (c : Finset V →₀ F) :
    boundary F (cone F v c) = c - cone F v (boundary F c) := by
  rw [boundary_apply, boundary_apply, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (fun w => cone F v (ann F w c)) (Finset.mem_univ v),
    Finset.sum_congr rfl (fun w hw => ann_cone w v (Finset.ne_of_mem_erase hw) c),
    Finset.sum_neg_distrib]
  nth_rewrite 3 [← ann_cone_self v c]
  abel

lemma boundary_ann (v : V) (c : Finset V →₀ F) :
    boundary F (ann F v c) = - ann F v (boundary F c) := by
  rw [boundary_apply, boundary_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w = v
  · subst h; simp [ann_ann_self]
  · exact ann_ann w v h c

lemma boundary_boundary (c : Finset V →₀ F) : boundary F (boundary F c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single s a =>
    induction s using Finset.induction_on generalizing a with
    | empty => simp [-Finsupp.single_mul, boundary_apply, ann_single]
    | insert v s hv ih =>
      have : Finsupp.single (insert v s) a =
          cone F v (Finsupp.single s ((-1 : F) ^ (s.filter (· < v)).card * a)) := by
        rw [cone_single, if_neg hv, sgn_sq]
      rw [this, boundary_cone, map_sub, boundary_cone, ih]; simp
end CAR

section Pers
variable (F : Type*) [Field F] {V : Type*} [Fintype V] [LinearOrder V]

noncomputable def shift (m : ℕ) (M : Type*) [AddCommGroup M] [Module F M] :
    (Fin m → M) →ₗ[F] (Fin m → M) where
  toFun c t := if h : t.1 = 0 then 0 else c ⟨t.1 - 1, by omega⟩
  map_add' a b := by ext1 t; by_cases h : t.1 = 0 <;> simp [h]
  map_smul' a b := by ext1 t; by_cases h : t.1 = 0 <;> simp [h]

noncomputable def ZT (m : ℕ) (K : ℕ → Set (Finset V)) (j : ℕ) :
    Submodule F (Fin m → Finset V →₀ F) := Submodule.pi Set.univ fun t => cycles F (K t) j

noncomputable def BT (m : ℕ) (K : ℕ → Set (Finset V)) (j : ℕ) :
    Submodule F (Fin m → Finset V →₀ F) := Submodule.pi Set.univ fun t => boundaries F (K t) j

/-- number of bars -/
noncomputable def gn (m : ℕ) (K : ℕ → Set (Finset V)) (j : ℕ) : ℕ :=
  gq (shift F m (Finset V →₀ F)) (ZT F m K j) (BT F m K j)

def lk (K : Set (Finset V)) (v : V) : Set (Finset V) := {s | v ∉ s ∧ insert v s ∈ K}
def del (K : Set (Finset V)) (v : V) : Set (Finset V) := {s | s ∈ K ∧ v ∉ s}
def Down (K : Set (Finset V)) : Prop := ∀ s ∈ K, ∀ s' ⊆ s, s' ∈ K

variable {F}
lemma mem_ZT {m : ℕ} {K : ℕ → Set (Finset V)} {j : ℕ} {z : Fin m → Finset V →₀ F} :
    z ∈ ZT F m K j ↔ ∀ t : Fin m, z t ∈ cycles F (K t) j := by simp [ZT, Submodule.mem_pi]
lemma mem_BT {m : ℕ} {K : ℕ → Set (Finset V)} {j : ℕ} {z : Fin m → Finset V →₀ F} :
    z ∈ BT F m K j ↔ ∀ t : Fin m, z t ∈ boundaries F (K t) j := by simp [BT, Submodule.mem_pi]

lemma chains_map (f : (Finset V →₀ F) →ₗ[F] (Finset V →₀ F)) (K K' : Set (Finset V)) (j j' : ℕ)
    (h : ∀ s ∈ K, s.card = j → ∀ a, f (Finsupp.single s a) ∈ chains F K' j') :
    ∀ c ∈ chains F K j, f c ∈ chains F K' j' := by
  intro c hc
  rw [chains, Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact h s hs.1 hs.2 1
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma single_mem {K : Set (Finset V)} {j : ℕ} {s : Finset V} (h : s ∈ K) (h' : s.card = j) (a : F) :
    Finsupp.single s a ∈ chains F K j := Finsupp.single_mem_supported F a ⟨h, h'⟩

lemma ann_mem {K : Set (Finset V)} (v : V) (j : ℕ) :
    ∀ c ∈ chains F K (j + 1), ann F v c ∈ chains F (lk K v) j := by
  apply chains_map
  intro s hs hc a
  rw [ann_single]; split_ifs with h
  · exact single_mem (K := lk K v) ⟨Finset.notMem_erase v s, by rwa [Finset.insert_erase h]⟩
      (by rw [Finset.card_erase_of_mem h, hc]; rfl) _
  · exact zero_mem _

lemma cone_mem {K : Set (Finset V)} (v : V) (j : ℕ) :
    ∀ c ∈ chains F (lk K v) j, cone F v c ∈ chains F K (j + 1) := by
  apply chains_map
  intro s hs hc a
  rw [cone_single, ite_eq_right hs.1]
  exact single_mem hs.2 (by rw [Finset.card_insert_of_notMem hs.1, hc]) _

lemma ann_eq_zero {K : Set (Finset V)} (v : V) (j : ℕ) (c : Finset V →₀ F)
    (hc : c ∈ chains F (del K v) j) : ann F v c = 0 := by
  have := chains_map (ann F v) (del K v) ∅ j j (by
    intro s hs _ a; rw [ann_single, ite_eq_right hs.2]; exact zero_mem _) c hc
  simpa [chains] using this

lemma part_mem {K : Set (Finset V)} (v : V) (j : ℕ) :
    ∀ c ∈ chains F K j, c - cone F v (ann F v c) ∈ chains F (del K v) j := by
  have := chains_map (F := F) (LinearMap.id - cone F v ∘ₗ ann F v) K (del K v) j j ?_
  · exact this
  intro s hs hc a
  by_cases h : v ∈ s
  · have h2 := ann_cone_self v (Finsupp.single s a)
    rw [cone_single, ite_eq_left h, map_zero, zero_add] at h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, h2, sub_self]
    exact zero_mem _
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, ann_single, h,
      ite_false, map_zero, sub_zero]
    exact single_mem (by exact ⟨hs, h⟩) hc a

lemma del_sub (K : Set (Finset V)) (v : V) : del K v ⊆ K := fun s hs => hs.1
lemma lk_sub {K : Set (Finset V)} (hK : Down K) (v : V) : lk K v ⊆ del K v :=
  fun s hs => ⟨hK _ hs.2 _ (Finset.subset_insert _ _), hs.1⟩

lemma boundaries_le_cycles {K : Set (Finset V)} (hK : Down K) (j : ℕ) : boundaries F K j ≤ cycles F K j := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨?_, boundary_boundary c⟩
  refine chains_map (boundary F) K K (j + 1) j ?_ c hc
  intro s hs hc a
  rw [boundary_apply]
  refine Submodule.sum_mem _ fun v _ => ?_
  rw [ann_single]; split_ifs with h
  · exact single_mem (hK _ hs _ (Finset.erase_subset _ _)) (by rw [Finset.card_erase_of_mem h, hc]; rfl) _
  · exact zero_mem _

lemma down_lk {K : Set (Finset V)} (hK : Down K) (v : V) : Down (lk K v) :=
  fun s hs s' h => ⟨fun h' => hs.1 (h h'), hK _ hs.2 _ (Finset.insert_subset_insert _ h)⟩
lemma down_del {K : Set (Finset V)} (hK : Down K) (v : V) : Down (del K v) :=
  fun s hs s' h => ⟨hK _ hs.1 _ h, fun h' => hs.2 (h h')⟩

/-- exactness -/
lemma exact_pt {K : Set (Finset V)} (hK : Down K) (v : V) (j : ℕ) (z : Finset V →₀ F)
    (hz : z ∈ cycles F K (j + 1)) (hl : ann F v z ∈ boundaries F (lk K v) j) :
    z ∈ cycles F (del K v) (j + 1) ⊔ boundaries F K (j + 1) := by
  obtain ⟨w, hw, hwz⟩ := hl
  have h1 : boundary F (cone F v w) = w - cone F v (ann F v z) := by rw [boundary_cone, hwz]
  have hb : boundary F (cone F v w) ∈ boundaries F K (j + 1) := ⟨_, cone_mem v _ w hw, rfl⟩
  have h2 : z + boundary F (cone F v w) ∈ cycles F (del K v) (j + 1) := by
    constructor
    · have : z + boundary F (cone F v w) = (z - cone F v (ann F v z)) + w := by rw [h1]; abel
      rw [this]
      exact add_mem (part_mem v _ z hz.1) (chains_mono (lk_sub hK v) _ hw)
    · show boundary F _ = 0
      rw [map_add, boundary_boundary, add_zero]; exact hz.2
  have := Submodule.sub_mem _ (Submodule.mem_sup_left (T := boundaries F K (j + 1)) h2)
    (Submodule.mem_sup_right (S := cycles F (del K v) (j + 1)) hb)
  simpa using this

lemma inj_pt {K : Set (Finset V)} (hK : Down K) (u v : V) (huv : u ≠ v) (hlk : lk K u = lk K v)
    (j : ℕ) (a z : Finset V →₀ F)
    (ha : a ∈ cycles F (del K v) (j + 1)) (hz : z ∈ cycles F (lk K v) j)
    (h : a + (cone F v z - cone F u z) ∈ boundaries F K (j + 1)) :
    a ∈ boundaries F (del K v) (j + 1) ∧ z ∈ boundaries F (lk K v) j := by
  obtain ⟨w, hw, hwz⟩ := h
  have hz0 : ann F v z = 0 := ann_eq_zero v j z (chains_mono (lk_sub hK v) _ hz.1)
  have ha0 : ann F v a = 0 := ann_eq_zero v _ a ha.1
  have h1 : z = boundary F (- ann F v w) := by
    have := congrArg (ann F v) hwz
    rw [map_add, map_sub, ann_cone v u huv.symm, ha0, hz0, map_zero, neg_zero, sub_zero, zero_add]
      at this
    have h2 := ann_cone_self v z
    rw [hz0, map_zero, add_zero] at h2
    rw [map_neg, boundary_ann, neg_neg, this, h2]
  have hw' : - ann F v w ∈ chains F (lk K v) (j + 1) := neg_mem (ann_mem v _ w hw)
  refine ⟨?_, ⟨_, hw', h1.symm⟩⟩
  -- a is a boundary in K
  obtain ⟨w1, hw1, hw1a⟩ : a ∈ boundaries F K (j + 1) := by
    refine ⟨w + (cone F v (- ann F v w) - cone F u (- ann F v w)), add_mem hw (sub_mem
      (cone_mem v _ _ hw') (cone_mem u _ _ (by rw [hlk]; exact hw'))), ?_⟩
    rw [map_add, hwz, map_sub, boundary_cone, boundary_cone, ← h1]; abel
  set l := ann F v w1 with hl
  have hlm : l ∈ chains F (lk K v) (j + 1) := ann_mem v _ w1 hw1
  have hdl : boundary F l = 0 := by rw [hl, boundary_ann, hw1a, ha0, neg_zero]
  have hul : cone F u l ∈ chains F (del K v) (j + 1 + 1) := by
    refine chains_map (cone F u) (lk K v) (del K v) _ _ ?_ l hlm
    intro s hs hc b
    have hs' : s ∈ lk K u := by rw [hlk]; exact hs
    rw [cone_single, ite_eq_right hs'.1]
    refine single_mem (K := del K v) ⟨hs'.2, ?_⟩ (by rw [Finset.card_insert_of_notMem hs'.1, hc]) _
    rw [Finset.mem_insert]; rintro (h | h)
    · exact huv h.symm
    · exact hs.1 h
  refine ⟨(w1 - cone F v l) + cone F u l, add_mem (part_mem v _ w1 hw1) hul, ?_⟩
  rw [map_add, map_sub, hw1a, boundary_cone, boundary_cone, hdl]; simp

lemma shift_comm {m : ℕ} (f : (Finset V →₀ F) →ₗ[F] (Finset V →₀ F)) (w : Fin m → Finset V →₀ F) :
    f.compLeft (Fin m) (shift F m _ w) = shift F m _ (f.compLeft (Fin m) w) := by
  ext1 t
  by_cases h : t.1 = 0 <;> simp [shift, h]

lemma ZT_shift {m : ℕ} {K : ℕ → Set (Finset V)} (hK : Monotone K) (j : ℕ) :
    ZT F m K j ≤ (ZT F m K j).comap (shift F m _) := by
  intro z hz
  rw [Submodule.mem_comap, mem_ZT]; rw [mem_ZT] at hz
  intro t
  by_cases h : t.1 = 0
  · simp [shift, h]
  · simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, h, dite_false]
    exact cycles_mono (hK (by simp)) j (hz ⟨t.1 - 1, by omega⟩)

lemma BT_shift {m : ℕ} {K : ℕ → Set (Finset V)} (hK : Monotone K) (j : ℕ) :
    BT F m K j ≤ (BT F m K j).comap (shift F m _) := by
  intro z hz
  rw [Submodule.mem_comap, mem_BT]; rw [mem_BT] at hz
  intro t
  by_cases h : t.1 = 0
  · simp [shift, h]
  · simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, h, dite_false]
    exact boundaries_mono (hK (by simp)) j (hz ⟨t.1 - 1, by omega⟩)

lemma BT_le_ZT {m : ℕ} {K : ℕ → Set (Finset V)} (hK : ∀ t, Down (K t)) (j : ℕ) :
    BT F m K j ≤ ZT F m K j := by
  intro z hz; rw [mem_ZT]; rw [mem_BT] at hz; exact fun t => boundaries_le_cycles (hK t) j (hz t)

theorem gn_del (m : ℕ) {K : ℕ → Set (Finset V)} (hD : ∀ t, Down (K t)) (hK : Monotone K) (v : V)
    (j : ℕ) : gn F m K (j + 1) ≤ gn F m (fun t => del (K t) v) (j + 1) + gn F m (fun t => lk (K t) v) j := by
  have hd : Monotone fun t => del (K t) v := fun a b h s hs => ⟨hK h hs.1, hs.2⟩
  apply gq_le (l := (ann F v).compLeft (Fin m))
  · exact shift_comm _
  · exact BT_le_ZT (fun t => down_del (hD t) v) _
  · exact BT_le_ZT hD _
  · exact ZT_shift hd _
  · exact BT_shift hd _
  · exact BT_shift hK _
  · intro z hz; rw [mem_ZT] at *; exact fun t => cycles_mono (del_sub _ _) _ (hz t)
  · intro z hz; rw [mem_BT] at *; exact fun t => boundaries_mono (del_sub _ _) _ (hz t)
  · intro z hz; rw [Submodule.mem_comap, mem_ZT]; rw [mem_ZT] at hz
    intro t
    refine ⟨ann_mem v j _ (hz t).1, ?_⟩
    have : boundary F (z t) = 0 := (hz t).2
    show boundary F _ = 0
    rw [LinearMap.compLeft_apply, Function.comp_apply, boundary_ann, this]; simp
  · intro z hz; rw [Submodule.mem_comap, mem_BT]; rw [mem_BT] at hz
    intro t
    obtain ⟨w, hw, hwz⟩ := hz t
    refine ⟨- ann F v w, neg_mem (ann_mem v _ w hw), ?_⟩
    rw [map_neg, boundary_ann, hwz, neg_neg]; rfl
  · intro z hz hl
    rw [mem_ZT] at hz; rw [mem_BT] at hl
    have := fun t : Fin m => Submodule.mem_sup.mp (exact_pt (hD t) v j (z t) (hz t) (hl t))
    choose a ha b hb hab using this
    exact Submodule.mem_sup.mpr ⟨a, mem_ZT.mpr ha, b, mem_BT.mpr hb, funext hab⟩

theorem gn_twin (m : ℕ) {K : ℕ → Set (Finset V)} (hD : ∀ t, Down (K t)) (u v : V) (huv : u ≠ v)
    (hlk : ∀ t, lk (K t) u = lk (K t) v)
    (j : ℕ) : gn F m (fun t => del (K t) v) (j + 1) + gn F m (fun t => lk (K t) v) j ≤ gn F m K (j + 1) := by
  apply le_gq (l := (cone F v - cone F u).compLeft (Fin m))
  · exact shift_comm _
  · intro z hz; rw [mem_ZT] at *; exact fun t => cycles_mono (del_sub _ _) _ (hz t)
  · intro z hz; rw [mem_BT] at *; exact fun t => boundaries_mono (del_sub _ _) _ (hz t)
  · intro z hz; rw [Submodule.mem_comap, mem_ZT]; rw [mem_ZT] at hz
    intro t
    have h0 : boundary F (z t) = 0 := (hz t).2
    refine ⟨sub_mem (cone_mem v j _ (hz t).1) (cone_mem u j _ (by rw [hlk]; exact (hz t).1)), ?_⟩
    show boundary F _ = 0
    rw [LinearMap.compLeft_apply, Function.comp_apply, LinearMap.sub_apply, map_sub,
      boundary_cone, boundary_cone, h0]; simp
  · intro z hz; rw [Submodule.mem_comap, mem_BT]; rw [mem_BT] at hz
    intro t
    obtain ⟨w, hw, hwz⟩ := hz t
    refine ⟨cone F u w - cone F v w, sub_mem (cone_mem u _ _ (by rw [hlk]; exact hw)) (cone_mem v _ _ hw), ?_⟩
    rw [map_sub, boundary_cone, boundary_cone, hwz, LinearMap.compLeft_apply, Function.comp_apply,
      LinearMap.sub_apply]; abel
  · intro a ha z hz h
    rw [mem_ZT] at ha hz; rw [mem_BT] at h
    have := fun t : Fin m => inj_pt (hD t) u v huv (hlk t) j (a t) (z t) (ha t) (hz t) (h t)
    exact ⟨mem_BT.mpr fun t => (this t).1, mem_BT.mpr fun t => (this t).2⟩

theorem gn_drop (m : ℕ) {K : ℕ → Set (Finset V)} (hD : ∀ t, Down (K t)) (hK : Monotone K) (j : ℕ)
    (h0 : cycles F (K m) j ≤ boundaries F (K m) j) : gn F (m + 1) K j ≤ gn F m K j := by
  have h := gq_le (shift F (m + 1) (Finset V →₀ F)) (shift F m (Finset V →₀ F))
    (LinearMap.funLeft F (Finset V →₀ F) (Fin.castSucc : Fin m → Fin (m + 1)))
    ⊥ ⊥ (ZT F (m + 1) K j) (BT F (m + 1) K j) (ZT F m K j) (BT F m K j)
    (by
      intro w; ext1 t
      by_cases h : t.1 = 0
      · have h' : (t.castSucc).1 = 0 := h
        simp only [shift, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, h, h', dite_true]
      · have h' : ¬ (t.castSucc).1 = 0 := h
        simp only [shift, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, h, h', dite_false]
        rfl)
    le_rfl (BT_le_ZT hD _) bot_le bot_le (BT_shift hK _) bot_le bot_le
    (by intro z hz; rw [Submodule.mem_comap, mem_ZT]; rw [mem_ZT] at hz; exact fun t => hz t.castSucc)
    (by intro z hz; rw [Submodule.mem_comap, mem_BT]; rw [mem_BT] at hz; exact fun t => hz t.castSucc)
    (by
      intro z hz hl
      rw [bot_sup_eq, mem_BT]; rw [mem_ZT] at hz; rw [mem_BT] at hl
      intro t
      refine Fin.lastCases ?_ (fun i => ?_) t
      · exact h0 (hz (Fin.last m))
      · exact hl i)
  have h2 : gq (shift F (m + 1) (Finset V →₀ F)) ⊥ ⊥ = 0 := by
    unfold gq; rw [bot_inf_eq, Submodule.map_bot, finrank_bot]
  unfold gn; omega

lemma gn_zero (K : ℕ → Set (Finset V)) (j : ℕ) : gn F 0 K j = 0 := by
  unfold gn gq
  exact Module.finrank_zero_of_subsingleton

/-- cones are acyclic -/
lemma cone_acyc (K : Set (Finset V)) (v : V) (h : ∀ s ∈ K, insert v s ∈ K) (j : ℕ) :
    cycles F K j ≤ boundaries F K j := by
  intro z hz
  refine ⟨cone F v z, ?_, ?_⟩
  · refine chains_map (cone F v) K K j (j + 1) ?_ z hz.1
    intro s hs hc a
    rw [cone_single]; split_ifs with h'
    · exact zero_mem _
    · exact single_mem (h s hs) (by rw [Finset.card_insert_of_notMem h', hc]) _
  · have : boundary F z = 0 := hz.2
    rw [boundary_cone, this]; simp

/-- the flag complex of the complete multipartite graph on `S` with parts the fibres of `π` -/
def Mp (S : Finset V) (π : V → V) : Set (Finset V) :=
  {s | s ⊆ S ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → π a ≠ π b}

lemma down_Mp (S : Finset V) (π : V → V) : Down (Mp S π) :=
  fun _ hs _ h => ⟨h.trans hs.1, fun a ha b hb => hs.2 a (h ha) b (h hb)⟩

lemma del_Mp (S : Finset V) (π : V → V) (v : V) : del (Mp S π) v = Mp (S.erase v) π := by
  ext s; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun a ha => Finset.mem_erase.mpr ⟨fun h => h3 (h ▸ ha), h1 ha⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.trans (Finset.erase_subset _ _), h2⟩, fun h => Finset.notMem_erase v S (h1 h)⟩

lemma lk_Mp (S : Finset V) (π : V → V) (v : V) (hv : v ∈ S) :
    lk (Mp S π) v = Mp (S.filter fun w => π w ≠ π v) π := by
  ext s; constructor
  · rintro ⟨h3, h1, h2⟩
    refine ⟨fun a ha => Finset.mem_filter.mpr ⟨h1 (Finset.mem_insert_of_mem ha), ?_⟩,
      fun a ha b hb => h2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
    exact h2 a (Finset.mem_insert_of_mem ha) v (Finset.mem_insert_self _ _) (fun h => h3 (h ▸ ha))
  · rintro ⟨h1, h2⟩
    have h3 : ∀ a ∈ s, π a ≠ π v := fun a ha => (Finset.mem_filter.mp (h1 ha)).2
    refine ⟨fun h => h3 v h rfl, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hv
      · exact (Finset.mem_filter.mp (h1 ha)).1
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha' | ha' <;> rcases Finset.mem_insert.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact (h3 b hb').symm
      · rw [hb']; exact h3 a ha'
      · exact h2 a ha' b hb' hab

lemma Mp_cone (S : Finset V) (π : V → V) (v : V) (hv : v ∈ S)
    (h : ∀ w ∈ S, π w = π v → w = v) (j : ℕ) : cycles F (Mp S π) j ≤ boundaries F (Mp S π) j := by
  apply cone_acyc _ v
  rintro s ⟨h1, h2⟩
  refine ⟨Finset.insert_subset hv h1, ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with ha' | ha' <;> rcases Finset.mem_insert.mp hb with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hab
  · rw [ha']; exact fun h' => hab (ha'.trans (h b (h1 hb') h'.symm).symm)
  · rw [hb']; exact fun h' => hab ((h a (h1 ha') h').trans hb'.symm)
  · exact h2 a ha' b hb' hab

lemma image_erase_eq (S : Finset V) (π : V → V) (u v : V) (hu : u ∈ S) (huv : u ≠ v)
    (h : π u = π v) : (S.erase v).image π = S.image π := by
  apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
  intro i hi
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
  by_cases hwv : w = v
  · subst hwv; exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩, h⟩
  · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩, rfl⟩

lemma image_filter_eq (S : Finset V) (π : V → V) (v : V) :
    (S.filter fun w => π w ≠ π v).image π = (S.image π).erase (π v) := by
  ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, w, h1, rfl⟩
  · rintro ⟨h1, w, h2, rfl⟩; exact ⟨w, ⟨h2, h1⟩, rfl⟩

theorem Mp_acyc (π : V → V) (N : ℕ) : ∀ (S : Finset V) (j : ℕ), S.card = N →
    j + 1 ≤ (S.image π).card → cycles F (Mp S π) j ≤ boundaries F (Mp S π) j := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S j hN hj
    obtain ⟨v, hv⟩ : S.Nonempty := by
      rw [← Finset.image_nonempty (f := π), ← Finset.card_pos]; omega
    by_cases hc : ∀ w ∈ S, π w = π v → w = v
    · exact Mp_cone S π v hv hc j
    push Not at hc
    obtain ⟨u, hu, huv, hne⟩ := hc
    have hlt : (S.erase v).card < N := by rw [← hN]; exact Finset.card_erase_lt_of_mem hv
    cases j with
    | zero =>
      intro z hz
      -- degree of the empty simplex
      refine ⟨cone F v z, ?_, ?_⟩
      · refine chains_map (cone F v) (Mp S π) (Mp S π) 0 1 ?_ z hz.1
        intro s hs hc a
        have hs0 : s = ∅ := Finset.card_eq_zero.mp hc
        subst hs0
        rw [cone_single, ite_eq_right (Finset.notMem_empty v)]
        refine single_mem (K := Mp S π) ⟨by simpa using hv, ?_⟩ (by simp) _
        intro a ha b hb hab
        simp at ha hb; subst ha; exact absurd hb.symm hab
      · have : boundary F z = 0 := hz.2
        rw [boundary_cone, this]; simp
    | succ j =>
      intro z hz
      have h1 : ann F v z ∈ boundaries F (lk (Mp S π) v) j := by
        rw [lk_Mp S π v hv]
        have hlt2 : (S.filter fun w => π w ≠ π v).card < N := by
          rw [← hN]; apply Finset.card_lt_card
          refine Finset.filter_ssubset.mpr ⟨v, hv, by simp⟩
        apply ih _ hlt2 _ j rfl
        · rw [image_filter_eq, Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hv)]; omega
        · rw [← lk_Mp S π v hv]
          refine ⟨ann_mem v j z hz.1, ?_⟩
          have : boundary F z = 0 := hz.2
          show boundary F _ = 0
          rw [boundary_ann, this]; simp
      have h2 := exact_pt (down_Mp S π) v j z hz h1
      rw [del_Mp] at h2
      refine (?_ : _ ⊔ boundaries F (Mp S π) (j + 1) ≤ boundaries F (Mp S π) (j + 1)) h2
      refine sup_le ?_ le_rfl
      refine (ih _ hlt (S.erase v) (j + 1) rfl ?_).trans ?_
      · rw [image_erase_eq S π u v hu hne huv]; exact hj
      · rw [← del_Mp]; exact boundaries_mono (del_sub _ _) _

lemma chains_Mp_bot (S : Finset V) (π : V → V) (j : ℕ) (h : (S.image π).card < j) :
    chains F (Mp S π) j = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  have : {s | s ∈ Mp S π ∧ s.card = j} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro s ⟨⟨h1, h2⟩, h3⟩
    have h4 : (s.image π).card = s.card := Finset.card_image_of_injOn (by
      intro a ha b hb hab; by_contra hne; exact h2 a ha b hb hne hab)
    have h5 := Finset.card_le_card (Finset.image_subset_image (f := π) h1)
    omega
  rw [chains, this] at hc
  simpa using hc

lemma boundaries_Mp_bot (S : Finset V) (π : V → V) (j : ℕ) (h : (S.image π).card ≤ j) :
    boundaries F (Mp S π) j = ⊥ := by
  rw [boundaries, chains_Mp_bot S π (j + 1) (by omega), Submodule.map_bot]

lemma gn_one (K : Set (Finset V)) (j : ℕ) (h : boundaries F K j = ⊥) :
    gn F 1 (fun _ => K) j = finrank F (cycles F K j) := by
  have hB : BT F 1 (fun _ => K) j = ⊥ := by
    rw [eq_bot_iff]; intro z hz; rw [mem_BT] at hz
    have h1 : ∀ t, z t = 0 := fun t => by have := hz t; rw [h] at this; exact this
    exact funext h1
  have hs : shift F 1 (Finset V →₀ F) = 0 := by
    refine LinearMap.ext fun c => funext fun t => ?_
    have : t.1 = 0 := by omega
    simp [shift, this]
  have h1 := gq_add (shift F 1 (Finset V →₀ F)) (ZT F 1 (fun _ => K) j) (BT F 1 (fun _ => K) j)
    (by rw [hB]; exact bot_le) (by rw [hB]; exact bot_le)
  rw [hs, Submodule.comap_zero, inf_top_eq, ← hs] at h1
  rw [show finrank F (BT F 1 (fun _ => K) j) = 0 by rw [hB]; simp, add_zero] at h1
  unfold gn; rw [h1]
  refine LinearEquiv.finrank_eq
    { toFun := fun z => ⟨z.1 0, mem_ZT.mp z.2 0⟩
      invFun := fun z => ⟨fun _ => z.1, mem_ZT.mpr fun _ => z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => Subtype.ext (funext fun t => by rw [Subsingleton.elim t 0])
      right_inv := fun _ => rfl }

lemma Mp_rec (π : V → V) (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (h : π u = π v) (j : ℕ) (hj : (S.image π).card ≤ j + 1) :
    finrank F (cycles F (Mp S π) (j + 1)) = finrank F (cycles F (Mp (S.erase v) π) (j + 1)) +
      finrank F (cycles F (Mp (S.filter fun w => π w ≠ π v) π) j) := by
  have h1 := gn_del (F := F) 1 (K := fun _ => Mp S π) (fun _ => down_Mp S π) (fun _ _ _ => le_rfl) v j
  have h2 := gn_twin (F := F) 1 (K := fun _ => Mp S π) (fun _ => down_Mp S π) u v huv
    (fun _ => by rw [lk_Mp S π v hv, lk_Mp S π u hu, h]) j
  simp only [del_Mp, lk_Mp S π v hv] at h1 h2
  rw [gn_one _ _ (boundaries_Mp_bot S π _ hj), gn_one _ _ (boundaries_Mp_bot _ π _ (by
      rw [image_erase_eq S π u v hu huv h]; exact hj)), gn_one _ _ (boundaries_Mp_bot _ π _ (by
      rw [image_filter_eq, Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hv)]; omega))] at h1 h2
  omega

theorem Mp_prod (π : V → V) (N : ℕ) : ∀ (S : Finset V) (j : ℕ), S.card = N →
    (S.image π).card = j →
    finrank F (cycles F (Mp S π) j) = ∏ i ∈ S.image π, ((S.filter fun w => π w = i).card - 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S j hN hj
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp only [Finset.image_empty, Finset.card_empty] at hj
      subst hj
      have h1 : cycles F (Mp (∅ : Finset V) π) 0 = Submodule.span F {Finsupp.single ∅ 1} := by
        apply le_antisymm
        · intro z hz
          have := hz.1
          rw [chains, Finsupp.supported_eq_span_single] at this
          refine Submodule.span_mono ?_ this
          rintro _ ⟨s, hs, rfl⟩
          have : s = ∅ := Finset.card_eq_zero.mp hs.2
          subst this; rfl
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          refine ⟨single_mem (K := Mp ∅ π) ⟨le_rfl, by simp⟩ rfl 1, ?_⟩
          show boundary F _ = 0
          rw [boundary_apply]
          exact Finset.sum_eq_zero fun v _ => by rw [ann_single, ite_eq_right (Finset.notMem_empty v)]
      rw [h1, finrank_span_singleton (by simp)]; simp
    have hvi := Finset.mem_image_of_mem π hv
    by_cases hc : ∀ w ∈ S, π w = π v → w = v
    · have h1 : cycles F (Mp S π) j = ⊥ := by
        rw [eq_bot_iff, ← boundaries_Mp_bot (F := F) S π j hj.le]; exact Mp_cone S π v hv hc j
      rw [h1, finrank_bot]
      symm
      apply Finset.prod_eq_zero hvi
      have : (S.filter fun w => π w = π v) = {v} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => hc w h.1 h.2, fun h => by subst h; exact ⟨hv, rfl⟩⟩
      rw [this]; rfl
    push Not at hc
    obtain ⟨u, hu, huv, hne⟩ := hc
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := Finset.card_pos.mpr ⟨_, hvi⟩; omega⟩
    have hlt : (S.erase v).card < N := by rw [← hN]; exact Finset.card_erase_lt_of_mem hv
    have hlt2 : (S.filter fun w => π w ≠ π v).card < N := by
      rw [← hN]; exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, hv, by simp⟩)
    rw [Mp_rec π S u v hu hv hne huv j hj.le, ih _ hlt _ _ rfl (by
      rw [image_erase_eq S π u v hu hne huv]; exact hj), ih _ hlt2 _ _ rfl (by
      rw [image_filter_eq, Finset.card_erase_of_mem hvi]; omega),
      image_erase_eq S π u v hu hne huv, image_filter_eq,
      ← Finset.mul_prod_erase _ _ hvi, ← Finset.mul_prod_erase _ _ hvi]
    have e1 : ∏ i ∈ (S.image π).erase (π v), (((S.erase v).filter fun w => π w = i).card - 1) =
        ∏ i ∈ (S.image π).erase (π v), ((S.filter fun w => π w = i).card - 1) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      congr 2; ext w; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h' => (Finset.mem_erase.mp hi).1
        (by rw [← h.2, h']), h.1⟩, h.2⟩⟩
    have e2 : ∏ i ∈ (S.image π).erase (π v), (((S.filter fun w => π w ≠ π v).filter
        fun w => π w = i).card - 1) =
        ∏ i ∈ (S.image π).erase (π v), ((S.filter fun w => π w = i).card - 1) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      congr 2; ext w; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact (Finset.mem_erase.mp hi).1⟩, h.2⟩⟩
    have e3 : ((S.erase v).filter fun w => π w = π v).card + 1 = (S.filter fun w => π w = π v).card := by
      rw [Finset.filter_erase]
      exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hv, rfl⟩)
    have e4 : 0 < ((S.erase v).filter fun w => π w = π v).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hu⟩, huv⟩⟩
    rw [e1, e2, ← e3]
    obtain ⟨c, hc⟩ : ∃ c, ((S.erase v).filter fun w => π w = π v).card = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos e4).symm⟩
    rw [hc]; simp only [Nat.add_sub_cancel]; ring
end Pers

section Ineq
lemma bern (q : ℕ) (hq : 1 ≤ q) (x : ℕ) :
    (x : ℝ) * (1 + 1 / q) ^ q ≤ q * (1 + 1 / q : ℝ) ^ x := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : (0 : ℝ) < 1 + 1 / q := by positivity
  rcases le_total q x with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := one_add_mul_le_pow (a := (1 / q : ℝ)) (by have : (0 : ℝ) < 1 / q := by positivity
                                                         linarith) d
    rw [pow_add]
    have h2 : ((q + d : ℕ) : ℝ) = q * (1 + d * (1 / q)) := by push_cast; field_simp
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ q * (1 + 1 / q) ^ q)
    nlinarith
  · have key : ∀ d, x + d ≤ q → (x : ℝ) * (1 + 1 / q) ^ d ≤ x + d := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 : ((x : ℝ) + d) * (1 / q) ≤ 1 := by
          rw [mul_one_div, div_le_one hq']; exact_mod_cast (by omega : x + d ≤ q)
        rw [pow_succ, ← mul_assoc]
        have := mul_le_mul_of_nonneg_right h1 hr.le
        push_cast; nlinarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := key d le_rfl
    rw [pow_add, mul_left_comm, ← mul_assoc]
    push_cast at h1 ⊢
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 + 1 / ((x:ℝ) + d)) ^ x)
    nlinarith

lemma prod_le_aux {α β : Type*} (I : Finset α) (J : Finset β) (x : α → ℕ) (y : β → ℕ)
    (hc : I.card = J.card) (hs : ∑ i ∈ I, x i = ∑ i ∈ J, y i) (q : ℕ) (hq : 1 ≤ q)
    (hy : ∀ i ∈ J, y i = q ∨ y i = q + 1) : ∏ i ∈ I, x i ≤ ∏ i ∈ J, y i := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set r : ℝ := 1 + 1 / q with hr
  have hr0 : 0 < r := by positivity
  have h1 : (∏ i ∈ I, (x i : ℝ)) * (r ^ q) ^ I.card ≤ q ^ I.card * r ^ (∑ i ∈ I, x i) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => bern q hq (x i)
  have h2 : (∏ i ∈ J, (y i : ℝ)) * (r ^ q) ^ J.card = q ^ J.card * r ^ (∑ i ∈ J, y i) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rcases hy i hi with h | h <;> rw [h]
    rw [pow_succ, hr]; push_cast; field_simp
  rw [hc, hs, ← h2] at h1
  have := le_of_mul_le_mul_right h1 (by positivity)
  exact_mod_cast this

lemma prod_le {α β : Type*} (I : Finset α) (J : Finset β) (x : α → ℕ) (y : β → ℕ)
    (hc : I.card = J.card) (hs : ∑ i ∈ I, x i = ∑ i ∈ J, y i) (q : ℕ)
    (hy : ∀ i ∈ J, y i = q ∨ y i = q + 1) : ∏ i ∈ I, x i ≤ ∏ i ∈ J, y i := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · by_cases h : ∀ i ∈ J, y i = 1
    · exact prod_le_aux I J x y hc hs 1 le_rfl fun i hi => Or.inl (h i hi)
    · push Not at h
      obtain ⟨i0, hi0, h0⟩ := h
      have h1 : ∑ i ∈ J, y i < J.card := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i0, hi0, ?_⟩
        · rcases hy i hi with h | h <;> omega
        · rcases hy i0 hi0 with h | h <;> omega
      have h2 : ∃ i ∈ I, x i = 0 := by
        by_contra hcon; push Not at hcon
        have : I.card ≤ ∑ i ∈ I, x i := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (hcon i hi)
        omega
      obtain ⟨i, hi, hx⟩ := h2
      rw [Finset.prod_eq_zero hi hx]; exact Nat.zero_le _
  · exact prod_le_aux I J x y hc hs q hq hy
end Ineq

section Main
variable {F : Type*} [Field F] {V : Type*} [Fintype V] [LinearOrder V]

lemma gn_congr (m : ℕ) (K K' : ℕ → Set (Finset V)) (j : ℕ) (h : ∀ t < m, K t = K' t) :
    gn F m K j = gn F m K' j := by
  have h1 : ZT F m K j = ZT F m K' j := by
    ext z; rw [mem_ZT, mem_ZT]; exact forall_congr' fun t => by rw [h t t.2]
  have h2 : BT F m K j = BT F m K' j := by
    ext z; rw [mem_BT, mem_BT]; exact forall_congr' fun t => by rw [h t t.2]
  unfold gn; rw [h1, h2]

/-- a filtration of graphs: `P t` is the vertex set and `A t` the adjacency relation at time `t` -/
structure Filt (P : ℕ → V → Prop) (A : ℕ → V → V → Prop) : Prop where
  symm : ∀ t a b, A t a b → A t b a
  irr : ∀ t a, ¬ A t a a
  pres : ∀ t a b, A t a b → P t a
  monoP : ∀ s t, s ≤ t → ∀ a, P s a → P t a
  monoA : ∀ s t, s ≤ t → ∀ a b, A s a b → A t a b

/-- flag complexes of the blow-up along `π` -/
def Kp (P : ℕ → V → Prop) (A : ℕ → V → V → Prop) (π : V → V) (t : ℕ) : Set (Finset V) :=
  {s | (∀ a ∈ s, P t (π a)) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → A t (π a) (π b)}

/-- link of a vertex of type `i` in the blow-up -/
def Lp (P : ℕ → V → Prop) (A : ℕ → V → V → Prop) (π : V → V) (i : V) (t : ℕ) : Set (Finset V) :=
  {s | P t i ∧ (∀ a ∈ s, P t (π a) ∧ A t i (π a)) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → A t (π a) (π b)}

variable {P : ℕ → V → Prop} {A : ℕ → V → V → Prop}

lemma down_Kp (π : V → V) (t : ℕ) : Down (Kp P A π t) :=
  fun _ hs _ h => ⟨fun a ha => hs.1 a (h ha), fun a ha b hb => hs.2 a (h ha) b (h hb)⟩

lemma mono_Kp (hF : Filt P A) (π : V → V) : Monotone (Kp P A π) :=
  fun s t h _ hx => ⟨fun a ha => hF.monoP s t h _ (hx.1 a ha),
    fun a ha b hb hab => hF.monoA s t h _ _ (hx.2 a ha b hb hab)⟩

lemma lk_Kp (hF : Filt P A) (π : V → V) (v : V) (t : ℕ) :
    lk (Kp P A π t) v = Lp P A π (π v) t := by
  ext s; constructor
  · rintro ⟨h3, h1, h2⟩
    exact ⟨h1 v (Finset.mem_insert_self _ _), fun a ha => ⟨h1 a (Finset.mem_insert_of_mem ha),
      h2 v (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha) (fun h => h3 (by rw [h]; exact ha))⟩,
      fun a ha b hb => h2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun h => hF.irr t _ (h1 v h).2, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with ha' | ha'
      · rw [ha']; exact h0
      · exact (h1 a ha').1
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha' | ha' <;> rcases Finset.mem_insert.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact (h1 b hb').2
      · rw [hb']; exact hF.symm _ _ _ (h1 a ha').2
      · exact h2 a ha' b hb' hab

lemma del_Kp_update (π : V → V) (v i : V) (t : ℕ) :
    del (Kp P A (Function.update π v i) t) v = del (Kp P A π t) v := by
  ext s
  simp only [del, Kp, Set.mem_setOf_eq]
  refine and_congr_left fun hv => ?_
  have h : ∀ a ∈ s, Function.update π v i a = π a :=
    fun a ha => Function.update_of_ne (fun h => hv (by rw [← h]; exact ha)) _ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => h a ha ▸ h1 a ha, fun a ha b hb hab => h a ha ▸ h b hb ▸ h2 a ha b hb hab⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => (h a ha).symm ▸ h1 a ha,
      fun a ha b hb hab => by rw [h a ha, h b hb]; exact h2 a ha b hb hab⟩

lemma Lp_update (π : V → V) (v i i0 : V) (t : ℕ) (h1 : ¬ A t i (π v)) (h2 : ¬ A t i i0) :
    Lp P A (Function.update π v i0) i t = Lp P A π i t := by
  have key : ∀ π' : V → V, ¬ A t i (π' v) → ∀ s ∈ Lp P A π' i t, v ∉ s :=
    fun π' h s hs hv => h (hs.2.1 v hv).2
  have h : ∀ s : Finset V, v ∉ s → ∀ a ∈ s, Function.update π v i0 a = π a :=
    fun s hv a ha => Function.update_of_ne (fun h => hv (by rw [← h]; exact ha)) _ _
  ext s; constructor
  · intro hs
    have hv := h s (key _ (by rw [Function.update_self]; exact h2) s hs)
    exact ⟨hs.1, fun a ha => by have := hs.2.1 a ha; rwa [hv a ha] at this,
      fun a ha b hb hab => by have := hs.2.2 a ha b hb hab; rwa [hv a ha, hv b hb] at this⟩
  · intro hs
    have hv := h s (key _ h1 s hs)
    exact ⟨hs.1, fun a ha => by rw [hv a ha]; exact hs.2.1 a ha,
      fun a ha b hb hab => by rw [hv a ha, hv b hb]; exact hs.2.2 a ha b hb hab⟩

/-- symmetrization: all vertices of type `i'` become vertices of type `i` -/
lemma merge (hF : Filt P A) (m j : ℕ) (i i' : V) (hii : i ≠ i') (hA : ∀ t, ¬ A t i i') (N : ℕ) :
    ∀ π : V → V, (Finset.univ.filter fun w => π w = i').card = N → (∃ u, π u = i) →
      gn F m (Lp P A π i') j ≤ gn F m (Lp P A π i) j →
      ∃ π' : V → V, Finset.univ.image π' ⊆ (Finset.univ.image π).erase i' ∧
        gn F m (Kp P A π) (j + 1) ≤ gn F m (Kp P A π') (j + 1) := by
  have hA' : ∀ t, ¬ A t i' i := fun t h => hA t (hF.symm _ _ _ h)
  induction N with
  | zero =>
    intro π hN _ _
    refine ⟨π, fun x hx => Finset.mem_erase.mpr ⟨?_, hx⟩, le_rfl⟩
    rintro rfl
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hx
    have := Finset.card_eq_zero.mp hN
    exact Finset.notMem_empty w (this ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
  | succ N ih =>
    intro π hN ⟨u, hu⟩ hle
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter fun w => π w = i').card)
    have hvi := (Finset.mem_filter.mp hv).2
    have huv : u ≠ v := by rintro rfl; exact hii (hu.symm.trans hvi)
    set π1 := Function.update π v i with hπ1
    have h1u : π1 u = i := by rw [hπ1, Function.update_of_ne huv, hu]
    have h1v : π1 v = i := by rw [hπ1, Function.update_self]
    have e1 : Lp P A π1 i = Lp P A π i := funext fun t =>
      Lp_update π v i i t (by rw [hvi]; exact hA t) (hF.irr t i)
    have e2 : Lp P A π1 i' = Lp P A π i' := funext fun t =>
      Lp_update π v i' i t (by rw [hvi]; exact hF.irr t i') (hA' t)
    have hdel := gn_del (F := F) m (down_Kp (P := P) (A := A) π) (mono_Kp hF π) v j
    have htwin := gn_twin (F := F) m (down_Kp (P := P) (A := A) π1) u v huv
      (fun t => by rw [lk_Kp hF, lk_Kp hF, h1u, h1v]) j
    simp only [lk_Kp hF, hvi] at hdel
    simp only [lk_Kp hF, h1v] at htwin
    have e5 : (fun t => del (Kp P A π1 t) v) = fun t => del (Kp P A π t) v :=
      funext fun t => del_Kp_update π v i t
    rw [e5] at htwin
    have e3 : (fun t => Lp P A π i' t) = Lp P A π i' := rfl
    have e4 : (fun t => Lp P A π1 i t) = Lp P A π i := e1
    rw [e3] at hdel
    rw [e4] at htwin
    obtain ⟨π', h1, h2⟩ := ih π1 (by
        have : (Finset.univ.filter fun w => π1 w = i') =
            (Finset.univ.filter fun w => π w = i').erase v := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          by_cases hw : w = v
          · subst hw; simp [h1v, hii]
          · simp [hπ1, Function.update_of_ne hw, hw]
        rw [this, Finset.card_erase_of_mem hv, hN]; rfl) ⟨u, h1u⟩ (by rw [e1, e2]; exact hle)
    refine ⟨π', h1.trans (Finset.erase_subset_erase _ ?_), by omega⟩
    intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hw : w = v
    · subst hw; rw [h1v, ← hu]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [hπ1, Function.update_of_ne hw]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma Kp_sub_Mp (hF : Filt P A) (π : V → V) (t : ℕ) : Kp P A π t ⊆ Mp Finset.univ π :=
  fun s hs => ⟨Finset.subset_univ _, fun a ha b hb hab h =>
    hF.irr t (π b) (by have := hs.2 a ha b hb hab; rwa [h] at this)⟩

lemma small (hF : Filt P A) (π : V → V) (m j : ℕ) (h : (Finset.univ.image π).card ≤ j) :
    gn F (m + 1) (Kp P A π) j ≤ finrank F (cycles F (Mp Finset.univ π) j) := by
  have hB : BT F (m + 1) (Kp P A π) j = ⊥ := by
    rw [eq_bot_iff]; intro z hz; rw [mem_BT] at hz
    have h1 : ∀ t, z t = 0 := fun t => by
      have := boundaries_mono (Kp_sub_Mp hF π t) j (hz t)
      rw [boundaries_Mp_bot _ _ _ h] at this; exact this
    exact funext h1
  unfold gn gq
  rw [hB]
  refine (Submodule.finrank_map_le _ _).trans ?_
  have hm : ∀ z ∈ (ZT F (m + 1) (Kp P A π) j ⊓
      (⊥ : Submodule F (Fin (m + 1) → Finset V →₀ F)).comap (shift F (m + 1) _)),
      (LinearMap.proj (Fin.last m) : (Fin (m + 1) → Finset V →₀ F) →ₗ[F] _) z ∈
        cycles F (Mp Finset.univ π) j :=
    fun z hz => cycles_mono (Kp_sub_Mp hF π _) j (mem_ZT.mp hz.1 (Fin.last m))
  refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.restrict _ hm) ?_
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨z, hz⟩ h0
  have h0' : z (Fin.last m) = 0 := congrArg Subtype.val h0
  apply Subtype.ext
  funext t
  refine Fin.lastCases h0' (fun i => ?_) t
  have h1 : shift F (m + 1) (Finset V →₀ F) z = 0 := hz.2
  have h2 := congrFun h1 i.succ
  have h3 : shift F (m + 1) (Finset V →₀ F) z i.succ = z i.castSucc := by
    simp only [shift, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dite_eq_right (by simp)]; rfl
  rw [h3] at h2; exact h2

theorem main_bound (j M : ℕ)
    (hM : ∀ π : V → V, (Finset.univ.image π).card ≤ j + 1 →
      finrank F (cycles F (Mp Finset.univ π) (j + 1)) ≤ M) (m : ℕ) :
    ∀ (N : ℕ) (P : ℕ → V → Prop) (A : ℕ → V → V → Prop) (π : V → V), Filt P A →
      (Finset.univ.image π).card = N → gn F m (Kp P A π) (j + 1) ≤ M := by
  induction m with
  | zero => intro N P A π _ _; rw [gn_zero]; exact Nat.zero_le _
  | succ m ihm =>
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro P A π hF hN
    by_cases hr : (Finset.univ.image π).card ≤ j + 1
    · exact (small hF π m (j + 1) hr).trans (hM π hr)
    push Not at hr
    by_cases hall : ∀ i ∈ Finset.univ.image π, ∀ i' ∈ Finset.univ.image π, i ≠ i' → A m i i'
    · -- the last complex has no homology in this degree
      have hK : Kp P A π m = Mp Finset.univ π := by
        apply Set.Subset.antisymm (Kp_sub_Mp hF π m)
        rintro s ⟨-, hs⟩
        have hi : ∀ a, π a ∈ Finset.univ.image π :=
          fun a => Finset.mem_image_of_mem _ (Finset.mem_univ _)
        refine ⟨fun a _ => ?_, fun a ha b hb hab => hall _ (hi a) _ (hi b) (hs a ha b hb hab)⟩
        obtain ⟨i', hi', hne⟩ := Finset.exists_mem_ne (by omega : 1 < (Finset.univ.image π).card) (π a)
        exact hF.pres _ _ _ (hall _ (hi a) i' hi' hne.symm)
      refine (gn_drop m (down_Kp π) (mono_Kp hF π) (j + 1) ?_).trans (ihm N P A π hF hN)
      rw [hK]
      exact Mp_acyc π _ Finset.univ (j + 1) rfl hr
    push Not at hall
    obtain ⟨i, hi, i', hi', hne, hA⟩ := hall
    -- freeze the filtration after time `m`
    set P' : ℕ → V → Prop := fun t => P (min t m) with hP'
    set A' : ℕ → V → V → Prop := fun t => A (min t m) with hA'
    have hF' : Filt P' A' :=
      ⟨fun t => hF.symm _, fun t => hF.irr _, fun t => hF.pres _,
        fun s t h => hF.monoP _ _ (min_le_min_right _ h),
        fun s t h => hF.monoA _ _ (min_le_min_right _ h)⟩
    have hAn : ∀ t, ¬ A' t i i' := fun t h => hA (hF.monoA _ _ (min_le_right _ _) _ _ h)
    have hcg : gn F (m + 1) (Kp P A π) (j + 1) = gn F (m + 1) (Kp P' A' π) (j + 1) := by
      apply gn_congr; intro t ht
      have : min t m = t := min_eq_left (by omega)
      simp only [Kp, hP', hA', this]
    rw [hcg]
    have fin : ∀ i0 ∈ Finset.univ.image π, (∃ π' : V → V,
        Finset.univ.image π' ⊆ (Finset.univ.image π).erase i0 ∧
        gn F (m + 1) (Kp P' A' π) (j + 1) ≤ gn F (m + 1) (Kp P' A' π') (j + 1)) →
        gn F (m + 1) (Kp P' A' π) (j + 1) ≤ M := by
      rintro i0 hi0 ⟨π', h1, h2⟩
      refine h2.trans (ih _ ?_ P' A' π' hF' rfl)
      rw [← hN]
      exact (Finset.card_le_card h1).trans_lt (Finset.card_erase_lt_of_mem hi0)
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hi
    obtain ⟨u', _, hu'⟩ := Finset.mem_image.mp hi'
    rcases le_total (gn F (m + 1) (Lp P' A' π i') j) (gn F (m + 1) (Lp P' A' π i) j) with h | h
    · exact fin i' hi' (merge hF' (m + 1) j i i' hne hAn _ π rfl ⟨u, hu⟩ h)
    · exact fin i hi (merge hF' (m + 1) j i' i hne.symm
        (fun t h => hAn t (hF'.symm _ _ _ h)) _ π rfl ⟨u', hu'⟩ h)
end Main

section Turan
variable {F : Type*} [Field F]

/-- the colouring of the Turán graph -/
def tcol (n j : ℕ) (v : Fin n) : Fin n := ⟨v.1 % j, (Nat.mod_le _ _).trans_lt v.2⟩

lemma sum_fibre {n : ℕ} (π : Fin n → Fin n) :
    ∑ i ∈ Finset.univ.image π, ((Finset.univ.filter fun w => π w = i).card - 1) =
      n - (Finset.univ.image π).card := by
  have h1 := Finset.card_eq_sum_card_image π (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ∀ i ∈ Finset.univ.image π, 1 ≤ (Finset.univ.filter fun w => π w = i).card := by
    intro i hi
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hi
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  rw [Finset.sum_tsub_distrib _ h2, ← h1, Finset.card_eq_sum_ones]

lemma tcol_fibre (n j : ℕ) (hj : 0 < j) (i : Fin n) (hi : i.1 < j) :
    (Finset.univ.filter fun w => tcol n j w = i).card = n / j + if i.1 < n % j then 1 else 0 := by
  have h1 := Nat.count_modEq_card (b := n) hj i.1
  rw [Nat.mod_eq_of_lt hi] at h1
  rw [← h1, Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    have := congrArg Fin.val (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.2, ?_⟩
    show a.1 % j = i.1 % j
    rw [Nat.mod_eq_of_lt hi]; exact this
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hb
    refine ⟨⟨b, Finset.mem_range.mp h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, rfl⟩
    have h3 : b % j = i.1 % j := h2
    rw [Nat.mod_eq_of_lt hi] at h3; exact h3

lemma tcol_image (n j : ℕ) (hj : 0 < j) (hn : j ≤ n) : (Finset.univ.image (tcol n j)).card = j := by
  have : (Finset.univ.image (tcol n j)).image Fin.val = Finset.range j := by
    ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact Nat.mod_lt _ hj
    · intro hx; exact ⟨tcol n j ⟨x, by omega⟩, ⟨_, rfl⟩, Nat.mod_eq_of_lt hx⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]

theorem turan_max (n j : ℕ) (hj : 0 < j) (π : Fin n → Fin n) (h : (Finset.univ.image π).card ≤ j) :
    finrank F (cycles F (Mp Finset.univ π) j) ≤
      finrank F (cycles F (Mp Finset.univ (tcol n j)) j) := by
  rcases Nat.lt_or_ge (Finset.univ.image π).card j with hlt | hge
  · have : cycles F (Mp Finset.univ π) j = ⊥ := by
      rw [cycles, chains_Mp_bot _ _ _ hlt, bot_inf_eq]
    rw [this, finrank_bot]; exact Nat.zero_le _
  have hc : (Finset.univ.image π).card = j := le_antisymm h hge
  have hn : j ≤ n := by
    rw [← hc]; exact Finset.card_image_le.trans (by simp)
  have hc' := tcol_image n j hj hn
  rw [Mp_prod π _ _ j rfl hc, Mp_prod (tcol n j) _ _ j rfl hc']
  refine prod_le _ _ _ _ (hc.trans hc'.symm) ?_ (n / j - 1) ?_
  · rw [sum_fibre, sum_fibre, hc, hc']
  · intro i hi
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    have h1 : 1 ≤ n / j := (Nat.one_le_div_iff hj).mpr hn
    rw [tcol_fibre n j hj _ (Nat.mod_lt _ hj)]
    split_ifs <;> omega

lemma flag_turan (n j : ℕ) :
    flag (SimpleGraph.toSubgraph (SimpleGraph.turanGraph n j) le_top) =
      Mp Finset.univ (tcol n j) := by
  ext s
  constructor
  · rintro ⟨-, h⟩
    exact ⟨Finset.subset_univ _, fun a ha b hb hab h' => h a ha b hb hab (congrArg Fin.val h')⟩
  · rintro ⟨-, h⟩
    exact ⟨fun _ _ => trivial, fun a ha b hb hab h' => h a ha b hb hab (Fin.ext h')⟩

lemma betti_turan (n k : ℕ) :
    betti F (flag (SimpleGraph.toSubgraph (SimpleGraph.turanGraph n (k + 1)) le_top)) k =
      finrank F (cycles F (Mp Finset.univ (tcol n (k + 1))) (k + 1)) := by
  rw [flag_turan]
  have h : (Finset.univ.image (tcol n (k + 1))).card ≤ k + 1 := by
    rcases le_total (k + 1) n with h | h
    · exact (tcol_image n (k + 1) (Nat.succ_pos k) h).le
    · exact Finset.card_image_le.trans (by simpa using h)
  exact SubQuot.finrank_eq _ _ (boundaries_Mp_bot _ _ _ h)
end Turan

section Count
variable {F : Type*} [Field F] {V : Type*} [Fintype V] [LinearOrder V]

lemma coef_zero {M ι : Type*} [AddCommMonoid M] [Module F M] [Fintype ι] [DecidableEq ι]
    {p : ι → Prop} (e : M ≃ₗ[F] ({i // p i} → F)) (c : ι → F) (q : ι → Prop) [DecidablePred q]
    (h : ∑ i, c i • e.symm (fun i' => if i'.1 = i ∧ q i then 1 else 0) = 0)
    (i0 : ι) (hp : p i0) (hq : q i0) : c i0 = 0 := by
  have h4 := congrFun (congrArg e h) ⟨i0, hp⟩
  rw [map_sum, map_zero, Finset.sum_apply, Finset.sum_eq_single i0] at h4
  · simpa [hq] using h4
  · intro i _ hi
    simp [hi.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1000000 in
theorem card_le_gn (m k : ℕ) (K : ℕ → Set (Finset V)) (hD : ∀ t, Down (K t)) (hK : Monotone K)
    (B : Barcode F (fun t : Fin m => Homology F (K t) k)
      (fun s t h => homologyMap F (hK h) k)) : Fintype.card B.ι ≤ gn F m K (k + 1) := by
  classical
  let X : B.ι → ∀ t : Fin m, Homology F (K t) k := fun i t =>
    (B.iso t).symm fun i' => if i'.1 = i ∧ B.death i = t.1 + 1 then 1 else 0
  have hrep : ∀ (i : B.ι) (t : Fin m), ∃ z : cycles F (K t) (k + 1),
      SubQuot.mk (boundaries F (K t) (k + 1)) z = X i t :=
    fun i t => SubQuot.mk_surj _ _
  choose z hz using hrep
  let y : B.ι → (Fin m → Finset V →₀ F) := fun i t => (z i t : Finset V →₀ F)
  have hmem : ∀ i, y i ∈ ZT F m K (k + 1) ⊓ (BT F m K (k + 1)).comap (shift F m _) := by
    intro i
    refine ⟨mem_ZT.mpr fun t => (z i t).2, ?_⟩
    show shift F m _ (y i) ∈ BT F m K (k + 1)
    rw [mem_BT]
    intro t
    by_cases ht : t.1 = 0
    · simp [shift, ht]
    simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, ht, dite_false]
    set s : Fin m := ⟨t.1 - 1, by omega⟩ with hs
    have hst : s ≤ t := by rw [Fin.le_def]; simp [hs]
    have h1 : homologyMap F (hK hst) k (X i s) = 0 := by
      apply (B.iso t).injective
      rw [map_zero]; funext i'
      rw [B.compat s t hst]
      split_ifs with hb
      · simp only [X, LinearEquiv.apply_symm_apply, Pi.zero_apply]
        rw [ite_eq_right]
        rintro ⟨h2, h3⟩
        have h4 := i'.2.2
        rw [h2, h3] at h4
        simp only [hs] at h4; omega
      · rfl
    rw [← hz i s] at h1
    exact (SubQuot.mk_eq_zero _ (Submodule.inclusion (cycles_mono (hK hst) (k + 1)) (z i s))).mp h1
  have hli : LinearIndependent F fun i => (BT F m K (k + 1)).mkQ (y i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i0
    have h1 : ∑ i, c i • y i ∈ BT F m K (k + 1) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa using hc
    have hd := B.death_le i0
    have hbd := B.birth_lt_death i0
    let t : Fin m := ⟨B.death i0 - 1, by omega⟩
    have h2 := mem_BT.mp h1 t
    have h3 : ∑ i, c i • X i t = 0 := by
      have : ∑ i, c i • X i t =
          SubQuot.mk (boundaries F (K t) (k + 1)) (∑ i, c i • z i t) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hz i t]
      rw [this, SubQuot.mk_eq_zero]
      have e : ((∑ i, c i • z i t : cycles F (K t) (k + 1)) : Finset V →₀ F) = (∑ i, c i • y i) t := by
        rw [Finset.sum_apply, Submodule.coe_sum]; rfl
      rw [e]; exact h2
    exact coef_zero (B.iso t) c (fun i => B.death i = t.1 + 1) h3 i0
      (by simp only [t]; omega) (by simp only [t]; omega)
  have hli2 : LinearIndependent F fun i =>
      (⟨(BT F m K (k + 1)).mkQ (y i), Submodule.mem_map_of_mem (hmem i)⟩ :
        ↥((ZT F m K (k + 1) ⊓ (BT F m K (k + 1)).comap (shift F m _)).map (BT F m K (k + 1)).mkQ)) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  exact hli2.fintype_card_le_finrank
end Count

section Existence
/-! Barcodes exist, so the statement above is not vacuous (this section is not used in the proof). -/
universe u
variable {F : Type*} [Field F]

theorem exists_barcode {m : ℕ} (D : ℕ) : ∀ (M : Fin m → Type u) [∀ t, AddCommGroup (M t)]
    [∀ t, Module F (M t)] [∀ t, FiniteDimensional F (M t)]
    (φ : ∀ s t : Fin m, s ≤ t → (M s →ₗ[F] M t))
    (_ : ∀ t x, φ t t le_rfl x = x)
    (_ : ∀ r s t (h : r ≤ s) (h' : s ≤ t) x, φ s t h' (φ r s h x) = φ r t (h.trans h') x),
    ∑ t, finrank F (M t) = D → Nonempty (Barcode F M φ) := by
  classical
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro M _ _ _ φ hid hcomp hD
  by_cases h0 : ∀ t, finrank F (M t) = 0
  · have hs : ∀ t, Subsingleton (M t) := fun t => Module.finrank_zero_iff.mp (h0 t)
    exact ⟨{ ι := Empty
             birth := fun i => i.elim
             death := fun i => i.elim
             birth_lt_death := fun i => i.elim
             death_le := fun i => i.elim
             iso := fun t => LinearEquiv.ofBijective (0 : M t →ₗ[F] _)
               ⟨fun a b _ => Subsingleton.elim a b, fun g => ⟨0, funext fun i => i.1.elim⟩⟩
             compat := fun _ _ _ _ i => i.1.elim }⟩
  push Not at h0
  -- the first nonzero space
  obtain ⟨t0, ht0, hmin⟩ : ∃ t0, finrank F (M t0) ≠ 0 ∧ ∀ t < t0, finrank F (M t) = 0 := by
    have hne : (Finset.univ.filter fun t => finrank F (M t) ≠ 0).Nonempty :=
      h0.imp fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    refine ⟨Finset.min' _ hne, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun t ht => ?_⟩
    by_contra hcon
    exact absurd (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)) (not_le.mpr ht)
  have hsub : ∀ t < t0, ∀ y : M t, y = 0 := fun t ht y =>
    (Module.finrank_zero_iff.mp (hmin t ht)).elim y 0
  obtain ⟨x, hx⟩ : ∃ x : M t0, x ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact ht0 (Module.finrank_zero_iff.mpr ⟨fun a b => (hcon a).trans (hcon b).symm⟩)
  let X : ∀ t, M t := fun t => if h : t0 ≤ t then φ t0 t h x else 0
  have hXφ : ∀ s t (h : s ≤ t), t0 ≤ s → φ s t h (X s) = X t := by
    intro s t h hs
    simp only [X, hs, hs.trans h, dite_true]; exact hcomp _ _ _ _ _ _
  -- the last index at which `x` survives
  obtain ⟨e, he0, hXe, hmax⟩ : ∃ e, t0 ≤ e ∧ X e ≠ 0 ∧ ∀ t, e < t → X t = 0 := by
    have hne : (Finset.univ.filter fun t => X t ≠ 0).Nonempty :=
      ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [X, le_rfl, dite_true, hid]; exact hx⟩⟩
    have h1 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    refine ⟨Finset.max' _ hne, ?_, h1, fun t ht => ?_⟩
    · by_contra hcon; exact h1 (by simp only [X, hcon, dite_false])
    · by_contra hcon
      exact absurd (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)) (not_le.mpr ht)
  obtain ⟨l, hl⟩ : ∃ l : M e →ₗ[F] F, l (X e) = 1 := by
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual F (M e), f (X e) ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hXe ((Module.forall_dual_apply_eq_zero_iff F _).mp hcon)
    exact ⟨(f (X e))⁻¹ • f, by simp [hf]⟩
  let L : ∀ t, M t →ₗ[F] F := fun t => if h : t ≤ e then l ∘ₗ φ t e h else 0
  have hLφ : ∀ s t (h : s ≤ t), t ≤ e → ∀ y, L t (φ s t h y) = L s y := by
    intro s t h ht y
    simp only [L, ht, h.trans ht, dite_true, LinearMap.comp_apply, hcomp]
  have hLgt : ∀ t, e < t → ∀ y, L t y = 0 := by
    intro t ht y; simp only [L, not_le.mpr ht, dite_false, LinearMap.zero_apply]
  have hLX : ∀ t, t0 ≤ t → t ≤ e → L t (X t) = 1 := by
    intro t h1 h2
    simp only [L, h2, dite_true, LinearMap.comp_apply]; rw [hXφ t e h2 h1, hl]
  let N : ∀ t, Submodule F (M t) := fun t => LinearMap.ker (L t)
  have hNφ : ∀ s t (h : s ≤ t), ∀ y ∈ N s, φ s t h y ∈ N t := by
    intro s t h y hy
    show L t _ = 0
    rcases le_or_gt t e with ht | ht
    · rw [hLφ s t h ht]; exact hy
    · exact hLgt t ht _
  have hp : ∀ t y, y - L t y • X t ∈ N t := by
    intro t y
    show L t _ = 0
    rcases le_or_gt t e with ht | ht
    · rcases le_or_gt t0 t with h | h
      · rw [map_sub, map_smul, hLX t h ht]; simp
      · rw [hsub t h y]; simp
    · exact hLgt t ht _
  let p : ∀ t, M t →ₗ[F] N t := fun t =>
    LinearMap.codRestrict (N t) (LinearMap.id - (L t).smulRight (X t)) (hp t)
  have hpv : ∀ t y, ((p t y : N t) : M t) = y - L t y • X t := fun t y => rfl
  have hpN : ∀ t (y : N t), p t y = y := by
    intro t y; apply Subtype.ext
    have : L t y = 0 := y.2
    rw [hpv, this, zero_smul, sub_zero]
  -- the induction hypothesis for the complement
  obtain ⟨B⟩ := ih (∑ t, finrank F (N t)) (by
      rw [← hD]
      refine Finset.sum_lt_sum (fun t _ => Submodule.finrank_le _) ⟨e, Finset.mem_univ _, ?_⟩
      refine Submodule.finrank_lt (fun h => ?_)
      have h1 : X e ∈ N e := h ▸ Submodule.mem_top
      have h2 : L e (X e) = 0 := h1
      rw [hLX e he0 le_rfl] at h2; exact one_ne_zero h2)
    (fun t => N t) (fun s t h => (φ s t h).restrict (hNφ s t h))
    (fun t y => Subtype.ext (hid t y)) (fun r s t h h' y => Subtype.ext (hcomp r s t h h' y)) rfl
  let bi : Option B.ι → ℕ := fun i => i.elim t0.1 B.birth
  let de : Option B.ι → ℕ := fun i => i.elim (e.1 + 1) B.death
  let I : ∀ t : Fin m, M t →ₗ[F] ({i // bi i ≤ t.1 ∧ t.1 < de i} → F) := fun t =>
    { toFun := fun y i => match i with
        | ⟨none, _⟩ => L t y
        | ⟨some i, h⟩ => B.iso t (p t y) ⟨i, h⟩
      map_add' := by
        intro a b; funext i
        rcases i with ⟨_ | i, h⟩ <;> simp
      map_smul' := by
        intro a b; funext i
        rcases i with ⟨_ | i, h⟩ <;> simp }
  have hInone : ∀ t y h, I t y ⟨none, h⟩ = L t y := fun _ _ _ => rfl
  have hIsome : ∀ t y i h, I t y ⟨some i, h⟩ = B.iso t (p t y) ⟨i, h⟩ := fun _ _ _ _ => rfl
  have hbij : ∀ t, Function.Bijective (I t) := by
    intro t
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
      have h1 : p t y = 0 := by
        apply (B.iso t).injective; rw [map_zero]; funext i
        exact congrFun hy ⟨some i.1, i.2⟩
      have h2 : L t y = 0 := by
        by_cases h : t0 ≤ t ∧ t ≤ e
        · have := congrFun hy ⟨none, Fin.le_def.mp h.1, Nat.lt_succ_of_le (Fin.le_def.mp h.2)⟩
          rwa [hInone] at this
        · rcases le_or_gt t e with ht | ht
          · rw [hsub t (not_le.mp fun h' => h ⟨h', ht⟩) y, map_zero]
          · exact hLgt t ht y
      have h3 := hpv t y
      rw [h1, h2, zero_smul, sub_zero] at h3
      exact h3.symm
    · intro g
      set y0 : N t := (B.iso t).symm (fun i => g ⟨some i.1, i.2⟩) with hy0
      have hy0L : L t y0 = 0 := y0.2
      have hB : ∀ i, B.iso t y0 i = g ⟨some i.1, i.2⟩ := by
        intro i; rw [hy0, LinearEquiv.apply_symm_apply]
      by_cases h : t0 ≤ t ∧ t ≤ e
      · set c := g ⟨none, Fin.le_def.mp h.1, Nat.lt_succ_of_le (Fin.le_def.mp h.2)⟩ with hc
        have hL : L t (y0 + c • X t) = c := by
          rw [map_add, map_smul, hy0L, hLX t h.1 h.2]; simp
        have hpy : p t (y0 + c • X t) = y0 := by
          apply Subtype.ext; rw [hpv, hL]; abel
        refine ⟨y0 + c • X t, funext fun i => ?_⟩
        rcases i with ⟨_ | i, hi⟩
        · rw [hInone, hL]
        · rw [hIsome, hpy, hB]
      · refine ⟨y0, funext fun i => ?_⟩
        rcases i with ⟨_ | i, hi⟩
        · exact absurd ⟨Fin.le_def.mpr hi.1, Fin.le_def.mpr (Nat.le_of_lt_succ hi.2)⟩ h
        · rw [hIsome, hpN, hB]
  refine ⟨{ ι := Option B.ι
            birth := bi
            death := de
            birth_lt_death := ?_
            death_le := ?_
            iso := fun t => LinearEquiv.ofBijective (I t) (hbij t)
            compat := ?_ }⟩
  · rintro (_ | i)
    · exact Nat.lt_succ_of_le (Fin.le_def.mp he0)
    · exact B.birth_lt_death i
  · rintro (_ | i)
    · exact e.2
    · exact B.death_le i
  · intro s t h y i
    simp only [LinearEquiv.ofBijective_apply]
    rcases i with ⟨_ | i, hi⟩
    · have ht : t ≤ e := Fin.le_def.mpr (Nat.le_of_lt_succ hi.2)
      rw [hInone, hLφ s t h ht]
      split_ifs with hs
      · rfl
      · rw [hsub s (not_le.mp fun h' => hs (Fin.le_def.mp h')) y, map_zero]
    · have key : p t (φ s t h y) = (φ s t h).restrict (hNφ s t h) (p s y) := by
        apply Subtype.ext
        rw [hpv, LinearMap.restrict_coe_apply, hpv, map_sub, map_smul]
        congr 1
        rcases le_or_gt t0 s with hs | hs
        · rw [hXφ s t h hs]
          rcases le_or_gt t e with ht | ht
          · rw [hLφ s t h ht]
          · rw [hmax t ht, smul_zero, smul_zero]
        · rw [hsub s hs y]; simp
      rw [hIsome, key]
      exact B.compat s t h (p s y) ⟨i, hi⟩

lemma exists_barcode_subQuot {W : Type u} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {m : ℕ} (Z B : Fin m → Submodule F W) (hZ : ∀ s t, s ≤ t → Z s ≤ Z t)
    (hB : ∀ s t, s ≤ t → B s ≤ B t) :
    Nonempty (Barcode F (fun t => SubQuot (Z t) (B t))
      (fun s t h => SubQuot.map (hZ s t h) (hB s t h))) := by
  refine exists_barcode _ (fun t => SubQuot (Z t) (B t)) _ ?_ ?_ rfl
  · intro t x; obtain ⟨z, rfl⟩ := SubQuot.mk_surj _ x; rfl
  · intro r s t h h' x; obtain ⟨z, rfl⟩ := SubQuot.mk_surj _ x; rfl

/-- Every filtration of graphs has a barcode in every degree. -/
theorem barcode_nonempty (F : Type) [Field F] (n k m : ℕ)
    (G : Fin m → (⊤ : SimpleGraph (Fin n)).Subgraph) (hG : Monotone G) :
    Nonempty (Barcode F (fun t => Homology F (flag (G t)) k)
      (fun s t h => homologyMap F (flag_mono (hG h)) k)) :=
  exists_barcode_subQuot (fun t => cycles F (flag (G t)) (k + 1))
    (fun t => boundaries F (flag (G t)) (k + 1))
    (fun _ _ h => cycles_mono (flag_mono (hG h)) _) (fun _ _ h => boundaries_mono (flag_mono (hG h)) _)
end Existence

theorem solution : Statement := by
  intro F _ n k m G hG B
  rw [betti_turan]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty B.ι := ⟨fun i => by
      have h1 := B.birth_lt_death i; have h2 := B.death_le i; omega⟩
    rw [Fintype.card_eq_zero]; exact Nat.zero_le _
  let P : ℕ → Fin n → Prop := fun t v => v ∈ (G ⟨min t (m - 1), by omega⟩).verts
  let A : ℕ → Fin n → Fin n → Prop := fun t => (G ⟨min t (m - 1), by omega⟩).Adj
  have hle : ∀ s t : ℕ, s ≤ t →
      G ⟨min s (m - 1), by omega⟩ ≤ G ⟨min t (m - 1), by omega⟩ :=
    fun s t h => hG (min_le_min_right (m - 1) h)
  have hF : Filt P A :=
    ⟨fun t a b h => h.symm, fun t a h => h.ne rfl, fun t a b h => h.fst_mem,
      fun s t h a ha => (hle s t h).1 ha, fun s t h a b hab => (hle s t h).2 hab⟩
  have hK : ∀ t : Fin m, flag (G t) = Kp P A id t := by
    intro t
    have : (⟨min t.1 (m - 1), by omega⟩ : Fin m) = t := Fin.ext (min_eq_left (by omega))
    simp only [flag, Kp, P, A, this, id]
  refine le_trans ?_ (main_bound (F := F) k _ (fun π h => turan_max n (k + 1) (Nat.succ_pos k) π h)
    m _ P A id hF rfl)
  have key : ∀ (L : Fin m → Set (Finset (Fin n))) (hL : ∀ s t : Fin m, s ≤ t → L s ⊆ L t)
      (h : ∀ t : Fin m, L t = Kp P A id t)
      (B : Barcode F (fun t => Homology F (L t) k) (fun s t h => homologyMap F (hL s t h) k)),
      Fintype.card B.ι ≤ gn F m (Kp P A id) (k + 1) := by
    intro L hL h B
    obtain rfl : L = fun t : Fin m => Kp P A id t := funext h
    exact card_le_gn m k (Kp P A id) (down_Kp id) (mono_Kp hF id) B
  exact key (fun t => flag (G t)) (fun s t h => flag_mono (hG h)) hK B

end Swarm
