import Mathlib
set_option linter.all false
namespace Swarm
open Module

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
lemma gq_le (x l : W →ₗ[F] W) (ZA BA ZX BX ZL BL : Submodule F W)
    (hlx : ∀ w, l (x w) = x (l w))
    (hBA : BA ≤ ZA) (hBX : BX ≤ ZX)
    (hxZA : ZA ≤ ZA.comap x)
    (hxBA : BA ≤ BA.comap x) (hxBX : BX ≤ BX.comap x)
    (hZ : ZA ≤ ZX) (hB : BA ≤ BX) (hlZ : ZX ≤ ZL.comap l) (hlB : BX ≤ BL.comap l)
    (hex : ∀ z ∈ ZX, l z ∈ BL → z ∈ ZA ⊔ BX) :
    gq x ZX BX ≤ gq x ZA BA + gq x ZL BL := by
  have e1 := gq_add x ZX BX hBX hxBX
  set DX := ZX ⊓ BX.comap x with hDX
  have h1 := LinearMap.finrank_range_add_finrank_ker ((BL.mkQ ∘ₗ l).domRestrict DX)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, LinearMap.ker_comp,
    Submodule.ker_mkQ, Submodule.map_comp] at h1
  have h2 : finrank F ↥((DX.map l).map BL.mkQ) ≤ gq x ZL BL := by
    apply Submodule.finrank_mono
    apply Submodule.map_mono
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hlZ hz.1, ?_⟩
    show x (l z) ∈ BL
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

/-- Simplicial boundary. -/
noncomputable def boundary : (Finset V →₀ F) →ₗ[F] (Finset V →₀ F) :=
  Finsupp.lsum F fun s => ∑ v ∈ s,
    ((-1 : F) ^ (s.filter (· < v)).card) • Finsupp.lsingle (s.erase v)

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

/-- chains on the simplices of `K` with `j` vertices -/
noncomputable def chains (K : Set (Finset V)) (j : ℕ) : Submodule F (Finset V →₀ F) :=
  Finsupp.supported F F {s | s ∈ K ∧ s.card = j}

noncomputable def ZZ (K : Set (Finset V)) (j : ℕ) : Submodule F (Finset V →₀ F) :=
  chains F K j ⊓ LinearMap.ker (boundary F)

noncomputable def BB (K : Set (Finset V)) (j : ℕ) : Submodule F (Finset V →₀ F) :=
  (chains F K (j + 1)).map (boundary F)

noncomputable def shift (m : ℕ) (M : Type*) [AddCommGroup M] [Module F M] :
    (Fin m → M) →ₗ[F] (Fin m → M) where
  toFun c t := if h : t.1 = 0 then 0 else c ⟨t.1 - 1, by omega⟩
  map_add' a b := by ext1 t; by_cases h : t.1 = 0 <;> simp [h]
  map_smul' a b := by ext1 t; by_cases h : t.1 = 0 <;> simp [h]

noncomputable def ZT (m : ℕ) (K : ℕ → Set (Finset V)) (j : ℕ) :
    Submodule F (Fin m → Finset V →₀ F) := Submodule.pi Set.univ fun t => ZZ F (K t) j

noncomputable def BT (m : ℕ) (K : ℕ → Set (Finset V)) (j : ℕ) :
    Submodule F (Fin m → Finset V →₀ F) := Submodule.pi Set.univ fun t => BB F (K t) j

/-- number of bars -/
noncomputable def gn (m : ℕ) (K : ℕ → Set (Finset V)) (j : ℕ) : ℕ :=
  gq (shift F m (Finset V →₀ F)) (ZT F m K j) (BT F m K j)

def lk (K : Set (Finset V)) (v : V) : Set (Finset V) := {s | v ∉ s ∧ insert v s ∈ K}
def del (K : Set (Finset V)) (v : V) : Set (Finset V) := {s | s ∈ K ∧ v ∉ s}
def Down (K : Set (Finset V)) : Prop := ∀ s ∈ K, ∀ s' ⊆ s, s' ∈ K

variable {F}
lemma mem_ZT {m : ℕ} {K : ℕ → Set (Finset V)} {j : ℕ} {z : Fin m → Finset V →₀ F} :
    z ∈ ZT F m K j ↔ ∀ t : Fin m, z t ∈ ZZ F (K t) j := by simp [ZT, Submodule.mem_pi]
lemma mem_BT {m : ℕ} {K : ℕ → Set (Finset V)} {j : ℕ} {z : Fin m → Finset V →₀ F} :
    z ∈ BT F m K j ↔ ∀ t : Fin m, z t ∈ BB F (K t) j := by simp [BT, Submodule.mem_pi]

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

lemma chains_mono {K K' : Set (Finset V)} (h : K ⊆ K') (j : ℕ) : chains F K j ≤ chains F K' j :=
  Finsupp.supported_mono fun s hs => ⟨h hs.1, hs.2⟩
lemma ZZ_mono {K K' : Set (Finset V)} (h : K ⊆ K') (j : ℕ) : ZZ F K j ≤ ZZ F K' j :=
  inf_le_inf_right _ (chains_mono h j)
lemma BB_mono {K K' : Set (Finset V)} (h : K ⊆ K') (j : ℕ) : BB F K j ≤ BB F K' j :=
  Submodule.map_mono (chains_mono h (j + 1))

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

lemma BB_le_ZZ {K : Set (Finset V)} (hK : Down K) (j : ℕ) : BB F K j ≤ ZZ F K j := by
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
    (hz : z ∈ ZZ F K (j + 1)) (hl : ann F v z ∈ BB F (lk K v) j) :
    z ∈ ZZ F (del K v) (j + 1) ⊔ BB F K (j + 1) := by
  obtain ⟨w, hw, hwz⟩ := hl
  have h1 : boundary F (cone F v w) = w - cone F v (ann F v z) := by rw [boundary_cone, hwz]
  have hb : boundary F (cone F v w) ∈ BB F K (j + 1) := ⟨_, cone_mem v _ w hw, rfl⟩
  have h2 : z + boundary F (cone F v w) ∈ ZZ F (del K v) (j + 1) := by
    constructor
    · have : z + boundary F (cone F v w) = (z - cone F v (ann F v z)) + w := by rw [h1]; abel
      rw [this]
      exact add_mem (part_mem v _ z hz.1) (chains_mono (lk_sub hK v) _ hw)
    · show boundary F _ = 0
      rw [map_add, boundary_boundary, add_zero]; exact hz.2
  have := Submodule.sub_mem _ (Submodule.mem_sup_left (T := BB F K (j + 1)) h2)
    (Submodule.mem_sup_right (S := ZZ F (del K v) (j + 1)) hb)
  simpa using this

lemma inj_pt {K : Set (Finset V)} (hK : Down K) (u v : V) (huv : u ≠ v) (hlk : lk K u = lk K v)
    (j : ℕ) (a z : Finset V →₀ F)
    (ha : a ∈ ZZ F (del K v) (j + 1)) (hz : z ∈ ZZ F (lk K v) j)
    (h : a + (cone F v z - cone F u z) ∈ BB F K (j + 1)) :
    a ∈ BB F (del K v) (j + 1) ∧ z ∈ BB F (lk K v) j := by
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
  obtain ⟨w1, hw1, hw1a⟩ : a ∈ BB F K (j + 1) := by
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
    exact ZZ_mono (hK (by simp)) j (hz ⟨t.1 - 1, by omega⟩)

lemma BT_shift {m : ℕ} {K : ℕ → Set (Finset V)} (hK : Monotone K) (j : ℕ) :
    BT F m K j ≤ (BT F m K j).comap (shift F m _) := by
  intro z hz
  rw [Submodule.mem_comap, mem_BT]; rw [mem_BT] at hz
  intro t
  by_cases h : t.1 = 0
  · simp [shift, h]
  · simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, h, dite_false]
    exact BB_mono (hK (by simp)) j (hz ⟨t.1 - 1, by omega⟩)

lemma BT_le_ZT {m : ℕ} {K : ℕ → Set (Finset V)} (hK : ∀ t, Down (K t)) (j : ℕ) :
    BT F m K j ≤ ZT F m K j := by
  intro z hz; rw [mem_ZT]; rw [mem_BT] at hz; exact fun t => BB_le_ZZ (hK t) j (hz t)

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
  · intro z hz; rw [mem_ZT] at *; exact fun t => ZZ_mono (del_sub _ _) _ (hz t)
  · intro z hz; rw [mem_BT] at *; exact fun t => BB_mono (del_sub _ _) _ (hz t)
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
  · intro z hz; rw [mem_ZT] at *; exact fun t => ZZ_mono (del_sub _ _) _ (hz t)
  · intro z hz; rw [mem_BT] at *; exact fun t => BB_mono (del_sub _ _) _ (hz t)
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
end Pers
end Swarm
