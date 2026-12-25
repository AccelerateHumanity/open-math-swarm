import Mathlib

namespace Swarm

open Filter Set

/-! ### The Mahavier product and its shift -/

/-- The infinite Mahavier product `X_F^+ = {(x₁, x₂, …) : (xᵢ, xᵢ₊₁) ∈ F for all i}` of a relation
`F ⊆ X × X` (Definition 2.6 of the paper), with the coordinates indexed from `0`. It carries the
subspace topology of the product topology. -/
def Mahavier {X : Type} (F : Set (X × X)) : Type :=
  {x : ℕ → X // ∀ i, (x i, x (i + 1)) ∈ F}

instance {X : Type} [TopologicalSpace X] (F : Set (X × X)) : TopologicalSpace (Mahavier F) :=
  inferInstanceAs (TopologicalSpace {x : ℕ → X // ∀ i, (x i, x (i + 1)) ∈ F})

/-- The shift map `σ_F^+ (x₁, x₂, x₃, …) = (x₂, x₃, …)` on `X_F^+` (Definition 2.6). -/
def shift {X : Type} (F : Set (X × X)) (x : Mahavier F) : Mahavier F :=
  ⟨fun i => x.1 (i + 1), fun i => x.2 (i + 1)⟩

/-! ### Topological entropy by open covers (Definitions 2.18 - 2.21) -/

/-- `α` is an open cover of `Z`. -/
def IsOpenCov {Z : Type} [TopologicalSpace Z] (α : Set (Set Z)) : Prop :=
  (∀ U ∈ α, IsOpen U) ∧ ⋃₀ α = univ

/-- `N(α)`: the least cardinality of a finite subfamily of `α` that covers `Z`. -/
noncomputable def coverNumber {Z : Type} (α : Set (Set Z)) : ℕ :=
  sInf {n | ∃ s : Finset (Set Z), (s : Set (Set Z)) ⊆ α ∧ ⋃₀ (s : Set (Set Z)) = univ ∧ s.card = n}

/-- The join `α ∨ f⁻¹(α) ∨ ⋯ ∨ f⁻ᵐ(α)`. -/
def join {Z : Type} (f : Z → Z) (α : Set (Set Z)) (m : ℕ) : Set (Set Z) :=
  {S | ∃ A : ℕ → Set Z, (∀ i ≤ m, A i ∈ α) ∧ S = {z | ∀ i ≤ m, f^[i] z ∈ A i}}

/-- `ent(f, α) = lim_m log N(α ∨ ⋯ ∨ f⁻ᵐ(α)) / m`. The limit exists by subadditivity when `Z` is
compact and `f` is continuous; it is written as an upper limit so that it is always defined. -/
noncomputable def entCover {Z : Type} (f : Z → Z) (α : Set (Set Z)) : EReal :=
  limsup (fun m : ℕ => ((Real.log (coverNumber (join f α m)) / m : ℝ) : EReal)) atTop

/-- The topological entropy: the supremum of `ent(f, α)` over all open covers `α`. -/
noncomputable def ent {Z : Type} [TopologicalSpace Z] (f : Z → Z) : EReal :=
  ⨆ (α : Set (Set Z)) (_ : IsOpenCov α), entCover f α

/-! ### Turbulence -/

/-- `(Z, f)` is turbulent (Definition 2.10): there are nonempty closed `K, L` whose intersection
has at most one point, with `K ∪ L ⊆ f(K) ∩ f(L)`. -/
def Turbulent {Z : Type} [TopologicalSpace Z] (f : Z → Z) : Prop :=
  ∃ K L : Set Z, IsClosed K ∧ IsClosed L ∧ K.Nonempty ∧ L.Nonempty ∧ (K ∩ L).Subsingleton ∧
    K ∪ L ⊆ f '' K ∩ f '' L

/-- `(Z, f)` is reverse turbulent. The paper uses the term for maps without defining it; this is
Definition 2.10 with the inclusion reversed, exactly as its reverse CR-turbulence (Definition 2.16)
is obtained from CR-turbulence (Definition 2.15): `f(K) ∪ f(L) ⊆ K ∩ L`. -/
def ReverseTurbulent {Z : Type} [TopologicalSpace Z] (f : Z → Z) : Prop :=
  ∃ K L : Set Z, IsClosed K ∧ IsClosed L ∧ K.Nonempty ∧ L.Nonempty ∧ (K ∩ L).Subsingleton ∧
    f '' K ∪ f '' L ⊆ K ∩ L

/-- `(Z, f)` is semi-turbulent (Definition 7.1): there are a continuum `Y` (a nonempty compact
connected metric space), disjoint closed `A, B ⊆ Z` and continuous `φ : Z → Y`, `g : Y → Y` with
`g ∘ φ = φ ∘ f`, `φ(A) ∩ φ(B) = ∅` and `φ(A) ∪ φ(B) ⊆ φ(f(A)) ∩ φ(f(B))`. The sets `A, B` are
required to be nonempty, as in the definition of turbulence; the paper leaves this implicit, and
without it every system would be semi-turbulent with `A = B = ∅`. -/
def SemiTurbulent {Z : Type} [TopologicalSpace Z] (f : Z → Z) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
    (A B : Set Z) (φ : Z → Y) (g : Y → Y),
    IsClosed A ∧ IsClosed B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    Continuous φ ∧ Continuous g ∧ g ∘ φ = φ ∘ f ∧ φ '' A ∩ φ '' B = ∅ ∧
    φ '' A ∪ φ '' B ⊆ φ '' (f '' A) ∩ φ '' (f '' B)

/-- The last Question of J. Kennedy, C. Mouron, V. Nall, *Turbulent closed relations*,
arXiv:2507.02102, Section 7, read as an assertion: if `F ⊆ X × X` is a closed relation on a compact
metric space `X` and `ent(F) > 0`, where `ent(F)` is the topological entropy of the shift `σ_F^+`,
then `(X_F^+, σ_F^+)` is turbulent, reverse turbulent, or semi-turbulent. -/
def Statement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (F : Set (X × X)), IsClosed F →
    0 < ent (shift F) →
    Turbulent (shift F) ∨ ReverseTurbulent (shift F) ∨ SemiTurbulent (shift F)

/-! ### The counterexample

`X = {0, 1, 2}` and `F = {(0,1), (0,2), (1,0), (2,0)}`. The sequences in `X_F^+` are those that are
`0` at every second place and arbitrary in `{1, 2}` at the other places. -/

/-- The relation `{(0,1), (0,2), (1,0), (2,0)}` on `{0, 1, 2}`. -/
def R : Set (Fin 3 × Fin 3) := {p | p.1 = 0 ↔ p.2 ≠ 0}

lemma R_eq : R = {(0, 1), (0, 2), (1, 0), (2, 0)} := by
  ext ⟨a, b⟩
  simp only [R, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  revert a b; decide

lemma step (x : Mahavier R) (i : ℕ) : x.1 i = 0 ↔ x.1 (i + 1) ≠ 0 := x.2 i

lemma iter (x : Mahavier R) (i j : ℕ) : ((shift R)^[i] x).1 j = x.1 (j + i) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    show x.1 (j + i + 1) = _
    rfl

lemma ext_shift {x y : Mahavier R} (h0 : x.1 0 = y.1 0) (h : shift R x = shift R y) : x = y := by
  apply Subtype.ext
  funext i
  cases i with
  | zero => exact h0
  | succ i => exact congrFun (congrArg Subtype.val h) i

lemma not_turbulent : ¬ Turbulent (shift R) := by
  rintro ⟨K, L, -, -, ⟨z, hz⟩, -, hsub, h⟩
  have U : ∀ u ∈ K ∪ L, u.1 0 ≠ 0 → ∃ p ∈ K ∩ L, shift R p = u := by
    intro u hu h0
    obtain ⟨⟨k, hk, hku⟩, ⟨l, hl, hlu⟩⟩ := h hu
    have hk0 : k.1 0 = 0 := by rw [step, ← show (shift R k).1 0 = k.1 1 from rfl, hku]; exact h0
    have hl0 : l.1 0 = 0 := by rw [step, ← show (shift R l).1 0 = l.1 1 from rfl, hlu]; exact h0
    have : k = l := ext_shift (hk0.trans hl0.symm) (hku.trans hlu.symm)
    exact ⟨k, ⟨hk, this ▸ hl⟩, hku⟩
  have pre : ∀ u : Mahavier R, (shift R u).1 0 = 0 → u.1 0 ≠ 0 := by
    intro u hu h0
    exact (step u 0).1 h0 hu
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ K ∪ L, u.1 0 ≠ 0 := by
    by_cases h0 : z.1 0 = 0
    · obtain ⟨⟨k, hk, hkz⟩, -⟩ := h (Or.inl hz)
      exact ⟨k, Or.inl hk, pre k (by rw [hkz]; exact h0)⟩
    · exact ⟨z, Or.inl hz, h0⟩
  obtain ⟨p, hp, hpu⟩ := U u hu hu0
  have hp0 : p.1 0 = 0 := by
    rw [step, ← show (shift R p).1 0 = p.1 1 from rfl, hpu]; exact hu0
  obtain ⟨⟨k, hk, hkp⟩, ⟨l, hl, hlp⟩⟩ := h (Or.inl hp.1)
  have hk0 := pre k (by rw [hkp]; exact hp0)
  have hl0 := pre l (by rw [hlp]; exact hp0)
  obtain ⟨p1, hp1, h1⟩ := U k (Or.inl hk) hk0
  obtain ⟨p2, hp2, h2⟩ := U l (Or.inr hl) hl0
  have hkl : k = l := by rw [← h1, ← h2, hsub hp1 hp2]
  have : k = p := hsub ⟨hk, hkl ▸ hl⟩ hp
  exact hk0 (this ▸ hp0)

lemma not_reverse : ¬ ReverseTurbulent (shift R) := by
  rintro ⟨K, L, -, -, ⟨k, hk⟩, -, hsub, h⟩
  have h1 := h (Or.inl (mem_image_of_mem _ hk))
  have h2 := h (Or.inl (mem_image_of_mem _ h1.1))
  have h3 : k.1 1 = k.1 2 := congrFun (congrArg Subtype.val (hsub h1 h2)) 0
  have h4 := step k 1
  simp only [Nat.reduceAdd] at h4
  rw [h3] at h4
  tauto

lemma isClosed_mahavier : IsClosed {x : ℕ → Fin 3 | ∀ i, (x i, x (i + 1)) ∈ R} := by
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_discrete R).preimage
    ((continuous_apply i).prodMk (continuous_apply (i + 1)))

instance : CompactSpace (Mahavier R) := isCompact_iff_compactSpace.1 isClosed_mahavier.isCompact

lemma cont_coord (i : ℕ) : Continuous fun z : Mahavier R => z.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- Disjoint closed sets are told apart by finitely many coordinates. -/
lemma separate {P Q : Set (Mahavier R)} (hP : IsClosed P) (hQ : IsClosed Q)
    (hd : Disjoint P Q) : ∃ m : ℕ, ∀ z ∈ P, ∀ z' ∈ Q, ∃ i < m, z.1 i ≠ z'.1 i := by
  by_contra hcon
  push Not at hcon
  let C : ℕ → Set (Mahavier R × Mahavier R) := fun m =>
    (P ×ˢ Q) ∩ {q | ∀ i < m, q.1.1 i = q.2.1 i}
  have hcl : ∀ m, IsClosed (C m) := by
    intro m
    refine (hP.prod hQ).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((cont_coord i).comp continuous_fst) ((cont_coord i).comp continuous_snd)
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun m q hq => ⟨hq.1, fun i hi => hq.2 i (by omega)⟩)
    (fun m => by
      obtain ⟨z, hz, z', hz', h⟩ := hcon m
      exact ⟨(z, z'), ⟨hz, hz'⟩, h⟩)
    (hcl 0).isCompact hcl
  rw [mem_iInter] at hq
  have : q.1 = q.2 := Subtype.ext (funext fun i => (hq (i + 1)).2 i (by omega))
  exact disjoint_left.1 hd (hq 0).1.1 (this ▸ (hq 0).1.2)

lemma parity (z z' : Mahavier R) (h : z.1 0 = 0 ↔ z'.1 0 = 0) (i : ℕ) :
    z.1 i = 0 ↔ z'.1 i = 0 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have := step z i
    have := step z' i
    tauto

/-- The code of the first `2 * M` coordinates by `M + 1` bits. -/
def code (M : ℕ) (z : Mahavier R) : Bool × (Fin M → Bool) :=
  (decide (z.1 0 = 0), fun i => decide (z.1 (2 * i) = 1 ∨ z.1 (2 * i + 1) = 1))

lemma fin3 (a b c d : Fin 3) (h1 : a = 0 ↔ c ≠ 0) (h2 : b = 0 ↔ d ≠ 0) (h3 : a = 0 ↔ b = 0)
    (h4 : (a = 1 ∨ c = 1) ↔ (b = 1 ∨ d = 1)) : a = b ∧ c = d := by
  revert a b c d; decide

lemma code_inj (M : ℕ) {z z' : Mahavier R} (h : code M z = code M z') :
    ∀ i < 2 * M, z.1 i = z'.1 i := by
  intro i hi
  have h0 : z.1 0 = 0 ↔ z'.1 0 = 0 := by simpa [code] using congrArg Prod.fst h
  have h1 := congrFun (congrArg Prod.snd h) ⟨i / 2, by omega⟩
  simp only [code, decide_eq_decide] at h1
  have := fin3 _ _ _ _ (step z (2 * (i / 2))) (step z' (2 * (i / 2))) (parity z z' h0 _) h1
  rcases Nat.mod_two_eq_zero_or_one i with hm | hm
  · have e : i = 2 * (i / 2) := by omega
    rw [e]; exact this.1
  · have e : i = 2 * (i / 2) + 1 := by omega
    rw [e]; exact this.2

lemma not_semi : ¬ SemiTurbulent (shift R) := by
  rintro ⟨Y, _, _, _, A, B, φ, g, hA, hB, -, hBne, -, hφ, -, hc, hd, h⟩
  have hc' : ∀ z, g (φ z) = φ (shift R z) := fun z => congrFun hc z
  have hcn : ∀ i z, g^[i] (φ z) = φ ((shift R)^[i] z) := by
    intro i
    induction i with
    | zero => intro z; rfl
    | succ i ih => intro z; rw [Function.iterate_succ_apply, hc', ih, Function.iterate_succ_apply]
  let S : Bool → Set Y := fun b => if b then φ '' A else φ '' B
  have hS : ∀ b b', S b ⊆ g '' S b' := by
    intro b b' y hy
    have hy' : y ∈ φ '' A ∪ φ '' B := by
      cases b
      · exact Or.inr hy
      · exact Or.inl hy
    obtain ⟨⟨_, ⟨a, ha, rfl⟩, hay⟩, ⟨_, ⟨b, hb, rfl⟩, hby⟩⟩ := h hy'
    cases b'
    · exact ⟨φ b, ⟨b, hb, rfl⟩, by rw [hc', hby]⟩
    · exact ⟨φ a, ⟨a, ha, rfl⟩, by rw [hc', hay]⟩
  have hSne : ∀ b, (S b).Nonempty := by
    intro b
    obtain ⟨b0, hb0⟩ := hBne
    obtain ⟨y, hy, -⟩ := hS false b ⟨b0, hb0, rfl⟩
    exact ⟨y, hy⟩
  -- every itinerary is realised
  have itin : ∀ n : ℕ, ∀ w : ℕ → Bool, ∃ y ∈ S (w 0), ∀ i ≤ n, g^[i] y ∈ S (w i) := by
    intro n
    induction n with
    | zero =>
      intro w
      obtain ⟨y, hy⟩ := hSne (w 0)
      refine ⟨y, hy, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact hy
    | succ n ih =>
      intro w
      obtain ⟨y, hy, hyi⟩ := ih (fun i => w (i + 1))
      obtain ⟨y', hy', rfl⟩ := hS _ (w 0) hy
      refine ⟨y', hy', fun i hi => ?_⟩
      cases i with
      | zero => exact hy'
      | succ i => exact hyi i (by omega)
  have hSr : ∀ b, S b ⊆ range φ := by
    intro b
    cases b
    · exact image_subset_range _ _
    · exact image_subset_range _ _
  obtain ⟨m, hm⟩ := separate (P := φ ⁻¹' (φ '' A)) (Q := φ ⁻¹' (φ '' B))
    ((hA.isCompact.image hφ).isClosed.preimage hφ) ((hB.isCompact.image hφ).isClosed.preimage hφ)
    (Disjoint.preimage φ (disjoint_iff_inter_eq_empty.2 hd))
  have hm' : ∀ b b' : Bool, b ≠ b' → ∀ z z' : Mahavier R, φ z ∈ S b → φ z' ∈ S b' →
      ∃ i < m, z.1 i ≠ z'.1 i := by
    intro b b' hbb z z' hz hz'
    cases b <;> cases b'
    · exact absurd rfl hbb
    · obtain ⟨i, hi, hne⟩ := hm z' hz' z hz
      exact ⟨i, hi, hne.symm⟩
    · exact hm z hz z' hz'
    · exact absurd rfl hbb
  have hz : ∀ w : Fin (m + 4) → Bool, ∃ z : Mahavier R,
      ∀ i : Fin (m + 4), φ ((shift R)^[i] z) ∈ S (w i) := by
    intro w
    obtain ⟨y, hy, hyi⟩ := itin (m + 4) (fun i => if hi : i < m + 4 then w ⟨i, hi⟩ else true)
    obtain ⟨z, rfl⟩ := hSr _ hy
    refine ⟨z, fun i => ?_⟩
    have := hyi i i.2.le
    rw [hcn] at this
    simpa using this
  choose Zw hZw using hz
  have hinj : Function.Injective fun w => code (m + 2) (Zw w) := by
    intro w w' hww
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    obtain ⟨j, hj, hjne⟩ := hm' _ _ hi _ _ (hZw w i) (hZw w' i)
    rw [iter, iter] at hjne
    exact hjne (code_inj _ hww _ (by have := i.2; omega))
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have : 0 < 2 ^ m := by positivity
  rw [pow_add, pow_add] at hcard
  omega

/-! ### Positive entropy -/

/-- The point `0, w₀, 0, w₁, 0, …`, with letters `1` and `2`. -/
def pt (w : ℕ → Bool) : Mahavier R :=
  ⟨fun i => if i % 2 = 0 then 0 else if w (i / 2) then 1 else 2, fun i => by
    show _ ↔ _
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h' : (i + 1) % 2 = 1 := by omega
      simp only [h, h']
      cases w ((i + 1) / 2) <;> simp
    · have h' : (i + 1) % 2 = 0 := by omega
      simp only [h, h']
      cases w (i / 2) <;> simp⟩

/-- The cover of `X_F^+` by the three cylinders of the first coordinate. -/
def cyl : Set (Set (Mahavier R)) := range fun a : Fin 3 => {z | z.1 0 = a}

lemma cyl_cov : IsOpenCov cyl := by
  constructor
  · rintro _ ⟨a, rfl⟩
    exact (isOpen_discrete {a}).preimage (cont_coord 0)
  · exact eq_univ_of_forall fun z => ⟨_, ⟨z.1 0, rfl⟩, rfl⟩

lemma le_coverNumber (M : ℕ) : 2 ^ M ≤ coverNumber (join (shift R) cyl (2 * M)) := by
  classical
  refine le_csInf ?_ ?_
  · refine ⟨_, Finset.univ.image (fun w : Fin (2 * M + 1) → Fin 3 =>
      {z : Mahavier R | ∀ i ≤ 2 * M, (shift R)^[i] z ∈
        {z : Mahavier R | z.1 0 = if hi : i < 2 * M + 1 then w ⟨i, hi⟩ else 0}}), ?_, ?_, rfl⟩
    · intro s hs
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hs
      obtain ⟨w, rfl⟩ := hs
      exact ⟨_, fun i _ => ⟨_, rfl⟩, rfl⟩
    · refine eq_univ_of_forall fun z => ?_
      refine ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_univ (fun i : Fin (2 * M + 1) => ((shift R)^[i] z).1 0))), ?_⟩
      intro i hi
      have : i < 2 * M + 1 := by omega
      simp [this]
  · rintro n ⟨s, hs, hcov, rfl⟩
    let p : (Fin M → Bool) → Mahavier R := fun w =>
      pt fun i => if hi : i < M then w ⟨i, hi⟩ else true
    have hex : ∀ w, ∃ S ∈ s, p w ∈ S := by
      intro w
      have : p w ∈ ⋃₀ (s : Set (Set (Mahavier R))) := by rw [hcov]; trivial
      obtain ⟨S, hS, h⟩ := this
      exact ⟨S, hS, h⟩
    choose S hS hpS using hex
    have hinj : Function.Injective S := by
      intro w w' hww
      obtain ⟨A, hA, hSA⟩ := hs (hS w)
      have h1 := hpS w
      have h2 := hpS w'
      rw [← hww] at h2
      rw [hSA] at h1 h2
      funext j
      have hj : 2 * (j : ℕ) + 1 ≤ 2 * M := by have := j.2; omega
      obtain ⟨a, ha⟩ := hA _ hj
      have e1 := h1 _ hj
      have e2 := h2 _ hj
      rw [← ha] at e1 e2
      have e : ((shift R)^[2 * (j : ℕ) + 1] (p w)).1 0 =
          ((shift R)^[2 * (j : ℕ) + 1] (p w')).1 0 := Eq.trans e1 (Eq.symm e2)
      rw [iter, iter] at e
      have q1 : (0 + (2 * (j : ℕ) + 1)) % 2 = 1 := by omega
      have q2 : (0 + (2 * (j : ℕ) + 1)) / 2 = j := by omega
      simp only [p, pt, q1, q2, j.2, dite_eq_left, Fin.eta, one_ne_zero, ite_false] at e
      revert e
      cases w j <;> cases w' j <;> simp
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) S (fun w _ => hS w)
      hinj.injOn
    simpa using this

lemma entCover_le_ent {Z : Type} [TopologicalSpace Z] (f : Z → Z) {α : Set (Set Z)}
    (h : IsOpenCov α) : entCover f α ≤ ent f :=
  le_iSup₂ (f := fun (α : Set (Set Z)) (_ : IsOpenCov α) => entCover f α) α h

lemma ent_pos : 0 < ent (shift R) := by
  have h1 : ((Real.log 2 / 2 : ℝ) : EReal) ≤ entCover (shift R) cyl := by
    refine le_limsup_of_frequently_le ?_
    rw [frequently_atTop]
    intro n
    refine ⟨2 * (n + 1), by omega, ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hN := le_coverNumber (n + 1)
    have hN' : ((2 : ℝ) ^ (n + 1)) ≤ (coverNumber (join (shift R) cyl (2 * (n + 1))) : ℝ) := by
      exact_mod_cast hN
    have hl := Real.log_le_log (by positivity) hN'
    rw [Real.log_pow] at hl
    have hp : (0 : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hp]
    push_cast at hl ⊢
    nlinarith
  have h2 : entCover (shift R) cyl ≤ ent (shift R) := entCover_le_ent _ cyl_cov
  have h3 : (0 : ℝ) < Real.log 2 / 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have h4 : (0 : EReal) < ((Real.log 2 / 2 : ℝ) : EReal) := EReal.coe_pos.2 h3
  exact lt_of_lt_of_le h4 (le_trans h1 h2)

/-- The answer to the question is negative. -/
theorem solution : ¬ Statement := by
  intro h
  letI : MetricSpace (Fin 3) := TopologicalSpace.metrizableSpaceMetric (Fin 3)
  rcases h (Fin 3) R (isClosed_discrete R) ent_pos with h | h | h
  · exact not_turbulent h
  · exact not_reverse h
  · exact not_semi h

end Swarm
