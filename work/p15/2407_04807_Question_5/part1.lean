import Mathlib
namespace Swarm
open Finset

section core
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C]

/-- `f` assigns to the ends of every edge of `G` a conflicting pair of colours. -/
def Cons (s : V → V → Equiv.Perm C) (G : SimpleGraph V) (f : V → C) : Prop :=
  ∀ i j, G.Adj i j → f j = s i j (f i)

/-- number of maps that are in conflict on every edge of `G`. -/
def NN (s : V → V → Equiv.Perm C) (G : SimpleGraph V) : ℕ :=
  #{f : V → C | Cons s G f}

/-- number of connected components. -/
def cc (G : SimpleGraph V) : ℕ := Fintype.card G.ConnectedComponent

/-- the value of `NN` for the ideal (fixed-point-free involution) cover with `q` colours. -/
def II (G : SimpleGraph V) (q : ℕ) : ℕ := if G.Colorable 2 then q ^ cc G else 0

/-- number of colourings of the cover of the complete graph given by the permutations `s`. -/
def PP (s : V → V → Equiv.Perm C) : ℕ := #{f : V → C | ∀ i j, i ≠ j → f j ≠ s i j (f i)}

/-- the graph with edge set `A` -/
def gr (A : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- the edges of the complete graph -/
def EE (V : Type) [Fintype V] : Finset (Sym2 V) := univ.filter (fun e => ¬ e.IsDiag)

omit [Fintype V] in
lemma gr_adj {A : Finset (Sym2 V)} {i j : V} : (gr A).Adj i j ↔ s(i, j) ∈ A ∧ i ≠ j := by
  simp [gr]

lemma incl_excl (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) :
    (PP s : ℤ) = ∑ A ∈ (EE V).powerset, (-1) ^ #A * (NN s (gr A) : ℤ) := by
  have h1 : ∀ A : Finset (Sym2 V), (-1 : ℤ) ^ #A * (NN s (gr A) : ℤ)
      = ∑ f : V → C, if Cons s (gr A) f then (-1 : ℤ) ^ #A else 0 := by
    intro A
    rw [← Finset.sum_filter, Finset.sum_const, NN, nsmul_eq_mul, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ f : V → C, (∑ A ∈ (EE V).powerset, if Cons s (gr A) f then (-1 : ℤ) ^ #A else 0)
      = if (∀ i j, i ≠ j → f j ≠ s i j (f i)) then 1 else 0 := by
    intro f
    set Z := (EE V).filter (fun e => ∀ i j, e = s(i, j) → f j = s i j (f i)) with hZ
    have : (EE V).powerset.filter (fun A => Cons s (gr A) f) = Z.powerset := by
      ext A
      simp only [mem_filter, mem_powerset, hZ, Finset.subset_iff, Cons, gr_adj]
      constructor
      · rintro ⟨h, h'⟩ e he
        refine ⟨h he, ?_⟩
        rintro i j rfl
        refine h' i j ⟨he, ?_⟩
        have := h he
        simpa [EE] using this
      · intro h
        exact ⟨fun e he => (h he).1, fun i j hij => (h hij.1).2 i j rfl⟩
    rw [← Finset.sum_filter, this, Finset.sum_powerset_neg_one_pow_card]
    congr 1
    rw [eq_iff_iff, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h i j hij hf
      apply h s(i, j)
      simp only [hZ, mem_filter, EE, mem_univ, true_and, Sym2.mk_isDiag_iff]
      refine ⟨hij, ?_⟩
      intro a b hab
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf
      · rw [hs i j, hf]; simp
    · intro h e
      induction e using Sym2.ind with
      | _ i j =>
        intro he
        simp only [hZ, mem_filter, EE, mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        exact h i j he.1 (he.2 i j rfl)
  simp_rw [h2]
  rw [Finset.sum_boole, PP]

lemma gauge_card (s : V → V → Equiv.Perm C) (G : SimpleGraph V) (g : V → Equiv.Perm C)
    (hg : ∀ i j, G.Adj i j → g j = s i j * g i) : NN s G = Fintype.card C ^ cc G := by
  let Φ : (G.ConnectedComponent → C) → (V → C) := fun h v => g v (h (G.connectedComponentMk v))
  have hinj : Function.Injective Φ := by
    intro h h' e
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact (g v).injective (congrFun e v)
  have : (univ.filter (fun f : V → C => Cons s G f)) = univ.image Φ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hf
      have key : ∀ i j, G.Reachable i j → (g i)⁻¹ (f i) = (g j)⁻¹ (f j) := by
        rintro i j ⟨w⟩
        induction w with
        | nil => rfl
        | cons hadj _ ih =>
          rw [← ih, hg _ _ hadj, hf _ _ hadj]; simp
      refine ⟨fun c => c.lift (fun v => (g v)⁻¹ (f v))
        (fun v w p _ => key v w ⟨p⟩), ?_⟩
      funext v
      simp [Φ]
    · rintro ⟨h, rfl⟩ i j hij
      have : G.connectedComponentMk j = G.connectedComponentMk i :=
        SimpleGraph.ConnectedComponent.sound hij.symm.reachable
      simp [Φ, this, hg i j hij]
  rw [NN, this, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun]
  rfl

lemma const_card (τ : Equiv.Perm C) (h1 : ∀ x, τ (τ x) = x) (h2 : ∀ x, τ x ≠ x)
    (G : SimpleGraph V) : NN (fun _ _ => τ) G = II G (Fintype.card C) := by
  unfold II
  split_ifs with h
  · obtain ⟨c⟩ := h
    refine gauge_card _ G (fun v => if c v = 0 then 1 else τ) ?_
    intro i j hij
    have := c.valid hij
    have hh : τ * τ = 1 := by ext x; simp [h1]
    by_cases hi : c i = 0 <;> by_cases hj : c j = 0
    · simp_all
    · simp [hi, hj]
    · simp [hi, hj, hh]
    · exfalso; apply this; omega
  · rw [NN, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    apply h
    let e := Fintype.equivFin C
    refine ⟨SimpleGraph.Coloring.mk (fun v => if e (f v) < e (τ (f v)) then (0 : Fin 2) else 1) ?_⟩
    intro i j hij
    have hj := hf i j hij
    have hne : e (f i) ≠ e (τ (f i)) := fun hh => h2 _ (e.injective hh).symm
    simp only [hj, h1]
    rcases lt_or_gt_of_ne hne with hh | hh
    · simp [hh, not_lt.2 hh.le]
    · simp [hh, not_lt.2 hh.le]

lemma acyclic_gauge (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) :
    ∀ (k : ℕ) (G : SimpleGraph V), G.edgeSet.ncard = k → G.IsAcyclic →
      ∃ g : V → Equiv.Perm C, ∀ i j, G.Adj i j → g j = s i j * g i := by
  intro k
  induction k with
  | zero =>
    intro G hG _
    have : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 hG
    refine ⟨fun _ => 1, fun i j hij => ?_⟩
    have := (SimpleGraph.mem_edgeSet G).2 hij
    simp_all
  | succ k ih =>
    intro G hG hac
    have : G.edgeSet.Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero; omega
    obtain ⟨e, he⟩ := this
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      set G' := G.deleteEdges {s(u, v)} with hG'
      have hbr : ¬ G'.Reachable u v := by
        have := (SimpleGraph.isAcyclic_iff_forall_isBridge.1 hac) he
        rw [SimpleGraph.isBridge_iff] at this
        first | exact this.2 | exact this
      have hcard : G'.edgeSet.ncard = k := by
        rw [hG', SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he, hG]
        rfl
      obtain ⟨g, hg⟩ := ih G' hcard (hac.anti (SimpleGraph.deleteEdges_le _))
      refine ⟨fun w => if G'.Reachable v w then g w * (g v)⁻¹ * s u v * g u else g w, ?_⟩
      have hvu : ¬ G'.Reachable v u := fun h => hbr h.symm
      have hvv : G'.Reachable v v := SimpleGraph.Reachable.refl _
      intro i j hij
      by_cases hedge : s(i, j) = s(u, v)
      · rcases Sym2.eq_iff.1 hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [hvu, hvv, ite_true, ite_false]; group
        · simp only [hvu, hvv, ite_true, ite_false]; rw [hs j i]; group
      · have hij' : G'.Adj i j := by
          rw [hG', SimpleGraph.deleteEdges_adj]; exact ⟨hij, by simpa using hedge⟩
        have hiff : G'.Reachable v i ↔ G'.Reachable v j :=
          ⟨fun h => h.trans hij'.reachable, fun h => h.trans hij'.symm.reachable⟩
        by_cases hr : G'.Reachable v i
        · simp only [hr, hiff.1 hr, ite_true]; rw [hg i j hij']; group
        · have hr' : ¬ G'.Reachable v j := fun h => hr (hiff.2 h)
          simp only [hr, hr', ite_false]; exact hg i j hij'

lemma acyclic_eq (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹)
    (G : SimpleGraph V) (hG : G.IsAcyclic) : NN s G = II G (Fintype.card C) := by
  obtain ⟨g, hg⟩ := acyclic_gauge s hs _ G rfl hG
  rw [gauge_card s G g hg, II, ite_eq_left]
  obtain ⟨g, hg⟩ := acyclic_gauge (V := V) (C := Fin 2) (fun _ _ => Equiv.swap 0 1)
    (by intros; simp) _ G rfl hG
  refine ⟨SimpleGraph.Coloring.mk (fun v => g v 0) ?_⟩
  intro i j hij h
  have h' : g i 0 = g j 0 := h
  rw [hg i j hij] at h'
  revert h'
  simp only [Equiv.Perm.mul_apply]
  generalize g i 0 = y
  revert y
  decide

lemma upper (s : V → V → Equiv.Perm C) (G : SimpleGraph V) (v : V) (X : Finset C) :
    #{f : V → C | Cons s G f ∧ f v ∈ X} ≤ #X * Fintype.card C ^ (cc G - 1) := by
  let R := {c : G.ConnectedComponent // c ≠ G.connectedComponentMk v}
  have hR : Fintype.card R = cc G - 1 := by
    simp [R, cc, Fintype.card_subtype_compl]
  have : #X * Fintype.card C ^ (cc G - 1) = #(X ×ˢ (univ : Finset (R → C))) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, hR]
  rw [this]
  have key : ∀ f f' : V → C, Cons s G f → Cons s G f' → ∀ i j, G.Reachable i j →
      f i = f' i → f j = f' j := by
    rintro f f' hf hf' i j ⟨w⟩
    induction w with
    | nil => exact id
    | cons hadj _ ih => intro h; apply ih; rw [hf _ _ hadj, hf' _ _ hadj, h]
  refine Finset.card_le_card_of_injOn (fun f => (f v, fun c : R => f c.1.out)) ?_ ?_
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simp [hf.2]
  · intro f hf f' hf' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf hf'
    simp only [Prod.mk.injEq] at e
    funext w
    by_cases hw : G.connectedComponentMk w = G.connectedComponentMk v
    · exact key f f' hf.1 hf'.1 v w (SimpleGraph.ConnectedComponent.exact hw).symm e.1
    · refine key f f' hf.1 hf'.1 (G.connectedComponentMk w).out w ?_
        (congrFun e.2 ⟨G.connectedComponentMk w, hw⟩)
      exact SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)

lemma cc_bound (G : SimpleGraph V) (R : Finset V)
    (hR : ∀ v ∈ R, ∃ u, u ∉ R ∧ G.Reachable v u) : cc G + #R ≤ Fintype.card V := by
  have h : cc G ≤ Fintype.card {v // v ∉ R} := by
    refine Fintype.card_le_of_surjective (fun v => G.connectedComponentMk v.1) ?_
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      by_cases hv : v ∈ R
      · obtain ⟨u, hu, hr⟩ := hR v hv
        exact ⟨⟨u, hu⟩, SimpleGraph.ConnectedComponent.sound hr.symm⟩
      · exact ⟨⟨v, hv⟩, rfl⟩
  have h2 : Fintype.card {v // v ∉ R} = Fintype.card V - #R := by
    rw [Fintype.card_subtype_compl]; simp
  have := Finset.card_le_univ R
  omega

lemma cc_le (G : SimpleGraph V) : cc G ≤ Fintype.card V := by
  simpa using cc_bound G ∅ (by simp)

lemma cc_pos [Nonempty V] (G : SimpleGraph V) : 0 < cc G :=
  Fintype.card_pos_iff.2 ⟨G.connectedComponentMk (Classical.arbitrary V)⟩

lemma block (s : V → V → Equiv.Perm C) (G : SimpleGraph V) (S : Finset V) (a : V) (ha : a ∈ S)
    (p : V → Equiv.Perm C) (hp : p a = 1) (Q : Finset C)
    (h : ∀ f, Cons s G f ↔ (∀ v ∈ S, f v = p v (f a)) ∧ f a ∈ Q) :
    NN s G = #Q * Fintype.card C ^ (Fintype.card V - #S) := by
  have h2 : Fintype.card {v // v ∉ S} = Fintype.card V - #S := by
    rw [Fintype.card_subtype_compl]; simp
  have : #Q * Fintype.card C ^ (Fintype.card V - #S)
      = #(Q ×ˢ (univ : Finset ({v // v ∉ S} → C))) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, h2]
  rw [this, NN]
  refine Finset.card_bij' (fun f _ => (f a, fun v => f v.1))
    (fun q _ => fun v => if hv : v ∈ S then p v q.1 else q.2 ⟨v, hv⟩) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    simp [((h f).1 hf).2]
  · intro q hq
    simp only [mem_product, mem_univ, and_true] at hq
    simp only [mem_filter, mem_univ, true_and]
    rw [h]
    refine ⟨fun v hv => by simp [hv, ha, hp], by simpa [ha, hp] using hq⟩
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    funext v
    by_cases hv : v ∈ S
    · simp [hv, ((h f).1 hf).1 v hv]
    · simp [hv]
  · intro q hq
    ext v
    · simp [ha, hp]
    · simp [v.2]
end
end core
end Swarm
