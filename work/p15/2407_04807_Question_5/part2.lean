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

lemma pow_sub_bound (a r : ℕ) : ∀ c : ℕ, (a + r) ^ c ≤ a ^ c + c * (r * (a + r) ^ (c - 1)) := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have e1 : (a + r) ^ c = (a + r) ^ (c - 1) * (a + r) := by
        rw [← pow_succ]; congr 1; omega
      have h0 : a ^ c ≤ (a + r) ^ c := Nat.pow_le_pow_left (by omega) _
      calc (a + r) ^ (c + 1) = (a + r) ^ c * a + r * (a + r) ^ c := by ring
        _ ≤ (a ^ c + c * (r * (a + r) ^ (c - 1))) * (a) + r * (a + r) ^ c := by gcongr
        _ ≤ a ^ (c + 1) + (c + 1) * (r * (a + r) ^ c) := by
          have : c * (r * (a + r) ^ (c - 1)) * a ≤ c * (r * (a + r) ^ c) := by
            rw [e1]
            calc c * (r * (a + r) ^ (c - 1)) * a = c * (r * ((a + r) ^ (c - 1) * a)) := by ring
              _ ≤ _ := by gcongr; omega
          rw [add_mul, pow_succ]; linarith
        _ = _ := by simp

lemma approx (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹)
    (τ : Equiv.Perm C) (X : Finset C) (hV : ∃ i j : V, i ≠ j)
    (hX : ∀ x, x ∈ X ↔ (∀ i j, i ≠ j → s i j x = τ x) ∧ τ (τ x) = x ∧ τ x ≠ x)
    (G : SimpleGraph V) :
    NN s G ≤ II G (Fintype.card C)
        + Fintype.card V * (#Xᶜ * Fintype.card C ^ (cc G - 1)) ∧
    II G (Fintype.card C) ≤ NN s G
        + Fintype.card V * (#Xᶜ * Fintype.card C ^ (cc G - 1)) := by
  have hcl : ∀ x ∈ X, τ x ∈ X := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (hX x).1 hx
    refine (hX _).2 ⟨fun i j hij => ?_, by rw [h2], by rw [h2]; exact h3.symm⟩
    rw [← h1 j i hij.symm, hs i j]; simp [h1 i j hij, h2]
  let τ' : Equiv.Perm {x // x ∈ X} :=
    ⟨fun x => ⟨τ x.1, hcl _ x.2⟩, fun x => ⟨τ x.1, hcl _ x.2⟩,
      fun x => Subtype.ext ((hX x.1).1 x.2).2.1, fun x => Subtype.ext ((hX x.1).1 x.2).2.1⟩
  have hA : #{f : V → C | Cons s G f ∧ ∀ v, f v ∈ X} = II G #X := by
    have := const_card τ' (fun x => Subtype.ext ((hX x.1).1 x.2).2.1)
      (fun x h => ((hX x.1).1 x.2).2.2 (congrArg Subtype.val h)) G
    rw [Fintype.card_coe] at this
    rw [← this, NN]
    refine Finset.card_bij' (fun f hf v => ⟨f v, (mem_filter.1 hf).2.2 v⟩)
      (fun f _ v => (f v).1) ?_ ?_ ?_ ?_
    · intro f hf
      have hf' := (mem_filter.1 hf).2
      refine mem_filter.2 ⟨mem_univ _, fun i j hij => Subtype.ext ?_⟩
      change f j = τ (f i)
      rw [hf'.1 i j hij, ((hX _).1 (hf'.2 i)).1 i j hij.ne]
    · intro f hf
      have hf' := (mem_filter.1 hf).2
      refine mem_filter.2 ⟨mem_univ _, fun i j hij => ?_, fun v => (f v).2⟩
      change (f j).1 = _
      rw [hf' i j hij, ((hX _).1 (f i).2).1 i j hij.ne]; rfl
    · intros; rfl
    · intros; rfl
  have hB : #{f : V → C | Cons s G f ∧ ¬ ∀ v, f v ∈ X}
      ≤ Fintype.card V * (#Xᶜ * Fintype.card C ^ (cc G - 1)) := by
    calc _ ≤ #((univ : Finset V).biUnion (fun v => {f : V → C | Cons s G f ∧ f v ∈ Xᶜ})) := by
          apply Finset.card_le_card
          intro f hf
          obtain ⟨h1, h2⟩ := (mem_filter.1 hf).2
          push Not at h2
          obtain ⟨v, hv⟩ := h2
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_compl]
          exact ⟨v, h1, hv⟩
      _ ≤ ∑ v : V, #{f : V → C | Cons s G f ∧ f v ∈ Xᶜ} := Finset.card_biUnion_le
      _ ≤ ∑ v : V, #Xᶜ * Fintype.card C ^ (cc G - 1) :=
          Finset.sum_le_sum fun v _ => upper s G v _
      _ = _ := by simp
  have hN : NN s G = #{f : V → C | Cons s G f ∧ ∀ v, f v ∈ X}
      + #{f : V → C | Cons s G f ∧ ¬ ∀ v, f v ∈ X} := by
    rw [NN, ← Finset.card_filter_add_card_filter_not (fun f : V → C => ∀ v, f v ∈ X),
      Finset.filter_filter, Finset.filter_filter]
  have hm : #X + #Xᶜ = Fintype.card C := Finset.card_add_card_compl X
  have h1 : II G #X ≤ II G (Fintype.card C) := by
    unfold II; split_ifs
    · exact Nat.pow_le_pow_left (by omega) _
    · exact le_rfl
  have h2 : II G (Fintype.card C) ≤ II G #X
      + Fintype.card V * (#Xᶜ * Fintype.card C ^ (cc G - 1)) := by
    unfold II; split_ifs
    · have := pow_sub_bound #X #Xᶜ (cc G)
      rw [hm] at this
      refine this.trans ?_
      gcongr
      exact cc_le G
    · simp
  constructor <;> omega

/-- number of consistent lifts of the triangle `a b c` -/
def t3 (s : V → V → Equiv.Perm C) (a b c : V) : ℕ := #{x : C | s c a (s b c (s a b x)) = x}
/-- number of inconsistent lifts of the 4-cycle `a b c d` -/
def d4 (s : V → V → Equiv.Perm C) (a b c d : V) : ℕ :=
  #{x : C | s d a (s c d (s b c (s a b x))) ≠ x}

/-- edges of a triangle -/
def tri (a b c : V) : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, a)}
/-- edges of a 4-cycle -/
def qd (a b c d : V) : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, d), s(d, a)}

lemma cons_of_edges (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) (f : V → C)
    (i j a b : V) (h : s(i, j) = s(a, b)) (h' : f b = s a b (f a)) : f j = s i j (f i) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h'
  · rw [hs j i, h']; simp

lemma tri_NN (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    NN s (gr (tri a b c)) = t3 s a b c * Fintype.card C ^ (Fintype.card V - 3) := by
  have h3 : #({a, b, c} : Finset V) = 3 := Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hbc, rfl⟩
  rw [← h3]
  refine block s _ {a, b, c} a (by simp)
    (fun v => if v = b then s a b else if v = c then s b c * s a b else 1) (by simp [hab, hca.symm])
    _ ?_
  intro f
  constructor
  · intro h
    have e1 := h a b (gr_adj.2 ⟨by simp [tri], hab⟩)
    have e2 := h b c (gr_adj.2 ⟨by simp [tri], hbc⟩)
    have e3 := h c a (gr_adj.2 ⟨by simp [tri], hca⟩)
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · simp [hab, hca.symm]
      · simp [e1]
      · simp [hbc.symm, e2, e1]
    · simp only [mem_filter, mem_univ, true_and]
      rw [← e1, ← e2, ← e3]
  · rintro ⟨h1, h2⟩
    have e1 : f b = s a b (f a) := by simpa using h1 b (by simp)
    have e2 : f c = s b c (f b) := by rw [e1]; simpa [hbc.symm] using h1 c (by simp)
    have e3 : f a = s c a (f c) := by
      rw [e2, e1]; exact (mem_filter.1 h2).2.symm
    intro i j hij
    have := (gr_adj.1 hij).1
    simp only [tri, mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact cons_of_edges s hs f _ _ _ _ h e1
    · exact cons_of_edges s hs f _ _ _ _ h e2
    · exact cons_of_edges s hs f _ _ _ _ h e3

lemma qd_NN (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    NN s (gr (qd a b c d)) + d4 s a b c d * Fintype.card C ^ (Fintype.card V - 4)
      = Fintype.card C * Fintype.card C ^ (Fintype.card V - 4) := by
  have h4 : #({a, b, c, d} : Finset V) = 4 :=
    Finset.card_eq_four.2 ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  have hc : #{x : C | s d a (s c d (s b c (s a b x))) = x} + d4 s a b c d = Fintype.card C := by
    rw [d4, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [← h4]
  nth_rw 3 [← hc]
  rw [add_mul]
  congr 1
  refine block s _ {a, b, c, d} a (by simp)
    (fun v => if v = b then s a b else if v = c then s b c * s a b else if v = d then
      s c d * s b c * s a b else 1) (by simp [hab, hac, had]) _ ?_
  intro f
  constructor
  · intro h
    have e1 := h a b (gr_adj.2 ⟨by simp [qd], hab⟩)
    have e2 := h b c (gr_adj.2 ⟨by simp [qd], hbc⟩)
    have e3 := h c d (gr_adj.2 ⟨by simp [qd], hcd⟩)
    have e4 := h d a (gr_adj.2 ⟨by simp [qd], had.symm⟩)
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · simp [hab, hac, had]
      · simp [e1]
      · simp [hbc.symm, e2, e1]
      · simp [hbd.symm, hcd.symm, e3, e2, e1]
    · simp only [mem_filter, mem_univ, true_and]
      rw [← e1, ← e2, ← e3, ← e4]
  · rintro ⟨h1, h2⟩
    have e1 : f b = s a b (f a) := by simpa using h1 b (by simp)
    have e2 : f c = s b c (f b) := by rw [e1]; simpa [hbc.symm] using h1 c (by simp)
    have e3 : f d = s c d (f c) := by
      rw [e2, e1]; simpa [hbd.symm, hcd.symm] using h1 d (by simp)
    have e4 : f a = s d a (f d) := by
      rw [e3, e2, e1]; exact (mem_filter.1 h2).2.symm
    intro i j hij
    have := (gr_adj.1 hij).1
    simp only [qd, mem_insert, mem_singleton] at this
    rcases this with h | h | h | h
    · exact cons_of_edges s hs f _ _ _ _ h e1
    · exact cons_of_edges s hs f _ _ _ _ h e2
    · exact cons_of_edges s hs f _ _ _ _ h e3
    · exact cons_of_edges s hs f _ _ _ _ h e4

lemma II_zero_of_tri (G : SimpleGraph V) (a b c : V) (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj c a) (q : ℕ) : II G q = 0 := by
  unfold II
  rw [ite_eq_right]
  rintro ⟨f⟩
  have := f.valid h1; have := f.valid h2; have := f.valid h3
  omega

lemma qd_II (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    II (gr (qd a b c d)) (Fintype.card C)
      = Fintype.card C * Fintype.card C ^ (Fintype.card V - 4) := by
  have h := qd_NN (C := C) (fun _ _ : V => 1) (by simp) a b c d hab hac had hbc hbd hcd
  rw [gauge_card _ _ (fun _ => 1) (by simp)] at h
  simp only [d4, Equiv.Perm.one_apply, ne_eq, not_true_eq_false, Finset.filter_false, card_empty,
    zero_mul, add_zero] at h
  rw [II, ite_eq_left, h]
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v = a ∨ v = c then (0 : Fin 2) else 1) ?_⟩
  intro i j hij
  have hij := (gr_adj.1 hij).1
  simp only [qd, mem_insert, mem_singleton, Sym2.eq_iff] at hij
  rcases hij with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]

lemma cc_S (G : SimpleGraph V) (a : V) (S : Finset V) (ha : a ∈ S)
    (hS : ∀ v ∈ S, G.Reachable v a) : cc G + #S ≤ Fintype.card V + 1 := by
  have := cc_bound G (S.erase a) (fun v hv => ⟨a, by simp, hS v (mem_of_mem_erase hv)⟩)
  rw [Finset.card_erase_of_mem ha] at this
  have : 0 < #S := Finset.card_pos.2 ⟨a, ha⟩
  omega

lemma cc_extra (G : SimpleGraph V) (a : V) (S : Finset V) (ha : a ∈ S)
    (hS : ∀ v ∈ S, G.Reachable v a) (u w : V) (hu : u ∉ S) (huw : G.Adj u w) :
    cc G + #S ≤ Fintype.card V := by
  have hau : a ≠ u := fun h => hu (h ▸ ha)
  have haR : a ∉ insert u (S.erase a) := by simp [hau]
  have := cc_bound G (insert u (S.erase a)) (by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · by_cases hw : w ∈ S
      · exact ⟨a, haR, huw.reachable.trans (hS w hw)⟩
      · refine ⟨w, ?_, huw.reachable⟩
        simp [huw.ne.symm, hw]
    · exact ⟨a, haR, hS v (mem_of_mem_erase hv)⟩)
  rw [Finset.card_insert_of_notMem (by simp [hu]), Finset.card_erase_of_mem ha] at this
  have : 0 < #S := Finset.card_pos.2 ⟨a, ha⟩
  omega

/-- the signed difference with the ideal cover -/
def Dl (s : V → V → Equiv.Perm C) (A : Finset (Sym2 V)) : ℤ :=
  (-1) ^ #A * ((NN s (gr A) : ℤ) - II (gr A) (Fintype.card C))

lemma Dl_le (s : V → V → Equiv.Perm C) (A : Finset (Sym2 V)) (B : ℕ)
    (h1 : NN s (gr A) ≤ II (gr A) (Fintype.card C) + B)
    (h2 : II (gr A) (Fintype.card C) ≤ NN s (gr A) + B) : Dl s A ≤ B := by
  unfold Dl
  rcases neg_one_pow_eq_or ℤ #A with h | h <;> rw [h] <;> omega

lemma Dl_tri (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Dl s (tri a b c) = -(t3 s a b c * Fintype.card C ^ (Fintype.card V - 3) : ℕ) := by
  have h3 : #(tri a b c) = 3 := by
    rw [tri, Finset.card_eq_three]
    exact ⟨_, _, _, by simp [hca.symm, hbc, hab, hab.symm], by simp [hca.symm, hbc, hab, hab.symm, hbc.symm], by
      simp [hca, hbc, hab, hab.symm, hbc.symm], rfl⟩
  rw [Dl, tri_NN s hs a b c hab hbc hca, h3,
    II_zero_of_tri _ a b c (gr_adj.2 ⟨by simp [tri], hab⟩) (gr_adj.2 ⟨by simp [tri], hbc⟩)
      (gr_adj.2 ⟨by simp [tri], hca⟩)]
  push_cast; ring

lemma card_qd (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    #(qd a b c d) = 4 := by
  rw [qd, Finset.card_eq_four]
  refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
  simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]

lemma Dl_qd (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹) (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Dl s (qd a b c d) = -(d4 s a b c d * Fintype.card C ^ (Fintype.card V - 4) : ℕ) := by
  rw [Dl, card_qd a b c d hab hac had hbc hbd hcd, qd_II a b c d hab hac had hbc hbd hcd,
    ← qd_NN s hs a b c d hab hac had hbc hbd hcd]
  push_cast; ring

lemma Dl_has_tri (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹)
    (A : Finset (Sym2 V)) (hA : A ⊆ EE V) (a b c : V)
    (hab : (gr A).Adj a b) (hbc : (gr A).Adj b c) (hca : (gr A).Adj c a) (h4 : 4 ≤ Fintype.card V) :
    Fintype.card C * Dl s A ≤
      (Fintype.card C ^ (Fintype.card V - 4) * (t3 s a b c * Fintype.card C) : ℕ) := by
  haveI : Nonempty V := ⟨a⟩
  by_cases hAt : A = tri a b c
  · rw [hAt, Dl_tri s hs a b c hab.ne hbc.ne hca.ne]
    have : (0 : ℤ) ≤ Fintype.card C * (t3 s a b c * Fintype.card C ^ (Fintype.card V - 3) : ℕ) := by
      positivity
    have h2 : (0 : ℤ) ≤ (Fintype.card C ^ (Fintype.card V - 4) * (t3 s a b c * Fintype.card C) : ℕ) := by
      positivity
    linarith
  · have hsub : tri a b c ⊆ A := by
      intro e he
      simp only [tri, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact (gr_adj.1 hab).1
      · exact (gr_adj.1 hbc).1
      · exact (gr_adj.1 hca).1
    obtain ⟨e, heA, het⟩ : ∃ e ∈ A, e ∉ tri a b c := by
      by_contra hcon
      push Not at hcon
      exact hAt (Finset.Subset.antisymm hcon hsub)
    have h3 : #({a, b, c} : Finset V) = 3 :=
      Finset.card_eq_three.2 ⟨a, b, c, hab.ne, hca.ne.symm, hbc.ne, rfl⟩
    have hS : ∀ v ∈ ({a, b, c} : Finset V), (gr A).Reachable v a := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hab.symm.reachable
      · exact hca.reachable
    have hcc : cc (gr A) + 3 ≤ Fintype.card V := by
      induction e using Sym2.ind with
      | _ u w =>
        have huw : u ≠ w := by simpa [EE] using hA heA
        have hadj : (gr A).Adj u w := gr_adj.2 ⟨heA, huw⟩
        by_cases hu : u ∈ ({a, b, c} : Finset V)
        · by_cases hw : w ∈ ({a, b, c} : Finset V)
          · exfalso
            apply het
            simp only [mem_insert, mem_singleton] at hu hw
            simp only [tri, mem_insert, mem_singleton, Sym2.eq_iff]
            rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> simp_all
          · rw [← h3]; exact cc_extra _ a _ (by simp) hS w u hw hadj.symm
        · rw [← h3]; exact cc_extra _ a _ (by simp) hS u w hu hadj
    have hb : NN s (gr A) ≤ t3 s a b c * Fintype.card C ^ (cc (gr A) - 1) := by
      refine le_trans (Finset.card_le_card ?_) (upper s (gr A) a {x : C | s c a (s b c (s a b x)) = x})
      intro f hf
      have hf := (mem_filter.1 hf).2
      refine mem_filter.2 ⟨mem_univ _, hf, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [← hf _ _ hab, ← hf _ _ hbc, ← hf _ _ hca]
    have hD := Dl_le s A _ (le_trans hb (Nat.le_add_left _ _))
      (by rw [II_zero_of_tri _ a b c hab hbc hca]; exact Nat.zero_le _)
    have hpos := cc_pos (gr A)
    rcases Nat.eq_zero_or_pos (Fintype.card C) with h0 | h0
    · simp [h0]
    calc (Fintype.card C : ℤ) * Dl s A
        ≤ Fintype.card C * (t3 s a b c * Fintype.card C ^ (cc (gr A) - 1) : ℕ) := by gcongr
      _ = (t3 s a b c * Fintype.card C ^ (cc (gr A) - 1 + 1) : ℕ) := by push_cast; ring
      _ ≤ (t3 s a b c * Fintype.card C ^ (Fintype.card V - 4 + 1) : ℕ) := by
          norm_cast; gcongr <;> omega
      _ = _ := by push_cast; ring

lemma Dl_bound (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹)
    (h4 : 4 ≤ Fintype.card V) (r T : ℕ)
    (hr : ∀ G : SimpleGraph V, NN s G ≤ II G (Fintype.card C)
        + Fintype.card V * (r * Fintype.card C ^ (cc G - 1)) ∧
      II G (Fintype.card C) ≤ NN s G + Fintype.card V * (r * Fintype.card C ^ (cc G - 1)))
    (hT : ∀ a b c, a ≠ b → b ≠ c → c ≠ a → t3 s a b c ≤ T)
    (A : Finset (Sym2 V)) (hA : A ⊆ EE V) :
    Fintype.card C * Dl s A ≤ (Fintype.card C ^ (Fintype.card V - 4) *
      (T * Fintype.card C + Fintype.card V * r) : ℕ) := by
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hnn : (0 : ℤ) ≤ (Fintype.card C ^ (Fintype.card V - 4) *
      (T * Fintype.card C + Fintype.card V * r) : ℕ) := by positivity
  have hlow : cc (gr A) + 4 ≤ Fintype.card V → Fintype.card C * Dl s A ≤
      (Fintype.card C ^ (Fintype.card V - 4) *
      (T * Fintype.card C + Fintype.card V * r) : ℕ) := by
    intro hcc
    have hD := Dl_le s A _ (hr (gr A)).1 (hr (gr A)).2
    have hpos := cc_pos (gr A)
    rcases Nat.eq_zero_or_pos (Fintype.card C) with h0 | h0
    · rw [h0] at hnn ⊢; simpa using hnn
    calc (Fintype.card C : ℤ) * Dl s A
        ≤ Fintype.card C * (Fintype.card V * (r * Fintype.card C ^ (cc (gr A) - 1)) : ℕ) := by gcongr
      _ = (Fintype.card V * (r * Fintype.card C ^ (cc (gr A) - 1 + 1)) : ℕ) := by push_cast; ring
      _ ≤ (Fintype.card V * (r * Fintype.card C ^ (Fintype.card V - 4)) : ℕ) := by
          norm_cast; gcongr <;> omega
      _ ≤ _ := by norm_cast; nlinarith [Nat.zero_le (Fintype.card C ^ (Fintype.card V - 4) * (T * Fintype.card C))]
  have htri : ∀ a b c, (gr A).Adj a b → (gr A).Adj b c → (gr A).Adj c a → Fintype.card C * Dl s A ≤
      (Fintype.card C ^ (Fintype.card V - 4) *
      (T * Fintype.card C + Fintype.card V * r) : ℕ) := by
    intro a b c h1 h2 h3
    refine (Dl_has_tri s hs A hA a b c h1 h2 h3 h4).trans ?_
    have := hT a b c h1.ne h2.ne h3.ne
    norm_cast
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.mul_le_mul_right (Fintype.card C) this
    omega
  by_cases hac : (gr A).IsAcyclic
  · have : Dl s A = 0 := by simp [Dl, acyclic_eq s hs _ hac]
    rw [this, mul_zero]; exact hnn
  obtain ⟨a, w, hw⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.1 hac
  by_cases h5 : 5 ≤ w.length
  · apply hlow
    have hnd := hw.support_nodup
    have hcard : #w.support.tail.toFinset = w.length := by
      rw [List.toFinset_card_of_nodup hnd]; simp
    have := cc_S (gr A) a w.support.tail.toFinset (by
        rw [List.mem_toFinset]; exact SimpleGraph.Walk.end_mem_tail_support hw.not_nil) (by
      intro v hv
      rw [List.mem_toFinset] at hv
      have hv' := List.mem_of_mem_tail hv
      exact ⟨(w.takeUntil v hv').reverse⟩)
    omega
  have h3 := hw.three_le_length
  have hnd := hw.support_nodup
  cases w with
  | nil => simp at h3
  | cons h1 w => cases w with
  | nil => simp at h3
  | cons h2 w => cases w with
  | nil => simp at h3
  | cons h3' w => cases w with
  | nil => exact htri _ _ _ h1 h2 h3'
  | cons h4' w => cases w with
  | cons h5' w => simp at h5; omega
  | nil =>
    rename_i b c d
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨hbc, hbd, hba⟩, ⟨hcd, hca⟩, hda, -⟩ := hnd
    by_cases hAt : A = qd a b c d
    · rw [hAt, Dl_qd s hs a b c d (Ne.symm hba) (Ne.symm hca) (Ne.symm hda) hbc hbd hcd]
      have : (0 : ℤ) ≤ Fintype.card C * (d4 s a b c d * Fintype.card C ^ (Fintype.card V - 4) : ℕ) := by
        positivity
      linarith
    have hsub : qd a b c d ⊆ A := by
      intro e he
      simp only [qd, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact (gr_adj.1 h1).1
      · exact (gr_adj.1 h2).1
      · exact (gr_adj.1 h3').1
      · exact (gr_adj.1 h4').1
    obtain ⟨e, heA, het⟩ : ∃ e ∈ A, e ∉ qd a b c d := by
      by_contra hcon
      push Not at hcon
      exact hAt (Finset.Subset.antisymm hcon hsub)
    have hc4 : #({a, b, c, d} : Finset V) = 4 :=
      Finset.card_eq_four.2 ⟨a, b, c, d, Ne.symm hba, Ne.symm hca, Ne.symm hda, hbc, hbd, hcd, rfl⟩
    have hS : ∀ v ∈ ({a, b, c, d} : Finset V), (gr A).Reachable v a := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact h1.symm.reachable
      · exact h2.symm.reachable.trans h1.symm.reachable
      · exact h4'.reachable
    induction e using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := by simpa [EE] using hA heA
      have hadj : (gr A).Adj u w := gr_adj.2 ⟨heA, huw⟩
      by_cases hu : u ∈ ({a, b, c, d} : Finset V)
      · by_cases hw : w ∈ ({a, b, c, d} : Finset V)
        · simp only [mem_insert, mem_singleton] at hu hw
          have hdiag : (gr A).Adj a c ∨ (gr A).Adj b d := by
            simp only [qd, mem_insert, mem_singleton, Sym2.eq_iff] at het
            rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
              first
              | exact Or.inl hadj
              | exact Or.inl hadj.symm
              | exact Or.inr hadj
              | exact Or.inr hadj.symm
              | (exfalso; simp_all)
          rcases hdiag with h | h
          · exact htri _ _ _ h1 h2 h.symm
          · exact htri _ _ _ h2 h3' h.symm
        · apply hlow; rw [← hc4]; exact cc_extra _ a _ (by simp) hS w u hw hadj.symm
      · apply hlow; rw [← hc4]; exact cc_extra _ a _ (by simp) hS u w hu hadj
end
end core
end Swarm
