import Mathlib
namespace Swarm
open Finset

/-- An `m`-fold cover (DP-cover, correspondence cover) of a graph `G` with vertex set `W` of the
cover graph: `H` is a graph on `W`, the sets `L v` partition `W`, the edges of `H` between
`L u` and `L v` form a matching for every pair of adjacent vertices `u, v` of `G`,
and every edge of `H` arises in this way. -/
structure DPCover {V : Type} (G : SimpleGraph V) (W : Type) where
  /-- the cover graph -/
  H : SimpleGraph W
  /-- the list of a vertex -/
  L : V → Set W
  /-- the lists partition the vertex set of the cover graph -/
  partition : ∀ w, ∃! v, w ∈ L v
  /-- between the lists of adjacent vertices the edges form a matching -/
  matching : ∀ u v, G.Adj u v → ∀ a ∈ L u, ∀ b ∈ L v, ∀ b' ∈ L v, H.Adj a b → H.Adj a b' → b = b'
  /-- there are no other edges -/
  edges : ∀ a b, H.Adj a b → ∃ u v, G.Adj u v ∧ a ∈ L u ∧ b ∈ L v

namespace DPCover
variable {V W : Type} {G : SimpleGraph V}

/-- The set `E_H(L(u), L(v))` of edges of the cover graph between two lists. -/
def edgesBetween (K : DPCover G W) (u v : V) : Set (Sym2 W) :=
  {e | e ∈ K.H.edgeSet ∧ ∃ a ∈ K.L u, ∃ b ∈ K.L v, e = s(a, b)}

/-- The cover is `m`-fold: every list has exactly `m` elements. -/
def IsFold (K : DPCover G W) (m : ℕ) : Prop := ∀ v, (K.L v).ncard = m

/-- An `m`-fold cover is full if there are exactly `m` edges between the lists
of any two adjacent vertices. -/
def IsFull (K : DPCover G W) (m : ℕ) : Prop := ∀ u v, G.Adj u v → (K.edgesBetween u v).ncard = m

/-- A proper colouring of `G` from the cover: an independent transversal, that is, an independent set
of the cover graph containing exactly one element of every list. -/
def IsColoring (K : DPCover G W) (T : Set W) : Prop :=
  (∀ v, ∃! w, w ∈ T ∧ w ∈ K.L v) ∧ K.H.IsIndepSet T

/-- The number `P_DP(G, H)` of proper colourings of `G` from the cover. -/
noncomputable def numColorings (K : DPCover G W) : ℕ := {T : Set W | K.IsColoring T}.ncard

end DPCover

/-- The dual DP color function `P*_DP(G, m)`: the maximum number of proper colourings over all
full `m`-fold covers of `G`. -/
noncomputable def dualDP {V : Type} (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sSup {k | ∃ (W : Type) (_ : Finite W) (K : DPCover G W),
    K.IsFold m ∧ K.IsFull m ∧ k = K.numColorings}

/-- Question 5 of J. A. Mudrock and G. Sharbel, "On Polynomial Representations of Dual DP Color
Functions" (arXiv:2407.04807), in the affirmative: for each `n ≥ 4` there is no `N` and no
polynomial `p` such that `P*_DP(K_n, m) = p(m)` whenever `m ≥ N`. -/
def Statement : Prop :=
  ∀ n : ℕ, 4 ≤ n → ¬ ∃ (N : ℕ) (p : Polynomial ℝ),
    ∀ m : ℕ, N ≤ m → (dualDP (⊤ : SimpleGraph (Fin n)) m : ℝ) = p.eval (m : ℝ)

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
        exact this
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
    (τ : Equiv.Perm C) (X : Finset C)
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
    calc s i j (τ x) = s i j (s j i x) := by rw [h1 j i hij.symm]
      _ = x := by rw [hs i j]; simp
      _ = _ := h2.symm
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
  conv_rhs => arg 1; rw [← hc]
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
  have : Nonempty V := ⟨a⟩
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
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 (by omega))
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
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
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
  | cons h5' w => simp at h5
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

/-- number of colours at which two permutations differ -/
def dd (p q : Equiv.Perm C) : ℕ := #{x : C | p x ≠ q x}

lemma dd_tri (p q r : Equiv.Perm C) : dd p r ≤ dd p q + dd q r := by
  unfold dd
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
  by_contra h
  push Not at h
  exact hx (h.1.trans h.2)

lemma dd_comm (p q : Equiv.Perm C) : dd p q = dd q p := by
  unfold dd; simp_rw [ne_comm]

lemma dd_self (p : Equiv.Perm C) : dd p p = 0 := by simp [dd]

lemma dd_inv (p q : Equiv.Perm C) : dd p⁻¹ q⁻¹ ≤ dd p q := by
  unfold dd
  refine Finset.card_le_card_of_injOn (fun x => p⁻¹ x) ?_ (p⁻¹.injective.injOn)
  intro x hx
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
  intro h
  apply hx
  have : x = q (p⁻¹ x) := by simpa using h
  conv_rhs => rw [this]
  simp

lemma bad_bound (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹)
    (v0 v1 v2 v3 : V) (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2)
    (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) (τ : Equiv.Perm C) (hτ : s v1 v2 = τ)
    (hn : ∀ j, j ≠ v0 → s j v0 = τ) (T D : ℕ)
    (hT : ∀ a b c, a ≠ b → b ≠ c → c ≠ a → t3 s a b c ≤ T)
    (hD : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → d4 s a b c d ≤ D) :
    #({x : C | (∀ i j, i ≠ j → s i j x = τ x) ∧ τ (τ x) = x ∧ τ x ≠ x} : Finset C)ᶜ
      ≤ (4 * Fintype.card V ^ 2 + 3) * (T + D) := by
  have hn' : ∀ j, j ≠ v0 → s v0 j = τ⁻¹ := fun j hj => by rw [hs j v0, hn j hj]
  have hAA : ∀ i j k, i ≠ v0 → j ≠ v0 → k ≠ v0 → i ≠ j → j ≠ k → i ≠ k →
      dd (s i j) (s i k) ≤ D := by
    intro i j k hi hj hk hij hjk hik
    refine le_trans (Finset.card_le_card ?_) (hD i j v0 k hij hi hik hj hjk hk.symm)
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    intro h
    apply hx
    rw [hn' k hk, hn j hj, hs i k] at h
    have h := congrArg (s i k) h
    simpa using h
  have hBB : ∀ i j k, i ≠ v0 → j ≠ v0 → k ≠ v0 → i ≠ j → j ≠ k → i ≠ k →
      dd (s i j) (s k j) ≤ D := by
    intro i j k hi hj hk hij hjk hik
    refine le_trans (Finset.card_le_card_of_injOn (fun x => τ x) ?_ τ.injective.injOn)
      (hD v0 i j k hi.symm hj.symm hk.symm hij hik hjk)
    intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    intro h
    apply hx
    rw [hn' i hi, hn k hk, hs k j] at h
    have h := congrArg (s k j) (τ.injective h)
    simpa using h
  have hinv : dd τ⁻¹ τ ≤ 3 * D := by
    have a1 := hAA v1 v3 v2 h01.symm h03.symm h02.symm h13 h23.symm h12
    have a2 := hBB v3 v2 v1 h03.symm h02.symm h01.symm h23.symm h12.symm h13.symm
    have a3 := hAA v3 v1 v2 h03.symm h01.symm h02.symm h13.symm h12 h23.symm
    rw [hτ] at a1 a2
    have a4 := dd_inv (s v1 v3) τ
    rw [← hs v1 v3, dd_comm] at a4
    have a5 := dd_tri τ⁻¹ (s v3 v1) τ
    have a6 := dd_tri (s v3 v1) (s v3 v2) τ
    omega
  have hall : ∀ i j, i ≠ j → dd (s i j) τ ≤ 4 * D := by
    intro i j hij
    by_cases hi : i = v0
    · subst hi; rw [hn' j hij.symm]; omega
    by_cases hj : j = v0
    · subst hj; rw [hn i hij, dd_self]; omega
    by_cases hj2 : j = v2
    · subst hj2
      by_cases hi1 : i = v1
      · subst hi1; rw [hτ, dd_self]; omega
      · have := hBB i j v1 hi hj h01.symm hij h12.symm hi1
        rw [hτ] at this; omega
    by_cases hi1 : i = v1
    · subst hi1
      have := hAA i j v2 hi hj h02.symm hij hj2 h12
      rw [hτ] at this; omega
    have h21 : s v2 v1 = τ⁻¹ := by rw [hs v1 v2, hτ]
    by_cases hi2 : i = v2
    · subst hi2
      by_cases hj1 : j = v1
      · subst hj1; rw [h21]; omega
      · have := hAA i j v1 hi hj h01.symm hij hj1 h12.symm
        rw [h21] at this
        have := dd_tri (s i j) τ⁻¹ τ
        omega
    · have a1 := hAA i j v2 hi hj h02.symm hij hj2 hi2
      have a2 := hBB i v2 v1 hi h02.symm h01.symm hi2 h12.symm hi1
      rw [hτ] at a2
      have := dd_tri (s i j) (s i v2) τ
      omega
  have hfix : #{x : C | τ x = x} ≤ T := by
    have := hT v0 v1 v2 h01 h12 h02.symm
    unfold t3 at this
    rw [hn' v1 h01.symm, hτ, hn v2 h02.symm] at this
    simpa using this
  have hsub : ({x : C | (∀ i j, i ≠ j → s i j x = τ x) ∧ τ (τ x) = x ∧ τ x ≠ x} : Finset C)ᶜ ⊆
      ((univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2)).biUnion
        (fun p => {x : C | s p.1 p.2 x ≠ τ x}) ∪ (({x : C | τ⁻¹ x ≠ τ x} : Finset C) ∪ ({x : C | τ x = x} : Finset C)) := by
    intro x hx
    simp only [mem_compl, mem_filter, mem_univ, true_and, mem_union, mem_biUnion, Prod.exists] at hx ⊢
    by_contra hcon
    simp only [not_or, not_exists, not_and, not_not] at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    refine hx ⟨fun i j hij => c1 i j hij, ?_, c3⟩
    rw [← c2]; simp
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have b1 : #(((univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2)).biUnion
        (fun p => ({x : C | s p.1 p.2 x ≠ τ x} : Finset C))) ≤ Fintype.card V ^ 2 * (4 * D) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (4 * D) (fun p hp => hall p.1 p.2 (mem_filter.1 hp).2)).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
    rw [Fintype.card_prod, sq]
  have b2 := Finset.card_union_le ({x : C | τ⁻¹ x ≠ τ x} : Finset C) ({x : C | τ x = x} : Finset C)
  have b3 : #{x : C | τ⁻¹ x ≠ τ x} ≤ 3 * D := hinv
  calc _ ≤ Fintype.card V ^ 2 * (4 * D) + (3 * D + T) := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (Fintype.card V ^ 2 * T), Nat.zero_le T]

lemma odd_bad (τ : Equiv.Perm C) (hodd : Odd (Fintype.card C)) :
    ¬ ((∀ x, τ (τ x) = x) ∧ ∀ x, τ x ≠ x) := by
  rintro ⟨h1, h2⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Equiv.Perm.card_fixedPoints_modEq (f := (τ : C → C)) (p := 2) (n := 1)
    (by funext x; simp [h1])
  have h0 : Fintype.card (Function.fixedPoints (τ : C → C)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => h2 x.1 x.2⟩
  rw [h0] at this
  have h3 : Fintype.card C % 2 = 0 := this
  rcases hodd with ⟨k, hk⟩
  omega

/-- the number of colourings of the ideal cover, as a polynomial expression in `m` -/
def FF (V : Type) [Fintype V] (m : ℕ) : ℤ := ∑ A ∈ (EE V).powerset, (-1) ^ #A * (II (gr A) m : ℤ)

/-- threshold -/
def M0 (V : Type) [Fintype V] : ℕ :=
  #(EE V).powerset * (1 + Fintype.card V * (4 * Fintype.card V ^ 2 + 3))

lemma strict_normal (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹)
    (v0 v1 v2 v3 : V) (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2)
    (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) (τ : Equiv.Perm C) (hτ : s v1 v2 = τ)
    (hn : ∀ j, j ≠ v0 → s j v0 = τ) (hodd : Odd (Fintype.card C))
    (hm : M0 V < Fintype.card C) : (PP s : ℤ) < FF V (Fintype.card C) := by
  have h4 : 4 ≤ Fintype.card V := by
    rw [← Finset.card_eq_four.2 ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, rfl⟩]
    exact Finset.card_le_univ _
  obtain ⟨⟨a, b, c⟩, habc, hTmax⟩ := Finset.exists_max_image
    ((univ : Finset (V × V × V)).filter (fun p => p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1))
    (fun p => t3 s p.1 p.2.1 p.2.2) ⟨(v0, v1, v2), by simp [h01, h12, h02.symm]⟩
  obtain ⟨⟨e, f, g, h⟩, hefgh, hDmax⟩ := Finset.exists_max_image
    ((univ : Finset (V × V × V × V)).filter (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2))
    (fun p => d4 s p.1 p.2.1 p.2.2.1 p.2.2.2)
    ⟨(v0, v1, v2, v3), by simp [h01, h02, h03, h12, h13, h23]⟩
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at habc hTmax hefgh hDmax
  obtain ⟨hab, hbc, hca⟩ := habc
  obtain ⟨hef, heg, heh, hfg, hfh, hgh⟩ := hefgh
  set T := t3 s a b c with hTdef
  set D := d4 s e f g h with hDdef
  have hT : ∀ a b c, a ≠ b → b ≠ c → c ≠ a → t3 s a b c ≤ T :=
    fun a b c h1 h2 h3 => hTmax a b c ⟨h1, h2, h3⟩
  have hD : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → d4 s a b c d ≤ D :=
    fun a b c d h1 h2 h3 h4 h5 h6 => hDmax a b c d ⟨h1, h2, h3, h4, h5, h6⟩
  set X : Finset C := {x : C | (∀ i j, i ≠ j → s i j x = τ x) ∧ τ (τ x) = x ∧ τ x ≠ x} with hX
  have hbad := bad_bound s hs v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 τ hτ hn T D hT hD
  rw [← hX] at hbad
  set r := #Xᶜ with hr
  have hrpos : 0 < r := by
    rw [hr, Finset.card_pos]
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hne
    have hx : ∀ x, x ∈ X := fun x => by rw [hne]; exact mem_univ x
    exact odd_bad τ hodd ⟨fun x => (mem_filter.1 (hx x)).2.2.1, fun x => (mem_filter.1 (hx x)).2.2.2⟩
  have happ := fun G => approx s hs τ X (fun x => by rw [hX]; simp only [mem_filter, mem_univ, true_and]) G
  have hbd := Dl_bound s hs h4 r T happ hT
  set m := Fintype.card C with hmdef
  set n := Fintype.card V with hndef
  set K := #(EE V).powerset with hK
  set P := m ^ (n - 4) with hP
  have hdiff : (PP s : ℤ) - FF V m = ∑ A ∈ (EE V).powerset, Dl s A := by
    rw [incl_excl s hs, FF, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Dl]; ring
  have hmpos : 0 < m := by omega
  have hPpos : 0 < P := by positivity
  have htriE : tri a b c ∈ (EE V).powerset := by
    rw [mem_powerset]; intro x hx
    simp only [tri, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [EE, hab, hbc, hca]
  have hqdE : qd e f g h ∈ (EE V).powerset := by
    rw [mem_powerset]; intro x hx
    simp only [qd, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [EE, hef, hfg, hgh, heh.symm]
  have hne : tri a b c ≠ qd e f g h := by
    intro hh
    have h1 := card_qd e f g h hef heg heh hfg hfh hgh
    rw [← hh] at h1
    have h2 : #(tri a b c) ≤ 3 := Finset.card_le_three
    omega
  have hpt : ∀ A ∈ (EE V).powerset, (m : ℤ) * Dl s A ≤ (P * (T * m + n * r) : ℕ)
      - (if A = tri a b c then ((P * (T * m * m) : ℕ) : ℤ) else 0)
      - (if A = qd e f g h then ((P * (D * m) : ℕ) : ℤ) else 0) := by
    intro A hA
    have hnn : (0 : ℤ) ≤ (P * (T * m + n * r) : ℕ) := Int.natCast_nonneg _
    by_cases h1 : A = tri a b c
    · have h2 : A ≠ qd e f g h := by rw [h1]; exact hne
      rw [ite_eq_left h1, ite_eq_right h2, h1, sub_zero, Dl_tri s hs a b c hab hbc hca]
      have h3 : m ^ (n - 3) = P * m := by rw [hP, ← pow_succ]; congr 1; omega
      rw [← hmdef, ← hndef, h3, ← hTdef]
      push_cast at hnn ⊢
      nlinarith
    · by_cases h2 : A = qd e f g h
      · simp only [h2, hne.symm, ite_true, ite_false]
        rw [Dl_qd s hs e f g h hef heg heh hfg hfh hgh, ← hmdef, ← hndef, ← hP, ← hDdef]
        push_cast at hnn ⊢
        nlinarith
      · simp only [h1, h2, ite_false, sub_zero]
        exact hbd A (mem_powerset.1 hA)
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, ← hdiff, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsum
  simp only [htriE, hqdE, ite_true, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [← hK] at hsum
  have hfinal : K * (T * m + n * r) < T * m * m + D * m := by
    have hTD : 0 < T + D := by
      by_contra h0
      have h0 : T + D = 0 := by omega
      rw [h0, mul_zero] at hbad
      omega
    have hM : K * (1 + n * (4 * n ^ 2 + 3)) + 1 ≤ m := hm
    set c := n * (4 * n ^ 2 + 3) with hc
    have e1 : n * r ≤ c * (T + D) := by
      calc n * r ≤ n * ((4 * n ^ 2 + 3) * (T + D)) := Nat.mul_le_mul_left _ hbad
        _ = _ := by rw [hc]; ring
    have e2 : T * m * (K * (1 + c) + 1) ≤ T * m * m := Nat.mul_le_mul_left _ hM
    have e3 : D * (K * (1 + c) + 1) ≤ D * m := Nat.mul_le_mul_left _ hM
    have e4 : K * (n * r) ≤ K * (c * (T + D)) := Nat.mul_le_mul_left _ e1
    have e5 : T * (K * c + 1) * 1 ≤ T * (K * c + 1) * m := Nat.mul_le_mul_left _ hmpos
    nlinarith [Nat.zero_le (D * K)]
  have hfz : ((P * (K * (T * m + n * r)) : ℕ) : ℤ) < ((P * (T * m * m + D * m) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hfinal hPpos
  have hneg : (m : ℤ) * ((PP s : ℤ) - FF V m) < 0 := by
    push_cast at hsum hfz ⊢
    linarith
  have : (PP s : ℤ) - FF V m < 0 := by
    by_contra hcon
    push Not at hcon
    have : (0 : ℤ) ≤ (m : ℤ) * ((PP s : ℤ) - FF V m) := by positivity
    omega
  omega

lemma PP_gauge (s : V → V → Equiv.Perm C) (g : V → Equiv.Perm C) :
    PP s = PP (fun i j => (g j)⁻¹ * s i j * g i) := by
  unfold PP
  refine Finset.card_bij' (fun f _ v => (g v)⁻¹ (f v)) (fun f _ v => g v (f v)) ?_ ?_ ?_ ?_
  · intro f hf
    have hf := (mem_filter.1 hf).2
    refine mem_filter.2 ⟨mem_univ _, fun i j hij h => hf i j hij ?_⟩
    simpa using h
  · intro f hf
    have hf := (mem_filter.1 hf).2
    refine mem_filter.2 ⟨mem_univ _, fun i j hij h => hf i j hij ?_⟩
    simp [← h]
  · intro f _; funext v; simp
  · intro f _; funext v; simp

lemma strict (s : V → V → Equiv.Perm C) (hs : ∀ i j, s j i = (s i j)⁻¹)
    (h4 : 4 ≤ Fintype.card V) (hodd : Odd (Fintype.card C))
    (hm : M0 V < Fintype.card C) : (PP s : ℤ) < FF V (Fintype.card C) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (n := 4)
    (by rw [Finset.card_univ]; exact h4)
  obtain ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, -⟩ := Finset.card_eq_four.1 hS
  let τ : Equiv.Perm C := (s v0 v2)⁻¹ * s v1 v2 * s v0 v1
  let g : V → Equiv.Perm C := fun v => if v = v0 then τ⁻¹ else s v0 v
  rw [PP_gauge s g]
  refine strict_normal _ ?_ v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 τ ?_ ?_ hodd hm
  · intro i j; rw [hs i j]; group
  · simp [g, h01.symm, h02.symm, τ]
  · intro j hj
    simp only [g, hj, ite_true, ite_false]
    rw [hs v0 j]; group

lemma ideal_count (τ : Equiv.Perm C) (h1 : ∀ x, τ (τ x) = x) (h2 : ∀ x, τ x ≠ x) :
    (PP (fun _ _ : V => τ) : ℤ) = FF V (Fintype.card C) := by
  rw [incl_excl _ (fun _ _ => by
    symm; rw [inv_eq_iff_mul_eq_one]; ext x; simp [h1]), FF]
  simp_rw [const_card τ h1 h2]

lemma PP_le (s : V → V → Equiv.Perm C) : PP s ≤ Fintype.card C ^ Fintype.card V := by
  rw [← Fintype.card_fun]; exact Finset.card_le_univ _

/-- `FF` as a polynomial -/
def Fpoly (V : Type) [Fintype V] : Polynomial ℝ :=
  ∑ A ∈ (EE V).powerset, (-1) ^ #A * (if (gr A).Colorable 2 then Polynomial.X ^ cc (gr A) else 0)

lemma Fpoly_eval (m : ℕ) : (Fpoly V).eval (m : ℝ) = (FF V m : ℝ) := by
  unfold Fpoly FF II
  rw [Polynomial.eval_finsetSum]
  push_cast
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> simp

lemma no_poly (d : ℕ → ℕ) (M : ℕ) (he : ∀ m, Even m → FF V m ≤ d m)
    (ho : ∀ m, M < m → Odd m → (d m : ℤ) < FF V m) :
    ¬ ∃ (N : ℕ) (p : Polynomial ℝ), ∀ m : ℕ, N ≤ m → (d m : ℝ) = p.eval (m : ℝ) := by
  rintro ⟨N, p, hp⟩
  set q := p - Fpoly V with hq
  have hqe : ∀ m : ℕ, N ≤ m → q.eval (m : ℝ) = (d m : ℝ) - (FF V m : ℝ) := by
    intro m hm; rw [hq, Polynomial.eval_sub, Fpoly_eval, hp m hm]
  have h1 : ∀ m : ℕ, N ≤ m → Even m → 0 ≤ q.eval (m : ℝ) := by
    intro m hm hev; rw [hqe m hm]
    have : ((FF V m : ℤ) : ℝ) ≤ ((d m : ℤ) : ℝ) := by exact_mod_cast he m hev
    push_cast at this; linarith
  have h2 : ∀ m : ℕ, N ≤ m → M < m → Odd m → q.eval (m : ℝ) < 0 := by
    intro m hm hM hod; rw [hqe m hm]
    have : ((d m : ℤ) : ℝ) < ((FF V m : ℤ) : ℝ) := by exact_mod_cast ho m hM hod
    push_cast at this; linarith
  by_cases hdeg : 0 < q.degree
  · rcases le_total 0 q.leadingCoeff with hl | hl
    · have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      obtain ⟨M', hM'⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 0)
      have a := hM' (2 * (N + M + M') + 1) (by omega)
      have b := h2 (2 * (N + M + M') + 1) (by omega) (by omega) ⟨_, rfl⟩
      exact absurd a (not_le.2 b)
    · have ht := (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hdeg hl).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      obtain ⟨M', hM'⟩ := Filter.eventually_atTop.1 (ht.eventually_lt_atBot 0)
      have a := hM' (2 * (N + M + M')) (by omega)
      have b := h1 (2 * (N + M + M')) (by omega) ⟨N + M + M', by ring⟩
      exact absurd b (not_le.2 a)
  · have hc := Polynomial.eq_C_of_degree_le_zero (not_lt.1 hdeg)
    have b := h2 (2 * (N + M) + 1) (by omega) (by omega) ⟨_, rfl⟩
    have a := h1 (2 * (N + M)) (by omega) ⟨N + M, by ring⟩
    rw [hc, Polynomial.eval_C] at a b
    linarith
end
end core

open scoped Classical in
lemma count_eq {n m : ℕ} {W : Type} (K : DPCover (⊤ : SimpleGraph (Fin n)) W)
    (e : ∀ v, Fin m ≃ K.L v) (s : Fin n → Fin n → Equiv.Perm (Fin m))
    (h : ∀ i j, i ≠ j → ∀ x y, K.H.Adj (e i x).1 (e j y).1 ↔ y = s i j x) :
    K.numColorings = PP s := by
  have huniq : ∀ i j x y, (e i x).1 = (e j y).1 → i = j := by
    intro i j x y hxy
    exact (K.partition (e i x).1).unique (e i x).2 (hxy ▸ (e j y).2)
  let Φ : (Fin n → Fin m) → Set W := fun f => Set.range (fun v => (e v (f v)).1)
  have hΦ : Function.Injective Φ := by
    intro f g hfg
    funext v
    have h1 : (e v (f v)).1 ∈ Φ g := by rw [← hfg]; exact ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := h1
    have := huniq _ _ _ _ hu
    subst this
    exact ((e u).injective (Subtype.ext hu)).symm
  have hset : {T : Set W | K.IsColoring T}
      = Φ '' ↑(univ.filter (fun f : Fin n → Fin m => ∀ i j, i ≠ j → f j ≠ s i j (f i))) := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      choose t ht htu using h1
      have hT : Φ (fun v => (e v).symm ⟨t v, (ht v).2⟩) = T := by
        ext w
        simp only [Φ, Equiv.apply_symm_apply, Set.mem_range]
        constructor
        · rintro ⟨v, rfl⟩; exact (ht v).1
        · intro hw
          obtain ⟨v, hv, -⟩ := K.partition w
          exact ⟨v, (htu v w ⟨hw, hv⟩).symm⟩
      refine ⟨_, ?_, hT⟩
      intro i j hij hcon
      have hadj := (h i j hij _ _).2 hcon
      simp only [Equiv.apply_symm_apply] at hadj
      exact h2 (ht i).1 (ht j).1 hadj.ne hadj
    · rintro ⟨f, hf, rfl⟩
      constructor
      · intro v
        refine ⟨(e v (f v)).1, ⟨⟨v, rfl⟩, (e v (f v)).2⟩, ?_⟩
        rintro w ⟨⟨u, rfl⟩, hw⟩
        have : u = v := (K.partition _).unique (e u (f u)).2 hw
        subst this; rfl
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
        by_cases hij : i = j
        · subst hij; exact hne rfl
        · exact hf i j hij ((h i j hij _ _).1 hadj)
  rw [DPCover.numColorings, hset, Set.ncard_image_of_injective _ hΦ, Set.ncard_coe_finset, PP]
  congr!

lemma exists_adj {n m : ℕ} {W : Type} [Finite W] (K : DPCover (⊤ : SimpleGraph (Fin n)) W)
    (hf : K.IsFold m) (hF : K.IsFull m) (i j : Fin n) (hij : i ≠ j) :
    ∀ a ∈ K.L i, ∃ b ∈ K.L j, K.H.Adj a b := by
  classical
  let P : Set W := {a | a ∈ K.L i ∧ ∃ b ∈ K.L j, K.H.Adj a b}
  have hsub : P ⊆ K.L i := fun a ha => ha.1
  let φ : W → Sym2 W := fun a => if h : ∃ b ∈ K.L j, K.H.Adj a b then s(a, h.choose) else s(a, a)
  have h1 : K.edgesBetween i j ⊆ φ '' P := by
    rintro e ⟨he, a, ha, b, hb, rfl⟩
    have hadj : K.H.Adj a b := he
    have hex : ∃ b ∈ K.L j, K.H.Adj a b := ⟨b, hb, hadj⟩
    refine ⟨a, ⟨ha, hex⟩, ?_⟩
    simp only [φ, hex, dite_true]
    rw [K.matching i j (by simpa using hij) a ha b hb _ hex.choose_spec.1 hadj hex.choose_spec.2]
  have h2 : m ≤ P.ncard := by
    rw [← hF i j (by simpa using hij)]
    exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have h3 : P = K.L i := Set.eq_of_subset_of_ncard_le hsub (by rw [hf i]; exact h2) (Set.toFinite _)
  intro a ha
  rw [← h3] at ha
  exact ha.2

lemma cover_perm {n m : ℕ} {W : Type} [Finite W] (K : DPCover (⊤ : SimpleGraph (Fin n)) W)
    (hf : K.IsFold m) (hF : K.IsFull m) :
    ∃ s : Fin n → Fin n → Equiv.Perm (Fin m), (∀ i j, s j i = (s i j)⁻¹) ∧
      K.numColorings = PP s := by
  classical
  have he : ∀ v, Nonempty (Fin m ≃ K.L v) := fun v =>
    ⟨(Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; exact hf v)).symm⟩
  let e : ∀ v, Fin m ≃ K.L v := fun v => (he v).some
  have hex : ∀ i j, i ≠ j → ∀ x, ∃ y, K.H.Adj (e i x).1 (e j y).1 := by
    intro i j hij x
    obtain ⟨b, hb, hadj⟩ := exists_adj K hf hF i j hij (e i x).1 (e i x).2
    exact ⟨(e j).symm ⟨b, hb⟩, by simpa using hadj⟩
  have hun : ∀ i j, i ≠ j → ∀ x y y', K.H.Adj (e i x).1 (e j y).1 → K.H.Adj (e i x).1 (e j y').1 →
      y = y' := by
    intro i j hij x y y' h1 h2
    exact (e j).injective (Subtype.ext
      (K.matching i j (by simpa using hij) _ (e i x).2 _ (e j y).2 _ (e j y').2 h1 h2))
  choose φ hφ using hex
  let s : Fin n → Fin n → Equiv.Perm (Fin m) := fun i j =>
    if hij : i = j then 1 else
      ⟨φ i j hij, φ j i (Ne.symm hij),
        fun x => hun j i (Ne.symm hij) _ _ _ (hφ j i (Ne.symm hij) _) (hφ i j hij x).symm,
        fun x => hun i j hij _ _ _ (hφ i j hij _) (hφ j i (Ne.symm hij) x).symm⟩
  refine ⟨s, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; simp [s]
    · simp only [s, hij, Ne.symm hij, dite_false]; rfl
  · refine count_eq K e s ?_
    intro i j hij x y
    have hs : s i j x = φ i j hij x := by simp only [s, hij, dite_false]; rfl
    rw [hs]
    constructor
    · intro h; exact hun i j hij _ _ _ h (hφ i j hij x)
    · rintro rfl; exact hφ i j hij x

/-- the cover of `K_n` in which every matching is the involution `τ` -/
def model (n m : ℕ) (τ : Equiv.Perm (Fin m)) (hτ : ∀ x, τ (τ x) = x) :
    DPCover (⊤ : SimpleGraph (Fin n)) (Fin n × Fin m) where
  H := { Adj := fun a b => a.1 ≠ b.1 ∧ b.2 = τ a.2
         symm := ⟨fun a b h => ⟨h.1.symm, by rw [h.2, hτ]⟩⟩
         loopless := ⟨fun a h => h.1 rfl⟩ }
  L := fun v => {p | p.1 = v}
  partition := fun w => ⟨w.1, rfl, fun _ h => h.symm⟩
  matching := by
    rintro u v _ a _ b hb b' hb' h1 h2
    exact Prod.ext (hb.trans hb'.symm) (h1.2.trans h2.2.symm)
  edges := fun a b h => ⟨a.1, b.1, by simpa using h.1, rfl, rfl⟩

lemma model_fold (n m : ℕ) (τ : Equiv.Perm (Fin m)) (hτ : ∀ x, τ (τ x) = x) :
    (model n m τ hτ).IsFold m := by
  intro v
  have : (model n m τ hτ).L v = (fun x : Fin m => (v, x)) '' Set.univ := by
    ext ⟨a, b⟩
    simp [model, eq_comm]
  rw [this, Set.ncard_image_of_injective _ (fun x y h => (Prod.ext_iff.1 h).2), Set.ncard_univ]
  simp

lemma model_full (n m : ℕ) (τ : Equiv.Perm (Fin m)) (hτ : ∀ x, τ (τ x) = x) :
    (model n m τ hτ).IsFull m := by
  intro u v huv
  have huv : u ≠ v := by simpa using huv
  have : (model n m τ hτ).edgesBetween u v = (fun x : Fin m => s((u, x), (v, τ x))) '' Set.univ := by
    ext e
    constructor
    · rintro ⟨he, ⟨a1, a2⟩, ha, ⟨b1, b2⟩, hb, rfl⟩
      have ha : a1 = u := ha
      have hb : b1 = v := hb
      have hadj : (model n m τ hτ).H.Adj (a1, a2) (b1, b2) := he
      have h2 : b2 = τ a2 := hadj.2
      subst ha hb h2
      exact ⟨a2, trivial, rfl⟩
    · rintro ⟨x, -, rfl⟩
      refine ⟨?_, (u, x), rfl, (v, τ x), rfl, rfl⟩
      change (model n m τ hτ).H.Adj (u, x) (v, τ x)
      exact ⟨huv, rfl⟩
  rw [this, Set.ncard_image_of_injective _ ?_, Set.ncard_univ]
  · simp
  · intro x y h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (Prod.ext_iff.1 h1).2
    · exact absurd (Prod.ext_iff.1 h1).1 huv

lemma model_count (n m : ℕ) (τ : Equiv.Perm (Fin m)) (hτ : ∀ x, τ (τ x) = x) :
    (model n m τ hτ).numColorings = PP (fun _ _ : Fin n => τ) := by
  refine count_eq _ (fun v => ⟨fun x => ⟨(v, x), rfl⟩, fun p => p.1.2, fun _ => rfl, ?_⟩) _ ?_
  · rintro ⟨⟨a, b⟩, h⟩
    have h : a = v := h
    subst h; rfl
  · intro i j hij x y
    exact ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩

lemma dual_bdd (n m : ℕ) : BddAbove {k | ∃ (W : Type) (_ : Finite W)
    (K : DPCover (⊤ : SimpleGraph (Fin n)) W), K.IsFold m ∧ K.IsFull m ∧ k = K.numColorings} := by
  refine ⟨m ^ n, ?_⟩
  rintro k ⟨W, hW, K, h1, h2, rfl⟩
  obtain ⟨s, -, hs⟩ := cover_perm K h1 h2
  rw [hs]
  simpa using PP_le s

lemma exists_fpf (m : ℕ) (hm : Even m) :
    ∃ τ : Equiv.Perm (Fin m), (∀ x, τ (τ x) = x) ∧ ∀ x, τ x ≠ x := by
  refine ⟨Fin.revPerm, fun x => by simp, fun x h => ?_⟩
  obtain ⟨k, hk⟩ := hm
  have := congrArg Fin.val h
  simp only [Fin.revPerm_apply, Fin.val_rev] at this
  omega

theorem solution : Statement := by
  intro n hn
  refine no_poly (V := Fin n) (fun m => dualDP (⊤ : SimpleGraph (Fin n)) m) (M0 (Fin n)) ?_ ?_
  · intro m hm
    obtain ⟨τ, h1, h2⟩ := exists_fpf m hm
    have hF := ideal_count (V := Fin n) τ h1 h2
    rw [Fintype.card_fin] at hF
    rw [← hF, ← model_count n m τ h1]
    exact_mod_cast le_csSup (dual_bdd n m)
      ⟨_, inferInstance, model n m τ h1, model_fold n m τ h1, model_full n m τ h1, rfl⟩
  · intro m hM hodd
    have hne : {k | ∃ (W : Type) (_ : Finite W) (K : DPCover (⊤ : SimpleGraph (Fin n)) W),
        K.IsFold m ∧ K.IsFull m ∧ k = K.numColorings}.Nonempty :=
      ⟨_, _, inferInstance, model n m 1 (by simp), model_fold n m 1 _, model_full n m 1 _, rfl⟩
    obtain ⟨W, hW, K, h1, h2, h3⟩ := Nat.sSup_mem hne (dual_bdd n m)
    obtain ⟨s, hs, hc⟩ := cover_perm K h1 h2
    have := strict s hs (by simpa using hn) (by simpa using hodd) (by simpa using hM)
    rw [Fintype.card_fin] at this
    change ((sSup _ : ℕ) : ℤ) < _
    rw [h3, hc]
    exact this
end Swarm
