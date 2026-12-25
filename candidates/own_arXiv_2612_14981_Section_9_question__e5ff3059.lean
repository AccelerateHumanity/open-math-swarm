import Mathlib

/-!
# Conjecture B of Beringer (strong kernel-perfectness of all subdivisions implies safety) is false

Source of the conjecture: T. Beringer, *Reference patterns of semantic paradoxes and the problem of
their graph-theoretic characterization*, dissertation, LMU Munich 2025, Conjecture 2.8.8
("If every subdivision of a digraph `G` is strongly kernel-perfect, then `G` is safe"), repeated as
open question (2) in Section 9 of Q. Zeng, *A Note on Dangerous Digraphs without Finitary Yablo
Minors*, arXiv:2612.14981.

The counterexample is the countable acyclic digraph `G0` of arXiv:2612.14981, Section 3.
* `G0_not_safe` : some Boolean network on `G0` has no fixed point (Theorem 4.2 of that paper).
* `subdivision_G0_stronglyKernelPerfect` : every subdigraph of every subdivision of `G0` has a
  kernel (new).  The kernel equations of such a subdigraph become a system in which every vertex is
  an infinite conjunction of conditions on single child fibres (`exists_solution`), and such
  systems are always solvable: all transfinite approximations of the set of solutions are
  nonempty, by an ultrafilter argument.
-/

namespace Swarm

open Filter

/-! ## The notions in the statement -/

/-- A *Boolean network* on a digraph `G` (possibly infinite): for every vertex `v` an arbitrary
Boolean function `f v` of the values at the out-neighbours of `v`, that is, at the vertices `w` such
that `(v, w)` is an arc. -/
def BooleanNetwork {V : Type*} (G : Digraph V) : Type _ :=
  (v : V) → ({w : V // G.Adj v w} → Bool) → Bool

/-- An assignment `x` of truth values to the vertices is a *fixed point* of the Boolean network `f`
if `x v = f v (x restricted to the out-neighbours of v)` for every vertex `v`. -/
def BooleanNetwork.IsFixedPoint {V : Type*} {G : Digraph V} (f : BooleanNetwork G)
    (x : V → Bool) : Prop :=
  ∀ v, x v = f v (fun w => x w)

/-- A *kernel* of a digraph `G` is a set `K` of vertices such that no arc joins two (not necessarily
distinct) members of `K` and every vertex outside `K` has an arc to some member of `K`. -/
def IsKernel {V : Type*} (G : Digraph V) (K : Set V) : Prop :=
  (∀ u ∈ K, ∀ v ∈ K, ¬ G.Adj u v) ∧ ∀ u, u ∉ K → ∃ v ∈ K, G.Adj u v

/-- A digraph `G` is *strongly kernel-perfect* if every subdigraph of `G` has a kernel.  A
subdigraph of `G` consists of any set `S` of vertices of `G` together with any set of arcs of `G`
between members of `S`, that is, of a digraph `H` on `S` all of whose arcs are arcs of `G`. -/
def IsStronglyKernelPerfect {V : Type*} (G : Digraph V) : Prop :=
  ∀ (S : Set V) (H : Digraph S), (∀ a b : S, H.Adj a b → G.Adj a b) → ∃ K : Set S, IsKernel H K

/-- The type of arcs of a digraph. -/
abbrev Arc {V : Type*} (G : Digraph V) : Type _ :=
  {e : V × V // G.Adj e.1 e.2}

/-- The vertices of the subdivision of `G` in which each arc `e` receives `n e` new vertices: the
old vertices `Sum.inl v`, and the new vertices `Sum.inr ⟨e, i⟩` with `e` an arc and `i < n e`. -/
abbrev SubdivisionVertex {V : Type*} (G : Digraph V) (n : Arc G → ℕ) : Type _ :=
  V ⊕ (Σ e : Arc G, Fin (n e))

/-- The vertices, in order, of the path which replaces the arc `e = (u, v)`: vertex number `0` is
`u`, the vertices number `1, …, n e` are the new vertices on `e`, and vertex number `n e + 1` is
`v`. -/
def pathVertex {V : Type*} (G : Digraph V) (n : Arc G → ℕ) (e : Arc G) :
    ℕ → SubdivisionVertex G n
  | 0 => Sum.inl e.1.1
  | i + 1 => if h : i < n e then Sum.inr ⟨e, ⟨i, h⟩⟩ else Sum.inl e.1.2

/-- The *subdivision* of the digraph `G` in which every arc `e = (u, v)` is replaced by a directed
path from `u` to `v` of length `n e + 1 ≥ 1`; the `n e` inner vertices of the path are new, and
different arcs have disjoint sets of inner vertices.  Every subdivision of `G` is of this form for a
unique `n`, up to the names of the new vertices (`n = 0` gives `G` itself). -/
def subdivision {V : Type*} (G : Digraph V) (n : Arc G → ℕ) : Digraph (SubdivisionVertex G n) where
  Adj a b := ∃ e : Arc G, ∃ i ≤ n e, a = pathVertex G n e i ∧ b = pathVertex G n e (i + 1)

/-- **Conjecture B** (T. Beringer, dissertation, LMU Munich 2025, Conjecture 2.8.8; open question (2)
in Section 9 of arXiv:2612.14981): if every subdivision of a digraph `G` is strongly kernel-perfect
(every subdigraph of it has a kernel), then `G` is safe, that is, every Boolean network on `G` has a
fixed point. -/
def Statement : Prop :=
  ∀ (V : Type) (G : Digraph V),
    (∀ n : Arc G → ℕ, IsStronglyKernelPerfect (subdivision G n)) →
      ∀ f : BooleanNetwork G, ∃ x : V → Bool, f.IsFixedPoint x

/-! ## The counterexample -/

/-- The digraph of arXiv:2612.14981, Section 3, formula (4).  Its vertices are the pairs `(s, k)`
of a finite sequence `s` of natural numbers and a natural number `k`; there is an arc from `(s, k)`
to `(t, j)` if and only if `t` is the extension of `s` by one more entry `i ≥ ⌊k / 2⌋`.  (Sequences
are written with the last entry first, so `i :: s` is the extension of `s` by the entry `i`.) -/
def G0 : Digraph (List ℕ × ℕ) where
  Adj a b := ∃ i, a.2 / 2 ≤ i ∧ b.1 = i :: a.1

/-! ### `G0` carries a Boolean network without fixed point (Theorem 4.2 of arXiv:2612.14981) -/

/-- Coding by tails (Lemma 4.1 of arXiv:2612.14981). -/
theorem exists_coding : ∃ (F : (ℕ → ℕ) → ℕ → Bool) (h : (ℕ → Bool) → ℕ),
    (∀ a b k, (∀ j, k / 2 ≤ j → a j = b j) → F a k = F b k) ∧ ∀ a, ∃ i, a i < h (F a) := by
  classical
  -- a choice of one representative in every class of eventual equality
  let S : Setoid (ℕ → ℕ) := Filter.germSetoid atTop ℕ
  let ρ : (ℕ → ℕ) → (ℕ → ℕ) := fun a => (Quotient.mk S a).out
  have hρ1 : ∀ a, ∀ᶠ j in atTop, ρ a j = a j := fun a => Quotient.mk_out (s := S) a
  have hρ2 : ∀ a b : ℕ → ℕ, (∀ᶠ j in atTop, a j = b j) → ρ a = ρ b := by
    intro a b hab
    have : Quotient.mk S a = Quotient.mk S b := Quotient.sound (s := S) hab
    simp only [ρ, this]
  -- an injective code of sequences of natural numbers by binary sequences
  let E : (ℕ → ℕ) → (ℕ → Bool) := fun b n => decide (b (Nat.unpair n).1 = (Nat.unpair n).2)
  have hE : Function.Injective E := by
    intro b c hbc
    funext i
    have h1 := congrFun hbc (Nat.pair i (b i))
    simp only [E, Nat.unpair_pair, decide_true] at h1
    exact (of_decide_eq_true h1.symm).symm
  let D : (ℕ → Bool) → (ℕ → ℕ) := Function.invFun E
  have hD : ∀ b, D (E b) = b := Function.leftInverse_invFun hE
  refine ⟨fun a k => if k % 2 = 0 then decide (a (k / 2) = ρ a (k / 2)) else E (ρ a) (k / 2),
    fun z => if hz : ∃ i, z (2 * i) = true then D (fun i => z (2 * i + 1)) (Nat.find hz) + 1 else 0,
    ?_, ?_⟩
  · intro a b k hab
    have h1 : ρ a = ρ b := hρ2 a b (eventually_atTop.2 ⟨k / 2, hab⟩)
    have h2 : a (k / 2) = b (k / 2) := hab _ le_rfl
    simp only [h1, h2]
  · intro a
    have e0 : ∀ i, (if (2 * i) % 2 = 0 then decide (a (2 * i / 2) = ρ a (2 * i / 2))
        else E (ρ a) (2 * i / 2)) = decide (a i = ρ a i) := by
      intro i
      have h1 : (2 * i) % 2 = 0 := by omega
      have h2 : 2 * i / 2 = i := by omega
      rw [if_pos h1, h2]
    have e1 : ∀ i, (if (2 * i + 1) % 2 = 0 then decide (a ((2 * i + 1) / 2) = ρ a ((2 * i + 1) / 2))
        else E (ρ a) ((2 * i + 1) / 2)) = E (ρ a) i := by
      intro i
      have h1 : ¬ (2 * i + 1) % 2 = 0 := by omega
      have h2 : (2 * i + 1) / 2 = i := by omega
      rw [if_neg h1, h2]
    have hz : ∃ i, (if (2 * i) % 2 = 0 then decide (a (2 * i / 2) = ρ a (2 * i / 2))
        else E (ρ a) (2 * i / 2)) = true := by
      obtain ⟨i, hi⟩ := (hρ1 a).exists
      exact ⟨i, by rw [e0]; exact decide_eq_true hi.symm⟩
    refine ⟨Nat.find hz, ?_⟩
    have h1 := Nat.find_spec hz
    rw [e0] at h1
    have h2 : a (Nat.find hz) = ρ a (Nat.find hz) := of_decide_eq_true h1
    have h3 : (fun i => (if (2 * i + 1) % 2 = 0 then
        decide (a ((2 * i + 1) / 2) = ρ a ((2 * i + 1) / 2))
        else E (ρ a) ((2 * i + 1) / 2))) = E (ρ a) := funext e1
    simp only [dif_pos hz]
    rw [h3, hD, ← h2]
    exact Nat.lt_succ_self _

/-- Theorem 4.2 of arXiv:2612.14981: a Boolean network without fixed point lives on `G0`. -/
theorem G0_not_safe : ∃ f : BooleanNetwork G0, ∀ x, ¬ f.IsFixedPoint x := by
  classical
  obtain ⟨F, h, hF, hh⟩ := exists_coding
  -- the network `x_s = F ((h (x_{s⌢i}))_i)`
  refine ⟨fun v y => F (fun i => if hi : v.2 / 2 ≤ i then
    h (fun j => y ⟨(i :: v.1, j), i, hi, rfl⟩) else 0) v.2, fun x hx => ?_⟩
  let N : List ℕ → ℕ := fun s => h (fun k => x (s, k))
  have key : ∀ s, (fun k => x (s, k)) = F (fun i => N (i :: s)) := by
    intro s
    funext k
    refine (hx (s, k)).trans (hF _ _ k ?_)
    intro j hj
    simp only [dif_pos hj]
    rfl
  have step : ∀ s, ∃ i, N (i :: s) < N s := by
    intro s
    obtain ⟨i, hi⟩ := hh (fun i => N (i :: s))
    rw [← key s] at hi
    exact ⟨i, hi⟩
  have descent : ∀ m s, N s = m → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s hs
      obtain ⟨i, hi⟩ := step s
      exact ih _ (hs ▸ hi) _ rfl
  exact descent _ [] rfl

/-! ### Conjunctive systems on the tree of fibres are solvable -/

/-- The transfinite approximations of the set of values at `s` of the solutions of the system
`x_s(k) = 1 ↔ ∀ i ≥ ⌊k/2⌋, x_{s⌢i} ∈ P s k i`. -/
noncomputable def approx (P : List ℕ → ℕ → ℕ → Set (ℕ → Bool)) (a : Ordinal.{0}) :
    List ℕ → Set (ℕ → Bool) :=
  fun s => {z | ∀ (b : Ordinal.{0}) (_ : b < a), ∃ y : ℕ → ℕ → Bool,
    (∀ i, y i ∈ approx P b (i :: s)) ∧ ∀ k, z k = true ↔ ∀ i, k / 2 ≤ i → y i ∈ P s k i}
termination_by a

theorem mem_approx (P : List ℕ → ℕ → ℕ → Set (ℕ → Bool)) (a : Ordinal.{0}) (s : List ℕ)
    (z : ℕ → Bool) : z ∈ approx P a s ↔ ∀ b < a, ∃ y : ℕ → ℕ → Bool,
      (∀ i, y i ∈ approx P b (i :: s)) ∧ ∀ k, z k = true ↔ ∀ i, k / 2 ≤ i → y i ∈ P s k i := by
  rw [approx]
  rfl

theorem approx_antitone (P : List ℕ → ℕ → ℕ → Set (ℕ → Bool)) {c b : Ordinal.{0}} (hcb : c ≤ b)
    (s : List ℕ) : approx P b s ⊆ approx P c s := by
  intro z hz
  rw [mem_approx] at hz ⊢
  exact fun d hd => hz d (hd.trans_le hcb)

/-- The heart of the matter: no approximation is empty. -/
theorem approx_nonempty (P : List ℕ → ℕ → ℕ → Set (ℕ → Bool)) (a : Ordinal.{0}) :
    ∀ s, (approx P a s).Nonempty := by
  classical
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    intro s
    by_cases hne : Nonempty (Set.Iio a)
    · choose e he using fun (b : Set.Iio a) (t : List ℕ) => ih b.1 b.2 t
      let U : Ultrafilter (Set.Iio a) := Ultrafilter.of atTop
      have hU : (U : Filter (Set.Iio a)) ≤ atTop := Ultrafilter.of_le _
      let D : ℕ → ℕ → Prop := fun k i => ∀ᶠ b in (U : Filter (Set.Iio a)), e b (i :: s) ∈ P s k i
      refine ⟨fun k => decide (∀ i, k / 2 ≤ i → D k i), ?_⟩
      rw [mem_approx]
      intro c hc
      have hsel : ∀ i, ∃ b : Set.Iio a, (⟨c, hc⟩ : Set.Iio a) ≤ b ∧
          ∀ k, k / 2 ≤ i → (e b (i :: s) ∈ P s k i ↔ D k i) := by
        intro i
        have h1 : ∀ᶠ b in (U : Filter (Set.Iio a)), (⟨c, hc⟩ : Set.Iio a) ≤ b :=
          hU (eventually_ge_atTop _)
        have hfin : {k : ℕ | k / 2 ≤ i}.Finite :=
          (Set.finite_lt_nat (2 * i + 2)).subset fun k hk => by
            simp only [Set.mem_setOf_eq] at hk ⊢
            omega
        have h2 : ∀ᶠ b in (U : Filter (Set.Iio a)), ∀ k ∈ {k : ℕ | k / 2 ≤ i},
            (e b (i :: s) ∈ P s k i ↔ D k i) := by
          rw [Filter.eventually_all_finite hfin]
          intro k _
          by_cases hD : D k i
          · exact hD.mono fun b hb => ⟨fun _ => hD, fun _ => hb⟩
          · have h3 : ∀ᶠ b in (U : Filter (Set.Iio a)), ¬ e b (i :: s) ∈ P s k i :=
              Ultrafilter.eventually_not.2 hD
            exact h3.mono fun b hb => ⟨fun h => absurd h hb, fun h => absurd h hD⟩
        obtain ⟨b, hb1, hb2⟩ := (h1.and h2).exists
        exact ⟨b, hb1, hb2⟩
      choose β hβ1 hβ2 using hsel
      refine ⟨fun i => e (β i) (i :: s),
        fun i => approx_antitone P (hβ1 i) _ (he (β i) (i :: s)), fun k => ?_⟩
      simp only [decide_eq_true_eq]
      exact forall_congr' fun i => forall_congr' fun hi => (hβ2 i k hi).symm
    · refine ⟨fun _ => true, ?_⟩
      rw [mem_approx]
      exact fun b hb => absurd ⟨⟨b, hb⟩⟩ hne

/-- Every system `x_s(k) = 1 ↔ ∀ i ≥ ⌊k/2⌋, x_{s⌢i} ∈ P s k i` has a solution. -/
theorem exists_solution (P : List ℕ → ℕ → ℕ → Set (ℕ → Bool)) :
    ∃ x : List ℕ → ℕ → Bool, ∀ s k, x s k = true ↔ ∀ i, k / 2 ≤ i → x (i :: s) ∈ P s k i := by
  classical
  obtain ⟨a, b, hab, hlt⟩ : ∃ a b : Ordinal.{0}, approx P a = approx P b ∧ a < b := by
    have h := not_injective_of_ordinal (approx P)
    simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, h, hne⟩ := h
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨a, b, h, h'⟩
    · exact ⟨b, a, h.symm, h'⟩
  have step : ∀ s, ∀ z ∈ approx P a s, ∃ y : ℕ → ℕ → Bool,
      (∀ i, y i ∈ approx P a (i :: s)) ∧ ∀ k, z k = true ↔ ∀ i, k / 2 ≤ i → y i ∈ P s k i := by
    intro s z hz
    have hz' : z ∈ approx P b s := by rw [← hab]; exact hz
    exact (mem_approx P b s z).1 hz' a hlt
  choose Y hY1 hY2 using step
  obtain ⟨z0, hz0⟩ := approx_nonempty P a []
  let g : (s : List ℕ) → {z // z ∈ approx P a s} := fun s =>
    List.rec (motive := fun s => {z // z ∈ approx P a s}) ⟨z0, hz0⟩
      (fun i s g => ⟨Y s g.1 g.2 i, hY1 s g.1 g.2 i⟩) s
  exact ⟨fun s => (g s).1, fun s k => hY2 s (g s).1 (g s).2 k⟩

/-! ### Every subdivision of `G0` is strongly kernel-perfect -/

/-- Propagation of a value backwards along a path with `L` inner vertices, some of whose arcs are
missing (`r m` says that the arc from vertex `m` to vertex `m + 1` is present). -/
theorem exists_path_values (L : ℕ) (r : ℕ → Prop) :
    ∃ φ : ℕ → Prop → Prop, (∀ t, φ (L + 1) t ↔ t) ∧
      ∀ m ≤ L, ∀ t, φ m t ↔ ¬ (r m ∧ φ (m + 1) t) := by
  let val : Prop → ℕ → Prop := fun t d =>
    Nat.rec (motive := fun _ => Prop) t (fun d ih => ¬ (r (L - d) ∧ ih)) d
  refine ⟨fun m t => val t (L + 1 - m), fun t => ?_, fun m hm t => ?_⟩
  · have h : L + 1 - (L + 1) = 0 := by omega
    simp only [h]
    exact Iff.rfl
  · have h1 : L + 1 - m = (L - m) + 1 := by omega
    have h2 : L + 1 - (m + 1) = L - m := by omega
    have h3 : L - (L - m) = m := by omega
    simp only [h1, h2]
    change ¬ (r (L - (L - m)) ∧ val t (L - m)) ↔ _
    rw [h3]

/-- Every subdigraph of every subdivision of `G0` has a kernel. -/
theorem subdivision_G0_stronglyKernelPerfect (n : Arc G0 → ℕ) :
    IsStronglyKernelPerfect (subdivision G0 n) := by
  classical
  intro S H hH
  -- the arcs of `H`, as a relation between all vertices of the subdivision
  let R : SubdivisionVertex G0 n → SubdivisionVertex G0 n → Prop := fun a b =>
    ∃ (ha : a ∈ S) (hb : b ∈ S), H.Adj ⟨a, ha⟩ ⟨b, hb⟩
  have hR : ∀ a b, R a b → (subdivision G0 n).Adj a b := by
    rintro a b ⟨ha, hb, hab⟩
    exact hH _ _ hab
  -- the values on the path of an arc, as functions of the value at its last vertex
  choose φ hφ1 hφ2 using fun e : Arc G0 =>
    exists_path_values (n e) (fun m => R (pathVertex G0 n e m) (pathVertex G0 n e (m + 1)))
  -- the resulting conjunctive system on the old vertices
  obtain ⟨x, hx⟩ := exists_solution fun s k i =>
    {y | ∀ (j : ℕ) (h : G0.Adj (s, k) (i :: s, j)),
      R (Sum.inl (s, k)) (pathVertex G0 n ⟨((s, k), (i :: s, j)), h⟩ 1) →
        ¬ φ ⟨((s, k), (i :: s, j)), h⟩ 1 (y j = true)}
  -- the values at all vertices
  let val : SubdivisionVertex G0 n → Prop :=
    Sum.elim (fun v => x v.1 v.2 = true) (fun p => φ p.1 (p.2 + 1) (x p.1.1.2.1 p.1.1.2.2 = true))
  have hnew : ∀ (e : Arc G0) (m : ℕ) (hm : m < n e),
      pathVertex G0 n e (m + 1) = Sum.inr ⟨e, ⟨m, hm⟩⟩ := by
    intro e m hm
    simp only [pathVertex, dif_pos hm]
  have hval : ∀ (e : Arc G0) (m : ℕ), m ≤ n e →
      (val (pathVertex G0 n e (m + 1)) ↔ φ e (m + 1) (x e.1.2.1 e.1.2.2 = true)) := by
    intro e m hm
    by_cases h : m < n e
    · rw [hnew e m h]
      exact Iff.rfl
    · have h' : m = n e := by omega
      subst h'
      have h2 : pathVertex G0 n e (n e + 1) = Sum.inl e.1.2 := by
        simp only [pathVertex, lt_irrefl, dite_false]
      rw [h2, hφ1]
      exact Iff.rfl
  -- the kernel equations
  have hker : ∀ a, val a ↔ ∀ b, R a b → ¬ val b := by
    rintro (⟨s, k⟩ | ⟨e, m, hm⟩)
    · constructor
      · intro ha b hab hb
        obtain ⟨e, m, hm, h1, h2⟩ := hR _ _ hab
        cases m with
        | succ m =>
          rw [hnew e m (by omega)] at h1
          cases h1
        | zero =>
          obtain ⟨⟨u, ⟨t, j⟩⟩, he⟩ := e
          have hu : (s, k) = u := Sum.inl.inj h1
          subst hu
          obtain ⟨i, hi, ht⟩ := he
          simp only at ht hi
          subst ht
          subst h2
          have h3 := (hx s k).1 ha i hi j ⟨i, hi, rfl⟩ hab
          exact h3 ((hval _ 0 (Nat.zero_le _)).1 hb)
      · intro h
        refine (hx s k).2 fun i _ j he hab hφ => ?_
        exact h _ hab ((hval ⟨((s, k), (i :: s, j)), he⟩ 0 (Nat.zero_le _)).2 hφ)
    · have h0 : val (Sum.inr ⟨e, ⟨m, hm⟩⟩) ↔ φ e (m + 1) (x e.1.2.1 e.1.2.2 = true) := Iff.rfl
      rw [h0, hφ2 e (m + 1) hm]
      constructor
      · intro ha b hab hb
        obtain ⟨e', m', hm', h1, h2⟩ := hR _ _ hab
        cases m' with
        | zero => cases h1
        | succ m' =>
          rw [hnew e' m' (by omega)] at h1
          cases h1
          subst h2
          refine ha ⟨?_, (hval e (m + 1) hm).1 hb⟩
          rw [hnew e m hm]
          exact hab
      · rintro h ⟨h1, h2⟩
        rw [hnew e m hm] at h1
        exact h _ h1 ((hval e (m + 1) hm).2 h2)
  refine ⟨{w | val w.1}, ?_, ?_⟩
  · intro u hu v hv huv
    exact (hker u.1).1 hu v.1 ⟨u.2, v.2, huv⟩ hv
  · intro u hu
    have h : ¬ ∀ b, R u.1 b → ¬ val b := fun h => hu ((hker u.1).2 h)
    push_neg at h
    obtain ⟨b, ⟨_, hb, hab⟩, hvb⟩ := h
    exact ⟨⟨b, hb⟩, hvb, hab⟩

/-! ### Conclusion -/

/-- `G0` has no directed cycle. -/
theorem G0_acyclic (v : List ℕ × ℕ) : ¬ Relation.TransGen G0.Adj v v := by
  have h : ∀ a b, Relation.TransGen G0.Adj a b → a.1.length < b.1.length := by
    intro a b hab
    induction hab with
    | single h =>
      obtain ⟨i, _, h⟩ := h
      rw [h]
      simp
    | tail _ h ih =>
      obtain ⟨i, _, h⟩ := h
      rw [h]
      simp only [List.length_cons]
      omega
  exact fun hv => lt_irrefl _ (h v v hv)

/-- The precise form of the counterexample: a countable acyclic digraph all of whose subdivisions
are strongly kernel-perfect, which carries a Boolean network without fixed point. -/
theorem counterexample : ∃ (V : Type) (G : Digraph V), Countable V ∧
    (∀ v, ¬ Relation.TransGen G.Adj v v) ∧
    (∀ n : Arc G → ℕ, IsStronglyKernelPerfect (subdivision G n)) ∧
    ∃ f : BooleanNetwork G, ∀ x, ¬ f.IsFixedPoint x :=
  ⟨List ℕ × ℕ, G0, inferInstance, G0_acyclic, subdivision_G0_stronglyKernelPerfect, G0_not_safe⟩

/-- Conjecture B is false. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨V, G, _, _, hG, f, hf⟩ := counterexample
  obtain ⟨x, hx⟩ := h V G hG f
  exact hf x hx

end Swarm
