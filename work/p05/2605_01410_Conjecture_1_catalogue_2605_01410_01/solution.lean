import Mathlib

namespace Swarm

open Classical in
/-- A rotation system `π` of a graph `G`: for every vertex `v` a cyclic permutation of the edges
incident with `v`. An edge incident with `v` is represented by the dart (oriented edge) leaving `v`
along it, so `π` is a permutation of the darts whose cycles are exactly the sets of all darts
leaving a common vertex. -/
def RotationSystem {V : Type} (G : SimpleGraph V) : Type :=
  {π : Equiv.Perm G.Dart // ∀ d d' : G.Dart, π.SameCycle d d' ↔ d.fst = d'.fst}

/-- A signature `λ` of a graph `G`: a sign `+1` or `-1` for every edge. -/
abbrev Signature {V : Type} (G : SimpleGraph V) : Type := G.edgeSet → ℤˣ

/-- One step of the face traversal procedure (Mohar and Thomassen, *Graphs on Surfaces*) for the
combinatorial embedding `(π, λ)`. The state `(d, s)` means: we are at the vertex `d.fst`, about to
traverse the edge of `d` from `d.fst` to `d.snd`, with current local orientation `s`. Traversing the
edge multiplies the orientation by the sign of the edge; at `d.snd` we continue with the edge that
follows the edge of `d` in the rotation (orientation `+1`) or in the inverse rotation
(orientation `-1`). -/
def traverse {V : Type} {G : SimpleGraph V} (π : RotationSystem G) (l : Signature G)
    (x : G.Dart × ℤˣ) : G.Dart × ℤˣ :=
  ((π.1 ^ ((x.2 * l ⟨x.1.edge, x.1.edge_mem⟩ : ℤˣ) : ℤ)) x.1.symm,
    x.2 * l ⟨x.1.edge, x.1.edge_mem⟩)

/-- The states `x` and `y` lie on one (closed) facial walk, traversed in one fixed direction. -/
def SameWalk {V : Type} {G : SimpleGraph V} (π : RotationSystem G) (l : Signature G)
    (x y : G.Dart × ℤˣ) : Prop :=
  ∃ k : ℕ, (traverse π l)^[k] x = y

/-- `e` is a bad singular edge: some facial walk traverses `e` twice, in opposite directions. -/
def IsBadSingular {V : Type} {G : SimpleGraph V} (π : RotationSystem G) (l : Signature G)
    (e : G.edgeSet) : Prop :=
  ∃ x y : G.Dart × ℤˣ, x.1.edge = e ∧ y.1 = x.1.symm ∧ SameWalk π l x y

/-- `e` is a good singular edge: some facial walk traverses `e` twice, in the same direction
(two different states of the walk with the same dart). -/
def IsGoodSingular {V : Type} {G : SimpleGraph V} (π : RotationSystem G) (l : Signature G)
    (e : G.edgeSet) : Prop :=
  ∃ x y : G.Dart × ℤˣ, x.1.edge = e ∧ y.1 = x.1 ∧ x ≠ y ∧ SameWalk π l x y

/-- `e` is regular: it is not singular, i.e. no facial walk traverses it twice. -/
def IsRegularEdge {V : Type} {G : SimpleGraph V} (π : RotationSystem G) (l : Signature G)
    (e : G.edgeSet) : Prop :=
  ¬ IsBadSingular π l e ∧ ¬ IsGoodSingular π l e

/-- The expected number of edges with the property `P` in a random embedding `(π, λ)` of `G`,
where `(π, λ)` is uniform over all pairs of a rotation system and a signature. -/
noncomputable def expectedCount {V : Type} (G : SimpleGraph V)
    (P : RotationSystem G → Signature G → G.edgeSet → Prop) : ℚ :=
  (∑ᶠ p : RotationSystem G × Signature G, (Nat.card {e : G.edgeSet // P p.1 p.2 e} : ℚ)) /
    (Nat.card (RotationSystem G × Signature G) : ℚ)

/-- Conjecture 1 of B. Ghanbari and R. Šámal, *Facial diagrams and cycle double cover*,
arXiv:2605.01410: in a random embedding of a (connected) bridgeless cubic graph `G` with `m` edges,
(1) the expected number of bad singular edges is `m/3`,
(2) the expected number of good singular edges is `m/3`,
(3) the expected number of regular edges is `m/3`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v : V, (G.neighborSet v).ncard = 3) → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    expectedCount G IsBadSingular = (G.edgeSet.ncard : ℚ) / 3 ∧
    expectedCount G IsGoodSingular = (G.edgeSet.ncard : ℚ) / 3 ∧
    expectedCount G IsRegularEdge = (G.edgeSet.ncard : ℚ) / 3

/-! ### The counterexample `K₄` -/

/-- The complete graph on four vertices. -/
abbrev K : SimpleGraph (Fin 4) := ⊤

/-- One of the two cyclic orders of the three vertices other than `v` (`b` chooses which). -/
def nx (b : Bool) (v u : Fin 4) : Fin 4 :=
  let w := if u + 1 = v then u + 2 else u + 1
  let w' := if u = v + 1 then u + 2 else u + 3
  if b then w else w'

lemma nx_ne : ∀ b v u, u ≠ v → nx b v u ≠ v := by decide
lemma nx_inv : ∀ b v u, u ≠ v → nx (!b) v (nx b v u) = u := by decide
lemma nx_trans : ∀ b v u u', u ≠ v → u' ≠ v →
    u' = u ∨ u' = nx b v u ∨ u' = nx b v (nx b v u) := by decide

/-- Dart of `K₄`. -/
def dt (v u : Fin 4) (h : u ≠ v) : K.Dart := ⟨(v, u), by simpa using h.symm⟩

lemma dart_ne (d : K.Dart) : d.snd ≠ d.fst := d.adj.ne'

/-- The permutation of darts belonging to a choice of cyclic orders. -/
def rotPerm (r : Fin 4 → Bool) : Equiv.Perm K.Dart where
  toFun d := dt d.fst (nx (r d.fst) d.fst d.snd) (nx_ne _ _ _ (dart_ne d))
  invFun d := dt d.fst (nx (!(r d.fst)) d.fst d.snd) (nx_ne _ _ _ (dart_ne d))
  left_inv d := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext rfl (nx_inv _ _ _ (dart_ne d))
  right_inv d := by
    apply SimpleGraph.Dart.ext
    refine Prod.ext rfl ?_
    have := nx_inv (!(r d.fst)) _ _ (dart_ne d)
    simpa [dt] using this

lemma rotPerm_fst (r) (d : K.Dart) : (rotPerm r d).fst = d.fst := rfl

/-- The rotation system belonging to a choice of cyclic orders. -/
def rot (r : Fin 4 → Bool) : RotationSystem K := ⟨rotPerm r, by
  intro d d'
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have : ∀ n : ℕ, ((rotPerm r ^ n) d).fst = d.fst := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, rotPerm_fst, ih]
    rw [← hn, this]
  · intro h
    have h' : d'.snd ≠ d.fst := h ▸ dart_ne d'
    rcases nx_trans (r d.fst) d.fst d.snd d'.snd (dart_ne d) h' with h1 | h1 | h1
    · have : d' = d := SimpleGraph.Dart.ext _ _ (Prod.ext h.symm h1)
      rw [this]
    · have : d' = rotPerm r d := SimpleGraph.Dart.ext _ _ (Prod.ext h.symm h1)
      rw [this]
      exact ⟨1, by simp⟩
    · have : d' = rotPerm r (rotPerm r d) := SimpleGraph.Dart.ext _ _ (Prod.ext h.symm h1)
      rw [this]
      exact ⟨2, by simp [zpow_ofNat, pow_two]⟩⟩

lemma nx_bool : ∀ v u, u ≠ v → nx true v u ≠ nx false v u := by decide

lemma nx_class : ∀ v a b c d : Fin 4, 
    (let f : Fin 4 → Fin 4 := ![a, b, c, d]
     (∀ u, u ≠ v → f u ≠ v ∧ f u ≠ u) → (∀ u u', u ≠ v → u' ≠ v → f u = f u' → u = u') →
      ∃ t : Bool, ∀ u, u ≠ v → f u = nx t v u) := by decide +kernel

lemma rot_injective : Function.Injective rot := by
  intro r r' h
  funext v
  have hv : v + 1 ≠ v := by revert v; decide
  have h1 : rotPerm r (dt v (v+1) hv) = rotPerm r' (dt v (v+1) hv) := by
    have := congrArg Subtype.val h
    exact congrArg (fun p : Equiv.Perm K.Dart => p (dt v (v+1) hv)) this
  have h2 : nx (r v) v (v+1) = nx (r' v) v (v+1) :=
    congrArg (fun d : K.Dart => d.snd) h1
  have h3 := nx_bool v (v+1) hv
  cases hr : r v <;> cases hr' : r' v <;> simp_all

lemma rot_surjective : Function.Surjective rot := by
  rintro ⟨π, hπ⟩
  have tail : ∀ d, (π d).fst = d.fst := fun d => ((hπ d (π d)).1 ⟨1, by simp⟩).symm
  have nofix : ∀ d, π d ≠ d := by
    intro d hd
    have hne := nx_ne true _ _ (dart_ne d)
    obtain ⟨n, hn⟩ := ((hπ d (dt d.fst _ hne)).2 rfl).exists_nat_pow_eq
    have : (π ^ n) d = d := by
      have : Function.IsFixedPt π d := hd
      rw [Equiv.Perm.coe_pow]
      exact this.iterate n
    rw [this] at hn
    have h2 : d.snd = nx true d.fst d.snd := congrArg (fun d : K.Dart => d.snd) hn
    have : ∀ v u, u ≠ v → u ≠ nx true v u := by decide
    exact this _ _ (dart_ne d) h2
  have key : ∀ v : Fin 4, ∃ t : Bool, ∀ u (h : u ≠ v), (π (dt v u h)).snd = nx t v u := by
    intro v
    let f : Fin 4 → Fin 4 := fun u => if h : u ≠ v then (π (dt v u h)).snd else 0
    have hf : f = ![f 0, f 1, f 2, f 3] := by
      funext i; fin_cases i <;> rfl
    have hfu : ∀ u (h : u ≠ v), f u = (π (dt v u h)).snd := fun u h => by simp [f, h]
    have := nx_class v (f 0) (f 1) (f 2) (f 3)
    simp only [← hf] at this
    obtain ⟨t, ht⟩ := this (by
      intro u hu
      rw [hfu u hu]
      refine ⟨fun h => dart_ne (π (dt v u hu)) (h.trans (show v = (π (dt v u hu)).fst from (tail _).symm)), fun h => ?_⟩
      exact nofix (dt v u hu) (SimpleGraph.Dart.ext _ _ (Prod.ext (tail _) h))) (by
      intro u u' hu hu' h
      rw [hfu u hu, hfu u' hu'] at h
      have : π (dt v u hu) = π (dt v u' hu') :=
        SimpleGraph.Dart.ext _ _ (Prod.ext ((tail (dt v u hu)).trans (tail (dt v u' hu')).symm) h)
      exact congrArg (fun d : K.Dart => d.snd) (π.injective this))
    exact ⟨t, fun u h => (hfu u h).symm.trans (ht u h)⟩
  choose r hr using key
  refine ⟨r, Subtype.ext (Equiv.ext fun d => ?_)⟩
  exact SimpleGraph.Dart.ext _ _ (Prod.ext (tail d).symm (hr d.fst d.snd (dart_ne d)).symm)

/-- Number of the edge `uv`. -/
def ix (u v : Fin 4) : Fin 6 :=
  if u = v then 0 else
  if u = 0 ∨ v = 0 then (if u + v = 1 then 0 else if u + v = 2 then 1 else 2) else
  if u + v = 3 then 3 else if u + v = 0 then 4 else 5

lemma ix_symm : ∀ u v, ix u v = ix v u := by decide

/-- Number of an edge. -/
def idx : K.edgeSet → Fin 6 := fun e => Sym2.lift ⟨ix, ix_symm⟩ e.1

lemma ix_inj : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → ix a b = ix c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide
lemma ix_surj : ∀ i : Fin 6, ∃ a b : Fin 4, a ≠ b ∧ ix a b = i := by decide

lemma idx_bijective : Function.Bijective idx := by
  constructor
  · rintro ⟨e, he⟩ ⟨e', he'⟩ h
    induction e using Sym2.ind with | _ a b =>
    induction e' using Sym2.ind with | _ c d =>
    apply Subtype.ext
    have h1 : a ≠ b := by simpa using he
    have h2 : c ≠ d := by simpa using he'
    exact Sym2.eq_iff.2 (ix_inj a b c d h1 h2 h)
  · intro i
    obtain ⟨a, b, h, hi⟩ := ix_surj i
    exact ⟨⟨s(a, b), by simpa using h⟩, hi⟩

/-- Bit to sign. -/
def sg (b : Bool) : ℤˣ := if b then -1 else 1

lemma sg_bijective : Function.Bijective sg := by
  constructor
  · decide
  · decide

/-- The signature belonging to six bits. -/
def sig (l : Fin 6 → Bool) : Signature K := fun e => sg (l (idx e))

lemma sig_bijective : Function.Bijective sig := by
  constructor
  · intro l l' h
    funext i
    obtain ⟨e, rfl⟩ := idx_bijective.2 i
    exact sg_bijective.1 (congrFun h e)
  · intro s
    choose g hg using sg_bijective.2
    refine ⟨fun i => g (s ((Equiv.ofBijective idx idx_bijective).symm i)), ?_⟩
    funext e
    have : (Equiv.ofBijective idx idx_bijective).symm (idx e) = e :=
      (Equiv.ofBijective idx idx_bijective).symm_apply_apply e
    simp only [sig, hg, this]

/-! ### Concrete traversal -/

/-- Concrete states: tail, head, orientation bit. -/
abbrev St := Fin 4 × Fin 4 × Bool

/-- Concrete traversal step. -/
def stp (r : Fin 4 → Bool) (l : Fin 6 → Bool) (x : St) : St :=
  let s := xor x.2.2 (l (ix x.1 x.2.1))
  (x.2.1, nx (xor (r x.2.1) s) x.2.1 x.1, s)

/-- The state of the abstract traversal belonging to a concrete one. -/
def cd (x : K.Dart × ℤˣ) : St := (x.1.fst, x.1.snd, decide (x.2 = -1))

lemma cd_injective : Function.Injective cd := by
  rintro ⟨d, s⟩ ⟨d', s'⟩ h
  have h1 : d.fst = d'.fst := congrArg (fun x : St => x.1) h
  have h2 : d.snd = d'.snd := congrArg (fun x : St => x.2.1) h
  have h3 : decide (s = -1) = decide (s' = -1) := congrArg (fun x : St => x.2.2) h
  have : ∀ s s' : ℤˣ, decide (s = -1) = decide (s' = -1) → s = s' := by decide
  exact Prod.ext (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)) (this _ _ h3)

lemma sg_mul : ∀ (s : ℤˣ) (b : Bool), decide (s * sg b = -1) = xor (decide (s = -1)) b := by decide

lemma rot_zpow (r) (t : ℤˣ) (d : K.Dart) :
    (((rot r).1 ^ (t : ℤ)) d).fst = d.fst ∧
    (((rot r).1 ^ (t : ℤ)) d).snd = nx (xor (r d.fst) (decide (t = -1))) d.fst d.snd := by
  rcases Int.units_eq_one_or t with rfl | rfl
  · have : decide ((1 : ℤˣ) = -1) = false := by decide
    rw [this, Bool.xor_false]
    simp only [Units.val_one, zpow_one]
    exact ⟨rfl, rfl⟩
  · simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, decide_true, Bool.xor_true]
    exact ⟨rfl, rfl⟩

lemma cd_step (r l) (x : K.Dart × ℤˣ) : cd (traverse (rot r) (sig l) x) = stp r l (cd x) := by
  obtain ⟨d, s⟩ := x
  have hi : idx ⟨d.edge, d.edge_mem⟩ = ix d.fst d.snd := rfl
  have h := rot_zpow r (s * sig l ⟨d.edge, d.edge_mem⟩) d.symm
  have hs : decide (s * sig l ⟨d.edge, d.edge_mem⟩ = -1)
      = xor (decide (s = -1)) (l (ix d.fst d.snd)) := by
    rw [← hi]; exact sg_mul _ _
  rw [hs] at h
  exact Prod.ext h.1 (Prod.ext h.2 hs)

lemma cd_iter (r l) (k : ℕ) (x : K.Dart × ℤˣ) :
    cd ((traverse (rot r) (sig l))^[k] x) = (stp r l)^[k] (cd x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, cd_step]

/-- Follow the orbit from `y`; `some true` if a state on the dart `ba` is met, `some false` if the
orbit returns to `x` before that. -/
def go (r : Fin 4 → Bool) (l : Fin 6 → Bool) (a b : Fin 4) (x : St) : ℕ → St → Option Bool
  | 0, _ => none
  | n + 1, y =>
    if y.1 = b ∧ y.2.1 = a then some true else
    if stp r l y = x then some false else go r l a b x n (stp r l y)

lemma go_true (r l a b x) : ∀ n y, go r l a b x n y = some true →
    ∃ k, ((stp r l)^[k] y).1 = b ∧ ((stp r l)^[k] y).2.1 = a := by
  intro n
  induction n with
  | zero => intro y h; simp [go] at h
  | succ n ih =>
    intro y h
    rw [go] at h
    split_ifs at h with h1 h2
    · exact ⟨0, h1⟩
    · simp at h
    · obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k + 1, hk⟩

lemma go_false (r l a b x) : ∀ n y, go r l a b x n y = some false →
    ∃ p, 0 < p ∧ (stp r l)^[p] y = x ∧
      ∀ k < p, ¬ (((stp r l)^[k] y).1 = b ∧ ((stp r l)^[k] y).2.1 = a) := by
  intro n
  induction n with
  | zero => intro y h; simp [go] at h
  | succ n ih =>
    intro y h
    rw [go] at h
    split_ifs at h with h1 h2
    · refine ⟨1, one_pos, h2, fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      exact h1
    · obtain ⟨p, hp, hx, hk⟩ := ih _ h
      refine ⟨p + 1, by omega, hx, fun k hk' => ?_⟩
      cases k with
      | zero => exact h1
      | succ k => exact hk k (by omega)

lemma go_spec {r l a b x} {n : ℕ} {t : Bool} (h : go r l a b x n x = some t) :
    t = true ↔ ∃ k, ((stp r l)^[k] x).1 = b ∧ ((stp r l)^[k] x).2.1 = a := by
  cases t with
  | true => exact ⟨fun _ => go_true _ _ _ _ _ _ _ h, fun _ => rfl⟩
  | false =>
    obtain ⟨p, hp, hx, hk⟩ := go_false _ _ _ _ _ _ _ h
    refine ⟨fun h => by simp at h, fun ⟨k, h1⟩ => ?_⟩
    have hper : Function.IsPeriodicPt (stp r l) p x := hx
    rw [← hper.iterate_mod_apply k] at h1
    exact absurd h1 (hk _ (Nat.mod_lt _ hp))

/-- First end of the edge with number `i`. -/
def e1 : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
/-- Second end of the edge with number `i`. -/
def e2 : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- The four walks that start on edge `i`. -/
def four (r : Fin 4 → Bool) (l : Fin 6 → Bool) (i : Fin 6) : List (Option Bool) :=
  let a := e1 i
  let b := e2 i
  [go r l a b (a, b, false) 13 (a, b, false), go r l a b (a, b, true) 13 (a, b, true),
   go r l b a (b, a, false) 13 (b, a, false), go r l b a (b, a, true) 13 (b, a, true)]

/-- Concrete test for bad singular edges. -/
def badC (r : Fin 4 → Bool) (l : Fin 6 → Bool) (i : Fin 6) : Bool := (four r l i).any (· == some true)

/-- Bits of a number. -/
def bits (n k : ℕ) : Fin n → Bool := fun i => k.testBit i

/-- All walks in the test close up within the fuel. -/
def Closed (r : Fin 4 → Bool) (l : Fin 6 → Bool) : Prop :=
  ∀ i, ((four r l i).all (·.isSome)) = true

lemma e_ix : ∀ i, e1 i ≠ e2 i ∧ ix (e1 i) (e2 i) = i := by decide

lemma badC_iff (r l) (h : Closed r l) (i : Fin 6) : badC r l i = true ↔
    ∃ a b : Fin 4, a ≠ b ∧ ix a b = i ∧ ∃ s : Bool, ∃ k,
      ((stp r l)^[k] (a, b, s)).1 = b ∧ ((stp r l)^[k] (a, b, s)).2.1 = a := by
  have hc := h i
  simp only [four, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Option.isSome_iff_exists] at hc
  obtain ⟨⟨t1, h1⟩, ⟨t2, h2⟩, ⟨t3, h3⟩, ⟨t4, h4⟩⟩ := hc
  have key : badC r l i = true ↔ (t1 = true ∨ t2 = true ∨ t3 = true ∨ t4 = true) := by
    simp only [badC, four, h1, h2, h3, h4]
    cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> decide
  rw [key, go_spec h1, go_spec h2, go_spec h3, go_spec h4]
  obtain ⟨hne, hix⟩ := e_ix i
  constructor
  · rintro (h | h | h | h)
    · exact ⟨_, _, hne, hix, _, h⟩
    · exact ⟨_, _, hne, hix, _, h⟩
    · exact ⟨_, _, hne.symm, (ix_symm _ _).trans hix, _, h⟩
    · exact ⟨_, _, hne.symm, (ix_symm _ _).trans hix, _, h⟩
  · rintro ⟨a, b, hab, hi, s, hk⟩
    rcases ix_inj a b _ _ hab hne (hi.trans hix.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases s
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
    · cases s
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr hk))

lemma bits6_bijective : Function.Bijective (fun k : Fin 64 => bits 6 k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, by simp⟩

/-- The effect of local changes of rotation on the signature. -/
def flip (r : Fin 4 → Bool) (l : Fin 6 → Bool) : Fin 6 → Bool :=
  fun i => xor (l i) (xor (r (e1 i)) (r (e2 i)))

lemma flip_ix (r l) (a b : Fin 4) (h : a ≠ b) :
    flip r l (ix a b) = xor (l (ix a b)) (xor (r a) (r b)) := by
  obtain ⟨hne, hix⟩ := e_ix (ix a b)
  unfold flip
  rcases ix_inj _ _ _ _ hne h hix with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Bool.xor_comm (r b)]

lemma flip_involutive (r) : Function.Involutive (flip r) := by
  intro l
  funext i
  simp only [flip]
  cases l i <;> cases r (e1 i) <;> cases r (e2 i) <;> rfl

/-- The all-`false` choice of rotations. -/
def r0 : Fin 4 → Bool := fun _ => false

/-- Change of local orientations. -/
def ph (r : Fin 4 → Bool) (x : St) : St := (x.1, x.2.1, xor x.2.2 (r x.1))

lemma ph_step (r l) (x : St) (h : x.1 ≠ x.2.1) :
    ph r (stp r l x) = stp r0 (flip r l) (ph r x) := by
  obtain ⟨a, b, s⟩ := x
  simp only [stp, ph, r0]
  rw [flip_ix r l a b h]
  generalize l (ix a b) = u
  generalize r a = p
  generalize r b = q
  cases s <;> cases u <;> cases p <;> cases q <;> rfl

lemma stp_ne (r l) (x : St) (h : x.1 ≠ x.2.1) : (stp r l x).1 ≠ (stp r l x).2.1 :=
  (nx_ne _ _ _ h).symm

lemma ph_iter (r l) (k : ℕ) (x : St) (h : x.1 ≠ x.2.1) :
    ph r ((stp r l)^[k] x) = (stp r0 (flip r l))^[k] (ph r x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih _ (stp_ne r l x h),
      ph_step r l x h]

/-- The concrete meaning of a bad singular edge. -/
def Bd (r : Fin 4 → Bool) (l : Fin 6 → Bool) (i : Fin 6) : Prop :=
  ∃ a b : Fin 4, a ≠ b ∧ ix a b = i ∧ ∃ s : Bool, ∃ k,
      ((stp r l)^[k] (a, b, s)).1 = b ∧ ((stp r l)^[k] (a, b, s)).2.1 = a

lemma bad_iff (r l) (e : K.edgeSet) :
    IsBadSingular (rot r) (sig l) e ↔ Bd r l (idx e) := by
  constructor
  · rintro ⟨x, y, hx, hy, k, hk⟩
    have hc := cd_iter r l k x
    rw [hk] at hc
    refine ⟨x.1.fst, x.1.snd, (dart_ne x.1).symm, ?_, decide (x.2 = -1), k, ?_⟩
    · have : idx e = idx ⟨x.1.edge, x.1.edge_mem⟩ := congrArg idx (Subtype.ext hx.symm)
      rw [this]; rfl
    · change ((stp r l)^[k] (cd x)).1 = _ ∧ ((stp r l)^[k] (cd x)).2.1 = _
      rw [← hc]
      change y.1.fst = _ ∧ y.1.snd = _
      rw [hy]
      exact ⟨rfl, rfl⟩
  · rintro ⟨a, b, hab, hi, s, k, hk⟩
    have hcd : cd (dt a b hab.symm, sg s) = (a, b, s) := by
      have : ∀ s, decide (sg s = -1) = s := by decide
      exact Prod.ext rfl (Prod.ext rfl (this s))
    rw [← hcd, ← cd_iter] at hk
    refine ⟨(dt a b hab.symm, sg s), _, ?_, ?_, k, rfl⟩
    · have : idx ⟨(dt a b hab.symm).edge, (dt a b hab.symm).edge_mem⟩ = idx e := hi
      exact congrArg Subtype.val (idx_bijective.1 this)
    · exact SimpleGraph.Dart.ext _ _ (Prod.ext hk.1 hk.2)

lemma Bd_flip (r l i) : Bd r l i ↔ Bd r0 (flip r l) i := by
  constructor
  · rintro ⟨a, b, hab, hi, s, k, hk⟩
    refine ⟨a, b, hab, hi, xor s (r a), k, ?_⟩
    have := ph_iter r l k (a, b, s) hab
    change _ = (stp r0 (flip r l))^[k] (a, b, xor s (r a)) at this
    rw [← this]
    exact hk
  · rintro ⟨a, b, hab, hi, s, k, hk⟩
    refine ⟨a, b, hab, hi, xor s (r a), k, ?_⟩
    have := ph_iter r l k (a, b, xor s (r a)) hab
    have h2 : ph r (a, b, xor s (r a)) = (a, b, s) := by
      simp only [ph, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [h2] at this
    rw [← this] at hk
    exact hk

lemma all_closed : ∀ j : Fin 64, Closed r0 (bits 6 j) := by
  unfold Closed
  decide +kernel

lemma closed0 (l) : Closed r0 l := by
  obtain ⟨j, rfl⟩ := bits6_bijective.2 l
  exact all_closed j

lemma total : (∑ j : Fin 64,
    (Finset.univ.filter fun i => badC r0 (bits 6 j) i = true).card) = 108 := by
  decide +kernel

lemma card_bad (r l) :
    Nat.card {e : K.edgeSet // IsBadSingular (rot r) (sig l) e} =
      (Finset.univ.filter fun i => badC r0 (flip r l) i = true).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.ofBijective idx idx_bijective).subtypeEquiv fun e =>
    (bad_iff r l e).trans ((Bd_flip r l _).trans (badC_iff r0 _ (closed0 _) _).symm))

lemma total' (r) : (∑ l : Fin 6 → Bool,
    (Finset.univ.filter fun i => badC r0 (flip r l) i = true).card) = 108 := by
  rw [← total, (flip_involutive r).bijective.sum_comp
    (fun l => (Finset.univ.filter fun i => badC r0 l i = true).card)]
  exact (bits6_bijective.sum_comp
    (fun l => (Finset.univ.filter fun i => badC r0 l i = true).card)).symm

/-- All embeddings of `K₄`, numbered. -/
noncomputable def emb : (Fin 4 → Bool) × (Fin 6 → Bool) ≃ RotationSystem K × Signature K :=
  (Equiv.ofBijective rot ⟨rot_injective, rot_surjective⟩).prodCongr
    (Equiv.ofBijective sig sig_bijective)

/-- In a random embedding of `K₄` the expected number of bad singular edges is `27/16`. -/
theorem expected_bad_K4 : expectedCount K IsBadSingular = 27 / 16 := by
  unfold expectedCount
  rw [← finsum_comp_equiv emb, finsum_eq_sum_of_fintype, ← Nat.card_congr emb]
  have h : ∀ p : (Fin 4 → Bool) × (Fin 6 → Bool),
      (Nat.card {e : K.edgeSet // IsBadSingular (emb p).1 (emb p).2 e} : ℚ) =
      ((Finset.univ.filter fun i => badC r0 (flip p.1 p.2) i = true).card : ℚ) :=
    fun p => congrArg Nat.cast (card_bad p.1 p.2)
  have ht : ∀ r, (∑ l : Fin 6 → Bool,
      ((Finset.univ.filter fun i => badC r0 (flip r l) i = true).card : ℚ)) = 108 := by
    intro r
    exact_mod_cast total' r
  rw [Finset.sum_congr rfl fun p _ => h p, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun r _ => ht r]
  simp
  norm_num

lemma K_edges : K.edgeSet.ncard = 6 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective idx idx_bijective)]
  simp

lemma K_cubic (v : Fin 4) : (K.neighborSet v).ncard = 3 := by
  have : K.neighborSet v = ((Finset.univ.filter fun u => v ≠ u : Finset (Fin 4)) : Set (Fin 4)) := by
    ext u; simp
  rw [this, Set.ncard_coe_finset]
  revert v; decide

lemma K_bridgeless : ∀ e ∈ K.edgeSet, ¬ K.IsBridge e := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := by simpa using he
  have : ∀ a b : Fin 4, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := this a b hab
  intro hb
  rw [SimpleGraph.isBridge_iff] at hb
  apply hb
  have h1 : (K \ SimpleGraph.fromEdgeSet {s(a, b)}).Adj a c := by
    simp [hca, hcb, hca.symm, hab]
  have h2 : (K \ SimpleGraph.fromEdgeSet {s(a, b)}).Adj c b := by
    simp [hca, hcb, hab]
  exact h1.reachable.trans h2.reachable

/-- Conjecture 1 is false: it fails for `K₄`, where the expected number of bad singular edges is
`27/16` and not `6/3 = 2`. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := (h (Fin 4) K SimpleGraph.connected_top K_cubic K_bridgeless).1
  rw [expected_bad_K4, K_edges] at h1
  norm_num at h1

end Swarm
