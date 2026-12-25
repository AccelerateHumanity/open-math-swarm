import Mathlib

namespace Swarm

/-- The state reached from `q` by reading the word `w`, where `δ q a` is the state reached
from `q` under the letter `a`. -/
def run {Q A : Type} (δ : Q → A → Q) (q : Q) (w : List A) : Q := w.foldl δ q

/-- An automaton is synchronizing if some word sends all states to one state. -/
def IsSynchronizing {Q A : Type} (δ : Q → A → Q) : Prop :=
  ∃ (w : List A) (q₀ : Q), ∀ q, run δ q w = q₀

/-- An automaton is primitive if the only equivalence relations on the set of states that are
preserved by all letters are the equality and the total relation. -/
def IsPrimitive {Q A : Type} (δ : Q → A → Q) : Prop :=
  ∀ ρ : Setoid Q, (∀ (a : A) (p q : Q), ρ p q → ρ (δ p a) (δ q a)) → ρ = ⊥ ∨ ρ = ⊤

/-- The deficiency of a map `t : Q → Q` is `|Q| - |t(Q)|`. -/
noncomputable def deficiency {Q : Type} (t : Q → Q) : ℕ := Nat.card Q - (Set.range t).ncard

/-- The weakly connected component of the state `c` in the digraph with the arcs `q → t q`. -/
def component {Q : Type} (t : Q → Q) (c : Q) : Set Q :=
  {q | Relation.EqvGen (fun p p' => t p = p') c q}

/-- Condition (3) of the conjecture: there is one component (that of `c`) whose cycle has size at
most 2, and every other component is a cycle. The states on cycles are the periodic points of `t`,
the size of the cycle through a periodic point is its minimal period, and a component is a cycle
if and only if all its states are periodic. -/
def OneComponentShortCycle {Q : Type} (t : Q → Q) : Prop :=
  ∃ c : Q, (∃ r ∈ component t c, r ∈ Function.periodicPts t ∧ Function.minimalPeriod t r ≤ 2) ∧
    ∀ q, q ∉ component t c → component t q ⊆ Function.periodicPts t

/-- Conjecture 8 (strong variant) of I. Rystsov and M. Szykuła, "Primitive Automata that are
Synchronizing", arXiv:2307.01302: every primitive automaton in which each letter is permutational,
or has deficiency 1, or induces a transformation having one component with a cycle of size at most
2 while its other components are cycles, is synchronizing, unless all letters are permutational. -/
def Statement : Prop :=
  ∀ (Q A : Type) [Finite Q] [Finite A] [Nonempty A] (δ : Q → A → Q),
    IsPrimitive δ →
    (∀ a : A, Function.Bijective (fun q => δ q a) ∨ deficiency (fun q => δ q a) = 1 ∨
      OneComponentShortCycle (fun q => δ q a)) →
    ¬ (∀ a : A, Function.Bijective (fun q => δ q a)) →
    IsSynchronizing δ

section Core

variable {Q : Type}

/-- The maps obtained from the maps in `L` by composition. -/
inductive Gen (L : Set (Q → Q)) : (Q → Q) → Prop
  | one : Gen L id
  | of {f : Q → Q} (hf : f ∈ L) : Gen L f
  | comp {f g : Q → Q} (hf : Gen L f) (hg : Gen L g) : Gen L (f ∘ g)

lemma Gen.iter {L : Set (Q → Q)} {f : Q → Q} (hf : Gen L f) : ∀ n, Gen L (f^[n])
  | 0 => Gen.one
  | n + 1 => Gen.comp (Gen.iter hf n) hf

lemma map_pair (f : Q → Q) (p q : Q) : s(p, q).map f = s(f p, f q) := rfl

lemma map_comp' (f g : Q → Q) (A : Sym2 Q) : (A.map g).map f = A.map (f ∘ g) := by
  rw [Sym2.map_map]

/-- Elements of minimal rank in a set of maps. -/
def Mn (L : Set (Q → Q)) (m : Q → Q) : Prop :=
  Gen L m ∧ ∀ g, Gen L g → (Set.range m).ncard ≤ (Set.range g).ncard

variable [Finite Q] {L : Set (Q → Q)}

lemma Mn.left {m f : Q → Q} (h : Mn L m) (hf : Gen L f) : Mn L (f ∘ m) := by
  refine ⟨Gen.comp hf h.1, fun g hg => le_trans ?_ (h.2 g hg)⟩
  have : Set.range (f ∘ m) = f '' Set.range m := Set.range_comp f m
  rw [this]; exact Set.ncard_image_le (Set.toFinite _)

lemma Mn.right {m f : Q → Q} (h : Mn L m) (hf : Gen L f) : Mn L (m ∘ f) := by
  refine ⟨Gen.comp h.1 hf, fun g hg => le_trans ?_ (h.2 g hg)⟩
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩

lemma Mn.exists (L : Set (Q → Q)) : ∃ m, Mn L m := by
  obtain ⟨m, hm, h⟩ := Set.exists_min_image {g : Q → Q | Gen L g}
    (fun g => (Set.range g).ncard) (Set.toFinite _) ⟨id, Gen.one⟩
  exact ⟨m, hm, h⟩

lemma Mn.surj {m m' : Q → Q} (h : Mn L m) (h' : Mn L m') (q : Q) :
    ∃ p, m' (m p) = m' q := by
  have hs : Set.range (m' ∘ m) ⊆ Set.range m' := by rintro _ ⟨x, rfl⟩; exact ⟨m x, rfl⟩
  have he := Set.eq_of_subset_of_ncard_le hs (h'.2 _ (h'.right h.1).1) (Set.toFinite _)
  have : m' q ∈ Set.range (m' ∘ m) := he ▸ ⟨q, rfl⟩
  exact this

lemma Mn.inj {m m' : Q → Q} (h : Mn L m) (h' : Gen L m') {p q : Q}
    (e : m' (m p) = m' (m q)) : m p = m q := by
  have : (m' '' Set.range m).ncard = (Set.range m).ncard := by
    apply le_antisymm (Set.ncard_image_le (Set.toFinite _))
    have := h.2 _ (h.left h').1
    rwa [show Set.range (m' ∘ m) = m' '' Set.range m from Set.range_comp m' m] at this
  exact (Set.ncard_image_iff (Set.toFinite _)).1 this ⟨p, rfl⟩ ⟨q, rfl⟩ e

/-- Pairs that every map of minimal rank sends to the same pair. -/
def Sim (L : Set (Q → Q)) (A B : Sym2 Q) : Prop :=
  ∀ m, Mn L m → A.map m = B.map m

omit [Finite Q] in
lemma Sim.symm {A B : Sym2 Q} (h : Sim L A B) : Sim L B A := fun m hm => (h m hm).symm
omit [Finite Q] in
lemma Sim.trans {A B C : Sym2 Q} (h : Sim L A B) (h' : Sim L B C) : Sim L A C :=
  fun m hm => (h m hm).trans (h' m hm)

lemma Sim.map {A B : Sym2 Q} (h : Sim L A B) {f : Q → Q} (hf : Gen L f) :
    Sim L (A.map f) (B.map f) := by
  intro m hm
  have := h (m ∘ f) (hm.right hf)
  rw [map_comp', map_comp']; exact this

/-- No map of minimal rank merges the pair. -/
def Inc (L : Set (Q → Q)) (A : Sym2 Q) : Prop :=
  ∀ m, Mn L m → ¬ (A.map m).IsDiag

lemma Inc.map {A : Sym2 Q} (h : Inc L A) {f : Q → Q} (hf : Gen L f) :
    Inc L (A.map f) := by
  intro m hm
  have := h (m ∘ f) (hm.right hf)
  rw [map_comp']; exact this

omit [Finite Q] in
lemma Inc.sim {A B : Sym2 Q} (h : Inc L A) (h' : Sim L A B) : Inc L B := by
  intro m hm; rw [← h' m hm]; exact h m hm

/-- Unmerged pairs that have a different equivalent pair. -/
def W (L : Set (Q → Q)) (A : Sym2 Q) : Prop :=
  Inc L A ∧ ∃ B, B ≠ A ∧ Sim L A B

/-- What we use of a letter `a` of the remaining type: `e` is its idempotent power, `C` is the
component with the 2-cycle `{r, r'}`. -/
structure Bad (L : Set (Q → Q)) (a e : Q → Q) (C : Set Q) (r r' x y : Q) :
    Prop where
  ha : Gen L a
  pow : ∃ n, e = a^[n + 1]
  idem : ∀ q, e (e q) = e q
  out : ∀ q, q ∉ C → e q = q
  inn : ∀ q, q ∈ C → e q = r ∨ e q = r'
  hC : ∀ q, a q ∈ C ↔ q ∈ C
  hr : r ∈ C
  hr' : r' ∈ C
  ar : a r = r'
  ar' : a r' = r
  er : e r = r
  er' : e r' = r'
  inc : Inc L s(r, r')
  two : ∀ q ∈ C, ∀ m, Mn L m → m q = m r ∨ m q = m r'
  xC : x ∈ C
  yC : y ∈ C
  ex : e x ≠ x
  ey : e y ≠ y
  xy : x ≠ y
  sim : Sim L s(x, y) s(r, r')

variable {a e : Q → Q} {C : Set Q} {r r' x y : Q}

omit [Finite Q] in
lemma Bad.e_mem (h : Bad L a e C r r' x y) : Gen L e := by
  obtain ⟨n, hn⟩ := h.pow; rw [hn]; exact h.ha.iter _

omit [Finite Q] in
/-- An unmerged pair inside `C` is equivalent to `{r, r'}`. -/
lemma Bad.simC (h : Bad L a e C r r' x y) {p q : Q} (hp : p ∈ C) (hq : q ∈ C)
    (hi : Inc L s(p, q)) : Sim L s(p, q) s(r, r') := by
  intro m hm
  have h1 := hi m hm
  simp only [map_pair, Sym2.mk_isDiag_iff] at h1 ⊢
  rcases h.two p hp m hm with h2 | h2 <;> rcases h.two q hq m hm with h3 | h3 <;>
    simp_all [Sym2.eq_swap]

omit [Finite Q] in
lemma share (hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q) {p q q' : Q}
    (h : Sim L s(p, q) s(p, q')) : q = q' := by
  apply hst; intro m hm
  have := h m hm
  exact Sym2.congr_right.1 this

/-- Pairs in `W` that are not equivalent to `{r, r'}` are fixed by `e`. -/
lemma Bad.fix (hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q)
    (h : Bad L a e C r r' x y) {A : Sym2 Q} (hA : W L A) (hn : ¬ Sim L A s(r, r')) :
    ∀ p ∈ A, e p = p := by
  intro p hpA
  obtain ⟨q, rfl⟩ := hpA
  by_cases hp : p ∈ C
  swap
  · exact h.out p hp
  obtain ⟨hi, B, hBA, hs⟩ := hA
  have hq : q ∉ C := fun hq => hn (h.simC hp hq hi)
  have hiB := hi.sim hs
  have hse := hs.map h.e_mem
  have key : ∀ p' q', p' ∈ C → s(p', q') = B → e p = p := by
    intro p' q' hp' hB
    subst hB
    have hq' : q' ∉ C := fun hq' => hn (hs.trans (h.simC hp' hq' hiB))
    simp only [map_pair, h.out q hq, h.out q' hq'] at hse
    exfalso
    by_cases hee : e p = e p'
    · rw [hee] at hse
      have h1 := share hst hse
      subst h1
      have h2 : p = p' := by
        apply share hst (p := q)
        rw [Sym2.eq_swap, Sym2.eq_swap (a := q)]; exact hs
      exact hBA (by rw [h2])
    · have h3 : ∀ m, Mn L m → m q = m (e p') := by
        intro m hm
        have h4 := hse m hm
        have h5 := h.inc m hm
        simp only [map_pair, Sym2.mk_isDiag_iff] at h4 h5
        have h6 : m (e p) ≠ m (e p') := by
          rcases h.inn p hp with h7 | h7 <;> rcases h.inn p' hp' with h8 | h8 <;>
            first
              | exact absurd (h7.trans h8.symm) hee
              | (rw [h7, h8]; exact h5)
              | (rw [h7, h8]; exact fun h9 => h5 h9.symm)
        rcases Sym2.eq_iff.1 h4 with h7 | h7
        · exact absurd h7.1 h6
        · exact h7.2
      have h4 := hst _ _ h3
      rcases h.inn p' hp' with h8 | h8
      · exact hq (by rw [h4, h8]; exact h.hr)
      · exact hq (by rw [h4, h8]; exact h.hr')
  induction B using Sym2.ind with
  | _ p' q' =>
    by_cases hp' : p' ∈ C
    · exact key p' q' hp' rfl
    by_cases hq' : q' ∈ C
    · exact key q' p' hq' Sym2.eq_swap
    simp only [map_pair, h.out q hq, h.out q' hq', h.out p' hp'] at hse
    have h1 := hse.trans hs.symm
    apply share hst (p := q)
    rw [Sym2.eq_swap, Sym2.eq_swap (a := q)]; exact h1

omit [Finite Q] in
lemma map_eq_self {f : Q → Q} {A : Sym2 Q} (h : ∀ p ∈ A, f p = p) : A.map f = A := by
  induction A using Sym2.ind with
  | _ p q => rw [map_pair, h p (by simp), h q (by simp)]

omit [Finite Q] in
lemma Bad.simR (h : Bad L a e C r r' x y) : (s(r, r') : Sym2 Q).map a = s(r, r') := by
  rw [map_pair, h.ar, h.ar', Sym2.eq_swap]

omit [Finite Q] in
lemma Bad.W_R (h : Bad L a e C r r' x y) : W L s(r, r') := by
  refine ⟨h.inc, s(x, y), ?_, h.sim.symm⟩
  intro h1
  have : x ∈ (s(r, r') : Sym2 Q) := h1 ▸ (by simp)
  rcases Sym2.mem_iff.1 this with h2 | h2
  · exact h.ex (h2 ▸ h.er)
  · exact h.ex (h2 ▸ h.er')

/-- `W` is closed under a letter of the remaining type. -/
lemma Bad.W_map (hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q)
    (h : Bad L a e C r r' x y) {A : Sym2 Q} (hA : W L A) : W L (A.map a) := by
  obtain ⟨hi, B, hBA, hs⟩ := hA
  refine ⟨hi.map h.ha, ?_⟩
  by_cases hne : B.map a = A.map a
  swap
  · exact ⟨B.map a, hne, hs.map h.ha⟩
  have inj : ∀ p p', p ≠ p' → a p = a p' → p ∈ C := by
    intro p p' h1 h2
    by_contra hp
    have hp' : p' ∉ C := fun h3 => hp ((h.hC p).1 (h2 ▸ (h.hC p').2 h3))
    obtain ⟨n, hn⟩ := h.pow
    apply h1
    rw [← h.out p hp, ← h.out p' hp', hn, Function.iterate_succ_apply,
      Function.iterate_succ_apply, h2]
  have key : ∀ p q p' q', s(p, q) ≠ s(p', q') → Sim L s(p', q') s(p, q) → a p = a p' → a q = a q' →
      p' ∈ C ∧ q' ∈ C := by
    intro p q p' q' h1 h2 h3 h4
    have h5 : p ≠ p' := by
      rintro rfl; exact h1 (by rw [share hst h2])
    have h6 : q ≠ q' := by
      rintro rfl
      apply h1
      rw [Sym2.eq_swap, Sym2.eq_swap (a := p)] at h2
      rw [share hst h2]
    exact ⟨inj _ _ h5.symm h3.symm, inj _ _ h6.symm h4.symm⟩
  have hAR : Sim L A s(r, r') := by
    induction A using Sym2.ind with
    | _ p' q' =>
    induction B using Sym2.ind with
    | _ p q =>
      simp only [map_pair] at hne
      rcases Sym2.eq_iff.1 hne with h1 | h1
      · obtain ⟨h2, h3⟩ := key p q p' q' hBA hs h1.1 h1.2
        exact h.simC h2 h3 hi
      · obtain ⟨h2, h3⟩ := key q p p' q' (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap (a := q)])
          h1.2 h1.1
        exact h.simC h2 h3 hi
  have hAR' : Sim L (A.map a) s(r, r') := by
    have := hAR.map h.ha; rwa [h.simR] at this
  by_cases h1 : s(r, r') = A.map a
  · obtain ⟨_, B', h2, h3⟩ := h.W_R
    exact ⟨B', h1 ▸ h2, h1 ▸ h3⟩
  · exact ⟨_, h1, hAR'⟩

/-- On `W`, a letter of the remaining type is injective up to equivalence. -/
lemma Bad.W_inj (hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q)
    (h : Bad L a e C r r' x y) {A B : Sym2 Q} (hA : W L A) (hB : W L B)
    (hs : Sim L (A.map a) (B.map a)) : Sim L A B := by
  obtain ⟨n, hn⟩ := h.pow
  have he : ∀ D : Sym2 Q, D.map e = (D.map a).map (a^[n]) := by
    intro D; rw [map_comp', hn, Function.iterate_succ]
  have hse : Sim L (A.map e) (B.map e) := by
    rw [he, he]; exact hs.map (h.ha.iter n)
  have hR : (s(r, r') : Sym2 Q).map e = s(r, r') := by rw [map_pair, h.er, h.er']
  by_cases h1 : Sim L A s(r, r') <;> by_cases h2 : Sim L B s(r, r')
  · exact h1.trans h2.symm
  · have h3 := h1.map h.e_mem
    rw [hR] at h3
    rw [map_eq_self (h.fix hst hB h2)] at hse
    exact absurd (hse.symm.trans h3) h2
  · have h3 := h2.map h.e_mem
    rw [hR] at h3
    rw [map_eq_self (h.fix hst hA h1)] at hse
    exact absurd (hse.trans h3) h1
  · rwa [map_eq_self (h.fix hst hA h1), map_eq_self (h.fix hst hB h2)] at hse

/-- Every state in the image of a map of minimal rank is recurrent. -/
lemma recur (hcov : ∀ q, ∃ m, Mn L m ∧ ∃ p, m p = q) (q : Q) {f : Q → Q} (hf : Gen L f) :
    ∃ u, Gen L u ∧ u (f q) = q := by
  obtain ⟨m, hm, p, rfl⟩ := hcov q
  let g : Q → Q := m ∘ f
  have hg : Gen L g := Gen.comp hm.1 hf
  have hmaps : Set.MapsTo g (Set.range m) (Set.range m) := by
    rintro _ ⟨z, rfl⟩; exact ⟨f (m z), rfl⟩
  have hinj : Set.InjOn g (Set.range m) := by
    rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h; exact hm.inj hg h
  have hinj' : Function.Injective (hmaps.restrict g _ _) := hmaps.restrict_inj.2 hinj
  obtain ⟨n, hn, hper⟩ := Function.Injective.mem_periodicPts hinj' ⟨m p, p, rfl⟩
  have hval : ∀ (k : ℕ) (z : Set.range m), (((hmaps.restrict g _ _)^[k] z : Set.range m) : Q)
      = g^[k] z := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  have h1 := congrArg Subtype.val hper
  rw [hval] at h1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨g^[k] ∘ m, Gen.comp (hg.iter _) hm.1, ?_⟩
  rw [Function.iterate_succ_apply] at h1
  exact h1

/-- The main contradiction. -/
lemma core (hprim : ∀ ρ : Setoid Q, (∀ f ∈ L, ∀ p q, ρ p q → ρ (f p) (f q)) → ρ = ⊥ ∨ ρ = ⊤)
    (hinv : ∀ S : Set Q, (∀ f ∈ L, ∀ q ∈ S, f q ∈ S) → S.Subsingleton ∨ S = Set.univ)
    (hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q)
    (hcov : ∀ q, ∃ m, Mn L m ∧ ∃ p, m p = q)
    (hL : ∀ f ∈ L, Function.Bijective f ∨ ∃ e C r r' x y, Bad L f e C r r' x y)
    (h : Bad L a e C r r' x y) : False := by
  have hLM : ∀ f ∈ L, Gen L f := fun f hf => Gen.of hf
  have hWL : ∀ f ∈ L, ∀ A, W L A → W L (A.map f) := by
    intro f hf A hA
    rcases hL f hf with hb | ⟨e, C, r, r', x, y, hb⟩
    · obtain ⟨hi, B, h1, h2⟩ := hA
      exact ⟨hi.map (hLM f hf), B.map f, fun h3 => h1 (Sym2.map.injective hb.1 h3),
        h2.map (hLM f hf)⟩
    · exact hb.W_map hst hA
  have hWLi : ∀ f ∈ L, ∀ A B, W L A → W L B → Sim L (A.map f) (B.map f) → Sim L A B := by
    intro f hf A B hA hB hs
    rcases hL f hf with hb | ⟨e, C, r, r', x, y, hb⟩
    · have hfin : ∃ n, 0 < n ∧ (f^[n]) = id := by
        obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1
          (isOfFinOrder_of_finite (Equiv.ofBijective f hb))
        refine ⟨n, hn, ?_⟩
        have := congrArg (fun g : Equiv.Perm Q => (g : Q → Q)) h1
        simpa [Equiv.Perm.coe_pow] using this
      obtain ⟨n, hn, h1⟩ := hfin
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h2 : ∀ D : Sym2 Q, (D.map f).map (f^[k]) = D := by
        intro D
        rw [map_comp', ← Function.iterate_succ, h1, Sym2.map_id]; rfl
      have h3 := hs.map ((hLM f hf).iter k)
      rwa [h2, h2] at h3
    · exact hb.W_inj hst hA hB hs
  have hWM : ∀ f, Gen L f → (∀ A, W L A → W L (A.map f)) ∧
      ∀ A B, W L A → W L B → Sim L (A.map f) (B.map f) → Sim L A B := by
    intro f hf
    induction hf with
    | @of f h1 => exact ⟨hWL f h1, hWLi f h1⟩
    | one =>
      have : ∀ D : Sym2 Q, D.map (id : Q → Q) = D := fun D => by
        rw [Sym2.map_id]; rfl
      exact ⟨fun A hA => by rwa [this], fun A B _ _ h1 => by rwa [this, this] at h1⟩
    | @comp f g hf hg h1 h2 =>
      have : ∀ D : Sym2 Q, D.map (f ∘ g) = (D.map g).map f := fun D => by
        rw [map_comp']
      refine ⟨fun A hA => by rw [this]; exact h1.1 _ (h2.1 _ hA), fun A B hA hB h3 => ?_⟩
      rw [this, this] at h3
      exact h2.2 _ _ hA hB (h1.2 _ _ (h2.1 _ hA) (h2.1 _ hB) h3)
  -- states all of whose pairs in `W` are equivalent
  let Z : Set Q := {q | ∀ A B, W L A → W L B → q ∈ A → q ∈ B → Sim L A B}
  have hZ : ∀ f ∈ L, ∀ q ∈ Z, f q ∈ Z := by
    intro f hf q hq A B hA hB h1 h2
    obtain ⟨u, hu, h3⟩ := recur hcov q (hLM f hf)
    apply (hWM u hu).2 A B hA hB
    apply hq _ _ ((hWM u hu).1 A hA) ((hWM u hu).1 B hB)
    · exact Sym2.mem_map.2 ⟨_, h1, h3⟩
    · exact Sym2.mem_map.2 ⟨_, h2, h3⟩
  have hZe : ∀ z, e z ≠ z → z ∈ Z := by
    intro z hz
    have : ∀ A, W L A → z ∈ A → Sim L A s(r, r') := by
      intro A hA h1
      by_contra h2
      exact hz (h.fix hst hA h2 z h1)
    exact fun A B hA hB h1 h2 => (this A hA h1).trans (this B hB h2).symm
  have hZu : ∀ q, q ∈ Z := by
    rcases hinv Z hZ with h1 | h1
    · exact absurd (h1 (hZe x h.ex) (hZe y h.ey)) h.xy
    · intro q; rw [h1]; trivial
  have hWx : W L s(x, y) := by
    refine ⟨h.inc.sim h.sim.symm, s(r, r'), ?_, h.sim⟩
    intro h1
    have : x ∈ (s(r, r') : Sym2 Q) := h1 ▸ (by simp)
    rcases Sym2.mem_iff.1 this with h2 | h2
    · exact h.ex (h2 ▸ h.er)
    · exact h.ex (h2 ▸ h.er')
  let θ : Setoid Q :=
    { r := fun p q => p = q ∨ ∃ A B, W L A ∧ W L B ∧ Sim L A B ∧ p ∈ A ∧ q ∈ B
      iseqv := by
        refine ⟨fun p => Or.inl rfl, ?_, ?_⟩
        · rintro p q (h1 | ⟨A, B, hA, hB, hs, h1, h2⟩)
          · exact Or.inl h1.symm
          · exact Or.inr ⟨B, A, hB, hA, hs.symm, h2, h1⟩
        · rintro p q s (rfl | ⟨A, B, hA, hB, hs, h1, h2⟩) h3
          · exact h3
          · rcases h3 with rfl | ⟨A', B', hA', hB', hs', h1', h2'⟩
            · exact Or.inr ⟨A, B, hA, hB, hs, h1, h2⟩
            · exact Or.inr ⟨A, B', hA, hB', (hs.trans (hZu q _ _ hB hA' h2 h1')).trans hs', h1, h2'⟩ }
  have hxr : x ≠ r := fun h1 => h.ex (h1 ▸ h.er)
  have hall : ∀ q, ∀ m, Mn L m → m q = m r ∨ m q = m r' := by
    have hθ : θ = ⊤ := by
      refine (hprim θ ?_).resolve_left ?_
      · rintro f hf p q (h1 | ⟨A, B, hA, hB, hs, h1, h2⟩)
        · exact Or.inl (by rw [h1])
        · exact Or.inr ⟨_, _, hWL f hf A hA, hWL f hf B hB, hs.map (hLM f hf),
            Sym2.mem_map.2 ⟨_, h1, rfl⟩, Sym2.mem_map.2 ⟨_, h2, rfl⟩⟩
      · intro h1
        have h2 : θ x r := Or.inr ⟨_, _, hWx, h.W_R, h.sim, by simp, by simp⟩
        rw [h1] at h2
        exact hxr h2
    intro q m hm
    have h1 : θ q r := by rw [hθ]; trivial
    rcases h1 with rfl | ⟨A, B, hA, hB, hs, h1, h2⟩
    · exact Or.inl rfl
    · have h3 := hs.trans (hZu r _ _ hB h.W_R h2 (by simp))
      have h4 : m q ∈ A.map m := Sym2.mem_map.2 ⟨_, h1, rfl⟩
      rw [h3 m hm] at h4
      exact Sym2.mem_iff.1 h4
  have hsimR : ∀ p q, Inc L s(p, q) → Sim L s(p, q) s(r, r') := by
    intro p q hi m hm
    have h1 := hi m hm
    simp only [map_pair, Sym2.mk_isDiag_iff] at h1 ⊢
    rcases hall p m hm with h2 | h2 <;> rcases hall q m hm with h3 | h3
    · exact absurd (h2.trans h3.symm) h1
    · rw [h2, h3]
    · rw [h2, h3, Sym2.eq_swap]
    · exact absurd (h2.trans h3.symm) h1
  let η : Setoid Q :=
    { r := fun p q => p = q ∨ Inc L s(p, q)
      iseqv := by
        refine ⟨fun p => Or.inl rfl, ?_, ?_⟩
        · rintro p q (h1 | h1)
          · exact Or.inl h1.symm
          · exact Or.inr (by rwa [Sym2.eq_swap])
        · rintro p q s (rfl | h1) h3
          · exact h3
          · rcases h3 with rfl | h3
            · exact Or.inr h1
            · left
              apply share hst (p := q)
              rw [Sym2.eq_swap]
              exact (hsimR _ _ h1).trans (hsimR _ _ h3).symm }
  have hη : η = ⊤ := by
    refine (hprim η ?_).resolve_left ?_
    · rintro f hf p q (h1 | h1)
      · exact Or.inl (by rw [h1])
      · exact Or.inr (h1.map (hLM f hf))
    · intro h1
      have h2 : η x y := Or.inr hWx.1
      rw [h1] at h2
      exact h.xy h2
  have h1 : η r x := by rw [hη]; trivial
  rcases h1 with h1 | h1
  · exact hxr h1.symm
  · have h2 := share hst (hsimR _ _ h1)
    exact h.ex (h2 ▸ h.er')

/-- If all states but one in the image of a map of minimal rank are fixed by `e`,
so is the last one. -/
lemma one_moved (hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q) {m : Q → Q}
    (hm : Mn L m) (he : Gen L e) (p₀ : Q) (h : ∀ p, m p ≠ m p₀ → e (m p) = m p) :
    e (m p₀) = m p₀ := by
  apply hst
  intro m' hm'
  obtain ⟨p, hp⟩ := (hm.left he).surj hm' (m p₀)
  change m' (e (m p)) = _ at hp
  by_cases h1 : m p = m p₀
  · rw [← hp, h1]
  · rw [h p h1] at hp
    exact absurd (hm.inj hm'.1 hp) h1


lemma exists_idem (a : Q → Q) :
    ∃ n, ∀ q, (a^[n + 1]) ((a^[n + 1]) q) = (a^[n + 1]) q := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a^[n])
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  have h1 : ∀ k q, a^[i + k + (d + 1)] q = a^[i + k] q := by
    intro k q
    have h2 : a^[i] (a^[k] q) = a^[i + d + 1] (a^[k] q) := congrFun h _
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h2
    rw [h2, show i + k + (d + 1) = i + d + 1 + k by omega]
  have h3 : ∀ t k q, a^[i + k + t * (d + 1)] q = a^[i + k] q := by
    intro t
    induction t with
    | zero => intro k q; simp
    | succ t ih =>
      intro k q
      have := h1 (k + t * (d + 1)) q
      rw [← ih k q, show i + k + (t + 1) * (d + 1) = i + (k + t * (d + 1)) + (d + 1) by ring, this,
        add_assoc]
  refine ⟨i * d + i + d, fun q => ?_⟩
  rw [← Function.iterate_add_apply]
  have := h3 (i + 1) (i * d + d + 1) q
  rw [show i * d + i + d + 1 + (i * d + i + d + 1) = i + (i * d + d + 1) + (i + 1) * (d + 1) by ring,
    this, show i + (i * d + d + 1) = i * d + i + d + 1 by ring]

omit [Finite Q] in
lemma idem_iter {e : Q → Q} (h : ∀ q, e (e q) = e q) (k : ℕ) (q : Q) : e^[k + 1] q = e q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

/-- A letter that is not a permutation moves a state by its idempotent power. -/
lemma exists_moved {n : ℕ} (hb : ¬ Function.Bijective a) : ∃ t, a^[n + 1] t ≠ t := by
  by_contra hc
  push Not at hc
  have hs : Function.Surjective a := fun q => ⟨a^[n] q, by
    have := hc q; rwa [Function.iterate_succ_apply'] at this⟩
  exact hb ⟨Finite.injective_iff_surjective.2 hs, hs⟩

/-- No letter of deficiency 1. -/
lemma no_def_one (hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q)
    (hcov : ∀ q, ∃ m, Mn L m ∧ ∃ p, m p = q) (ha : Gen L a) (hd : deficiency a = 1) :
    False := by
  obtain ⟨n, hn⟩ := exists_idem a
  have hb : ¬ Function.Bijective a := by
    intro hb
    rw [deficiency, hb.2.range_eq, Set.ncard_univ] at hd
    omega
  obtain ⟨t, ht⟩ := exists_moved (n := n) hb
  have hcomm : ∀ q, a^[n + 1] (a q) = a (a^[n + 1] q) := fun q => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  obtain ⟨m, hm, p, rfl⟩ := hcov t
  let S : ℕ → Prop := fun i => ∀ p, a^[n + 1] (a^[i] (m p)) = a^[i] (m p)
  have hS : ∃ i, S i := ⟨n + 1, fun p => hn _⟩
  classical
  have h0 : Nat.find hS ≠ 0 := by
    intro h1
    have h2 := Nat.find_spec hS
    rw [h1] at h2
    exact ht (h2 p)
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hS = i + 1 := ⟨Nat.find hS - 1, by omega⟩
  have h1 : S (i + 1) := hi ▸ Nat.find_spec hS
  have h2 : ¬ S i := Nat.find_min hS (by omega)
  have hm' : Mn L (a^[i] ∘ m) := hm.left (ha.iter i)
  have h3 : ∀ p, a (a^[n + 1] ((a^[i] ∘ m) p)) = a ((a^[i] ∘ m) p) := by
    intro p
    rw [← hcomm]
    have := h1 p
    rw [Function.iterate_succ_apply' a i] at this
    exact this
  have h4 : ∃ p₀, a^[n + 1] ((a^[i] ∘ m) p₀) ≠ (a^[i] ∘ m) p₀ := by
    by_contra hc
    push Not at hc
    exact h2 hc
  obtain ⟨p₀, hp₀⟩ := h4
  apply hp₀
  refine one_moved hst hm' (ha.iter (n + 1)) p₀ ?_
  intro p hp
  by_contra hc
  have h5 := h3 p₀
  have h6 := h3 p
  generalize (a^[i] ∘ m) p₀ = u at *
  generalize (a^[i] ∘ m) p = v at *
  have h7 : Set.range a ⊆ a '' ({u, v}ᶜ : Set Q) := by
    rintro _ ⟨q, rfl⟩
    by_cases hq : q = u ∨ q = v
    · refine ⟨a^[n + 1] q, ?_, by rcases hq with rfl | rfl <;> assumption⟩
      intro h8
      have h9 := hn q
      rcases h8 with h8 | h8
      · rw [h8] at h9; exact hp₀ h9
      · rw [Set.mem_singleton_iff.1 h8] at h9; exact hc h9
    · exact ⟨q, by simpa using hq, rfl⟩
  have h8 := (Set.ncard_le_ncard h7 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have h9 := Set.ncard_add_ncard_compl ({u, v} : Set Q)
  rw [Set.ncard_pair (Ne.symm hp)] at h9
  rw [deficiency] at hd
  omega

/-- A non-permutational letter of type (3) in a counterexample has the properties `Bad`. -/
lemma make_bad (hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q)
    (hcov : ∀ q, ∃ m, Mn L m ∧ ∃ p, m p = q) (ha : Gen L a) (hb : ¬ Function.Bijective a)
    (hr : r ∈ C) (hrr : a (a r) = r) (hC : ∀ q, a q ∈ C ↔ q ∈ C)
    (hreach : ∀ q ∈ C, ∃ k, a^[k] q = r) (hper : ∀ q, q ∉ C → q ∈ Function.periodicPts a) :
    ∃ e C r r' x y, Bad L a e C r r' x y := by
  obtain ⟨n, hn⟩ := exists_idem a
  obtain ⟨t, ht⟩ := exists_moved (n := n) hb
  obtain ⟨e, he⟩ : ∃ e, e = a^[n + 1] := ⟨_, rfl⟩
  rw [← he] at hn ht
  have hem : Gen L e := he ▸ ha.iter _
  have hfix : ∀ q ∈ Function.periodicPts a, e q = q := by
    rintro q ⟨j, hj, h1⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [← idem_iter hn k q, he, ← Function.iterate_mul]
    exact h1.const_mul (n + 1)
  have hr2 : r ∈ Function.periodicPts a := ⟨2, by norm_num, hrr⟩
  have hr2' : a r ∈ Function.periodicPts a := ⟨2, by norm_num, congrArg a hrr⟩
  have horb : ∀ k, a^[k] r = r ∨ a^[k] r = a r := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · right; rw [h]
      · left; rw [h, hrr]
  have hinn : ∀ q ∈ C, e q = r ∨ e q = a r := by
    intro q hq
    obtain ⟨k, hk⟩ := hreach q hq
    rw [← idem_iter hn k q, he, ← Function.iterate_mul,
      show (n + 1) * (k + 1) = (n * k + n + 1) + k by ring, Function.iterate_add_apply, hk]
    exact horb _
  have hout : ∀ q, q ∉ C → e q = q := fun q hq => hfix q (hper q hq)
  -- the partner of a moved state
  have main : ∀ c, e c ≠ c → ∃ y, e y ≠ y ∧ y ≠ c ∧ r ≠ a r ∧ Inc L s(c, y) ∧
      Sim L s(c, y) s(r, a r) := by
    intro c hc
    have hcC : c ∈ C := by
      by_contra h; exact hc (hout c h)
    obtain ⟨m, hm, p₀, rfl⟩ := hcov c
    have h1 : ∃ p, m p ≠ m p₀ ∧ e (m p) ≠ m p := by
      by_contra h
      push Not at h
      exact hc (one_moved hst hm hem p₀ h)
    obtain ⟨p₁, h2, h3⟩ := h1
    have hyC : m p₁ ∈ C := by
      by_contra h; exact h3 (hout _ h)
    have h4 : e (m p₁) ≠ e (m p₀) := fun h => h2 (hm.inj hem h)
    have h5 : (e (m p₀) = r ∧ e (m p₁) = a r) ∨ (e (m p₀) = a r ∧ e (m p₁) = r) := by
      rcases hinn _ hcC with h | h <;> rcases hinn _ hyC with h' | h'
      · exact absurd (h'.trans h.symm) h4
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
      · exact absurd (h'.trans h.symm) h4
    have h6 : r ≠ a r := by
      rcases h5 with h | h
      · exact fun h' => h4 (h.2.trans (h'.symm.trans h.1.symm))
      · exact fun h' => h4 (h.2.trans (h'.trans h.1.symm))
    have hinc : Inc L s(m p₀, m p₁) := by
      intro m' hm' h
      rw [map_pair, Sym2.mk_isDiag_iff] at h
      exact h2 (hm.inj hm'.1 h).symm
    refine ⟨m p₁, h3, h2, h6, hinc, ?_⟩
    have hsee : (s(e (m p₀), e (m p₁)) : Sym2 Q) = s(r, a r) := by
      rcases h5 with h | h
      · rw [h.1, h.2]
      · rw [h.1, h.2, Sym2.eq_swap]
    rw [← hsee]
    intro m' hm'
    have hval : ∀ p, m p = m p₀ ∨ m p = m p₁ →
        m' (m p) = m' (e (m p₀)) ∨ m' (m p) = m' (e (m p₁)) := by
      intro p hp
      obtain ⟨s, hs⟩ := (hm.left hem).surj hm' (m p)
      change m' (e (m s)) = _ at hs
      by_cases hs0 : m s = m p₀
      · left; rw [← hs, hs0]
      by_cases hs1 : m s = m p₁
      · right; rw [← hs, hs1]
      exfalso
      have hsC : m s ∉ C := by
        intro hsC
        have h7 : ∀ z, m s ≠ m z → e (m s) ≠ e (m z) := fun z h h' => h (hm.inj hem h')
        have h8 := h7 _ hs0
        have h9 := h7 _ hs1
        rcases hinn _ hsC with h | h <;> rcases h5 with h' | h' <;>
          simp only [h, h'.1, h'.2, ne_eq, not_true_eq_false] at h8 h9
      rw [hout _ hsC] at hs
      have h7 := hm.inj hm'.1 hs
      rcases hp with hp | hp
      · exact hs0 (h7.trans hp)
      · exact hs1 (h7.trans hp)
    have h7 := hinc m' hm'
    rw [map_pair, Sym2.mk_isDiag_iff] at h7
    rw [map_pair, map_pair]
    rcases hval p₀ (Or.inl rfl) with h | h <;> rcases hval p₁ (Or.inr rfl) with h' | h'
    · exact absurd (h.trans h'.symm) h7
    · rw [h, h']
    · rw [h, h', Sym2.eq_swap]
    · exact absurd (h.trans h'.symm) h7
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := main t ht
  have htC : t ∈ C := by
    by_contra h; exact ht (hout t h)
  have hyC : y ∈ C := by
    by_contra h; exact h1 (hout y h)
  refine ⟨e, C, r, a r, t, y, ⟨ha, ⟨n, he⟩, hn, hout, hinn, hC, hr, (hC r).2 hr, rfl, hrr,
    hfix r hr2, hfix _ hr2', h4.sim h5, ?_, htC, hyC, ht, h1, h2.symm, h5⟩⟩
  intro q hq m hm
  by_cases hqe : e q = q
  · rcases hinn q hq with h | h
    · left; rw [← h, hqe]
    · right; rw [← h, hqe]
  · obtain ⟨z, _, _, _, _, h6⟩ := main q hqe
    have h7 : m q ∈ (s(q, z) : Sym2 Q).map m := Sym2.mem_map.2 ⟨q, by simp, rfl⟩
    rw [h6 m hm, map_pair] at h7
    exact Sym2.mem_iff.1 h7

end Core

section Final

variable {Q A : Type} (δ : Q → A → Q)

lemma run_append (q : Q) (v w : List A) : run δ q (v ++ w) = run δ (run δ q v) w := by
  simp [run]

lemma gen_word {f : Q → Q} (hf : Gen (Set.range fun a q => δ q a) f) :
    ∃ w, ∀ q, run δ q w = f q := by
  induction hf with
  | one => exact ⟨[], fun q => rfl⟩
  | of hf =>
    obtain ⟨a, rfl⟩ := hf
    exact ⟨[a], fun q => rfl⟩
  | comp hf hg h1 h2 =>
    obtain ⟨v, hv⟩ := h1
    obtain ⟨w, hw⟩ := h2
    exact ⟨w ++ v, fun q => by rw [run_append, hw, hv]; rfl⟩

lemma reach_iff {t : Q → Q} {r : Q} (hr : t (t r) = r) {p q : Q}
    (h : Relation.EqvGen (fun p p' => t p = p') p q) :
    (∃ k, t^[k] p = r) ↔ (∃ k, t^[k] q = r) := by
  induction h with
  | rel p q h =>
    subst h
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact ⟨1, by change p = r at hk; subst hk; exact hr⟩
      | succ k => exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, hk⟩
  | refl p => exact Iff.rfl
  | symm p q _ ih => exact ih.symm
  | trans p q s _ _ h1 h2 => exact h1.trans h2

end Final

/-- The strong variant holds. -/
theorem solution : Statement := by
  intro Q A _ _ _ δ hprim hlet hnp
  by_contra hns
  set L : Set (Q → Q) := Set.range fun a q => δ q a with hL
  have hprim' : ∀ ρ : Setoid Q, (∀ f ∈ L, ∀ p q, ρ p q → ρ (f p) (f q)) → ρ = ⊥ ∨ ρ = ⊤ :=
    fun ρ h => hprim ρ fun a p q hpq => h _ ⟨a, rfl⟩ p q hpq
  push Not at hnp
  obtain ⟨a₀, ha₀⟩ := hnp
  have hne : Nonempty Q := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ha₀ ⟨fun p => h.elim p, fun p => h.elim p⟩
  obtain ⟨q₀⟩ := hne
  have hconst : ∀ m, Mn L m → ¬ ∀ q, m q = m q₀ := by
    intro m hm h
    obtain ⟨w, hw⟩ := gen_word δ hm.1
    exact hns ⟨w, m q₀, fun q => by rw [hw, h]⟩
  obtain ⟨m₀, hm₀⟩ := Mn.exists L
  have hinv : ∀ S : Set Q, (∀ f ∈ L, ∀ q ∈ S, f q ∈ S) → S.Subsingleton ∨ S = Set.univ := by
    intro S hS
    let ρ : Setoid Q :=
      { r := fun p q => p = q ∨ (p ∈ S ∧ q ∈ S)
        iseqv := by
          refine ⟨fun p => Or.inl rfl, ?_, ?_⟩
          · rintro p q (h | h)
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          · rintro p q s (rfl | h) h'
            · exact h'
            · rcases h' with rfl | h'
              · exact Or.inr h
              · exact Or.inr ⟨h.1, h'.2⟩ }
    rcases hprim' ρ (by
      rintro f hf p q (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr ⟨hS f hf p h.1, hS f hf q h.2⟩) with h | h
    · left
      intro p hp q hq
      have h1 : ρ p q := Or.inr ⟨hp, hq⟩
      rw [h] at h1; exact h1
    · by_cases h2 : S.Subsingleton
      · exact Or.inl h2
      right
      rw [Set.not_subsingleton_iff] at h2
      obtain ⟨s, hs, s', hs', hss⟩ := h2
      ext q
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have h1 : ρ q s := by rw [h]; trivial
      rcases h1 with rfl | h1
      · exact hs
      · exact h1.1
  have hst : ∀ p q : Q, (∀ m, Mn L m → m p = m q) → p = q := by
    let ρ : Setoid Q :=
      { r := fun p q => ∀ m, Mn L m → m p = m q
        iseqv := ⟨fun p m _ => rfl, fun h m hm => (h m hm).symm,
          fun h h' m hm => (h m hm).trans (h' m hm)⟩ }
    rcases hprim' ρ (fun f hf p q h m hm => h (m ∘ f) (hm.right (Gen.of hf))) with h | h
    · intro p q hpq
      have h1 : ρ p q := hpq
      rw [h] at h1; exact h1
    · exfalso
      apply hconst m₀ hm₀
      intro q
      have h1 : ρ q q₀ := by rw [h]; trivial
      exact h1 m₀ hm₀
  have hcov : ∀ q, ∃ m, Mn L m ∧ ∃ p, m p = q := by
    rcases hinv {q | ∃ m, Mn L m ∧ ∃ p, m p = q} (by
      rintro f hf _ ⟨m, hm, p, rfl⟩
      exact ⟨f ∘ m, hm.left (Gen.of hf), p, rfl⟩) with h | h
    · exact absurd (fun q => h ⟨m₀, hm₀, q, rfl⟩ ⟨m₀, hm₀, q₀, rfl⟩) (hconst m₀ hm₀)
    · intro q
      have : q ∈ (Set.univ : Set Q) := trivial
      rw [← h] at this; exact this
  have hLb : ∀ f ∈ L, Function.Bijective f ∨ ∃ e C r r' x y, Bad L f e C r r' x y := by
    rintro _ ⟨a, rfl⟩
    by_cases hb : Function.Bijective (fun q => δ q a)
    · exact Or.inl hb
    right
    have hg : Gen L (fun q => δ q a) := Gen.of ⟨a, rfl⟩
    rcases hlet a with h | h | ⟨c, ⟨r, hrc, hrp, hr2⟩, hper⟩
    · exact absurd h hb
    · exact (no_def_one hst hcov hg h).elim
    · change Gen L (fun q => δ q a) at hg
      change ¬ Function.Bijective (fun q => δ q a) at hb
      change ∃ e C r r' x y, Bad L (fun q => δ q a) e C r r' x y
      clear hlet
      generalize (fun q => δ q a) = t at *
      have hrr : t (t r) = r := by
        have h1 := Function.minimalPeriod_pos_of_mem_periodicPts hrp
        have h2 := Function.iterate_minimalPeriod (f := t) (x := r)
        obtain h3 | h3 : Function.minimalPeriod t r = 1 ∨ Function.minimalPeriod t r = 2 := by
          omega
        · rw [h3] at h2
          have h4 : t r = r := h2
          rw [h4, h4]
        · rw [h3] at h2; exact h2
      refine make_bad (C := component t c) hst hcov hg hb hrc hrr ?_ ?_ ?_
      · intro q
        exact ⟨fun h => h.trans _ _ _ ((Relation.EqvGen.rel q (t q) rfl).symm _ _),
          fun h => h.trans _ _ _ (Relation.EqvGen.rel q (t q) rfl)⟩
      · intro q hq
        exact (reach_iff hrr ((Relation.EqvGen.symm _ _ hrc).trans _ _ _ hq)).1 ⟨0, rfl⟩
      · intro q hq
        exact hper q hq (Relation.EqvGen.refl q)
  rcases hLb _ ⟨a₀, rfl⟩ with h | ⟨e, C, r, r', x, y, h⟩
  · exact ha₀ h
  · exact core hprim' hinv hst hcov hLb h

end Swarm
