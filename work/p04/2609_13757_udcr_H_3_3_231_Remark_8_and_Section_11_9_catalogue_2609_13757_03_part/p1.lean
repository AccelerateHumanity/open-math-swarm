import Mathlib

namespace Swarm

/-! ## Definitions -/

/-- The Hamming graph `H(3,3)`: vertices `{0,1,2}^3`, two vertices adjacent iff they differ in
exactly one coordinate. -/
def H33 : SimpleGraph (Fin 3 → Fin 3) where
  Adj u v := hammingDist u v = 1
  symm := ⟨fun u v h => by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun u h => by simp at h⟩

section Defs

variable {V : Type*} (G : SimpleGraph V) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A faithful unit-distance realization: an injective map of the vertices such that two
vertices are at distance `1` iff they are adjacent. -/
def Faithful (p : V → E) : Prop :=
  Function.Injective p ∧ ∀ u v, dist (p u) (p v) = 1 ↔ G.Adj u v

/-- The closed straight segment that draws the edge `e`. -/
def edgeSegment (p : V → E) (e : Sym2 V) : Set E :=
  {x | ∃ a b, e = s(a, b) ∧ x ∈ segment ℝ (p a) (p b)}

/-- General position of a straight-line drawing: no vertex lies in the interior of a non-incident
edge, no two independent edges overlap in positive length (that is, they do not share two different
points), and no point other than a vertex lies on three different edges. -/
structure GeneralPosition (p : V → E) : Prop where
  vertex_off_edge : ∀ a b w, G.Adj a b → w ≠ a → w ≠ b → p w ∉ openSegment ℝ (p a) (p b)
  no_overlap : ∀ a b c d, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ¬ ∃ x y, x ≠ y ∧ x ∈ segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d) ∧
      y ∈ segment ℝ (p a) (p b) ∩ segment ℝ (p c) (p d)
  no_triple_point : ∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, ∀ e₃ ∈ G.edgeSet,
    e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
    ¬ ∃ x, x ∉ Set.range p ∧ x ∈ edgeSegment p e₁ ∧ x ∈ edgeSegment p e₂ ∧ x ∈ edgeSegment p e₃

/-- The segments `ab` and `cd` cross: their interiors have a common point and the segments are
not parallel (a transversal intersection of the interiors). -/
def Crosses (a b c d : E) : Prop :=
  (∃ x, x ∈ openSegment ℝ a b ∧ x ∈ openSegment ℝ c d) ∧ LinearIndependent ℝ ![b - a, d - c]

/-- The set of unordered pairs of independent (vertex-disjoint) edges of `G` that cross in the
straight-line drawing `p`. -/
def crossingPairs (p : V → E) : Set (Sym2 (Sym2 V)) :=
  {P | ∃ a b c d, P = s(s(a, b), s(c, d)) ∧ G.Adj a b ∧ G.Adj c d ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ Crosses (p a) (p b) (p c) (p d)}

/-- The number of crossings of a drawing, counted once per pair of edges. -/
noncomputable def crossings (p : V → E) : ℕ := (crossingPairs G p).ncard

/-- The unit-distance crossing number: the least number of crossings over all faithful
unit-distance realizations in the Euclidean plane that are in general position. -/
noncomputable def udcr : ℕ :=
  sInf {n | ∃ p : V → EuclideanSpace ℝ (Fin 2),
    Faithful G p ∧ GeneralPosition G p ∧ crossings G p = n}

end Defs

/-- The conjecture `udcr(H(3,3)) = 231` of H. C. Silva Filho, "The crossing number and the
unit-distance crossing number of the Hamming graphs H(d,3)", arXiv:2609.13757, Remark 8 and
Section 11.9: the least number of crossings over all faithful unit-distance drawings of `H(3,3)`
in general position in the plane is `231`. (The infimum of an empty set of naturals is `0`, so the
statement includes the existence of such a drawing.) -/
def Statement : Prop := udcr H33 = 231

/-! ## Invariance of the crossing number -/

abbrev Vt := Fin 3 → Fin 3

section Inv
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- No vertex on a closed non-incident edge. -/
def NI (p : Vt → E) : Prop :=
  ∀ a b w, H33.Adj a b → w ≠ a → w ≠ b → p w ∉ segment ℝ (p a) (p b)

def OK (p : Vt → E) : Prop := NI p → 231 ≤ crossings H33 p

lemma mem_openSegment_lin (L : E ≃ₗ[ℝ] F) (a b x : E) :
    L x ∈ openSegment ℝ (L a) (L b) ↔ x ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, h, e⟩
    exact ⟨s, t, hs, ht, h, L.injective (by simpa using e)⟩
  · rintro ⟨s, t, hs, ht, h, e⟩
    exact ⟨s, t, hs, ht, h, by simp [← e]⟩

lemma mem_segment_lin (L : E ≃ₗ[ℝ] F) (a b x : E) :
    L x ∈ segment ℝ (L a) (L b) ↔ x ∈ segment ℝ a b := by
  constructor
  · rintro ⟨s, t, hs, ht, h, e⟩
    exact ⟨s, t, hs, ht, h, L.injective (by simpa using e)⟩
  · rintro ⟨s, t, hs, ht, h, e⟩
    exact ⟨s, t, hs, ht, h, by simp [← e]⟩

lemma crosses_lin (L : E ≃ₗ[ℝ] F) (a b c d : E) :
    Crosses (L a) (L b) (L c) (L d) ↔ Crosses a b c d := by
  unfold Crosses
  apply and_congr
  · constructor
    · rintro ⟨x, h1, h2⟩
      refine ⟨L.symm x, ?_, ?_⟩
      · rw [← mem_openSegment_lin L]; simpa using h1
      · rw [← mem_openSegment_lin L]; simpa using h2
    · rintro ⟨x, h1, h2⟩
      exact ⟨L x, (mem_openSegment_lin L _ _ _).2 h1, (mem_openSegment_lin L _ _ _).2 h2⟩
  · rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
    refine forall_congr' fun s => forall_congr' fun t => ?_
    have : s • (L b - L a) + t • (L d - L c) = L (s • (b - a) + t • (d - c)) := by simp
    rw [this, map_eq_zero_iff L L.injective]

lemma crossings_congr {p : Vt → E} {q : Vt → F}
    (h : ∀ a b c d, H33.Adj a b → H33.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (Crosses (p a) (p b) (p c) (p d) ↔ Crosses (q a) (q b) (q c) (q d))) :
    crossings H33 p = crossings H33 q := by
  unfold crossings
  congr 1
  ext P
  constructor
  · rintro ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6, (h a b c d h1 h2 h3 h4 h5 h6).1 h7⟩
  · rintro ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6, (h a b c d h1 h2 h3 h4 h5 h6).2 h7⟩

lemma crossings_lin (L : E ≃ₗ[ℝ] F) (p : Vt → E) :
    crossings H33 (fun v => L (p v)) = crossings H33 p :=
  crossings_congr fun _ _ _ _ _ _ _ _ _ _ => crosses_lin L _ _ _ _

lemma NI_lin (L : E ≃ₗ[ℝ] F) (p : Vt → E) : NI (fun v => L (p v)) ↔ NI p := by
  unfold NI
  simp only [mem_segment_lin]

lemma OK_lin (L : E ≃ₗ[ℝ] F) (p : Vt → E) : OK (fun v => L (p v)) ↔ OK p := by
  unfold OK; rw [NI_lin, crossings_lin]

lemma mem_segment_tr (c a b x : E) : c + x ∈ segment ℝ (c + a) (c + b) ↔ x ∈ segment ℝ a b :=
  mem_segment_translate ℝ c

lemma mem_openSegment_tr (c a b x : E) :
    c + x ∈ openSegment ℝ (c + a) (c + b) ↔ x ∈ openSegment ℝ a b :=
  mem_openSegment_translate ℝ c

lemma crosses_tr (e a b c d : E) :
    Crosses (e + a) (e + b) (e + c) (e + d) ↔ Crosses a b c d := by
  unfold Crosses
  apply and_congr
  · constructor
    · rintro ⟨x, h1, h2⟩
      refine ⟨x - e, ?_, ?_⟩
      · rw [← mem_openSegment_tr e]; simpa using h1
      · rw [← mem_openSegment_tr e]; simpa using h2
    · rintro ⟨x, h1, h2⟩
      exact ⟨e + x, (mem_openSegment_tr _ _ _ _).2 h1, (mem_openSegment_tr _ _ _ _).2 h2⟩
  · simp

lemma OK_tr (e : E) (p : Vt → E) : OK (fun v => e + p v) ↔ OK p := by
  unfold OK NI
  simp only [mem_segment_tr]
  rw [crossings_congr (p := fun v => e + p v) (q := p)
    fun _ _ _ _ _ _ _ _ _ _ => crosses_tr e _ _ _ _]

lemma crossingPairs_aut (σ : Vt ≃ Vt) (hσ : ∀ a b, H33.Adj (σ a) (σ b) ↔ H33.Adj a b)
    (p : Vt → E) : crossingPairs H33 p =
      Sym2.map (Sym2.map σ) '' crossingPairs H33 (fun v => p (σ v)) := by
  ext P
  constructor
  · rintro ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨s(s(σ.symm a, σ.symm b), s(σ.symm c, σ.symm d)),
      ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← hσ]; simpa using h1
    · rw [← hσ]; simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6
    · simpa using h7
    · simp [e]
  · rintro ⟨_, ⟨a, b, c, d, rfl, h1, h2, h3, h4, h5, h6, h7⟩, rfl⟩
    exact ⟨σ a, σ b, σ c, σ d, by simp, (hσ _ _).2 h1, (hσ _ _).2 h2, by simpa using h3,
      by simpa using h4, by simpa using h5, by simpa using h6, h7⟩

lemma OK_aut (σ : Vt ≃ Vt) (hσ : ∀ a b, H33.Adj (σ a) (σ b) ↔ H33.Adj a b)
    (p : Vt → E) (h : OK (fun v => p (σ v))) : OK p := by
  intro hn
  have : crossings H33 p = crossings H33 (fun v => p (σ v)) := by
    unfold crossings
    rw [crossingPairs_aut σ hσ p]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective (Sym2.map.injective σ.injective))
  rw [this]
  exact h fun a b w h1 h2 h3 => hn _ _ _ ((hσ _ _).2 h1) (by simpa using h2) (by simpa using h3)

/-- Permuting the coordinates. -/
lemma OK_perm (π : Equiv.Perm (Fin 3)) (p : Vt → E) (h : OK (fun v => p (v ∘ π))) : OK p := by
  refine OK_aut (Equiv.arrowCongr π.symm (Equiv.refl _)) ?_ p h
  intro a b
  show hammingDist _ _ = 1 ↔ hammingDist _ _ = 1
  have : hammingDist (a ∘ π) (b ∘ π) = hammingDist a b := by
    unfold hammingDist
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i _ j _ hij; exact π.injective hij
    · intro j hj; exact ⟨π.symm j, by simpa using hj, by simp⟩
  exact this ▸ Iff.rfl

/-- Relabelling the values in each coordinate. -/
lemma OK_relabel (π : Fin 3 → Equiv.Perm (Fin 3)) (p : Vt → E)
    (h : OK (fun v => p (fun i => π i (v i)))) : OK p := by
  refine OK_aut (Equiv.piCongrRight π) ?_ p h
  intro a b
  show hammingDist _ _ = 1 ↔ hammingDist _ _ = 1
  have : hammingDist (fun i => π i (a i)) (fun i => π i (b i)) = hammingDist a b :=
    hammingDist_comp (fun i => π i) (fun i => (π i).injective)
  exact this ▸ Iff.rfl

end Inv
