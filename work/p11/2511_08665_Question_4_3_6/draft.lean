import Mathlib

/-!
Lin–Pierson, "Distinguishability and linear independence for H-chromatic
symmetric functions", arXiv:2511.08665, Question 4.3.6.

DRAFT: statement only; the proof (an explicit certificate, see writeup.md and
certificate.txt in the same folder) is still `sorry`.
-/

namespace Swarm

/-- A finite graph in which every vertex may carry (at most) one loop:
a symmetric adjacency relation; `Adj v v` means that `v` has a loop. -/
structure LoopedGraph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ u v, Adj u v → Adj v u

/-- A graph homomorphism `G → H` of looped graphs: a vertex map sending edges
(and loops) to edges (or loops).  Two adjacent vertices may have the same image
only if that image carries a loop. -/
def IsHom {V W : Type} (G : LoopedGraph V) (H : LoopedGraph W) (f : V → W) : Prop :=
  ∀ u v, G.Adj u v → H.Adj (f u) (f v)

/-- The type of a map `f : Fin n → Fin N`: the multiset of the nonzero fibre sizes. -/
def fibreType {n N : ℕ} (f : Fin n → Fin N) : Multiset ℕ :=
  ((Finset.univ : Finset (Fin N)).val.map (fun w => (Finset.univ.filter (fun v => f v = w)).card)).filter
    (fun k => k ≠ 0)

/-- `d_λ(G,H)`: the number of homomorphisms `G → H` of type `λ`. -/
noncomputable def homCount {n N : ℕ} (G : LoopedGraph (Fin n)) (H : LoopedGraph (Fin N))
    (lam : Nat.Partition n) : ℕ :=
  Nat.card {f : Fin n → Fin N // IsHom G H f ∧ fibreType f = lam.parts}

/-- The scalar `c_{λ,N} = r_1(λ)! r_2(λ)! ⋯ (N - ℓ(λ))!` with `m^N_λ = c_{λ,N} m_λ`,
where `r_i(λ)` is the number of parts of `λ` equal to `i`. -/
def scale (n N : ℕ) (lam : Nat.Partition n) : ℕ :=
  (lam.parts.toFinset.prod fun i => (lam.parts.count i).factorial) * (N - lam.parts.card).factorial

/-- The H-chromatic symmetric function `X_G^H = ∑_λ d_λ(G,H) m^{|V(H)|}_λ ∈ Λ^n`
(Eagles–Foley–Huang–Karangozishvili–Yu), recorded by its coordinates in the
monomial basis `(m_λ)_{λ ⊢ n}` of `Λ^n_ℚ`; this identifies `Λ^n_ℚ` with
`Nat.Partition n → ℚ`, so spanning `Λ^n` means spanning this coordinate space. -/
noncomputable def hcsf {n N : ℕ} (G : LoopedGraph (Fin n)) (H : LoopedGraph (Fin N)) :
    Nat.Partition n → ℚ :=
  fun lam => (homCount G H lam : ℚ) * (scale n N lam : ℚ)

/-- Lin–Pierson, arXiv:2511.08665, Question 4.3.6 (answered affirmatively):
for each `n = 8, 9, 10, 11` there is an `n`-vertex (looped) graph `G` and
looped graphs `H_λ` (`λ ⊢ n`, of any finite size, as in the paper's
Examples 4.3.2–4.3.5) such that the `X_G^{H_λ}` span `Λ^n`. -/
def Statement : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 11 →
    ∃ (G : LoopedGraph (Fin n)) (N : Nat.Partition n → ℕ)
      (H : ∀ lam : Nat.Partition n, LoopedGraph (Fin (N lam))),
      Submodule.span ℚ (Set.range fun lam => hcsf G (H lam)) = ⊤

theorem solution : Statement := by
  sorry

end Swarm
