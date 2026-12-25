# writes solution.lean: adjacency lists come from the group definition
from verify import V,adj,d,idx,n,bad,S
rows=[sum(1<<idx[w] for w in adj[v]) for v in V]
D=[int("".join(str(d[u][w]) for w in reversed(V)),8) for u in V]
a,u,v=[b for b in bad if b[0]==2][0]
print(a,idx[u],idx[v],n(a,u,v),n(a,v,u))
open("solution.lean","w").write(f'''import Mathlib

namespace Swarm

/-- `nCount G a u v` is the number `n_a(u,v)` of vertices `x` of the finite graph `G` with
`d(x,u) < a + d(x,v)`, where `d` is the graph distance and `a` is an integer. -/
noncomputable def nCount {{V : Type}} [Fintype V] (G : SimpleGraph V) (a : ℤ) (u v : V) : ℕ :=
  (Finset.univ.filter fun x : V => (G.dist x u : ℤ) < a + (G.dist x v : ℤ)).card

/-- `N_a(u,v) = n_a(u,v) - n_a(v,u)`, as an integer. -/
noncomputable def NDiff {{V : Type}} [Fintype V] (G : SimpleGraph V) (a : ℤ) (u v : V) : ℤ :=
  (nCount G a u v : ℤ) - (nCount G a v u : ℤ)

/-- A finite graph is NT-balanced if `N_0(u,v) = 0` for all pairs of vertices `u, v`
(equivalently, its Trinajstić index is `0`). -/
def NTBalanced {{V : Type}} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, NDiff G 0 u v = 0

/-- A finite graph is ultra NT-balanced if `N_a(u,v) = 0` for all integers `a` and all
vertices `u, v`. -/
def UltraNTBalanced {{V : Type}} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (a : ℤ) (u v : V), NDiff G a u v = 0

/-- Conjecture 6.8 of "Extremal Bounds on Peripherality Measures" (arXiv:2306.15702):
every NT-balanced graph is also ultra NT-balanced. Graphs are finite, simple and undirected,
and connected so that all distances are defined. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → NTBalanced G → UltraNTBalanced G

/-- Neighbourhoods of the counterexample as bit masks. The graph is the Cayley graph of
`S_3 × Z_4` with connection set `(r,0), (r⁻¹,0), (s,1), (s,3), (t,2)`, where `r` is a 3-cycle
and `s, t` are two different transpositions. -/
def nbr : List ℕ := {rows}

/-- Rows of the distance matrix, as numbers in base 8. -/
def distRow : List ℕ := {D}

/-- Boolean adjacency. -/
def adjB (u v : Fin 24) : Bool := (nbr.getD u.val 0).testBit v.val

/-- The claimed distance function. -/
def D (u v : Fin 24) : ℕ := distRow.getD u.val 0 / 8 ^ v.val % 8

/-- The counterexample graph. -/
def G : SimpleGraph (Fin 24) where
  Adj u v := adjB u v = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

lemma D_self : ∀ u, D u u = 0 := by decide +kernel
lemma D_adj : ∀ u v w, adjB v w = true → D u w ≤ D u v + 1 := by decide +kernel
lemma D_pred : ∀ u w, D u w = 0 ∧ u = w ∨ ∃ v, adjB v w = true ∧ D u w = D u v + 1 := by
  decide +kernel

lemma D_le_length {{u v w : Fin 24}} (p : G.Walk v w) : D u w ≤ D u v + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := D_adj u _ _ h
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma exists_walk (u : Fin 24) : ∀ (k : ℕ) (w : Fin 24), D u w = k →
    ∃ p : G.Walk u w, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro w hw
    rcases D_pred u w with ⟨_, rfl⟩ | ⟨v, _, h⟩
    · exact ⟨.nil, rfl⟩
    · omega
  | succ k ih =>
    intro w hw
    rcases D_pred u w with ⟨h, _⟩ | ⟨v, hv, h⟩
    · omega
    · obtain ⟨p, hp⟩ := ih v (by omega)
      have hv' : G.Adj v w := hv
      exact ⟨p.concat hv', by rw [SimpleGraph.Walk.length_concat, hp]⟩

lemma G_connected : G.Connected := by
  have : Nonempty (Fin 24) := ⟨0⟩
  exact ⟨fun u w => (exists_walk u _ w rfl).elim fun p _ => ⟨p⟩⟩

lemma dist_eq (u w : Fin 24) : G.dist u w = D u w := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk u _ w rfl
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := G_connected.exists_walk_length_eq_dist u w
    have := D_le_length (u := u) p
    rw [D_self] at this
    omega

/-- Computable version of `nCount` for the counterexample. -/
def cnt (a : ℤ) (u v : Fin 24) : ℕ :=
  (Finset.univ.filter fun x : Fin 24 => (D x u : ℤ) < a + (D x v : ℤ)).card

lemma nCount_eq (a : ℤ) (u v : Fin 24) : nCount G a u v = cnt a u v := by
  simp only [nCount, cnt, dist_eq]

lemma cnt_zero : ∀ u v, cnt 0 u v = cnt 0 v u := by decide +kernel
lemma cnt_two : cnt {a} {idx[u]} {idx[v]} ≠ cnt {a} {idx[v]} {idx[u]} := by decide +kernel

theorem solution : ¬ Statement := by
  intro h
  have h1 : NTBalanced G := fun u v => by
    simp only [NDiff, nCount_eq, cnt_zero u v, sub_self]
  have h2 := h (Fin 24) G G_connected h1 {a} {idx[u]} {idx[v]}
  simp only [NDiff, nCount_eq] at h2
  exact cnt_two (by omega)

end Swarm
''')
