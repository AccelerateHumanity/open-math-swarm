import Mathlib
namespace Swarm

lemma quadB (z s l e h : ℝ) (hz : 0 ≤ z) (hs : 0 ≤ s) (hl : 0 ≤ l) (he : 0 ≤ e) (hh : 0 ≤ h)
    (heh : e + h ≤ s) :
    4 * (l * (z - s - l) + e * (z - s) + h * (z - h)) ≤ (z + s) ^ 2 := by
  rcases le_total s z with h1 | h1
  · have h2 : e * (z - s) ≤ (s - h) * (z - s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [sq_nonneg (z - s - 2 * l), sq_nonneg (s - 2 * h), sq_nonneg s]
  · have h2 : e * (z - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he (by linarith)
    have h3 : l * (z - s - l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl (by linarith)
    nlinarith [sq_nonneg (z - 2 * h), mul_nonneg hz hs, sq_nonneg s]

/-- numerical core of the bound for far pairs -/
lemma quadA (a b c h f : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hh : 0 ≤ h) (hhf : h ≤ f) (hfa : f ≤ a) :
    4 * (4 * b * c * (h * (a - h)) + f * (a * b * (2 * c - b))) ≤ 9 * a ^ 2 * c ^ 2 := by
  have ha : 0 ≤ a := by linarith
  rcases le_total (2 * c) b with h1 | h1
  · have h2 : f * (a * b * (2 * c - b)) ≤ h * (a * b * (2 * c - b)) :=
      mul_le_mul_of_nonpos_right hhf
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) (by linarith))
    suffices H : 4 * (4 * b * c * (h * (a - h)) + h * (a * b * (2 * c - b))) ≤ 9 * a ^ 2 * c ^ 2 by
      linarith
    rcases le_total (6 * c) b with h3 | h3
    · have : 4 * (4 * b * c * (h * (a - h)) + h * (a * b * (2 * c - b)))
          = 4 * (h * a * b * (6 * c - b)) - 16 * b * c * h ^ 2 := by ring
      have h4 : h * a * b * (6 * c - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have : 0 ≤ 16 * b * c * h ^ 2 := by positivity
      nlinarith [sq_nonneg (a * c)]
    · have hc' : 0 ≤ c := hc
      rcases eq_or_lt_of_le hc with h0 | h0
      · have : b = 0 := by linarith
        subst this; subst h0; simp
      -- (6c-b)^2 b ≤ 36 c^3
      have key : (6 * c - b) ^ 2 * b ≤ 36 * c ^ 3 := by
        nlinarith [mul_nonneg (sq_nonneg (2 * c - b)) (by linarith : (0:ℝ) ≤ 8 * c - b),
          pow_pos h0 3]
      have h5 : 0 ≤ (8 * c * h - a * (6 * c - b)) ^ 2 * b := by positivity
      have h6 : a ^ 2 * ((6 * c - b) ^ 2 * b) ≤ a ^ 2 * (36 * c ^ 3) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg a)
      have h7 : 0 ≤ 4 * c * (9 * a ^ 2 * c ^ 2
          - 4 * (4 * b * c * (h * (a - h)) + h * (a * b * (2 * c - b)))) := by nlinarith
      have := nonneg_of_mul_nonneg_right h7 (by linarith)
      linarith
  · have h2 : f * (a * b * (2 * c - b)) ≤ a * (a * b * (2 * c - b)) :=
      mul_le_mul_of_nonneg_right hfa (mul_nonneg (mul_nonneg ha hb) (by linarith))
    have h3 : 4 * b * c * (h * (a - h)) ≤ b * c * a ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hb hc) (sq_nonneg (a - 2 * h))]
    nlinarith [sq_nonneg (a * (3 * c - 2 * b))]

lemma finalI (q s m : ℝ) (hq : 0 ≤ q) (hs : 4 * q ≤ s) :
    0 ≤ s ^ 2 / 8 - 2 * q ^ 2 * (1 - m) ^ 2 - s * q * m
      + q * m ^ 2 * (s - 9 / 16 * (s - 2 * q) - q / 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, s = 4 * q + d := ⟨s - 4 * q, by ring⟩
  have hd : 0 ≤ d := by linarith
  -- quadratic in d
  nlinarith [mul_nonneg hq hd, sq_nonneg (q * m), sq_nonneg (d - 2 * q * m), sq_nonneg d,
    mul_nonneg (mul_nonneg hq hd) (sq_nonneg (m - 1)), mul_nonneg (mul_nonneg hq hd) (sq_nonneg m),
    sq_nonneg (d - q * m), mul_nonneg (mul_nonneg hq hd) (sq_nonneg (7 * m - 8))]

lemma finalII (a b m : ℝ) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ (a + b) ^ 4 / 8 - 2 * (a * b) ^ 2 * (1 - m) ^ 2 - (a + b) ^ 2 * (a * b) * m
      + a * b * m * ((a + b) * b - 9 / 16 * a ^ 2 - a * b / 4)
      + a * b * m ^ 2 * ((a + b) * a - 9 / 16 * b ^ 2 - a * b / 4) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = 2 * b + d := ⟨a - 2 * b, by ring⟩
  have hd : 0 ≤ d := by linarith
  have h1 := sub_nonneg.2 hm1
  have e : (2 * b + d + b) ^ 4 / 8 - 2 * ((2 * b + d) * b) ^ 2 * (1 - m) ^ 2 - (2 * b + d + b) ^ 2 * ((2 * b + d) * b) * m
      + (2 * b + d) * b * m * ((2 * b + d + b) * b - 9 / 16 * (2 * b + d) ^ 2 - (2 * b + d) * b / 4)
      + (2 * b + d) * b * m ^ 2 * ((2 * b + d + b) * (2 * b + d) - 9 / 16 * b ^ 2 - (2 * b + d) * b / 4)
      = b ^ 4 * (17 / 8 - 3 / 2 * m + 15 / 8 * m ^ 2)
        + b ^ 3 * d * (11 / 2 - 31 / 4 * m + 103 / 16 * m ^ 2)
        + b ^ 2 * d ^ 2 * (19 / 4 - 53 / 8 * m + 19 / 4 * m ^ 2)
        + b * d ^ 3 * (3 / 2 - 25 / 16 * m + m ^ 2) + d ^ 4 / 8 := by ring
  rw [e]
  have p1 : 0 ≤ 17 / 8 - 3 / 2 * m + 15 / 8 * m ^ 2 := by nlinarith [sq_nonneg (m - 2/5)]
  have p2 : 0 ≤ 11 / 2 - 31 / 4 * m + 103 / 16 * m ^ 2 := by nlinarith [sq_nonneg (m - 3/5)]
  have p3 : 0 ≤ 19 / 4 - 53 / 8 * m + 19 / 4 * m ^ 2 := by nlinarith [sq_nonneg (m - 7/10)]
  have p4 : 0 ≤ 3 / 2 - 25 / 16 * m + m ^ 2 := by nlinarith [sq_nonneg (m - 25/32)]
  positivity

/-- the final inequality for `b ≤ a` in normalised variables -/
lemma finalWlog (a b m gA gB : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hA : m ^ 2 ≤ gA) (hA' : gA ≤ m) (hB : m ^ 2 ≤ gB) :
    0 ≤ (a + b) ^ 4 / 8 - 2 * (a * b) ^ 2 * (1 - m) ^ 2 - (a + b) ^ 2 * (a * b) * m
      + a * b * gA * ((a + b) * b - 9 / 16 * a ^ 2 - a * b / 4)
      + a * b * gB * ((a + b) * a - 9 / 16 * b ^ 2 - a * b / 4) := by
  have ha : 0 ≤ a := hb.trans hab
  have hq : 0 ≤ a * b := mul_nonneg ha hb
  have cB : 0 ≤ (a + b) * a - 9 / 16 * b ^ 2 - a * b / 4 := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 hab), mul_nonneg hb (sub_nonneg.2 hab)]
  have hB2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hq) cB
  rcases le_total 0 ((a + b) * b - 9 / 16 * a ^ 2 - a * b / 4) with h | h
  · have hA2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hq) h
    have := finalI (a * b) ((a + b) ^ 2) m hq (by nlinarith [sq_nonneg (a - b)])
    nlinarith
  · have hA2 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hA' hq) h
    have h2 : 2 * b ≤ a := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg ha (sub_nonneg.2 hab), mul_nonneg hb (sub_nonneg.2 hab),
        mul_nonneg ha (sub_nonneg.2 hc.le)]
    have := finalII a b m hb h2 hm hm1
    nlinarith

set_option maxHeartbeats 2000000 in
/-- the final inequality in the original variables. -/
lemma final (a b E DA DB PA PB : ℝ) (ha : 0 < a) (hb : 0 < b) (hE : 0 ≤ E) (hE' : E ≤ a * b)
    (hA : E ^ 2 ≤ a * DA) (hB : E ^ 2 ≤ b * DB)
    (hA' : a * b ^ 2 - 2 * b * E + DA ≤ b * (a * b - E))
    (hB' : b * a ^ 2 - 2 * a * E + DB ≤ a * (a * b - E))
    (hPA : 16 * b * PA ≤ (9 * a ^ 2 + 4 * a * b) * (a * b ^ 2 - 2 * b * E + DA))
    (hPB : 16 * a * PB ≤ (9 * b ^ 2 + 4 * a * b) * (b * a ^ 2 - 2 * a * E + DB)) :
    2 * E ^ 2 + (a + b) ^ 2 * E - (a + b) * (DA + DB) + PA + PB ≤ (a + b) ^ 4 / 8 := by
  have hab : 0 < a * b := mul_pos ha hb
  obtain ⟨m, hm⟩ : ∃ m, E = a * b * (1 - m) := ⟨1 - E / (a * b), by field_simp; ring⟩
  obtain ⟨gA, hgA⟩ : ∃ g, a * b ^ 2 - 2 * b * E + DA = a * b ^ 2 * g :=
    ⟨(a * b ^ 2 - 2 * b * E + DA) / (a * b ^ 2), by field_simp⟩
  obtain ⟨gB, hgB⟩ : ∃ g, b * a ^ 2 - 2 * a * E + DB = b * a ^ 2 * g :=
    ⟨(b * a ^ 2 - 2 * a * E + DB) / (b * a ^ 2), by field_simp⟩
  have hDA : DA = a * b ^ 2 * (gA + 1 - 2 * m) := by rw [hm] at hgA; linarith
  have hDB : DB = b * a ^ 2 * (gB + 1 - 2 * m) := by rw [hm] at hgB; linarith
  have m0 : 0 ≤ m := by
    by_contra h; push Not at h
    nlinarith [mul_pos_of_neg_of_neg h (neg_neg_of_pos hab)]
  have m1 : m ≤ 1 := by
    by_contra h; push Not at h
    nlinarith [mul_pos hab (sub_pos.2 h)]
  have p : 0 < a ^ 2 * b ^ 2 := by positivity
  have p1 : 0 < a * b ^ 2 := by positivity
  have p2 : 0 < b * a ^ 2 := by positivity
  have A1 : m ^ 2 ≤ gA := by
    rw [hDA, hm] at hA
    have : a ^ 2 * b ^ 2 * m ^ 2 ≤ a ^ 2 * b ^ 2 * gA := by nlinarith
    exact le_of_mul_le_mul_left this p
  have B1 : m ^ 2 ≤ gB := by
    rw [hDB, hm] at hB
    have : a ^ 2 * b ^ 2 * m ^ 2 ≤ a ^ 2 * b ^ 2 * gB := by nlinarith
    exact le_of_mul_le_mul_left this p
  have A2 : gA ≤ m := by
    rw [hgA, hm] at hA'
    exact le_of_mul_le_mul_left (by nlinarith : a * b ^ 2 * gA ≤ a * b ^ 2 * m) p1
  have B2 : gB ≤ m := by
    rw [hgB, hm] at hB'
    exact le_of_mul_le_mul_left (by nlinarith : b * a ^ 2 * gB ≤ b * a ^ 2 * m) p2
  rw [hgA] at hPA
  rw [hgB] at hPB
  have PA1 : PA ≤ a * b * gA * (9 / 16 * a ^ 2 + a * b / 4) :=
    le_of_mul_le_mul_left (by nlinarith : 16 * b * PA ≤ 16 * b * (a * b * gA * (9 / 16 * a ^ 2 + a * b / 4)))
      (by positivity)
  have PB1 : PB ≤ a * b * gB * (9 / 16 * b ^ 2 + a * b / 4) :=
    le_of_mul_le_mul_left (by nlinarith : 16 * a * PB ≤ 16 * a * (a * b * gB * (9 / 16 * b ^ 2 + a * b / 4)))
      (by positivity)
  have key : 0 ≤ (a + b) ^ 4 / 8 - 2 * (a * b) ^ 2 * (1 - m) ^ 2 - (a + b) ^ 2 * (a * b) * m
      + a * b * gA * ((a + b) * b - 9 / 16 * a ^ 2 - a * b / 4)
      + a * b * gB * ((a + b) * a - 9 / 16 * b ^ 2 - a * b / 4) := by
    rcases le_total b a with h | h
    · exact finalWlog a b m gA gB hb.le h m0 m1 A1 A2 B1
    · have := finalWlog b a m gB gA ha.le h m0 m1 B1 B2 A1
      nlinarith
  have e : 2 * E ^ 2 + (a + b) ^ 2 * E - (a + b) * (DA + DB)
      = 2 * (a * b) ^ 2 * (1 - m) ^ 2 + (a + b) ^ 2 * (a * b) * m
        - (a + b) * (a * b) * (b * gA + a * gB) := by
    rw [hDA, hDB, hm]; ring
  rw [e]
  nlinarith

open Finset

/-- `closerCount G u v` is the paper's `n_G(u, v)`: the number of vertices `x` with
`d(x, u) < d(x, v)`. The distance is `SimpleGraph.edist`, which is the usual graph distance, and
`⊤` (infinity) for two vertices in different components. -/
noncomputable def closerCount {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := by
  classical exact #{x : V | G.edist x u < G.edist x v}

/-- The edge sum peripherality of the pair `{u, v}`:
the sum of `n_G(x, u) + n_G(x, v)` over all vertices `x ∉ {u, v}`. -/
noncomputable def esprPair {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : ℕ := by
  classical exact ∑ x : V with x ≠ u ∧ x ≠ v, (closerCount G x u + closerCount G x v)

lemma esprPair_comm {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) :
    esprPair G u v = esprPair G v u := by
  classical
  unfold esprPair
  refine Finset.sum_congr ?_ (fun x _ => add_comm _ _)
  ext x; simp [and_comm]

/-- The edge sum peripherality `espr(G)`: the sum of `espr({u, v})` over all edges `{u, v}`. -/
noncomputable def espr {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact ∑ e ∈ G.edgeFinset, Sym2.lift ⟨esprPair G, esprPair_comm G⟩ e

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- the contribution of the counted vertex `y` to the edge `uv`. -/
noncomputable def R (y u v : V) : ℝ :=
  (#{x : V | G.edist y x < G.edist y u} : ℝ) + (#{x : V | G.edist y x < G.edist y v} : ℝ)
    - (if G.edist y u < G.edist y v then 1 else 0) - (if G.edist y v < G.edist y u then 1 else 0)

lemma sum_closer (u : V) : ∑ x : V, (closerCount G x u : ℝ)
    = ∑ y : V, (#{x : V | G.edist y x < G.edist y u} : ℝ) := by
  have : ∀ x, (closerCount G x u : ℝ) = ∑ y : V, if G.edist y x < G.edist y u then (1:ℝ) else 0 := by
    intro x; unfold closerCount
    rw [Finset.sum_boole]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_boole]

lemma closer_self (u : V) : closerCount G u u = 0 := by
  unfold closerCount; simp

lemma closer_eq (u v : V) :
    (closerCount G u v : ℝ) = ∑ y : V, if G.edist y u < G.edist y v then (1:ℝ) else 0 := by
  unfold closerCount
  rw [Finset.sum_boole]

lemma esprPair_eq {u v : V} (h : u ≠ v) : (esprPair G u v : ℝ) = ∑ y : V, R G y u v := by
  have h1 : (esprPair G u v : ℝ) = ∑ x : V, ((closerCount G x u : ℝ) + closerCount G x v)
      - closerCount G u v - closerCount G v u := by
    have e : (univ.filter fun x : V => x ≠ u ∧ x ≠ v) = (univ.erase u).erase v := by
      ext x; simp [and_comm]
    have e' : (esprPair G u v : ℝ)
        = ∑ x ∈ (univ.erase u).erase v, ((closerCount G x u : ℝ) + closerCount G x v) := by
      rw [← e]; unfold esprPair; push_cast; congr!
    rw [e']
    have s1 := Finset.add_sum_erase univ
      (fun x => (closerCount G x u : ℝ) + closerCount G x v) (mem_univ u)
    have s2 := Finset.add_sum_erase (univ.erase u)
      (fun x => (closerCount G x u : ℝ) + closerCount G x v) (mem_erase.2 ⟨h.symm, mem_univ v⟩)
    simp only [closer_self] at s1 s2
    push_cast at s1 s2
    linarith
  rw [h1, Finset.sum_add_distrib, sum_closer, sum_closer, closer_eq, closer_eq]
  unfold R
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Sum over edges of a bipartite graph as an oriented sum. -/
lemma sum_edges (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v) (s : Bool)
    (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e
      = ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u, F u v := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h; simpa using (by simpa using h : c u = s ∧ G.Adj u v).2
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' e
    have h := (by simpa using h : c u = s ∧ G.Adj u v)
    have h' := (by simpa using h' : c u' = s ∧ G.Adj u' v')
    simp only [Sym2.eq_iff] at e
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (h.1.trans h'.1.symm) (hc _ _ h.2)
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro h
      have h : G.Adj u v := by simpa using h
      by_cases hu : c u = s
      · exact ⟨⟨u, v⟩, by simp [hu, h], rfl⟩
      · have hv : c v = s := by
          have := hc _ _ h
          revert hu this; cases c u <;> cases c v <;> cases s <;> simp
        exact ⟨⟨v, u⟩, by simp [hv, h.symm], Sym2.eq_swap⟩
  · rintro ⟨u, v⟩ _; rfl

/-! ### Facts about a fixed vertex `y` -/

variable (c : V → Bool)

/-- the vertices on the side of `y`, without `y`. -/
def Sd (y : V) : Finset V := {x : V | c x = c y ∧ x ≠ y}
/-- the vertices on the other side which are not adjacent to `y`. -/
def Wd (y : V) : Finset V := {x : V | c x ≠ c y ∧ ¬ G.Adj y x}
/-- far vertices: on the side of `y`, different from `y`, without a common neighbour. -/
def Far (y : V) : Finset V := {u ∈ Sd c y | ∀ z, G.Adj y z → ¬ G.Adj u z}

lemma edist_step {y u v : V} (h : G.Adj u v) : G.edist y v ≤ G.edist y u + 1 := by
  have := G.edist_triangle (u := y) (v := u) (w := v)
  rwa [SimpleGraph.edist_eq_one_iff_adj.2 h] at this

lemma edist_two {y u : V} (h : G.edist y u ≤ 2) :
    u = y ∨ G.Adj y u ∨ ∃ z, G.Adj y z ∧ G.Adj u z := by
  have hne : G.edist y u ≠ ⊤ := fun e => by rw [e] at h; exact absurd h (by decide)
  obtain ⟨p, hp⟩ := (SimpleGraph.edist_ne_top_iff_reachable.1 hne).exists_walk_length_eq_edist
  rw [← hp] at h
  have h : p.length ≤ 2 := by exact_mod_cast h
  match p, h with
  | .nil, _ => exact Or.inl rfl
  | .cons a .nil, _ => exact Or.inr (Or.inl a)
  | .cons a (.cons b .nil), _ => exact Or.inr (Or.inr ⟨_, a, b.symm⟩)
  | .cons a (.cons b (.cons c q)), h => simp at h

/-- `κ(u)`: same-side vertices closer to `y` than `u`, minus those further. -/
noncomputable def kap (y u : V) : ℝ :=
  (#{x ∈ Sd c y | G.edist y x < G.edist y u} : ℝ) - #{x ∈ Sd c y | G.edist y u < G.edist y x}

/-- the opposite-side correction for an edge `uv`. -/
noncomputable def ppi (y u v : V) : ℝ :=
  (#{x ∈ Wd G c y | G.edist y x < G.edist y u} : ℝ) - #{x ∈ Wd G c y | G.edist y v ≤ G.edist y x}

variable {c}

lemma card_split (hc : ∀ u v, G.Adj u v → c u ≠ c v) (y : V) (P : V → Prop) [DecidablePred P] :
    (#{x : V | P x} : ℝ) = (if P y then 1 else 0) + #{x ∈ Sd c y | P x}
      + #{x ∈ G.neighborFinset y | P x} + #{x ∈ Wd G c y | P x} := by
  have e : (univ : Finset V) = (({y} ∪ Sd c y) ∪ G.neighborFinset y) ∪ Wd G c y := by
    ext x
    simp only [mem_univ, mem_union, mem_singleton, Sd, Wd, mem_filter, true_and,
      SimpleGraph.mem_neighborFinset, true_iff]
    by_cases h1 : x = y <;> by_cases h2 : c x = c y <;> by_cases h3 : G.Adj y x <;> simp [h1, h2, h3]
  have d1 : Disjoint ({y} : Finset V) (Sd c y) := by simp [Sd]
  have d2 : Disjoint ({y} ∪ Sd c y) (G.neighborFinset y) := by
    rw [Finset.disjoint_left]
    intro x hx h
    have h := hc _ _ ((SimpleGraph.mem_neighborFinset _ _ _).1 h)
    simp only [mem_union, mem_singleton, Sd, mem_filter, mem_univ, true_and] at hx
    rcases hx with rfl | hx
    · exact h rfl
    · exact h hx.1.symm
  have d3 : Disjoint (({y} ∪ Sd c y) ∪ G.neighborFinset y) (Wd G c y) := by
    rw [Finset.disjoint_left]
    intro x hx h
    simp only [Wd, mem_filter, mem_univ, true_and] at h
    simp only [mem_union, mem_singleton, Sd, mem_filter, mem_univ, true_and,
      SimpleGraph.mem_neighborFinset] at hx
    rcases hx with (rfl | hx) | hx
    · exact h.1 rfl
    · exact h.1 hx.1
    · exact h.2 hx
  have card : ∀ s : Finset V, (#{x ∈ s | P x} : ℝ) = ∑ x ∈ s, if P x then (1:ℝ) else 0 :=
    fun s => (Finset.sum_boole _ _).symm
  rw [card, card, card, card, e, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1,
    Finset.sum_singleton]

lemma filt_all {s : Finset V} {P : V → Prop} [DecidablePred P] (h : ∀ x ∈ s, P x) :
    (#{x ∈ s | P x} : ℝ) = #s := by rw [Finset.filter_true_of_mem h]
lemma filt_none {s : Finset V} {P : V → Prop} [DecidablePred P] (h : ∀ x ∈ s, ¬ P x) :
    (#{x ∈ s | P x} : ℝ) = 0 := by rw [Finset.filter_false_of_mem h]; simp

/-- total number of vertices -/
lemma card_all (hc : ∀ u v, G.Adj u v → c u ≠ c v) (y : V) :
    (Fintype.card V : ℝ) = 1 + #(Sd c y) + G.degree y + #(Wd G c y) := by
  have := card_split G hc y (fun _ => True)
  simpa using this

/-- The per-edge bound. -/
lemma R_bound (hc : ∀ u v, G.Adj u v → c u ≠ c v) {y u v : V} (hu : c u = c y) (huv : G.Adj u v) :
    R G y u v ≤ (if u ≠ y then 1 + (G.degree y : ℝ) else 0)
      + (if G.Adj y v then 1 else (Fintype.card V : ℝ)) - 1
      + (if u ∈ Far G c y then kap G c y u + ppi G c y u v else 0) := by
  have hv : c v ≠ c y := fun h => hc _ _ huv (hu.trans h.symm)
  have hvy : v ≠ y := fun h => hv (by rw [h])
  have s1 := card_split G hc y (fun x => G.edist y x < G.edist y u)
  have s2 := card_split G hc y (fun x => G.edist y x < G.edist y v)
  have ntot := card_all G hc y
  have yy : G.edist y y = 0 := SimpleGraph.edist_self
  have hN1 : ∀ x ∈ G.neighborFinset y, G.edist y x = 1 := fun x hx =>
    SimpleGraph.edist_eq_one_iff_adj.2 (by simpa using hx)
  have hS2 : ∀ x ∈ Sd c y, 2 ≤ G.edist y x := by
    intro x hx
    simp only [Sd, mem_filter, mem_univ, true_and] at hx
    by_contra h
    have h : G.edist y x < 1 + 1 := by simpa [one_add_one_eq_two] using h
    have h := Order.le_of_lt_add_one h
    rcases h.lt_or_eq with h | h
    · exact hx.2 (SimpleGraph.edist_eq_zero_iff.1 (Order.lt_one_iff.1 h)).symm
    · exact hc _ _ (SimpleGraph.edist_eq_one_iff_adj.1 h) hx.1.symm
  have hW3 : ∀ x ∈ Wd G c y, 2 < G.edist y x := by
    intro x hx
    simp only [Wd, mem_filter, mem_univ, true_and] at hx
    by_contra h
    rcases edist_two G (not_lt.1 h) with h | h | ⟨z, h1, h2⟩
    · exact hx.1 (by rw [h])
    · exact hx.2 h
    · have a1 := hc _ _ h1; have a2 := hc _ _ h2
      apply hx.1; revert a1 a2; cases c x <;> cases c y <;> cases c z <;> simp
  have one_two : (1 : ℕ∞) < 2 := by decide
  have zero_two : (0 : ℕ∞) < 2 := by decide
  unfold R
  by_cases huy : u = y
  · -- `u = y`
    subst huy
    have hD : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.2 huv
    have hnf : u ∉ Far G c u := by simp [Far, Sd]
    rw [yy] at s1 ⊢
    rw [hD] at s2 ⊢
    rw [filt_none (s := Sd c u) (fun x hx => not_lt.2 (one_two.le.trans (hS2 x hx))),
      filt_none (s := G.neighborFinset u) (fun x hx => by rw [hN1 x hx]; exact lt_irrefl _),
      filt_none (s := Wd G c u) (fun x hx => not_lt.2 (one_two.le.trans (hW3 x hx).le))] at s2
    rw [yy, ite_eq_left zero_lt_one] at s2
    have t1 : (#{x : V | G.edist u x < 0} : ℝ) = 0 := by simp
    rw [t1, s2, ite_eq_left zero_lt_one, ite_eq_right (not_lt.2 zero_le_one), ite_eq_right (by simp : ¬ u ≠ u),
      ite_eq_left huv, ite_eq_right hnf]
    norm_num
  have huS : u ∈ Sd c y := by simp [Sd, hu, huy]
  have hu2 := hS2 u huS
  have cN : (#(G.neighborFinset y) : ℝ) = G.degree y := by simp
  rw [filt_all (s := G.neighborFinset y) (fun x hx => by
    rw [hN1 x hx]; exact one_two.trans_le hu2), cN, yy, ite_eq_left (zero_two.trans_le hu2)] at s1
  have i01 : ∀ (p : Prop) [Decidable p], (0:ℝ) ≤ if p then 1 else 0 := fun p _ => by
    split_ifs <;> norm_num
  by_cases hfar : u ∈ Far G c y
  · -- far
    have hnadj : ¬ G.Adj y v := by
      intro h
      simp only [Far, mem_filter] at hfar
      exact hfar.2 v h huv
    have hvW : v ∈ Wd G c y := by simp [Wd, hv, hnadj]
    have hv3 := hW3 v hvW
    rw [filt_all (s := G.neighborFinset y) (fun x hx => by
      rw [hN1 x hx]; exact one_two.trans hv3), cN, yy, ite_eq_left (zero_two.trans hv3)] at s2
    have compl : ∀ s : Finset V, (#{x ∈ s | G.edist y x < G.edist y v} : ℝ)
        = #s - #{x ∈ s | G.edist y v ≤ G.edist y x} := by
      intro s
      have := Finset.card_filter_add_card_filter_not (s := s) (fun x => G.edist y x < G.edist y v)
      simp only [not_lt] at this
      rw [← this]; push_cast; ring
    rw [compl (Sd c y), compl (Wd G c y)] at s2
    have hstep : G.edist y v ≤ G.edist y u + 1 := edist_step G huv
    have key : (#{x ∈ Sd c y | G.edist y u < G.edist y x} : ℝ) + 1
        - (if G.edist y u < G.edist y v then 1 else 0) - (if G.edist y v < G.edist y u then 1 else 0)
        ≤ #{x ∈ Sd c y | G.edist y v ≤ G.edist y x} := by
      rcases lt_trichotomy (G.edist y u) (G.edist y v) with h | h | h
      · have : #{x ∈ Sd c y | G.edist y u < G.edist y x} ≤ #{x ∈ Sd c y | G.edist y v ≤ G.edist y x} :=
          Finset.card_le_card (Finset.monotone_filter_right _ (fun x _ hx =>
            hstep.trans (Order.add_one_le_of_lt hx)))
        have : (#{x ∈ Sd c y | G.edist y u < G.edist y x} : ℝ) ≤ #{x ∈ Sd c y | G.edist y v ≤ G.edist y x} := by
          exact_mod_cast this
        simp only [h, ite_true, h.not_gt, ite_false]; linarith
      · have : #{x ∈ Sd c y | G.edist y u < G.edist y x} < #{x ∈ Sd c y | G.edist y v ≤ G.edist y x} := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u, by simp [huS, h], by simp⟩
          · exact Finset.monotone_filter_right _ (fun x _ hx => by
              rw [← h]; exact le_of_lt hx)
        have : (#{x ∈ Sd c y | G.edist y u < G.edist y x} : ℝ) + 1 ≤ #{x ∈ Sd c y | G.edist y v ≤ G.edist y x} := by
          exact_mod_cast this
        simp only [h, lt_irrefl, ite_false] at this ⊢; linarith
      · have : #{x ∈ Sd c y | G.edist y u < G.edist y x} ≤ #{x ∈ Sd c y | G.edist y v ≤ G.edist y x} :=
          Finset.card_le_card (Finset.monotone_filter_right _ (fun x _ hx =>
            h.le.trans (le_of_lt hx)))
        have : (#{x ∈ Sd c y | G.edist y u < G.edist y x} : ℝ) ≤ #{x ∈ Sd c y | G.edist y v ≤ G.edist y x} := by
          exact_mod_cast this
        simp only [h, ite_true, h.not_gt, ite_false]; linarith
    rw [ite_eq_left hfar, ite_eq_left huy, ite_eq_right hnadj]
    unfold kap ppi
    linarith
  · -- near
    have hz : ∃ z, G.Adj y z ∧ G.Adj u z := by
      by_contra h
      push Not at h
      exact hfar (by simp only [Far, mem_filter]; exact ⟨huS, h⟩)
    obtain ⟨z, hz1, hz2⟩ := hz
    have hD2 : G.edist y u = 2 := by
      apply le_antisymm _ hu2
      have := edist_step G (y := y) hz2.symm
      rw [SimpleGraph.edist_eq_one_iff_adj.2 hz1, one_add_one_eq_two] at this
      exact this
    rw [hD2] at s1 ⊢
    rw [filt_none (s := Sd c y) (fun x hx => not_lt.2 (hS2 x hx)),
      filt_none (s := Wd G c y) (fun x hx => not_lt.2 (hW3 x hx).le)] at s1
    by_cases hadj : G.Adj y v
    · have hD : G.edist y v = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hadj
      rw [hD] at s2 ⊢
      rw [filt_none (s := Sd c y) (fun x hx => not_lt.2 (one_two.le.trans (hS2 x hx))),
        filt_none (s := G.neighborFinset y) (fun x hx => by rw [hN1 x hx]; exact lt_irrefl _),
        filt_none (s := Wd G c y) (fun x hx => not_lt.2 (one_two.le.trans (hW3 x hx).le)),
        yy, ite_eq_left (by decide)] at s2
      rw [ite_eq_right hfar, ite_eq_left huy, ite_eq_left hadj, ite_eq_right one_two.not_gt, ite_eq_left one_two]
      linarith
    · have hvW : v ∈ Wd G c y := by simp [Wd, hv, hadj]
      have hv3 := hW3 v hvW
      have hstep : G.edist y v ≤ 2 + 1 := by rw [← hD2]; exact edist_step G huv
      rw [filt_none (s := Wd G c y) (fun x hx => not_lt.2
        (hstep.trans (Order.add_one_le_of_lt (hW3 x hx)))),
        yy, ite_eq_left (zero_two.trans hv3)] at s2
      have b1 : (#{x ∈ Sd c y | G.edist y x < G.edist y v} : ℝ) ≤ #(Sd c y) := by
        exact_mod_cast Finset.card_filter_le _ _
      have b2 : (#{x ∈ G.neighborFinset y | G.edist y x < G.edist y v} : ℝ) ≤ G.degree y := by
        rw [← cN]; exact_mod_cast Finset.card_filter_le _ _
      have b3 : (1:ℝ) ≤ #(Wd G c y) := by exact_mod_cast Finset.card_pos.2 ⟨v, hvW⟩
      rw [ite_eq_right hfar, ite_eq_left huy, ite_eq_right hadj, ite_eq_left hv3, ite_eq_right hv3.not_gt]
      linarith


/-! ### Summation over `u` and `v` -/

lemma ppi_sum (hc : ∀ u v, G.Adj u v → c u ≠ c v) {y u : V} (hu : u ∈ Far G c y) :
    4 * ∑ v ∈ G.neighborFinset u, ppi G c y u v ≤ (#(Wd G c y) : ℝ) ^ 2 := by
  have hu' := hu
  simp only [Far, Sd, mem_filter, mem_univ, true_and] at hu'
  have hNW : ∀ v ∈ G.neighborFinset u, v ∈ Wd G c y := by
    intro v hv
    have hv : G.Adj u v := by simpa using hv
    simp only [Wd, mem_filter, mem_univ, true_and]
    exact ⟨fun h => hc _ _ hv (hu'.1.1.trans h.symm), fun h => hu'.2 v h hv⟩
  set D := fun x => G.edist y x with hD
  set z : ℝ := ((#{x ∈ Wd G c y | D x < D u} : ℕ) : ℝ) with hz
  set s : ℝ := ((#{x ∈ Wd G c y | D u ≤ D x} : ℕ) : ℝ) with hs
  set l : ℝ := ((#{v ∈ G.neighborFinset u | D v < D u} : ℕ) : ℝ) with hl
  set e : ℝ := ((#{v ∈ {v ∈ G.neighborFinset u | ¬ D v < D u} | D v = D u} : ℕ) : ℝ) with he
  set h : ℝ := ((#{v ∈ {v ∈ G.neighborFinset u | ¬ D v < D u} | ¬ D v = D u} : ℕ) : ℝ) with hh
  have tot : (#(Wd G c y) : ℝ) = z + s := by
    have := Finset.card_filter_add_card_filter_not (s := Wd G c y) (fun x => D x < D u)
    simp only [not_lt] at this
    rw [hz, hs, ← this]; push_cast; ring
  have heh : e + h ≤ s := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := {v ∈ G.neighborFinset u | ¬ D v < D u}) (fun x => D x = D u)
    have h2 : #{v ∈ G.neighborFinset u | ¬ D v < D u} ≤ #{x ∈ Wd G c y | D u ≤ D x} := by
      apply Finset.card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hNW x hx.1, not_lt.1 hx.2⟩
    rw [← h1] at h2
    rw [he, hh, hs]; exact_mod_cast h2
  have bL : ∀ v ∈ {v ∈ G.neighborFinset u | D v < D u}, ppi G c y u v ≤ z - s - l := by
    intro v hv
    simp only [mem_filter] at hv
    have hcard : #{x ∈ Wd G c y | D u ≤ D x} + #{v ∈ G.neighborFinset u | D v < D u}
        ≤ #{x ∈ Wd G c y | D v ≤ D x} := by
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro x hx
        simp only [mem_union, mem_filter] at hx ⊢
        rcases hx with hx | hx
        · exact ⟨hx.1, hv.2.le.trans hx.2⟩
        · refine ⟨hNW x hx.1, ?_⟩
          have h1 : D u ≤ D x + 1 := edist_step G (by simpa using hx.1 : G.Adj u x).symm
          exact Order.le_of_lt_add_one (hv.2.trans_le h1)
      · rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [mem_filter] at hx hx'
        exact absurd hx'.2 (not_lt.2 hx.2)
    have hcard : s + l ≤ #{x ∈ Wd G c y | D v ≤ D x} := by rw [hs, hl]; exact_mod_cast hcard
    unfold ppi
    linarith
  have bE : ∀ v ∈ {v ∈ {v ∈ G.neighborFinset u | ¬ D v < D u} | D v = D u},
      ppi G c y u v ≤ z - s := by
    intro v hv
    simp only [mem_filter] at hv
    have h2 : D v = D u := hv.2
    have : ppi G c y u v = z - #{x ∈ Wd G c y | D v ≤ D x} := rfl
    rw [this, h2]
  have bH : ∀ v ∈ {v ∈ {v ∈ G.neighborFinset u | ¬ D v < D u} | ¬ D v = D u},
      ppi G c y u v ≤ z - h := by
    intro v hv
    simp only [mem_filter] at hv
    have hcard : #{v ∈ {v ∈ G.neighborFinset u | ¬ D v < D u} | ¬ D v = D u}
        ≤ #{x ∈ Wd G c y | D v ≤ D x} := by
      apply Finset.card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      refine ⟨hNW x hx.1.1, ?_⟩
      have h1 : D v ≤ D u + 1 := edist_step G (by simpa using hv.1.1)
      have h2 : D u < D x := lt_of_le_of_ne (not_lt.1 hx.1.2) (Ne.symm hx.2)
      exact h1.trans (Order.add_one_le_of_lt h2)
    have hcard : h ≤ #{x ∈ Wd G c y | D v ≤ D x} := by rw [hh]; exact_mod_cast hcard
    have : ppi G c y u v = z - #{x ∈ Wd G c y | D v ≤ D x} := rfl
    linarith
  have S1 := Finset.sum_le_card_nsmul _ _ _ bL
  have S2 := Finset.sum_le_card_nsmul _ _ _ bE
  have S3 := Finset.sum_le_card_nsmul _ _ _ bH
  rw [nsmul_eq_mul] at S1 S2 S3
  rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset u) (fun v => D v < D u),
    ← Finset.sum_filter_add_sum_filter_not {v ∈ G.neighborFinset u | ¬ D v < D u}
      (fun v => D v = D u), tot]
  have := quadB z s l e h (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) heh
  linarith

lemma kap_sum (y : V) (H : Finset V) (hH : H ⊆ Sd c y) :
    ∑ u ∈ H, kap G c y u ≤ (#H : ℝ) * (#(Sd c y) - #H) := by
  set k : V → V → ℝ := fun u x => (if G.edist y x < G.edist y u then 1 else 0)
    - (if G.edist y u < G.edist y x then 1 else 0) with hk
  have h1 : ∀ u, kap G c y u = ∑ x ∈ Sd c y, k u x := by
    intro u
    simp only [hk, Finset.sum_sub_distrib, Finset.sum_boole]; rfl
  have h2 : ∑ u ∈ H, ∑ x ∈ H, k u x = 0 := by
    have : ∑ u ∈ H, ∑ x ∈ H, k u x = - ∑ u ∈ H, ∑ x ∈ H, k u x := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hk]; ring
    linarith
  have h3 : ∀ u x, k u x ≤ 1 := by
    intro u x; simp only [hk]; split_ifs <;> norm_num
  have h4 : ∀ u ∈ H, ∑ x ∈ Sd c y \ H, k u x ≤ #(Sd c y) - #H := by
    intro u _
    have := Finset.sum_le_card_nsmul (Sd c y \ H) (k u) 1 (fun x _ => h3 u x)
    rw [nsmul_eq_mul, mul_one, Finset.cast_card_sdiff hH] at this
    exact this
  have h5 := Finset.sum_le_card_nsmul _ _ _ h4
  rw [nsmul_eq_mul] at h5
  calc ∑ u ∈ H, kap G c y u = ∑ u ∈ H, ∑ x ∈ Sd c y \ H, k u x + ∑ u ∈ H, ∑ x ∈ H, k u x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [h1, Finset.sum_sdiff hH]
    _ ≤ _ := by rw [h2, add_zero]; exact h5

/-- the bound for the sum of `deg(u) κ(u)` over far `u`. -/
lemma kap_bound (hc : ∀ u v, G.Adj u v → c u ≠ c v) (y : V) (a b : ℝ)
    (ha : (#(Sd c y) : ℝ) ≤ a) (hb : (#(Wd G c y) : ℝ) = b - G.degree y) :
    16 * b * ∑ u ∈ Far G c y, (G.degree u : ℝ) * kap G c y u
      ≤ 9 * a ^ 2 * (b - G.degree y) ^ 2
        + 4 * a * ∑ u ∈ Far G c y, ((b - G.degree u) ^ 2 - (b - G.degree y) ^ 2) := by
  set C : ℝ := b - G.degree y with hC
  have hC0 : 0 ≤ C := by rw [← hb]; positivity
  have hCb : C ≤ b := by rw [hC]; linarith [(Nat.cast_nonneg (G.degree y) : (0:ℝ) ≤ _)]
  have hb0 : 0 ≤ b := hC0.trans hCb
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hdeg : ∀ u ∈ Far G c y, (G.degree u : ℝ) ≤ C := by
    intro u hu
    rw [← hb, ← SimpleGraph.card_neighborFinset_eq_degree]
    simp only [Far, Sd, mem_filter, mem_univ, true_and] at hu
    have : G.neighborFinset u ⊆ Wd G c y := by
      intro v hv
      have hv : G.Adj u v := by simpa using hv
      simp only [Wd, mem_filter, mem_univ, true_and]
      exact ⟨fun h => hc _ _ hv (hu.1.1.trans h.symm), fun h => hu.2 v h hv⟩
    exact_mod_cast Finset.card_le_card this
  set H := {u ∈ Far G c y | 0 < kap G c y u} with hH
  have hHF : H ⊆ Far G c y := Finset.filter_subset _ _
  have hFS : Far G c y ⊆ Sd c y := Finset.filter_subset _ _
  have hk := kap_sum G (c := c) y H (hHF.trans hFS)
  have term : ∀ u ∈ Far G c y, 4 * b * ((G.degree u : ℝ) * kap G c y u)
      - a * ((b - G.degree u) ^ 2 - C ^ 2)
      ≤ 4 * b * C * (if 0 < kap G c y u then kap G c y u else 0) + a * b * (2 * C - b) := by
    intro u hu
    have hd := hdeg u hu
    have hd0 : (0:ℝ) ≤ G.degree u := by positivity
    have e1 : (b - C) ^ 2 ≤ (b - G.degree u) ^ 2 := by
      apply pow_le_pow_left₀ <;> linarith
    have e2 := mul_le_mul_of_nonneg_left e1 ha0
    have e3 : (G.degree u : ℝ) * kap G c y u ≤ C * (if 0 < kap G c y u then kap G c y u else 0) := by
      split_ifs with h
      · exact mul_le_mul_of_nonneg_right hd h.le
      · rw [mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos hd0 (not_lt.1 h)
    have e4 := mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ 4 * b)
    linarith
  have tot := Finset.sum_le_sum term
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at tot
  have hhf : (#H : ℝ) ≤ #(Far G c y) := by exact_mod_cast Finset.card_le_card hHF
  have hfa : (#(Far G c y) : ℝ) ≤ a :=
    le_trans (by exact_mod_cast Finset.card_le_card hFS) ha
  have q := quadA a b C #H #(Far G c y) hb0 hC0 hCb (by positivity) hhf hfa
  have hk2 : ∑ u ∈ H, kap G c y u ≤ #H * (a - #H) :=
    hk.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hk3 := mul_le_mul_of_nonneg_left hk2 (by positivity : 0 ≤ 4 * b * C)
  linarith

lemma far_symm (y u : V) : u ∈ Far G c y ↔ y ∈ Far G c u := by
  simp only [Far, Sd, mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;>
    exact ⟨⟨h1.symm, h2.symm⟩, fun z hz hz' => h3 z hz' hz⟩

/-- Swap of an oriented sum to the other side. -/
lemma swap_side (hc : ∀ u v, G.Adj u v → c u ≠ c v) (s : Bool) (g : V → ℝ) :
    ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u, g v
      = ∑ v : V with c v = !s, (G.degree v : ℝ) * g v := by
  rw [Finset.sum_comm' (t' := {v : V | c v = !s}) (s' := fun v => G.neighborFinset v)]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  · intro u v
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2.symm, ?_⟩
      have := hc _ _ h2
      revert h1 this; cases c u <;> cases c v <;> cases s <;> simp
    · rintro ⟨h2, h1⟩
      refine ⟨?_, h2.symm⟩
      have := hc _ _ h2
      revert h1 this; cases c u <;> cases c v <;> cases s <;> simp

/-- The bound for all `y` on one side. -/
lemma side_bound (hc : ∀ u v, G.Adj u v → c u ≠ c v) (s : Bool) (a b E DA DB : ℝ)
    (ha : (#{x : V | c x = s} : ℝ) = a) (hb : (#{x : V | c x = !s} : ℝ) = b)
    (hE : ∑ u : V with c u = s, (G.degree u : ℝ) = E)
    (hDA : ∑ u : V with c u = s, (G.degree u : ℝ) ^ 2 = DA)
    (hDB : ∑ u : V with c u = !s, (G.degree u : ℝ) ^ 2 = DB) :
    ∃ P : ℝ, 16 * b * P ≤ (9 * a ^ 2 + 4 * a * b) * (a * b ^ 2 - 2 * b * E + DA) ∧
      ∑ y : V with c y = s, ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u, R G y u v
        ≤ E ^ 2 - E + (a + b) * a * E - DA - (a + b - 1) * DB + P := by
  have hn : (Fintype.card V : ℝ) = a + b := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => c x = s)
    have e : ∀ x, (¬ c x = s) ↔ c x = !s := by intro x; cases c x <;> cases s <;> simp
    simp only [e] at this
    rw [← ha, ← hb, ← Finset.card_univ, ← this]; push_cast; ring
  have hWd : ∀ y, c y = s → (#(Wd G c y) : ℝ) = b - G.degree y := by
    intro y hy
    have h1 : G.neighborFinset y ⊆ ({x : V | c x = !s} : Finset V) := by
      intro v hv
      have := hc _ _ (by simpa using hv : G.Adj y v)
      simp only [mem_filter, mem_univ, true_and]
      revert hy this; cases c y <;> cases c v <;> cases s <;> simp
    have h2 : Wd G c y = ({x : V | c x = !s} : Finset V) \ G.neighborFinset y := by
      ext x
      simp only [Wd, mem_filter, mem_univ, true_and, mem_sdiff, SimpleGraph.mem_neighborFinset, hy]
      cases c x <;> cases s <;> simp
    rw [h2, Finset.cast_card_sdiff h1, hb, SimpleGraph.card_neighborFinset_eq_degree]
  have hSd : ∀ y, c y = s → (#(Sd c y) : ℝ) ≤ a := by
    intro y hy
    rw [← ha]
    have : Sd c y ⊆ ({x : V | c x = s} : Finset V) := by
      intro x hx
      simp only [Sd, mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.1.trans hy
    exact_mod_cast Finset.card_le_card this
  have ha0 : 0 ≤ a := by rw [← ha]; positivity
  have hb0 : 0 ≤ b := by rw [← hb]; positivity
  refine ⟨∑ y : V with c y = s, (∑ u ∈ Far G c y, (G.degree u : ℝ) * kap G c y u
      + a * (b - G.degree y) ^ 2 / 4), ?_, ?_⟩
  · have h1 : ∀ y ∈ ({y : V | c y = s} : Finset V),
        16 * b * (∑ u ∈ Far G c y, (G.degree u : ℝ) * kap G c y u + a * (b - G.degree y) ^ 2 / 4)
        ≤ (9 * a ^ 2 + 4 * a * b) * (b - G.degree y) ^ 2
          + 4 * a * ∑ u ∈ Far G c y, ((b - G.degree u) ^ 2 - (b - G.degree y) ^ 2) := by
      intro y hy
      have hy : c y = s := by simpa using hy
      have := kap_bound G hc y a b (hSd y hy) (hWd y hy)
      linarith
    have h2 := Finset.sum_le_sum h1
    have h2' : ∑ y : V with c y = s, ((9 * a ^ 2 + 4 * a * b) * (b - G.degree y : ℝ) ^ 2
          + 4 * a * ∑ u ∈ Far G c y, ((b - G.degree u : ℝ) ^ 2 - (b - G.degree y) ^ 2))
        = (9 * a ^ 2 + 4 * a * b) * ∑ y : V with c y = s, (b - G.degree y : ℝ) ^ 2
          + 4 * a * ∑ y : V with c y = s,
            ∑ u ∈ Far G c y, ((b - G.degree u : ℝ) ^ 2 - (b - G.degree y) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← Finset.mul_sum, h2'] at h2
    have h3 : ∑ y : V with c y = s, ∑ u ∈ Far G c y,
        (((b - G.degree u) ^ 2 : ℝ) - (b - G.degree y) ^ 2) = 0 := by
      have h4 : ∀ f : V → V → ℝ, ∑ y : V with c y = s, ∑ u ∈ Far G c y, f y u
          = ∑ y : V with c y = s, ∑ u ∈ Far G c y, f u y := by
        intro f
        refine Finset.sum_comm' ?_
        intro y u
        rw [far_symm G y u]
        simp only [Far, Sd, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h2.1.1.symm.trans h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h2.1.1.trans h1, h2⟩
      have h5 := h4 (fun y u => ((b - G.degree u) ^ 2 : ℝ) - (b - G.degree y) ^ 2)
      have h6 : ∑ y : V with c y = s, ∑ u ∈ Far G c y,
          (((b - G.degree y) ^ 2 : ℝ) - (b - G.degree u) ^ 2)
          = - ∑ y : V with c y = s, ∑ u ∈ Far G c y,
          (((b - G.degree u) ^ 2 : ℝ) - (b - G.degree y) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      linarith
    have h7 : ∑ y : V with c y = s, (b - G.degree y : ℝ) ^ 2 = a * b ^ 2 - 2 * b * E + DA := by
      have : ∀ y : V, (b - G.degree y : ℝ) ^ 2 = b ^ 2 - 2 * b * G.degree y + G.degree y ^ 2 := by
        intro y; ring
      simp only [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hE, hDA,
        Finset.sum_const, nsmul_eq_mul, ha]
    rw [h3, h7] at h2
    linarith
  · -- the main sum
    obtain ⟨m, hm⟩ : ∃ m, m = a + b - 1 := ⟨_, rfl⟩
    have hdegsum : ∀ g : V → ℝ, ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u, g u
        = ∑ u : V with c u = s, (G.degree u : ℝ) * g u := by
      intro g
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 : ∀ y ∈ ({y : V | c y = s} : Finset V),
        ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u, R G y u v
        ≤ (1 + G.degree y) * (E - G.degree y) + m * E
          - m * ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u,
              (if G.Adj y v then (1:ℝ) else 0)
          + (∑ u ∈ Far G c y, (G.degree u : ℝ) * kap G c y u + a * (b - G.degree y) ^ 2 / 4) := by
      intro y hy
      have hy' : c y = s := by simpa using hy
      have b1 : ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u, R G y u v
          ≤ ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u,
            (((if u ≠ y then 1 + (G.degree y : ℝ) else 0) + m)
              - m * (if G.Adj y v then (1:ℝ) else 0)
              + (if u ∈ Far G c y then kap G c y u + ppi G c y u v else 0)) := by
        refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
        have hu : c u = s := by simpa using hu
        have := R_bound G hc (y := y) (hu.trans hy'.symm) (by simpa using hv : G.Adj u v)
        rw [hn] at this
        refine this.trans (le_of_eq ?_)
        by_cases h : G.Adj y v <;> simp only [h, ite_true, ite_false, hm] <;> ring
      refine b1.trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have t1 : ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u,
          (if u ≠ y then 1 + (G.degree y : ℝ) else 0) = (1 + G.degree y) * (E - G.degree y) := by
        rw [hdegsum, ← hE, ← Finset.add_sum_erase _ _ hy, ← Finset.add_sum_erase _ _ hy,
          add_sub_cancel_left, Finset.mul_sum]
        simp only [ne_eq, not_true_eq_false, ite_false, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [ite_eq_left (Finset.ne_of_mem_erase hu)]; ring
      have t2 : ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u, m
          = m * E := by
        rw [hdegsum, ← Finset.sum_mul, hE]; ring
      have t3 : ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u,
          (if u ∈ Far G c y then kap G c y u + ppi G c y u v else 0)
          ≤ ∑ u ∈ Far G c y, (G.degree u : ℝ) * kap G c y u + a * (b - G.degree y) ^ 2 / 4 := by
        have hFs : Far G c y ⊆ ({u : V | c u = s} : Finset V) := by
          intro u hu
          simp only [Far, Sd, mem_filter, mem_univ, true_and] at hu ⊢
          exact hu.1.1.trans hy'
        have e1 : ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u,
            (if u ∈ Far G c y then kap G c y u + ppi G c y u v else 0)
            = ∑ u ∈ Far G c y, ∑ v ∈ G.neighborFinset u, (kap G c y u + ppi G c y u v) := by
          rw [← Finset.sum_subset hFs]
          · refine Finset.sum_congr rfl fun u hu => ?_
            simp only [hu, ite_true]
          · intro u _ hu
            simp only [hu, ite_false, Finset.sum_const_zero]
        have e2 : ∀ u ∈ Far G c y, ∑ v ∈ G.neighborFinset u, (kap G c y u + ppi G c y u v)
            ≤ (G.degree u : ℝ) * kap G c y u + (b - G.degree y) ^ 2 / 4 := by
          intro u hu
          have := ppi_sum G hc hu
          rw [hWd y hy'] at this
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            SimpleGraph.card_neighborFinset_eq_degree]
          linarith
        rw [e1]
        refine (Finset.sum_le_sum e2).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have e3 : (#(Far G c y) : ℝ) ≤ a :=
          le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (hSd y hy')
        have := mul_le_mul_of_nonneg_right e3 (by positivity : 0 ≤ (b - G.degree y : ℝ) ^ 2 / 4)
        linarith
      rw [t1, t2]
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have k1 : ∑ y : V with c y = s, ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u,
        (if G.Adj y v then (1:ℝ) else 0) = DB := by
      have : ∀ y : V, ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u,
          (if G.Adj y v then (1:ℝ) else 0)
          = ∑ v : V with c v = !s, (G.degree v : ℝ) * (if G.Adj y v then (1:ℝ) else 0) :=
        fun y => swap_side G hc s _
      simp only [this]
      rw [Finset.sum_comm, ← hDB]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv : c v = !s := by simpa using hv
      rw [← Finset.mul_sum, Finset.sum_boole, sq]
      congr 2
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨_, h⟩; exact h.symm
      · intro h
        refine ⟨?_, h.symm⟩
        have := hc _ _ h
        revert hv this; cases c y <;> cases c v <;> cases s <;> simp
    have k2 : ∑ y : V with c y = s, (1 + (G.degree y : ℝ)) * (E - G.degree y)
        = a * E + E ^ 2 - E - DA := by
      have : ∀ y : V, (1 + (G.degree y : ℝ)) * (E - G.degree y)
          = E + E * G.degree y - G.degree y - G.degree y ^ 2 := by intro y; ring
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hE, hDA, Finset.sum_const, nsmul_eq_mul, ha]
      ring
    rw [k1, k2, Finset.sum_const, nsmul_eq_mul, ha, hm]
    linarith

end

/-- **Upper bound**: `espr(G) ≤ n⁴/8` for every bipartite graph on `n` vertices. -/
theorem espr_le {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsBipartite) :
    (espr G : ℝ) ≤ (Fintype.card V : ℝ) ^ 4 / 8 := by
  classical
  obtain ⟨col⟩ := hG
  let c : V → Bool := fun v => decide (col v = 0)
  have hc : ∀ u v, G.Adj u v → c u ≠ c v := by
    intro u v h
    have := col.valid h
    simp only [c, ne_eq, decide_eq_decide]
    intro h2
    apply this
    generalize col u = p at *
    generalize col v = q at *
    revert p q; decide
  have hR : ∀ y u v, R G y u v = R G y v u := by intro y u v; unfold R; ring
  -- sum over edges
  have main : (espr G : ℝ) = ∑ y : V, ∑ e ∈ G.edgeFinset, Sym2.lift ⟨R G y, hR y⟩ e := by
    rw [Finset.sum_comm]
    unfold espr
    push_cast
    have : ∀ e ∈ G.edgeFinset, ((Sym2.lift ⟨esprPair G, esprPair_comm G⟩ e : ℕ) : ℝ)
        = ∑ y : V, Sym2.lift ⟨R G y, hR y⟩ e := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        intro h
        have h : G.Adj u v := by simpa using h
        simpa using esprPair_eq G h.ne
    rw [← Finset.sum_congr rfl this]
  have hdeg : ∀ s : Bool, ∑ u : V with c u = s, (G.degree u : ℝ) = #G.edgeFinset := by
    intro s
    have := sum_edges G c hc s (fun _ _ => 1) (fun _ _ => rfl)
    have e : ∀ e ∈ G.edgeFinset, Sym2.lift ⟨fun (_ _ : V) => (1:ℝ), fun _ _ => rfl⟩ e = 1 := by
      intro e _; induction e using Sym2.ind with
      | _ u v => rfl
    rw [Finset.sum_congr rfl e] at this
    simpa using this.symm
  have split : ∀ f : V → ℝ, ∑ y : V, f y = ∑ y : V with c y = true, f y
      + ∑ y : V with c y = false, f y := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => c y = true)]
    simp only [Bool.not_eq_true]
  have n1 : (Fintype.card V : ℝ) = #{x : V | c x = true} + #{x : V | c x = false} := by
    have := split (fun _ => 1)
    simpa using this
  set a : ℝ := ((#{x : V | c x = true} : ℕ) : ℝ) with ha
  set b : ℝ := ((#{x : V | c x = false} : ℕ) : ℝ) with hb
  set E : ℝ := ((#G.edgeFinset : ℕ) : ℝ) with hE
  set DA : ℝ := ∑ u : V with c u = true, (G.degree u : ℝ) ^ 2 with hDA
  set DB : ℝ := ∑ u : V with c u = false, (G.degree u : ℝ) ^ 2 with hDB
  obtain ⟨PA, hPA, SA⟩ := side_bound G hc true a b E DA DB rfl rfl (hdeg true) rfl rfl
  obtain ⟨PB, hPB, SB⟩ := side_bound G hc false b a E DB DA rfl rfl (hdeg false) rfl rfl
  have E0 : 0 ≤ E := by positivity
  have total : (espr G : ℝ) ≤ 2 * E ^ 2 + (a + b) ^ 2 * E - (a + b) * (DA + DB) + PA + PB
      - 2 * E := by
    rw [main, split]
    have r1 : ∀ s : Bool, ∑ y : V with c y = s, ∑ e ∈ G.edgeFinset, Sym2.lift ⟨R G y, hR y⟩ e
        = ∑ y : V with c y = s, ∑ u : V with c u = s, ∑ v ∈ G.neighborFinset u, R G y u v :=
      fun s => Finset.sum_congr rfl fun y _ => sum_edges G c hc s (R G y) (hR y)
    rw [r1, r1]
    linarith
  rw [n1]
  -- degrees are at most the size of the other side
  have degle : ∀ s : Bool, ∀ u, c u = s → (G.degree u : ℝ) ≤ #{x : V | c x = !s} := by
    intro s u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : G.neighborFinset u ⊆ ({x : V | c x = !s} : Finset V) := by
      intro v hv
      have := hc _ _ (by simpa using hv : G.Adj u v)
      simp only [mem_filter, mem_univ, true_and]
      revert hu this; cases c u <;> cases c v <;> cases s <;> simp
    exact_mod_cast Finset.card_le_card this
  have sq1 : ∀ s : Bool, ∀ m : ℝ, (#{x : V | c x = !s} : ℝ) = m →
      (#{x : V | c x = s} : ℝ) * m ^ 2 - 2 * m * E + ∑ u : V with c u = s, (G.degree u : ℝ) ^ 2
      ≤ m * ((#{x : V | c x = s} : ℝ) * m - E) := by
    intro s m hm
    have h1 : ∑ u : V with c u = s, (G.degree u : ℝ) ^ 2 ≤ ∑ u : V with c u = s, m * G.degree u := by
      refine Finset.sum_le_sum fun u hu => ?_
      have := degle s u (by simpa using hu)
      rw [hm] at this
      nlinarith [(Nat.cast_nonneg (G.degree u) : (0:ℝ) ≤ _)]
    rw [← Finset.mul_sum, hdeg] at h1
    linarith
  have cs : ∀ s : Bool, E ^ 2 ≤ (#{x : V | c x = s} : ℝ) * ∑ u : V with c u = s, (G.degree u : ℝ) ^ 2 := by
    intro s
    have := sq_sum_le_card_mul_sum_sq (s := ({x : V | c x = s} : Finset V)) (f := fun u => (G.degree u : ℝ))
    rwa [hdeg] at this
  have Eab : E ≤ a * b := by
    rw [← hdeg true]
    have := Finset.sum_le_card_nsmul ({x : V | c x = true} : Finset V) (fun u => (G.degree u : ℝ)) b
      (fun u hu => degle true u (by simpa using hu))
    rwa [nsmul_eq_mul] at this
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  rcases eq_or_lt_of_le a0 with h | h
  · have hE0 : E = 0 := le_antisymm (by rw [← h] at Eab; simpa using Eab) E0
    have : (espr G : ℝ) = 0 := by
      have : G.edgeFinset = ∅ := Finset.card_eq_zero.1 (by
        rw [hE] at hE0; exact_mod_cast hE0)
      rw [main, this]; simp
    rw [this]; positivity
  rcases eq_or_lt_of_le b0 with h' | h'
  · have hE0 : E = 0 := le_antisymm (by rw [← h'] at Eab; simpa using Eab) E0
    have : (espr G : ℝ) = 0 := by
      have : G.edgeFinset = ∅ := Finset.card_eq_zero.1 (by
        rw [hE] at hE0; exact_mod_cast hE0)
      rw [main, this]; simp
    rw [this]; positivity
  have := final a b E DA DB PA PB h h' E0 Eab (cs true) (cs false) (sq1 true b rfl)
    (by have := sq1 false a rfl; linarith) hPA (by linarith [hPB])
  linarith

/-- **Lower bound**: the balanced complete bipartite graph. -/
lemma lower (n : ℕ) (hn : 1 ≤ n) : ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsBipartite ∧
    (n : ℝ) ^ 4 / 8 - 1 * (n : ℝ) ^ 2 ≤ espr G := by
  classical
  let k := n / 2
  let c : Fin n → Bool := fun i => decide (i.val < k)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => c u ≠ c v
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hG : ∀ u v, G.Adj u v ↔ c u ≠ c v := fun _ _ => Iff.rfl
  have cardT : #{x : Fin n | c x = true} = k := by
    have : ({x : Fin n | c x = true} : Finset (Fin n)) = Finset.univ.filter (fun x => x.val < k) := by
      ext x; simp [c]
    rw [this, Fin.card_filter_val_lt]
    omega
  have cardF : #{x : Fin n | c x = false} = n - k := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun x => c x = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨G, ?_, ?_, ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · rw [huv]
    have h2 : 2 ≤ n := by
      by_contra h
      apply huv; ext; omega
    by_cases h : c u = c v
    · have : ∃ w, c w ≠ c u := by
        cases hu : c u
        · exact ⟨⟨0, by omega⟩, by simp [c, k]; omega⟩
        · exact ⟨⟨k, by omega⟩, by simp [c]⟩
      obtain ⟨w, hw⟩ := this
      have h1 : G.Adj u w := hw.symm
      have h2 : G.Adj w v := by rw [hG, ← h]; exact hw
      exact h1.reachable.trans h2.reachable
    · exact SimpleGraph.Adj.reachable h
  · exact ⟨SimpleGraph.Coloring.mk (fun v => if c v then (0 : Fin 2) else 1) (by
      intro u v h
      have h : c u ≠ c v := h
      revert h; cases c u <;> cases c v <;> simp)⟩
  · let o : Fin n → ℝ := fun x => (#{z : Fin n | c z ≠ c x} : ℝ)
    have hoT : ∀ x, c x = true → o x = ((n - k : ℕ) : ℝ) := by
      intro x hx; simp only [o, hx, ← cardF]; simp
    have hoF : ∀ x, c x = false → o x = (k : ℝ) := by
      intro x hx; simp only [o, hx, ← cardT]; simp
    have one : ∀ x v, x ≠ v → (1:ℝ) ≤ closerCount G x v := by
      intro x v h
      have : 0 < closerCount G x v := by
        unfold closerCount
        refine Finset.card_pos.2 ⟨x, ?_⟩
        simp only [mem_filter, mem_univ, true_and, SimpleGraph.edist_self]
        exact pos_iff_ne_zero.2 (fun h' => h (SimpleGraph.edist_eq_zero_iff.1 h'))
      exact_mod_cast this
    have big : ∀ x v, c x ≠ c v → o x ≤ closerCount G x v := by
      intro x v h
      have hv : v ∈ ({z : Fin n | c z ≠ c x} : Finset (Fin n)) := by simpa using h.symm
      have h1 : #(insert x (({z : Fin n | c z ≠ c x} : Finset (Fin n)).erase v))
          = #{z : Fin n | c z ≠ c x} := by
        rw [Finset.card_insert_of_notMem (by simp)]
        exact Finset.card_erase_add_one hv
      have h2 : insert x (({z : Fin n | c z ≠ c x} : Finset (Fin n)).erase v)
          ⊆ ({z : Fin n | G.edist z x < G.edist z v} : Finset (Fin n)) := by
        intro z hz
        simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and] at hz ⊢
        rcases hz with rfl | ⟨hz1, hz2⟩
        · rw [SimpleGraph.edist_self]
          exact pos_iff_ne_zero.2 (fun h' => h (by rw [SimpleGraph.edist_eq_zero_iff.1 h']))
        · rw [SimpleGraph.edist_eq_one_iff_adj.2 ((hG z x).2 hz2)]
          have a0 : G.edist z v ≠ 0 := fun h' => hz1 (SimpleGraph.edist_eq_zero_iff.1 h')
          have a1 : G.edist z v ≠ 1 := fun h' => by
            have := (hG z v).1 (SimpleGraph.edist_eq_one_iff_adj.1 h')
            revert h hz2 this; cases c x <;> cases c v <;> cases c z <;> simp
          exact lt_of_le_of_ne (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 a0)) a1.symm
      have h3 := Finset.card_le_card h2
      rw [h1] at h3
      have h4 : #{z : Fin n | c z ≠ c x} ≤ closerCount G x v := by
        unfold closerCount; exact h3
      exact Nat.cast_le.2 h4
    have hkn : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub (Nat.div_le_self n 2)
    have so : ∑ x, (o x + 1) = 2 * (k * (n - k : ℝ)) + n := by
      rw [Finset.sum_add_distrib,
        ← Finset.sum_filter_add_sum_filter_not univ (fun x => c x = true),
        Finset.sum_congr rfl (fun x hx => hoT x (by simpa using hx)),
        Finset.sum_congr (s₁ := filter (fun x => ¬ c x = true) univ) rfl
          (fun x hx => hoF x (by simpa using hx))]
      simp only [Finset.sum_const, nsmul_eq_mul, Bool.not_eq_true, cardT, cardF, hkn,
        Finset.card_univ, Fintype.card_fin]
      ring
    have pair : ∀ u v, c u ≠ c v → 2 * (k * (n - k : ℝ)) - 2 ≤ esprPair G u v := by
      intro u v h
      have huv : u ≠ v := fun e => h (by rw [e])
      have e : (univ.filter fun x : Fin n => x ≠ u ∧ x ≠ v) = (univ.erase u).erase v := by
        ext x; simp [and_comm]
      have e' : (esprPair G u v : ℝ)
          = ∑ x ∈ (univ.erase u).erase v, ((closerCount G x u : ℝ) + closerCount G x v) := by
        rw [← e]; unfold esprPair; push_cast; congr!
      have s1 := Finset.add_sum_erase univ (fun x => o x + 1) (mem_univ u)
      have s2 := Finset.add_sum_erase (univ.erase u) (fun x => o x + 1)
        (mem_erase.2 ⟨huv.symm, mem_univ v⟩)
      have ouv : o u + o v = n := by
        cases hu : c u <;> cases hv : c v
        · exact absurd (hu.trans hv.symm) h
        · rw [hoF u hu, hoT v hv, hkn]; ring
        · rw [hoT u hu, hoF v hv, hkn]; ring
        · exact absurd (hu.trans hv.symm) h
      have le : ∑ x ∈ (univ.erase u).erase v, (o x + 1)
          ≤ ∑ x ∈ (univ.erase u).erase v, ((closerCount G x u : ℝ) + closerCount G x v) := by
        refine Finset.sum_le_sum fun x hx => ?_
        simp only [mem_erase, mem_univ, and_true] at hx
        by_cases hx1 : c x = c u
        · have := big x v (by rw [hx1]; exact h)
          have := one x u hx.2
          linarith
        · have := big x u hx1
          have := one x v hx.1
          linarith
      rw [e']
      beta_reduce at s1 s2
      linarith
    have tot : (espr G : ℝ) = ∑ u : Fin n with c u = true, ∑ v ∈ G.neighborFinset u,
        (esprPair G u v : ℝ) := by
      rw [← sum_edges G c (fun u v h => h) true (fun u v => (esprPair G u v : ℝ))
        (fun u v => congrArg Nat.cast (esprPair_comm G u v))]
      unfold espr
      push_cast
      have : ∀ e ∈ G.edgeFinset, ((Sym2.lift ⟨esprPair G, esprPair_comm G⟩ e : ℕ) : ℝ)
          = Sym2.lift ⟨fun u v => (esprPair G u v : ℝ), fun u v => congrArg Nat.cast (esprPair_comm G u v)⟩ e := by
        intro e _
        induction e using Sym2.ind with
        | _ u v => rfl
      rw [← Finset.sum_congr rfl this]
      congr!
    have low : ∑ u : Fin n with c u = true, ∑ v ∈ G.neighborFinset u,
        (2 * (k * (n - k : ℝ)) - 2) ≤ espr G := by
      rw [tot]
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
        pair u v (by simpa using hv)
    have inner : ∀ u ∈ ({u : Fin n | c u = true} : Finset (Fin n)), ∑ v ∈ G.neighborFinset u,
        (2 * (k * (n - k : ℝ)) - 2) = (n - k) * (2 * (k * (n - k : ℝ)) - 2) := by
      intro u hu
      have hu : c u = true := by simpa using hu
      have : G.neighborFinset u = ({x : Fin n | c x = false} : Finset (Fin n)) := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, hG, hu, mem_filter, mem_univ, true_and]
        cases c x <;> simp
      rw [Finset.sum_const, this, cardF, nsmul_eq_mul, hkn]
    rw [Finset.sum_congr rfl inner, Finset.sum_const, cardT, nsmul_eq_mul] at low
    refine le_trans ?_ low
    have h2 : (n : ℝ) = 2 * k ∨ (n : ℝ) = 2 * k + 1 := by
      have : n = 2 * k ∨ n = 2 * k + 1 := by omega
      rcases this with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have k0 : (0:ℝ) ≤ k := by positivity
    rcases h2 with h | h <;> rw [h] <;> nlinarith [sq_nonneg (k : ℝ)]

/-- **Conjecture 4.6** of L. Tang, *Extremal Bounds on Peripherality Measures*, arXiv:2306.15702:
"The maximum value of `espr(G)` over all bipartite `n`-vertex graphs `G` is `n⁴/8 - O(n²)`."

There is a constant `C` such that for every `n ≥ 1` the maximum `M` of `espr(G)` over all bipartite
graphs `G` on `n` vertices exists and satisfies `n⁴/8 - C n² ≤ M ≤ n⁴/8`; and the same holds when
only connected bipartite graphs are admitted (this covers both readings of the word "graph"). -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (∃ M : ℕ, IsGreatest {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ espr G = m} M ∧
      (n : ℝ) ^ 4 / 8 - C * (n : ℝ) ^ 2 ≤ M ∧ (M : ℝ) ≤ (n : ℝ) ^ 4 / 8) ∧
    (∃ M : ℕ, IsGreatest
        {m : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsBipartite ∧ espr G = m} M ∧
      (n : ℝ) ^ 4 / 8 - C * (n : ℝ) ^ 2 ≤ M ∧ (M : ℝ) ≤ (n : ℝ) ^ 4 / 8)

lemma exists_max (n : ℕ) (P : SimpleGraph (Fin n) → Prop) (hP : ∃ G, P G) :
    ∃ M : ℕ, IsGreatest {m : ℕ | ∃ G : SimpleGraph (Fin n), P G ∧ espr G = m} M := by
  have hfin : ({m : ℕ | ∃ G : SimpleGraph (Fin n), P G ∧ espr G = m}).Finite :=
    (Set.finite_range (fun G : SimpleGraph (Fin n) => espr G)).subset
      (by rintro m ⟨G, _, rfl⟩; exact ⟨G, rfl⟩)
  obtain ⟨G, hG⟩ := hP
  obtain ⟨M, hM⟩ := hfin.exists_maximal ⟨_, G, hG, rfl⟩
  exact ⟨M, hM.1, fun m hm => (le_total m M).elim id (fun h => hM.2 hm h)⟩

theorem solution : Statement := by
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨K, hK1, hK2, hK3⟩ := lower n hn
  constructor
  · obtain ⟨M, hM⟩ := exists_max n (fun G => G.IsBipartite) ⟨K, hK2⟩
    refine ⟨M, hM, hK3.trans (by exact_mod_cast hM.2 ⟨K, hK2, rfl⟩), ?_⟩
    obtain ⟨G, hG, rfl⟩ := hM.1
    simpa using espr_le G hG
  · obtain ⟨M, hM⟩ := exists_max n (fun G => G.Connected ∧ G.IsBipartite) ⟨K, hK1, hK2⟩
    simp only [and_assoc] at hM
    refine ⟨M, hM, hK3.trans (by exact_mod_cast hM.2 ⟨K, hK1, hK2, rfl⟩), ?_⟩
    obtain ⟨G, _, hG, rfl⟩ := hM.1
    simpa using espr_le G hG

end Swarm
