import Mathlib

namespace Swarm

/-- The composition `f_1^n = f_n ∘ ⋯ ∘ f_1` of a sequence of maps `f_1, f_2, …`, with
`f_1^0 = id`. The value `f 0` is never used. -/
def iter {X : Type} (f : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | n + 1 => f (n + 1) ∘ iter f n

/-- `A ⊆ {1, 2, 3, …}` is syndetic: there is a positive integer `M` such that
`{i, i + 1, …, i + M}` meets `A` for every `i ≥ 1`. -/
def Syndetic (A : Set ℕ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ i : ℕ, 1 ≤ i → ∃ n ∈ A, i ≤ n ∧ n ≤ i + M

/-- The system is syndetically transitive: for all nonempty open `U, V` the set
`{n ≥ 1 : f_1^n(U) ∩ V ≠ ∅}` is syndetic. -/
def SyndeticallyTransitive {X : Type} [TopologicalSpace X] (f : ℕ → X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    Syndetic {n | 1 ≤ n ∧ (iter f n '' U ∩ V).Nonempty}

/-- The system is minimal: every point has a dense orbit `{x, f_1^1(x), f_1^2(x), …}`. -/
def Minimal {X : Type} [TopologicalSpace X] (f : ℕ → X → X) : Prop :=
  ∀ x : X, Dense (Set.range fun n => iter f n x)

/-- The system is sensitive: there is `δ > 0` such that every nonempty open `U` contains
`x, y` with `d(f_1^n(x), f_1^n(y)) > δ` for some `n ≥ 1`. -/
def Sensitive {X : Type} [MetricSpace X] (f : ℕ → X → X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ n, 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U, δ < dist (iter f n x) (iter f n y)

/-- The system is syndetically sensitive: there is `δ > 0` such that for every nonempty open
`U` the set `{n ≥ 1 : ∃ x, y ∈ U, d(f_1^n(x), f_1^n(y)) > δ}` is syndetic. -/
def SyndeticallySensitive {X : Type} [MetricSpace X] (f : ℕ → X → X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
    Syndetic {n | 1 ≤ n ∧ ∃ x ∈ U, ∃ y ∈ U, δ < dist (iter f n x) (iter f n y)}

/-- H. Zeng, "A note on multi-transitivity in non-autonomous discrete systems",
arXiv:2505.24657, Question 3, part on Theorem 18, read as an assertion: Theorem 18 remains
true without the hypothesis of uniform convergence. That is, for every compact metric space
`X` and every sequence of continuous maps `f_n : X → X` (`n ≥ 1`), if the non-autonomous
system is syndetically transitive but not minimal, then it is syndetically sensitive. -/
def Statement : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (f : ℕ → X → X),
    (∀ n, 1 ≤ n → Continuous (f n)) →
    SyndeticallyTransitive f → ¬ Minimal f → SyndeticallySensitive f

/-- The unit interval. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

/-- The positive reals. -/
abbrev P : Type := Set.Ioi (0 : ℝ)

lemma den_pos (t : P) (x : I) : 0 < 1 - (x : ℝ) + t * x := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨x, h0, h1⟩ := x
  have ht' : 0 < t := ht
  show 0 < 1 - x + t * x
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; norm_num
  · have := mul_pos ht' h
    linarith

/-- The homeomorphism `g_t(x) = t x / (1 - x + t x)` of `[0,1]`. -/
noncomputable def g (t : P) (x : I) : I :=
  ⟨t * x / (1 - x + t * x), by
    have hd := den_pos t x
    have ht : (0 : ℝ) < t := t.2
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    constructor
    · positivity
    · rw [div_le_one hd]; linarith⟩

lemma g_val (t : P) (x : I) : (g t x : ℝ) = t * x / (1 - x + t * x) := rfl

lemma g_cont (t : P) : Continuous (g t) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x : I => (t : ℝ) * (x : ℝ) := by fun_prop
  have h2 : Continuous fun x : I => 1 - (x : ℝ) + (t : ℝ) * (x : ℝ) := by fun_prop
  exact h1.div h2 (fun x => (den_pos t x).ne')

lemma g_cont_param (x : I) : Continuous fun t : P => g t x := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun t : P => (t : ℝ) * (x : ℝ) := by fun_prop
  have h2 : Continuous fun t : P => 1 - (x : ℝ) + (t : ℝ) * (x : ℝ) := by fun_prop
  exact h1.div h2 (fun t => (den_pos t x).ne')

lemma g_comp (r s t : P) (h : (r : ℝ) * s = t) (x : I) : g r (g s x) = g t x := by
  apply Subtype.ext
  have h1 := den_pos s x
  have h2 := den_pos r (g s x)
  have h3 := den_pos t x
  rw [g_val, g_val t x]
  rw [g_val] at h2 ⊢
  rw [div_eq_div_iff h2.ne' h3.ne', ← h]
  field_simp
  ring

/-- `t_0 = 1`, and `t_n = q_j` when `2^j` exactly divides `n ≥ 1`, where `(q_j)` is a dense
sequence of positive reals. -/
noncomputable def T (n : ℕ) : P :=
  if n = 0 then ⟨1, Set.mem_Ioi.2 one_pos⟩ else TopologicalSpace.denseSeq P (n.factorization 2)

/-- The maps `f_n = g_{t_n / t_{n-1}}`. -/
noncomputable def F (n : ℕ) : I → I :=
  g ⟨(T n : ℝ) / T (n - 1), Set.mem_Ioi.2 (div_pos (Set.mem_Ioi.1 (T n).2) (Set.mem_Ioi.1 (T (n - 1)).2))⟩

lemma iter_F (n : ℕ) (x : I) : iter F n x = g (T n) x := by
  induction n with
  | zero =>
    apply Subtype.ext
    simp [iter, g_val, T]
  | succ n ih =>
    show F (n + 1) (iter F n x) = _
    rw [ih]
    apply g_comp
    have : (T n : ℝ) ≠ 0 := (show (0 : ℝ) < T n from (T n).2).ne'
    simp only [Nat.add_sub_cancel]
    field_simp

/-- Every value `q_j` is taken in every window of length `2^(j+1)`. -/
lemma T_window (j i : ℕ) : ∃ n, 1 ≤ n ∧ i ≤ n ∧ n ≤ i + 2 ^ (j + 1) ∧
    T n = TopologicalSpace.denseSeq P j := by
  have hp : 0 < 2 ^ j := by positivity
  set k := i / 2 ^ (j + 1) with hk
  have e : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have h1 : 2 ^ (j + 1) * k + i % 2 ^ (j + 1) = i := Nat.div_add_mod _ _
  have h2 : i % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (by positivity)
  have key : ∀ m : ℕ, T (2 ^ j * (2 * m + 1)) = TopologicalSpace.denseSeq P j := by
    intro m
    have hne : 2 ^ j * (2 * m + 1) ≠ 0 := by positivity
    have : (2 ^ j * (2 * m + 1)).factorization 2 = j := by
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * m + 1 by omega), add_zero,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    simp only [T, hne, ite_false, this]
  have e1 : 2 ^ j * (2 * k + 1) = 2 ^ (j + 1) * k + 2 ^ j := by ring
  have e2 : 2 ^ j * (2 * (k + 1) + 1) = 2 ^ (j + 1) * k + 2 ^ (j + 1) + 2 ^ j := by ring
  by_cases hc : i ≤ 2 ^ j * (2 * k + 1)
  · exact ⟨_, by omega, hc, by omega, key k⟩
  · exact ⟨2 ^ j * (2 * (k + 1) + 1), by omega, by omega, by omega, key (k + 1)⟩

/-- A nonempty open subset of `[0,1]` contains a point of the open interval. -/
lemma exists_interior (U : Set I) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, 0 < (x : ℝ) ∧ (x : ℝ) < 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hx
  have h0 := x.2.1
  have h1 := x.2.2
  set s := min (ε / 2) (1 / 2) with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ ε / 2 := min_le_left _ _
  have s2 : s ≤ 1 / 2 := min_le_right _ _
  -- move from `x` towards `1/2`
  refine ⟨⟨(1 - s) * x + s * (1 / 2), by constructor <;> nlinarith⟩, hb ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> simp only <;> nlinarith
  · simp only; nlinarith
  · simp only; nlinarith

lemma F_transitive : SyndeticallyTransitive F := by
  intro U V hU hV hUn hVn
  obtain ⟨x, hxU, hx0, hx1⟩ := exists_interior U hU hUn
  obtain ⟨y, hyV, hy0, hy1⟩ := exists_interior V hV hVn
  have a : 0 < 1 - (x : ℝ) := by linarith
  have b : 0 < 1 - (y : ℝ) := by linarith
  let t : P := ⟨y * (1 - x) / (x * (1 - y)), by
    show 0 < (y : ℝ) * (1 - x) / (x * (1 - y)); positivity⟩
  have ht : g t x = y := by
    apply Subtype.ext
    have hd := den_pos t x
    rw [g_val, div_eq_iff hd.ne']
    show (y : ℝ) * (1 - x) / (x * (1 - y)) * x
      = y * (1 - x + (y : ℝ) * (1 - x) / (x * (1 - y)) * x)
    field_simp
    ring
  obtain ⟨_, hs, j, rfl⟩ := (TopologicalSpace.denseRange_denseSeq P).exists_mem_open
    (hV.preimage (g_cont_param x)) ⟨t, by show g t x ∈ V; rw [ht]; exact hyV⟩ |>.elim
      (fun j hj => (⟨_, hj, j, rfl⟩ : ∃ s, s ∈ (fun t : P => g t x) ⁻¹' V ∧
        ∃ j, TopologicalSpace.denseSeq P j = s))
  refine ⟨2 ^ (j + 1), by positivity, fun i _ => ?_⟩
  obtain ⟨n, h1, h2, h3, h4⟩ := T_window j i
  refine ⟨n, ⟨h1, iter F n x, ⟨x, hxU, rfl⟩, ?_⟩, h2, h3⟩
  rw [iter_F, h4]
  exact hs

lemma F_not_minimal : ¬ Minimal F := by
  intro h
  let z : I := ⟨0, by norm_num, by norm_num⟩
  let o : I := ⟨1, by norm_num, by norm_num⟩
  have hz : (Set.range fun n => iter F n z) ⊆ {z} := by
    rintro _ ⟨n, rfl⟩
    show iter F n z = z
    rw [iter_F]
    apply Subtype.ext
    simp [g_val, z]
  have : o ∈ closure (Set.range fun n => iter F n z) := h z o
  have h2 := closure_mono hz this
  rw [closure_singleton] at h2
  have := congrArg Subtype.val (Set.mem_singleton_iff.1 h2)
  simp [o, z] at this

/-- On `[1/3, 2/3]` all the maps `g_t` are Lipschitz with the constant `9/4`. -/
lemma g_lip (t : P) (x y : I) (hx : 1 / 3 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 / 3)
    (hy : 1 / 3 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 / 3) :
    dist (g t x) (g t y) ≤ 9 / 4 * dist x y := by
  have ht : (0 : ℝ) < t := t.2
  have hdx := den_pos t x
  have hdy := den_pos t y
  have e : (g t x : ℝ) - g t y
      = t / ((1 - x + t * x) * (1 - y + t * y)) * ((x : ℝ) - y) := by
    rw [g_val, g_val]
    field_simp
    ring
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, e, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  have lx : (1 + (t : ℝ)) / 3 ≤ 1 - x + t * x := by nlinarith [hx.1, hx.2]
  have ly : (1 + (t : ℝ)) / 3 ≤ 1 - y + t * y := by nlinarith [hy.1, hy.2]
  have := mul_le_mul lx ly (by positivity) hdx.le
  nlinarith [sq_nonneg ((t : ℝ) - 1)]

/-- The system is not even sensitive. -/
lemma F_not_sensitive : ¬ Sensitive F := by
  rintro ⟨δ, hδ, h⟩
  let c : I := ⟨1 / 2, by norm_num, by norm_num⟩
  set r := min (1 / 6) (δ / 9) with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 / 6 := min_le_left _ _
  have r2 : r ≤ δ / 9 := min_le_right _ _
  obtain ⟨n, -, x, hx, y, hy, hxy⟩ :=
    h (Metric.ball c r) Metric.isOpen_ball ⟨c, Metric.mem_ball_self r0⟩
  have hd : dist x y < r + r :=
    (dist_triangle_right x y c).trans_lt (add_lt_add hx hy)
  have mid : ∀ u ∈ Metric.ball c r, 1 / 3 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 / 3 := by
    intro u hu
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hu
    simp only [c] at hu
    constructor <;> linarith [hu.1, hu.2]
  have := g_lip (T n) x y (mid x hx) (mid y hy)
  rw [iter_F, iter_F] at hxy
  linarith

lemma SyndeticallySensitive.sensitive {X : Type} [MetricSpace X] {f : ℕ → X → X}
    (h : SyndeticallySensitive f) : Sensitive f := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun U hU hUn => ?_⟩
  obtain ⟨M, -, hM⟩ := h U hU hUn
  obtain ⟨n, hn, -⟩ := hM 1 le_rfl
  exact ⟨n, hn⟩

/-- The answer is no: on `[0,1]` the maps `F n` are continuous, the system they generate is
syndetically transitive and not minimal, and it is not even sensitive. -/
theorem solution : ¬ Statement := fun h =>
  F_not_sensitive (h I F (fun _ _ => g_cont _) F_transitive F_not_minimal).sensitive

end Swarm
