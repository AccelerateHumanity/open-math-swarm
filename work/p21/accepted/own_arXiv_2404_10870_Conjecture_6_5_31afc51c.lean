import Mathlib

namespace Swarm

open Filter Topology

/-- The end point `S (w 0) * S (w 1) * ... * S (w (n-1))` of the path in the Cayley graph of `G`
that starts at the identity and whose successive steps are the entries of the tuple `S`
numbered by `w`. -/
def walkEnd {G : Type} [Group G] {k : ℕ} (S : Fin k → G) {n : ℕ} (w : Fin n → Fin k) : G :=
  (List.ofFn fun i => S (w i)).prod

/-- The word length `|g|` with respect to the tuple `S`: the distance from the identity to `g` in
the Cayley graph, that is, the least length of a path from the identity to `g`. -/
noncomputable def wordLength {G : Type} [Group G] {k : ℕ} (S : Fin k → G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ w : Fin n → Fin k, walkEnd S w = g}

/-- `E |x_n|` for the simple random walk `x_n` on the Cayley graph of `(G, S)` started at the
identity: each step is one of the `k` entries of `S`, chosen uniformly and independently, so the
expectation is the average of `|x_n|` over all `k ^ n` step sequences. -/
noncomputable def expectedDist {G : Type} [Group G] {k : ℕ} (S : Fin k → G) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin k, (wordLength S (walkEnd S w) : ℝ)) / (k : ℝ) ^ n

/-- The speed (drift, rate of escape) `σ(G, S) = lim E |x_n| / n`. The limit exists for every
generating tuple, see `speed_spec`. -/
noncomputable def speed {G : Type} [Group G] {k : ℕ} (S : Fin k → G) : ℝ :=
  limUnder atTop fun n : ℕ => expectedDist S n / n

/-- The tuple `S` is symmetric, `S = S⁻¹` (with multiplicities): inversion permutes its entries. -/
def IsSymmetricTuple {G : Type} [Group G] {k : ℕ} (S : Fin k → G) : Prop :=
  ∃ τ : Equiv.Perm (Fin k), ∀ i, S (τ i) = (S i)⁻¹

/-- Amenability of a discrete group: there is a finitely additive, left-invariant probability
measure defined on all subsets. -/
def IsAmenable (G : Type) [Group G] : Prop :=
  ∃ m : Set G → ℝ, (∀ A, 0 ≤ m A) ∧ m Set.univ = 1 ∧
    (∀ A B, Disjoint A B → m (A ∪ B) = m A + m B) ∧
    ∀ (g : G) (A : Set G), m ((fun x => g * x) '' A) = m A

/-- Conjecture 6.5 of M. Kassabov and I. Pak, "Monotone parameters on Cayley graphs of finitely
generated groups" (arXiv:2404.10870): let `G = ⟨S⟩` with `S` a finite symmetric generating tuple,
let `N` be a finitely generated nonamenable normal subgroup of `G`, and let `S'` be the projection
of `S` onto `G/N`. Then the speed of simple random walk strictly drops: `σ(G/N, S') < σ(G, S)`.
(The paper prints the inequality with the two sides exchanged; by its Proposition 6.4, which says
`σ(G/N, S') ≤ σ(G, S)`, this is a misprint. The printed version is refuted as well, see
`printed_version_false`.) -/
def Statement : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (S : Fin k → G),
    Subgroup.closure (Set.range S) = ⊤ → IsSymmetricTuple S →
    ∀ (N : Subgroup G) [N.Normal], N.FG → ¬ IsAmenable N →
      speed (fun i => (QuotientGroup.mk (S i) : G ⧸ N)) < speed S

/-- Conjecture 6.5 of arXiv:2404.10870 with the inequality exactly as printed,
`σ(G, S) < σ(G/N, S')`. -/
def PrintedStatement : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (S : Fin k → G),
    Subgroup.closure (Set.range S) = ⊤ → IsSymmetricTuple S →
    ∀ (N : Subgroup G) [N.Normal], N.FG → ¬ IsAmenable N →
      speed S < speed (fun i => (QuotientGroup.mk (S i) : G ⧸ N))

/-! ### General facts on walks and word length -/

section general
variable {G H : Type} [Group G] [Group H] {k : ℕ}

lemma walkEnd_zero (S : Fin k → G) (w : Fin 0 → Fin k) : walkEnd S w = 1 := by
  simp [walkEnd]

lemma walkEnd_cons (S : Fin k → G) {n : ℕ} (a : Fin k) (w : Fin n → Fin k) :
    walkEnd S (Fin.cons a w : Fin (n + 1) → Fin k) = S a * walkEnd S w := by
  simp [walkEnd, List.ofFn_succ]

lemma walkEnd_append (S : Fin k → G) {m n : ℕ} (v : Fin m → Fin k) (w : Fin n → Fin k) :
    walkEnd S (Fin.append v w) = walkEnd S v * walkEnd S w := by
  have : (fun i => S (Fin.append v w i)) = Fin.append (fun i => S (v i)) (fun i => S (w i)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  simp only [walkEnd]
  rw [this, List.ofFn_fin_append, List.prod_append]

lemma map_walkEnd (φ : G →* H) (S : Fin k → G) {n : ℕ} (w : Fin n → Fin k) :
    φ (walkEnd S w) = walkEnd (fun i => φ (S i)) w := by
  simp only [walkEnd, map_list_prod, List.map_ofFn]
  rfl

lemma wordLength_le (S : Fin k → G) {n : ℕ} (w : Fin n → Fin k) :
    wordLength S (walkEnd S w) ≤ n := Nat.sInf_le ⟨w, rfl⟩

lemma exists_geodesic (S : Fin k → G) {n : ℕ} (w : Fin n → Fin k) :
    ∃ v : Fin (wordLength S (walkEnd S w)) → Fin k, walkEnd S v = walkEnd S w :=
  Nat.sInf_mem (s := {n : ℕ | ∃ v : Fin n → Fin k, walkEnd S v = walkEnd S w}) ⟨n, w, rfl⟩

lemma wordLength_map_le (φ : G →* H) (S : Fin k → G) {n : ℕ} (w : Fin n → Fin k) :
    wordLength (fun i => φ (S i)) (walkEnd (fun i => φ (S i)) w)
      ≤ wordLength S (walkEnd S w) := by
  obtain ⟨v, hv⟩ := exists_geodesic S w
  refine Nat.sInf_le ⟨v, ?_⟩
  rw [← map_walkEnd, hv, map_walkEnd]

lemma wordLength_mul_le (S : Fin k → G) {m n : ℕ} (v : Fin m → Fin k) (w : Fin n → Fin k) :
    wordLength S (walkEnd S v * walkEnd S w)
      ≤ wordLength S (walkEnd S v) + wordLength S (walkEnd S w) := by
  obtain ⟨v', hv⟩ := exists_geodesic S v
  obtain ⟨w', hw⟩ := exists_geodesic S w
  refine Nat.sInf_le ⟨Fin.append v' w', ?_⟩
  rw [walkEnd_append, hv, hw]

lemma expectedDist_nonneg (S : Fin k → G) (n : ℕ) : 0 ≤ expectedDist S n := by
  unfold expectedDist; positivity

lemma expectedDist_subadditive (S : Fin k → G) (hk : 0 < k) :
    Subadditive (expectedDist S) := by
  intro m n
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold expectedDist
  rw [div_add_div _ _ (by positivity) (by positivity), ← pow_add]
  gcongr
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  calc _ ≤ ∑ v : Fin m → Fin k, ∑ w : Fin n → Fin k,
        ((wordLength S (walkEnd S v) : ℝ) + wordLength S (walkEnd S w)) := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
        have := wordLength_mul_le S v w
        rw [← walkEnd_append] at this
        exact_mod_cast this
    _ = _ := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]

/-- The limit defining the speed exists, so `speed` is never a junk value. -/
theorem speed_spec (S : Fin k → G) (hk : 0 < k) :
    Tendsto (fun n : ℕ => expectedDist S n / n) atTop (𝓝 (speed S)) := by
  have h := (expectedDist_subadditive S hk).tendsto_lim
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (expectedDist_nonneg S n) (by positivity)⟩
  exact tendsto_nhds_limUnder ⟨_, h⟩

end general

/-! ### The example -/

/-- The free group on two generators. -/
abbrev F := FreeGroup (Fin 2)

/-- The four letters `x, x⁻¹, y, y⁻¹`. -/
abbrev L := Fin 2 × Bool

/-- The inverse letter. -/
def flip (a : L) : L := (a.1, !a.2)

/-- A letter as an element of the free group. -/
def let' (a : L) : F := FreeGroup.mk [a]

/-- Parity of the length of a word, as a homomorphism. -/
def par : F →* Multiplicative (ZMod 2) := FreeGroup.lift fun _ => Multiplicative.ofAdd 1

lemma par_let (a : L) : par (let' a) = Multiplicative.ofAdd 1 := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [par, let'] ; decide

lemma mk_cons (a : L) (l : List L) : (FreeGroup.mk (a :: l) : F) = let' a * FreeGroup.mk l := by
  simp [let']

lemma par_mk (l : List L) : par (FreeGroup.mk l) = Multiplicative.ofAdd (l.length : ZMod 2) := by
  induction l with
  | nil => rw [← FreeGroup.one_eq_mk]; simp
  | cons a l ih =>
    rw [mk_cons, map_mul, ih, par_let, ← ofAdd_add]
    congr 1
    push_cast [List.length_cons]
    ring

/-- The group `{(u, v) ∈ F × F : |u| ≡ |v| mod 2}`. -/
def G₀ : Subgroup (F × F) :=
  MonoidHom.eqLocus (par.comp (MonoidHom.fst F F)) (par.comp (MonoidHom.snd F F))

/-- The generator `(a, b)`. -/
def gen (p : L × L) : G₀ := ⟨(let' p.1, let' p.2), by
  change par (let' p.1) = par (let' p.2)
  rw [par_let, par_let]⟩

/-- A numbering of the sixteen pairs of letters. -/
noncomputable def e : Fin 16 ≃ L × L := (Fintype.equivFinOfCardEq (by simp)).symm

/-- The generating tuple: all sixteen pairs of letters. -/
noncomputable def S₀ (i : Fin 16) : G₀ := gen (e i)

/-- First coordinate. -/
def p₁ : G₀ →* F := (MonoidHom.fst F F).comp G₀.subtype
/-- Second coordinate. -/
def p₂ : G₀ →* F := (MonoidHom.snd F F).comp G₀.subtype

/-- The normal subgroup: the kernel of the second coordinate. -/
def N₀ : Subgroup G₀ := p₂.ker

instance : N₀.Normal := by unfold N₀; infer_instance

lemma let_flip (a : L) : let' (flip a) = (let' a)⁻¹ := by
  simp [let', flip, FreeGroup.invRev]

lemma flip_flip (a : L) : flip (flip a) = a := by simp [flip]

lemma let_injective : Function.Injective let' := by
  intro a b h
  have := congrArg FreeGroup.toWord h
  simpa [let', FreeGroup.toWord_mk] using this

lemma S₀_injective : Function.Injective S₀ := by
  intro i j h
  have h' := congrArg Subtype.val h
  have h1 := let_injective (congrArg Prod.fst h')
  have h2 := let_injective (congrArg Prod.snd h')
  exact e.injective (Prod.ext h1 h2)

lemma S₀_symm : IsSymmetricTuple S₀ := by
  let f : L × L ≃ L × L :=
    ⟨fun p => (flip p.1, flip p.2), fun p => (flip p.1, flip p.2),
      fun p => by simp [flip_flip], fun p => by simp [flip_flip]⟩
  refine ⟨(e.trans f).trans e.symm, fun i => ?_⟩
  apply Subtype.ext
  simp [S₀, gen, f, let_flip]

/-! Padding and the upper bound for the word length -/

lemma pad (l : List L) (d : ℕ) :
    ∃ l' : List L, l'.length = l.length + 2 * d ∧ (FreeGroup.mk l' : F) = FreeGroup.mk l := by
  induction d with
  | zero => exact ⟨l, by simp, rfl⟩
  | succ d ih =>
    obtain ⟨l', h1, h2⟩ := ih
    refine ⟨(0, true) :: flip (0, true) :: l', by simp [h1]; ring, ?_⟩
    rw [mk_cons, mk_cons, let_flip, mul_inv_cancel_left, h2]

lemma path_of_lists : ∀ (n : ℕ) (l₁ l₂ : List L), l₁.length = n → l₂.length = n →
    ∃ w : Fin n → Fin 16, p₁ (walkEnd S₀ w) = FreeGroup.mk l₁ ∧
      p₂ (walkEnd S₀ w) = FreeGroup.mk l₂ := by
  intro n
  induction n with
  | zero =>
    intro l₁ l₂ h1 h2
    rw [List.length_eq_zero_iff] at h1 h2
    subst h1 h2
    exact ⟨Fin.elim0, by simp [walkEnd_zero, ← FreeGroup.one_eq_mk]⟩
  | succ n ih =>
    intro l₁ l₂ h1 h2
    match l₁, l₂, h1, h2 with
    | a :: l₁, b :: l₂, h1, h2 =>
      obtain ⟨w, hw1, hw2⟩ := ih l₁ l₂ (by simpa using h1) (by simpa using h2)
      refine ⟨Fin.cons (e.symm (a, b)) w, ?_, ?_⟩
      · rw [walkEnd_cons, map_mul, hw1, mk_cons]
        simp [S₀, gen, p₁]
      · rw [walkEnd_cons, map_mul, hw2, mk_cons]
        simp [S₀, gen, p₂]

lemma G₀_ext {g h : G₀} (h1 : p₁ g = p₁ h) (h2 : p₂ g = p₂ h) : g = h :=
  Subtype.ext (Prod.ext h1 h2)

lemma exists_path (g : G₀) :
    ∃ w : Fin (max (p₁ g).norm (p₂ g).norm) → Fin 16, walkEnd S₀ w = g := by
  have hp : par (p₁ g) = par (p₂ g) := g.2
  have hpar : ((p₁ g).norm : ZMod 2) = ((p₂ g).norm : ZMod 2) := by
    rw [← FreeGroup.mk_toWord (x := p₁ g), ← FreeGroup.mk_toWord (x := p₂ g), par_mk, par_mk] at hp
    exact Multiplicative.ofAdd.injective hp
  rw [ZMod.natCast_eq_natCast_iff'] at hpar
  obtain ⟨l₁, h1, h1'⟩ := pad (p₁ g).toWord ((max (p₁ g).norm (p₂ g).norm - (p₁ g).norm) / 2)
  obtain ⟨l₂, h2, h2'⟩ := pad (p₂ g).toWord ((max (p₁ g).norm (p₂ g).norm - (p₂ g).norm) / 2)
  rw [FreeGroup.mk_toWord] at h1' h2'
  change _ = (p₁ g).norm + _ at h1
  change _ = (p₂ g).norm + _ at h2
  obtain ⟨w, hw1, hw2⟩ := path_of_lists (max (p₁ g).norm (p₂ g).norm) l₁ l₂ (by omega) (by omega)
  exact ⟨w, G₀_ext (hw1.trans h1') (hw2.trans h2')⟩

lemma upper (g : G₀) : wordLength S₀ g ≤ max (p₁ g).norm (p₂ g).norm :=
  Nat.sInf_le (exists_path g)

lemma S₀_generates : Subgroup.closure (Set.range S₀) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨w, hw⟩ := exists_path g
  rw [← hw]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨_, rfl⟩

/-! Lower bound for the length in the quotient -/

lemma norm_walkEnd_le {k : ℕ} (T : Fin k → F) (hT : ∀ i, (T i).norm ≤ 1) :
    ∀ {n : ℕ} (w : Fin n → Fin k), (walkEnd T w).norm ≤ n := by
  intro n
  induction n with
  | zero => intro w; simp [walkEnd_zero]
  | succ n ih =>
    intro w
    rw [← Fin.cons_self_tail w, walkEnd_cons]
    have := FreeGroup.norm_mul_le (T (w 0)) (walkEnd T (Fin.tail w))
    have := ih (Fin.tail w)
    have := hT (w 0)
    omega

/-- The projected tuple. -/
noncomputable def S₁ (i : Fin 16) : G₀ ⧸ N₀ := QuotientGroup.mk (S₀ i)

lemma lower {n : ℕ} (w : Fin n → Fin 16) :
    (p₂ (walkEnd S₀ w)).norm ≤ wordLength S₁ (walkEnd S₁ w) := by
  obtain ⟨v, hv⟩ := exists_geodesic S₁ w
  let φ : G₀ ⧸ N₀ →* F := QuotientGroup.kerLift p₂
  have hφ : ∀ i, φ (S₁ i) = p₂ (S₀ i) := fun i => rfl
  have h1 : p₂ (walkEnd S₀ w) = φ (walkEnd S₁ w) := by
    rw [map_walkEnd, map_walkEnd]; rfl
  have h2 := norm_walkEnd_le (fun i => φ (S₁ i))
    (fun i => by rw [hφ]; exact FreeGroup.norm_mk_le) v
  rw [← map_walkEnd, hv] at h2
  rw [h1]
  exact h2

lemma quot_le {n : ℕ} (w : Fin n → Fin 16) :
    wordLength S₁ (walkEnd S₁ w) ≤ wordLength S₀ (walkEnd S₀ w) :=
  wordLength_map_le (QuotientGroup.mk' N₀) S₀ w

/-! Second moment estimate for simple random walk on the 4-regular tree -/

lemma norm_let_mul (a : L) (g : F) : ((let' a * g).norm : ℝ) =
    if g.toWord.head? = some (flip a) then (g.norm : ℝ) - 1 else g.norm + 1 := by
  rcases a with ⟨i, b⟩
  have := FreeGroup.toWord_mk_mul_eq i b g
  unfold FreeGroup.norm let' flip
  rw [this]
  split_ifs with h
  · cases hg : g.toWord with
    | nil => rw [hg] at h; simp at h
    | cons c l => simp
  · simp

lemma step (g : F) (c : ℝ) (hc : 0 ≤ c) :
    ∑ a : L, (((let' a * g).norm : ℝ) - (c + 1 / 2)) ^ 2 ≤ 4 * ((g.norm : ℝ) - c) ^ 2 + 4 := by
  simp only [norm_let_mul]
  cases hg : g.toWord with
  | nil =>
    have : g.norm = 0 := by simp [FreeGroup.norm, hg]
    simp [this]
    nlinarith
  | cons h l =>
    rcases h with ⟨i, b⟩
    fin_cases i <;> cases b <;>
      simp [Fintype.sum_prod_type, flip] <;> nlinarith

lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → Fin 16) → ℝ) :
    ∑ w, f w = ∑ a : Fin 16, ∑ w : Fin n → Fin 16, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv fun _ => Fin 16).sum_comp, Fintype.sum_prod_type]
  rfl

lemma second_moment (q : L × L → L)
    (hq : ∀ f : L → ℝ, ∑ p : L × L, f (q p) = 4 * ∑ a, f a) (n : ℕ) :
    ∑ w : Fin n → Fin 16, (((walkEnd (fun i => let' (q (e i))) w).norm : ℝ) - n / 2) ^ 2
      ≤ (n : ℝ) * (16 : ℝ) ^ n := by
  induction n with
  | zero => simp [walkEnd_zero]
  | succ n ih =>
    rw [sum_cons, Finset.sum_comm]
    calc _ ≤ ∑ w : Fin n → Fin 16,
          (16 * (((walkEnd (fun i => let' (q (e i))) w).norm : ℝ) - n / 2) ^ 2 + 16) := by
          refine Finset.sum_le_sum fun w _ => ?_
          simp only [walkEnd_cons]
          rw [e.sum_comp (fun p => (((let' (q p) * walkEnd (fun i => let' (q (e i))) w).norm : ℝ)
            - ((n + 1 : ℕ) : ℝ) / 2) ^ 2)]
          rw [hq (fun a => (((let' a * walkEnd (fun i => let' (q (e i))) w).norm : ℝ)
            - ((n + 1 : ℕ) : ℝ) / 2) ^ 2)]
          have := step (walkEnd (fun i => let' (q (e i))) w) (n / 2) (by positivity)
          have h2 : ((n + 1 : ℕ) : ℝ) / 2 = n / 2 + 1 / 2 := by push_cast; ring
          rw [h2]
          linarith
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          rw [pow_succ]
          nlinarith

lemma abs_moment (X : ∀ n : ℕ, (Fin n → Fin 16) → ℝ)
    (h : ∀ n, ∑ w, (X n w - n / 2) ^ 2 ≤ (n : ℝ) * (16 : ℝ) ^ n) {n : ℕ} (hn : 0 < n) :
    ∑ w, |X n w - n / 2| ≤ √n * 16 ^ n := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have h1 : ∀ w, 2 * √(n : ℝ) * |X n w - n / 2| ≤ (X n w - n / 2) ^ 2 + n := fun w => by
    have := sq_nonneg (|X n w - n / 2| - √(n : ℝ))
    rw [sub_sq, sq_abs, hsq] at this
    linarith
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h1 w
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul] at h2
  push_cast at h2
  have h3 := h n
  have h4 : 2 * √(n : ℝ) * ∑ w, |X n w - n / 2| ≤ 2 * √(n : ℝ) * (√n * 16 ^ n) := by
    calc _ ≤ 2 * ((n : ℝ) * 16 ^ n) := by linarith
      _ = 2 * (√(n : ℝ) ^ 2 * 16 ^ n) := by rw [hsq]
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 (by positivity)

lemma moment₁ (n : ℕ) :
    ∑ w : Fin n → Fin 16, (((p₁ (walkEnd S₀ w)).norm : ℝ) - n / 2) ^ 2 ≤ (n : ℝ) * (16 : ℝ) ^ n := by
  simp only [map_walkEnd]
  exact second_moment Prod.fst (fun f => by simp [Fintype.sum_prod_type]; ring) n

lemma moment₂ (n : ℕ) :
    ∑ w : Fin n → Fin 16, (((p₂ (walkEnd S₀ w)).norm : ℝ) - n / 2) ^ 2 ≤ (n : ℝ) * (16 : ℝ) ^ n := by
  simp only [map_walkEnd]
  exact second_moment Prod.snd (fun f => by simp [Fintype.sum_prod_type]; ring) n

/-- Any length squeezed between `|v|` and `max |u| |v|` has mean `n / 2 + O(√n)`. -/
lemma tendsto_half (Z : ∀ n : ℕ, (Fin n → Fin 16) → ℕ)
    (h1 : ∀ n w, (p₂ (walkEnd S₀ w)).norm ≤ Z n w)
    (h2 : ∀ n w, Z n w ≤ max (p₁ (walkEnd S₀ w)).norm (p₂ (walkEnd S₀ w)).norm) :
    Tendsto (fun n : ℕ => (∑ w, (Z n w : ℝ)) / ((16 : ℕ) : ℝ) ^ n / n) atTop (𝓝 (1 / 2)) := by
  have hlim : Tendsto (fun n : ℕ => 2 * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have a1 := abs_moment (fun n w => ((p₁ (walkEnd S₀ w)).norm : ℝ)) moment₁ hn
  have a2 := abs_moment (fun n w => ((p₂ (walkEnd S₀ w)).norm : ℝ)) moment₂ hn
  have hpt : ∀ w : Fin n → Fin 16, |(Z n w : ℝ) - n / 2| ≤
      |((p₁ (walkEnd S₀ w)).norm : ℝ) - n / 2| + |((p₂ (walkEnd S₀ w)).norm : ℝ) - n / 2| := by
    intro w
    have b1 : ((p₂ (walkEnd S₀ w)).norm : ℝ) ≤ Z n w := by exact_mod_cast h1 n w
    have b2 : (Z n w : ℝ) ≤ max ((p₁ (walkEnd S₀ w)).norm : ℝ) (p₂ (walkEnd S₀ w)).norm := by
      exact_mod_cast h2 n w
    have c1 := neg_abs_le (((p₂ (walkEnd S₀ w)).norm : ℝ) - n / 2)
    have c2 := le_abs_self (((p₂ (walkEnd S₀ w)).norm : ℝ) - n / 2)
    have c3 := le_abs_self (((p₁ (walkEnd S₀ w)).norm : ℝ) - n / 2)
    have c4 := abs_nonneg (((p₂ (walkEnd S₀ w)).norm : ℝ) - n / 2)
    have c5 := abs_nonneg (((p₁ (walkEnd S₀ w)).norm : ℝ) - n / 2)
    rw [abs_le]
    constructor
    · linarith
    · rcases le_max_iff.1 b2 with h | h <;> linarith
  have hsum : |∑ w, ((Z n w : ℝ) - n / 2)| ≤ 2 * √(n : ℝ) * 16 ^ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun w _ => hpt w).trans ?_)
    rw [Finset.sum_add_distrib]
    linarith
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  push_cast at hsum
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have h16 : (0 : ℝ) < 16 ^ n := by positivity
  rw [Real.dist_eq]
  push_cast
  have key : (∑ w, (Z n w : ℝ)) / 16 ^ n / n - 1 / 2
      = (∑ w, (Z n w : ℝ) - 16 ^ n * (n / 2)) / (16 ^ n * n) := by
    field_simp
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 ^ n * n), div_le_iff₀ (by positivity)]
  refine hsum.trans (le_of_eq ?_)
  rw [← hsq]
  field_simp
  rw [Real.sqrt_sq hs.le]

lemma speed_S₀ : speed S₀ = 1 / 2 :=
  (tendsto_half (fun _ w => wordLength S₀ (walkEnd S₀ w))
    (fun _ w => (lower w).trans (quot_le w)) (fun _ w => upper _)).limUnder_eq

lemma speed_S₁ : speed S₁ = 1 / 2 :=
  (tendsto_half (fun _ w => wordLength S₁ (walkEnd S₁ w))
    (fun _ => lower) (fun _ w => (quot_le w).trans (upper _))).limUnder_eq

/-! `N₀` is finitely generated and nonamenable -/

/-- The embedding `u ↦ (u, 1)` of the even words. -/
def j : par.ker →* G₀ where
  toFun u := ⟨(u.1, 1), by
    change par u.1 = par 1
    rw [map_one]; exact u.2⟩
  map_one' := rfl
  map_mul' u v := Subtype.ext (Prod.ext rfl (by simp))

lemma N₀_eq : N₀ = j.range := by
  ext g
  constructor
  · intro hg
    have h2 : p₂ g = 1 := hg
    have h1 : par (p₁ g) = par (p₂ g) := g.2
    refine ⟨⟨p₁ g, ?_⟩, G₀_ext rfl h2.symm⟩
    rw [MonoidHom.mem_ker, h1, h2, map_one]
  · rintro ⟨u, rfl⟩
    rfl

lemma N₀_fg : N₀.FG := by
  rw [N₀_eq]
  have : Finite par.range := inferInstance
  have : par.ker.FiniteIndex := inferInstance
  have : Group.FG par.ker := inferInstance
  rw [← Group.fg_iff_subgroup_fg]
  infer_instance

/-- The element `(a a, 1)` of `N₀`. -/
def sq (a : L) : N₀ := ⟨⟨(let' a * let' a, 1), by
  change par (let' a * let' a) = par 1
  rw [map_mul, par_let, map_one par]; decide⟩, rfl⟩

/-- Elements of `N₀` whose first coordinate begins with the letter `a`. -/
def W (a : L) : Set N₀ := {x | (p₁ x.1).toWord.head? = some a}

lemma W_disjoint {a b : L} (h : a ≠ b) : Disjoint (W a) (W b) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact h (Option.some.inj (Eq.trans (Eq.symm hx) hy))

lemma flip_ne (a : L) : a ≠ flip a := by
  rcases a with ⟨i, b⟩; cases b <;> simp [flip]

lemma pingpong (a : L) : (fun x => sq a * x) '' (W (flip a))ᶜ ⊆ W a := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ¬ (p₁ x.1).toWord.head? = some (a.1, !a.2) := hx
  change (let' a * let' a * p₁ x.1).toWord.head? = some a
  rw [mul_assoc]
  have h1 : (let' a * p₁ x.1).toWord = a :: (p₁ x.1).toWord := by
    have := FreeGroup.toWord_mk_mul_eq a.1 a.2 (p₁ x.1)
    rw [ite_eq_right hx'] at this
    exact this
  have h2 := FreeGroup.toWord_mk_mul_eq a.1 a.2 (let' a * p₁ x.1)
  rw [h1, ite_eq_right (show ¬ (a :: (p₁ x.1).toWord).head? = some (a.1, !a.2) from
    fun h => flip_ne a (Option.some.inj h))] at h2
  change (FreeGroup.mk [(a.1, a.2)] * (let' a * p₁ x.1)).toWord.head? = _
  rw [h2]; rfl

lemma N₀_nonamenable : ¬ IsAmenable N₀ := by
  rintro ⟨m, h0, h1, hadd, hinv⟩
  have mono : ∀ A B : Set N₀, A ⊆ B → m A ≤ m B := by
    intro A B hAB
    have := hadd A (B \ A) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel hAB] at this
    linarith [h0 (B \ A)]
  have pair : ∀ a : L, 1 ≤ m (W a ∪ W (flip a)) := by
    intro a
    have e1 := mono _ _ (pingpong a)
    rw [hinv] at e1
    have e2 := hadd (W (flip a)) (W (flip a))ᶜ disjoint_compl_right
    rw [Set.union_compl_self, h1] at e2
    rw [hadd _ _ (W_disjoint (flip_ne a))]
    linarith
  have hd : Disjoint (W (0, true) ∪ W (flip (0, true))) (W (1, true) ∪ W (flip (1, true))) := by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact W_disjoint (by simp [flip])
  have h2 := hadd _ _ hd
  have h3 := mono _ _ (Set.subset_univ
    ((W (0, true) ∪ W (flip (0, true))) ∪ (W (1, true) ∪ W (flip (1, true)))))
  linarith [pair (0, true), pair (1, true)]

/-- The counterexample in full: the sixteen generators are pairwise distinct, and both speeds are
equal to `1/2`. -/
theorem counterexample :
    Function.Injective S₀ ∧ Subgroup.closure (Set.range S₀) = ⊤ ∧ IsSymmetricTuple S₀ ∧
    N₀.FG ∧ ¬ IsAmenable N₀ ∧ speed S₀ = 1 / 2 ∧
    speed (fun i => (QuotientGroup.mk (S₀ i) : G₀ ⧸ N₀)) = 1 / 2 :=
  ⟨S₀_injective, S₀_generates, S₀_symm, N₀_fg, N₀_nonamenable, speed_S₀, speed_S₁⟩

/-- The inequality as printed in the paper fails for the same example. -/
theorem printed_version_false : ¬ PrintedStatement := by
  intro h
  have := h G₀ 16 S₀ S₀_generates S₀_symm N₀ N₀_fg N₀_nonamenable
  rw [speed_S₀, show speed (fun i => (QuotientGroup.mk (S₀ i) : G₀ ⧸ N₀)) = 1 / 2 from speed_S₁]
    at this
  exact lt_irrefl _ this

/-- Conjecture 6.5 of arXiv:2404.10870 is false. -/
theorem solution : ¬ Statement := by
  intro h
  have := h G₀ 16 S₀ S₀_generates S₀_symm N₀ N₀_fg N₀_nonamenable
  rw [speed_S₀, show speed (fun i => (QuotientGroup.mk (S₀ i) : G₀ ⧸ N₀)) = 1 / 2 from speed_S₁]
    at this
  exact lt_irrefl _ this

end Swarm
