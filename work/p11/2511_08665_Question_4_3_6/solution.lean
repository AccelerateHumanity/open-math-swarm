import Mathlib

/-!
# Lin–Pierson, arXiv:2511.08665, Question 4.3.6

S. Y. Lin and L. Pierson, *Distinguishability and linear independence for H-chromatic symmetric
functions*, ask whether for `n = 8, 9, 10, 11` there are an `n`-vertex graph `G` and graphs `H_λ`
(`λ ⊢ n`) such that the `H`-chromatic symmetric functions `X_G^{H_λ}` span `Λ^n`. The answer is yes.

Conventions. As in Section 4.3 of the paper the graphs `H_λ` may have loops, and they need not have
`n` vertices: in the paper's own examples for `n = 4, …, 7` the graphs `H_λ` have between `1` and
`n` vertices. The graph `G` is a simple graph on `n` vertices.

Proof. In the families below `H_λ` has `ℓ(λ)` vertices. A graph with `k` vertices only receives
homomorphisms of type `μ` with `ℓ(μ) ≤ k`, so the coefficient matrix is block triangular, and it is
enough to invert, for every `k`, the matrix of the numbers of homomorphisms of type `μ`,
`ℓ(μ) = k`, into the graphs `H_λ`, `ℓ(λ) = k`. These homomorphisms are surjective; they are counted
by a verified backtracking program `run`, and the inverse matrices are part of the certificate.
-/

namespace Swarm

/-- A finite graph in which every vertex may carry a loop: a symmetric adjacency relation on the
vertex set, where `Adj v v` means that `v` has a loop. -/
structure LoopedGraph (V : Type) where
  /-- adjacency; `Adj v v` means that there is a loop at `v` -/
  Adj : V → V → Prop
  symm : ∀ u v, Adj u v → Adj v u

/-- A graph homomorphism `f : G → H`: adjacent vertices of `G` map to adjacent vertices of `H`
(so they may have the same image only if that image has a loop). -/
def IsHom {V W : Type} (G : SimpleGraph V) (H : LoopedGraph W) (f : V → W) : Prop :=
  ∀ u v, G.Adj u v → H.Adj (f u) (f v)

/-- The labelling polynomial
`X_G^H(x_1, …, x_N) = ∑_{φ : V(H) → {1, …, N} bijective} ∑_{f : G → H hom} ∏_{v ∈ V(G)} x_{φ(f(v))}`,
where `N = |V(H)|` and the vertex set of `H` is `Fin N`. -/
noncomputable def labelPoly {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N)) :
    MvPolynomial (Fin N) ℚ :=
  open Classical in
  ∑ φ : Equiv.Perm (Fin N), ∑ f : Fin n → Fin N with IsHom G H f,
    ∏ v, MvPolynomial.X (φ (f v))

/-- The exponent vector `(λ_1, λ_2, …, λ_ℓ, 0, …, 0)` in `N` variables
(meaningful if `λ` has at most `N` parts). -/
noncomputable def expVec (N : ℕ) {n : ℕ} (lam : n.Partition) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (lam.parts.sort (· ≥ ·)).getD i 0

/-- The multiset of nonzero exponents of a monomial in the variables `x_0, x_1, x_2, …`. -/
def expType (d : ℕ →₀ ℕ) : Multiset ℕ := d.support.val.map d

/-- The monomial symmetric function `m_λ` in the variables `x_0, x_1, x_2, …`: the sum of all
monomials whose nonzero exponents are the parts of `λ`, each with coefficient `1`. -/
def monoSym {n : ℕ} (lam : n.Partition) : MvPowerSeries ℕ ℚ :=
  fun d => if expType d = lam.parts then 1 else 0

/-- The space `Λ^n` of homogeneous symmetric functions of degree `n` over `ℚ` in countably many
variables: formal power series all of whose monomials have degree `n` and whose coefficients are
invariant under permutations of the variables. -/
def Lam (n : ℕ) : Submodule ℚ (MvPowerSeries ℕ ℚ) where
  carrier := {F | (∀ d, MvPowerSeries.coeff d F ≠ 0 → d.degree = n) ∧
    ∀ (σ : Equiv.Perm ℕ) (d : ℕ →₀ ℕ),
      MvPowerSeries.coeff (d.equivMapDomain σ) F = MvPowerSeries.coeff d F}
  add_mem' := by
    rintro F F' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun d hd => ?_, fun σ d => by simp [h2 σ d, h2' σ d]⟩
    by_contra hne
    apply hd
    have a := not_imp_comm.1 (h1 d) hne
    have b := not_imp_comm.1 (h1' d) hne
    simp [a, b]
  zero_mem' := ⟨fun d hd => absurd (by simp) hd, fun σ d => by simp⟩
  smul_mem' := by
    rintro c F ⟨h1, h2⟩
    refine ⟨fun d hd => h1 d fun h => hd (by simp [h]), fun σ d => by simp [h2 σ d]⟩

/-- The `H`-chromatic symmetric function `X_G^H`, a symmetric function in countably many variables.
As in the paper, the labelling polynomial in `x_1, …, x_N` (`N = |V(H)|`) is written in the basis
of monomial symmetric polynomials `m_λ(x_1, …, x_N)`, `ℓ(λ) ≤ N`, and each of them is replaced by
the monomial symmetric function `m_λ` in infinitely many variables. The coefficient of
`m_λ(x_1, …, x_N)` in a symmetric polynomial is its coefficient at `x_1^{λ_1} x_2^{λ_2} ⋯`. -/
noncomputable def hcsf {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N)) :
    MvPowerSeries ℕ ℚ :=
  ∑ lam : n.Partition,
    (if lam.parts.card ≤ N then (labelPoly G H).coeff (expVec N lam) else 0) •
      monoSym lam

/-- **Lin and Pierson, arXiv:2511.08665, Question 4.3.6** (answered affirmatively).
For each `n = 8, 9, 10, 11` there are an `n`-vertex graph `G` and a family of graphs `H_λ`
indexed by the partitions `λ` of `n` (loops are allowed in the `H_λ`, and they are finite graphs of
any size, as in Examples 4.3.2–4.3.5 of the paper) such that the `H`-chromatic symmetric functions
`X_G^{H_λ}` span the space `Λ^n` of symmetric functions of degree `n`. -/
def Statement : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 11 →
    ∃ (G : SimpleGraph (Fin n)) (N : n.Partition → ℕ) (H : ∀ lam, LoopedGraph (Fin (N lam))),
      Submodule.span ℚ (Set.range fun lam => hcsf G (H lam)) = Lam n


def adjB (M a b : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight M (Nat.add (Nat.mul 16 a) b)) 2) 1

def okB (M : ℕ) (l : List ℕ) (w : ℕ) : List ℕ → Bool
  | [] => true
  | d :: E => cond (adjB M w (l.getD d 0)) (okB M l w E) false

def memB (w : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => cond (Nat.beq w a) true (memB w l)

def cntB (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (Nat.beq w a) (Nat.succ (cntB w l)) (cntB w l)

def codeB (l : List ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => Nat.add (Nat.pow 16 (cntB w l)) (codeB l ws)

def look : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, h => cond (Nat.beq h c) 1 (Nat.mul 1099511627776 (look cs h))

def sumB (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => Nat.add (f w) (sumB f ws)

def run (ws cs : List ℕ) (M : ℕ) : List (List ℕ) → List ℕ → ℕ → ℕ
  | [], l, _ => look cs (codeB l ws)
  | E :: Es, l, s => sumB (fun w => cond (okB M l w E)
      (cond (memB w l) (Nat.casesOn s 0 (fun s' => run ws cs M Es (w :: l) s'))
        (run ws cs M Es (w :: l) s)) 0) ws
/-! ### Verified counting of surjective homomorphisms -/

theorem memB_eq (w : ℕ) (l : List ℕ) : memB w l = decide (w ∈ l) := by
  induction l with
  | nil => simp [memB]
  | cons a l ih =>
    by_cases h : w = a
    · subst h; simp [memB]
    · simp [memB, h, ih]

theorem cntB_eq (w : ℕ) (l : List ℕ) : cntB w l = l.count w := by
  induction l with
  | nil => simp [cntB]
  | cons a l ih =>
    by_cases h : w = a
    · subst h; simp [cntB, ih]
    · have h' : ¬ a = w := fun e => h e.symm
      simp [cntB, h, ih, h']

theorem codeB_eq (l ws : List ℕ) : codeB l ws = (ws.map fun w => 16 ^ (l.count w)).sum := by
  induction ws with
  | nil => simp [codeB]
  | cons a ws ih => simp [codeB, ih, cntB_eq]

theorem sumB_eq (f : ℕ → ℕ) (ws : List ℕ) : sumB f ws = (ws.map f).sum := by
  induction ws with
  | nil => simp [sumB]
  | cons a ws ih => simp [sumB, ih]

theorem okB_iff (M : ℕ) (l : List ℕ) (w : ℕ) (E : List ℕ) :
    okB M l w E = true ↔ ∀ d ∈ E, adjB M w (l.getD d 0) = true := by
  induction E with
  | nil => simp [okB]
  | cons d E ih =>
    simp only [okB, List.mem_cons, forall_eq_or_imp]
    cases h : adjB M w (l.getD d 0) <;> simp [ih]

/-- number of labels of `ws` not used in `l` -/
def miss (ws l : List ℕ) : ℕ := (ws.filter fun w => decide (w ∉ l)).length

theorem miss_mem {ws l : List ℕ} {w : ℕ} (h : w ∈ l) : miss ws (w :: l) = miss ws l := by
  unfold miss
  congr 1
  apply List.filter_congr
  intro x _
  have : (x ∈ w :: l) ↔ x ∈ l := by
    simp only [List.mem_cons, or_iff_right_iff_imp]; rintro rfl; exact h
  simp [this]

theorem miss_not_mem {ws l : List ℕ} {w : ℕ} (hn : ws.Nodup) (hw : w ∈ ws) (h : w ∉ l) :
    miss ws (w :: l) + 1 = miss ws l := by
  unfold miss
  have e : (ws.filter fun x => decide (x ∉ w :: l)) = (ws.filter fun x => decide (x ∉ l)).erase w := by
    rw [List.Nodup.erase_eq_filter (hn.filter _), List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x = w <;> simp [hx]
  have hm : w ∈ ws.filter fun x => decide (x ∉ l) := by simp [hw, h]
  rw [e, List.length_erase_of_mem hm]
  have := List.length_pos_of_mem hm
  omega

/-- the unpruned specification of `run` -/
def spec (ws cs : List ℕ) (M : ℕ) : List (List ℕ) → List ℕ → ℕ
  | [], l => if miss ws l = 0 then look cs (codeB l ws) else 0
  | E :: Es, l => (ws.map fun w => if okB M l w E = true then spec ws cs M Es (w :: l) else 0).sum

theorem spec_zero {ws : List ℕ} (hn : ws.Nodup) (cs : List ℕ) (M : ℕ) (Es : List (List ℕ)) :
    ∀ l, Es.length < miss ws l → spec ws cs M Es l = 0 := by
  induction Es with
  | nil => intro l h; simp only [List.length_nil] at h; simp [spec, h.ne']
  | cons E Es ih =>
    intro l h
    simp only [spec, List.length_cons] at h ⊢
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    split_ifs with h1
    · apply ih
      by_cases hl : w ∈ l
      · rw [miss_mem hl]; omega
      · have := miss_not_mem hn hw hl; omega
    · rfl

theorem run_eq_spec {ws : List ℕ} (hn : ws.Nodup) (cs : List ℕ) (M : ℕ) (Es : List (List ℕ)) :
    ∀ l s, miss ws l + s = Es.length → run ws cs M Es l s = spec ws cs M Es l := by
  induction Es with
  | nil =>
    intro l s h
    simp only [List.length_nil] at h
    have : miss ws l = 0 := by omega
    simp [spec, run, this]
  | cons E Es ih =>
    intro l s h
    simp only [List.length_cons] at h
    simp only [run, spec, sumB_eq]
    congr 1
    apply List.map_congr_left
    intro w hw
    cases h1 : okB M l w E
    · simp
    · rw [memB_eq]
      by_cases hl : w ∈ l
      · have e := miss_mem (ws := ws) hl
        cases s with
        | zero =>
          simp only [hl, decide_true, Bool.cond_true, ite_true]
          exact (spec_zero hn cs M Es _ (by omega)).symm
        | succ s =>
          simp only [hl, decide_true, Bool.cond_true, ite_true]
          exact ih _ _ (by omega)
      · have e := miss_not_mem hn hw hl
        simp only [hl, decide_false, Bool.cond_true, Bool.cond_false, ite_true]
        exact ih _ _ (by omega)

/-- the list of images, last vertex first -/
def imgs {m k : ℕ} (l : List ℕ) (g : Fin m → Fin k) : List ℕ :=
  (List.ofFn fun i => (g i : ℕ)).reverse ++ l

theorem imgs_cons {m k : ℕ} (l : List ℕ) (a : Fin k) (g : Fin m → Fin k) :
    imgs l (Fin.cons a g : Fin (m + 1) → Fin k) = imgs ((a : ℕ) :: l) g := by
  simp [imgs, List.ofFn_succ]

theorem imgs_length {m k : ℕ} (l : List ℕ) (g : Fin m → Fin k) :
    (imgs l g).length = m + l.length := by simp [imgs]

theorem spec_eq_sum (k : ℕ) (cs : List ℕ) (M : ℕ) (Es : List (List ℕ)) :
    ∀ l, spec (List.range k) cs M Es l = ∑ g : Fin Es.length → Fin k,
      if (∀ i : Fin Es.length, okB M ((imgs l g).drop (Es.length - i)) (g i) Es[i] = true) ∧
        miss (List.range k) (imgs l g) = 0 then look cs (codeB (imgs l g) (List.range k)) else 0 := by
  induction Es with
  | nil => intro l; simp [spec, imgs]
  | cons E Es ih =>
    intro l
    have key : ∀ (a : Fin k) (g : Fin Es.length → Fin k),
        ((∀ i : Fin (Es.length + 1), okB M ((imgs l (Fin.cons a g : Fin (Es.length + 1) → Fin k)).drop
          (Es.length + 1 - i)) ((Fin.cons a g : Fin (Es.length + 1) → Fin k) i)
            ((E :: Es)[(i : ℕ)]'(by have := i.2; simp only [List.length_cons]; omega)) = true) ↔
          (okB M l a E = true ∧ ∀ i : Fin Es.length, okB M ((imgs ((a : ℕ) :: l) g).drop
            (Es.length - i)) (g i) Es[i] = true)) := by
      intro a g
      rw [Fin.forall_fin_succ]
      have h0 : (imgs l (Fin.cons a g : Fin (Es.length + 1) → Fin k)).drop (Es.length + 1) = l := by
        unfold imgs
        apply List.drop_left'
        simp
      rw [imgs_cons] at h0
      simp only [Fin.val_zero, Nat.sub_zero, Fin.cons_zero, Fin.cons_succ, imgs_cons,
        List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, Nat.add_sub_add_right, h0]
      rfl
    have e1 : spec (List.range k) cs M (E :: Es) l =
        ∑ a : Fin k, if okB M l a E = true then spec (List.range k) cs M Es ((a : ℕ) :: l) else 0 := by
      simp only [spec]
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
    rw [e1]
    have e2 := (Fin.consEquiv (fun _ : Fin (Es.length + 1) => Fin k)).sum_comp
      (fun g : Fin (Es.length + 1) → Fin k =>
        if (∀ i : Fin (Es.length + 1), okB M ((imgs l g).drop (Es.length + 1 - i)) (g i)
          ((E :: Es)[(i : ℕ)]'(by have := i.2; simp only [List.length_cons]; omega)) = true) ∧ miss (List.range k) (imgs l g) = 0
        then look cs (codeB (imgs l g) (List.range k)) else 0)
    refine Eq.trans ?_ e2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, key]
    simp only [imgs_cons]
    by_cases h : okB M l a E = true
    · simp only [h, ite_true, true_and]; exact ih _
    · simp [h]

/-- fibre sizes -/
def fib {n k : ℕ} (f : Fin n → Fin k) (w : Fin k) : ℕ := (Finset.univ.filter fun v => f v = w).card

theorem count_imgs {n k : ℕ} (g : Fin n → Fin k) (w : Fin k) :
    (imgs [] g).count (w : ℕ) = fib g w := by
  unfold imgs fib
  rw [List.append_nil, List.count_reverse, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map,
    List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext v
  simp [Fin.ext_iff]

theorem codeB_imgs {n k : ℕ} (g : Fin n → Fin k) :
    codeB (imgs [] g) (List.range k) = ∑ w, 16 ^ fib g w := by
  rw [codeB_eq, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  simp only [count_imgs]

theorem miss_imgs {n k : ℕ} (g : Fin n → Fin k) :
    miss (List.range k) (imgs [] g) = 0 ↔ ∀ w, fib g w ≠ 0 := by
  unfold miss
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h w hw
    have := h w (by simp)
    rw [← count_imgs, List.count_eq_zero] at hw
    simp [hw] at this
  · intro h w hw
    have hw' : w < k := by simpa using hw
    have := h ⟨w, hw'⟩
    rw [← count_imgs, Ne, List.count_eq_zero, not_not] at this
    simpa using this

/-- the graph `G` given by backward offsets: `d ∈ Es[v]` means `v ~ v - 1 - d` -/
def gr (n : ℕ) (Es : List (List ℕ)) : SimpleGraph (Fin n) where
  Adj u v := (u < v ∧ (v : ℕ) - 1 - u ∈ Es.getD v []) ∨ (v < u ∧ (u : ℕ) - 1 - v ∈ Es.getD u [])
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by simp at h⟩

/-- the looped graph given by an adjacency matrix packed into a number -/
def toH (k M : ℕ) : LoopedGraph (Fin k) where
  Adj u v := adjB M u v = true ∨ adjB M v u = true
  symm _ _ h := h.symm

theorem hom_iff {n : ℕ} (k M : ℕ) (Es : List (List ℕ)) (hn : Es.length = n)
    (hsym : ∀ a < k, ∀ b < k, adjB M a b = adjB M b a)
    (hwf : ∀ v < n, ∀ d ∈ Es.getD v [], d < v) (g : Fin n → Fin k) :
    IsHom (gr n Es) (toH k M) g ↔
      ∀ i : Fin n, okB M ((imgs [] g).drop (n - i)) (g i) (Es[i]'(by omega)) = true := by
  have hget : ∀ i : Fin n, ∀ d : ℕ, ∀ hd : d < (i : ℕ), ((imgs [] g).drop (n - i)).getD d 0 =
      (g ⟨i - 1 - d, by omega⟩ : ℕ) := by
    intro i d hd
    have hi := i.2
    have hl : d < ((imgs [] g).drop (n - i)).length := by
      rw [List.length_drop, imgs_length]; simp; omega
    rw [List.getD_eq_getElem _ _ hl]
    simp only [imgs, List.append_nil, List.getElem_drop, List.getElem_reverse, List.getElem_ofFn,
      List.length_ofFn]
    congr 2
    apply Fin.ext
    simp only
    omega
  have hE : ∀ i : Fin n, Es.getD i [] = Es[i]'(by omega) := fun i =>
    List.getD_eq_getElem _ _ _
  constructor
  · intro h i
    rw [okB_iff]
    intro d hd
    have hdi : d < i := hwf i i.2 d (by rw [hE]; exact hd)
    rw [hget i d hdi]
    have := h ⟨i - 1 - d, by omega⟩ i (Or.inl ⟨by rw [Fin.lt_def]; simp only; omega, by
      rw [hE]; convert hd using 1; simp only; omega⟩)
    rcases this with h1 | h1
    · rw [hsym _ (g i).2 _ (Fin.is_lt _)]; exact h1
    · exact h1
  · intro h
    have main : ∀ u v : Fin n, u < v → (v : ℕ) - 1 - u ∈ Es.getD v [] →
        adjB M (g v) (g u) = true := by
      intro u v huv hd
      have h1 := (okB_iff _ _ _ _).1 (h v) _ (by rw [← hE]; exact hd)
      have hlt : (v : ℕ) - 1 - u < v := hwf v v.2 _ hd
      rw [hget v _ hlt] at h1
      have huv' := Fin.lt_def.1 huv
      have e : (⟨(v : ℕ) - 1 - ((v : ℕ) - 1 - u), by omega⟩ : Fin n) = u :=
        Fin.ext (by show (v : ℕ) - 1 - ((v : ℕ) - 1 - u) = u; omega)
      rwa [e] at h1
    rintro u v (⟨a, b⟩ | ⟨a, b⟩)
    · exact Or.inr (main u v a b)
    · exact Or.inl (main v u a b)

theorem look_eq (cs : List ℕ) (hcs : cs.Nodup) (h : ℕ) :
    look cs h = Nat.ofDigits (2 ^ 40) (cs.map fun c => if h = c then 1 else 0) := by
  induction cs with
  | nil => simp [look]
  | cons c cs ih =>
    rw [List.nodup_cons] at hcs
    by_cases hc : h = c
    · subst hc
      have : ∀ cs : List ℕ, h ∉ cs →
          Nat.ofDigits (2 ^ 40) (cs.map fun c => if h = c then 1 else 0) = 0 := by
        intro cs
        induction cs with
        | nil => simp
        | cons a cs ih2 =>
          intro hh
          simp only [List.mem_cons, not_or] at hh
          simp only [List.map_cons, Nat.ofDigits_cons, ih2 hh.2, hh.1]
          simp
      simp only [look, List.map_cons, Nat.ofDigits_cons, this cs hcs.1]
      simp
    · simp only [look, List.map_cons, Nat.ofDigits_cons, ← ih hcs.2]
      simp [hc]

theorem sum_ofDigits {ι : Type*} (s : Finset ι) (b : ℕ) (cs : List ℕ) (F : ι → ℕ → ℕ) :
    ∑ i ∈ s, Nat.ofDigits b (cs.map (F i)) = Nat.ofDigits b (cs.map fun c => ∑ i ∈ s, F i c) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]

open Classical in
theorem run_eq_ofDigits {n : ℕ} (k M : ℕ) (Es : List (List ℕ)) (cs : List ℕ) (hcs : cs.Nodup)
    (hn : Es.length = n) (hk : k ≤ n)
    (hsym : ∀ a < k, ∀ b < k, adjB M a b = adjB M b a)
    (hwf : ∀ v < n, ∀ d ∈ Es.getD v [], d < v) :
    run (List.range k) cs M Es [] (n - k) = Nat.ofDigits (2 ^ 40) (cs.map fun c =>
      (Finset.univ.filter fun g : Fin n → Fin k => IsHom (gr n Es) (toH k M) g ∧
        (∀ w, fib g w ≠ 0) ∧ ∑ w, 16 ^ fib g w = c).card) := by
  rw [run_eq_spec List.nodup_range _ _ _ _ _ (by simp [miss]; omega), spec_eq_sum]
  subst hn
  simp only [codeB_imgs, miss_imgs, look_eq cs hcs]
  rw [← Finset.sum_filter, sum_ofDigits]
  congr 2
  funext c
  rw [Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hom_iff k M Es rfl hsym hwf]
  split_ifs <;> tauto
/-! ### Reduction to counting homomorphisms -/

/-- type of a map -/
def ftype {n k : ℕ} (f : Fin n → Fin k) : Multiset ℕ :=
  ((Finset.univ : Finset (Fin k)).val.map (fib f)).filter (· ≠ 0)

open Classical in
/-- number of homomorphisms of type `lam` -/
noncomputable def homCount {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N))
    (lam : n.Partition) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Fin N => IsHom G H f ∧ ftype f = lam.parts).card

theorem exists_perm {α : Type*} [Fintype α] [DecidableEq α] (u e : α → ℕ)
    (h : (Finset.univ : Finset α).val.map u = (Finset.univ : Finset α).val.map e) :
    ∃ φ : Equiv.Perm α, ∀ a, e (φ a) = u a := by
  have hc : ∀ c, Fintype.card {a // u a = c} = Fintype.card {a // e a = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    simpa [eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun a =>
    Equiv.ofFiberEquiv_map _ a⟩

theorem coeff_prod_X {n N : ℕ} (g : Fin n → Fin N) (e : Fin N →₀ ℕ) :
    (∏ v, MvPolynomial.X (g v) : MvPolynomial (Fin N) ℚ).coeff e =
      if ∀ i, fib g i = e i then 1 else 0 := by
  have h1 : (∏ v, MvPolynomial.X (g v) : MvPolynomial (Fin N) ℚ) =
      MvPolynomial.monomial (∑ v, Finsupp.single (g v) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]; rfl
  rw [h1, MvPolynomial.coeff_monomial]
  congr 1
  rw [eq_iff_iff, Finsupp.ext_iff]
  refine forall_congr' fun i => ?_
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, fib]

theorem fib_perm {n N : ℕ} (φ : Equiv.Perm (Fin N)) (f : Fin n → Fin N) (e : Fin N → ℕ) :
    (∀ i, fib (fun v => φ (f v)) i = e i) ↔ ∀ i, fib f i = e (φ i) := by
  have : ∀ i, fib (fun v => φ (f v)) (φ i) = fib f i := by
    intro i; simp [fib]
  constructor
  · intro h i; rw [← h, this]
  · intro h i
    obtain ⟨j, rfl⟩ := φ.surjective i
    rw [this, h]

/-- order of the stabiliser of a vector -/
def stab {N : ℕ} (e : Fin N → ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ∀ i, e i = e (σ i)).card

theorem stab_pos {N : ℕ} (e : Fin N → ℕ) : 0 < stab e :=
  Finset.card_pos.2 ⟨1, by simp⟩

theorem card_coset {N : ℕ} (u e : Fin N → ℕ) :
    (Finset.univ.filter fun φ : Equiv.Perm (Fin N) => ∀ i, u i = e (φ i)).card =
      if (Finset.univ : Finset (Fin N)).val.map u = (Finset.univ : Finset (Fin N)).val.map e
      then stab e else 0 := by
  split_ifs with h
  · obtain ⟨φ, hφ⟩ := exists_perm u e h
    unfold stab
    refine Finset.card_bij' (fun ψ _ => φ.symm.trans ψ) (fun σ _ => φ.trans σ) ?_ ?_ ?_ ?_
    · intro ψ hψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
      intro i
      rw [Equiv.trans_apply, ← hψ, ← hφ, Equiv.apply_symm_apply]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro i
      rw [Equiv.trans_apply, ← hσ, hφ]
    · intro ψ _; ext i; simp
    · intro ψ _; ext i; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro φ _ hφ
    apply h
    have : u = e ∘ φ := funext hφ
    rw [this, ← Multiset.map_map]
    congr 1
    simp

theorem map_expVec {n N : ℕ} (lam : n.Partition) (h : lam.parts.card ≤ N) :
    (Finset.univ : Finset (Fin N)).val.map (expVec N lam) =
      lam.parts + Multiset.replicate (N - lam.parts.card) 0 := by
  have h1 : (Finset.univ : Finset (Fin N)).val.map (expVec N lam) =
      ((List.range N).map fun i => (lam.parts.sort (· ≥ ·)).getD i 0 : List ℕ) := by
    have : (Finset.univ : Finset (Fin N)).val = (List.finRange N : Multiset (Fin N)) := rfl
    rw [this, Multiset.map_coe]
    congr 1
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  have h2 : ∀ (l : List ℕ) (N : ℕ), l.length ≤ N →
      (List.range N).map (fun i => l.getD i 0) = l ++ List.replicate (N - l.length) 0 := by
    intro l N hl
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hi : i < l.length
      · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
      · rw [List.getElem_append_right (by omega), List.getD_eq_default _ _ (by omega)]
        simp
  rw [h1, h2 _ _ (by simpa using h)]
  rw [← Multiset.coe_add, Multiset.sort_eq, Multiset.length_sort, Multiset.coe_replicate]

theorem map_fib_iff {n N : ℕ} (f : Fin n → Fin N) (lam : n.Partition) (h : lam.parts.card ≤ N) :
    (Finset.univ : Finset (Fin N)).val.map (fib f) =
      (Finset.univ : Finset (Fin N)).val.map (expVec N lam) ↔ ftype f = lam.parts := by
  rw [map_expVec lam h]
  have hp : lam.parts.filter (· ≠ 0) = lam.parts :=
    Multiset.filter_eq_self.2 fun a ha => (lam.parts_pos ha).ne'
  constructor
  · intro e
    unfold ftype
    rw [e, Multiset.filter_add, hp]
    rw [add_eq_left, Multiset.filter_eq_nil]
    intro a ha
    simp [Multiset.eq_of_mem_replicate ha]
  · intro e
    have h1 := Multiset.filter_add_not (· ≠ 0) ((Finset.univ : Finset (Fin N)).val.map (fib f))
    have h3 : ((Finset.univ : Finset (Fin N)).val.map (fib f)).filter (· ≠ 0) = lam.parts := e
    rw [h3] at h1
    have h2 : ((Finset.univ : Finset (Fin N)).val.map (fib f)).filter (fun a => ¬ a ≠ 0) =
        Multiset.replicate (N - lam.parts.card) 0 := by
      rw [Multiset.eq_replicate]
      constructor
      · have := congrArg Multiset.card h1
        rw [Multiset.card_add] at this
        simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at this
        omega
      · intro b hb
        simpa using (Multiset.mem_filter.1 hb).2
    rw [← h1, h2]

theorem ftype_card_le {n N : ℕ} (f : Fin n → Fin N) : (ftype f).card ≤ N := by
  refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
  simp

theorem homCount_eq_zero {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N))
    (lam : n.Partition) (h : N < lam.parts.card) : homCount G H lam = 0 := by
  classical
  unfold homCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro f - ⟨-, h2⟩
  have := ftype_card_le f
  rw [h2] at this
  omega

/-- the coefficient is `homCount` times a positive constant depending on `N` and `lam` only -/
theorem coeff_labelPoly {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N))
    (lam : n.Partition) (h : lam.parts.card ≤ N) :
    (labelPoly G H).coeff (expVec N lam) =
      (homCount G H lam : ℚ) * (stab (expVec N lam) : ℚ) := by
  classical
  unfold labelPoly
  rw [Finset.sum_comm, MvPolynomial.coeff_sum]
  have : ∀ f : Fin n → Fin N, 
      (∑ φ : Equiv.Perm (Fin N), ∏ v, MvPolynomial.X (φ (f v)) : MvPolynomial (Fin N) ℚ).coeff
        (expVec N lam) =
      if ftype f = lam.parts then (stab (expVec N lam) : ℚ) else 0 := by
    intro f
    rw [MvPolynomial.coeff_sum]
    simp only [coeff_prod_X, fib_perm]
    rw [Finset.sum_boole, card_coset]
    simp only [map_fib_iff f lam h]
    split_ifs <;> simp
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  unfold homCount
  congr!

theorem hcsf_eq {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N)) :
    hcsf G H = ∑ lam : n.Partition,
      ((homCount G H lam : ℚ) * (stab (expVec N lam) : ℚ)) • monoSym lam := by
  unfold hcsf
  refine Finset.sum_congr rfl fun lam _ => ?_
  split_ifs with h
  · rw [coeff_labelPoly G H lam h]
  · rw [homCount_eq_zero G H lam (by omega)]; simp

/-! ### The space of symmetric functions -/

theorem expType_sum (d : ℕ →₀ ℕ) : (expType d).sum = d.degree := rfl

theorem expType_pos (d : ℕ →₀ ℕ) {i : ℕ} (h : i ∈ expType d) : 0 < i := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 h
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha)

theorem expType_perm (σ : Equiv.Perm ℕ) (d : ℕ →₀ ℕ) :
    expType (d.equivMapDomain σ) = expType d := by
  unfold expType
  have : (d.equivMapDomain σ).support = d.support.map σ.toEmbedding := rfl
  rw [this, Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a _
  simp

theorem exists_perm_of_expType {d d' : ℕ →₀ ℕ} (h : expType d = expType d') :
    ∃ σ : Equiv.Perm ℕ, d.equivMapDomain σ = d' := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, d.support ∪ d'.support ⊆ Finset.range M :=
    ⟨(d.support ∪ d'.support).sup id + 1, fun x hx => Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩
  have key : ∀ e : ℕ →₀ ℕ, e.support ⊆ Finset.range M →
      (Finset.univ : Finset (Fin M)).val.map (fun i : Fin M => e (i : ℕ)) =
        expType e + Multiset.replicate (M - (expType e).card) 0 := by
    intro e he
    have e1 : (Finset.univ : Finset (Fin M)).val.map (fun i : Fin M => e (i : ℕ)) =
        (Finset.range M).val.map e := by
      have h0 : (Finset.range M).val = (Finset.univ : Finset (Fin M)).val.map Fin.val := by
        rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ]; rfl
      rw [h0, Multiset.map_map]
      rfl
    rw [e1, ← Multiset.filter_add_not (· ∈ e.support) (Finset.range M).val, Multiset.map_add]
    have e2 : (Finset.range M).val.filter (· ∈ e.support) = e.support.val := by
      rw [← Finset.filter_val, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 he]
    rw [e2]
    congr 1
    rw [Multiset.eq_replicate]
    constructor
    · have h3 := congrArg Multiset.card
        (Multiset.filter_add_not (· ∈ e.support) (Finset.range M).val)
      rw [Multiset.card_add, e2] at h3
      rw [Multiset.card_map]
      simp only [expType, Multiset.card_map]
      simp only [Finset.card_val, Finset.card_range] at h3 ⊢
      omega
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
      simpa using (Multiset.mem_filter.1 ha).2
  have hd := key d (Finset.subset_union_left.trans hM)
  have hd' := key d' (Finset.subset_union_right.trans hM)
  rw [h, ← hd'] at hd
  obtain ⟨φ, hφ⟩ := exists_perm _ _ hd
  have hout : ∀ e : ℕ →₀ ℕ, e.support ⊆ Finset.range M → ∀ i, ¬ i < M → e i = 0 := by
    intro e he i hi
    by_contra h0
    exact hi (Finset.mem_range.1 (he (Finsupp.mem_support_iff.2 h0)))
  let σ : Equiv.Perm ℕ := φ.extendDomain Fin.equivSubtype
  have hσ : ∀ i, d' (σ i) = d i := by
    intro i
    by_cases hi : i < M
    · have := Equiv.Perm.extendDomain_apply_subtype φ Fin.equivSubtype hi
      have h2 := hφ ⟨i, hi⟩
      simp only [σ, this]
      exact h2
    · have := Equiv.Perm.extendDomain_apply_not_subtype φ Fin.equivSubtype hi
      simp only [σ, this]
      rw [hout d (Finset.subset_union_left.trans hM) i hi,
        hout d' (Finset.subset_union_right.trans hM) i hi]
  refine ⟨σ, ?_⟩
  ext i
  rw [Finsupp.equivMapDomain_apply, ← hσ, Equiv.apply_symm_apply]

theorem monoSym_mem {n : ℕ} (lam : n.Partition) : monoSym lam ∈ Lam n := by
  constructor
  · intro d hd
    have : expType d = lam.parts := by
      by_contra h
      apply hd
      show (if expType d = lam.parts then (1 : ℚ) else 0) = 0
      simp [h]
    rw [← expType_sum, this, lam.parts_sum]
  · intro σ d
    show (if expType (d.equivMapDomain σ) = lam.parts then (1 : ℚ) else 0) =
      if expType d = lam.parts then 1 else 0
    rw [expType_perm]

theorem Lam_le {n : ℕ} (S : Submodule ℚ (MvPowerSeries ℕ ℚ))
    (h : ∀ lam : n.Partition, monoSym lam ∈ S) : Lam n ≤ S := by
  classical
  rintro F ⟨h1, h2⟩
  have hF : F = ∑ lam : n.Partition,
      (if h : ∃ d, expType d = lam.parts then MvPowerSeries.coeff h.choose F else 0) •
        monoSym lam := by
    ext d
    rw [map_sum]
    have hm : ∀ lam : n.Partition, MvPowerSeries.coeff d (monoSym lam) =
      if expType d = lam.parts then (1 : ℚ) else 0 := fun _ => rfl
    simp only [map_smul, hm, smul_eq_mul]
    by_cases hd : d.degree = n
    · let mu : n.Partition := ⟨expType d, fun h => expType_pos d h, by rw [expType_sum, hd]⟩
      rw [Finset.sum_eq_single mu]
      · have hex : ∃ d', expType d' = mu.parts := ⟨d, rfl⟩
        rw [dite_eq_left hex, ite_eq_left rfl, mul_one]
        obtain ⟨σ, hσ⟩ := exists_perm_of_expType hex.choose_spec
        rw [← h2 σ hex.choose, hσ]
      · intro lam _ hne
        rw [ite_eq_right, mul_zero]
        intro e
        exact hne (Nat.Partition.ext e.symm)
      · simp
    · rw [not_imp_comm.1 (h1 d) hd]
      symm
      apply Finset.sum_eq_zero
      intro lam _
      rw [ite_eq_right, mul_zero]
      intro e
      apply hd
      rw [← expType_sum, e, lam.parts_sum]
  rw [hF]
  exact Submodule.sum_mem _ fun lam _ => Submodule.smul_mem _ _ (h lam)

/-- block triangularity: if for every length `k` the homomorphism counts of type `ℓ(λ) = k` into the
`k`-vertex graphs of the family form an invertible matrix, then the family spans. -/
theorem span_of_blocks {n : ℕ} (G : SimpleGraph (Fin n))
    (H : ∀ lam : n.Partition, LoopedGraph (Fin lam.parts.card))
    (hinv : ∀ lam0 : n.Partition, ∃ (m : ℕ) (mu : Fin m → n.Partition) (A : Fin m → ℚ) (δ : ℚ),
      δ ≠ 0 ∧ (∀ i, (mu i).parts.card = lam0.parts.card) ∧
      ∀ lam : n.Partition, lam.parts.card = lam0.parts.card →
        ∑ i, A i * (homCount G (H (mu i)) lam : ℚ) = if lam = lam0 then δ else 0) :
    Submodule.span ℚ (Set.range fun lam => hcsf G (H lam)) = Lam n := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨lam, rfl⟩
    exact Submodule.sum_mem _ fun mu _ => Submodule.smul_mem _ _ (monoSym_mem mu)
  apply Lam_le
  set S := Submodule.span ℚ (Set.range fun lam => hcsf G (H lam)) with hS
  suffices ∀ k, ∀ lam : n.Partition, lam.parts.card = k → monoSym lam ∈ S from
    fun lam => this _ lam rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro lam0 hk
  obtain ⟨m, mu, A, δ, hδ, hmu, hA⟩ := hinv lam0
  have hZ : ∑ i, A i • hcsf G (H (mu i)) ∈ S :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have e1 : ∑ i, A i • hcsf G (H (mu i)) = ∑ lam : n.Partition,
      ((∑ i, A i * (homCount G (H (mu i)) lam : ℚ)) * (stab (expVec k lam) : ℚ)) •
        monoSym lam := by
    simp only [hcsf_eq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : stab (expVec (mu i).parts.card lam) = stab (expVec k lam) := by rw [hmu i, hk]
    rw [hs, mul_assoc]
  rw [e1, ← Finset.add_sum_erase _ _ (Finset.mem_univ lam0)] at hZ
  have h2 : ∑ lam ∈ Finset.univ.erase lam0,
      ((∑ i, A i * (homCount G (H (mu i)) lam : ℚ)) * (stab (expVec k lam) : ℚ)) •
        monoSym lam ∈ S := by
    refine Submodule.sum_mem _ fun lam hlam => ?_
    have hne := Finset.ne_of_mem_erase hlam
    rcases lt_trichotomy lam.parts.card k with h | h | h
    · exact Submodule.smul_mem _ _ (ih _ h lam rfl)
    · rw [hA lam (h.trans hk.symm), ite_eq_right hne]; simp
    · have : ∀ i, homCount G (H (mu i)) lam = 0 := fun i =>
        homCount_eq_zero _ _ _ (by rw [hmu i, hk]; exact h)
      simp [this]
  have h3 := (Submodule.add_mem_iff_left _ h2).1 hZ
  rw [hA lam0 rfl, ite_eq_left rfl] at h3
  refine (Submodule.smul_mem_iff _ (mul_ne_zero hδ ?_)).1 h3
  exact_mod_cast (stab_pos _).ne'

/-! ### Certificates -/

/-- one row of a certificate: a partition `p`, the packed adjacency matrix `M` of `H_p`, the
homomorphism counts `d` and a column `a` of the inverse matrix -/
structure Row where
  p : List ℕ
  M : ℕ
  d : List ℕ
  a : List ℤ

/-- all partitions of `rem` with parts at most `mx` (as decreasing lists) -/
def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, rem, _ => if rem = 0 then [[]] else []
  | f + 1, rem, mx => if rem = 0 then [[]] else
      (List.range mx).flatMap fun i =>
        if i + 1 ≤ rem then (gen f (rem - (i + 1)) (i + 1)).map (List.cons (i + 1)) else []

theorem mem_gen (f : ℕ) : ∀ (l : List ℕ) (rem mx : ℕ), l.length ≤ f → l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, 0 < x ∧ x ≤ mx) → l.sum = rem → l ∈ gen f rem mx := by
  induction f with
  | zero =>
    intro l rem mx h1 _ _ h4
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp at h4
    simp [gen, ← h4]
  | succ f ih =>
    intro l rem mx h1 h2 h3 h4
    cases l with
    | nil => simp at h4; simp [gen, ← h4]
    | cons a l =>
      have ha := h3 a (by simp)
      simp only [List.sum_cons] at h4
      simp only [List.length_cons] at h1
      rw [List.pairwise_cons] at h2
      have hr : rem ≠ 0 := by omega
      simp only [gen, hr, ite_false, List.mem_flatMap, List.mem_range]
      refine ⟨a - 1, by omega, ?_⟩
      have e : a - 1 + 1 = a := by omega
      rw [e, ite_eq_left (by omega : a ≤ rem)]
      refine List.mem_map_of_mem (ih l _ _ (by omega) h2.2 ?_ (by omega))
      intro x hx
      exact ⟨(h3 x (by simp [hx])).1, h2.1 x hx⟩

/-- code of a partition given as a list -/
def codeL (p : List ℕ) : ℕ := (p.map (16 ^ ·)).sum

/-- code of a partition -/
def codeP {n : ℕ} (lam : n.Partition) : ℕ := (lam.parts.map (16 ^ ·)).sum

/-- table lookup -/
def Mof : List Row → ℕ → ℕ
  | [], _ => 0
  | r :: T, c => if c = codeL r.p then r.M else Mof T c

/-- checks on the list of partitions and on the graph `G` -/
structure Good (n : ℕ) (Es : List (List ℕ)) : Prop where
  len : Es.length = n
  le : n ≤ 11
  wf : ∀ v < n, ∀ d ∈ Es.getD v [], d < v
  nodup : ((gen n n n).map codeL).Nodup
  part : ∀ p ∈ gen n n n, p.sum = n ∧ ∀ x ∈ p, 0 < x

/-- checks on the block of partitions of length `k` -/
structure Block (n : ℕ) (Es : List (List ℕ)) (T : List Row) (k : ℕ) (ws cs : List ℕ)
    (B : List Row) (δ : ℤ) : Prop where
  kn : k ≤ n
  hws : ws = List.range k
  hcs : cs = B.map fun r => codeL r.p
  list : (gen n n n).filter (fun p => p.length = k) = B.map Row.p
  tab : ∀ r ∈ B, Mof T (codeL r.p) = r.M
  sym : ∀ r ∈ B, ∀ a < k, ∀ b < k, adjB r.M a b = adjB r.M b a
  cnt : ∀ r ∈ B, run ws cs r.M Es [] (n - k) = Nat.ofDigits (2 ^ 40) r.d
  dlen : ∀ r ∈ B, r.d.length = cs.length ∧ ∀ x ∈ r.d, x < 2 ^ 40
  inv : ∀ j < B.length, ∀ j' < B.length,
    (B.map fun r => r.a.getD j 0 * (r.d.getD j' 0 : ℤ)).sum = if j = j' then δ else 0
  del : δ ≠ 0

theorem exists_list {n : ℕ} (lam : n.Partition) : ∃ p ∈ gen n n n, lam.parts = (p : Multiset ℕ) := by
  refine ⟨lam.parts.sort (· ≥ ·), ?_, (Multiset.sort_eq _ _).symm⟩
  have hs : (lam.parts.sort (· ≥ ·)).sum = n := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, lam.parts_sum]
  have hpos : ∀ x ∈ lam.parts, 0 < x := fun x hx => lam.parts_pos hx
  apply mem_gen
  · rw [Multiset.length_sort]
    have := Multiset.card_nsmul_le_sum (s := lam.parts) (a := 1) (fun x hx => hpos x hx)
    rw [lam.parts_sum] at this
    simpa using this
  · exact Multiset.pairwise_sort _ _
  · intro x hx
    rw [Multiset.mem_sort] at hx
    exact ⟨hpos x hx, by rw [← lam.parts_sum]; exact Multiset.le_sum_of_mem hx⟩
  · exact hs

theorem codeP_eq {n : ℕ} {lam : n.Partition} {p : List ℕ} (h : lam.parts = (p : Multiset ℕ)) :
    codeP lam = codeL p := by
  unfold codeP codeL
  rw [h, Multiset.map_coe, Multiset.sum_coe]

theorem codeP_inj {n : ℕ} {Es : List (List ℕ)} (hG : Good n Es) {lam mu : n.Partition}
    (h : codeP lam = codeP mu) : lam = mu := by
  obtain ⟨p, hp, h1⟩ := exists_list lam
  obtain ⟨q, hq, h2⟩ := exists_list mu
  rw [codeP_eq h1, codeP_eq h2] at h
  have := List.inj_on_of_nodup_map hG.nodup hp hq h
  apply Nat.Partition.ext
  rw [h1, h2, this]

theorem sum_fib {n k : ℕ} (g : Fin n → Fin k) : ∑ w, fib g w = n := by
  unfold fib
  rw [← Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
    (by simp)]
  simp

theorem ftype_iff {n : ℕ} {Es : List (List ℕ)} (hG : Good n Es) (lam : n.Partition) (k : ℕ)
    (hk : lam.parts.card = k) (g : Fin n → Fin k) :
    ftype g = lam.parts ↔ (∀ w, fib g w ≠ 0) ∧ ∑ w, 16 ^ fib g w = codeP lam := by
  have full : (∀ w, fib g w ≠ 0) → ftype g = (Finset.univ : Finset (Fin k)).val.map (fib g) := by
    intro h
    unfold ftype
    rw [Multiset.filter_eq_self]
    intro a ha
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 ha
    exact h w
  constructor
  · intro h
    have h1 : ftype g = (Finset.univ : Finset (Fin k)).val.map (fib g) := by
      apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
      have : ((Finset.univ : Finset (Fin k)).val.map (fib g)).card = k := by simp
      rw [this]
      exact (hk.symm.trans (congrArg Multiset.card h).symm).le
    constructor
    · intro w
      have : fib g w ∈ ftype g := by
        rw [h1]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ w)
      exact (Multiset.mem_filter.1 this).2
    · unfold codeP
      rw [← h, h1, Multiset.map_map]
      rfl
  · rintro ⟨h1, h2⟩
    let nu : n.Partition := ⟨ftype g, fun {i} hi => Nat.pos_of_ne_zero (Multiset.mem_filter.1 hi).2,
      by rw [full h1]; exact sum_fib g⟩
    have : codeP nu = codeP lam := by
      rw [← h2]
      show ((ftype g).map (16 ^ ·)).sum = _
      rw [full h1, Multiset.map_map]
      rfl
    exact congrArg Nat.Partition.parts (codeP_inj hG this)

theorem homCount_eq {n : ℕ} {Es : List (List ℕ)} {T : List Row} {k : ℕ} {ws cs : List ℕ}
    {B : List Row} {δ : ℤ} (hG : Good n Es) (hB : Block n Es T k ws cs B δ) (r : Row) (hr : r ∈ B)
    (j : ℕ) (hj : j < B.length) (lam : n.Partition) (hlam : lam.parts = (B[j].p : Multiset ℕ))
    (hk : lam.parts.card = k) :
    homCount (gr n Es) (toH k r.M) lam = r.d.getD j 0 := by
  classical
  have hcn : cs.Nodup := by
    have h1 : ((gen n n n).filter (fun p => p.length = k)).map codeL = cs := by
      rw [hB.list, hB.hcs, List.map_map]; rfl
    rw [← h1]
    exact hG.nodup.sublist (List.filter_sublist.map _)
  have h1 := run_eq_ofDigits k r.M Es cs hcn hG.len hB.kn (hB.sym r hr) hG.wf
  rw [← hB.hws, hB.cnt r hr] at h1
  have h2 := Nat.ofDigits_inj_of_len_eq (by norm_num) (by simpa using (hB.dlen r hr).1)
    (hB.dlen r hr).2 ?_ h1
  · have hj2 : j < cs.length := by rw [hB.hcs]; simpa using hj
    rw [h2, List.getD_eq_getElem _ _ (by simpa using hj2), List.getElem_map]
    have hc : cs[j] = codeP lam := by
      rw [codeP_eq hlam]
      simp only [hB.hcs, List.getElem_map]
    rw [hc]
    unfold homCount
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ftype_iff hG lam k hk g]
  · intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    refine (Finset.card_le_univ _).trans_lt ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc k ^ n ≤ 11 ^ n := Nat.pow_le_pow_left (hB.kn.trans hG.le) n
      _ ≤ 11 ^ 11 := Nat.pow_le_pow_right (by norm_num) hG.le
      _ < 2 ^ 40 := by norm_num

theorem sum_map_eq {α : Type*} (B : List α) (f : α → ℤ) :
    (B.map f).sum = ∑ i : Fin B.length, f B[i] := by
  induction B with
  | nil => simp
  | cons a B ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (B.length + 1) => f ((a :: B)[(i : ℕ)]'i.2))).symm

theorem block_mem {n : ℕ} {Es : List (List ℕ)} {T : List Row} {k : ℕ} {ws cs : List ℕ}
    {B : List Row} {δ : ℤ} (hB : Block n Es T k ws cs B δ) (lam : n.Partition)
    (hk : lam.parts.card = k) : ∃ j, ∃ hj : j < B.length, lam.parts = (B[j].p : Multiset ℕ) := by
  obtain ⟨p, hp, h⟩ := exists_list lam
  have h1 : p ∈ (gen n n n).filter (fun p => p.length = k) := by
    rw [List.mem_filter]
    refine ⟨hp, ?_⟩
    rw [h] at hk
    simpa using hk
  rw [hB.list] at h1
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  exact ⟨j, hj, h⟩

/-- the family given by a table: `H_λ` has `ℓ(λ)` vertices -/
def fam {n : ℕ} (T : List Row) (lam : n.Partition) : LoopedGraph (Fin lam.parts.card) :=
  toH lam.parts.card (Mof T (codeP lam))

theorem block_inv {n : ℕ} {Es : List (List ℕ)} {T : List Row} {k : ℕ} {ws cs : List ℕ}
    {B : List Row} {δ : ℤ} (hG : Good n Es) (hB : Block n Es T k ws cs B δ) (lam0 : n.Partition)
    (hk : lam0.parts.card = k) : ∃ (m : ℕ) (mu : Fin m → n.Partition) (A : Fin m → ℚ) (δ : ℚ),
      δ ≠ 0 ∧ (∀ i, (mu i).parts.card = lam0.parts.card) ∧
      ∀ lam : n.Partition, lam.parts.card = lam0.parts.card →
        ∑ i, A i * (homCount (gr n Es) (fam T (mu i)) lam : ℚ) = if lam = lam0 then δ else 0 := by
  have hmem : ∀ i : Fin B.length, B[i].p ∈ (gen n n n).filter (fun p => p.length = k) := by
    intro i
    rw [hB.list]
    exact List.mem_map_of_mem (List.getElem_mem i.2)
  have hg : ∀ i : Fin B.length, B[i].p ∈ gen n n n := fun i => (List.mem_filter.1 (hmem i)).1
  have hl : ∀ i : Fin B.length, B[i].p.length = k := fun i => by
    simpa using (List.mem_filter.1 (hmem i)).2
  let mu : Fin B.length → n.Partition := fun i =>
    ⟨(B[i].p : Multiset ℕ), fun {x} hx => (hG.part _ (hg i)).2 x hx, by
      rw [Multiset.sum_coe]; exact (hG.part _ (hg i)).1⟩
  have hmu : ∀ i, (mu i).parts.card = k := hl
  obtain ⟨j0, hj0, h0⟩ := block_mem hB lam0 hk
  refine ⟨B.length, mu, fun i => (B[i].a.getD j0 0 : ℤ), δ, by exact_mod_cast hB.del,
    fun i => (hmu i).trans hk.symm, ?_⟩
  intro lam hlam
  obtain ⟨j, hj, h⟩ := block_mem hB lam (hlam.trans hk)
  have hc : ∀ i : Fin B.length,
      homCount (gr n Es) (fam T (mu i)) lam = B[i].d.getD j 0 := by
    intro i
    have hr : B[i] ∈ B := List.getElem_mem i.2
    have e1 : Mof T (codeP (mu i)) = B[i].M := by
      rw [codeP_eq (p := B[i].p) rfl]; exact hB.tab _ hr
    unfold fam
    rw [e1, hmu i]
    exact homCount_eq hG hB _ hr j hj lam h (hlam.trans hk)
  simp only [hc]
  have h2 := hB.inv j0 hj0 j hj
  rw [sum_map_eq] at h2
  have h3 := congrArg (Int.cast : ℤ → ℚ) h2
  push_cast at h3
  have h4 : j0 = j ↔ lam = lam0 := by
    constructor
    · rintro rfl
      exact Nat.Partition.ext (h.trans h0.symm)
    · rintro rfl
      have hn : (B.map Row.p).Nodup := by
        rw [← hB.list]; exact (List.Nodup.of_map _ hG.nodup).filter _
      have hpq : B[j0].p = B[j].p := by
        have ha := hg ⟨j0, hj0⟩
        have hb := hg ⟨j, hj⟩
        refine List.inj_on_of_nodup_map hG.nodup ha hb ?_
        have := (codeP_eq h0).symm.trans (codeP_eq h)
        exact this
      exact (List.Nodup.getElem_inj_iff hn (hi := by simpa using hj0) (hj := by simpa using hj)).1
        (by simpa using hpq)
  simp only [h4] at h3
  exact h3

theorem span_of_cert {n : ℕ} {Es : List (List ℕ)} {T : List Row} (hG : Good n Es)
    (hB : ∀ k, 1 ≤ k → k ≤ n → ∃ ws cs B δ, Block n Es T k ws cs B δ) (hn : 0 < n) :
    Submodule.span ℚ (Set.range fun lam : n.Partition => hcsf (gr n Es) (fam T lam)) = Lam n := by
  apply span_of_blocks
  intro lam0
  have h1 : 1 ≤ lam0.parts.card := by
    rw [Nat.one_le_iff_ne_zero, Ne, Multiset.card_eq_zero]
    intro h
    have := lam0.parts_sum
    rw [h] at this
    simp at this
    omega
  have h2 : lam0.parts.card ≤ n := by
    have := Multiset.card_nsmul_le_sum (s := lam0.parts) (a := 1) (fun x hx => lam0.parts_pos hx)
    rw [lam0.parts_sum] at this
    simpa using this
  obtain ⟨ws, cs, B, δ, hb⟩ := hB _ h1 h2
  exact block_inv hG hb lam0 rfl

/-! ### The definition of `hcsf` is the intended one

Setting `x_i = 0` for `i ≥ N = |V(H)|` in `X_G^H` gives back the labelling polynomial. This is not
used in the proof of `solution`; it documents that `hcsf` is the extension described in the paper. -/

theorem coeff_labelPoly_general {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N))
    (e : Fin N →₀ ℕ) : (labelPoly G H).coeff e =
      open Classical in
      ∑ f : Fin n → Fin N with IsHom G H f,
        ((Finset.univ.filter fun φ : Equiv.Perm (Fin N) => ∀ i, fib f i = e (φ i)).card : ℚ) := by
  classical
  unfold labelPoly
  rw [Finset.sum_comm, MvPolynomial.coeff_sum]
  refine Finset.sum_congr (by congr!) fun f _ => ?_
  rw [MvPolynomial.coeff_sum]
  simp only [coeff_prod_X, fib_perm]
  rw [Finset.sum_boole]

theorem labelPoly_symm {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N))
    (e e' : Fin N →₀ ℕ)
    (h : (Finset.univ : Finset (Fin N)).val.map e = (Finset.univ : Finset (Fin N)).val.map e') :
    (labelPoly G H).coeff e = (labelPoly G H).coeff e' := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_perm _ _ h
  rw [coeff_labelPoly_general, coeff_labelPoly_general]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  refine Finset.card_bij' (fun φ _ => φ.trans ψ) (fun φ _ => φ.trans ψ.symm) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    intro i
    rw [Equiv.trans_apply, hψ, hφ]
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    intro i
    rw [Equiv.trans_apply, ← hψ, Equiv.apply_symm_apply, hφ]
  · intro φ _; ext i; simp
  · intro φ _; ext i; simp

theorem hcsf_truncate {n N : ℕ} (G : SimpleGraph (Fin n)) (H : LoopedGraph (Fin N))
    (e : Fin N →₀ ℕ) :
    MvPowerSeries.coeff (e.embDomain Fin.valEmbedding) (hcsf G H) = (labelPoly G H).coeff e := by
  classical
  have ht : expType (e.embDomain Fin.valEmbedding) = e.support.val.map e := by
    unfold expType
    rw [Finsupp.support_embDomain, Finset.map_val, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro a _
    exact Finsupp.embDomain_apply_self _ _ _
  have hs : (e.support.val.map e).sum = ∑ i, e i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi
  have hm : ∀ lam : n.Partition, MvPowerSeries.coeff (e.embDomain Fin.valEmbedding) (monoSym lam) =
      if expType (e.embDomain Fin.valEmbedding) = lam.parts then (1 : ℚ) else 0 := fun _ => rfl
  unfold hcsf
  rw [map_sum]
  simp only [map_smul, hm, smul_eq_mul, ht]
  by_cases hd : ∑ i, e i = n
  · let mu : n.Partition := ⟨e.support.val.map e, fun {i} hi => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hi
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha), by rw [hs, hd]⟩
    have hc : mu.parts.card ≤ N := by
      show (e.support.val.map e).card ≤ N
      rw [Multiset.card_map, Finset.card_val]
      simpa using Finset.card_le_univ e.support
    rw [Finset.sum_eq_single mu]
    · rw [ite_eq_left (show e.support.val.map e = mu.parts from rfl), ite_eq_left hc, mul_one]
      apply labelPoly_symm
      rw [map_expVec mu hc]
      have h1 := Multiset.filter_add_not (· ∈ e.support) (Finset.univ : Finset (Fin N)).val
      have h2 : (Finset.univ : Finset (Fin N)).val.filter (· ∈ e.support) = e.support.val := by
        rw [← Finset.filter_val]; congr 1; ext; simp
      rw [h2] at h1
      conv_rhs => rw [← h1]
      rw [Multiset.map_add]
      congr 1
      symm
      rw [Multiset.eq_replicate]
      constructor
      · have h3 := congrArg Multiset.card h1
        rw [Multiset.card_add] at h3
        rw [Multiset.card_map]
        show _ = N - (e.support.val.map e).card
        rw [Multiset.card_map]
        simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin] at h3 ⊢
        omega
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
        simpa using (Multiset.mem_filter.1 ha).2
    · intro lam _ hne
      refine mul_eq_zero_of_right _ (ite_eq_right ?_)
      intro h
      exact hne (Nat.Partition.ext h.symm)
    · simp
  · rw [Finset.sum_eq_zero, coeff_labelPoly_general, Finset.sum_eq_zero]
    · intro f _
      rw [card_coset, ite_eq_right, Nat.cast_zero]
      intro h
      apply hd
      have h1 := congrArg Multiset.sum h
      exact h1.symm.trans (sum_fib f)
    · intro lam _
      refine mul_eq_zero_of_right _ (ite_eq_right ?_)
      intro h
      apply hd
      rw [← hs, h, lam.parts_sum]

/-! #### `n = 8`: `G` has the edges 0-1, 1-2, 0-3, 2-3, 0-4, 5-6 -/

/-- backward offsets of the edges of `G` for `n = 8` -/
def E8 : List (List ℕ) := [[], [0], [0], [2, 0], [3], [], [0], []]

/-- certificate for `n = 8`, partitions of length `1` -/
def B8_1 : List Row :=
  [⟨[8], 1,
    [1], [1]⟩]

/-- certificate for `n = 8`, partitions of length `2` -/
def B8_2 : List Row :=
  [⟨[4, 4], 1,
    [0, 0, 0, 1], [56, -56, 28, 28]⟩,
   ⟨[5, 3], 131073,
    [0, 2, 2, 2], [-44, 44, -30, 0]⟩,
   ⟨[6, 2], 65538,
    [4, 4, 0, 0], [-6, 13, -13, 0]⟩,
   ⟨[7, 1], 65539,
    [13, 28, 22, 8], [4, -4, 4, 0]⟩]

/-- certificate for `n = 8`, partitions of length `3` -/
def B8_3 : List Row :=
  [⟨[3, 3, 2], 131073,
    [0, 0, 0, 2, 0], [58, -106, 0, 70, -150]⟩,
   ⟨[4, 2, 2], 65538,
    [0, 0, 4, 0, 0], [-1, -3, 35, 0, -65]⟩,
   ⟨[4, 3, 1], 4295098372,
    [4, 2, 4, 4, 2], [77, -84, 0, 0, 0]⟩,
   ⟨[5, 2, 1], 65539,
    [0, 0, 13, 15, 7], [-4, -12, 0, 0, 20]⟩,
   ⟨[6, 1, 1], 4295098373,
    [12, 11, 18, 26, 9], [-14, 28, 0, 0, 0]⟩]

/-- certificate for `n = 8`, partitions of length `4` -/
def B8_4 : List Row :=
  [⟨[2, 2, 2, 2], 4295098372,
    [0, 2, 0, 0, 2], [-80, 8, 24, -40, 76]⟩,
   ⟨[3, 2, 2, 1], 281483566907400,
    [0, 16, 8, 8, 0], [-67, 20, -3, -16, -20]⟩,
   ⟨[3, 3, 1, 1], 4295098373,
    [0, 6, 0, 5, 2], [24, -8, -24, 40, 8]⟩,
   ⟨[4, 2, 1, 1], 4295032838,
    [0, 12, 16, 12, 0], [2, -10, 12, 8, 10]⟩,
   ⟨[5, 1, 1, 1], 281479271809036,
    [6, 38, 18, 14, 4], [28, 0, 0, 0, 0]⟩]

/-- certificate for `n = 8`, partitions of length `5` -/
def B8_5 : List Row :=
  [⟨[2, 2, 2, 1, 1], 281483566907400,
    [0, 8, 0], [-5, 15, -24]⟩,
   ⟨[3, 2, 1, 1, 1], 281479271809036,
    [6, 2, 0], [20, 0, 0]⟩,
   ⟨[4, 1, 1, 1, 1], 281483566907401,
    [0, 16, 10], [0, 0, 12]⟩]

/-- certificate for `n = 8`, partitions of length `6` -/
def B8_6 : List Row :=
  [⟨[2, 2, 1, 1, 1, 1], 2417851639510741918416904,
    [12, 4], [3, -7]⟩,
   ⟨[3, 1, 1, 1, 1, 1], 4835703279021604091789315,
    [14, 6], [-2, 6]⟩]

/-- certificate for `n = 8`, partitions of length `7` -/
def B8_7 : List Row :=
  [⟨[2, 1, 1, 1, 1, 1, 1], 2852310565169381134335142330370,
    [4], [1]⟩]

/-- certificate for `n = 8`, partitions of length `8` -/
def B8_8 : List Row :=
  [⟨[1, 1, 1, 1, 1, 1, 1, 1], 1346899316252314900345901023336,
    [4], [1]⟩]

/-- the table of the graphs `H_λ` for `n = 8` -/
def T8 : List Row := B8_1 ++ B8_2 ++ B8_3 ++ B8_4 ++ B8_5 ++ B8_6 ++ B8_7 ++ B8_8

theorem good8 : Good 8 E8 where
  len := by decide +kernel
  le := by decide +kernel
  wf := by decide +kernel
  nodup := by decide +kernel
  part := by decide +kernel

theorem block8_1 : Block 8 E8 T8 1 [0]
    [4294967296] B8_1 1 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block8_2 : Block 8 E8 T8 2 [0, 1]
    [131072, 1052672, 16777472, 268435472] B8_2 28 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block8_3 : Block 8 E8 T8 3 [0, 1, 2]
    [8448, 66048, 69648, 1048848, 16777248] B8_3 140 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block8_4 : Block 8 E8 T8 4 [0, 1, 2, 3]
    [1024, 4624, 8224, 65824, 1048624] B8_4 168 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block8_5 : Block 8 E8 T8 5 [0, 1, 2, 3, 4]
    [800, 4400, 65600] B8_5 120 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block8_6 : Block 8 E8 T8 6 [0, 1, 2, 3, 4, 5]
    [576, 4176] B8_6 8 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block8_7 : Block 8 E8 T8 7 [0, 1, 2, 3, 4, 5, 6]
    [352] B8_7 4 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block8_8 : Block 8 E8 T8 8 [0, 1, 2, 3, 4, 5, 6, 7]
    [128] B8_8 4 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem span8 : Submodule.span ℚ (Set.range fun lam : Nat.Partition 8 =>
    hcsf (gr 8 E8) (fam T8 lam)) = Lam 8 := by
  refine span_of_cert good8 ?_ (by norm_num)
  intro k h1 h2
  interval_cases k
  · exact ⟨_, _, _, _, block8_1⟩
  · exact ⟨_, _, _, _, block8_2⟩
  · exact ⟨_, _, _, _, block8_3⟩
  · exact ⟨_, _, _, _, block8_4⟩
  · exact ⟨_, _, _, _, block8_5⟩
  · exact ⟨_, _, _, _, block8_6⟩
  · exact ⟨_, _, _, _, block8_7⟩
  · exact ⟨_, _, _, _, block8_8⟩

/-! #### `n = 9`: `G` has the edges 0-1, 1-2, 0-3, 2-3, 0-4, 2-4, 1-5, 6-7 -/

/-- backward offsets of the edges of `G` for `n = 9` -/
def E9 : List (List ℕ) := [[], [0], [0], [2, 0], [3, 1], [3], [], [0], []]

/-- certificate for `n = 9`, partitions of length `1` -/
def B9_1 : List Row :=
  [⟨[9], 1,
    [1], [1]⟩]

/-- certificate for `n = 9`, partitions of length `2` -/
def B9_2 : List Row :=
  [⟨[5, 4], 1,
    [0, 0, 0, 1], [0, 152, -240, 88]⟩,
   ⟨[6, 3], 131073,
    [0, 2, 2, 2], [0, -112, 156, 0]⟩,
   ⟨[7, 2], 65538,
    [8, 0, 0, 0], [11, -31, 31, 0]⟩,
   ⟨[8, 1], 65539,
    [31, 39, 28, 9], [0, 8, -8, 0]⟩]

/-- certificate for `n = 9`, partitions of length `3` -/
def B9_3 : List Row :=
  [⟨[3, 3, 3], 131073,
    [0, 0, 0, 0, 0, 2, 0], [-38832, 19048, 0, -47792, -11776, 54464, -108192]⟩,
   ⟨[4, 3, 2], 65538,
    [0, 0, 4, 0, 0, 0, 0], [-48294, -18219, 27232, 43802, -21344, 0, 30268]⟩,
   ⟨[4, 4, 1], 4295098372,
    [2, 4, 4, 0, 0, 4, 2], [43808, 5328, 0, -17760, 0, 0, 0]⟩,
   ⟨[5, 2, 2], 65539,
    [0, 0, 6, 0, 19, 20, 8], [-28800, 4096, 0, -9728, -2944, 0, 20608]⟩,
   ⟨[5, 3, 1], 4295098373,
    [3, 22, 6, 14, 25, 32, 10], [7104, -3552, 0, 11840, 0, 0, 0]⟩,
   ⟨[6, 2, 1], 4295032838,
    [0, 80, 40, 24, 32, 0, 0], [-4144, 2072, 0, -2368, 0, 0, 0]⟩,
   ⟨[7, 1, 1], 196611,
    [0, 0, 70, 0, 112, 56, 16], [4484, -494, 0, -316, 1472, 0, -3496]⟩]

/-- certificate for `n = 9`, partitions of length `4` -/
def B9_4 : List Row :=
  [⟨[3, 2, 2, 2], 4295098372,
    [0, 2, 0, 0, 0, 2], [-1912, -360, -480, 360, -2412, 9696]⟩,
   ⟨[3, 3, 2, 1], 281483566907400,
    [0, 16, 0, 16, 0, 0], [-2304, 1158, -12, 9, -177, -1158]⟩,
   ⟨[4, 2, 2, 1], 4295098373,
    [0, 3, 8, 0, 6, 2], [-6240, 1872, 2496, -1872, -528, -1872]⟩,
   ⟨[4, 3, 1, 1], 4295032838,
    [0, 0, 24, 32, 0, 0], [-1214, -336, 330, 336, -384, 336]⟩,
   ⟨[5, 2, 1, 1], 281479271809036,
    [12, 28, 36, 32, 0, 4], [1556, 0, 0, 0, 0, 0]⟩,
   ⟨[6, 1, 1, 1], 281483566907401,
    [0, 22, 32, 36, 52, 14], [720, -216, -288, 216, 420, 216]⟩]

/-- certificate for `n = 9`, partitions of length `5` -/
def B9_5 : List Row :=
  [⟨[2, 2, 2, 2, 1], 281483566907400,
    [0, 0, 8, 0, 0], [30, 0, 18, -30, 25]⟩,
   ⟨[3, 2, 2, 1, 1], 281479271809036,
    [0, 12, 0, 0, 0], [-156, 12, 0, -36, 48]⟩,
   ⟨[3, 3, 1, 1, 1], 281483566907401,
    [0, 0, 10, 16, 12], [0, 0, 0, 0, 12]⟩,
   ⟨[4, 2, 1, 1, 1], 281492156776458,
    [1, 16, 0, 1, 0], [144, 0, 0, 0, 0]⟩,
   ⟨[5, 1, 1, 1, 1], 18447025557276459032,
    [0, 72, 40, 24, 0], [-6, 0, 0, 6, -8]⟩]

/-- certificate for `n = 9`, partitions of length `6` -/
def B9_6 : List Row :=
  [⟨[2, 2, 2, 1, 1, 1], 36894895556663443464,
    [0, 24, 0], [0, 1, -16]⟩,
   ⟨[3, 2, 1, 1, 1, 1], 19343477197183756192448512,
    [2, 32, 2], [0, 0, 12]⟩,
   ⟨[4, 1, 1, 1, 1, 1], 38685663122845165231276032,
    [6, 0, 0], [4, 0, -4]⟩]

/-- certificate for `n = 9`, partitions of length `7` -/
def B9_7 : List Row :=
  [⟨[2, 2, 1, 1, 1, 1, 1], 316912650093951683221404516360,
    [12, 0], [1, -3]⟩,
   ⟨[3, 1, 1, 1, 1, 1, 1], 2535378572151640782104220991499,
    [12, 4], [0, 3]⟩]

/-- certificate for `n = 9`, partitions of length `8` -/
def B9_8 : List Row :=
  [⟨[2, 1, 1, 1, 1, 1, 1, 1], 41539167154739614582577945047465984,
    [4], [1]⟩]

/-- certificate for `n = 9`, partitions of length `9` -/
def B9_9 : List Row :=
  [⟨[1, 1, 1, 1, 1, 1, 1, 1, 1], 11569932795146222513736365389983133990920,
    [8], [1]⟩]

/-- the table of the graphs `H_λ` for `n = 9` -/
def T9 : List Row := B9_1 ++ B9_2 ++ B9_3 ++ B9_4 ++ B9_5 ++ B9_6 ++ B9_7 ++ B9_8 ++ B9_9

theorem good9 : Good 9 E9 where
  len := by decide +kernel
  le := by decide +kernel
  wf := by decide +kernel
  nodup := by decide +kernel
  part := by decide +kernel

theorem block9_1 : Block 9 E9 T9 1 [0]
    [68719476736] B9_1 1 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block9_2 : Block 9 E9 T9 2 [0, 1]
    [1114112, 16781312, 268435712, 4294967312] B9_2 88 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block9_3 : Block 9 E9 T9 3 [0, 1, 2]
    [12288, 69888, 131088, 1049088, 1052688, 16777488, 268435488] B9_3 108928 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block9_4 : Block 9 E9 T9 4 [0, 1, 2, 3]
    [4864, 8464, 66064, 69664, 1048864, 16777264] B9_4 18672 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block9_5 : Block 9 E9 T9 5 [0, 1, 2, 3, 4]
    [1040, 4640, 8240, 65840, 1048640] B9_5 144 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block9_6 : Block 9 E9 T9 6 [0, 1, 2, 3, 4, 5]
    [816, 4416, 65616] B9_6 24 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block9_7 : Block 9 E9 T9 7 [0, 1, 2, 3, 4, 5, 6]
    [592, 4192] B9_7 12 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block9_8 : Block 9 E9 T9 8 [0, 1, 2, 3, 4, 5, 6, 7]
    [368] B9_8 4 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block9_9 : Block 9 E9 T9 9 [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [144] B9_9 8 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem span9 : Submodule.span ℚ (Set.range fun lam : Nat.Partition 9 =>
    hcsf (gr 9 E9) (fam T9 lam)) = Lam 9 := by
  refine span_of_cert good9 ?_ (by norm_num)
  intro k h1 h2
  interval_cases k
  · exact ⟨_, _, _, _, block9_1⟩
  · exact ⟨_, _, _, _, block9_2⟩
  · exact ⟨_, _, _, _, block9_3⟩
  · exact ⟨_, _, _, _, block9_4⟩
  · exact ⟨_, _, _, _, block9_5⟩
  · exact ⟨_, _, _, _, block9_6⟩
  · exact ⟨_, _, _, _, block9_7⟩
  · exact ⟨_, _, _, _, block9_8⟩
  · exact ⟨_, _, _, _, block9_9⟩

/-! #### `n = 10`: `G` has the edges 0-1, 0-2, 1-3, 2-3, 0-4, 3-4, 1-5, 4-5, 2-6, 7-8 -/

/-- backward offsets of the edges of `G` for `n = 10` -/
def E10 : List (List ℕ) := [[], [0], [1], [1, 0], [3, 0], [3, 0], [3], [], [0], []]

/-- certificate for `n = 10`, partitions of length `1` -/
def B10_1 : List Row :=
  [⟨[10], 1,
    [1], [1]⟩]

/-- certificate for `n = 10`, partitions of length `2` -/
def B10_2 : List Row :=
  [⟨[5, 5], 1,
    [0, 0, 0, 0, 1], [-1520, 1520, -1400, 752, 648]⟩,
   ⟨[6, 4], 131073,
    [0, 0, 2, 2, 2], [1120, -1120, 1060, -736, 0]⟩,
   ⟨[7, 3], 65538,
    [4, 4, 0, 0, 0], [-345, 507, -840, 840, 0]⟩,
   ⟨[8, 2], 65539,
    [15, 45, 56, 35, 10], [-100, 100, -112, 112, 0]⟩,
   ⟨[9, 1], 196611,
    [252, 420, 240, 90, 20], [14, -14, 20, -20, 0]⟩]

/-- certificate for `n = 10`, partitions of length `3` -/
def B10_3 : List Row :=
  [⟨[4, 3, 3], 131073,
    [0, 0, 0, 0, 0, 0, 2, 0], [145344, -350320, 263232, 0, -434800, -39720, 214488, -487232]⟩,
   ⟨[4, 4, 2], 65538,
    [0, 0, 0, 4, 0, 0, 0, 0], [-2643309, 4691244, -2818503, 107244, 3866790, -220446, 0, 556080]⟩,
   ⟨[5, 3, 2], 4295098372,
    [2, 2, 2, 4, 0, 0, 4, 2], [744228, -1141776, 612036, 0, -852120, 0, 0, 0]⟩,
   ⟨[5, 4, 1], 65539,
    [0, 0, 0, 15, 0, 30, 26, 9], [-287868, 457408, -243684, 0, 307672, -7944, 0, 74144]⟩,
   ⟨[6, 2, 2], 4295098373,
    [7, 7, 31, 15, 19, 37, 39, 11], [26568, -80352, 53784, 0, -45360, 0, 0, 0]⟩,
   ⟨[6, 3, 1], 4295032838,
    [40, 60, 80, 64, 12, 16, 0, 0], [162, -89424, 89262, 0, -112752, 0, 0, 0]⟩,
   ⟨[7, 2, 1], 4295163910,
    [84, 113, 156, 157, 34, 106, 52, 12], [-14904, 76464, -61560, 0, 77760, 0, 0, 0]⟩,
   ⟨[8, 1, 1], 196611,
    [0, 0, 0, 252, 0, 168, 72, 18], [54942, -103712, 62010, 0, -83276, 3972, 0, -13240]⟩]

/-- certificate for `n = 10`, partitions of length `4` -/
def B10_4 : List Row :=
  [⟨[3, 3, 2, 2], 4295098372,
    [0, 0, 0, 2, 0, 0, 0, 0, 2], [-225120, -164220, 507816, -6072, -126960, 46368, 139104, -144072, 247296]⟩,
   ⟨[3, 3, 3, 1], 281483566907400,
    [0, 0, 0, 16, 8, 0, 8, 0, 0], [-68517, 923634, -539511, 99981, 525297, -322161, -664953, 480861, -99981]⟩,
   ⟨[4, 2, 2, 2], 4295098373,
    [0, 0, 0, 7, 0, 12, 0, 7, 2], [153448, 1329308, -1228152, 50232, 545928, -215464, -646392, 402408, -50232]⟩,
   ⟨[4, 3, 2, 1], 4295032838,
    [0, 0, 0, 40, 20, 12, 16, 0, 0], [-185700, -477273, 705444, -34776, -146004, 112056, 215556, -167256, 34776]⟩,
   ⟨[4, 4, 1, 1], 281479271809036,
    [26, 8, 12, 72, 20, 18, 16, 0, 4], [178296, 0, -346104, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[5, 2, 2, 1], 281483566907401,
    [0, 0, 0, 38, 18, 48, 42, 66, 16], [-9100, -154928, 127188, -5796, -44436, 18676, 56028, -27876, 5796]⟩,
   ⟨[5, 3, 1, 1], 4295163910,
    [0, 4, 0, 72, 41, 14, 56, 20, 3], [146832, 120612, -398544, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[6, 2, 1, 1], 281492156776458,
    [33, 16, 17, 125, 41, 38, 57, 28, 7], [-125856, 0, 272688, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[7, 1, 1, 1], 17180065795,
    [0, 0, 0, 70, 0, 42, 0, 14, 2], [8128, -106582, 38448, 2208, -63480, 19688, 59064, -35328, -2208]⟩]

/-- certificate for `n = 10`, partitions of length `5` -/
def B10_5 : List Row :=
  [⟨[2, 2, 2, 2, 2], 281483566907400,
    [0, 0, 0, 0, 8, 0, 0], [5313, 0, -315, 420, 126, -420, 558]⟩,
   ⟨[3, 2, 2, 2, 1], 281479271809036,
    [0, 6, 8, 6, 0, 0, 0], [-10164, 504, 252, -672, 0, 168, -288]⟩,
   ⟨[3, 3, 2, 1, 1], 281483566907401,
    [0, 0, 0, 0, 18, 24, 14], [-1008, 0, 0, 0, 0, 0, 72]⟩,
   ⟨[4, 2, 2, 1, 1], 281492156776458,
    [0, 7, 12, 10, 0, 1, 0], [-11088, -1008, 0, 1008, 0, -2016, 3456]⟩,
   ⟨[4, 3, 1, 1, 1], 18447025557276459032,
    [0, 24, 72, 48, 60, 12, 0], [-1498, 0, 42, -56, 0, 56, -96]⟩,
   ⟨[5, 2, 1, 1, 1], 844442110656521,
    [0, 10, 16, 14, 0, 2, 0], [12516, 504, -252, -168, 0, 1176, -2016]⟩,
   ⟨[6, 1, 1, 1, 1], 18447588515820208152,
    [1, 49, 121, 68, 65, 28, 14], [1008, 0, 0, 0, 0, 0, 0]⟩]

/-- certificate for `n = 10`, partitions of length `6` -/
def B10_6 : List Row :=
  [⟨[2, 2, 2, 2, 1, 1], 4835758618690875267481616,
    [0, 12, 16, 12, 0], [0, 0, 10, -12, 0]⟩,
   ⟨[3, 2, 2, 1, 1, 1], 4835998426645312762281996,
    [0, 8, 0, 0, 0], [-18, 2, 18, -26, 30]⟩,
   ⟨[3, 3, 1, 1, 1, 1], 4835850857196318418272265,
    [0, 14, 24, 20, 2], [0, 0, 0, 0, 8]⟩,
   ⟨[4, 2, 1, 1, 1, 1], 39894644281003200032669744,
    [1, 9, 0, 0, 0], [16, 0, 0, 0, 0]⟩,
   ⟨[5, 1, 1, 1, 1, 1], 4835850858040777708208130,
    [0, 88, 48, 40, 0], [0, 0, -3, 4, -4]⟩]

/-- certificate for `n = 10`, partitions of length `7` -/
def B10_7 : List Row :=
  [⟨[2, 2, 2, 1, 1, 1, 1], 792284042994300619596599656452,
    [0, 16, 0], [-27, 3, -9]⟩,
   ⟨[3, 2, 1, 1, 1, 1, 1], 1267657854963741524876371427328,
    [2, 18, 0], [24, 0, 0]⟩,
   ⟨[4, 1, 1, 1, 1, 1, 1], 316912650204638621588125188098,
    [0, 18, 6], [0, 0, 8]⟩]

/-- certificate for `n = 10`, partitions of length `8` -/
def B10_8 : List Row :=
  [⟨[2, 2, 1, 1, 1, 1, 1, 1], 176538410258785627158237637746622496,
    [4, 0], [1, 0]⟩,
   ⟨[3, 1, 1, 1, 1, 1, 1, 1], 166156035008846623364556249348177920,
    [0, 4], [0, 1]⟩]

/-- certificate for `n = 10`, partitions of length `9` -/
def B10_9 : List Row :=
  [⟨[2, 1, 1, 1, 1, 1, 1, 1, 1], 10889124014399192745900677667760239542464,
    [4], [1]⟩]

/-- certificate for `n = 10`, partitions of length `10` -/
def B10_10 : List Row :=
  [⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 847440567709374101743307339951743583163842598,
    [8], [1]⟩]

/-- the table of the graphs `H_λ` for `n = 10` -/
def T10 : List Row := B10_1 ++ B10_2 ++ B10_3 ++ B10_4 ++ B10_5 ++ B10_6 ++ B10_7 ++ B10_8 ++ B10_9 ++ B10_10

theorem good10 : Good 10 E10 where
  len := by decide +kernel
  le := by decide +kernel
  wf := by decide +kernel
  nodup := by decide +kernel
  part := by decide +kernel

theorem block10_1 : Block 10 E10 T10 1 [0]
    [1099511627776] B10_1 1 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_2 : Block 10 E10 T10 2 [0, 1]
    [2097152, 16842752, 268439552, 4294967552, 68719476752] B10_2 648 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_3 : Block 10 E10 T10 3 [0, 1, 2]
    [73728, 131328, 1052928, 1114128, 16777728, 16781328, 268435728, 4294967328] B10_3 428976 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_4 : Block 10 E10 T10 4 [0, 1, 2, 3]
    [8704, 12304, 66304, 69904, 131104, 1049104, 1052704, 16777504, 268435504] B10_4 482448 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_5 : Block 10 E10 T10 5 [0, 1, 2, 3, 4]
    [1280, 4880, 8480, 66080, 69680, 1048880, 16777280] B10_5 1008 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_6 : Block 10 E10 T10 6 [0, 1, 2, 3, 4, 5]
    [1056, 4656, 8256, 65856, 1048656] B10_6 16 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_7 : Block 10 E10 T10 7 [0, 1, 2, 3, 4, 5, 6]
    [832, 4432, 65632] B10_7 48 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_8 : Block 10 E10 T10 8 [0, 1, 2, 3, 4, 5, 6, 7]
    [608, 4208] B10_8 4 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_9 : Block 10 E10 T10 9 [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [384] B10_9 4 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block10_10 : Block 10 E10 T10 10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    [160] B10_10 8 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem span10 : Submodule.span ℚ (Set.range fun lam : Nat.Partition 10 =>
    hcsf (gr 10 E10) (fam T10 lam)) = Lam 10 := by
  refine span_of_cert good10 ?_ (by norm_num)
  intro k h1 h2
  interval_cases k
  · exact ⟨_, _, _, _, block10_1⟩
  · exact ⟨_, _, _, _, block10_2⟩
  · exact ⟨_, _, _, _, block10_3⟩
  · exact ⟨_, _, _, _, block10_4⟩
  · exact ⟨_, _, _, _, block10_5⟩
  · exact ⟨_, _, _, _, block10_6⟩
  · exact ⟨_, _, _, _, block10_7⟩
  · exact ⟨_, _, _, _, block10_8⟩
  · exact ⟨_, _, _, _, block10_9⟩
  · exact ⟨_, _, _, _, block10_10⟩

/-! #### `n = 11`: `G` has the edges 0-1, 0-2, 1-3, 2-3, 0-4, 3-4, 1-5, 4-5, 0-6, 2-7, 6-7, 8-9 -/

/-- backward offsets of the edges of `G` for `n = 11` -/
def E11 : List (List ℕ) := [[], [0], [1], [1, 0], [3, 0], [3, 0], [5], [4, 0], [], [0], []]

/-- certificate for `n = 11`, partitions of length `1` -/
def B11_1 : List Row :=
  [⟨[11], 1,
    [1], [1]⟩]

/-- certificate for `n = 11`, partitions of length `2` -/
def B11_2 : List Row :=
  [⟨[6, 5], 1,
    [0, 0, 0, 0, 1], [0, -7920, 30096, -45936, 15840]⟩,
   ⟨[7, 4], 131073,
    [0, 0, 2, 2, 2], [0, 5610, -20790, 28710, 0]⟩,
   ⟨[8, 3], 65538,
    [8, 0, 0, 0, 0], [1980, -6325, 10659, -10659, 0]⟩,
   ⟨[9, 2], 65539,
    [32, 69, 78, 43, 11], [0, -440, 1320, -1320, 0]⟩,
   ⟨[10, 1], 196611,
    [924, 660, 330, 110, 22], [0, 70, -138, 138, 0]⟩]

/-- certificate for `n = 11`, partitions of length `3` -/
def B11_3 : List Row :=
  [⟨[4, 4, 3], 131073,
    [0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [2005992660, -3473973570, -1382769330, 0, 5122395390, 851464350, -10436432130, -3959709300, 11550485700, -22341425400]⟩,
   ⟨[5, 3, 3], 65538,
    [0, 0, 0, 4, 0, 0, 0, 0, 0, 0], [-1846787742, 2817382194, 1711743336, 5775242850, -5819785308, -6060715200, 7603260006, 5636178660, 0, -13127184630]⟩,
   ⟨[5, 4, 2], 4295098372,
    [2, 0, 4, 4, 0, 0, 0, 0, 4, 2], [4032098040, -7015309680, -2756439420, 0, 10406175060, 1487587500, -14175034920, -3689217000, 0, 13031266500]⟩,
   ⟨[5, 5, 1], 65539,
    [0, 0, 0, 4, 0, 24, 0, 45, 33, 10], [1691848560, -2404838820, -1536883080, 0, 4842254640, -264182400, -8016830580, 347159400, 0, 1381917600]⟩,
   ⟨[6, 3, 2], 4295098373,
    [2, 11, 15, 4, 45, 24, 25, 53, 47, 12], [-2415757680, 3845292660, 1904036040, 0, -6621876720, -158940000, 10187577540, 394171200, 0, -1392314400]⟩,
   ⟨[6, 4, 1], 4295032838,
    [0, 80, 120, 48, 80, 40, 0, 0, 0, 0], [650534520, -860744190, -805944885, 0, 2303551785, 109743750, -3325957380, -272164500, 0, 961355250]⟩,
   ⟨[7, 2, 2], 4295163910,
    [72, 103, 271, 102, 141, 170, 19, 116, 56, 12], [-1615235760, 2195105220, 1538464680, 0, -4419372240, -166860000, 6179679180, 413812800, 0, -1461693600]⟩,
   ⟨[7, 3, 1], 196611,
    [0, 0, 0, 252, 0, 420, 0, 240, 90, 20], [-72584676, 159338682, 26290458, 0, -239472594, 81396450, 364687998, -47856720, 0, 20003760]⟩,
   ⟨[8, 2, 1], 12885295109,
    [220, 196, 454, 156, 302, 300, 88, 248, 130, 24], [1035038880, -1566355860, -873087840, 0, 2835397620, 81180000, -3965936040, -201326400, 0, 711136800]⟩,
   ⟨[9, 1, 1], 12885229574,
    [780, 528, 768, 132, 240, 120, 0, 0, 0, 0], [-117363190, 247295830, 106429070, 0, -401488810, -10901250, 558389670, 27035100, 0, -95494950]⟩]

/-- certificate for `n = 11`, partitions of length `4` -/
def B11_4 : List Row :=
  [⟨[3, 3, 3, 2], 4295098372,
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2], [25217109120, -9923583360, 5396695680, 1318644480, 15530339840, 659322240, -1318644480, -1962408960, 343271940, -9965677680, 51598270080]⟩,
   ⟨[4, 3, 2, 2], 281483566907400,
    [0, 0, 0, 16, 0, 0, 16, 0, 0, 0, 0], [6449676240, -7105316640, 472327200, 3024927600, 28519823520, -1794843360, 3589686720, -2007235200, -8447719935, 6733284420, -3024927600]⟩,
   ⟨[4, 3, 3, 1], 4295098373,
    [0, 0, 0, 2, 0, 11, 0, 17, 0, 8, 2], [-18241451520, 13806412800, -4849332480, -5478604800, -42404802560, -2739302400, 5478604800, 18518849280, 8684231520, -22356785280, 5478604800]⟩,
   ⟨[4, 4, 2, 1], 4295032838,
    [0, 0, 0, 0, 0, 80, 40, 0, 0, 0, 0], [24528970336, -7463013792, 2495724000, -446582304, 19321876128, 1099631712, 446582304, -3118148064, -4869172842, 5114071032, 446582304]⟩,
   ⟨[5, 2, 2, 2], 281479271809036,
    [0, 52, 16, 20, 12, 96, 40, 0, 0, 0, 4], [-25028270400, 3575467200, 0, 0, -6674205440, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[5, 3, 2, 1], 281483566907401,
    [0, 0, 0, 18, 0, 44, 38, 68, 56, 82, 18], [535067520, -529226880, -50793600, 386031360, 1588978560, 193015680, -386031360, -1982797440, -1373203200, 3948048000, -386031360]⟩,
   ⟨[5, 4, 1, 1], 4295163910,
    [0, 0, 14, 44, 0, 89, 94, 0, 52, 19, 2], [-17109235200, 8065551360, -5475194880, -722050560, -26206361600, -361025280, 722050560, 3708714240, 6103437120, -7384608000, 722050560]⟩,
   ⟨[6, 2, 2, 1], 281492156776458,
    [6, 70, 42, 76, 15, 134, 94, 20, 52, 27, 6], [20022616320, -2860373760, 0, 0, 12394952960, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[6, 3, 1, 1], 17180065795,
    [0, 0, 0, 70, 0, 112, 0, 56, 0, 16, 2], [-1203730560, -1119911040, -144921600, 1101404160, 2843368320, 550702080, -1101404160, -846583680, -182774820, 1041774960, -1101404160]⟩,
   ⟨[7, 2, 1, 1], 281483566972938,
    [24, 168, 144, 264, 0, 304, 200, 0, 0, 0, 0], [-595911200, 715093440, 0, 0, -3098738240, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[8, 1, 1, 1], 12885295109,
    [0, 0, 66, 88, 0, 130, 148, 34, 104, 54, 4], [-1744803840, -2317620480, 2764947840, 153162240, 6050100480, 76581120, -153162240, -786696960, -1294668480, 1566432000, -153162240]⟩]

/-- certificate for `n = 11`, partitions of length `5` -/
def B11_5 : List Row :=
  [⟨[3, 2, 2, 2, 2], 281483566907400,
    [0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [-462360, 0, 292104, 16320, -12240, 29376, 48960, -50184, -95040, 256275]⟩,
   ⟨[3, 3, 2, 2, 1], 281479271809036,
    [0, 0, 0, 12, 16, 0, 0, 0, 0, 0], [-8928, 117504, -488160, 32640, -9792, 0, -156672, 112608, 297216, -786420]⟩,
   ⟨[3, 3, 3, 1, 1], 281483566907401,
    [0, 0, 0, 0, 0, 8, 0, 22, 34, 16], [65280, 0, -39168, 0, 0, 0, 0, 0, 0, 14688]⟩,
   ⟨[4, 2, 2, 2, 1], 18447025557276459032,
    [0, 0, 0, 48, 144, 48, 24, 32, 0, 0], [126480, 0, -75888, 0, 0, 0, 0, 7344, 0, -10098]⟩,
   ⟨[4, 3, 2, 1, 1], 281492156776458,
    [0, 3, 0, 12, 28, 0, 3, 0, 0, 0], [-339264, -235008, 1073088, -26112, 19584, 0, 235008, -225216, -456192, 1279080]⟩,
   ⟨[4, 4, 1, 1, 1], 281483566972938,
    [0, 12, 0, 0, 144, 60, 0, 0, 0, 0], [-9072, 0, -20016, -2176, 1632, 0, -6528, 816, 12672, -28050]⟩,
   ⟨[5, 2, 2, 1, 1], 844442110656521,
    [0, 8, 0, 12, 40, 0, 6, 0, 0, 0], [-6048, 117504, -431136, 13056, -9792, 0, -78336, 83232, 152064, -437580]⟩,
   ⟨[5, 3, 1, 1, 1], 18447307040843431954,
    [6, 50, 10, 30, 196, 60, 0, 0, 0, 0], [39168, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[6, 2, 1, 1, 1], 18447307045138333716,
    [0, 12, 6, 48, 228, 72, 42, 84, 40, 16], [-65280, 0, 39168, 0, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[7, 1, 1, 1, 1], 281479271809037,
    [0, 0, 0, 12, 16, 0, 66, 0, 34, 0], [11520, 0, -6912, 0, 0, 0, 0, 0, 6912, -14688]⟩]

/-- certificate for `n = 11`, partitions of length `6` -/
def B11_6 : List Row :=
  [⟨[2, 2, 2, 2, 2, 1], 19343403409644429795983366,
    [0, 0, 0, 24, 32, 0, 0], [-6120, 0, 0, 2210, -1275, 3060, -6120]⟩,
   ⟨[3, 2, 2, 2, 1, 1], 12089295098641655603920896,
    [0, 6, 10, 0, 0, 0, 0], [-36720, -6120, 4896, 16048, -12036, 43248, -83952]⟩,
   ⟨[3, 3, 2, 1, 1, 1], 1209239414263890827280432,
    [0, 0, 6, 24, 56, 6, 0], [0, 0, 0, 0, 0, 2040, -3960]⟩,
   ⟨[4, 2, 2, 1, 1, 1], 38685810700738421760983040,
    [0, 8, 10, 0, 0, 0, 0], [12240, 6120, -3672, -8976, 6732, -23256, 45144]⟩,
   ⟨[4, 3, 1, 1, 1, 1], 19343477197746723325280258,
    [0, 36, 104, 60, 104, 0, 0], [0, 0, 0, -680, 510, -2040, 3960]⟩,
   ⟨[5, 2, 1, 1, 1, 1], 38685792253994339460710416,
    [4, 40, 80, 48, 64, 0, 0], [3060, 0, 0, 0, 0, 0, 0]⟩,
   ⟨[6, 1, 1, 1, 1, 1], 2417925426205643384029188,
    [0, 0, 0, 24, 32, 132, 68], [0, 0, 0, 0, 0, 0, 180]⟩]

/-- certificate for `n = 11`, partitions of length `7` -/
def B11_7 : List Row :=
  [⟨[2, 2, 2, 2, 1, 1, 1], 316924739352155992287477760000,
    [0, 12, 20, 0, 0], [0, -660, 528, 330, -352]⟩,
   ⟨[3, 2, 2, 1, 1, 1, 1], 5229062352866483581250734915616,
    [0, 16, 20, 0, 0], [0, 660, -396, -660, 664]⟩,
   ⟨[3, 3, 1, 1, 1, 1, 1], 38685792253994330870579218,
    [2, 0, 0, 0, 0], [1320, 0, 0, -1320, 1440]⟩,
   ⟨[4, 2, 1, 1, 1, 1, 1], 396150484051674588838807797827,
    [16, 40, 40, 16, 0], [0, 0, 0, 165, -180]⟩,
   ⟨[5, 1, 1, 1, 1, 1, 1], 1901530303332423859199834849312,
    [0, 40, 48, 144, 132], [0, 0, 0, 0, 20]⟩]

/-- certificate for `n = 11`, partitions of length `8` -/
def B11_8 : List Row :=
  [⟨[2, 2, 2, 1, 1, 1, 1, 1], 83078651217296829472206866180210696,
    [4, 0, 0], [24, 0, 0]⟩,
   ⟨[3, 2, 1, 1, 1, 1, 1, 1], 41541860984800519615221897864675344,
    [0, 12, 0], [0, 8, 0]⟩,
   ⟨[4, 1, 1, 1, 1, 1, 1, 1], 83077066668553248178668787368722432,
    [0, 0, 96], [0, 0, 1]⟩]

/-- certificate for `n = 11`, partitions of length `9` -/
def B11_9 : List Row :=
  [⟨[2, 2, 1, 1, 1, 1, 1, 1, 1], 49001995256907791865721433415105133150352,
    [8, 0], [3, -1]⟩,
   ⟨[3, 1, 1, 1, 1, 1, 1, 1, 1], 32667522638978844819817355685427199606848,
    [8, 24], [0, 1]⟩]

/-- certificate for `n = 11`, partitions of length `10` -/
def B11_10 : List Row :=
  [⟨[2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 3211356993967818944032447119249100249153667080,
    [2], [1]⟩]

/-- certificate for `n = 11`, partitions of length `11` -/
def B11_11 : List Row :=
  [⟨[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 752699747362179229524352620772998539855056046392368,
    [4], [1]⟩]

/-- the table of the graphs `H_λ` for `n = 11` -/
def T11 : List Row := B11_1 ++ B11_2 ++ B11_3 ++ B11_4 ++ B11_5 ++ B11_6 ++ B11_7 ++ B11_8 ++ B11_9 ++ B11_10 ++ B11_11

theorem good11 : Good 11 E11 where
  len := by decide +kernel
  le := by decide +kernel
  wf := by decide +kernel
  nodup := by decide +kernel
  part := by decide +kernel

theorem block11_1 : Block 11 E11 T11 1 [0]
    [17592186044416] B11_1 1 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_2 : Block 11 E11 T11 2 [0, 1]
    [17825792, 268500992, 4294971392, 68719476992, 1099511627792] B11_2 15840 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_3 : Block 11 E11 T11 3 [0, 1, 2]
    [135168, 1056768, 1114368, 2097168, 16781568, 16842768, 268435968, 268439568, 4294967568, 68719476768] B11_3 23100971400 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_4 : Block 11 E11 T11 4 [0, 1, 2, 3]
    [12544, 70144, 73744, 131344, 1049344, 1052944, 1114144, 16777744, 16781344, 268435744, 4294967344] B11_4 105833829120 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_5 : Block 11 E11 T11 5 [0, 1, 2, 3, 4]
    [5120, 8720, 12320, 66320, 69920, 131120, 1049120, 1052720, 16777520, 268435520] B11_5 235008 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_6 : Block 11 E11 T11 6 [0, 1, 2, 3, 4, 5]
    [1296, 4896, 8496, 66096, 69696, 1048896, 16777296] B11_6 12240 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_7 : Block 11 E11 T11 7 [0, 1, 2, 3, 4, 5, 6]
    [1072, 4672, 8272, 65872, 1048672] B11_7 2640 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_8 : Block 11 E11 T11 8 [0, 1, 2, 3, 4, 5, 6, 7]
    [848, 4448, 65648] B11_8 96 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_9 : Block 11 E11 T11 9 [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [624, 4224] B11_9 24 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_10 : Block 11 E11 T11 10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    [400] B11_10 2 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem block11_11 : Block 11 E11 T11 11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    [176] B11_11 4 where
  kn := by decide +kernel
  hws := by decide +kernel
  hcs := by decide +kernel
  list := by decide +kernel
  tab := by decide +kernel
  sym := by decide +kernel
  cnt := by decide +kernel
  dlen := by decide +kernel
  inv := by decide +kernel
  del := by decide +kernel

theorem span11 : Submodule.span ℚ (Set.range fun lam : Nat.Partition 11 =>
    hcsf (gr 11 E11) (fam T11 lam)) = Lam 11 := by
  refine span_of_cert good11 ?_ (by norm_num)
  intro k h1 h2
  interval_cases k
  · exact ⟨_, _, _, _, block11_1⟩
  · exact ⟨_, _, _, _, block11_2⟩
  · exact ⟨_, _, _, _, block11_3⟩
  · exact ⟨_, _, _, _, block11_4⟩
  · exact ⟨_, _, _, _, block11_5⟩
  · exact ⟨_, _, _, _, block11_6⟩
  · exact ⟨_, _, _, _, block11_7⟩
  · exact ⟨_, _, _, _, block11_8⟩
  · exact ⟨_, _, _, _, block11_9⟩
  · exact ⟨_, _, _, _, block11_10⟩
  · exact ⟨_, _, _, _, block11_11⟩

/-- The answer to Question 4.3.6 is yes. In the families used here `H_λ` has `ℓ(λ)` vertices. -/
theorem solution : Statement := by
  intro n h1 h2
  interval_cases n
  · exact ⟨gr 8 E8, fun lam => lam.parts.card, fam T8, span8⟩
  · exact ⟨gr 9 E9, fun lam => lam.parts.card, fam T9, span9⟩
  · exact ⟨gr 10 E10, fun lam => lam.parts.card, fam T10, span10⟩
  · exact ⟨gr 11 E11, fun lam => lam.parts.card, fam T11, span11⟩

end Swarm
