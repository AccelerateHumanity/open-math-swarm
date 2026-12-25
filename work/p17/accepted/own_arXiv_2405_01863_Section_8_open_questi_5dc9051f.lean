import Mathlib

namespace Swarm

/-- A walk (given by its list of vertices) is *alternating* for the 2-colouring of the edges of a
complete graph whose red edges are the edges of `R` and whose blue edges are the edges of the
complement `Rᶜ`: any two consecutive edges have different colours. -/
def IsAlternating {V : Type} (R : SimpleGraph V) (l : List V) : Prop :=
  ∀ (i : ℕ) (h : i + 2 < l.length),
    (R.Adj (l[i]'(by omega)) (l[i + 1]'(by omega)) ↔ ¬ R.Adj (l[i + 1]'(by omega)) (l[i + 2]'h))

/-- Gregor, Hoang, Merino, Micka, "Generating all invertible matrices by row operations",
arXiv:2405.01863, Section 8, open question (7).  For every 2-colouring of the edges of the complete
graph on `2n+1` vertices (red = edges of `R`, blue = edges of `Rᶜ`) such that every vertex is
incident with exactly `n` red and exactly `n` blue edges, any two distinct vertices are the ends of
an alternating Hamilton path (a Hamilton path of the complete graph `⊤`). -/
def Statement : Prop :=
  ∀ (n : ℕ) (R : SimpleGraph (Fin (2 * n + 1))),
    (∀ v, (R.neighborSet v).ncard = n ∧ (Rᶜ.neighborSet v).ncard = n) →
    ∀ x y : Fin (2 * n + 1), x ≠ y →
      ∃ p : (⊤ : SimpleGraph (Fin (2 * n + 1))).Walk x y,
        p.IsHamiltonian ∧ IsAlternating R p.support

/-! ### Alternating paths as an inductive predicate

`AP col c u v d S`: there is an alternating path from `u` to `v` with vertex multiset `S`, that can
be entered at `u` by an edge of colour `c` and left at `v` by an edge of colour `d`. -/

/-- Alternating path from `u` to `v` on the multiset `S`, entered with colour `c`, left with `d`. -/
inductive AP {V : Type} (col : V → V → Bool) : Bool → V → V → Bool → Multiset V → Prop
  | single (c : Bool) (u : V) : AP col c u u (!c) {u}
  | cons (c : Bool) (u w v : V) (d : Bool) (S : Multiset V) :
      col u w = !c → AP col (!c) w v d S → AP col c u v d ({u} + S)

section basics
variable {V : Type} {col : V → V → Bool}

lemma AP.single' {c d : Bool} (u : V) (h : d = !c) : AP col c u u d {u} := by
  subst h; exact AP.single c u

lemma AP.app {c d e : Bool} {u v w z : V} {S T : Multiset V} (h : AP col c u v d S)
    (hc : col v w = d) (h2 : AP col d w z e T) : AP col c u z e (S + T) := by
  induction h with
  | single c u => exact AP.cons _ _ _ _ _ _ hc h2
  | cons c u w' v d S h1 _ ih =>
    rw [add_assoc]; exact AP.cons _ _ _ _ _ _ h1 (ih hc h2)

lemma AP.rev (symm : ∀ u v, col u v = col v u) {c d : Bool} {u v : V} {S : Multiset V}
    (h : AP col c u v d S) : AP col d v u c S := by
  induction h with
  | single c u => exact AP.single' u (by simp)
  | cons c u w v d S h1 _ ih =>
    rw [add_comm]
    exact ih.app (by rw [symm, h1]) (AP.single' u (by simp))

lemma AP.flip {c d : Bool} {u v : V} {S : Multiset V}
    (h : AP col c u v d S) : AP (fun a b => !col a b) (!c) u v (!d) S := by
  induction h with
  | single c u => exact AP.single' u (by simp)
  | cons c u w v d S h1 _ ih => exact AP.cons _ _ _ _ _ _ (by simp [h1]) ih

lemma AP.unflip {c d : Bool} {u v : V} {S : Multiset V}
    (h : AP (fun a b => !col a b) c u v d S) : AP col (!c) u v (!d) S := by
  have := h.flip
  simpa using this

lemma AP.congr {c d : Bool} {u v : V} {S T : Multiset V}
    (h : AP col c u v d S) (e : S = T) : AP col c u v d T := e ▸ h

/-- parity of an integer: `true` for even. -/
def par (i : ℤ) : Bool := decide (i % 2 = 0)

lemma par_t {i : ℤ} : par i = true ↔ i % 2 = 0 := by simp [par]
lemma par_f {i : ℤ} : par i = false ↔ i % 2 = 1 := by simp [par]
lemma par_succ (i : ℤ) : par (i + 1) = !par i := by
  rcases h : par i with _ | _
  · rw [par_f] at h; simp only [Bool.not_false, par_t]; omega
  · rw [par_t] at h; simp only [Bool.not_true, par_f]; omega
lemma par_eq {i j : ℤ} : par i = par j ↔ i % 2 = j % 2 := by
  rcases h : par i with _ | _ <;> rcases h' : par j with _ | _ <;>
    simp only [par_f, par_t] at h h' <;> simp <;> omega
lemma par_ne {i j : ℤ} : par i = !par j ↔ i % 2 ≠ j % 2 := by
  rw [← par_succ, par_eq]; omega

/-- the multiset `f a, f (a+1), ..., f (a+k-1)`. -/
def seg (f : ℤ → V) (a : ℤ) : ℕ → Multiset V
  | 0 => 0
  | k + 1 => seg f a k + {f (a + k)}

lemma seg_add (f : ℤ → V) (a : ℤ) (k l : ℕ) : seg f a (k + l) = seg f a k + seg f (a + k) l := by
  induction l with
  | zero => simp [seg]
  | succ l ih => rw [← add_assoc, seg, ih, seg, add_assoc]; push_cast; rw [add_assoc a]

lemma seg_one (f : ℤ → V) (a : ℤ) : seg f a 1 = {f a} := by simp [seg]

lemma seg_split (f : ℤ → V) (a b : ℤ) (k l n : ℕ) (h1 : n = k + l) (h2 : b = a + k) :
    seg f a n = seg f a k + seg f b l := by subst h1 h2; exact seg_add f a k l

lemma seg_congr {f g : ℤ → V} {a b : ℤ} {k : ℕ} (h : ∀ t : ℤ, 0 ≤ t → t < k → f (a + t) = g (b + t)) :
    seg f a k = seg g b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seg, seg, ih (fun t h0 h1 => h t h0 (by push_cast; omega)), h k (by omega) (by push_cast; omega)]

lemma seg_refl (f : ℤ → V) (c a : ℤ) (k : ℕ) :
    seg (fun i => f (c - i)) a k = seg f (c - a - k + 1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seg, ih, seg_split f (c - a - (k + 1 : ℕ) + 1) (c - a - k + 1) 1 k (k + 1) (by omega)
      (by push_cast; ring), seg_one, add_comm]
    congr 3; push_cast; ring

lemma seg_shift (f : ℤ → V) (c a : ℤ) (k : ℕ) :
    seg (fun i => f (i + c)) a k = seg f (a + c) k :=
  seg_congr (fun t _ _ => by congr 1; ring)

lemma AP_seg {f : ℤ → V} {a : ℤ} {k : ℕ}
    (h : ∀ t : ℤ, a ≤ t → t < a + k → col (f t) (f (t + 1)) = par t) :
    AP col (!par a) (f a) (f (a + k)) (par (a + k)) (seg f a (k + 1)) := by
  induction k with
  | zero => simpa [seg] using AP.single' (col := col) (c := !par a) (f a) (by simp)
  | succ k ih =>
    have h1 := ih (fun t h0 h1 => h t h0 (by push_cast; omega))
    rw [seg]
    refine h1.app ?_ (AP.single' _ ?_)
    · have := h (a + k) (by omega) (by push_cast; omega)
      rw [← this]; push_cast; rw [add_assoc]
    · push_cast; rw [← add_assoc, par_succ]

/-- convenient form: path along `f` from index `a` to index `b`. -/
lemma AP_seg' {f : ℤ → V} {a b : ℤ} {k : ℕ} {c d : Bool}
    (h : ∀ t : ℤ, a ≤ t → t < b → col (f t) (f (t + 1)) = par t) (hk : b + 1 = a + k) (hab : a ≤ b)
    (hc : c = !par a) (hd : d = par b) :
    AP col c (f a) (f b) d (seg f a k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hb : b = a + j := by push_cast at hk; omega
  subst hc hd hb
  exact AP_seg h

lemma AP_fun {c d : Bool} {u v : V} {S : Multiset V} (h : AP col c u v d S) :
    ∃ (k : ℕ) (g : ℤ → V), g 0 = u ∧ g k = v ∧ S = seg g 0 (k + 1) ∧
      (∀ t : ℤ, 0 ≤ t → t < k → col (g t) (g (t + 1)) = xor c (par t)) ∧ d = xor c (par k) := by
  induction h with
  | single c u =>
    exact ⟨0, fun _ => u, rfl, rfl, by simp [seg], fun t h1 h2 => by simp at h2; omega, by simp [par]⟩
  | cons c u w v d S h1 _ ih =>
    obtain ⟨k, g, g0, gk, hS, hc, hd⟩ := ih
    refine ⟨k + 1, fun i => if i ≤ 0 then u else g (i - 1), by simp, ?_, ?_, ?_, ?_⟩
    · have : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
      simp only [this, ite_false]; rw [← gk]; congr 1; push_cast; ring
    · rw [seg_split _ 0 1 1 (k + 1) (k + 1 + 1) (by omega) (by norm_num), seg_one, hS]
      simp only [le_refl, ite_true]
      congr 1
      refine seg_congr (fun t h0 _ => ?_)
      have : ¬ (1 + t ≤ 0) := by omega
      simp only [this, ite_false]; congr 1; ring
    · intro t h0 h2
      have e2 : ¬ (t + 1 ≤ 0) := by omega
      simp only [e2, ite_false]
      rcases eq_or_lt_of_le h0 with rfl | h3
      · simp [g0, h1, par]
      · have e1 : ¬ (t ≤ 0) := by omega
        simp only [e1, ite_false]
        have := hc (t - 1) (by omega) (by push_cast at h2; omega)
        rw [show t - 1 + 1 = t by ring] at this
        rw [show t + 1 - 1 = t by ring, this]
        have e := par_succ (t - 1)
        rw [show t - 1 + 1 = t by ring] at e
        rw [e]; cases c <;> cases par (t-1) <;> rfl
    · rw [hd]; push_cast; rw [par_succ]; cases c <;> cases par k <;> rfl

/-! ### Alternating cycles -/

/-- `f` runs (periodically) through an alternating cycle with `2m` vertices; the edge from
`f i` to `f (i+1)` is red (`true`) for even `i`. -/
structure Cyc (col : V → V → Bool) (f : ℤ → V) (m : ℕ) : Prop where
  per : ∀ i, f (i + 2 * m) = f i
  col : ∀ i, col (f i) (f (i + 1)) = par i
  pos : 1 ≤ m

lemma Cyc.colp {f : ℤ → V} {m : ℕ} (h : Cyc col f m) (i : ℤ) :
    col (f (i - 1)) (f i) = !par i := by
  have := h.col (i - 1)
  rw [show i - 1 + 1 = i by ring] at this
  rw [this]
  have e := par_succ (i - 1)
  rw [show i - 1 + 1 = i by ring] at e
  rw [e]; simp

lemma Cyc.two (symm : ∀ u v, col u v = col v u) {f : ℤ → V} {m : ℕ}
    (h : Cyc col f m) : 2 ≤ m := by
  by_contra hm
  have hm1 : m = 1 := by have := h.pos; omega
  subst hm1
  have a := h.col 0
  have b := h.col 1
  have c := h.per 0
  norm_num at a b c
  rw [c, symm, a] at b
  simp [par] at b

lemma Cyc.refl (symm : ∀ u v, col u v = col v u) {f : ℤ → V} {m : ℕ} (h : Cyc col f m) :
    Cyc col (fun i => f (1 - i)) m where
  per i := by
    have := h.per (1 - (i + 2 * m)); rw [← this]; congr 1; ring
  col i := by
    have := h.col (-i)
    rw [symm, show 1 - (i + 1) = -i by ring, show 1 - i = -i + 1 by ring, this, par_eq]; omega
  pos := h.pos

lemma Cyc.mirror {f : ℤ → V} {m : ℕ} (h : Cyc col f m) :
    Cyc (fun a b => !col a b) (fun i => f (i + 1)) m where
  per i := by
    have := h.per (i + 1); rw [← this]; congr 1; ring
  col i := by
    have := h.col (i + 1)
    rw [this, par_succ]; simp
  pos := h.pos

lemma Cyc.shift {f : ℤ → V} {m : ℕ} (h : Cyc col f m) (a : ℤ) : 
    seg f a (2 * m) = seg f 0 (2 * m) := by
  have key : ∀ a, seg f (a + 1) (2 * m) = seg f a (2 * m) := by
    intro a
    have h1 : seg f a (2 * m + 1) = seg f a (2 * m) + {f a} := by
      rw [seg]; congr 2; rw [← h.per a]; push_cast; rfl
    have h2 := seg_split f a (a + 1) 1 (2 * m) (2 * m + 1) (by omega) (by norm_num)
    rw [h1, seg_one, add_comm] at h2
    exact (add_left_cancel h2).symm
  induction a using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [key, ih]
  | pred i ih => rw [← ih, ← key]; congr 1; ring

lemma Cyc.refl_seg {f : ℤ → V} {m : ℕ} (h : Cyc col f m) (a : ℤ) :
    seg (fun i => f (1 - i)) a (2 * m) = seg f 0 (2 * m) := by
  rw [seg_refl, h.shift]

lemma Cyc.pern {f : ℤ → V} {m : ℕ} (h : Cyc col f m) (i : ℤ) (n : ℕ) : f (i + 2 * m * n) = f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [← ih, ← h.per (i + 2 * m * n)]; congr 1; push_cast; ring

/-- arc of a cycle -/
lemma Cyc.arc {f : ℤ → V} {m : ℕ} (h : Cyc col f m) {a b : ℤ} {k : ℕ} {c d : Bool}
    (hk : b + 1 = a + k) (hab : a ≤ b)
    (hc : c = !par a) (hd : d = par b) :
    AP col c (f a) (f b) d (seg f a k) := AP_seg' (fun t _ _ => h.col t) hk hab hc hd

/-- (P2) a chord joining two vertices of the same class. -/
lemma Cyc.chord (symm : ∀ u v, col u v = col v u) {f : ℤ → V} {m : ℕ} (h : Cyc col f m) {i j : ℤ}
    (hij : i < j) (hj : j < i + 2 * m) (hp : par i = par j) (hc : col (f i) (f j) = par i) :
    AP col (par i) (f (i + 1)) (f (j + 1)) (par i) (seg f 0 (2 * m)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, i + 2 * m = j + l := ⟨(i + 2 * m - j).toNat, by omega⟩
  have h1 := h.arc (a := i + 1) (b := j) (k := k) (c := par i) (d := par i)
    (by omega) (by omega) (by rw [par_succ]; simp) hp
  have h2 := h.arc (a := j + 1) (b := i + 2 * m) (k := l) (c := par i) (d := par i)
    (by omega) (by omega) (by rw [par_succ, hp]; simp) (by rw [par_eq]; omega)
  have h3 := h1.app (w := f (i + 2 * m)) (by rw [h.per, symm, hc]) (h2.rev symm)
  refine h3.congr ?_
  rw [← h.shift (i + 1)]
  exact (seg_split f _ _ _ _ _ (by omega) (by omega)).symm

lemma Cyc.chord' (symm : ∀ u v, col u v = col v u) {f : ℤ → V} {m : ℕ} (h : Cyc col f m) {i j : ℤ}
    (hij : i < j) (hj : j < i + 2 * m) (hp : par i = par j) (hc : col (f i) (f j) = !par i) :
    AP col (!par i) (f (i - 1)) (f (j - 1)) (!par i) (seg f 0 (2 * m)) := by
  have e : par (1 - j) = !par i := by rw [par_ne]; rw [par_eq] at hp; omega
  have := (h.refl symm).chord symm (i := 1 - j) (j := 1 - i) (by omega) (by omega)
    (by rw [par_eq] at *; omega) (by
      simp only [sub_sub_cancel]; rw [symm, hc, e])
  rw [e, h.refl_seg, show 1 - (1 - j + 1) = j - 1 by ring, show 1 - (1 - i + 1) = i - 1 by ring] at this
  exact this.rev symm

end basics
section surgeries
variable {V : Type} {col : V → V → Bool}

lemma Cyc.perz {f : ℤ → V} {m : ℕ} (h : Cyc col f m) (i n : ℤ) : f (i + 2 * m * n) = f i := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h.pern i k
  · rw [← h.pern (i + 2 * m * (-(k : ℤ))) k]; congr 1; ring

lemma Cyc.norm {f : ℤ → V} {m : ℕ} (h : Cyc col f m) (i j : ℤ) :
    ∃ j', i ≤ j' ∧ j' < i + 2 * m ∧ par j' = par j ∧ ∀ e, f (j' + e) = f (j + e) := by
  have hm := h.pos
  have h1 := Int.emod_nonneg (j - i) (b := 2 * (m : ℤ)) (by omega)
  have h2 := Int.emod_lt_of_pos (j - i) (b := 2 * (m : ℤ)) (by omega)
  have h3 := Int.emod_add_mul_ediv (j - i) (2 * (m : ℤ))
  set q := (j - i) / (2 * (m : ℤ))
  set s := (j - i) % (2 * (m : ℤ))
  have h4 : j = i + s + 2 * m * q := by linarith
  refine ⟨i + s, by omega, by omega, ?_, ?_⟩
  · rw [par_eq, h4, mul_assoc]; omega
  · intro e
    rw [← h.perz (i + s + e) q]; congr 1; rw [h4]; ring

/-! Two cycles -/

/-- the two cycles with vertex multisets `S` and `T` can not be merged into one -/
def NoMerge (col : V → V → Bool) (S : Multiset V) : Prop :=
  ∀ u v c, AP col c u v c S → col v u = c → False

lemma two_step (symm : ∀ u v, col u v = col v u) {f g : ℤ → V} {a b : ℕ} (hC : Cyc col f a)
    (hD : Cyc col g b) (hM : NoMerge col (seg f 0 (2 * a) + seg g 0 (2 * b))) {i j : ℤ}
    (hp : par i = !par j) (h : col (f i) (g j) = par i) :
    col (f (i + 1)) (g (j - 1)) = par (i + 1) := by
  by_contra hne
  have ha := hC.pos
  have hb := hD.pos
  rw [par_succ] at hne
  have hne' : col (f (i + 1)) (g (j - 1)) = par i := by
    revert hne; cases col (f (i + 1)) (g (j - 1)) <;> cases par i <;> simp
  have hp' := hp
  rw [par_ne] at hp'
  have h1 := hC.arc (a := i + 1) (b := i + 2 * a) (k := 2 * a) (c := par i) (d := par i)
    (by push_cast; ring) (by omega) (by rw [par_succ]; simp) (by rw [par_eq]; omega)
  have h2 := hD.arc (a := j) (b := j - 1 + 2 * b) (k := 2 * b) (c := par i) (d := par i)
    (by push_cast; ring) (by omega) hp (by rw [par_eq]; omega)
  have h3 := h1.app (by rw [hC.per, h]) h2
  rw [hC.shift, hD.shift] at h3
  exact hM _ _ _ h3 (by rw [hD.per, symm, hne'])

lemma two_blocks (symm : ∀ u v, col u v = col v u) {f g : ℤ → V} {a b : ℕ} (hC : Cyc col f a)
    (hD : Cyc col g b) {t : ℤ} (ht : par t = false)
    (h1 : ∀ i, par i = true → col (f i) (g (t - i)) = true)
    (h2 : ∀ i, par i = true → col (f (i + 1)) (g (t - i + 1)) = true) (n : ℕ) :
    AP col false (f 0) (f (2 * n + 1)) false
      (seg f 0 (2 * (n + 1)) + seg g (t - 2 * n) (2 * (n + 1))) := by
  have block : ∀ i, par i = true →
      AP col false (f i) (f (i + 1)) false (seg f i 2 + seg g (t - i) 2) := by
    intro i hi
    have hti : par (t - i) = false := by rw [par_f] at *; rw [par_t] at hi; omega
    have a1 : AP col false (f i) (f i) true {f i} := AP.single' _ rfl
    have a2 := hD.arc (a := t - i) (b := t - i + 1) (k := 2) (c := true) (d := true)
      (by push_cast; ring) (by omega) (by rw [hti]; rfl) (by rw [par_succ, hti]; rfl)
    have a3 : AP col true (f (i + 1)) (f (i + 1)) false {f (i + 1)} := AP.single' _ rfl
    refine ((a1.app (h1 i hi) a2).app (by rw [symm, h2 i hi]) a3).congr ?_
    rw [show seg f i 2 = {f i} + {f (i + 1)} by simp [seg]]
    abel
  induction n with
  | zero =>
    have := block 0 (by simp [par])
    simpa using this
  | succ n ih =>
    have hb := block (2 * n + 2) (by rw [par_t]; omega)
    have h3 := ih.app (w := f (2 * n + 2)) (by
      have := hC.col (2 * n + 1)
      rw [show (2 * n + 1 + 1 : ℤ) = 2 * n + 2 by ring] at this
      rw [this, par_f]; omega) hb
    rw [show (2 * (n + 1 : ℕ) + 1 : ℤ) = 2 * n + 2 + 1 by push_cast; ring]
    refine h3.congr ?_
    rw [seg_split f 0 (2 * n + 2) (2 * (n + 1)) 2 (2 * (n + 1 + 1)) (by ring) (by push_cast; ring),
      seg_split g (t - 2 * (n + 1 : ℕ)) (t - 2 * n) 2 (2 * (n + 1)) (2 * (n + 1 + 1)) (by ring)
        (by push_cast; ring), show t - (2 * (n : ℤ) + 2) = t - 2 * (n + 1 : ℕ) by push_cast; ring]
    abel

lemma two_half_le (symm : ∀ u v, col u v = col v u) {f g : ℤ → V} {a b : ℕ} (hC : Cyc col f a)
    (hD : Cyc col g b) (hab : b ≤ a) (hM : NoMerge col (seg f 0 (2 * a) + seg g 0 (2 * b))) :
    (∀ i j, par i = !par j → col (f i) (g j) = par i) ∨
    (∀ i j, par i = !par j → col (f i) (g j) = !par i) := by
  have hb := hD.pos
  -- forward steps
  have fwd : ∀ (n : ℕ) (i j : ℤ), par i = !par j → col (f i) (g j) = par i →
      col (f (i + n)) (g (j - n)) = par (i + n) := by
    intro n
    induction n with
    | zero => intro i j _ h; simpa using h
    | succ n ih =>
      intro i j hp h
      have := two_step symm hC hD hM (i := i + n) (j := j - n)
        (by rw [par_ne] at *; omega) (ih i j hp h)
      push_cast
      rw [← add_assoc, show j - ((n : ℤ) + 1) = j - n - 1 by ring]; exact this
  have bwd1 : ∀ (i j : ℤ), par i = !par j → col (f (i + 1)) (g (j - 1)) = par (i + 1) →
      col (f i) (g j) = par i := by
    intro i j hp h
    have hpos : 1 ≤ 2 * a * b := by have := hC.pos; have := Nat.mul_pos hC.pos hb; nlinarith
    have := fwd (2 * a * b - 1) (i + 1) (j - 1) (by rw [par_ne] at *; omega) h
    have e1 : i + 1 + ((2 * a * b - 1 : ℕ) : ℤ) = i + 2 * a * (b : ℤ) := by
      rw [Nat.cast_sub hpos]; push_cast; ring
    have e2 : j - 1 - ((2 * a * b - 1 : ℕ) : ℤ) = j + 2 * b * (-(a : ℤ)) := by
      rw [Nat.cast_sub hpos]; push_cast; ring
    rw [e1, e2, hC.perz, hD.perz] at this
    rw [this, par_eq, mul_assoc]; omega
  have bwd : ∀ (n : ℕ) (i j : ℤ), par i = !par j → col (f (i + n)) (g (j - n)) = par (i + n) →
      col (f i) (g j) = par i := by
    intro n
    induction n with
    | zero => intro i j _ h; simpa using h
    | succ n ih =>
      intro i j hp h
      refine ih i j hp (bwd1 _ _ (by rw [par_ne] at *; omega) ?_)
      push_cast at h
      rw [← add_assoc, show j - ((n : ℤ) + 1) = j - n - 1 by ring] at h; exact h
  -- depends on the sum only
  have key : ∀ i j i' j', par i = !par j → i + j = i' + j' → col (f i) (g j) = par i →
      col (f i') (g j') = par i' := by
    intro i j i' j' hp hs h
    rcases le_total i i' with hi | hi
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, i' = i + n := ⟨(i' - i).toNat, by omega⟩
      have := fwd n i j hp h
      rwa [← hn, show j - n = j' by omega] at this
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = i' + n := ⟨(i - i').toNat, by omega⟩
      refine bwd n i' j' (by rw [par_ne] at *; omega) ?_
      rwa [← hn, show j' - n = j by omega]
  -- step by two
  have step : ∀ t, par t = false → col (f 0) (g t) = true → col (f 0) (g (t + 2)) = true := by
    intro t ht h
    by_contra hne
    have hne' : col (f 0) (g (t + 2)) = false := by simpa using hne
    have h1 : ∀ i, par i = true → col (f i) (g (t - i)) = true := by
      intro i hi
      have := key 0 t i (t - i) (by rw [ht]; simp [par]) (by ring) (by rw [h]; simp [par])
      rw [this, hi]
    have h2 : ∀ i, par i = true → col (f (i + 1)) (g (t - i + 1)) = true := by
      intro i hi
      by_contra hc
      have hc' : col (f (i + 1)) (g (t - i + 1)) = par (i + 1) := by rw [par_succ, hi]; simpa using hc
      have := key (i + 1) (t - i + 1) 0 (t + 2)
        (by rw [par_ne]; rw [par_f] at ht; rw [par_t] at hi; omega) (by ring) hc'
      rw [hne'] at this; simp [par] at this
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    have h3 := two_blocks symm hC hD ht h1 h2 n
    rw [hD.shift] at h3
    rcases eq_or_lt_of_le hab with he | hlt
    · rw [he] at h3
      refine hM _ _ _ (h3.congr (by rw [he])) ?_
      have := hC.col (2 * n + 1)
      rw [show (2 * n + 1 + 1 : ℤ) = 0 + 2 * (a : ℤ) by rw [← he]; push_cast; ring, hC.per] at this
      rw [this, par_f]; omega
    · obtain ⟨l, rfl⟩ : ∃ l, a = n + 1 + (l + 1) := ⟨a - (n + 1) - 1, by omega⟩
      have h4 := hC.arc (a := 2 * n + 1 + 1) (b := -1 + 2 * (n + 1 + (l + 1) : ℕ)) (k := 2 * (l + 1))
        (c := false) (d := false) (by push_cast; ring) (by push_cast; omega)
        (by symm; rw [Bool.not_eq_false', par_t]; omega) (by symm; rw [par_f]; push_cast; omega)
      have h5 := h3.app (by rw [hC.col, par_f]; omega) h4
      refine hM _ _ _ (h5.congr ?_) ?_
      · rw [seg_split f 0 (2 * n + 1 + 1) (2 * (n + 1)) (2 * (l + 1)) (2 * (n + 1 + (l + 1)))
          (by ring) (by push_cast; ring)]
        abel
      · rw [hC.per]
        have := hC.col (-1)
        norm_num at this
        rw [this, par_f]; omega
  have stepn : ∀ (n : ℕ) t, par t = false → col (f 0) (g t) = true →
      col (f 0) (g (t + 2 * n)) = true := by
    intro n
    induction n with
    | zero => intro t _ h; simpa using h
    | succ n ih =>
      intro t ht h
      have := step (t + 2 * n) (by rw [par_f] at *; omega) (ih t ht h)
      rw [← this]; congr 2; push_cast; ring
  by_cases hex : ∃ t, par t = false ∧ col (f 0) (g t) = true
  · left
    obtain ⟨t, ht, h⟩ := hex
    intro i j hp
    obtain ⟨j', hj1, -, hj3, hj4⟩ := hD.norm t (i + j)
    refine key 0 (i + j) i j (by rw [par_ne] at *; omega) (by ring) ?_
    have : ∃ n : ℕ, j' = t + 2 * n := by
      refine ⟨((j' - t) / 2).toNat, ?_⟩
      rw [par_f] at ht; rw [par_eq] at hj3; rw [par_ne] at hp; omega
    obtain ⟨n, hn⟩ := this
    have h6 := hj4 0
    simp only [add_zero] at h6
    rw [← h6, hn, stepn n t ht h]; simp [par]
  · right
    intro i j hp
    by_contra hc
    refine hex ⟨i + j, by rw [par_f]; rw [par_ne] at hp; omega, ?_⟩
    have hc' : col (f i) (g j) = par i := by
      revert hc; cases col (f i) (g j) <;> cases par i <;> simp
    have := key i j 0 (i + j) hp (by ring) hc'
    rw [this]; simp [par]

lemma two_half (symm : ∀ u v, col u v = col v u) {f g : ℤ → V} {a b : ℕ} (hC : Cyc col f a)
    (hD : Cyc col g b) (hM : NoMerge col (seg f 0 (2 * a) + seg g 0 (2 * b))) :
    (∀ i j, par i = !par j → col (f i) (g j) = par i) ∨
    (∀ i j, par i = !par j → col (f i) (g j) = !par i) := by
  rcases le_total b a with h | h
  · exact two_half_le symm hC hD h hM
  · rw [add_comm] at hM
    rcases two_half_le symm hD hC h hM with h | h
    · right; intro i j hp
      rw [symm, h j i (by rw [hp]; simp), hp]; simp
    · left; intro i j hp
      rw [symm, h j i (by rw [hp]; simp), hp]

/-- `C` (given by `f`) dominates `D` (given by `g`). -/
def Dom (col : V → V → Bool) (κ : Bool) (f g : ℤ → V) : Prop :=
  ∀ i j, col (f i) (g j) = xor κ (par i)

/-- Lemma 2: one of two cycles dominates the other. -/
lemma two_dom (symm : ∀ u v, col u v = col v u) {f g : ℤ → V} {a b : ℕ} (hC : Cyc col f a)
    (hD : Cyc col g b) (hM : NoMerge col (seg f 0 (2 * a) + seg g 0 (2 * b))) :
    ∃ κ, Dom col κ f g ∨ Dom col κ g f := by
  have h1 := two_half symm hC hD hM
  have h2 := two_half symm hC (hD.refl symm) (by rw [hD.refl_seg]; exact hM)
  have h2' : (∀ i j, par i = par j → col (f i) (g j) = par i) ∨
      (∀ i j, par i = par j → col (f i) (g j) = !par i) := by
    refine h2.imp ?_ ?_ <;>
    · intro h i j hp
      have := h i (1 - j) (by rw [par_ne]; rw [par_eq] at hp; omega)
      simpa using this
  have dich : ∀ i j, par i = par j ∨ par i = !par j := by
    intro i j; cases par i <;> cases par j <;> simp
  rcases h1 with h1 | h1 <;> rcases h2' with h2 | h2
  · refine ⟨false, Or.inl fun i j => ?_⟩
    rcases dich i j with h | h
    · simp [h2 i j h]
    · simp [h1 i j h]
  · refine ⟨true, Or.inr fun j i => ?_⟩
    rw [symm]
    rcases dich i j with h | h
    · simp [h2 i j h, h]
    · simp [h1 i j h, h]
  · refine ⟨false, Or.inr fun j i => ?_⟩
    rw [symm]
    rcases dich i j with h | h
    · simp [h2 i j h, h]
    · simp [h1 i j h, h]
  · refine ⟨true, Or.inl fun i j => ?_⟩
    rcases dich i j with h | h
    · simp [h2 i j h]
    · simp [h1 i j h]

/-- Lemma 3: the classes of a dominating cycle are monochromatic cliques. -/
lemma dom_clique (symm : ∀ u v, col u v = col v u) {f g : ℤ → V} {a b : ℕ} (hC : Cyc col f a)
    (hD : Cyc col g b) (hM : NoMerge col (seg f 0 (2 * a) + seg g 0 (2 * b))) {κ : Bool}
    (hd : Dom col κ f g) {i j : ℤ} (hij : i < j) (hj : j < i + 2 * a) (hp : par i = par j) :
    col (f i) (f j) = xor κ (par i) := by
  by_contra hne
  have hb := hD.pos
  have fin : ∀ u v c, AP col c u v c (seg f 0 (2 * a)) → (∀ j, col u (g j) = c) →
      (∀ j, col v (g j) = c) → False := by
    intro u v c h hu hv
    obtain ⟨s, hs⟩ : ∃ s, par s = !c := by
      cases c
      · exact ⟨0, by simp [par]⟩
      · exact ⟨1, by simp [par]⟩
    have h2 := hD.arc (a := s) (b := s - 1 + 2 * b) (k := 2 * b) (c := c) (d := c)
      (by push_cast; ring) (by omega) (by rw [hs]; simp) (by
        have : par (s - 1 + 2 * b) = !par s := by rw [par_ne]; omega
        rw [this, hs]; simp)
    have h3 := h.app (hv s) h2
    rw [hD.shift] at h3
    exact hM _ _ _ h3 (by rw [symm, hu])
  cases κ
  · have hc : col (f i) (f j) = !par i := by
      revert hne; cases col (f i) (f j) <;> cases par i <;> simp
    refine fin _ _ _ (hC.chord' symm hij hj hp hc) (fun s => ?_) (fun s => ?_)
    · rw [hd, Bool.false_xor, par_ne]; omega
    · rw [hd, Bool.false_xor, par_ne]; rw [par_eq] at hp; omega
  · have hc : col (f i) (f j) = par i := by
      revert hne; cases col (f i) (f j) <;> cases par i <;> simp
    refine fin _ _ _ (hC.chord symm hij hj hp hc) (fun s => ?_) (fun s => ?_)
    · rw [hd, par_succ]; simp
    · rw [hd, par_succ, hp]; simp

end surgeries
section path
variable {V : Type} {col : V → V → Bool}

/-- `p 0, ..., p (2r)` is an alternating path from `x` to `y` that starts with a red edge. -/
structure Pth (col : V → V → Bool) (p : ℤ → V) (r : ℕ) (x y : V) : Prop where
  zero : p 0 = x
  last : p (2 * r) = y
  col : ∀ i : ℤ, 0 ≤ i → i < 2 * r → col (p i) (p (i + 1)) = par i

/-- no alternating path from `x` to `y` on the multiset `S` -/
def NoPath (col : V → V → Bool) (x y : V) (S : Multiset V) : Prop :=
  ∀ c d, ¬ AP col c x y d S

lemma Pth.sub {p : ℤ → V} {r : ℕ} {x y : V} (h : Pth col p r x y) {a b : ℤ} {k : ℕ} {c d : Bool}
    (ha : 0 ≤ a) (hb : b ≤ 2 * r) (hk : b + 1 = a + k) (hab : a ≤ b)
    (hc : c = !par a) (hd : d = par b) :
    AP col c (p a) (p b) d (seg p a k) :=
  AP_seg' (fun t h1 h2 => h.col t (by omega) (by omega)) hk hab hc hd

/-- insertion of one piece in an edge of the path -/
lemma Pth.ins {p : ℤ → V} {r : ℕ} {x y : V} (h : Pth col p r x y) {t : ℤ} (h0 : 0 ≤ t)
    (h1 : t < 2 * r) {u v : V} {Q : Multiset V} (hQ : AP col (par t) u v (par t) Q)
    (hu : col (p t) u = par t) (hv : col v (p (t + 1)) = par t) :
    AP col false x y true (seg p 0 (2 * r + 1) + Q) := by
  have a1 := h.sub (a := 0) (b := t) (k := (t + 1).toNat) (c := false) (d := par t) le_rfl
    (by omega) (by omega) h0 (by simp [par]) rfl
  have a2 := h.sub (a := t + 1) (b := 2 * r) (k := (2 * r - t).toNat) (c := par t) (d := true)
    (by omega) (by omega) (by omega) (by omega) (by rw [par_succ]; simp) (by symm; rw [par_t]; omega)
  have a3 := (a1.app hu hQ).app hv a2
  rw [h.zero, h.last] at a3
  refine a3.congr ?_
  rw [seg_split p 0 (t + 1) (t + 1).toNat (2 * r - t).toNat (2 * r + 1) (by omega) (by omega)]
  abel

/-- insertion of two pieces in two edges of the path -/
lemma Pth.ins2 {p : ℤ → V} {r : ℕ} {x y : V} (h : Pth col p r x y) {t t' : ℤ} (h0 : 0 ≤ t)
    (htt : t < t') (h1 : t' < 2 * r) {u v u' v' : V} {Q Q' : Multiset V}
    (hQ : AP col (par t) u v (par t) Q)
    (hu : col (p t) u = par t) (hv : col v (p (t + 1)) = par t)
    (hQ' : AP col (par t') u' v' (par t') Q')
    (hu' : col (p t') u' = par t') (hv' : col v' (p (t' + 1)) = par t') :
    AP col false x y true (seg p 0 (2 * r + 1) + (Q + Q')) := by
  have a1 := h.sub (a := 0) (b := t) (k := (t + 1).toNat) (c := false) (d := par t) le_rfl
    (by omega) (by omega) h0 (by simp [par]) rfl
  have a2 := h.sub (a := t + 1) (b := t') (k := (t' - t).toNat) (c := par t) (d := par t')
    (by omega) (by omega) (by omega) (by omega) (by rw [par_succ]; simp) rfl
  have a3 := h.sub (a := t' + 1) (b := 2 * r) (k := (2 * r - t').toNat) (c := par t') (d := true)
    (by omega) (by omega) (by omega) (by omega) (by rw [par_succ]; simp) (by symm; rw [par_t]; omega)
  have a4 := (((a1.app hu hQ).app hv a2).app hu' hQ').app hv' a3
  rw [h.zero, h.last] at a4
  refine a4.congr ?_
  rw [seg_split p 0 (t + 1) (t + 1).toNat (2 * r - t).toNat (2 * r + 1) (by omega) (by omega),
    seg_split p (t + 1) (t' + 1) (t' - t).toNat (2 * r - t').toNat (2 * r - t).toNat (by omega)
      (by omega)]
  abel

variable {p f : ℤ → V} {r m : ℕ} {x y : V}

lemma S1 (symm : ∀ u v, col u v = col v u) (hP : Pth col p r x y) (hC : Cyc col f m)
    (hM : NoPath col x y (seg p 0 (2 * r + 1) + seg f 0 (2 * m))) {t j : ℤ} (h0 : 0 ≤ t)
    (h1 : t < 2 * r) (hp : par j = par t) (hu : col (p t) (f j) = par t)
    (hv : col (p (t + 1)) (f (j + 1)) = par t) : False := by
  have hm := hC.pos
  have a1 := (hC.arc (a := j + 1) (b := j + 2 * m) (k := 2 * m) (c := par t) (d := par t)
    (by push_cast; ring) (by omega) (by rw [par_succ, hp]; simp)
    (by rw [← hp, par_eq]; omega)).rev symm
  rw [hC.shift, hC.per] at a1
  exact hM _ _ (hP.ins h0 h1 a1 hu (by rw [symm, hv]))

lemma S2 (symm : ∀ u v, col u v = col v u) (hP : Pth col p r x y) (hC : Cyc col f m)
    (hM : NoPath col x y (seg p 0 (2 * r + 1) + seg f 0 (2 * m))) {t j : ℤ} (h0 : 0 ≤ t)
    (h1 : t < 2 * r) (hp : par j = par t) (hu : col (p t) (f (j + 1)) = par t)
    (hv : col (p (t + 1)) (f j) = par t) : False := by
  refine S1 symm hP (hC.refl symm) (by rw [hC.refl_seg]; exact hM) (j := -j) h0 h1 ?_ ?_ ?_
  · rw [← hp, par_eq]; omega
  · rw [← hu]; congr 2; ring
  · rw [← hv]; congr 2; ring

lemma bne_t {b : Bool} (h : ¬ b = true) : b = false := by simpa using h
lemma bne_f {b : Bool} (h : ¬ b = false) : b = true := by simpa using h

lemma edgeFT (G : ℤ → Bool) {m : ℕ} (hm : 1 ≤ m) (per : ∀ i, G (i + m) = G i) {a b : ℤ}
    (ha : G a = false) (hb : G b = true) : ∃ i, G i = false ∧ G (i + 1) = true := by
  by_contra hc
  push Not at hc
  have h1 : ∀ n : ℕ, G (a + n) = false := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih => push_cast; rw [← add_assoc]; exact bne_t (hc _ ih)
  have h2 : ∀ n : ℕ, G (b + m * n) = true := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih => rw [← ih, ← per (b + m * n)]; congr 1; push_cast; ring
  have h3 := h2 (a - b).natAbs
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b + m * ((a - b).natAbs : ℤ) = a + n := by
    refine ⟨(b + m * ((a - b).natAbs : ℤ) - a).toNat, ?_⟩
    have : ((a - b).natAbs : ℤ) ≤ m * ((a - b).natAbs : ℤ) := by
      have : (1 : ℤ) ≤ m := by exact_mod_cast hm
      nlinarith [Int.natCast_nonneg (a - b).natAbs]
    omega
  rw [hn, h1] at h3
  exact absurd h3 (by simp)

/-- Lemma 4 (iii). -/
lemma noTrans (symm : ∀ u v, col u v = col v u) (hP : Pth col p r x y) (hr : 1 ≤ r)
    (hC : Cyc col f m) (hM : NoPath col x y (seg p 0 (2 * r + 1) + seg f 0 (2 * m)))
    (hT : ∀ i, col (p 1) (f (2 * i)) = true → col (p (2 * r - 1)) (f (2 * i + 2)) = true) :
    (∀ i, col (p 1) (f (2 * i)) = false ∧ col (p (2 * r - 1)) (f (2 * i)) = false) ∨
    (∀ i, col (p 1) (f (2 * i)) = true ∧ col (p (2 * r - 1)) (f (2 * i)) = true) ∨
    ((∃ i, col (p 1) (f (2 * i)) = true) ∧ (∃ i, col (p (2 * r - 1)) (f (2 * i)) = false) ∧
      (∀ i, col x (f (2 * i + 1)) = false) ∧ (∀ i, col y (f (2 * i + 1)) = true)) := by
  have hm := hC.two symm
  have e0 : ∀ i : ℤ, par (2 * i) = true := fun i => by rw [par_t]; omega
  have e1 : ∀ i : ℤ, par (2 * i + 1) = false := fun i => by rw [par_f]; omega
  have e1' : ∀ i : ℤ, par (2 * i - 1) = false := fun i => by rw [par_f]; omega
  -- (S1) as used here
  have s1 : ∀ l i : ℤ, 0 ≤ l → l ≤ r - 1 → col (p (2 * l + 1)) (f (2 * i)) = true →
      col (p (2 * l)) (f (2 * i + 1)) = false := by
    intro l i h0 h1 h
    refine bne_t fun hc => S2 symm hP hC hM (t := 2 * l) (j := 2 * i) (by omega) (by omega)
      (by rw [e0, e0]) (by rw [e0, hc]) (by rw [e0, h])
  have s2 : ∀ l i : ℤ, 1 ≤ l → l ≤ r → col (p (2 * l)) (f (2 * i + 1)) = false →
      col (p (2 * l - 1)) (f (2 * i + 2)) = true := by
    intro l i h0 h1 h
    refine bne_f fun hc => S2 symm hP hC hM (t := 2 * l - 1) (j := 2 * i + 1) (by omega) (by omega)
      (by rw [e1, e1']) ?_ ?_
    · rw [e1', ← hc]; congr 2; ring
    · rw [e1', ← h]; congr 2; ring
  have st : ∀ l i : ℤ, 1 ≤ l → l ≤ r - 1 → col (p (2 * l + 1)) (f (2 * i)) = true →
      col (p (2 * (l - 1) + 1)) (f (2 * (i + 1))) = true := by
    intro l i h0 h1 h
    rw [← s2 l i h0 (by omega) (s1 l i (by omega) h1 h)]
    congr 2 <;> ring
  have ch : ∀ (n : ℕ) (l i : ℤ), n ≤ l → l ≤ r - 1 → col (p (2 * l + 1)) (f (2 * i)) = true →
      col (p (2 * (l - n) + 1)) (f (2 * (i + n))) = true := by
    intro n
    induction n with
    | zero => intro l i _ _ h; simpa using h
    | succ n ih =>
      intro l i h0 h1 h
      push_cast at h0
      have := st (l - n) (i + n) (by omega) (by omega) (ih l i (by omega) h1 h)
      rw [← this]; congr 2 <;> push_cast <;> ring
  set G : ℤ → Bool := fun i => col (p 1) (f (2 * i)) with hG
  have hT' : ∀ i, G i = true → col (p (2 * (r - 1 : ℤ) + 1)) (f (2 * (i + 1))) = true := by
    intro i h
    rw [← hT i h]; congr 2 <;> ring
  have perG : ∀ i n : ℤ, G (i + m * n) = G i := by
    intro i n
    simp only [hG]; rw [← hC.perz (2 * i) n]; congr 2; ring
  have gA : ∀ i, G i = true → G (i + r) = true := by
    intro i h
    have := ch (r - 1) (r - 1) (i + 1) (by omega) le_rfl (hT' i h)
    rw [← this]; simp only [hG]; congr 2
    · rw [Nat.cast_sub hr]; push_cast; ring
    · rw [Nat.cast_sub hr]; push_cast; ring
  have gAn : ∀ (n : ℕ) i, G i = true → G (i + r * n) = true := by
    intro n
    induction n with
    | zero => intro i h; simpa using h
    | succ n ih =>
      intro i h
      rw [← gA _ (ih i h)]; congr 1; push_cast; ring
  have gB : ∀ i, G (i + r) = true → G i = true := by
    intro i h
    have := gAn (m - 1) _ h
    rw [← perG i r, ← this]; congr 1
    rw [Nat.cast_sub hC.pos]; push_cast; ring
  have gR : ∀ i, G (i + r) = G i := by
    intro i
    by_cases h : G i = true
    · rw [h, gA i h]
    · rw [bne_t h]; exact bne_t fun h' => h (gB i h')
  have gl : ∀ l i : ℤ, 0 ≤ l → l ≤ r - 1 → col (p (2 * l + 1)) (f (2 * i)) = G (i + l) := by
    intro l i h0 h1
    by_cases h : col (p (2 * l + 1)) (f (2 * i)) = true
    · have := ch l.toNat l i (by omega) h1 h
      rw [h, ← this]; simp only [hG]
      rw [Int.toNat_of_nonneg h0]; congr 2; ring
    · rw [bne_t h]; symm
      refine bne_t fun h' => h ?_
      have h2 : G (i + l - r) = true := by
        rw [← gR, ← h']; congr 1; ring
      have := ch (r - 1 - l).toNat (r - 1) _ (by omega) le_rfl (hT' _ h2)
      rw [Int.toNat_of_nonneg (by omega)] at this
      rw [← this]; congr 2 <;> ring
  have gq : ∀ i, col (p (2 * r - 1)) (f (2 * i)) = G (i + (r - 1)) := by
    intro i
    rw [← gl (r - 1) i (by omega) le_rfl]; congr 2; ring
  by_cases hF : ∀ i, G i = false
  · exact Or.inl fun i => ⟨hF i, by rw [gq, hF]⟩
  by_cases hTr : ∀ i, G i = true
  · exact Or.inr (Or.inl fun i => ⟨hTr i, by rw [gq, hTr]⟩)
  right; right
  push Not at hF hTr
  obtain ⟨b, hb⟩ := hF
  obtain ⟨a, ha⟩ := hTr
  have hb := bne_f hb
  have ha := bne_t ha
  refine ⟨⟨b, hb⟩, ⟨a - (r - 1), by rw [gq, ← ha]; congr 1; ring⟩, ?_⟩
  obtain ⟨i0, hi0, hi1⟩ := edgeFT G hC.pos (fun i => by simpa using perG i 1) ha hb
  have perG1 : ∀ i, G (i + m) = G i := fun i => by simpa using perG i 1
  have p2S : ∀ l i : ℤ, 0 ≤ l → l ≤ r - 1 → G (i + l) = true →
      col (p (2 * l)) (f (2 * i + 1)) = false := by
    intro l i h0 h1 h
    exact s1 l i h0 h1 (by rw [gl l i h0 h1, h])
  rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with h1 | h2 | h3
  · exfalso
    have := gR i0
    rw [h1] at this; push_cast at this
    rw [hi0, hi1] at this; simp at this
  · -- r = 2
    subst h2
    have hper : ∀ i, G (i + 2) = G i := fun i => by simpa using gR i
    have h0n : ∀ n : ℕ, G (i0 + n + 1) = !G (i0 + n) := by
      intro n
      induction n with
      | zero => simp [hi0, hi1]
      | succ n ih =>
        have := hper (i0 + n)
        push_cast
        rw [show i0 + ((n : ℤ) + 1) + 1 = i0 + n + 2 by ring, this,
          show i0 + ((n : ℤ) + 1) = i0 + n + 1 by ring, ih]; simp
    have alt : ∀ i, G (i + 1) = !G i := by
      intro i
      obtain ⟨n, hn⟩ : ∃ n : ℕ, i + m * ((i0 - i).natAbs : ℤ) = i0 + n := by
        refine ⟨(i + m * ((i0 - i).natAbs : ℤ) - i0).toNat, ?_⟩
        have : ((i0 - i).natAbs : ℤ) ≤ m * ((i0 - i).natAbs : ℤ) := by
          have : (1 : ℤ) ≤ m := by exact_mod_cast hC.pos
          nlinarith [Int.natCast_nonneg (i0 - i).natAbs]
        omega
      have h3 := h0n n
      rw [← hn, perG, show i + m * ((i0 - i).natAbs : ℤ) + 1 = i + 1 + m * ((i0 - i).natAbs : ℤ) by ring,
        perG] at h3
      exact h3
    have g0 : ∀ i, col (p 1) (f (2 * i)) = G i := fun i => rfl
    have g1 : ∀ i, col (p 3) (f (2 * i)) = G (i + 1) := by
      intro i
      have := gl 1 i (by norm_num) (by norm_num)
      simpa using this
    constructor
    · intro i
      by_cases hv : G i = true
      · have := p2S 0 i le_rfl (by norm_num) (by simpa using hv)
        simpa [hP.zero] using this
      · have hv := bne_t hv
        refine bne_t fun hc => ?_
        have a1 := hC.arc (a := 2 * i + 1) (b := 2 * i + 2) (k := 2) (c := par 0) (d := par 0)
          (by push_cast; ring) (by omega) (by rw [e1]; simp [par])
          (by rw [par_eq]; omega)
        have a2 := hC.arc (a := 2 * i + 3) (b := 2 * i + 2 * m) (k := 2 * m - 2) (c := par 2)
          (d := par 2) (by omega) (by omega)
          (by rw [par_ne]; omega) (by rw [par_eq]; omega)
        refine hM _ _ ((hP.ins2 (t := 0) (t' := 2) le_rfl (by norm_num) (by norm_num) a1 ?_ ?_ a2
          ?_ ?_).congr ?_)
        · rw [hP.zero, hc]; simp [par]
        · rw [symm, show (2 * i + 2) = 2 * (i + 1) by ring, show (0 + 1 : ℤ) = 1 by rfl, g0, alt, hv]
          simp [par]
        · have h5 : col (p 2) (f (2 * i + 3)) = true := by
            by_contra hc2
            have := S2 symm hP hC hM (t := 1) (j := 2 * i + 3) (by norm_num) (by norm_num)
              (by rw [par_eq]; omega) (by
                rw [show 2 * i + 3 + 1 = 2 * (i + 2) by ring, g0, hper, hv]; simp [par])
              (by rw [show (1 + 1 : ℤ) = 2 by rfl, bne_t hc2]; simp [par])
            exact this
          rw [h5]; simp [par]
        · rw [symm, hC.per, show (2 + 1 : ℤ) = 3 by rfl, g1, alt, hv]; simp [par]
        · rw [← hC.shift (2 * i + 1)]
          congr 1
          exact (seg_split f _ _ _ _ _ (by omega) (by push_cast; ring)).symm
    · intro i
      by_contra hc
      have hc := bne_t hc
      have hL : p (3 + 1) = y := by rw [← hP.last]; norm_num
      have hv : G i = true := by
        by_contra hv
        refine S2 symm hP hC hM (t := 3) (j := 2 * i + 1) (by norm_num) (by norm_num)
          (by rw [par_eq]; omega) ?_ ?_
        · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, g1, show i + 1 + 1 = i + 2 by ring, hper,
            bne_t hv]; simp [par]
        · rw [hL, hc]; simp [par]
      have a1 := hC.arc (a := 2 * i) (b := 2 * i + 1) (k := 2) (c := par 3) (d := par 3)
          (by push_cast; ring) (by omega) (by rw [e0]; simp [par])
          (by rw [par_eq]; omega)
      have a2 := hC.arc (a := 2 * i + 2) (b := 2 * i - 1 + 2 * m) (k := 2 * m - 2) (c := par 1)
          (d := par 1) (by omega) (by omega)
          (by rw [par_ne]; omega) (by rw [par_eq]; omega)
      refine hM _ _ ((hP.ins2 (t := 1) (t' := 3) (by norm_num) (by norm_num) (by norm_num) a2 ?_ ?_ a1
          ?_ ?_).congr ?_)
      · rw [show 2 * i + 2 = 2 * (i + 1) by ring, g0, alt, hv]; simp [par]
      · have h5 : col (p 2) (f (2 * i - 1)) = false := by
          have := p2S 1 (i - 1) (by norm_num) (by norm_num) (by rw [← hv]; congr 1; ring)
          rw [← this]; congr 2; ring
        rw [symm, hC.per, show (1 + 1 : ℤ) = 2 by rfl, h5]; simp [par]
      · rw [g1, alt, hv]; simp [par]
      · rw [symm, hL, hc]; simp [par]
      · rw [← hC.shift (2 * i), add_comm (seg f _ (2 * m - 2))]
        congr 1
        exact (seg_split f _ _ _ _ _ (by omega) (by push_cast; ring)).symm
  · -- r ≥ 3
    exfalso
    have hex : ∃ n : ℕ, G (i0 + n + 2) = false := ⟨m - 2, by
      rw [← hi0, ← perG1 i0]; congr 1; omega⟩
    classical
    have hmin := fun k => Nat.find_min hex (m := k)
    have hsp := Nat.find_spec hex
    set n := Nat.find hex with hn
    have hnm : n ≤ m - 2 := Nat.find_min' hex (by
      rw [← hi0, ← perG1 i0]; congr 1; omega)
    have hn1 : G (i0 + n + 1) = true := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, ← hi1]; congr 1; simp
      · have := bne_f (hmin (n - 1) (by omega))
        rw [← this]; congr 1; omega
    have a1 := hC.arc (a := 2 * i0) (b := 2 * (i0 + n) + 1) (k := 2 * (n + 1)) (c := par 1)
      (d := par 1) (by push_cast; ring) (by omega) (by rw [e0]; simp [par]) (by rw [e1]; simp [par])
    have a2 := hC.arc (a := 2 * (i0 + n + 1)) (b := 2 * (i0 - 1) + 1 + 2 * m) (k := 2 * (m - n - 1))
      (c := par 3) (d := par 3) (by omega) (by omega) (by rw [e0]; simp [par])
      (by rw [par_eq]; omega)
    refine hM _ _ ((hP.ins2 (t := 1) (t' := 3) (by norm_num) (by norm_num) (by omega) a1 ?_ ?_ a2
          ?_ ?_).congr ?_)
    · change G i0 = _; rw [hi0]; simp [par]
    · have := p2S 1 (i0 + n) (by norm_num) (by omega) hn1
      rw [symm, show (1 + 1 : ℤ) = 2 * 1 by rfl, this]; simp [par]
    · have := gl 1 (i0 + n + 1) (by norm_num) (by omega)
      rw [show (3 : ℤ) = 2 * 1 + 1 by rfl, this, show i0 + (n : ℤ) + 1 + 1 = i0 + n + 2 by ring, hsp]
      simp [par]
    · have := p2S 2 (i0 - 1) (by norm_num) (by omega) (by rw [← hi1]; congr 1; ring)
      rw [symm, hC.per, show (3 + 1 : ℤ) = 2 * 2 by rfl, this]; simp [par]
    · rw [← hC.shift (2 * i0)]
      congr 1
      exact (seg_split f _ _ _ _ _ (by omega) (by push_cast; ring)).symm

/-- Lemma 4 (i). -/
lemma noSR (symm : ∀ u v, col u v = col v u) (hP : Pth col p r x y) (hr : 1 ≤ r)
    (hC : Cyc col f m) (hM : NoPath col x y (seg p 0 (2 * r + 1) + seg f 0 (2 * m))) {i j : ℤ}
    (h1 : col x (f (2 * i)) = false) (h2 : col (p (2 * r - 1)) (f (2 * i - 1)) = false)
    (h3 : col (p 1) (f (2 * j)) = true) (h4 : col y (f (2 * j + 1)) = true) : False := by
  obtain ⟨j', a, b, hp, he⟩ := hC.norm (2 * i) (2 * j)
  rw [par_eq] at hp
  have he0 := he 0
  simp only [add_zero] at he0
  rw [← he0] at h3; rw [← he 1] at h4
  have a0 : AP col true x x false {x} := AP.single' _ rfl
  have a1 := hC.arc (a := 2 * i) (b := j') (k := (j' + 1 - 2 * i).toNat) (c := false) (d := true)
    (by omega) a (by symm; rw [Bool.not_eq_false', par_t]; omega) (by symm; rw [par_t]; omega)
  have a2 := hP.sub (a := 1) (b := 2 * r - 1) (k := 2 * r - 1) (c := true) (d := false)
    (by omega) (by omega) (by omega) (by omega) (by simp [par]) (by symm; rw [par_f]; omega)
  have a3 := (hC.arc (a := j' + 1) (b := 2 * i - 1 + 2 * m) (k := (2 * i + 2 * m - j' - 1).toNat)
    (c := true) (d := false)
    (by omega) (by omega) (by symm; rw [Bool.not_eq_true', par_f]; omega)
    (by symm; rw [par_f]; omega)).rev symm
  have a4 : AP col true y y false {y} := AP.single' _ rfl
  have := (((a0.app h1 a1).app (by rw [symm, h3]) a2).app (by rw [hC.per, h2]) a3).app
    (by rw [symm, h4]) a4
  refine hM _ _ (this.congr ?_)
  rw [← hC.shift (2 * i), seg_split p 0 1 1 (2 * r) (2 * r + 1) (by omega) (by norm_num),
    seg_split p 1 (2 * r) (2 * r - 1) 1 (2 * r) (by omega) (by omega), seg_one, seg_one, hP.zero,
    hP.last, seg_split f (2 * i) (j' + 1) (j' + 1 - 2 * i).toNat (2 * i + 2 * m - j' - 1).toNat (2 * m)
      (by omega) (by omega)]
  abel

/-- Lemma 4. -/
lemma types (symm : ∀ u v, col u v = col v u) (hP : Pth col p r x y) (hr : 1 ≤ r)
    (hC : Cyc col f m) (hM : NoPath col x y (seg p 0 (2 * r + 1) + seg f 0 (2 * m))) :
    (∀ i, col x (f (2 * i + 1)) = true) ∨ (∀ i, col x (f (2 * i)) = true) ∨
    (∀ i, col y (f (2 * i)) = false) ∨ (∀ i, col y (f (2 * i + 1)) = false) ∨
    (∀ i, col (p 1) (f i) = false) ∨ (∀ i, col (p (2 * r - 1)) (f i) = true) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨b1, xB⟩, ⟨a1, xA⟩, ⟨a2, yA⟩, ⟨b2, yB⟩, ⟨c1, p1c⟩, ⟨c2, qc⟩⟩ := hcon
  replace xB := bne_t xB
  replace xA := bne_t xA
  replace yA := bne_f yA
  replace yB := bne_f yB
  replace p1c := bne_f p1c
  replace qc := bne_t qc
  have hC' := hC.refl symm
  have hM' : NoPath col x y (seg p 0 (2 * r + 1) + seg (fun i => f (1 - i)) 0 (2 * m)) := by
    rw [hC.refl_seg]; exact hM
  have xp : ∀ j, par j = true → col (p 1) (f j) = true → col x (f (j + 1)) = false := by
    intro j hj h
    refine bne_t fun hc => S2 symm hP hC hM (t := 0) (j := j) le_rfl (by omega)
      (by rw [hj]; simp [par]) (by rw [hP.zero, hc]; simp [par])
      (by rw [zero_add, h]; simp [par])
  have xp' : ∀ j, par j = true → col (p 1) (f (j + 1)) = true → col x (f j) = false := by
    intro j hj h
    refine bne_t fun hc => S1 symm hP hC hM (t := 0) (j := j) le_rfl (by omega)
      (by rw [hj]; simp [par]) (by rw [hP.zero, hc]; simp [par])
      (by rw [zero_add, h]; simp [par])
  have q1 : par (2 * r - 1) = false := by rw [par_f]; omega
  have yq : ∀ j, par j = false → col (p (2 * r - 1)) (f (j + 1)) = false → col y (f j) = true := by
    intro j hj h
    refine bne_f fun hc => S2 symm hP hC hM (t := 2 * r - 1) (j := j) (by omega) (by omega)
      (by rw [hj, q1]) (by rw [h, q1]) (by rw [sub_add_cancel, hP.last, hc, q1])
  have yq' : ∀ j, par j = false → col (p (2 * r - 1)) (f j) = false → col y (f (j + 1)) = true := by
    intro j hj h
    refine bne_f fun hc => S1 symm hP hC hM (t := 2 * r - 1) (j := j) (by omega) (by omega)
      (by rw [hj, q1]) (by rw [h, q1]) (by rw [sub_add_cancel, hP.last, hc, q1])
  have srA : (∃ i, col x (f (2 * i)) = false ∧ col (p (2 * r - 1)) (f (2 * i - 1)) = false) →
      (∃ i, col (p 1) (f (2 * i)) = true ∧ col y (f (2 * i + 1)) = true) → False := by
    rintro ⟨i, h1, h2⟩ ⟨j, h3, h4⟩
    exact noSR symm hP hr hC hM h1 h2 h3 h4
  have srB : (∃ i, col x (f (2 * i + 1)) = false ∧ col (p (2 * r - 1)) (f (2 * i + 2)) = false) →
      (∃ i, col (p 1) (f (2 * i + 1)) = true ∧ col y (f (2 * i)) = true) → False := by
    rintro ⟨i, h1, h2⟩ ⟨j, h3, h4⟩
    refine noSR symm hP hr hC' hM' (i := -i) (j := -j) ?_ ?_ ?_ ?_
    · rw [← h1]; congr 2; ring
    · rw [← h2]; congr 2; ring
    · rw [← h3]; congr 2; ring
    · rw [← h4]; congr 2; ring
  have ntA := noTrans symm hP hr hC hM
  have ntB : (∀ i, col (p 1) (f (2 * i + 1)) = true → col (p (2 * r - 1)) (f (2 * i - 1)) = true) →
    (∀ i, col (p 1) (f (2 * i + 1)) = false ∧ col (p (2 * r - 1)) (f (2 * i + 1)) = false) ∨
    (∀ i, col (p 1) (f (2 * i + 1)) = true ∧ col (p (2 * r - 1)) (f (2 * i + 1)) = true) ∨
    ((∃ i, col (p 1) (f (2 * i + 1)) = true) ∧ (∃ i, col (p (2 * r - 1)) (f (2 * i + 1)) = false) ∧
      (∀ i, col x (f (2 * i)) = false) ∧ (∀ i, col y (f (2 * i)) = true)) := by
    intro h
    have e1 : ∀ i : ℤ, 1 - 2 * -i = 2 * i + 1 := fun i => by ring
    have e2 : ∀ i : ℤ, 1 - 2 * i = 2 * (-i) + 1 := fun i => by ring
    have e3 : ∀ i : ℤ, 1 - (2 * -i + 1) = 2 * i := fun i => by ring
    have := noTrans symm hP hr hC' hM' (fun i hi => by
      rw [e2] at hi; rw [← h _ hi]; congr 2; ring)
    rcases this with h | h | ⟨⟨i, h1⟩, ⟨j, h2⟩, h3, h4⟩
    · left; intro i; have := h (-i); rwa [e1] at this
    · right; left; intro i; have := h (-i); rwa [e1] at this
    · right; right
      refine ⟨⟨-i, by rwa [e2] at h1⟩, ⟨-j, by rwa [e2] at h2⟩, fun i => ?_, fun i => ?_⟩
      · have := h3 (-i); rwa [e3] at this
      · have := h4 (-i); rwa [e3] at this
  have e0 : ∀ i : ℤ, par (2 * i) = true := fun i => by rw [par_t]; omega
  have e1 : ∀ i : ℤ, par (2 * i + 1) = false := fun i => by rw [par_f]; omega
  by_cases tA : ∀ i, col (p 1) (f (2 * i)) = true → col (p (2 * r - 1)) (f (2 * i + 2)) = true
  · replace ntA := ntA tA
    by_cases tB : ∀ i, col (p 1) (f (2 * i + 1)) = true → col (p (2 * r - 1)) (f (2 * i - 1)) = true
    · replace ntB := ntB tB
      have cl : ∀ c : ℤ, ∃ i, c = 2 * i ∨ c = 2 * i + 1 := fun c => ⟨c / 2, by omega⟩
      have q2 : ∀ i : ℤ, 2 * i - 1 = 2 * (i - 1) + 1 := fun i : ℤ => by ring
      have q3 : ∀ i : ℤ, 2 * i + 2 = 2 * (i + 1) := fun i : ℤ => by ring
      rcases ntA with A | A | ⟨⟨a3, A1⟩, ⟨a4, A2⟩, A3, A4⟩ <;>
        rcases ntB with B | B | ⟨⟨b3, B1⟩, ⟨b4, B2⟩, B3, B4⟩
      · obtain ⟨i, rfl | rfl⟩ := cl c1
        · rw [(A i).1] at p1c; simp at p1c
        · rw [(B i).1] at p1c; simp at p1c
      · exact srB ⟨b1, xB, by rw [q3]; exact (A _).2⟩ ⟨a2, (B _).1, yA⟩
      · exact srB ⟨b1, xB, by rw [q3]; exact (A _).2⟩ ⟨b3, B1, B4 _⟩
      · exact srA ⟨a1, xA, by rw [q2 a1]; exact (B _).2⟩ ⟨b2, (A _).1, yB⟩
      · obtain ⟨i, rfl | rfl⟩ := cl c2
        · rw [(A i).2] at qc; simp at qc
        · rw [(B i).2] at qc; simp at qc
      · exact srA ⟨b4 + 1, B3 _, by rw [← B2]; congr 2; ring⟩ ⟨b2, (A _).1, yB⟩
      · exact srA ⟨a1, xA, by rw [q2 a1]; exact (B _).2⟩ ⟨a3, A1, A4 _⟩
      · exact srB ⟨a4 - 1, A3 _, by rw [← A2]; congr 2; ring⟩ ⟨a2, (B _).1, yA⟩
      · exact srA ⟨b4 + 1, B3 _, by rw [← B2]; congr 2; ring⟩ ⟨a3, A1, A4 _⟩
    · push Not at tB
      obtain ⟨i, h1, h2⟩ := tB
      replace h2 := bne_t h2
      have SA : ∃ i, col x (f (2 * i)) = false ∧ col (p (2 * r - 1)) (f (2 * i - 1)) = false :=
        ⟨i, xp' _ (e0 i) h1, h2⟩
      have RB : ∃ i, col (p 1) (f (2 * i + 1)) = true ∧ col y (f (2 * i)) = true := by
        refine ⟨i, h1, ?_⟩
        have := yq' (2 * i - 1) (by rw [par_f]; omega) h2
        rwa [sub_add_cancel] at this
      rcases ntA with A | A | ⟨⟨a3, A1⟩, ⟨a4, A2⟩, A3, A4⟩
      · exact srB ⟨b1, xB, by rw [← (A (b1 + 1)).2]; congr 2; ring⟩ RB
      · exact srA SA ⟨b2, (A _).1, yB⟩
      · exact srB ⟨a4 - 1, A3 _, by rw [← A2]; congr 2; ring⟩ RB
  · push Not at tA
    obtain ⟨i, h1, h2⟩ := tA
    replace h2 := bne_t h2
    have SB : ∃ i, col x (f (2 * i + 1)) = false ∧ col (p (2 * r - 1)) (f (2 * i + 2)) = false :=
      ⟨i, xp _ (e0 i) h1, h2⟩
    have RA : ∃ i, col (p 1) (f (2 * i)) = true ∧ col y (f (2 * i + 1)) = true :=
      ⟨i, h1, yq _ (e1 i) (by rw [← h2]; congr 2; ring)⟩
    by_cases tB : ∀ i, col (p 1) (f (2 * i + 1)) = true → col (p (2 * r - 1)) (f (2 * i - 1)) = true
    · rcases ntB tB with B | B | ⟨⟨b3, B1⟩, ⟨b4, B2⟩, B3, B4⟩
      · exact srA ⟨a1, xA, by rw [← (B (a1 - 1)).2]; congr 2; ring⟩ RA
      · exact srB SB ⟨a2, (B _).1, yA⟩
      · exact srA ⟨b4 + 1, B3 _, by rw [← B2]; congr 2; ring⟩ RA
    · push Not at tB
      obtain ⟨j, h3, h4⟩ := tB
      exact srA ⟨j, xp' _ (e0 j) h3, bne_t h4⟩ RA

end path
section counting
variable {V : Type} {col : V → V → Bool}

/-- number of elements `w` of `S` with `col v w = c` -/
def cnt (col : V → V → Bool) (v : V) (c : Bool) (S : Multiset V) : ℕ :=
  S.countP (fun w => col v w = c)

/-- 1 if `b = c`, otherwise 0 -/
def dl (b c : Bool) : ℕ := if b = c then 1 else 0

lemma dl_self {b c : Bool} (h : b = c) : dl b c = 1 := by simp [dl, h]

lemma cnt_add (v : V) (c : Bool) (S T : Multiset V) :
    cnt col v c (S + T) = cnt col v c S + cnt col v c T := Multiset.countP_add _ _ _

lemma cnt_one (v : V) (c : Bool) (w : V) : cnt col v c {w} = dl (col v w) c := by
  unfold cnt dl
  rw [← Multiset.cons_zero, Multiset.countP_cons]
  simp

lemma cnt_even {f : ℤ → V} {v : V} {c : Bool} {a : ℤ} {k n : ℕ} (hn : n = 2 * k)
    (h : ∀ t : ℤ, 0 ≤ t → t < k → col v (f (a + 2 * t)) = c) : k ≤ cnt col v c (seg f a n) := by
  subst hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seg_split f a (a + 2 * k) (2 * k) 2 (2 * (k + 1)) (by ring) (by push_cast; ring), cnt_add]
    have h1 := ih (fun t h0 h1 => h t h0 (by push_cast; omega))
    have h2 : seg f (a + 2 * k) 2 = {f (a + 2 * k)} + {f (a + 2 * k + 1)} := by simp [seg]
    rw [h2, cnt_add, cnt_one, dl_self (h k (by omega) (by push_cast; omega))]
    omega

lemma cnt_half {f : ℤ → V} {m : ℕ} (hC : Cyc col f m) {v : V} {c e : Bool}
    (h : ∀ j, par j = e → col v (f j) = c) : m ≤ cnt col v c (seg f 0 (2 * m)) := by
  obtain ⟨a, ha⟩ : ∃ a, par a = e := by
    cases e
    · exact ⟨1, by simp [par]⟩
    · exact ⟨0, by simp [par]⟩
  rw [← hC.shift a]
  exact cnt_even rfl (fun t _ _ => h _ (by rw [← ha, par_eq]; omega))

lemma cnt_full {f : ℤ → V} {v : V} {c : Bool} (h : ∀ j, col v (f j) = c) (k : ℕ) :
    cnt col v c (seg f 0 k) = k := by
  induction k with
  | zero => simp [seg, cnt]
  | succ k ih => rw [seg, cnt_add, ih, cnt_one, dl_self (h _)]

lemma cnt_own (symm : ∀ u v, col u v = col v u) {f : ℤ → V} {m : ℕ} (hC : Cyc col f m) {b : ℤ}
    (h : ∀ j, b < j → j < b + 2 * m → par j = par b → col (f b) (f j) = !par b) :
    m + dl (col (f b) (f b)) (!par b) ≤ cnt col (f b) (!par b) (seg f 0 (2 * m)) := by
  have hm := hC.two symm
  rw [← hC.shift (b - 1), seg_split f (b - 1) b 1 (2 * m - 1) (2 * m) (by omega) (by push_cast; ring),
    seg_split f b (b + 1) 1 (2 * m - 2) (2 * m - 1) (by omega) (by push_cast; ring),
    seg_split f (b + 1) (b + 2) 1 (2 * m - 3) (2 * m - 2) (by omega) (by push_cast; ring),
    seg_split f (b + 2) (b + 2 * m - 2) (2 * (m - 2)) 1 (2 * m - 3) (by omega) (by omega)]
  simp only [seg_one, cnt_add, cnt_one]
  have h1 := cnt_even (col := col) (f := f) (v := f b) (c := !par b) (a := b + 2) (k := m - 2) rfl
    (fun t h0 h1 => h _ (by omega) (by omega) (by rw [par_eq]; omega))
  have h2 := dl_self (h (b + 2 * m - 2) (by omega) (by omega) (by rw [par_eq]; omega))
  have h3 := dl_self (show col (f b) (f (b - 1)) = !par b by rw [symm, hC.colp])
  omega

/-- full piece of a cycle ending at a given vertex -/
lemma Cyc.pieceTo (symm : ∀ u v, col u v = col v u) {f : ℤ → V} {m : ℕ} (hC : Cyc col f m)
    (c : Bool) (e : ℤ) : ∃ u, par u = !par e ∧ AP col c (f u) (f e) c (seg f 0 (2 * m)) := by
  have hm := hC.pos
  by_cases h : par e = c
  · refine ⟨e + 1, par_succ e, ?_⟩
    have := hC.arc (a := e + 1) (b := e + 2 * m) (k := 2 * m) (c := c) (d := c)
      (by push_cast; ring) (by omega) (by rw [par_succ, h]; simp) (by rw [← h, par_eq]; omega)
    rwa [hC.per, hC.shift] at this
  · have h : par e = !c := by revert h; cases par e <;> cases c <;> simp
    have h' : par (e - 1) = c := by
      have : par (e - 1) = !par e := by rw [par_ne]; omega
      rw [this, h]; simp
    refine ⟨e - 1, by rw [h', h]; simp, ?_⟩
    have := (hC.arc (a := e) (b := e - 1 + 2 * m) (k := 2 * m) (c := c) (d := c)
      (by push_cast; ring) (by omega) (by rw [h]; simp) (by rw [← h', par_eq]; omega)).rev symm
    rwa [hC.per, hC.shift] at this

/-- a cycle minus one vertex -/
lemma Cyc.minus (symm : ∀ u v, col u v = col v u) {f : ℤ → V} {m : ℕ} (hC : Cyc col f m) (e : ℤ) :
    ∃ a b S, par a = !par e ∧ AP col false (f a) (f b) true S ∧ seg f 0 (2 * m) = {f e} + S := by
  have hm := hC.pos
  have hs : seg f 0 (2 * m) = {f e} + seg f (e + 1) (2 * m - 1) := by
    rw [← hC.shift e, seg_split f e (e + 1) 1 (2 * m - 1) (2 * m) (by omega) (by push_cast; ring),
      seg_one]
  have hp : par (e - 1 + 2 * m) = !par e := by rw [par_ne]; omega
  have a1 := hC.arc (a := e + 1) (b := e - 1 + 2 * m) (k := 2 * m - 1) (c := par e) (d := !par e)
      (by omega) (by omega) (by rw [par_succ]; simp) hp.symm
  cases h : par e
  · rw [h] at a1
    exact ⟨e + 1, e - 1 + 2 * m, _, by rw [par_succ, h], a1, hs⟩
  · rw [h] at a1 hp
    exact ⟨e - 1 + 2 * m, e + 1, _, hp, a1.rev symm, hs⟩

/-- A minimal cover: a path `p` and cycles `f i`, `i ∈ s`, with the properties used in the proof. -/
structure Ctx (col : V → V → Bool) (n : ℕ) (x y : V) (r : ℕ) (p : ℤ → V) (s : Finset ℕ)
    (f : ℕ → ℤ → V) (m : ℕ → ℕ) : Prop where
  symm : ∀ u v, col u v = col v u
  hr : 1 ≤ r
  hP : Pth col p r x y
  hC : ∀ i ∈ s, Cyc col (f i) (m i)
  M1 : ∀ i ∈ s, NoPath col x y (seg p 0 (2 * r + 1) + seg (f i) 0 (2 * m i))
  M2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    NoPath col x y (seg p 0 (2 * r + 1) + (seg (f i) 0 (2 * m i) + seg (f j) 0 (2 * m j)))
  M3 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → NoMerge col (seg (f i) 0 (2 * m i) + seg (f j) 0 (2 * m j))
  reg : ∀ v c, cnt col v c (seg p 0 (2 * r + 1)) + ∑ i ∈ s, cnt col v c (seg (f i) 0 (2 * m i)) =
    n + dl (col v v) c
  hn : n = r + ∑ i ∈ s, m i

variable {n r : ℕ} {x y : V} {p : ℤ → V} {s : Finset ℕ} {f : ℕ → ℤ → V} {m : ℕ → ℕ}

lemma Ctx.renorm (H : Ctx col n x y r p s f m) {f' : ℕ → ℤ → V}
    (h1 : ∀ i ∈ s, Cyc col (f' i) (m i))
    (h2 : ∀ i ∈ s, seg (f' i) 0 (2 * m i) = seg (f i) 0 (2 * m i)) : Ctx col n x y r p s f' m where
  symm := H.symm
  hr := H.hr
  hP := H.hP
  hC := h1
  M1 i hi := by rw [h2 i hi]; exact H.M1 i hi
  M2 i hi j hj hij := by rw [h2 i hi, h2 j hj]; exact H.M2 i hi j hj hij
  M3 i hi j hj hij := by rw [h2 i hi, h2 j hj]; exact H.M3 i hi j hj hij
  reg v c := by
    rw [← H.reg v c]; congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h2 i hi]
  hn := H.hn

lemma cnt_flip (v : V) (c : Bool) (S : Multiset V) :
    cnt (fun a b => !col a b) v c S = cnt col v (!c) S := by
  unfold cnt
  refine Multiset.countP_congr rfl fun w _ => ?_
  cases h : col v w <;> cases c <;> simp [h]

lemma Ctx.mirror (H : Ctx col n x y r p s f m) :
    Ctx (fun a b => !col a b) n y x r (fun i => p (2 * r - i)) s (fun i j => f i (j + 1)) m := by
  have hsp : seg (fun i => p (2 * r - i)) 0 (2 * r + 1) = seg p 0 (2 * r + 1) := by
    rw [seg_refl]; congr 1; push_cast; ring
  have hsf : ∀ i ∈ s, seg (fun j => f i (j + 1)) 0 (2 * m i) = seg (f i) 0 (2 * m i) := by
    intro i hi; rw [seg_shift, (H.hC i hi).shift]
  have np : ∀ S, NoPath col x y S → NoPath (fun a b => !col a b) y x S := by
    intro S h c d h1
    exact h _ _ (h1.unflip.rev H.symm)
  refine ⟨fun u v => by rw [H.symm], H.hr, ⟨by simp [H.hP.last], by simp [H.hP.zero], ?_⟩,
    fun i hi => (H.hC i hi).mirror, ?_, ?_, ?_, ?_, H.hn⟩
  · intro i h0 h1
    have := H.hP.col (2 * r - (i + 1)) (by omega) (by omega)
    rw [show 2 * (r : ℤ) - (i + 1) + 1 = 2 * r - i by ring] at this
    rw [H.symm, this]
    have : par (2 * r - (i + 1)) = !par i := by rw [par_ne]; omega
    rw [this]; simp
  · intro i hi; rw [hsp, hsf i hi]; exact np _ (H.M1 i hi)
  · intro i hi j hj hij; rw [hsp, hsf i hi, hsf j hj]; exact np _ (H.M2 i hi j hj hij)
  · intro i hi j hj hij u v c h1 h2
    rw [hsf i hi, hsf j hj] at h1
    exact H.M3 i hi j hj hij _ _ _ h1.unflip (by rw [← h2]; simp)
  · intro v c
    rw [hsp, cnt_flip, Finset.sum_congr rfl (fun i hi => by rw [hsf i hi, cnt_flip])]
    rw [H.reg v (!c)]; congr 1
    unfold dl; cases col v v <;> cases c <;> simp

/-- type H+ -/
def Hp (col : V → V → Bool) (x : V) (f : ℤ → V) : Prop := ∀ j, par j = false → col x (f j) = true
/-- type H- -/
def Hm (col : V → V → Bool) (y : V) (f : ℤ → V) : Prop := ∀ j, par j = true → col y (f j) = false
/-- type I+ -/
def Ip (col : V → V → Bool) (p : ℤ → V) (f : ℤ → V) : Prop := ∀ j, col (p 1) (f j) = false
/-- type I- -/
def Im (col : V → V → Bool) (p : ℤ → V) (r : ℕ) (f : ℤ → V) : Prop :=
  ∀ j, col (p (2 * r - 1)) (f j) = true

lemma Ctx.all_step (H : Ctx col n x y r p s f m) {i : ℕ} (hi : i ∈ s) {t : ℤ} (h0 : 0 ≤ t)
    (h1 : t < 2 * r) (h : ∀ j, col (p t) (f i j) = par t) (j : ℤ) :
    col (p (t + 1)) (f i j) = !par t := by
  by_contra hne
  have hne : col (p (t + 1)) (f i j) = par t := by
    revert hne; cases col (p (t + 1)) (f i j) <;> cases par t <;> simp
  by_cases hp : par j = par t
  · exact S2 H.symm H.hP (H.hC i hi) (H.M1 i hi) h0 h1 hp (h _) hne
  · refine S1 H.symm H.hP (H.hC i hi) (H.M1 i hi) (j := j - 1) h0 h1 ?_ (h _)
      (by rw [sub_add_cancel]; exact hne)
    rw [par_eq] at *; omega

lemma Ctx.hpP (H : Ctx col n x y r p s f m) {i : ℕ} (hi : i ∈ s) (h : Hp col x (f i)) (l : ℕ) :
    (l ≤ r → ∀ j, par j = false → col (p (2 * l)) (f i j) = true) ∧
    (l < r → ∀ j, par j = true → col (p (2 * l + 1)) (f i j) = false) := by
  have odd : ∀ l : ℕ, l < r → (∀ j, par j = false → col (p (2 * l)) (f i j) = true) →
      ∀ j, par j = true → col (p (2 * l + 1)) (f i j) = false := by
    intro l hl h j hj
    have e : par (2 * l) = true := by rw [par_t]; omega
    refine bne_t fun hc => S2 H.symm H.hP (H.hC i hi) (H.M1 i hi) (t := 2 * l) (j := j) (by omega)
      (by omega) (by rw [hj, e]) (by rw [e]; exact h _ (by rw [par_succ, hj]; rfl)) (by rw [hc, e])
  have even : ∀ l : ℕ, l ≤ r → ∀ j, par j = false → col (p (2 * l)) (f i j) = true := by
    intro l
    induction l with
    | zero => intro _ j hj; simpa [H.hP.zero] using h j hj
    | succ l ih =>
      intro hl j hj
      have h1 := odd l (by omega) (ih (by omega))
      have e : par (2 * l + 1) = false := by rw [par_f]; omega
      push_cast
      rw [show 2 * ((l : ℤ) + 1) = 2 * l + 1 + 1 by ring]
      refine bne_f fun hc => S2 H.symm H.hP (H.hC i hi) (H.M1 i hi) (t := 2 * l + 1) (j := j)
        (by omega) (by omega) (by rw [hj, e]) (by rw [e]; exact h1 _ (by rw [par_succ, hj]; rfl))
        (by rw [hc, e])
  exact ⟨even l, fun hl => odd l hl (even l hl.le)⟩

lemma Ctx.ipP (H : Ctx col n x y r p s f m) {i : ℕ} (hi : i ∈ s) (h : Ip col p (f i)) (l : ℕ)
    (hl : l < r) :
    (∀ j, col (p (2 * l + 1)) (f i j) = false) ∧ (∀ j, col (p (2 * l + 2)) (f i j) = true) := by
  have even : ∀ l : ℕ, l < r → (∀ j, col (p (2 * l + 1)) (f i j) = false) →
      (∀ j, col (p (2 * l + 2)) (f i j) = true) := by
    intro l hl h j
    have e : par (2 * l + 1) = false := by rw [par_f]; omega
    have := H.all_step hi (t := 2 * l + 1) (by omega) (by omega) (by rw [e]; exact h) j
    rw [e] at this; rw [show (2 * l + 2 : ℤ) = 2 * l + 1 + 1 by ring]; exact this
  have odd : ∀ l : ℕ, l < r → ∀ j, col (p (2 * l + 1)) (f i j) = false := by
    intro l
    induction l with
    | zero => intro _ j; simpa using h j
    | succ l ih =>
      intro hl j
      have h1 := even l (by omega) (ih (by omega))
      have e : par (2 * l + 2) = true := by rw [par_t]; omega
      have := H.all_step hi (t := 2 * l + 2) (by omega) (by omega) (by rw [e]; exact h1) j
      rw [e] at this
      push_cast
      rw [show 2 * ((l : ℤ) + 1) + 1 = 2 * l + 2 + 1 by ring]; exact this
  exact ⟨odd l hl, even l hl (odd l hl)⟩

lemma hm_mirror {g : ℤ → V} (h : Hm col y g) : Hp (fun a b => !col a b) y (fun j => g (j + 1)) := by
  intro j hj
  have := h (j + 1) (by rw [par_succ, hj]; rfl)
  simp [this]

lemma im_mirror {g : ℤ → V} (h : Im col p r g) :
    Ip (fun a b => !col a b) (fun i => p (2 * r - i)) (fun j => g (j + 1)) := by
  intro j
  have := h (j + 1)
  simp [this]

lemma hp_mirror {g : ℤ → V} (h : Hp col x g) : Hm (fun a b => !col a b) x (fun j => g (j + 1)) := by
  intro j hj
  have := h (j + 1) (by rw [par_succ, hj]; rfl)
  simp [this]

lemma ip_mirror {g : ℤ → V} (h : Ip col p g) :
    Im (fun a b => !col a b) (fun i => p (2 * r - i)) r (fun j => g (j + 1)) := by
  intro j
  have := h (j + 1)
  simp [this]

/-- in types H-, I- the vertex `p 1` is red to the odd class -/
lemma Ctx.minus_p1 (H : Ctx col n x y r p s f m) {i : ℕ} (hi : i ∈ s)
    (h : Hm col y (f i) ∨ Im col p r (f i)) (j : ℤ) (hj : par j = false) :
    col (p 1) (f i j) = true := by
  have hr := H.hr
  have e : (2 * r - (2 * (r - 1 : ℕ) + 1) : ℤ) = 1 := by omega
  rcases h with h | h
  · have := (H.mirror.hpP hi (hm_mirror h) (r - 1)).2 (by omega) (j - 1) (by
      rw [par_t]; rw [par_f] at hj; omega)
    simp only [e, sub_add_cancel] at this
    simpa using this
  · have := (H.mirror.ipP hi (im_mirror h) (r - 1) (by omega)).1 (j - 1)
    simp only [e, sub_add_cancel] at this
    simpa using this

lemma Ctx.im_all (H : Ctx col n x y r p s f m) {i : ℕ} (hi : i ∈ s)
    (h : Im col p r (f i)) (j : ℤ) : col (p 1) (f i j) = true ∧ col x (f i j) = false := by
  have hr := H.hr
  have e : (2 * r - (2 * (r - 1 : ℕ) + 1) : ℤ) = 1 := by omega
  have e' : (2 * r - (2 * (r - 1 : ℕ) + 2) : ℤ) = 0 := by omega
  have := H.mirror.ipP hi (im_mirror h) (r - 1) (by omega)
  have h1 := this.1 (j - 1)
  have h2 := this.2 (j - 1)
  simp only [e, e', sub_add_cancel] at h1 h2
  rw [H.hP.zero] at h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- counting at a vertex of a cycle -/
lemma Ctx.count_vertex (H : Ctx col n x y r p s f m) {i : ℕ} (hi : i ∈ s) {b : ℤ}
    (h : ∀ j, b < j → j < b + 2 * m i → par j = par b → col (f i b) (f i j) = !par b) :
    cnt col (f i b) (!par b) (seg p 0 (2 * r + 1)) ≤ r := by
  have h1 := cnt_own H.symm (H.hC i hi) h
  have hm := (H.hC i hi).two H.symm
  have h2 : ∑ l ∈ s.erase i, m l ≤ ∑ l ∈ s.erase i, cnt col (f i b) (!par b) (seg (f l) 0 (2 * m l)) := by
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_erase] at hl
    have hD := H.hC l hl.2
    obtain ⟨κ, hd | hd⟩ := two_dom H.symm (H.hC i hi) hD (H.M3 i hi l hl.2 hl.1.symm)
    · have h3 := dom_clique H.symm (H.hC i hi) hD (H.M3 i hi l hl.2 hl.1.symm) hd
        (i := b) (j := b + 2) (by omega) (by omega) (by rw [par_eq]; omega)
      rw [h (b + 2) (by omega) (by omega) (by rw [par_eq]; omega)] at h3
      exact cnt_half hD (e := true) (fun j _ => by rw [hd, ← h3])
    · refine cnt_half hD (e := xor κ (!par b)) (fun j hj => ?_)
      rw [H.symm, hd, hj]; cases κ <;> simp
  have h3 := H.reg (f i b) (!par b)
  rw [← Finset.add_sum_erase s _ hi] at h3
  have h4 := H.hn
  rw [← Finset.add_sum_erase s _ hi] at h4
  omega

/-- in type H+ every vertex of the odd class has a blue neighbour in this class -/
lemma Ctx.hp_blue (H : Ctx col n x y r p s f m) {i : ℕ} (hi : i ∈ s) (h : Hp col x (f i)) {b : ℤ}
    (hb : par b = false) :
    ∃ j, b < j ∧ j < b + 2 * m i ∧ par b = par j ∧ col (f i b) (f i j) = false := by
  by_contra hc
  push Not at hc
  have h1 := H.count_vertex hi (b := b) (fun j h1 h2 h3 => by
    rw [hb]; exact bne_f (hc j h1 h2 h3.symm))
  rw [hb] at h1
  have h2 := cnt_even (col := col) (f := p) (v := f i b) (c := true) (a := 0) (k := r) rfl
    (fun t h0 h1 => by
      obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      rw [H.symm, zero_add]; exact (H.hpP hi h l).1 (by omega) b hb)
  have h3 := dl_self (show col (f i b) (p (0 + (2 * r : ℕ))) = true by
    rw [H.symm, zero_add]; push_cast; exact (H.hpP hi h r).1 le_rfl b hb)
  rw [seg, cnt_add, cnt_one] at h1
  simp only [Bool.not_false] at h1
  omega

lemma Ctx.hp_dom (H : Ctx col n x y r p s f m) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h : Hp col x (f i)) {κ : Bool} (hd : Dom col κ (f i) (f j)) : κ = false := by
  obtain ⟨b, h1, h2, h3, h4⟩ := H.hp_blue hi h (b := 1) (by simp [par])
  have := dom_clique H.symm (H.hC i hi) (H.hC j hj) (H.M3 i hi j hj hij) hd h1 h2 h3
  rw [h4] at this
  cases κ
  · rfl
  · simp [par] at this

/-- Lemma 6 when the plus cycle dominates. -/
lemma Ctx.lem6' (H : Ctx col n x y r p s f m) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h1 : Hp col x (f i) ∨ Ip col p (f i)) (h2 : Hm col y (f j) ∨ Im col p r (f j))
    {κ : Bool} (hd : Dom col κ (f i) (f j)) : False := by
  have hr := H.hr
  have hC := H.hC i hi
  have hD := H.hC j hj
  have q1 : par (2 * r - 1) = false := by rw [par_f]; omega
  rcases h1 with h1 | h1
  · have hκ := H.hp_dom hi hj hij h1 hd
    subst hκ
    obtain ⟨u, hu, a1⟩ := hC.pieceTo H.symm true 0
    obtain ⟨w, hw, a2⟩ := hD.pieceTo H.symm true 1
    have a3 := a1.app (w := f j w) (by rw [hd]; simp [par]) a2
    refine H.M2 i hi j hj hij _ _ (H.hP.ins (t := 0) le_rfl (by omega)
      (by simpa [par] using a3) ?_ ?_)
    · rw [H.hP.zero, h1 u (by rw [hu]; simp [par])]; simp [par]
    · rw [H.symm, zero_add, H.minus_p1 hj h2 1 (by simp [par])]; simp [par]
  · have hq : ∀ l, col (p (2 * r - 1)) (f i l) = false := by
      intro l
      have := (H.ipP hi h1 (r - 1) (by omega)).1 l
      rw [← this]; congr 2; omega
    have hy : ∀ l, col y (f i l) = true := by
      intro l
      have := (H.ipP hi h1 (r - 1) (by omega)).2 l
      rw [← this, ← H.hP.last]; congr 2; omega
    rcases h2 with h2 | h2
    · obtain ⟨e, he⟩ : ∃ e, xor κ (par e) = false := by
        cases κ
        · exact ⟨1, by simp [par]⟩
        · exact ⟨0, by simp [par]⟩
      obtain ⟨u, hu, a1⟩ := hC.pieceTo H.symm false e
      obtain ⟨w, hw, a2⟩ := hD.pieceTo H.symm false 0
      have a3 := a1.app (w := f j w) (by rw [hd, he]) a2
      refine H.M2 i hi j hj hij _ _ (H.hP.ins (t := 2 * r - 1) (by omega) (by omega)
        (by rw [q1]; exact a3) ?_ ?_)
      · rw [hq, q1]
      · rw [H.symm, sub_add_cancel, H.hP.last, h2 0 (by simp [par]), q1]
    · obtain ⟨e, he⟩ : ∃ e, xor κ (par e) = true := by
        cases κ
        · exact ⟨0, by simp [par]⟩
        · exact ⟨1, by simp [par]⟩
      obtain ⟨a, b, S, ha, a1, hS⟩ := hC.minus H.symm e
      obtain ⟨a', b', S', _, a1', hS'⟩ := hD.minus H.symm 0
      have x0 : AP col true x x false {x} := AP.single' _ rfl
      have y0 : AP col true y y false {y} := AP.single' _ rfl
      have u0 : AP col false (f i e) (f i e) true {f i e} := AP.single' _ rfl
      have w0 : AP col true (f j 0) (f j 0) false {f j 0} := AP.single' _ rfl
      have p0 := H.hP.sub (a := 1) (b := 2 * r - 1) (k := 2 * r - 1) (c := true) (d := false)
        (by omega) (by omega) (by omega) (by omega) (by simp [par]) q1.symm
      have := ((((((x0.app (H.im_all hj h2 a').2 a1').app
        (by rw [H.symm, (H.im_all hj h2 b').1]) p0).app (hq e) u0).app (by rw [hd, he]) w0).app
          (by rw [H.symm, hd, ha]; revert he; cases κ <;> cases par e <;> simp) a1).app
          (by rw [H.symm, hy]) y0)
      refine H.M2 i hi j hj hij _ _ (this.congr ?_)
      rw [hS, hS', seg_split p 0 1 1 (2 * r) (2 * r + 1) (by omega) (by norm_num),
        seg_split p 1 (2 * r) (2 * r - 1) 1 (2 * r) (by omega) (by omega), seg_one, seg_one,
        H.hP.zero, H.hP.last]
      abel

/-- Lemma 6. -/
lemma Ctx.lem6 (H : Ctx col n x y r p s f m) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h1 : Hp col x (f i) ∨ Ip col p (f i)) (h2 : Hm col y (f j) ∨ Im col p r (f j)) : False := by
  obtain ⟨κ, hd | hd⟩ := two_dom H.symm (H.hC i hi) (H.hC j hj) (H.M3 i hi j hj hij)
  · exact H.lem6' hi hj hij h1 h2 hd
  · refine H.mirror.lem6' hj hi hij.symm (h2.imp hm_mirror im_mirror) (h1.imp hp_mirror ip_mirror)
      (κ := κ) ?_
    intro a b
    have := hd (a + 1) (b + 1)
    simp only [this, par_succ]
    cases κ <;> cases par a <;> rfl

/-- Lemma 7 (1): the even vertices of the path other than `x` form a red clique. -/
lemma Ctx.lem7 (H : Ctx col n x y r p s f m) {i : ℕ} (hi : i ∈ s) {u v : V}
    (hQ : AP col false u v false (seg (f i) 0 (2 * m i)))
    (hu : ∀ l : ℕ, l < r → col (p (2 * l + 1)) u = false)
    (hv : ∀ l : ℕ, l < r → col (p (2 * l + 1)) v = false) {a b : ℕ} (h1 : 1 ≤ a) (hab : a < b)
    (hb : b ≤ r) : col (p (2 * a)) (p (2 * b)) = true := by
  refine bne_f fun hc => ?_
  have a1 := H.hP.sub (a := 0) (b := 2 * a - 1) (k := 2 * a) (c := false) (d := false) le_rfl
    (by omega) (by push_cast; ring) (by omega) (by simp [par]) (by symm; rw [par_f]; omega)
  have a2 := (H.hP.sub (a := 2 * a) (b := 2 * b - 1) (k := 2 * (b - a)) (c := false) (d := false)
    (by omega) (by omega) (by omega) (by omega) (by symm; rw [Bool.not_eq_false', par_t]; omega)
    (by symm; rw [par_f]; omega)).rev H.symm
  have a3 := H.hP.sub (a := 2 * b) (b := 2 * r) (k := 2 * (r - b) + 1) (c := false) (d := true)
    (by omega) (by omega) (by omega) (by omega) (by symm; rw [Bool.not_eq_false', par_t]; omega)
    (by symm; rw [par_t]; omega)
  have h3 := hu (a - 1) (by omega)
  have h4 := hv (b - 1) (by omega)
  rw [show (2 * ((a - 1 : ℕ) : ℤ) + 1) = 2 * a - 1 by omega] at h3
  rw [show (2 * ((b - 1 : ℕ) : ℤ) + 1) = 2 * b - 1 by omega, H.symm] at h4
  have := ((a1.app h3 hQ).app h4 a2).app hc a3
  rw [H.hP.zero, H.hP.last] at this
  refine H.M1 i hi _ _ (this.congr ?_)
  rw [seg_split p 0 (2 * a) (2 * a) (2 * (b - a) + (2 * (r - b) + 1)) (2 * r + 1) (by omega)
    (by push_cast; ring), seg_split p (2 * a) (2 * b) (2 * (b - a)) (2 * (r - b) + 1) _ rfl
    (by omega)]
  abel

/-- End of the proof when all cycles are of type H+ or I+. -/
lemma Ctx.final (H : Ctx col n x y r p s f m) (hs : s.Nonempty)
    (ht : ∀ i ∈ s, Hp col x (f i) ∨ Ip col p (f i)) : False := by
  obtain ⟨i, hi⟩ := hs
  have hr := H.hr
  have hC := H.hC i hi
  have hm := hC.two H.symm
  have q1 : par (2 * r - 1) = false := by rw [par_f]; omega
  -- the even vertices of the path form a red clique
  have hE : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ r → col (p (2 * a)) (p (2 * b)) = true := by
    intro a b h1 h2 h3
    rcases ht i hi with h | h
    · obtain ⟨j, j1, j2, j3, j4⟩ := H.hp_blue hi h (b := 1) (by simp [par])
      have hQ := hC.chord H.symm j1 j2 j3 (by rw [j4]; simp [par])
      have e : par 1 = false := by simp [par]
      rw [e] at hQ
      exact H.lem7 hi hQ (fun l hl => (H.hpP hi h l).2 hl _ (by simp [par]))
        (fun l hl => (H.hpP hi h l).2 hl _ (by rw [par_succ, ← j3]; simp [par])) h1 h2 h3
    · obtain ⟨u, _, hQ⟩ := hC.pieceTo H.symm false 0
      exact H.lem7 hi hQ (fun l hl => (H.ipP hi h l hl).1 _) (fun l hl => (H.ipP hi h l hl).1 _)
        h1 h2 h3
  have hodd : ∀ l ∈ s, ∀ j, par j = false → col y (f l j) = true := by
    intro l hl j hj
    rcases ht l hl with h | h
    · have := (H.hpP hl h r).1 le_rfl j hj
      rwa [H.hP.last] at this
    · have := (H.ipP hl h (r - 1) (by omega)).2 j
      rw [← this, ← H.hP.last]; congr 2; omega
  -- y is red to the whole cycle
  have hy : ∀ j, col y (f i j) = true := by
    intro j
    cases hj : par j
    · exact hodd i hi j hj
    rcases ht i hi with h | h
    · by_contra hc
      have hb : par (j - 1) = false := by rw [par_f]; rw [par_t] at hj; omega
      obtain ⟨j', j1, j2, j3, j4⟩ := H.hp_blue hi h hb
      have hQ := (hC.chord H.symm j1 j2 j3 (by rw [j4, hb])).rev H.symm
      rw [hb, sub_add_cancel] at hQ
      refine H.M1 i hi _ _ (H.hP.ins (t := 2 * r - 1) (by omega) (by omega)
        (by rw [q1]; exact hQ) ?_ ?_)
      · have := (H.hpP hi h (r - 1)).2 (by omega) (j' + 1) (by rw [par_succ, ← j3, hb]; rfl)
        rw [q1, ← this]; congr 2; omega
      · rw [H.symm, sub_add_cancel, H.hP.last, q1]; exact bne_t hc
    · have := (H.ipP hi h (r - 1) (by omega)).2 j
      rw [← this, ← H.hP.last]; congr 2; omega
  -- counting the red edges at y
  have c1 : ∑ l ∈ s.erase i, m l ≤ ∑ l ∈ s.erase i, cnt col y true (seg (f l) 0 (2 * m l)) := by
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_erase] at hl
    exact cnt_half (H.hC l hl.2) (hodd l hl.2)
  have c2 := cnt_full hy (2 * m i)
  have c3 := H.reg y true
  rw [← Finset.add_sum_erase s _ hi, c2] at c3
  have c4 := H.hn
  rw [← Finset.add_sum_erase s _ hi] at c4
  have c5 := cnt_even (col := col) (f := p) (v := y) (c := true) (a := 2) (k := r - 1) rfl
    (fun t h0 h1 => by
      obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have := hE (l + 1) r (by omega) (by omega) le_rfl
      rw [H.hP.last, H.symm] at this
      rw [← this]; congr 2; push_cast; ring)
  rw [seg_split p 0 2 2 (2 * (r - 1) + 1) (2 * r + 1) (by omega) (by norm_num),
    seg_split p 2 (2 * r) (2 * (r - 1)) 1 _ rfl (by omega), seg_one, H.hP.last, cnt_add, cnt_add,
    cnt_one] at c3
  omega

/-- A minimal cover has no cycles. -/
theorem Ctx.empty (H : Ctx col n x y r p s f m) : s = ∅ := by
  by_contra hs
  have hs := Finset.nonempty_iff_ne_empty.mpr hs
  -- choose the names of the classes
  have key : ∀ i ∈ s, ∃ g : ℤ → V, Cyc col g (m i) ∧
      seg g 0 (2 * m i) = seg (f i) 0 (2 * m i) ∧
      (Hp col x g ∨ Ip col p g ∨ Hm col y g ∨ Im col p r g) := by
    intro i hi
    have hC := H.hC i hi
    have o : ∀ j, par j = false → ∃ k, j = 2 * k + 1 := fun j hj => by
      rw [par_f] at hj; exact ⟨j / 2, by omega⟩
    have e : ∀ j, par j = true → ∃ k, j = 2 * k := fun j hj => by
      rw [par_t] at hj; exact ⟨j / 2, by omega⟩
    rcases types H.symm H.hP H.hr hC (H.M1 i hi) with h | h | h | h | h | h
    · exact ⟨f i, hC, rfl, Or.inl fun j hj => by obtain ⟨k, rfl⟩ := o j hj; exact h k⟩
    · refine ⟨_, hC.refl H.symm, hC.refl_seg 0, Or.inl fun j hj => ?_⟩
      obtain ⟨k, rfl⟩ := o j hj
      rw [← h (-k)]; congr 2; ring
    · exact ⟨f i, hC, rfl, Or.inr (Or.inr (Or.inl fun j hj => by obtain ⟨k, rfl⟩ := e j hj; exact h k))⟩
    · refine ⟨_, hC.refl H.symm, hC.refl_seg 0, Or.inr (Or.inr (Or.inl fun j hj => ?_))⟩
      obtain ⟨k, rfl⟩ := e j hj
      rw [← h (-k)]; congr 2; ring
    · exact ⟨f i, hC, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨f i, hC, rfl, Or.inr (Or.inr (Or.inr h))⟩
  have : Nonempty V := ⟨x⟩
  choose! g g1 g2 g3 using key
  have H' := H.renorm g1 g2
  by_cases hall : ∀ i ∈ s, Hp col x (g i) ∨ Ip col p (g i)
  · exact H'.final hs hall
  · push Not at hall
    obtain ⟨i, hi, h1, h2⟩ := hall
    have h3 : Hm col y (g i) ∨ Im col p r (g i) := by
      rcases g3 i hi with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    refine H'.mirror.final hs fun j hj => ?_
    by_cases hij : j = i
    · subst hij; exact h3.imp hm_mirror im_mirror
    · have h4 : Hm col y (g j) ∨ Im col p r (g j) := by
        rcases g3 j hj with h | h | h
        · exact absurd h3 fun h3 => H'.lem6 hj hi hij (Or.inl h) h3
        · exact absurd h3 fun h3 => H'.lem6 hj hi hij (Or.inr h) h3
        · exact h
      exact h4.imp hm_mirror im_mirror

end counting
section cover
variable {V : Type} {col : V → V → Bool}

/-- `S` is the vertex multiset of an alternating cycle -/
def IsCyc (col : V → V → Bool) (S : Multiset V) : Prop :=
  ∃ u v c, AP col c u v c S ∧ col v u = c

/-- a cover of `U` by an alternating `x`-`y` path and alternating cycles -/
def Cover (col : V → V → Bool) (x y : V) (U : Multiset V) (s : Finset ℕ) (C : ℕ → Multiset V) :
    Prop :=
  (∀ i ∈ s, IsCyc col (C i)) ∧ ∃ c d P, AP col c x y d P ∧ P + ∑ i ∈ s, C i = U

lemma seg_card (f : ℤ → V) (a : ℤ) (k : ℕ) : Multiset.card (seg f a k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [seg, Multiset.card_add, ih, Multiset.card_singleton]

lemma IsCyc.toCyc {S : Multiset V} (h : IsCyc col S) :
    ∃ f m, Cyc col f m ∧ S = seg f 0 (2 * m) := by
  obtain ⟨u, v, c, h, hc⟩ := h
  obtain ⟨k, g, g0, gk, hS, gc, hd⟩ := AP_fun h
  have hk : par k = false := by revert hd; cases c <;> cases par k <;> simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k + 1 = 2 * m := by
    rw [par_f] at hk; exact ⟨(k + 1) / 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  set F : ℤ → V := fun j => g (j % (2 * m)) with hF
  have Fper : ∀ i, F (i + 2 * m) = F i := by
    intro i; simp only [hF]; rw [Int.add_emod_right]
  have Fcol : ∀ i, col (F i) (F (i + 1)) = xor c (par i) := by
    intro i
    have a1 := Int.emod_nonneg i (b := 2 * (m : ℤ)) (by omega)
    have a2 := Int.emod_lt_of_pos i (b := 2 * (m : ℤ)) (by omega)
    have a3 : par (i % (2 * m)) = par i := by
      rw [par_eq]; exact Int.emod_emod_of_dvd i ⟨(m : ℤ), rfl⟩
    simp only [hF]
    by_cases h : i % (2 * (m : ℤ)) + 1 < 2 * m
    · have a4 : (i + 1) % (2 * (m : ℤ)) = i % (2 * m) + 1 := by
        rw [Int.add_emod, Int.emod_eq_of_lt (a := 1) (by omega) (by omega),
          Int.emod_eq_of_lt (by omega) h]
      rw [a4, gc _ a1 (by omega), a3]
    · have a5 : i % (2 * (m : ℤ)) = k := by omega
      have a4 : (i + 1) % (2 * (m : ℤ)) = 0 := by
        rw [Int.add_emod, Int.emod_eq_of_lt (a := 1) (by omega) (by omega), a5,
          show (k : ℤ) + 1 = 2 * m by omega, Int.emod_self]
      rw [a4, a5, gk, g0, hc, ← a3, a5, hk]; simp
  have FS : S = seg F 0 (2 * m) := by
    rw [hS, hm]
    refine seg_congr fun t h0 h1 => ?_
    simp only [hF, zero_add]
    rw [Int.emod_eq_of_lt h0 (by push_cast at h1; omega)]
  cases c
  · exact ⟨F, m, ⟨Fper, fun i => by simpa using Fcol i, hm1⟩, FS⟩
  · have hC : Cyc col (fun i => F (i + 1)) m := by
      refine ⟨fun i => ?_, fun i => ?_, hm1⟩
      · rw [← Fper (i + 1)]; congr 1; ring
      · rw [Fcol, par_succ]; simp
    refine ⟨_, m, hC, ?_⟩
    rw [FS, ← hC.shift (-1), seg_shift]; rfl

lemma Cover.swap (symm : ∀ u v, col u v = col v u) {x y : V} {U : Multiset V} {s : Finset ℕ}
    {C : ℕ → Multiset V} (h : Cover col x y U s C) : Cover col y x U s C := by
  obtain ⟨h1, c, d, P, h2, h3⟩ := h
  exact ⟨h1, d, c, P, h2.rev symm, h3⟩

lemma cover_core (symm : ∀ u v, col u v = col v u) {n : ℕ} {U : Multiset V}
    (reg : ∀ v c, cnt col v c U = n + dl (col v v) c) (hU : Multiset.card U = 2 * n + 1)
    {x y : V} (hxy : x ≠ y) {s : Finset ℕ} {C : ℕ → Multiset V}
    (hmin : ∀ s' C', Cover col x y U s' C' → s.card ≤ s'.card)
    (hC : ∀ i ∈ s, IsCyc col (C i)) {P : Multiset V} {d : Bool} (hP : AP col false x y d P)
    (hPU : P + ∑ i ∈ s, C i = U) : s = ∅ := by
  have key : ∀ i, ∃ f m, i ∈ s → Cyc col f m ∧ C i = seg f 0 (2 * m) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨f, m, h1, h2⟩ := (hC i hi).toCyc
      exact ⟨f, m, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => x, 0, fun h => absurd h hi⟩
  choose f m hfm using key
  obtain ⟨k, p, p0, pk, hS, pc, hd⟩ := AP_fun hP
  have hcard : k + 1 + 2 * ∑ i ∈ s, m i = 2 * n + 1 := by
    rw [← hU, ← hPU, Multiset.card_add, hS, seg_card, Multiset.card_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hfm i hi).2, seg_card]
  obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
  have hr : 1 ≤ r := by
    by_contra h
    have : r = 0 := by omega
    subst this
    exact hxy (by rw [← p0, ← pk]; rfl)
  have hS' : P = seg p 0 (2 * r + 1) := hS
  refine Ctx.empty (col := col) (n := n) (x := x) (y := y) (r := r) (p := p) (f := f) (m := m)
    ⟨symm, hr, ⟨p0, by rw [← pk]; push_cast; rfl, fun i h0 h1 => by
      simpa using pc i h0 (by push_cast; exact h1)⟩, fun i hi => (hfm i hi).1, ?_, ?_, ?_, ?_,
      by omega⟩
  · intro i hi c d h
    have := hmin (s.erase i) C ⟨fun j hj => hC j (Finset.mem_of_mem_erase hj), c, d, _, h, by
      rw [← hS', ← (hfm i hi).2, add_assoc, Finset.add_sum_erase s C hi, hPU]⟩
    rw [Finset.card_erase_of_mem hi] at this
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · intro i hi j hj hij c d h
    have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have := hmin ((s.erase i).erase j) C ⟨fun l hl => hC l
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)), c, d, _, h, by
      rw [← hS', ← (hfm i hi).2, ← (hfm j hj).2, add_assoc, add_assoc,
        Finset.add_sum_erase _ C hj', Finset.add_sum_erase s C hi, hPU]⟩
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi] at this
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · intro i hi j hj hij u v c h h2
    have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
    have := hmin (s.erase j) (Function.update C i (C i + C j)) ⟨fun l hl => ?_, false, d, P, hP, ?_⟩
    · rw [Finset.card_erase_of_mem hj] at this
      have := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    · by_cases hli : l = i
      · subst hli
        rw [Function.update_self, (hfm l hi).2, (hfm j hj).2]
        exact ⟨u, v, c, h, h2⟩
      · rw [Function.update_of_ne hli]; exact hC l (Finset.mem_of_mem_erase hl)
    · rw [← hPU, ← Finset.add_sum_erase s C hj, ← Finset.add_sum_erase _ C hi',
        ← Finset.add_sum_erase _ _ hi', Function.update_self,
        Finset.sum_congr rfl (fun l hl => Function.update_of_ne (Finset.ne_of_mem_erase hl) _ C)]
      abel
  · intro v c
    rw [← reg v c, ← hPU, cnt_add, ← hS']
    congr 1
    have : ∀ t : Finset ℕ, cnt col v c (∑ i ∈ t, C i) = ∑ i ∈ t, cnt col v c (C i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [cnt]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cnt_add, ih]
    rw [this]
    exact Finset.sum_congr rfl fun i hi => by rw [(hfm i hi).2]

/-- If there is a cover, there is one without cycles. -/
theorem cover_min (symm : ∀ u v, col u v = col v u) {n : ℕ} {U : Multiset V}
    (reg : ∀ v c, cnt col v c U = n + dl (col v v) c) (hU : Multiset.card U = 2 * n + 1)
    {x y : V} (hxy : x ≠ y) (hex : ∃ s C, Cover col x y U s C) :
    ∃ c d, AP col c x y d U := by
  classical
  have hex' : ∃ k, ∃ s C, Cover col x y U s C ∧ s.card = k := by
    obtain ⟨s, C, h⟩ := hex; exact ⟨_, s, C, h, rfl⟩
  obtain ⟨s, C, hc, hk⟩ := Nat.find_spec hex'
  have hmin : ∀ s' C', Cover col x y U s' C' → s.card ≤ s'.card := by
    intro s' C' h
    rw [hk]; exact Nat.find_min' hex' ⟨s', C', h, rfl⟩
  obtain ⟨h1, c, d, P, h2, h3⟩ := hc
  have hs : s = ∅ := by
    cases c
    · exact cover_core symm reg hU hxy hmin h1 h2 h3
    · -- the path starts with a blue edge: read it backwards
      have hd : d = false := by
        obtain ⟨k, p, p0, pk, hS, pc, hd⟩ := AP_fun h2
        have h4 : ∀ t : Finset ℕ, t ⊆ s → ∃ q, Multiset.card (∑ i ∈ t, C i) = 2 * q := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; exact ⟨0, by simp⟩
          | insert a t ha ih =>
            intro hts
            obtain ⟨q, hq⟩ := ih (fun z hz => hts (Finset.mem_insert_of_mem hz))
            obtain ⟨f, m, _, hf⟩ := (h1 a (hts (Finset.mem_insert_self a t))).toCyc
            exact ⟨m + q, by rw [Finset.sum_insert ha, Multiset.card_add, hq, hf, seg_card]; ring⟩
        obtain ⟨q, hq⟩ := h4 s subset_rfl
        have h5 := congrArg Multiset.card h3
        rw [Multiset.card_add, hS, seg_card, hq, hU] at h5
        rw [hd]
        have : par k = true := by rw [par_t]; omega
        rw [this]; rfl
      subst hd
      exact cover_core symm reg hU hxy.symm (fun s' C' h => hmin s' C' (h.swap symm)) h1
        (h2.rev symm) h3
  subst hs
  simp only [Finset.sum_empty, add_zero] at h3
  subst h3
  exact ⟨c, d, h2⟩

/-! ### Two matchings give a cover -/

variable [Fintype V] [DecidableEq V]

lemma grow_path {x y : V} {a b : V → V} (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v)
    (ha' : ∀ v, a v = v → v = y) (hb' : ∀ v, b v = v → v = x)
    (ca : ∀ v, a v ≠ v → col v (a v) = true) (cb : ∀ v, b v ≠ v → col v (b v) = false) :
    ∀ (N : ℕ) (S : Finset V) (z : V) (d : Bool), Fintype.card V - S.card = N →
      AP col false x z d S.val → x ∈ S → z ∈ S →
      (∀ v ∈ S, (if d then b else a) v ∈ S) →
      (∀ v ∈ S, v ≠ z → (if d then a else b) v ∈ S ∧ (if d then a else b) v ≠ z) →
      (d = false → z ≠ x) →
      ∃ T : Finset V, AP col false x y true T.val ∧ (∀ v ∈ T, a v ∈ T) ∧ (∀ v ∈ T, b v ∈ T) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S z d hN hP hx hz h1 h2 h3
  have MM : ∀ v, (if d then a else b) ((if d then a else b) v) = v := by
    intro v; cases d
    · simpa using hb v
    · simpa using ha v
  by_cases hfix : (if d then a else b) z = z
  · cases d
    · exact absurd (hb' z (by simpa using hfix)) (h3 rfl)
    · have hzy : z = y := ha' z (by simpa using hfix)
      subst hzy
      refine ⟨S, hP, fun v hv => ?_, fun v hv => by simpa using h1 v hv⟩
      by_cases hvz : v = z
      · subst hvz; have : a v = v := by simpa using hfix
        rwa [this]
      · simpa using (h2 v hv hvz).1
  · set w := (if d then a else b) z with hw
    have hwS : w ∉ S := by
      intro h
      have := (h2 w h hfix).2
      exact this (MM z)
    have hcol : col z w = d := by
      cases d
      · exact cb z (by simpa [hw] using hfix)
      · exact ca z (by simpa [hw] using hfix)
    have hP' : AP col false x w (!d) (Finset.cons w S hwS).val := by
      refine (hP.app hcol (AP.single' w rfl)).congr ?_
      rw [Finset.cons_val, ← Multiset.singleton_add, add_comm]
    have hlt : S.card < Fintype.card V := by
      have h5 := Finset.card_le_univ (Finset.cons w S hwS)
      rw [Finset.card_cons] at h5; omega
    have e1 : ∀ v, (if (!d) then b else a) v = (if d then a else b) v := by
      intro v; cases d <;> rfl
    have e2 : ∀ v, (if (!d) then a else b) v = (if d then b else a) v := by
      intro v; cases d <;> rfl
    refine ih (Fintype.card V - (Finset.cons w S hwS).card) (by rw [Finset.card_cons]; omega)
      (Finset.cons w S hwS) w (!d) rfl hP' (Finset.mem_cons_of_mem hx) (Finset.mem_cons_self w S)
      ?_ ?_ ?_
    · intro v hv
      rw [e1]
      rcases Finset.mem_cons.mp hv with rfl | hv
      · have : ∀ t, t = z → t ∈ Finset.cons w S hwS := fun t ht => by
          rw [ht]; exact Finset.mem_cons_of_mem hz
        exact this _ (MM z)
      · by_cases hvz : v = z
        · subst hvz; exact Finset.mem_cons_self _ _
        · exact Finset.mem_cons_of_mem (h2 v hv hvz).1
    · intro v hv hvw
      rw [e2]
      rcases Finset.mem_cons.mp hv with h | hv
      · exact absurd h hvw
      · exact ⟨Finset.mem_cons_of_mem (h1 v hv), fun h => hwS (h ▸ h1 v hv)⟩
    · intro _ h
      exact hwS (h ▸ hx)

lemma grow_cycle {R : Finset V} {a b : V → V}
    (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v)
    (ca : ∀ v ∈ R, a v ≠ v ∧ col v (a v) = true) (cb : ∀ v ∈ R, b v ≠ v ∧ col v (b v) = false)
    (Ra : ∀ v ∈ R, a v ∈ R) (Rb : ∀ v ∈ R, b v ∈ R) (o : V) :
    ∀ (N : ℕ) (S : Finset V) (z : V) (d : Bool), Fintype.card V - S.card = N → S ⊆ R →
      AP col false o z d S.val → o ∈ S → z ∈ S →
      (d = true → (∀ v ∈ S, v ≠ z → a v ∈ S ∧ a v ≠ z) ∧ (∀ v ∈ S, v ≠ o → b v ∈ S ∧ b v ≠ o)) →
      (d = false → (∀ v ∈ S, a v ∈ S) ∧ o ≠ z ∧
        (∀ v ∈ S, v ≠ o → v ≠ z → b v ∈ S ∧ b v ≠ o ∧ b v ≠ z)) →
      ∃ T : Finset V, T ⊆ R ∧ o ∈ T ∧ IsCyc col T.val ∧ (∀ v ∈ T, a v ∈ T) ∧ (∀ v ∈ T, b v ∈ T) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S z d hN hSR hP ho hz h1 h2
  have step : ∀ w, w ∉ S → w ∈ R → Fintype.card V - (insert w S).card < N ∧ insert w S ⊆ R := by
    intro w hw hwR
    have h5 := Finset.card_le_univ (insert w S)
    rw [Finset.card_insert_of_notMem hw] at *
    exact ⟨by omega, Finset.insert_subset hwR hSR⟩
  have ext : ∀ w, w ∉ S → col z w = d → AP col false o w (!d) (insert w S).val := by
    intro w hw hc
    refine (hP.app hc (AP.single' w rfl)).congr ?_
    rw [Finset.insert_val_of_notMem hw, ← Multiset.singleton_add, add_comm]
  cases d
  · obtain ⟨h3, h4, h5⟩ := h2 rfl
    obtain ⟨c1, c2⟩ := cb z (hSR hz)
    by_cases hw : b z = o
    · refine ⟨S, hSR, ho, ⟨o, z, false, hP, by rw [← hw]; exact c2⟩, h3, fun v hv => ?_⟩
      by_cases hvz : v = z
      · subst hvz; rwa [hw]
      · by_cases hvo : v = o
        · subst hvo; rw [← hw, hb]; exact hz
        · exact (h5 v hv hvo hvz).1
    · have hwS : b z ∉ S := fun h => (h5 _ h hw c1).2.2 (hb z)
      obtain ⟨s1, s2⟩ := step _ hwS (Rb z (hSR hz))
      refine ih _ s1 (insert (b z) S) (b z) true rfl s2 (ext _ hwS c2)
        (Finset.mem_insert_of_mem ho) (Finset.mem_insert_self _ _) (fun _ => ⟨?_, ?_⟩) (by simp)
      · intro v hv hvw
        rcases Finset.mem_insert.mp hv with h | hv
        · exact absurd h hvw
        · exact ⟨Finset.mem_insert_of_mem (h3 v hv), fun h => hwS (h ▸ h3 v hv)⟩
      · intro v hv hvo
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [hb]; exact ⟨Finset.mem_insert_of_mem hz, h4.symm⟩
        · by_cases hvz : v = z
          · subst hvz; exact ⟨Finset.mem_insert_self _ _, hw⟩
          · exact ⟨Finset.mem_insert_of_mem (h5 v hv hvo hvz).1, (h5 v hv hvo hvz).2.1⟩
  · obtain ⟨h3, h4⟩ := h1 rfl
    obtain ⟨c1, c2⟩ := ca z (hSR hz)
    have hwS : a z ∉ S := fun h => (h3 _ h c1).2 (ha z)
    obtain ⟨s1, s2⟩ := step _ hwS (Ra z (hSR hz))
    refine ih _ s1 (insert (a z) S) (a z) false rfl s2 (ext _ hwS c2)
      (Finset.mem_insert_of_mem ho) (Finset.mem_insert_self _ _) (by simp)
      (fun _ => ⟨?_, fun h => hwS (h ▸ ho), ?_⟩)
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [ha]; exact Finset.mem_insert_of_mem hz
      · by_cases hvz : v = z
        · subst hvz; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (h3 v hv hvz).1
    · intro v hv hvo hvw
      rcases Finset.mem_insert.mp hv with h | hv
      · exact absurd h hvw
      · exact ⟨Finset.mem_insert_of_mem (h4 v hv hvo).1, (h4 v hv hvo).2,
          fun h => hwS (h ▸ (h4 v hv hvo).1)⟩

lemma cycles_exist {a b : V → V}
    (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v) :
    ∀ (N : ℕ) (R : Finset V), R.card = N →
    (∀ v ∈ R, a v ≠ v ∧ col v (a v) = true) → (∀ v ∈ R, b v ≠ v ∧ col v (b v) = false) →
    (∀ v ∈ R, a v ∈ R) → (∀ v ∈ R, b v ∈ R) →
    ∃ (s : Finset ℕ) (C : ℕ → Multiset V), (∀ i ∈ s, IsCyc col (C i)) ∧ ∑ i ∈ s, C i = R.val := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro R hN ca cb Ra Rb
  rcases R.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact ⟨∅, fun _ => 0, by simp, by simp⟩
  · obtain ⟨T, hTR, hoT, hT, Ta, Tb⟩ := grow_cycle ha hb ca cb Ra Rb o _ {o} o true rfl
      (by simpa using ho) (AP.single' o rfl) (by simp) (by simp)
      (fun _ => ⟨by simp, by simp⟩) (by simp)
    have hd : ∀ c : V → V, (∀ v, c (c v) = v) → (∀ v ∈ R, c v ∈ R) → (∀ v ∈ T, c v ∈ T) →
        ∀ v ∈ R \ T, c v ∈ R \ T := by
      intro c h1 h2 h3 v hv
      rw [Finset.mem_sdiff] at *
      exact ⟨h2 v hv.1, fun h => hv.2 (by rw [← h1 v]; exact h3 _ h)⟩
    have hsub : ∀ v ∈ R \ T, v ∈ R := fun v hv => (Finset.mem_sdiff.mp hv).1
    obtain ⟨s, C, h1, h2⟩ := ih (R \ T).card (by
        rw [← hN]
        exact Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
          ⟨o, ho, fun h => (Finset.mem_sdiff.mp h).2 hoT⟩)) (R \ T) rfl
      (fun v hv => ca v (hsub v hv)) (fun v hv => cb v (hsub v hv))
      (hd a ha Ra Ta) (hd b hb Rb Tb)
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
    refine ⟨insert i s, Function.update C i T.val, fun j hj => ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; rw [Function.update_self]; exact hT
      · rw [Function.update_of_ne hji]
        exact h1 j ((Finset.mem_insert.mp hj).resolve_left hji)
    · rw [Finset.sum_insert hi, Function.update_self, Finset.sum_congr rfl
        (fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ C), h2, Finset.sdiff_val,
        add_tsub_cancel_of_le (Finset.val_le_iff.mpr hTR)]

lemma cover_exists {x y : V} {a b : V → V}
    (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b v) = v) (hay : a y = y) (hbx : b x = x)
    (ca : ∀ v, v ≠ y → a v ≠ v ∧ col v (a v) = true)
    (cb : ∀ v, v ≠ x → b v ≠ v ∧ col v (b v) = false) :
    ∃ s C, Cover col x y Finset.univ.val s C := by
  have ha' : ∀ v, a v = v → v = y := fun v h => by
    by_contra hv; exact (ca v hv).1 h
  have hb' : ∀ v, b v = v → v = x := fun v h => by
    by_contra hv; exact (cb v hv).1 h
  obtain ⟨T, hT, Ta, Tb⟩ := grow_path (x := x) (y := y) ha hb ha' hb'
    (fun v h => (ca v (fun hv => h (by rw [hv, hay]))).2)
    (fun v h => (cb v (fun hv => h (by rw [hv, hbx]))).2)
    _ {x} x true rfl (AP.single' x rfl) (by simp) (by simp) (by simp [hbx]) (by simp) (by simp)
  have hxT : x ∈ T.val := by
    obtain ⟨k, g, g0, _, hS, _, _⟩ := AP_fun hT
    rw [hS, seg_split g 0 1 1 k (k + 1) (by omega) (by norm_num), seg_one, g0]; simp
  have hyT : y ∈ T.val := by
    obtain ⟨k, g, _, gk, hS, _, _⟩ := AP_fun hT
    rw [hS, seg, zero_add, gk]; simp
  have hd : ∀ c : V → V, (∀ v, c (c v) = v) → (∀ v ∈ T, c v ∈ T) → ∀ v ∈ Tᶜ, c v ∈ Tᶜ := by
    intro c h1 h3 v hv
    rw [Finset.mem_compl] at *
    exact fun h => hv (by rw [← h1 v]; exact h3 _ h)
  obtain ⟨s, C, h1, h2⟩ := cycles_exist ha hb _ Tᶜ rfl
    (fun v hv => ca v fun h => (Finset.mem_compl.mp hv) (h ▸ hyT))
    (fun v hv => cb v fun h => (Finset.mem_compl.mp hv) (h ▸ hxT)) (hd a ha Ta) (hd b hb Tb)
  refine ⟨s, C, h1, false, true, T.val, hT, ?_⟩
  rw [h2, Finset.compl_eq_univ_sdiff, Finset.sdiff_val,
    add_tsub_cancel_of_le (Finset.val_le_iff.mpr (Finset.subset_univ T))]

end cover
section matching
open Finset

/-- The counting argument behind Lemma 1. -/
lemma no_viol {V ι : Type} [Fintype V] [DecidableEq V] (R : SimpleGraph V) [DecidableRel R.Adj]
    {n : ℕ} (hn : 1 ≤ n) (hV : Fintype.card V = 2 * n + 1) (hdeg : ∀ v, #{w | R.Adj v w} = n)
    (T : Finset V) {y : V} (hy : y ∈ T) (I : Finset ι) (K : ι → Finset V)
    (hne : ∀ i ∈ I, (K i).Nonempty) (hKT : ∀ i ∈ I, ∀ v ∈ K i, v ∉ T)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (hcl : ∀ i ∈ I, ∀ v ∈ K i, ∀ w, R.Adj v w → w ∈ K i ∨ w ∈ T) (hI : #T + 1 ≤ #I) : False := by
  classical
  set e : V → ℕ := fun v => #{w ∈ T | R.Adj v w} with he
  have total : ∑ i ∈ I, ∑ v ∈ K i, e v ≤ n * #T := by
    rw [← Finset.sum_biUnion hdis]
    calc ∑ v ∈ I.biUnion K, e v ≤ ∑ v, e v :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ t ∈ T, #{v | R.Adj v t} :=
          Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := T) R.Adj
      _ = ∑ t ∈ T, n := Finset.sum_congr rfl fun t _ => by
          rw [← hdeg t]; congr 1; ext v; simp [R.adj_comm]
      _ = n * #T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have small : ∀ i ∈ I, #(K i) ≤ n → n ≤ ∑ v ∈ K i, e v := by
    intro i hi hc
    have h1 : ∀ v ∈ K i, n + 1 - #(K i) ≤ e v := by
      intro v hv
      have h2 : ({w | R.Adj v w} : Finset V) ⊆ (K i).erase v ∪ {w ∈ T | R.Adj v w} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
        rcases hcl i hi v hv w hw.2 with h | h
        · exact Or.inl ⟨hw.2.ne', h⟩
        · exact Or.inr ⟨h, hw.2⟩
      have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
      rw [hdeg, Finset.card_erase_of_mem hv] at h3
      have := Finset.card_pos.mpr (hne i hi)
      simp only [he]; omega
    have h2 := Finset.card_nsmul_le_sum (K i) e _ h1
    rw [smul_eq_mul] at h2
    have h3 := Finset.card_pos.mpr (hne i hi)
    obtain ⟨c, hc'⟩ : ∃ c, n + 1 = #(K i) + c := ⟨n + 1 - #(K i), by omega⟩
    rw [hc', Nat.add_sub_cancel_left] at h2
    have hc1 : 1 ≤ c := by omega
    nlinarith
  by_cases hbig : ∃ i ∈ I, n < #(K i)
  · obtain ⟨i, hi, hib⟩ := hbig
    have h1 : ∀ j ∈ I.erase i, n ≤ ∑ v ∈ K j, e v := by
      intro j hj
      rw [Finset.mem_erase] at hj
      refine small j hj.2 ?_
      have := Finset.card_le_univ (K i ∪ K j)
      rw [Finset.card_union_of_disjoint (hdis i hi j hj.2 hj.1.symm), hV] at this
      omega
    have h2 := Finset.card_nsmul_le_sum _ _ _ h1
    rw [smul_eq_mul, Finset.card_erase_of_mem hi] at h2
    have h3 : 1 ≤ ∑ v ∈ K i, e v := by
      have : ¬ Disjoint (K i) ({w | R.Adj y w} : Finset V) := by
        intro hd
        have hyn : y ∉ K i ∪ ({w | R.Adj y w} : Finset V) := by
          rw [Finset.mem_union]; rintro (h | h)
          · exact hKT i hi y h hy
          · simp at h
        have h5 := Finset.card_le_univ (insert y (K i ∪ ({w | R.Adj y w} : Finset V)))
        rw [Finset.card_insert_of_notMem hyn, Finset.card_union_of_disjoint hd, hdeg, hV] at h5
        omega
      rw [Finset.not_disjoint_iff] at this
      obtain ⟨v, hv, hv2⟩ := this
      have h4 : 1 ≤ e v := by
        refine Finset.card_pos.mpr ⟨y, ?_⟩
        rw [Finset.mem_filter] at *
        exact ⟨hy, hv2.2.symm⟩
      exact h4.trans (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) hv)
    rw [← Finset.add_sum_erase I _ hi] at total
    have h6 : #T * n ≤ (#I - 1) * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  · push Not at hbig
    have h2 := Finset.card_nsmul_le_sum I _ _ fun i hi => small i hi (hbig i hi)
    rw [smul_eq_mul] at h2
    have h6 : (#T + 1) * n ≤ #I * n := Nat.mul_le_mul_right n hI
    nlinarith

/-- An `n`-regular graph on `2n+1` vertices has a perfect matching of the complement of any
vertex. -/
lemma near_matching {V : Type} [Fintype V] [DecidableEq V] (R : SimpleGraph V) [DecidableRel R.Adj]
    {n : ℕ} (hn : 1 ≤ n) (hV : Fintype.card V = 2 * n + 1) (hdeg : ∀ v, #{w | R.Adj v w} = n)
    (y : V) : ∃ a : V → V, (∀ v, a (a v) = v) ∧ a y = y ∧ ∀ v, v ≠ y → R.Adj v (a v) := by
  classical
  let H : SimpleGraph {v : V // v ≠ y} := R.comap Subtype.val
  have hM : ∃ M : H.Subgraph, M.IsPerfectMatching := by
    rw [SimpleGraph.tutte]
    intro u hu
    unfold SimpleGraph.IsTutteViolator at hu
    set D := ((⊤ : H.Subgraph).deleteVerts u) with hD
    have hDv : ∀ v, v ∈ D.verts ↔ v ∉ u := by intro v; simp [hD]
    -- parity
    have hodd := SimpleGraph.odd_ncard_oddComponents (G := D.coe)
    have hcW : Nat.card {v : V // v ≠ y} = 2 * n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hV]; simp
    have hcD : Nat.card D.verts + u.ncard = 2 * n := by
      rw [Nat.card_coe_set_eq, ← hcW]
      have : D.verts = uᶜ := by ext v; simp [hDv]
      rw [this, add_comm]; exact Set.ncard_add_ncard_compl u
    have hge : u.ncard + 2 ≤ D.coe.oddComponents.ncard := by
      by_contra hlt
      have h1 : D.coe.oddComponents.ncard = u.ncard + 1 := by omega
      rw [h1, Nat.odd_iff, Nat.odd_iff] at hodd
      omega
    -- translation to `V`
    let ι : D.verts → V := fun v => v.1.1
    have hι : Function.Injective ι := fun a b h => Subtype.ext (Subtype.ext h)
    let T : Finset V := insert y (u.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hTc : #T = u.ncard + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Set.ncard_eq_toFinset_card']
    have hTm : ∀ v : {v : V // v ≠ y}, v.1 ∈ T ↔ v ∈ u := by
      intro v
      simp only [T, Finset.mem_insert, Finset.mem_map, Set.mem_toFinset, Function.Embedding.coeFn_mk]
      constructor
      · rintro (h | ⟨w, hw, h⟩)
        · exact absurd h v.2
        · rwa [← Subtype.ext h]
      · intro h; exact Or.inr ⟨v, h, rfl⟩
    have hfin : D.coe.oddComponents.Finite := Set.toFinite _
    refine no_viol R hn hV hdeg T (y := y) (Finset.mem_insert_self _ _) hfin.toFinset
      (fun c => univ.filter (fun v => ∃ w : D.verts, w ∈ c.supp ∧ ι w = v)) ?_ ?_ ?_ ?_ ?_
    · intro c _
      obtain ⟨w, hw⟩ := c.nonempty_supp
      exact ⟨ι w, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hw, rfl⟩⟩
    · intro c _ v hv hvT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact (hDv w.1).mp w.2 ((hTm w.1).mp hvT)
    · intro c _ c' _ hcc
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      obtain ⟨w, hw, rfl⟩ := hv
      obtain ⟨w', hw', h⟩ := hv'
      have := hι h
      subst this
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw hw'
      exact hcc (hw.symm.trans hw')
    · intro c _ v hv z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨w, hw, rfl⟩ := hv
      by_cases hzT : z ∈ T
      · exact Or.inr hzT
      left
      have hzy : z ≠ y := fun h => hzT (h ▸ Finset.mem_insert_self _ _)
      have hzD : (⟨z, hzy⟩ : {v : V // v ≠ y}) ∈ D.verts := (hDv _).mpr fun h => hzT ((hTm _).mpr h)
      refine ⟨⟨⟨z, hzy⟩, hzD⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw ⊢
      rw [← hw]
      refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.Subgraph.coe_adj]
      refine SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨trivial, (hDv _).mp hzD, trivial, (hDv _).mp w.2, ?_⟩
      exact hz.symm
    · rw [hTc, ← Set.ncard_eq_toFinset_card _ hfin]; omega
  obtain ⟨M, hM⟩ := hM
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose g hg hg' using hM
  refine ⟨fun v => if h : v ≠ y then (g ⟨v, h⟩).1 else y, ?_, by simp, ?_⟩
  · intro v
    by_cases h : v = y
    · subst h; simp
    · have h1 := (g ⟨v, h⟩).2
      have h2 : g (g ⟨v, h⟩) = ⟨v, h⟩ := (hg' _ _ (hg ⟨v, h⟩).symm).symm
      simp only [ne_eq, h, not_false_eq_true, dite_true, h1]
      exact congrArg Subtype.val h2
  · intro v h
    simp only [ne_eq, h, not_false_eq_true, dite_true]
    exact M.adj_sub (hg ⟨v, h⟩)

end matching

section final
open Finset

lemma walk_of_AP {V : Type} (R : SimpleGraph V) [DecidableRel R.Adj] {c d : Bool} {u v : V}
    {S : Multiset V} (h : AP (fun a b => decide (R.Adj a b)) c u v d S) (hS : S.Nodup) :
    ∃ w : (⊤ : SimpleGraph V).Walk u v, (w.support : Multiset V) = S ∧ IsAlternating R w.support ∧
      ∀ h : 1 < w.support.length,
        (R.Adj (w.support[0]'(by omega)) (w.support[1]'h) ↔ c = false) := by
  induction h with
  | single c u =>
    refine ⟨SimpleGraph.Walk.nil, by simp, fun i h => by simp at h, fun h => by simp at h⟩
  | cons c u w v d S h1 h2 ih =>
    rw [Multiset.singleton_add, Multiset.nodup_cons] at hS
    obtain ⟨q, q1, q2, q3⟩ := ih hS.2
    have hw : w ∈ S := by rw [← q1]; simp
    have huw : u ≠ w := fun h => hS.1 (h ▸ hw)
    have h0 : ∀ h : 0 < q.support.length, q.support[0]'h = w := by
      intro h
      cases q <;> simp
    have hc : R.Adj u w ↔ c = false := by
      cases c <;> simpa using h1
    refine ⟨SimpleGraph.Walk.cons (by simpa using huw) q, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_cons, ← Multiset.cons_coe, q1, Multiset.singleton_add]
    · intro i hi
      simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hi
      cases i with
      | zero =>
        have h3 := q3 (by omega)
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ,
          zero_add] at h3 ⊢
        rw [h3, h0, hc]; cases c <;> simp
      | succ i =>
        have h3 := q2 i (by omega)
        simpa only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ] using h3
    · intro h
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [h0]; exact hc

theorem solution : Statement := by
  classical
  intro n R hR x y hxy
  have hV : Fintype.card (Fin (2 * n + 1)) = 2 * n + 1 := Fintype.card_fin _
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    exact hxy (Subsingleton.elim (α := Fin 1) x y)
  have deg : ∀ (G : SimpleGraph (Fin (2 * n + 1))) (v), (G.neighborSet v).ncard = n →
      #{w | G.Adj v w} = n := by
    intro G v h
    refine Eq.trans ?_ h; rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  have dR : ∀ v, #{w | R.Adj v w} = n := fun v => by convert deg R v (hR v).1
  have dB : ∀ v, #{w | Rᶜ.Adj v w} = n := fun v => by convert deg Rᶜ v (hR v).2
  obtain ⟨a, a1, a2, a3⟩ := near_matching R hn hV dR y
  obtain ⟨b, b1, b2, b3⟩ := near_matching Rᶜ hn hV dB x
  set col : Fin (2 * n + 1) → Fin (2 * n + 1) → Bool := fun u v => decide (R.Adj u v) with hcol
  have symm : ∀ u v, col u v = col v u := fun u v => by simp [hcol, R.adj_comm]
  have hex := cover_exists (col := col) (x := x) (y := y) a1 b1 a2 b2
    (fun v hv => ⟨(a3 v hv).ne', by simpa [hcol] using a3 v hv⟩)
    (fun v hv => ⟨(b3 v hv).ne', by
      have := b3 v hv
      rw [SimpleGraph.compl_adj] at this
      simpa [hcol] using this.2⟩)
  have reg : ∀ v c, cnt col v c (Finset.univ : Finset (Fin (2 * n + 1))).val =
      n + dl (col v v) c := by
    intro v c
    have h1 : cnt col v c (Finset.univ : Finset (Fin (2 * n + 1))).val = #{w | col v w = c} := by
      rw [cnt, Multiset.countP_eq_card_filter]; rfl
    rw [h1]
    cases c
    · have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n + 1))))
        (fun w => R.Adj v w)
      rw [dR, Finset.card_univ, hV] at h2
      have h3 : #{w | col v w = false} = #{w | ¬ R.Adj v w} := 
        congrArg _ (Finset.filter_congr fun w _ => by simp [hcol])
      rw [h3]
      have h4 : dl (col v v) false = 1 := by simp [dl, hcol]
      rw [h4]; omega
    · have h3 : #{w | col v w = true} = #{w | R.Adj v w} := 
        congrArg _ (Finset.filter_congr fun w _ => by simp [hcol])
      rw [h3, dR]
      have h4 : dl (col v v) true = 0 := by simp [dl, hcol]
      rw [h4, add_zero]
  obtain ⟨c, d, h⟩ := cover_min symm reg (by simp) hxy hex
  obtain ⟨w, w1, w2, _⟩ := walk_of_AP R h Finset.univ.nodup
  refine ⟨w, fun v => ?_, w2⟩
  rw [← Multiset.coe_count, w1]
  exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ v)

end final
end Swarm
