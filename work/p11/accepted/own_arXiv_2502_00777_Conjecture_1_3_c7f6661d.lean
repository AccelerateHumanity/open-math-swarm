import Mathlib

/-!
Hart and Rowley, "A note on involution prefixes in Coxeter groups" (arXiv:2502.00777),
Conjecture 1.3, is false: `H₃` (rank 3) has an element of involution length 4, and `F₄` (rank 4)
has an element of involution length 5.

The hypothesis of Conjecture 1.3 is Conjecture 1.2, which is proved here for all Coxeter groups
(`ancestorProperty`).  A Lean proof of Conjecture 1.2 for finite groups was published earlier in
the repository lefttosolve2/open-math-agents (pull request 164394, statement credited there to
Sudharsan Rajendiran), following an argument of Gaetz and Gao; the proof below was written
separately but uses the same main idea (Demazure operators and complementation in Bruhat order).
-/

namespace Swarm

open CoxeterSystem

section Definitions

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `u` is a prefix of `w`: there is `v` with `w = u v` and `ℓ(w) = ℓ(u) + ℓ(v)`. -/
def IsPrefix (cs : CoxeterSystem M W) (u w : W) : Prop :=
  ∃ v : W, w = u * v ∧ cs.length w = cs.length u + cs.length v

/-- `IP(w)`: the set of prefixes of `w` which are involutions (elements of order exactly `2`). -/
def involutionPrefixes (cs : CoxeterSystem M W) (w : W) : Set W :=
  {u | IsPrefix cs u w ∧ orderOf u = 2}

/-- `A(w)`: the set of ancestors of `w`, i.e. the involution prefixes of `w` of maximal length. -/
def ancestors (cs : CoxeterSystem M W) (w : W) : Set W :=
  {u | u ∈ involutionPrefixes cs w ∧ ∀ v ∈ involutionPrefixes cs w, cs.length v ≤ cs.length u}

/-- `w` has the ancestor property if `A(w)` has exactly one element. -/
def HasAncestorProperty (cs : CoxeterSystem M W) (w : W) : Prop :=
  ∃! a : W, a ∈ ancestors cs w

/-- `IsAncestorDecomposition cs w [a₁, …, a_k]` says that `w = a₁ ⋯ a_k` and that
`a_i` is the ancestor of `a_i ⋯ a_k` for every `i`; the empty list decomposes `1`. -/
inductive IsAncestorDecomposition (cs : CoxeterSystem M W) : W → List W → Prop
  | nil : IsAncestorDecomposition cs 1 []
  | cons (a w : W) (l : List W) (hne : a * w ≠ 1) (ha : a ∈ ancestors cs (a * w))
      (hl : IsAncestorDecomposition cs w l) : IsAncestorDecomposition cs (a * w) (a :: l)

/-- `k` is the involution length of `w`: the number of factors of the ancestor decomposition
of `w`.  (When the ancestor property holds, there is exactly one such `k` for each `w`; see
`existsUnique_involutionLength` below.) -/
def IsInvolutionLength (cs : CoxeterSystem M W) (w : W) (k : ℕ) : Prop :=
  ∃ l : List W, IsAncestorDecomposition cs w l ∧ l.length = k

end Definitions

/-- Conjecture 1.2 of arXiv:2502.00777 (the Ancestor Conjecture): every finite Coxeter group has
the ancestor property, i.e. every non-identity element has the ancestor property. -/
def AncestorConjecture : Prop :=
  ∀ (B W : Type) [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    ∀ w : W, w ≠ 1 → HasAncestorProperty cs w

/-- Conjecture 1.3 of S. B. Hart and P. J. Rowley, "A note on involution prefixes in Coxeter
groups" (arXiv:2502.00777): Suppose Conjecture 1.2 holds, and let `W` be a finite Coxeter group.
For each `w ∈ W`, the involution length of `w` is at most the rank of `W`. -/
def Statement : Prop :=
  AncestorConjecture →
    ∀ (B W : Type) [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
      ∀ (w : W) (k : ℕ), IsInvolutionLength cs w k → k ≤ Nat.card B

/-! ### The strong exchange property -/

section General

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open Classical in
/-- The simple reflection `s i` acting on pairs (group element, parity). -/
noncomputable def sigmaFun (i : B) (p : W × ZMod 2) : W × ZMod 2 :=
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

lemma z2 (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma sigmaFun_invol (i : B) : Function.Involutive (sigmaFun cs i) := by
  classical
  rintro ⟨t, e⟩
  have h : cs.simple i * t * cs.simple i = cs.simple i ↔ t = cs.simple i := by
    constructor
    · intro h
      have h' := congrArg (fun x => cs.simple i * x * cs.simple i) h
      simpa [mul_assoc] using h'
    · rintro rfl; simp
  refine Prod.ext ?_ ?_
  · simp [sigmaFun, mul_assoc]
  · have key : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) →
        (e + if Q then (1 : ZMod 2) else 0) + (if P then 1 else 0) = e := by
      intro P Q _ _ hPQ
      by_cases hQ : Q
      · simp [hPQ, hQ, add_assoc, z2]
      · simp [hPQ, hQ]
    exact key _ _ h

/-- The permutation given by `sigmaFun`. -/
noncomputable def sigma (i : B) : Equiv.Perm (W × ZMod 2) := (sigmaFun_invol cs i).toPerm

lemma sigma_apply (i : B) (p : W × ZMod 2) : sigma cs i p = sigmaFun cs i p := rfl

open Classical in
lemma sigma_pow (i j : B) (k : ℕ) (t : W) (e : ZMod 2) :
    ((sigma cs i * sigma cs j) ^ k) (t, e) =
      ((cs.simple i * cs.simple j) ^ k * t * ((cs.simple i * cs.simple j) ^ k)⁻¹,
        e + ∑ n ∈ Finset.range (2 * k),
          if t = cs.simple j * (cs.simple i * cs.simple j) ^ n then (1 : ZMod 2) else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, sigma_apply, sigma_apply]
    set a := cs.simple i with ha
    set b := cs.simple j with hb
    have haa : a * a = 1 := cs.simple_mul_simple_self i
    have hbb : b * b = 1 := cs.simple_mul_simple_self j
    have hai : a⁻¹ = a := cs.inv_simple i
    have hbi : b⁻¹ = b := cs.inv_simple j
    have hinv : ∀ n : ℕ, ((a * b) ^ n)⁻¹ * b = b * (a * b) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_inv_rev, mul_assoc]
        have : (a * b)⁻¹ * b = b * (a * b) := by rw [mul_inv_rev, hai, hbi, mul_assoc]
        rw [this, ← mul_assoc, ihn, mul_assoc]
        rw [← pow_succ, ← pow_succ']
    have h1 : (a * b) ^ k * t * ((a * b) ^ k)⁻¹ = b ↔ t = b * (a * b) ^ (2 * k) := by
      rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, ← mul_assoc, hinv, mul_assoc,
        ← pow_add, ← two_mul]
    have h2 : b * ((a * b) ^ k * t * ((a * b) ^ k)⁻¹) * b = a ↔ t = b * (a * b) ^ (2 * k + 1) := by
      have e0 : ∀ x : W, b * x * b = a ↔ x = b * (a * b) := by
        intro x
        constructor
        · rintro h; rw [← h, mul_assoc, mul_assoc, hbb, mul_one, ← mul_assoc, hbb, one_mul]
        · rintro rfl; rw [← mul_assoc, hbb, one_mul, mul_assoc, hbb, mul_one]
      rw [e0, mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, mul_assoc, ← mul_assoc _ b, hinv,
        mul_assoc, ← pow_succ', ← pow_add]
      ring_nf
    simp only [sigmaFun, ← ha, ← hb, h1, h2]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    refine Prod.ext ?_ ?_
    · simp only
      rw [pow_succ', mul_inv_rev, mul_inv_rev, hai, hbi]
      simp only [mul_assoc]
    · simp only [add_assoc]

lemma sigma_liftable : M.IsLiftable (sigma cs) := by
  classical
  intro i j
  refine Equiv.ext ?_
  rintro ⟨t, e⟩
  rw [sigma_pow, cs.simple_mul_simple_pow, two_mul, Finset.sum_range_add]
  simp only [pow_add, cs.simple_mul_simple_pow, one_mul, z2]
  simp

/-- The action of `W` on pairs (group element, parity). -/
noncomputable def phi : W →* Equiv.Perm (W × ZMod 2) := cs.lift ⟨sigma cs, sigma_liftable cs⟩

lemma phi_simple (i : B) : phi cs (cs.simple i) = sigma cs i :=
  cs.lift_apply_simple (sigma_liftable cs) i

open Classical in
lemma phi_word (ω : List B) (t : W) (e : ZMod 2) :
    phi cs (cs.wordProd ω) (t, e) =
      (cs.wordProd ω * t * (cs.wordProd ω)⁻¹, e + ((cs.rightInvSeq ω).count t : ZMod 2)) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [wordProd_cons, map_mul, Equiv.Perm.mul_apply, ih, phi_simple, sigma_apply]
    have hc : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i ↔
        (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω = t := by
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    refine Prod.ext ?_ ?_
    · simp [sigmaFun, mul_assoc]
    · simp only [sigmaFun, hc, rightInvSeq, List.count_cons, beq_iff_eq]
      push_cast
      rw [add_assoc]

/-- The parity of `t` in an inversion sequence of `w`. -/
noncomputable def par (w t : W) : ZMod 2 := (phi cs w (t, 0)).2

lemma phi_apply (w t : W) (e : ZMod 2) : phi cs w (t, e) = (w * t * w⁻¹, e + par cs w t) := by
  classical
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  simp [par, phi_word]

lemma par_self {t : W} (ht : cs.IsReflection t) : par cs t t = 1 := by
  obtain ⟨u, i, rfl⟩ := ht
  set s := cs.simple i with hs
  have h1 : phi cs (u * s * u⁻¹) (u * s * u⁻¹, 0) = (u * s * u⁻¹, 1) := by
    have h2 : phi cs u⁻¹ (u * s * u⁻¹, 0) = (s, par cs u⁻¹ (u * s * u⁻¹)) := by
      rw [phi_apply]; simp [mul_assoc]
    have h3 : phi cs u (s, par cs u⁻¹ (u * s * u⁻¹)) = (u * s * u⁻¹, 0) := by
      rw [← h2, ← Equiv.Perm.mul_apply, ← map_mul]; simp
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h2, hs, phi_simple,
      sigma_apply, ← hs]
    simp only [sigmaFun, ← hs, ite_true]
    have h5 : s * s * s = s := by simp [hs]
    rw [h5]
    rw [phi_apply] at h3 ⊢
    have h4 := congrArg Prod.snd h3
    simp only at h4
    refine Prod.ext rfl ?_
    simp only
    rw [add_right_comm, h4, zero_add]
  rw [par, h1]

lemma par_mul_self {w t : W} (ht : cs.IsReflection t) : par cs (w * t) t = 1 + par cs w t := by
  have : phi cs (w * t) (t, 0) = phi cs w (phi cs t (t, 0)) := by
    rw [map_mul, Equiv.Perm.mul_apply]
  rw [par, this, phi_apply, phi_apply, par_self cs ht]
  simp

/-- Strong exchange property. -/
lemma exchange (ω : List B) {t : W} (ht : cs.IsReflection t)
    (h : cs.length (cs.wordProd ω * t) < cs.length (cs.wordProd ω)) :
    ∃ j < ω.length, cs.wordProd ω * t = cs.wordProd (ω.eraseIdx j) := by
  classical
  have key : ∀ ω' : List B, par cs (cs.wordProd ω') t = 1 → t ∈ cs.rightInvSeq ω' := by
    intro ω' h1
    by_contra hn
    rw [par, phi_word, List.count_eq_zero.mpr hn] at h1
    simp at h1
  have hmem : t ∈ cs.rightInvSeq ω := by
    apply key
    by_contra hn
    have h0 : par cs (cs.wordProd ω) t = 0 := by
      revert hn; generalize par cs (cs.wordProd ω) t = a; revert a; decide
    obtain ⟨ω', hω', he⟩ := cs.exists_isReduced (cs.wordProd ω * t)
    have h1 := par_mul_self cs (w := cs.wordProd ω) ht
    rw [h0, add_zero, he] at h1
    have h2 := (cs.isRightInversion_of_mem_rightInvSeq hω' (key ω' h1)).2
    rw [← he, mul_assoc, ht.mul_self, mul_one] at h2
    omega
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨j, by simpa using hj, ?_⟩
  rw [← cs.wordProd_mul_getD_rightInvSeq ω j, List.getD_eq_getElem _ 1 hj, he]

/-! ### Bruhat order and the lifting property -/

/-- One step of the Bruhat order. -/
def Step (u w : W) : Prop := ∃ t, cs.IsReflection t ∧ w = u * t ∧ cs.length u < cs.length w

/-- The Bruhat order. -/
def Br (u w : W) : Prop := Relation.ReflTransGen (Step cs) u w

lemma Br.rfl' (u : W) : Br cs u u := Relation.ReflTransGen.refl

variable {cs}

lemma Br.trans' {u v w : W} (h : Br cs u v) (h' : Br cs v w) : Br cs u w :=
  Relation.ReflTransGen.trans h h'

lemma Br.length_le {u w : W} (h : Br cs u w) : cs.length u ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨t, _, _, hl⟩ := hs; omega

lemma Br.eq_of_length {u w : W} (h : Br cs u w) (h' : cs.length w ≤ cs.length u) : u = w := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, hc, t, _, _, hl⟩
  · exact h.symm
  · have := Br.length_le hc; omega

lemma Br.inv' {u w : W} (h : Br cs u w) : Br cs u⁻¹ w⁻¹ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v w' _ hs ih =>
    obtain ⟨t, ht, rfl, hl⟩ := hs
    refine Relation.ReflTransGen.tail ih ⟨v * t * v⁻¹, ht.conj v, ?_, ?_⟩
    · rw [mul_inv_rev, ht.inv]; group
    · rw [cs.length_inv, cs.length_inv]; exact hl

lemma Br.one_right {z : W} (h : Br cs z 1) : z = 1 := h.eq_of_length (by simp)

lemma br_step {u t : W} (ht : cs.IsReflection t) (h : cs.length u < cs.length (u * t)) :
    Br cs u (u * t) := Relation.ReflTransGen.single ⟨t, ht, rfl, h⟩

lemma br_simple {u : W} {i : B} (h : cs.length u < cs.length (u * cs.simple i)) :
    Br cs u (u * cs.simple i) := br_step (cs.isReflection_simple i) h

lemma br_simple' {u : W} {i : B} (h : cs.length (u * cs.simple i) < cs.length u) :
    Br cs (u * cs.simple i) u := by
  have := br_simple (cs := cs) (u := u * cs.simple i) (i := i) (by simpa using h)
  simpa using this

variable (cs)

open Classical in
/-- `min(g, g s)`. -/
noncomputable def dn (i : B) (g : W) : W :=
  if cs.length (g * cs.simple i) < cs.length g then g * cs.simple i else g

open Classical in
/-- `max(g, g s)`. -/
noncomputable def up (i : B) (g : W) : W :=
  if cs.length (g * cs.simple i) < cs.length g then g else g * cs.simple i

variable {cs}

/-- The key consequence of the exchange property for covers. -/
lemma cover {u t : W} {i : B} (ht : cs.IsReflection t) (h1 : cs.length (u * t) = cs.length u + 1)
    (h2 : cs.length u < cs.length (u * cs.simple i))
    (h3 : cs.length (u * t * cs.simple i) < cs.length (u * t)) : t = cs.simple i := by
  obtain ⟨ω, hω, he⟩ := cs.exists_isReduced (u * t * cs.simple i)
  have hw : cs.wordProd (ω ++ [i]) = u * t := by
    rw [wordProd_append, ← he]; simp
  have hl : ω.length = cs.length (u * t * cs.simple i) := by rw [he, hω.eq]
  have h4 := cs.length_mul_simple (u * t) i
  obtain ⟨j, hj, hje⟩ := exchange cs (ω ++ [i]) ht (by
    rw [hw, mul_assoc, ht.mul_self, mul_one]; omega)
  rw [hw, mul_assoc, ht.mul_self, mul_one] at hje
  rw [List.length_append, List.length_singleton] at hj
  by_cases hjl : j < ω.length
  · exfalso
    rw [List.eraseIdx_append_of_lt_length hjl, wordProd_append, wordProd_singleton] at hje
    have h5 : u * cs.simple i = cs.wordProd (ω.eraseIdx j) := by rw [hje]; simp
    have h6 := cs.length_wordProd_le (ω.eraseIdx j)
    rw [← h5, List.length_eraseIdx_of_lt hjl] at h6
    omega
  · have hj' : j = ω.length := by omega
    subst hj'
    rw [List.eraseIdx_append_of_length_le le_rfl] at hje
    simp only [Nat.sub_self, List.eraseIdx_cons_zero, List.append_nil] at hje
    rw [← he] at hje
    have h7 : t * cs.simple i = 1 := by
      have := congrArg (u⁻¹ * ·) hje
      simpa [mul_assoc] using this.symm
    calc t = t * cs.simple i * cs.simple i := by simp
      _ = cs.simple i := by rw [h7, one_mul]

lemma lift_step (i : B) {u w : W} (h : Step cs u w) :
    Br cs (dn cs i u) (dn cs i w) ∧ Br cs (up cs i u) (up cs i w) := by
  obtain ⟨t, ht, rfl, hl⟩ := h
  have hstep := br_step ht hl
  have hu := cs.length_mul_simple u i
  have hw := cs.length_mul_simple (u * t) i
  have hodd : cs.length (u * t) = cs.length u + 1 ∨ cs.length u + 3 ≤ cs.length (u * t) := by
    have h1 := cs.length_mul_mod_two u t
    obtain ⟨k, hk⟩ := ht.odd_length
    omega
  have hconj : cs.length (u * cs.simple i) < cs.length (u * t * cs.simple i) →
      Br cs (u * cs.simple i) (u * t * cs.simple i) := by
    intro h
    refine Relation.ReflTransGen.single ⟨cs.simple i * t * (cs.simple i)⁻¹, ht.conj _, ?_, h⟩
    simp [mul_assoc]
  by_cases hts : t = cs.simple i
  · subst hts
    have e : u * cs.simple i * cs.simple i = u := by simp
    have n1 : ¬ cs.length (u * cs.simple i) < cs.length u := by omega
    unfold dn up
    rw [e, ite_eq_right n1, ite_eq_left hl, ite_eq_right n1, ite_eq_left hl]
    exact ⟨Br.rfl' cs _, Br.rfl' cs _⟩
  · unfold dn up
    by_cases du : cs.length (u * cs.simple i) < cs.length u <;>
      by_cases dw : cs.length (u * t * cs.simple i) < cs.length (u * t) <;>
      simp only [du, dw, ite_true, ite_false]
    · exact ⟨hconj (by omega), hstep⟩
    · exact ⟨(br_simple' du).trans' hstep, hstep.trans' (br_simple (by omega))⟩
    · rcases hodd with h | h
      · exact (hts (cover ht h (by omega) dw)).elim
      · have hb := hconj (by omega)
        exact ⟨(br_simple (by omega)).trans' hb, hb.trans' (br_simple' dw)⟩
    · exact ⟨hstep, hconj (by omega)⟩

lemma Br.dn (i : B) {u w : W} (h : Br cs u w) : Br cs (dn cs i u) (dn cs i w) := by
  induction h with
  | refl => exact Br.rfl' cs _
  | tail _ hs ih => exact ih.trans' (lift_step i hs).1

lemma Br.up (i : B) {u w : W} (h : Br cs u w) : Br cs (up cs i u) (up cs i w) := by
  induction h with
  | refl => exact Br.rfl' cs _
  | tail _ hs ih => exact ih.trans' (lift_step i hs).2

lemma dn_le (i : B) (g : W) : Br cs (Swarm.dn cs i g) g := by
  unfold Swarm.dn; split_ifs with h
  · exact br_simple' h
  · exact Br.rfl' cs _

lemma dn_le_mul (i : B) (g : W) : Br cs (Swarm.dn cs i g) (g * cs.simple i) := by
  have := cs.length_mul_simple g i
  unfold Swarm.dn; split_ifs with h
  · exact Br.rfl' cs _
  · exact br_simple (by omega)

lemma le_up (i : B) (g : W) : Br cs (g * cs.simple i) (Swarm.up cs i g) := by
  unfold Swarm.up; split_ifs with h
  · exact br_simple' h
  · exact Br.rfl' cs _

/-! ### The downward Demazure operator and the proof of Conjecture 1.2 -/

/-- For each `y` there is a monotone map `D` with `D g = min {g z⁻¹ : z ≤ y}` in Bruhat order;
the minimum is attained at some `z` with `ℓ(g) = ℓ(g z⁻¹) + ℓ(z)`. -/
lemma demazure (n : ℕ) : ∀ y : W, cs.length y = n → ∃ D : W → W,
    (∀ g h, Br cs g h → Br cs (D g) (D h)) ∧
    (∀ g z, Br cs z y → Br cs (D g) (g * z⁻¹)) ∧
    (∀ g, ∃ z, Br cs z y ∧ D g = g * z⁻¹ ∧ cs.length g = cs.length (D g) + cs.length z) := by
  induction n with
  | zero =>
    intro y hy
    rw [cs.length_eq_zero_iff] at hy
    subst hy
    refine ⟨id, fun _ _ h => h, ?_, fun g => ⟨1, Br.rfl' cs _, by simp, by simp⟩⟩
    intro g z hz
    rw [hz.one_right]; simpa using Br.rfl' cs g
  | succ n ih =>
    intro y hy
    have hy1 : y ≠ 1 := by rintro rfl; simp at hy
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hy1
    have hi' := (cs.isRightDescent_iff).1 hi
    obtain ⟨D, hmono, hmin, hatt⟩ := ih (y * cs.simple i) (by omega)
    have hdy : dn cs i y = y * cs.simple i := by unfold dn; rw [ite_eq_left (by omega)]
    have huy : up cs i (y * cs.simple i) = y := by
      unfold up
      rw [cs.simple_mul_simple_cancel_right, ite_eq_right (by omega)]
    refine ⟨fun g => D (dn cs i g), fun g h hgh => hmono _ _ (hgh.dn i), ?_, ?_⟩
    · intro g z hz
      have hz' := hz.dn i
      rw [hdy] at hz'
      unfold dn at hz'
      split_ifs at hz' with hd
      · have h1 := (hmono _ _ (dn_le_mul i g)).trans' (hmin _ _ hz')
        simpa [mul_assoc] using h1
      · exact (hmono _ _ (dn_le i g)).trans' (hmin _ _ hz')
    · intro g
      beta_reduce
      obtain ⟨z, hz, he, hl⟩ := hatt (dn cs i g)
      by_cases hd : cs.length (g * cs.simple i) < cs.length g
      · have hdg : dn cs i g = g * cs.simple i := by unfold dn; rw [ite_eq_left hd]
        have e2 : D (dn cs i g) = g * (z * cs.simple i)⁻¹ := by
          rw [he, hdg]; simp [mul_assoc]
        refine ⟨z * cs.simple i, ?_, e2, ?_⟩
        · have := (le_up i z).trans' (hz.up i)
          rwa [huy] at this
        · have h1 := cs.length_mul_simple g i
          have h2 := cs.length_mul_le (D (dn cs i g)) (z * cs.simple i)
          have h3 := cs.length_mul_le z (cs.simple i)
          rw [cs.length_simple] at h3
          have e3 : D (dn cs i g) * (z * cs.simple i) = g := by rw [e2]; group
          rw [e3] at h2
          rw [hdg] at hl h2 ⊢
          omega
      · have hdg : dn cs i g = g := by unfold dn; rw [ite_eq_right hd]
        rw [hdg] at he hl ⊢
        exact ⟨z, hz.trans' (br_simple' (by omega)), he, hl⟩

/-- Complementation. -/
lemma compl {u v c : W} (h : Br cs u v) (hl : cs.length (v * c) = cs.length v + cs.length c) :
    Br cs c (u⁻¹ * (v * c)) := by
  obtain ⟨D, -, hmin, hatt⟩ := demazure (cs := cs) _ v⁻¹ rfl
  have h1 := hmin (v * c)⁻¹ v⁻¹ (Br.rfl' cs _)
  have h2 := hmin (v * c)⁻¹ u⁻¹ h.inv'
  obtain ⟨z, hz, he, hlz⟩ := hatt (v * c)⁻¹
  have hz' := hz.length_le
  have e1 : (v * c)⁻¹ * v⁻¹⁻¹ = c⁻¹ := by group
  rw [e1] at h1
  rw [cs.length_inv] at hz' hlz
  have h3 : D (v * c)⁻¹ = c⁻¹ := h1.eq_of_length (by rw [cs.length_inv]; omega)
  rw [h3] at h2
  have := h2.inv'
  simpa [mul_assoc] using this

/-- Suffixes of `x` lying below `y` have a Bruhat maximum. -/
lemma suffix_max (x y : W) : ∃ z₀, Br cs z₀ y ∧
    cs.length x = cs.length (x * z₀⁻¹) + cs.length z₀ ∧
    ∀ z, Br cs z y → cs.length x = cs.length (x * z⁻¹) + cs.length z → Br cs z z₀ := by
  obtain ⟨D, -, hmin, hatt⟩ := demazure (cs := cs) _ y rfl
  obtain ⟨z₀, hz, he, hl⟩ := hatt x
  rw [he] at hl
  refine ⟨z₀, hz, hl, fun z hzy hzx => ?_⟩
  have h1 := hmin x z hzy
  rw [he] at h1
  have h2 := compl h1 (c := z) (by simpa using hzx)
  simpa [mul_assoc] using h2

lemma one_le (g : W) : Br cs (1 : W) g := by
  generalize hn : cs.length g = n
  induction n generalizing g with
  | zero => rw [cs.length_eq_zero_iff] at hn; subst hn; exact Br.rfl' cs _
  | succ n ih =>
    have hg : g ≠ 1 := by rintro rfl; simp at hn
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hg
    have hi' := (cs.isRightDescent_iff).1 hi
    exact (ih _ (by omega)).trans' (br_simple' (i := i) (by omega))

lemma br_of_prefix (v u : W) (h : cs.length (u * v) = cs.length u + cs.length v) :
    Br cs u (u * v) := by
  have h1' : Br cs (1 : W) v⁻¹ := one_le _
  have h2 := compl h1' (c := u⁻¹) (by
    rw [← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv]; omega)
  have := h2.inv'
  simpa using this

/-- **Conjecture 1.2 holds**, for all Coxeter groups: the ancestor property. -/
theorem ancestorProperty (cs : CoxeterSystem M W) (w : W) (hw : w ≠ 1) :
    HasAncestorProperty cs w := by
  classical
  let I : Set W := {u | cs.length w = cs.length u + cs.length (u⁻¹ * w) ∧
    cs.length w = cs.length u + cs.length (u * w)}
  let S : Set W := {g | ∀ u ∈ I, Br cs u g}
  have hIinv : ∀ u ∈ I, u⁻¹ ∈ I := by
    rintro u ⟨h1, h2⟩
    exact ⟨by rw [inv_inv, cs.length_inv]; exact h2, by rw [cs.length_inv]; exact h1⟩
  have hSinv : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg u hu
    have := (hg _ (hIinv u hu)).inv'
    simpa using this
  have hwS : w ∈ S := by
    rintro u ⟨h1, -⟩
    have := br_of_prefix (cs := cs) (u⁻¹ * w) u (by simpa using h1)
    simpa using this
  have hex : ∃ n, ∃ g ∈ S, cs.length g = n := ⟨_, w, hwS, rfl⟩
  obtain ⟨g, hgS, hgn⟩ := Nat.find_spec hex
  have hmin : ∀ g' ∈ S, cs.length g ≤ cs.length g' := by
    intro g' hg'
    rw [hgn]
    exact Nat.find_min' hex ⟨g', hg', rfl⟩
  have key : ∀ g ∈ S, (∀ g' ∈ S, cs.length g ≤ cs.length g') →
      cs.length w = cs.length g + cs.length (g * w) := by
    intro g hg hm
    obtain ⟨z₀, hz, hl, hmax⟩ := suffix_max (cs := cs) w⁻¹ g
    have hconv : ∀ z : W, cs.length (w⁻¹ * z⁻¹) = cs.length (z * w) := by
      intro z; rw [← mul_inv_rev, cs.length_inv]
    have hzS : z₀ ∈ S := by
      intro u hu
      refine hmax u (hg u hu) ?_
      rw [hconv, cs.length_inv]; have := hu.2; omega
    have : z₀ = g := hz.eq_of_length (hm _ hzS)
    subst this
    rw [hconv, cs.length_inv] at hl; omega
  have h2 := key g hgS hmin
  have h1 := key g⁻¹ (hSinv g hgS) (by intro g' hg'; rw [cs.length_inv]; exact hmin g' hg')
  rw [cs.length_inv] at h1
  have hgI : g ∈ I := ⟨h1, h2⟩
  have hgg : g⁻¹ = g := (hgS _ (hIinv g hgI)).eq_of_length (by rw [cs.length_inv])
  have toI : ∀ u, u⁻¹ = u → IsPrefix cs u w → u ∈ I := by
    rintro u hu ⟨v, rfl, hl⟩
    have h : cs.length (u * v) = cs.length u + cs.length (u⁻¹ * (u * v)) := by simpa using hl
    exact ⟨h, by rw [hu] at h; exact h⟩
  have invol : ∀ u ∈ involutionPrefixes cs w, u ∈ I := by
    rintro u ⟨hp, ho⟩
    refine toI u ?_ hp
    have := pow_orderOf_eq_one u
    rw [ho, pow_two] at this
    exact inv_eq_of_mul_eq_one_right this
  have hg1 : g ≠ 1 := by
    rintro rfl
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
    have hi' := (cs.isLeftDescent_iff).1 hi
    have hsI : cs.simple i ∈ I := by
      constructor
      · rw [cs.inv_simple, cs.length_simple]; omega
      · rw [cs.length_simple]; omega
    have := (hgS _ hsI).length_le
    simp at this
  have hgP : g ∈ involutionPrefixes cs w := by
    refine ⟨⟨g⁻¹ * w, by simp, h1⟩, ?_⟩
    refine orderOf_eq_prime ?_ hg1
    rw [pow_two]; nth_rw 1 [← hgg]; simp
  refine ⟨g, ⟨hgP, fun v hv => (hgS v (invol v hv)).length_le⟩, ?_⟩
  rintro u ⟨hu, hum⟩
  exact (hgS u (invol u hu)).eq_of_length (hum g hgP)

theorem ancestorConjecture_true : AncestorConjecture :=
  fun _ _ _ _ _ cs w hw => ancestorProperty cs w hw

/-- Sanity check: the involution length is well defined. -/
theorem existsUnique_involutionLength (cs : CoxeterSystem M W) (w : W) :
    ∃! k, IsInvolutionLength cs w k := by
  have hfac : ∀ a w : W, a ∈ ancestors cs (a * w) → cs.length w < cs.length (a * w) := by
    rintro a w ⟨⟨⟨v, hv, hl⟩, ho⟩, -⟩
    have : w = v := mul_left_cancel hv
    subst this
    have h0 : cs.length a ≠ 0 := by
      rw [Ne, cs.length_eq_zero_iff]; rintro rfl; simp at ho
    omega
  have hE : ∀ n, ∀ w : W, cs.length w = n → ∃ l, IsAncestorDecomposition cs w l := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn
      by_cases hw : w = 1
      · subst hw; exact ⟨[], .nil⟩
      · obtain ⟨a, ha, -⟩ := ancestorProperty cs w hw
        obtain ⟨v, rfl⟩ : ∃ v, w = a * v := ⟨a⁻¹ * w, by simp⟩
        obtain ⟨l, hl⟩ := ih _ (hn ▸ hfac a v ha) v rfl
        exact ⟨a :: l, .cons a v l hw ha hl⟩
  have hU : ∀ (l₁ l₂ : List W) (w : W), IsAncestorDecomposition cs w l₁ →
      IsAncestorDecomposition cs w l₂ → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ w h1 h2
      cases h1
      generalize hx : (1 : W) = x at h2
      cases h2 with
      | nil => rfl
      | cons a w l hne => exact (hne hx.symm).elim
    | cons a l ih =>
      intro l₂ w h1 h2
      cases h1 with
      | cons _ v _ hne ha hl =>
        generalize hx : a * v = x at h2
        cases h2 with
        | nil => exact (hne hx).elim
        | cons a' v' l' hne' ha' hl' =>
          rw [← hx] at ha'
          have : a' = a := (ancestorProperty cs _ hne).unique ha' ha
          subst this
          have : v = v' := mul_left_cancel hx
          subst this
          rw [ih _ _ hl hl']
  obtain ⟨l, hl⟩ := hE _ w rfl
  refine ⟨l.length, ⟨l, hl, rfl⟩, ?_⟩
  rintro k ⟨l', hl', rfl⟩
  rw [hU _ _ _ hl' hl]

end General

/-! ### Computing in a finite permutation model -/

section Model

/-- A finite model of the root system of a Coxeter group: simple reflections `f i` permuting
`Fin N` (the roots), the set `neg` of negative roots and the simple roots `α i`. -/
structure RootModel {n : ℕ} (M : CoxeterMatrix (Fin n)) where
  /-- number of roots -/
  N : ℕ
  /-- simple reflections -/
  f : Fin n → Equiv.Perm (Fin N)
  /-- negative roots -/
  neg : Fin N → Bool
  /-- simple roots -/
  α : Fin n → Fin N
  invol : ∀ i x, f i (f i x) = x
  liftable : ∀ i j x, (fun y => f i (f j y))^[M i j] x = x
  hneg : ∀ i x, neg (f i x) = true → neg x = true ∨ x = α i

variable {n : ℕ} {M : CoxeterMatrix (Fin n)} (X : RootModel M)

/-- Action of a word on the roots. -/
def act (ω : List (Fin n)) (x : Fin X.N) : Fin X.N := ω.foldr (fun i y => X.f i y) x

/-- Number of positive roots made negative by a word. -/
def nInv (ω : List (Fin n)) : ℕ :=
  (Finset.univ.filter fun x => X.neg x = false ∧ X.neg (act X ω x) = true).card

/-- The word acts as an involution (or trivially). -/
def actInvol (ω : List (Fin n)) : Bool := decide (∀ x, act X ω (act X ω x) = x)

/-- Search through all reduced words `σ` of length `k` with the same action as `ω`:
no `p ++ σ.take j` longer than `m` acts as an involution. -/
def good (m : ℕ) : ℕ → List (Fin n) → List (Fin n) → Bool
  | 0, p, _ => decide (p.length ≤ m) || !actInvol X p
  | k + 1, p, ω => (decide (p.length ≤ m) || !actInvol X p) &&
      (List.finRange n).all fun i =>
        decide (k < nInv X (i :: ω)) || good m k (p ++ [i]) (i :: ω)

/-- Apply the braid relation of `i, j` at position `p` of a word, when possible. -/
def braidStep (M : CoxeterMatrix (Fin n)) (ω : List (Fin n)) (m : ℕ × Fin n × Fin n) :
    List (Fin n) :=
  if ω = ω.take m.1 ++ (braidWord M m.2.1 m.2.2 ++ ω.drop (m.1 + M m.2.1 m.2.2)) then
    ω.take m.1 ++ (braidWord M m.2.2 m.2.1 ++ ω.drop (m.1 + M m.2.1 m.2.2))
  else ω

lemma act_append (ω σ : List (Fin n)) (x : Fin X.N) :
    act X (ω ++ σ) x = act X ω (act X σ x) := by simp [act]

lemma nInv_le (ω : List (Fin n)) : nInv X ω ≤ ω.length := by
  induction ω with
  | nil =>
    simp only [nInv, act, List.foldr_nil, List.length_nil, Nat.le_zero, Finset.card_eq_zero]
    ext x; simp
  | cons i ω ih =>
    have hinj : Function.Injective (act X ω) := by
      clear ih
      induction ω with
      | nil => intro x y h; exact h
      | cons j ω ihω => intro x y h; exact ihω ((X.f j).injective h)
    have hsub : (Finset.univ.filter fun x => X.neg x = false ∧ X.neg (act X (i :: ω) x) = true) ⊆
        (Finset.univ.filter fun x => X.neg x = false ∧ X.neg (act X ω x) = true) ∪
          (Finset.univ.filter fun x => act X ω x = X.α i) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      rcases X.hneg i (act X ω x) hx.2 with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr h
    have h1 : (Finset.univ.filter fun x => act X ω x = X.α i).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hinj (ha.trans hb.symm)
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [List.length_cons]
    unfold nInv at ih ⊢
    omega

lemma nInv_congr {ω σ : List (Fin n)} (h : ∀ x, act X ω x = act X σ x) :
    nInv X ω = nInv X σ := by
  unfold nInv; simp only [h]

lemma good_head {m k : ℕ} {p ω : List (Fin n)} (h : good X m k p ω = true) (hm : m < p.length) :
    actInvol X p = false := by
  have hm' : ¬ p.length ≤ m := by omega
  cases k <;> simp [good, hm'] at h
  · exact h
  · exact h.1

lemma good_sound (m : ℕ) (σ : List (Fin n)) : ∀ (p ω : List (Fin n)),
    good X m σ.length p ω = true → (∀ x, act X σ x = act X ω x) →
    ∀ j, m < (p ++ σ.take j).length → actInvol X (p ++ σ.take j) = false := by
  induction σ with
  | nil =>
    intro p ω h _ j hj
    simp only [List.take_nil, List.append_nil] at hj ⊢
    exact good_head X h hj
  | cons i σ ih =>
    intro p ω h hact j hj
    cases j with
    | zero =>
      simp only [List.take_zero, List.append_nil] at hj ⊢
      exact good_head X h hj
    | succ j =>
      have hact' : ∀ x, act X σ x = act X (i :: ω) x := by
        intro x
        have h1 : act X (i :: ω) x = X.f i (act X ω x) := rfl
        rw [h1, ← hact x]
        exact (X.invol i _).symm
      simp only [List.length_cons, good, Bool.and_eq_true, List.all_eq_true] at h
      have h2 := h.2 i (List.mem_finRange i)
      have h3 : ¬ σ.length < nInv X (i :: ω) := by
        rw [← nInv_congr X hact']; exact not_lt.mpr (nInv_le X σ)
      simp only [h3, decide_false, Bool.false_or] at h2
      have e : p ++ (i :: σ).take (j + 1) = (p ++ [i]) ++ σ.take j := by simp
      rw [e] at hj ⊢
      exact ih _ _ h2 hact' j hj

variable {W : Type} [Group W] (cs : CoxeterSystem M W)

lemma model_liftable : M.IsLiftable X.f := by
  intro i j
  ext x
  have h := X.liftable i j x
  have e : (fun y => X.f i (X.f j y)) = ⇑(X.f i * X.f j) := rfl
  rw [e, Equiv.Perm.iterate_eq_pow] at h
  rw [h]; rfl

lemma act_eq (ω : List (Fin n)) (x : Fin X.N) :
    cs.lift ⟨X.f, model_liftable X⟩ (cs.wordProd ω) x = act X ω x := by
  induction ω with
  | nil => simp [act]
  | cons i ω ih =>
    rw [wordProd_cons, map_mul, Equiv.Perm.mul_apply, ih, cs.lift_apply_simple]
    rfl

lemma act_congr {ω σ : List (Fin n)} (h : cs.wordProd ω = cs.wordProd σ) (x : Fin X.N) :
    act X ω x = act X σ x := by rw [← act_eq X cs, h, act_eq X cs]

lemma length_eq_of_nInv {ω : List (Fin n)} (h : nInv X ω = ω.length) :
    cs.length (cs.wordProd ω) = ω.length := by
  refine le_antisymm (cs.length_wordProd_le ω) ?_
  obtain ⟨σ, hσ, he⟩ := cs.exists_isReduced (cs.wordProd ω)
  rw [← h, nInv_congr X (act_congr X cs he), he, hσ.eq]
  exact nInv_le X σ

lemma wordProd_braidStep (ω : List (Fin n)) (m : ℕ × Fin n × Fin n) :
    cs.wordProd (braidStep M ω m) = cs.wordProd ω := by
  unfold braidStep
  split_ifs with h
  · conv_rhs => rw [h]
    simp only [wordProd_append, cs.wordProd_braidWord_eq m.2.1 m.2.2]
  · rfl

lemma wordProd_braidSteps (L : List (ℕ × Fin n × Fin n)) (ω : List (Fin n)) :
    cs.wordProd (L.foldl (braidStep M) ω) = cs.wordProd ω := by
  induction L generalizing ω with
  | nil => rfl
  | cons m L ih => rw [List.foldl_cons, ih, wordProd_braidStep]

/-- A checked word splitting gives one step of the ancestor decomposition. -/
lemma decomposition_cons (p q : List (Fin n)) (l : List W) (L : List (ℕ × Fin n × Fin n))
    (hp : p ≠ []) (hred : nInv X (p ++ q) = (p ++ q).length)
    (hinv : L.foldl (braidStep M) p.reverse = p)
    (hgood : good X p.length (p ++ q).length [] (p ++ q) = true)
    (hl : IsAncestorDecomposition cs (cs.wordProd q) l) :
    IsAncestorDecomposition cs (cs.wordProd (p ++ q)) (cs.wordProd p :: l) := by
  have hlen := length_eq_of_nInv X cs hred
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp
  have h1 := cs.length_wordProd_le p
  have h2 := cs.length_wordProd_le q
  have h3 := cs.length_mul_le (cs.wordProd p) (cs.wordProd q)
  rw [← wordProd_append, hlen, List.length_append] at h3
  have hlp : cs.length (cs.wordProd p) = p.length := by omega
  have hlq : cs.length (cs.wordProd q) = q.length := by omega
  have hpp : cs.wordProd p * cs.wordProd p = 1 := by
    have := wordProd_braidSteps cs L p.reverse
    rw [hinv, wordProd_reverse] at this
    nth_rw 1 [this]; simp
  have hp1 : cs.wordProd p ≠ 1 := by
    intro h; rw [h, cs.length_one] at hlp; omega
  rw [wordProd_append]
  refine .cons _ _ _ ?_ ⟨⟨⟨_, rfl, ?_⟩, orderOf_eq_prime (by rw [pow_two, hpp]) hp1⟩, ?_⟩ hl
  · intro h
    rw [wordProd_append, h, cs.length_one, List.length_append] at hlen; omega
  · rw [← wordProd_append, hlen, hlp, hlq, List.length_append]
  · rintro v ⟨⟨u, hu, hul⟩, ho⟩
    rw [← wordProd_append] at hu hul
    obtain ⟨τ, hτ, rfl⟩ := cs.exists_isReduced v
    obtain ⟨τ', hτ', rfl⟩ := cs.exists_isReduced u
    by_contra hlt
    rw [hlp, hτ.eq] at hlt
    rw [hτ.eq, hτ'.eq, hlen, ← List.length_append (as := τ)] at hul
    rw [← wordProd_append] at hu
    rw [hul] at hgood
    have h4 := good_sound X p.length (τ ++ τ') [] (p ++ q) hgood
      (fun x => (act_congr X cs hu x).symm) τ.length (by simpa using hlt)
    have h5 : actInvol X τ = true := by
      unfold actInvol
      rw [decide_eq_true_eq]
      intro x
      have h6 := pow_orderOf_eq_one (cs.wordProd τ)
      rw [ho, pow_two, ← wordProd_append] at h6
      rw [← act_append, act_congr X cs (σ := []) (by simpa using h6)]
      rfl
    simp [h5] at h4

include cs in
/-- A group with a reduced word having every simple reflection as a right descent is finite. -/
lemma finite_of_longest (w₀ : List (Fin n)) (hred : nInv X w₀ = w₀.length)
    (L : Fin n → List (ℕ × Fin n × Fin n))
    (h : ∀ i, (L i).foldl (braidStep M) w₀ =
      ((L i).foldl (braidStep M) w₀).dropLast ++ [i] ∧
      ((L i).foldl (braidStep M) w₀).length = w₀.length) : Finite W := by
  have hlen := length_eq_of_nInv X cs hred
  have hup : ∀ i, up cs i (cs.wordProd w₀) = cs.wordProd w₀ := by
    intro i
    obtain ⟨h1, h2⟩ := h i
    have h3 := wordProd_braidSteps cs (L i) w₀
    set σ := (L i).foldl (braidStep M) w₀ with hσ
    have h4 : cs.wordProd w₀ * cs.simple i = cs.wordProd σ.dropLast := by
      rw [← h3]; nth_rw 1 [h1]; rw [wordProd_append]; simp
    have h5 := cs.length_wordProd_le σ.dropLast
    have h6 : σ.length = σ.dropLast.length + 1 := by
      nth_rw 1 [h1]; simp
    unfold up
    rw [ite_eq_left]
    rw [h4, hlen]; omega
  have hall : ∀ u : W, Br cs u (cs.wordProd w₀) := by
    intro u
    induction u using cs.simple_induction_right with
    | one => exact one_le _
    | mul_simple_right u i hu =>
      have h1 := (le_up i u).trans' (hu.up i)
      rwa [hup i] at h1
  have hfin : (Set.univ : Set W).Finite := by
    refine ((List.finite_length_le (Fin n) w₀.length).image cs.wordProd).subset ?_
    intro u _
    obtain ⟨τ, hτ, he⟩ := cs.exists_isReduced u
    refine ⟨τ, ?_, he.symm⟩
    have := (hall u).length_le
    rw [he, hτ.eq, hlen] at this
    exact this
  exact Set.finite_univ_iff.mp hfin

/-- Table lookup: the `x`-th base-`64` digit of `T`, as an element of `Fin N`. -/
def look (N : ℕ) [NeZero N] (T : ℕ) (x : Fin N) : Fin N :=
  ⟨T / 64 ^ x.val % 64 % N, Nat.mod_lt _ (NeZero.pos N)⟩

end Model

/-! ### Type H₃ -/

/-- Reflection tables of type H₃ (roots `0..14` positive, `x + 15` is minus `x`). -/
def h3Tab : Fin 3 → ℕ :=
  ![704679853694299505264608401657523236731823309950558415,
    681477150642386566269831442913036546263488781980029955,
    704282692075618206928239552698902110061021531460931840]

/-- The root system of type H₃. -/
def h3Model : RootModel CoxeterMatrix.H₃ where
  N := 30
  f i := Function.Involutive.toPerm (look 30 (h3Tab i))
    (by unfold Function.Involutive; revert i; decide +kernel)
  neg x := decide (15 ≤ x.val)
  α := ![0, 1, 2]
  invol := by decide +kernel
  liftable := by decide +kernel
  hneg := by decide +kernel

lemma h3_finite : Finite CoxeterMatrix.H₃.Group :=
  finite_of_longest h3Model CoxeterMatrix.H₃.toCoxeterSystem
    [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] (by decide +kernel)
    ![[(8, 2, 0), (6, 1, 0), (2, 2, 0), (0, 1, 0), (2, 2, 1), (6, 2, 0), (7, 1, 2), (11, 0, 1), (13, 0, 2)],
      [(11, 2, 0), (9, 1, 0), (5, 2, 0), (3, 1, 0), (5, 2, 1), (9, 2, 0), (10, 1, 2)],
      []] (by decide +kernel)

/-- In type H₃ the element with reduced word `[1, 2, 1, 2, 0, 1, 2]` has involution length 4. -/
theorem h3_involutionLength : IsInvolutionLength CoxeterMatrix.H₃.toCoxeterSystem
    (CoxeterMatrix.H₃.toCoxeterSystem.wordProd [1, 2, 1, 2, 0, 1, 2]) 4 := by
  refine ⟨[[1, 2, 1], [2, 0], [1], [2]].map CoxeterMatrix.H₃.toCoxeterSystem.wordProd, ?_, rfl⟩
  refine decomposition_cons h3Model _ [1, 2, 1] [2, 0, 1, 2] _ [] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine decomposition_cons h3Model _ [2, 0] [1, 2] _ [(0, 0, 2)] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine decomposition_cons h3Model _ [1] [2] _ [] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine decomposition_cons h3Model _ [2] [] _ [] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · rw [wordProd_nil]; exact .nil

/-! ### Type F₄ -/

/-- Reflection tables of type F₄ (roots `0..23` positive, `x + 24` is minus `x`). -/
def f4Tab : Fin 4 → ℕ :=
  ![370650846175929021830830290928865321746085082928266897857517120456976545651341390520600,
    370893560304942114643288908154367720303502203378160497628664244211247458991326796473924,
    370889827138480415280764556832084070592695599500633286201708696182079385536174925652288,
    355356063639500877652910010763619891806749349238925482497132110008295356764655461363776]

/-- The root system of type F₄. -/
def f4Model : RootModel CoxeterMatrix.F₄ where
  N := 48
  f i := Function.Involutive.toPerm (look 48 (f4Tab i))
    (by unfold Function.Involutive; revert i; decide +kernel)
  neg x := decide (24 ≤ x.val)
  α := ![0, 1, 2, 3]
  invol := by decide +kernel
  liftable := by decide +kernel
  hneg := by decide +kernel

lemma f4_finite : Finite CoxeterMatrix.F₄.Group :=
  finite_of_longest f4Model CoxeterMatrix.F₄.toCoxeterSystem
    [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] (by decide +kernel)
    ![[(11, 3, 0), (12, 3, 1), (13, 2, 3), (15, 2, 0), (10, 2, 0), (8, 1, 0), (10, 1, 2), (13, 1, 3), (9, 0, 2), (3, 3, 0), (4, 3, 1), (5, 2, 3), (2, 2, 0), (0, 1, 0), (2, 1, 2), (5, 1, 3), (6, 1, 2), (9, 0, 1), (11, 0, 2), (12, 0, 3), (13, 1, 0), (15, 1, 2), (18, 1, 3), (19, 0, 1), (21, 0, 2), (22, 0, 3)],
      [(15, 3, 0), (16, 3, 1), (17, 2, 3), (19, 2, 0), (14, 2, 0), (12, 1, 0), (14, 1, 2), (17, 1, 3), (13, 0, 2), (7, 3, 0), (8, 3, 1), (9, 2, 3), (6, 2, 0), (4, 1, 0), (6, 1, 2), (9, 1, 3), (10, 1, 2), (13, 0, 1), (15, 0, 2), (16, 0, 3), (17, 1, 0), (19, 1, 2), (22, 1, 3)],
      [(19, 3, 0), (20, 3, 1), (21, 2, 3)],
      []] (by decide +kernel)

/-- In type F₄ the element with reduced word `[0, 2, 1, 3, 2, 1, 0]` has involution length 5. -/
theorem f4_involutionLength : IsInvolutionLength CoxeterMatrix.F₄.toCoxeterSystem
    (CoxeterMatrix.F₄.toCoxeterSystem.wordProd [0, 2, 1, 3, 2, 1, 0]) 5 := by
  refine ⟨[[0, 2], [1, 3], [2], [1], [0]].map CoxeterMatrix.F₄.toCoxeterSystem.wordProd, ?_, rfl⟩
  refine decomposition_cons f4Model _ [0, 2] [1, 3, 2, 1, 0] _ [(0, 2, 0)] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine decomposition_cons f4Model _ [1, 3] [2, 1, 0] _ [(0, 3, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine decomposition_cons f4Model _ [2] [1, 0] _ [] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine decomposition_cons f4Model _ [1] [0] _ [] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  refine decomposition_cons f4Model _ [0] [] _ [] (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · rw [wordProd_nil]; exact .nil

/-- The bound also fails for the Weyl group of type `F₄`: rank `4`, involution length `5`. -/
theorem f4_counterexample : Finite CoxeterMatrix.F₄.Group ∧
    IsInvolutionLength CoxeterMatrix.F₄.toCoxeterSystem
      (CoxeterMatrix.F₄.toCoxeterSystem.wordProd [0, 2, 1, 3, 2, 1, 0]) 5 ∧
    Nat.card (Fin 4) < 5 :=
  ⟨f4_finite, f4_involutionLength, by simp⟩

/-- Conjecture 1.3 fails for the Coxeter group of type `H₃`: rank `3`, involution length `4`. -/
theorem solution : ¬ Statement := by
  intro h
  have := h3_finite
  have := h ancestorConjecture_true (Fin 3) CoxeterMatrix.H₃.Group CoxeterMatrix.H₃
    CoxeterMatrix.H₃.toCoxeterSystem _ 4 h3_involutionLength
  simp at this

end Swarm
