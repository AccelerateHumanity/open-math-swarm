import Mathlib

namespace Swarm

open Equiv

/-- A partially ordered pattern (POP): a size `k` and a partial order on the `k` labels.
The label `i ∈ {1, …, k}` of the paper is the element `i - 1` of `Fin k`. The usual order of
`Fin k` (the order of the labels) is not related to `order`; strict relations of the pattern are
always written `P.order.lt a b`. -/
structure POP where
  /-- the number of elements -/
  size : ℕ
  /-- the partial order on the labels -/
  order : PartialOrder (Fin size)

/-- The permutation `π` of size `N` contains the POP `P` of size `k`: there are indices
`i_1 < ⋯ < i_k` with `π(i_l) < π(i_m)` whenever `l < m` in `P`. -/
def Contains {N : ℕ} (π : Perm (Fin N)) (P : POP) : Prop :=
  ∃ i : Fin P.size ↪o Fin N, ∀ l m : Fin P.size, P.order.lt l m → π (i l) < π (i m)

/-- `Av P`: the class of all permutations, of all sizes, which avoid `P`. -/
def Av (P : POP) : Set (Σ N : ℕ, Perm (Fin N)) := {π | ¬ Contains π.2 P}

/-- `P` is a zig-zag poset: its labels can be listed as `l_0, l_1, …` so that the strict relations
are exactly the ones between neighbours of the list, alternating in direction:
`l_0 < l_1 > l_2 < ⋯` (elements in even places are the smaller ones) or
`l_0 > l_1 < l_2 > ⋯` (elements in odd places are the smaller ones). -/
def IsZigZag (P : POP) : Prop :=
  ∃ l : Perm (Fin P.size),
    (∀ i j : Fin P.size, P.order.lt (l i) (l j) ↔
      i.val % 2 = 0 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
    (∀ i j : Fin P.size, P.order.lt (l i) (l j) ↔
      i.val % 2 = 1 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- Complementing the labels: the label `i` is replaced by `k + 1 - i`. -/
def POP.complementLabels (P : POP) : POP where
  size := P.size
  order := @PartialOrder.lift _ _ P.order Fin.rev Fin.rev_injective

/-- Reversing all relations. -/
def POP.reverseRelations (P : POP) : POP where
  size := P.size
  order := @OrderDual.instPartialOrder _ P.order

/-- The reverse `π(N) ⋯ π(2) π(1)` of a permutation. -/
def reverse (π : Σ N : ℕ, Perm (Fin N)) : Σ N : ℕ, Perm (Fin N) :=
  ⟨π.1, Fin.revPerm.trans π.2⟩

/-- The complement `i ↦ N + 1 - π(i)` of a permutation. -/
def complement (π : Σ N : ℕ, Perm (Fin N)) : Σ N : ℕ, Perm (Fin N) :=
  ⟨π.1, π.2.trans Fin.revPerm⟩

/-- The group-theoretic inverse of a permutation. -/
def inverse (π : Σ N : ℕ, Perm (Fin N)) : Σ N : ℕ, Perm (Fin N) := ⟨π.1, π.2.symm⟩

/-- Two sets of permutations are symmetrically equivalent if one is obtained from the other by
some sequence of the operations reverse, complement and inverse. -/
def SymmetricallyEquivalent : Set (Σ N : ℕ, Perm (Fin N)) → Set (Σ N : ℕ, Perm (Fin N)) → Prop :=
  Relation.ReflTransGen fun C D =>
    D = reverse '' C ∨ D = complement '' C ∨ D = inverse '' C

/-- Conjecture 3.1 of Bean, Nadeau, Pantone and Ulfarsson, "Permutations avoiding bipartite
partially ordered patterns have a regular insertion encoding" (arXiv:2312.07716): if two zig-zag
classes `Av P`, `Av Q` are symmetrically equivalent, then `Q` is `P`, or is formed from `P` by
complementing the labels, or by reversing all of the relations, or by both. -/
def Statement : Prop :=
  ∀ P Q : POP, IsZigZag P → IsZigZag Q → SymmetricallyEquivalent (Av P) (Av Q) →
    Q = P ∨ Q = P.complementLabels ∨ Q = P.reverseRelations ∨
      Q = P.complementLabels.reverseRelations

/-- "Good" arrangement: the elements satisfying `low` occupy the first `k` places. -/
def Good {n : ℕ} (low : Fin n → Prop) (k : ℕ) (s : Perm (Fin n)) : Prop :=
  ∀ a, (s a).val < k ↔ low a

/-- `s` respects the relation `E`. -/
def Resp {n : ℕ} (E : Fin n → Fin n → Prop) (s : Perm (Fin n)) : Prop :=
  ∀ a b, E a b → s a < s b

theorem exists_good {n : ℕ} (low : Fin n → Prop) : ∃ k s, Good low k s := by
  classical
  have hk : Fintype.card {a // low a} ≤ n := by
    simpa using Fintype.card_subtype_le low
  have hc : Fintype.card {a // low a}
      = Fintype.card {i : Fin n // i.val < Fintype.card {a // low a}} := by
    have h1 : Fintype.card {i : Fin n // i.val < Fintype.card {a // low a}}
        = Fintype.card (Fin (Fintype.card {a // low a})) :=
      Fintype.card_congr
        { toFun := fun i => ⟨i.1.1, i.2⟩
          invFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Fintype.card_fin]
  let e := Fintype.equivOfCardEq hc
  refine ⟨Fintype.card {a // low a}, e.extendSubtype, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hn
    exact e.extendSubtype_not_mem a hn h
  · exact e.extendSubtype_mem a h

theorem Good.resp {n k : ℕ} {low : Fin n → Prop} {E : Fin n → Fin n → Prop}
    (hE : ∀ a b, E a b → low a ∧ ¬ low b) {s : Perm (Fin n)} (h : Good low k s) : Resp E s := by
  intro a b hab
  have h1 := (h a).2 (hE a b hab).1
  have h2 := mt (h b).1 (hE a b hab).2
  rw [Fin.lt_def]; omega

theorem Good.place {n k : ℕ} {low : Fin n → Prop} {s : Perm (Fin n)} (h : Good low k s)
    (x t : Fin n) (ht : t.val < k ↔ low x) :
    ∃ s' : Perm (Fin n), Good low k s' ∧ s' x = t ∧ ∀ y, y ≠ x → s y ≠ t → s' y = s y := by
  refine ⟨s.trans (swap (s x) t), fun a => ?_, by simp, fun y hy hyt => ?_⟩
  · simp only [Equiv.trans_apply]
    rcases eq_or_ne (s a) (s x) with h1 | h1
    · have := s.injective h1; subst this; simpa using ht
    · rcases eq_or_ne (s a) t with h2 | h2
      · rw [h2, swap_apply_right]
        rw [h x, ← ht, ← h2, h a]
      · rw [swap_apply_of_ne_of_ne h1 h2]; exact h a
  · simp only [Equiv.trans_apply]
    exact swap_apply_of_ne_of_ne (fun h => hy (s.injective h)) hyt

/-- Exchanging the last low place with the first high place. -/
theorem Good.cross {n k : ℕ} {low : Fin n → Prop} {E : Fin n → Fin n → Prop}
    (hE : ∀ a b, E a b → low a ∧ ¬ low b) {s : Perm (Fin n)} (h : Good low k s)
    {m z c t : Fin n} (hm : s m = c) (hz : s z = t) (hc : c.val + 1 = k) (ht : t.val = k)
    (hmz : ¬ E m z) : Resp E (s.trans (swap c t)) := by
  intro a b hab
  have h1 := (h a).2 (hE a b hab).1
  have h2 := mt (h b).1 (hE a b hab).2
  have hat : s a ≠ t := fun h' => by rw [h'] at h1; omega
  have hbc : s b ≠ c := fun h' => by rw [h'] at h2; omega
  simp only [Equiv.trans_apply]
  by_cases ha : s a = c
  · have ham : a = m := s.injective (ha.trans hm.symm)
    subst ham
    have hbt : s b ≠ t := fun h' => hmz (by rwa [← s.injective (h'.trans hz.symm)])
    rw [ha, swap_apply_left, swap_apply_of_ne_of_ne hbc hbt, Fin.lt_def]
    have : (s b).val ≠ t.val := fun h' => hbt (Fin.ext h')
    omega
  · have h3 : (s a).val ≠ c.val := fun h' => ha (Fin.ext h')
    rw [swap_apply_of_ne_of_ne ha hat, Fin.lt_def]
    by_cases hbt : s b = t
    · rw [hbt, swap_apply_right]; omega
    · rw [swap_apply_of_ne_of_ne hbc hbt]; omega

/-- For the first high place `t` and any other place `c`, two elements can occupy `c`, `t`
in both ways. -/
theorem key_pair {n : ℕ} {low : Fin n → Prop} {E : Fin n → Fin n → Prop}
    (hE : ∀ a b, E a b → low a ∧ ¬ low b) (hex : ∃ z, ¬ low z)
    (hz : ∀ m, low m → ∃ z, ¬ low z ∧ ¬ E m z) :
    ∃ t : Fin n, ∀ c, c ≠ t → ∃ x y, x ≠ y ∧ ∃ s u : Perm (Fin n), Resp E s ∧ Resp E u ∧
      s x = c ∧ s y = t ∧ u y = c ∧ u x = t := by
  obtain ⟨k, s, hs⟩ := exists_good low
  obtain ⟨z0, hz0⟩ := hex
  have hkn : k < n := by
    have := mt (hs z0).1 hz0
    have := (s z0).2
    omega
  refine ⟨⟨k, hkn⟩, fun c hc => ?_⟩
  set t : Fin n := ⟨k, hkn⟩ with ht
  have htv : t.val = k := rfl
  have hct : c.val ≠ k := fun h => hc (Fin.ext h)
  have lowsymm : ∀ d, d.val < k ↔ low (s.symm d) := fun d => by
    have := hs (s.symm d); rwa [Equiv.apply_symm_apply] at this
  rcases lt_or_gt_of_ne hct with hlt | hgt
  · by_cases hk1 : c.val + 1 = k
    · -- `c` is the last low place
      obtain ⟨z, hz1, hz2⟩ := hz (s.symm c) ((lowsymm c).1 hlt)
      obtain ⟨s', hs', hz', hrest⟩ := hs.place z t (by simp [hz1, htv])
      have hne : s.symm c ≠ z := fun h => hz1 (h ▸ (lowsymm c).1 hlt)
      have hc' : s' (s.symm c) = c := by
        rw [hrest _ hne (by simpa using hc)]; simp
      refine ⟨s.symm c, z, hne, s', s'.trans (swap c t), hs'.resp hE,
        hs'.cross hE hc' hz' hk1 htv hz2, hc', hz', ?_, ?_⟩
      · simp [hz']
      · simp [hc']
    · -- `c` is an earlier low place
      let c' : Fin n := ⟨k - 1, by omega⟩
      have hc'v : c'.val = k - 1 := rfl
      have hcc' : c ≠ c' := fun h => by have := congrArg Fin.val h; omega
      have hc't : c' ≠ t := fun h => by have := congrArg Fin.val h; omega
      have main : ∀ x m, x ≠ m → low x → low m →
          ∃ u : Perm (Fin n), Resp E u ∧ u x = c ∧ u m = t := by
        intro x m hxm hx hm
        obtain ⟨z, hz1, hz2⟩ := hz m hm
        have hxz : x ≠ z := fun h => hz1 (h ▸ hx)
        have hmz : m ≠ z := fun h => hz1 (h ▸ hm)
        obtain ⟨s1, h1, h1z, -⟩ := hs.place z t (by simp [hz1, htv])
        obtain ⟨s2, h2, h2m, r2⟩ := h1.place m c'
          ⟨fun _ => hm, fun _ => by omega⟩
        have h2z : s2 z = t := by
          rw [r2 z hmz.symm (by rw [h1z]; exact hc't.symm), h1z]
        obtain ⟨s3, h3, h3x, r3⟩ := h2.place x c ⟨fun _ => hx, fun _ => hlt⟩
        have h3z : s3 z = t := by
          rw [r3 z hxz.symm (by rw [h2z]; exact hc.symm), h2z]
        have h3m : s3 m = c' := by
          rw [r3 m hxm.symm (by rw [h2m]; exact hcc'.symm), h2m]
        refine ⟨s3.trans (swap c' t), h3.cross hE h3m h3z (by omega) htv hz2, ?_, ?_⟩
        · simp only [Equiv.trans_apply, h3x]; exact swap_apply_of_ne_of_ne hcc' hc
        · simp [h3m]
      have hx : low (s.symm c) := (lowsymm c).1 hlt
      have hm : low (s.symm c') := (lowsymm c').1 (by omega)
      have hne : s.symm c ≠ s.symm c' := fun h => hcc' (s.symm.injective h)
      obtain ⟨u, hu, h1, h2⟩ := main _ _ hne hx hm
      obtain ⟨v, hv, h3, h4⟩ := main _ _ hne.symm hm hx
      exact ⟨_, _, hne, u, v, hu, hv, h1, h2, h3, h4⟩
  · -- two high places
    have hx : ¬ low (s.symm c) := mt (lowsymm c).2 (by omega)
    have hy : ¬ low (s.symm t) := mt (lowsymm t).2 (by omega)
    have hne : s.symm c ≠ s.symm t := fun h => hc (s.symm.injective h)
    refine ⟨_, _, hne, s, s.trans (swap c t), hs.resp hE, ?_, by simp, by simp, by simp, by simp⟩
    apply Good.resp (k := k) hE
    intro a
    simp only [Equiv.trans_apply]
    rcases eq_or_ne (s a) c with h1 | h1
    · rw [h1, swap_apply_left, ← hs a, h1]; omega
    · rcases eq_or_ne (s a) t with h2 | h2
      · rw [h2, swap_apply_right, ← hs a, h2]; omega
      · rw [swap_apply_of_ne_of_ne h1 h2]; exact hs a

theorem key {n : ℕ} {low : Fin n → Prop} {E : Fin n → Fin n → Prop}
    (hE : ∀ a b, E a b → low a ∧ ¬ low b) (hex : ∃ z, ¬ low z)
    (hz : ∀ m, low m → ∃ z, ¬ low z ∧ ¬ E m z) :
    ∃ t : Fin n, ∀ c, c ≠ t → ∃ s u : Perm (Fin n), Resp E s ∧ Resp E u ∧
      s.symm c < s.symm t ∧ u.symm t < u.symm c := by
  obtain ⟨t, h⟩ := key_pair hE hex hz
  refine ⟨t, fun c hc => ?_⟩
  obtain ⟨x, y, hxy, s, u, hs, hu, h1, h2, h3, h4⟩ := h c hc
  have e1 : s.symm c = x := by rw [← h1]; simp
  have e2 : s.symm t = y := by rw [← h2]; simp
  have e3 : u.symm c = y := by rw [← h3]; simp
  have e4 : u.symm t = x := by rw [← h4]; simp
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨s, u, hs, hu, by rwa [e1, e2], by rwa [e3, e4]⟩
  · exact ⟨u, s, hu, hs, by rwa [e3, e4], by rwa [e1, e2]⟩

theorem Resp.dual {n : ℕ} {E : Fin n → Fin n → Prop} {s : Perm (Fin n)}
    (h : Resp (fun a b => E b a) s) : Resp E (s.trans Fin.revPerm) := by
  intro a b hab
  simpa using h b a hab

theorem key' {n : ℕ} {low : Fin n → Prop} {E : Fin n → Fin n → Prop}
    (hE : ∀ a b, E a b → low a ∧ ¬ low b) (hex : ∃ z, low z)
    (hz : ∀ m, ¬ low m → ∃ z, low z ∧ ¬ E z m) :
    ∃ t : Fin n, ∀ c, c ≠ t → ∃ s u : Perm (Fin n), Resp E s ∧ Resp E u ∧
      s.symm c < s.symm t ∧ u.symm t < u.symm c := by
  obtain ⟨t, h⟩ := key (low := fun a => ¬ low a) (E := fun a b => E b a)
    (fun a b hab => ⟨(hE b a hab).2, not_not.2 (hE b a hab).1⟩)
    (by simpa using hex) (by simpa using hz)
  refine ⟨t.rev, fun c hc => ?_⟩
  obtain ⟨s, u, hs, hu, h1, h2⟩ := h c.rev (fun h => hc (by rw [← h, Fin.rev_rev]))
  exact ⟨_, _, hs.dual, hu.dual, by simpa using h1, by simpa using h2⟩

/-- A bipartite relation is determined by the arrangements respecting it. -/
theorem recover {n : ℕ} {low : Fin n → Prop} {E : Fin n → Fin n → Prop}
    (hE : ∀ a b, E a b → low a ∧ ¬ low b) (a b : Fin n) :
    E a b ↔ a ≠ b ∧ ∀ s, Resp E s → s a < s b := by
  constructor
  · intro h
    refine ⟨?_, fun s hs => hs a b h⟩
    rintro rfl
    exact (hE _ _ h).2 (hE _ _ h).1
  · rintro ⟨hne, h⟩
    obtain ⟨k, s, hs⟩ := exists_good low
    by_contra hab
    by_cases hl : low a ↔ low b
    · have h1 := h s (hs.resp hE)
      have h2 : Good low k ((swap a b).trans s) := by
        intro c
        simp only [Equiv.trans_apply]
        rcases eq_or_ne c a with rfl | h1
        · rw [swap_apply_left, hs b, hl]
        · rcases eq_or_ne c b with rfl | h2
          · rw [swap_apply_right, hs a, hl]
          · rw [swap_apply_of_ne_of_ne h1 h2]; exact hs c
      have h3 := h _ (h2.resp hE)
      simp only [Equiv.trans_apply, swap_apply_left, swap_apply_right] at h3
      exact absurd h1 (not_lt.2 h3.le)
    · by_cases ha : low a
      · have hb : ¬ low b := fun hb => hl ⟨fun _ => hb, fun _ => ha⟩
        have v1 := (hs a).2 ha
        have v2 := mt (hs b).1 hb
        have v3 := (s b).2
        obtain ⟨s1, g1, p1, -⟩ := hs.place a ⟨k - 1, by omega⟩ ⟨fun _ => ha, fun _ => by
          show k - 1 < k; omega⟩
        obtain ⟨s2, g2, p2, r2⟩ := g1.place b ⟨k, by omega⟩ (by simp [hb])
        have p3 : s2 a = ⟨k - 1, by omega⟩ := by
          rw [r2 a hne (by rw [p1]; intro h; have := congrArg Fin.val h; simp at this; omega), p1]
        have := h _ (g2.cross hE p3 p2 (by show k - 1 + 1 = k; omega) rfl hab)
        simp only [Equiv.trans_apply, p2, p3, swap_apply_left, swap_apply_right, Fin.lt_def] at this
        omega
      · have hb : low b := by by_contra hb; exact hl ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        have v1 := (hs b).2 hb
        have v2 := mt (hs a).1 ha
        have := h s (hs.resp hE)
        rw [Fin.lt_def] at this; omega

/-- zig-zag relation read through the place function `p` -/
def zz {n : ℕ} (p : Perm (Fin n)) (e : Fin 2) (a b : Fin n) : Prop :=
  (p a).val % 2 = e.val ∧ ((p a).val + 1 = (p b).val ∨ (p b).val + 1 = (p a).val)

instance {n : ℕ} (p : Perm (Fin n)) (e : Fin 2) (a b : Fin n) : Decidable (zz p e a b) := by
  unfold zz; infer_instance

theorem zz_bip {n : ℕ} (p : Perm (Fin n)) (e : Fin 2) (a b : Fin n) (h : zz p e a b) :
    (p a).val % 2 = e.val ∧ ¬ (p b).val % 2 = e.val := by
  unfold zz at h; omega

theorem zz_key {n : ℕ} (hn : 5 ≤ n) (p : Perm (Fin n)) (e : Fin 2) :
    ∃ t : Fin n, ∀ c, c ≠ t → ∃ s u : Perm (Fin n), Resp (zz p e) s ∧ Resp (zz p e) u ∧
      s.symm c < s.symm t ∧ u.symm t < u.symm c := by
  have h0 : (p (p.symm ⟨0, by omega⟩)).val = 0 := by simp
  have h4 : (p (p.symm ⟨4, by omega⟩)).val = 4 := by simp
  have he := e.2
  by_cases h : e.val = 1
  · refine key (zz_bip p e) ⟨p.symm ⟨0, by omega⟩, by omega⟩ (fun m hm => ?_)
    by_cases h3 : 3 ≤ (p m).val
    · exact ⟨p.symm ⟨0, by omega⟩, by omega, by unfold zz; omega⟩
    · exact ⟨p.symm ⟨4, by omega⟩, by omega, by unfold zz; omega⟩
  · refine key' (zz_bip p e) ⟨p.symm ⟨0, by omega⟩, by omega⟩ (fun m hm => ?_)
    by_cases h3 : 3 ≤ (p m).val
    · exact ⟨p.symm ⟨0, by omega⟩, by omega, by unfold zz; omega⟩
    · exact ⟨p.symm ⟨4, by omega⟩, by omega, by unfold zz; omega⟩

/-- For `n ≥ 5` the inverse of a zig-zag basis is never a zig-zag basis. -/
theorem no_inverse {n : ℕ} (hn : 5 ≤ n) (p q : Perm (Fin n)) (e f : Fin 2)
    (h : ∀ s : Perm (Fin n), Resp (zz p e) s → Resp (zz q f) s.symm) : False := by
  obtain ⟨t, ht⟩ := zz_key hn p e
  -- a neighbour of `t` in the path of `q`
  obtain ⟨c, hc⟩ : ∃ c, (q t).val + 1 = (q c).val ∨ (q c).val + 1 = (q t).val := by
    by_cases h0 : (q t).val = 0
    · exact ⟨q.symm ⟨1, by omega⟩, by left; simp [h0]⟩
    · exact ⟨q.symm ⟨(q t).val - 1, by omega⟩, by right; simp; omega⟩
  have hct : c ≠ t := by rintro rfl; omega
  obtain ⟨s, u, hs, hu, h1, h2⟩ := ht c hct
  have hf := f.2
  by_cases hpar : (q t).val % 2 = f.val
  · exact absurd (h s hs t c ⟨hpar, hc⟩) (not_lt.2 h1.le)
  · exact absurd (h u hu c t ⟨by omega, hc.symm⟩) (not_lt.2 h2.le)

instance {n : ℕ} (E : Fin n → Fin n → Prop) [∀ a b, Decidable (E a b)] (s : Perm (Fin n)) :
    Decidable (Resp E s) := by unfold Resp; infer_instance

/-- the four relations obtained from `E` by the two operations -/
def Orb {n : ℕ} (E F : Fin n → Fin n → Prop) : Prop :=
  (∀ a b, F a b ↔ E a b) ∨ (∀ a b, F a b ↔ E a.rev b.rev) ∨
  (∀ a b, F a b ↔ E b a) ∨ (∀ a b, F a b ↔ E b.rev a.rev)

instance {n : ℕ} (E F : Fin n → Fin n → Prop) [∀ a b, Decidable (E a b)]
    [∀ a b, Decidable (F a b)] : Decidable (Orb E F) := by unfold Orb; infer_instance

theorem small3 : ∀ n : Fin 4, ∀ p q : Perm (Fin n), ∀ e f : Fin 2,
    (∀ s : Perm (Fin n), Resp (zz p e) s ↔ Resp (zz q f) s.symm) → Orb (zz p e) (zz q f) := by
  decide +kernel

theorem small4 : ∀ p q : Perm (Fin 4), ∀ e f : Fin 2,
    (∀ s : Perm (Fin 4), Resp (zz p e) s ↔ Resp (zz q f) s.symm) → Orb (zz p e) (zz q f) := by
  decide +kernel

/-! ### Classes and symmetries -/

theorem embedding_eq_id {n : ℕ} (i : Fin n ↪o Fin n) : (i : Fin n → Fin n) = id := by
  have hsurj : Function.Surjective i := Finite.surjective_of_injective i.injective
  exact (StrictMono.range_inj_of_wellFoundedLT i.strictMono strictMono_id).1
    (by rw [hsurj.range_eq, Set.range_id])

theorem contains_iff {n : ℕ} (o : PartialOrder (Fin n)) (s : Perm (Fin n)) :
    Contains s ⟨n, o⟩ ↔ Resp o.lt s := by
  constructor
  · rintro ⟨i, hi⟩ a b hab
    have hid := embedding_eq_id i
    have := hi a b hab
    simpa [hid] using this
  · intro h
    exact ⟨RelEmbedding.refl _, h⟩

theorem not_contains_of_lt {N : ℕ} (P : POP) (h : N < P.size) (s : Perm (Fin N)) :
    ¬ Contains s P := by
  rintro ⟨i, -⟩
  have := Fintype.card_le_of_injective i i.injective
  simp at this; omega

/-- composition with the reversal, or nothing -/
def rv {n : ℕ} (a : Bool) : Perm (Fin n) := if a then Fin.revPerm else Equiv.refl _

theorem rv_rv {n : ℕ} (a : Bool) (x : Fin n) : rv a (rv a x) = x := by cases a <;> simp [rv]

theorem rv_not {n : ℕ} (a : Bool) (x : Fin n) : rv (!a) x = (rv a x).rev := by
  cases a <;> simp [rv]

theorem rv_rev {n : ℕ} (a : Bool) (x : Fin n) : rv a x.rev = (rv a x).rev := by
  cases a <;> simp [rv]

theorem rv_symm {n : ℕ} (a : Bool) : (rv a : Perm (Fin n)).symm = rv a := by
  cases a
  · rfl
  · ext x; simp [rv]

/-- normal form of a composition of symmetries -/
def nf {n : ℕ} (a b c : Bool) (s : Perm (Fin n)) : Perm (Fin n) :=
  (rv a).trans ((if c then s.symm else s).trans (rv b))

theorem mem_reverse (C : Set (Σ N : ℕ, Perm (Fin N))) (N : ℕ) (s : Perm (Fin N)) :
    (⟨N, s⟩ : Σ N : ℕ, Perm (Fin N)) ∈ reverse '' C ↔ ⟨N, Fin.revPerm.trans s⟩ ∈ C := by
  constructor
  · rintro ⟨⟨M, u⟩, hu, h⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h2
    convert hu using 2
    ext x; simp
  · intro h
    refine ⟨_, h, ?_⟩
    simp only [reverse]
    congr 1
    ext x; simp

theorem mem_complement (C : Set (Σ N : ℕ, Perm (Fin N))) (N : ℕ) (s : Perm (Fin N)) :
    (⟨N, s⟩ : Σ N : ℕ, Perm (Fin N)) ∈ complement '' C ↔ ⟨N, s.trans Fin.revPerm⟩ ∈ C := by
  constructor
  · rintro ⟨⟨M, u⟩, hu, h⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h2
    convert hu using 2
    ext x; simp
  · intro h
    refine ⟨_, h, ?_⟩
    simp only [complement]
    congr 1
    ext x; simp

theorem mem_inverse (C : Set (Σ N : ℕ, Perm (Fin N))) (N : ℕ) (s : Perm (Fin N)) :
    (⟨N, s⟩ : Σ N : ℕ, Perm (Fin N)) ∈ inverse '' C ↔ ⟨N, s.symm⟩ ∈ C := by
  constructor
  · rintro ⟨⟨M, u⟩, hu, h⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h2
    exact hu
  · intro h
    exact ⟨_, h, rfl⟩

theorem nf_spec {C D : Set (Σ N : ℕ, Perm (Fin N))} (h : SymmetricallyEquivalent C D) :
    ∃ a b c : Bool, ∀ (N : ℕ) (s : Perm (Fin N)),
      (⟨N, s⟩ : Σ N : ℕ, Perm (Fin N)) ∈ D ↔ ⟨N, nf a b c s⟩ ∈ C := by
  induction h with
  | refl => exact ⟨false, false, false, fun N s => Iff.rfl⟩
  | tail _ hstep ih =>
    obtain ⟨a, b, c, ih⟩ := ih
    rcases hstep with rfl | rfl | rfl
    · cases c
      · refine ⟨!a, b, false, fun N s => ?_⟩
        rw [mem_reverse, ih]
        have : nf a b false (Fin.revPerm.trans s) = nf (!a) b false s := by
          ext x; simp [nf, rv_not]
        rw [this]
      · refine ⟨a, !b, true, fun N s => ?_⟩
        rw [mem_reverse, ih]
        have : nf a b true (Fin.revPerm.trans s) = nf a (!b) true s := by
          ext x; simp [nf, rv_not, rv_rev]
        rw [this]
    · cases c
      · refine ⟨a, !b, false, fun N s => ?_⟩
        rw [mem_complement, ih]
        have : nf a b false (s.trans Fin.revPerm) = nf a (!b) false s := by
          ext x; simp [nf, rv_not, rv_rev]
        rw [this]
      · refine ⟨!a, b, true, fun N s => ?_⟩
        rw [mem_complement, ih]
        have : nf a b true (s.trans Fin.revPerm) = nf (!a) b true s := by
          ext x; simp [nf, rv_not]
        rw [this]
    · refine ⟨a, b, !c, fun N s => ?_⟩
      rw [mem_inverse, ih]
      have : nf a b c s.symm = nf a b (!c) s := by cases c <;> simp [nf]
      rw [this]

/-- the relation `E` after the two operations, as selected by `a` and `b` -/
def tw {n : ℕ} (a b : Bool) (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  if b then E (rv a y) (rv a x) else E (rv a x) (rv a y)

theorem resp_tw {n : ℕ} (a b : Bool) (E : Fin n → Fin n → Prop) (s : Perm (Fin n)) :
    Resp E ((rv a).trans (s.trans (rv b))) ↔ Resp (tw a b E) s := by
  constructor
  · intro h x y hxy
    cases b
    · have := h _ _ hxy
      simp only [Equiv.trans_apply, rv_rv] at this
      simpa [rv] using this
    · have := h _ _ hxy
      simp only [Equiv.trans_apply, rv_rv] at this
      simpa [rv] using this
  · intro h x y hxy
    cases b
    · have := h (rv a x) (rv a y) (by simpa [tw, rv_rv] using hxy)
      simpa [rv] using this
    · have := h (rv a y) (rv a x) (by simpa [tw, rv_rv] using hxy)
      simpa [rv] using this

theorem tw_zz {n : ℕ} (a b : Bool) (p : Perm (Fin n)) (e : Fin 2) :
    ∃ e' : Fin 2, ∀ x y, tw a b (zz p e) x y ↔ zz ((rv a).trans p) e' x y := by
  cases b
  · exact ⟨e, fun x y => by simp [tw, zz]⟩
  · refine ⟨⟨1 - e.val, by omega⟩, fun x y => ?_⟩
    have := e.2
    simp only [tw, zz, Equiv.trans_apply, ite_true]
    omega

theorem tw_orb {n : ℕ} (a b : Bool) (E : Fin n → Fin n → Prop) : Orb E (tw a b E) := by
  cases a <;> cases b
  · left; intro x y; simp [tw, rv]
  · right; right; left; intro x y; simp [tw, rv]
  · right; left; intro x y; simp [tw, rv]
  · right; right; right; intro x y; simp [tw, rv]

theorem Orb.trans {n : ℕ} {E F G : Fin n → Fin n → Prop} (h : Orb E F) (h' : Orb F G) :
    Orb E G := by
  rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;>
    simp only [Orb, h', h, Fin.rev_rev] <;> simp

theorem Resp.congr {n : ℕ} {E F : Fin n → Fin n → Prop} (h : ∀ a b, E a b ↔ F a b)
    (s : Perm (Fin n)) : Resp E s ↔ Resp F s := by
  simp only [Resp, h]

theorem small {n : ℕ} (hn : n < 5) (p q : Perm (Fin n)) (e f : Fin 2)
    (h : ∀ s : Perm (Fin n), Resp (zz p e) s ↔ Resp (zz q f) s.symm) :
    Orb (zz p e) (zz q f) := by
  by_cases h4 : n = 4
  · subst h4; exact small4 p q e f h
  · exact small3 ⟨n, by omega⟩ p q e f h

theorem orb_of_symm {n : ℕ} (p q : Perm (Fin n)) (e f : Fin 2) (a b c : Bool)
    (h : ∀ s : Perm (Fin n), Resp (zz q f) s ↔ Resp (zz p e) (nf a b c s)) :
    Orb (zz p e) (zz q f) := by
  obtain ⟨e', he'⟩ := tw_zz a b p e
  have h1 : Orb (zz p e) (zz ((rv a).trans p) e') := by
    have := tw_orb a b (zz p e)
    simpa only [Orb, he'] using this
  have h2 : ∀ s : Perm (Fin n), Resp (zz q f) s ↔
      Resp (zz ((rv a).trans p) e') (if c then s.symm else s) := fun s => by
    rw [h s, ← Resp.congr he', ← resp_tw]; rfl
  refine h1.trans ?_
  cases c
  · left
    intro x y
    rw [recover (zz_bip q f), recover (zz_bip _ e')]
    simp only [h2]; simp
  · have h3 : ∀ s : Perm (Fin n), Resp (zz ((rv a).trans p) e') s ↔ Resp (zz q f) s.symm :=
      fun s => by rw [h2]; simp
    rcases lt_or_ge n 5 with hn | hn
    · exact small hn _ _ _ _ h3
    · exact (no_inverse hn _ _ _ _ fun s => (h3 s).1).elim

theorem exists_zz {n : ℕ} (o : PartialOrder (Fin n)) (h : IsZigZag ⟨n, o⟩) :
    ∃ (p : Perm (Fin n)) (e : Fin 2), ∀ a b, o.lt a b ↔ zz p e a b := by
  obtain ⟨l, h | h⟩ := h
  · refine ⟨l.symm, 0, fun a b => ?_⟩
    have := h (l.symm a) (l.symm b)
    simpa [zz] using this
  · refine ⟨l.symm, 1, fun a b => ?_⟩
    have := h (l.symm a) (l.symm b)
    simpa [zz] using this

theorem exists_contains (P : POP) (h : IsZigZag P) : ∃ s : Perm (Fin P.size), Contains s P := by
  obtain ⟨n, o⟩ := P
  obtain ⟨p, e, hp⟩ := exists_zz o h
  obtain ⟨k, s, hs⟩ := exists_good fun a => (p a).val % 2 = e.val
  exact ⟨s, (contains_iff o s).2 ((Resp.congr hp s).2 (hs.resp (zz_bip p e)))⟩

theorem order_ext {n : ℕ} (o o' : PartialOrder (Fin n)) (h : ∀ a b, o.lt a b ↔ o'.lt a b) :
    o = o' := by
  apply PartialOrder.ext
  intro a b
  rw [@le_iff_lt_or_eq _ o, @le_iff_lt_or_eq _ o']
  exact or_congr (h a b) Iff.rfl

/-- Conjecture 3.1 is true. -/
theorem solution : Statement := by
  intro P Q hP hQ hS
  obtain ⟨a, b, c, h⟩ := nf_spec hS
  have h' : ∀ (N : ℕ) (s : Perm (Fin N)), Contains s Q ↔ Contains (nf a b c s) P :=
    fun N s => not_iff_not.1 (h N s)
  have hsize : P.size = Q.size := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := exists_contains Q hQ
      by_contra hlt
      exact not_contains_of_lt P (not_le.1 hlt) _ ((h' _ s).1 hs)
    · obtain ⟨s, hs⟩ := exists_contains P hP
      by_contra hlt
      obtain ⟨u, hu⟩ : ∃ u, nf a b c u = s := by
        cases c
        · exact ⟨nf a b false s, by ext x; simp [nf, rv_rv]⟩
        · refine ⟨((rv a).trans (s.trans (rv b))).symm, ?_⟩
          ext x; simp [nf, rv_rv]
      exact not_contains_of_lt Q (not_le.1 hlt) u ((h' _ u).2 (hu ▸ hs))
  obtain ⟨n, o⟩ := P
  obtain ⟨m, o'⟩ := Q
  obtain rfl : n = m := hsize
  obtain ⟨p, e, hp⟩ := exists_zz o hP
  obtain ⟨q, f, hq⟩ := exists_zz o' hQ
  have horb : Orb (zz p e) (zz q f) := orb_of_symm p q e f a b c fun s => by
    rw [← Resp.congr hq, ← contains_iff, h', contains_iff, Resp.congr hp]
  simp only [Orb, ← hp, ← hq] at horb
  rcases horb with h | h | h | h
  · left; exact congrArg (POP.mk n) (order_ext _ _ h)
  · right; left; exact congrArg (POP.mk n) (order_ext _ _ h)
  · right; right; left; exact congrArg (POP.mk n) (order_ext _ _ h)
  · right; right; right; exact congrArg (POP.mk n) (order_ext _ _ h)

end Swarm
