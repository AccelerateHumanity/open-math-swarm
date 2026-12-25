import FormalConjectures.Arxiv.«2402.04572».ThomassenChord

/-!
Disproof of the formal statement `zhan_conjecture` (case `k = 2`).
The graph has 62 vertices: a path `0, 1, ..., 36` and 25 further independent vertices
`37, ..., 61`; every internal vertex of the path has a neighbour off the path, yet the path is a
longest path from `0` to `36`. That the case `k = 2` fails was shown by R. Du and X. Zhan,
"The ST conjecture on longest paths and its revised version", arXiv:2612.21926; the graph below
was found by a separate computer search.
-/

namespace Swarm

open SimpleGraph

/-- adjacency masks, 62 bits per vertex -/
def big : ℕ := @N@

/-- neighbour lists of the vertices other than `0` and `36`, three 6-bit digits per vertex,
padded with the vertex itself -/
def dig : ℕ := @D@

def nmask (v : ℕ) : ℕ := (big >>> (62 * v)) % 2 ^ 62

def adjB (a b : ℕ) : Bool := (nmask a).testBit b

def nb (v : ℕ) : List ℕ :=
  bif v == 0 then [1, 38, 39, 41, 42, 51, 52, 54, 55] else
    [(dig >>> (18 * v)) % 64, (dig >>> (18 * v + 6)) % 64, (dig >>> (18 * v + 12)) % 64]

/-- exhaustive search: every path that continues from `v`, avoids the visited set `M` and ends in
`36` has total length at most `36`, where `l` is the length so far -/
def ok : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | n + 1, v, M, l =>
    bif v == 36 then Nat.ble l 36 else
      (nb v).all fun w => M.testBit w || ok n w (M ||| 1 <<< w) (l + 1)

abbrev W := ULift.{u} (Fin 62)

theorem adj_symm : ∀ a b : Fin 62, adjB a b = true → adjB b a = true := by decide +kernel
theorem adj_irrefl : ∀ a : Fin 62, adjB a a = false := by decide +kernel
theorem adj_nb : ∀ a b : Fin 62, adjB a b = true → (a : ℕ) = 36 ∨ (b : ℕ) ∈ nb a := by
  decide +kernel

def G : SimpleGraph W.{u} where
  Adj a b := adjB a.down b.down = true
  symm := ⟨fun a b h => adj_symm a.down b.down h⟩
  loopless := ⟨fun a h => by simp [adj_irrefl a.down] at h⟩

theorem ok_start : ok 63 0 1 0 = true := by decide +kernel

theorem ok_sound (n : ℕ) : ∀ (v : W.{u}) (M l : ℕ), ok n v.down M l = true →
    M.testBit v.down = true →
    ∀ (y : W.{u}), (y.down : ℕ) = 36 → ∀ p : G.Walk v y, p.IsPath →
    (∀ u ∈ p.support, u ≠ v → M.testBit u.down = false) → l + p.length ≤ 36 := by
  induction n with
  | zero => intro v M l h; simp [ok] at h
  | succ n ih =>
    intro v M l h hv y hy p hp hM
    cases p with
    | nil =>
      simp only [ok, hy, beq_self_eq_true, Bool.cond_true] at h
      simpa using Nat.le_of_ble_eq_true h
    | @cons _ w _ hadj q =>
      rw [Walk.cons_isPath_iff] at hp
      have hvy : (v.down : ℕ) ≠ 36 := by
        intro hc
        have : v = y := by
          apply ULift.down_injective; apply Fin.val_injective; rw [hc, hy]
        exact hp.2 (this ▸ q.end_mem_support)
      have hw : (w.down : ℕ) ∈ nb v.down := (adj_nb _ _ hadj).resolve_left hvy
      have hb : ((v.down : ℕ) == 36) = false := by simpa using hvy
      simp only [ok, hb, Bool.cond_false, List.all_eq_true] at h
      have h1 := h _ hw
      have hwv : w ≠ v := fun hc => hp.2 (hc ▸ q.start_mem_support)
      have h2 : M.testBit w.down = false := hM w (by simp) hwv
      rw [h2, Bool.false_or] at h1
      have key := ih w _ _ h1 (by simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]) y hy q hp.1 (by
        intro u hu huw
        have huv : u ≠ v := fun hc => hp.2 (hc ▸ hu)
        have h3 : M.testBit u.down = false := hM u (by simp [hu]) huv
        have h4 : (w.down : ℕ) ≠ u.down := fun hc =>
          huw (ULift.down_injective (Fin.val_injective hc.symm))
        simp [Nat.testBit_or, h3, Nat.one_shiftLeft, Nat.testBit_two_pow, h4])
      simp only [Walk.length_cons]
      omega

/-! ### 2-connectedness -/

/-- one sweep adding to `R` all vertices other than `s` with a neighbour in `R` -/
def sweep (s : ℕ) : ℕ → ℕ → ℕ
  | 0, R => R
  | v + 1, R =>
    let R' := sweep s v R
    bif (v != s) && ((nmask v &&& R') != 0) then R' ||| 1 <<< v else R'

def iter (s : ℕ) : ℕ → ℕ → ℕ
  | 0, R => R
  | n + 1, R => iter s n (sweep s 62 R)

/-- `62` stands for "no vertex deleted" -/
theorem conn_check : ∀ s : Fin 63, ∀ v : Fin 62, (v : ℕ) ≠ s →
    (iter s 40 (1 <<< (bif (s : ℕ) == 0 then 1 else 0))).testBit v = true := by
  decide +kernel

def Good (S : Set W.{u}) (r : ↥(Sᶜ)) (R : ℕ) : Prop :=
  ∀ i : ℕ, R.testBit i = true → ∃ h : i < 62, ∃ h' : (⟨⟨i, h⟩⟩ : W.{u}) ∈ Sᶜ,
    (G.induce Sᶜ).Reachable r ⟨_, h'⟩

theorem sweep_good (S : Set W.{u}) (r : ↥(Sᶜ)) (s : ℕ)
    (hs : ∀ v : W.{u}, v ∈ S → (v.down : ℕ) = s) :
    ∀ n ≤ 62, ∀ R, Good S r R → Good S r (sweep s n R) := by
  intro n
  induction n with
  | zero => intro _ R h; exact h
  | succ v ih =>
    intro hn R h
    have h1 := ih (by omega) R h
    simp only [sweep]
    cases hc : ((v != s) && ((nmask v &&& sweep s v R) != 0)) with
    | false => simpa using h1
    | true =>
      simp only [Bool.cond_true]
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      obtain ⟨hvs, hne⟩ := hc
      obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      obtain ⟨hj62, hjS, hr⟩ := h1 j hj.2
      intro i hi
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · exact h1 i hi
      · have hiv : v = i := by simpa [Nat.one_shiftLeft, Nat.testBit_two_pow] using hi
        subst hiv
        have hvS : (⟨⟨v, by omega⟩⟩ : W.{u}) ∈ Sᶜ := fun hm => hvs (hs _ hm)
        refine ⟨by omega, hvS, hr.trans (Adj.reachable ?_)⟩
        have : G.Adj (⟨⟨v, by omega⟩⟩ : W.{u}) ⟨⟨j, hj62⟩⟩ := hj.1
        exact this.symm

theorem iter_good (S : Set W.{u}) (r : ↥(Sᶜ)) (s : ℕ)
    (hs : ∀ v : W.{u}, v ∈ S → (v.down : ℕ) = s) :
    ∀ n R, Good S r R → Good S r (iter s n R) := by
  intro n
  induction n with
  | zero => intro R h; exact h
  | succ n ih => intro R h; exact ih _ (sweep_good S r s hs 62 le_rfl R h)

theorem conn (S : Set W.{u}) (s : Fin 63) (hs : ∀ v : W.{u}, v ∈ S ↔ (v.down : ℕ) = s) :
    (G.induce Sᶜ).Connected := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = (bif (s : ℕ) == 0 then 1 else 0) := ⟨_, rfl⟩
  have hr2 : r < 62 := by rw [hr]; cases ((s : ℕ) == 0) <;> simp
  have hr3 : r ≠ s := by
    rw [hr]; by_cases h : (s : ℕ) = 0
    · simp [h]
    · simp [h]; omega
  have hrS : (⟨⟨r, hr2⟩⟩ : W.{u}) ∈ Sᶜ := fun hm => hr3 ((hs _).1 hm)
  have g0 : Good S ⟨_, hrS⟩ (1 <<< r) := by
    intro i hi
    have : r = i := by simpa [Nat.one_shiftLeft, Nat.testBit_two_pow] using hi
    subst this
    exact ⟨hr2, hrS, Reachable.refl _⟩
  have g1 := iter_good S ⟨_, hrS⟩ s (fun v hv => (hs v).1 hv) 40 _ g0
  have key : ∀ a : ↥(Sᶜ), (G.induce Sᶜ).Reachable ⟨_, hrS⟩ a := by
    intro a
    have h1 := conn_check s a.1.down (fun hc => a.2 ((hs _).2 hc))
    rw [← hr] at h1
    obtain ⟨_, _, h⟩ := g1 _ h1
    exact h
  haveI : Nonempty ↥(Sᶜ) := ⟨⟨_, hrS⟩⟩
  exact ⟨fun a b => (key a).symm.trans (key b)⟩

theorem two_conn : IsKConnected (G.{u}) 2 := by
  refine ⟨by simp, fun S hS => ?_⟩
  have h01 : S.card = 0 ∨ S.card = 1 := by omega
  rcases h01 with h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    exact conn _ 62 (fun v => by
      have := v.down.isLt
      simp only [Finset.coe_empty, Set.mem_empty_iff_false, false_iff]
      intro hc
      have h62 : ((62 : Fin 63) : ℕ) = 62 := rfl
      omega)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    refine conn _ ⟨a.down, by have := a.down.isLt; omega⟩ (fun v => ?_)
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    exact ⟨fun h => by rw [h], fun h => ULift.down_injective (Fin.val_injective h)⟩

/-! ### the path -/

theorem path_adj : ∀ i : Fin 36, adjB i (i + 1 : ℕ) = true := by decide +kernel

theorem exists_path : ∀ n : ℕ, ∀ hn : n < 37, ∃ p : G.Walk (⟨⟨0, by omega⟩⟩ : W.{u})
    ⟨⟨n, by omega⟩⟩, p.IsPath ∧ p.length = n ∧ ∀ u, u ∈ p.support ↔ (u.down : ℕ) ≤ n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨Walk.nil, by simp, rfl, fun u => ?_⟩
    simp only [Walk.support_nil, List.mem_singleton, Nat.le_zero]
    exact ⟨fun h => by rw [h], fun h => ULift.down_injective (Fin.val_injective h)⟩
  | succ n ih =>
    intro hn
    obtain ⟨p, hp, hl, hs⟩ := ih (by omega)
    have ha : G.Adj (⟨⟨n, by omega⟩⟩ : W.{u}) ⟨⟨n + 1, by omega⟩⟩ := path_adj ⟨n, by omega⟩
    refine ⟨p.concat ha, hp.concat (by rw [hs]; simp) ha, by simp [hl], fun u => ?_⟩
    rw [Walk.support_concat, List.mem_append, hs, List.mem_singleton]
    constructor
    · rintro (h | h)
      · omega
      · rw [h]
    · intro h
      rcases Nat.lt_or_ge (u.down : ℕ) (n + 1) with h1 | h1
      · left; omega
      · right; exact ULift.down_injective (Fin.val_injective (by simp; omega))

theorem unbound : ∀ v : Fin 62, (v : ℕ) ≤ 36 → (v : ℕ) ≠ 0 → (v : ℕ) ≠ 36 →
    ∃ w : Fin 62, adjB v w = true ∧ 36 < (w : ℕ) := by decide +kernel

attribute [local irreducible] ok

theorem solution : ¬ (type_of% @Arxiv.«2402.04572».zhan_conjecture) := by
  intro H
  obtain ⟨p, hp, hl, hs⟩ := exists_path 36 (by omega)
  have h := H G 2 le_rfl two_conn (by simp) p hp (fun Q hQ => by
    have := ok_sound 63 ⟨⟨0, by omega⟩⟩ 1 0 ok_start (show Nat.testBit 1 0 = true by decide) ⟨⟨36, by omega⟩⟩ rfl Q hQ (by
      intro u _ hu
      have h0 : (u.down : ℕ) ≠ 0 := fun hc =>
        hu (ULift.down_injective (Fin.val_injective hc))
      have h5 : Nat.testBit (2 ^ 0) (u.down : ℕ) = false := by
        rw [Nat.testBit_two_pow]
        exact decide_eq_false (fun hc => h0 hc.symm)
      exact h5)
    omega)
  have he : {v | v ∈ p.support ∧ v ≠ ⟨⟨0, by omega⟩⟩ ∧ v ≠ ⟨⟨36, by omega⟩⟩ ∧
      ∀ w, G.Adj v w → w ∈ p.support} = (∅ : Set W) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨w, hw, hw2⟩ := unbound v.down ((hs v).1 h1)
      (fun hc => h2 (ULift.down_injective (Fin.val_injective hc)))
      (fun hc => h3 (ULift.down_injective (Fin.val_injective hc)))
    have := (hs ⟨w⟩).1 (h4 ⟨w⟩ hw)
    simp at this
    omega
  rw [he] at h
  simp at h

end Swarm
