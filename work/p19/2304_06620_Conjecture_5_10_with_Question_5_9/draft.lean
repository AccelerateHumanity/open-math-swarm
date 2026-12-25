import Mathlib

namespace Swarm

/-- Conjecture 5.10 (with Question 5.9) of Karandikar and Dutta, "Improved lower bounds for
Queen's Domination via an exactly-solvable relaxation", arXiv:2304.06620.
Let `e ≥ 1` and let `S ⊆ {0, 1, …, e-1}` be such that for all `x, y ∈ S` (not necessarily
distinct), `x + y mod e ∈ S` or `x - y mod e ∈ S`. If `|S|` is odd then
(i) `0 ∈ S` and (ii) `S ∪ {e}` is symmetric about `e/2`.
Here `x - y mod e` is written `(x + e - y) % e`, which is the residue of `x - y` for `y < e`. -/
def Statement : Prop :=
  ∀ e : ℕ, 1 ≤ e → ∀ S : Finset ℕ, S ⊆ Finset.range e →
    (∀ x ∈ S, ∀ y ∈ S, (x + y) % e ∈ S ∨ (x + e - y) % e ∈ S) →
    Odd S.card → 0 ∈ S ∧ ∀ x ∈ insert e S, e - x ∈ insert e S

/-- A finset closed under negation with no element equal to its own negative has even size. -/
theorem even_card_of_neg {G : Type*} [AddCommGroup G] [DecidableEq G] :
    ∀ (n : ℕ) (S : Finset G), S.card = n → (∀ x ∈ S, -x ∈ S) → (∀ x ∈ S, -x ≠ x) →
      Even S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hc h1 h2
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hmx : -x ∈ S.erase x := Finset.mem_erase.mpr ⟨h2 x hx, h1 x hx⟩
    have hpos := Finset.card_pos.mpr ⟨_, hmx⟩
    have hc1 := Finset.card_erase_of_mem hmx
    have hc2 := Finset.card_erase_of_mem hx
    have hS' : Even ((S.erase x).erase (-x)).card := by
      refine ih _ (by omega) _ rfl ?_ ?_
      · intro y hy
        have hy1 := Finset.ne_of_mem_erase hy
        have hy2 := Finset.mem_of_mem_erase hy
        have hy3 := Finset.ne_of_mem_erase hy2
        have hy4 := Finset.mem_of_mem_erase hy2
        refine Finset.mem_erase.mpr ⟨fun h => hy3 (neg_inj.mp h), Finset.mem_erase.mpr ⟨?_, h1 y hy4⟩⟩
        intro h; exact hy1 (by rw [← h, neg_neg])
      · intro y hy
        exact h2 y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
    obtain ⟨r, hr⟩ := hS'
    exact ⟨r + 1, by omega⟩

/-- If `S` satisfies the sum-or-difference condition and `0 ∉ S`, then `-x ∈ S` for every
`x ∈ S` of finite order. -/
theorem neg_mem_of_zero_not_mem {G : Type*} [AddCommGroup G] (S : Finset G)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∨ x - y ∈ S) (h0 : (0 : G) ∉ S) (x : G) (hx : x ∈ S)
    (n : ℕ) (hn0 : 0 < n) (hn : n • x = 0) : -x ∈ S := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ m • x ∉ S := ⟨n, hn0, by rw [hn]; exact h0⟩
  have hm : 1 ≤ Nat.find hex ∧ Nat.find hex • x ∉ S := Nat.find_spec hex
  have hlt : ∀ j, 1 ≤ j → j < Nat.find hex → j • x ∈ S := fun j hj hjm => by
    by_contra h; exact Nat.find_min hex hjm ⟨hj, h⟩
  have hm2 : 2 ≤ Nat.find hex := by
    by_contra h
    have h1 : Nat.find hex = 1 := by omega
    exact hm.2 (by rw [h1, one_smul]; exact hx)
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (Nat.find hex)
  · have hkS := hlt k (by omega) (by omega)
    rcases hS _ hkS _ hkS with h | h
    · rw [← add_nsmul] at h
      have e1 : k + k = Nat.find hex := by omega
      rw [e1] at h; exact absurd h hm.2
    · rw [sub_self] at h; exact absurd h h0
  · have h1 := hlt k (by omega) (by omega)
    have h2 := hlt (k + 1) (by omega) (by omega)
    rcases hS _ h1 _ h2 with h | h
    · rw [← add_nsmul] at h
      have e1 : k + (k + 1) = Nat.find hex := by omega
      rw [e1] at h; exact absurd h hm.2
    · have e1 : k • x - (k + 1) • x = -x := by rw [add_nsmul, one_smul]; abel
      rwa [e1] at h

/-- Part (i) in any abelian group of finite exponent: an odd-size set with the
sum-or-difference property contains `0`. -/
theorem zero_mem_of_odd {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∨ x - y ∈ S)
    (hn : ∀ x : G, ∃ n, 0 < n ∧ n • x = 0) (hodd : Odd S.card) : (0 : G) ∈ S := by
  by_contra h0
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx => by
    obtain ⟨n, h1, h2⟩ := hn x
    exact neg_mem_of_zero_not_mem S hS h0 x hx n h1 h2
  have hne : ∀ x ∈ S, -x ≠ x := by
    intro x hx hxx
    rcases hS x hx x hx with h | h
    · have e1 : x + x = 0 := by
        calc x + x = x + -x := by rw [hxx]
          _ = 0 := add_neg_cancel x
      rw [e1] at h; exact h0 h
    · rw [sub_self] at h; exact h0 h
  exact (Nat.not_even_iff_odd.mpr hodd) (even_card_of_neg _ S rfl hneg hne)

/-- Part (i) of Conjecture 5.10, in the paper's own formulation (proved). -/
theorem part_i : ∀ e : ℕ, 1 ≤ e → ∀ S : Finset ℕ, S ⊆ Finset.range e →
    (∀ x ∈ S, ∀ y ∈ S, (x + y) % e ∈ S ∨ (x + e - y) % e ∈ S) →
    Odd S.card → 0 ∈ S := by
  intro e he S hsub hS hodd
  have hlt : ∀ x ∈ S, x < e := fun x hx => Finset.mem_range.mp (hsub hx)
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod e)) (S : Set ℕ) := by
    intro a ha b hb hab
    have := (ZMod.natCast_eq_natCast_iff' a b e).mp hab
    rwa [Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] at this
  set S' := S.image (fun n : ℕ => (n : ZMod e)) with hS'
  have hcard : S'.card = S.card := Finset.card_image_of_injOn hinj
  have hS2 : ∀ u ∈ S', ∀ v ∈ S', u + v ∈ S' ∨ u - v ∈ S' := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rcases hS x hx y hy with h | h
    · left
      have e1 : (((x + y) % e : ℕ) : ZMod e) = (x : ZMod e) + y := by
        rw [ZMod.natCast_mod]; push_cast; ring
      rw [← e1]; exact Finset.mem_image_of_mem _ h
    · right
      have hy' : y ≤ x + e := by have := hlt y hy; omega
      have e1 : (((x + e - y) % e : ℕ) : ZMod e) = (x : ZMod e) - y := by
        rw [ZMod.natCast_mod, Nat.cast_sub hy']; push_cast; rw [ZMod.natCast_self]; ring
      rw [← e1]; exact Finset.mem_image_of_mem _ h
  have hn : ∀ u : ZMod e, ∃ n, 0 < n ∧ n • u = 0 :=
    fun u => ⟨e, he, by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have h0 := zero_mem_of_odd S' hS2 hn (by rw [hcard]; exact hodd)
  obtain ⟨z, hz, hz0⟩ := Finset.mem_image.mp h0
  have : z % e = 0 % e := (ZMod.natCast_eq_natCast_iff' z 0 e).mp (by simpa using hz0)
  rw [Nat.mod_eq_of_lt (hlt z hz), Nat.zero_mod] at this
  rw [← this]; exact hz

theorem solution : Statement := by
  intro e he S hsub hS hodd
  refine ⟨part_i e he S hsub hS hodd, ?_⟩
  sorry

end Swarm
