import Mathlib

namespace Swarm

/-- The length `min (|x - y|, v - |x - y|)` of the edge `{x, y}` of the complete graph `K_v`
with vertices labelled `0, ..., v - 1`. -/
def edgeLength (v x y : ℕ) : ℕ := min (Nat.dist x y) (v - Nat.dist x y)

/-- `L` is realizable in `K_v`: there is a Hamiltonian path `p 0, p 1, ..., p (v - 1)`
(an injective enumeration of the vertices `0, ..., v - 1`) whose multiset of edge lengths
is exactly `L`. -/
def Realizable (v : ℕ) (L : Multiset ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < v, p i < v) ∧ Set.InjOn p (Set.Iio v) ∧
    (Multiset.range (v - 1)).map (fun i => edgeLength v (p i) (p (i + 1))) = L

/-- The Coprime Buratti-Horak-Rosa Conjecture (Conjecture 1.3 of Agirseven and Ollis,
arXiv:2412.05750) holds for the support `{1, 6, 18}` at `v = 47`, `v = 49` and `v = 59`, the
three values left open in Theorem 5.3 there: every multiset `L` of size `v - 1` whose support
is `{1, 6, 18}` is realizable. (Here `18 ≤ v / 2`, and `1, 6, 18` are coprime to `v`, so the
hypotheses of the conjecture hold for each of these `L`; see `hypotheses_hold`.) -/
def Statement : Prop :=
  ∀ v ∈ ({47, 49, 59} : Finset ℕ), ∀ L : Multiset ℕ,
    Multiset.card L = v - 1 → L.toFinset = {1, 6, 18} → Realizable v L

/-- The range and coprimality hypotheses of Conjecture 1.3 are automatic here. -/
theorem hypotheses_hold : ∀ v ∈ ({47, 49, 59} : Finset ℕ), ∀ x ∈ ({1, 6, 18} : Finset ℕ),
    1 ≤ x ∧ x ≤ v / 2 ∧ Nat.gcd v x = 1 := by decide

/-- The six steps `±1, ±6, ±18` modulo `v`. -/
def st (v : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 18
  | 3 => v - 1
  | 4 => v - 6
  | _ => v - 18

/-- Walk `n` steps read off the base-6 digits of `code`, starting at `pos`, never entering a
vertex of the bit set `mask`; `b`, `c` count the steps `±6`, `±18` and must end at `tb`, `tc`. -/
def go (v tb tc : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, b, c => b == tb && c == tc
  | n + 1, code, pos, mask, b, c =>
    let d := code % 6
    let q := (pos + st v d) % v
    if mask.testBit q then false
    else go v tb tc n (code / 6) q (mask ||| 2 ^ q)
      (if d % 3 = 1 then b + 1 else b) (if d % 3 = 2 then c + 1 else c)

/-- The list of edge lengths along a list of vertices. -/
def lens (v : ℕ) : List ℕ → List ℕ
  | x :: y :: l => edgeLength v x y :: lens v (y :: l)
  | _ => []

/-- Check a row of certificates, with `c` increasing by one. -/
def checkRow (v b : ℕ) : ℕ → List ℕ → Bool
  | c, [] => b + c == v - 1
  | c, t :: ts => go v b c (v - 1) t 0 1 0 0 && checkRow v b (c + 1) ts

/-- Check a table of certificates, with `b` increasing by one. -/
def checkTable (v : ℕ) : ℕ → List (List ℕ) → Bool
  | b, [] => b + 2 == v
  | b, r :: rs => checkRow v b 1 r && checkTable v (b + 1) rs

theorem edgeLength_add {v pos s t : ℕ} (hp : pos < v) (hs : s < v) (ht : 2 * t ≤ v)
    (h : s = t ∨ s = v - t) : edgeLength v pos ((pos + s) % v) = t := by
  have key : (pos + s) % v = if pos + s < v then pos + s else pos + s - v := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [key]
  unfold edgeLength Nat.dist
  split_ifs <;> omega

theorem st_cases (v : ℕ) : ∀ d < 6,
    ((if d % 3 = 1 then 6 else if d % 3 = 2 then 18 else 1) = 1 ∧ (st v d = 1 ∨ st v d = v - 1)) ∨
    ((if d % 3 = 1 then 6 else if d % 3 = 2 then 18 else 1) = 6 ∧ (st v d = 6 ∨ st v d = v - 6)) ∨
    ((if d % 3 = 1 then 6 else if d % 3 = 2 then 18 else 1) = 18 ∧ (st v d = 18 ∨ st v d = v - 18))
  | 0, _ => Or.inl ⟨by norm_num, Or.inl rfl⟩
  | 1, _ => Or.inr (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  | 2, _ => Or.inr (Or.inr ⟨by norm_num, Or.inl rfl⟩)
  | 3, _ => Or.inl ⟨by norm_num, Or.inr rfl⟩
  | 4, _ => Or.inr (Or.inl ⟨by norm_num, Or.inr rfl⟩)
  | 5, _ => Or.inr (Or.inr ⟨by norm_num, Or.inr rfl⟩)
  | n + 6, h => absurd h (by omega)

theorem st_length {v pos d : ℕ} (hv : 36 ≤ v) (hp : pos < v) (hd : d < 6) :
    edgeLength v pos ((pos + st v d) % v) =
      if d % 3 = 1 then 6 else if d % 3 = 2 then 18 else 1 := by
  rcases st_cases v d hd with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;>
    exact edgeLength_add hp (by omega) (by omega) h

theorem go_sound (v tb tc : ℕ) (hv : 36 ≤ v) : ∀ n code pos mask b c, pos < v →
    go v tb tc n code pos mask b c = true →
    ∃ l : List ℕ, l.length = n ∧ (∀ x ∈ l, x < v ∧ mask.testBit x = false) ∧ l.Nodup ∧
      ∃ a, (lens v (pos :: l) : Multiset ℕ) + (Multiset.replicate b 6 + Multiset.replicate c 18)
        = Multiset.replicate a 1 + (Multiset.replicate tb 6 + Multiset.replicate tc 18) := by
  intro n
  induction n with
  | zero =>
    intro code pos mask b c _ h
    simp only [go, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by simp, by simp, 0, by simp [lens]⟩
  | succ n ih =>
    intro code pos mask b c hp h
    simp only [go] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hm
      have hq : (pos + st v (code % 6)) % v < v := Nat.mod_lt _ (by omega)
      obtain ⟨l, hl, hx, hn, a, ha⟩ := ih _ _ _ _ _ hq h
      refine ⟨(pos + st v (code % 6)) % v :: l, by simp [hl], ?_, ?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact ⟨hq, by simpa using hm⟩
        · have := hx x hx'
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact ⟨this.1, this.2.1⟩
      · refine List.nodup_cons.2 ⟨fun hmem => ?_, hn⟩
        have := (hx _ hmem).2
        rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
        simp at this
      · have hlen : edgeLength v pos ((pos + st v (code % 6)) % v) =
            if code % 6 % 3 = 1 then 6 else if code % 6 % 3 = 2 then 18 else 1 := by
          exact st_length hv hp (Nat.mod_lt _ (by norm_num))
        simp only [lens, ← Multiset.cons_coe, hlen]
        rw [Multiset.cons_add]
        by_cases h1 : code % 6 % 3 = 1
        · refine ⟨a, ?_⟩
          have h2 : ¬ code % 6 % 3 = 2 := by omega
          simp only [h1, h2, ite_true, ite_false] at ha ⊢
          rw [← ha, Multiset.replicate_succ, Multiset.cons_add, Multiset.add_cons]
          simp
        · by_cases h2 : code % 6 % 3 = 2
          · refine ⟨a, ?_⟩
            simp only [h1, h2, ite_true, ite_false] at ha ⊢
            rw [← ha, Multiset.replicate_succ, Multiset.add_cons, Multiset.add_cons]
            simp
          · refine ⟨a + 1, ?_⟩
            simp only [h1, h2, ite_false] at ha ⊢
            rw [Multiset.replicate_succ, Multiset.cons_add, ← ha]

theorem lens_eq (v : ℕ) : ∀ l : List ℕ,
    (List.range (l.length - 1)).map (fun i => edgeLength v (l.getD i 0) (l.getD (i + 1) 0))
      = lens v l
  | [] => by simp [lens]
  | [x] => by simp [lens]
  | x :: y :: l => by
    have ih := lens_eq v (y :: l)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, lens, ← ih]
    rfl

theorem lens_length (v : ℕ) (l : List ℕ) : (lens v l).length = l.length - 1 := by
  rw [← lens_eq]; simp

theorem realizable_of_go {v a b c code : ℕ} (hv : 36 ≤ v) (habc : a + b + c = v - 1)
    (h : go v b c (v - 1) code 0 1 0 0 = true) :
    Realizable v (Multiset.replicate a 1 + (Multiset.replicate b 6 + Multiset.replicate c 18)) := by
  obtain ⟨l, hl, hx, hn, a', ha⟩ := go_sound v b c hv _ _ _ _ _ _ (by omega) h
  have h0 : (0 :: l).Nodup := List.nodup_cons.2 ⟨fun h0 => by
    have := (hx 0 h0).2
    simp at this, hn⟩
  have hlt : ∀ x ∈ (0 :: l), x < v := by
    intro x hx'
    rcases List.mem_cons.1 hx' with rfl | hx'
    · omega
    · exact (hx x hx').1
  have hlen : (0 :: l).length = v := by simp [hl]; omega
  have hcard := congrArg Multiset.card ha
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.coe_card, lens_length, hlen] at hcard
  have haa : a' = a := by omega
  subst haa
  refine ⟨fun i => (0 :: l).getD i 0, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (0 :: l).length := by omega
    show (0 :: l).getD i 0 < v
    rw [List.getD_eq_getElem _ _ hi']
    exact hlt _ (List.getElem_mem hi')
  · intro i hi j hj hij
    have hi' : i < (0 :: l).length := by rw [hlen]; exact hi
    have hj' : j < (0 :: l).length := by rw [hlen]; exact hj
    replace hij : (0 :: l).getD i 0 = (0 :: l).getD j 0 := hij
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
    exact (List.Nodup.getElem_inj_iff h0).1 hij
  · have := lens_eq v (0 :: l)
    rw [hlen] at this
    rw [← ha, ← this]
    simp only [Multiset.replicate_zero, add_zero]
    rfl

theorem checkRow_sound {v b : ℕ} : ∀ (ts : List ℕ) (c₀ : ℕ), checkRow v b c₀ ts = true →
    ∀ c, c₀ ≤ c → b + c < v - 1 → ∃ t, go v b c (v - 1) t 0 1 0 0 = true
  | [], c₀, h, c, h1, h2 => by
    simp only [checkRow, beq_iff_eq] at h
    omega
  | t :: ts, c₀, h, c, h1, h2 => by
    simp only [checkRow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact ⟨t, h.1⟩
    · exact checkRow_sound ts _ h.2 c h3 h2

theorem checkTable_sound {v : ℕ} : ∀ (rs : List (List ℕ)) (b₀ : ℕ), checkTable v b₀ rs = true →
    ∀ b c, b₀ ≤ b → 1 ≤ c → b + c < v - 1 → ∃ t, go v b c (v - 1) t 0 1 0 0 = true
  | [], b₀, h, b, c, h1, hc, h2 => by
    simp only [checkTable, beq_iff_eq] at h
    omega
  | r :: rs, b₀, h, b, c, h1, hc, h2 => by
    simp only [checkTable, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact checkRow_sound r 1 h.1 c hc h2
    · exact checkTable_sound rs _ h.2 b c h3 hc h2

theorem realizable_of_table {v : ℕ} (hv : 36 ≤ v) (rs : List (List ℕ))
    (h : checkTable v 1 rs = true) (L : Multiset ℕ) (hc : Multiset.card L = v - 1)
    (hs : L.toFinset = {1, 6, 18}) : Realizable v L := by
  have hL : L = Multiset.replicate (L.count 1) 1 +
      (Multiset.replicate (L.count 6) 6 + Multiset.replicate (L.count 18) 18) := by
    ext x
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases hx : x ∈ L
    · have : x ∈ L.toFinset := Multiset.mem_toFinset.2 hx
      rw [hs] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> simp
    · have h1 : (1 : ℕ) ∈ L := by rw [← Multiset.mem_toFinset, hs]; decide
      have h6 : (6 : ℕ) ∈ L := by rw [← Multiset.mem_toFinset, hs]; decide
      have h18 : (18 : ℕ) ∈ L := by rw [← Multiset.mem_toFinset, hs]; decide
      have n1 : 1 ≠ x := fun e => hx (e ▸ h1)
      have n6 : 6 ≠ x := fun e => hx (e ▸ h6)
      have n18 : 18 ≠ x := fun e => hx (e ▸ h18)
      simp [Multiset.count_eq_zero_of_notMem hx, n1, n6, n18]
  have p1 : 0 < L.count 1 := Multiset.count_pos.2 (by rw [← Multiset.mem_toFinset, hs]; decide)
  have p6 : 0 < L.count 6 := Multiset.count_pos.2 (by rw [← Multiset.mem_toFinset, hs]; decide)
  have p18 : 0 < L.count 18 := Multiset.count_pos.2 (by rw [← Multiset.mem_toFinset, hs]; decide)
  have hsum : L.count 1 + L.count 6 + L.count 18 = v - 1 := by
    have := congrArg Multiset.card hL
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    omega
  obtain ⟨t, ht⟩ := checkTable_sound rs 1 h (L.count 6) (L.count 18) p6 p18 (by omega)
  rw [hL]
  exact realizable_of_go hv hsum ht
