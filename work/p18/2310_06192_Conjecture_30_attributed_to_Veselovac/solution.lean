import Mathlib
namespace Swarm

/-- The complete binary tree `T_h` of depth `h`, with vertices numbered in heap order: the vertices are
`0, 1, ..., 2^(h+1) - 2`, the root is `0`, and the two children of `i` are `2i+1` and `2i+2`
(whenever these are smaller than `2^(h+1) - 1`). -/
def completeBinaryTree (h : ℕ) : SimpleGraph (Fin (2 ^ (h + 1) - 1)) :=
  SimpleGraph.fromRel fun u v => (v : ℕ) = 2 * (u : ℕ) + 1 ∨ (v : ℕ) = 2 * (u : ℕ) + 2

/-- A cup stacking move `u ↦ v` on configurations `C : V → ℕ` of cups on the graph `G`: both vertices carry
at least one cup, `dist(u,v) = C(u)`, and all cups of `u` are moved onto `v`. (As `C(u) ≥ 1`, `u ≠ v`.) -/
def Move {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C C' : V → ℕ) : Prop :=
  ∃ u v : V, 1 ≤ C u ∧ 1 ≤ C v ∧ G.dist u v = C u ∧
    C' = Function.update (Function.update C v (C u + C v)) u 0

/-- `G` is `r`-stackable: starting with one cup on every vertex, some finite sequence of moves
brings every cup onto `r`, i.e. leaves all vertices other than `r` empty. -/
def StackableOnto {V : Type*} [DecidableEq V] (G : SimpleGraph V) (r : V) : Prop :=
  ∃ C : V → ℕ, Relation.ReflTransGen (Move G) (fun _ => 1) C ∧ ∀ v, v ≠ r → C v = 0

/-- `G` is stackable: it is `r`-stackable for every vertex `r`. -/
def Stackable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop := ∀ r, StackableOnto G r

/-- Conjecture 30 of Fay, Hurlbert, Tennant, "Cup Stacking in Graphs" (arXiv:2310.06192), attributed there to
Veselovac, exactly as printed: the complete binary tree `T_h` with depth `h` is stackable for all `h ≥ 1`. -/
def Statement : Prop := ∀ h : ℕ, 1 ≤ h → Stackable (completeBinaryTree h)

/-! ### The disproof: `T_2` (7 vertices) is not stackable onto its root -/

/-- Table of distances in `T_2`. -/
def tab (u v : Fin 7) : ℕ :=
  (([[0,1,1,2,2,2,2],[1,0,2,1,1,3,3],[1,2,0,3,3,1,1],[2,1,3,0,2,4,4],
    [2,1,3,2,0,4,4],[2,3,1,4,4,0,2],[2,3,1,4,4,2,0]] : List (List ℕ)).getD u []).getD v 0

/-- Decidable form of adjacency in `T_2`. -/
def adjB (u v : Fin 7) : Prop :=
  u ≠ v ∧ (((v : ℕ) = 2 * (u : ℕ) + 1 ∨ (v : ℕ) = 2 * (u : ℕ) + 2) ∨
    ((u : ℕ) = 2 * (v : ℕ) + 1 ∨ (u : ℕ) = 2 * (v : ℕ) + 2))

instance (u v : Fin 7) : Decidable (adjB u v) := by unfold adjB; infer_instance

lemma adj_iff (u v : Fin 7) : (completeBinaryTree 2).Adj u v ↔ adjB u v := Iff.rfl

lemma tab_step : ∀ u v w : Fin 7, adjB u v → tab u w ≤ tab v w + 1 := by decide

lemma tab_next : ∀ u w : Fin 7, u ≠ w → ∃ v, adjB u v ∧ tab u w = tab v w + 1 := by decide

lemma tab_self : ∀ u : Fin 7, tab u u = 0 := by decide

lemma tab_le_length {u w : Fin 7} (p : (completeBinaryTree 2).Walk u w) : tab u w ≤ p.length := by
  induction p with
  | nil => simp [tab_self]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (tab_step _ _ _ ((adj_iff _ _).1 h)).trans (by omega)

lemma exists_walk (n : ℕ) : ∀ u w : Fin 7, tab u w = n →
    ∃ p : (completeBinaryTree 2).Walk u w, p.length = n := by
  induction n with
  | zero =>
    intro u w h
    by_cases e : u = w
    · subst e; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · obtain ⟨v, _, h2⟩ := tab_next u w e
      omega
  | succ n ih =>
    intro u w h
    by_cases e : u = w
    · subst e; rw [tab_self] at h; omega
    · obtain ⟨v, h1, h2⟩ := tab_next u w e
      obtain ⟨p, hp⟩ := ih v w (by omega)
      exact ⟨SimpleGraph.Walk.cons ((adj_iff _ _).2 h1) p, by simp [hp]⟩

lemma dist_eq (u w : Fin 7) : (completeBinaryTree 2).dist u w = tab u w := by
  obtain ⟨p, hp⟩ := exists_walk _ u w rfl
  apply le_antisymm
  · rw [← hp]; exact SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := (SimpleGraph.Walk.reachable p).exists_walk_length_eq_dist
    rw [← hq]; exact tab_le_length q

/-- The number of cups on vertex `i` in the configuration with code `s` (digits in base 8). -/
def dig (s : ℕ) (i : Fin 7) : ℕ := s / 8 ^ (i : ℕ) % 8

/-- Codes of the 401 configurations on `T_2` that can be reached from one cup per vertex. -/
def reach : List ℕ := [
  49, 56, 217, 224, 280, 385, 448, 553, 560, 707, 721, 728, 784, 833, 896, 1729, 1792, 2051, 2065, 2072,
  2688, 3073, 4137, 4144, 4291, 4305, 4312, 4368, 4417, 4480, 4641, 4648, 4802, 4809, 4816, 4872, 4928,
  5313, 5376, 5824, 6146, 6153, 6160, 6657, 7168, 8897, 8960, 10241, 12481, 12544, 12992, 14336, 16387,
  16401, 16408, 16898, 16905, 16912, 17409, 17920, 20608, 20993, 24577, 25088, 32795, 32809, 32816,
  32921, 32928, 32984, 33089, 33152, 33285, 33299, 33313, 33320, 33411, 33425, 33432, 33488, 33537,
  33600, 34307, 34433, 34496, 34832, 35392, 35840, 36869, 36883, 36897, 36904, 36995, 37009, 37016,
  37072, 37121, 37184, 37380, 37387, 37401, 37408, 37506, 37513, 37520, 37576, 37632, 37891, 38017,
  38080, 38528, 38920, 39424, 41475, 41601, 41664, 43008, 45059, 45185, 45248, 45696, 49168, 49672,
  50176, 53312, 53760, 57344, 68096, 86016, 98329, 98336, 98819, 98833, 98840, 99841, 102403, 102417,
  102424, 102914, 102921, 102928, 103040, 103425, 103936, 107009, 110593, 111104, 131075, 131201,
  131264, 131712, 135296, 135681, 163856, 164360, 164864, 167944, 168448, 172032, 196609, 197120,
  200704, 262171, 262185, 262192, 262297, 262304, 262360, 262465, 262528, 262661, 262675, 262689,
  262696, 262787, 262801, 262808, 262864, 262913, 262976, 263683, 263809, 263872, 264208, 264768,
  265216, 266245, 266259, 266273, 266280, 266371, 266385, 266392, 266448, 266497, 266560, 266756,
  266763, 266777, 266784, 266882, 266889, 266896, 266952, 267008, 267267, 267393, 267456, 267904,
  268296, 268800, 270851, 270977, 271040, 272384, 274435, 274561, 274624, 275072, 278544, 279048,
  279552, 282688, 283136, 286720, 294938, 294952, 295001, 295008, 295064, 295169, 295232, 295428,
  295442, 295456, 295491, 295505, 295512, 295568, 295617, 295680, 296450, 296464, 296513, 296576,
  296961, 297472, 299012, 299026, 299040, 299075, 299089, 299096, 299152, 299201, 299264, 299523,
  299530, 299544, 299586, 299593, 299600, 299656, 299712, 300034, 300097, 300160, 300552, 300608,
  301056, 303618, 303681, 303744, 304640, 307202, 307216, 307265, 307328, 307720, 307776, 308224,
  311297, 311808, 315392, 327705, 327712, 328195, 328209, 328216, 329217, 331779, 331793, 331800,
  332290, 332297, 332304, 332801, 333312, 336385, 339969, 340480, 360472, 360976, 361984, 364560,
  365064, 365120, 365568, 369152, 372736, 393218, 393281, 393344, 393792, 397376, 397824, 425985,
  426496, 430080, 458752, 526848, 544768, 557081, 557088, 557571, 557585, 557592, 558593, 561155,
  561169, 561176, 561666, 561673, 561680, 562177, 562688, 565761, 569345, 569856, 627200, 655361,
  655872, 659456, 786457, 786464, 786947, 786961, 786968, 787969, 790531, 790545, 790552, 791042,
  791049, 791056, 791168, 791553, 792064, 795137, 798721, 799232, 819224, 819728, 820736, 823312,
  823816, 823872, 824320, 827904, 831488, 856576, 917504, 1048579, 1048705, 1048768, 1049216, 1052800,
  1053185, 1081346, 1081409, 1081472, 1081920, 1085504, 1085952, 1114113, 1114624, 1118208, 1146880,
  1310736, 1311240, 1311744, 1314824, 1315328, 1318912, 1343489, 1344000, 1347584, 1572865, 1573376,
  1576960, 1605632
  ]

/-- The code after all cups of `u` have been moved onto `v`. -/
def next (s : ℕ) (u v : Fin 7) : ℕ := s + dig s u * 8 ^ (v : ℕ) - dig s u * 8 ^ (u : ℕ)

/-- Closure of `reach` under the moves of the game, as a Boolean test. -/
def closedTest : Bool :=
  reach.all fun s => (List.finRange 7).all fun u => (List.finRange 7).all fun v =>
    !(Nat.ble 1 (dig s u) && Nat.ble 1 (dig s v) && Nat.beq (tab u v) (dig s u)) ||
      (reach.any (fun t => Nat.beq t (next s u v)) &&
        (List.finRange 7).all fun i => Nat.beq (dig (next s u v) i)
          (if i = u then 0 else if i = v then dig s u + dig s v else dig s i))

lemma closedTest_true : closedTest = true := by decide +kernel

lemma start_mem : (299593 : ℕ) ∈ reach := by decide +kernel

lemma start_dig : ∀ i : Fin 7, dig 299593 i = 1 := by decide

lemma nonroot : ∀ s ∈ reach, ∃ i : Fin 7, i ≠ 0 ∧ dig s i ≠ 0 := by decide +kernel

lemma closed {s : ℕ} (hs : s ∈ reach) (u v : Fin 7) (hu : 1 ≤ dig s u) (hv : 1 ≤ dig s v)
    (hd : tab u v = dig s u) : next s u v ∈ reach ∧ ∀ i, dig (next s u v) i =
      if i = u then 0 else if i = v then dig s u + dig s v else dig s i := by
  have h := closedTest_true
  unfold closedTest at h
  rw [List.all_eq_true] at h
  have h1 := h s hs
  rw [List.all_eq_true] at h1
  have h2 := h1 u (List.mem_finRange u)
  rw [List.all_eq_true] at h2
  have h3 := h2 v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
    List.any_eq_true, List.all_eq_true, Nat.beq_eq] at h3
  rcases h3 with h3 | ⟨⟨t, ht, e⟩, h4⟩
  · exfalso
    have a1 : Nat.ble 1 (dig s u) = true := by rw [Nat.ble_eq]; exact hu
    have a2 : Nat.ble 1 (dig s v) = true := by rw [Nat.ble_eq]; exact hv
    have a3 : Nat.beq (tab u v) (dig s u) = true := by rw [Nat.beq_eq]; exact hd
    simp [a1, a2, a3] at h3
  · subst e
    exact ⟨ht, fun i => h4 i (List.mem_finRange i)⟩

lemma invariant (C : Fin 7 → ℕ)
    (h : Relation.ReflTransGen (Move (completeBinaryTree 2)) (fun _ => 1) C) :
    ∃ s ∈ reach, ∀ i : Fin 7, C i = dig s i := by
  induction h with
  | refl => exact ⟨299593, start_mem, fun i => (start_dig i).symm⟩
  | tail _ hm ih =>
    obtain ⟨s, hs, hC⟩ := ih
    obtain ⟨u, v, hu, hv, hd, rfl⟩ := hm
    rw [hC] at hu hv hd
    rw [dist_eq] at hd
    obtain ⟨h1, h2⟩ := closed hs u v hu hv hd
    refine ⟨_, h1, fun i => ?_⟩
    rw [h2 i]
    by_cases e : i = u
    · subst e; simp
    · rw [Function.update_of_ne e, ite_eq_right e]
      by_cases e' : i = v
      · subst e'; simp [hC]
      · rw [Function.update_of_ne e', ite_eq_right e', hC]

/-- The conjecture as printed is false: `T_2` cannot be stacked onto its root. -/
theorem solution : ¬ Statement := by
  intro H
  obtain ⟨C, hC, h0⟩ := H 2 (by norm_num) (0 : Fin 7)
  obtain ⟨s, hs, h⟩ := invariant C hC
  obtain ⟨i, hi, hne⟩ := nonroot s hs
  exact hne ((h i).symm.trans (h0 i hi))

end Swarm
