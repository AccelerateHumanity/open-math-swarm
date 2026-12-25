
/-! ### differences -/
section T2
open Pointwise
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {α β γ : Type}

/-- the relation `y - x ∈ F` is definable -/
def T2 (L : FirstOrder.Language.{0,0}) [L.Structure ℤ] (F : Set ℤ) : Prop :=
  Df L (fun v : Fin 2 → ℤ => v 1 - v 0 ∈ F)

lemma T2.df {F : Set ℤ} (h : T2 L F) (i j : α) : Df L (fun v : α → ℤ => v j - v i ∈ F) :=
  Df.re h ![i, j]

/-- bounded differences -/
def D0 (L : FirstOrder.Language.{0,0}) [L.Structure ℤ] (k : ℤ) : Prop :=
  ∃ F : Set ℤ, F.Finite ∧ k ∈ F ∧ T2 L F

lemma T2.neg {F : Set ℤ} (h : T2 L F) : T2 L (-F) :=
  (h.df (1 : Fin 2) 0).congr fun v => by rw [Set.mem_neg, neg_sub]

lemma T2.inter {F G : Set ℤ} (h : T2 L F) (h' : T2 L G) : T2 L (F ∩ G) := Df.and h h'
lemma T2.union {F G : Set ℤ} (h : T2 L F) (h' : T2 L G) : T2 L (F ∪ G) := Df.or h h'
lemma T2.compl {F : Set ℤ} (h : T2 L F) : T2 L (Fᶜ) := Df.not h
lemma T2.sdiff {F G : Set ℤ} (h : T2 L F) (h' : T2 L G) : T2 L (F \ G) := Df.and h h'.not
lemma T2.zero : T2 L ({0} : Set ℤ) :=
  (Df.eq (0 : Fin 2) 1).congr fun v => by rw [Set.mem_singleton_iff]; omega

lemma D0.zero : D0 L 0 := ⟨{0}, Set.finite_singleton 0, rfl, T2.zero⟩
lemma D0.neg {k : ℤ} (h : D0 L k) : D0 L (-k) := by
  obtain ⟨F, hf, hk, h⟩ := h
  exact ⟨-F, hf.neg, by simpa using hk, h.neg⟩
lemma D0.add {k l : ℤ} (h : D0 L k) (h' : D0 L l) : D0 L (k + l) := by
  obtain ⟨F, hf, hk, h⟩ := h
  obtain ⟨G, hg, hl, h'⟩ := h'
  refine ⟨F + G, hf.add hg, Set.add_mem_add hk hl, ?_⟩
  have : Df L (fun v : Fin 2 → ℤ => ∃ z, z - v 0 ∈ F ∧ v 1 - z ∈ G) :=
    Df.ex1 ((h.df (α := Fin 2 ⊕ Unit) (.inl 0) (.inr ())).and
      (h'.df (α := Fin 2 ⊕ Unit) (.inr ()) (.inl 1)))
  refine this.congr fun v => ⟨fun ⟨z, h1, h2⟩ => ?_, fun hh => ?_⟩
  · exact ⟨_, h1, _, h2, by ring⟩
  · obtain ⟨f, hf, g, hg, e⟩ := hh
    simp only at e
    exact ⟨v 0 + f, by simpa using hf, by
      have : v 1 - (v 0 + f) = g := by omega
      rwa [this]⟩
lemma D0.sub {k l : ℤ} (h : D0 L k) (h' : D0 L l) : D0 L (k - l) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma common_F {B : Type} [Finite B] {o : B → ℤ} (h : ∀ e, D0 L (o e)) :
    ∃ F : Set ℤ, F.Finite ∧ T2 L F ∧ ∀ e, o e ∈ F := by
  choose F h1 h2 h3 using h
  refine ⟨⋃ e, F e, Set.finite_iUnion h1, ?_, fun e => Set.mem_iUnion.2 ⟨e, h2 e⟩⟩
  exact (Df.exι h3).congr fun v => by simp
end T2

lemma cover {S : Set ℤ} (h : S.Finite) : ∃ (s : ℕ) (P : Fin s → ℤ), ∀ z ∈ S, ∃ i, z = P i := by
  obtain ⟨s, f, hf⟩ := h.fin_param
  exact ⟨s, f, fun z hz => by
    have := hf.2 ▸ hz
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.symm⟩⟩

lemma bd_shift {α : Type} {P : (α → ℤ) → Prop} {m : ℤ} (h : Bd P m) (a : α → ℤ) (c : ℤ) :
    P (fun i => a i + c) ↔ P a :=
  h _ _ fun i j => ⟨by omega, fun _ => by omega⟩

lemma infinite_gap {S : Set ℤ} (h : S.Infinite) (N : ℤ) : ∃ d ∈ S, ∃ d' ∈ S, N < d' - d := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := h.nonempty
  refine h ((Set.finite_Icc (x - N) (x + N)).subset fun y hy => ?_)
  have := hc x hx y hy; have := hc y hy x hx
  constructor <;> omega

lemma bdd_abs {S : Set ℤ} (h : S.Finite) : ∃ N : ℤ, 0 ≤ N ∧ ∀ z ∈ S, -N ≤ z ∧ z ≤ N := by
  obtain ⟨M, hM⟩ := (h.image fun z => |z|).bddAbove
  refine ⟨max M 0, by omega, fun z hz => ?_⟩
  have : |z| ≤ M := hM ⟨z, hz, rfl⟩
  have := abs_le.1 this
  constructor <;> omega

/-! ### hitting sets -/
section hit
variable {L : FirstOrder.Language.{0,0}} [L.Structure ℤ] {γ : Type}

def Hit (H : Set (γ → ℤ)) {s : ℕ} (p : Fin s → ℤ) : Prop := ∀ w ∈ H, ∃ j i, w j = p i

lemma hit_finite [Finite γ] : ∀ (s : ℕ) (H : Set (γ → ℤ)),
    (∀ s' < s, ¬ ∃ p : Fin s' → ℤ, Hit H p) → {p : Fin s → ℤ | Hit H p}.Finite := by
  intro s
  induction s with
  | zero => intro H _; exact Set.toFinite _
  | succ s ih =>
    intro H hs
    have hne : H.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      exact hs 0 (by omega) ⟨Fin.elim0, fun w hw => by simp [hc] at hw⟩
    obtain ⟨w, hw⟩ := hne
    let H' : γ → Set (γ → ℤ) := fun j => {v | v ∈ H ∧ ∀ l, v l ≠ w j}
    have hfin : ∀ j, {q : Fin s → ℤ | Hit (H' j) q}.Finite := by
      intro j
      refine ih _ fun s' hs' ⟨q, hq⟩ => hs (s'+1) (by omega) ⟨Fin.cons (w j) q, fun v hv => ?_⟩
      by_cases hc : ∀ l, v l ≠ w j
      · obtain ⟨a, i, hi⟩ := hq v ⟨hv, hc⟩
        exact ⟨a, i.succ, by simpa using hi⟩
      · push Not at hc
        obtain ⟨l, hl⟩ := hc
        exact ⟨l, 0, by simpa using hl⟩
    refine (Set.finite_iUnion fun i : Fin (s+1) => Set.finite_iUnion fun j : γ =>
      (hfin j).image (fun q => (Fin.insertNth i (w j) q : Fin (s+1) → ℤ))).subset fun p hp => ?_
    obtain ⟨j, i, hij⟩ := hp w hw
    simp only [Set.mem_iUnion]
    refine ⟨i, j, fun k => p (i.succAbove k), ?_, ?_⟩
    · intro v hv
      obtain ⟨a, k, hk⟩ := hp v hv.1
      have : k ≠ i := fun e => hv.2 a (by rw [hk, e, hij])
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq this
      exact ⟨a, k', hk⟩
    · rw [hij]; exact Fin.insertNth_self_removeNth i p

lemma hitting (hL : ∀ {α : Type} [Finite α] {P : (α → ℤ) → Prop}, Df L P → Df Language.order P)
    [Finite γ] {H : ℤ → (γ → ℤ) → Prop}
    (hH : Df L (fun v : Unit ⊕ γ → ℤ => H (v (.inl ())) (fun j => v (.inr j)))) {C : ℤ}
    (hC : ∀ x w, H x w → ∃ j, |x - w j| ≤ C) :
    ∃ F : Set ℤ, F.Finite ∧ (∀ k ∈ F, D0 L k) ∧ ∀ x w, H x w → ∃ j, w j - x ∈ F := by
  classical
  have hsh : ∀ x w c, H (x + c) (fun j => w j + c) ↔ H x w := by
    intro x w c
    obtain ⟨m, _, hm⟩ := (hL hH).bd
    exact bd_shift hm (Sum.elim (fun _ => x) w) c
  have hex : ∃ s : ℕ, ∃ p : Fin s → ℤ, Hit {w | H 0 w} p := by
    obtain ⟨s, P, hP⟩ := cover (Set.finite_Icc (-C) C)
    refine ⟨s, P, fun w hw => ?_⟩
    obtain ⟨j, hj⟩ := hC 0 w hw
    have := abs_le.1 hj
    obtain ⟨i, hi⟩ := hP (w j) ⟨by omega, by omega⟩
    exact ⟨j, i, hi⟩
  let s := Nat.find hex
  have hs : ∃ p : Fin s → ℤ, Hit {w | H 0 w} p := Nat.find_spec hex
  have hmin : ∀ s' < s, ¬ ∃ p : Fin s' → ℤ, Hit {w | H 0 w} p := fun s' h => Nat.find_min hex h
  let F : Set ℤ := {k | ∃ p : Fin s → ℤ, Hit {w | H 0 w} p ∧ ∃ i, k = p i}
  have hF : F.Finite := by
    refine ((hit_finite s _ hmin).biUnion fun p _ => Set.finite_range p).subset ?_
    rintro k ⟨p, hp, i, rfl⟩
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, i, rfl⟩
  have hT : T2 L F := by
    have h1 : Df L (fun v : Fin 2 → ℤ => ∃ p : Fin s → ℤ,
        (∀ w : γ → ℤ, H (v 0) w → ∃ j i, w j = p i) ∧ ∃ i, v 1 = p i) := by
      refine Df.exF (.and (Df.allF (.imp ?_ (Df.exι fun j => Df.exι fun i => ?_))) (Df.exι fun i => ?_))
      · exact hH.re (β := (Fin 2 ⊕ Fin s) ⊕ γ) (Sum.elim (fun _ => .inl (.inl 0)) .inr)
      · exact Df.eq (α := (Fin 2 ⊕ Fin s) ⊕ γ) (.inr j) (.inl (.inr i))
      · exact Df.eq (α := Fin 2 ⊕ Fin s) (.inl 1) (.inr i)
    refine h1.congr fun v => ?_
    constructor
    · rintro ⟨p, hp, i, hi⟩
      refine ⟨fun i => p i - v 0, fun w hw => ?_, i, by simp [hi]⟩
      have := (hsh 0 w (v 0)).2 hw
      rw [zero_add] at this
      obtain ⟨j, i, h⟩ := hp _ this
      exact ⟨j, i, by simp only [← h]; ring⟩
    · rintro ⟨p, hp, i, hi⟩
      refine ⟨fun i => p i + v 0, fun w hw => ?_, i, by simp only [← hi]; ring⟩
      have := (hsh (v 0) w (- v 0)).2 hw
      rw [add_neg_cancel] at this
      obtain ⟨j, i, h⟩ := hp _ this
      exact ⟨j, i, by simp only [← h]; ring⟩
  refine ⟨F, hF, fun k hk => ⟨F, hF, hk, hT⟩, fun x w hw => ?_⟩
  obtain ⟨p, hp⟩ := hs
  have := (hsh x w (-x)).2 hw
  rw [add_neg_cancel] at this
  obtain ⟨j, i, h⟩ := hp _ this
  exact ⟨j, p, hp, i, by rw [← h]; ring⟩
end hit
