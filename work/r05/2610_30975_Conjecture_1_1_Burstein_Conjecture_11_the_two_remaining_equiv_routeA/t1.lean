import Mathlib
namespace Swarm

/-- Type of a value: `M` right-to-left maximum, `D` other descent top, `U` the rest. -/
inductive Ty | M | D | U
deriving DecidableEq

abbrev Fn := List ℕ → ℤ

def opM (φ : Fn) : Fn := fun s => if s = [] then 0 else φ s + φ s.tail

def dA : Fn → Fn
  | _, [] => 0
  | φ, b :: t => (if b ≠ 0 ∧ t ≠ [] then φ (1 :: t) + φ t else 0) + dA (fun x => φ (0 :: x)) t
termination_by _ s => s.length

def uA (φ : Fn) : Fn := fun s =>
  if s = [] then 0 else φ (1 :: s) + φ s + dA (fun x => φ (0 :: x)) s

def inc (x : List ℕ) : List ℕ := (x.headD 0 + 1) :: x

def dBa : Fn → ℕ → List ℕ → ℤ
  | _, 0, _ => 0
  | _, _ + 1, [] => 0
  | φ, d + 1, a :: t => φ (1 :: a :: t) + φ (0 :: t) + dBa (fun x => φ (inc x)) d t

def dB (φ : Fn) : Fn := fun s => dBa φ (s.headD 0) s.tail

def uB (φ : Fn) : Fn := fun s =>
  if s = [] then 0 else φ (1 :: s) + φ (0 :: s.tail) + dB (fun x => φ (inc x)) s

lemma dA_add (φ ψ : Fn) (s : List ℕ) : dA (fun x => φ x + ψ x) s = dA φ s + dA ψ s := by
  induction s generalizing φ ψ with
  | nil => simp [dA]
  | cons b t ih => simp only [dA]; rw [ih]; split_ifs <;> ring

lemma dBa_add (φ ψ : Fn) (d : ℕ) (s : List ℕ) :
    dBa (fun x => φ x + ψ x) d s = dBa φ d s + dBa ψ d s := by
  induction d generalizing φ ψ s with
  | zero => simp [dBa]
  | succ d ih => cases s with
    | nil => simp [dBa]
    | cons a t => simp only [dBa]; rw [ih]; ring

lemma dB_add (φ ψ : Fn) (s : List ℕ) : dB (fun x => φ x + ψ x) s = dB φ s + dB ψ s :=
  dBa_add _ _ _ _

@[simp] lemma dA_nil (φ : Fn) : dA φ [] = 0 := by simp [dA]
@[simp] lemma dB_nil (φ : Fn) : dB φ [] = 0 := by simp [dB, dBa]
@[simp] lemma uA_nil (φ : Fn) : uA φ [] = 0 := by simp [uA]
@[simp] lemma uB_nil (φ : Fn) : uB φ [] = 0 := by simp [uB]
@[simp] lemma opM_nil (φ : Fn) : opM φ [] = 0 := by simp [opM]

lemma dA_zero (φ : Fn) (s : List ℕ) : dA φ (0 :: s) = dA (fun x => φ (0 :: x)) s := by
  simp [dA]
lemma dA_one (φ : Fn) (s : List ℕ) : dA φ (1 :: s) = uA φ s := by
  by_cases h : s = [] <;> simp [dA, uA, h]
lemma dB_zero (φ : Fn) (s : List ℕ) : dB φ (0 :: s) = 0 := by simp [dB, dBa]
lemma dB_one (φ : Fn) (s : List ℕ) (h : s ≠ []) :
    dB φ (1 :: s) = φ (1 :: s) + φ (0 :: s.tail) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [dB, dBa]
lemma dB_inc (φ : Fn) (s : List ℕ) : dB φ (inc s) = uB φ s := by
  cases s with
  | nil => simp [dB, inc, dBa]
  | cons a t => simp [dB, inc, dBa, uB]

/-- Relations shared by both systems. -/
structure Rel (d u : Fn → Fn) : Prop where
  r1 : ∀ φ, u (opM φ) = fun s => u φ s + d φ s + opM φ s
  r2 : ∀ φ, u (d (opM φ)) = fun s => u (d φ) s + d (d φ) s + d (opM φ) s + opM φ s
  r3 : ∀ φ, u (d (d φ)) = fun s => d (u (d φ)) s + u (d φ) s - d (u φ) s

lemma uA_opM (φ : Fn) : uA (opM φ) = fun s => uA φ s + dA φ s + opM φ s := by
  funext s
  by_cases h : s = []
  · simp [h]
  · have : (fun x => opM φ (0 :: x)) = fun x => φ (0 :: x) + φ x := by funext x; simp [opM]
    simp only [uA, h, ite_false, this, dA_add]
    simp [opM, h]; ring

lemma uA_dA (φ : Fn) : uA (dA φ) = fun s => uA φ s + dA φ s + dA (dA (fun x => φ (0 :: x))) s := by
  funext s
  by_cases h : s = []
  · simp [h]
  · have : (fun x => dA φ (0 :: x)) = dA (fun x => φ (0 :: x)) := by funext x; rw [dA_zero]
    conv_lhs => simp only [uA, h, ite_false, this, dA_one]
    simp [uA, h]

lemma relA : Rel dA uA where
  r1 := uA_opM
  r2 φ := by
    have h1 : (fun x => opM φ (0 :: x)) = fun x => φ (0 :: x) + φ x := by funext x; simp [opM]
    have h2 : dA (fun x => φ (0 :: x) + φ x) = fun s => dA (fun x => φ (0 :: x)) s + dA φ s := by
      funext s; rw [dA_add]
    rw [uA_dA, uA_dA, uA_opM, h1, h2]
    funext s; rw [dA_add]; ring
  r3 φ := by
    have h1 : (fun x => dA φ (0 :: x)) = dA (fun x => φ (0 :: x)) := by funext x; rw [dA_zero]
    rw [uA_dA (dA φ), h1, uA_dA φ]
    funext s; rw [dA_add, dA_add]; ring

lemma uB_opM (φ : Fn) : uB (opM φ) = fun s => uB φ s + dB φ s + opM φ s := by
  funext s
  by_cases h : s = []
  · simp [h]
  · have : (fun x => opM φ (inc x)) = fun x => φ (inc x) + φ x := by funext x; simp [opM, inc]
    simp only [uB, h, ite_false, this, dB_add]
    simp [opM, h]; ring

lemma uB_dB (φ : Fn) :
    uB (dB φ) = fun s => (if s = [] then 0 else φ (1 :: s) + φ (0 :: s.tail)) + dB (uB φ) s := by
  funext s
  by_cases h : s = []
  · simp [h]
  · have : (fun x => dB φ (inc x)) = uB φ := by funext x; rw [dB_inc]
    simp only [uB, h, ite_false, this, dB_one _ _ h, dB_zero]
    ring

lemma relB : Rel dB uB where
  r1 := uB_opM
  r2 φ := by
    rw [uB_dB, uB_dB, uB_opM]
    funext s; rw [dB_add, dB_add]
    by_cases h : s = [] <;> simp [h, opM]; ring
  r3 φ := by
    rw [uB_dB (dB φ), uB_dB φ]
    funext s
    by_cases h : s = []
    · simp [h]
    · simp only [h, ite_false, dB_one _ _ h, dB_zero]; 
      ring

def φ0 : Fn := fun s => if s = [] then 1 else 0

def ev (d u : Fn → Fn) : List Ty → Fn
  | [] => φ0
  | .M :: w => opM (ev d u w)
  | .D :: w => d (ev d u w)
  | .U :: w => u (ev d u w)

structure Lin (d : Fn → Fn) : Prop where
  add : ∀ φ ψ, d (fun x => φ x + ψ x) = fun s => d φ s + d ψ s

lemma Lin.sub {d} (h : Lin d) (φ ψ : Fn) : d (fun x => φ x - ψ x) = fun s => d φ s - d ψ s := by
  have := h.add (fun x => φ x - ψ x) ψ
  simp only [sub_add_cancel] at this
  funext s; have := congrFun this s; linarith

lemma linA : Lin dA := ⟨fun φ ψ => by funext s; exact dA_add φ ψ s⟩
lemma linB : Lin dB := ⟨fun φ ψ => by funext s; exact dB_add φ ψ s⟩
lemma linuA : Lin uA := ⟨fun φ ψ => by
  funext s; by_cases h : s = [] <;> simp [uA, h]; rw [dA_add]; ring⟩
lemma linuB : Lin uB := ⟨fun φ ψ => by
  funext s; by_cases h : s = [] <;> simp [uB, h]; rw [dB_add]; ring⟩
lemma linM : Lin opM := ⟨fun φ ψ => by
  funext s; by_cases h : s = [] <;> simp [opM, h]; ring⟩

section
variable {d u : Fn → Fn} (hd : Lin d) (hu : Lin u) (hr : Rel d u)
include hd hu hr

lemma ev_r1 (x y : List Ty) : ev d u (x ++ .U :: .M :: y) = fun s =>
    ev d u (x ++ .U :: y) s + ev d u (x ++ .D :: y) s + ev d u (x ++ .M :: y) s := by
  induction x with
  | nil => simp only [List.nil_append, ev]; exact hr.r1 _
  | cons t x ih =>
    cases t <;> simp only [List.cons_append, ev, ih]
    · rw [linM.add, linM.add]
    · rw [hd.add, hd.add]
    · rw [hu.add, hu.add]

lemma ev_r2 (x y : List Ty) : ev d u (x ++ .U :: .D :: .M :: y) = fun s =>
    ev d u (x ++ .U :: .D :: y) s + ev d u (x ++ .D :: .D :: y) s
     + ev d u (x ++ .D :: .M :: y) s + ev d u (x ++ .M :: y) s := by
  induction x with
  | nil => simp only [List.nil_append, ev]; exact hr.r2 _
  | cons t x ih =>
    cases t <;> simp only [List.cons_append, ev, ih]
    · rw [linM.add, linM.add, linM.add]
    · rw [hd.add, hd.add, hd.add]
    · rw [hu.add, hu.add, hu.add]

lemma ev_r3 (x y : List Ty) : ev d u (x ++ .U :: .D :: .D :: y) = fun s =>
    ev d u (x ++ .D :: .U :: .D :: y) s + ev d u (x ++ .U :: .D :: y) s
     - ev d u (x ++ .D :: .U :: y) s := by
  induction x with
  | nil => simp only [List.nil_append, ev]; exact hr.r3 _
  | cons t x ih =>
    cases t <;> simp only [List.cons_append, ev, ih]
    · rw [linM.sub, linM.add]
    · rw [hd.sub, hd.add]
    · rw [hu.sub, hu.add]
end

lemma ev_nil_state {d u : Fn → Fn} (h1 : ∀ φ, d φ [] = 0) (h2 : ∀ φ, u φ [] = 0) (w : List Ty) :
    ev d u w [] = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp [ev, φ0]
  | cons t w => cases t <;> simp [ev, h1, h2]

/-- words without `U` -/
lemma ev_noU (w : List Ty) (hw : Ty.U ∉ w) : ev dA uA w [0] = ev dB uB w [0] := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    simp only [List.mem_cons, not_or] at hw
    cases t
    · simp only [ev, opM]
      simp [ih hw.2, ev_nil_state dA_nil uA_nil, ev_nil_state dB_nil uB_nil]
    · simp [ev, dA, dB, dBa]
    · exact absurd rfl hw.1

lemma uA_φ0 : uA φ0 = fun _ => 0 := by
  have h0 : ∀ s, dA (fun _ => 0) s = 0 := by
    intro s; induction s with
    | nil => simp
    | cons b t ih => simp [dA, ih]
  funext s; by_cases h : s = [] <;> simp [uA, φ0, h, h0]
lemma dA_φ0 : dA φ0 = fun _ => 0 := by
  have h0 : ∀ s, dA (fun _ => 0) s = 0 := by
    intro s; induction s with
    | nil => simp
    | cons b t ih => simp [dA, ih]
  funext s; cases s with
  | nil => simp
  | cons b t => by_cases h : t = [] <;> simp [dA, φ0, h, h0]
lemma dBa_zero (d : ℕ) (s : List ℕ) : dBa (fun _ => 0) d s = 0 := by
  induction d generalizing s with
  | zero => simp [dBa]
  | succ d ih => cases s <;> simp [dBa, ih]
lemma uB_φ0 : uB φ0 = fun _ => 0 := by
  funext s; by_cases h : s = [] <;> simp [uB, φ0, h, dB, inc, dBa_zero]
lemma dB_φ0 : dB φ0 = fun _ => 0 := by
  funext s; simp only [dB]
  cases s.headD 0 with
  | zero => simp [dBa]
  | succ d => cases s.tail <;> simp [dBa, φ0, inc, dBa_zero]

lemma lin_zero {d : Fn → Fn} (h : Lin d) : d (fun _ => 0) = fun _ => 0 := by
  have := h.sub (fun _ => 0) (fun _ => 0)
  simpa using this

lemma ev_last {d u : Fn → Fn} (hd : Lin d) (hu : Lin u) (h1 : d φ0 = fun _ => 0)
    (h2 : u φ0 = fun _ => 0) (x : List Ty) (t : Ty) (ht : t ≠ .M) :
    ev d u (x ++ [t]) = fun _ => 0 := by
  induction x with
  | nil => cases t <;> simp_all [ev]
  | cons a x ih => cases a <;> simp [ev, ih, lin_zero hd, lin_zero hu, lin_zero linM]

lemma split_last_U (w : List Ty) (h : Ty.U ∈ w) : ∃ x z, w = x ++ .U :: z ∧ Ty.U ∉ z := by
  induction w with
  | nil => simp at h
  | cons t w ih =>
    by_cases h' : Ty.U ∈ w
    · obtain ⟨x, z, rfl, hz⟩ := ih h'; exact ⟨t :: x, z, rfl, hz⟩
    · have : t = .U := by simpa [h', eq_comm] using h
      exact ⟨[], w, by simp [this], h'⟩

lemma split_D (z : List Ty) (h : Ty.U ∉ z) :
    (∃ i, z = List.replicate i .D) ∨ ∃ i y, z = List.replicate i .D ++ .M :: y := by
  induction z with
  | nil => exact .inl ⟨0, rfl⟩
  | cons t z ih =>
    simp only [List.mem_cons, not_or] at h
    cases t
    · exact .inr ⟨0, z, rfl⟩
    · rcases ih h.2 with ⟨i, rfl⟩ | ⟨i, y, rfl⟩
      · exact .inl ⟨i + 1, rfl⟩
      · exact .inr ⟨i + 1, y, rfl⟩
    · exact absurd rfl h.1

theorem ev_eq (w : List Ty) : ev dA uA w [0] = ev dB uB w [0] := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n IH =>
  subst hn
  by_cases hU : Ty.U ∈ w
  swap
  · exact ev_noU w hU
  obtain ⟨x, z, rfl, hz⟩ := split_last_U w hU
  rcases split_D z hz with ⟨i, rfl⟩ | ⟨i, y, rfl⟩
  · cases i with
    | zero =>
      simp only [List.replicate_zero]
      rw [ev_last linA linuA dA_φ0 uA_φ0 x .U (by simp), ev_last linB linuB dB_φ0 uB_φ0 x .U (by simp)]
    | succ i =>
      have : x ++ Ty.U :: List.replicate (i+1) Ty.D = (x ++ .U :: List.replicate i .D) ++ [.D] := by
        simp [List.replicate_succ']
      rw [this, ev_last linA linuA dA_φ0 uA_φ0 _ .D (by simp),
        ev_last linB linuB dB_φ0 uB_φ0 _ .D (by simp)]
  · clear hU hz
    -- induct on i two at a time, same length allowed
    have key : ∀ i : ℕ, ∀ x' : List Ty,
        (∀ w' : List Ty, w'.length < (x' ++ .U :: (List.replicate i Ty.D ++ .M :: y)).length →
          ev dA uA w' [0] = ev dB uB w' [0]) →
        ev dA uA (x' ++ .U :: (List.replicate i Ty.D ++ .M :: y)) [0] =
        ev dB uB (x' ++ .U :: (List.replicate i Ty.D ++ .M :: y)) [0] := by
      intro i
      induction i with
      | zero =>
        intro x' H
        simp only [List.replicate_zero, List.nil_append] at H ⊢
        rw [ev_r1 linA linuA relA, ev_r1 linB linuB relB]
        simp only
        rw [H _ (by simp), H _ (by simp), H _ (by simp)]
      | succ i ih =>
        intro x' H
        cases i with
        | zero =>
          simp only [zero_add, List.replicate_one, List.cons_append, List.nil_append] at H ⊢
          rw [ev_r2 linA linuA relA, ev_r2 linB linuB relB]
          simp only
          rw [H _ (by simp), H _ (by simp), H _ (by simp), H _ (by simp)]
        | succ i =>
          have ih' := ih (x' ++ [.D]) (by
            intro w' hw'; exact H w' (by simp at hw' ⊢; omega))
          simp only [List.replicate_succ, List.cons_append, List.append_assoc, List.nil_append]
            at H ih' ⊢
          rw [ev_r3 linA linuA relA, ev_r3 linB linuB relB]
          simp only
          rw [ih', H _ (by simp), H _ (by simp)]
    exact key i x (fun w' h => IH _ h w' rfl)

/-! ### Slots: the combinatorial transfer systems -/

abbrev Tup := List (List ℕ)

def pos (T : Tup) (x : ℕ) : ℕ := T.flatten.idxOf x
def slot (T : Tup) (x : ℕ) : ℕ := T.findIdx (fun L => decide (x ∈ L))

/-- how the picture changes when the least letter `v` is removed -/
structure Geo (F F' : ℕ → Prop) (v i N kx ky : ℕ) (p q p' q' : ℕ → ℕ) : Prop where
  mem : ∀ x, F x ↔ x = v ∨ F' x
  pv : p v = N
  qv : q v = i
  lt : ∀ x, F' x → v < x
  cls : ∀ x, F' x →
    (p x < N ∧ p' x = p x ∧ q x ≤ i ∧ q' x = q x ∧ (q x = i → kx = 1)) ∨
    (p x = p' x + 1 ∧ N ≤ p' x ∧ q x = i ∧ q' x = i + kx ∧ ky = 1) ∨
    (p x = p' x + 1 ∧ N ≤ p' x ∧ i < q x ∧ q' x + 1 = q x + kx + ky)
  occ : ∀ m, m < i → ∃ d, F' d ∧ q d = m
  occX : kx = 1 → ∃ y, F' y ∧ q y = i ∧ p y + 1 = N
  kx1 : kx ≤ 1
  ky1 : ky ≤ 1

/-- avoiding `4132` (the reverse of `2314`) with slot data `s` -/
def QA (s : List ℕ) (F : ℕ → Prop) (p q : ℕ → ℕ) : Prop :=
  (∀ d a c b, F d → F a → F c → F b → p d < p a → p a < p c → p c < p b →
    a < b → b < c → c < d → False) ∧
  (∀ d c b, F d → F c → F b → q d < q c → p c < p b → b < c → c < d → False) ∧
  (∀ d c, F d → F c → q d < q c → c < d → s.getD (q c - 1) 0 ≠ 0)

/-- avoiding `4213` (the reverse of `3124`) with slot data `s` -/
def QB (s : List ℕ) (F : ℕ → Prop) (p q : ℕ → ℕ) : Prop :=
  (∀ d b a c, F d → F b → F a → F c → p d < p b → p b < p a → p a < p c →
    a < b → b < c → c < d → False) ∧
  (∀ d b c, F d → F b → F c → p d < p b → q b < q c → b < c → c < d → False) ∧
  (∀ d c, F d → F c → q d < q c → c < d → q c ≤ s.getD (q d) 0 + q d)

def alA (s : List ℕ) (i : ℕ) : Prop := i = 0 ∨ s.getD (i - 1) 0 ≠ 0
def alB (s : List ℕ) (i : ℕ) : Prop := ∀ m, m < i → i ≤ s.getD m 0 + m

lemma stepA_abs {F F' v i N kx ky p q p' q'} (g : Geo F F' v i N kx ky p q p' q')
    (s s' : List ℕ)
    (hs : ∀ j, s'.getD j 0 = if j + (1 - kx) < i then 0 else if ky = 1 ∧ j + (1 - kx) = i then 1
      else s.getD (j + (1 - kx) - ky) 0) :
    QA s F p q ↔ alA s i ∧ QA s' F' p' q' := by
  obtain ⟨mem, pv, qv, lt, cls, occ, occX, kx1, ky1⟩ := g
  have memv : F v := (mem v).2 (.inl rfl)
  have sub : ∀ x, F' x → F x := fun x h => (mem x).2 (.inr h)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hal : alA s i := by
      by_cases hi : i = 0
      · exact .inl hi
      · obtain ⟨d, hd, hq⟩ := occ 0 (by omega)
        have := h3 d v (sub d hd) memv (by omega) (lt d hd)
        rw [qv] at this; exact .inr this
    refine ⟨hal, ?_, ?_, ?_⟩
    · intro d a c b hd ha hc hb e1 e2 e3 l1 l2 l3
      have := cls d hd; have := cls a ha; have := cls c hc; have := cls b hb
      exact h1 d a c b (sub _ hd) (sub _ ha) (sub _ hc) (sub _ hb) (by omega) (by omega) (by omega)
        l1 l2 l3
    · intro d c b hd hc hb e1 e2 l1 l2
      have := cls d hd; have := cls c hc; have := cls b hb
      by_cases h : q d < q c
      · exact h2 d c b (sub _ hd) (sub _ hc) (sub _ hb) h (by omega) l1 l2
      · exact h1 d v c b (sub _ hd) memv (sub _ hc) (sub _ hb) (by omega) (by omega) (by omega)
          (lt b hb) l1 l2
    · intro d c hd hc e1 l1
      have cd := cls d hd; have cc := cls c hc
      have hvc := lt c hc
      rw [hs]
      rcases cc with cc | cc | cc
      · exact (h2 d c v (sub _ hd) (sub _ hc) memv (by omega) (by omega) hvc l1).elim
      · rw [if_neg (by omega), if_pos (by omega)]; omega
      · have := h3 d c (sub _ hd) (sub _ hc) (by omega) l1
        rw [if_neg (by omega), if_neg (by omega)]
        have e : q' c - 1 + (1 - kx) - ky = q c - 1 := by omega
        rw [e]; exact this
  · rintro ⟨hal, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro d a c b hd ha hc hb e1 e2 e3 l1 l2 l3
      rcases (mem d).1 hd with rfl | hd
      · rcases (mem a).1 ha with rfl | ha
        · omega
        · have := lt a ha; omega
      rcases (mem c).1 hc with rfl | hc
      · rcases (mem a).1 ha with rfl | ha
        · omega
        · have := lt a ha; omega
      rcases (mem b).1 hb with rfl | hb
      · rcases (mem a).1 ha with rfl | ha
        · omega
        · have := lt a ha; omega
      have cd := cls d hd; have cc := cls c hc; have cb := cls b hb
      rcases (mem a).1 ha with rfl | ha
      · exact h2 d c b hd hc hb (by omega) (by omega) l2 l3
      · have ca := cls a ha
        exact h1 d a c b hd ha hc hb (by omega) (by omega) (by omega) l1 l2 l3
    · intro d c b hd hc hb e1 e2 l1 l2
      rcases (mem c).1 hc with rfl | hc
      · rcases (mem b).1 hb with rfl | hb
        · omega
        · have := lt b hb; omega
      rcases (mem d).1 hd with rfl | hd
      · have := lt c hc; omega
      have cd := cls d hd; have cc := cls c hc
      rcases (mem b).1 hb with rfl | hb
      · have := h3 d c hd hc (by omega) l2
        rw [hs, if_pos (by omega)] at this; exact this rfl
      · have cb := cls b hb
        exact h2 d c b hd hc hb (by omega) (by omega) l1 l2
    · intro d c hd hc e1 l1
      rcases (mem d).1 hd with rfl | hd
      · rcases (mem c).1 hc with rfl | hc
        · omega
        · have := lt c hc; omega
      have cd := cls d hd
      rcases (mem c).1 hc with rfl | hc
      · rcases hal with hal | hal
        · omega
        · rw [qv]; exact hal
      have cc := cls c hc
      have h := h3 d c hd hc (by omega) l1
      rw [hs] at h
      rcases cc with cc | cc | cc
      · rw [if_pos (by omega)] at h; exact absurd rfl h
      · rcases hal with hal | hal
        · omega
        · rw [cc.2.2.1]; exact hal
      · rw [if_neg (by omega), if_neg (by omega)] at h
        have e : q' c - 1 + (1 - kx) - ky = q c - 1 := by omega
        rw [e] at h; exact h

lemma stepB_abs {F F' v i N kx ky p q p' q'} (g : Geo F F' v i N kx ky p q p' q')
    (s s' : List ℕ)
    (hs : ∀ j, s'.getD j 0 = if j + (1 - kx) ≤ i then i + ky - (j + (1 - kx))
      else s.getD (j + (1 - kx) - ky) 0) :
    QB s F p q ↔ alB s i ∧ QB s' F' p' q' := by
  obtain ⟨mem, pv, qv, lt, cls, occ, occX, kx1, ky1⟩ := g
  have memv : F v := (mem v).2 (.inl rfl)
  have sub : ∀ x, F' x → F x := fun x h => (mem x).2 (.inr h)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨d, hd, hq⟩ := occ m hm
      have := h3 d v (sub d hd) memv (by omega) (lt d hd)
      rwa [qv, hq] at this
    · intro d b a c hd hb ha hc e1 e2 e3 l1 l2 l3
      have := cls d hd; have := cls a ha; have := cls c hc; have := cls b hb
      exact h1 d b a c (sub _ hd) (sub _ hb) (sub _ ha) (sub _ hc) (by omega) (by omega) (by omega)
        l1 l2 l3
    · intro d b c hd hb hc e1 e2 l1 l2
      have := cls d hd; have := cls c hc; have := cls b hb
      by_cases h : q b < q c
      · exact h2 d b c (sub _ hd) (sub _ hb) (sub _ hc) (by omega) h l1 l2
      · exact h1 d b v c (sub _ hd) (sub _ hb) memv (sub _ hc) (by omega) (by omega) (by omega)
          (lt b hb) l1 l2
    · intro d c hd hc e1 l1
      have cd := cls d hd; have cc := cls c hc
      have hvc := lt c hc
      rw [hs]
      rcases cd with cd | cd | cd
      · rw [if_pos (by omega)]
        by_contra hcon
        exact h2 d v c (sub _ hd) memv (sub _ hc) (by omega) (by omega) hvc l1
      · have := h3 d c (sub _ hd) (sub _ hc) (by omega) l1
        rw [if_neg (by omega)]
        have e : q' d + (1 - kx) - ky = q d := by omega
        rw [e]; omega
      · have := h3 d c (sub _ hd) (sub _ hc) (by omega) l1
        rw [if_neg (by omega)]
        have e : q' d + (1 - kx) - ky = q d := by omega
        rw [e]; omega
  · rintro ⟨hal, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro d b a c hd hb ha hc e1 e2 e3 l1 l2 l3
      have hva : v ≤ a := by
        rcases (mem a).1 ha with rfl | ha
        · omega
        · have := lt a ha; omega
      rcases (mem d).1 hd with rfl | hd
      · omega
      rcases (mem c).1 hc with rfl | hc
      · omega
      rcases (mem b).1 hb with rfl | hb
      · omega
      have cd := cls d hd; have cc := cls c hc; have cb := cls b hb
      rcases (mem a).1 ha with rfl | ha
      · exact h2 d b c hd hb hc (by omega) (by omega) l2 l3
      · have ca := cls a ha
        exact h1 d b a c hd hb ha hc (by omega) (by omega) (by omega) l1 l2 l3
    · intro d b c hd hb hc e1 e2 l1 l2
      have hvb : v ≤ b := by
        rcases (mem b).1 hb with rfl | hb
        · omega
        · have := lt b hb; omega
      rcases (mem c).1 hc with rfl | hc
      · omega
      rcases (mem d).1 hd with rfl | hd
      · omega
      have cd := cls d hd; have cc := cls c hc
      rcases (mem b).1 hb with rfl | hb
      · have := h3 d c hd hc (by omega) l2
        rw [hs, if_pos (by omega)] at this; omega
      · have cb := cls b hb
        exact h2 d b c hd hb hc (by omega) (by omega) l1 l2
    · intro d c hd hc e1 l1
      rcases (mem d).1 hd with rfl | hd
      · rcases (mem c).1 hc with rfl | hc
        · omega
        · have := lt c hc; omega
      have cd := cls d hd
      rcases (mem c).1 hc with rfl | hc
      · rw [qv] at e1 ⊢; exact hal _ e1
      have cc := cls c hc
      rcases cd with cd | cd | cd
      · by_cases hq : q c ≤ i
        · have := hal (q d) (by omega); omega
        · have h := h3 d c hd hc (by omega) l1
          rw [hs, if_pos (by omega)] at h; omega
      all_goals
        have h := h3 d c hd hc (by omega) l1
        rw [hs, if_neg (by omega)] at h
        have e : q' d + (1 - kx) - ky = q d := by omega
        rw [e] at h; omega

/-- type of the letter `x` -/
def IsM (F : ℕ → Prop) (p : ℕ → ℕ) (x : ℕ) : Prop := ∀ y, F y → p y < p x → y < x
def IsU (F : ℕ → Prop) (p q : ℕ → ℕ) (x : ℕ) : Prop := ∃ y, F y ∧ q y = q x ∧ p x = p y + 1 ∧ x < y

open Classical in
noncomputable def tyF (F : ℕ → Prop) (p q : ℕ → ℕ) (x : ℕ) : Ty :=
  if IsM F p x then .M else if IsU F p q x then .U else .D

lemma ty_step {F F' v i N kx ky p q p' q'} (g : Geo F F' v i N kx ky p q p' q') (x : ℕ)
    (hx : F' x) : tyF F p q x = tyF F' p' q' x := by
  obtain ⟨mem, pv, qv, lt, cls, occ, occX, kx1, ky1⟩ := g
  have cx := cls x hx
  have h1 : IsM F p x ↔ IsM F' p' x := by
    constructor
    · intro h y hy hp
      have := cls y hy
      exact h y ((mem y).2 (.inr hy)) (by omega)
    · intro h y hy hp
      rcases (mem y).1 hy with rfl | hy
      · exact lt x hx
      · have := cls y hy
        exact h y hy (by omega)
  have h2 : IsU F p q x ↔ IsU F' p' q' x := by
    constructor
    · rintro ⟨y, hy, a, b, c⟩
      rcases (mem y).1 hy with rfl | hy
      · have := lt x hx; omega
      · have := cls y hy
        exact ⟨y, hy, by omega, by omega, c⟩
    · rintro ⟨y, hy, a, b, c⟩
      have := cls y hy
      exact ⟨y, (mem y).2 (.inr hy), by omega, by omega, c⟩
  simp only [tyF, h1, h2]

def okT : Ty → ℕ → ℕ → Prop
  | .U, _, kx => kx = 1
  | .M, i, kx => i = 0 ∧ kx = 0
  | .D, i, kx => i ≠ 0 ∧ kx = 0

lemma ty_v {F F' v i N kx ky p q p' q'} (g : Geo F F' v i N kx ky p q p' q') (t : Ty) :
    tyF F p q v = t ↔ okT t i kx := by
  obtain ⟨mem, pv, qv, lt, cls, occ, occX, kx1, ky1⟩ := g
  have h1 : IsM F p v ↔ i = 0 ∧ kx = 0 := by
    constructor
    · intro h
      by_contra hcon
      by_cases hi : i = 0
      · obtain ⟨y, hy, a, b⟩ := occX (by omega)
        have := h y ((mem y).2 (.inr hy)) (by omega)
        have := lt y hy; omega
      · obtain ⟨y, hy, a⟩ := occ 0 (by omega)
        have c := cls y hy
        have := h y ((mem y).2 (.inr hy)) (by omega)
        have := lt y hy; omega
    · rintro ⟨rfl, rfl⟩ y hy hp
      rcases (mem y).1 hy with rfl | hy
      · omega
      · have := cls y hy; omega
  have h2 : IsU F p q v ↔ kx = 1 := by
    constructor
    · rintro ⟨y, hy, a, b, c⟩
      rcases (mem y).1 hy with rfl | hy
      · omega
      · have := cls y hy; omega
    · intro h
      obtain ⟨y, hy, a, b⟩ := occX h
      exact ⟨y, (mem y).2 (.inr hy), by omega, by omega, lt y hy⟩
  simp only [tyF, h1, h2]
  cases t <;> simp only [okT] <;> split_ifs <;> simp <;> omega
end Swarm
