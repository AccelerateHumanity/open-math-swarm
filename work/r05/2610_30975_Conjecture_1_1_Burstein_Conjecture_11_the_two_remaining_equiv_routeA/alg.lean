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
end Swarm
