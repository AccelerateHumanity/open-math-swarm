
/-! ### The connection -/

lemma omega_eq {n : ℕ} (hn : n = 3 ∨ n = 6) {ω : ℂ} (h : IsPrimitiveRoot ω n) :
    ω ^ 4 + ω ^ 2 + 1 = 0 := by
  rcases hn with rfl | rfl
  · have h1 : ω - 1 ≠ 0 := sub_ne_zero.2 (h.ne_one (by norm_num))
    have h2 := h.pow_eq_one
    have h3 : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h2
    have h4 := (mul_eq_zero.1 h3).resolve_left h1
    linear_combination (ω ^ 2 - ω + 1) * h4
  · have h1 : ω ^ 2 - 1 ≠ 0 :=
      sub_ne_zero.2 (h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    have h2 := h.pow_eq_one
    have h3 : (ω ^ 2 - 1) * (ω ^ 4 + ω ^ 2 + 1) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h3).resolve_left h1

/-- The connection written with polynomials in `t = i ω`, where `t ^ 4 = t ^ 2 - 1`. -/
def con (t : ℂ) (d : Pt) : Matrix (Fin 2) (Fin 2) ℂ :=
  if d = (1, 0) then !![t, 0; 0, t - t ^ 3]
  else if d = (0, 1) then !![t, -t ^ 3; 0, t - t ^ 3]
  else if d = (-1, 1) then !![t - t ^ 3, 0; -t ^ 3, t]
  else if d = (-1, 0) then !![t - t ^ 3, 0; 0, t]
  else if d = (0, -1) then !![t - t ^ 3, t ^ 3; 0, t]
  else if d = (1, -1) then !![t, 0; t ^ 3, t - t ^ 3]
  else 1

lemma conn_eq {ω : ℂ} (h : ω ^ 4 + ω ^ 2 + 1 = 0) (d : Pt) : conn ω d = con (I * ω) d := by
  have h0 : ω ≠ 0 := by rintro rfl; norm_num at h
  have hI : I ^ 2 = -1 := I_sq
  have h1 : 1 / (I * ω) = I * ω - (I * ω) ^ 3 := by
    rw [div_eq_iff (mul_ne_zero I_ne_zero h0)]
    linear_combination (-ω ^ 2 + ω ^ 4 * (I ^ 2 - 1)) * hI + h
  have h2 : -I * ω - I / ω = -(I * ω) ^ 3 := by
    have : I / ω = -(1 / (I * ω)) := by
      field_simp
      linear_combination hI
    rw [this, h1]; ring
  have ht : (I * ω) ^ 4 = (I * ω) ^ 2 - 1 := by
    linear_combination (-ω ^ 2 + ω ^ 4 * (I ^ 2 - 1)) * hI + h
  have hA : matA ω = !![I * ω, 0; 0, I * ω - (I * ω) ^ 3] := by rw [matA, h1]
  have hB : matB ω = !![I * ω, -(I * ω) ^ 3; 0, I * ω - (I * ω) ^ 3] := by rw [matB, h1, h2]
  have hC : matC ω = !![I * ω - (I * ω) ^ 3, 0; -(I * ω) ^ 3, I * ω] := by rw [matC, h1, h2]
  generalize I * ω = t at hA hB hC ht
  have iA : (matA ω)⁻¹ = !![t - t ^ 3, 0; 0, t] := by
    apply Matrix.inv_eq_right_inv
    rw [hA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  have iB : (matB ω)⁻¹ = !![t - t ^ 3, t ^ 3; 0, t] := by
    apply Matrix.inv_eq_right_inv
    rw [hB]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  have iC : (matC ω)⁻¹ = !![t, 0; t ^ 3, t - t ^ 3] := by
    apply Matrix.inv_eq_right_inv
    rw [hC]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  rw [conn, con, iA, iB, iC, hA, hB, hC]

/-- Four matrices which, up to sign, form a quaternion group. -/
def quat (t : ℂ) (z : V4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if z = (0, 0) then !![1, 0; 0, 1]
  else if z = (1, 0) then !![0, -t ^ 2; 1 - t ^ 2, 0]
  else if z = (0, 1) then !![t ^ 2, -1; t ^ 2, -t ^ 2]
  else !![1 - t ^ 2, t ^ 2 - 1; 1, t ^ 2 - 1]

/-- A gauge on the vertices; it only depends on the coordinates mod 3. -/
def gau (t : ℂ) (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 1 ∧ b = 0 then !![1, 0; 0, 1]
  else if a = 2 ∧ b = 0 then !![t, 0; 0, t - t ^ 3]
  else if a = 0 ∧ b = 1 then !![t - t ^ 3, 0; -t ^ 3, t]
  else if a = 1 ∧ b = 2 then !![t - t ^ 3, t ^ 3; 0, t]
  else if a = 2 ∧ b = 1 then !![t ^ 2, -t ^ 2; 0, 1 - t ^ 2]
  else !![t ^ 2, 0; t ^ 2 - 1, 1 - t ^ 2]

/-- The class in `V4` of the edge from `(a, b)` in direction `d` (coordinates mod 3). -/
def cls (a b : ℤ) (d : Pt) : V4 :=
  if a = 0 ∧ b = 1 then (if d = (0, 1) then (1, 0) else if d = (-1, 0) then (1, 1) else (0, 0))
  else if a = 0 ∧ b = 2 then (if d = (1, 0) then (0, 1) else if d = (0, -1) then (1, 0) else (0, 0))
  else if a = 1 ∧ b = 2 then (if d = (-1, 0) then (0, 1) else if d = (1, -1) then (1, 0) else (0, 0))
  else if a = 2 ∧ b = 1 then (if d = (1, 0) then (1, 1) else if d = (-1, 1) then (1, 0) else (0, 0))
  else (0, 0)

/-- Equality up to sign. -/
def Pm (M N : Matrix (Fin 2) (Fin 2) ℂ) : Prop := M = N ∨ M = -N

lemma Pm.trans {M N K : Matrix (Fin 2) (Fin 2) ℂ} (h : Pm M N) (h' : Pm N K) : Pm M K := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Pm]

lemma Pm.mul_left {M N : Matrix (Fin 2) (Fin 2) ℂ} (K) (h : Pm M N) : Pm (K * M) (K * N) := by
  rcases h with rfl | rfl <;> simp [Pm]

lemma Pm.mul_right {M N : Matrix (Fin 2) (Fin 2) ℂ} (K) (h : Pm M N) : Pm (M * K) (N * K) := by
  rcases h with rfl | rfl <;> simp [Pm]

lemma quat_mul {t : ℂ} (ht : t ^ 4 = t ^ 2 - 1) (z y : V4) :
    Pm (quat t z * quat t y) (quat t (z + y)) := by
  have a1 : ((1, 0) + (1, 0) : V4) = (0, 0) := by decide
  have a2 : ((1, 0) + (0, 1) : V4) = (1, 1) := by decide
  have a3 : ((1, 0) + (1, 1) : V4) = (0, 1) := by decide
  have a4 : ((0, 1) + (1, 0) : V4) = (1, 1) := by decide
  have a5 : ((0, 1) + (0, 1) : V4) = (0, 0) := by decide
  have a6 : ((0, 1) + (1, 1) : V4) = (1, 0) := by decide
  have a7 : ((1, 1) + (1, 0) : V4) = (0, 1) := by decide
  have a8 : ((1, 1) + (0, 1) : V4) = (1, 0) := by decide
  have a9 : ((1, 1) + (1, 1) : V4) = (0, 0) := by decide
  have z0 : ((0, 0) : V4) = 0 := rfl
  have r0 : quat t (0, 0) = 1 := by rw [quat, ite_eq_left rfl, Matrix.one_fin_two]
  have r1 : quat t (1, 0) = !![0, -t ^ 2; 1 - t ^ 2, 0] := by simp [quat]
  have r2 : quat t (0, 1) = !![t ^ 2, -1; t ^ 2, -t ^ 2] := by simp [quat]
  have r3 : quat t (1, 1) = !![1 - t ^ 2, t ^ 2 - 1; 1, t ^ 2 - 1] := by simp [quat]
  rcases v4_cases z with rfl | rfl | rfl | rfl
  · rw [r0, one_mul, z0, zero_add]; exact Or.inl rfl
  all_goals rcases v4_cases y with rfl | rfl | rfl | rfl
  · rw [r0, mul_one, z0, add_zero]; exact Or.inl rfl
  · rw [a1, r0, r1]; right
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  · rw [a2, r1, r2, r3]
    first
    | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
    | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
  · rw [a3, r1, r2, r3]
    first
    | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
    | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
  · rw [r0, mul_one, z0, add_zero]; exact Or.inl rfl
  · rw [a4, r1, r2, r3]
    first
    | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
    | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
  · rw [a5, r0, r2]; right
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  · rw [a6, r1, r2, r3]
    first
    | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
    | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
  · rw [r0, mul_one, z0, add_zero]; exact Or.inl rfl
  · rw [a7, r1, r2, r3]
    first
    | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
    | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
  · rw [a8, r1, r2, r3]
    first
    | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
    | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
  · rw [a9, r0, r3]; right
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- The 18 directed edges mod 3. -/
def edgeList : List (ℤ × ℤ × Pt) :=
  [(1, 0, (1, 0)), (1, 0, (-1, 1)), (1, 0, (0, -1)), (2, 1, (1, 0)), (2, 1, (-1, 1)), (2, 1, (0, -1)),
   (0, 2, (1, 0)), (0, 2, (-1, 1)), (0, 2, (0, -1)), (2, 0, (-1, 0)), (2, 0, (1, -1)), (2, 0, (0, 1)),
   (0, 1, (-1, 0)), (0, 1, (1, -1)), (0, 1, (0, 1)), (1, 2, (-1, 0)), (1, 2, (1, -1)), (1, 2, (0, 1))]

lemma mem_edgeList {v w : Pt} (h : hexGraph.Adj v w) : (v.1 % 3, v.2 % 3, w - v) ∈ edgeList := by
  obtain ⟨hv, hw, hd⟩ := h
  obtain ⟨a, b⟩ := v
  obtain ⟨d, rfl⟩ : ∃ d, w = (a, b) + d := ⟨w - (a, b), by abel⟩
  rw [add_sub_cancel_left] at hd ⊢
  simp only [IsVertex] at hv hw
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  simp only [units, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.mk_add_mk] at hw <;>
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    first
    | (exfalso; omega)
    | (simp only [ha, hb]; decide)

lemma step_mod {t : ℂ} (ht : t ^ 4 = t ^ 2 - 1) :
    ∀ x ∈ edgeList, Pm (con t x.2.2 * gau t x.1 x.2.1)
      (gau t ((x.1 + x.2.2.1) % 3) ((x.2.1 + x.2.2.2) % 3) * quat t (cls x.1 x.2.1 x.2.2)) := by
  intro x hx
  simp only [edgeList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [con, gau, quat, cls] <;>
  first
  | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)
  | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> grind)

/-- The gauge at a vertex. -/
def gv (t : ℂ) (v : Pt) : Matrix (Fin 2) (Fin 2) ℂ := gau t (v.1 % 3) (v.2 % 3)

/-- The class of a directed edge. -/
def ce (x : Pt × Pt) : V4 := cls (x.1.1 % 3) (x.1.2 % 3) (x.2 - x.1)

lemma step {t : ℂ} (ht : t ^ 4 = t ^ 2 - 1) {v w : Pt} (h : hexGraph.Adj v w) :
    Pm (con t (w - v) * gv t v) (gv t w * quat t (ce (v, w))) := by
  have h1 := step_mod ht _ (mem_edgeList h)
  have e1 : (v.1 % 3 + (w - v).1) % 3 = w.1 % 3 := by simp only [Prod.fst_sub]; omega
  have e2 : (v.2 % 3 + (w - v).2) % 3 = w.2 % 3 := by simp only [Prod.snd_sub]; omega
  simp only [e1, e2] at h1
  exact h1

/-- The class of a walk. -/
def cw {u v : Pt} (p : hexGraph.Walk u v) : V4 := ((p.darts.map (fun d => d.toProd)).map ce).sum

lemma hol_gauge {ω : ℂ} (h : ω ^ 4 + ω ^ 2 + 1 = 0) {u v : Pt} (p : hexGraph.Walk u v) :
    Pm (hol ω p * gv (I * ω) u) (gv (I * ω) v * quat (I * ω) (cw p)) := by
  have ht : (I * ω) ^ 4 = (I * ω) ^ 2 - 1 := by
    linear_combination (-ω ^ 2 + ω ^ 4 * (I ^ 2 - 1)) * I_sq + h
  induction p with
  | nil =>
    left
    have : quat (I * ω) 0 = 1 := by
      rw [quat, ite_eq_left (show (0 : V4) = (0, 0) from rfl), Matrix.one_fin_two]
    simp [hol, cw, this]
  | @cons u x v hux p ih =>
    have e : cw (SimpleGraph.Walk.cons hux p) = cw p + ce (u, x) := by
      simp [cw, add_comm]
    rw [hol, conn_eq h, e, Matrix.mul_assoc]
    refine ((step ht hux).mul_left _).trans ?_
    rw [← Matrix.mul_assoc]
    refine (ih.mul_right _).trans ?_
    rw [Matrix.mul_assoc]
    exact (quat_mul ht _ _).mul_left _

lemma gv_inv {t : ℂ} (ht : t ^ 4 = t ^ 2 - 1) (v : Pt) : ∃ K, gv t v * K = 1 := by
  have h : (gv t v).det = 1 := by
    unfold gv gau
    split_ifs <;> simp [Matrix.det_fin_two] <;> grind
  exact ⟨(gv t v)⁻¹, Matrix.mul_nonsing_inv _ (by rw [h]; exact isUnit_one)⟩

/-- The holonomy of a closed walk is `±1` when its class vanishes and has trace `0` otherwise. -/
lemma hol_closed {ω : ℂ} (h : ω ^ 4 + ω ^ 2 + 1 = 0) {u : Pt} (p : hexGraph.Walk u u) :
    (cw p = 0 → Pm (hol ω p) 1) ∧ (cw p ≠ 0 → (hol ω p).trace = 0) := by
  have ht : (I * ω) ^ 4 = (I * ω) ^ 2 - 1 := by
    linear_combination (-ω ^ 2 + ω ^ 4 * (I ^ 2 - 1)) * I_sq + h
  obtain ⟨K, hK⟩ := gv_inv ht u
  have h1 := (hol_gauge h p).mul_right K
  rw [Matrix.mul_assoc, hK, mul_one] at h1
  constructor
  · intro h0
    have : quat (I * ω) 0 = 1 := by
      rw [quat, ite_eq_left (show (0 : V4) = (0, 0) from rfl), Matrix.one_fin_two]
    rwa [h0, this, mul_one, hK] at h1
  · intro h0
    have h2 : (gv (I * ω) u * quat (I * ω) (cw p) * K).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, _root_.mul_eq_one_comm.1 hK, one_mul]
      have h0' : cw p ≠ (0, 0) := h0
      unfold quat
      rw [ite_eq_right h0']
      split_ifs <;> simp [Matrix.trace_fin_two]
    rcases h1 with h1 | h1 <;> rw [h1]
    · exact h2
    · rw [Matrix.trace_neg, h2, neg_zero]

/-! ### Discrete Stokes theorem -/

/-- The six directed edges that run counterclockwise around a hexagon. -/
def bd (c : Pt) : Finset (Pt × Pt) := units.image (fun d => (c + d, c + rot d))

lemma mem_bd {c : Pt} {x : Pt × Pt} (hc : IsCell c) :
    x ∈ bd c ↔ hexGraph.Adj x.1 x.2 ∧ leftCell x.1 x.2 = c := by
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h
    have h1 : ∀ d ∈ units, rot d - d ∈ units ∧ d + rot (rot d - d) = 0 ∧ ¬ (3 : ℤ) ∣ d.1 - d.2 ∧
      ¬ (3 : ℤ) ∣ (rot d).1 - (rot d).2 := by decide
    obtain ⟨h2, h3, h4, h5⟩ := h1 d hd
    simp only [IsCell] at hc
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [IsVertex, Prod.fst_add, Prod.snd_add]; omega
    · simp only [IsVertex, Prod.fst_add, Prod.snd_add]; omega
    · simpa using h2
    · simp only [leftCell, add_sub_add_left_eq_sub, add_assoc, h3, add_zero]
  · rintro ⟨⟨_, _, h⟩, h1⟩
    obtain ⟨v, w⟩ := x
    obtain ⟨d, rfl⟩ : ∃ d, w = v + d := ⟨w - v, by abel⟩
    simp only [leftCell, add_sub_cancel_left] at h h1
    subst h1
    have h1 : ∀ d ∈ units, -rot d ∈ units ∧ rot d + rot (-rot d) = d := by decide
    refine Finset.mem_image.2 ⟨-rot d, (h1 d h).1, ?_⟩
    simp [add_assoc, (h1 d h).2]

lemma sum_bd {c : Pt} (hc : IsCell c) : ∑ x ∈ bd c, ce x = kap c := by
  have inj : Set.InjOn (fun d => (c + d, c + rot d)) (units : Set Pt) := by
    intro a _ b _ h
    simpa using congrArg Prod.fst h
  rw [bd, Finset.sum_image inj]
  have h : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2 := by omega
  have e : ∀ d : Pt, ce (c + d, c + rot d) = cls ((c.1 % 3 + d.1) % 3) ((c.1 % 3 + d.2) % 3) (rot d - d) := by
    intro d
    simp only [IsCell] at hc
    have e1 : (c + d).1 % 3 = (c.1 % 3 + d.1) % 3 := by simp
    have e2 : (c + d).2 % 3 = (c.1 % 3 + d.2) % 3 := by simp only [Prod.snd_add]; omega
    simp only [ce, e1, e2, add_sub_add_left_eq_sub]
  simp only [e, kap]
  rcases h with h | h | h <;> rw [h] <;> decide

lemma ce_swap {v w : Pt} (h : hexGraph.Adj v w) : ce (w, v) = ce (v, w) := by
  have key : ∀ x ∈ edgeList, cls ((x.1 + x.2.2.1) % 3) ((x.2.1 + x.2.2.2) % 3) (-x.2.2) =
      cls x.1 x.2.1 x.2.2 := by decide
  have h1 := key _ (mem_edgeList h)
  have e1 : (v.1 % 3 + (w - v).1) % 3 = w.1 % 3 := by simp only [Prod.fst_sub]; omega
  have e2 : (v.2 % 3 + (w - v).2) % 3 = w.2 % 3 := by simp only [Prod.snd_sub]; omega
  simp only [e1, e2, neg_sub] at h1
  exact h1

lemma v4_two (z : V4) : z + z = 0 := by revert z; decide

/-- The class of a closed walk is the sum of the classes of the hexagons inside. -/
lemma stokes {u : Pt} {p : hexGraph.Walk u u} {R : Finset Pt} (h : Encloses p R) :
    cw p = ∑ c ∈ R, kap c := by
  classical
  obtain ⟨hR, h⟩ := h
  set L := p.darts.map (fun d => d.toProd) with hL
  have hLadj : ∀ x ∈ L, hexGraph.Adj x.1 x.2 := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
    exact d.adj
  set T0 : Finset (Pt × Pt) := L.toFinset ∪ R.biUnion bd with hT0
  set T : Finset (Pt × Pt) := T0 ∪ T0.image Prod.swap with hT
  have hT0adj : ∀ x ∈ T0, hexGraph.Adj x.1 x.2 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hLadj x (List.mem_toFinset.1 hx)
    · obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.1 hx
      exact ((mem_bd (hR c hc)).1 hx).1
  have hTadj : ∀ x ∈ T, hexGraph.Adj x.1 x.2 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hT0adj x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (hT0adj y hy).symm
  have hTswap : ∀ x ∈ T, x.swap ∈ T := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [Prod.swap_swap]
      exact Finset.mem_union_left _ hy
  have s0 : ∑ x ∈ T, ((L.count x : ℤ) - ind R (leftCell x.1 x.2)) • ce x = 0 := by
    refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ hTswap ?_
    · rintro ⟨v, w⟩ hx
      have h1 := h v w (hTadj _ hx)
      simp only [times, rightCell, ← hL] at h1
      have e : (L.count (w, v) : ℤ) - ind R (leftCell w v) =
          (L.count (v, w) : ℤ) - ind R (leftCell v w) := by linarith
      simp only [Prod.swap_prod_mk]
      rw [ce_swap (hTadj _ hx), e]
      exact v4_two _
    · rintro ⟨v, w⟩ hx _ h2
      have h3 : w = v := congrArg Prod.fst h2
      exact (hTadj _ hx).ne h3.symm
    · intro x _
      exact Prod.swap_swap x
  have s1 : ∑ x ∈ T, (L.count x : ℤ) • ce x = cw p := by
    have e : cw p = (L.map ce).sum := rfl
    rw [e, Finset.sum_list_map_count]
    simp only [natCast_zsmul]
    symm
    apply Finset.sum_subset
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · intro x _ hx
      rw [List.count_eq_zero_of_not_mem (fun h => hx (List.mem_toFinset.2 h)), zero_smul]
  have s2 : ∑ x ∈ T, ind R (leftCell x.1 x.2) • ce x = ∑ c ∈ R, kap c := by
    simp only [ind, ite_smul, one_smul, zero_smul]
    rw [← Finset.sum_filter]
    have e : T.filter (fun x => leftCell x.1 x.2 ∈ R) = R.biUnion bd := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨_, h2, (mem_bd (hR _ h2)).2 ⟨hTadj x h1, rfl⟩⟩
      · rintro ⟨c, hc, hx⟩
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hc, hx⟩)), ?_⟩
        rw [((mem_bd (hR c hc)).1 hx).2]
        exact hc
    rw [e, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl (fun c hc => sum_bd (hR c hc))
    · intro a ha b hb hab
      refine Finset.disjoint_left.2 (fun x hx hx' => hab ?_)
      rw [← ((mem_bd (hR a ha)).1 hx).2, ← ((mem_bd (hR b hb)).1 hx').2]
  simp only [sub_smul, Finset.sum_sub_distrib, s1, s2] at s0
  exact sub_eq_zero.1 s0

/-! ### The corrected theorem -/

/-- The part of the conjecture that is true: the matrix product is `1` or `-1` if there is a signed tiling and
has trace `0` if there is none. -/
theorem corrected {n : ℕ} (hn : n = 3 ∨ n = 6) {ω : ℂ} (hω : IsPrimitiveRoot ω n) {u : Pt}
    (p : hexGraph.Walk u u) {R : Finset Pt} (h : Encloses p R) :
    ((∃ T, IsSignedTiling T R) → hol ω p = 1 ∨ hol ω p = -1) ∧
    ((¬ ∃ T, IsSignedTiling T R) → (hol ω p).trace = 0) := by
  have h1 := hol_closed (omega_eq hn hω) p
  rw [stokes h] at h1
  exact ⟨fun ⟨_, hT⟩ => h1.1 (kap_of_tilable hT), fun hT => h1.2 (fun h0 => hT (tilable_of_kap h.1 h0))⟩

/-- A signed tiling exists exactly when the classes of the hexagons add up to `0`, that is, when the numbers of
hexagons of the three colours have the same parity. -/
theorem tilable_iff {R : Finset Pt} (hR : ∀ c ∈ R, IsCell c) :
    (∃ T, IsSignedTiling T R) ↔ ∑ c ∈ R, kap c = 0 :=
  ⟨fun ⟨_, h⟩ => kap_of_tilable h, tilable_of_kap hR⟩

/-! ### The sign -/

lemma ind_card {S : Finset Pt} (U : Finset Pt) (h : S ⊆ U) : ∑ c ∈ U, ind S c = S.card := by
  simp only [ind]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 h]
  simp

/-- The standard vertical bone. -/
def bone : Finset Pt := {(0, 0), (1, 1), (2, 2)}

/-- Three stones whose signed sum is the bone. -/
def st1 : Finset Pt := {(0, 0), (1, 1), (-1, 2)}
/-- The second stone. -/
def st2 : Finset Pt := {(1, 1), (2, 2), (0, 3)}
/-- The third stone, used with weight `-1`. -/
def st3 : Finset Pt := {(1, 1), (0, 3), (-1, 2)}

lemma st1_stone : IsStone st1 := ⟨(0, 0), (1, 1), by decide, by decide, by decide⟩
lemma st2_stone : IsStone st2 := ⟨(1, 1), (1, 1), by decide, by decide, by decide⟩
lemma st3_stone : IsStone st3 := ⟨(1, 1), (-1, 2), by decide, by decide, by decide⟩
lemma bone_bone : IsBone bone := ⟨(0, 0), (1, 1), by decide, by decide, by decide⟩

lemma bone_not_stone : ¬ IsStone bone := by
  rintro ⟨c, a, _, ha, h⟩
  have h0 : c ∈ bone := by rw [h]; simp
  have key : ∀ a ∈ cellSteps, ∀ c ∈ bone, bone ≠ {c, c + a, c + rot a} := by decide
  exact key a ha c h0 h

lemma bone_eq (c : Pt) : ind bone c = ind st1 c + ind st2 c - ind st3 c := by
  have d1 : bone = insert (0, 0) (insert (1, 1) {(2, 2)}) := rfl
  have e0 : ind bone = sg (0, 0) + (sg (1, 1) + sg (2, 2)) := by
    rw [bone, ind_insert (by decide), ind_insert (by decide)]; rfl
  have e1 : ind st1 = sg (0, 0) + (sg (1, 1) + sg (-1, 2)) := by
    rw [st1, ind_insert (by decide), ind_insert (by decide)]; rfl
  have e2 : ind st2 = sg (1, 1) + (sg (2, 2) + sg (0, 3)) := by
    rw [st2, ind_insert (by decide), ind_insert (by decide)]; rfl
  have e3 : ind st3 = sg (1, 1) + (sg (0, 3) + sg (-1, 2)) := by
    rw [st3, ind_insert (by decide), ind_insert (by decide)]; rfl
  rw [e0, e1, e2, e3]
  simp only [Pi.add_apply]
  ring

/-- Every signed tiling can be changed into a signed tiling of the same region with three more stones. -/
theorem three_more_stones {R : Finset Pt} {T : Multiset (Finset Pt × ℤˣ)} (h : IsSignedTiling T R) :
    ∃ T', IsSignedTiling T' R ∧ stones T' = stones T + 3 := by
  refine ⟨(bone, -1) ::ₘ (st1, 1) ::ₘ (st2, 1) ::ₘ (st3, -1) ::ₘ T, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact Or.inr (Or.inl bone_bone)
    · exact Or.inl st1_stone
    · exact Or.inl st2_stone
    · exact Or.inl st3_stone
    · exact h.1 x hx
  · intro c
    simp only [Multiset.map_cons, Multiset.sum_cons, h.2 c, bone_eq c]
    push_cast
    ring
  · classical
    unfold stones
    rw [Multiset.countP_cons_of_neg (p := fun x : Finset Pt × ℤˣ => IsStone x.1) _ bone_not_stone,
      Multiset.countP_cons_of_pos (p := fun x : Finset Pt × ℤˣ => IsStone x.1) _ st1_stone,
      Multiset.countP_cons_of_pos (p := fun x : Finset Pt × ℤˣ => IsStone x.1) _ st2_stone,
      Multiset.countP_cons_of_pos (p := fun x : Finset Pt × ℤˣ => IsStone x.1) _ st3_stone]

/-- The sign rule of the conjecture fails for every closed walk whose inside has a signed tiling. -/
theorem sign_rule_fails {R : Finset Pt} (h : ∃ T, IsSignedTiling T R)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ ∀ T, IsSignedTiling T R → M = (-1 : ℂ) ^ stones T • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h1
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT', hs⟩ := three_more_stones hT
  have h2 := (h1 T hT).symm.trans (h1 T' hT')
  rw [hs, pow_add] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
  have h4 : ((-1 : ℂ) ^ stones T) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply h4
  linear_combination h3 / 2

/-! ### The loop around a bone -/

instance : DecidableRel hexGraph.Adj := fun v w =>
  inferInstanceAs (Decidable (IsVertex v ∧ IsVertex w ∧ w - v ∈ units))

/-- The counterclockwise loop around the vertical bone. -/
def boneLoop : hexGraph.Walk (0, -1) (0, -1) :=
  .cons (v := (1, -1)) (by decide) <| .cons (v := (1, 0)) (by decide) <|
  .cons (v := (2, 0)) (by decide) <| .cons (v := (2, 1)) (by decide) <|
  .cons (v := (3, 1)) (by decide) <| .cons (v := (3, 2)) (by decide) <|
  .cons (v := (2, 3)) (by decide) <| .cons (v := (1, 3)) (by decide) <|
  .cons (v := (1, 2)) (by decide) <| .cons (v := (0, 2)) (by decide) <|
  .cons (v := (0, 1)) (by decide) <| .cons (v := (-1, 1)) (by decide) <|
  .cons (v := (-1, 0)) (by decide) <| .cons (v := (0, -1)) (by decide) .nil

lemma boneLoop_cycle : boneLoop.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨by decide, by simp [boneLoop], by decide⟩

/-- The directed edges of `boneLoop`. -/
def boneEdges : List (Pt × Pt) :=
  [((0, -1), (1, -1)), ((1, -1), (1, 0)), ((1, 0), (2, 0)), ((2, 0), (2, 1)), ((2, 1), (3, 1)),
   ((3, 1), (3, 2)), ((3, 2), (2, 3)), ((2, 3), (1, 3)), ((1, 3), (1, 2)), ((1, 2), (0, 2)),
   ((0, 2), (0, 1)), ((0, 1), (-1, 1)), ((-1, 1), (-1, 0)), ((-1, 0), (0, -1))]

lemma boneLoop_encloses : Encloses boneLoop bone := by
  refine ⟨by decide, ?_⟩
  rintro v w ⟨-, -, h⟩
  have e : boneLoop.darts.map (fun d => d.toProd) = boneEdges := rfl
  simp only [times, e, rightCell]
  obtain ⟨d, rfl⟩ : ∃ d, w = v + d := ⟨w - v, by abel⟩
  rw [add_sub_cancel_left] at h
  have e1 : leftCell v (v + d) = v + rot d := by simp [leftCell]
  have e2 : leftCell (v + d) v = v + (d + rot (-d)) := by
    have : v - (v + d) = -d := by abel
    rw [leftCell, this, add_assoc]
  rw [e1, e2]
  by_cases hv : v ∈ Finset.Icc (-2 : ℤ) 4 ×ˢ Finset.Icc (-2 : ℤ) 4
  · have key : ∀ d ∈ units, ∀ v ∈ Finset.Icc (-2 : ℤ) 4 ×ˢ Finset.Icc (-2 : ℤ) 4,
        ind bone (v + rot d) - ind bone (v + (d + rot (-d))) =
          (boneEdges.count (v, v + d) : ℤ) - (boneEdges.count (v + d, v) : ℤ) := by
      decide +kernel
    exact key d h v hv
  · have k1 : ∀ d ∈ units, ∀ c ∈ bone,
        c - rot d ∈ Finset.Icc (-2 : ℤ) 4 ×ˢ Finset.Icc (-2 : ℤ) 4 ∧
        c - (d + rot (-d)) ∈ Finset.Icc (-2 : ℤ) 4 ×ˢ Finset.Icc (-2 : ℤ) 4 := by decide +kernel
    have k2 : ∀ x ∈ boneEdges, x.1 ∈ Finset.Icc (-2 : ℤ) 4 ×ˢ Finset.Icc (-2 : ℤ) 4 ∧
        x.2 ∈ Finset.Icc (-2 : ℤ) 4 ×ˢ Finset.Icc (-2 : ℤ) 4 := by decide +kernel
    have n1 : v + rot d ∉ bone := fun hm => hv (by simpa using (k1 d h _ hm).1)
    have n2 : v + (d + rot (-d)) ∉ bone := fun hm => hv (by simpa using (k1 d h _ hm).2)
    have n3 : (v, v + d) ∉ boneEdges := fun hm => hv (k2 _ hm).1
    have n4 : (v + d, v) ∉ boneEdges := fun hm => hv (k2 _ hm).2
    rw [List.count_eq_zero_of_not_mem n3, List.count_eq_zero_of_not_mem n4]
    simp [ind, n1, n2]

lemma bone_tiling : IsSignedTiling {(bone, 1)} bone :=
  ⟨by intro x hx; rw [Multiset.mem_singleton.1 hx]; exact Or.inr (Or.inl bone_bone), by simp⟩

/-- At most one finite set of hexagons is enclosed by a closed walk. -/
theorem encloses_unique {u : Pt} {p : hexGraph.Walk u u} {R R' : Finset Pt} (h : Encloses p R)
    (h' : Encloses p R') : R = R' := by
  have key : ∀ c, IsCell c → ind R c - ind R' c = ind R (c + (1, 1)) - ind R' (c + (1, 1)) := by
    intro c hc
    have hadj : hexGraph.Adj (c + (1, 0)) (c + (0, 1)) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [IsCell, IsVertex, Prod.fst_add, Prod.snd_add] at *; omega
      · simp only [IsCell, IsVertex, Prod.fst_add, Prod.snd_add] at *; omega
      · rw [add_sub_add_left_eq_sub]; decide
    have h1 := h.2 _ _ hadj
    have h2 := h'.2 _ _ hadj
    have e1 : leftCell (c + (1, 0)) (c + (0, 1)) = c := by
      ext <;> simp [leftCell, rot]
    have e2 : rightCell (c + (1, 0)) (c + (0, 1)) = c + (1, 1) := by
      ext <;> simp [rightCell, leftCell, rot]
    rw [e1, e2] at h1 h2
    linarith
  have key2 : ∀ (k : ℕ) (c : Pt), IsCell c →
      ind R c - ind R' c = ind R (c + (k : ℤ) • (1, 1)) - ind R' (c + (k : ℤ) • (1, 1)) := by
    intro k c hc
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, key _ (by simp only [IsCell, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] at *; omega)]
      have e : c + (k : ℤ) • ((1, 1) : Pt) + (1, 1) = c + ((k + 1 : ℕ) : ℤ) • ((1, 1) : Pt) := by
        ext <;> simp <;> ring
      rw [e]
  have key3 : ∀ c, IsCell c → ind R c = ind R' c := by
    intro c hc
    obtain ⟨N, hN⟩ := ((R ∪ R').image Prod.fst).exists_le
    have h1 := key2 (N - c.1 + 1).toNat c hc
    have h2 : c + ((N - c.1 + 1).toNat : ℤ) • ((1, 1) : Pt) ∉ R ∪ R' := by
      intro hm
      have h3 := hN _ (Finset.mem_image_of_mem Prod.fst hm)
      simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul, mul_one] at h3
      omega
    rw [Finset.mem_union, not_or] at h2
    simp only [ind, h2.1, h2.2, ite_false] at h1 ⊢
    linarith
  ext c
  constructor
  · intro hc
    have := key3 c (h.1 c hc)
    by_contra hn
    simp [ind, hc, hn] at this
  · intro hc
    have := key3 c (h'.1 c hc)
    by_contra hn
    simp [ind, hc, hn] at this

/-- The conjecture is false as stated: the number of stones mod 2 is not determined by the loop. For the loop
around a bone, one bone (`s = 0`) and three stones with weights `+1, +1, -1` (`s = 3`) are both signed
tilings. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := h 3 (Or.inl rfl) _ (Complex.isPrimitiveRoot_exp 3 (by norm_num)) _ boneLoop boneLoop_cycle bone
    boneLoop_encloses
  exact sign_rule_fails ⟨_, bone_tiling⟩ _ h1.2
