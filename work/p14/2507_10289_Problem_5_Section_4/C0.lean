section frames
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ} {α β : Type}

/-- matrix of a frame -/
def Mat (e : Fin (n+3) → Fin (n+2) → F) : Matrix (Fin (n+2)) (Fin (n+2)) F :=
  Matrix.of fun i j => e i.succ j - e 0 j
def IsFrame (e : Fin (n+3) → Fin (n+2) → F) : Prop := (Mat e).det ≠ 0
def act (e : Fin (n+3) → Fin (n+2) → F) (x : Fin (n+2) → F) : Fin (n+2) → F := e 0 + x ᵥ* Mat e
noncomputable def inv (e : Fin (n+3) → Fin (n+2) → F) (x : Fin (n+2) → F) : Fin (n+2) → F := (x - e 0) ᵥ* (Mat e)⁻¹

lemma act_sum (e : Fin (n+3) → Fin (n+2) → F) (x : Fin (n+2) → F) :
    act e x - e 0 = ∑ i, x i • (e i.succ - e 0) := by
  ext j
  simp [act, Mat, Matrix.vecMul, dotProduct]

lemma act_inv {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (x : Fin (n+2) → F) : act e (inv e x) = x := by
  simp only [act, inv, Matrix.vecMul_vecMul]
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.vecMul_one]; abel

lemma inv_act {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (x : Fin (n+2) → F) : inv e (act e x) = x := by
  simp only [act, inv, add_sub_cancel_left, Matrix.vecMul_vecMul]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.vecMul_one]

lemma act_injective {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) : Function.Injective (act e) :=
  Function.LeftInverse.injective (inv_act h)
lemma inv_injective {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) : Function.Injective (inv e) :=
  Function.LeftInverse.injective (act_inv h)

lemma frame_iff (e : Fin (n+3) → Fin (n+2) → F) : IsFrame e ↔
    ∀ p, ∃ y : Fin (n+2) → Fin (n+2) → F, (∀ i, K (e 0) (e i.succ) (y i)) ∧ p - e 0 = ∑ i, (y i - e 0) := by
  constructor
  · intro h p
    refine ⟨fun i => e 0 + inv e p i • (e i.succ - e 0), fun i => ⟨_, rfl⟩, ?_⟩
    have := act_sum e (inv e p)
    rw [act_inv h] at this
    rw [this]; simp
  · intro h
    have : Function.Surjective (Mat e).vecMul := by
      intro q
      obtain ⟨y, hy, hs⟩ := h (q + e 0)
      choose t ht using hy
      refine ⟨t, ?_⟩
      have h2 := act_sum e t
      simp only [act, add_sub_cancel_left] at h2
      show t ᵥ* Mat e = q
      rw [h2]
      rw [add_sub_cancel_right] at hs
      rw [hs]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ht i]; simp
    have hu := Matrix.vecMul_surjective_iff_isUnit.1 this
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma df_frame (f : Fin (n+3) → α) : Df {v : α → (Fin (n+2) → F) | IsFrame (fun i => v (f i))} := by
  simp only [frame_iff]
  exact Df.all (Df.exs ((Df.all_fin (fun i => df_K _ _ _)).and (df_sum _ _ _ _)))

lemma NC_frame {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) {i j : Fin (n+2)} (hij : i ≠ j) :
    NC (e 0) (e i.succ) (e j.succ) := by
  refine NC.of_ind (fun a b he => ?_)
  have h1 := act_sum e (Pi.single i a + Pi.single j b)
  have h2 : ∑ k, (Pi.single i a + Pi.single j b : Fin (n+2) → F) k • (e k.succ - e 0) = 0 := by
    rw [← he]
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
  rw [h2] at h1
  have h3 : (Pi.single i a + Pi.single j b : Fin (n+2) → F) = 0 := by
    apply act_injective h
    rw [sub_eq_zero.1 h1]; simp [act]
  have a1 := congrFun h3 i
  have a2 := congrFun h3 j
  simp [hij, hij.symm] at a1 a2
  exact ⟨a1, a2⟩

/-- coordinate on the first axis -/
noncomputable def co (e : Fin (n+3) → Fin (n+2) → F) (y : Fin (n+2) → F) : F := inv e y 0
def pt (e : Fin (n+3) → Fin (n+2) → F) (t : F) : Fin (n+2) → F := e 0 + t • (e (0 : Fin (n+2)).succ - e 0)

lemma pt_eq (e : Fin (n+3) → Fin (n+2) → F) (t : F) : pt e t = act e (Pi.single 0 t) := by
  have := act_sum e (Pi.single 0 t)
  rw [← sub_add_cancel (act e _) (e 0), this]
  simp [pt, Pi.single_apply, ite_smul]; abel

lemma co_pt {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (t : F) : co e (pt e t) = t := by
  rw [co, pt_eq, inv_act h]; simp

def OnL (e : Fin (n+3) → Fin (n+2) → F) (y : Fin (n+2) → F) : Prop := K (e 0) (e (0 : Fin (n+2)).succ) y
lemma onL_pt (e : Fin (n+3) → Fin (n+2) → F) (t : F) : OnL e (pt e t) := ⟨t, rfl⟩
lemma pt_co {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) {y : Fin (n+2) → F} (hy : OnL e y) : pt e (co e y) = y := by
  obtain ⟨t, rfl⟩ := hy
  have := co_pt h t
  rw [pt] at this
  rw [this]; rfl

variable (n) in
/-- coded scalar sets -/
def SC (S : (α → F) → Prop) : Prop :=
  Df {w : Fin (n+3) ⊕ α → (Fin (n+2) → F) | (IsFrame (fun i => w (Sum.inl i)) ∧ ∀ a, OnL (fun i => w (Sum.inl i)) (w (Sum.inr a))) ∧
    S (fun a => co (fun i => w (Sum.inl i)) (w (Sum.inr a)))}

lemma df_base [Finite α] {γ : Type} (f : Fin (n+3) → γ) (g : α → γ) :
    Df {w : γ → (Fin (n+2) → F) | IsFrame (fun i => w (f i)) ∧ ∀ a, OnL (fun i => w (f i)) (w (g a))} :=
  (df_frame _).and (Df.all_fin (fun a => df_K _ _ _))

lemma SC.of {S : (α → F) → Prop} [Finite α] {T : (Fin (n+3) ⊕ α → (Fin (n+2) → F)) → Prop} (h : Df {w | T w})
   (H : ∀ w, IsFrame (fun i => w (Sum.inl i)) → (∀ a, OnL (fun i => w (Sum.inl i)) (w (Sum.inr a))) →
    (S (fun a => co (fun i => w (Sum.inl i)) (w (Sum.inr a))) ↔ T w)) : SC n S := by
  refine ((df_base Sum.inl Sum.inr).and h).of_eq (fun w => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (H w h1 h2).1 h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (H w h1 h2).2 h3⟩

lemma SC.and {S T : (α → F) → Prop} (h : SC n S) (h' : SC n T) : SC n (fun t => S t ∧ T t) :=
  (Df.and h h').of_eq (fun w => by simp only [Set.mem_ofPred_eq]; tauto)
lemma SC.not [Finite α] {S : (α → F) → Prop} (h : SC n S) : SC n (fun t => ¬ S t) :=
  SC.of (Df.not h) (fun w h1 h2 => by simp only [h1, h2, true_and, implies_true])
lemma SC.comp [Finite α] {S : (β → F) → Prop} (h : SC n S) (f : β → α) : SC n (fun t : α → F => S (fun b => t (f b))) :=
  SC.of (Df.comp h (Sum.map id f)) (fun w h1 h2 => by
    simp only [Sum.map_inl, Sum.map_inr, id, h1, h2, true_and, implies_true])
lemma SC.exs [Finite α] [Finite β] {S : (α → F) → (β → F) → Prop}
    (h : SC n (fun u : α ⊕ β → F => S (fun a => u (Sum.inl a)) (fun b => u (Sum.inr b)))) :
    SC n (fun t => ∃ s, S t s) := by
  refine SC.of (T := fun w => ∃ y : β → (Fin (n+2) → F),
     (IsFrame (fun i => w (Sum.inl i)) ∧ ∀ a : α ⊕ β, OnL (fun i => w (Sum.inl i)) (Sum.elim (fun a => w (Sum.inr a)) y a)) ∧
     S (fun a => co (fun i => w (Sum.inl i)) (w (Sum.inr a))) (fun b => co (fun i => w (Sum.inl i)) (y b))) (Df.exs ?_) ?_
  · refine (Df.comp h (Sum.elim (fun i => Sum.inl (Sum.inl i)) (Sum.elim (fun a => Sum.inl (Sum.inr a)) Sum.inr))).of_eq (fun w => ?_)
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.forall]
  · intro w h1 h2
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨fun b => pt (fun i => w (Sum.inl i)) (s b), ⟨h1, ?_⟩, ?_⟩
      · rintro (a | b)
        · exact h2 a
        · exact onL_pt _ _
      · simp only [co_pt h1]; exact hs
    · rintro ⟨y, _, h⟩; exact ⟨_, h⟩
lemma SC.ex [Finite α] {S : (α → F) → F → Prop}
    (h : SC n (fun u : α ⊕ Unit → F => S (fun a => u (Sum.inl a)) (u (Sum.inr ())))) :
    SC n (fun t => ∃ s, S t s) := by
  have := SC.exs (β := Unit) (S := fun t s => S t (s ())) h
  convert this using 2 with t
  exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩, fun ⟨x, hx⟩ => ⟨x (), hx⟩⟩
lemma SC.all_fin [Finite α] [Finite β] {S : β → (α → F) → Prop} (h : ∀ b, SC n (S b)) : SC n (fun t => ∀ b, S b t) :=
  SC.of (Df.all_fin h) (fun w h1 h2 => by simp only [h1, h2, true_and, implies_true])

lemma sc_eq [Finite α] (i j : α) : SC n (fun t : α → F => t i = t j) :=
  SC.of (df_eq (Sum.inr i) (Sum.inr j)) (fun w h1 h2 => by
    beta_reduce
    constructor
    · intro h; rw [← pt_co h1 (h2 i), h, pt_co h1 (h2 j)]
    · intro h; rw [h])
lemma sc_zero [Finite α] (i : α) : SC n (fun t : α → F => t i = 0) :=
  SC.of (df_eq (Sum.inr i) (Sum.inl 0)) (fun w h1 h2 => by
    beta_reduce
    constructor
    · intro h; rw [← pt_co h1 (h2 i), h]; simp [pt]
    · intro h
      have : w (Sum.inr i) = pt (fun i => w (Sum.inl i)) 0 := by rw [h]; simp [pt]
      rw [this, co_pt h1])
lemma sc_one [Finite α] (i : α) : SC n (fun t : α → F => t i = 1) :=
  SC.of (df_eq (Sum.inr i) (Sum.inl (0 : Fin (n+2)).succ)) (fun w h1 h2 => by
    beta_reduce
    constructor
    · intro h; rw [← pt_co h1 (h2 i), h]; simp [pt]
    · intro h
      have : w (Sum.inr i) = pt (fun i => w (Sum.inl i)) 1 := by rw [h]; simp [pt]
      rw [this, co_pt h1])
lemma pt_inj {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) {s t : F} : pt e s = pt e t ↔ s = t :=
  ⟨fun h' => by rw [← co_pt h s, h', co_pt h], fun h => by rw [h]⟩
lemma sc_add [Finite α] (i j k : α) : SC n (fun t : α → F => t k = t i + t j) :=
  SC.of (df_Va (Sum.inl 0) (Sum.inr i) (Sum.inr j) (Sum.inr k)) (fun w h1 h2 => by
    beta_reduce
    rw [← pt_inj h1, Va_iff, pt_co h1 (h2 k), ← sub_left_inj (a := w (Sum.inl 0))]
    have e : pt (fun i => w (Sum.inl i)) (co (fun i => w (Sum.inl i)) (w (Sum.inr i)) + co (fun i => w (Sum.inl i)) (w (Sum.inr j))) - w (Sum.inl 0) =
      (pt (fun i => w (Sum.inl i)) (co (fun i => w (Sum.inl i)) (w (Sum.inr i))) - w (Sum.inl 0)) +
      (pt (fun i => w (Sum.inl i)) (co (fun i => w (Sum.inl i)) (w (Sum.inr j))) - w (Sum.inl 0)) := by
      simp only [pt]; module
    rw [e, pt_co h1 (h2 i), pt_co h1 (h2 j)])

lemma mul_geo {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (s t r : F) :
    r = s * t ↔ ∃ y, Sc (e 0) (e (0 : Fin (n+2)).succ) (e (1 : Fin (n+2)).succ) (pt e t) y ∧
      ((pt e s = e 0 ∧ pt e r = e 0) ∨ (pt e s ≠ e 0 ∧ Sc (e 0) (pt e s) (e (1 : Fin (n+2)).succ) (pt e r) y)) := by
  have nc := NC_frame h (i := 0) (j := 1) (by simp)
  have z : ∀ s, pt e s = e 0 ↔ s = 0 := fun s => by
    rw [← pt_inj h (t := 0)]; simp [pt]
  have nc' : s ≠ 0 → NC (e 0) (pt e s) (e (1 : Fin (n+2)).succ) := by
    intro hs
    refine NC.of_ind (fun a b he => ?_)
    have := nc.ind (a := a * s) (b := b) (by rw [← he, pt]; module)
    exact ⟨(mul_eq_zero.1 this.1).resolve_right hs, this.2⟩
  constructor
  · rintro rfl
    refine ⟨e 0 + t • (e (1 : Fin (n+2)).succ - e 0), (Sc_iff nc).2 ⟨t, rfl, rfl⟩, ?_⟩
    by_cases hs : s = 0
    · left; subst hs; simp [pt]
    · right; rw [Ne, z]
      exact ⟨hs, (Sc_iff (nc' hs)).2 ⟨t, by simp only [pt]; module, rfl⟩⟩
  · rintro ⟨y, h1, h2⟩
    rw [Sc_iff nc] at h1
    obtain ⟨t', h1, rfl⟩ := h1
    have := (pt_inj h).1 (h1 : pt e t = pt e t'); subst this
    rw [Ne, z, z] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]; simp
    · rw [Sc_iff (nc' h3)] at h4
      obtain ⟨u, h5, h6⟩ := h4
      have := nc.ext (a := 0) (b := t) (a' := 0) (b' := u) (by
        have := add_left_cancel h6
        rw [this])
      rw [← this.2] at h5
      apply (pt_inj h).1
      rw [h5]; simp only [pt]; module

lemma sc_mul [Finite α] (i j k : α) : SC n (fun t : α → F => t k = t i * t j) :=
  SC.of (T := fun w => ∃ y, Sc (w (Sum.inl 0)) (w (Sum.inl (0 : Fin (n+2)).succ)) (w (Sum.inl (1 : Fin (n+2)).succ)) (w (Sum.inr j)) y ∧
      ((w (Sum.inr i) = w (Sum.inl 0) ∧ w (Sum.inr k) = w (Sum.inl 0)) ∨ (w (Sum.inr i) ≠ w (Sum.inl 0) ∧
        Sc (w (Sum.inl 0)) (w (Sum.inr i)) (w (Sum.inl (1 : Fin (n+2)).succ)) (w (Sum.inr k)) y)))
    (Df.ex ((df_Sc _ _ _ _ _).and (((df_eq _ _).and (df_eq _ _)).or ((df_eq _ _).not.and (df_Sc _ _ _ _ _)))))
    (fun w h1 h2 => by
      beta_reduce
      rw [mul_geo h1, pt_co h1 (h2 i), pt_co h1 (h2 j), pt_co h1 (h2 k)])

variable (n) in
/-- coded scalar functions -/
def SF (g : (α → F) → F) : Prop := SC n (fun u : α ⊕ Unit → F => u (Sum.inr ()) = g (fun a => u (Sum.inl a)))

lemma SF.proj [Finite α] (a : α) : SF n (fun t : α → F => t a) := sc_eq _ _
lemma SF.zero [Finite α] : SF n (fun _ : α → F => (0:F)) := sc_zero _
lemma SF.one [Finite α] : SF n (fun _ : α → F => (1:F)) := sc_one _

/-- composition with a coded relation -/
lemma SC.subst [Finite α] [Finite β] {R : (β → F) → Prop} (hR : SC n R) {g : β → (α → F) → F} (hg : ∀ b, SF n (g b)) :
    SC n (fun t => R (fun b => g b t)) := by
  have : SC n (fun t : α → F => ∃ s : β → F, (∀ b, s b = g b t) ∧ R s) := by
    refine SC.exs ((SC.all_fin (fun b => ?_)).and (hR.comp Sum.inr))
    exact (hg b).comp (Sum.elim Sum.inl (fun _ => Sum.inr b))
  convert this using 2 with t
  constructor
  · intro h; exact ⟨_, fun b => rfl, h⟩
  · rintro ⟨s, h1, h2⟩; rwa [← funext h1]

lemma SF.wk [Finite α] {g : (α → F) → F} (hg : SF n g) : SF n (fun u : α ⊕ Unit → F => g (fun a => u (Sum.inl a))) :=
  SC.comp hg (Sum.map Sum.inl id)

lemma SF.op2 [Finite α] {op : F → F → F} (h : SC n (fun t : Fin 3 → F => t 2 = op (t 0) (t 1))) {f g : (α → F) → F}
    (hf : SF n f) (hg : SF n g) : SF n (fun t => op (f t) (g t)) := by
  have := SC.subst (α := α ⊕ Unit) h (g := ![fun u => f (fun a => u (Sum.inl a)), fun u => g (fun a => u (Sum.inl a)), fun u => u (Sum.inr ())]) (by
    intro b; fin_cases b
    · exact hf.wk
    · exact hg.wk
    · exact SF.proj _)
  exact this
lemma SF.add [Finite α] {f g : (α → F) → F} (hf : SF n f) (hg : SF n g) : SF n (fun t => f t + g t) :=
  SF.op2 (sc_add _ _ _) hf hg
lemma SF.mul [Finite α] {f g : (α → F) → F} (hf : SF n f) (hg : SF n g) : SF n (fun t => f t * g t) :=
  SF.op2 (sc_mul _ _ _) hf hg
lemma SC.eq [Finite α] {f g : (α → F) → F} (hf : SF n f) (hg : SF n g) : SC n (fun t => f t = g t) :=
  SC.subst (sc_eq (0 : Fin 2) 1) (g := ![f, g]) (by intro b; fin_cases b; exacts [hf, hg])
lemma SF.neg [Finite α] {f : (α → F) → F} (hf : SF n f) : SF n (fun t => - f t) := by
  have : SC n (fun u : α ⊕ Unit → F => u (Sum.inr ()) + f (fun a => u (Sum.inl a)) = 0) :=
    SC.eq ((SF.proj _).add hf.wk) SF.zero
  unfold SF
  convert this using 2 with t
  exact eq_neg_iff_add_eq_zero
lemma SF.sub [Finite α] {f g : (α → F) → F} (hf : SF n f) (hg : SF n g) : SF n (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg
lemma SF.sum [Finite α] {ι : Type} (s : Finset ι) {f : ι → (α → F) → F} (hf : ∀ i, SF n (f i)) : SF n (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SF.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
lemma SF.prod [Finite α] {ι : Type} (s : Finset ι) {f : ι → (α → F) → F} (hf : ∀ i, SF n (f i)) : SF n (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SF.one
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hf a).mul ih
lemma SF.pow [Finite α] {f : (α → F) → F} (hf : SF n f) (k : ℕ) : SF n (fun t => f t ^ k) := by
  induction k with
  | zero => simpa using SF.one
  | succ k ih => simp only [pow_succ]; exact ih.mul hf
lemma SF.det [Finite α] {k : ℕ} {f : Fin k → Fin k → (α → F) → F} (hf : ∀ i j, SF n (f i j)) :
    SF n (fun t => (Matrix.of (fun i j => f i j t)).det) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine SF.sum _ (fun σ => SF.mul ?_ (SF.prod _ (fun i => hf _ _)))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using SF.one
  · simpa using SF.one.neg

/-- coded point relations -/
def PC (R : (α → (Fin (n+2) → F)) → Prop) : Prop :=
  Df {w : Fin (n+3) ⊕ α → (Fin (n+2) → F) | IsFrame (fun i => w (Sum.inl i)) ∧ R (fun a => inv (fun i => w (Sum.inl i)) (w (Sum.inr a)))}

/-- linking the coordinate on the first axis to the one on the axis `i` -/
def Link (e : Fin (n+3) → Fin (n+2) → F) (i : Fin (n+2)) (y z : Fin (n+2) → F) : Prop :=
  (0 = i ∧ z = y) ∨ (0 ≠ i ∧ Sc (e 0) (e (0 : Fin (n+2)).succ) (e i.succ) y z)
lemma df_const (p : Prop) : Df {_v : α → (Fin (n+2) → F) | p} := by
  by_cases h : p
  · exact Df.of_eq (S := Set.univ) Set.definable_univ (fun v => by simp [h])
  · exact Df.of_eq (S := ∅) Set.definable_empty (fun v => by simp [h])
lemma df_Link (f : Fin (n+3) → α) (i : Fin (n+2)) (y z : α) :
    Df {v : α → (Fin (n+2) → F) | Link (fun i => v (f i)) i (v y) (v z)} :=
  ((df_const _).and (df_eq _ _)).or ((df_const _).and (df_Sc _ _ _ _ _))
lemma Link_iff {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (i : Fin (n+2)) (t : F) (z : Fin (n+2) → F) :
    Link e i (pt e t) z ↔ z = e 0 + t • (e i.succ - e 0) := by
  unfold Link
  by_cases hi : 0 = i
  · subst hi; simp [pt]
  · simp only [hi, false_and, false_or, not_false_eq_true, Ne, true_and]
    rw [Sc_iff (NC_frame h hi)]
    constructor
    · rintro ⟨u, h1, h2⟩
      have := (pt_inj h).1 (h1 : pt e t = pt e u); subst this; exact h2
    · intro h; exact ⟨t, rfl, h⟩

lemma coord_iff {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (t : Fin (n+2) → F) (p : Fin (n+2) → F) :
    (∃ z : Fin (n+2) → Fin (n+2) → F, (∀ i, Link e i (pt e (t i)) (z i)) ∧ p - e 0 = ∑ i, (z i - e 0)) ↔ inv e p = t := by
  simp only [Link_iff h]
  constructor
  · rintro ⟨z, h1, h2⟩
    apply act_injective h
    rw [act_inv h, ← sub_left_inj (a := e 0), h2, act_sum]
    refine Finset.sum_congr rfl (fun i _ => by rw [h1]; simp)
  · rintro rfl
    refine ⟨_, fun i => rfl, ?_⟩
    have := act_sum e (inv e p)
    rw [act_inv h] at this
    rw [this]; simp

lemma PC.of_SC [Finite α] {R : (α → (Fin (n+2) → F)) → Prop}
    (h : SC n (fun t : α × Fin (n+2) → F => R (fun a i => t (a, i)))) : PC R := by
  have : Df {w : Fin (n+3) ⊕ α → (Fin (n+2) → F) | ∃ y : α × Fin (n+2) → (Fin (n+2) → F),
     ((IsFrame (fun i => w (Sum.inl i)) ∧ ∀ a, OnL (fun i => w (Sum.inl i)) (y a)) ∧
      R (fun a i => co (fun i => w (Sum.inl i)) (y (a, i)))) ∧
     ∀ a, ∃ z : Fin (n+2) → Fin (n+2) → F, (∀ i, Link (fun i => w (Sum.inl i)) i (y (a,i)) (z i)) ∧
        w (Sum.inr a) - w (Sum.inl 0) = ∑ i, (z i - w (Sum.inl 0))} := by
    refine Df.exs (Df.and ?_ (Df.all_fin (fun a => Df.exs ((Df.all_fin (fun i => ?_)).and (df_sum _ _ _ _)))))
    · exact Df.comp h (Sum.map Sum.inl id)
    · exact df_Link (fun i => Sum.inl (Sum.inl (Sum.inl i))) i _ _
  refine this.of_eq (fun w => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => pt (fun i => w (Sum.inl i)) (inv (fun i => w (Sum.inl i)) (w (Sum.inr a.1)) a.2), ⟨⟨h1, fun a => onL_pt _ _⟩, ?_⟩, fun a => ?_⟩
    · simp only [co_pt h1]; exact h2
    · exact (coord_iff h1 _ _).2 rfl
  · rintro ⟨y, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, ?_⟩
    convert h3 using 2 with a
    refine (coord_iff h1 _ _).1 ?_
    obtain ⟨z, h5, h6⟩ := h4 a
    refine ⟨z, fun i => ?_, h6⟩
    rw [pt_co h1 (h2 _)]; exact h5 i

lemma PC.not {R : (α → (Fin (n+2) → F)) → Prop} (h : PC R) : PC (fun x => ¬ R x) :=
  ((df_frame Sum.inl).and (Df.not h)).of_eq (fun w => by simp only [Set.mem_ofPred_eq]; tauto)
lemma PC.imp {R S : (α → (Fin (n+2) → F)) → Prop} (h : PC R) (h' : PC S) : PC (fun x => R x → S x) :=
  ((df_frame Sum.inl).and (Df.imp h h')).of_eq (fun w => by simp only [Set.mem_ofPred_eq]; tauto)
lemma PC.comp {R : (β → (Fin (n+2) → F)) → Prop} (h : PC R) (f : β → α) : PC (fun x : α → _ => R (fun b => x (f b))) :=
  (Df.comp h (Sum.map id f)).of_eq (fun w => by simp only [Set.mem_ofPred_eq, Sum.map_inl, Sum.map_inr, id])

/-- relations definable in a structure with coded basic relations are coded -/
lemma PC.of_formula {L : FirstOrder.Language.{0,0}} [L.Structure (Fin (n+2) → F)] (hf : ∀ k, IsEmpty (L.Functions k))
    (hr : ∀ k (r : L.Relations k), PC (fun x : Fin k → (Fin (n+2) → F) => Language.Structure.RelMap r x)) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k), PC (fun x : α ⊕ Fin k → (Fin (n+2) → F) =>
      φ.Realize (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i))) := by
  have tm : ∀ {γ : Type} (t : L.Term γ), ∃ g, t = Language.Term.var g := by
    intro γ t
    cases t with
    | var g => exact ⟨g, rfl⟩
    | func f _ => exact ((hf _).false f).elim
  have ev : ∀ {k : ℕ} (x : α ⊕ Fin k → (Fin (n+2) → F)), Sum.elim (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i)) = x := by
    intro k x; ext g : 1; cases g <;> rfl
  intro k φ
  induction φ with
  | falsum => exact (df_const False).of_eq (fun w => by simp [Language.BoundedFormula.Realize])
  | equal t₁ t₂ =>
    obtain ⟨a, rfl⟩ := tm t₁
    obtain ⟨b, rfl⟩ := tm t₂
    refine ((df_frame Sum.inl).and (df_eq (Sum.inr a) (Sum.inr b))).of_eq (fun w => ?_)
    simp only [Set.mem_ofPred_eq, Language.BoundedFormula.Realize, Language.Term.realize_var, ev]
    refine and_congr_right (fun h => (inv_injective h).eq_iff)
  | rel r ts =>
    choose g hg using fun i => tm (ts i)
    have := (hr _ r).comp g
    simp only [Language.BoundedFormula.Realize, hg, Language.Term.realize_var, ev]
    exact this
  | imp _ _ h1 h2 => exact h1.imp h2
  | @all k φ ih =>
    have : Df {w : Fin (n+3) ⊕ (α ⊕ Fin k) → (Fin (n+2) → F) | ∀ p, IsFrame (fun i => w (Sum.inl i)) ∧
       φ.Realize (fun a => inv (fun i => w (Sum.inl i)) (w (Sum.inr (Sum.inl a))))
        (Fin.snoc (fun j => inv (fun i => w (Sum.inl i)) (w (Sum.inr (Sum.inr j)))) (inv (fun i => w (Sum.inl i)) p))} := by
      refine Df.all ?_
      refine (Df.comp ih (Sum.elim (fun i => Sum.inl (Sum.inl i)) (Sum.elim (fun a => Sum.inl (Sum.inr (Sum.inl a)))
        (Fin.snoc (α := fun _ => (Fin (n+3) ⊕ (α ⊕ Fin k)) ⊕ Unit) (fun j => Sum.inl (Sum.inr (Sum.inr j))) (Sum.inr ()))))).of_eq (fun w => ?_)
      simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      refine and_congr_right (fun _ => iff_of_eq (congrArg _ ?_))
      ext j : 1
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    refine this.of_eq (fun w => ?_)
    simp only [Set.mem_ofPred_eq, Language.BoundedFormula.Realize]
    constructor
    · rintro ⟨h1, h2⟩ p; exact ⟨h1, h2 _⟩
    · intro h
      refine ⟨(h 0).1, fun q => ?_⟩
      have := (h (act (fun i => w (Sum.inl i)) q)).2
      rwa [inv_act (h 0).1] at this

lemma PC.of_definable {L : FirstOrder.Language.{0,0}} [L.Structure (Fin (n+2) → F)] (hf : ∀ k, IsEmpty (L.Functions k))
    (hr : ∀ k (r : L.Relations k), PC (fun x : Fin k → (Fin (n+2) → F) => Language.Structure.RelMap r x))
    {R : (α → (Fin (n+2) → F)) → Prop} (h : (∅ : Set (Fin (n+2) → F)).Definable L {x | R x}) : PC R := by
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 h
  have e : ∀ x, R x ↔ φ.Realize x := fun x => by
    have := Set.ext_iff.1 hφ x; simpa using this
  have := PC.of_formula (α := α) hf hr φ
  refine (Df.comp this (Sum.elim Sum.inl (Sum.elim Sum.inr (fun i : Fin 0 => i.elim0)))).of_eq (fun w => ?_)
  simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, e, Language.Formula.Realize]
  refine and_congr_right (fun _ => iff_of_eq (congrArg _ (Subsingleton.elim _ _)))

/-- the standard frame -/
def std : Fin (n+3) → Fin (n+2) → F := Fin.cons 0 (fun i => Pi.single i 1)
lemma Mat_std : Mat (std : Fin (n+3) → Fin (n+2) → F) = 1 := by
  ext i j; simp [Mat, std, Matrix.one_apply, Pi.single_apply, eq_comm]
lemma std_frame : IsFrame (std : Fin (n+3) → Fin (n+2) → F) := by simp [IsFrame, Mat_std]
lemma inv_std (x : Fin (n+2) → F) : inv std x = x := by simp [inv, Mat_std, std]

lemma definable_of_PC {L : FirstOrder.Language.{0,0}} [L.Structure (Fin (n+2) → F)]
    (hL : ∀ {γ : Type} {S : Set (γ → (Fin (n+2) → F))}, Df S → (∅ : Set (Fin (n+2) → F)).Definable L S)
    {m : ℕ} {Q : (Fin m → (Fin (n+2) → F)) → Prop} (hQ : (∅ : Set (Fin (n+2) → F)).Definable L {x | Q x}) (hQ' : PC Q)
    {R : (α → (Fin (n+2) → F)) → Prop} (hR : PC R)
    (H : ∀ e, IsFrame e → (∀ x, Q x ↔ Q (fun a => inv e (x a))) → ∀ x, R (fun a => inv e (x a)) → R x) :
    (∅ : Set (Fin (n+2) → F)).Definable L {x | R x} := by
  have h1 : (∅ : Set (Fin (n+2) → F)).Definable L {w : α ⊕ Fin (n+3) → (Fin (n+2) → F) |
      ∀ x : Fin m → (Fin (n+2) → F), Q x ↔ (IsFrame (fun i => w (Sum.inr i)) ∧ Q (fun a => inv (fun i => w (Sum.inr i)) (x a)))} := by
    have a1 := Set.Definable.preimage_comp (Sum.inr : Fin m → (α ⊕ Fin (n+3)) ⊕ Fin m) hQ
    have a2 := Set.Definable.preimage_comp (Sum.map Sum.inr id : Fin (n+3) ⊕ Fin m → (α ⊕ Fin (n+3)) ⊕ Fin m) (hL hQ')
    have a3 := (a1.inter a2).union (a1.compl.inter a2.compl)
    have := Set.Definable.forall_of_finite a3
    convert this using 1
    ext w
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' (fun x => ?_)
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
    exact iff_iff_and_or_not_and_not
  have h2 := Set.Definable.preimage_comp (Sum.elim Sum.inr Sum.inl : Fin (n+3) ⊕ α → α ⊕ Fin (n+3)) (hL hR)
  have := Set.Definable.exists_of_finite (h1.inter h2)
  convert this using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨std, fun x => by simp [inv_std, std_frame], std_frame, by simpa [inv_std] using h⟩
  · rintro ⟨e, h1, h2, h3⟩
    exact H e h2 (fun x => by rw [h1 x]; simp [h2]) v h3

lemma definable_invariant {L : FirstOrder.Language.{0,0}} [L.Structure (Fin (n+2) → F)] (hf : ∀ k, IsEmpty (L.Functions k))
    (g : (Fin (n+2) → F) ≃ (Fin (n+2) → F))
    (hg : ∀ k (r : L.Relations k) (x : Fin k → (Fin (n+2) → F)), Language.Structure.RelMap r (g ∘ x) ↔ Language.Structure.RelMap r x)
    {R : (α → (Fin (n+2) → F)) → Prop} (h : (∅ : Set (Fin (n+2) → F)).Definable L {x | R x}) (x : α → (Fin (n+2) → F)) :
    R (fun a => g (x a)) ↔ R x := by
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 h
  have e : ∀ x, R x ↔ φ.Realize x := fun x => by
    have := Set.ext_iff.1 hφ x; simpa using this
  let G : (Fin (n+2) → F) ≃[L] (Fin (n+2) → F) :=
    { toEquiv := g, map_fun' := fun f => ((hf _).false f).elim, map_rel' := fun r x => hg _ r x }
  rw [e, e]
  exact Language.StrongHomClass.realize_formula G φ
end frames
