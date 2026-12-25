import Mathlib

namespace Swarm

/-- Formulas of the language of intuitionistic modal logic with box and diamond, over
countably many propositional variables. -/
inductive Form : Type
  | var : ℕ → Form
  | bot : Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | imp : Form → Form → Form
  | box : Form → Form
  | dia : Form → Form

namespace Form

/-- Negation `¬φ := φ → ⊥`. -/
def neg (φ : Form) : Form := imp φ bot

/-- `⊤ := ¬⊥`. -/
def top : Form := neg bot

/-- A formula is diamond-free if the diamond does not occur in it. -/
def DiamondFree : Form → Prop
  | var _ => True
  | bot => True
  | and φ ψ => DiamondFree φ ∧ DiamondFree ψ
  | or φ ψ => DiamondFree φ ∧ DiamondFree ψ
  | imp φ ψ => DiamondFree φ ∧ DiamondFree ψ
  | box φ => DiamondFree φ
  | dia _ => False

end Form

open Form

/-- All instances of the axioms of `CK`: a Hilbert axiomatisation of intuitionistic
propositional logic, together with the axioms `K_box` and `K_dia`. -/
inductive CKAxiom : Form → Prop
  | k (φ ψ) : CKAxiom (imp φ (imp ψ φ))
  | s (φ ψ χ) : CKAxiom (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  | andI (φ ψ) : CKAxiom (imp φ (imp ψ (and φ ψ)))
  | andL (φ ψ) : CKAxiom (imp (and φ ψ) φ)
  | andR (φ ψ) : CKAxiom (imp (and φ ψ) ψ)
  | orL (φ ψ) : CKAxiom (imp φ (or φ ψ))
  | orR (φ ψ) : CKAxiom (imp ψ (or φ ψ))
  | orE (φ ψ χ) : CKAxiom (imp (imp φ χ) (imp (imp ψ χ) (imp (or φ ψ) χ)))
  | exfalso (φ) : CKAxiom (imp bot φ)
  | kBox (φ ψ) : CKAxiom (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  | kDia (φ ψ) : CKAxiom (imp (box (imp φ ψ)) (imp (dia φ) (dia ψ)))

/-- The (instances of the) axiom `N_dia`: `◇⊥ → ⊥`. -/
def AxN : Set Form := {imp (dia bot) bot}

/-- The instances of the axiom `C_dia`: `◇(φ ∨ ψ) → ◇φ ∨ ◇ψ`. -/
def AxC : Set Form := {χ | ∃ φ ψ, χ = imp (dia (or φ ψ)) (or (dia φ) (dia ψ))}

/-- The instances of the axiom `I_diabox`: `(◇φ → □ψ) → □(φ → ψ)`. -/
def AxI : Set Form := {χ | ∃ φ ψ, χ = imp (imp (dia φ) (box ψ)) (box (imp φ ψ))}

/-- The generalised Hilbert calculus `CK ⊕ Ax` (Definition III.1 of the source):
`Proves Ax Γ φ` means that the consecution `Γ ⊢ φ` is provable in `CK ⊕ Ax`, where `Ax` is
the set of all instances of the additional axioms. Necessitation has an empty premise context. -/
inductive Proves (Ax : Set Form) : Set Form → Form → Prop
  | ax {Γ φ} : CKAxiom φ ∨ φ ∈ Ax → Proves Ax Γ φ
  | mp {Γ φ ψ} : Proves Ax Γ φ → Proves Ax Γ (imp φ ψ) → Proves Ax Γ ψ
  | nec {Γ φ} : Proves Ax ∅ φ → Proves Ax Γ (box φ)
  | el {Γ φ} : φ ∈ Γ → Proves Ax Γ φ

/-- The diamond-free fragment of `CK ⊕ Ax`: its diamond-free theorems. -/
def diamondFreeFragment (Ax : Set Form) : Set Form :=
  {φ | φ.DiamondFree ∧ Proves Ax ∅ φ}

/-- Open question VII.4 (first part) of "Semantical Analysis of Intuitionistic Modal Logics
between CK and IK" (arXiv:2408.00262), read as an assertion: the diamond-free fragment of
`CK ⊕ N_dia ⊕ I_diabox` coincides with that of `CK ⊕ N_dia ⊕ I_diabox ⊕ C_dia` (which is `IK`). -/
def Statement : Prop :=
  diamondFreeFragment (AxN ∪ AxI) = diamondFreeFragment (AxN ∪ AxI ∪ AxC)

/-! ### The separating formula -/

/-- `□(p ∨ ¬p)`. -/
def fB : Form := box (or (var 0) (neg (var 0)))

/-- `¬□¬p ∨ ¬□¬¬p`. -/
def fE : Form := or (neg (box (neg (var 0)))) (neg (box (neg (neg (var 0)))))

/-- The separating formula `((B → E) → B) → B`. -/
def fF : Form := imp (imp (imp fB fE) fB) fB

/-! ### Derivation in `IK` -/

section Derivation
variable {Ax : Set Form}

theorem ck {Γ φ} (h : CKAxiom φ) : Proves Ax Γ φ := .ax (.inl h)

theorem imp_self' (Γ φ) : Proves Ax Γ (imp φ φ) :=
  .mp (ck (.k φ φ)) (.mp (ck (.k φ (imp φ φ))) (ck (.s φ (imp φ φ) φ)))

theorem ded_aux {Δ ψ} (h : Proves Ax Δ ψ) :
    ∀ (Γ : Set Form) (φ), Δ ⊆ insert φ Γ → Proves Ax Γ (imp φ ψ) := by
  induction h with
  | ax h => intro Γ φ _; exact .mp (.ax h) (ck (.k _ _))
  | mp _ _ ih1 ih2 => intro Γ φ hs; exact .mp (ih1 Γ φ hs) (.mp (ih2 Γ φ hs) (ck (.s _ _ _)))
  | nec h _ => intro Γ φ _; exact .mp (.nec h) (ck (.k _ _))
  | el h =>
    intro Γ φ hs
    rcases hs h with h | h
    · subst h; exact imp_self' _ _
    · exact .mp (.el h) (ck (.k _ _))

/-- Deduction theorem. -/
theorem ded {Γ : Set Form} {φ ψ} (h : Proves Ax (insert φ Γ) ψ) : Proves Ax Γ (imp φ ψ) :=
  ded_aux h Γ φ subset_rfl

/-- `◇φ → ¬□¬φ` from `N_dia`. -/
theorem dia_neg (hN : AxN ⊆ Ax) (Γ φ) : Proves Ax Γ (imp (dia φ) (neg (box (neg φ)))) := by
  apply ded
  apply ded
  have h1 : Proves Ax (insert (box (neg φ)) (insert (dia φ) Γ)) (dia bot) :=
    .mp (.el (φ := dia φ) (by simp))
      (.mp (.el (φ := box (neg φ)) (by simp)) (ck (.kDia φ bot)))
  exact .mp h1 (.ax (.inr (hN rfl)))

theorem ik_proves : Proves (AxN ∪ AxI ∪ AxC) ∅ fF := by
  have hN : AxN ⊆ AxN ∪ AxI ∪ AxC := fun x hx => .inl (.inl hx)
  apply ded
  set D : Form := or (var 0) (neg (var 0)) with hD
  have key : Proves (AxN ∪ AxI ∪ AxC) (insert (imp (imp fB fE) fB) ∅) (box (imp top D)) := by
    refine .mp ?_ (.ax (.inr (.inl (.inr ⟨top, D, rfl⟩))))
    apply ded
    refine .mp ?_ (.el (φ := imp (imp fB fE) fB) (by simp))
    apply ded
    have h1 : ∀ Γ, fB ∈ Γ → Proves (AxN ∪ AxI ∪ AxC) Γ (box (imp top D)) := fun Γ h =>
      .mp (.el h) (.mp (.nec (ck (.k D top))) (ck (.kBox _ _)))
    have h2 := h1 (insert fB (insert (dia top) (insert (imp (imp fB fE) fB) ∅))) (by simp)
    have h3 := Proves.mp (.el (φ := dia top) (by simp)) (.mp h2 (ck (.kDia top D)))
    have h4 := Proves.mp h3 (.ax (.inr (.inr ⟨var 0, neg (var 0), rfl⟩)))
    refine .mp h4 (.mp ?_ (.mp ?_ (ck (.orE _ _ _))))
    · exact ded (.mp (.mp (.el (by simp)) (dia_neg hN _ _)) (ck (.orR _ _)))
    · exact ded (.mp (.mp (.el (by simp)) (dia_neg hN _ _)) (ck (.orL _ _)))
  have h5 : Proves (AxN ∪ AxI ∪ AxC) ∅ (imp (imp top D) D) :=
    ded (.mp (imp_self' _ bot) (.el (by simp [top, neg])))
  exact .mp key (.mp (.nec h5) (ck (.kBox _ _)))

end Derivation

/-! ### The countermodel for `CK ⊕ N_dia ⊕ I_diabox`

Worlds: `0 = u, 1 = v, 2 = v₁, 3 = v₂, 4 = y, 5 = y_p, 6 = y_n`. (The exploding world of the
source would be isolated here, so it is omitted.) -/

/-- The intuitionistic order. -/
def le (a b : Fin 7) : Prop :=
  a = b ∨ (a, b) ∈ [((0 : Fin 7), (1 : Fin 7)), (0, 2), (0, 3), (1, 2), (1, 3), (4, 5), (4, 6)]

/-- The modal relation. -/
def R (a b : Fin 7) : Prop :=
  (a, b) ∈ [((0 : Fin 7), (4 : Fin 7)), (1, 5), (1, 6), (2, 6), (3, 5)]

instance : DecidableRel le := fun a b => by unfold le; infer_instance
instance : DecidableRel R := fun a b => by unfold R; infer_instance

theorem le_refl' (a) : le a a := .inl rfl
theorem le_trans' : ∀ a b c, le a b → le b c → le a c := by decide

/-- The frame condition for `I_diabox`. -/
theorem frameI : ∀ x y z, R x y → le y z →
    ∃ u, le x u ∧ R u z ∧ ∀ s, le u s → ∃ t, R s t ∧ le z t := by decide

/-- Forcing in the countermodel; every variable is true exactly at world `5`. -/
def Forces : Fin 7 → Form → Prop
  | w, .var _ => w = 5
  | _, .bot => False
  | w, .and φ ψ => Forces w φ ∧ Forces w ψ
  | w, .or φ ψ => Forces w φ ∨ Forces w ψ
  | w, .imp φ ψ => ∀ y, le w y → Forces y φ → Forces y ψ
  | w, .box φ => ∀ y z, le w y → R y z → Forces z φ
  | w, .dia φ => ∀ y, le w y → ∃ z, R y z ∧ Forces z φ

theorem var_mono : ∀ w y : Fin 7, le w y → w = 5 → y = 5 := by decide

theorem persist : ∀ (φ : Form) (w y), le w y → Forces w φ → Forces y φ
  | .var _, w, y, h, hw => var_mono w y h hw
  | .bot, _, _, _, hw => hw
  | .and φ ψ, w, y, h, hw => ⟨persist φ w y h hw.1, persist ψ w y h hw.2⟩
  | .or φ ψ, w, y, h, hw => hw.imp (persist φ w y h) (persist ψ w y h)
  | .imp _ _, _, _, h, hw => fun z hz => hw z (le_trans' _ _ _ h hz)
  | .box _, _, _, h, hw => fun z t hz => hw z t (le_trans' _ _ _ h hz)
  | .dia _, _, _, h, hw => fun z hz => hw z (le_trans' _ _ _ h hz)

theorem sound_ck {φ} (h : CKAxiom φ) (w) : Forces w φ := by
  cases h with
  | k φ ψ => exact fun y _ h z hz _ => persist φ y z hz h
  | s φ ψ χ =>
    exact fun y _ h z hz h' t ht h'' =>
      h t (le_trans' _ _ _ hz ht) h'' t (le_refl' t) (h' t ht h'')
  | andI φ ψ => exact fun y _ h z hz h' => ⟨persist φ y z hz h, h'⟩
  | andL φ ψ => exact fun y _ h => h.1
  | andR φ ψ => exact fun y _ h => h.2
  | orL φ ψ => exact fun y _ h => .inl h
  | orR φ ψ => exact fun y _ h => .inr h
  | orE φ ψ χ =>
    exact fun y _ h z hz h' t ht h'' =>
      h''.elim (h t (le_trans' _ _ _ hz ht)) (h' t ht)
  | exfalso φ => exact fun y _ h => h.elim
  | kBox φ ψ =>
    exact fun y _ h z hz h' s t hs ht =>
      h s t (le_trans' _ _ _ hz hs) ht t (le_refl' t) (h' s t hs ht)
  | kDia φ ψ =>
    intro y _ h z hz h' s hs
    obtain ⟨t, ht, h''⟩ := h' s hs
    exact ⟨t, ht, h s t (le_trans' _ _ _ hz hs) ht t (le_refl' t) h''⟩

theorem sound {Γ φ} (h : Proves (AxN ∪ AxI) Γ φ) :
    ∀ w, (∀ γ ∈ Γ, Forces w γ) → Forces w φ := by
  induction h with
  | ax h =>
    intro w _
    rcases h with h | h | h
    · exact sound_ck h w
    · rw [AxN, Set.mem_singleton_iff] at h
      subst h
      intro y _ h
      obtain ⟨z, _, hz⟩ := h y (le_refl' y)
      exact hz
    · obtain ⟨φ, ψ, rfl⟩ := h
      intro x _ h x' y hx hR z hz hφ
      obtain ⟨u, hu, huz, hs⟩ := frameI x' y z hR hz
      refine h u (le_trans' _ _ _ hx hu) ?_ u z (le_refl' u) huz
      intro s hus
      obtain ⟨t, ht, hzt⟩ := hs s hus
      exact ⟨t, ht, persist φ z t hzt hφ⟩
  | mp _ _ ih1 ih2 => intro w hw; exact ih2 w hw w (le_refl' w) (ih1 w hw)
  | nec _ ih => intro w _ y z _ _; exact ih z (by simp)
  | el h => intro w hw; exact hw _ h

/-- World `0` does not force the separating formula. -/
theorem not_forces : ¬ Forces 0 fF := by
  intro hF
  -- `B` holds exactly at `1, 2, 3` among the worlds above `0`
  have b0 : ¬ Forces 0 fB := by
    intro h
    rcases h 0 4 (by decide) (by decide) with h | h
    · exact absurd h (by decide : ¬ ((4 : Fin 7) = 5))
    · exact h 5 (by decide) (rfl : (5 : Fin 7) = 5)
  have hn : Forces 6 (neg (var 0)) := by
    intro y hy h
    have h' : y = 5 := h
    subst h'
    exact absurd hy (by decide)
  have hnn : Forces 5 (neg (neg (var 0))) := by
    intro y hy h
    have h5 : ∀ y : Fin 7, le 5 y → y = 5 := by decide
    exact h y (le_refl' y) (h5 y hy)
  have hb : ∀ w : Fin 7, le 1 w → Forces w fB := by
    intro w hw y z hy hz
    have h56 : ∀ w y z : Fin 7, le 1 w → le w y → R y z → z = 5 ∨ z = 6 := by decide
    rcases h56 w y z hw hy hz with rfl | rfl
    · exact .inl rfl
    · exact .inr hn
  -- `E` fails at `1`
  have e1 : ¬ Forces 1 fE := by
    rintro (h | h)
    · refine h 2 (by decide) fun y z hy hz => ?_
      have h6 : ∀ y z : Fin 7, le 2 y → R y z → z = 6 := by decide
      rw [h6 y z hy hz]
      exact hn
    · refine h 3 (by decide) fun y z hy hz => ?_
      have h5 : ∀ y z : Fin 7, le 3 y → R y z → z = 5 := by decide
      rw [h5 y z hy hz]
      exact hnn
  apply b0
  refine hF 0 (le_refl' 0) fun w hw hG => ?_
  have hc : ∀ w : Fin 7, le 0 w → le w 1 ∨ le 1 w := by decide
  rcases hc w hw with h | h
  · exact (e1 (hG 1 h (hb 1 (le_refl' 1)))).elim
  · exact hb w h

theorem fF_diamondFree : fF.DiamondFree := by
  simp [fF, fB, fE, neg, DiamondFree]

/-- The two diamond-free fragments differ. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 : fF ∈ diamondFreeFragment (AxN ∪ AxI ∪ AxC) := ⟨fF_diamondFree, ik_proves⟩
  rw [← h] at h1
  exact not_forces (sound h1.2 0 (by simp))

end Swarm
