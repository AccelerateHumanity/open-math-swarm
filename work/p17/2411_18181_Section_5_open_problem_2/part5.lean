
/-! ### Classification of the substitution-invariant equivalence relations on words -/

@[simp] lemma nd_nil : Nd [] := List.nodup_nil
@[simp] lemma nd_cons (a : ℕ × Bool) (u : W) : Nd (a :: u) ↔ a.1 ∉ ks u ∧ Nd u := List.nodup_cons

lemma ori_nil (b : Bool) : ori b [] = [] := by cases b <;> simp [ori, rv]
lemma ori_ori (b : Bool) (w : W) : ori b (ori b w) = w := by cases b <;> simp [ori, rv_rv]
lemma ori_not (b : Bool) (w : W) : ori (!b) (ori b w) = rv w := by
  cases b <;> simp [ori]
lemma nd_ori {b : Bool} {w : W} : Nd (ori b w) ↔ Nd w := (ks_ori_perm b w).nodup_iff

lemma sb_zero {σ : ℕ → W} {u : W} (h : ∀ c ∈ u, σ c.1 = []) : sb σ u = [] := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [sb_cons, h a (by simp), ori_nil, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rfl

lemma ne_of_nd {a : ℕ × Bool} {u : W} (h : Nd (a :: u)) : ∀ c ∈ u, c.1 ≠ a.1 := by
  intro c hc he
  exact (List.nodup_cons.1 h).1 (he ▸ List.mem_map_of_mem hc)

lemma sb_one {σ : ℕ → W} {u : W} {b : ℕ × Bool} (hu : Nd u) (hb : b ∈ u)
    (h : ∀ c ∈ u, c.1 ≠ b.1 → σ c.1 = []) : sb σ u = ori b.2 (σ b.1) := by
  induction u with
  | nil => simp at hb
  | cons a u ih =>
    rw [sb_cons]
    rcases List.mem_cons.1 hb with rfl | hb'
    · rw [sb_zero fun c hc => h c (List.mem_cons_of_mem _ hc) (ne_of_nd hu c hc)]
      simp
    · rw [h a (by simp) (ne_of_nd hu b hb').symm, ori_nil,
        ih (List.nodup_cons.1 hu).2 hb' fun c hc => h c (List.mem_cons_of_mem _ hc)]
      rfl

lemma sb_pair {σ : ℕ → W} {u : W} {a b : ℕ × Bool} (hu : Nd u) (hab : [a, b].Sublist u)
    (h : ∀ c ∈ u, c.1 ≠ a.1 → c.1 ≠ b.1 → σ c.1 = []) :
    sb σ u = ori a.2 (σ a.1) ++ ori b.2 (σ b.1) := by
  induction u with
  | nil => simp at hab
  | cons d u ih =>
    rw [sb_cons]
    have hu2 : Nd u := (List.nodup_cons.1 hu).2
    rcases List.sublist_cons_iff.1 hab with h1 | ⟨r, h1, h2⟩
    · have ha : a ∈ u := h1.subset (by simp)
      have hb : b ∈ u := h1.subset (by simp)
      rw [h d (by simp) (ne_of_nd hu a ha).symm (ne_of_nd hu b hb).symm, ori_nil,
        ih hu2 h1 fun c hc => h c (List.mem_cons_of_mem _ hc)]
      rfl
    · simp only [List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have hb : b ∈ u := List.singleton_sublist.1 h2
      rw [sb_one hu2 hb fun c hc hcb => h c (List.mem_cons_of_mem _ hc) (ne_of_nd hu c hc) hcb]

/-- Substitution for the letters 0, 1, 2. -/
def s3 (x y z : W) : ℕ → W := fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else []

lemma nd_append {x y : W} : Nd (x ++ y) ↔ Nd x ∧ Nd y ∧ ∀ a ∈ ks x, a ∉ ks y := by
  unfold Nd
  rw [ks_append, List.nodup_append]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h a ha hb => h a ha a hb rfl, fun h a ha b hb hab => h a ha (hab ▸ hb)⟩

lemma dis3 {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y z : W}
    (h : Nd (x ++ y ++ z)) :
    Dis (fun l => if l = i then x else if l = j then y else if l = k then z else []) := by
  rw [nd_append, nd_append] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  simp only [ks_append, List.mem_append] at h5
  constructor
  · intro l
    dsimp only
    split_ifs
    · exact h1
    · exact h2
    · exact h4
    · exact List.nodup_nil
  · intro a b c
    dsimp only
    have g1 := h3 c
    have g2 := h5 c
    split_ifs <;> intro p q <;> first | (subst_vars; rfl) | (simp at p; done) | (simp at q; done) | tauto

abbrev Ng (E : W → W → Prop) : Prop := E [(0, true)] [(0, false)]
abbrev Rt (E : W → W → Prop) : Prop := E [(0, true), (1, true)] [(1, true), (0, true)]
abbrev Pm (E : W → W → Prop) : Prop :=
  E [(0, true), (1, true), (2, true)] [(0, true), (2, true), (1, true)]
abbrev Mx (E : W → W → Prop) : Prop := E [(0, true), (1, true)] [(0, true), (1, false)]

section classification
variable {E : W → W → Prop} (G : Good E)
include G

lemma ng_all (h : Ng E) {w : W} (hw : Nd w) : E w (rv w) := by
  have := G.subst (dis3 (i := 0) (j := 1) (k := 2) (by simp) (by simp) (by simp)
    (x := w) (y := []) (z := []) (by simpa using hw)) h
  simpa [sb, ori] using this

lemma rt_all (h : Rt E) {x y : W} (hw : Nd (x ++ y)) : E (x ++ y) (y ++ x) := by
  have := G.subst (dis3 (i := 0) (j := 1) (k := 2) (by simp) (by simp) (by simp)
    (x := x) (y := y) (z := []) (by simpa using hw)) h
  simpa [sb, ori] using this

lemma pm_all (h : Pm E) {x y z : W} (hw : Nd (x ++ y ++ z)) :
    E (x ++ y ++ z) (x ++ z ++ y) := by
  have := G.subst (dis3 (i := 0) (j := 1) (k := 2) (by simp) (by simp) (by simp) hw) h
  simpa [sb, ori] using this

lemma mx_all (h : Mx E) {x y : W} (hw : Nd (x ++ y)) : E (x ++ y) (x ++ rv y) := by
  have := G.subst (dis3 (i := 0) (j := 1) (k := 2) (by simp) (by simp) (by simp)
    (x := x) (y := y) (z := []) (by simpa using hw)) h
  simpa [sb, ori] using this

lemma nd2 {u v : W} (h : E u v) : Nd v := (G.perm h).nodup_iff.1 (G.nd h)

lemma get_ng {u v : W} (h : E u v) {i : ℕ} {e e' : Bool} (h1 : (i, e) ∈ u) (h2 : (i, e') ∈ v)
    (he : e ≠ e') : Ng E := by
  have hd := dis3 (i := i) (j := i + 1) (k := i + 2) (by simp) (by simp) (by simp)
    (x := [(0, true)]) (y := []) (z := []) (by simp)
  have := G.subst hd h
  rw [sb_one (G.nd h) h1 (by intro c _ hc; simp [hc]),
    sb_one (nd2 G h) h2 (by intro c _ hc; simp [hc])] at this
  cases e <;> cases e' <;> simp [ori, rv] at this he
  · exact G.symm this
  · exact this

lemma get_rt {u v : W} (h : E u v) {a b : ℕ × Bool} (h1 : [a, b].Sublist u)
    (h2 : [b, a].Sublist v) : Rt E := by
  have hab : a.1 ≠ b.1 := by
    have := (h1.map Prod.fst).nodup (G.nd h)
    simpa using this
  have hd := dis3 (i := a.1) (j := b.1) (k := a.1 + b.1 + 1) hab (by omega) (by omega)
    (x := ori a.2 [(0, true)]) (y := ori b.2 [(1, true)]) (z := [])
    (by cases a.2 <;> cases b.2 <;> simp [ori, rv])
  have := G.subst hd h
  rw [sb_pair (G.nd h) h1 (by intro c _ hc hc'; simp [hc, hc']),
    sb_pair (nd2 G h) h2 (by intro c _ hc hc'; simp [hc, hc'])] at this
  simpa [hab.symm, ori_ori] using this

lemma get_pm {u v : W} {a b c : ℕ × Bool} (h : E (a :: u) (a :: v)) (h1 : [b, c].Sublist u)
    (h2 : [c, b].Sublist v) : Pm E := by
  have hu := List.nodup_cons.1 (G.nd h)
  have hv := List.nodup_cons.1 (nd2 G h)
  have hbc : b.1 ≠ c.1 := by
    have := (h1.map Prod.fst).nodup hu.2
    simpa using this
  have hb := ne_of_nd (G.nd h) b (h1.subset (by simp))
  have hc := ne_of_nd (G.nd h) c (h1.subset (by simp))
  have hd := dis3 (i := a.1) (j := b.1) (k := c.1) hb.symm hc.symm hbc
    (x := ori a.2 [(0, true)]) (y := ori b.2 [(1, true)]) (z := ori c.2 [(2, true)])
    (by cases a.2 <;> cases b.2 <;> cases c.2 <;> simp [ori, rv])
  have := G.subst hd h
  rw [sb_cons, sb_cons,
    sb_pair hu.2 h1 (by
      intro d hd' hc hc'; simp [hc, hc', ne_of_nd (G.nd h) d hd']),
    sb_pair hv.2 h2 (by
      intro d hd' hc hc'; simp [hc, hc', ne_of_nd (nd2 G h) d hd'])] at this
  simpa [hb, hc, hbc.symm, ori_ori] using this

/-- If one letter keeps its sign and another one does not, suffixes can be reversed. -/
lemma get_mx {u v : W} (h : E u v) {i j : ℕ} {e f : Bool} (h1 : (i, e) ∈ u) (h2 : (i, e) ∈ v)
    (h3 : (j, f) ∈ u) (h4 : (j, !f) ∈ v) : Mx E := by
  have hij : i ≠ j := by
    rintro rfl
    have a := (G.nd h).sign h1 h3
    have b := (nd2 G h).sign h2 h4
    subst a
    cases e <;> simp at b
  have hNg : Ng E := get_ng G h h3 h4 (by cases f <;> simp)
  have key : ∀ x y : W, Nd (x ++ y) → ∃ u' v', E u' v' ∧
      u' = sb (fun l => if l = i then ori e x else if l = j then ori f y
        else if l = i + j + 1 then [] else []) u ∧
      v' = sb (fun l => if l = i then ori e x else if l = j then ori f y
        else if l = i + j + 1 then [] else []) v := by
    intro x y hxy
    refine ⟨_, _, G.subst (dis3 hij (by omega) (by omega) ?_) h, rfl, rfl⟩
    simp only [List.append_nil]
    rw [nd_append] at hxy ⊢
    exact ⟨nd_ori.2 hxy.1, nd_ori.2 hxy.2.1, fun a ha hb => hxy.2.2 a (mem_ks_ori.1 ha)
      (mem_ks_ori.1 hb)⟩
  have hRv : ∀ {w : W}, Nd w → E w (rv w) := fun hw => ng_all G hNg hw
  have ndc : ∀ {x y : W}, Nd (x ++ y) → Nd (y ++ x) := fun {x y} hxy => by
    unfold Nd at *
    rw [ks_append] at *
    exact (List.perm_append_comm).nodup_iff.1 hxy
  have ndr : ∀ {x y : W}, Nd (x ++ y) → Nd (x ++ rv y) := fun {x y} hxy => by
    rw [nd_append] at *
    refine ⟨hxy.1, ?_, ?_⟩
    · unfold Nd; rw [ks_rv, List.nodup_reverse]; exact hxy.2.1
    · intro a ha; rw [ks_rv, List.mem_reverse]; exact hxy.2.2 a ha
  -- prefix reversals give suffix reversals
  have ps : (∀ x y : W, Nd (x ++ y) → E (x ++ y) (rv x ++ y)) →
      ∀ x y : W, Nd (x ++ y) → E (x ++ y) (x ++ rv y) := by
    intro H x y hxy
    have a1 := hRv hxy
    rw [rv_append] at a1
    have a2 := H (rv y) (rv x) (nd2 G a1)
    rw [rv_rv] at a2
    have a3 := hRv (nd2 G a2)
    rw [rv_append, rv_rv] at a3
    exact G.trans a1 (G.trans a2 a3)
  have SF : ∀ x y : W, Nd (x ++ y) → E (x ++ y) (x ++ rv y) := by
    have simpu : ∀ x y, [(i, e), (j, f)].Sublist u →
      sb (fun l => if l = i then ori e x else if l = j then ori f y
        else if l = i + j + 1 then [] else []) u = x ++ y := by
      intro x y h5
      rw [sb_pair (G.nd h) h5 (by intro c _ hc hc'; simp [hc, hc'])]
      simp [hij.symm, ori_ori]
    have simpu' : ∀ x y, [(j, f), (i, e)].Sublist u →
      sb (fun l => if l = i then ori e x else if l = j then ori f y
        else if l = i + j + 1 then [] else []) u = y ++ x := by
      intro x y h5
      rw [sb_pair (G.nd h) h5 (by intro c _ hc hc'; simp [hc, hc'])]
      simp [hij.symm, ori_ori]
    have simpv : ∀ x y, [(i, e), (j, !f)].Sublist v →
      sb (fun l => if l = i then ori e x else if l = j then ori f y
        else if l = i + j + 1 then [] else []) v = x ++ rv y := by
      intro x y h5
      rw [sb_pair (nd2 G h) h5 (by intro c _ hc hc'; simp [hc, hc'])]
      simp [hij.symm, ori_ori, ori_not]
    have simpv' : ∀ x y, [(j, !f), (i, e)].Sublist v →
      sb (fun l => if l = i then ori e x else if l = j then ori f y
        else if l = i + j + 1 then [] else []) v = rv y ++ x := by
      intro x y h5
      rw [sb_pair (nd2 G h) h5 (by intro c _ hc hc'; simp [hc, hc'])]
      simp [hij.symm, ori_ori, ori_not]
    rcases pair_sublist h1 h3 (by simp [hij]) with h5 | h5 <;>
      rcases pair_sublist h2 h4 (by simp [hij]) with h6 | h6
    · intro x y hxy
      obtain ⟨u', v', k1, k2, k3⟩ := key x y hxy
      rw [k2, k3, simpu _ _ h5, simpv _ _ h6] at k1
      exact k1
    · refine ps fun x y hxy => ?_
      obtain ⟨u', v', k1, k2, k3⟩ := key x y hxy
      rw [k2, k3, simpu _ _ h5, simpv' _ _ h6] at k1
      have := hRv (nd2 G k1)
      rw [rv_append, rv_rv] at this
      exact G.trans k1 this
    · intro x y hxy
      obtain ⟨u', v', k1, k2, k3⟩ := key y x (ndc hxy)
      rw [k2, k3, simpu' _ _ h5, simpv _ _ h6] at k1
      have := hRv (nd2 G k1)
      rw [rv_append, rv_rv] at this
      exact G.trans k1 this
    · refine ps fun x y hxy => ?_
      obtain ⟨u', v', k1, k2, k3⟩ := key y x (ndc hxy)
      rw [k2, k3, simpu' _ _ h5, simpv' _ _ h6] at k1
      exact k1
  have := SF [(0, true)] [(1, true)] (by simp)
  simpa [rv] using this

/-- With `Mx`, a middle block can be reversed. -/
lemma mx_mid (h : Mx E) {x y z : W} (hw : Nd (x ++ y ++ z)) : E (x ++ y ++ z) (x ++ rv y ++ z) := by
  have a1 := mx_all G h (x := x) (y := y ++ z) (by simpa using hw)
  rw [rv_append, ← List.append_assoc, ← List.append_assoc] at a1
  have a2 := mx_all G h (nd2 G a1)
  rw [rv_rv] at a2
  have a3 := mx_all G h (x := x) (y := rv z ++ y) (by simpa using nd2 G a2)
  rw [rv_append, rv_rv, ← List.append_assoc, ← List.append_assoc] at a3
  exact G.trans a1 (G.trans a2 a3)

lemma mx_ng (h : Mx E) : Ng E := by
  have := mx_all G h (x := []) (y := [(0, true)]) (by simp)
  simpa [rv] using this

lemma mx_pm (h : Mx E) : Pm E := by
  have a1 := mx_all G h (x := [(0, true)]) (y := [(1, true), (2, true)]) (by simp)
  have a2 := mx_mid G h (x := [(0, true)]) (y := [(2, false)]) (z := [(1, false)]) (by simp)
  have a3 := mx_all G h (x := [(0, true), (2, true)]) (y := [(1, false)]) (by simp)
  simp [rv] at a1 a2 a3
  exact G.trans a1 (G.trans a2 a3)

lemma pm_rt (h : Pm E) : Rt E := by
  have := pm_all G h (x := []) (y := [(0, true)]) (z := [(1, true)]) (by simp)
  simpa using this

lemma pm_perm (h : Pm E) {u v : W} (huv : u.Perm v) :
    ∀ x : W, Nd (x ++ u) → E (x ++ u) (x ++ v) := by
  induction huv with
  | nil => intro x hx; exact G.refl hx
  | cons a _ ih =>
    intro x hx
    have := ih (x ++ [a]) (by simpa using hx)
    simpa using this
  | swap a b l =>
    intro x hx
    have r := pm_rt G h
    have a1 := rt_all G r (x := x ++ [b, a]) (y := l) (by simpa using hx)
    have a2 := pm_all G h (x := l ++ x) (y := [b]) (z := [a]) (by simpa using nd2 G a1)
    have a3 := rt_all G r (x := l) (y := x ++ [a, b]) (by simpa using nd2 G a2)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 a2 a3
    exact G.trans a1 (G.trans a2 a3)
  | trans _ _ ih1 ih2 =>
    intro x hx
    have a1 := ih1 x hx
    exact G.trans a1 (ih2 x (nd2 G a1))

lemma mx_pos (h : Mx E) (u : W) : ∀ x : W, Nd (x ++ u) →
    E (x ++ u) (x ++ (ks u).map fun i => (i, true)) := by
  induction u with
  | nil => intro x hx; exact G.refl hx
  | cons a u ih =>
    intro x hx
    obtain ⟨i, e⟩ := a
    have a1 : E (x ++ (i, e) :: u) (x ++ (i, true) :: u) := by
      cases e
      · have := mx_mid G h (x := x) (y := [(i, false)]) (z := u) (by simpa using hx)
        simpa [rv] using this
      · exact G.refl hx
    have a2 := ih (x ++ [(i, true)]) (by simpa using nd2 G a1)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at a2
    exact G.trans a1 (by simpa using a2)

lemma mx_total (h : Mx E) {u v : W} (hu : Nd u) (huv : (ks u).Perm (ks v)) : E u v := by
  have a1 := mx_pos G h u [] (by simpa using hu)
  have a2 := mx_pos G h v [] (by simpa using huv.nodup_iff.1 hu)
  simp only [List.nil_append] at a1 a2
  have a3 := pm_perm G (mx_pm G h) (huv.map fun i => (i, true)) [] (by simpa using nd2 G a1)
  simp only [List.nil_append] at a3
  exact G.trans a1 (G.trans a3 (G.symm a2))

omit G in
lemma perm_of_subset {u v : W} (hu : Nd u) (huv : (ks u).Perm (ks v)) (h : ∀ a ∈ u, a ∈ v) :
    u.Perm v := by
  have h1 : u.Nodup := List.Nodup.of_map _ hu
  refine (h1.subperm h).perm_of_length_le ?_
  have := huv.length_eq
  simp only [ks, List.length_map] at this
  omega

lemma no_ng (h : ¬ Ng E) {u v : W} (huv : E u v) : u.Perm v := by
  refine perm_of_subset (G.nd huv) (G.perm huv) ?_
  rintro ⟨i, e⟩ ha
  obtain ⟨e', he'⟩ := mem_ks.1 ((G.perm huv).mem_iff.1 (mem_ks.2 ⟨e, ha⟩))
  by_cases hee : e = e'
  · subst hee; exact he'
  · exact absurd (get_ng G huv ha he' hee) h

lemma no_mx (h : ¬ Mx E) {u v : W} (huv : E u v) : u.Perm v ∨ u.Perm (rv v) := by
  have hs : ∀ i e, (i, e) ∈ u → (i, e) ∈ v ∨ (i, !e) ∈ v := by
    intro i e ha
    obtain ⟨e', he'⟩ := mem_ks.1 ((G.perm huv).mem_iff.1 (mem_ks.2 ⟨e, ha⟩))
    cases e <;> cases e' <;> simp [he']
  by_cases hc : ∃ i e, (i, e) ∈ u ∧ (i, e) ∈ v
  · obtain ⟨i, e, h1, h2⟩ := hc
    left
    refine perm_of_subset (G.nd huv) (G.perm huv) ?_
    rintro ⟨j, f⟩ hj
    rcases hs j f hj with h3 | h3
    · exact h3
    · exact absurd (get_mx G huv h1 h2 hj h3) h
  · right
    push Not at hc
    refine perm_of_subset (G.nd huv) ?_ ?_
    · rw [ks_rv]; exact (G.perm huv).trans (List.reverse_perm _).symm
    · rintro ⟨j, f⟩ hj
      have := (hs j f hj).resolve_left (hc j f hj)
      simp only [rv, List.mem_reverse, List.mem_map]
      exact ⟨_, this, by simp⟩

omit G in
/-- Two different arrangements reverse the order of two letters. -/
lemma exists_rev {u v : W} (hu : Nd u) (h : u.Perm v) (hne : u ≠ v) :
    ∃ a b, [a, b].Sublist u ∧ [b, a].Sublist v := by
  by_contra hc
  push Not at hc
  refine hne ?_
  have hv : v.Nodup := h.nodup_iff.1 (List.Nodup.of_map _ hu)
  have h1 : u.Pairwise (fun a b => [a, b].Sublist v) := by
    rw [List.pairwise_iff_forall_sublist]
    intro a b hab
    have hne' : a ≠ b := by
      have := hab.nodup (List.Nodup.of_map _ hu)
      simpa using this
    have ha : a ∈ v := h.mem_iff.1 (hab.subset (by simp))
    have hb : b ∈ v := h.mem_iff.1 (hab.subset (by simp))
    exact (pair_sublist ha hb hne').resolve_right (hc a b hab)
  have h2 : v.Pairwise (fun a b => [a, b].Sublist v) := by
    rw [List.pairwise_iff_forall_sublist]
    exact fun h => h
  refine List.Perm.eq_of_pairwise ?_ h1 h2 h
  intro a b _ _ hab hba
  by_contra hne'
  have p1 : v.Pairwise (fun x y => ¬ (x = b ∧ y = a)) := by
    have h3 := List.pairwise_iff_getElem.1 hv
    rw [List.pairwise_iff_getElem]
    rintro i j hi hj hij ⟨rfl, rfl⟩
    obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hab
    have g0 := hg ⟨0, by simp⟩
    have g1 := hg ⟨1, by simp⟩
    have glt : g ⟨0, by simp⟩ < g ⟨1, by simp⟩ := g.lt_iff_lt.2 (by simp)
    simp at g0 g1
    have e0 := (hv.getElem_inj_iff).1 g0
    have e1 := (hv.getElem_inj_iff).1 g1
    have : (g 0).val < (g 1).val := glt
    omega
  exact (List.pairwise_iff_forall_sublist.1 p1 hba) ⟨rfl, rfl⟩

lemma no_rt (h : ¬ Rt E) {u v : W} (huv : E u v) (hp : u.Perm v) : u = v := by
  by_contra hne
  obtain ⟨a, b, h1, h2⟩ := exists_rev (G.nd huv) hp hne
  exact h (get_rt G huv h1 h2)

lemma no_pm (h : ¬ Pm E) {u v : W} (huv : E u v) (hp : u.Perm v) : u.IsRotated v := by
  by_cases hr : Rt E
  · cases u with
    | nil => rw [List.nil_perm.1 hp]
    | cons a u =>
      obtain ⟨v1, v2, rfl⟩ := List.append_of_mem (hp.mem_iff.1 (List.mem_cons_self))
      have a1 := G.trans huv (rt_all G hr (nd2 G huv))
      have hp' : u.Perm (v2 ++ v1) := by
        have := hp.trans (List.perm_append_comm (l₁ := v1) (l₂ := a :: v2))
        simpa using this
      have : u = v2 ++ v1 := by
        by_contra hne
        obtain ⟨b, c, h1, h2⟩ := exists_rev (List.nodup_cons.1 (G.nd huv)).2 hp' hne
        exact h (get_pm G (by simpa using a1) h1 h2)
      rw [this]
      exact List.isRotated_append (l := a :: v2) (l' := v1)
  · rw [no_rt G hr huv hp]

lemma rt_rot (h : Rt E) {u v : W} (hu : Nd u) (huv : u.IsRotated v) : E u v := by
  obtain ⟨n, rfl⟩ := huv
  rw [List.rotate_eq_drop_append_take_mod]
  have := rt_all G h (x := u.take (n % u.length)) (y := u.drop (n % u.length)) (by simpa using hu)
  simpa using this
end classification
