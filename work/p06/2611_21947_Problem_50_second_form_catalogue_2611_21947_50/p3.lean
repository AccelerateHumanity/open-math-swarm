
/-- cross product -/
def cr (p q : V) : V := ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

/-- triple product -/
def tp (a b c : V) : ℝ := ip a (cr b c)

lemma tp_eq (a b c : V) : tp a b c = a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2)
    + a 2 * (b 0 * c 1 - b 1 * c 0) := by simp [tp, ip, cr]

/-- vectors orthogonal to three independent vectors vanish -/
lemma eq_zero_of_ip {a b c x : V} (h : tp a b c ≠ 0) (h1 : ip x a = 0) (h2 : ip x b = 0) (h3 : ip x c = 0) :
    x = 0 := by
  rw [tp_eq] at h
  simp only [ip] at h1 h2 h3
  have e0 : x 0 = 0 := by
    apply mul_left_cancel₀ h
    linear_combination (b 1 * c 2 - b 2 * c 1) * h1 + (c 1 * a 2 - c 2 * a 1) * h2 + (a 1 * b 2 - a 2 * b 1) * h3
  have e1 : x 1 = 0 := by
    apply mul_left_cancel₀ h
    linear_combination (b 2 * c 0 - b 0 * c 2) * h1 + (c 2 * a 0 - c 0 * a 2) * h2 + (a 2 * b 0 - a 0 * b 2) * h3
  have e2 : x 2 = 0 := by
    apply mul_left_cancel₀ h
    linear_combination (b 0 * c 1 - b 1 * c 0) * h1 + (c 0 * a 1 - c 1 * a 0) * h2 + (a 0 * b 1 - a 1 * b 0) * h3
  ext i; fin_cases i <;> simp [e0, e1, e2]

lemma eq_of_ip {a b c x y : V} (h : tp a b c ≠ 0) (h1 : ip x a = ip y a) (h2 : ip x b = ip y b)
    (h3 : ip x c = ip y c) : x = y := by
  apply sub_eq_zero.1
  apply eq_zero_of_ip h <;> rw [sub_eq_add_neg, add_ip, neg_ip] <;> linarith

lemma Frame.exists_ne {ι : Type} [Fintype ι] {w : ι → ℝ} {u : ι → V} {c : ℝ} (h : Frame w u c) (hc : 0 < c)
    {x : V} (hx : x ≠ 0) : ∃ i, ip (u i) x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have := h.2 x x
  simp only [hcon] at this
  simp only [mul_zero, Finset.sum_const_zero] at this
  have h2 : ip x x = 0 := by
    rcases mul_eq_zero.1 this.symm with h | h
    · linarith
    · exact h
  exact hx (ip_self_eq_zero h2)

lemma Frame.triple {ι : Type} [Fintype ι] {w : ι → ℝ} {u : ι → V} {c : ℝ} (h : Frame w u c) (hc : 0 < c) :
    ∃ i j k, tp (u i) (u j) (u k) ≠ 0 := by
  have e1 : (![1, 0, 0] : V) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  obtain ⟨i, hi⟩ := h.exists_ne hc e1
  have hi0 : u i 0 ≠ 0 := by simpa [ip] using hi
  -- a nonzero vector orthogonal to u i
  have e2 : (![-(u i 1), u i 0, 0] : V) ≠ 0 := fun h => by have := congrFun h 1; simp at this; exact hi0 this
  obtain ⟨j, hj⟩ := h.exists_ne hc e2
  have hj' : u i 0 * u j 1 - u i 1 * u j 0 ≠ 0 := by
    intro h0; apply hj; simp [ip]; linarith
  have e3 : cr (u i) (u j) ≠ 0 := fun h => by have := congrFun h 2; simp [cr] at this; exact hj' this
  obtain ⟨k, hk⟩ := h.exists_ne hc e3
  exact ⟨k, i, j, hk⟩

/-- if a sign class is missing, two sums are orthogonal -/
lemma Frame.orth {ι : Type} [Fintype ι] {w : ι → ℝ} {u : ι → V} {c : ℝ} (h : Frame w u c) (hc : 0 < c)
    {a b d : V} (ha : ∀ i, (ip (u i) a) ^ 2 = 1) (hb : ∀ i, (ip (u i) b) ^ 2 = 1) (hd : ∀ i, (ip (u i) d) ^ 2 = 1)
    (hm : ∀ i, ¬ (ip (u i) a = ip (u i) b ∧ ip (u i) a = ip (u i) d)) : ip (a + b) (a + d) = 0 := by
  have h1 := h.2 (a + b) (a + d)
  have : ∀ i, w i * (ip (u i) (a + b) * ip (u i) (a + d)) = 0 := by
    intro i
    rw [ip_add, ip_add]
    have hm := hm i
    rcases sq_eq_one_iff_eq_one_or_eq_neg_one.1 (ha i) with x | x <;> rcases sq_eq_one_iff_eq_one_or_eq_neg_one.1 (hb i) with y | y <;>
      rcases sq_eq_one_iff_eq_one_or_eq_neg_one.1 (hd i) with z | z <;> simp [x, y, z] at hm ⊢ <;> norm_num at hm
  rw [Finset.sum_eq_zero (fun i _ => this i)] at h1
  rcases mul_eq_zero.1 h1.symm with h | h
  · linarith
  · exact h

lemma oct_sub {S : Set V} (hc : Convex ℝ S) (hs : ∀ x ∈ S, -x ∈ S) (h0 : (![1,0,0] : V) ∈ S)
    (h1 : (![0,1,0] : V) ∈ S) (h2 : (![0,0,1] : V) ∈ S) : Oct ⊆ S := by
  have key : ∀ e ∈ S, ∀ r : ℝ, ∃ s ∈ S, r • e = |r| • s := by
    intro e he r
    rcases le_total 0 r with h | h
    · exact ⟨e, he, by rw [abs_of_nonneg h]⟩
    · exact ⟨-e, hs e he, by rw [abs_of_nonpos h]; simp⟩
  intro x hx
  obtain ⟨a, ha, ea⟩ := key _ h0 (x 0)
  obtain ⟨b, hb, eb⟩ := key _ h1 (x 1)
  obtain ⟨c, hc', ec⟩ := key _ h2 (x 2)
  have z : (0 : V) ∈ S := by
    have := hc ha (hs a ha) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa using this
  have hx' : x = x 0 • (![1,0,0] : V) + x 1 • (![0,1,0] : V) + x 2 • (![0,0,1] : V) := by
    ext i; fin_cases i <;> simp
  rw [hx', ea, eb, ec]
  simp only [Oct, mem_ofPred_eq, n1] at hx
  have : ∑ i : Fin 4, (![|x 0|, |x 1|, |x 2|, 1 - (|x 0| + |x 1| + |x 2|)] i) • ((![a, b, c, 0] : Fin 4 → V) i) ∈ S := by
    apply hc.sum_mem
    · intro i _; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · intro i _; fin_cases i <;> simp [ha, hb, hc', z]
  simpa [Fin.sum_univ_four] using this

lemma cub_sub {S : Set V} (hc : Convex ℝ S)
    (h : ∀ r s t : ℝ, r ^ 2 = 1 → s ^ 2 = 1 → t ^ 2 = 1 → (![r, s, t] : V) ∈ S) : Cub ⊆ S := by
  have one : (1:ℝ)^2 = 1 := by norm_num
  have mone : (-1:ℝ)^2 = 1 := by norm_num
  have A : ∀ r : ℝ, |r| ≤ 1 → ∀ s t : ℝ, s ^ 2 = 1 → t ^ 2 = 1 → (![r, s, t] : V) ∈ S := by
    intro r hr s t hs ht
    rw [abs_le] at hr
    have := hc (h 1 s t one hs ht) (h (-1) s t mone hs ht) (by linarith : 0 ≤ (1 + r)/2) (by linarith : 0 ≤ (1 - r)/2) (by ring)
    convert this using 1
    ext i; fin_cases i <;> simp <;> ring
  have B : ∀ r s : ℝ, |r| ≤ 1 → |s| ≤ 1 → ∀ t : ℝ, t ^ 2 = 1 → (![r, s, t] : V) ∈ S := by
    intro r s hr hs t ht
    rw [abs_le] at hs
    have := hc (A r hr 1 t one ht) (A r hr (-1) t mone ht) (by linarith : 0 ≤ (1 + s)/2) (by linarith : 0 ≤ (1 - s)/2) (by ring)
    convert this using 1
    ext i; fin_cases i <;> simp <;> ring
  intro x hx
  have ht := hx 2
  rw [abs_le] at ht
  have := hc (B (x 0) (x 1) (hx 0) (hx 1) 1 one) (B (x 0) (x 1) (hx 0) (hx 1) (-1) mone) (by linarith : 0 ≤ (1 + x 2)/2) (by linarith : 0 ≤ (1 - x 2)/2) (by ring)
  convert this using 1
  ext i; fin_cases i <;> simp <;> ring

/-- the linear map with given rows -/
def rows (p q r : V) : V →ₗ[ℝ] V where
  toFun x := ![ip p x, ip q x, ip r x]
  map_add' x y := by ext i; fin_cases i <;> simp [ip_add]
  map_smul' a x := by ext i; fin_cases i <;> simp [ip_smul]

lemma oct_mem0 : (![1,0,0] : V) ∈ Oct ∧ (![0,1,0] : V) ∈ Oct ∧ (![0,0,1] : V) ∈ Oct := by
  simp [Oct, n1]

lemma Oct_sub_Cub : Oct ⊆ Cub := by
  intro x hx i
  simp only [Oct, mem_ofPred_eq, n1] at hx
  have h0 := abs_nonneg (x 0)
  have h1 := abs_nonneg (x 1)
  have h2 := abs_nonneg (x 2)
  fin_cases i <;> simp <;> linarith

lemma adm_of_linear {K D : Set V} (hOD : Oct ⊆ D) (T : V →ₗ[ℝ] V) {l : ℝ} (h1 : ∀ x ∈ D, ∃ y ∈ K, T y = x)
    (h2 : ∀ y ∈ K, ∃ x ∈ D, T y = l • x) : Adm K D l := by
  have hs : Function.Surjective T := by
    intro x
    obtain ⟨a, -, ha⟩ := h1 _ (hOD oct_mem0.1)
    obtain ⟨b, -, hb⟩ := h1 _ (hOD oct_mem0.2.1)
    obtain ⟨c, -, hc⟩ := h1 _ (hOD oct_mem0.2.2)
    refine ⟨x 0 • a + x 1 • b + x 2 • c, ?_⟩
    simp only [map_add, map_smul, ha, hb, hc]
    ext i; fin_cases i <;> simp
  have hb : Function.Bijective T := ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩
  exact ⟨LinearEquiv.ofBijective T hb, h1, h2⟩

/-- the equality theorem (Grundbacher-Kobos) in the form needed -/
lemma equality {K : Set V} (hK : Body K) {ι κ : Type} [Fintype ι] [Fintype κ] {w : ι → ℝ} {u : ι → V}
    {v : κ → ℝ} {z : κ → V} (hw : Frame w u (1/3)) (hv : Frame v z 1) (hu : ∀ i, ip (u i) (u i) = 1)
    (hus : ∀ i, ∀ x ∈ K, |ip (u i) x| ≤ 1) (hz : ∀ j, z j ∈ K) (huz : ∀ i j, (ip (u i) (z j)) ^ 2 = 1) :
    Adm K Oct 1 ∨ Adm K Cub 1 := by
  obtain ⟨j1, j2, j3, hD⟩ := hv.triple one_pos
  by_cases hall : ∀ s1 s2 s3 : ℝ, s1 ^ 2 = 1 → s2 ^ 2 = 1 → s3 ^ 2 = 1 → ∃ p : V, ip p (z j1) = s1 ∧ ip p (z j2) = s2 ∧
      ip p (z j3) = s3 ∧ ∀ x ∈ K, |ip p x| ≤ 1
  · left
    have one : (1:ℝ)^2 = 1 := by norm_num
    have mone : (-1:ℝ)^2 = 1 := by norm_num
    obtain ⟨p, p1, p2, p3, hp⟩ := hall 1 1 1 one one one
    obtain ⟨a, a1, a2, a3, ha⟩ := hall (-1) 1 1 mone one one
    obtain ⟨b, b1, b2, b3, hb⟩ := hall 1 (-1) 1 one mone one
    obtain ⟨c, c1, c2, c3, hc⟩ := hall 1 1 (-1) one one mone
    have hsum : p + p = a + b + c := by
      apply eq_of_ip hD <;> simp only [add_ip, p1, p2, p3, a1, a2, a3, b1, b2, b3, c1, c2, c3] <;> norm_num
    have hsum' : ∀ x, ip p x + ip p x = ip a x + ip b x + ip c x := by
      intro x; rw [← add_ip, hsum, add_ip, add_ip]
    let T := rows ((1/2 : ℝ) • (p + -a)) ((1/2 : ℝ) • (p + -b)) ((1/2 : ℝ) • (p + -c))
    have hT : ∀ x, T x = ![1/2 * (ip p x - ip a x), 1/2 * (ip p x - ip b x), 1/2 * (ip p x - ip c x)] := by
      intro x; simp [T, rows, smul_ip, add_ip, neg_ip, sub_eq_add_neg]
    have hsub : Oct ⊆ T '' K := by
      apply oct_sub (hK.conv.linear_image T)
      · rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hK.symm x hx, by simp⟩
      · exact ⟨z j1, hz _, by rw [hT, p1, a1, b1, c1]; norm_num⟩
      · exact ⟨z j2, hz _, by rw [hT, p2, a2, b2, c2]; norm_num⟩
      · exact ⟨z j3, hz _, by rw [hT, p3, a3, b3, c3]; norm_num⟩
    refine adm_of_linear subset_rfl T (fun x hx => hsub hx) (fun y hy => ⟨T y, ?_, by simp⟩)
    have hp := abs_le.1 (hp y hy)
    have ha := abs_le.1 (ha y hy)
    have hb := abs_le.1 (hb y hy)
    have hc := abs_le.1 (hc y hy)
    have hs := hsum' y
    simp only [Oct, mem_ofPred_eq, n1, hT]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases abs_cases (1/2 * (ip p y - ip a y)) with h | h <;> rcases abs_cases (1/2 * (ip p y - ip b y)) with h' | h' <;>
      rcases abs_cases (1/2 * (ip p y - ip c y)) with h'' | h'' <;> linarith [h.1, h'.1, h''.1]
  · right
    push Not at hall
    obtain ⟨s1, s2, s3, hs1, hs2, hs3, hno⟩ := hall
    -- signed vectors
    obtain ⟨b1, hb1⟩ : ∃ b, b = s1 • z j1 := ⟨_, rfl⟩
    obtain ⟨b2, hb2⟩ : ∃ b, b = s2 • z j2 := ⟨_, rfl⟩
    obtain ⟨b3, hb3⟩ : ∃ b, b = s3 • z j3 := ⟨_, rfl⟩
    have q1 : ∀ i, (ip (u i) b1) ^ 2 = 1 := fun i => by rw [hb1, ip_smul, mul_pow, hs1, huz]; norm_num
    have q2 : ∀ i, (ip (u i) b2) ^ 2 = 1 := fun i => by rw [hb2, ip_smul, mul_pow, hs2, huz]; norm_num
    have q3 : ∀ i, (ip (u i) b3) ^ 2 = 1 := fun i => by rw [hb3, ip_smul, mul_pow, hs3, huz]; norm_num
    have hD' : tp b1 b2 b3 ≠ 0 := by
      have : tp b1 b2 b3 = s1 * s2 * s3 * tp (z j1) (z j2) (z j3) := by
        rw [hb1, hb2, hb3]; simp only [tp_eq, Pi.smul_apply, smul_eq_mul]; ring
      rw [this]
      have a1 : s1 ≠ 0 := fun h => by simp [h] at hs1
      have a2 : s2 ≠ 0 := fun h => by simp [h] at hs2
      have a3 : s3 ≠ 0 := fun h => by simp [h] at hs3
      positivity
    have usupp : ∀ i (r : ℝ), r ^ 2 = 1 → ∀ x ∈ K, |ip (r • u i) x| ≤ 1 := by
      intro i r hr x hx
      rw [smul_ip, abs_mul, (sq_eq_one_iff_eq_one_or_eq_neg_one.1 hr).elim (fun h => by simp [h]) (fun h => by simp [h]) , one_mul]
      exact hus i x hx
    have hm : ∀ i, ¬ (ip (u i) b1 = ip (u i) b2 ∧ ip (u i) b1 = ip (u i) b3) := by
      rintro i ⟨h12, h13⟩
      obtain ⟨r, hr⟩ : ∃ r, r = ip (u i) b1 := ⟨_, rfl⟩
      have hr1 : r ^ 2 = 1 := by rw [hr]; exact q1 i
      have e1 : r = s1 * ip (u i) (z j1) := by rw [hr, hb1, ip_smul]
      have e2 : r = s2 * ip (u i) (z j2) := by rw [hr, h12, hb2, ip_smul]
      have e3 : r = s3 * ip (u i) (z j3) := by rw [hr, h13, hb3, ip_smul]
      obtain ⟨x, hx, hx'⟩ := hno (r • u i)
        (by rw [smul_ip]; linear_combination (ip (u i) (z j1)) * e1 + s1 * huz i j1)
        (by rw [smul_ip]; linear_combination (ip (u i) (z j2)) * e2 + s2 * huz i j2)
        (by rw [smul_ip]; linear_combination (ip (u i) (z j3)) * e3 + s3 * huz i j3)
      exact absurd (usupp i r hr1 x hx) (not_le.2 hx')
    have third : (0:ℝ) < 1/3 := by norm_num
    have o1 : ip (b1 + b2) (b1 + b3) = 0 := hw.orth third q1 q2 q3 hm
    have o2 : ip (b2 + b1) (b2 + b3) = 0 := hw.orth third q2 q1 q3 fun i h => hm i ⟨h.1.symm, h.1.symm.trans h.2⟩
    have o3 : ip (b3 + b1) (b3 + b2) = 0 := hw.orth third q3 q1 q2 fun i h => hm i ⟨h.1.symm.trans h.2, h.1.symm⟩
    -- the three contact directions
    have pick : ∀ a b c : V, tp a b c ≠ 0 → (∀ i, (ip (u i) a) ^ 2 = 1) → (∀ i, (ip (u i) b) ^ 2 = 1) →
        (∀ i, (ip (u i) c) ^ 2 = 1) → (∀ i, ¬ (ip (u i) a = ip (u i) b ∧ ip (u i) a = ip (u i) c)) →
        ∃ p : V, ip p a = -1 ∧ ip p b = 1 ∧ ip p c = 1 ∧ ip p p = 1 ∧ (∀ x ∈ K, |ip p x| ≤ 1) ∧
          ∀ j, (ip p (z j)) ^ 2 = 1 := by
      intro a b c habc ha hb hc hm
      have hbc : b + c ≠ 0 := by
        intro h
        apply habc
        have h' : c = -b := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
        rw [h', tp_eq]; simp only [Pi.neg_apply]; ring
      obtain ⟨i, hi⟩ := hw.exists_ne third hbc
      obtain ⟨r, hr⟩ : ∃ r, r = ip (u i) b := ⟨_, rfl⟩
      have hr1 : r ^ 2 = 1 := by rw [hr]; exact hb i
      rw [ip_add] at hi
      have key : ip (u i) c = r ∧ ip (u i) a = -r := by
        have hm := hm i
        rw [← hr] at hi hm
        rcases sq_eq_one_iff_eq_one_or_eq_neg_one.1 (ha i) with x | x <;> rcases sq_eq_one_iff_eq_one_or_eq_neg_one.1 hr1 with y | y <;>
          rcases sq_eq_one_iff_eq_one_or_eq_neg_one.1 (hc i) with z | z <;> rw [x, y, z] at hm <;> rw [y, z] at hi <;>
          rw [x, y, z] <;> norm_num at hm hi ⊢
      refine ⟨r • u i, ?_, ?_, ?_, ?_, usupp i r hr1, fun j => ?_⟩
      · rw [smul_ip, key.2]; linear_combination -hr1
      · rw [smul_ip, ← hr]; linear_combination hr1
      · rw [smul_ip, key.1]; linear_combination hr1
      · rw [smul_ip, ip_smul, hu]; linear_combination hr1
      · rw [smul_ip, mul_pow, hr1, huz]; norm_num
    obtain ⟨p, p1, p2, p3, pp, psup, pz⟩ := pick b1 b2 b3 hD' q1 q2 q3 hm
    obtain ⟨q, r2, r1, r3, qq, qsup, qz⟩ := pick b2 b1 b3 (by
      have : tp b2 b1 b3 = - tp b1 b2 b3 := by simp only [tp_eq]; ring
      rw [this]; exact neg_ne_zero.2 hD') q2 q1 q3 fun i h => hm i ⟨h.1.symm, h.1.symm.trans h.2⟩
    obtain ⟨r, t3, t1, t2, rr, rsup, rz⟩ := pick b3 b1 b2 (by
      have : tp b3 b1 b2 = tp b1 b2 b3 := by simp only [tp_eq]; ring
      rw [this]; exact hD') q3 q1 q2 fun i h => hm i ⟨h.1.symm.trans h.2, h.1.symm⟩
    simp only [add_ip, ip_add] at o1 o2 o3
    have cc : ∀ x y, ip x y = ip y x := ip_comm
    -- p is a multiple of b2 + b3, etc.
    have mp : ip (b2 + b3) (b2 + b3) • p = (2:ℝ) • (b2 + b3) := by
      apply eq_of_ip hD' <;> simp only [smul_ip, add_ip, ip_add, p1, p2, p3] <;>
        linarith [cc b1 b2, cc b1 b3, cc b2 b3]
    have mq : ip (b1 + b3) (b1 + b3) • q = (2:ℝ) • (b1 + b3) := by
      apply eq_of_ip hD' <;> simp only [smul_ip, add_ip, ip_add, r1, r2, r3] <;>
        linarith [cc b1 b2, cc b1 b3, cc b2 b3]
    have mr : ip (b1 + b2) (b1 + b2) • r = (2:ℝ) • (b1 + b2) := by
      apply eq_of_ip hD' <;> simp only [smul_ip, add_ip, ip_add, t1, t2, t3] <;>
        linarith [cc b1 b2, cc b1 b3, cc b2 b3]
    have nzp : ip (b2 + b3) (b2 + b3) ≠ 0 := by
      intro h; have := ip_self_eq_zero h
      have h2 := ip_add p b2 b3; rw [this, p2, p3] at h2; simp [ip] at h2; norm_num at h2
    have nzq : ip (b1 + b3) (b1 + b3) ≠ 0 := by
      intro h; have := ip_self_eq_zero h
      have h2 := ip_add q b1 b3; rw [this, r1, r3] at h2; simp [ip] at h2; norm_num at h2
    have nzr : ip (b1 + b2) (b1 + b2) ≠ 0 := by
      intro h; have := ip_self_eq_zero h
      have h2 := ip_add r b1 b2; rw [this, t1, t2] at h2; simp [ip] at h2; norm_num at h2
    have pq : ip p q = 0 := by
      apply mul_left_cancel₀ nzp
      rw [← smul_ip, mp, smul_ip, add_ip, cc b2 q, cc b3 q, r2, r3]; ring
    have pr : ip p r = 0 := by
      apply mul_left_cancel₀ nzp
      rw [← smul_ip, mp, smul_ip, add_ip, cc b2 r, cc b3 r, t2, t3]; ring
    have qr : ip q r = 0 := by
      apply mul_left_cancel₀ nzq
      rw [← smul_ip, mq, smul_ip, add_ip, cc b1 r, cc b3 r, t1, t3]; ring
    let T := rows p q r
    have hT : ∀ x, T x = ![ip p x, ip q x, ip r x] := fun x => rfl
    have hall8 : ∀ a b c : ℝ, a ^ 2 = 1 → b ^ 2 = 1 → c ^ 2 = 1 → (![a, b, c] : V) ∈ T '' K := by
      intro a b c ha hb hc
      by_contra hcon
      have hne : ∀ j, ¬ (ip (z j) (a • p) = ip (z j) (b • q) ∧ ip (z j) (a • p) = ip (z j) (c • r)) := by
        rintro j ⟨h1, h2⟩
        apply hcon
        simp only [ip_smul] at h1 h2
        rw [cc (z j) p] at h1 h2
        rw [cc (z j) q] at h1
        rw [cc (z j) r] at h2
        obtain ⟨t, ht⟩ : ∃ t, t = a * ip p (z j) := ⟨_, rfl⟩
        have ht1 : t ^ 2 = 1 := by rw [ht, mul_pow, ha, pz]; norm_num
        have e1 : ip p (z j) = t * a := by linear_combination (-a) * ht - ip p (z j) * ha
        have e2 : ip q (z j) = t * b := by linear_combination (-b) * ht - b * h1 - ip q (z j) * hb
        have e3 : ip r (z j) = t * c := by linear_combination (-c) * ht - c * h2 - ip r (z j) * hc
        have : t • z j ∈ K := by
          rcases sq_eq_one_iff_eq_one_or_eq_neg_one.1 ht1 with h | h
          · rw [h, one_smul]; exact hz j
          · rw [h, neg_smul, one_smul]; exact hK.symm _ (hz j)
        refine ⟨t • z j, this, ?_⟩
        rw [hT, ip_smul, ip_smul, ip_smul, e1, e2, e3]
        ext i; fin_cases i <;> simp <;> first | linear_combination a * ht1 | linear_combination b * ht1 | linear_combination c * ht1
      have := hv.orth one_pos (a := a • p) (b := b • q) (d := c • r)
        (fun j => by rw [ip_smul, mul_pow, ha, cc, pz]; norm_num)
        (fun j => by rw [ip_smul, mul_pow, hb, cc, qz]; norm_num)
        (fun j => by rw [ip_smul, mul_pow, hc, cc, rz]; norm_num) hne
      simp only [add_ip, ip_add, smul_ip, ip_smul, pp, pq, pr, qr, cc q p] at this
      nlinarith
    refine adm_of_linear Oct_sub_Cub T (fun x hx => cub_sub (hK.conv.linear_image T) hall8 hx)
      (fun y hy => ⟨T y, ?_, by simp⟩)
    intro i
    rw [hT]
    fin_cases i
    · simpa using psup y hy
    · simpa using qsup y hy
    · simpa using rsup y hy

/-- a body in optimal position with ratio at least `√3` is an octahedron or a parallelepiped -/
lemma extremal {K : Set V} (hK : Body K) {ρ : ℝ} (hρ : 0 < ρ) (hρ3 : 3 ≤ ρ ^ 2) (h1 : ∀ x, ip x x ≤ 1 → x ∈ K)
    (h2 : ∀ x ∈ K, ip x x ≤ ρ ^ 2) (opt : ∀ l, 0 < l → Adm K Ball l → ρ ≤ l) :
    Adm K Oct 1 ∨ Adm K Cub 1 := by
  obtain ⟨ι, κ, _, _, w, u, v, z, a, b, c, d, e, f⟩ := frames hK hρ hρ3 h1 h2 opt
  exact equality hK a b c d e f
