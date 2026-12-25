
noncomputable def om : ℂ := ⟨-1/2, √3/2⟩

lemma sq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma om_eq : om ^ 2 + om + 1 = 0 := by
  apply Complex.ext
  · simp [om, pow_two]; nlinarith [sq3]
  · simp [om, pow_two]; ring

lemma om_star : star om = -1 - om := by
  apply Complex.ext <;> simp [om] <;> ring

lemma norm_one_mul_star {x : ℂ} (h : ‖x‖ = 1) : x * star x = 1 := by
  have := Complex.mul_conj x
  rw [Complex.normSq_eq_norm_sq, h] at this
  simpa using this

lemma tri_eq {a b c : ℂ} (h1 : dist b a = 1) (h2 : dist c a = 1) (h3 : dist b c = 1) :
    a + om * b + (-1 - om) * c = 0 ∨ a + (-1 - om) * b + om * c = 0 := by
  rw [Complex.dist_eq] at h1 h2 h3
  have e1 := norm_one_mul_star h1
  have e2 := norm_one_mul_star h2
  have e3 := norm_one_mul_star h3
  have hb : star (b - a) ≠ 0 := fun h => by rw [h] at e1; simp at e1
  have hc : star (c - a) ≠ 0 := fun h => by rw [h] at e2; simp at e2
  have key : (a + om * b + (-1 - om) * c) * (a + (-1 - om) * b + om * c)
      * (star (b - a) * star (c - a)) = 0 := by
    have : (a + om * b + (-1 - om) * c) * (a + (-1 - om) * b + om * c)
        = (b - a) ^ 2 - (b - a) * (c - a) + (c - a) ^ 2 := by
      linear_combination (-b ^ 2 - c ^ 2 + 2 * b * c) * om_eq
    rw [this]
    have e3' : (b - a - (c - a)) * (star (b - a) - star (c - a)) = 1 := by
      rw [← star_sub]; convert e3 using 2 <;> ring_nf
    generalize star (b - a) = u' at *
    generalize star (c - a) = v' at *
    generalize b - a = u at *
    generalize c - a = v at *
    linear_combination (u * v' - v * v') * e1 - e2 + v * u' * e2 - e3' + e1 + e2
  rcases mul_eq_zero.1 key with h | h
  · exact mul_eq_zero.1 h
  · exact absurd h (mul_ne_zero hb hc)
