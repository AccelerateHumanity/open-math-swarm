import Mathlib

namespace Swarm

open scoped Pointwise

/-- Conjecture 2 of K. O'Bryant, "Visualizing the Sum-Product Conjecture" (arXiv:2411.08139):
if `A` is a set of `n ≥ 2` positive integers, then `|A + A| + |AA| ≥ |A| ^ ((1 + √5) / 2)`,
where `A + A = {a + b : a, b ∈ A}` and `AA = {a * b : a, b ∈ A}` (Mathlib's pointwise
sumset and product set of a `Finset`). -/
def Statement : Prop :=
  ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → 2 ≤ A.card →
    (A.card : ℝ) ^ ((1 + Real.sqrt 5) / 2) ≤ ((A + A).card : ℝ) + ((A * A).card : ℝ)

/-- The first 60 positive integers whose prime factors are all at most 7. -/
def L : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50, 54, 56, 60, 63, 64, 70, 72, 75, 80, 81, 84, 90, 96, 98, 100, 105, 108, 112, 120, 125, 126, 128, 135, 140, 144, 147, 150, 160, 162]

/-- The 296 elements of `A + A` for `A` the set of elements of `L`. -/
def SL : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 230, 231, 232, 233, 234, 235, 236, 237, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 272, 273, 274, 275, 276, 278, 279, 280, 282, 284, 285, 286, 287, 288, 290, 291, 294, 295, 297, 300, 302, 304, 306, 307, 309, 310, 312, 320, 322, 324]

/-- The 444 elements of `A * A` for `A` the set of elements of `L`. -/
def PL : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50, 54, 56, 60, 63, 64, 70, 72, 75, 80, 81, 84, 90, 96, 98, 100, 105, 108, 112, 120, 125, 126, 128, 135, 140, 144, 147, 150, 160, 162, 168, 175, 180, 189, 192, 196, 200, 210, 216, 224, 225, 240, 243, 245, 250, 252, 256, 270, 280, 288, 294, 300, 315, 320, 324, 336, 343, 350, 360, 375, 378, 384, 392, 400, 405, 420, 432, 441, 448, 450, 480, 486, 490, 500, 504, 512, 525, 540, 560, 567, 576, 588, 600, 625, 630, 640, 648, 672, 675, 686, 700, 720, 729, 735, 750, 756, 768, 784, 800, 810, 840, 864, 875, 882, 896, 900, 945, 960, 972, 980, 1000, 1008, 1024, 1029, 1050, 1080, 1120, 1125, 1134, 1152, 1176, 1200, 1215, 1225, 1250, 1260, 1280, 1296, 1323, 1344, 1350, 1372, 1400, 1440, 1458, 1470, 1500, 1512, 1536, 1568, 1575, 1600, 1620, 1680, 1701, 1715, 1728, 1750, 1764, 1792, 1800, 1875, 1890, 1920, 1944, 1960, 2000, 2016, 2025, 2048, 2058, 2100, 2160, 2187, 2205, 2240, 2250, 2268, 2304, 2352, 2400, 2401, 2430, 2450, 2500, 2520, 2560, 2592, 2625, 2646, 2688, 2700, 2744, 2800, 2835, 2880, 2916, 2940, 3000, 3024, 3072, 3087, 3125, 3136, 3150, 3200, 3240, 3360, 3375, 3402, 3430, 3456, 3500, 3528, 3584, 3600, 3645, 3675, 3750, 3780, 3840, 3888, 3920, 3969, 4000, 4032, 4050, 4096, 4116, 4200, 4320, 4374, 4375, 4410, 4480, 4500, 4536, 4608, 4704, 4725, 4800, 4802, 4860, 4900, 5000, 5040, 5103, 5120, 5145, 5184, 5250, 5292, 5376, 5400, 5488, 5600, 5625, 5670, 5760, 5832, 5880, 6000, 6048, 6075, 6125, 6144, 6174, 6250, 6272, 6300, 6400, 6480, 6561, 6615, 6720, 6750, 6804, 6860, 6912, 7000, 7056, 7168, 7200, 7203, 7290, 7350, 7500, 7560, 7680, 7776, 7840, 7875, 7938, 8000, 8064, 8100, 8192, 8232, 8400, 8505, 8640, 8748, 8750, 8820, 8960, 9000, 9072, 9216, 9261, 9375, 9408, 9450, 9600, 9604, 9720, 9800, 10000, 10080, 10125, 10206, 10240, 10290, 10368, 10500, 10584, 10752, 10800, 10935, 10976, 11025, 11200, 11250, 11340, 11520, 11664, 11760, 11907, 12000, 12096, 12150, 12250, 12288, 12348, 12500, 12544, 12600, 12800, 12960, 13122, 13125, 13230, 13440, 13500, 13608, 13720, 13824, 14000, 14112, 14175, 14336, 14400, 14406, 14580, 14700, 15000, 15120, 15360, 15435, 15552, 15625, 15680, 15750, 15876, 16000, 16128, 16200, 16384, 16464, 16800, 16875, 17010, 17280, 17496, 17500, 17640, 17920, 18000, 18144, 18225, 18375, 18432, 18522, 18750, 18816, 18900, 19200, 19440, 19600, 19845, 20000, 20160, 20250, 20412, 20480, 20580, 20736, 21000, 21168, 21600, 21609, 21870, 22050, 22400, 22500, 22680, 23040, 23328, 23520, 23814, 24000, 24300, 25600, 25920, 26244]

lemma L_nodup : L.Nodup := by decide +kernel

lemma L_card : L.toFinset.card = 60 := by
  rw [List.toFinset_card_of_nodup L_nodup]; rfl

lemma L_pos : ∀ a ∈ L.toFinset, 0 < a := by
  have h : L.all (fun a => decide (0 < a)) = true := by decide +kernel
  intro a ha
  rw [List.mem_toFinset] at ha
  simpa using (List.all_eq_true.mp h) a ha

lemma sums_check : L.all (fun a => L.all (fun b => SL.contains (a + b))) = true := by
  decide +kernel

lemma prods_check : L.all (fun a => L.all (fun b => PL.contains (a * b))) = true := by
  decide +kernel

lemma sums_card : (L.toFinset + L.toFinset).card ≤ 296 := by
  have hsub : L.toFinset + L.toFinset ⊆ SL.toFinset := by
    rw [Finset.add_subset_iff]
    intro x hx y hy
    rw [List.mem_toFinset] at hx hy ⊢
    have h1 := (List.all_eq_true.mp sums_check) x hx
    have h2 := (List.all_eq_true.mp h1) y hy
    simpa using h2
  calc (L.toFinset + L.toFinset).card ≤ SL.toFinset.card := Finset.card_le_card hsub
    _ ≤ SL.length := List.toFinset_card_le SL
    _ = 296 := by decide +kernel

lemma prods_card : (L.toFinset * L.toFinset).card ≤ 444 := by
  have hsub : L.toFinset * L.toFinset ⊆ PL.toFinset := by
    rw [Finset.mul_subset_iff]
    intro x hx y hy
    rw [List.mem_toFinset] at hx hy ⊢
    have h1 := (List.all_eq_true.mp prods_check) x hx
    have h2 := (List.all_eq_true.mp h1) y hy
    simpa using h2
  calc (L.toFinset * L.toFinset).card ≤ PL.toFinset.card := Finset.card_le_card hsub
    _ ≤ PL.length := List.toFinset_card_le PL
    _ = 444 := by decide +kernel

lemma phi_gt : (323 / 200 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  have h : (223 / 100 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma pow_bound : (740 : ℝ) < (60 : ℝ) ^ ((1 + Real.sqrt 5) / 2) := by
  have h1 : (60 : ℝ) ^ ((323 : ℝ) / 200) < (60 : ℝ) ^ ((1 + Real.sqrt 5) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) phi_gt
  have h2 : (740 : ℝ) < (60 : ℝ) ^ ((323 : ℝ) / 200) := by
    have hpos : (0 : ℝ) ≤ (60 : ℝ) ^ ((323 : ℝ) / 200) := Real.rpow_nonneg (by norm_num) _
    apply lt_of_pow_lt_pow_left₀ 200 hpos
    rw [← Real.rpow_natCast ((60 : ℝ) ^ ((323 : ℝ) / 200)) 200, ← Real.rpow_mul (by norm_num)]
    have e : ((323 : ℝ) / 200 * ((200 : ℕ) : ℝ)) = ((323 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
    have : (740 : ℕ) ^ 200 < (60 : ℕ) ^ 323 := by decide +kernel
    exact_mod_cast this
  linarith

theorem solution : ¬ Statement := by
  intro h
  have key := h L.toFinset L_pos (by rw [L_card]; norm_num)
  rw [L_card] at key
  have hs : (((L.toFinset + L.toFinset).card : ℕ) : ℝ) ≤ 296 := by exact_mod_cast sums_card
  have hp : (((L.toFinset * L.toFinset).card : ℕ) : ℝ) ≤ 444 := by exact_mod_cast prods_card
  have hb := pow_bound
  push_cast at key
  linarith

end Swarm
