import Mathlib

/-!
A counterexample of order 1500 to Conjecture 1.1 of A. Ayyer, H. K. Dey and D. Paul,
"How large is the character degree sum compared to the character table sum for a finite group?"
(arXiv:2406.06036).

The group is `G = 5^{1+2}_+ : Dic₃`, the extraspecial group of order 125 and exponent 5 extended by
the dicyclic group of order 12 inside `SL₂(5)`.  It has 32 irreducible characters, the sum of
their degrees is 192, and the sum of all entries of its character table is 184.
-/

namespace Swarm

open CategoryTheory

/-- The set of irreducible complex characters of `G`: the characters of the simple
finite-dimensional complex representations of `G`. (Rows of the character table.) -/
def irrChars (G : Type) [Group G] : Set (G → ℂ) :=
  {χ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ}

/-- `s(G)`: the sum of all entries of the character table of `G`, i.e. the sum over all
irreducible characters `χ` and all conjugacy classes `C` of the value of `χ` on (a representative
of) `C`. For finite `G` both index sets are finite. -/
noncomputable def tableSum (G : Type) [Group G] : ℂ :=
  ∑ᶠ χ ∈ irrChars G, ∑ᶠ C : ConjClasses G, χ (Quotient.out C)

/-- `Γ_e(G)`: the character degree sum, i.e. the sum of the first column of the character table. -/
noncomputable def degreeSum (G : Type) [Group G] : ℂ :=
  ∑ᶠ χ ∈ irrChars G, χ 1

/-- Conjecture 1.1 of Ayyer, Dey and Paul, arXiv:2406.06036: for all finite groups `G` we have
`s(G) ≥ Γ_e(G)`, and `s(G) = Γ_e(G)` if and only if `G` is abelian. (Both sums are
integers, so that comparing them means comparing their real parts.) -/
def Statement : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (degreeSum G).re ≤ (tableSum G).re ∧
      (tableSum G = degreeSum G ↔ ∀ a b : G, a * b = b * a)

/-! ### Exact arithmetic in `ℤ[ζ₅]` and `ℤ[ζ₅, i]` -/

/-- `a + b ζ + c ζ² + d ζ³`. -/
@[ext] structure Z5 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Z5
instance : Zero Z5 := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add Z5 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Sub Z5 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul Z5 := ⟨fun x y =>
  let t := x.b * y.d + x.c * y.c + x.d * y.b
  ⟨x.a * y.a + x.c * y.d + x.d * y.c - t, x.a * y.b + x.b * y.a + x.d * y.d - t,
   x.a * y.c + x.b * y.b + x.c * y.a - t, x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a - t⟩⟩
/-- integers in `ℤ[ζ₅]` -/
def ofInt (n : ℤ) : Z5 := ⟨n, 0, 0, 0⟩
/-- `ζ ^ k` -/
def pz (k : ZMod 5) : Z5 :=
  (![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨-1, -1, -1, -1⟩] : Fin 5 → Z5) k
end Z5

/-- `re + i im` -/
@[ext] structure R where
  re : Z5
  im : Z5
deriving DecidableEq

namespace R
instance : Zero R := ⟨⟨0, 0⟩⟩
instance : Add R := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul R := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
/-- the inclusion of `ℤ[ζ₅]` -/
def of (x : Z5) : R := ⟨x, 0⟩
end R

/-- explicit finite sums -/
def rsum {A : Type} [Zero A] [Add A] (n : ℕ) (f : Fin n → A) : A :=
  (List.finRange n).foldr (fun i acc => f i + acc) 0

lemma map_rsum {A : Type} [Zero A] [Add A] (F : A → ℂ) (h0 : F 0 = 0)
    (ha : ∀ x y, F (x + y) = F x + F y) (n : ℕ) (f : Fin n → A) :
    F (rsum n f) = ∑ i, F (f i) := by
  have : ∀ l : List (Fin n), F (l.foldr (fun i acc => f i + acc) 0)
      = (l.map (fun i => F (f i))).sum := by
    intro l
    induction l with
    | nil => simpa using h0
    | cons x l ih => simp [ha, ih]
  rw [rsum, this, ← List.ofFn_eq_map, List.sum_ofFn]

/-- a primitive fifth root of unity -/
noncomputable def ze : ℂ := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))

lemma ze_prim : IsPrimitiveRoot ze 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)

/-- the conjugates of `ze` -/
noncomputable def et (c : Fin 4) : ℂ := ze ^ (c.val + 1)

lemma et_rel (c : Fin 4) : 1 + et c + et c ^ 2 + et c ^ 3 + et c ^ 4 = 0 := by
  have h : IsPrimitiveRoot (et c) 5 :=
    ze_prim.pow_of_coprime _ (by revert c; decide)
  have := h.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using this

/-- the four embeddings of `ℤ[ζ₅]` -/
noncomputable def p5 (c : Fin 4) (x : Z5) : ℂ :=
  x.a + x.b * et c + x.c * et c ^ 2 + x.d * et c ^ 3

lemma p5_zero (c) : p5 c 0 = 0 := by
  change p5 c ⟨0, 0, 0, 0⟩ = 0
  simp [p5]
lemma p5_add (c) (x y : Z5) : p5 c (x + y) = p5 c x + p5 c y := by
  change p5 c ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ = _
  simp only [p5]; push_cast; ring
lemma p5_sub (c) (x y : Z5) : p5 c (x - y) = p5 c x - p5 c y := by
  change p5 c ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩ = _
  simp only [p5]; push_cast; ring
lemma p5_mul (c) (x y : Z5) : p5 c (x * y) = p5 c x * p5 c y := by
  change p5 c ⟨_, _, _, _⟩ = _
  simp only [p5]; push_cast
  have h := et_rel c
  linear_combination (-(x.b * y.d + x.c * y.c + x.d * y.b : ℂ)
    - (et c - 1) * ((x.c * y.d + x.d * y.c : ℂ) + x.d * y.d * et c)) * h
lemma p5_ofInt (c) (n : ℤ) : p5 c (Z5.ofInt n) = n := by simp [p5, Z5.ofInt]
lemma p5_pz_add (c) (j k : ZMod 5) : p5 c (Z5.pz (j + k)) = p5 c (Z5.pz j) * p5 c (Z5.pz k) := by
  rw [← p5_mul]; congr 1; revert j k; decide +kernel
lemma p5_pz_zero (c) : p5 c (Z5.pz 0) = 1 := by
  change p5 c ⟨1, 0, 0, 0⟩ = 1
  simp [p5]

/-- Galois conjugation `ζ ↦ ζ^(c+1)` -/
def gal (c : Fin 4) (x : Z5) : Z5 :=
  let k : ZMod 5 := (c.val + 1 : ℕ)
  Z5.ofInt x.a + (Z5.ofInt x.b * Z5.pz k + (Z5.ofInt x.c * Z5.pz (k + k)
    + Z5.ofInt x.d * Z5.pz (k + k + k)))

lemma p5_gal (c) (x : Z5) : p5 0 (gal c x) = p5 c x := by
  have h1 : p5 0 (Z5.pz ((c.val + 1 : ℕ) : ZMod 5)) = et c := by
    have h := et_rel 0
    have h0 : et 0 = ze := by simp [et]
    rw [h0] at h
    fin_cases c
    · change p5 0 ⟨0, 1, 0, 0⟩ = _
      simp [p5, et]
    · change p5 0 ⟨0, 0, 1, 0⟩ = _
      simp [p5, et]
    · change p5 0 ⟨0, 0, 0, 1⟩ = _
      simp [p5, et]
    · change p5 0 ⟨-1, -1, -1, -1⟩ = _
      simp only [p5, h0]
      simp only [et]
      push_cast
      linear_combination -h
  simp only [gal, p5_add, p5_mul, p5_ofInt, p5_pz_add, h1]
  simp only [p5]; ring

/-- the embedding of `ℤ[ζ₅, i]` -/
noncomputable def ph (x : R) : ℂ := p5 0 x.re + Complex.I * p5 0 x.im

lemma ph_zero : ph 0 = 0 := by
  change p5 0 0 + Complex.I * p5 0 0 = 0
  simp [p5_zero]
lemma ph_add (x y : R) : ph (x + y) = ph x + ph y := by
  change p5 0 (x.re + y.re) + Complex.I * p5 0 (x.im + y.im) = _
  simp only [ph, p5_add]; ring
lemma ph_mul (x y : R) : ph (x * y) = ph x * ph y := by
  change p5 0 (x.re * y.re - x.im * y.im) + Complex.I * p5 0 (x.re * y.im + x.im * y.re) = _
  simp only [ph, p5_add, p5_sub, p5_mul]
  linear_combination (-(p5 0 x.im * p5 0 y.im)) * Complex.I_sq
lemma ph_of (x : Z5) : ph (R.of x) = p5 0 x := by simp [ph, R.of, p5_zero]
/-- integers in `ℤ[ζ₅, i]` -/
def R.ofInt (n : ℤ) : R := R.of (Z5.ofInt n)
lemma ph_ofInt (n : ℤ) : ph (R.ofInt n) = n := by rw [R.ofInt, ph_of, p5_ofInt]

/-! ### The group -/

/-- multiplication of the dicyclic group of order 12; `i + 6 j` stands for `a^i b^j` -/
def hm (g h : Fin 12) : Fin 12 :=
  Fin.ofNat 12 ((g.val % 6 + (if g.val / 6 = 1 then 6 - h.val % 6 else h.val % 6)
    + 3 * (g.val / 6 * (h.val / 6))) % 6 + 6 * ((g.val / 6 + h.val / 6) % 2))
/-- inverse in the dicyclic group -/
def hinv : Fin 12 → Fin 12 := ![0, 5, 4, 3, 2, 1, 9, 10, 11, 6, 7, 8]
/-- matrix entries of the embedding into `SL₂(5)` -/
def m0 : Fin 12 → ZMod 5 := ![1, 0, 4, 4, 0, 1, 0, 3, 3, 0, 2, 2]
/-- matrix entries of the embedding into `SL₂(5)` -/
def m1 : Fin 12 → ZMod 5 := ![0, 4, 4, 0, 1, 1, 2, 0, 3, 3, 0, 2]
/-- matrix entries of the embedding into `SL₂(5)` -/
def m2 : Fin 12 → ZMod 5 := ![0, 1, 1, 0, 4, 4, 2, 2, 0, 3, 3, 0]
/-- matrix entries of the embedding into `SL₂(5)` -/
def m3 : Fin 12 → ZMod 5 := ![1, 1, 0, 4, 4, 0, 0, 2, 2, 0, 3, 3]

lemma hm_assoc : ∀ a b c, hm (hm a b) c = hm a (hm b c) := by decide +kernel
lemma hm_one : ∀ a, hm 0 a = a := by decide +kernel
lemma hm_inv : ∀ a, hm (hinv a) a = 0 := by decide +kernel
lemma m_mul : ∀ a b, m0 (hm a b) = m0 a * m0 b + m1 a * m2 b ∧
    m1 (hm a b) = m0 a * m1 b + m1 a * m3 b ∧ m2 (hm a b) = m2 a * m0 b + m3 a * m2 b ∧
    m3 (hm a b) = m2 a * m1 b + m3 a * m3 b := by decide +kernel
lemma m_det : ∀ a, m0 a * m3 a - m1 a * m2 a = 1 := by decide +kernel

/-- The group `5^{1+2}_+ : Dic₃` of order 1500. -/
@[ext] structure G where
  x : ZMod 5
  y : ZMod 5
  z : ZMod 5
  h : Fin 12
deriving DecidableEq

/-- multiplication of `G` -/
def G.mul (g k : G) : G :=
  let X := m0 g.h * k.x + m1 g.h * k.y
  let Y := m2 g.h * k.x + m3 g.h * k.y
  ⟨g.x + X, g.y + Y, g.z + k.z + 3 * (g.y * X - g.x * Y), hm g.h k.h⟩
/-- inverse of `G` -/
def G.inv (g : G) : G :=
  let k := hinv g.h
  ⟨-(m0 k * g.x + m1 k * g.y), -(m2 k * g.x + m3 k * g.y), -g.z, k⟩

instance : Mul G := ⟨G.mul⟩
instance : One G := ⟨⟨0, 0, 0, 0⟩⟩
instance : Inv G := ⟨G.inv⟩

lemma G.mul_def (g k : G) : g * k = ⟨g.x + (m0 g.h * k.x + m1 g.h * k.y),
    g.y + (m2 g.h * k.x + m3 g.h * k.y),
    g.z + k.z + 3 * (g.y * (m0 g.h * k.x + m1 g.h * k.y) - g.x * (m2 g.h * k.x + m3 g.h * k.y)),
    hm g.h k.h⟩ := rfl

instance : Group G := Group.ofLeftAxioms
  (by
    intro a b c
    obtain ⟨h0, h1, h2, h3⟩ := m_mul a.h b.h
    have hd := m_det a.h
    simp only [G.mul_def, h0, h1, h2, h3, hm_assoc, G.mk.injEq, and_true]
    refine ⟨by ring, by ring, ?_⟩
    linear_combination (3 * (b.y * (m0 b.h * c.x + m1 b.h * c.y)
      - b.x * (m2 b.h * c.x + m3 b.h * c.y))) * hd)
  (by
    intro a
    change (⟨0, 0, 0, 0⟩ : G) * a = a
    have h0 : m0 0 = 1 := rfl
    have h1 : m1 0 = 0 := rfl
    have h2 : m2 0 = 0 := rfl
    have h3 : m3 0 = 1 := rfl
    rw [G.mul_def]
    ext <;> simp [h0, h1, h2, h3, hm_one])
  (by
    intro a
    change G.mul (G.inv a) a = ⟨0, 0, 0, 0⟩
    change G.inv a * a = _
    rw [G.mul_def]
    simp only [G.inv, G.mk.injEq, hm_inv, and_true]
    refine ⟨by ring, by ring, by ring⟩)

/-- coordinates -/
def eqv : G ≃ ZMod 5 × ZMod 5 × ZMod 5 × Fin 12 where
  toFun g := (g.x, g.y, g.z, g.h)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype G := Fintype.ofEquiv _ eqv.symm

lemma card_G : Nat.card G = 1500 := by
  rw [Nat.card_congr eqv]; simp

lemma forall_G {P : G → Prop} (h : ∀ x y z : Fin 5, ∀ k : Fin 12, P ⟨x, y, z, k⟩) (g : G) : P g :=
  h g.x g.y g.z g.h

/-! ### Conjugacy classes -/

/-- position in the tables -/
def idx (g : G) : ℕ :=
  300 * (g.x : Fin 5).val + 60 * (g.y : Fin 5).val + 12 * (g.z : Fin 5).val + g.h.val
/-- table of class numbers, 5 bits each -/
def clsTab : ℕ := 0xf67f6de94eab4e6ee3dafe52da3166e5fb9f610c9c146ddb98edcf093d26feb77e596f8b906f6b76fe4edab946ee7faf616ca3526e63d9edd509b106ddfb8e592f940e6fdb97de90e8bd66fdb7af654eab4e6f6bf9ee12da3166ee7d8e5d0c9c146e63b7dd8f093d26ddf96fe96f8b906e5ff8ee92cabd05ddbd7e6510a38e5febb6de0ef9b565f679afdd6e93145ee379f594d8c125fe3bae5d2cabd05f5f99dd910a38e5edb78fe8ef9b565e6bf7f656e93145de7d6ee14d8c125fe7dadd8edab946f63b9fe96ca3526edf98f65509b106e5b77ee12f940e6debf6e5d0e8bd66ddbf9f68edab946febd8ee56ca3526f67b7e61509b106ee396ddd2f940e6e5f7afd90e8bd66ee3f7e690fab125e5fd6de4eea4105ddbbafe16d9bce5feb99f5d4c93965f6778ed9308b545debd9fd94eab4e6fe7b8f692da3166f6397ee50c9c146edf76e60f093d26e5bfaddd6f8b906fdf9aee10fab125f5b79e5ceea4105eebf8dd96d9bce5e67d7fe94c93965de3b6f65308b545debd9fd94eab4e6fe7b8f692da3166f6397ee50c9c146edf76e60f093d26e5bfaddd6f8b906ee3f7e690fab125e5fd6de4eea4105ddbbafe16d9bce5feb99f5d4c93965f6778ed9308b545ddbf9f68edab946febd8ee56ca3526f67b7e61509b106ee396ddd2f940e6e5f7afd90e8bd66fe7dadd8edab946f63b9fe96ca3526edf98f65509b106e5b77ee12f940e6debf6e5d0e8bd66fdf9aee10fab125f5b79e5ceea4105eebf8dd96d9bce5e67d7fe94c93965de3b6f65308b545e5ff8ee92cabd05ddbd7e6510a38e5febb6de0ef9b565f679afdd6e93145ee379f594d8c125fdb7af654eab4e6f6bf9ee12da3166ee7d8e5d0c9c146e63b7dd8f093d26ddf96fe96f8b906f6b76fe4edab946ee7faf616ca3526e63d9edd509b106ddfb8e592f940e6fdb97de90e8bd66f67f6de94eab4e6ee3dafe52da3166e5fb9f610c9c146ddb98edcf093d26feb77e596f8b906fe3bae5d2cabd05f5f99dd910a38e5edb78fe8ef9b565e6bf7f656e93145de7d6ee14d8c125eeb97fe12cabd05e6776f5d10a38e5de3faed8ef9b565fdfd9e696e93145f5bb8de54d8c125e6bb8fdd0fab125de797f58eea4105fe376ee96d9bce5f5ffae654c93965edbd9de1308b545e6bb8fdd0fab125de797f58eea4105fe376ee96d9bce5f5ffae654c93965edbd9de1308b545eeb97fe12cabd05e6776f5d10a38e5de3faed8ef9b565fdfd9e696e93145f5bb8de54d8c125febfafe970ac164f67d9f654fa3d43ee3b8ee12e9b922e5f97e5d0d93501ddb76dd8ec8b0e0
/-- table of conjugating elements, 11 bits each -/
def witTab : ℕ := 0x6204c2b48f54b16814e8bd8700f29403f6204c2b48f54b16814e8bd8700f29407b6204c2b48f54b16814e8bd8700f2940b76204c2b48f54b16814e8bd8700f2940f36204c2b48f54b16814e8bd8700f2940039690f110b896901e1a8a25780e121c3149690f110b896901e1a8a25780e121c4f49690f110b896901e1a8a25780e121c2249690f110b896901e1a8a25780e121c4049690f110b896901e1a8a25780e121c008350101c496d6184b16ca618e8871a44b5350101c496d6184b16ca618e8871a4389350101c496d6184b16ca618e8871a425d350101c496d6184b16ca618e8871a4131350101c496d6184b16ca618e8871a40058f0d3020d2d5a0c3130bc97f9590964b58f0d3020d2d5a0c3130bc97f9590963898f0d3020d2d5a0c3130bc97f95909625d8f0d3020d2d5a0c3130bc97f9590961318f0d3020d2d5a0c3130bc97f9590960050814b16ab11528f018ad31708b401e4f00814b16ab11528f018ad31708b401e4000814b16ab11528f018ad31708b401e3100814b16ab11528f018ad31708b401e2200814b16ab11528f018ad31708b401e0046981f098ad59d8962d4cb93c0c32b20466981f098ad59d8962d4cb93c0c32b20826981f098ad59d8962d4cb93c0c32b20be6981f098ad59d8962d4cb93c0c32b20fa6981f098ad59d8962d4cb93c0c32b200a9e0971e28b99610e2988452d01e23a4b69e0971e28b99610e2988452d01e23a38a9e0971e28b99610e2988452d01e23a25e9e0971e28b99610e2988452d01e23a1329e0971e28b99610e2988452d01e23a0063c95a03ec79b413b25c9ad438f012c4f73c95a03ec79b413b25c9ad438f012c4073c95a03ec79b413b25c9ad438f012c3173c95a03ec79b413b25c9ad438f012c2273c95a03ec79b413b25c9ad438f012c00b7105b188931ac83c2b6b153484b0b43107105b188931ac83c2b6b153484b0b44f07105b188931ac83c2b6b153484b0b42207105b188931ac83c2b6b153484b0b44007105b188931ac83c2b6b153484b0b40040f91e2d2cf1a506927ac7d2596803c4b60f91e2d2cf1a506927ac7d2596803c38a0f91e2d2cf1a506927ac7d2596803c25e0f91e2d2cf1a506927ac7d2596803c1320f91e2d2cf1a506927ac7d2596803c0064b969200cb53480f0d6c05ac92c2d030d4b969200cb53480f0d6c05ac92c2d04ed4b969200cb53480f0d6c05ac92c2d021d4b969200cb53480f0d6c05ac92c2d03fd4b969200cb53480f0d6c05ac92c2d0001a586a05ca992d08709ad6d9d8d21c24f4a586a05ca992d08709ad6d9d8d21c2404a586a05ca992d08709ad6d9d8d21c2314a586a05ca992d08709ad6d9d8d21c2224a586a05ca992d08709ad6d9d8d21c2008440e21a687d258b40f48f9b402d14a4b9440e21a687d258b40f48f9b402d14a38d440e21a687d258b40f48f9b402d14a261440e21a687d258b40f48f9b402d14a135440e21a687d258b40f48f9b402d14a0097882e25ac3d438e10b8935a50ff0d20437882e25ac3d438e10b8935a50ff0d207f7882e25ac3d438e10b8935a50ff0d20bb7882e25ac3d438e10b8935a50ff0d20f77882e25ac3d438e10b8935a50ff0d2007170a60b6a213c159112a9d9605a05a4b9170a60b6a213c159112a9d9605a05a38d170a60b6a213c159112a9d9605a05a261170a60b6a213c159112a9d9605a05a135170a60b6a213c159112a9d9605a05a009530f107a9e5870ff1c6b51618692584b2530f107a9e5870ff1c6b5161869258386530f107a9e5870ff1c6b516186925825a530f107a9e5870ff1c6b516186925812e530f107a9e5870ff1c6b5161869258002ad03d12eda57f92c220b8d5293b1e04b2ad03d12eda57f92c220b8d5293b1e0386ad03d12eda57f92c220b8d5293b1e025aad03d12eda57f92c220b8d5293b1e012ead03d12eda57f92c220b8d5293b1e0002260b5278a5d7802d1e4cf569096168317260b5278a5d7802d1e4cf5690961684f7260b5278a5d7802d1e4cf569096168227260b5278a5d7802d1e4cf569096168407260b5278a5d7802d1e4cf56909616800b8012d0d48417085a23e8815a03c0f003c8012d0d48417085a23e8815a03c0f00788012d0d48417085a23e8815a03c0f00b48012d0d48417085a23e8815a03c0f00f08012d0d48417085a23e8815a03c0f00001e87921ec018e8d22029e94b10e0784ed1e87921ec018e8d22029e94b10e0783fd1e87921ec018e8d22029e94b10e07830d1e87921ec018e8d22029e94b10e07821d1e87921ec018e8d22029e94b10e0780015a8c414cbc51e07805e9711691d2764b35a8c414cbc51e07805e9711691d2763875a8c414cbc51e07805e9711691d27625b5a8c414cbc51e07805e9711691d27612f5a8c414cbc51e07805e9711691d276003b493c2969a9168a5022ad9078781fe4f3b493c2969a9168a5022ad9078781fe403b493c2969a9168a5022ad9078781fe313b493c2969a9168a5022ad9078781fe223b493c2969a9168a5022ad9078781fe0072d8880f2d690f11d07cc411e14a1864f62d8880f2d690f11d07cc411e14a1864062d8880f2d690f11d07cc411e14a1863162d8880f2d690f11d07cc411e14a1862262d8880f2d690f11d07cc411e14a18600a8790023cb4d0794a040da90f0a510e4b08790023cb4d0794a040da90f0a510e3848790023cb4d0794a040da90f0a510e2588790023cb4d0794a040da90f0a510e12c8790023cb4d0794a040da90f0a510e000008010028050000000480900000000000008010028050000000480900000000000008010028050000000480900000000000008010028050000000480900000000000008010028050000000480900000000000
/-- number of the class of `g` -/
def cls (g : G) : Fin 32 := Fin.ofNat 32 (clsTab / 2 ^ (5 * idx g))
/-- an element conjugating `g` to its class representative -/
def wit (g : G) : G :=
  let n := witTab / 2 ^ (11 * idx g) % 2048
  ⟨Fin.ofNat 5 (n / 300), Fin.ofNat 5 (n / 60), Fin.ofNat 5 (n / 12), Fin.ofNat 12 n⟩
/-- class representatives -/
def rep : Fin 32 → G := ![⟨0,0,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,2,0⟩, ⟨0,0,3,0⟩, ⟨0,0,4,0⟩, ⟨0,1,0,0⟩, ⟨1,1,0,0⟩, ⟨0,0,0,1⟩, ⟨0,0,1,1⟩, ⟨0,0,2,1⟩, ⟨0,0,3,1⟩, ⟨0,0,4,1⟩, ⟨0,0,0,2⟩, ⟨0,0,1,2⟩, ⟨0,0,2,2⟩, ⟨0,0,3,2⟩, ⟨0,0,4,2⟩, ⟨0,0,0,3⟩, ⟨0,0,1,3⟩, ⟨0,0,2,3⟩, ⟨0,0,3,3⟩, ⟨0,0,4,3⟩, ⟨0,0,0,6⟩, ⟨0,0,1,6⟩, ⟨0,0,2,6⟩, ⟨0,0,3,6⟩, ⟨0,0,4,6⟩, ⟨0,0,0,7⟩, ⟨0,0,1,7⟩, ⟨0,0,2,7⟩, ⟨0,0,3,7⟩, ⟨0,0,4,7⟩]
/-- class sizes -/
def size : Fin 32 → ℕ := ![1, 1, 1, 1, 1, 60, 60, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 25, 25, 25, 25, 25, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75]
/-- inverse classes -/
def ic : Fin 32 → Fin 32 := ![0, 4, 3, 2, 1, 5, 6, 7, 11, 10, 9, 8, 12, 16, 15, 14, 13, 17, 21, 20, 19, 18, 27, 31, 30, 29, 28, 22, 26, 25, 24, 23]

lemma wit_spec : ∀ g, wit g * g = rep (cls g) * wit g :=
  forall_G (by decide +kernel)
lemma cls_rep : ∀ j, cls (rep j) = j := by decide +kernel
lemma cls_inv : ∀ g : G, cls g⁻¹ = ic (cls g) :=
  forall_G (by decide +kernel)
lemma cls_zero' : ∀ g : G, cls g ≠ 0 ∨ g = ⟨0, 0, 0, 0⟩ :=
  forall_G (by decide +kernel)
lemma cls_one : cls 1 = 0 := by decide +kernel
lemma cls_zero (g : G) : cls g = 0 ↔ g = 1 :=
  ⟨fun h => (cls_zero' g).resolve_left (fun h' => h' h), fun h => h ▸ cls_one⟩

/-- elements whose conjugation action preserves the class number -/
def good (k : G) : Prop := ∀ g, cls (k * g) = cls (g * k)
lemma good_mul {k l : G} (hk : good k) (hl : good l) : good (k * l) := fun g => by
  rw [mul_assoc, hk, mul_assoc, hl, mul_assoc]
lemma good_one : good 1 := fun g => by simp
lemma good_pow {k : G} (hk : good k) (n : ℕ) : good (k ^ n) := by
  induction n with
  | zero => simpa using good_one
  | succ n ih => rw [pow_succ]; exact good_mul ih hk
lemma good1 : good ⟨1, 0, 0, 0⟩ := forall_G (by decide +kernel)
lemma good2 : good ⟨0, 1, 0, 0⟩ := forall_G (by decide +kernel)
lemma good3 : good ⟨0, 0, 1, 0⟩ := forall_G (by decide +kernel)
lemma good4 : good ⟨0, 0, 0, 1⟩ := forall_G (by decide +kernel)
lemma good5 : good ⟨0, 0, 0, 6⟩ := forall_G (by decide +kernel)

lemma decomp1 : ∀ x y z : Fin 5, (⟨x, y, z, 0⟩ : G) = ⟨1, 0, 0, 0⟩ ^ x.val * ⟨0, 1, 0, 0⟩ ^ y.val *
    ⟨0, 0, 1, 0⟩ ^ (z.val + 3 * x.val * y.val) := by decide +kernel
lemma decomp2 : ∀ h : Fin 12, (⟨0, 0, 0, h⟩ : G) = ⟨0, 0, 0, 1⟩ ^ (h.val % 6) *
    ⟨0, 0, 0, 6⟩ ^ (h.val / 6) := by decide +kernel
lemma decomp3 (g : G) : g = ⟨g.x, g.y, g.z, 0⟩ * ⟨0, 0, 0, g.h⟩ := by
  rw [G.mul_def]; ext <;> simp [hm_one]

lemma good_all (k : G) : good k := by
  rw [decomp3 k, decomp1 k.x k.y k.z, decomp2]
  exact good_mul (good_mul (good_mul (good_pow good1 _) (good_pow good2 _)) (good_pow good3 _))
    (good_mul (good_pow good4 _) (good_pow good5 _))

lemma conj_iff (g k : G) : IsConj g k ↔ cls g = cls k := by
  have key : ∀ g, IsConj g (rep (cls g)) := fun g =>
    isConj_iff.2 ⟨wit g, by rw [wit_spec, mul_inv_cancel_right]⟩
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    rw [mul_assoc, good_all c]; simp
  · intro h
    have := key g
    rw [h] at this
    exact this.trans (key k).symm

lemma sum_classes (f : Fin 32 → ℂ) : ∑ᶠ C : ConjClasses G, f (cls (Quotient.out C)) = ∑ j, f j := by
  have hout : ∀ C : ConjClasses G, ConjClasses.mk (Quotient.out C) = C := fun C => Quotient.out_eq C
  have hb : Function.Bijective (fun C : ConjClasses G => cls (Quotient.out C)) := by
    constructor
    · intro C D h
      have := ConjClasses.mk_eq_mk_iff_isConj.2 ((conj_iff _ _).2 h)
      rwa [hout, hout] at this
    · intro j
      refine ⟨ConjClasses.mk (rep j), ?_⟩
      have := (conj_iff _ _).1 (ConjClasses.mk_eq_mk_iff_isConj.1 (hout (ConjClasses.mk (rep j))))
      simpa [cls_rep] using this
  rw [finsum_eq_of_bijective (g := f) _ hb (fun _ => rfl), finsum_eq_sum_of_fintype]

lemma size_spec : ∀ j, (Finset.univ.filter (fun p : Fin 5 × Fin 5 × Fin 5 × Fin 12 =>
    cls ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ = j)).card = size j := by decide +kernel

lemma sum_G (f : Fin 32 → ℂ) : ∑ g : G, f (cls g) = ∑ j, (size j : ℂ) * f j := by
  rw [← Equiv.sum_comp eqv.symm, ← Finset.sum_fiberwise (s := Finset.univ)
    (g := fun p => cls (eqv.symm p))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f j) (fun p hp => by
    rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  congr 2
  exact size_spec j

/-! ### Representations given by matrices -/

/-- the representation attached to a matrix representation -/
noncomputable def mrep {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ) : FDRep ℂ G :=
  FDRep.of (V := n → ℂ) ((Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toMonoidHom.comp ρ)

lemma mrep_char {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ) (g : G) :
    (mrep ρ).character g = (ρ g).trace :=
  Matrix.trace_toLin'_eq (ρ g)

/-- `f` is the trace of a matrix representation on the class representatives -/
def IsCh (f : Fin 32 → ℂ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (ρ : G →* Matrix n n ℂ),
    ∀ j, (ρ (rep j)).trace = f j

lemma IsCh.spec {f : Fin 32 → ℂ} (h : IsCh f) :
    ∃ V : FDRep ℂ G, V.character = fun g => f (cls g) := by
  obtain ⟨n, _, _, ρ, hρ⟩ := h
  refine ⟨mrep ρ, funext fun g => ?_⟩
  have hc : rep (cls g) = wit g * g * (wit g)⁻¹ := by rw [wit_spec, mul_inv_cancel_right]
  rw [← hρ, ← mrep_char, hc, FDRep.char_conj]

/-- traces of the irreducible representations of the dicyclic group -/
def l1 (l : Fin 4) (h : Fin 12) : R :=
  (![R.ofInt 1, ⟨0, Z5.ofInt 1⟩, R.ofInt (-1), ⟨0, Z5.ofInt (-1)⟩] : Fin 4 → R)
    (Fin.ofNat 4 (2 * l.val * (h.val % 6) + l.val * (h.val / 6)))
/-- integral matrices -/
def l2T : Fin 12 → Fin 2 → Fin 2 → ℤ := ![![![1,0],![0,1]], ![![0,-1],![1,1]], ![![-1,-1],![1,0]], ![![-1,0],![0,-1]], ![![0,1],![-1,-1]], ![![1,1],![-1,0]], ![![0,1],![1,0]], ![![-1,0],![1,1]], ![![-1,-1],![0,1]], ![![0,-1],![-1,0]], ![![1,0],![-1,-1]], ![![1,1],![0,-1]]]
/-- the two irreducible representations of degree 2 of the dicyclic group -/
def l2 (l : Fin 2) (h : Fin 12) (i j : Fin 2) : R :=
  (if l = 0 then (if h.val / 6 = 1 then ⟨0, Z5.ofInt 1⟩ else R.ofInt 1)
    else (if h.val % 2 = 1 then R.ofInt (-1) else R.ofInt 1)) * R.ofInt (l2T h i j)

lemma l1_mul : ∀ l a b, l1 l (hm a b) = l1 l a * l1 l b := by decide +kernel
lemma l1_one : ∀ l, l1 l 0 = R.ofInt 1 := by decide +kernel
lemma l2_mul : ∀ l a b i j, l2 l (hm a b) i j = l2 l a i 0 * l2 l b 0 j + l2 l a i 1 * l2 l b 1 j := by
  decide +kernel
lemma l2_one : ∀ l i j, l2 l 0 i j = R.ofInt (if i = j then 1 else 0) := by decide +kernel

lemma G.mul_h (g k : G) : (g * k).h = hm g.h k.h := rfl

/-- linear characters -/
noncomputable def L1 (l : Fin 4) : G →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := Matrix.of fun _ _ => ph (l1 l g.h)
  map_one' := by
    ext i j
    change ph (l1 l 0) = _
    rw [l1_one, ph_ofInt, Subsingleton.elim i j]; simp
  map_mul' a b := by
    ext i j
    simp [G.mul_h, l1_mul, ph_mul, Matrix.mul_apply]

/-- representations of degree 2 -/
noncomputable def L2 (l : Fin 2) : G →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := Matrix.of fun i j => ph (l2 l g.h i j)
  map_one' := by
    ext i j
    change ph (l2 l 0 i j) = _
    rw [l2_one, ph_ofInt, Matrix.one_apply]; split_ifs <;> simp
  map_mul' a b := by
    ext i j
    simp [G.mul_h, l2_mul, ph_mul, ph_add, Matrix.mul_apply, Fin.sum_univ_two]

/-- the traces of the six irreducible representations of the dicyclic group -/
def lT (l : Fin 6) (h : Fin 12) : R :=
  if hl : l.val < 4 then l1 ⟨l.val, hl⟩ h
  else l2 (Fin.ofNat 2 (l.val - 4)) h 0 0 + l2 (Fin.ofNat 2 (l.val - 4)) h 1 1

lemma lT_rep (l : Fin 6) : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (ρ : G →* Matrix n n ℂ),
    ∀ g, (ρ g).trace = ph (lT l g.h) := by
  by_cases hl : l.val < 4
  · refine ⟨Fin 1, inferInstance, inferInstance, L1 ⟨l.val, hl⟩, fun g => ?_⟩
    simp only [lT, hl, dite_true]
    exact Matrix.trace_fin_one _
  · refine ⟨Fin 2, inferInstance, inferInstance, L2 (Fin.ofNat 2 (l.val - 4)), fun g => ?_⟩
    simp only [lT, hl, Matrix.trace, L2, dite_false, ph_add, Fin.sum_univ_two, Matrix.diag]
    rfl

/-! ### The two representations of degree 12 -/

/-- first coordinate of a point of the orbit `o` -/
def ox (o : Fin 2) (k : Fin 12) : ZMod 5 := if o = 0 then m1 k else m0 k + m1 k
/-- second coordinate of a point of the orbit `o` -/
def oy (o : Fin 2) (k : Fin 12) : ZMod 5 := if o = 0 then m3 k else m2 k + m3 k

lemma ox_hm (o a b) : ox o (hm a b) = m0 a * ox o b + m1 a * oy o b := by
  obtain ⟨h0, h1, h2, h3⟩ := m_mul a b
  unfold ox oy; split_ifs <;> simp only [h0, h1] <;> ring
lemma oy_hm (o a b) : oy o (hm a b) = m2 a * ox o b + m3 a * oy o b := by
  obtain ⟨h0, h1, h2, h3⟩ := m_mul a b
  unfold ox oy; split_ifs <;> simp only [h2, h3] <;> ring

/-- monomial representations -/
noncomputable def Ind (o : Fin 2) : G →* Matrix (Fin 12) (Fin 12) ℂ where
  toFun g := Matrix.of fun k k' => if k = hm g.h k' then p5 0 (Z5.pz (g.x * oy o k - g.y * ox o k)) else 0
  map_one' := by
    ext k k'
    change (if k = hm 0 k' then p5 0 (Z5.pz ((0 : ZMod 5) * oy o k - 0 * ox o k)) else 0) = _
    simp [hm_one, Matrix.one_apply, p5_pz_zero]
  map_mul' a b := by
    ext k k'
    rw [Matrix.mul_apply, Finset.sum_eq_single (hm b.h k')]
    · simp only [Matrix.of_apply, G.mul_def, hm_assoc, ite_true]
      split_ifs with h
      · rw [← p5_pz_add, h, ox_hm, oy_hm]
        congr 2
        linear_combination (b.x * oy o (hm b.h k') - b.y * ox o (hm b.h k')) * m_det a.h
      · simp
    · intro c _ hc
      simp [hc]
    · simp

/-- traces of the monomial representations -/
def iT (o : Fin 2) (g : G) : Z5 :=
  rsum 12 fun k => if k = hm g.h k then Z5.pz (g.x * oy o k - g.y * ox o k) else 0

lemma iT_spec (o g) : (Ind o g).trace = p5 0 (iT o g) := by
  rw [iT, map_rsum (p5 0) (p5_zero 0) (p5_add 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [apply_ite (p5 0), p5_zero]
  rfl

/-! ### The four Weil representations of degree 5 -/

/-- table of the matrices `5 S(h)`, 4 bits per entry -/
def sTab : ℕ := 0xdebedbeddeddebeebeddeddeb0030040000000400300000001ecfdbcdefbfedcbdfcebbbbbbebeddddebebeddedebededdeb0300000040400000030000001dfcebfedcbcdefbecfdbbbbbbdbffbcecbbbcecbffbdbeddebcbfedcfdbebdfceefbcdbbbbb0001000100010001000000001ffbdbbcecbcecbbdbffbeddebefbcdbdfcecfdbecbfedbbbbb1000001000001000001000001
/-- `√5 = ζ + ζ⁴ - ζ² - ζ³` times `±ζ^k`, or `5 ζ^k`, or `0` -/
def dec (n : ℕ) : Z5 :=
  if n = 0 then 0 else if n < 6 then Z5.ofInt 5 * Z5.pz (Fin.ofNat 5 (n - 1))
  else if n < 11 then ⟨-1, 0, -2, -2⟩ * Z5.pz (Fin.ofNat 5 (n - 6))
  else ⟨1, 0, 2, 2⟩ * Z5.pz (Fin.ofNat 5 (n - 11))
/-- the matrix `5 S(h)` -/
def s5 (h : Fin 12) (i j : Fin 5) : Z5 := dec (sTab / 2 ^ (4 * (25 * h.val + 5 * i.val + j.val)) % 16)

lemma s5_mul : ∀ a b i j, rsum 5 (fun k => s5 a i k * s5 b k j) = Z5.ofInt 5 * s5 (hm a b) i j := by
  decide +kernel
lemma s5_one : ∀ i j, s5 0 i j = Z5.ofInt (if i = j then 5 else 0) := by decide +kernel
lemma s5_twine : ∀ (h : Fin 12) (x y i k : ZMod 5),
    s5 h i k * Z5.pz (y * (k - x) + 3 * x * y) =
    Z5.pz ((m2 h * x + m3 h * y) * (i - (m0 h * x + m1 h * y))
      + 3 * (m0 h * x + m1 h * y) * (m2 h * x + m3 h * y)) *
      s5 h (i - (m0 h * x + m1 h * y) : ZMod 5) (k - x : ZMod 5) := by
  decide +kernel

/-- the matrices of the Weil representation, times 5 -/
def w5 (g : G) (i k : ZMod 5) : Z5 :=
  Z5.pz (g.z + (g.y * (i - g.x) + 3 * g.x * g.y)) * s5 g.h (i - g.x : ZMod 5) k

lemma s_mul (c a b) (i j : ZMod 5) :
    ∑ k : ZMod 5, p5 c (s5 a i k) * p5 c (s5 b k j) = 5 * p5 c (s5 (hm a b) i j) := by
  have h := congrArg (p5 c) (s5_mul a b i j)
  rw [map_rsum (p5 c) (p5_zero c) (p5_add c), p5_mul, p5_ofInt] at h
  simp only [p5_mul] at h
  exact_mod_cast h

lemma w5_mul (c : Fin 4) (a b : G) (i j : ZMod 5) :
    ∑ k : ZMod 5, p5 c (w5 a i k) * p5 c (w5 b k j) = 5 * p5 c (w5 (a * b) i j) := by
  set X := m0 a.h * b.x + m1 a.h * b.y with hX
  set Y := m2 a.h * b.x + m3 a.h * b.y with hY
  have key : ∀ k : ZMod 5, p5 c (w5 a i k) * p5 c (w5 b k j) =
      p5 c (Z5.pz ((a * b).z + ((a * b).y * (i - (a * b).x) + 3 * (a * b).x * (a * b).y))) *
      (p5 c (s5 a.h (i - (a * b).x : ZMod 5) (k - b.x : ZMod 5)) *
        p5 c (s5 b.h (k - b.x : ZMod 5) j)) := by
    intro k
    have h := congrArg (p5 c) (s5_twine a.h b.x b.y (i - a.x : ZMod 5) k)
    rw [p5_mul, p5_mul] at h
    have e1 : (a * b).x = a.x + X := rfl
    have e2 : (a * b).y = a.y + Y := rfl
    have e3 : (a * b).z = a.z + b.z + 3 * (a.y * X - a.x * Y) := rfl
    have e4 : (a * b).z + ((a * b).y * (i - (a * b).x) + 3 * (a * b).x * (a * b).y) =
        (a.z + (a.y * (i - a.x) + 3 * a.x * a.y)) + (b.z + (Y * ((i - a.x) - X) + 3 * X * Y)) := by
      rw [e1, e2, e3]
      have h5 : (5 : ZMod 5) = 0 := rfl
      linear_combination (a.y * X) * h5
    have e5 : i - (a * b).x = i - a.x - X := by rw [e1]; ring
    rw [e4, e5]
    simp only [w5, p5_mul, p5_pz_add c (a.z + _), p5_pz_add c b.z]
    linear_combination (p5 c (Z5.pz (a.z + (a.y * (i - a.x) + 3 * a.x * a.y))) * p5 c (Z5.pz b.z) *
      p5 c (s5 b.h (k - b.x : ZMod 5) j)) * h
  simp only [key]
  have hs := Equiv.sum_comp (Equiv.subRight b.x)
    (fun k : ZMod 5 => p5 c (s5 a.h (i - (a * b).x : ZMod 5) k) * p5 c (s5 b.h k j))
  simp only [Equiv.subRight_apply] at hs
  rw [← Finset.mul_sum, hs, s_mul]
  simp only [w5, p5_mul, G.mul_h]
  ring

/-- the Weil representations -/
noncomputable def Wl (c : Fin 4) : G →* Matrix (ZMod 5) (ZMod 5) ℂ where
  toFun g := Matrix.of fun i k => (1 / 5) * p5 c (w5 g i k)
  map_one' := by
    ext i k
    have h : w5 1 i k = Z5.ofInt (if i = k then 5 else 0) := by
      revert i k; decide +kernel
    rw [Matrix.of_apply, h, p5_ofInt, Matrix.one_apply]; split_ifs <;> simp
  map_mul' a b := by
    ext i k
    have h := w5_mul c a b i k
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_mul_mul_comm, ← Finset.mul_sum, h]
    ring

/-- traces of `5 S(h)` divided by 5 -/
def eps : Fin 12 → ℤ := ![5, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1]
/-- traces of the Weil representation on class representatives -/
def wT (g : G) : Z5 :=
  if g.h = 0 ∧ ¬ (g.x = 0 ∧ g.y = 0) then 0 else Z5.ofInt (eps g.h) * Z5.pz g.z

lemma wT_spec : ∀ j, rsum 5 (fun i => w5 (rep j) i i) = Z5.ofInt 5 * wT (rep j) := by decide +kernel

lemma Wl_trace (c j) : (Wl c (rep j)).trace = p5 c (wT (rep j)) := by
  have h := congrArg (p5 c) (wT_spec j)
  rw [map_rsum (p5 c) (p5_zero c) (p5_add c), p5_mul, p5_ofInt] at h
  have : (Wl c (rep j)).trace = (1 / 5) * ∑ i : Fin 5, p5 c (w5 (rep j) i i) := by
    rw [Finset.mul_sum]; rfl
  rw [this, h]; push_cast; ring

/-- Kronecker product of matrix representations -/
noncomputable def kr {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ρ : G →* Matrix n n ℂ) (σ : G →* Matrix m m ℂ) : G →* Matrix (n × m) (n × m) ℂ where
  toFun g := Matrix.kronecker (ρ g) (σ g)
  map_one' := by simp
  map_mul' a b := by rw [map_mul, map_mul]; exact Matrix.mul_kronecker_mul _ _ _ _

/-! ### The character table -/

/-- index type of the irreducible characters -/
abbrev Ix := Fin 6 ⊕ Fin 2 ⊕ (Fin 4 × Fin 6)

/-- the character table of `G` -/
def T : Ix → Fin 32 → R
  | .inl l, j => lT l (rep j).h
  | .inr (.inl o), j => R.of (iT o (rep j))
  | .inr (.inr (c, l)), j => R.of (gal c (wT (rep j))) * lT l (rep j).h

lemma T_isCh : ∀ i, IsCh (fun j => ph (T i j))
  | .inl l => by
    obtain ⟨n, a, b, ρ, h⟩ := lT_rep l
    exact ⟨n, a, b, ρ, fun j => h _⟩
  | .inr (.inl o) => ⟨_, _, _, Ind o, fun j => by rw [iT_spec]; exact (ph_of _).symm⟩
  | .inr (.inr (c, l)) => by
    obtain ⟨n, a, b, ρ, h⟩ := lT_rep l
    refine ⟨_, inferInstance, inferInstance, kr (Wl c) ρ, fun j => ?_⟩
    change Matrix.trace (Matrix.kronecker _ _) = ph (_ * _)
    rw [ph_mul, ph_of, p5_gal, ← h, ← Wl_trace]
    exact Matrix.trace_kronecker _ _

/-- enumeration of the characters -/
def en (i : Fin 32) : Ix :=
  if i.val < 6 then .inl (Fin.ofNat 6 i.val) else if i.val < 8 then .inr (.inl (Fin.ofNat 2 i.val))
  else .inr (.inr (Fin.ofNat 4 ((i.val - 8) / 6), Fin.ofNat 6 ((i.val - 8) % 6)))

/-- degrees -/
def deg : Fin 32 → ℤ := ![1, 1, 1, 1, 2, 2, 12, 12, 5, 5, 5, 5, 10, 10, 5, 5, 5, 5, 10, 10, 5, 5, 5, 5, 10, 10, 5, 5, 5, 5, 10, 10]

lemma T_deg : ∀ i, T (en i) 0 = R.ofInt (deg i) := by decide +kernel
lemma T_norm : ∀ i, rsum 32 (fun j => R.ofInt (size j) * (T (en i) j * T (en i) (ic j)))
    = R.ofInt 1500 := by decide +kernel
lemma T_reg : ∀ j, rsum 32 (fun i => R.ofInt (deg i) * T (en i) j)
    = R.ofInt (if j = 0 then 1500 else 0) := by decide +kernel
lemma T_sum : rsum 32 (fun i => rsum 32 (fun j => T (en i) j)) = R.ofInt 184 := by decide +kernel
lemma deg_pos : ∀ i, 0 < deg i := by decide +kernel
lemma deg_sum : ∑ i, deg i = 192 := by decide +kernel

/-- the irreducible characters of `G` -/
noncomputable def ch (i : Fin 32) (g : G) : ℂ := ph (T (en i) (cls g))

lemma ch_one (i) : ch i 1 = deg i := by
  rw [ch, (cls_zero 1).2 rfl, T_deg, ph_ofInt]

lemma ch_mem (i) : ch i ∈ irrChars G := by
  obtain ⟨V, hV⟩ := (T_isCh (en i)).spec
  refine ⟨V, ?_, hV⟩
  rw [FDRep.simple_iff_char_is_norm_one, hV, card_G]
  simp only [cls_inv]
  rw [sum_G (fun j => ph (T (en i) j) * ph (T (en i) (ic j)))]
  have h := congrArg ph (T_norm i)
  rw [map_rsum ph ph_zero ph_add, ph_ofInt] at h
  simp only [ph_mul, ph_ofInt] at h
  exact_mod_cast h

lemma ch_reg (g : G) : ∑ i, (deg i : ℂ) * ch i g = if g = 1 then 1500 else 0 := by
  have h := congrArg ph (T_reg (cls g))
  rw [map_rsum ph ph_zero ph_add, ph_ofInt] at h
  simp only [ph_mul, ph_ofInt, cls_zero] at h
  rw [show (∑ i, (deg i : ℂ) * ch i g) = _ from h]
  split_ifs <;> simp

open scoped Classical in
lemma orth {χ ψ : G → ℂ} (h1 : χ ∈ irrChars G) (h2 : ψ ∈ irrChars G) :
    ∑ g, χ g * ψ g⁻¹ = if χ = ψ then 1500 else 0 := by
  obtain ⟨V, _, rfl⟩ := h1
  obtain ⟨W, _, rfl⟩ := h2
  have hc : (Nat.card G : ℂ) = 1500 := by rw [card_G]; norm_num
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by rw [hc]; norm_num)
  split_ifs with h
  · have := (FDRep.simple_iff_char_is_norm_one V).1 inferInstance
    rw [← h, this, hc]
  · have := FDRep.char_orthonormal V W
    rw [ite_eq_right (fun ⟨i⟩ => h (FDRep.char_iso i)), hc] at this
    simpa using this

open scoped Classical in
lemma reg_pair {ψ : G → ℂ} (h : ψ ∈ irrChars G) :
    ∑ i, (deg i : ℂ) * (if ch i = ψ then 1500 else 0) = 1500 * ψ 1 := by
  have : ∑ g : G, (∑ i, (deg i : ℂ) * ch i g) * ψ g⁻¹ = 1500 * ψ 1 := by
    simp only [ch_reg]
    rw [Finset.sum_eq_single 1] <;> simp +contextual
  rw [← this]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← orth (ch_mem i) h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring

lemma ch_inj : Function.Injective ch := by
  classical
  intro i k hik
  by_contra hne
  have h := reg_pair (ch_mem k)
  have h2 : ∑ i', deg i' * (if ch i' = ch k then 1500 else 0) = 1500 * deg k := by
    rw [ch_one] at h
    have : ((∑ i', deg i' * (if ch i' = ch k then 1500 else 0) : ℤ) : ℂ) = (1500 * deg k : ℤ) := by
      push_cast
      rw [← h]
    exact_mod_cast this
  have h3 : ∑ i' ∈ {i, k}, deg i' * (if ch i' = ch k then 1500 else 0) ≤
      ∑ i', deg i' * (if ch i' = ch k then 1500 else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i' _ _ => by
      have := deg_pos i'
      split_ifs <;> positivity
  rw [Finset.sum_pair hne, h2] at h3
  simp only [hik, ite_true] at h3
  have := deg_pos i
  omega

lemma irr_eq : irrChars G = Set.range ch := by
  classical
  apply Set.Subset.antisymm
  · intro ψ hψ
    by_contra hn
    have h := reg_pair hψ
    have h0 : ∀ i, ch i ≠ ψ := fun i hi => hn ⟨i, hi⟩
    simp only [h0, ite_false, mul_zero, Finset.sum_const_zero] at h
    have h1 : ψ 1 = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · norm_num at h
      · exact h
    have h2 := orth hψ hψ
    obtain ⟨V, _, rfl⟩ := hψ
    rw [FDRep.char_one, Nat.cast_eq_zero] at h1
    have hs : Subsingleton V := Module.finrank_zero_iff.1 h1
    have h3 : ∀ g, V.character g = 0 := fun g => by
      have : V.ρ g = 0 := LinearMap.ext fun v => Subsingleton.elim _ _
      rw [FDRep.character, this, map_zero]
    simp [h3] at h2
  · rintro _ ⟨i, rfl⟩
    exact ch_mem i

lemma sum_irr (F : (G → ℂ) → ℂ) : ∑ᶠ χ ∈ irrChars G, F χ = ∑ i, F (ch i) := by
  rw [irr_eq, finsum_mem_range ch_inj, finsum_eq_sum_of_fintype]

/-- The character degree sum of `G` is 192. -/
theorem degreeSum_G : degreeSum G = 192 := by
  rw [degreeSum, sum_irr (fun χ => χ 1)]
  simp only [ch_one]
  exact_mod_cast congrArg (Int.cast (R := ℂ)) deg_sum

/-- The character table sum of `G` is 184. -/
theorem tableSum_G : tableSum G = 184 := by
  rw [tableSum, sum_irr (fun χ => ∑ᶠ C : ConjClasses G, χ (Quotient.out C))]
  simp only [ch]
  simp only [fun i => sum_classes (fun j => ph (T (en i) j))]
  have h := congrArg ph T_sum
  rw [map_rsum ph ph_zero ph_add, ph_ofInt] at h
  simp only [map_rsum ph ph_zero ph_add] at h
  rw [h]; norm_num

/-- Conjecture 1.1 of arXiv:2406.06036 is false: the group `G` of order 1500 has character
table sum 184, smaller than its character degree sum 192. -/
theorem solution : ¬ Statement := by
  intro h
  have := (h G).1
  rw [degreeSum_G, tableSum_G] at this
  norm_num at this

end Swarm
