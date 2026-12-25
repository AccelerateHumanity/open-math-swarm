s=open('draft.lean').read()
s=s.replace("  off_diagonal := by decide\n","  off_diagonal := by\n    intro i j h\n    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide\n")
s=s.replace("nlinarith [sq_nonneg (2 * z - y), mul_pos hx (neg_pos.2 hy)]","nlinarith [sq_nonneg (z - y), mul_pos hx (neg_pos.2 hy), sq_nonneg x]")
s=s.replace("nlinarith [sq_nonneg (2 * z - y), mul_pos (neg_pos.2 hx) hy]","nlinarith [sq_nonneg (z - y), mul_pos (neg_pos.2 hx) hy, sq_nonneg x]")
a=s.index("lemma liftable"); b=s.index("lemma rho_word")
s=s[:a]+'''/-- The simple reflections as elements of the monoid of self-maps. -/
def gZ (i : Fin 3) : Function.End (ℤ × ℤ × ℤ) := sZ i

lemma gZ_mul (i j : Fin 3) (v) : (gZ i * gZ j) v = sZ i (sZ j v) := rfl

lemma liftable : M₀.IsLiftable gZ := by
  intro i j
  have h2 (g : Function.End (ℤ × ℤ × ℤ)) (h : ∀ v, g (g v) = v) : g ^ 2 = 1 := by
    rw [pow_two]; funext v; exact h v
  have h1 (i : Fin 3) : (gZ i * gZ i) ^ 1 = 1 := by
    rw [pow_one]; funext v; exact sZ_sZ i v
  fin_cases i <;> fin_cases j
  · exact h1 0
  · exact pow_zero _
  · refine h2 _ fun v => ?_
    simp only [gZ_mul]; obtain ⟨x, y, z⟩ := v; simp [sZ]
  · exact pow_zero _
  · exact h1 1
  · exact pow_zero _
  · refine h2 _ fun v => ?_
    simp only [gZ_mul]; obtain ⟨x, y, z⟩ := v; simp [sZ]
  · exact pow_zero _
  · exact h1 2

/-- The action on integer vectors. -/
def rho : M₀.Group →* Function.End (ℤ × ℤ × ℤ) := cs₀.lift ⟨gZ, liftable⟩

'''+s[b:]
s=s.replace("lift_apply_simple liftable i\n    rw [this]; rfl","lift_apply_simple liftable i\n    rw [this]; rfl")
# pair cases
a=s.index("  rcases hxy with rfl | rfl"); b=s.index("end Swarm")
R=[(1,0,0),(0,0,1),(2,1,2),(20,12,21),(21,12,20)]
from math import gcd
from itertools import product
names="XYZ"
def ip(x,y): return 2*sum(a*b for a,b in zip(x,y))-2*(x[0]*y[1]+x[1]*y[0]+x[1]*y[2]+x[2]*y[1])
out="  rcases hxy with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl\n"
def combo(x,y,target):
    # integer c with c.x=target[0], c.y=target[1]
    best=None
    for c in product(range(-45,46),repeat=3):
        if sum(a*b for a,b in zip(c,x))==target[0] and sum(a*b for a,b in zip(c,y))==target[1]:
            k=sum(map(abs,c))
            if best is None or k<best[0]: best=(k,c)
    return best and best[1]
for x in R:
    for y in R:
        if x==y: out+="  · exact same rfl\n"; continue
        d=0
        for i in range(3):
            for j in range(i): d=gcd(d,x[i]*y[j]-x[j]*y[i])
        k=ip(x,y); assert d*d<k+2,(x,y,d,k)
        m=combo(x,y,(d,0)); n=combo(x,y,(0,d))
        f=lambda c:"("+" + ".join(f"({a}) * {t}" for a,t in zip(c,names))+")"
        out+=f"""  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq {k} {d} (by norm_num) {f(m)} {f(n)} ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
"""
s=s[:a]+out+'''
lemma A₀_closed : TwoClosed M₀ A₀ := by
  rintro α ⟨x, hx, rfl⟩ β ⟨y, hy, rfl⟩ p q hp hq h
  obtain ⟨v, hv, hn⟩ := root_int h
  rw [hv]
  rcases pair x y hx hy p q hp hq v hn hv with h | h
  · exact ⟨x, hx, h⟩
  · exact ⟨y, hy, h⟩

lemma beta_not_mem : toR (12, 7, 12) ∉ A₀ := by
  rintro ⟨v, hv, h⟩
  have h1 := congrFun h 1
  simp only [AZ, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> norm_num [toR] at h1

/-! ### The increasing path -/

local notation "a" => cs₀.simple 0
local notation "b" => cs₀.simple 1
local notation "c" => cs₀.simple 2

lemma aa : a * a = 1 := cs₀.simple_mul_simple_self 0
lemma bb : b * b = 1 := cs₀.simple_mul_simple_self 1
lemma cc : c * c = 1 := cs₀.simple_mul_simple_self 2
lemma ca : c * a = a * c := by
  have h : (a * c) ^ 2 = 1 := cs₀.simple_mul_simple_pow 0 2
  rw [pow_two] at h
  have h' : a * c = (a * c)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [h', mul_inv_rev, cs₀.inv_simple, cs₀.inv_simple]
lemma aa' (x) : a * (a * x) = x := by rw [← mul_assoc, aa, one_mul]
lemma bb' (x) : b * (b * x) = x := by rw [← mul_assoc, bb, one_mul]
lemma cc' (x) : c * (c * x) = x := by rw [← mul_assoc, cc, one_mul]
lemma ca' (x) : c * (a * x) = a * (c * x) := by rw [← mul_assoc, ca, mul_assoc]

/-- The reflection of the root `ω α_i`. -/
def rfl' (ω : List (Fin 3)) (i : Fin 3) : M₀.Group :=
  cs₀.wordProd ω * cs₀.simple i * (cs₀.wordProd ω)⁻¹

lemma rootRefl (ω : List (Fin 3)) (i : Fin 3) (v) (h : aZ ω (eZ i) = v) :
    RootRefl cs₀ (toR v) (rfl' ω i) := ⟨ω, i, by rw [← h, root_word], rfl⟩

lemma p1 : rfl' [] 2 = cs₀.wordProd [2] := by simp [rfl', CoxeterSystem.wordProd]
lemma p2 : rfl' [] 2 * rfl' [] 0 = cs₀.wordProd [2, 0] := by simp [rfl', CoxeterSystem.wordProd]
lemma p3 : rfl' [] 2 * (rfl' [] 0 * rfl' [0, 2] 1) = cs₀.wordProd [1, 0, 2] := by
  simp [rfl', CoxeterSystem.wordProd, mul_assoc, aa', bb', cc', ca', aa, bb, cc, ca]
lemma p4 : rfl' [] 2 * (rfl' [] 0 * (rfl' [0, 2] 1 * rfl' [0, 2, 1, 0, 2, 1] 2)) =
    cs₀.wordProd [0, 2, 1, 2, 1, 0, 2, 1, 0, 2] := by
  simp [rfl', CoxeterSystem.wordProd, mul_assoc, aa', bb', cc', ca', aa, bb, cc, ca]
lemma p5 : rfl' [] 2 * (rfl' [] 0 * (rfl' [0, 2] 1 * (rfl' [0, 2, 1, 0, 2, 1] 2 *
    rfl' [0, 2, 1, 0, 2, 1] 0))) = cs₀.wordProd [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2] := by
  simp [rfl', CoxeterSystem.wordProd, mul_assoc, aa', bb', cc', ca', aa, bb, cc, ca]
lemma p6 : rfl' [0, 2, 1, 0, 2] 1 = cs₀.wordProd [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2] := by
  simp [rfl', CoxeterSystem.wordProd, mul_assoc, aa', bb', cc', ca', aa, bb, cc, ca]

/-- The path. -/
def L₀ : List M₀.Group :=
  [rfl' [] 2, rfl' [] 0, rfl' [0, 2] 1, rfl' [0, 2, 1, 0, 2, 1] 2, rfl' [0, 2, 1, 0, 2, 1] 0]

lemma path_increasing : ∀ r < L₀.length,
    cs₀.length (L₀.take r).prod < cs₀.length (L₀.take (r + 1)).prod := by
  have u1 := cs₀.length_wordProd_le [2]
  have u2 := cs₀.length_wordProd_le [2, 0]
  have u3 := cs₀.length_wordProd_le [1, 0, 2]
  have u4 := cs₀.length_wordProd_le [0, 2, 1, 2, 1, 0, 2, 1, 0, 2]
  have l1 := card_le_length [2] {(0, 0, 1)} (by decide)
  have l2 := card_le_length [2, 0] {(0, 0, 1), (1, 0, 0)} (by decide)
  have l3 := card_le_length [1, 0, 2] {(2, 1, 2), (1, 0, 0), (0, 0, 1)} (by decide)
  have l4 := card_le_length [0, 2, 1, 2, 1, 0, 2, 1, 0, 2]
    {(77, 46, 80), (36, 22, 39), (28, 17, 30), (20, 12, 21), (12, 7, 12), (3, 2, 4), (4, 2, 3),
      (2, 1, 2), (1, 0, 0), (0, 0, 1)} (by decide)
  have l5 := card_le_length [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2]
    {(119, 70, 120), (120, 70, 119), (70, 41, 70), (21, 12, 20), (20, 12, 21), (12, 7, 12),
      (3, 2, 4), (4, 2, 3), (2, 1, 2), (1, 0, 0), (0, 0, 1)} (by decide)
  simp only [List.length_cons, List.length_nil] at u1 u2 u3 u4
  replace l1 : 1 ≤ _ := l1
  replace l2 : 2 ≤ _ := l2
  replace l3 : 3 ≤ _ := l3
  replace l4 : 10 ≤ _ := l4
  replace l5 : 11 ≤ _ := l5
  intro r hr
  have hr' : r < 5 := hr
  interval_cases r <;>
    simp only [L₀, List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one,
      p2, p3, p4, p5, cs₀.length_one, zero_add] <;> (try rw [p1]) <;> omega

/-- Conjecture 4.1 fails, in the infinite right-angled Coxeter group `(C₂ × C₂) * C₂`. -/
theorem solution : ¬ Statement := by
  intro H
  have hb : toR (12, 7, 12) ∈ bruhatPreclosure cs₀ A₀ := by
    refine ⟨word_pos [0, 2, 1, 0, 2] 1 (by decide), L₀, ?_, ?_, path_increasing⟩
    · intro t ht
      simp only [L₀, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, ⟨(0, 0, 1), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
      · exact ⟨_, ⟨(1, 0, 0), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
      · exact ⟨_, ⟨(2, 1, 2), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
      · exact ⟨_, ⟨(20, 12, 21), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
      · exact ⟨_, ⟨(21, 12, 20), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
    · have : L₀.prod = rfl' [0, 2, 1, 0, 2] 1 := by
        rw [p6, ← p5]; simp [L₀]
      rw [this]
      exact rootRefl _ _ _ (by decide)
  exact beta_not_mem (H (Fin 3) M₀ M₀.Group cs₀ A₀ A₀_sub hb A₀ ⟨A₀_sub, A₀_closed, subset_rfl⟩)

'''+s[b:]
open('draft.lean','w').write(s)
