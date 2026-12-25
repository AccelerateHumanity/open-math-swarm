import Mathlib
namespace Swarm
/-- A Boolean as an integer. -/
def bi (b : Bool) : ℤ := cond b 1 0
/-- A function of the number of true values among three Booleans. -/
def tv (a b c d : ℤ) (p q r : Bool) : ℤ :=
  cond p (cond q (cond r d c) (cond r c b)) (cond q (cond r c b) (cond r b a))
/-- `(p - q) (a + b r)`. -/
def sd (a b : ℤ) (p q r : Bool) : ℤ := (bi p - bi q) * (a + b * bi r)
/-- The functions whose squares enter the certificate. -/
def gs : Fin 16 → Bool → Bool → Bool → Bool → ℤ := ![
  fun s p q r => cond s 0 (tv (1433) (796) (23) (-1396) p q r),
  fun s p q r => cond s 0 (tv (0) (1716504) (-1773733) (1617065) p q r),
  fun s p q r => cond s 0 (tv (0) (0) (6156847) (-4331795) p q r),
  fun s p q r => cond s 0 (tv (0) (0) (0) (1) p q r),
  fun s p q r => cond s (sd (5261) (-1668) p q r) 0,
  fun s p q r => cond s (sd (5261) (-1668) q r p) 0,
  fun s p q r => cond s (sd (5261) (-1668) p r q) 0,
  fun s p q r => cond s (sd (0) (1) p q r) 0,
  fun s p q r => cond s (sd (0) (1) q r p) 0,
  fun s p q r => cond s (sd (0) (1) p r q) 0,
  fun s p q r => cond s 0 (sd (184) (-91) p q r),
  fun s p q r => cond s 0 (sd (184) (-91) q r p),
  fun s p q r => cond s 0 (sd (184) (-91) p r q),
  fun s p q r => cond s 0 (sd (0) (1) p q r),
  fun s p q r => cond s 0 (sd (0) (1) q r p),
  fun s p q r => cond s 0 (sd (0) (1) p r q)]
/-- The weights of the squares. -/
def ws : Fin 16 → ℕ := ![111199152835387536, 64782344134, 15078026, 588635595495785089032, 5048101945546168, 5048101945546168, 5048101945546168, 83939839150541681504, 83939839150541681504, 83939839150541681504, 721686530856477985, 721686530856477985, 721686530856477985, 105510570811217081407, 105510570811217081407, 105510570811217081407]
/-- The weighted sum of products. -/
def th (s p q r p' q' r' : Bool) : ℤ := 111199152835387536 * ((fun s p q r => cond s 0 (tv (1433) (796) (23) (-1396) p q r)) s p q r * (fun s p q r => cond s 0 (tv (1433) (796) (23) (-1396) p q r)) s p' q' r') + 64782344134 * ((fun s p q r => cond s 0 (tv (0) (1716504) (-1773733) (1617065) p q r)) s p q r * (fun s p q r => cond s 0 (tv (0) (1716504) (-1773733) (1617065) p q r)) s p' q' r') + 15078026 * ((fun s p q r => cond s 0 (tv (0) (0) (6156847) (-4331795) p q r)) s p q r * (fun s p q r => cond s 0 (tv (0) (0) (6156847) (-4331795) p q r)) s p' q' r') + 588635595495785089032 * ((fun s p q r => cond s 0 (tv (0) (0) (0) (1) p q r)) s p q r * (fun s p q r => cond s 0 (tv (0) (0) (0) (1) p q r)) s p' q' r') + 5048101945546168 * ((fun s p q r => cond s (sd (5261) (-1668) p q r) 0) s p q r * (fun s p q r => cond s (sd (5261) (-1668) p q r) 0) s p' q' r') + 5048101945546168 * ((fun s p q r => cond s (sd (5261) (-1668) q r p) 0) s p q r * (fun s p q r => cond s (sd (5261) (-1668) q r p) 0) s p' q' r') + 5048101945546168 * ((fun s p q r => cond s (sd (5261) (-1668) p r q) 0) s p q r * (fun s p q r => cond s (sd (5261) (-1668) p r q) 0) s p' q' r') + 83939839150541681504 * ((fun s p q r => cond s (sd (0) (1) p q r) 0) s p q r * (fun s p q r => cond s (sd (0) (1) p q r) 0) s p' q' r') + 83939839150541681504 * ((fun s p q r => cond s (sd (0) (1) q r p) 0) s p q r * (fun s p q r => cond s (sd (0) (1) q r p) 0) s p' q' r') + 83939839150541681504 * ((fun s p q r => cond s (sd (0) (1) p r q) 0) s p q r * (fun s p q r => cond s (sd (0) (1) p r q) 0) s p' q' r') + 721686530856477985 * ((fun s p q r => cond s 0 (sd (184) (-91) p q r)) s p q r * (fun s p q r => cond s 0 (sd (184) (-91) p q r)) s p' q' r') + 721686530856477985 * ((fun s p q r => cond s 0 (sd (184) (-91) q r p)) s p q r * (fun s p q r => cond s 0 (sd (184) (-91) q r p)) s p' q' r') + 721686530856477985 * ((fun s p q r => cond s 0 (sd (184) (-91) p r q)) s p q r * (fun s p q r => cond s 0 (sd (184) (-91) p r q)) s p' q' r') + 105510570811217081407 * ((fun s p q r => cond s 0 (sd (0) (1) p q r)) s p q r * (fun s p q r => cond s 0 (sd (0) (1) p q r)) s p' q' r') + 105510570811217081407 * ((fun s p q r => cond s 0 (sd (0) (1) q r p)) s p q r * (fun s p q r => cond s 0 (sd (0) (1) q r p)) s p' q' r') + 105510570811217081407 * ((fun s p q r => cond s 0 (sd (0) (1) p r q)) s p q r * (fun s p q r => cond s 0 (sd (0) (1) p r q)) s p' q' r')
lemma th_eq (s p q r p' q' r' : Bool) :
    th s p q r p' q' r' = ∑ k, (ws k : ℤ) * (gs k s p q r * gs k s p' q' r') := by
  revert s p q r p' q' r'; decide +kernel

/-- The finite check: the certificate inequality for all 3-graphs on five vertices without `K₄`. -/
lemma cert : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, (b0 && b1 && b3 && b6) = false → (b0 && b2 && b4 && b7) = false → (b1 && b2 && b5 && b8) = false → (b3 && b4 && b5 && b9) = false → (b6 && b7 && b8 && b9) = false →
    th b0 b1 b3 b6 b2 b4 b7 + th b1 b0 b3 b6 b2 b5 b8 + th b2 b0 b4 b7 b1 b5 b8 + th b3 b0 b1 b6 b4 b5 b9 + th b4 b0 b2 b7 b3 b5 b9 + th b5 b1 b2 b8 b3 b4 b9 + th b6 b0 b1 b3 b7 b8 b9 + th b7 b0 b2 b4 b6 b8 b9 + th b8 b1 b2 b5 b6 b7 b9 + th b9 b3 b4 b5 b6 b7 b8
      ≤ 398370965032775847720000 * (bi (!b0) + bi (!b1) + bi (!b2) + bi (!b3) + bi (!b4) + bi (!b5) + bi (!b6) + bi (!b7) + bi (!b8) + bi (!b9)) - 1697060311039625111287200 := by
  decide +kernel
end Swarm
