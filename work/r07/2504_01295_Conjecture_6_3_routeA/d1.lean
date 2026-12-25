import Mathlib
namespace Swarm
open Matrix

def pc (x : ℕ) : ℕ := x%2 + x/2%2 + x/4%2 + x/8%2 + x/16%2 + x/32%2
def chi (i k : ℕ) : ℤ := if pc (i &&& k) % 2 = 0 then 1 else -1
def lsum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => lsum n f + f n
theorem lsum_eq (n : ℕ) (f : ℕ → ℤ) : lsum n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [lsum]
  | succ n ih => rw [lsum, ih, Fin.sum_univ_castSucc]; simp
def fw (x : ℕ) : ℤ := if pc x = 4 then 1 else if pc x = 6 then -1 else 0
def fv (x : ℕ) : ℤ := if pc x = 4 then 1 else if pc x = 6 then 1 else 0
def fh (x : ℕ) : ℤ := if pc x = 1 then 1 else if pc x = 6 then -1 else 0
def fb (x : ℕ) : ℤ := if pc x = 1 then 1 else if pc x = 6 then 1 else 0
def ev (f : ℕ → ℤ) (k : ℕ) : ℤ := lsum 64 fun x => f x * chi x k
theorem chk0 : ∀ k < 64, ∀ i < 64, lsum 64 (fun j => chi i j * chi j k) = if i = k then 64 else 0 := by
  decide +kernel
theorem chkw : ∀ k < 64, ∀ i < 64, lsum 64 (fun j => fw (i ^^^ j) * chi j k) = chi i k * ev fw k := by
  decide +kernel
theorem mw : (Finset.univ.val.map fun k : Fin 64 => ev fw k) =
  Multiset.replicate 2 14 + Multiset.replicate 20 4 + Multiset.replicate 30 (-2) + Multiset.replicate 12 (-4) := by
  decide +kernel
end Swarm
