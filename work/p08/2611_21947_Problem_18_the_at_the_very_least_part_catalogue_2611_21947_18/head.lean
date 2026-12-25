/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body in `ℝⁿ`: a compact convex set with nonempty interior. -/
structure IsConvexBody {n : ℕ} (K : Set (E n)) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  interior_nonempty : (interior K).Nonempty

/-- An `n`-dimensional simplex in `ℝⁿ`: the convex hull of `n + 1` affinely independent points. -/
def IsSimplex {n : ℕ} (T : Set (E n)) : Prop :=
  ∃ v : Fin (n + 1) → E n, AffineIndependent ℝ v ∧ T = convexHull ℝ (Set.range v)

/-- The centroid (barycentre) `cen(K)`: the average of `x` over `K` for Lebesgue measure. -/
noncomputable def cen {n : ℕ} (K : Set (E n)) : E n := ⨍ x in K, x

/-- The centroid Banach-Mazur distance (Definition 6 of arXiv:2611.21947):
`d^cen(C, D) = inf {λ : C ⊆ a(D) ⊆ h(C), cen(C) = cen(a(D)) = cen(h(C))}`, over the invertible
affine maps `a` and the homotheties `h` of positive ratio `λ` (with arbitrary centre `c`). -/
noncomputable def dcen {n : ℕ} (C D : Set (E n)) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (c : E n),
    C ⊆ a '' D ∧ a '' D ⊆ AffineMap.homothety c l '' C ∧
    cen C = cen (a '' D) ∧ cen (a '' D) = cen (AffineMap.homothety c l '' C)}

/-- arXiv:2611.21947, Problem 18, the "at the very least" part, for `n = 3`: "For `n = 3` [...]
determine `max_C d^cen(C, T)` and `max_{C, D} d^cen(C, D)`. At the very least, find instances for
which these quantities are strictly larger than `n`." Here `T` is a simplex. The first clause
gives a convex body `C` in `ℝ³` with `d^cen(C, T) > 3` for every simplex `T`, the second one a
pair of convex bodies `C, D` in `ℝ³` with `d^cen(C, D) > 3`. -/
def Statement : Prop :=
  (∃ C : Set (E 3), IsConvexBody C ∧ ∀ T : Set (E 3), IsSimplex T → (3 : ℝ) < dcen C T) ∧
  (∃ C D : Set (E 3), IsConvexBody C ∧ IsConvexBody D ∧ (3 : ℝ) < dcen C D)

