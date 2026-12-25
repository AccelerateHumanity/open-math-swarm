
/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `g = (g_1, …, g_d)` is the weak gradient of `ψ : ℝ^d → ℂ`: all functions are locally
integrable and `∫ (∂_i φ) ψ = - ∫ φ g_i` for all real test functions `φ ∈ C_c^∞(ℝ^d)`. -/
def IsWeakGrad {d : ℕ} (ψ : E d → ℂ) (g : Fin d → E d → ℂ) : Prop :=
  LocallyIntegrable ψ ∧ ∀ i, LocallyIntegrable (g i) ∧
    ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ x
        = - ∫ x, ((φ x : ℝ) : ℂ) * g i x

/-- The Sobolev-Slobodeckij seminorm of order `σ ∈ (0,1)`, that is, the `L^p(ℝ^d × ℝ^d)` norm of
`|f x - f y| / |x - y| ^ (d/p + σ)`. For `p = ∞` this is the Hölder seminorm: then
`p.toReal = 0`, and `d / 0 = 0` in Lean. By convention it is `0` for `σ = 0`. -/
noncomputable def slobodeckij {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) (f : E d → ℂ) : ℝ≥0∞ :=
  if σ = 0 then 0 else
    eLpNorm (fun z : E d × E d => ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / p.toReal + σ))
      p (volume.prod volume)

/-- The norm of `W^{m+σ,p}(ℝ^d; ℂ)`, `m ∈ ℕ`, `σ ∈ [0,1)`, with value `∞` if the function is not
in the space: the `L^p` norms of all weak derivatives of order at most `m`, plus the seminorms of
order `σ` of those of order `m`. The weak gradient is unique a.e.; if there is none, the infimum
is `∞`. (`eLpNorm` is `∞` for functions that are not a.e. strongly measurable.) -/
noncomputable def sobolevNormAux {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) : ℕ → (E d → ℂ) → ℝ≥0∞
  | 0, f => eLpNorm f p volume + slobodeckij σ p f
  | m + 1, f => eLpNorm f p volume +
      ⨅ (g : Fin d → E d → ℂ) (_ : IsWeakGrad f g), ∑ i, sobolevNormAux σ p m (g i)

/-- The norm of `W^{s,p}(ℝ^d; ℂ)` for real `s ≥ 0`: Sobolev space for integer `s`,
Sobolev-Slobodeckij space for non-integer `s`; `W^{0,p} = L^p`. -/
noncomputable def sobolevNorm {d : ℕ} (s : ℝ) (p : ℝ≥0∞) (f : E d → ℂ) : ℝ≥0∞ :=
  sobolevNormAux (Int.fract s) p ⌊s⌋₊ f

/-- The `i`-th component of the phase-corrected gradient `conj ψ ∇ψ / |ψ|`, equal to `0` on
`{ψ = 0}`, where `g` is a weak gradient of `ψ`. -/
noncomputable def phaseGrad {d : ℕ} (ψ : E d → ℂ) (g : Fin d → E d → ℂ) (i : Fin d) :
    E d → ℂ :=
  fun x => if ψ x = 0 then 0 else (starRingEnd ℂ) (ψ x) * g i x / (‖ψ x‖ : ℂ)

/-- The phase-corrected gradient `ψ ↦ conj ψ ∇ψ / |ψ|` maps `W^{s,p}(ℝ^d; ℂ)` into
`W^{s-1,p}(ℝ^d; ℂ^d)` and is continuous: if `ψ_n → ψ` in `W^{s,p}`, then the phase-corrected
gradients converge in `W^{s-1,p}` (componentwise). These spaces are normed, so continuity is the
same as sequential continuity. -/
def PhaseGradContinuous (d : ℕ) (s : ℝ) (p : ℝ≥0∞) : Prop :=
  (∀ (ψ : E d → ℂ) (g : Fin d → E d → ℂ), IsWeakGrad ψ g → sobolevNorm s p ψ < ∞ →
    ∀ i, sobolevNorm (s - 1) p (phaseGrad ψ g i) < ∞) ∧
  ∀ (ψ : E d → ℂ) (g : Fin d → E d → ℂ) (ψn : ℕ → E d → ℂ) (gn : ℕ → Fin d → E d → ℂ),
    IsWeakGrad ψ g → (∀ n, IsWeakGrad (ψn n) (gn n)) →
    sobolevNorm s p ψ < ∞ → (∀ n, sobolevNorm s p (ψn n) < ∞) →
    Tendsto (fun n => sobolevNorm s p (ψn n - ψ)) atTop (𝓝 0) →
    ∀ i, Tendsto (fun n => sobolevNorm (s - 1) p (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i))
      atTop (𝓝 0)

/-- Answer to Problem 2 of arXiv:2610.35584 (Hientzsch, Scandone, Wegner), "Identify the optimal
range of parameters `d ∈ ℕ⁺`, `s ≥ 1`, and `p ∈ [1,∞]`, such that the nonlinear operator
`ψ ↦ ∇_∘ ψ` is continuous from `W^{s,p}(ℝ^d; ℂ)` into `W^{s-1,p}(ℝ^d; ℂ^d)`": for all `d ≥ 1`,
`s ≥ 1`, `p ∈ [1,∞]` it is continuous if and only if `p < ∞` and `s < 1 + 1/p`. -/
def Statement : Prop :=
  ∀ (d : ℕ) (s : ℝ) (p : ℝ≥0∞), 1 ≤ d → 1 ≤ s → 1 ≤ p →
    (PhaseGradContinuous d s p ↔ p ≠ ∞ ∧ s < 1 + 1 / p.toReal)
