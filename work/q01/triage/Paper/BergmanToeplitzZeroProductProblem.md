# Zero products of Bergman-space Toeplitz operators: a partial result for parabolic-periodic symbols

Target: `BergmanToeplitzZeroProductProblem.bergman_toeplitz_zero_product_problem`

```lean
∀ f g : ℂ → ℂ, MemLp f ⊤ diskAreaMeasure → MemLp g ⊤ diskAreaMeasure →
  (∀ h, IsInBergmanSpace h → ∀ z ∈ unitDisk, bergmanToeplitz f (bergmanToeplitz g h) z = 0) →
    f =ᵐ[diskAreaMeasure] 0 ∨ g =ᵐ[diskAreaMeasure] 0
```

**The target remains open.** Nothing below proves or refutes it.

## Formalization
No flaw found. The measure is normalized area on the open disc; for `h` in A^2 and bounded symbols every
integrand is integrable (the kernel is bounded in `w` for fixed `z` in the disc), so no junk value
occurs, and `T_g h` is again in A^2. Values of f, g, h off the disc play no role.

## Partial result
Let H = {x+iy : y>0}. A conformal map H -> D carries Bergman Toeplitz operators to Bergman Toeplitz
operators, with symbols composed with the map. Translation by a real number corresponds to a parabolic
automorphism of D, so the hypothesis "invariant under a nontrivial parabolic automorphism" becomes
(after a real dilation of H,
replacing the automorphism by its inverse if necessary) "2π-periodic in x".

**Theorem.** Let f, g be bounded on H, both 2π-periodic in x, with Fourier expansions
f = Σ_s f_s(y) e^{isx}, g = Σ_s g_s(y) e^{isx}. If T_f T_g = 0 on A^2(H), then
f_s = 0 a.e. for every s ≥ 1, or g_{-s} = 0 a.e. for every s ≥ 1.

**Corollary.** If moreover f and g are real-valued, then f = 0 a.e. or g = 0 a.e.

### Proof
1. *Fibres.* By Paley-Wiener, h(z) = ∫_0^∞ ĥ(t) e^{itz} dt, with ‖h‖² = 2π∫|ĥ(t)|² dt/(2t).
   Put Φ^f_s(a) = ∫_0^∞ f_s(y) e^{-ay} dy for Re a > 0. Computing <f h, k> for ĥ, k̂ of compact support
   in (0,∞) (only finitely many s contribute) gives
   (T_f h)^(t') = 2t' Σ_s Φ^f_s(t+t') ĥ(t), t = t'-s > 0. (For f = 1 this is the identity.)
   So T_f splits over the fibres t ∈ θ+{0,1,2,...}, 0<θ<1. With t_j = θ+j, testing T_f T_g = 0 against
   functions supported near t_k and t_i gives, for almost every θ in (0,1) and all i,k ≥ 0,

   (1)  S_{ik}(θ) := Σ_{j≥0} Φ^f_{i-j}(t_i+t_j) · 2t_j · Φ^g_{j-k}(t_j+t_k) = 0.

2. *Analyticity.* Let θ be complex with Re(t_i+t_0) > 0 and Re(t_k+t_0) > 0. Cauchy-Schwarz gives
   |Φ^f_{i-j}(t_i+t_j)|² ≤ ∫|f_{i-j}(y)|² e^{-Re(t_i+t_j)y} dy / Re(t_i+t_j). Since
   |2t_j|/Re(t_i+t_j) is bounded in j (locally uniformly in θ), since
   e^{-Re(t_i+t_j)y} ≤ e^{-Re(t_i+t_0)y}, and since Σ_s |f_s(y)|² ≤ ‖f‖_∞² (Parseval),
   Σ_j |2t_j| |Φ^f_{i-j}(t_i+t_j)|² ≤ C‖f‖_∞²/Re(t_i+t_0), locally uniformly; the same holds for g.
   By Cauchy-Schwarz in j, (1) converges absolutely with locally bounded sums of absolute values, so
   S_{ik} is analytic on the connected region Re θ > -min(i,k)/2 (Vitali). It vanishes on (0,1), hence
   on the whole region.

3. *Crossing θ = 0.* Take i,k ≥ 1 and real θ in (-1/2, 0). Then S_{ik}(θ) = 0 by step 2. Now
   θ' = θ+1 lies in (1/2,1), and t_{j+1}(θ) = t_j(θ'). So (1) for θ' and the indices i-1, k-1 says that
   the sum over j ≥ 1 alone in S_{ik}(θ) is 0. Subtracting leaves the term j = 0:

   (2)  Φ^f_i(2θ+i) · 2θ · Φ^g_{-k}(2θ+k) = 0,   -1/2 < θ < 0.

   Both Φ factors are analytic in θ and 2θ ≠ 0, so for each pair i,k ≥ 1 one of the two functions
   vanishes identically; by uniqueness of the Laplace transform f_i = 0 or g_{-k} = 0 a.e.
   If some f_i ≠ 0 with i ≥ 1, then g_{-k} = 0 for all k ≥ 1. This is the theorem.

4. *Corollary.* If f_s = 0 for all s ≥ 1 and f is real, then f_{-s} = conj(f_s) = 0, so f = f_0(y), and T_f
   is multiplication of ĥ by m(t) = 2tΦ^f_0(2t), analytic for t > 0. If f ≠ 0 then m ≠ 0 almost everywhere,
   so T_f is injective, so T_g = 0, so every Φ^g_s = 0 and g = 0. In the other case g = g_0(y); if g ≠ 0
   then T_g is a multiplication operator with dense range, so T_f = 0 and f = 0. ∎

## What is not covered
- For complex periodic symbols the one-sided cases left by the theorem are not settled here.
- For general symbols on the disc there is no continuous fibre parameter θ. Step 3 has no analogue, and I
  have no approach to the full statement.

## How it was checked
By hand, line by line. No Lean proof and no numerical test.

## Literature (search extracts and abstracts only; no paper was opened)
- Ahern-Čučković 2001: two bounded harmonic symbols; also one radial symbol.
- T. Le, arXiv 0712.0167: all but possibly one symbol radial.
- Qin-Liu-Huang, arXiv 2612.14363 (2026): T_f T_g of finite rank only trivially when one of the symbols has a
  finite angular Fourier expansion.
- arXiv 2610.26139 and 2610.30209 (2026): harmonic symbols; the first is quoted as saying that the
  general question on the disc is unknown.
- arXiv 2609.20555 (2026): Fock space.
The searches showed no resolution of the general disc problem and no earlier version of the statement above.
That does not establish that the partial result is new.
