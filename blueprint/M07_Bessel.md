# M07 — Bessel functions and the energy of a ball
Files `Special/BesselIntegral.lean`, `Special/BallEnergy.lean`. Paper: Proposition 3.

## `BesselIntegral.lean`
Series: `J_ν(t) = ∑_k (-1)^k (t/2)^{ν+2k}/(k! Γ(ν+k+1))` (`Complex.hasSum_besselJ`).
* `ofReal_realBesselJ`: every term is real for `ν` real, `t > 0`.
* `abs_realBesselJ_natCast_le_one`: `2πJ_n(t) = ∫_0^{2π}e^{i(nθ - t sin θ)}dθ` (`Complex.integral_exp_mul_sub_mul_sin_mul_I`).
* `realBesselJ_half_sq`, `ν = n/2`. Left: Cauchy product (absolute convergence), coefficient of `(-1)^k(t/2)^{n+2k}`: `∑_{j+l=k}1/(j! l! Γ(ν+j+1)Γ(ν+l+1)) = Γ(ν+k+1)⁻² ∑_{j+l=k} C(ν+k,l)C(ν+k,j) = Γ(ν+k+1)⁻² C(2ν+2k,k) = Γ(n+2k+1)/(Γ(ν+k+1)² k! Γ(n+k+1))`,
  with `C(ν+k,l) = Γ(ν+k+1)/(l! Γ(ν+j+1))` and Chu–Vandermonde for real upper arguments (`Ring.add_choose_eq` in `Mathlib/RingTheory/Binomial.lean`; or Tau Ceti `Hypergeometric/ChuVandermonde`).
  This product is in Tau Ceti: `Complex.hasSum_regularizedHGFun_zero_singleton_mul` (`RegularizedHypergeometric/Basic.lean`) with `a = b = ν+1`, `z = -(t/2)²`, `J_ν(t) = (t/2)^ν 𝐅(;ν+1;-(t/2)²)`: coefficient `(2ν+k+1)_k/(k!Γ(ν+k+1)²)`.
  Right: `J_n(2t cos θ) = ∑_k(-1)^k(t cos θ)^{n+2k}/(k!(n+k)!)`, uniformly convergent in `θ`; `(2/π)∫_0^{π/2}cos^mθ dθ = Γ((m+1)/2)/(√π Γ(m/2+1))` (`integral_sin_cpow_mul_cos_cpow` in `TauCeti/Analysis/SpecialFunctions/Beta/Trigonometric.lean`, with `a = 1/2`, `2b - 1 = m`; compiled). With `m = n+2k` the coefficients agree by the duplication formula
  `Γ((m+1)/2)Γ(m/2+1) = 2^{-m}√π Γ(m+1)` (`Real.Gamma_mul_Gamma_add_half`).
* `integral_realBesselJ_mul_rpow`. Integrable: `|J_n(t)| ≤ C t^n` on `(0,1]` (series), `≤ 1` on `(1,∞)`, and `0 < s < n`.
  (i) For `u > 0`: `∫_0^∞J_n(t)t^{n+1}e^{-ut²}dt = (2u)^{-n-1}e^{-1/(4u)}`: termwise, `∫_0^∞t^{2n+2k+1}e^{-ut²}dt = (n+k)!/(2u^{n+k+1})` (`integral_rpow_mul_exp_neg_mul_sq`-type lemma), `∑_k(1/k!)2^{-n-2k-1}u^{-n-k-1} < ∞` justifies the interchange.
  (ii) `t^{-1-s} = t^{n+1}·t^{-(n+s+2)}` and `t^{-(n+s+2)} = Γ((n+s)/2+1)⁻¹∫_0^∞u^{(n+s)/2}e^{-ut²}du`. Fubini (absolutely convergent: `∫|J_n(t)|t^{-1-s}dt < ∞`) and (i):
  `∫J_n(t)t^{-1-s}dt = Γ((n+s)/2+1)⁻¹2^{-n-1}∫_0^∞u^{(s-n)/2-1}e^{-1/(4u)}du = Γ((n+s)/2+1)⁻¹2^{-n-1}Γ((n-s)/2)4^{(n-s)/2}`, by `t ↦ c²/t` (`c = 1/2`; `integral_exp_neg_sq_div_mul_rpow` of `Potential/Fourier`, imported).
* `integrableOn_realBesselJ_sq`, `integral_realBesselJ_sq`: insert Neumann's formula and use Fubini: `∫_0^{π/2}∫_0^∞|J_d(2t cos θ)|t^{-1-s}dt dθ = ∫_0^{π/2}(2cos θ)^s dθ·∫|J_d(r)|r^{-1-s}dr < ∞` (this gives integrability of `J² t^{-1-s}` too). The value:
  `(2/π)·2^s·(√π/2)Γ((s+1)/2)/Γ(s/2+1)·2^{-1-s}Γ((d-s)/2)/Γ((d+s)/2+1) = Γ((d-s)/2)Γ((s+1)/2)/(2√π Γ(s/2+1)Γ((d+s)/2+1))`, with `∫_0^{π/2}cos^sθ dθ = (√π/2)Γ((s+1)/2)/Γ(s/2+1)` for real `s > -1` (the same lemma, `2b - 1 = s`).
  It is the printed value because `Γ(d+1) = 2^dΓ((d+1)/2)Γ(d/2+1)/√π`.
* `…_eq_hypergeometric`: Gauss's theorem `₂F₁(a,b;c;1) = Γ(c)Γ(c-a-b)/(Γ(c-a)Γ(c-b))` (`TauCeti.ordinaryHypergeometric_one`, complex; pass to real with `ofReal`), `c-a-b = (s+1)/2 > 0`, `c-a = (d+s)/2+1`, `c-b = (d+1)/2`.
The paper takes the integral from tables; this proof (Neumann + Weber) is ours.

## `BallEnergy.lean`
* `integral_norm_sub_rpow_eq_fourier` (the paper: "in distributional sense"). Let `h = 𝟙_K ∈ L¹∩L²`. For `t > 0`, `e^{-t|z|²} = ∫(π/t)^{d/2}e^{-π²|ξ|²/t}e^{2πi⟨z,ξ⟩}dξ` (`fourier_gaussian_innerProductSpace`, inversion or the formula for the Gaussian `e^{-π²|ξ|²/t}`); multiply by `h(x)h(y)`, `z = x-y`, Fubini:
  `∫∫_{K×K}e^{-t|x-y|²}dxdy = ∫(π/t)^{d/2}e^{-π²|ξ|²/t}|𝓕h(ξ)|²dξ`. Multiply by `t^{s/2-1}/Γ(s/2)`, integrate in `t > 0`; everything is `≥ 0`: Tonelli (work with `lintegral`). `∫_0^∞e^{-t r²}t^{s/2-1}dt/Γ(s/2) = r^{-s}` for `r > 0`, and `∫_0^∞(π/t)^{d/2}e^{-π²|ξ|²/t}t^{s/2-1}dt/Γ(s/2) = fourierConst d s·|ξ|^{s-d}` (as in M02).
  The left side is finite (`integrableOn_norm_sub_rpow`, `s < d`), so the right side is integrable.
* `fourier_indicator_ball`: `TauCeti.fourier_radial` with `φ = 𝟙_{[0,r)}`: `𝓕h(ξ) = 2π|ξ|^{1-d/2}∫_0^r J_{d/2-1}(2π|ξ|ρ)ρ^{d/2}dρ`, and `d/dρ[ρ^νJ_ν(aρ)] = aρ^νJ_{ν-1}(aρ)` (`Complex.mul_deriv_besselJ_eq_besselJ_sub_one`, or with `besselJEntire`), `ν = d/2`; `ρ^νJ_ν(aρ) = a^νρ^{2ν}besselJEntire ν (a²ρ²)` and `2ν = d`, a smooth function of `ρ` that vanishes at `0`; this treats `d = 1` (order `-1/2`) too.
* `proposition3`. `|D||Λ| = 1`: `volume_ball_rearrangement` with `V = |Λ|⁻¹`. With `q = d - s`: `fourierConst d s·fourierConst d (d-s) = 1`, so by the first lemma with `d - s` in place of `s`,
  `fourierConst d s ∫∫_{D×D}|x-y|^{s-d} = ∫|𝓕𝟙_D|²|ξ|^{-s}dξ = r^d∫J_{d/2}(2πr|ξ|)²|ξ|^{-d-s}dξ = r^dω_{d-1}∫_0^∞J_{d/2}(2πrρ)²ρ^{-1-s}dρ = r^dω_{d-1}(2πr)^s∫_0^∞J_{d/2}(t)²t^{-1-s}dt` (polar coordinates: `integral_fun_norm_addHaar`).
  `contEnergy = |Λ|²∫∫`, `r^d = d/(|Λ|ω_{d-1})`: the left side of the proposition is `|Λ|^{2-(1-s/d)}·(d/|Λ|)·(2π)^s(d/ω_{d-1})^{s/d}|Λ|^{-s/d}∫ = d(2π(d/ω_{d-1})^{1/d})^s∫`.

## Implementation notes (BesselIntegral)
Differences between the final proof and the text of the section `BesselIntegral.lean`.
* `realBesselJ_half_sq`: the Cauchy product is `Complex.hasSum_regularizedHGFun_zero_singleton_mul`; no Chu–Vandermonde identity is used directly.
* The duplication formula `Γ((n+1)/2)Γ(n/2+1) = n! 2^{-n}√π` is the public lemma `Gamma_half_mul_Gamma_half_add_one`.
* Weber's integral is split along (i) and (ii): `integral_realBesselJ_mul_exp_neg_sq`, then the kernel `weberKernel` with its integrability and its two iterated integrals.
* The value in `integral_realBesselJ_sq` is stated in the printed form, with `Γ(d+1)`, `2^{d+1}` and `Γ((d+1)/2)` (as in `constA`), not in the shorter form.

## Implementation notes (BallEnergy)
* `integral_norm_sub_rpow_eq_fourier`: `|𝓕h(ξ)|²` is written as a double integral over `K × K` and Fubini is applied to Bochner integrals (`lintegral_exp_neg_sq_eq_fourier`); Tonelli is used for the integrals in `t` (`lintegral_norm_sub_rpow_eq_fourier`).
  The Gaussian identity comes from `fourier_gaussian_innerProductSpace`.
* `fourier_indicator_ball`: the antiderivative is `a^{ν-1} ρ^d besselJEntire ν (a²ρ²)` and its derivative follows from `besselJEntire_eq_mul_sub_mul` (`hasDerivAt_pow_mul_besselJEntire`, `integral_besselJ_mul_rpow_half`).
* New public lemmas: `sphereArea_pos`, `fourierConst_pos`, `contEnergy_dualMeasure`.
