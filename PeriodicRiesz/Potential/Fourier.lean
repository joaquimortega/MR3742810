/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Basic

/-!
# The Fourier coefficients of the periodic Riesz potential

The computation in the proof of Theorem 1: the integrals of `F_{s,Λ}(u) e^{2πi⟨u, η⟩}` over the
torus, `η ∈ Λ^*`, for `0 < s < d`. The case `η = 0` is the formula before (3).
-/

public section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal Real

namespace PeriodicRiesz

variable {d : ℕ}

/-- `∫_0^∞ e^{-c²/t} t^α dt = c^{2α+2} Γ(-α-1)` for `α < -1` and `c > 0`. -/
theorem integral_exp_neg_sq_div_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : α < -1) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(c ^ 2 / t)) * t ^ α) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(c ^ 2 / t)) * t ^ α =
        c ^ (2 * α + 2) * Real.Gamma (-α - 1) := by
  sorry

/-- `∫_1^∞ (π/t)^{d/2} t^{s/2-1} dt = 2π^{d/2} / (d - s)` for `s < d`. -/
theorem integral_pi_div_rpow_mul_rpow {s : ℝ} (hsd : s < d) :
    ∫ t in Ioi (1 : ℝ), (π / t) ^ ((d : ℝ) / 2) * t ^ (s / 2 - 1) =
      2 * π ^ ((d : ℝ) / 2) / (d - s) := by
  sorry

variable (b : Basis (Fin d) ℝ (Euc d)) {s : ℝ}

/-- `F_{s,Λ}` is integrable on the torus for `0 < s < d`. -/
theorem integrable_periodicRiesz (hs : 0 < s) (hsd : s < d) :
    Integrable (periodicRiesz (latticeOf b) s) (torusMeasure b) := by
  sorry

/-- `∫_Ω F_{s,Λ} dμ = 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))`. -/
theorem integral_periodicRiesz (hs : 0 < s) (hsd : s < d) :
    ∫ u, periodicRiesz (latticeOf b) s u ∂torusMeasure b = meanConst (latticeOf b) s := by
  sorry

/-- `∫_{Ω²} F_{s,Λ}(u - v) dμ(u) dμ(v) = 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))`. -/
theorem integral_integral_periodicRiesz_sub (hs : 0 < s) (hsd : s < d) :
    ∫ u, ∫ v, periodicRiesz (latticeOf b) s (u - v) ∂torusMeasure b ∂torusMeasure b =
      meanConst (latticeOf b) s := by
  sorry

/-- For `η ∈ Λ^* \ {0}`, `∫_Ω F_{s,Λ}(u) e^{2πi⟨u, η⟩} dμ(u) = π^{s-d/2} Γ((d-s)/2) / (Γ(s/2) |Λ|)
|η|^{s-d}`. -/
theorem integral_periodicRiesz_mul_exp (hs : 0 < s) (hsd : s < d) {η : Euc d}
    (hη : η ∈ dualLattice (latticeOf b)) (hη0 : η ≠ 0) :
    ∫ u, periodicRiesz (latticeOf b) s u * Complex.exp (2 * π * Complex.I * (inner ℝ u η : ℝ))
        ∂torusMeasure b =
      ((fourierConst d s * (ZLattice.covolume (latticeOf b))⁻¹ * (‖η‖ ^ (d - s))⁻¹ : ℝ) : ℂ) := by
  sorry

end PeriodicRiesz
