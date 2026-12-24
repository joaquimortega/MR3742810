/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Fourier
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation

/-!
# The integral of the square of a Bessel function

The second part of Proposition 3: `∫_0^∞ J_{d/2}(t)² t^{-1-s} dt`, that the paper takes from the
tables of Erdélyi, Magnus, Oberhettinger and Tricomi.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace PeriodicRiesz

/-- For real `ν` and `t > 0` the values of `J_ν(t)` are real. -/
theorem ofReal_realBesselJ (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    ((realBesselJ ν t : ℝ) : ℂ) = Complex.besselJ ν t := by
  sorry

/-- `|J_n(t)| ≤ 1` for an integer `n ≥ 0`. -/
theorem abs_realBesselJ_natCast_le_one (n : ℕ) {t : ℝ} (ht : 0 < t) : |realBesselJ n t| ≤ 1 := by
  sorry

/-- Neumann's formula `J_{n/2}(t)² = (2/π) ∫_0^{π/2} J_n(2t cos θ) dθ`. -/
theorem realBesselJ_half_sq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    realBesselJ ((n : ℝ) / 2) t ^ 2 =
      2 / π * ∫ θ in Ioo (0 : ℝ) (π / 2), realBesselJ n (2 * t * Real.cos θ) := by
  sorry

/-- Weber's integral `∫_0^∞ J_n(t) t^{-1-s} dt = 2^{-1-s} Γ((n-s)/2) / Γ((n+s)/2+1)`, `0 < s < n`.
-/
theorem integral_realBesselJ_mul_rpow {n : ℕ} {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    IntegrableOn (fun t ↦ realBesselJ n t * t ^ (-1 - s)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), realBesselJ n t * t ^ (-1 - s) =
        2 ^ (-1 - s) * Real.Gamma ((n - s) / 2) / Real.Gamma ((n + s) / 2 + 1) := by
  sorry

/-- `J_{d/2}(t)² t^{-1-s}` is integrable on `(0, ∞)` for `0 < s < d`. -/
theorem integrableOn_realBesselJ_sq {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    IntegrableOn (fun t ↦ realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s)) (Ioi 0) := by
  sorry

/-- **Proposition 3**, second part: the value of the integral with Gamma functions. -/
theorem integral_realBesselJ_sq {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∫ t in Ioi (0 : ℝ), realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) =
      Real.Gamma ((d - s) / 2) * Real.Gamma (d + 1) * Real.Gamma ((s + 1) / 2) /
        (2 ^ (d + 1) * Real.Gamma ((d : ℝ) / 2 + 1) * Real.Gamma (s / 2 + 1) *
          Real.Gamma ((d + s) / 2 + 1) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
  sorry

/-- **Proposition 3**, second part: the value of the integral with `₂F₁((d-s)/2, (d+1)/2; d+1; 1)`.
-/
theorem integral_realBesselJ_sq_eq_hypergeometric {d : ℕ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∫ t in Ioi (0 : ℝ), realBesselJ ((d : ℝ) / 2) t ^ 2 / t ^ (1 + s) =
      Real.Gamma ((d - s) / 2) /
          (2 ^ (d + 1) * Real.Gamma ((d : ℝ) / 2 + 1) * Real.Gamma (s / 2 + 1)) *
        ordinaryHypergeometric (((d : ℝ) - s) / 2) (((d : ℝ) + 1) / 2) ((d : ℝ) + 1) (1 : ℝ) := by
  sorry

end PeriodicRiesz
